package vexiiriscv.tester

import spinal.core._
import spinal.core.sim._
import vexiiriscv._

import java.io.{File, PrintWriter}
import scala.collection.mutable
import scala.sys.process._
import scala.util.Random

/**
 * Phase 7 (v1): a minimal coverage-guided fuzzer loop for VexiiRiscv driven by the
 * hier_cov `io_hierCovSum` reward and the RVLS+Spike lock-step oracle.
 *
 *  - Compiles the hier_cov-instrumented VexiiRiscv sim ONCE (SpinalSim / Verilator).
 *  - Generates/mutates straight-line RV32I programs (ALU/shift/lui), assembles them
 *    to ELF via the riscv toolchain, and runs each through TestBench.test on the
 *    pre-compiled sim (fresh memory + RVLS backend per run).
 *  - Reward = final io_hierCovSum (TestOptions.lastCovSum). Coverage-guided: programs
 *    that raise the best covSum are kept + mutated. An RVLS divergence (RvlsBackend
 *    throws) is caught and logged as a CANDIDATE DIVERGENCE (bug).
 *
 * v1 scope: straight-line ALU programs (safe, bounded) — enough to demonstrate the
 * closed loop + coverage growth. Richer program space (loads/stores/branches/CSR/
 * traps) and the ISA-aware hierfuzz mutator are follow-ups. Run:
 *   SPINALHDL_PATH=<..>/SpinalHDL sbt "runMain vexiiriscv.tester.HierCovFuzz 150"
 */
object HierCovFuzz extends App {
  val iterations = if (args.nonEmpty) args(0).toInt else 100
  val failAfter  = 20000
  val progLen    = 40
  val rnd        = new Random(1)

  val work    = new File("hcov_fuzz_work"); work.mkdirs()
  val linkLd  = new File("../smoke/link.ld").getAbsolutePath // reuse the 0x80000000 linker script
  val gcc     = "riscv64-unknown-elf-gcc"

  // ---- compile the instrumented sim once ----
  val param     = new ParamSimple()
  val genConfig = SpinalConfig()
  genConfig.phasesInserters += { (phases: mutable.ArrayBuffer[spinal.core.internals.Phase]) =>
    val i = phases.indexWhere(_.isInstanceOf[spinal.core.internals.PhaseInferWidth])
    phases.insert(if (i < 0) phases.length else i,
      new spinal.lib.hiercov.HierCovInstrumentPhase(sys.env.getOrElse("HIERCOV_VARIANT", "ctrl_bucket_tree")))
  }
  println("[fuzz] compiling instrumented VexiiRiscv sim (once)...")
  val compiled = SpinalSimConfig().withConfig(genConfig).withTestFolder
    .compile(VexiiRiscv(TestBench.paramToPlugins(param)))
  println("[fuzz] compiled.")

  // ---- program generation (straight-line RV32I) ----
  // RV32I mix. x2 is RESERVED as the scratch memory base (set in the prelude) so
  // loads/stores always hit a valid, aligned address; branches are FORWARD-only
  // (encoded "BR op rs1 rs2 dist", resolved at emit) so programs always terminate.
  val rOps  = Seq("add", "sub", "and", "or", "xor", "sll", "srl", "sra", "slt", "sltu")
  val iOps  = Seq("addi", "andi", "ori", "xori", "slti", "sltiu")
  val sOps  = Seq("slli", "srli", "srai")
  val brOps = Seq("beq", "bne", "blt", "bge", "bltu", "bgeu")
  val ldOps = Seq("lw", "lh", "lhu", "lb", "lbu")
  val stOps = Seq("sw", "sh", "sb")
  val dstRegs = (Seq(1) ++ (3 to 28)).toVector             // exclude x0, x2 (reserved base)
  def dst   = "x" + dstRegs(rnd.nextInt(dstRegs.size))
  def src   = "x" + rnd.nextInt(29)                        // any (x2 reads the base)
  def imm12 = rnd.nextInt(4096) - 2048
  def shamt = rnd.nextInt(32)
  def ldOff(op: String) = op match { case "lw" => 4 * rnd.nextInt(64); case "lh" | "lhu" => 2 * rnd.nextInt(128); case _ => rnd.nextInt(256) }
  def stOff(op: String) = op match { case "sw" => 4 * rnd.nextInt(64); case "sh" => 2 * rnd.nextInt(128); case _ => rnd.nextInt(256) }
  def randInsn: String = rnd.nextInt(8) match {
    case 0 => s"${rOps(rnd.nextInt(rOps.size))} $dst, $src, $src"
    case 1 => s"${iOps(rnd.nextInt(iOps.size))} $dst, $src, $imm12"
    case 2 => s"${sOps(rnd.nextInt(sOps.size))} $dst, $src, $shamt"
    case 3 => s"lui $dst, ${rnd.nextInt(1 << 20)}"
    case 4 => s"auipc $dst, ${rnd.nextInt(1 << 20)}"
    case 5 => val op = ldOps(rnd.nextInt(ldOps.size)); s"$op $dst, ${ldOff(op)}(x2)"
    case 6 => val op = stOps(rnd.nextInt(stOps.size)); s"$op $src, ${stOff(op)}(x2)"
    case _ => s"BR ${brOps(rnd.nextInt(brOps.size))} $src $src ${1 + rnd.nextInt(4)}"
  }
  def randProg: Seq[String] = Seq.fill(progLen)(randInsn)

  def mutate(p: Seq[String]): Seq[String] = {
    val b = p.toBuffer
    rnd.nextInt(3) match {
      case 0 if b.nonEmpty => b(rnd.nextInt(b.size)) = randInsn        // replace
      case 1 if b.size < progLen * 2 => b.insert(rnd.nextInt(b.size + 1), randInsn) // insert
      case _ if b.size > 4 => b.remove(rnd.nextInt(b.size))           // delete
      case _ => b += randInsn
    }
    b.toSeq
  }

  def assemble(p: Seq[String], id: Int): String = {
    val src = new File(work, s"p$id.S")
    val elf = new File(work, s"p$id.elf")
    val pw  = new PrintWriter(src)
    pw.println(".section .text.init,\"ax\"\n.globl _start\n_start:")
    pw.println("  li x2, 0x80010000") // reserved scratch memory base for loads/stores
    p.zipWithIndex.foreach { case (line, i) =>
      pw.println(s"L$i:")
      if (line.startsWith("BR ")) {              // forward branch: BR op rs1 rs2 dist
        val t   = line.split(" ")
        val tgt = i + t(4).toInt
        pw.println(s"  ${t(1)} ${t(2)}, ${t(3)}, ${if (tgt >= p.size) "end" else s"L$tgt"}")
      } else pw.println("  " + line)
    }
    pw.println("end:\n  j end") // bounded spin so the core runs to the cycle cap
    pw.close()
    val rc = Seq(gcc, "-march=rv32i", "-mabi=ilp32", "-nostdlib", "-nostartfiles",
      "-static", "-T", linkLd, "-o", elf.getAbsolutePath, src.getAbsolutePath).!
    if (rc != 0) null else elf.getAbsolutePath
  }

  // ---- run one program, return (covSum, verdict) ----
  def run(elf: String): (BigInt, String) = {
    val opt = new TestOptions()
    opt.addElf(new File(elf))
    opt.startSymbol = Some("_start")
    opt.failAfter   = Some(failAfter)
    opt.withStdIn   = false
    var verdict = "clean"
    try { opt.test(compiled) }
    catch {
      case e: Throwable =>
        val m = Option(e.getMessage).getOrElse("")
        verdict =
          if (m.contains("Timeout")) "timeout"          // ran to cycle cap, no divergence
          else if (m.contains("fail symbol")) "swfail"  // program-level, not a DUT bug
          else "MISMATCH"                                // RVLS divergence -> candidate bug
    }
    (opt.lastCovSum, verdict)
  }

  // ---- coverage-guided loop ----
  val corpus  = mutable.ArrayBuffer[Seq[String]](randProg)
  var best    = BigInt(-1)
  var bugs    = 0
  println(s"[fuzz] starting $iterations iterations (failAfter=$failAfter cycles/run)")
  for (it <- 0 until iterations) {
    val parent = corpus(rnd.nextInt(corpus.size))
    val child  = mutate(parent)
    val elf    = assemble(child, it)
    if (elf != null) {
      val (cov, verdict) = run(elf)
      if (verdict == "MISMATCH") {
        bugs += 1
        val bugFile = new File(work, s"bug_$it.S")
        java.nio.file.Files.copy(new File(work, s"p$it.S").toPath, bugFile.toPath,
          java.nio.file.StandardCopyOption.REPLACE_EXISTING)
        println(f"[fuzz] iter $it%4d  *** CANDIDATE DIVERGENCE *** covSum=$cov saved ${bugFile.getName}")
      } else if (cov > best) {
        best = cov
        corpus += child
        println(f"[fuzz] iter $it%4d  NEW COVERAGE covSum=$cov (corpus=${corpus.size}) verdict=$verdict")
      }
    }
  }
  println(s"[fuzz] done: iterations=$iterations bestCovSum=$best corpus=${corpus.size} candidateDivergences=$bugs")
  System.exit(0)
}
