package vexiiriscv.tester

import spinal.core.{SpinalConfig, assert}
import spinal.core.sim.{SimCompiled, SpinalSimConfig}
import vexiiriscv.{ParamSimple, VexiiRiscv}

import java.io.{IOException, PrintWriter}
import java.net.{ServerSocket, Socket}
import java.util.Scanner

/**
 * So, this is a quite special scala App.
 * It allows to start a VexiiRiscv simulation server for a specific configuration.
 *
 * here is an example how you can start the server and spawn a simulation on it :
 *   sbt "runMain vexiiriscv.tester.TestBenchServer --with-rvm"
 * Then wait for :
 *   [info] [Progress] Verilator compilation started
 *   [info] [Progress] Verilator compilation done in 2591.432 ms
 *   [info] Waiting for connections
 * Then, in another terminal, you can spawn a new simulation via for instance :
 *   echo '--load-elf ext/NaxSoftware/baremetal/dhrystone/build/rv32ima/dhrystone.elf' | nc localhost 8189
 *
 * The advantage of this approach over running the sbt "runMain vexiiriscv.tester.TestBench" is that you can
 * "warm up" a simulator, meaning running the generation and compilation of the hardware, and then invoke the simulations
 * many time on it with close to zero startup time.
 * This was done to run the many embench benchmarks efficiently.
 */
object TestBenchServer extends App{
  val simConfig = SpinalSimConfig()
  // fuzzing server: skip the FST trace under HIERCOV_BITMAP (not needed for fuzzing;
  // triage reruns via TestBench). The BOOM-style per-scope $writememh BlackBoxes do
  // the bitmap dump, so no wide traced signal is involved.
  if (!sys.env.contains("HIERCOV_BITMAP")) simConfig.withFstWave
  simConfig.withTestFolder
  val genConfig = SpinalConfig(dontCareGenAsZero = true) //TODO dontCareGenAsZero required (verilator nondeterminism)
  if (sys.env.contains("HIERCOV")) { // instrument the served sim with hier_cov coverage
    val hcovVariant = sys.env.getOrElse("HIERCOV_VARIANT", "ctrl_bucket_tree")
    genConfig.phasesInserters += { (phases: scala.collection.mutable.ArrayBuffer[spinal.core.internals.Phase]) =>
      val i = phases.indexWhere(_.isInstanceOf[spinal.core.internals.PhaseInferWidth])
      phases.insert(if (i < 0) phases.length else i, new spinal.lib.hiercov.HierCovInstrumentPhase(hcovVariant))
    }
  }
  simConfig.withConfig(genConfig)

  val param = new ParamSimple()
  assert(new scopt.OptionParser[Unit]("TestBenchServer") {
    help("help").text("prints this usage text")
    param.addOptions(this)
  }.parse(args, ()).nonEmpty)

  // hier_cov fuzzing: rvMutator emits RV64G (IMAFD) machine-mode programs, so the DUT
  // must be RV64IMAFD to match Spike (else legal-in-Spike/illegal-in-DUT => false divergence).
  if (sys.env.contains("HIERCOV")) {
    param.xlen = 64
    param.addISA("m", "a", "f", "d")
  }

  val compiled = simConfig.compile(VexiiRiscv(TestBench.paramToPlugins(param)))

  /** Assemble the per-bucket coverage bitmap from the per-scope $writememh .hex files
    * (written during the run by the HierCovBitmapDump BlackBoxes). Returns
    * (totalBits, hexString) — the driver pads the hex to bmbits and OR-merges it into
    * the shared covmap. Empty when HIERCOV_BITMAP is unset. */
  def readCovBitmap(): (Int, String) = {
    val layout = spinal.lib.hiercov.HierCovDump.layout
    if (layout.isEmpty) return (0, "")
    var v = BigInt(0)
    for ((_, path, off, nbits) <- layout) {
      val f = new java.io.File(path)
      if (f.exists()) {
        val src = scala.io.Source.fromFile(f)
        try {
          val lines = src.getLines().toArray
          var i = 0
          while (i < nbits && i < lines.length) {
            if (lines(i).trim == "1") v = v.setBit(off + i)
            i += 1
          }
        } finally src.close()
      }
    }
    (spinal.lib.hiercov.HierCovDump.totalBits, v.toString(16))
  }

  // Per-worker isolation: each worker runs its own server (own port + own
  // HIERCOV_BITMAP_DIR baked into the .hex paths). simLock serializes connections
  // within a server — SpinalSim runs one sim at a time on the shared compiled model
  // and the per-scope .hex files are shared, so a concurrent connection would clash.
  val simLock = new Object()
  val port = sys.env.get("HIERCOV_PORT").map(_.trim.toInt).getOrElse(8189)
  val serverSocket = new ServerSocket(port)
  var i = 0
  println(s"Waiting for connections on port $port")
  while (true) {
    val incoming = serverSocket.accept
    new TestBenchServerConnection(incoming, compiled)
    i += 1
  }
}


class TestBenchServerConnection(incoming: Socket, compiled : SimCompiled[VexiiRiscv]) extends Thread {
  this.start()
  override def run() = {
    try try {
      val inputStream = incoming.getInputStream
      val outputStream = incoming.getOutputStream
      val in = new Scanner(inputStream)
      val out = new PrintWriter(outputStream, true) /* autoFlush */
      var command = ""
      command = in.nextLine
      out.println("got " + command)
      println("got " + command)
      val args = command.split("\\s+")
      val testOpt = new TestOptions()
      assert(new scopt.OptionParser[Unit]("VexiiRiscv") {
        help("help").text("prints this usage text")
        testOpt.addOptions(this)
      }.parse(args, ()).nonEmpty)
      var verdict = "clean"
      // serialize: one sim at a time on the shared model + shared .hex files
      TestBenchServer.simLock.synchronized {
      Console.withOut(outputStream) {
        Console.withErr(outputStream) {
          try { testOpt.test(compiled) }
          catch {
            case e: Throwable =>
              val m = Option(e.getMessage).getOrElse("")
              verdict = if (m.contains("Timeout")) "timeout"           // ran to cycle cap
                        else if (m.contains("fail symbol")) "swfail"   // program-level
                        else "mismatch"                                 // RVLS divergence -> candidate bug
              // surface the RVLS mismatch detail (getLastErrorMessage) for triage — swallowed before
              if (verdict == "mismatch") println("RVLSERR " + m.replace('\n', '|'))
          }
          Thread.sleep(100)
        }
      }
      // machine-parseable result line for the fuzzer driver. covSum = scalar reward.
      // bitmap = per-bucket bits (hex, bmbits wide) for covmap-mode reward: assembled
      // host-side from the per-scope $writememh .hex files (BOOM-style), empty if
      // HIERCOV_BITMAP unset. BigInt.toString(16) drops leading zeros -> driver pads to bmbits.
      val (bmbits, bmhex) = TestBenchServer.readCovBitmap()
      out.println(s"RESULT verdict=$verdict covSum=${testOpt.lastCovSum} bmbits=$bmbits bitmap=$bmhex")
      } // end simLock.synchronized
    } catch {
      case e: InterruptedException =>
        throw new RuntimeException(e)
    } finally incoming.close()
    catch {
      case ex: IOException =>
        ex.printStackTrace()
    }
  }
}
