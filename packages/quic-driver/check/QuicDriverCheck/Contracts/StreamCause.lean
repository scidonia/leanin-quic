import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# ST1 — typed idle-timeout failure cause on streams and driven reads

A consumer establishes real loopback connection pairs over TLS 1.3 with a nonzero negotiated
idle timeout on a `LeanIn.Runtime.HarnessClock`. When the idle deadline closes both endpoints,
parked stream reads and every stream operation report the typed `DriverError.idleTimeout`
distinct from the `.engine .connectionClosed` cause of a peer application close, and the new
constructor has stable identity-free `BEq`/`Repr` behavior.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamCause

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def expectUnit (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.error expected : Except DriverError Unit) result)

private def expectRead (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError ReadResult) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.error expected : Except DriverError ReadResult) result)

private def assertIdleOps (label : String) (handle : StreamHandle) : IOAsync Unit := do
  expectUnit s!"{label}: write refuses idleTimeout" .idleTimeout
    (StreamHandle.write handle (bytesOf "x"))
  expectUnit s!"{label}: flush refuses idleTimeout" .idleTimeout
    (StreamHandle.flush handle)
  expectUnit s!"{label}: finish refuses idleTimeout" .idleTimeout
    (StreamHandle.finish handle)
  expectUnit s!"{label}: reset refuses idleTimeout" .idleTimeout
    (StreamHandle.reset handle 0)
  expectUnit s!"{label}: stopSending refuses idleTimeout" .idleTimeout
    (StreamHandle.stopSending handle 0)
  expectRead s!"{label}: read refuses idleTimeout" .idleTimeout
    (StreamHandle.read handle 8)

/-- Advance the harness clock only from quiet states, forcing loop command turns between
advances, until both endpoints reach the closed state. -/
private partial def driveToIdleClose (hc : LeanIn.Runtime.HarnessClock)
    (client serverConn : ConnectionHandle) : IOAsync Nat := do
  let mut steps := 0
  let mut moves := 0
  let mut quiet := 0
  let mut closed := false
  let mut previousClient ← observationOf client
  let mut previousServer ← observationOf serverConn
  while !closed && steps < 128 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished client)
    let _ ← captureDriver (ConnectionHandle.waitEstablished serverConn)
    let clientObs ← observationOf client
    let serverObs ← observationOf serverConn
    if clientObs.status == .closed && serverObs.status == .closed then
      closed := true
    else
      if clientObs == previousClient && serverObs == previousServer then
        quiet := quiet + 1
      else
        quiet := 0
      previousClient := clientObs
      previousServer := serverObs
      if quiet >= 2 then
        let moved ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
        if moved then
          moves := moves + 1
        quiet := 0
    steps := steps + 1
  liftIO (ensure "advancing the harness clock closes both endpoints by idle timeout" closed)
  pure moves

private def seedAcceptedStream (pair : Pair) : IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver "client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let seed := bytesOf "seed"
  let _ ← mustDriver "client write seed" (StreamHandle.write streamC seed)
  let _ ← mustDriver "client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver "server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let seedRead ← mustDriver "server read seed" (StreamHandle.read streamS 8)
  liftIO (ensureEq "server reads the exact seed payload without FIN"
    (ReadResult.data seed false) seedRead)
  pure (streamC, streamS)

private def idleTimeoutCauseProgram : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, streamS) ← seedAcceptedStream pair
  let clientReadTask ← spawnAsync (captureDriver (StreamHandle.read streamC 8))
  let serverReadTask ← spawnAsync (captureDriver (StreamHandle.read streamS 8))
  let _ ← mustDriver "client parked-read turn 1" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "client parked-read turn 2" (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "server parked-read turn 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server parked-read turn 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let moves ← driveToIdleClose hc pair.client pair.serverConn
  let clientRead ← awaitAsync clientReadTask
  let serverRead ← awaitAsync serverReadTask
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensure "the harness clock advanced at least once to the idle timeout" (moves > 0)
    ensureEq "client parked read resolves .error .idleTimeout"
      (.error .idleTimeout : Except DriverError ReadResult) clientRead
    ensureEq "server parked read resolves .error .idleTimeout"
      (.error .idleTimeout : Except DriverError ReadResult) serverRead)
  assertIdleOps "client idle-timed-out stream" streamC
  assertIdleOps "server idle-timed-out stream" streamS
  let clientStreamClosed ← liftIO (StreamHandle.closed streamC)
  let serverStreamClosed ← liftIO (StreamHandle.closed streamS)
  liftIO (do
    ensure "client stream handle reports closed == true" clientStreamClosed
    ensure "server stream handle reports closed == true" serverStreamClosed
    ensureEq "client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "server observation status is closed"
      Quic.Connection.Engine.Status.closed serverObs.status
    match clientObs.closeInfo with
    | some info =>
        ensureEq "client closeInfo source is idleTimeout"
          Quic.Connection.Engine.CloseSource.idleTimeout info.source
    | none => throw (IO.userError "client closeInfo is none after idle timeout")
    match serverObs.closeInfo with
    | some info =>
        ensureEq "server closeInfo source is idleTimeout"
          Quic.Connection.Engine.CloseSource.idleTimeout info.source
    | none => throw (IO.userError "server closeInfo is none after idle timeout")
    ensureEq "reprStr of DriverError.idleTimeout is stable and identity-free"
      "DriverError.idleTimeout" (reprStr (DriverError.idleTimeout : DriverError))
    ensure "DriverError.idleTimeout is equal to itself"
      ((DriverError.idleTimeout : DriverError) == (DriverError.idleTimeout : DriverError)))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "idle-timeout server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "idle-timeout client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "idle-timeout server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after idle-timeout teardown" (0 : Nat) pendingAfter)

private def peerCloseControlProgram : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (streamC, _streamS) ← seedAcceptedStream pair
  let parkedTask ← spawnAsync (captureDriver (StreamHandle.read streamC 8))
  let _ ← mustDriver "peer-close parked-read turn 1"
    (ConnectionHandle.waitEstablished pair.client)
  let _ ← mustDriver "peer-close parked-read turn 2"
    (ConnectionHandle.waitEstablished pair.client)
  let code := 0x42
  let reason := bytesOf "bye"
  let closeRes ← captureDriver (ConnectionHandle.closeApplication pair.serverConn code reason)
  liftIO (ensureEq "server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  let waitClientTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.client))
  let mut clientClosed := false
  let mut rounds := 0
  while !clientClosed && rounds < 64 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished pair.client)
    let observed ← observationOf pair.client
    if observed.status == .closed then
      clientClosed := true
    else
      let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
      rounds := rounds + 1
  liftIO (ensure "client reaches the closed state on the peer application close" clientClosed)
  let clientWait ← awaitAsync waitClientTask
  let parkedRead ← awaitAsync parkedTask
  let clientObs ← observationOf pair.client
  let peerInfo := closeInfoOf .peer code reason
  liftIO (do
    ensureEq "peer-close client waitClosed resolves .ok ()"
      (.ok () : Except DriverError Unit) clientWait
    ensureEq "parked read on peer close resolves .error (.engine .connectionClosed), never .idleTimeout"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) parkedRead
    ensureEq "peer-close client observation status is closed"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "peer-close client observation records the exact peer close info"
      (some peerInfo) clientObs.closeInfo)
  expectUnit "peer-close stream write refuses connectionClosed, not idleTimeout"
    (.engine .connectionClosed) (StreamHandle.write streamC (bytesOf "x"))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "peer-close server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "peer-close client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "peer-close server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after peer-close teardown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-st-cause1"
    cases := []
    ioCases :=
      [ checkIO "ST1 idle timeout reports typed .idleTimeout on streams and parked reads distinct from peer-close connectionClosed"
          (runScenario "ST1 idle timeout typed cause" idleTimeoutCauseProgram),
        checkIO "ST1 peer-close control reports connectionClosed and exact peer close info, never idleTimeout"
          (runScenario "ST1 peer-close control" peerCloseControlProgram) ] }

end StreamCause
end Contracts
end QuicDriverCheck
