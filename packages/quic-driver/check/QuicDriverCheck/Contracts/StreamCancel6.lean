import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# CT6 — close while parked (typed cause wins, deadline arm retired, late stop inert)

A consumer establishes a real loopback connection pair over TLS 1.3 with an accepted
server-side stream and parks a cancelable server `StreamHandle.read?` with an unfired stop and
a future deadline. After the deadline arm is observed, the client peer closes the application
connection; the parked read resolves with the typed connection-close cause, the losing deadline
arm is retired, and a late stop is inert.
-/

namespace QuicDriverCheck
namespace Contracts
namespace StreamCancel6

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def currentPush : IOAsync (LeanIn.Task.Item → BaseIO Unit) :=
  LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def fireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← currentPush
  liftIO (LeanIn.Task.Task.cancel stop push ())

private def teardown (label : String) (hc : LeanIn.Runtime.HarnessClock) (pair : Pair) :
    IOAsync Unit := do
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq s!"{label}: server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label}: client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label}: server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"{label}: no harness timers remain after teardown" (0 : Nat) pending)

private def seedAcceptedStream (pair : Pair) : IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver "CT6 client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let seed := bytesOf "s"
  let _ ← mustDriver "CT6 client write seed" (StreamHandle.write streamC seed)
  let _ ← mustDriver "CT6 client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver "CT6 server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let seedRead ← mustDriver "CT6 server read seed" (StreamHandle.read streamS 8)
  liftIO (ensureEq "CT6 server reads the exact seed payload without FIN"
    (ReadResult.data seed false) seedRead)
  pure (streamC, streamS)

private partial def waitDeadlineArmed (label : String) (hc : LeanIn.Runtime.HarnessClock)
    (handle : ConnectionHandle) (baseline : Nat) (fuel : Nat := 64) : IOAsync Unit := do
  let mut remaining := fuel
  let mut armed := false
  while !armed && remaining > 0 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished handle)
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if pendingNow > baseline then
      armed := true
    remaining := remaining - 1
  liftIO (ensure s!"{label}: deadline timer armed before peer close" armed)

private def ct6Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (_streamC, streamS) ← seedAcceptedStream pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop ← newStop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let baseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let task ← spawnAsync
    (captureDriver (StreamHandle.read? streamS 64 hooks clock stop deadline))
  waitDeadlineArmed "CT6" hc pair.serverConn baseline
  let pendingWhileArmed ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let code := 0x42
  let reason := bytesOf "appbye"
  let closeRes ← captureDriver (ConnectionHandle.closeApplication pair.client code reason)
  let serverWait ← captureDriver (ConnectionHandle.waitClosed pair.serverConn)
  let result ← awaitAsync task
  let pendingAfterClose ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let waiters ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let serverClosed ← liftIO (StreamHandle.closed streamS)
  let serverObs ← observationOf pair.serverConn
  let peerInfo := closeInfoOf .peer code reason
  liftIO (do
    ensureEq "CT6 client closeApplication resolves .ok ()"
      (.ok () : Except DriverError Unit) closeRes
    ensureEq "CT6 server waitClosed resolves .ok () on the peer application close frame"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq "CT6 parked server read resolves exactly .error (.engine .connectionClosed)"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) result
    ensure "CT6 deadline arm raises pending above pre-exchange baseline"
      (baseline < pendingWhileArmed)
    ensure "CT6 connection close leaves pending at or below pre-exchange baseline"
      (pendingAfterClose ≤ baseline)
    ensure "CT6 connection close drops pending below the armed level"
      (pendingAfterClose < pendingWhileArmed)
    ensureEq "CT6 stop cell has no waiter after close settlement" (0 : Nat) waiters
    ensure "CT6 server stream handle reports closed after connection close" serverClosed
    ensureEq "CT6 server connection observation status is closed"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq "CT6 server observation records the exact peer application close info"
      (some peerInfo) serverObs.closeInfo)
  fireStop stop
  let waitersLate ← liftIO (LeanIn.Task.Join.waiterCount stop.cell)
  let closedLate ← liftIO (StreamHandle.closed streamS)
  let serverObsLate ← observationOf pair.serverConn
  liftIO (do
    ensureEq "CT6 late stop leaves no waiter on the stop cell" (0 : Nat) waitersLate
    ensure "CT6 late stop leaves the stream handle closed" closedLate
    ensureEq "CT6 late stop leaves the server observation closed with peer close info"
      (some peerInfo) serverObsLate.closeInfo)
  teardown "CT6" hc pair

def ioCases : List IOCheckCase :=
  [ checkIO "CT6 close-while-parked typed cause wins, deadline arm retired, late stop inert"
      (runScenario "CT6 close-while-parked" ct6Program) ]

end StreamCancel6
end Contracts
end QuicDriverCheck
