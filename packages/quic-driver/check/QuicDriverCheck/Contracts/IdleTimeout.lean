import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV2 — idle timeout closes the connection

A consumer establishes a real loopback connection with a nonzero negotiated idle timeout, waits
for handshake and probe traffic to settle with an armed `LeanIn.Runtime.HarnessClock` timer,
and advances the clock to the idle deadline. Both endpoints close with the exact idle-timeout
close information and waiters resolve.
-/

namespace QuicDriverCheck
namespace Contracts
namespace IdleTimeout

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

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

private def idleTimeoutProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  settleEstablished pair.client pair.serverConn
  let pendingBefore ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let clientBefore ← observationOf pair.client
  let serverBefore ← observationOf pair.serverConn
  liftIO (do
    ensure "a harness timer is armed in the settled parked state" (pendingBefore > 0)
    ensureEq "client remains established before advancing the clock"
      Quic.Connection.Engine.Status.established clientBefore.status
    ensureEq "server remains established before advancing the clock"
      Quic.Connection.Engine.Status.established serverBefore.status)
  let waitClientTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.client))
  let waitServerTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.serverConn))
  let moves ← driveToIdleClose hc pair.client pair.serverConn
  let clientWait ← awaitAsync waitClientTask
  let serverWait ← awaitAsync waitServerTask
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  let idleInfo : Quic.Connection.Engine.CloseInfo := closeInfoOf .idleTimeout 0 []
  liftIO (do
    ensure "the harness clock advanced at least once to the idle timeout" (moves > 0)
    ensureEq "client waitClosed resolves .ok () on idle timeout"
      (.ok () : Except DriverError Unit) clientWait
    ensureEq "server waitClosed resolves .ok () on idle timeout"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq "client observation status is closed after the idle deadline"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq "server observation status is closed after the idle deadline"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq "client closeInfo is the exact idle-timeout close info"
      (some idleInfo) clientObs.closeInfo
    ensureEq "server closeInfo is the exact idle-timeout close info"
      (some idleInfo) serverObs.closeInfo)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after idle close and shutdown" (0 : Nat) pendingAfter)

def group : CheckGroup :=
  { name := "contract/drv-idle1"
    cases := []
    ioCases :=
      [ checkIO "DRV2 idle timeout closes the connection with the exact idle-timeout close info"
          (runScenario "DRV2" idleTimeoutProgram) ] }

end IdleTimeout
end Contracts
end QuicDriverCheck
