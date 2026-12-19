import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV9 — server close resolves pending accept and connection waiters with handleClosed

A consumer establishes a real loopback client/server connection over TLS 1.3, parks a pending
`ServerHandle.acceptConnection` and a pending `ConnectionHandle.waitClosed` on the accepted server
connection, and stops the server with `ServerHandle.close`. The close resolves `.ok ()`, both
parked waiters resolve `.error .handleClosed`, a later `acceptConnection` and
`waitEstablished` on the stopped server resolve `.error .handleClosed`, a second
`ServerHandle.close` resolves `.error .handleClosed`, and teardown leaves no harness timers.
-/

namespace QuicDriverCheck
namespace Contracts
namespace ServerClose

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def serverCloseProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  let pendingAcceptTask ←
    spawnAsync (captureDriver (ServerHandle.acceptConnection pair.server))
  let _ ← mustDriver "server connection waitEstablished barrier 1"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server connection waitEstablished barrier 2"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let pendingCloseTask ←
    spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.serverConn))
  let _ ← mustDriver "server connection waitEstablished barrier 3"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let _ ← mustDriver "server connection waitEstablished barrier 4"
    (ConnectionHandle.waitEstablished pair.serverConn)
  let closeResult ← captureDriver (ServerHandle.close pair.server)
  let pendingAccept ← awaitAsync pendingAcceptTask
  let pendingClose ← awaitAsync pendingCloseTask
  let acceptAfterClose ← captureDriver (ServerHandle.acceptConnection pair.server)
  let waitEstablishedAfterClose ←
    captureDriver (ConnectionHandle.waitEstablished pair.serverConn)
  let closeAgain ← captureDriver (ServerHandle.close pair.server)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "server close resolves .ok ()"
      (.ok () : Except DriverError Unit) closeResult
    match pendingAccept with
    | .error error =>
        ensureEq "pending acceptConnection resolves .error .handleClosed"
          .handleClosed error
    | .ok _ =>
        throw (IO.userError
          "pending acceptConnection after server close: expected .error .handleClosed, observed .ok")
    match pendingClose with
    | .error error =>
        ensureEq "pending waitClosed resolves .error .handleClosed" .handleClosed error
    | .ok () =>
        throw (IO.userError
          "pending waitClosed after server close: expected .error .handleClosed, observed .ok ()")
    match acceptAfterClose with
    | .error error =>
        ensureEq "later acceptConnection resolves .error .handleClosed" .handleClosed error
    | .ok _ =>
        throw (IO.userError
          "later acceptConnection after server close: expected .error .handleClosed, observed .ok")
    ensureEq "waitEstablished after server close resolves .error .handleClosed"
      (.error .handleClosed : Except DriverError Unit) waitEstablishedAfterClose
    ensureEq "second server close resolves .error .handleClosed"
      (.error .handleClosed : Except DriverError Unit) closeAgain
    ensureEq "client A shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "no harness timers remain after server-close teardown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-srvclose1"
    cases := []
    ioCases :=
      [ checkIO "DRV9 server close resolves pending accept and pending waitClosed with handleClosed and refuses later accepts and a second close with handleClosed"
          (runScenario "DRV9 server close waiters" serverCloseProgram) ] }

end ServerClose
end Contracts
end QuicDriverCheck
