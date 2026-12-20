import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV3 — connection close

A consumer establishes real loopback connections and exercises the application close path with
an application error code and reason bytes, the peer-observed close frame, the closing drain
deadline on the harness clock, and the transport close path with its exact close code and source
relation.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Close

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def applicationCloseProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  let code := 0x42
  let reason := bytesOf "appbye"
  let closeRes ← captureDriver (ConnectionHandle.closeApplication pair.client code reason)
  liftIO (ensureEq "closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  let clientClosing ← observationOf pair.client
  let localInfo := closeInfoOf .local code reason
  liftIO (do
    ensure "client status is closing after application close"
      (clientClosing.status == .closing || clientClosing.status == .closed)
    ensureEq "client records local application close info with code and reason"
      (some localInfo) clientClosing.closeInfo)
  let serverWait ← captureDriver (ConnectionHandle.waitClosed pair.serverConn)
  let serverObs ← observationOf pair.serverConn
  let serverInfo := closeInfoOf .peer code reason
  liftIO (do
    ensureEq "server waitClosed resolves .ok () on the peer application close frame"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq "server observation status is closed after the peer close frame"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq "server records peer application close info with code and reason"
      (some serverInfo) serverObs.closeInfo)
  let waitClientTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.client))
  let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  let clientWait ← awaitAsync waitClientTask
  let clientClosed ← observationOf pair.client
  liftIO (do
    ensureEq "client waitClosed resolves .ok () at the closing drain deadline"
      (.ok () : Except DriverError Unit) clientWait
    ensureEq "client observation status is closed after the drain deadline"
      Quic.Connection.Engine.Status.closed clientClosed.status
    ensureEq "client keeps its local application close info after drain"
      (some localInfo) clientClosed.closeInfo)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "application-close client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "application-close server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "application-close server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after application-close teardown" (0 : Nat) pending)

private def transportCloseProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  let code := 7
  let reason := bytesOf "bye"
  let closeRes ← captureDriver (ConnectionHandle.close pair.client code reason)
  liftIO (ensureEq "transport close resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  let clientClosing ← observationOf pair.client
  let localInfo := closeInfoOf .local code reason
  liftIO (do
    ensure "client status is closing after transport close"
      (clientClosing.status == .closing || clientClosing.status == .closed)
    ensureEq "client records local transport close info with code and reason"
      (some localInfo) clientClosing.closeInfo)
  let serverWait ← captureDriver (ConnectionHandle.waitClosed pair.serverConn)
  let serverObs ← observationOf pair.serverConn
  let serverInfo := closeInfoOf .peer code reason (some 0)
  liftIO (do
    ensureEq "server waitClosed resolves .ok () on the peer transport close frame"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq "server observation status is closed after the peer transport close frame"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq "server records peer transport close info with code, frame type, and reason"
      (some serverInfo) serverObs.closeInfo)
  let waitClientTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed pair.client))
  let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  let clientWait ← awaitAsync waitClientTask
  let clientClosed ← observationOf pair.client
  liftIO (do
    ensureEq "client waitClosed resolves .ok () at the closing drain deadline"
      (.ok () : Except DriverError Unit) clientWait
    ensureEq "client observation status is closed after the drain deadline"
      Quic.Connection.Engine.Status.closed clientClosed.status
    ensureEq "client keeps its local transport close info after drain"
      (some localInfo) clientClosed.closeInfo)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "transport-close client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "transport-close server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "transport-close server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after transport-close teardown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-close1"
    cases := []
    ioCases :=
      [ checkIO "DRV3 application close observes local and peer close info and drain"
          (runScenario "DRV3 application close" applicationCloseProgram),
        checkIO "DRV3 transport close observes local and peer close info and drain"
          (runScenario "DRV3 transport close" transportCloseProgram) ] }

end Close
end Contracts
end QuicDriverCheck
