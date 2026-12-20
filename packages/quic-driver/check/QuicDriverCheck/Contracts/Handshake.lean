import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV1 — real loopback client/server handshake

A consumer starts a real `QuicDriver.Server` and `QuicDriver.Client` on pinned LeanIn UDP
loopback endpoints with runtime-generated TLS 1.3 credentials, accepts the client connection,
and observes the established protocol state, directional byte counters, and clean shutdown.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Handshake

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def handshakeProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files 2000
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensure "server bound on IPv4 loopback with a nonzero port" (addressIsLoopback pair.serverAddr)
    ensure "client bound on IPv4 loopback with a nonzero port" (addressIsLoopback pair.clientAddr)
    ensureEq "client observation status is established"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "server observation status is established"
      Quic.Connection.Engine.Status.established serverObs.status
    ensure "client observation reports handshakeComplete" clientObs.handshakeComplete
    ensure "server observation reports handshakeComplete" serverObs.handshakeComplete
    ensureEq "client closeInfo is none while established"
      (none : Option Quic.Connection.Engine.CloseInfo) clientObs.closeInfo
    ensureEq "server closeInfo is none while established"
      (none : Option Quic.Connection.Engine.CloseInfo) serverObs.closeInfo
    ensure "client sent datagrams and bytes in its direction"
      (clientObs.datagramsSent > 0 && clientObs.bytesSent > 0)
    ensure "client received datagrams and bytes from the server"
      (clientObs.datagramsReceived > 0 && clientObs.bytesReceived > 0)
    ensure "server sent datagrams and bytes in its direction"
      (serverObs.datagramsSent > 0 && serverObs.bytesSent > 0)
    ensure "server received datagrams and bytes from the client"
      (serverObs.datagramsReceived > 0 && serverObs.bytesReceived > 0))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after shutdown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-hs1"
    cases := []
    ioCases :=
      [ checkIO "DRV1 real loopback client/server handshake establishes and shuts down cleanly"
          (runScenario "DRV1" handshakeProgram) ] }

end Handshake
end Contracts
end QuicDriverCheck
