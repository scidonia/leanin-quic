import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# DRV8 — handshake and configuration refusal outcomes

A consumer exercises the driver's typed refusals through its public entry points over real
loopback UDP and real TLS 1.3 credentials. Invalid role, invalid datagram size, forbidden
transport-parameter values, a structurally invalid connection ID, and a one-sided client
identity are refused as exact typed `DriverError` values without leaving harness timers. A
client whose ALPN list does not overlap the server's starts successfully, sends real traffic,
and remains handshaking with no fabricated close information until its own shutdown resolves its
established waiter with `handleClosed`. A client whose transport parameters contradict its own
Initial source connection ID is refused by the server, and the accepted server connection reports
the typed closed-connection error and exact transport-error close information.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Refusals

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000

private def mismatchedAlpn : Quic.Bytes := [0x68, 0x32]

private def wrongInitialScid : Quic.Bytes := [0xaa, 0xbb, 0xcc, 0xdd]

private def expectStartRefusal {α : Type} (label : String) (expected : DriverError)
    (action : LeanIn.Task.EAsync DriverError α) : IOAsync Unit := do
  match ← captureDriver action with
  | .error error => liftIO (ensureEq label expected error)
  | .ok _ =>
      liftIO (throw (IO.userError
        s!"{label}: expected .error {reprStr expected}, observed .ok"))

private def configurationRefusalProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let files ← liftIO readCredentials
  let clientBase := clientConfig clock files (LeanIn.Runtime.loopback 0) idleMs
  let serverBase := serverConfig clock files idleMs
  expectStartRefusal
    "Client.start with a server-role engine config refuses .invalidConfiguration"
    (.invalidConfiguration "client engine config role must be .client")
    (Client.start
      { clientBase with
          engineConfig := { clientBase.engineConfig with role := .server } })
  expectStartRefusal
    "Server.start with a client-role engine config refuses .invalidConfiguration"
    (.invalidConfiguration "server engine config role must be .server")
    (Server.start
      { serverBase with
          engineConfig := { serverBase.engineConfig with role := .client } })
  expectStartRefusal
    "Client.start with maxDatagramSize 1199 refuses .engine .invalidConfiguration"
    (.engine .invalidConfiguration)
    (Client.start
      { clientBase with
          engineConfig := { clientBase.engineConfig with maxDatagramSize := 1199 } })
  expectStartRefusal
    "Server.start with maxDatagramSize 1199 refuses .engine .invalidConfiguration"
    (.engine .invalidConfiguration)
    (Server.start
      { serverBase with
          engineConfig := { serverBase.engineConfig with maxDatagramSize := 1199 } })
  let forbiddenParams :=
    { serverBase.engineConfig.localTransportParameters with
        maxUdpPayloadSize := some (varintOf 1000) }
  expectStartRefusal
    "Server.start with maxUdpPayloadSize 1000 refuses .engine .invalidConfiguration"
    (.engine .invalidConfiguration)
    (Server.start
      { serverBase with
          engineConfig :=
            { serverBase.engineConfig with localTransportParameters := forbiddenParams } })
  let longCidParams :=
    { serverBase.engineConfig.localTransportParameters with
        initialSourceConnectionId := some (List.replicate 21 0xaa) }
  expectStartRefusal
    "Server.start with a 21-byte initialSourceConnectionId refuses .engine (.transportParameter (.structurallyInvalid .invalidCidLength))"
    (.engine (.transportParameter (.structurallyInvalid .invalidCidLength)))
    (Server.start
      { serverBase with
          engineConfig :=
            { serverBase.engineConfig with localTransportParameters := longCidParams } })
  let oneSidedCredentials :=
    { clientCredentials files with clientKeyFile := none }
  liftIO (do
    ensure "one-sided client credentials carry the client certificate"
      oneSidedCredentials.clientCertFile.isSome
    ensureEq "one-sided client credentials carry no client key" none
      oneSidedCredentials.clientKeyFile)
  expectStartRefusal
    "Client.start with a client certificate and no client key refuses .tls (.native (.refused .setup none))"
    (.tls (.native (.refused .setup none)))
    (Client.start { clientBase with credentials := oneSidedCredentials })
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (ensureEq "no harness timers remain after refused start calls" (0 : Nat) pending)

private def assertMismatchedAlpnObservation (label : String)
    (observed : ConnectionObservation) : IO Unit := do
  ensureEq s!"{label}: status remains handshaking"
    Quic.Connection.Engine.Status.handshaking observed.status
  ensureEq s!"{label}: handshakeComplete is false" false observed.handshakeComplete
  ensureEq s!"{label}: handshakeConfirmed is false" false observed.handshakeConfirmed
  ensureEq s!"{label}: closeInfo is none"
    (none : Option Quic.Connection.Engine.CloseInfo) observed.closeInfo
  ensure s!"{label}: datagramsSent is positive" (observed.datagramsSent > 0)
  ensure s!"{label}: bytesSent is positive" (observed.bytesSent > 0)
  ensureEq s!"{label}: datagramsReceived is zero" (0 : Nat) observed.datagramsReceived
  ensureEq s!"{label}: bytesReceived is zero" (0 : Nat) observed.bytesReceived

private def mismatchedAlpnProgram : IOAsync Unit := do
  liftIO (ensure "the mismatched ALPN differs from the server ALPN"
    (mismatchedAlpn != alpnProtocol))
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let files ← liftIO readCredentials
  let server ← mustDriver "Server.start" (Server.start (serverConfig clock files idleMs))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let bStart ← captureDriver
    (Client.start (clientConfigWithAlpn clock files serverAddr idleMs [mismatchedAlpn]))
  let clientB ← match bStart with
    | .ok handle => pure handle
    | .error error =>
        liftIO (throw (IO.userError
          s!"mismatched-ALPN client B start: expected .ok, observed .error {reprStr error}"))
  let bAddr ← liftIO (ConnectionHandle.localAddr clientB)
  liftIO (ensure "mismatched-ALPN client B localAddr is loopback"
    (addressIsLoopback bAddr))
  let bWaitTask ← spawnAsync (captureDriver (ConnectionHandle.waitEstablished clientB))
  let cStart ← captureDriver
    (Client.start (clientConfigWithAlpn clock files serverAddr idleMs [alpnProtocol]))
  let clientC ← match cStart with
    | .ok handle => pure handle
    | .error error =>
        liftIO (throw (IO.userError
          s!"matching-ALPN client C start: expected .ok, observed .error {reprStr error}"))
  let acceptResult ← captureDriver (ServerHandle.acceptConnection server)
  let serverConnC ← match acceptResult with
    | .ok connection => pure connection
    | .error error =>
        liftIO (throw (IO.userError
          s!"server acceptConnection after mismatched-ALPN client: expected .ok, observed .error {reprStr error}"))
  let _ ← mustDriver "client C waitEstablished" (ConnectionHandle.waitEstablished clientC)
  let _ ← mustDriver "server connection C waitEstablished"
    (ConnectionHandle.waitEstablished serverConnC)
  settleEstablished clientC serverConnC
  let bBefore ← observationOf clientB
  let _ ← mustDriver "C waitEstablished command-turn barrier 1"
    (ConnectionHandle.waitEstablished serverConnC)
  let _ ← mustDriver "C waitEstablished command-turn barrier 2"
    (ConnectionHandle.waitEstablished serverConnC)
  let bAfter ← observationOf clientB
  liftIO (do
    ensureEq "mismatched-ALPN client B observation is unchanged after C barriers"
      bBefore bAfter
    assertMismatchedAlpnObservation "mismatched-ALPN client B before barriers" bBefore
    assertMismatchedAlpnObservation "mismatched-ALPN client B after barriers" bAfter)
  let bShutdown ← captureDriver (ConnectionHandle.shutdown clientB)
  let bWait ← awaitAsync bWaitTask
  let cServerShutdown ← captureDriver (ConnectionHandle.shutdown serverConnC)
  let cClientShutdown ← captureDriver (ConnectionHandle.shutdown clientC)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "mismatched-ALPN client B shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) bShutdown
    ensureEq "mismatched-ALPN client B waitEstablished resolves .error .handleClosed"
      (.error .handleClosed : Except DriverError Unit) bWait
    ensureEq "C server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) cServerShutdown
    ensureEq "C client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) cClientShutdown
    ensureEq "server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after mismatched-ALPN teardown" (0 : Nat) pending)

private def peerTransportParameterRefusalProgram : IOAsync Unit := do
  liftIO (ensure "the refused initial source connection ID differs from the client scid"
    (wrongInitialScid != clientScid))
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let files ← liftIO readCredentials
  let server ← mustDriver "Server.start" (Server.start (serverConfig clock files idleMs))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let baseClient := clientConfig clock files serverAddr idleMs
  let modifiedConfig : ClientConfig :=
    { baseClient with
        engineConfig :=
          { baseClient.engineConfig with
              localTransportParameters :=
                { baseClient.engineConfig.localTransportParameters with
                    initialSourceConnectionId := some wrongInitialScid } } }
  liftIO (ensureEq "modified client config carries the wrong initial source connection ID"
    (some wrongInitialScid)
    modifiedConfig.engineConfig.localTransportParameters.initialSourceConnectionId)
  let client ← mustDriver "Client.start" (Client.start modifiedConfig)
  let serverConn ← mustDriver "ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let waitEstablished ← captureDriver (ConnectionHandle.waitEstablished serverConn)
  let observed ← observationOf serverConn
  let waitClosed ← captureDriver (ConnectionHandle.waitClosed serverConn)
  let expectedCloseInfo := closeInfoOf .transportError 0x08 []
  liftIO (do
    ensureEq "server connection waitEstablished resolves .error (.engine .connectionClosed)"
      (.error (.engine .connectionClosed) : Except DriverError Unit) waitEstablished
    ensureEq "server connection observation status is closed"
      Quic.Connection.Engine.Status.closed observed.status
    ensureEq "server connection handshakeComplete is false" false observed.handshakeComplete
    ensureEq "server connection handshakeConfirmed is false" false
      observed.handshakeConfirmed
    ensureEq "server connection closeInfo is the exact transport-error close info at code 0x08"
      (some expectedCloseInfo) observed.closeInfo
    ensureEq "server connection waitClosed resolves .ok ()"
      (.ok () : Except DriverError Unit) waitClosed)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "no harness timers remain after peer-rejection teardown" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-refuse1"
    cases := []
    ioCases :=
      [ checkIO "DRV8 invalid configuration and credential inputs are refused with exact typed driver errors and no harness timers"
          (runScenario "DRV8 configuration and credential refusals" configurationRefusalProgram),
        checkIO "DRV8 mismatched-ALPN client B remains handshaking with no fabricated close information until shutdown resolves its waiter with handleClosed"
          (runScenario "DRV8 mismatched-ALPN client" mismatchedAlpnProgram),
        checkIO "DRV8 peer-rejected handshake fails the server connection with a typed connectionClosed error and exact transport-error close info"
          (runScenario "DRV8 peer transport-parameter refusal" peerTransportParameterRefusalProgram) ] }

end Refusals
end Contracts
end QuicDriverCheck
