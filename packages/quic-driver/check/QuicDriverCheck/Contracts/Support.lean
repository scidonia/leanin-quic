import QuicDriverCheck
import QuicDriver
import QuicCrypto
import LeanIn
import LeanIn.Net.Udp

/-!
# Shared support for the loopback connection-driver contracts

Real loopback UDP endpoints, real TLS 1.3 credentials from the environment, and an explicit
`LeanIn.Runtime.HarnessClock` for engine timer control. Each scenario runs on a LeanIn carrier
executor through `spawnCallerLane` and tears the carriers down on exit.
-/

namespace QuicDriverCheck
namespace Contracts

open QuicDriver
open QuicDriverCheck

/-- Driver scenario effects raise `IO.Error`; a typed driver failure is captured explicitly. -/
abbrev IOAsync := LeanIn.Task.EAsync IO.Error

def liftIO {α : Type} (action : IO α) : IOAsync α :=
  ⟨fun k ctx => do
    try
      let value ← action
      k (.ok value) ctx
    catch error =>
      k (.error error) ctx⟩

def captureDriver {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

def mustDriver {α : Type} (label : String)
    (action : LeanIn.Task.EAsync DriverError α) : IOAsync α := do
  match ← captureDriver action with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label}: {reprStr error}")

def spawnAsync {α : Type} (action : IOAsync α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error α)) :=
  LeanIn.Task.MonadAsync.spawn action

def awaitAsync {α : Type} (task : LeanIn.Task.Task (Except IO.Error α)) :
    IOAsync α :=
  LeanIn.Task.Async.await task

def ensure (message : String) (condition : Bool) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

def ensureEq [BEq α] [Repr α] (what : String) (expected observed : α) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError s!"{what}: expected {reprStr expected}, observed {reprStr observed}")

def bytesOf (text : String) : Quic.Bytes := text.toUTF8.toList

def varintOf (value : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? value with
  | .ok encoded => encoded
  | .error _ => ⟨0, by decide⟩

def clientScid : Quic.Bytes := [0x11, 0x22, 0x33, 0x44]

def serverScid : Quic.Bytes := [0x55, 0x66, 0x77, 0x88]

def initialDcid : Quic.Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]

def alpnProtocol : Quic.Bytes := [0x68, 0x33]

def clientTransportParameters (idleMs : Nat) : Quic.TransportParameters :=
  { initialSourceConnectionId := some clientScid
    maxIdleTimeout := some (varintOf idleMs)
    initialMaxData := some (varintOf 65536)
    initialMaxStreamDataBidiLocal := some (varintOf 65536)
    initialMaxStreamDataBidiRemote := some (varintOf 65536)
    initialMaxStreamDataUni := some (varintOf 65536)
    initialMaxStreamsBidi := some (varintOf 4)
    initialMaxStreamsUni := some (varintOf 4) }

def serverTransportParameters (idleMs : Nat) : Quic.TransportParameters :=
  { initialSourceConnectionId := some serverScid
    maxIdleTimeout := some (varintOf idleMs)
    initialMaxData := some (varintOf 65536)
    initialMaxStreamDataBidiLocal := some (varintOf 65536)
    initialMaxStreamDataBidiRemote := some (varintOf 65536)
    initialMaxStreamDataUni := some (varintOf 65536)
    initialMaxStreamsBidi := some (varintOf 4)
    initialMaxStreamsUni := some (varintOf 4) }

def clientEngineConfig (idleMs : Nat) : Quic.Connection.Engine.Config :=
  { role := .client
    localTransportParameters := clientTransportParameters idleMs
    initialDcid := initialDcid
    localInitialScid := clientScid
    originalDcid := initialDcid
    alpnProtocols := [alpnProtocol] }

def serverEngineConfig (idleMs : Nat) : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := serverTransportParameters idleMs
    initialDcid := initialDcid
    localInitialScid := serverScid
    originalDcid := initialDcid
    alpnProtocols := [alpnProtocol] }

structure CredentialFiles where
  ca : String
  serverCert : String
  serverKey : String
  clientCert : String
  clientKey : String

def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"required environment variable {name} is empty")
      else
        pure value
  | none => throw (IO.userError s!"required environment variable {name} is missing")

def requireFile (name : String) (path : String) : IO String := do
  if ← (System.FilePath.mk path).pathExists then
    pure path
  else
    throw (IO.userError s!"{name} names a missing file: {path}")

def readCredentials : IO CredentialFiles := do
  let ca ← requireFile "QUIC_DRIVER_CA" (← requireEnv "QUIC_DRIVER_CA")
  let serverCert ← requireFile "QUIC_DRIVER_SERVER_CERT" (← requireEnv "QUIC_DRIVER_SERVER_CERT")
  let serverKey ← requireFile "QUIC_DRIVER_SERVER_KEY" (← requireEnv "QUIC_DRIVER_SERVER_KEY")
  let clientCert ← requireFile "QUIC_DRIVER_CLIENT_CERT" (← requireEnv "QUIC_DRIVER_CLIENT_CERT")
  let clientKey ← requireFile "QUIC_DRIVER_CLIENT_KEY" (← requireEnv "QUIC_DRIVER_CLIENT_KEY")
  pure { ca := ca, serverCert := serverCert, serverKey := serverKey,
         clientCert := clientCert, clientKey := clientKey }

def clientCredentials (files : CredentialFiles) : TlsCredentials :=
  { host := "localhost"
    caFile := some files.ca
    clientCertFile := some files.clientCert
    clientKeyFile := some files.clientKey }

def serverCredentials (files : CredentialFiles) : TlsCredentials :=
  { host := ""
    caFile := some files.ca
    serverCertFile := some files.serverCert
    serverKeyFile := some files.serverKey }

def clientConfig (clock : LeanIn.Runtime.Clock) (files : CredentialFiles)
    (remoteAddr : Std.Net.SocketAddress) (idleMs : Nat) : ClientConfig :=
  { engineConfig := clientEngineConfig idleMs
    crypto := QuicCrypto.primitives
    credentials := clientCredentials files
    clock := clock
    remoteAddr := remoteAddr
    bindAddr := LeanIn.Runtime.loopback 0 }

/-- The default client engine configuration with a caller-chosen ALPN protocol list. -/
def clientEngineConfigWithAlpn (idleMs : Nat)
    (alpnProtocols : List Quic.Bytes) : Quic.Connection.Engine.Config :=
  { clientEngineConfig idleMs with alpnProtocols := alpnProtocols }

/-- A client configuration over `remoteAddr` whose ALPN protocol list is chosen by the caller. -/
def clientConfigWithAlpn (clock : LeanIn.Runtime.Clock) (files : CredentialFiles)
    (remoteAddr : Std.Net.SocketAddress) (idleMs : Nat)
    (alpnProtocols : List Quic.Bytes) : ClientConfig :=
  { clientConfig clock files remoteAddr idleMs with
      engineConfig := clientEngineConfigWithAlpn idleMs alpnProtocols }

def serverConfig (clock : LeanIn.Runtime.Clock) (files : CredentialFiles)
    (idleMs : Nat) : ServerConfig :=
  { engineConfig := serverEngineConfig idleMs
    crypto := QuicCrypto.primitives
    credentials := serverCredentials files
    clock := clock
    bindAddr := LeanIn.Runtime.loopback 0 }

/-- Server transport parameters with caller-chosen connection and client-initiated stream send
limits, idle timeout, and bidirectional stream count. The remaining limits stay generous so the
reverse direction is not additionally constrained. -/
def serverTransportParametersWithLimits (idleMs : Nat) (maxData : Nat)
    (maxStreamDataBidiRemote : Nat) (maxStreamsBidi : Nat) :
    Quic.TransportParameters :=
  { initialSourceConnectionId := some serverScid
    maxIdleTimeout := some (varintOf idleMs)
    initialMaxData := some (varintOf maxData)
    initialMaxStreamDataBidiLocal := some (varintOf 65536)
    initialMaxStreamDataBidiRemote := some (varintOf maxStreamDataBidiRemote)
    initialMaxStreamDataUni := some (varintOf 65536)
    initialMaxStreamsBidi := some (varintOf maxStreamsBidi)
    initialMaxStreamsUni := some (varintOf 4) }

def serverEngineConfigWithLimits (idleMs : Nat) (maxData : Nat)
    (maxStreamDataBidiRemote : Nat) (maxStreamsBidi : Nat) :
    Quic.Connection.Engine.Config :=
  { serverEngineConfig idleMs with
      localTransportParameters :=
        serverTransportParametersWithLimits idleMs maxData maxStreamDataBidiRemote
          maxStreamsBidi }

def serverConfigWithLimits (clock : LeanIn.Runtime.Clock) (files : CredentialFiles)
    (idleMs : Nat) (maxData : Nat) (maxStreamDataBidiRemote : Nat)
    (maxStreamsBidi : Nat) : ServerConfig :=
  { serverConfig clock files idleMs with
      engineConfig :=
        serverEngineConfigWithLimits idleMs maxData maxStreamDataBidiRemote maxStreamsBidi }

def addressIsLoopback (address : Std.Net.SocketAddress) : Bool :=
  match address with
  | .v4 v4 =>
      let octets := v4.addr.octets
      octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
        && v4.port.toNat != 0
  | .v6 _ => false

def closeInfoOf (source : Quic.Connection.Engine.CloseSource)
    (errorCode : Nat) (reason : Quic.Bytes)
    (frameType : Option Nat := none) : Quic.Connection.Engine.CloseInfo :=
  { errorCode := errorCode, frameType := frameType, reason := reason, source := source }

def observationOf (handle : ConnectionHandle) : IOAsync ConnectionObservation :=
  liftIO (ConnectionHandle.observation handle)

structure Pair where
  server : ServerHandle
  client : ConnectionHandle
  serverConn : ConnectionHandle
  serverAddr : Std.Net.SocketAddress
  clientAddr : Std.Net.SocketAddress

/-- Start a server and a client on loopback with real TLS 1.3 credentials, accept the client
connection, and wait for both endpoints to establish. -/
def establishPair (hc : LeanIn.Runtime.HarnessClock) (files : CredentialFiles)
    (idleMs : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "Server.start" (Server.start (serverConfig clock files idleMs))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs
  liftIO (ensure "client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

/-- Start a server configured with small send limits for client-initiated bidirectional
streams, connect a client with default generous transport parameters, and wait for both
endpoints to establish. -/
def establishPairWithServerLimits (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (idleMs : Nat) (maxData : Nat)
    (maxStreamDataBidiRemote : Nat) (maxStreamsBidi : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs maxData maxStreamDataBidiRemote
        maxStreamsBidi))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs
  liftIO (ensure "client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

/-- Wait until both endpoints report a confirmed handshake and unchanged observation counters
across several driver command turns, so no handshake or PTO traffic is still in flight. -/
partial def settleEstablished (client serverConn : ConnectionHandle) : IOAsync Unit := do
  let mut previousClient ← observationOf client
  let mut previousServer ← observationOf serverConn
  let mut stable := 0
  let mut round := 0
  while stable < 3 && round < 64 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished client)
    let _ ← captureDriver (ConnectionHandle.waitEstablished serverConn)
    let currentClient ← observationOf client
    let currentServer ← observationOf serverConn
    if currentClient == previousClient && currentServer == previousServer then
      stable := stable + 1
    else
      stable := 0
    previousClient := currentClient
    previousServer := currentServer
    round := round + 1
  let clientObs ← observationOf client
  let serverObs ← observationOf serverConn
  liftIO (ensure
    "both endpoints reached a settled confirmed established state with no traffic in flight"
    (stable >= 3 && clientObs.status == .established
      && serverObs.status == .established
      && clientObs.handshakeConfirmed && serverObs.handshakeConfirmed))

private structure Latch where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def Latch.new : IO Latch := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def Latch.signal (latch : Latch) : IO Unit := do
  latch.state.atomically do
    set true
    latch.cv.notifyAll

private def Latch.wait (latch : Latch) : IO Unit :=
  latch.state.atomicallyOnce latch.cv (pred := do return (← get)) (k := pure ())

/-- Run one scenario on a LeanIn carrier executor and return its assertion outcome. -/
def runScenario (name : String) (program : IOAsync Unit) : IO (Except String Unit) := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except String Unit))
  let runProgram : IOAsync Unit := do
    try
      program
      liftIO (resultRef.set (some (.ok ())))
    catch error =>
      liftIO (resultRef.set (some (.error (toString error))))
    liftIO done.signal
  let _ ← LeanIn.Runtime.Spawn.spawnCallerLane e runProgram
  done.wait
  let teardown ←
    try
      LeanIn.Runtime.Carriers.stop carriers
      LeanIn.Runtime.Carriers.join carriers
      pure (none : Option IO.Error)
    catch error =>
      pure (some error)
  match teardown with
  | some error =>
      pure (.error s!"{name}: runtime teardown failed: {error}")
  | none =>
      match ← resultRef.get with
      | some (.ok ()) => pure (.ok ())
      | some (.error message) => pure (.error s!"{name}: {message}")
      | none => pure (.error s!"{name}: check produced no result")

/-- Run one scenario on a LeanIn carrier executor, passing the created executor to the
scenario program. -/
def runScenarioWithExecutor (name : String)
    (program : LeanIn.Runtime.Executor 256 → IOAsync Unit) : IO (Except String Unit) := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except String Unit))
  let runProgram : IOAsync Unit := do
    try
      program e
      liftIO (resultRef.set (some (.ok ())))
    catch error =>
      liftIO (resultRef.set (some (.error (toString error))))
    liftIO done.signal
  let _ ← LeanIn.Runtime.Spawn.spawnCallerLane e runProgram
  done.wait
  let teardown ←
    try
      LeanIn.Runtime.Carriers.stop carriers
      LeanIn.Runtime.Carriers.join carriers
      pure (none : Option IO.Error)
    catch error =>
      pure (some error)
  match teardown with
  | some error =>
      pure (.error s!"{name}: runtime teardown failed: {error}")
  | none =>
      match ← resultRef.get with
      | some (.ok ()) => pure (.ok ())
      | some (.error message) => pure (.error s!"{name}: {message}")
      | none => pure (.error s!"{name}: check produced no result")

/-- Spawn one typed driver action on a chosen worker's pinned lane of the scenario executor.
Refuses loudly when the lane does not admit the item. -/
def spawnOnLane {α : Type} (e : LeanIn.Runtime.Executor 256) (worker : Nat)
    (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except DriverError α))) := do
  let cell ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except IO.Error (Except DriverError α))))
  let cancel ← liftIO LeanIn.Task.Cancel.new
  let wrapped : LeanIn.Task.Async (Except IO.Error (Except DriverError α)) :=
    ⟨fun k ctx => do
      try
        action.step (fun value ctx' => k (.ok value) ctx') ctx
      catch error =>
        k (.error error) ctx⟩
  let item := LeanIn.Task.Item.ofIndexed (some cancel)
    (LeanIn.Runtime.fired cancel e wrapped
      (fun value ctx => LeanIn.Task.settleCompleted ⟨cell, cancel⟩ ctx.resume value))
  match ← liftIO (LeanIn.Sched.Executor.tryPushPinnedRaw e worker
      (LeanIn.Task.Item.sendable item).val) with
  | .accepted => pure ⟨cell, cancel⟩
  | .refused => throw (.userError s!"spawnOnLane: worker {worker} refused the item")

/-- Spawn one typed driver action on a task whose context is ownerless (`Task.Ctx.unbound`: no
executor token, owner wake, worker identity, or owner lane) and whose result returns to the
scenario owner lane. The root item enters through the executor's shared route so any carrier can
take it; its continuations retain the ownerless context. Result delivery tries worker 0's pinned
lane; if that lane refuses admission the result is injected through the executor's shared route
instead, so a completion is not silently dropped and an admitted carrier's drain can deliver it. -/
def spawnUnpinned {α : Type} (e : LeanIn.Runtime.Executor 256)
    (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except DriverError α))) := do
  let cell ← liftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except IO.Error (Except DriverError α))))
  let cancel ← liftIO LeanIn.Task.Cancel.new
  let shared := LeanIn.Runtime.sharedPush e
  let ownerPush : LeanIn.Task.Item → BaseIO Unit := fun it => do
    match ← LeanIn.Sched.Executor.tryPushPinnedRaw e 0 (LeanIn.Task.Item.sendable it).val with
    | .accepted => pure ()
    | .refused => LeanIn.Runtime.sharedPush e it
  let rootCtx := LeanIn.Task.Ctx.unbound cancel shared
  let root := LeanIn.Task.Item.ofIndexed (some cancel) (fun _ => do
    try
      action.step
        (fun value _ctx =>
          LeanIn.Task.settleCompleted ⟨cell, cancel⟩ ownerPush (.ok value))
        rootCtx
    catch error =>
      LeanIn.Task.settleCompleted ⟨cell, cancel⟩ ownerPush (.error error))
  let _ ← liftM (shared root)
  pure ⟨cell, cancel⟩

end Contracts
end QuicDriverCheck
