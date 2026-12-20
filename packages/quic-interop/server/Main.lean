import QuicDriver
import QuicCrypto
import LeanIn

/-!
# `quic-interop-server`

The loopback QUIC server driven by `packages/quic-interop/interop.sh` against an independent
OpenSSL QUIC client. It starts the delivered `QuicDriver.Server` on `127.0.0.1:0` with ALPN
`h3`, real TLS 1.3 credentials from the environment, `QuicCrypto.primitives`, and the live LeanIn
clock, accepts one connection and stream, reads the exact expected client payload without waiting
for FIN, writes the exact reply and finishes the stream, then closes the connection cleanly and
prints structured evidence from the live driver observations.
-/

open QuicDriver

namespace QuicInteropServer

abbrev IOAsync := LeanIn.Task.EAsync IO.Error

private def liftIO {α : Type} (action : IO α) : IOAsync α :=
  ⟨fun k ctx => do
    try
      let value ← action
      k (.ok value) ctx
    catch error =>
      k (.error error) ctx⟩

private def captureDriver {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def mustDriver {α : Type} (label : String)
    (action : LeanIn.Task.EAsync DriverError α) : IOAsync α := do
  match ← captureDriver action with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label}: {reprStr error}")

private def ensure (message : String) (condition : Bool) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

private def hexDigit (value : Nat) : Char :=
  if value < 10 then Char.ofNat (48 + value) else Char.ofNat (87 + value)

private def hexOfBytes (bytes : Quic.Bytes) : String :=
  bytes.foldl (fun acc byte =>
    let value := byte.toNat
    (acc.push (hexDigit (value / 16))).push (hexDigit (value % 16))) ""

private def statusText : Quic.Connection.Engine.Status → String
  | .handshaking => "handshaking"
  | .established => "established"
  | .closing => "closing"
  | .closed => "closed"

private def printLine (line : String) : IOAsync Unit :=
  liftIO do
    IO.println line
    (← IO.getStdout).flush

private def requireEnv (name : String) : IO String := do
  match ← IO.getEnv name with
  | some value =>
      if value.isEmpty then
        throw (IO.userError s!"configuration: required environment variable {name} is empty")
      else
        pure value
  | none => throw (IO.userError s!"configuration: required environment variable {name} is missing")

private def requireFile (name : String) (path : String) : IO String := do
  if ← (System.FilePath.mk path).pathExists then
    pure path
  else
    throw (IO.userError s!"configuration: {name} names a missing file: {path}")

private structure Inputs where
  ca : String
  serverCert : String
  serverKey : String
  clientPayload : String
  serverReply : String

private def loadInputs : IO Inputs := do
  let ca ← requireFile "QUIC_INTEROP_CA" (← requireEnv "QUIC_INTEROP_CA")
  let serverCert ← requireFile "QUIC_INTEROP_SERVER_CERT"
    (← requireEnv "QUIC_INTEROP_SERVER_CERT")
  let serverKey ← requireFile "QUIC_INTEROP_SERVER_KEY"
    (← requireEnv "QUIC_INTEROP_SERVER_KEY")
  let clientPayload ← requireEnv "QUIC_INTEROP_CLIENT_PAYLOAD"
  let serverReply ← requireEnv "QUIC_INTEROP_SERVER_REPLY"
  pure { ca := ca, serverCert := serverCert, serverKey := serverKey,
         clientPayload := clientPayload, serverReply := serverReply }

private def varintOf (value : Nat) : Quic.Varint :=
  match Quic.Varint.ofNat? value with
  | .ok encoded => encoded
  | .error _ => ⟨0, by decide⟩

private def transportParameters (idleMs : Nat) : Quic.TransportParameters :=
  { initialSourceConnectionId := some [0x55, 0x66, 0x77, 0x88]
    maxIdleTimeout := some (varintOf idleMs)
    initialMaxData := some (varintOf 65536)
    initialMaxStreamDataBidiLocal := some (varintOf 65536)
    initialMaxStreamDataBidiRemote := some (varintOf 65536)
    initialMaxStreamDataUni := some (varintOf 65536)
    initialMaxStreamsBidi := some (varintOf 4)
    initialMaxStreamsUni := some (varintOf 4) }

private def serverEngineConfig (idleMs : Nat) : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := transportParameters idleMs
    initialDcid := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
    localInitialScid := [0x55, 0x66, 0x77, 0x88]
    originalDcid := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
    alpnProtocols := [[0x68, 0x33]] }

private def readPayload (stream : StreamHandle) (expected : Quic.Bytes) : IOAsync Quic.Bytes := do
  let mut received : Quic.Bytes := []
  let mut rounds := 0
  while received.length < expected.length && rounds < 1024 do
    rounds := rounds + 1
    let remaining := expected.length - received.length
    let result ← mustDriver "payload read" (StreamHandle.read stream remaining)
    match result with
    | .data chunk fin =>
        if received.length + chunk.length > expected.length then
          throw (IO.userError
            s!"payload read: over-length data: expected {expected.length} bytes, received {received.length + chunk.length}")
        let expectedChunk := (expected.drop received.length).take chunk.length
        if chunk != expectedChunk then
          throw (IO.userError
            s!"payload read: payload mismatch at offset {received.length}: expected {hexOfBytes expectedChunk}, observed {hexOfBytes chunk}")
        received := received ++ chunk
        if fin && received.length < expected.length then
          throw (IO.userError
            s!"payload read: premature FIN after {received.length} of {expected.length} bytes")
    | .reset code =>
        throw (IO.userError s!"payload read: stream reset by peer with code {code}")
    | .stopped code =>
        throw (IO.userError s!"payload read: peer stopped sending with code {code}")
  if received.length != expected.length then
    throw (IO.userError
      s!"payload read: exhausted {rounds} read rounds after {received.length} of {expected.length} bytes")
  pure received

private def runServer (inputs : Inputs) : IOAsync Unit := do
  let clock ← liftIO do
    let hooks ← LeanIn.Runtime.Hooks.new
    pure (LeanIn.Runtime.Clock.live hooks)
  let config : ServerConfig :=
    { engineConfig := serverEngineConfig 5000
      crypto := QuicCrypto.primitives
      credentials :=
        { host := ""
          caFile := some inputs.ca
          serverCertFile := some inputs.serverCert
          serverKeyFile := some inputs.serverKey }
      clock := clock
      bindAddr := LeanIn.Runtime.loopback 0 }
  let server ← mustDriver "server start" (Server.start config)
  let address ← liftIO (ServerHandle.localAddr server)
  let port ←
    match address with
    | .v4 v4 =>
        let octets := v4.addr.octets
        if octets[0]! == 127 && octets[1]! == 0 && octets[2]! == 0 && octets[3]! == 1
            && v4.port.toNat > 0 then
          pure v4.port.toNat
        else
          throw (IO.userError "server start: bound address is not IPv4 loopback on a nonzero port")
    | .v6 _ =>
        throw (IO.userError "server start: bound address is not IPv4 loopback")
  printLine s!"interop-server: listening 127.0.0.1:{port}"
  let conn ← mustDriver "accept connection" (ServerHandle.acceptConnection server)
  mustDriver "wait established" (ConnectionHandle.waitEstablished conn)
  let obs ← liftIO (ConnectionHandle.observation conn)
  liftIO (ensure
    s!"established: connection is {statusText obs.status} with handshakeComplete={obs.handshakeComplete}"
    (obs.status == .established && obs.handshakeComplete))
  printLine
    (s!"interop-server: established status={statusText obs.status} handshakeComplete={obs.handshakeComplete} handshakeConfirmed={obs.handshakeConfirmed} datagramsSent={obs.datagramsSent} datagramsReceived={obs.datagramsReceived} bytesSent={obs.bytesSent} bytesReceived={obs.bytesReceived}")
  let stream ← mustDriver "accept stream" (ConnectionHandle.acceptStream conn)
  let expected := inputs.clientPayload.toUTF8.toList
  let received ← readPayload stream expected
  printLine s!"interop-server: received={hexOfBytes received}"
  let reply := inputs.serverReply.toUTF8.toList
  mustDriver "reply write" (StreamHandle.write stream reply)
  mustDriver "reply finish" (StreamHandle.finish stream)
  printLine s!"interop-server: replied={hexOfBytes reply}"
  mustDriver "close application" (ConnectionHandle.closeApplication conn 0 [])
  mustDriver "shutdown" (ConnectionHandle.shutdown conn)
  mustDriver "server close" (ServerHandle.close server)
  printLine "interop-server: done"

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

private def runHarness (inputs : Inputs) : IO UInt32 := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except String Unit))
  let runProgram : IOAsync Unit := do
    try
      runServer inputs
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
      IO.eprintln s!"interop-server: error runtime: teardown failed: {error}"
      pure 1
  | none =>
      match ← resultRef.get with
      | some (.ok ()) => pure 0
      | some (.error message) =>
          IO.eprintln s!"interop-server: error {message}"
          pure 1
      | none =>
          IO.eprintln "interop-server: error runtime: server produced no result"
          pure 1

end QuicInteropServer

def main : IO UInt32 := do
  try
    let inputs ← QuicInteropServer.loadInputs
    QuicInteropServer.runHarness inputs
  catch error =>
    IO.eprintln s!"interop-server: error {error}"
    pure 1
