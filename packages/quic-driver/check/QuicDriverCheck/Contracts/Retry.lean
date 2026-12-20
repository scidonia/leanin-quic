import QuicDriverCheck
import QuicDriverCheck.Contracts.Support
import QuicDriver
import QuicCrypto
import LeanIn
import LeanIn.Net.Udp
import Quic

/-!
# DRV10 — driver client handshake over a Retry-issuing loopback peer

A package consumer starts the real `QuicDriver.Client` against a check-local Retry-issuing
peer on loopback UDP. The peer observes the client's original Initial, sends a Retry carrying
the RFC 9001 §5.8 integrity tag over the original destination connection ID, and records the
client's next Initial outer header before driving a real server `QuicDriver.Bridge` engine
with real TLS 1.3 credentials and `QuicCrypto.primitives`. The client must emit a fresh
Initial after processing the Retry and complete the handshake against the peer that advertises
the Retry transport parameters.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Retry

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private abbrev NetAsync (α : Type) := LeanIn.Task.EAsync LeanIn.Net.Error α

private def netErrorText : LeanIn.Net.Error → String
  | .connect message => s!"connect: {message}"
  | .dns message => s!"dns: {message}"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .busy => "busy"
  | .closed => "closed"
  | .io message => s!"io: {message}"

private def liftNet {α : Type} (action : NetAsync α) : IOAsync α :=
  ⟨fun k ctx => action.step (fun result ctx' => k (match result with
    | .ok value => .ok value
    | .error error => .error (.userError s!"peer transport: {netErrorText error}")) ctx') ctx⟩

private def captureNet {α : Type} (action : NetAsync α) :
    IOAsync (Except LeanIn.Net.Error α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def retryIdleMs : Nat := 2000

private def retryScid : Quic.Bytes := [0x15, 0x16, 0x17, 0x18]

private def retryToken : Quic.Bytes := [0x74, 0x6f, 0x6b, 0x65, 0x6e]

private def retryPeerServerScid : Quic.Bytes := [0x05, 0x06, 0x07, 0x08]

/-- RFC 9001 §5.8 Retry Integrity Tag key for QUIC version 1. -/
private def fixtureRetryKey : Quic.Bytes :=
  [0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a,
   0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e]

/-- RFC 9001 §5.8 Retry Integrity Tag nonce for QUIC version 1. -/
private def fixtureRetryNonce : Quic.Bytes :=
  [0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63,
   0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb]

/-- Peer server transport parameters advertising the Retry connection IDs: the peer's Initial
source connection ID, the original destination connection ID, and the Retry source connection
ID, with idle timeout and stream/data limits matching the client configuration. -/
private def retryPeerTransportParameters : Quic.TransportParameters :=
  { initialSourceConnectionId := some retryPeerServerScid
    originalDestinationConnectionId := some initialDcid
    retrySourceConnectionId := some retryScid
    maxIdleTimeout := some (varintOf retryIdleMs)
    initialMaxData := some (varintOf 65536)
    initialMaxStreamDataBidiLocal := some (varintOf 65536)
    initialMaxStreamDataBidiRemote := some (varintOf 65536)
    initialMaxStreamDataUni := some (varintOf 65536)
    initialMaxStreamsBidi := some (varintOf 4)
    initialMaxStreamsUni := some (varintOf 4) }

/-- Peer server engine configuration for the post-Retry handshake: keys derive from the Retry
source connection ID, the original destination connection ID stays the client's original
value, and the local Initial source connection ID is the peer server's own connection ID. -/
private def retryPeerEngineConfig : Quic.Connection.Engine.Config :=
  { role := .server
    localTransportParameters := retryPeerTransportParameters
    initialDcid := retryScid
    localInitialScid := retryPeerServerScid
    originalDcid := initialDcid
    retrySourceCid := some retryScid
    alpnProtocols := [alpnProtocol] }

/-- The unmasked outer framing of a protected Initial datagram parsed without inspecting the
header-protection-masked low nibble of the first byte. -/
private structure InitialOuter where
  headerType : Option Quic.LongHeaderType
  dcid : Quic.Bytes
  scid : Quic.Bytes
  token : Quic.Bytes
  payloadLength : Nat
  deriving Repr, DecidableEq, BEq

private def parseInitialOuter (bs : Quic.Bytes) : Except Quic.CodecError InitialOuter :=
  match bs with
  | [] => .error .truncated
  | b0 :: rest0 =>
      if (b0.toNat / 128) % 2 != 1 then
        .error .invalidHeader
      else if (b0.toNat / 64) % 2 != 1 then
        .error .invalidFixedBit
      else
        let typeBits := (b0.toNat / 16) % 4
        let headerType : Option Quic.LongHeaderType :=
          match typeBits with
          | 0 => some .initial
          | 1 => some .zeroRtt
          | 2 => some .handshake
          | 3 => some .retry
          | _ => none
        match rest0 with
        | v0 :: v1 :: v2 :: v3 :: afterVer =>
            let version := v0.toNat * 16777216 + v1.toNat * 65536
              + v2.toNat * 256 + v3.toNat
            if version != 1 then
              .error .unsupportedVersion
            else
              match afterVer with
              | [] => .error .truncated
              | dlenByte :: restD =>
                  let dcidLen := dlenByte.toNat
                  if dcidLen > 20 then
                    .error .invalidCidLength
                  else
                    match Quic.splitBytesAt dcidLen restD with
                    | none => .error .truncated
                    | some (dcid, restD2) =>
                        match restD2 with
                        | [] => .error .truncated
                        | slenByte :: restS =>
                            let scidLen := slenByte.toNat
                            if scidLen > 20 then
                              .error .invalidCidLength
                            else
                              match Quic.splitBytesAt scidLen restS with
                              | none => .error .truncated
                              | some (scid, restS2) =>
                                  if headerType != some Quic.LongHeaderType.initial then
                                    .error .invalidHeader
                                  else
                                    match Quic.Varint.decode restS2 with
                                    | .error e => .error e
                                    | .ok (tokenLen, afterTokenLen) =>
                                        match Quic.splitBytesAt tokenLen.value afterTokenLen with
                                        | none => .error .truncated
                                        | some (token, afterToken) =>
                                            match Quic.Varint.decode afterToken with
                                            | .error e => .error e
                                            | .ok (lengthVar, afterLength) =>
                                                let payloadLength := lengthVar.value
                                                if payloadLength == 0 then
                                                  .error .invalidLength
                                                else
                                                  match Quic.splitBytesAt payloadLength afterLength with
                                                  | none => .error .truncated
                                                  | some _ =>
                                                      .ok
                                                        { headerType := headerType
                                                          dcid := dcid
                                                          scid := scid
                                                          token := token
                                                          payloadLength := payloadLength }
        | _ => .error .truncated

private structure BuiltRetry where
  bytes : Quic.Bytes
  noTag : Quic.Bytes
  tag : Quic.Bytes
  deriving Repr, DecidableEq, BEq

/-- Build the peer's Retry packet with its Retry Integrity Tag computed over the pseudo-packet
`[O.length] ++ O ++ retryNoTag` using the RFC 9001 §5.8 key and nonce through the real
`QuicCrypto.primitives` AEAD seal. -/
private def buildRetryPacket : IO BuiltRetry := do
  let placeholder : Quic.Bytes := List.replicate 16 0
  let header : Quic.LongHeader :=
    { headerType := .retry
      version := 1
      dcid := clientScid
      scid := retryScid
      token := retryToken
      integrityTag := placeholder
      pnLength := 0
      packetNumber := 0
      payloadLength := 0 }
  let encoded ← match Quic.encodeLongHeader header [] with
    | .ok bytes => pure bytes
    | .error error =>
        throw (IO.userError s!"peer Retry tag-less encoding refused: {reprStr error}")
  ensure "peer Retry tag-less encoding includes the 16-byte placeholder"
    (encoded.length ≥ 16)
  let noTag := encoded.take (encoded.length - 16)
  ensure "peer Retry tag-less bytes end with the placeholder"
    (encoded.drop (encoded.length - 16) = placeholder)
  let pseudo : Quic.Bytes :=
    [Quic.Varint.byteOf initialDcid.length] ++ initialDcid ++ noTag
  let tag ← match QuicCrypto.primitives.aeadSeal .aes128Gcm fixtureRetryKey
      fixtureRetryNonce pseudo [] with
    | .ok tag => pure tag
    | .error error =>
        throw (IO.userError s!"peer Retry Integrity Tag seal refused: {reprStr error}")
  ensureEq "peer Retry Integrity Tag length is 16" (16 : Nat) tag.length
  let full ← match Quic.encodeLongHeader { header with integrityTag := tag } [] with
    | .ok bytes => pure bytes
    | .error error =>
        throw (IO.userError s!"peer Retry encoding refused: {reprStr error}")
  ensure "peer Retry wire bytes carry the tag after the tag-less prefix"
    (full.length = noTag.length + 16)
  pure { bytes := full, noTag := noTag, tag := tag }

private partial def sendPeerActions (peer : LeanIn.Net.Udp.PinnedClient)
    (target : Std.Net.SocketAddress) (actions : List Quic.Connection.Engine.Action) :
    IOAsync Unit := do
  match actions with
  | [] => pure ()
  | action :: rest =>
      match action with
      | .sendDatagram payload =>
          let bytes := ByteArray.mk payload.toArray
          let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.sendTo peer bytes target)
          sendPeerActions peer target rest
      | _ => sendPeerActions peer target rest

private structure PeerRecord where
  postRetryHeader : Option InitialOuter := none
  postRetryHeaderError : Option String := none
  postRetryDatagramLength : Nat := 0
  serverStatus : Quic.Connection.Engine.Status := .handshaking
  serverHandshakeComplete : Bool := false
  serverPeerTransportParameters : Option Quic.TransportParameters := none
  serverStopError : Option String := none
  deriving Repr, DecidableEq, BEq

/-- Drive the check-local peer: receive client datagrams on its pinned endpoint, record the
outer header of the first post-Retry Initial, feed each datagram to the real server `Bridge`
engine, and send every returned `.sendDatagram` action back to the client address. The loop
stops once the server handshake is complete or the endpoint is closed during teardown. -/
private partial def peerLoop (peer : LeanIn.Net.Udp.PinnedClient)
    (clock : LeanIn.Runtime.Clock) (bridge : Bridge.Context)
    (state : Quic.Connection.Engine.State Bridge.Trace)
    (clientAddr : Std.Net.SocketAddress) (record : IO.Ref PeerRecord)
    (waitingFirst : Bool) : IOAsync Unit := do
  let controls : LeanIn.Net.Udp.RecvFromControls := { maxSize := 65536 }
  match ← captureNet (LeanIn.Net.Udp.PinnedClient.recvFromWith? peer clock controls) with
  | .ok received =>
      let bytes := received.payload.toList
      if waitingFirst then
        match parseInitialOuter bytes with
        | .error error =>
            liftIO (record.modify fun r =>
              { r with postRetryHeaderError := some (reprStr error)
                       postRetryDatagramLength := bytes.length })
        | .ok header =>
            liftIO (record.modify fun r =>
              { r with postRetryHeader := some header
                       postRetryDatagramLength := bytes.length })
      else
        pure ()
      let now ← liftIO clock.now
      match ← liftIO (Bridge.step bridge QuicCrypto.primitives now state
          (.receiveDatagram bytes)) with
      | .error error =>
          liftIO (record.modify fun r =>
            { r with serverStopError := some (reprStr error)
                     serverStatus := state.status
                     serverHandshakeComplete := state.handshakeComplete
                     serverPeerTransportParameters := state.peerTransportParameters })
      | .ok (state', actions) =>
          liftIO (record.modify fun r =>
            { r with serverStatus := state'.status
                     serverHandshakeComplete := state'.handshakeComplete
                     serverPeerTransportParameters := state'.peerTransportParameters })
          sendPeerActions peer clientAddr actions
          if state'.status == .closed ||
              (state'.status == .established && state'.handshakeComplete) then
            pure ()
          else
            peerLoop peer clock bridge state' clientAddr record false
  | .error .closed => pure ()
  | .error error =>
      liftIO (record.modify fun r =>
        { r with serverStopError := some (netErrorText error) })

/-- Verify the peer observed the client's original Initial header with its configured original
destination connection ID and client source connection ID. -/
private def assertOriginalInitialHeader (label : String) (bytes : Quic.Bytes) : IO Unit := do
  match Quic.Connection.Engine.parseProtectedLong bytes with
  | .error error =>
      throw (IO.userError s!"{label}: parseProtectedLong refused: {reprStr error}")
  | .ok header => do
      ensureEq s!"{label}: parsed header type is initial"
        Quic.LongHeaderType.initial header.headerType
      ensureEq s!"{label}: parsed header dcid equals the configured original DCID"
        initialDcid header.dcid
      ensureEq s!"{label}: parsed header scid equals the client SCID"
        clientScid header.scid

/-- One barrier-only pre-establishment command turn. The observation is checked first: if a
datagram has already been received, this turn enqueues no command and returns immediately.
While no datagram has been received the client still has zero peer `MAX_STREAMS` credit, so the
engine refuses `openStream` without mutating driver, counters, observation, or stream state. -/
private def barrierTurn (client : ConnectionHandle) : IOAsync Unit := do
  let before ← observationOf client
  if before.datagramsReceived != 0 then
    pure ()
  else
    let opened ← captureDriver (ConnectionHandle.openStream client .bidi)
    match opened with
    | .error error =>
        liftIO (ensureEq "pre-establishment barrier turn refuses openStream with streamLimitExceeded"
          (.engine (.stream .streamLimitExceeded) : DriverError) error)
    | .ok _ =>
        liftIO (throw (IO.userError
          "pre-establishment barrier turn unexpectedly opened a stream"))

/-- Poll the client observation across bounded barrier command turns until the Retry datagram
has been received, stopping as soon as the received counter advances so no barrier turn runs
after reception. -/
private partial def awaitRetryProcessed (client : ConnectionHandle)
    (before : ConnectionObservation) (fuel : Nat := 96) :
    IOAsync ConnectionObservation := do
  let mut current ← observationOf client
  let mut remaining := fuel
  while current.datagramsReceived == before.datagramsReceived && remaining > 0 do
    barrierTurn client
    current ← observationOf client
    remaining := remaining - 1
  pure current

/-- Settle the client and peer server handshake across bounded `waitEstablished` command turns
until the client is established and confirmed, the peer server is established with a completed
handshake, and both observations stay unchanged across three consecutive turns. -/
private partial def settleHandshake (client : ConnectionHandle)
    (record : IO.Ref PeerRecord) (fuel : Nat := 96) :
    IOAsync (Nat × ConnectionObservation × PeerRecord) := do
  let mut previousClient ← observationOf client
  let mut previousRecord ← liftIO record.get
  let mut stable := 0
  let mut rounds := 0
  while stable < 3 && rounds < fuel do
    let _ ← mustDriver "handshake settlement waitEstablished command turn"
      (ConnectionHandle.waitEstablished client)
    let currentClient ← observationOf client
    let currentRecord ← liftIO record.get
    let settled :=
      currentClient == previousClient
        && currentClient.status == .established
        && currentClient.handshakeConfirmed
        && currentRecord == previousRecord
        && currentRecord.serverStatus == .established
        && currentRecord.serverHandshakeComplete
    if settled then
      stable := stable + 1
    else
      stable := 0
    previousClient := currentClient
    previousRecord := currentRecord
    rounds := rounds + 1
  pure (stable, previousClient, previousRecord)

private structure CleanupOutcome where
  peerCloseOk : Bool := false
  peerCloseError : Option String := none
  peerTaskError : Option String := none
  clientShutdown : Except DriverError Unit := .ok ()
  waitEstablished : Option (Except DriverError Unit) := none
  pendingTimers : Nat := 0
  deriving Repr

private structure Fixture where
  hc : LeanIn.Runtime.HarnessClock
  peerClient : LeanIn.Net.Udp.PinnedClient
  peerBridge : Bridge.Context
  client : ConnectionHandle
  peerTaskRef : IO.Ref (Option (LeanIn.Task.Task (Except IO.Error Unit)))
  waitTaskRef : IO.Ref (Option (LeanIn.Task.Task (Except IO.Error (Except DriverError Unit))))

private def awaitPeerTask (f : Fixture) : IOAsync (Option String) := do
  match ← f.peerTaskRef.get with
  | none => pure none
  | some task =>
      try
        let _ ← awaitAsync task
        pure none
      catch error =>
        pure (some (toString error))

private def cleanupFixture (f : Fixture) : IOAsync CleanupOutcome := do
  let closeResult ← captureNet (LeanIn.Net.Udp.PinnedClient.close f.peerClient)
  let peerTaskError ← awaitPeerTask f
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown f.client)
  let waitEstablished ← match ← f.waitTaskRef.get with
    | none => pure (none : Option (Except DriverError Unit))
    | some task => pure (some (← awaitAsync task))
  liftIO (Bridge.freeSession f.peerBridge)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending f.hc)
  let (peerCloseOk, peerCloseError) :=
    match closeResult with
    | .ok () => (true, none)
    | .error error => (false, some (netErrorText error))
  pure
    { peerCloseOk := peerCloseOk
      peerCloseError := peerCloseError
      peerTaskError := peerTaskError
      clientShutdown := clientShutdown
      waitEstablished := waitEstablished
      pendingTimers := pending }

private def withCleanup (f : Fixture) (body : IOAsync Unit) : IOAsync CleanupOutcome := do
  let failure ← try
      body
      pure (none : Option String)
    catch error =>
      pure (some (toString error))
  let outcome ← cleanupFixture f
  match failure with
  | some message => throw (.userError message)
  | none => pure outcome

private def retryProgram : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let files ← liftIO readCredentials
  let peerClient ← liftNet
    (LeanIn.Net.Udp.PinnedClient.«open» (LeanIn.Runtime.loopback 0))
  let peerAddr ← liftIO (LeanIn.Net.Udp.PinnedClient.localAddr peerClient)
  liftIO (ensure "peer bound on IPv4 loopback with a nonzero port"
    (addressIsLoopback peerAddr))
  let peerBridge ← liftIO
    (QuicDriver.Bridge.Context.new retryPeerEngineConfig (serverCredentials files))
  let created ← liftIO (QuicDriver.Bridge.create peerBridge QuicCrypto.primitives)
  let (peerInitState, peerInitActions) ← match created with
    | .ok result => pure result
    | .error error =>
        let _ ← captureNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
        liftIO (throw (IO.userError s!"peer server Bridge.create refused: {reprStr error}"))
  let config := clientConfig clock files peerAddr retryIdleMs
  liftIO (ensure "client configured remoteAddr equals the peer bound address"
    (decide (config.remoteAddr = peerAddr)))
  let clientStart ← captureDriver (Client.start config)
  let client ← match clientStart with
    | .ok handle => pure handle
    | .error error =>
        let _ ← captureNet (LeanIn.Net.Udp.PinnedClient.close peerClient)
        liftIO (QuicDriver.Bridge.freeSession peerBridge)
        liftIO (throw (IO.userError s!"Client.start refused: {reprStr error}"))
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  liftIO (ensure "client bound on IPv4 loopback with a nonzero port"
    (addressIsLoopback clientAddr))
  let peerRecord ← liftIO (IO.mkRef ({} : PeerRecord))
  let peerTaskRef ← liftIO
    (IO.mkRef (none : Option (LeanIn.Task.Task (Except IO.Error Unit))))
  let waitTaskRef ← liftIO
    (IO.mkRef (none : Option
      (LeanIn.Task.Task (Except IO.Error (Except DriverError Unit)))))
  let fixture : Fixture :=
    { hc := hc
      peerClient := peerClient
      peerBridge := peerBridge
      client := client
      peerTaskRef := peerTaskRef
      waitTaskRef := waitTaskRef }
  let cleaned ← withCleanup fixture do
    liftIO (do
      ensure "Retry SCID differs from the original DCID" (retryScid != initialDcid)
      ensure "Retry SCID differs from the client SCID" (retryScid != clientScid)
      ensure "Retry token is non-empty" (!retryToken.isEmpty)
      ensure "peer server SCID differs from the original DCID"
        (retryPeerServerScid != initialDcid)
      ensure "peer server SCID differs from the client SCID"
        (retryPeerServerScid != clientScid)
      ensure "peer server SCID differs from the Retry SCID"
        (retryPeerServerScid != retryScid))
    let controls : LeanIn.Net.Udp.RecvFromControls := { maxSize := 65536 }
    let firstReceived ← liftNet
      (LeanIn.Net.Udp.PinnedClient.recvFromWith? peerClient clock controls)
    let firstBytes := firstReceived.payload.toList
    liftIO (assertOriginalInitialHeader "peer observed original client Initial" firstBytes)
    liftIO (ensure "peer observed client source address equals the client localAddr"
      (decide (firstReceived.source = clientAddr)))
    let beforeRetry ← observationOf client
    liftIO (do
      ensure "before Retry the client sent at least its initial flight"
        (beforeRetry.datagramsSent ≥ 1)
      ensureEq "before Retry the client received no datagram"
        (0 : Nat) beforeRetry.datagramsReceived
      ensureEq "before Retry the client is handshaking"
        Quic.Connection.Engine.Status.handshaking beforeRetry.status
      ensureEq "before Retry the client handshakeComplete is false"
        false beforeRetry.handshakeComplete
      ensureEq "before Retry the client closeInfo is none"
        (none : Option Quic.Connection.Engine.CloseInfo) beforeRetry.closeInfo)
    let builtRetry ← liftIO buildRetryPacket
    liftIO (do
      match Quic.decodeLongHeader builtRetry.bytes with
      | .error error =>
          throw (IO.userError s!"built Retry fails decodeLongHeader: {reprStr error}")
      | .ok (header, _, _) => do
          ensureEq "built Retry header type is retry"
            Quic.LongHeaderType.retry header.headerType
          ensureEq "built Retry version is 1" (1 : Nat) header.version
          ensureEq "built Retry dcid equals the client SCID"
            clientScid header.dcid
          ensureEq "built Retry scid equals the Retry SCID"
            retryScid header.scid
          ensureEq "built Retry token equals the chosen token"
            retryToken header.token
          ensureEq "built Retry integrity tag length is 16"
            (16 : Nat) header.integrityTag.length
          ensureEq "built Retry integrity tag equals the computed tag"
            builtRetry.tag header.integrityTag)
    let _ ← liftNet (LeanIn.Net.Udp.PinnedClient.sendTo peerClient
      (ByteArray.mk builtRetry.bytes.toArray) firstReceived.source)
    let afterRetry ← awaitRetryProcessed client beforeRetry
    liftIO (do
      ensureEq "client observation records reception of the Retry datagram"
        (beforeRetry.datagramsReceived + 1) afterRetry.datagramsReceived
      ensureEq "client remains handshaking after the Retry datagram is processed"
        Quic.Connection.Engine.Status.handshaking afterRetry.status
      ensureEq "client handshakeComplete is false after the Retry datagram is processed"
        false afterRetry.handshakeComplete
      ensureEq "client closeInfo is none after the Retry datagram is processed"
        (none : Option Quic.Connection.Engine.CloseInfo) afterRetry.closeInfo
      ensureEq "client emits the post-Retry Initial after processing the Retry"
        (beforeRetry.datagramsSent + 1) afterRetry.datagramsSent
      ensure "client bytesSent increases with the post-Retry Initial"
        (afterRetry.bytesSent > beforeRetry.bytesSent))
    sendPeerActions peerClient clientAddr peerInitActions
    let waitTask ← spawnAsync (captureDriver (ConnectionHandle.waitEstablished client))
    liftIO (waitTaskRef.set (some waitTask))
    let peerTask ← spawnAsync do
      try
        peerLoop peerClient clock peerBridge peerInitState clientAddr peerRecord true
      catch error =>
        liftIO (peerRecord.modify fun r =>
          { r with serverStopError := some s!"peer loop failed: {toString error}" })
    liftIO (peerTaskRef.set (some peerTask))
    let _ ← awaitAsync peerTask
    let (settledRounds, clientObs, peerSnap) ← settleHandshake client peerRecord
    liftIO (do
      ensure "client and peer server observations settled in an established confirmed state across three command turns"
        (settledRounds >= 3)
      ensureEq "client observation status is established"
        Quic.Connection.Engine.Status.established clientObs.status
      ensureEq "client handshakeComplete is true" true clientObs.handshakeComplete
      ensureEq "client handshakeConfirmed is true" true clientObs.handshakeConfirmed
      ensureEq "client closeInfo is none while established"
        (none : Option Quic.Connection.Engine.CloseInfo) clientObs.closeInfo
      ensure "client sent datagrams and bytes in its direction"
        (clientObs.datagramsSent > 0 && clientObs.bytesSent > 0)
      ensure "client received datagrams and bytes from the peer"
        (clientObs.datagramsReceived > 0 && clientObs.bytesReceived > 0))
    match peerSnap.postRetryHeader with
    | none =>
        let detail := peerSnap.postRetryHeaderError.getD "no post-Retry datagram was received"
        liftIO (throw (IO.userError s!"peer post-Retry Initial outer header unavailable: {detail}"))
    | some header =>
        liftIO (do
          ensureEq "peer post-Retry datagram header type is initial"
            (some Quic.LongHeaderType.initial) header.headerType
          ensureEq "peer post-Retry Initial dcid equals the adopted Retry SCID"
            retryScid header.dcid
          ensureEq "peer post-Retry Initial scid equals the client SCID"
            clientScid header.scid
          ensureEq "peer post-Retry Initial carries the Retry token"
            retryToken header.token
          ensure "peer post-Retry Initial datagram length is at least 1200"
            (peerSnap.postRetryDatagramLength ≥ 1200))
    liftIO (do
      ensureEq "peer server transport parameters advertise originalDestinationConnectionId = O"
        (some initialDcid) retryPeerTransportParameters.originalDestinationConnectionId
      ensureEq "peer server transport parameters advertise retrySourceConnectionId = R"
        (some retryScid) retryPeerTransportParameters.retrySourceConnectionId
      ensureEq "peer server Bridge state status is established"
        Quic.Connection.Engine.Status.established peerSnap.serverStatus
      ensureEq "peer server Bridge state handshakeComplete is true"
        true peerSnap.serverHandshakeComplete
      match peerSnap.serverPeerTransportParameters with
      | none => throw (IO.userError "peer server recorded no client transport parameters")
      | some clientTp => do
          ensureEq "peer server validated client initialSourceConnectionId = C"
            (some clientScid) clientTp.initialSourceConnectionId
          ensureEq "peer server saw no client originalDestinationConnectionId"
            (none : Option Quic.Bytes) clientTp.originalDestinationConnectionId
          ensureEq "peer server saw no client retrySourceConnectionId"
            (none : Option Quic.Bytes) clientTp.retrySourceConnectionId)
  liftIO (do
    ensureEq "peer endpoint close resolves .ok ()" true cleaned.peerCloseOk
    match cleaned.peerCloseError with
    | some detail =>
        throw (IO.userError s!"peer endpoint close failed: {detail}")
    | none => pure ()
    ensureEq "peer receive loop stops cleanly on endpoint close"
      (none : Option String) cleaned.peerTaskError
    ensureEq "client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) cleaned.clientShutdown
    ensureEq "client waitEstablished resolves .ok ()"
      (some (.ok ()) : Option (Except DriverError Unit)) cleaned.waitEstablished
    ensureEq "no harness timers remain after shutdown" (0 : Nat) cleaned.pendingTimers)

def group : CheckGroup :=
  { name := "contract/drv-retry1"
    cases := []
    ioCases :=
      [ checkIO "DRV10 real driver client completes the handshake over a Retry-issuing loopback peer"
          (runScenario "DRV10" retryProgram) ] }

end Retry
end Contracts
end QuicDriverCheck
