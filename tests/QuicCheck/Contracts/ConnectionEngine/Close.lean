import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for connection-engine close, anti-amplification, and idle timeout

Public-API checks through `Quic.Connection.Engine` for server anti-amplification withholding
and release, server address-validation triggering, local and peer close behavior, closing drain
and retransmission timers, and idle-timeout arming, negotiation, reset, and expiry. Raised
datagrams are built and parsed independently through the delivered wire, frame, and protection
codecs, and deterministic scripted handshake sessions keep every check independent of clocks,
sockets, and native code.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine
namespace Close

open Quic
open QuicCheck
open QuicCheck.TestCrypto
open Quic.Connection.Engine

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def vn (n : Nat) : Varint :=
  match Varint.ofNat? n with
  | .ok value => value
  | .error _ => ⟨0, by decide⟩

private def off0 : Varint := v 0 (by decide)

private def dcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
private def clientScid : Bytes := [0x01, 0x02, 0x03, 0x04]
private def serverScid : Bytes := [0x05, 0x06, 0x07, 0x08]
private def h3 : Bytes := [0x68, 0x33]

private def hello : Bytes := [0x68, 0x65, 0x6c, 0x6c, 0x6f]
private def sInit : Bytes := [0x73, 0x69, 0x01]
private def c1 : Bytes := [0x63, 0x31, 0x01]
private def c2 : Bytes := [0x63, 0x32, 0x02]
private def c3 : Bytes := [0x63, 0x33, 0x03]
private def c4 : Bytes := [0x63, 0x34, 0x04]
private def reason : Bytes := [0x62, 0x79, 0x65]
private def peerData : Bytes := [0x62, 0x6f, 0x64, 0x79]

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000
private def tClose : Time := 5_000_000
private def tHalf : Time := 500_000_000
private def deadlineOf (t : Time) : Time := t + 3_000_000_000

private def sidZero : StreamId := ⟨0, by decide⟩
private def peerSid : StreamId := ⟨1, by decide⟩

private def secretBytes (n : Nat) : Bytes := List.replicate 32 (UInt8.ofNat n)
private def hsSecretClient : Bytes := secretBytes 0x31
private def hsSecretServer : Bytes := secretBytes 0x32
private def appSecretClient : Bytes := secretBytes 0x33
private def appSecretServer : Bytes := secretBytes 0x34

private def secretEvent (phase : TlsPhase) (direction : Direction) (suite : CipherSuite)
    (secret : Bytes) : HandshakeEvent :=
  .secret { phase := phase, direction := direction, suite := suite, secret := secret }

/-! ## Scripted fake handshake session -/

private structure FakeScript where
  startReply : Except HandshakeError (List HandshakeEvent) := .ok []
  feedReplies : List (Except HandshakeError (List HandshakeEvent)) := []
  drainReply : Except HandshakeError (List HandshakeEvent) := .ok []
  abortReply : Except HandshakeError (List HandshakeEvent) := .ok []
  deriving Repr, DecidableEq, BEq

private structure FakeSession where
  config : Option HandshakeConfig := none
  fed : List (TlsPhase × Bytes) := []
  pendingFeeds : List (Except HandshakeError (List HandshakeEvent)) := []
  drainReply : Except HandshakeError (List HandshakeEvent) := .ok []
  abortReply : Except HandshakeError (List HandshakeEvent) := .ok []
  aborted : Bool := false
  deriving Repr, DecidableEq, BEq

private def fakeFeed (s : FakeSession) (phase : TlsPhase) (data : Bytes) :
    Except HandshakeError (FakeSession × List HandshakeEvent) :=
  let recorded := { s with fed := s.fed ++ [(phase, data)] }
  match s.pendingFeeds with
  | reply :: rest =>
      let updated := { recorded with pendingFeeds := rest }
      match reply with
      | .ok events => .ok (updated, events)
      | .error e => .error e
  | [] => .ok (recorded, [])

private def fakeDrain (s : FakeSession) :
    Except HandshakeError (FakeSession × List HandshakeEvent) :=
  let cleared := { s with drainReply := .ok [] }
  match s.drainReply with
  | .ok events => .ok (cleared, events)
  | .error e => .error e

private def fakeAbort (s : FakeSession) :
    Except HandshakeError (FakeSession × List HandshakeEvent) :=
  let updated := { s with aborted := true }
  match s.abortReply with
  | .ok events => .ok (updated, events)
  | .error e => .error e

private def scriptedHandshake (script : FakeScript) : Quic.Handshake FakeSession where
  start := fun config =>
    match script.startReply with
    | .ok events =>
        .ok ({ config := some config
               fed := []
               pendingFeeds := script.feedReplies
               drainReply := script.drainReply
               abortReply := script.abortReply
               aborted := false }, events)
    | .error e => .error e
  feed := fakeFeed
  drain := fakeDrain
  abort := fakeAbort

/-! ## Configuration, script, and result helpers -/

private def tpIdle (ms : Nat) : TransportParameters :=
  { maxIdleTimeout := some (vn ms) }

private def baseConfig (role : Endpoint) (tp : TransportParameters := {}) : Config :=
  { role := role
    localTransportParameters := tp
    initialDcid := dcid
    localInitialScid :=
      match role with
      | .client => clientScid
      | .server => serverScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def clientTpWithIdle (ms? : Option Nat) : TransportParameters :=
  { initialSourceConnectionId := some clientScid
    maxIdleTimeout := ms?.map vn }

private def serverTpWithIdle (ms? : Option Nat) : TransportParameters :=
  { initialSourceConnectionId := some serverScid
    originalDestinationConnectionId := some dcid
    maxIdleTimeout := ms?.map vn }

private def streamTp : TransportParameters :=
  { initialSourceConnectionId := some clientScid
    initialMaxData := some (v 10000 (by decide))
    initialMaxStreamsBidi := some (v 4 (by decide))
    initialMaxStreamDataBidiLocal := some (v 1000 (by decide))
    initialMaxStreamDataBidiRemote := some (v 1000 (by decide))
    initialMaxStreamDataUni := some (v 1000 (by decide)) }

private def encodeTp? (tp : TransportParameters) : Option Bytes :=
  match encodeTransportParameters tp with
  | .ok bytes => some bytes
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) : HandshakeEvent :=
  HandshakeEvent.complete
    { peerTransportParameters := encodeTp? peerTp
      selectedAlpn := some h3 }

private def clientSecretScript : FakeScript :=
  { startReply := .ok
      [ secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
      , secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
      , secretEvent .application .client .aes128GcmSha256 appSecretClient
      , secretEvent .application .server .aes128GcmSha256 appSecretServer ] }

private def clientAppSendScript : FakeScript :=
  { startReply := .ok
      [ secretEvent .application .client .aes128GcmSha256 appSecretClient ] }

private def peerReceiveScript : FakeScript :=
  { startReply := .ok
      [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
      , secretEvent .application .server .aes128GcmSha256 appSecretServer ] }

private def peerReceiveAndSendScript : FakeScript :=
  { startReply := .ok
      [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
      , secretEvent .application .server .aes128GcmSha256 appSecretServer
      , secretEvent .application .client .aes128GcmSha256 appSecretClient ] }

private def serverCompletionScript (peerTp : TransportParameters) : FakeScript :=
  { startReply := .ok []
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
          , secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , completeEvent peerTp ] ] }

private def emptyScript : FakeScript := { startReply := .ok [] }

private def abortError : HandshakeError := .keyUpdate

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok value => some value
  | .error _ => none

private def createResult (cfg : Config) (script : FakeScript) :
    Except ConnectionError (State FakeSession × List Action) :=
  create cfg testPrimitives (scriptedHandshake script)

private def resultState? (r : Except ConnectionError (State FakeSession × List Action)) :
    Option (State FakeSession) :=
  match r with
  | .ok (st, _) => some st
  | .error _ => none

private def resultActions? (r : Except ConnectionError (State FakeSession × List Action)) :
    Option (List Action) :=
  match r with
  | .ok (_, actions) => some actions
  | .error _ => none

private def actionsResultOf (r : Except ConnectionError (State FakeSession × List Action)) :
    Except ConnectionError (List Action) :=
  match r with
  | .ok (_, actions) => .ok actions
  | .error e => .error e

private def okFlag (r : Except ConnectionError (State FakeSession × List Action)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

private def createState? (cfg : Config) (script : FakeScript) : Option (State FakeSession) :=
  resultState? (createResult cfg script)

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def fieldOfResult? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (f : State FakeSession → α) : Option α :=
  (res?.bind resultState?).map f

private def stepResult (st : State FakeSession) (script : FakeScript) (now : Time)
    (event : Event) : Except ConnectionError (State FakeSession × List Action) :=
  step testPrimitives (scriptedHandshake script) now st event

private def stepOn? (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (event : Event) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  st?.map (fun st => stepResult st script now event)

private def receiveOn? (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (raw? : Option Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, raw? with
  | some st, some bs => some (stepResult st script now (.receiveDatagram bs))
  | _, _ => none

private def resultOfOption? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option
    (Except ConnectionError (State FakeSession × List Action)) :=
  r?

private def actionsOf? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option (List Action) :=
  r?.bind resultActions?

private def stateOf? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option (State FakeSession) :=
  r?.bind resultState?

private def errorOf? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option ConnectionError :=
  r?.bind (fun r =>
    match r with
    | .ok _ => none
    | .error e => some e)

private def sessionOf? (st? : Option (State FakeSession)) : Option FakeSession :=
  st?.bind (fun st => st.session)

private def abortedOf? (st? : Option (State FakeSession)) : Option Bool :=
  (sessionOf? st?).map (fun s => s.aborted)

private def sendDatagrams (actions : List Action) : List Bytes :=
  actions.filterMap fun
    | .sendDatagram d => some d
    | _ => none

private def allSendDatagrams (actions : List Action) : Bool :=
  actions.all fun
    | .sendDatagram _ => true
    | _ => false

private def nth? {α : Type} (xs : List α) (n : Nat) : Option α :=
  match n, xs with
  | 0, x :: _ => some x
  | n + 1, _ :: rest => nth? rest n
  | _, [] => none

private def datagramAt? (actions? : Option (List Action)) (i : Nat) : Option Bytes :=
  actions?.bind (fun actions => nth? (sendDatagrams actions) i)

private def datagramAndClose? : List Action → Option (Bytes × CloseInfo)
  | [.sendDatagram d, .connectionClosed info] => some (d, info)
  | _ => none

private def datagramAndTimer? : List Action → Option (Bytes × Time)
  | [.sendDatagram d, .armTimer t] => some (d, t)
  | _ => none

private def timerOnly? : List Action → Option Time
  | [.armTimer t] => some t
  | _ => none

private def dataAndClose? (actions? : Option (List Action)) : Option (Bytes × CloseInfo) :=
  actions?.bind datagramAndClose?

private def dataAndTimer? (actions? : Option (List Action)) : Option (Bytes × Time) :=
  actions?.bind datagramAndTimer?

private def timerOnlyOf? (actions? : Option (List Action)) : Option Time :=
  actions?.bind timerOnly?

private def closeOnly? : List Action → Option CloseInfo
  | [.connectionClosed info] => some info
  | _ => none

private def actionsOfAction (r : Except ConnectionError (State FakeSession × List Action)) :
    Option CloseInfo :=
  match r with
  | .ok (_, acts) => closeOnly? acts
  | .error _ => none

private def assembleOk? (r? : Option (Except ConnectionError (State FakeSession × Bytes))) :
    Option (State FakeSession × Bytes) :=
  r?.bind (fun r =>
    match r with
    | .ok p => some p
    | .error _ => none)

private def assembleErrorOf? (r? : Option (Except ConnectionError (State FakeSession × Bytes))) :
    Option ConnectionError :=
  r?.bind (fun r =>
    match r with
    | .ok _ => none
    | .error e => some e)

private def actionsEmptyFlag (r : Except ConnectionError (State FakeSession × List Action)) :
    Option Bool :=
  match r with
  | .ok (_, actions) => some (actions == [])
  | .error _ => none

private def singleActionFlag (r : Except ConnectionError (State FakeSession × List Action)) :
    Option Bool :=
  match r with
  | .ok (_, actions) => some (actions.length == 1)
  | .error _ => none

private def activeDcidLen (st? : Option (State FakeSession)) : Nat :=
  match st? with
  | some st => st.activeDcid.length
  | none => 0

private def withPeerFlagsOff (st : State FakeSession) : State FakeSession :=
  let upd (sp : PacketSpace) : PacketSpace :=
    { sp with recovery := { sp.recovery with peerCompletedAddressValidation := false } }
  { st with
      initialSpace := upd st.initialSpace
      handshakeSpace := upd st.handshakeSpace
      applicationSpace := upd st.applicationSpace }

private def idleInfoValue : CloseInfo :=
  { errorCode := 0, frameType := none, reason := [], source := .idleTimeout }

private def localInfo (code : Nat) (why : Bytes) : CloseInfo :=
  { errorCode := code, frameType := none, reason := why, source := .local }

private def peerTransportInfo (code frameType : Nat) (why : Bytes) : CloseInfo :=
  { errorCode := code, frameType := some frameType, reason := why, source := .peer }

private def peerAppInfo (code : Nat) (why : Bytes) : CloseInfo :=
  { errorCode := code, frameType := none, reason := why, source := .peer }

private def allPeerCompleted (st : State FakeSession) : Bool :=
  st.initialSpace.recovery.peerCompletedAddressValidation
    && st.handshakeSpace.recovery.peerCompletedAddressValidation
    && st.applicationSpace.recovery.peerCompletedAddressValidation

private def allRetransmitEmpty (st : State FakeSession) : Bool :=
  st.initialSpace.retransmitFrames.isEmpty
    && st.handshakeSpace.retransmitFrames.isEmpty
    && st.applicationSpace.retransmitFrames.isEmpty

/-! ## Independent codecs and raw peer datagrams -/

private def encodeFrameListAux : List Frame → Option Bytes
  | [] => some []
  | frame :: rest =>
      match exceptOk? (encodeFrame frame) with
      | none => none
      | some head =>
          match encodeFrameListAux rest with
          | none => none
          | some tail => some (head ++ tail)

private def encodeFrameList (frames : List Frame) : Option Bytes :=
  encodeFrameListAux frames

private def decodeAllFramesAux : Nat → Bytes → Option (List Frame)
  | 0, bs => if bs = [] then some [] else none
  | fuel + 1, bs =>
      if bs = [] then some []
      else
        match decodeFrame bs with
        | .error _ => none
        | .ok (frame, rest) =>
            match decodeAllFramesAux fuel rest with
            | none => none
            | some frames => some (frame :: frames)

private def decodeAllFrames (bs : Bytes) : Option (List Frame) :=
  decodeAllFramesAux (bs.length + 1) bs

private structure ParsedLong where
  header : LongHeader
  fullPn : Nat
  plaintext : Bytes
  frames : List Frame
  rest : Bytes
  deriving Repr, DecidableEq, BEq

private structure ParsedShort where
  header : ShortHeader
  fullPn : Nat
  plaintext : Bytes
  frames : List Frame
  deriving Repr, DecidableEq, BEq

private def longLayout (bs : Bytes) : Option (Nat × Nat) :=
  match bs with
  | [] => none
  | b0 :: _ =>
      if (b0.toNat / 128) % 2 != 1 then none
      else
        match bs.drop 5 with
        | [] => none
        | dlenByte :: restD =>
            let dcidLen := dlenByte.toNat
            match splitBytesAt dcidLen restD with
            | none => none
            | some (_, restD2) =>
                match restD2 with
                | [] => none
                | slenByte :: restS =>
                    let scidLen := slenByte.toNat
                    match splitBytesAt scidLen restS with
                    | none => none
                    | some (_, restS2) =>
                        let typeBits := (b0.toNat / 16) % 4
                        let afterCids : Option Bytes :=
                          if typeBits == 0 then
                            match Varint.decode restS2 with
                            | .error _ => none
                            | .ok (tokLen, afterLen) =>
                                match splitBytesAt tokLen.value afterLen with
                                | none => none
                                | some (_, afterTok) => some afterTok
                          else some restS2
                        match afterCids with
                        | none => none
                        | some afterToken =>
                            match Varint.decode afterToken with
                            | .error _ => none
                            | .ok (lenVar, afterLength) =>
                                let pnOffset := bs.length - afterLength.length
                                some (pnOffset, pnOffset + lenVar.value)

private def parseLong? (prim : CryptoPrimitives) (keys : PacketKeys) (largest : Nat)
    (bs : Bytes) : Option ParsedLong :=
  match longLayout bs with
  | none => none
  | some (pnOffset, packetEnd) =>
      let packetBytes := bs.take packetEnd
      let rest := bs.drop packetEnd
      match removeHeaderProtection prim keys pnOffset packetBytes with
      | .error _ => none
      | .ok unmasked =>
          match decodeLongHeader unmasked with
          | .error _ => none
          | .ok (h, body, _) =>
              let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
              let aad := unmasked.take (unmasked.length - body.length)
              match openPayload prim keys fullPn aad body with
              | .error _ => none
              | .ok plaintext =>
                  match decodeAllFrames plaintext with
                  | none => none
                  | some frames =>
                      some { header := h
                             fullPn := fullPn
                             plaintext := plaintext
                             frames := frames
                             rest := rest }

private def parseShort? (prim : CryptoPrimitives) (keys : PacketKeys)
    (dcidLen largest : Nat) (bs : Bytes) : Option ParsedShort :=
  let pnOffset := 1 + dcidLen
  match removeHeaderProtection prim keys pnOffset bs with
  | .error _ => none
  | .ok unmasked =>
      match decodeShortHeader dcidLen unmasked with
      | .error _ => none
      | .ok (h, payload) =>
          let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
          let headerLen := 1 + dcidLen + h.pnLength
          let aad := unmasked.take headerLen
          match openPayload prim keys fullPn aad payload with
          | .error _ => none
          | .ok plaintext =>
              match decodeAllFrames plaintext with
              | none => none
              | some frames =>
                  some { header := h
                         fullPn := fullPn
                         plaintext := plaintext
                         frames := frames }

private def dummyKeys : PacketKeys :=
  { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }

private def derivedKeys? (alg : AeadAlgorithm) (secret : Bytes) : Option PacketKeys :=
  exceptOk? (derivePacketKeys testPrimitives alg secret)

private def derivedKeys (alg : AeadAlgorithm) (secret : Bytes) : PacketKeys :=
  (derivedKeys? alg secret).getD dummyKeys

private def initialKeys? (dir : Direction) : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid dir)

private def initialClientKeys : PacketKeys := (initialKeys? .client).getD dummyKeys
private def initialServerKeys : PacketKeys := (initialKeys? .server).getD dummyKeys

private def rawLongOnce? (prim : CryptoPrimitives) (keys : PacketKeys)
    (headerType : LongHeaderType) (dcid scid : Bytes) (fullPn : Nat)
    (data : Bytes) (extra : Nat) : Option Bytes :=
  let pnLength := packetNumberLength fullPn none
  let plaintext := data ++ List.replicate extra (0 : UInt8)
  let tagLength := keys.algorithm.tagLength
  let ciphertextLen := plaintext.length + tagLength
  let header : LongHeader :=
    { headerType := headerType
      version := 1
      dcid := dcid
      scid := scid
      token := []
      integrityTag := []
      pnLength := pnLength
      packetNumber := encodePacketNumber fullPn pnLength
      payloadLength := pnLength + ciphertextLen }
  match encodeLongHeader header (List.replicate ciphertextLen (0 : UInt8)) with
  | .error _ => none
  | .ok encoded =>
      let aad := encoded.take (encoded.length - ciphertextLen)
      match sealWithSendState prim (PacketSendState.init keys) fullPn aad plaintext with
      | .error _ => none
      | .ok (ciphertext, _) =>
          if ciphertext.length ≠ ciphertextLen then none
          else
            let pnOffset := aad.length - pnLength
            exceptOk? (applyHeaderProtection prim keys pnOffset (aad ++ ciphertext))

private def rawLongSearch? (prim : CryptoPrimitives) (keys : PacketKeys)
    (headerType : LongHeaderType) (dcid scid : Bytes) (fullPn minLength : Nat)
    (data : Bytes) : Nat → Nat → Option Bytes
  | 0, _ => none
  | fuel + 1, extra =>
      match rawLongOnce? prim keys headerType dcid scid fullPn data extra with
      | none => none
      | some pkt =>
          if minLength ≤ pkt.length then some pkt
          else rawLongSearch? prim keys headerType dcid scid fullPn minLength data fuel (extra + 1)

private def rawLongPacket? (prim : CryptoPrimitives) (keys : PacketKeys)
    (headerType : LongHeaderType) (dcid scid : Bytes) (fullPn minLength : Nat)
    (frames : List Frame) : Option Bytes :=
  match encodeFrameList frames with
  | none => none
  | some data =>
      let pnLength := packetNumberLength fullPn none
      let tagLength := keys.algorithm.tagLength
      let need :=
        if data.length + pnLength + tagLength < 20 then
          20 - data.length - pnLength - tagLength
        else 0
      rawLongSearch? prim keys headerType dcid scid fullPn minLength data 1300 need

private def rawInitial? (keys : PacketKeys) (dcid scid : Bytes) (fullPn : Nat)
    (frames : List Frame) : Option Bytes :=
  rawLongPacket? testPrimitives keys .initial dcid scid fullPn 1200 frames

private def rawInitialShort? (keys : PacketKeys) (dcid scid : Bytes) (fullPn : Nat)
    (frames : List Frame) : Option Bytes :=
  rawLongPacket? testPrimitives keys .initial dcid scid fullPn 0 frames

private def rawHandshake? (keys : PacketKeys) (dcid scid : Bytes) (fullPn : Nat)
    (frames : List Frame) : Option Bytes :=
  rawLongPacket? testPrimitives keys .handshake dcid scid fullPn 0 frames

private def rawShortPacket? (prim : CryptoPrimitives) (keys : PacketKeys) (dcid : Bytes)
    (fullPn : Nat) (frames : List Frame) : Option Bytes :=
  match encodeFrameList frames with
  | none => none
  | some data =>
      let pnLength := packetNumberLength fullPn none
      let tagLength := keys.algorithm.tagLength
      let minPlain :=
        if pnLength + tagLength < 20 then 20 - pnLength - tagLength else 0
      let extra := if data.length < minPlain then minPlain - data.length else 0
      let plaintext := data ++ List.replicate extra (0 : UInt8)
      let ciphertextLen := plaintext.length + tagLength
      let header : ShortHeader :=
        { dcid := dcid
          spin := false
          keyPhase := false
          pnLength := pnLength
          packetNumber := encodePacketNumber fullPn pnLength }
      match encodeShortHeader header (List.replicate ciphertextLen (0 : UInt8)) with
      | .error _ => none
      | .ok encoded =>
          let aad := encoded.take (encoded.length - ciphertextLen)
          match sealWithSendState prim (PacketSendState.init keys) fullPn aad plaintext with
          | .error _ => none
          | .ok (ciphertext, _) =>
              if ciphertext.length ≠ ciphertextLen then none
              else
                let pnOffset := 1 + dcid.length
                exceptOk? (applyHeaderProtection prim keys pnOffset (aad ++ ciphertext))

private def rawShort (keys : PacketKeys) (dcid : Bytes) (fullPn : Nat)
    (frames : List Frame) : Option Bytes :=
  rawShortPacket? testPrimitives keys dcid fullPn frames

private def parseLongFrom? (keys? : Option PacketKeys) (largest : Nat)
    (bs? : Option Bytes) : Option ParsedLong :=
  match keys?, bs? with
  | some keys, some bs => parseLong? testPrimitives keys largest bs
  | _, _ => none

private def parseShortFrom? (keys? : Option PacketKeys) (dcidLen largest : Nat)
    (bs? : Option Bytes) : Option ParsedShort :=
  match keys?, bs? with
  | some keys, some bs => parseShort? testPrimitives keys dcidLen largest bs
  | _, _ => none

private def paddingFramesOk (frames : List Frame) (plaintext : Bytes)
    (expectedFrames : List Frame) : Bool :=
  match encodeFrameList expectedFrames with
  | none => false
  | some encoded =>
      frames == expectedFrames ++
        List.replicate (plaintext.length - encoded.length) Frame.padding

private def plaintextPaddedOk (plaintext : Bytes) (expectedFrames : List Frame) : Bool :=
  match encodeFrameList expectedFrames with
  | none => false
  | some encoded =>
      plaintext == encoded ++
        List.replicate (plaintext.length - encoded.length) (0 : UInt8)

private def ackRangePairs? : List (Nat × Nat) → Option (List (Varint × Varint))
  | [] => some []
  | pair :: rest =>
      match Varint.ofNat? pair.1, Varint.ofNat? pair.2, ackRangePairs? rest with
      | .ok gap, .ok len, some rs => some ((gap, len) :: rs)
      | _, _, _ => none

private def ackFrameFromFields? (f : AckFrameFields) : Option Frame :=
  match Varint.ofNat? f.largestAcked, Varint.ofNat? f.ackDelayRaw,
      Varint.ofNat? f.firstAckRange, ackRangePairs? f.ranges with
  | .ok largest, .ok delay, .ok first, some ranges => some (.ack largest delay first ranges)
  | _, _, _, _ => none

private def ackFramesMatch? (st : State FakeSession) (space : PacketNumberSpace) (now : Time)
    (plaintext : Bytes) (frames : List Frame) : Bool :=
  match AckRanges.frameFields (st.packetSpace space).ack now with
  | none => false
  | some fields =>
      match ackFrameFromFields? fields with
      | none => false
      | some ackFrame =>
          plaintextPaddedOk plaintext [ackFrame] && paddingFramesOk frames plaintext [ackFrame]

/-! ## Group 1: anti-amplification -/

private def antiAmplificationCases : List CheckCase :=
  let oneScript : FakeScript :=
    { startReply := .ok [HandshakeEvent.output .plaintext sInit] }
  let serverRes := createResult (baseConfig .server) oneScript
  let serverSt? := resultState? serverRes
  let serverActs? := resultActions? serverRes
  let clientRes := createResult (baseConfig .client) oneScript
  let clientSt? := resultState? clientRes
  let clientActs? := resultActions? clientRes
  let clientD? := datagramAt? clientActs? 0
  let clientParsed := parseLongFrom? (initialKeys? .client) 0 clientD?
  let rawPad? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let relRes? :=
    match serverSt?, rawPad? with
    | some st, some bs =>
        some (stepResult st oneScript t1 (.receiveDatagram bs))
    | _, _ => none
  let relSt? := stateOf? relRes?
  let relActs? := actionsOf? relRes?
  let relD? := datagramAt? relActs? 0
  let relParsed := parseLongFrom? (initialKeys? .server) 0 relD?
  let expectedCrypto : List Frame := [Frame.crypto off0 sInit]

  let fourScript : FakeScript :=
    { startReply := .ok
        [ HandshakeEvent.output .plaintext c1
        , HandshakeEvent.output .plaintext c2
        , HandshakeEvent.output .plaintext c3
        , HandshakeEvent.output .plaintext c4 ] }
  let serverFourRes := createResult (baseConfig .server) fourScript
  let serverFourSt? := resultState? serverFourRes
  let serverFourActs? := resultActions? serverFourRes
  let clientFourRes := createResult (baseConfig .client) fourScript
  let clientFourSt? := resultState? clientFourRes
  let clientFourActs? := resultActions? clientFourRes
  let rawPad0? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let rawPad1? := rawInitial? initialClientKeys dcid clientScid 1 [Frame.padding]
  let fifo1Res? :=
    match serverFourSt?, rawPad0? with
    | some st, some bs => some (stepResult st fourScript t1 (.receiveDatagram bs))
    | _, _ => none
  let fifo1St? := stateOf? fifo1Res?
  let fifo1Acts? := actionsOf? fifo1Res?
  let fd0? := datagramAt? fifo1Acts? 0
  let fd1? := datagramAt? fifo1Acts? 1
  let fd2? := datagramAt? fifo1Acts? 2
  let fp0 := parseLongFrom? (initialKeys? .server) 0 fd0?
  let fp1 := parseLongFrom? (initialKeys? .server) 0 fd1?
  let fp2 := parseLongFrom? (initialKeys? .server) 1 fd2?
  let off0v := v 0 (by decide)
  let off1v := vn c1.length
  let off12v := vn (c1.length + c2.length)
  let off123v := vn (c1.length + c2.length + c3.length)
  let fifo2Res? :=
    match fifo1St?, rawPad1? with
    | some st, some bs => some (stepResult st fourScript t2 (.receiveDatagram bs))
    | _, _ => none
  let fifo2St? := stateOf? fifo2Res?
  let fifo2Acts? := actionsOf? fifo2Res?
  let fd3? := datagramAt? fifo2Acts? 0
  let fp3 := parseLongFrom? (initialKeys? .server) 2 fd3?

  let hsInstallScript : FakeScript :=
    { startReply := .ok
        [ secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
        , HandshakeEvent.output .plaintext sInit ] }
  let vServerRes := createResult (baseConfig .server) hsInstallScript
  let vServerSt? := resultState? vServerRes
  let preFlagsSt? := vServerSt?.map withPeerFlagsOff
  let rawHsPing? := rawHandshake? (derivedKeys .aes128Gcm hsSecretClient)
    serverScid clientScid 0 [Frame.ping]
  let rawHsStream? := rawHandshake? (derivedKeys .aes128Gcm hsSecretClient)
    serverScid clientScid 0 [Frame.stream (v 0 (by decide)) (v 0 (by decide)) false [0x61]]
  let rawHsPad? := rawHandshake? (derivedKeys .aes128Gcm hsSecretClient)
    serverScid clientScid 0 [Frame.padding]
  let hsPingRes? := receiveOn? preFlagsSt? hsInstallScript t1 rawHsPing?
  let hsPingSt? := stateOf? hsPingRes?
  let hsPingActs? := actionsOf? hsPingRes?
  let hsPingD? := datagramAt? hsPingActs? 0
  let hsPingParsed := parseLongFrom? (initialKeys? .server) 0 hsPingD?
  let hsInvalidRes? := receiveOn? preFlagsSt? hsInstallScript t1 rawHsStream?
  let hsPadRes? := receiveOn? preFlagsSt? hsInstallScript t2 rawHsPad?
  let hsPadSt? := stateOf? hsPadRes?

  let appServerScript : FakeScript :=
    { startReply := .ok [secretEvent .application .server .aes128GcmSha256 appSecretServer] }
  let appClientScript : FakeScript :=
    { startReply := .ok [secretEvent .application .client .aes128GcmSha256 appSecretClient] }
  let appServerSt? := createState? (baseConfig .server) appServerScript
  let appClientSt? := createState? (baseConfig .client) appClientScript
  let appServerRes? := appServerSt?.map (fun st =>
    State.assembleDatagram testPrimitives st .application [Frame.ping])
  let appClientRes? := appClientSt?.map (fun st =>
    State.assembleDatagram testPrimitives st .application [Frame.ping])
  let appClientPair? := assembleOk? appClientRes?
  [ checkEq "server-create/ok" (some true) (some (okFlag serverRes))
  , checkEq "server-create/actions-empty" (.ok ([] : List Action))
      (actionsResultOf serverRes)
  , checkEq "server-create/validated-false" (some false)
      (fieldOfState? serverSt? (fun st => st.peerAddressValidated))
  , checkEq "server-create/bytes-received-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.bytesReceived))
  , checkEq "server-create/bytes-sent-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.bytesSent))
  , checkEq "server-create/budget-zero" (some 0)
      (fieldOfState? serverSt? State.antiAmplificationBudget)
  , checkEq "server-create/next-pn-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-create/send-offset-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "client-create/ok" (some true) (some (okFlag clientRes))
  , checkEq "client-create/validated-true" (some true)
      (fieldOfState? clientSt? (fun st => st.peerAddressValidated))
  , checkEq "client-create/single-send" (some true)
      (clientActs?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "client-create/datagram-length" (some 1200)
      (clientD?.map (fun bs => bs.length))
  , checkEq "client-create/header-type" (some .initial)
      (clientParsed.map (fun p => p.header.headerType))
  , checkEq "client-create/full-pn" (some 0)
      (clientParsed.map (fun p => p.fullPn))
  , checkEq "client-create/dcid" (some dcid)
      (clientParsed.map (fun p => p.header.dcid))
  , checkEq "client-create/scid" (some clientScid)
      (clientParsed.map (fun p => p.header.scid))
  , checkEq "client-create/frames" true
      (match clientParsed with
       | some p => paddingFramesOk p.frames p.plaintext expectedCrypto
       | none => false)
  , checkEq "client-create/plaintext" true
      (match clientParsed with
       | some p => plaintextPaddedOk p.plaintext expectedCrypto
       | none => false)
  , checkEq "release/ok" (some true) (relRes?.map okFlag)
  , checkEq "release/single-send" (some true)
      (relActs?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "raw-padding/length" (some 1200) (rawPad?.map (fun bs => bs.length))
  , checkEq "release/datagram-length" (some 1200) (relD?.map (fun bs => bs.length))
  , checkEq "release/header-type" (some .initial)
      (relParsed.map (fun p => p.header.headerType))
  , checkEq "release/full-pn" (some 0)
      (relParsed.map (fun p => p.fullPn))
  , checkEq "release/dcid-bound-to-active" 
      (fieldOfState? serverSt? (fun st => st.activeDcid))
      (relParsed.map (fun p => p.header.dcid))
  , checkEq "release/scid" (some serverScid)
      (relParsed.map (fun p => p.header.scid))
  , checkEq "release/frames" true
      (match relParsed with
       | some p => paddingFramesOk p.frames p.plaintext expectedCrypto
       | none => false)
  , checkEq "release/plaintext" true
      (match relParsed with
       | some p => plaintextPaddedOk p.plaintext expectedCrypto
       | none => false)
  , checkEq "release/bytes-received" (rawPad?.map (fun bs => bs.length))
      (fieldOfState? relSt? (fun st => st.bytesReceived))
  , checkEq "release/bytes-sent" (relD?.map (fun bs => bs.length))
      (fieldOfState? relSt? (fun st => st.bytesSent))
  , checkEq "release/send-offset" (some sInit.length)
      (fieldOfState? relSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "release/next-pn" (some 1)
      (fieldOfState? relSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "release/last-activity" (some t1)
      (fieldOfState? relSt? (fun st => st.lastActivity))
  , checkEq "release/budget" (some (3 * 1200 - 1200))
      (fieldOfState? relSt? State.antiAmplificationBudget)
  , checkEq "release/bound" (some true)
      (fieldOfState? relSt? (fun st => decide (st.bytesSent ≤ 3 * st.bytesReceived)))
  , checkEq "release/well-formed" (some true)
      (fieldOfState? relSt? (fun st => decide (State.WellFormed st)))

  , checkEq "fifo-create/actions-empty" (.ok ([] : List Action))
      (actionsResultOf serverFourRes)
  , checkEq "fifo-create/bytes-sent-zero" (some 0)
      (fieldOfState? serverFourSt? (fun st => st.bytesSent))
  , checkEq "fifo-create/next-pn-zero" (some 0)
      (fieldOfState? serverFourSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "fifo-create/send-offset-zero" (some 0)
      (fieldOfState? serverFourSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "fifo-create/well-formed" (some true)
      (fieldOfState? serverFourSt? (fun st => decide (State.WellFormed st)))
  , checkEq "fifo-first/ok" (some true) (fifo1Res?.map okFlag)
  , checkEq "fifo-first/three-sends" (some true)
      (fifo1Acts?.map (fun acts => acts.length == 3 && allSendDatagrams acts))
  , checkEq "fifo-first/d0-length" (some 1200) (fd0?.map (fun bs => bs.length))
  , checkEq "fifo-first/d0-full-pn" (some 0) (fp0.map (fun p => p.fullPn))
  , checkEq "fifo-first/d0-dcid-bound-to-pre-active"
      (fieldOfState? serverFourSt? (fun st => st.activeDcid))
      (fp0.map (fun p => p.header.dcid))
  , checkEq "fifo-first/d0-scid" (some serverScid)
      (fp0.map (fun p => p.header.scid))
  , checkEq "fifo-first/d0-frames" true
      (match fp0 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0v c1]
       | none => false)
  , checkEq "fifo-first/d1-full-pn" (some 1) (fp1.map (fun p => p.fullPn))
  , checkEq "fifo-first/d1-dcid-bound-to-active"
      (fieldOfState? fifo1St? (fun st => st.activeDcid))
      (fp1.map (fun p => p.header.dcid))
  , checkEq "fifo-first/d1-frames" true
      (match fp1 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off1v c2]
       | none => false)
  , checkEq "fifo-first/d2-full-pn" (some 2) (fp2.map (fun p => p.fullPn))
  , checkEq "fifo-first/d2-dcid-bound-to-active"
      (fieldOfState? fifo1St? (fun st => st.activeDcid))
      (fp2.map (fun p => p.header.dcid))
  , checkEq "fifo-first/d2-frames" true
      (match fp2 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off12v c3]
       | none => false)
  , checkEq "fifo-first/bytes-received" (some 1200)
      (fieldOfState? fifo1St? (fun st => st.bytesReceived))
  , checkEq "fifo-first/bytes-sent" (some 3600)
      (fieldOfState? fifo1St? (fun st => st.bytesSent))
  , checkEq "fifo-first/next-pn" (some 3)
      (fieldOfState? fifo1St? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "fifo-first/send-offset" (some (c1.length + c2.length + c3.length))
      (fieldOfState? fifo1St? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "fifo-first/last-activity" (some t1)
      (fieldOfState? fifo1St? (fun st => st.lastActivity))
  , checkEq "fifo-first/well-formed" (some true)
      (fieldOfState? fifo1St? (fun st => decide (State.WellFormed st)))
  , checkEq "fifo-second/ok" (some true) (fifo2Res?.map okFlag)
  , checkEq "fifo-second/single-send" (some true)
      (fifo2Acts?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "fifo-second/d3-length" (some 1200) (fd3?.map (fun bs => bs.length))
  , checkEq "fifo-second/d3-full-pn" (some 3) (fp3.map (fun p => p.fullPn))
  , checkEq "fifo-second/d3-dcid-bound-to-active"
      (fieldOfState? fifo2St? (fun st => st.activeDcid))
      (fp3.map (fun p => p.header.dcid))
  , checkEq "fifo-second/d3-frames" true
      (match fp3 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off123v c4]
       | none => false)
  , checkEq "fifo-second/bytes-received" (some 2400)
      (fieldOfState? fifo2St? (fun st => st.bytesReceived))
  , checkEq "fifo-second/bytes-sent" (some 4800)
      (fieldOfState? fifo2St? (fun st => st.bytesSent))
  , checkEq "fifo-second/next-pn" (some 4)
      (fieldOfState? fifo2St? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "fifo-second/send-offset"
      (some (c1.length + c2.length + c3.length + c4.length))
      (fieldOfState? fifo2St? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "fifo-second/last-activity" (some t2)
      (fieldOfState? fifo2St? (fun st => st.lastActivity))
  , checkEq "fifo-second/well-formed" (some true)
      (fieldOfState? fifo2St? (fun st => decide (State.WellFormed st)))
  , checkEq "client-four/ok" (some true) (some (okFlag clientFourRes))
  , checkEq "client-four/four-sends" (some true)
      (clientFourActs?.map (fun acts => acts.length == 4 && allSendDatagrams acts))
  , checkEq "client-four/bytes-sent" (some 4800)
      (fieldOfState? clientFourSt? (fun st => st.bytesSent))
  , checkEq "client-four/next-pn" (some 4)
      (fieldOfState? clientFourSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "client-four/send-offset"
      (some (c1.length + c2.length + c3.length + c4.length))
      (fieldOfState? clientFourSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "client-four/validated" (some true)
      (fieldOfState? clientFourSt? (fun st => st.peerAddressValidated))
  , checkEq "app-client/zero-budget-admitted" (some true)
      (some appClientPair?.isSome)
  , checkEq "app-client/relation" (some true)
      (appClientPair?.map (fun p =>
        p.1.bytesSent == p.2.length
          && State.antiAmplificationBudget p.1 == 0
          && p.1.peerAddressValidated
          && decide (State.WellFormed p.1)))
  , checkEq "app-client/well-formed" (some true)
      (appClientPair?.map (fun p => decide (State.WellFormed p.1)))
  , checkEq "app-server/zero-budget-refused" (some .invalidState)
      (assembleErrorOf? appServerRes?)

  , checkEq "validation-script/create-actions-empty" (.ok ([] : List Action))
      (actionsResultOf vServerRes)
  , checkEq "validation-script/handshake-receive-key"
      (some (derivedKeys? .aes128Gcm hsSecretClient))
      (fieldOfState? vServerSt? (fun st => (st.keysAt .handshake).receive))
  , checkEq "validation/ok" (some true) (hsPingRes?.map okFlag)
  , checkEq "validation/peer-validated" (some true)
      (fieldOfState? hsPingSt? (fun st => st.peerAddressValidated))
  , checkEq "validation/all-spaces-validated" (some true)
      (fieldOfState? hsPingSt? (fun st => allPeerCompleted st))
  , checkEq "validation/single-send" (some true)
      (hsPingActs?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "validation/datagram-length" (some 1200)
      (hsPingD?.map (fun bs => bs.length))
  , checkEq "validation/header-type" (some .initial)
      (hsPingParsed.map (fun p => p.header.headerType))
  , checkEq "validation/full-pn" (some 0)
      (hsPingParsed.map (fun p => p.fullPn))
  , checkEq "validation/dcid-bound-to-active"
      (fieldOfState? hsPingSt? (fun st => st.activeDcid))
      (hsPingParsed.map (fun p => p.header.dcid))
  , checkEq "validation/frames" true
      (match hsPingParsed with
       | some p => paddingFramesOk p.frames p.plaintext expectedCrypto
       | none => false)
  , checkEq "validation/bytes-received" (rawHsPing?.map (fun bs => bs.length))
      (fieldOfState? hsPingSt? (fun st => st.bytesReceived))
  , checkEq "validation/bytes-sent" (some 1200)
      (fieldOfState? hsPingSt? (fun st => st.bytesSent))
  , checkEq "validation/next-pn" (some 1)
      (fieldOfState? hsPingSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "validation/send-offset" (some sInit.length)
      (fieldOfState? hsPingSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "validation/last-activity" (some t1)
      (fieldOfState? hsPingSt? (fun st => st.lastActivity))
  , checkEq "validation/well-formed" (some true)
      (fieldOfState? hsPingSt? (fun st => decide (State.WellFormed st)))
  , checkEq "validation-invalid/error" (some (.codec .invalidFrame))
      (errorOf? hsInvalidRes?)
  , checkEq "validation-padding/ok" (some true) (hsPadRes?.map okFlag)
  , checkEq "validation-padding/peer-validated" (some true)
      (fieldOfState? hsPadSt? (fun st => st.peerAddressValidated))
  , checkEq "validation-padding/all-spaces-validated" (some true)
      (fieldOfState? hsPadSt? (fun st => allPeerCompleted st))
  , checkEq "validation-padding/well-formed" (some true)
      (fieldOfState? hsPadSt? (fun st => decide (State.WellFormed st)))
  ]

/-! ## Group 2: local close -/

private def localCloseCases : List CheckCase :=
  let preSt? := createState? (baseConfig .client (tpIdle 1000)) clientSecretScript
  let preDirtySt? := preSt?.map (fun st =>
    let dirtySpace (sp : PacketSpace) : PacketSpace :=
      { sp with retransmitFrames := [Frame.ping] }
    { st with
        pendingCrypto := [(.initial, [0x41])]
        pendingStreamActions := [.streamAccepted sidZero]
        initialSpace := dirtySpace st.initialSpace
        handshakeSpace := dirtySpace st.handshakeSpace
        applicationSpace := dirtySpace st.applicationSpace })
  let expectedInfo := localInfo 0x0a reason
  let closeRes? :=
    match preDirtySt? with
    | some st => some (stepResult st clientSecretScript tClose (.close 0x0a reason))
    | none => none
  let closeSt? := stateOf? closeRes?
  let closeActs? := actionsOf? closeRes?
  let shape? := dataAndClose? closeActs?
  let closeD? := shape?.map (fun p => p.1)
  let closeParsed := parseShortFrom? (derivedKeys? .aes128Gcm appSecretClient)
    (activeDcidLen preDirtySt?) 0 closeD?
  let expectedCloseFrame := Frame.connectionClose (v 0x0a (by decide)) (v 0 (by decide)) reason
  let closeAppRes? :=
    match preSt? with
    | some st => some (stepResult st clientSecretScript tClose
        (.closeApplication 0x1d reason))
    | none => none
  let closeAppSt? := stateOf? closeAppRes?
  let closeAppActs? := actionsOf? closeAppRes?
  let closeAppShape? := dataAndClose? closeAppActs?
  let closeAppD? := closeAppShape?.map (fun p => p.1)
  let closeAppParsed := parseShortFrom? (derivedKeys? .aes128Gcm appSecretClient)
    (activeDcidLen preSt?) 0 closeAppD?
  let expectedAppCloseFrame := Frame.connectionCloseApp (v 0x1d (by decide)) reason
  let closeAppInfo := localInfo 0x1d reason
  let freshClientSt? := createState? (baseConfig .client) emptyScript
  let freshInitRes? :=
    match freshClientSt? with
    | some st => some (stepResult st emptyScript tClose (.close 0x0a reason))
    | none => none
  let freshInitSt? := stateOf? freshInitRes?
  let freshInitActs? := actionsOf? freshInitRes?
  let freshInitShape? := dataAndClose? freshInitActs?
  let freshInitD? := freshInitShape?.map (fun p => p.1)
  let freshInitParsed := parseLongFrom? (initialKeys? .client) 0 freshInitD?
  let hsOnlyScript : FakeScript :=
    { startReply := .ok [secretEvent .handshake .client .aes128GcmSha256 hsSecretClient] }
  let hsOnlySt? := createState? (baseConfig .client) hsOnlyScript
  let hsOnlyRes? :=
    match hsOnlySt? with
    | some st => some (stepResult st hsOnlyScript tClose (.close 0x0a reason))
    | none => none
  let hsOnlyActs? := actionsOf? hsOnlyRes?
  let hsOnlyD? := datagramAt? hsOnlyActs? 0
  let hsOnlyParsed := parseLongFrom? (derivedKeys? .aes128Gcm hsSecretClient) 0 hsOnlyD?
  let freshServerSt? := createState? (baseConfig .server) emptyScript
  let freshServerAppClose? :=
    match freshServerSt? with
    | some st => some (stepResult st emptyScript tClose
        (.closeApplication 0x1d reason))
    | none => none
  let freshServerAppSt? := stateOf? freshServerAppClose?
  let freshClientAppClose? :=
    match freshClientSt? with
    | some st => some (stepResult st emptyScript tClose
        (.closeApplication 0x1d reason))
    | none => none
  let freshClientAppSt? := stateOf? freshClientAppClose?
  let serverCloseRes? :=
    match freshServerSt? with
    | some st => some (stepResult st emptyScript tClose (.close 0x0a reason))
    | none => none
  let serverCloseSt? := stateOf? serverCloseRes?
  let serverCloseActs? := actionsOf? serverCloseRes?
  let serverCloseShape? := dataAndClose? serverCloseActs?
  let serverCloseD? := serverCloseShape?.map (fun p => p.1)
  let rawClientPad? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let serverReleaseRes? := receiveOn? serverCloseSt? emptyScript (tClose + t1) rawClientPad?
  let serverReleaseSt? := stateOf? serverReleaseRes?
  let serverReleaseActs? := actionsOf? serverReleaseRes?
  let serverReleaseD? := datagramAt? serverReleaseActs? 0
  let serverReleaseParsed := parseLongFrom? (initialKeys? .server) 0 serverReleaseD?
  let overflowClose? := freshClientSt?.map (fun st =>
    stepResult st emptyScript tClose (.close (2 ^ 62) []))
  let overflowApp? := freshClientSt?.map (fun st =>
    stepResult st emptyScript tClose (.closeApplication (2 ^ 62) []))
  let failCloseScript : FakeScript :=
    { clientSecretScript with abortReply := .error abortError }
  let failCloseSt? := createState? (baseConfig .client (tpIdle 1000)) failCloseScript
  let failTransportClose? := failCloseSt?.map (fun st =>
    stepResult st failCloseScript tClose (.close 0x0a reason))
  let failAppClose? := failCloseSt?.map (fun st =>
    stepResult st failCloseScript tClose (.closeApplication 0x1d reason))
  [ checkEq "transport-app/matches" (some expectedInfo)
      (shape?.map (fun p => p.2))
  , checkEq "transport-app/ok" (some true) (closeRes?.map okFlag)
  , checkEq "transport-app/status-closing" (some .closing)
      (fieldOfState? closeSt? (fun st => st.status))
  , checkEq "transport-app/close-info" (some (some expectedInfo))
      (fieldOfState? closeSt? (fun st => st.closeInfo))
  , checkEq "transport-app/idle-deadline-cleared" (some (none : Option Time))
      (fieldOfState? closeSt? (fun st => st.idleDeadline))
  , checkEq "transport-app/pre-idle-armed" (some (some 1_000_000_000))
      (fieldOfState? preDirtySt? (fun st => st.idleDeadline))
  , checkEq "transport-app/next-deadline" (some (some (deadlineOf tClose)))
      (fieldOfState? closeSt? State.nextDeadline)
  , checkEq "transport-app/pending-crypto-cleared" (some ([] : List (EncryptionLevel × Bytes)))
      (fieldOfState? closeSt? (fun st => st.pendingCrypto))
  , checkEq "transport-app/pending-actions-cleared" (some ([] : List Action))
      (fieldOfState? closeSt? (fun st => st.pendingStreamActions))
  , checkEq "transport-app/retransmit-cleared" (some true)
      (fieldOfState? closeSt? allRetransmitEmpty)
  , checkEq "transport-app/session-aborted" (some true) (abortedOf? closeSt?)
  , checkEq "transport-app/selected-short-header" (some true)
      (closeParsed.map (fun _ => true))
  , checkEq "transport-app/dcid-bound-to-active"
      (fieldOfState? preDirtySt? (fun st => st.activeDcid))
      (closeParsed.map (fun p => p.header.dcid))
  , checkEq "transport-app/full-pn-relation"
      (fieldOfState? preDirtySt? (fun st => st.applicationSpace.nextPacketNumber))
      (closeParsed.map (fun p => p.fullPn))
  , checkEq "transport-app/frames" true
      (match closeParsed with
       | some p => paddingFramesOk p.frames p.plaintext [expectedCloseFrame]
       | none => false)
  , checkEq "transport-app/plaintext" true
      (match closeParsed with
       | some p => plaintextPaddedOk p.plaintext [expectedCloseFrame]
       | none => false)
  , checkEq "transport-app/bytes-sent" (closeD?.map (fun bs => bs.length))
      (fieldOfState? closeSt? (fun st => st.bytesSent))
  , checkEq "transport-app/app-next-pn" (some 1)
      (fieldOfState? closeSt? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "transport-app/initial-next-pn" (some 0)
      (fieldOfState? closeSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "transport-app/well-formed" (some true)
      (fieldOfState? closeSt? (fun st => decide (State.WellFormed st)))
  , checkEq "transport-initial/ok" (some true) (freshInitRes?.map okFlag)
  , checkEq "transport-initial/close-info" (some expectedInfo)
      (freshInitShape?.map (fun p => p.2))
  , checkEq "transport-initial/status-closing" (some .closing)
      (fieldOfState? freshInitSt? (fun st => st.status))
  , checkEq "transport-initial/next-deadline" (some (some (deadlineOf tClose)))
      (fieldOfState? freshInitSt? State.nextDeadline)
  , checkEq "transport-initial/datagram-length" (some 1200)
      (freshInitD?.map (fun bs => bs.length))
  , checkEq "transport-initial/header-type" (some .initial)
      (freshInitParsed.map (fun p => p.header.headerType))
  , checkEq "transport-initial/full-pn" (some 0)
      (freshInitParsed.map (fun p => p.fullPn))
  , checkEq "transport-initial/dcid-bound-to-active"
      (fieldOfState? freshClientSt? (fun st => st.activeDcid))
      (freshInitParsed.map (fun p => p.header.dcid))
  , checkEq "transport-initial/scid" (some clientScid)
      (freshInitParsed.map (fun p => p.header.scid))
  , checkEq "transport-initial/frames" true
      (match freshInitParsed with
       | some p => paddingFramesOk p.frames p.plaintext [expectedCloseFrame]
       | none => false)
  , checkEq "transport-initial/bytes-sent" (some 1200)
      (fieldOfState? freshInitSt? (fun st => st.bytesSent))
  , checkEq "transport-handshake/selected"
      (some LongHeaderType.handshake)
      (hsOnlyParsed.map (fun p => p.header.headerType))
  , checkEq "transport-handshake/frames" true
      (match hsOnlyParsed with
       | some p => paddingFramesOk p.frames p.plaintext [expectedCloseFrame]
       | none => false)
  , checkEq "app-close/matches" (some closeAppInfo)
      (closeAppShape?.map (fun p => p.2))
  , checkEq "app-close/status-closing" (some .closing)
      (fieldOfState? closeAppSt? (fun st => st.status))
  , checkEq "app-close/close-info" (some (some closeAppInfo))
      (fieldOfState? closeAppSt? (fun st => st.closeInfo))
  , checkEq "app-close/next-deadline" (some (some (deadlineOf tClose)))
      (fieldOfState? closeAppSt? State.nextDeadline)
  , checkEq "app-close/dcid-bound-to-active"
      (fieldOfState? preSt? (fun st => st.activeDcid))
      (closeAppParsed.map (fun p => p.header.dcid))
  , checkEq "app-close/full-pn-relation"
      (fieldOfState? preSt? (fun st => st.applicationSpace.nextPacketNumber))
      (closeAppParsed.map (fun p => p.fullPn))
  , checkEq "app-close/frames" true
      (match closeAppParsed with
       | some p => paddingFramesOk p.frames p.plaintext [expectedAppCloseFrame]
       | none => false)
  , checkEq "app-close/session-aborted" (some true) (abortedOf? closeAppSt?)
  , checkEq "app-close-initial/bytes-received-zero" (some 0)
      (fieldOfState? freshInitSt? (fun st => st.bytesReceived))
  , checkEq "app-close-no-key-server/actions-only-close"
      (some (some closeAppInfo))
      (freshServerAppClose?.map actionsOfAction)
  , checkEq "app-close-no-key-server/status-closing" (some .closing)
      (fieldOfState? freshServerAppSt? (fun st => st.status))
  , checkEq "app-close-no-key-server/close-info"
      (some (some closeAppInfo))
      (fieldOfState? freshServerAppSt? (fun st => st.closeInfo))
  , checkEq "app-close-no-key-server/next-deadline"
      (some (some (deadlineOf tClose)))
      (fieldOfState? freshServerAppSt? State.nextDeadline)
  , checkEq "app-close-no-key-server/bytes-sent-zero" (some 0)
      (fieldOfState? freshServerAppSt? (fun st => st.bytesSent))
  , checkEq "app-close-no-key-server/next-pn-zero" (some 0)
      (fieldOfState? freshServerAppSt?
        (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "app-close-no-key-client/actions-only-close"
      (some (some closeAppInfo))
      (freshClientAppClose?.map actionsOfAction)
  , checkEq "app-close-no-key-client/status-closing" (some .closing)
      (fieldOfState? freshClientAppSt? (fun st => st.status))
  , checkEq "app-close-no-key-client/close-info"
      (some (some closeAppInfo))
      (fieldOfState? freshClientAppSt? (fun st => st.closeInfo))
  , checkEq "app-close-no-key-client/next-deadline"
      (some (some (deadlineOf tClose)))
      (fieldOfState? freshClientAppSt? State.nextDeadline)
  , checkEq "app-close-no-key-client/bytes-sent-zero" (some 0)
      (fieldOfState? freshClientAppSt? (fun st => st.bytesSent))
  , checkEq "app-close-no-key-client/initial-next-pn-zero" (some 0)
      (fieldOfState? freshClientAppSt?
        (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-unvalidated/actions-only-close"
      (some (some expectedInfo))
      (serverCloseRes?.map actionsOfAction)
  , checkEq "server-unvalidated/bytes-sent-zero" (some 0)
      (fieldOfState? serverCloseSt? (fun st => st.bytesSent))
  , checkEq "server-unvalidated/next-pn-zero" (some 0)
      (fieldOfState? serverCloseSt?
        (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-unvalidated/status-closing" (some .closing)
      (fieldOfState? serverCloseSt? (fun st => st.status))
  , checkEq "server-unvalidated/next-deadline"
      (some (some (deadlineOf tClose)))
      (fieldOfState? serverCloseSt? State.nextDeadline)
  , checkEq "server-release/ok" (some true) (serverReleaseRes?.map okFlag)
  , checkEq "server-release/one-send"
      (some true)
      (serverReleaseActs?.map (fun acts =>
        acts.length == 1 && allSendDatagrams acts))
  , checkEq "server-release/datagram-length" (some 1200)
      (serverReleaseD?.map (fun bs => bs.length))
  , checkEq "server-release/header-type" (some .initial)
      (serverReleaseParsed.map (fun p => p.header.headerType))
  , checkEq "server-release/full-pn" (some 0)
      (serverReleaseParsed.map (fun p => p.fullPn))
  , checkEq "server-release/frames" true
      (match serverReleaseParsed with
       | some p => paddingFramesOk p.frames p.plaintext [expectedCloseFrame]
       | none => false)
  , checkEq "server-release/bytes-received" (some 1200)
      (fieldOfState? serverReleaseSt? (fun st => st.bytesReceived))
  , checkEq "server-release/bytes-sent" (some 1200)
      (fieldOfState? serverReleaseSt? (fun st => st.bytesSent))
  , checkEq "server-release/next-pn" (some 1)
      (fieldOfState? serverReleaseSt?
        (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-release/status-still-closing" (some .closing)
      (fieldOfState? serverReleaseSt? (fun st => st.status))
  , checkEq "server-release/close-info-unchanged" (some (some expectedInfo))
      (fieldOfState? serverReleaseSt? (fun st => st.closeInfo))
  , checkEq "server-release/well-formed" (some true)
      (fieldOfState? serverReleaseSt? (fun st => decide (State.WellFormed st)))
  , checkEq "overflow/close" (some (.codec .overflow))
      (errorOf? overflowClose?)
  , checkEq "overflow/close-application" (some (.codec .overflow))
      (errorOf? overflowApp?)
  , checkEq "control/valid-code-close-ok"
      (some true)
      (closeRes?.map okFlag)
  , checkEq "transport-fail-abort/error" (some (.handshake abortError))
      (errorOf? failTransportClose?)
  , checkEq "transport-fail-abort/no-state" (none : Option (State FakeSession))
      (stateOf? failTransportClose?)
  , checkEq "transport-fail-abort/no-actions" (none : Option (List Action))
      (actionsOf? failTransportClose?)
  , checkEq "app-fail-abort/error" (some (.handshake abortError))
      (errorOf? failAppClose?)
  , checkEq "app-fail-abort/no-state" (none : Option (State FakeSession))
      (stateOf? failAppClose?)
  , checkEq "app-fail-abort/no-actions" (none : Option (List Action))
      (actionsOf? failAppClose?)
  ]

/-! ## Group 3: peer close -/

private def peerCloseCases : List CheckCase :=
  let openSt? := createState? (baseConfig .client streamTp) peerReceiveScript
  let peerStreamFrame := Frame.stream (v 1 (by decide)) (v 0 (by decide)) false peerData
  let closeThenStream :=
    Frame.connectionClose (v 0x0a (by decide)) (v 0x06 (by decide)) reason
  let rawCloseStream? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [closeThenStream, peerStreamFrame]
  let rawStreamOnly? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [peerStreamFrame]
  let info := peerTransportInfo 0x0a 0x06 reason
  let closeRes? := receiveOn? openSt? peerReceiveScript t1 rawCloseStream?
  let closedSt? := stateOf? closeRes?
  let closeActs? := actionsOf? closeRes?
  let streamRes? := receiveOn? openSt? peerReceiveScript t1 rawStreamOnly?
  let streamSt? := stateOf? streamRes?

  let failPeerScript : FakeScript :=
    { peerReceiveScript with abortReply := .error abortError }
  let openFailSt? := createState? (baseConfig .client streamTp) failPeerScript
  let failPeerClose? := receiveOn? openFailSt? failPeerScript t1 rawCloseStream?

  let openBothSt? := createState? (baseConfig .client streamTp) peerReceiveAndSendScript
  let ackStreamRes? := receiveOn? openBothSt? peerReceiveAndSendScript t1 rawStreamOnly?
  let ackStreamSt? := stateOf? ackStreamRes?
  let ackActs? := actionsOf? ackStreamRes?
  let ackD? := datagramAt? ackActs? 0
  let ackParsed := parseShortFrom? (derivedKeys? .aes128Gcm appSecretClient)
    (activeDcidLen openBothSt?) 0 ackD?

  let rawInitClose? := rawInitial? initialServerKeys clientScid serverScid 0
    [.connectionClose (v 0x0b (by decide)) (v 0x05 (by decide)) reason]
  let initInfo := peerTransportInfo 0x0b 0x05 reason
  let initCloseRes? := receiveOn? openSt? peerReceiveScript t1 rawInitClose?
  let initCloseSt? := stateOf? initCloseRes?
  let rawHsClose? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer)
    clientScid serverScid 0
    [.connectionClose (v 0x0c (by decide)) (v 0x04 (by decide)) reason]
  let hsInfo := peerTransportInfo 0x0c 0x04 reason
  let hsCloseRes? := receiveOn? openSt? peerReceiveScript t1 rawHsClose?
  let hsCloseSt? := stateOf? hsCloseRes?
  let rawInitCloseApp? := rawInitial? initialServerKeys clientScid serverScid 0
    [.connectionCloseApp (v 0x1d (by decide)) reason]
  let rawHsCloseApp? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer)
    clientScid serverScid 0 [.connectionCloseApp (v 0x1d (by decide)) reason]
  let initIllegalRes? := receiveOn? openSt? peerReceiveScript t1 rawInitCloseApp?
  let hsIllegalRes? := receiveOn? openSt? peerReceiveScript t1 rawHsCloseApp?

  let rawAppClose? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [.connectionCloseApp (v 0x1d (by decide)) reason]
  let appInfo := peerAppInfo 0x1d reason
  let appCloseRes? := receiveOn? openSt? peerReceiveScript t1 rawAppClose?
  let appCloseSt? := stateOf? appCloseRes?

  let initCloseCoal? := rawInitial? initialServerKeys clientScid serverScid 0
    [.connectionClose (v 0x0d (by decide)) (v 0x05 (by decide)) reason]
  let hsPing? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer)
    clientScid serverScid 0 [Frame.ping]
  let coalClose? :=
    match initCloseCoal?, hsPing? with
    | some a, some b => some (a ++ b)
    | _, _ => none
  let coalCloseRes? := receiveOn? openSt? peerReceiveScript t1 coalClose?
  let coalCloseSt? := stateOf? coalCloseRes?
  let coalCloseActs? := actionsOf? coalCloseRes?
  let coalCloseInfo := peerTransportInfo 0x0d 0x05 reason
  let initPing? := rawInitial? initialServerKeys clientScid serverScid 0 [Frame.ping]
  let coalPing? :=
    match initPing?, hsPing? with
    | some a, some b => some (a ++ b)
    | _, _ => none
  let coalPingRes? := receiveOn? openSt? peerReceiveScript t1 coalPing?
  let coalPingSt? := stateOf? coalPingRes?
  let coalPingActs? := actionsOf? coalPingRes?

  let closedReceive? :=
    match closedSt?, rawStreamOnly? with
    | some st, some bs =>
        some (stepResult st peerReceiveScript t2 (.receiveDatagram bs))
    | _, _ => none
  let closedTimer? :=
    closedSt?.map (fun st => stepResult st peerReceiveScript t2 .timerExpired)
  let closedOpen? :=
    closedSt?.map (fun st => stepResult st peerReceiveScript t2 (.openStream .bidi))
  let closedWrite? :=
    closedSt?.map (fun st =>
      stepResult st peerReceiveScript t2 (.writeStream peerSid [] false))
  let closedClose? :=
    closedSt?.map (fun st => stepResult st peerReceiveScript t2 (.close 0 []))
  let closedCloseApp? :=
    closedSt?.map (fun st =>
      stepResult st peerReceiveScript t2 (.closeApplication 0 []))
  let closedIssue? :=
    closedSt?.map (fun st =>
      stepResult st peerReceiveScript t2 (.issueConnectionId [0x09] none))
  let closedAssemble? :=
    closedSt?.map (fun st =>
      State.assembleDatagram testPrimitives st .application [Frame.ping])
  [ checkEq "app-peername/ok" (some true) (closeRes?.map okFlag)
  , checkEq "app-close/actions-exact" (some [.connectionClosed info])
      (closeActs?)
  , checkEq "app-close/status-closed" (some .closed)
      (fieldOfState? closedSt? (fun st => st.status))
  , checkEq "app-close/close-info" (some (some info))
      (fieldOfState? closedSt? (fun st => st.closeInfo))
  , checkEq "app-close/next-deadline-none" (some (none : Option Time))
      (fieldOfState? closedSt? State.nextDeadline)
  , checkEq "app-close/post-close-stream-absent" (some false)
      (fieldOfState? closedSt? (fun st => StreamTable.hasStream st.streams peerSid))
  , checkEq "app-close/session-aborted" (some true) (abortedOf? closedSt?)
  , checkEq "app-close/bytes-received" (rawCloseStream?.map (fun bs => bs.length))
      (fieldOfState? closedSt? (fun st => st.bytesReceived))
  , checkEq "app-close/well-formed" (some true)
      (fieldOfState? closedSt? (fun st => decide (State.WellFormed st)))
  , checkEq "stream-control/ok" (some true) (streamRes?.map okFlag)
  , checkEq "stream-control/stream-present" (some true)
      (fieldOfState? streamSt? (fun st => StreamTable.hasStream st.streams peerSid))
  , checkEq "stream-control/data-available" (some peerData)
      (fieldOfState? streamSt? (fun st => State.streamDataAvailable st peerSid))
  , checkEq "stream-control/status-handshaking" (some .handshaking)
      (fieldOfState? streamSt? (fun st => st.status))
  , checkEq "stream-control/close-info-none" (some (none : Option CloseInfo))
      (fieldOfState? streamSt? (fun st => st.closeInfo))
  , checkEq "stream-control/session-not-aborted" (some false) (abortedOf? streamSt?)
  , checkEq "stream-ack/ok" (some true) (ackStreamRes?.map okFlag)
  , checkEq "stream-ack/actions-single-send" (some true)
      (ackActs?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "stream-ack/dcid"
      (fieldOfState? ackStreamSt? (fun st => st.activeDcid))
      (ackParsed.map (fun p => p.header.dcid))
  , checkEq "stream-ack/full-pn" (some 0)
      (ackParsed.map (fun p => p.fullPn))
  , checkEq "stream-ack/frames" true
      (match ackStreamSt?, ackParsed with
       | some st, some p => ackFramesMatch? st .application t1 p.plaintext p.frames
       | _, _ => false)

  , checkEq "initial-close/actions-exact" (some [.connectionClosed initInfo])
      (actionsOf? initCloseRes?)
  , checkEq "initial-close/status-closed" (some .closed)
      (fieldOfState? initCloseSt? (fun st => st.status))
  , checkEq "initial-close/close-info" (some (some initInfo))
      (fieldOfState? initCloseSt? (fun st => st.closeInfo))
  , checkEq "initial-close/next-deadline-none" (some (none : Option Time))
      (fieldOfState? initCloseSt? State.nextDeadline)
  , checkEq "handshake-close/actions-exact" (some [.connectionClosed hsInfo])
      (actionsOf? hsCloseRes?)
  , checkEq "handshake-close/status-closed" (some .closed)
      (fieldOfState? hsCloseSt? (fun st => st.status))
  , checkEq "handshake-close/close-info" (some (some hsInfo))
      (fieldOfState? hsCloseSt? (fun st => st.closeInfo))
  , checkEq "handshake-close/next-deadline-none" (some (none : Option Time))
      (fieldOfState? hsCloseSt? State.nextDeadline)
  , checkEq "initial-illegal/refused" (some (.codec .invalidFrame))
      (errorOf? initIllegalRes?)
  , checkEq "handshake-illegal/refused" (some (.codec .invalidFrame))
      (errorOf? hsIllegalRes?)

  , checkEq "app-close-app/actions-exact" (some [.connectionClosed appInfo])
      (actionsOf? appCloseRes?)
  , checkEq "app-close-app/status-closed" (some .closed)
      (fieldOfState? appCloseSt? (fun st => st.status))
  , checkEq "app-close-app/close-info" (some (some appInfo))
      (fieldOfState? appCloseSt? (fun st => st.closeInfo))
  , checkEq "app-close-app/next-deadline-none" (some (none : Option Time))
      (fieldOfState? appCloseSt? State.nextDeadline)

  , checkEq "coalesced-close/actions-exact"
      (some [.connectionClosed coalCloseInfo])
      (coalCloseActs?)
  , checkEq "coalesced-close/handshake-ack-untouched" (some (none : Option Nat))
      (fieldOfState? coalCloseSt?
        (fun st => st.handshakeSpace.ack.largestReceived))
  , checkEq "coalesced-close/bytes-received" (coalClose?.map (fun bs => bs.length))
      (fieldOfState? coalCloseSt? (fun st => st.bytesReceived))
  , checkEq "coalesced-close/status-closed" (some .closed)
      (fieldOfState? coalCloseSt? (fun st => st.status))
  , checkEq "coalesced-ping/ok" (some true) (coalPingRes?.map okFlag)
  , checkEq "coalesced-ping/initial-ack-recorded" (some (some 0))
      (fieldOfState? coalPingSt?
        (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "coalesced-ping/handshake-ack-recorded" (some (some 0))
      (fieldOfState? coalPingSt?
        (fun st => st.handshakeSpace.ack.largestReceived))
  , checkEq "coalesced-ping/status-open" (some .handshaking)
      (fieldOfState? coalPingSt? (fun st => st.status))
  , checkEq "coalesced-ping/bytes-received" (coalPing?.map (fun bs => bs.length))
      (fieldOfState? coalPingSt? (fun st => st.bytesReceived))

  , checkEq "closed-receive/absorbed"
      (closedSt?.map (fun st =>
        (.ok (st, ([] : List Action)) : Except ConnectionError (State FakeSession × List Action))))
      closedReceive?
  , checkEq "closed-timer/absorbed"
      (closedSt?.map (fun st =>
        (.ok (st, ([] : List Action)) : Except ConnectionError (State FakeSession × List Action))))
      closedTimer?
  , checkEq "closed-open/refused" (some .connectionClosed)
      (errorOf? closedOpen?)
  , checkEq "closed-write/refused" (some .connectionClosed)
      (errorOf? closedWrite?)
  , checkEq "closed-close/refused" (some .connectionClosed)
      (errorOf? closedClose?)
  , checkEq "closed-close-app/refused" (some .connectionClosed)
      (errorOf? closedCloseApp?)
  , checkEq "closed-issue/refused" (some .connectionClosed)
      (errorOf? closedIssue?)
  , checkEq "closed-assemble/refused" (some .connectionClosed)
      (assembleErrorOf? closedAssemble?)
  , checkEq "closed/next-deadline-none" (some (none : Option Time))
      (fieldOfState? closedSt? State.nextDeadline)
  , checkEq "peer-fail-abort/error" (some (.handshake abortError))
      (errorOf? failPeerClose?)
  , checkEq "peer-fail-abort/no-state" (none : Option (State FakeSession))
      (stateOf? failPeerClose?)
  , checkEq "peer-fail-abort/no-actions" (none : Option (List Action))
      (actionsOf? failPeerClose?)
  ]

/-! ## Group 4: closing drain -/

private def closingDrainCases : List CheckCase :=
  let appScript := clientSecretScript
  let appSt? := createState? (baseConfig .client) appScript
  let appCloseRes? :=
    appSt?.map (fun st => stepResult st appScript tClose (.close 0x0a reason))
  let appClosing? := appSt?.bind (fun st0 =>
    match stepResult st0 appScript tClose (.close 0x0a reason) with
    | .ok (st, _) => some st
    | .error _ => none)
  let appInfo := localInfo 0x0a reason
  let wireCloseFrame := Frame.connectionClose (v 0x0a (by decide)) (v 0 (by decide)) reason
  let retransRes? :=
    appClosing?.map (fun st =>
      stepResult st appScript (tClose + 1_000_000) .timerExpired)
  let retransSt? := stateOf? retransRes?
  let retransActs? := actionsOf? retransRes?
  let retransShape? := dataAndTimer? retransActs?
  let retransD? := retransShape?.map (fun p => p.1)
  let retransParsed := parseShortFrom? (derivedKeys? .aes128Gcm appSecretClient)
    (activeDcidLen appClosing?) 0 retransD?
  let timerAtRes? :=
    appClosing?.map (fun st => stepResult st appScript (deadlineOf tClose) .timerExpired)
  let timerAtSt? := stateOf? timerAtRes?
  let timerAfterRes? :=
    appClosing?.map (fun st =>
      stepResult st appScript (deadlineOf tClose + 1_000_000) .timerExpired)
  let timerAfterSt? := stateOf? timerAfterRes?

  let initClientSt? := createState? (baseConfig .client) emptyScript
  let initClosing? := initClientSt?.bind (fun st0 =>
    match stepResult st0 emptyScript tClose (.close 0x0a reason) with
    | .ok (st, _) => some st
    | .error _ => none)
  let initRetransRes? :=
    initClosing?.map (fun st =>
      stepResult st emptyScript (tClose + 1_000_000) .timerExpired)
  let initRetransSt? := stateOf? initRetransRes?
  let initRetransActs? := actionsOf? initRetransRes?
  let initRetransShape? := dataAndTimer? initRetransActs?
  let initRetransD? := initRetransShape?.map (fun p => p.1)
  let initRetransParsed := parseLongFrom? (initialKeys? .client) 0 initRetransD?

  let heldServerSt? := createState? (baseConfig .server) emptyScript
  let heldCloseRes? :=
    heldServerSt?.map (fun st => stepResult st emptyScript tClose (.close 0x0a reason))
  let heldClosing? := stateOf? heldCloseRes?
  let heldTimerRes? :=
    heldClosing?.map (fun st =>
      stepResult st emptyScript (tClose + 1_000_000) .timerExpired)
  let heldTimerSt? := stateOf? heldTimerRes?
  let heldTimerActs? := actionsOf? heldTimerRes?

  let rawClientPad? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let closingRecvRes? := receiveOn? heldClosing? emptyScript (tClose + 1_000_000) rawClientPad?
  let closingRecvSt? := stateOf? closingRecvRes?
  let closingRecvActs? := actionsOf? closingRecvRes?
  let closingRecvD? := datagramAt? closingRecvActs? 0
  let closingRecvParsed := parseLongFrom? (initialKeys? .server) 0 closingRecvD?

  let rawClientPing? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.ping]
  let closingPingRes? := receiveOn? heldClosing? emptyScript (tClose + 1_000_000) rawClientPing?
  let closingPingSt? := stateOf? closingPingRes?
  let closingPingActs? := actionsOf? closingPingRes?

  let rawPeerClose? := rawInitial? initialClientKeys dcid clientScid 0
    [.connectionClose (v 0x0e (by decide)) (v 0x07 (by decide)) reason]
  let peerInfo := peerTransportInfo 0x0e 0x07 reason
  let closingPeerRes? := receiveOn? heldClosing? emptyScript (tClose + 1_000_000) rawPeerClose?
  let closingPeerSt? := stateOf? closingPeerRes?
  let failClosingScript : FakeScript :=
    { emptyScript with abortReply := .error abortError }
  let failClosingSt? := (createState? (baseConfig .server) failClosingScript).map (fun st =>
    { st with
        status := .closing
        closeInfo := some (localInfo 0x0a reason)
        closingDeadline := some (deadlineOf tClose)
        closeFrame := some wireCloseFrame
        closePacketSpace := some .initial })
  let failClosingPeer? := receiveOn? failClosingSt? failClosingScript
    (tClose + 1_000_000) rawPeerClose?

  let openEvent? := appClosing?.map (fun st =>
    stepResult st appScript (tClose + 1_000_000) (.openStream .bidi))
  let writeEvent? := appClosing?.map (fun st =>
    stepResult st appScript (tClose + 1_000_000) (.writeStream sidZero [] false))
  let closeEvent? := appClosing?.map (fun st =>
    stepResult st appScript (tClose + 1_000_000) (.close 0 []))
  let closeAppEvent? := appClosing?.map (fun st =>
    stepResult st appScript (tClose + 1_000_000) (.closeApplication 0 []))
  let issueEvent? := appClosing?.map (fun st =>
    stepResult st appScript (tClose + 1_000_000) (.issueConnectionId [0x09] none))
  let emptyRecv? := appClosing?.map (fun st =>
    stepResult st appScript (tClose + 1_000_000) (.receiveDatagram []))
  let badRecv? :=
    match rawInitial? initialServerKeys clientScid serverScid 0 [Frame.padding] with
    | some bs =>
        let corrupt :=
          match bs.reverse with
          | last :: rest => rest.reverse ++ [last ^^^ 0xFF]
          | [] => []
        appClosing?.map (fun st =>
          stepResult st appScript (tClose + 1_000_000) (.receiveDatagram corrupt))
    | none => none

  let noKeySt? := createState? (baseConfig .client) emptyScript
  let noKeyCloseApp? :=
    noKeySt?.map (fun st =>
      stepResult st emptyScript tClose (.closeApplication 0x1d reason))
  let noKeyClosing? := stateOf? noKeyCloseApp?
  let noKeyInfo := localInfo 0x1d reason
  let noKeyTimerBefore? :=
    noKeyClosing?.map (fun st =>
      stepResult st emptyScript (tClose + 1_000_000) .timerExpired)
  let noKeyTimerBeforeActs? := actionsOf? noKeyTimerBefore?
  let noKeyTimerAt? :=
    noKeyClosing?.map (fun st =>
      stepResult st emptyScript (deadlineOf tClose) .timerExpired)
  let noKeyTimerAtSt? := stateOf? noKeyTimerAt?
  [ checkEq "retrans-app/ok" (some true) (retransRes?.map okFlag)
  , checkEq "retrans-app/actions-shape" true
      (match retransShape? with
       | some (_, deadline) => deadline == deadlineOf tClose
       | none => false)
  , checkEq "retrans-app/dcid-bound-to-active"
      (fieldOfState? appClosing? (fun st => st.activeDcid))
      (retransParsed.map (fun p => p.header.dcid))
  , checkEq "retrans-app/full-pn-relation"
      (fieldOfState? appClosing? (fun st => st.applicationSpace.nextPacketNumber))
      (retransParsed.map (fun p => p.fullPn))
  , checkEq "retrans-app/frames" true
      (match retransParsed with
       | some p => paddingFramesOk p.frames p.plaintext [wireCloseFrame]

       | none => false)
  , checkEq "retrans-app/status-still-closing" (some .closing)
      (fieldOfState? retransSt? (fun st => st.status))
  , checkEq "retrans-app/close-info-unchanged" (some (some appInfo))
      (fieldOfState? retransSt? (fun st => st.closeInfo))
  , checkEq "retrans-app/next-deadline-unchanged"
      (some (some (deadlineOf tClose)))
      (fieldOfState? retransSt? State.nextDeadline)
  , checkEq "retrans-app/next-pn-advanced" (some 2)
      (fieldOfState? retransSt? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "retrans-app/well-formed" (some true)
      (fieldOfState? retransSt? (fun st => decide (State.WellFormed st)))

  , checkEq "retrans-initial/actions-shape" true
      (match initRetransShape? with
       | some (_, deadline) => deadline == deadlineOf tClose
       | none => false)
  , checkEq "retrans-initial/datagram-length" (some 1200)
      (initRetransD?.map (fun bs => bs.length))
  , checkEq "retrans-initial/header-type" (some .initial)
      (initRetransParsed.map (fun p => p.header.headerType))
  , checkEq "retrans-initial/full-pn-relation"
      (fieldOfState? initClosing? (fun st => st.initialSpace.nextPacketNumber))
      (initRetransParsed.map (fun p => p.fullPn))
  , checkEq "retrans-initial/frames" true
      (match initRetransParsed with
       | some p => paddingFramesOk p.frames p.plaintext [wireCloseFrame]

       | none => false)
  , checkEq "retrans-initial/next-pn-advanced" (some 2)
      (fieldOfState? initRetransSt? (fun st => st.initialSpace.nextPacketNumber))

  , checkEq "timer-at-deadline/result"
      (some true)
      (timerAtRes?.map okFlag)
  , checkEq "timer-at-deadline/actions-empty"
      (timerAtRes?.bind actionsEmptyFlag)
      (some true)
  , checkEq "timer-at-deadline/status-closed" (some .closed)
      (fieldOfState? timerAtSt? (fun st => st.status))
  , checkEq "timer-at-deadline/close-info-preserved" (some (some appInfo))
      (fieldOfState? timerAtSt? (fun st => st.closeInfo))
  , checkEq "timer-at-deadline/next-deadline-none" (some (none : Option Time))
      (fieldOfState? timerAtSt? State.nextDeadline)
  , checkEq "timer-at-deadline/well-formed" (some true)
      (fieldOfState? timerAtSt? (fun st => decide (State.WellFormed st)))
  , checkEq "timer-after-deadline/status-closed" (some .closed)
      (fieldOfState? timerAfterSt? (fun st => st.status))
  , checkEq "timer-after-deadline/close-info-preserved" (some (some appInfo))
      (fieldOfState? timerAfterSt? (fun st => st.closeInfo))
  , checkEq "timer-after-deadline/actions-empty"
      (timerAfterRes?.bind actionsEmptyFlag)
      (some true)

  , checkEq "held-timer/actions-timer-only"
      (some (deadlineOf tClose))
      (timerOnlyOf? heldTimerActs?)
  , checkEq "held-timer/status-closing" (some .closing)
      (fieldOfState? heldTimerSt? (fun st => st.status))
  , checkEq "held-timer/bytes-sent-zero" (some 0)
      (fieldOfState? heldTimerSt? (fun st => st.bytesSent))
  , checkEq "held-timer/next-pn-zero" (some 0)
      (fieldOfState? heldTimerSt?
        (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "held-timer/close-info-preserved" (some (some appInfo))
      (fieldOfState? heldTimerSt? (fun st => st.closeInfo))

  , checkEq "closing-recv/one-send" (some true)
      (closingRecvActs?.map (fun acts =>
        acts.length == 1 && allSendDatagrams acts))
  , checkEq "closing-recv/bytes-received" (some 1200)
      (fieldOfState? closingRecvSt? (fun st => st.bytesReceived))
  , checkEq "closing-recv/last-activity" (some (tClose + 1_000_000))
      (fieldOfState? closingRecvSt? (fun st => st.lastActivity))
  , checkEq "closing-recv/status-still-closing" (some .closing)
      (fieldOfState? closingRecvSt? (fun st => st.status))
  , checkEq "closing-recv/close-info-unchanged" (some (some appInfo))
      (fieldOfState? closingRecvSt? (fun st => st.closeInfo))
  , checkEq "closing-recv/ack-untouched" (some (none : Option Nat))
      (fieldOfState? closingRecvSt?
        (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "closing-recv/datagram-length" (some 1200)
      (closingRecvD?.map (fun bs => bs.length))
  , checkEq "closing-recv/header-type" (some .initial)
      (closingRecvParsed.map (fun p => p.header.headerType))
  , checkEq "closing-recv/frames" true
      (match closingRecvParsed with
       | some p => paddingFramesOk p.frames p.plaintext [wireCloseFrame]

       | none => false)
  , checkEq "closing-recv/bytes-sent" (some 1200)
      (fieldOfState? closingRecvSt? (fun st => st.bytesSent))
  , checkEq "closing-recv/next-pn" (some 1)
      (fieldOfState? closingRecvSt?
        (fun st => st.initialSpace.nextPacketNumber))

  , checkEq "closing-ping/one-send" (some true)
      (closingPingActs?.map (fun acts =>
        acts.length == 1 && allSendDatagrams acts))
  , checkEq "closing-ping/ack-untouched" (some (none : Option Nat))
      (fieldOfState? closingPingSt?
        (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "closing-ping/status-still-closing" (some .closing)
      (fieldOfState? closingPingSt? (fun st => st.status))

  , checkEq "closing-peer-close/actions-exact"
      (some [.connectionClosed peerInfo])
      (actionsOf? closingPeerRes?)
  , checkEq "closing-peer-close/status-closed" (some .closed)
      (fieldOfState? closingPeerSt? (fun st => st.status))
  , checkEq "closing-peer-close/close-info" (some (some peerInfo))
      (fieldOfState? closingPeerSt? (fun st => st.closeInfo))
  , checkEq "closing-peer-close/next-deadline-none" (some (none : Option Time))
      (fieldOfState? closingPeerSt? State.nextDeadline)
  , checkEq "closing-peer-close/bytes-received" (some 1200)
      (fieldOfState? closingPeerSt? (fun st => st.bytesReceived))
  , checkEq "closing-peer-fail-abort/error" (some (.handshake abortError))
      (errorOf? failClosingPeer?)
  , checkEq "closing-peer-fail-abort/no-state" (none : Option (State FakeSession))
      (stateOf? failClosingPeer?)
  , checkEq "closing-peer-fail-abort/no-actions" (none : Option (List Action))
      (actionsOf? failClosingPeer?)

  , checkEq "closing-open-event/refused" (some .connectionClosed)
      (errorOf? openEvent?)
  , checkEq "closing-write-event/refused" (some .connectionClosed)
      (errorOf? writeEvent?)
  , checkEq "closing-close-event/refused" (some .connectionClosed)
      (errorOf? closeEvent?)
  , checkEq "closing-close-app-event/refused" (some .connectionClosed)
      (errorOf? closeAppEvent?)
  , checkEq "closing-issue-event/refused" (some .connectionClosed)
      (errorOf? issueEvent?)
  , checkEq "closing-empty-receive/refused" (some (.codec .truncated))
      (errorOf? emptyRecv?)
  , checkEq "closing-bad-receive/refused"
      (some (.protection (.crypto .authenticationFailed)))
      (errorOf? badRecv?)

  , checkEq "no-key-app-close/ok" (some true)
      (noKeyCloseApp?.map okFlag)
  , checkEq "no-key-app-close/timer-before-actions"
      (some (deadlineOf tClose))
      (timerOnlyOf? noKeyTimerBeforeActs?)
  , checkEq "no-key-app-close/timer-at-closed" (some .closed)
      (fieldOfState? noKeyTimerAtSt? (fun st => st.status))
  , checkEq "no-key-app-close/timer-at-close-info"
      (some (some noKeyInfo))
      (fieldOfState? noKeyTimerAtSt? (fun st => st.closeInfo))
  , checkEq "no-key-app-close/timer-at-next-deadline-none"
      (some (none : Option Time))
      (fieldOfState? noKeyTimerAtSt? State.nextDeadline)
  , checkEq "no-key-app-close/timer-at-actions-empty"
      (noKeyTimerAt?.bind actionsEmptyFlag)
      (some true)
  ]

/-! ## Group 5: idle timeout -/

private def idleTimeoutCases : List CheckCase :=
  let idle1500ClientSt? := createState? (baseConfig .client (tpIdle 1500)) emptyScript
  let idle1500ServerSt? := createState? (baseConfig .server (tpIdle 1500)) emptyScript
  let zeroIdleClientSt? := createState? (baseConfig .client (tpIdle 0)) emptyScript
  let absentIdleClientSt? := createState? (baseConfig .client {}) emptyScript
  let timerOnZero? :=
    zeroIdleClientSt?.map (fun st => stepResult st emptyScript (5_000_000) .timerExpired)
  let timerOnAbsent? :=
    absentIdleClientSt?.map (fun st =>
      stepResult st emptyScript (5_000_000) .timerExpired)

  let rawHello? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 sInit]
  let completeState? (localMs : Option Nat) (peerMs : Option Nat) (t : Time) :
      Option (State FakeSession) :=
    let cfg := baseConfig .server
      (match localMs with
       | none => {}
       | some ms => tpIdle ms)
    let peerTp := clientTpWithIdle peerMs
    let script := serverCompletionScript peerTp
    match createState? cfg script, rawHello? with
    | some st, some bs =>
        match stepResult st script t (.receiveDatagram bs) with
        | .ok (st', _) => some st'
        | .error _ => none
    | _, _ => none
  let comp300? := completeState? (some 1000) (some 300) t1
  let comp800? := completeState? (some 200) (some 800) t1
  let comp700? := completeState? (some 0) (some 700) t1
  let compNoneZero? := completeState? (some 0) (some 0) t1
  let compNoneAbsent? := completeState? none none t1

  let preCompleteScript := serverCompletionScript (clientTpWithIdle (some 300))
  let preServerCfg := baseConfig .server (tpIdle 1000)
  let preServerSt? := createState? preServerCfg preCompleteScript
  let rawPad0? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let rawHello1? := rawInitial? initialClientKeys dcid clientScid 1
    [Frame.crypto off0 sInit]
  let preFirstRes? :=
    match preServerSt?, rawPad0? with
    | some st, some bs => some (stepResult st preCompleteScript t1 (.receiveDatagram bs))
    | _, _ => none
  let preFirstSt? := stateOf? preFirstRes?
  let preSecondRes? :=
    match preFirstSt?, rawHello1? with
    | some st, some bs => some (stepResult st preCompleteScript t2 (.receiveDatagram bs))
    | _, _ => none
  let preSecondSt? := stateOf? preSecondRes?

  let clientIdleSt? := createState? (baseConfig .client (tpIdle 1000)) emptyScript
  let rawServerPad? := rawInitial? initialServerKeys clientScid serverScid 0 [Frame.padding]
  let recvRes? :=
    match clientIdleSt?, rawServerPad? with
    | some st, some bs => some (stepResult st emptyScript tHalf (.receiveDatagram bs))
    | _, _ => none
  let recvSt? := stateOf? recvRes?
  let rawServerShort? := rawInitialShort? initialServerKeys clientScid serverScid 0
    [Frame.padding]
  let discardRes? :=
    match clientIdleSt?, rawServerShort? with
    | some st, some bs => some (stepResult st emptyScript tHalf (.receiveDatagram bs))
    | _, _ => none
  let controlRes? :=
    match clientIdleSt?, rawServerPad? with
    | some st, some bs =>
        some (stepResult st emptyScript (tHalf + 100_000_000) (.receiveDatagram bs))
    | _, _ => none
  let controlSt? := stateOf? controlRes?

  let sendSt? := createState? (baseConfig .client (tpIdle 1000)) clientAppSendScript
  let sendBaseSt? := sendSt?.map (fun st => { st with currentTime := t1 })
  let ackFrame := Frame.ack (v 0 (by decide)) (v 0 (by decide)) (v 0 (by decide)) []
  let sendResult? (frames : List Frame) : Option
      (Except ConnectionError (State FakeSession × Bytes)) :=
    sendBaseSt?.map (fun st =>
      State.assembleDatagram testPrimitives st .application frames)
  let ackRes? := sendResult? [ackFrame]
  let padRes? := sendResult? [Frame.padding]
  let emptyRes? := sendResult? []
  let pingRes? := sendResult? [Frame.ping]
  let streamRes? := sendResult? [Frame.stream (v 0 (by decide)) (v 0 (by decide)) false [0x61]]
  let okState? := assembleOk?

  let expirySt? := createState? (baseConfig .client (tpIdle 1000)) emptyScript
  let earlyTimer? := expirySt?.map (fun st =>
    stepResult st emptyScript 400_000_000 .timerExpired)
  let atTimer? := expirySt?.map (fun st =>
    stepResult st emptyScript 1_000_000_000 .timerExpired)
  let lateTimer? := expirySt?.map (fun st =>
    stepResult st emptyScript 1_500_000_000 .timerExpired)
  let atTimerSt? := stateOf? atTimer?
  let lateTimerSt? := stateOf? lateTimer?
  let failIdleScript : FakeScript :=
    { emptyScript with abortReply := .error abortError }
  let failIdleSt? := createState? (baseConfig .client (tpIdle 1000)) failIdleScript
  let failIdleTimer? := failIdleSt?.map (fun st =>
    stepResult st failIdleScript 1_000_000_000 .timerExpired)

  let concScript : FakeScript :=
    { startReply := .ok [HandshakeEvent.output .plaintext c1] }
  let concSt? := createState? (baseConfig .client (tpIdle 500)) concScript
  let concLate? := concSt?.map (fun st =>
    stepResult st concScript 1_500_000_000 .timerExpired)
  let concEarly? := concSt?.map (fun st =>
    stepResult st concScript 400_000_000 .timerExpired)
  let concLateSt? := stateOf? concLate?
  [ checkEq "create-client/1500" (some (some 1_500_000_000))
      (fieldOfState? idle1500ClientSt? (fun st => st.idleDeadline))
  , checkEq "create-client/1500-last-activity" (some 0)
      (fieldOfState? idle1500ClientSt? (fun st => st.lastActivity))
  , checkEq "create-client/1500-next-deadline" (some (some 1_500_000_000))
      (fieldOfState? idle1500ClientSt? State.nextDeadline)
  , checkEq "create-server/1500" (some (some 1_500_000_000))
      (fieldOfState? idle1500ServerSt? (fun st => st.idleDeadline))
  , checkEq "create-server/1500-next-deadline" (some (some 1_500_000_000))
      (fieldOfState? idle1500ServerSt? State.nextDeadline)
  , checkEq "create-zero/idle-none" (some (none : Option Time))
      (fieldOfState? zeroIdleClientSt? (fun st => st.idleDeadline))
  , checkEq "create-zero/next-deadline-none" (some (none : Option Time))
      (fieldOfState? zeroIdleClientSt? State.nextDeadline)
  , checkEq "create-zero/timer-unchanged"
      (zeroIdleClientSt?.map (fun st =>
        (.ok (st, ([] : List Action)) :
          Except ConnectionError (State FakeSession × List Action))))
      timerOnZero?
  , checkEq "create-absent/idle-none" (some (none : Option Time))
      (fieldOfState? absentIdleClientSt? (fun st => st.idleDeadline))
  , checkEq "create-absent/next-deadline-none" (some (none : Option Time))
      (fieldOfState? absentIdleClientSt? State.nextDeadline)
  , checkEq "create-absent/timer-unchanged"
      (absentIdleClientSt?.map (fun st =>
        (.ok (st, ([] : List Action)) :
          Except ConnectionError (State FakeSession × List Action))))
      timerOnAbsent?

  , checkEq "complete-1000-300/ok" (some true)
      (comp300?.map (fun st => st.status == .established))
  , checkEq "complete-1000-300/idle-deadline" (some (some (t1 + 300_000_000)))
      (fieldOfState? comp300? (fun st => st.idleDeadline))
  , checkEq "complete-1000-300/last-activity" (some t1)
      (fieldOfState? comp300? (fun st => st.lastActivity))
  , checkEq "complete-200-800/idle-deadline" (some (some (t1 + 200_000_000)))
      (fieldOfState? comp800? (fun st => st.idleDeadline))
  , checkEq "complete-200-800/last-activity" (some t1)
      (fieldOfState? comp800? (fun st => st.lastActivity))
  , checkEq "complete-0-700/idle-deadline" (some (some (t1 + 700_000_000)))
      (fieldOfState? comp700? (fun st => st.idleDeadline))
  , checkEq "complete-0-0/idle-none" (some (none : Option Time))
      (fieldOfState? compNoneZero? (fun st => st.idleDeadline))
  , checkEq "complete-absent/idle-none" (some (none : Option Time))
      (fieldOfState? compNoneAbsent? (fun st => st.idleDeadline))
  , checkEq "pre-complete/first-idle-deadline"
      (some (some (t1 + 1_000_000_000)))
      (fieldOfState? preFirstSt? (fun st => st.idleDeadline))
  , checkEq "pre-complete/first-status" (some .handshaking)
      (fieldOfState? preFirstSt? (fun st => st.status))
  , checkEq "pre-complete/second-idle-deadline"
      (some (some (t2 + 300_000_000)))
      (fieldOfState? preSecondSt? (fun st => st.idleDeadline))
  , checkEq "pre-complete/second-last-activity" (some t2)
      (fieldOfState? preSecondSt? (fun st => st.lastActivity))
  , checkEq "pre-complete/second-status" (some .established)
      (fieldOfState? preSecondSt? (fun st => st.status))

  , checkEq "recv-pad/ok" (some true)
      (recvRes?.map okFlag)
  , checkEq "recv-pad/last-activity" (some tHalf)
      (fieldOfState? recvSt? (fun st => st.lastActivity))
  , checkEq "recv-pad/idle-deadline" (some (some (tHalf + 1_000_000_000)))
      (fieldOfState? recvSt? (fun st => st.idleDeadline))
  , checkEq "recv-short/under-1200" (some true)
      (rawServerShort?.map (fun bs => decide (bs.length < 1200)))
  , checkEq "recv-short/discarded-unchanged"
      (clientIdleSt?.map (fun st =>
        (.ok (st, ([] : List Action)) :
          Except ConnectionError (State FakeSession × List Action))))
      discardRes?
  , checkEq "recv-short/idle-deadline-unchanged"
      (fieldOfState? clientIdleSt? (fun st => st.idleDeadline))
      (some (some 1_000_000_000))
  , checkEq "recv-control/ok" (some true)
      (controlRes?.map okFlag)
  , checkEq "recv-control/last-activity" (some (tHalf + 100_000_000))
      (fieldOfState? controlSt? (fun st => st.lastActivity))
  , checkEq "recv-control/idle-deadline"
      (some (some (tHalf + 100_000_000 + 1_000_000_000)))
      (fieldOfState? controlSt? (fun st => st.idleDeadline))

  , checkEq "send-ack/admitted" (some true) (some (okState? ackRes?).isSome)
  , checkEq "send-ack/last-activity" (some 0)
      ((okState? ackRes?).map (fun p => p.1.lastActivity))
  , checkEq "send-ack/idle-deadline" (some (some 1_000_000_000))
      ((okState? ackRes?).map (fun p => p.1.idleDeadline))
  , checkEq "send-ack/bytes-sent-relation" true
      (match sendBaseSt?, okState? ackRes? with
       | some st, some (st', d) => st'.bytesSent == st.bytesSent + d.length
       | _, _ => false)
  , checkEq "send-ack/next-pn-relation" true
      (match sendBaseSt?, okState? ackRes? with
       | some st, some (st', _) =>
           st'.applicationSpace.nextPacketNumber == st.applicationSpace.nextPacketNumber + 1
       | _, _ => false)
  , checkEq "send-ack/recovery-empty" (some true)
      ((okState? ackRes?).map (fun p => p.1.applicationSpace.recovery.sent.isEmpty))
  , checkEq "send-pad/last-activity" (some 0)
      ((okState? padRes?).map (fun p => p.1.lastActivity))
  , checkEq "send-pad/idle-deadline" (some (some 1_000_000_000))
      ((okState? padRes?).map (fun p => p.1.idleDeadline))
  , checkEq "send-pad/bytes-sent-relation" true
      (match sendBaseSt?, okState? padRes? with
       | some st, some (st', d) => st'.bytesSent == st.bytesSent + d.length
       | _, _ => false)
  , checkEq "send-empty/last-activity" (some 0)
      ((okState? emptyRes?).map (fun p => p.1.lastActivity))
  , checkEq "send-empty/idle-deadline" (some (some 1_000_000_000))
      ((okState? emptyRes?).map (fun p => p.1.idleDeadline))
  , checkEq "send-ping/last-activity" (some t1)
      ((okState? pingRes?).map (fun p => p.1.lastActivity))
  , checkEq "send-ping/idle-deadline" (some (some (t1 + 1_000_000_000)))
      ((okState? pingRes?).map (fun p => p.1.idleDeadline))
  , checkEq "send-ping/bytes-sent-relation" true
      (match sendBaseSt?, okState? pingRes? with
       | some st, some (st', d) => st'.bytesSent == st.bytesSent + d.length
       | _, _ => false)
  , checkEq "send-ping/recovery-sent" true
      (match okState? pingRes? with
       | some (st', d) =>
           st'.applicationSpace.recovery.sent ==
             [{ packetNumber := 0, sentAt := t1, size := d.length,
                ackEliciting := true }]
       | none => false)
  , checkEq "send-stream/last-activity" (some t1)
      ((okState? streamRes?).map (fun p => p.1.lastActivity))
  , checkEq "send-stream/idle-deadline" (some (some (t1 + 1_000_000_000)))
      ((okState? streamRes?).map (fun p => p.1.idleDeadline))
  , checkEq "send-stream/bytes-sent-relation" true
      (match sendBaseSt?, okState? streamRes? with
       | some st, some (st', d) => st'.bytesSent == st.bytesSent + d.length
       | _, _ => false)
  , checkEq "send-ack/next-pn-relation" true
      (match sendBaseSt?, okState? ackRes? with
       | some st, some (st', _) =>
           st'.applicationSpace.nextPacketNumber
             == st.applicationSpace.nextPacketNumber + 1
       | _, _ => false)
  , checkEq "send-pad/next-pn-relation" true
      (match sendBaseSt?, okState? padRes? with
       | some st, some (st', _) =>
           st'.applicationSpace.nextPacketNumber
             == st.applicationSpace.nextPacketNumber + 1
       | _, _ => false)
  , checkEq "send-empty/next-pn-relation" true
      (match sendBaseSt?, okState? emptyRes? with
       | some st, some (st', _) =>
           st'.applicationSpace.nextPacketNumber
             == st.applicationSpace.nextPacketNumber + 1
       | _, _ => false)
  , checkEq "send-ping/next-pn-relation" true
      (match sendBaseSt?, okState? pingRes? with
       | some st, some (st', _) =>
           st'.applicationSpace.nextPacketNumber
             == st.applicationSpace.nextPacketNumber + 1
       | _, _ => false)
  , checkEq "send-stream/next-pn-relation" true
      (match sendBaseSt?, okState? streamRes? with
       | some st, some (st', _) =>
           st'.applicationSpace.nextPacketNumber
             == st.applicationSpace.nextPacketNumber + 1
       | _, _ => false)
  , checkEq "send-ping/well-formed" (some true)
      ((okState? pingRes?).map (fun p => decide (State.WellFormed p.1)))

  , checkEq "expiry/early-unchanged"
      (expirySt?.map (fun st =>
        (.ok (st, [.armTimer 1_000_000_000]) :
          Except ConnectionError (State FakeSession × List Action))))
      earlyTimer?
  , checkEq "expiry/at-actions-exact"
      (some [.connectionClosed idleInfoValue])
      (actionsOf? atTimer?)
  , checkEq "expiry/at-status-closed" (some .closed)
      (fieldOfState? atTimerSt? (fun st => st.status))
  , checkEq "expiry/at-close-info" (some (some idleInfoValue))
      (fieldOfState? atTimerSt? (fun st => st.closeInfo))
  , checkEq "expiry/at-next-deadline-none" (some (none : Option Time))
      (fieldOfState? atTimerSt? State.nextDeadline)
  , checkEq "expiry/at-session-aborted" (some true) (abortedOf? atTimerSt?)
  , checkEq "expiry/at-well-formed" (some true)
      (fieldOfState? atTimerSt? (fun st => decide (State.WellFormed st)))
  , checkEq "expiry/late-actions-exact"
      (some [.connectionClosed idleInfoValue])
      (actionsOf? lateTimer?)
  , checkEq "expiry/late-status-closed" (some .closed)
      (fieldOfState? lateTimerSt? (fun st => st.status))
  , checkEq "expiry/late-close-info" (some (some idleInfoValue))
      (fieldOfState? lateTimerSt? (fun st => st.closeInfo))
  , checkEq "idle-fail-abort/error" (some (.handshake abortError))
      (errorOf? failIdleTimer?)
  , checkEq "idle-fail-abort/no-state" (none : Option (State FakeSession))
      (stateOf? failIdleTimer?)
  , checkEq "idle-fail-abort/no-actions" (none : Option (List Action))
      (actionsOf? failIdleTimer?)

  , checkEq "precedence/create-idle-deadline" (some (some 500_000_000))
      (fieldOfState? concSt? (fun st => st.idleDeadline))
  , checkEq "precedence/create-pto-present"
      (some true)
      (fieldOfState? concSt? (fun st =>
        (st.initialSpace.recovery.ptoDeadline).isSome))
  , checkEq "precedence/create-next-deadline" (some (some 500_000_000))
      (fieldOfState? concSt? State.nextDeadline)
  , checkEq "precedence/idle-wins-actions"
      (some [.connectionClosed idleInfoValue])
      (actionsOf? concLate?)
  , checkEq "precedence/idle-wins-status" (some .closed)
      (fieldOfState? concLateSt? (fun st => st.status))
  , checkEq "precedence/idle-wins-close-info" (some (some idleInfoValue))
      (fieldOfState? concLateSt? (fun st => st.closeInfo))
  , checkEq "precedence/idle-wins-no-probe"
      (concLate?.bind singleActionFlag)
      (some true)
  , checkEq "precedence/early-arms-idle"
      (concSt?.map (fun st =>
        (.ok (st, [.armTimer 500_000_000]) :
          Except ConnectionError (State FakeSession × List Action))))
      concEarly?
  ]

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/anti-amplification",
      cases := antiAmplificationCases }
  , { name := "contract/connection-engine/local-close",
      cases := localCloseCases }
  , { name := "contract/connection-engine/peer-close",
      cases := peerCloseCases }
  , { name := "contract/connection-engine/closing-drain",
      cases := closingDrainCases }
  , { name := "contract/connection-engine/idle-timeout",
      cases := idleTimeoutCases }
  ]

end Close
end ConnectionEngine
end Contracts
end QuicCheck
