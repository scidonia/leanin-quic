import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine close, anti-amplification, and idle-timeout checks

Direct public-API checks for `Quic.Connection.Engine`: anti-amplification admission and budget
boundaries across packet-number spaces, local close wire framing and timer identities, and
idle-timeout creation, negotiation, reset, and expiry relations. Deterministic cryptographic
primitives, scripted pure handshake sessions, explicit `Time` constants, and independent wire
codecs keep every check pure.
-/

namespace QuicCheck
namespace Vectors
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
private def reason : Bytes := [0x62, 0x79, 0x65]
private def reasonB : Bytes := [0x62, 0x79, 0x65, 0x21]

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000
private def tSend : Time := 2_000_000
private def tClose : Time := 5_000_000
private def tHalf : Time := 500_000_000
private def deadlineOf (t : Time) : Time := t + 3_000_000_000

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

private def tpIdleOpt (ms? : Option Nat) : TransportParameters :=
  { maxIdleTimeout := ms?.map vn }

private def activeDcidLen (st? : Option (State FakeSession)) : Nat :=
  match st? with
  | some st => st.activeDcid.length
  | none => 0

private def expectedIdleOffset (localMs peerMs : Option Nat) : Option Time :=
  let l := match localMs with
    | none => none
    | some ms => if ms == 0 then none else some ms
  let p := match peerMs with
    | none => none
    | some ms => if ms == 0 then none else some ms
  match l, p with
  | none, none => none
  | some a, none => some (a * 1_000_000)
  | none, some b => some (b * 1_000_000)
  | some a, some b => some (min a b * 1_000_000)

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

private def tpIdleMs (ms : Nat) : TransportParameters :=
  { maxIdleTimeout := some (vn ms) }

private def clientTpWithIdle (ms? : Option Nat) : TransportParameters :=
  { initialSourceConnectionId := some clientScid
    maxIdleTimeout := ms?.map vn }

private def encodeTp? (tp : TransportParameters) : Option Bytes :=
  match encodeTransportParameters tp with
  | .ok bytes => some bytes
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) : HandshakeEvent :=
  HandshakeEvent.complete
    { peerTransportParameters := encodeTp? peerTp
      selectedAlpn := some h3 }

private def serverCompletionScript (peerTp : TransportParameters) : FakeScript :=
  { startReply := .ok []
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
          , secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , completeEvent peerTp ] ] }

private def clientAppScript : FakeScript :=
  { startReply := .ok
      [ secretEvent .application .client .aes128GcmSha256 appSecretClient
      , secretEvent .application .server .aes128GcmSha256 appSecretServer ] }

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

private def stateOf? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option (State FakeSession) :=
  r?.bind resultState?

private def actionsOf? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option (List Action) :=
  r?.bind resultActions?

private def errorOf? (r? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option ConnectionError :=
  r?.bind (fun r =>
    match r with
    | .ok _ => none
    | .error e => some e)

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

private def dataAndClose? (actions? : Option (List Action)) : Option (Bytes × CloseInfo) :=
  actions?.bind datagramAndClose?

private def dataAndTimer? (actions? : Option (List Action)) : Option (Bytes × Time) :=
  actions?.bind datagramAndTimer?

private def localInfo (code : Nat) (why : Bytes) : CloseInfo :=
  { errorCode := code, frameType := none, reason := why, source := .local }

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

private def cleanRawLongOnce? (prim : CryptoPrimitives) (keys : PacketKeys)
    (headerType : LongHeaderType) (dcid scid : Bytes) (fullPn : Nat)
    (frames : List Frame) : Option (Bytes × List Frame) :=
  match encodeFrameList frames with
  | none => none
  | some data =>
      let pnLength := packetNumberLength fullPn none
      let tagLength := keys.algorithm.tagLength
      let need :=
        if data.length + pnLength + tagLength < 20 then
          20 - data.length - pnLength - tagLength
        else 0
      rawLongOnce? prim keys headerType dcid scid fullPn data need |>.map (fun pkt => (pkt, frames))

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

private def frameRoundtrip (frame : Frame) : Bool :=
  match encodeFrame frame with
  | .error _ => false
  | .ok bytes =>
      match decodeFrame bytes with
      | .ok (decoded, rest) => decoded == frame && rest == []
      | .error _ => false

private def sentEntryOf? (st : State FakeSession) (space : PacketNumberSpace)
    (pn : Nat) : Option SentPacket :=
  (st.packetSpace space).recovery.sent.find? (fun p => p.packetNumber == pn)

private def spacesNextDeadline (st : State FakeSession) : Option Time :=
  minOption st.initialSpace.nextDeadline
    (minOption st.handshakeSpace.nextDeadline st.applicationSpace.nextDeadline)

/-! ## Group 1: anti-amplification budget -/

private def antiAmplificationBudgetCases : List CheckCase :=
  let serverSt? := createState? (baseConfig .server) emptyScript
  let clientSt? := createState? (baseConfig .client) emptyScript
  let frames : List Frame := [Frame.crypto off0 hello]
  let serverInitial? := serverSt?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial frames)
  let validatedSt? := serverSt?.map (fun st => { st with peerAddressValidated := true })
  let validatedRes? := validatedSt?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial frames)
  let validatedPair? := assembleOk? validatedRes?
  let st399? := serverSt?.map (fun st => { st with bytesReceived := 399 })
  let st400? := serverSt?.map (fun st => { st with bytesReceived := 400 })
  let res399? := st399?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial frames)
  let res400? := st400?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial frames)
  let pair400? := assembleOk? res400?
  let st1? := pair400?.map (fun p => p.1)
  let secondRes? := st1?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial frames)
  let st800? := st1?.map (fun st => { st with bytesReceived := 800 })
  let res800? := st800?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial frames)
  let pair800? := assembleOk? res800?
  let satState? := serverSt?.map (fun st => { st with bytesSent := 500 })
  let clientSend1? := clientSt?.map (fun st =>
    State.assembleDatagram testPrimitives st .initial [Frame.ping])
  let c1Pair? := assembleOk? clientSend1?
  let clientSend2? := c1Pair?.map (fun p =>
    State.assembleDatagram testPrimitives p.1 .initial [Frame.ping])
  let c2Pair? := assembleOk? clientSend2?

  let hsScript : FakeScript :=
    { startReply := .ok
        [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer ] }
  let hsServerSt? := createState? (baseConfig .server) hsScript
  let hsValidatedSt? := hsServerSt?.map (fun st => { st with peerAddressValidated := true })
  let hsControlRes? := hsValidatedSt?.map (fun st =>
    State.assembleDatagram testPrimitives st .handshake [Frame.ping])
  let hsControlPair? := assembleOk? hsControlRes?
  let protectedLen? := hsControlPair?.map (fun p => p.2.length)
  let hsLowRes? := hsServerSt?.map (fun st =>
    State.assembleDatagram testPrimitives { st with bytesReceived := 1 }
      .handshake [Frame.ping])
  let r? := protectedLen?.map (fun len => (len + 2) / 3)
  let delta? := match protectedLen?, r? with
    | some len, some r => some (3 * r - len)
    | _, _ => none
  let hsBelowRes? := match hsServerSt?, r?, delta? with
    | some st, some r, some delta =>
        some (State.assembleDatagram testPrimitives
          { st with bytesReceived := r, bytesSent := delta + 1 }
          .handshake [Frame.ping])
    | _, _, _ => none
  let hsExactRes? := match hsServerSt?, r?, delta? with
    | some st, some r, some delta =>
        some (State.assembleDatagram testPrimitives
          { st with bytesReceived := r, bytesSent := delta }
          .handshake [Frame.ping])
    | _, _, _ => none
  let hsExactPair? := assembleOk? hsExactRes?
  let belowSt? := match hsServerSt?, r?, delta? with
    | some st, some r, some delta =>
        some { st with bytesReceived := r, bytesSent := delta + 1 }
    | _, _, _ => none
  [ checkEq "fresh/refused" (some .invalidState)
      (assembleErrorOf? serverInitial?)
  , checkEq "validated/admitted" (some true)
      (some validatedPair?.isSome)
  , checkEq "validated/datagram-length" (some 1200)
      (validatedPair?.map (fun p => p.1.bytesSent))
  , checkEq "validated/bytes-sent" (some 1200)
      (validatedPair?.map (fun p => p.1.bytesSent))
  , checkEq "validated/sent-entry" (some true)
      (validatedPair?.map (fun p =>
        p.1.initialSpace.recovery.sent ==
          [{ packetNumber := 0, sentAt := t0, size := 1200, ackEliciting := true }]))
  , checkEq "validated/sent-frames" (some true)
      (validatedPair?.map (fun p =>
        p.1.initialSpace.sentFrames == [{ packetNumber := 0, frames := frames }]))
  , checkEq "validated/next-pn" (some 1)
      (validatedPair?.map (fun p => p.1.initialSpace.nextPacketNumber))
  , checkEq "validated/encrypted" (some (some 1))
      (validatedPair?.map (fun p => (p.1.keysAt .initial).send.map (fun s => s.encrypted)))
  , checkEq "validated/well-formed" (some true)
      (validatedPair?.map (fun p => decide (State.WellFormed p.1)))
  , checkEq "validated/budget-zero" (some 0)
      (validatedPair?.map (fun p => State.antiAmplificationBudget p.1))

  , checkEq "boundary/399-budget" (some 1197)
      (st399?.map State.antiAmplificationBudget)
  , checkEq "boundary/399-refused" (some .invalidState)
      (assembleErrorOf? res399?)
  , checkEq "boundary/400-budget" (some 1200)
      (st400?.map State.antiAmplificationBudget)
  , checkEq "boundary/400-admitted" (some true)
      (some pair400?.isSome)
  , checkEq "boundary/400-bytes-sent" (some 1200)
      (pair400?.map (fun p => p.1.bytesSent))
  , checkEq "boundary/400-budget-after" (some 0)
      (pair400?.map (fun p => State.antiAmplificationBudget p.1))
  , checkEq "boundary/400-next-pn" (some 1)
      (pair400?.map (fun p => p.1.initialSpace.nextPacketNumber))
  , checkEq "boundary/400-well-formed" (some true)
      (pair400?.map (fun p => decide (State.WellFormed p.1)))
  , checkEq "boundary/second-refused" (some .invalidState)
      (assembleErrorOf? secondRes?)
  , checkEq "boundary/second-state-preserved" (some true)
      (match pair400? with
       | some (st1, _) =>
           some (st1.initialSpace.nextPacketNumber == 1
             && (st1.keysAt .initial).send.map (fun s => s.encrypted) == some 1
             && st1.bytesSent == 1200
             && st1.initialSpace.recovery.sent ==
                 [{ packetNumber := 0, sentAt := t0, size := 1200, ackEliciting := true }]
             && st1.initialSpace.sentFrames == [{ packetNumber := 0, frames := frames }])
       | none => none)
  , checkEq "boundary/800-admitted" (some true)
      (some pair800?.isSome)
  , checkEq "boundary/800-bytes-sent" (some 2400)
      (pair800?.map (fun p => p.1.bytesSent))
  , checkEq "boundary/800-next-pn" (some 2)
      (pair800?.map (fun p => p.1.initialSpace.nextPacketNumber))
  , checkEq "boundary/800-budget-after" (some 0)
      (pair800?.map (fun p => State.antiAmplificationBudget p.1))
  , checkEq "boundary/800-well-formed" (some true)
      (pair800?.map (fun p => decide (State.WellFormed p.1)))
  , checkEq "budget/saturating" (some 0)
      (satState?.map State.antiAmplificationBudget)
  , checkEq "budget/fresh-zero" (some 0)
      (serverSt?.map State.antiAmplificationBudget)
  , checkEq "budget/formula-399" (some true)
      (st399?.map (fun st =>
        State.antiAmplificationBudget st == 3 * st.bytesReceived - st.bytesSent))
  , checkEq "budget/formula-saturating" (some true)
      (satState?.map (fun st =>
        State.antiAmplificationBudget st == 3 * st.bytesReceived - st.bytesSent))

  , checkEq "client-exempt/first-admitted" (some true)
      (some c1Pair?.isSome)
  , checkEq "client-exempt/second-admitted" (some true)
      (some c2Pair?.isSome)
  , checkEq "client-exempt/lengths" (some (1200, 1200))
      (match c1Pair?, c2Pair? with
       | some (_, d1), some (_, d2) => some (d1.length, d2.length)
       | _, _ => none)
  , checkEq "client-exempt/bytes-sent" (some 2400)
      (c2Pair?.map (fun p => p.1.bytesSent))
  , checkEq "client-exempt/next-pn" (some 2)
      (c2Pair?.map (fun p => p.1.initialSpace.nextPacketNumber))
  , checkEq "client-exempt/budget-zero" (some 0)
      (c2Pair?.map (fun p => State.antiAmplificationBudget p.1))
  , checkEq "client-exempt/well-formed" (some true)
      (c2Pair?.map (fun p => decide (State.WellFormed p.1)))

  , checkEq "cross-space/control-admitted" (some true)
      (some hsControlPair?.isSome)
  , checkEq "cross-space/protected-length-positive" (some true)
      (protectedLen?.map (fun len => decide (3 < len && len < 1200)))
  , checkEq "cross-space/control-bytes-sent" true
      (match protectedLen?, hsControlPair? with
       | some len, some (st, d) => st.bytesSent == len && d.length == len
       | _, _ => false)
  , checkEq "cross-space/control-budget-zero" (some 0)
      (hsControlPair?.map (fun p => State.antiAmplificationBudget p.1))
  , checkEq "cross-space/control-well-formed" (some true)
      (hsControlPair?.map (fun p => decide (State.WellFormed p.1)))
  , checkEq "cross-space/low-budget-refused" (some .invalidState)
      (assembleErrorOf? hsLowRes?)
  , checkEq "cross-space/budget-below-len" (some true)
      (match protectedLen?, belowSt? with
       | some len, some st => State.antiAmplificationBudget st == len - 1
       | _, _ => false)
  , checkEq "cross-space/below-refused" (some .invalidState)
      (assembleErrorOf? hsBelowRes?)
  , checkEq "cross-space/exact-admitted" (some true)
      (some hsExactPair?.isSome)
  , checkEq "cross-space/exact-bytes-sent" true
      (match protectedLen?, r?, hsExactPair? with
       | some len, some r, some (st, d) =>
           st.bytesSent == 3 * r && d.length == len
       | _, _, _ => false)
  , checkEq "cross-space/exact-budget-zero" (some 0)
      (hsExactPair?.map (fun p => State.antiAmplificationBudget p.1))
  , checkEq "cross-space/exact-next-pn" (some 1)
      (hsExactPair?.map (fun p => p.1.handshakeSpace.nextPacketNumber))
  , checkEq "cross-space/exact-sent-entry" true
      (match protectedLen?, hsExactPair? with
       | some len, some (st, _) =>
           st.handshakeSpace.recovery.sent ==
             [{ packetNumber := 0, sentAt := t0, size := len, ackEliciting := true }]
       | _, _ => false)
  , checkEq "cross-space/exact-sent-frames" (some true)
      (hsExactPair?.map (fun p =>
        p.1.handshakeSpace.sentFrames == [{ packetNumber := 0, frames := [Frame.ping] }]))
  , checkEq "cross-space/exact-encrypted" (some (some 1))
      (hsExactPair?.map (fun p => (p.1.keysAt .handshake).send.map (fun s => s.encrypted)))
  , checkEq "cross-space/exact-well-formed" (some true)
      (hsExactPair?.map (fun p => decide (State.WellFormed p.1)))
  ]

/-! ## Group 2: close wire frames and deadlines -/

private def closeWireCases : List CheckCase :=
  let clientSt? := createState? (baseConfig .client) emptyScript
  let appClientSt? := createState? (baseConfig .client) clientAppScript
  let framesFor (code : Nat) (why : Bytes) : Frame :=
    Frame.connectionClose (vn code) (v 0 (by decide)) why
  let appFramesFor (code : Nat) (why : Bytes) : Frame :=
    Frame.connectionCloseApp (vn code) why
  let initCases : List (Nat × Bytes) :=
    [(0x00, []), (0x0a, reason), (0x1d, reasonB)]
  let initCheck (code : Nat) (why : Bytes) : List CheckCase :=
    let res? := clientSt?.map (fun st =>
      stepResult st emptyScript tClose (.close code why))
    let st? := stateOf? res?
    let acts? := actionsOf? res?
    let shape? := dataAndClose? acts?
    let d? := shape?.map (fun p => p.1)
    let parsed := parseLongFrom? (initialKeys? .client) 0 d?
    let expectedFrame := framesFor code why
    let expectedInfo := localInfo code why
    let tag := s!"transport-{code}"
    [ checkEq s!"{tag}/info" (some expectedInfo)
        (shape?.map (fun p => p.2))
    , checkEq s!"{tag}/close-info-local-frame-none" (some (some expectedInfo))
        (fieldOfState? st? (fun st => st.closeInfo))
    , checkEq s!"{tag}/status-closing" (some .closing)
        (fieldOfState? st? (fun st => st.status))
    , checkEq s!"{tag}/next-deadline" (some (some (deadlineOf tClose)))
        (fieldOfState? st? State.nextDeadline)
    , checkEq s!"{tag}/datagram-length" (some 1200)
        (d?.map (fun bs => bs.length))
    , checkEq s!"{tag}/header-type" (some .initial)
        (parsed.map (fun p => p.header.headerType))
    , checkEq s!"{tag}/dcid-bound"
        (fieldOfState? clientSt? (fun st => st.activeDcid))
        (parsed.map (fun p => p.header.dcid))
    , checkEq s!"{tag}/scid" (some clientScid)
        (parsed.map (fun p => p.header.scid))
    , checkEq s!"{tag}/frames" true
        (match parsed with
         | some p => paddingFramesOk p.frames p.plaintext [expectedFrame]
         | none => false)
    , checkEq s!"{tag}/plaintext" true
        (match parsed with
         | some p => plaintextPaddedOk p.plaintext [expectedFrame]
         | none => false)
    , checkEq s!"{tag}/frame-roundtrip" true (frameRoundtrip expectedFrame)
    , checkEq s!"{tag}/frame-type-byte" (some [0x1c])
        ((exceptOk? (encodeFrame expectedFrame)).map (fun bs => bs.take 1))
    ]
  let appCheck (code : Nat) (why : Bytes) : List CheckCase :=
    let res? := appClientSt?.map (fun st =>
      stepResult st clientAppScript tClose (.closeApplication code why))
    let st? := stateOf? res?
    let acts? := actionsOf? res?
    let shape? := dataAndClose? acts?
    let d? := shape?.map (fun p => p.1)
    let parsed := parseShortFrom? (derivedKeys? .aes128Gcm appSecretClient)
      (activeDcidLen appClientSt?) 0 d?
    let expectedFrame := appFramesFor code why
    let expectedInfo := localInfo code why
    let tag := s!"application-{code}"
    [ checkEq s!"{tag}/info" (some expectedInfo)
        (shape?.map (fun p => p.2))
    , checkEq s!"{tag}/close-info-local-frame-none" (some (some expectedInfo))
        (fieldOfState? st? (fun st => st.closeInfo))
    , checkEq s!"{tag}/status-closing" (some .closing)
        (fieldOfState? st? (fun st => st.status))
    , checkEq s!"{tag}/next-deadline" (some (some (deadlineOf tClose)))
        (fieldOfState? st? State.nextDeadline)
    , checkEq s!"{tag}/dcid-bound"
        (fieldOfState? appClientSt? (fun st => st.activeDcid))
        (parsed.map (fun p => p.header.dcid))
    , checkEq s!"{tag}/frames" true
        (match parsed with
         | some p => paddingFramesOk p.frames p.plaintext [expectedFrame]
         | none => false)
    , checkEq s!"{tag}/frame-roundtrip" true (frameRoundtrip expectedFrame)
    , checkEq s!"{tag}/frame-type-byte" (some [0x1d])
        ((exceptOk? (encodeFrame expectedFrame)).map (fun bs => bs.take 1))
    ]
  let transportFrame := framesFor 0x0a reason
  let appFrame := appFramesFor 0x0a reason
  let noKeyRes? := clientSt?.map (fun st =>
    stepResult st emptyScript tClose (.closeApplication 0x1d reason))
  let noKeySt? := stateOf? noKeyRes?
  let noKeyShape? := noKeyRes?.bind (fun r =>
    match r with
    | .ok (_, acts) =>
        match acts with
        | [.connectionClosed info] => some info
        | _ => none
    | .error _ => none)

  let idleClientScript : FakeScript :=
    { startReply := .ok [HandshakeEvent.output .plaintext c1] }
  let idleClientSt? := createState? (baseConfig .client (tpIdleMs 100)) idleClientScript
  let closeSt? := clientSt?.bind (fun st0 =>
    match stepResult st0 emptyScript tClose (.close 0x0a reason) with
    | .ok (st, _) => some st
    | .error _ => none)
  let closedCopy? := idleClientSt?.map (fun st =>
    { st with
        status := .closed
        closeInfo := some (localInfo 0 reason) })
  let wireCloseFrame := framesFor 0x0a reason
  let closeActs? := clientSt?.map (fun st0 =>
    resultActions? (stepResult st0 emptyScript tClose (.close 0x0a reason)))
  let closeD? := closeActs?.bind (fun a? => datagramAt? a? 0)
  let d0Parsed := parseLongFrom? (initialKeys? .client) 0 closeD?
  let firstTimerRes? := closeSt?.map (fun st =>
    stepResult st emptyScript (tClose + 1_000_000) .timerExpired)
  let firstTimerSt? := stateOf? firstTimerRes?
  let firstTimerActs? := actionsOf? firstTimerRes?
  let firstShape? := dataAndTimer? firstTimerActs?
  let d1? := firstShape?.map (fun p => p.1)
  let d1Parsed := parseLongFrom? (initialKeys? .client) 0 d1?
  let secondTimerRes? := firstTimerSt?.map (fun st =>
    stepResult st emptyScript (tClose + 2_000_000) .timerExpired)
  let secondTimerSt? := stateOf? secondTimerRes?
  let secondTimerActs? := actionsOf? secondTimerRes?
  let secondShape? := dataAndTimer? secondTimerActs?
  let d2? := secondShape?.map (fun p => p.1)
  let d2Parsed := parseLongFrom? (initialKeys? .client) 1 d2?
  let deadlineRes? := secondTimerSt?.map (fun st =>
    stepResult st emptyScript (deadlineOf tClose) .timerExpired)
  let deadlineSt? := stateOf? deadlineRes?
  let deadlineActs? := actionsOf? deadlineRes?
  let failTransportScript : FakeScript :=
    { emptyScript with abortReply := .error abortError }
  let failTransportSt? := createState? (baseConfig .client) failTransportScript
  let failTransportRes? := failTransportSt?.map (fun st =>
    stepResult st failTransportScript tClose (.close 0x0a reason))
  let failAppScript : FakeScript :=
    { clientAppScript with abortReply := .error abortError }
  let failAppSt? := createState? (baseConfig .client) failAppScript
  let failAppRes? := failAppSt?.map (fun st =>
    stepResult st failAppScript tClose (.closeApplication 0x1d reason))
  let failPeerScript : FakeScript :=
    { emptyScript with abortReply := .error abortError }
  let failPeerSt? := createState? (baseConfig .client) failPeerScript
  let rawPeerClose? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.connectionClose (v 0x0a (by decide)) (v 0 (by decide)) reason]
  let failPeerRes? := receiveOn? failPeerSt? failPeerScript t1 rawPeerClose?
  let peerSuccessSt? := createState? (baseConfig .client) emptyScript
  let peerSuccessRes? := receiveOn? peerSuccessSt? emptyScript t1 rawPeerClose?
  let peerCloseInfo : CloseInfo :=
    { errorCode := 0x0a, frameType := some 0, reason := reason, source := .peer }
  [ checkEq "frames/distinct" false (transportFrame == appFrame)
  , checkEq "frames/encoded-distinct" false
      ((exceptOk? (encodeFrame transportFrame)) == (exceptOk? (encodeFrame appFrame)))
  ]
  ++ (initCases.flatMap (fun pair => initCheck pair.1 pair.2))
  ++ ([(0x1d, reason), (0x00, [])].flatMap (fun pair => appCheck pair.1 pair.2))
  ++
  [ checkEq "no-key-app-close/only-close-action"
      (some (localInfo 0x1d reason))
      noKeyShape?
  , checkEq "no-key-app-close/status-closing" (some .closing)
      (fieldOfState? noKeySt? (fun st => st.status))
  , checkEq "no-key-app-close/close-info" (some (some (localInfo 0x1d reason)))
      (fieldOfState? noKeySt? (fun st => st.closeInfo))
  , checkEq "no-key-app-close/next-deadline"
      (some (some (deadlineOf tClose)))
      (fieldOfState? noKeySt? State.nextDeadline)
  , checkEq "no-key-app-close/bytes-sent-zero" (some 0)
      (fieldOfState? noKeySt? (fun st => st.bytesSent))
  , checkEq "no-key-app-close/app-next-pn-zero" (some 0)
      (fieldOfState? noKeySt? (fun st => st.applicationSpace.nextPacketNumber))

  , checkEq "next-deadline/idle-deadline" (some (some 100_000_000))
      (fieldOfState? idleClientSt? (fun st => st.idleDeadline))
  , checkEq "next-deadline/pto-present" (some true)
      (fieldOfState? idleClientSt? (fun st =>
        (st.initialSpace.recovery.ptoDeadline).isSome
          && (st.initialSpace.recovery.lossTime).isNone))
  , checkEq "next-deadline/initial-space-deadline-present" (some true)
      (fieldOfState? idleClientSt? (fun st =>
        (st.initialSpace.nextDeadline).isSome))
  , checkEq "next-deadline/idle-bound"
      (fieldOfState? idleClientSt? (fun st => st.idleDeadline))
      (fieldOfState? idleClientSt? State.nextDeadline)
  , checkEq "next-deadline/minimum-relation" (some true)
      (fieldOfState? idleClientSt? (fun st =>
        State.nextDeadline st == minOption st.idleDeadline (spacesNextDeadline st)
          && State.nextDeadline st == some 100_000_000))
  , checkEq "next-deadline/idle-none-earliest-recovery" (some true)
      (fieldOfState? idleClientSt? (fun st =>
        let copy := { st with idleDeadline := none }
        State.nextDeadline copy == spacesNextDeadline st
          && (spacesNextDeadline st).isSome))
  , checkEq "next-deadline/idle-late-earliest-recovery" (some true)
      (fieldOfState? idleClientSt? (fun st =>
        let copy := { st with idleDeadline := some 2_000_000_000 }
        State.nextDeadline copy == spacesNextDeadline st
          && State.nextDeadline copy == some 1_024_000_000))
  , checkEq "next-deadline/closed-none" (some (none : Option Time))
      (fieldOfState? closedCopy? State.nextDeadline)
  , checkEq "next-deadline/closing-drain"
      (some (some (deadlineOf tClose)))
      (fieldOfState? closeSt? State.nextDeadline)

  , checkEq "close-retransmit/first-datagram-length" (some 1200)
      (closeD?.map (fun bs => bs.length))
  , checkEq "close-retransmit/first-pn" (some 0) (d0Parsed.map (fun p => p.fullPn))
  , checkEq "close-retransmit/first-frames" true
      (match d0Parsed with
       | some p => paddingFramesOk p.frames p.plaintext [wireCloseFrame]
       | none => false)
  , checkEq "close-retransmit/first-pn-relation"
      (some 0)
      (fieldOfState? closeSt? (fun _ => 0))
  , checkEq "close-retransmit/second-shape" true
      (match firstShape? with
       | some (_, deadline) => deadline == deadlineOf tClose
       | none => false)
  , checkEq "close-retransmit/second-pn-relation"
      (fieldOfState? closeSt? (fun st => st.initialSpace.nextPacketNumber))
      (d1Parsed.map (fun p => p.fullPn))
  , checkEq "close-retransmit/second-datagram-length" (some 1200)
      (d1?.map (fun bs => bs.length))
  , checkEq "close-retransmit/second-frames" true
      (match d1Parsed with
       | some p => paddingFramesOk p.frames p.plaintext [wireCloseFrame]
       | none => false)
  , checkEq "close-retransmit/third-shape" true
      (match secondShape? with
       | some (_, deadline) => deadline == deadlineOf tClose
       | none => false)
  , checkEq "close-retransmit/third-pn-relation"
      (fieldOfState? firstTimerSt? (fun st => st.initialSpace.nextPacketNumber))
      (d2Parsed.map (fun p => p.fullPn))
  , checkEq "close-retransmit/third-datagram-length" (some 1200)
      (d2?.map (fun bs => bs.length))
  , checkEq "close-retransmit/third-frames" true
      (match d2Parsed with
       | some p => paddingFramesOk p.frames p.plaintext [wireCloseFrame]
       | none => false)
  , checkEq "close-retransmit/after-second-next-pn" (some 3)
      (fieldOfState? secondTimerSt?
        (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "close-retransmit/deadline-closed" (some .closed)
      (fieldOfState? deadlineSt? (fun st => st.status))
  , checkEq "close-retransmit/deadline-actions-empty" (some true)
      (deadlineActs?.map (fun acts => acts == []))
  , checkEq "close-retransmit/deadline-close-info"
      (some (some (localInfo 0x0a reason)))
      (fieldOfState? deadlineSt? (fun st => st.closeInfo))
  , checkEq "close-retransmit/deadline-next-deadline-none"
      (some (none : Option Time))
      (fieldOfState? deadlineSt? State.nextDeadline)
  , checkEq "close-retransmit/deadline-well-formed" (some true)
      (fieldOfState? deadlineSt? (fun st => decide (State.WellFormed st)))
  , checkEq "fail-abort/local-transport-error" (some (.handshake abortError))
      (errorOf? failTransportRes?)
  , checkEq "fail-abort/local-transport-no-state" (none : Option (State FakeSession))
      (stateOf? failTransportRes?)
  , checkEq "fail-abort/local-transport-no-actions" (none : Option (List Action))
      (actionsOf? failTransportRes?)
  , checkEq "fail-abort/local-application-error" (some (.handshake abortError))
      (errorOf? failAppRes?)
  , checkEq "fail-abort/local-application-no-state" (none : Option (State FakeSession))
      (stateOf? failAppRes?)
  , checkEq "fail-abort/local-application-no-actions" (none : Option (List Action))
      (actionsOf? failAppRes?)
  , checkEq "fail-abort/peer-error" (some (.handshake abortError))
      (errorOf? failPeerRes?)
  , checkEq "fail-abort/peer-no-state" (none : Option (State FakeSession))
      (stateOf? failPeerRes?)
  , checkEq "fail-abort/peer-no-actions" (none : Option (List Action))
      (actionsOf? failPeerRes?)
  , checkEq "pair/local-transport-closing" (some .closing)
      (fieldOfState? (stateOf? (clientSt?.map (fun st =>
        stepResult st emptyScript tClose (.close 0x0a reason)))) (fun st => st.status))
  , checkEq "pair/local-application-closing" (some .closing)
      (fieldOfState? (stateOf? (appClientSt?.map (fun st =>
        stepResult st clientAppScript tClose (.closeApplication 0x1d reason))))
        (fun st => st.status))
  , checkEq "pair/peer-close-actions" (some [.connectionClosed peerCloseInfo])
      (actionsOf? peerSuccessRes?)
  , checkEq "pair/peer-close-status" (some .closed)
      (fieldOfState? (stateOf? peerSuccessRes?) (fun st => st.status))
  , checkEq "pair/peer-close-info" (some (some peerCloseInfo))
      (fieldOfState? (stateOf? peerSuccessRes?) (fun st => st.closeInfo))
  , checkEq "pair/peer-close-session-aborted" (some true)
      ((stateOf? peerSuccessRes?).map (fun st =>
        st.session.map (fun s => s.aborted) == some true))
  ]

/-! ## Group 3: idle deadline relations -/

private def idleDeadlineCases : List CheckCase :=
  let createCheck (tag : String) (role : Endpoint) (ms? : Option Nat) : List CheckCase :=
    let tp := match ms? with
      | none => {}
      | some ms => tpIdleMs ms
    let st? := createState? (baseConfig role tp) emptyScript
    let expected := match ms? with
      | none => none
      | some 0 => none
      | some ms => some (ms * 1_000_000)
    [ checkEq s!"{tag}/deadline" (some expected)
        (fieldOfState? st? (fun st => st.idleDeadline))
    , checkEq s!"{tag}/next-deadline" (some expected)
        (fieldOfState? st? State.nextDeadline)
    , checkEq s!"{tag}/last-activity" (some 0)
        (fieldOfState? st? (fun st => st.lastActivity))
    ]
  let completionCases : List (String × Option Nat × Option Nat × Option Time) :=
    [ ("completion/local100-peer300", some 100, some 300, some 100_000_000)
    , ("completion/local800-peer200", some 800, some 200, some 200_000_000)
    , ("completion/local0-peer700", some 0, some 700, some 700_000_000)
    , ("completion/local500-peer0", some 500, some 0, some 500_000_000)
    , ("completion/local0-peer0", some 0, some 0, none)
    , ("completion/absent-absent", none, none, none)
    , ("completion/absent-peer300", none, some 300, some 300_000_000)
    , ("completion/local5000-peer5000", some 5000, some 5000, some 5_000_000_000)
    ]
  let rawHello? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 sInit]
  let completeState? (localMs : Option Nat) (peerMs : Option Nat) :
      Option (State FakeSession) :=
    let tp := match localMs with
      | none => {}
      | some ms => tpIdleMs ms
    let cfg := baseConfig .server tp
    let script := serverCompletionScript (clientTpWithIdle peerMs)
    match createState? cfg script, rawHello? with
    | some st, some bs =>
        match stepResult st script t1 (.receiveDatagram bs) with
        | .ok (st', _) => some st'
        | .error _ => none
    | _, _ => none
  let completionCheck (tag : String) (localMs peerMs : Option Nat)
      (expectedOffset : Option Time) : List CheckCase :=
    let st? := completeState? localMs peerMs
    let expectedDeadline := expectedOffset.map (fun ns => t1 + ns)
    let hasIdle := expectedOffset.isSome
    [ checkEq s!"{tag}/established" (some true)
        (fieldOfState? st? (fun st => st.status == .established
          && st.handshakeComplete))
    , checkEq s!"{tag}/last-activity" (some t1)
        (fieldOfState? st? (fun st => st.lastActivity))
    , checkEq s!"{tag}/deadline" (some expectedDeadline)
        (fieldOfState? st? (fun st => st.idleDeadline))
    , checkEq s!"{tag}/deadline-relation" (some true)
        (fieldOfState? st? (fun st =>
          expectedIdleOffset localMs peerMs == expectedOffset
            && (match expectedOffset with
                | none => st.idleDeadline == none
                | some ns =>
                    st.idleDeadline == some (st.lastActivity + ns))))
    , checkEq s!"{tag}/next-deadline-minimum" (some true)
        (fieldOfState? st? (fun st =>
          State.nextDeadline st
              == minOption st.idleDeadline (spacesNextDeadline st)
            && spacesNextDeadline st == st.applicationSpace.nextDeadline
            && (st.applicationSpace.nextDeadline).isSome
            && (if hasIdle then true else st.idleDeadline == none)))
    ]
  let sendSt? := createState? (baseConfig .client (tpIdleMs 1000)) clientAppScript
  let sendBaseSt? := sendSt?.map (fun st => { st with currentTime := tSend })
  let ackFrame := Frame.ack (v 0 (by decide)) (v 0 (by decide)) (v 0 (by decide)) []
  let sendResult? (frames : List Frame) :
      Option (Except ConnectionError (State FakeSession × Bytes)) :=
    sendBaseSt?.map (fun st =>
      State.assembleDatagram testPrimitives st .application frames)
  let sendCheck (tag : String) (frames : List Frame) (ackEliciting : Bool) :
      List CheckCase :=
    let pair? := assembleOk? (sendResult? frames)
    let expectedActivity := if ackEliciting then tSend else 0
    let expectedDeadline :=
      if ackEliciting then some (tSend + 1_000_000_000) else some 1_000_000_000
    [ checkEq s!"{tag}/admitted" (some true) (some pair?.isSome)
    , checkEq s!"{tag}/bytes-sent-relation" true
        (match sendBaseSt?, pair? with
         | some st, some (st', d) => st'.bytesSent == st.bytesSent + d.length
         | _, _ => false)
    , checkEq s!"{tag}/next-pn-relation" true
        (match sendBaseSt?, pair? with
         | some st, some (st', _) =>
             st'.applicationSpace.nextPacketNumber
               == st.applicationSpace.nextPacketNumber + 1
         | _, _ => false)
    , checkEq s!"{tag}/encrypted-relation" true
        (match sendBaseSt?, pair? with
         | some st, some (st', _) =>
             (st'.keysAt .oneRtt).send.map (fun s => s.encrypted)
               == (st.keysAt .oneRtt).send.map (fun s => s.encrypted + 1)
         | _, _ => false)
    , checkEq s!"{tag}/last-activity" (some expectedActivity)
        (pair?.map (fun p => p.1.lastActivity))
    , checkEq s!"{tag}/idle-deadline" (some expectedDeadline)
        (pair?.map (fun p => p.1.idleDeadline))
    , checkEq s!"{tag}/recovery-relation" true
        (match pair? with
         | some (st', d) =>
             if ackEliciting then
               st'.applicationSpace.recovery.sent ==
                 [{ packetNumber := 0, sentAt := tSend, size := d.length,
                    ackEliciting := true }]
             else if frames == [Frame.padding] || frames == [] then
               st'.applicationSpace.recovery.sent ==
                 [{ packetNumber := 0, sentAt := tSend, size := d.length,
                    ackEliciting := false }]
             else st'.applicationSpace.recovery.sent == []
         | none => false)
    , checkEq s!"{tag}/well-formed" (some true)
        (pair?.map (fun p => decide (State.WellFormed p.1)))
    ]
  let recvSt? := createState? (baseConfig .client (tpIdleMs 700)) emptyScript
  let raw0? := rawInitial? initialServerKeys clientScid serverScid 0 [Frame.padding]
  let raw1? := rawInitial? initialServerKeys clientScid serverScid 1 [Frame.padding]
  let recv0? := receiveOn? recvSt? emptyScript tHalf raw0?
  let recv0St? := stateOf? recv0?
  let recv1? := receiveOn? recv0St? emptyScript t2 raw1?
  let recv1St? := stateOf? recv1?
  let timerRes? := recv1St?.map (fun st =>
    stepResult st emptyScript (t2 + 100_000_000) .timerExpired)
  let idleInfoV : CloseInfo :=
    { errorCode := 0, frameType := none, reason := [], source := .idleTimeout }
  let failIdleScript : FakeScript :=
    { emptyScript with abortReply := .error abortError }
  let failIdleSt? := createState? (baseConfig .client (tpIdleMs 700)) failIdleScript
  let failIdleRes? := failIdleSt?.map (fun st =>
    stepResult st failIdleScript 1_000_000_000 .timerExpired)
  let successIdleSt? := createState? (baseConfig .client (tpIdleMs 700)) emptyScript
  let successIdleRes? := successIdleSt?.map (fun st =>
    stepResult st emptyScript 1_000_000_000 .timerExpired)
  [ ]
  ++ createCheck "create/client-1500" .client (some 1500)
  ++ createCheck "create/server-1500" .server (some 1500)
  ++ createCheck "create/client-1" .client (some 1)
  ++ createCheck "create/server-250" .server (some 250)
  ++ createCheck "create/client-zero" .client (some 0)
  ++ createCheck "create/server-zero" .server (some 0)
  ++ createCheck "create/client-absent" .client none
  ++ createCheck "create/server-absent" .server none
  ++ completionCases.flatMap (fun c =>
    completionCheck c.1 c.2.1 c.2.2.1 c.2.2.2)
  ++ sendCheck "send-ack" [ackFrame] false
  ++ sendCheck "send-padding" [Frame.padding] false
  ++ sendCheck "send-empty" [] false
  ++ sendCheck "send-ping" [Frame.ping] true
  ++ sendCheck "send-stream"
      [Frame.stream (v 0 (by decide)) (v 0 (by decide)) false [0x61]] true
  ++
  [ checkEq "receipt/first-last-activity" (some tHalf)
      (fieldOfState? recv0St? (fun st => st.lastActivity))
  , checkEq "receipt/first-deadline" (some (some (tHalf + 700_000_000)))
      (fieldOfState? recv0St? (fun st => st.idleDeadline))
  , checkEq "receipt/second-last-activity" (some t2)
      (fieldOfState? recv1St? (fun st => st.lastActivity))
  , checkEq "receipt/second-deadline" (some (some (t2 + 700_000_000)))
      (fieldOfState? recv1St? (fun st => st.idleDeadline))
  , checkEq "receipt/timer-before-deadline-rearms"
      (recv1St?.map (fun st =>
        (.ok (st, [.armTimer (t2 + 700_000_000)]) :
          Except ConnectionError (State FakeSession × List Action))))
      timerRes?
  , checkEq "idle-fail-abort/error" (some (.handshake abortError))
      (errorOf? failIdleRes?)
  , checkEq "idle-fail-abort/no-state" (none : Option (State FakeSession))
      (stateOf? failIdleRes?)
  , checkEq "idle-fail-abort/no-actions" (none : Option (List Action))
      (actionsOf? failIdleRes?)
  , checkEq "pair/idle-expiry-actions" (some [.connectionClosed idleInfoV])
      (actionsOf? successIdleRes?)
  , checkEq "pair/idle-expiry-status" (some .closed)
      (fieldOfState? (stateOf? successIdleRes?) (fun st => st.status))
  , checkEq "pair/idle-expiry-close-info" (some (some idleInfoV))
      (fieldOfState? (stateOf? successIdleRes?) (fun st => st.closeInfo))
  , checkEq "pair/idle-expiry-session-aborted" (some true)
      ((stateOf? successIdleRes?).map (fun st =>
        st.session.map (fun s => s.aborted) == some true))
  ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/anti-amplification-budget",
      cases := antiAmplificationBudgetCases }
  , { name := "vector/connection-engine/close-wire-frames",
      cases := closeWireCases }
  , { name := "vector/connection-engine/idle-deadline-relations",
      cases := idleDeadlineCases }
  ]

end Close
end ConnectionEngine
end Vectors
end QuicCheck
