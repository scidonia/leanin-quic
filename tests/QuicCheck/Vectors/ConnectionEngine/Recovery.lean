import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine recovery helper checks

Direct public-API checks for `Quic.Connection.Engine` recovery behavior: sent-packet and
in-flight accounting in `State.assembleDatagram`, ACK frame round-trip decoding against
`decodeAck`, congestion-window send gating, timer deadline relations, and client peer-address
validation transitions.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine
namespace Recovery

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

private def c1 : Bytes := [0x63, 0x31, 0x01]
private def c2 : Bytes := [0x63, 0x32, 0x02]
private def byteX : Bytes := [0x78]

private def secretBytes (n : Nat) : Bytes := List.replicate 32 (UInt8.ofNat n)
private def hsSecretClient : Bytes := secretBytes 0x31
private def hsSecretServer : Bytes := secretBytes 0x32
private def appSecretServer : Bytes := secretBytes 0x34

private def secretEvent (phase : TlsPhase) (direction : Direction) (suite : CipherSuite)
    (secret : Bytes) : HandshakeEvent :=
  .secret { phase := phase, direction := direction, suite := suite, secret := secret }

private def unitHandshake : Handshake Unit :=
  { start := fun _ => .ok ((), [])
    feed := fun _ _ _ => .ok ((), [])
    drain := fun _ => .ok ((), [])
    abort := fun _ => .ok ((), []) }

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

private def clientConfig : Config :=
  { role := .client
    localTransportParameters := {}
    initialDcid := dcid
    localInitialScid := clientScid
    originalDcid := dcid }

private def serverConfig : Config :=
  { role := .server
    localTransportParameters := {}
    initialDcid := dcid
    localInitialScid := serverScid
    originalDcid := dcid }

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok value => some value
  | .error _ => none

private def okFlag (r : Except ConnectionError (State FakeSession × List Action)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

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

private def actionsResultOf? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) :
    Option (Except ConnectionError (List Action)) :=
  res?.map fun r =>
    match r with
    | .ok (_, actions) => .ok actions
    | .error e => .error e

private def createResult (cfg : Config) (script : FakeScript) :
    Except ConnectionError (State FakeSession × List Action) :=
  create cfg testPrimitives (scriptedHandshake script)

private def createState? (cfg : Config) (script : FakeScript) :
    Option (State FakeSession) :=
  resultState? (createResult cfg script)

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def stepAt? (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (event : Event) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  st?.map (fun st => step testPrimitives (scriptedHandshake script) now st event)

private def receiveAt? (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (raw? : Option Bytes) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, raw? with
  | some st, some bs =>
      some (step testPrimitives (scriptedHandshake script) now st (.receiveDatagram bs))
  | _, _ => none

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
  actions?.bind (fun actions =>
    nth? (actions.filterMap fun | .sendDatagram d => some d | _ => none) i)

private def assembleStep? (st? : Option (State FakeSession)) (space : PacketNumberSpace)
    (frames : List Frame) : Option (State FakeSession × Bytes) :=
  st?.bind (fun st =>
    match State.assembleDatagram testPrimitives st space frames with
    | .ok pair => some pair
    | .error _ => none)

private def assembleInvalidState? (st? : Option (State FakeSession)) (space : PacketNumberSpace)
    (frames : List Frame) : Bool :=
  match st? with
  | none => false
  | some st =>
      match State.assembleDatagram testPrimitives st space frames with
      | .error .invalidState => true
      | _ => false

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

private def parseLong? (prim : CryptoPrimitives) (recvKeys : PacketKeys) (largest : Nat)
    (bs : Bytes) : Option ParsedLong :=
  match longLayout bs with
  | none => none
  | some (pnOffset, packetEnd) =>
      let packetBytes := bs.take packetEnd
      let rest := bs.drop packetEnd
      match removeHeaderProtection prim recvKeys pnOffset packetBytes with
      | .error _ => none
      | .ok unmasked =>
          match decodeLongHeader unmasked with
          | .error _ => none
          | .ok (h, body, _) =>
              let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
              let aad := unmasked.take (unmasked.length - body.length)
              match openPayload prim recvKeys fullPn aad body with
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

private def ackFrame (largest delay first : Nat) (ranges : List (Nat × Nat)) : Frame :=
  .ack (vn largest) (vn delay) (vn first) (ranges.map (fun pair => (vn pair.1, vn pair.2)))

private def ackFramesMatch? (st : State FakeSession) (space : PacketNumberSpace) (now : Time)
    (plaintext : Bytes) (frames : List Frame) : Bool :=
  match AckRanges.frameFields (st.packetSpace space).ack now with
  | none => false
  | some fields =>
      match ackFrameFromFields? fields with
      | none => false
      | some frame =>
          match encodeFrameList [frame] with
          | none => false
          | some encoded =>
              plaintext == encoded ++
                  List.replicate (plaintext.length - encoded.length) (0 : UInt8)
                && frames == [frame] ++
                  List.replicate (plaintext.length - encoded.length) Frame.padding

private def rawAckFields (frames : List Frame) :
    Option (Nat × Nat × Nat × List (Nat × Nat)) :=
  match frames with
  | Frame.ack largest delay first ranges :: _ =>
      some (largest.value, delay.value, first.value,
        ranges.map (fun pair => (pair.1.value, pair.2.value)))
  | _ => none

private def parsedAckDecoded? (exponent : Nat) (frames : List Frame) :
    Option (Except AckError ReceivedAck) :=
  match rawAckFields frames with
  | none => none
  | some (largest, delay, first, ranges) =>
      some (decodeAck exponent largest delay first ranges)

private def initialFrameMatches? (keys? : Option PacketKeys) (expectedPn : Nat)
    (expectedDcid expectedScid : Bytes) (expectedFrame : Frame) (bytes : Bytes) : Bool :=
  let largest := if expectedPn == 0 then 0 else expectedPn - 1
  match keys? with
  | none => false
  | some keys =>
      match parseLong? testPrimitives keys largest bytes with
      | none => false
      | some p =>
          match encodeFrameList [expectedFrame] with
          | none => false
          | some enc =>
              p.header.headerType == .initial && p.fullPn == expectedPn
                && p.header.dcid == expectedDcid && p.header.scid == expectedScid
                && p.header.token == [] && p.rest == []
                && bytes.length == 1200
                && p.plaintext == enc ++
                    List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
                && p.frames == [expectedFrame] ++
                    List.replicate (p.plaintext.length - enc.length) Frame.padding

private def probeAndArmOk (actions? : Option (List Action)) (expectedNext : Time) : Bool :=
  match actions? with
  | some [.sendDatagram _, .armTimer next] => next == expectedNext
  | _ => false

private def allSpacesValidated (st : State FakeSession) : Bool :=
  st.initialSpace.recovery.peerCompletedAddressValidation
    && st.handshakeSpace.recovery.peerCompletedAddressValidation
    && st.applicationSpace.recovery.peerCompletedAddressValidation

private def allSpacesUnvalidated (st : State FakeSession) : Bool :=
  !st.initialSpace.recovery.peerCompletedAddressValidation
    && !st.handshakeSpace.recovery.peerCompletedAddressValidation
    && !st.applicationSpace.recovery.peerCompletedAddressValidation

/-! ## Group: recovery-sent-accounting -/

private def sentAccountingCases : List CheckCase :=
  let emptyScript : FakeScript := { startReply := .ok [] }
  let st0? := createState? clientConfig emptyScript
  let cryptoStep := assembleStep? st0? .initial [Frame.crypto off0 c1]
  let cryptoSt? := cryptoStep.map (fun p => p.1)
  let cryptoD? := cryptoStep.map (fun p => p.2)
  let cryptoOk :=
    match cryptoSt?, cryptoD? with
    | some st, some d =>
        some (d.length == 1200
          && st.initialSpace.nextPacketNumber == 1
          && st.bytesSent == d.length
          && st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d.length,
                    ackEliciting := true }]
          && st.initialSpace.recovery.largestSent == some 0
          && st.initialSpace.recovery.largestAcked == none
          && st.initialSpace.recovery.lossTime == none
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.recovery.congestion.cwnd == kInitialWindow 1200
          && st.initialSpace.sentFrames
              == [{ packetNumber := 0, frames := [Frame.crypto off0 c1] }]
          && st.initialSpace.recovery.maxAckDelay == 25_000_000
          && st.initialSpace.recovery.ptoDeadline
              == some (RttState.pto RttState.initial
                  st.initialSpace.recovery.maxAckDelay 0)
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let paddingStep := assembleStep? st0? .initial [Frame.padding]
  let paddingSt? := paddingStep.map (fun p => p.1)
  let paddingD? := paddingStep.map (fun p => p.2)
  let paddingOk :=
    match paddingSt?, paddingD? with
    | some st, some d =>
        some (st.initialSpace.recovery.sent
            == [{ packetNumber := 0, sentAt := 0, size := d.length,
                  ackEliciting := false }]
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.cwnd == kInitialWindow 1200
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let ackOnlyStep := assembleStep? st0? .initial [ackFrame 0 0 0 []]
  let ackOnlySt? := ackOnlyStep.map (fun p => p.1)
  let ackOnlyD? := ackOnlyStep.map (fun p => p.2)
  let ackOnlyOk :=
    match ackOnlySt?, ackOnlyD? with
    | some st, some d =>
        some (d.length == 1200
          && st.initialSpace.nextPacketNumber == 1
          && st.bytesSent == d.length
          && st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d.length,
                    ackEliciting := false }]
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.recovery.largestSent == some 0
          && st.initialSpace.recovery.ptoDeadline == none
          && st.initialSpace.recovery.congestion.cwnd == kInitialWindow 1200
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let emptyStep := assembleStep? st0? .initial []
  let emptySt? := emptyStep.map (fun p => p.1)
  let emptyD? := emptyStep.map (fun p => p.2)
  let emptyOk :=
    match emptySt?, emptyD? with
    | some st, some d =>
        some (d.length == 1200
          && st.initialSpace.nextPacketNumber == 1
          && st.bytesSent == d.length
          && st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d.length,
                    ackEliciting := false }]
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.recovery.largestSent == some 0
          && st.initialSpace.recovery.ptoDeadline == none
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let hsKeyScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .handshake .client .aes128GcmSha256 hsSecretClient] :
          Except HandshakeError (List HandshakeEvent)) }
  let hsSt0? := createState? clientConfig hsKeyScript
  let ack0 : Frame := ackFrame 0 0 0 []
  let hsAckStep := assembleStep? hsSt0? .handshake [ack0]
  let hsAckSt? := hsAckStep.map (fun p => p.1)
  let hsAckD? := hsAckStep.map (fun p => p.2)
  let hsAckParsed :=
    match hsAckD?, derivedKeys? .aes128Gcm hsSecretClient with
    | some d, some keys => parseLong? testPrimitives keys 0 d
    | _, _ => none
  let hsAckOk :=
    match hsAckSt?, hsAckD?, hsAckParsed with
    | some st, some d, some p =>
        let encoded := (encodeFrameList [ack0]).getD []
        some (d.length < 1200
          && st.handshakeSpace.recovery.sent == []
          && st.handshakeSpace.sentFrames == []
          && st.handshakeSpace.recovery.congestion.bytesInFlight == 0
          && st.handshakeSpace.nextPacketNumber == 1
          && st.bytesSent == d.length
          && decide (PacketSpace.WellFormed st.handshakeSpace)
          && p.header.headerType == .handshake && p.fullPn == 0
          && p.header.dcid == dcid && p.header.scid == clientScid
          && p.header.token == [] && p.rest == []
          && p.plaintext == encoded
          && p.frames == [ack0])
    | _, _, _ => none
  let hsEmptyStep := assembleStep? hsSt0? .handshake []
  let hsEmptySt? := hsEmptyStep.map (fun p => p.1)
  let hsEmptyD? := hsEmptyStep.map (fun p => p.2)
  let hsEmptyParsed :=
    match hsEmptyD?, derivedKeys? .aes128Gcm hsSecretClient with
    | some d, some keys => parseLong? testPrimitives keys 0 d
    | _, _ => none
  let sampleMin := 20 - packetNumberLength 0 none - AeadAlgorithm.tagLength .aes128Gcm
  let hsEmptyOk :=
    match hsEmptySt?, hsEmptyD?, hsEmptyParsed with
    | some st, some d, some p =>
        some (st.handshakeSpace.recovery.sent
            == [{ packetNumber := 0, sentAt := 0, size := d.length,
                  ackEliciting := false }]
          && st.handshakeSpace.sentFrames == []
          && st.handshakeSpace.recovery.congestion.bytesInFlight == d.length
          && st.handshakeSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.handshakeSpace.recovery.sent
          && st.handshakeSpace.recovery.largestSent == some 0
          && st.handshakeSpace.recovery.ptoDeadline == none
          && decide (PacketSpace.WellFormed st.handshakeSpace)
          && p.plaintext.length == sampleMin
          && p.plaintext == List.replicate sampleMin (0 : UInt8)
          && p.frames == List.replicate sampleMin Frame.padding)
    | _, _, _ => none
  let hsPadStep := assembleStep? hsSt0? .handshake [Frame.padding]
  let hsPadSt? := hsPadStep.map (fun p => p.1)
  let hsPadD? := hsPadStep.map (fun p => p.2)
  let hsPadParsed :=
    match hsPadD?, derivedKeys? .aes128Gcm hsSecretClient with
    | some d, some keys => parseLong? testPrimitives keys 0 d
    | _, _ => none
  let hsPadOk :=
    match hsPadSt?, hsPadD?, hsPadParsed with
    | some st, some d, some p =>
        some (st.handshakeSpace.recovery.sent
            == [{ packetNumber := 0, sentAt := 0, size := d.length,
                  ackEliciting := false }]
          && st.handshakeSpace.sentFrames == []
          && st.handshakeSpace.recovery.congestion.bytesInFlight == d.length
          && st.handshakeSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.handshakeSpace.recovery.sent
          && decide (PacketSpace.WellFormed st.handshakeSpace)
          && p.plaintext.length == sampleMin
          && p.frames == List.replicate sampleMin Frame.padding)
    | _, _, _ => none
  let padAckStep := assembleStep? st0? .initial [Frame.padding, ackFrame 0 0 0 []]
  let padAckSt? := padAckStep.map (fun p => p.1)
  let padAckD? := padAckStep.map (fun p => p.2)
  let padAckOk :=
    match padAckSt?, padAckD? with
    | some st, some d =>
        some (st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d.length,
                    ackEliciting := false }]
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let pingStep := assembleStep? st0? .initial [Frame.ping]
  let pingSt? := pingStep.map (fun p => p.1)
  let pingD? := pingStep.map (fun p => p.2)
  let pingOk :=
    match pingSt?, pingD? with
    | some st, some d =>
        some (st.initialSpace.sentFrames
            == [{ packetNumber := 0, frames := [Frame.ping] }]
          && st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d.length,
                    ackEliciting := true }]
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let mixedStep := assembleStep? st0? .initial [ackFrame 0 0 0 [], Frame.crypto off0 c1]
  let mixedSt? := mixedStep.map (fun p => p.1)
  let mixedD? := mixedStep.map (fun p => p.2)
  let mixedOk :=
    match mixedSt?, mixedD? with
    | some st, some d =>
        some (st.initialSpace.sentFrames
            == [{ packetNumber := 0,
                  frames := [ackFrame 0 0 0 [], Frame.crypto off0 c1] }]
          && st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d.length,
                    ackEliciting := true }]
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && decide (PacketSpace.WellFormed st.initialSpace))
    | _, _ => none
  let t1 : Time := 1_000_000
  let stepScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent))
      feedReplies := [.ok [HandshakeEvent.output .plaintext c2]] }
  let stepSt0? := createState? clientConfig stepScript
  let stepRaw? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 byteX]
  let stepRes? := receiveAt? stepSt0? stepScript t1 stepRaw?
  let stepSt? := stepRes?.bind resultState?
  let stepActions? := stepRes?.bind resultActions?
  let stepD0? := datagramAt? stepActions? 0
  let stepAckOk :=
    match stepSt?, stepActions? with
    | some st, some actions =>
        actions.length == 2 && allSendDatagrams actions
          && initialFrameMatches? (initialKeys? .client) 1 serverScid clientScid
              (Frame.crypto (vn c1.length) c2) ((datagramAt? (some actions) 0).getD [])
          && match datagramAt? (some actions) 1 with
             | some d =>
                 match parseLong? testPrimitives initialClientKeys 1 d with
                 | some p =>
                     p.header.headerType == .initial && p.fullPn == 2
                       && p.header.dcid == serverScid && p.header.scid == clientScid
                       && p.rest == [] && d.length == 1200
                       && ackFramesMatch? st .initial t1 p.plaintext p.frames
                 | none => false
             | none => false
    | _, _ => false
  let stepSentOk :=
    match stepSt?, stepD0? with
    | some st, some d0 =>
        let sent := st.initialSpace.recovery.sent
        some (d0.length == 1200
          && sent
              == [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
                 , { packetNumber := 1, sentAt := t1, size := 1200, ackEliciting := true }
                 , { packetNumber := 2, sentAt := t1, size := 1200, ackEliciting := false } ]
          && sent.map (fun p => p.sentAt) == [0, t1, t1]
          && sent.length == 3
          && st.initialSpace.sentFrames
              == [ { packetNumber := 0, frames := [Frame.crypto off0 c1] }
                 , { packetNumber := 1, frames := [Frame.crypto (vn c1.length) c2] } ]
          && st.initialSpace.sentFrames.all (fun sf => sf.packetNumber != 2))
    | _, _ => none
  let directStep := assembleStep? st0? .initial [Frame.crypto off0 c2]
  let directSt? := directStep.map (fun p => p.1)
  let directD? := directStep.map (fun p => p.2)
  let directOk :=
    match directSt?, directD? with
    | some st, some d =>
        some (st.initialSpace.recovery.sent
            == [{ packetNumber := 0, sentAt := 0, size := d.length,
                  ackEliciting := true }])
    | _, _ => none
  [ checkEq "fresh/created" true st0?.isSome
  , checkEq "crypto/accounting" (some true) cryptoOk
  , checkEq "padding/accounting" (some true) paddingOk
  , checkEq "ack-only/accounting" (some true) ackOnlyOk
  , checkEq "empty/accounting" (some true) emptyOk
  , checkEq "sent-frames/padding-ack-not-retained" (some true) padAckOk
  , checkEq "non-initial/ack-accounting" (some true) hsAckOk
  , checkEq "non-initial/empty-accounting" (some true) hsEmptyOk
  , checkEq "non-initial/padding-accounting" (some true) hsPadOk
  , checkEq "sent-frames/ping-retained" (some true) pingOk
  , checkEq "sent-frames/mixed-retained" (some true) mixedOk
  , checkEq "step/receive-ok" (some true) (stepRes?.map okFlag)
  , checkEq "step/actions-two-send" (some true) stepAckOk
  , checkEq "step/sent-time" (some true) stepSentOk
  , checkEq "step/send-timestamp-not-zero" true
      (match fieldOfState? stepSt? (fun st =>
          st.initialSpace.recovery.sent.any (fun p => p.sentAt == t1)) with
       | some b => b
       | none => false)
  , checkEq "direct/sent-time-zero" (some true) directOk
  ]

/-! ## Group: recovery-ack-frame-roundtrip -/

private def ackRoundtripCases : List CheckCase :=
  let t1 : Time := 1_000_000
  let t2 : Time := 5_000_000
  let expCfg : Config :=
    { clientConfig with
        localTransportParameters := { ackDelayExponent := some (v 2 (by decide)) } }
  let expScript : FakeScript := { startReply := .ok [] }
  let st0? := createState? expCfg expScript
  let raw2? := rawInitial? initialServerKeys clientScid serverScid 2 [Frame.ping]
  let res1? := receiveAt? st0? expScript t1 raw2?
  let st1? := res1?.bind resultState?
  let actions1? := res1?.bind resultActions?
  let ackD1? := datagramAt? actions1? 0
  let parsed1 :=
    match ackD1?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let decoded1? := parsed1.bind (fun p => parsedAckDecoded? 2 p.frames)
  let fields1? := parsed1.bind (fun p => rawAckFields p.frames)
  let expected1Explicit : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 0, largestAcked := 2 }
  let expectedFromState1? :=
    match st1? with
    | none => none
    | some st =>
        match AckRanges.frameFields st.initialSpace.ack t1 with
        | none => none
        | some f =>
            match decodeAck 2 f.largestAcked f.ackDelayRaw f.firstAckRange f.ranges with
            | .ok ack => some (.ok ack)
            | .error e => some (.error e)
  let raw1? := rawInitial? initialServerKeys clientScid serverScid 1 [Frame.ping]
  let res2? := receiveAt? st1? expScript t2 raw1?
  let st2? := res2?.bind resultState?
  let actions2? := res2?.bind resultActions?
  let ackD2? := datagramAt? actions2? 0
  let parsed2 :=
    match ackD2?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let decoded2? := parsed2.bind (fun p => parsedAckDecoded? 2 p.frames)
  let fields2? := parsed2.bind (fun p => rawAckFields p.frames)
  let expected2Explicit : ReceivedAck :=
    { ranges := [{ low := 1, high := 2 }], ackDelay := 4000, largestAcked := 2 }
  let expectedFromState2? :=
    match st2? with
    | none => none
    | some st =>
        match AckRanges.frameFields st.initialSpace.ack t2 with
        | none => none
        | some f =>
            match decodeAck 2 f.largestAcked f.ackDelayRaw f.firstAckRange f.ranges with
            | .ok ack => some (.ok ack)
            | .error e => some (.error e)
  let stateFields2? :=
    st2?.bind (fun st => AckRanges.frameFields st.initialSpace.ack t2)
  let ioSecrets : FakeScript :=
    { startReply :=
        (.ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient ] :
          Except HandshakeError (List HandshakeEvent)) }
  let ioSt0? := createState? serverConfig ioSecrets
  let ioRawInit? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.ping]
  let ioRawHs? := rawHandshake? (derivedKeys .aes128Gcm hsSecretClient)
    serverScid clientScid 0 [Frame.ping]
  let ioCoal? :=
    match ioRawInit?, ioRawHs? with
    | some a, some b => some (a ++ b)
    | _, _ => none
  let ioTime : Time := 1_000_000
  let ioRes? := receiveAt? ioSt0? ioSecrets ioTime ioCoal?
  let ioSt? := ioRes?.bind resultState?
  let ioActions? := ioRes?.bind resultActions?
  let ioA0? := datagramAt? ioActions? 0
  let ioA1? := datagramAt? ioActions? 1
  let ioP0 :=
    match ioA0?, initialKeys? .server with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let ioP1 :=
    match ioA1?, derivedKeys? .aes128Gcm hsSecretServer with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let ioOrderOk :=
    match ioSt?, ioP0, ioP1 with
    | some st, some p0, some p1 =>
        p0.header.headerType == .initial && p0.fullPn == 0
          && p0.header.dcid == clientScid && p0.header.scid == serverScid
          && p0.rest == [] && ioA0?.map (fun bs => bs.length) == some 1200
          && ackFramesMatch? st .initial ioTime p0.plaintext p0.frames
          && p1.header.headerType == .handshake && p1.fullPn == 0
          && p1.header.dcid == clientScid && p1.header.scid == serverScid
          && p1.rest == []
          && ioA1?.map (fun bs => decide (0 < bs.length && bs.length < 1200))
              == some true
          && ackFramesMatch? st .handshake ioTime p1.plaintext p1.frames
    | _, _, _ => false
  let padSt0? := createState? serverConfig ioSecrets
  let padRaw? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let padRes? := receiveAt? padSt0? ioSecrets ioTime padRaw?
  let padSt? := padRes?.bind resultState?
  [ checkEq "first/actions-single-send" (some true)
      (actions1?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "first/action-length" (some 1200) (ackD1?.map (fun bs => bs.length))
  , checkEq "first/parsed" true parsed1.isSome
  , checkEq "first/raw-fields" (some ((2 : Nat), (0 : Nat), (0 : Nat),
        ([] : List (Nat × Nat)))) fields1?
  , checkEq "first/decoded" (some (.ok expected1Explicit)) decoded1?
  , checkEq "first/decoded-equals-state" expectedFromState1? decoded1?
  , checkEq "first/initial-recovery-sent"
      (some [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }])
      (fieldOfState? st1? (fun st => st.initialSpace.recovery.sent))
  , checkEq "first/initial-bytes-in-flight" (some (1200, 1200))
      (fieldOfState? st1? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "first/initial-sent-frames" (some ([] : List SentPacketFrames))
      (fieldOfState? st1? (fun st => st.initialSpace.sentFrames))
  , checkEq "second/actions-single-send" (some true)
      (actions2?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "second/action-length" (some 1200) (ackD2?.map (fun bs => bs.length))
  , checkEq "second/parsed" true parsed2.isSome
  , checkEq "second/raw-fields" (some ((2 : Nat), (1000 : Nat), (1 : Nat),
        ([] : List (Nat × Nat)))) fields2?
  , checkEq "second/decoded" (some (.ok expected2Explicit)) decoded2?
  , checkEq "second/decoded-equals-state" expectedFromState2? decoded2?
  , checkEq "second/ack-delay-micros" (some 4000)
      (decoded2?.bind fun r =>
        match r with
        | .ok ack => some ack.ackDelay
        | .error _ => none)
  , checkEq "second/state-fields"
      (some (some { largestAcked := 2, ackDelayRaw := 1000, firstAckRange := 1, ranges := [] }))
      (fieldOfState? st2? (fun st => stateFields2?))
  , checkEq "second/state-exponent" (some 2)
      (fieldOfState? st2? (fun st => st.initialSpace.ack.ackDelayExponent))
  , checkEq "second/state-ranges" (some [{ low := 1, high := 2 }])
      (fieldOfState? st2? (fun st => st.initialSpace.ack.ranges))
  , checkEq "second/initial-recovery-sent"
      (some
        [ { packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }
        , { packetNumber := 1, sentAt := t2, size := 1200, ackEliciting := false } ])
      (fieldOfState? st2? (fun st => st.initialSpace.recovery.sent))
  , checkEq "second/initial-bytes-in-flight" (some (2400, 2400))
      (fieldOfState? st2? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "second/initial-sent-frames" (some ([] : List SentPacketFrames))
      (fieldOfState? st2? (fun st => st.initialSpace.sentFrames))
  , checkEq "runs-differ-in-delay" true
      (decoded1? == some (.ok expected1Explicit)
        && decoded2? == some (.ok expected2Explicit)
        && expected1Explicit.ackDelay != expected2Explicit.ackDelay)
  , checkEq "cross-space/ok" (some true) (ioRes?.map okFlag)
  , checkEq "cross-space/actions-two-send" (some true)
      (ioActions?.map (fun acts => acts.length == 2 && allSendDatagrams acts))
  , checkEq "cross-space/order-fields" true ioOrderOk
  , checkEq "cross-space/initial-next-pn" (some 1)
      (fieldOfState? ioSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "cross-space/handshake-next-pn" (some 1)
      (fieldOfState? ioSt? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "cross-space/padding-control-ok" (some true) (padRes?.map okFlag)
  , checkEq "cross-space/padding-control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? padRes?)
  , checkEq "cross-space/padding-control-range" (some [{ low := 0, high := 0 }])
      (fieldOfState? padSt? (fun st => st.initialSpace.ack.ranges))
  , checkEq "cross-space/initial-recovery-sent"
      (some [{ packetNumber := 0, sentAt := ioTime, size := 1200,
               ackEliciting := false }])
      (fieldOfState? ioSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "cross-space/initial-bytes-in-flight" (some (1200, 1200))
      (fieldOfState? ioSt? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "cross-space/handshake-recovery-sent-empty" (some ([] : List SentPacket))
      (fieldOfState? ioSt? (fun st => st.handshakeSpace.recovery.sent))
  , checkEq "cross-space/handshake-bytes-in-flight" (some (0, 0))
      (fieldOfState? ioSt? (fun st =>
        (st.handshakeSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.handshakeSpace.recovery.sent)))
  , checkEq "cross-space/padding-control-recovery-sent" (some ([] : List SentPacket))
      (fieldOfState? padSt? (fun st => st.initialSpace.recovery.sent))
  ]

/-! ## Group: recovery-congestion-gating -/

private def congestionGatingCases : List CheckCase :=
  let c1Script : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent)) }
  let st0Res := createResult clientConfig c1Script
  let st0? := resultState? st0Res
  let createActions? := resultActions? st0Res
  let d0? := datagramAt? createActions? 0
  let initialOk :=
    match st0?, d0? with
    | some st, some d0 =>
        some (st.initialSpace.recovery.sent
            == [{ packetNumber := 0, sentAt := 0, size := d0.length,
                  ackEliciting := true }]
          && st.initialSpace.recovery.congestion.bytesInFlight == 1200
          && st.initialSpace.recovery.congestion.cwnd == 12000)
    | _, _ => none
  let blocked? :=
    st0?.map (fun st =>
      { st with
          initialSpace :=
            { st.initialSpace with
                recovery :=
                  { st.initialSpace.recovery with
                      congestion :=
                        { st.initialSpace.recovery.congestion with
                            cwnd := 1200 } } } })
  let blockedOk :=
    blocked?.map (fun st =>
      st.initialSpace.recovery.congestion.cwnd == 1200
        && st.initialSpace.recovery.congestion.bytesInFlight == 1200
        && CongestionState.canSend st.initialSpace.recovery.congestion == false)
  let blkCrypto := assembleInvalidState? blocked? .initial [Frame.crypto off0 c2]
  let blkPing := assembleInvalidState? blocked? .initial [Frame.ping]
  let blkPadding := assembleInvalidState? blocked? .initial [Frame.padding]
  let blkAckRefused := assembleInvalidState? blocked? .initial [ackFrame 0 0 0 []]
  let blkEmptyRefused := assembleInvalidState? blocked? .initial []
  let bound2399? :=
    st0?.map (fun st =>
      { st with
          initialSpace :=
            { st.initialSpace with
                recovery :=
                  { st.initialSpace.recovery with
                      congestion :=
                        { st.initialSpace.recovery.congestion with cwnd := 2399 } } } })
  let bound2400? :=
    st0?.map (fun st =>
      { st with
          initialSpace :=
            { st.initialSpace with
                recovery :=
                  { st.initialSpace.recovery with
                      congestion :=
                        { st.initialSpace.recovery.congestion with cwnd := 2400 } } } })
  let bound2399CryptoRefused :=
    assembleInvalidState? bound2399? .initial [Frame.crypto off0 c2]
  let bound2399AckRefused :=
    assembleInvalidState? bound2399? .initial [ackFrame 0 0 0 []]
  let bound2400Step := assembleStep? bound2400? .initial [Frame.crypto off0 c2]
  let bound2400St? := bound2400Step.map (fun p => p.1)
  let bound2400D? := bound2400Step.map (fun p => p.2)
  let bound2400Ok :=
    match bound2400?, bound2400St?, bound2400D? with
    | some before, some after, some d =>
        some (d.length == 1200
          && after.initialSpace.recovery.sent
              == [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
                 , { packetNumber := 1, sentAt := 0, size := d.length, ackEliciting := true } ]
          && after.initialSpace.recovery.congestion.bytesInFlight == 2400
          && after.initialSpace.recovery.congestion.bytesInFlight
              == after.initialSpace.recovery.congestion.cwnd
          && after.initialSpace.recovery.congestion.cwnd == 2400
          && after.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes after.initialSpace.recovery.sent
          && after.initialSpace.nextPacketNumber == 2
          && after.initialSpace.sentFrames
              == [ { packetNumber := 0, frames := [Frame.crypto off0 c1] }
                 , { packetNumber := 1, frames := [Frame.crypto off0 c2] } ]
          && decide (PacketSpace.WellFormed after.initialSpace)
          && before.initialSpace.nextPacketNumber == 1)
    | _, _, _ => none
  let bound2400AckStep := assembleStep? bound2400? .initial [ackFrame 0 0 0 []]
  let bound2400AckSt? := bound2400AckStep.map (fun p => p.1)
  let bound2400AckD? := bound2400AckStep.map (fun p => p.2)
  let bound2400AckOk :=
    match bound2400?, bound2400AckSt?, bound2400AckD? with
    | some before, some after, some d =>
        some (d.length == 1200
          && after.initialSpace.recovery.sent
              == [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
                 , { packetNumber := 1, sentAt := 0, size := d.length,
                     ackEliciting := false } ]
          && before.initialSpace.sentFrames
              == [{ packetNumber := 0, frames := [Frame.crypto off0 c1] }]
          && after.initialSpace.sentFrames == before.initialSpace.sentFrames
          && after.initialSpace.recovery.congestion.bytesInFlight == 2400
          && after.initialSpace.recovery.congestion.bytesInFlight
              == after.initialSpace.recovery.congestion.cwnd
          && after.initialSpace.recovery.congestion.cwnd == 2400
          && after.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes after.initialSpace.recovery.sent
          && after.initialSpace.nextPacketNumber == 2
          && decide (PacketSpace.WellFormed after.initialSpace)
          && before.initialSpace.nextPacketNumber == 1)
    | _, _, _ => none
  let refusalNoConsumptionOk :=
    match st0?, bound2399?, bound2400?, bound2400St? with
    | some base, some refusedBefore, some admittedBefore, some admittedAfter =>
        let baseRec := base.initialSpace.recovery
        let refusedRec := refusedBefore.initialSpace.recovery
        refusedBefore.initialSpace.nextPacketNumber == 1
          && refusedBefore.bytesSent == 1200
          && refusedRec
              == { baseRec with
                     congestion := { baseRec.congestion with cwnd := 2399 } }
          && refusedBefore.initialSpace.recovery.sent == baseRec.sent
          && refusedBefore.initialSpace.recovery.congestion.bytesInFlight
              == baseRec.congestion.bytesInFlight
          && refusedBefore.initialSpace.recovery.largestSent == baseRec.largestSent
          && refusedRec.congestion.cwnd == 2399
          && (refusedBefore.keysAt .initial).send.map (fun s => s.encrypted) == some 1
          && (admittedBefore.keysAt .initial).send.map (fun s => s.encrypted) == some 1
          && (admittedAfter.keysAt .initial).send.map (fun s => s.encrypted) == some 2
          && admittedAfter.initialSpace.nextPacketNumber == 2
          && admittedAfter.initialSpace.recovery.sent
              == [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
                 , { packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true } ]
    | _, _, _, _ => false
  let hsKeyScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .handshake .client .aes128GcmSha256 hsSecretClient] :
          Except HandshakeError (List HandshakeEvent)) }
  let hsBase? := createState? clientConfig hsKeyScript
  let hsC? :=
    hsBase?.map (fun st =>
      { st with
          handshakeSpace :=
            { st.handshakeSpace with
                recovery :=
                  { st.handshakeSpace.recovery with
                      congestion :=
                        { st.handshakeSpace.recovery.congestion with
                            cwnd := st.handshakeSpace.recovery.congestion.bytesInFlight } } } })
  let hsCStep := hsC?.bind (fun st =>
    assembleStep? (some st) .handshake [ackFrame 0 0 0 []])
  let hsCSt? := hsCStep.map (fun p => p.1)
  let hsCD? := hsCStep.map (fun p => p.2)
  let hsCAckOk :=
    match hsC?, hsCSt?, hsCD? with
    | some before, some after, some d =>
        let beforeSp := before.handshakeSpace
        let afterSp := after.handshakeSpace
        let encoded := (encodeFrameList [ackFrame 0 0 0 []]).getD []
        let parsed :=
          match derivedKeys? .aes128Gcm hsSecretClient with
          | some keys => parseLong? testPrimitives keys 0 d
          | none => none
        some (beforeSp.recovery.congestion.cwnd == 0
          && beforeSp.recovery.congestion.bytesInFlight == 0
          && CongestionState.canSend beforeSp.recovery.congestion == false
          && afterSp.recovery == beforeSp.recovery
          && afterSp.recovery.sent == []
          && afterSp.recovery.congestion.bytesInFlight == 0
          && afterSp.recovery.congestion.cwnd == 0
          && afterSp.sentFrames == []
          && afterSp.nextPacketNumber == 1
          && after.bytesSent == before.bytesSent + d.length
          && (before.keysAt .handshake).send.map (fun s => s.encrypted) == some 0
          && (after.keysAt .handshake).send.map (fun s => s.encrypted) == some 1
          && d.length < 1200
          && match parsed with
             | some p =>
                 p.header.headerType == .handshake && p.fullPn == 0
                   && p.header.dcid == dcid && p.header.scid == clientScid
                   && p.header.token == [] && p.rest == []
                   && p.plaintext == encoded
                   && p.frames == [ackFrame 0 0 0 []]
             | none => false)
    | _, _, _ => none
  let hsCPingRefused := assembleInvalidState? hsC? .handshake [Frame.ping]
  let hsCEmptyRefused := assembleInvalidState? hsC? .handshake []
  let unmodStep := st0?.bind (fun st => assembleStep? (some st) .initial
    [Frame.crypto off0 c2])
  let unmodSt? := unmodStep.map (fun p => p.1)
  let unmodD? := unmodStep.map (fun p => p.2)
  let unmodOk :=
    match unmodSt?, unmodD? with
    | some st, some d =>
        some (st.initialSpace.nextPacketNumber == 2
          && st.initialSpace.recovery.sent
              == [ { packetNumber := 0, sentAt := 0, size := 1200,
                     ackEliciting := true }
                 , { packetNumber := 1, sentAt := 0, size := d.length,
                     ackEliciting := true } ]
          && st.initialSpace.recovery.congestion.bytesInFlight == 2400
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent)
    | _, _ => none
  let t1 : Time := 1_000_000_000
  let rawAck0? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 0 0 0 []]
  let afterAckRes? := receiveAt? blocked? c1Script t1 rawAck0?
  let afterAckSt? := afterAckRes?.bind resultState?
  let afterAckOk :=
    afterAckSt?.map (fun st =>
      st.initialSpace.recovery.sent == []
        && st.initialSpace.recovery.congestion.bytesInFlight == 0
        && st.initialSpace.recovery.congestion.cwnd == 2400
        && CongestionState.canSend st.initialSpace.recovery.congestion == true
        && st.initialSpace.nextPacketNumber == 1)
  let afterSendStep :=
    afterAckSt?.bind (fun st => assembleStep? (some st) .initial
      [Frame.crypto off0 c2])
  let afterSendSt? := afterSendStep.map (fun p => p.1)
  let afterSendD? := afterSendStep.map (fun p => p.2)
  let afterSendOk :=
    match afterSendSt?, afterSendD? with
    | some st, some d =>
        some (st.initialSpace.recovery.sent
            == [{ packetNumber := 1, sentAt := t1, size := d.length,
                  ackEliciting := true }]
          && d.length == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight == d.length
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.nextPacketNumber == 2
          && st.initialSpace.sentFrames
              == [{ packetNumber := 1, frames := [Frame.crypto off0 c2] }])
    | _, _ => none
  let zeroCwnd? :=
    st0?.map (fun st =>
      { st with
          initialSpace :=
            { st.initialSpace with
                recovery :=
                  { st.initialSpace.recovery with
                      congestion :=
                        { st.initialSpace.recovery.congestion with
                            cwnd := 0 } } } })
  let zeroRefused := assembleInvalidState? zeroCwnd? .initial [Frame.crypto off0 c2]
  [ checkEq "initial/ok" (some true) (some (okFlag st0Res))
  , checkEq "initial/observables" (some true) initialOk
  , checkEq "blocked/state" (some true) blockedOk
  , checkEq "blocked/crypto-refused" true blkCrypto
  , checkEq "blocked/ping-refused" true blkPing
  , checkEq "blocked/padding-refused" true blkPadding
  , checkEq "blocked/ack-initial-refused" true blkAckRefused
  , checkEq "blocked/empty-initial-refused" true blkEmptyRefused
  , checkEq "boundary/cwnd-2399-crypto-refused" true bound2399CryptoRefused
  , checkEq "boundary/cwnd-2399-ack-refused" true bound2399AckRefused
  , checkEq "boundary/cwnd-2400-crypto-admitted" (some true) bound2400Ok
  , checkEq "boundary/cwnd-2400-ack-admitted" (some true) bound2400AckOk
  , checkEq "boundary/refusal-no-consumption" (some true) refusalNoConsumptionOk
  , checkEq "handshake-ack/state" (some true) hsCAckOk
  , checkEq "handshake-ack/ping-refused" true hsCPingRefused
  , checkEq "handshake-ack/empty-refused" true hsCEmptyRefused
  , checkEq "unmodified/send-allowed" (some true) unmodOk
  , checkEq "unmodified/send-length" (some 1200)
      (unmodD?.map (fun bs => bs.length))
  , checkEq "after-ack/ok" (some true) (afterAckRes?.map okFlag)
  , checkEq "after-ack/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? afterAckRes?)
  , checkEq "after-ack/state" (some true) afterAckOk
  , checkEq "after-ack/send-allowed" (some true) afterSendOk
  , checkEq "after-ack/send-timestamp" (some true)
      (afterSendSt?.map (fun st =>
        (st.initialSpace.recovery.sent.find? (fun p => p.packetNumber == 1)).map
          (fun p => p.sentAt == t1) |>.getD false))
  , checkEq "zero-cwnd/refused" true zeroRefused
  ]

/-! ## Group: recovery-timer-deadlines -/

private def timerDeadlineCases : List CheckCase :=
  let deadline0 := RttState.pto RttState.initial 25_000_000 0
  let tEarly : Time := 1_000_000
  let tServer : Time := 2_000_000_000
  let c1Script : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent)) }
  let emptyScript : FakeScript := { startReply := .ok [] }
  let st0Res := createResult clientConfig c1Script
  let st0? := resultState? st0Res
  let deadlineOk :=
    st0?.map (fun st =>
      State.ptoDeadline st .initial == some deadline0
        && st.initialSpace.recovery.ptoDeadline == some deadline0
        && st.initialSpace.nextDeadline == some deadline0
        && State.nextDeadline st == some deadline0
        && st.initialSpace.recovery.maxAckDelay == 25_000_000
        && State.ptoDeadline st .initial
            == some (RttState.pto RttState.initial
              st.initialSpace.recovery.maxAckDelay 0))
  let serverSt0? := createState? serverConfig emptyScript
  let serverDeadlinesOk :=
    serverSt0?.map (fun st =>
      st.initialSpace.recovery.ptoDeadline == none
        && st.handshakeSpace.recovery.ptoDeadline == none
        && st.applicationSpace.recovery.ptoDeadline == none
        && st.initialSpace.recovery.lossTime == none
        && st.handshakeSpace.recovery.lossTime == none
        && st.applicationSpace.recovery.lossTime == none
        && st.initialSpace.nextDeadline == none
        && st.handshakeSpace.nextDeadline == none
        && st.applicationSpace.nextDeadline == none
        && State.nextDeadline st == none)
  let earlyRes? := stepAt? st0? c1Script tEarly .timerExpired
  let earlyExpected? :=
    st0?.map (fun st =>
      (.ok (st, [Action.armTimer deadline0]) :
        Except ConnectionError (State FakeSession × List Action)))
  let dueRes? := stepAt? st0? c1Script deadline0 .timerExpired
  let dueSt? := dueRes?.bind resultState?
  let dueActions? := dueRes?.bind resultActions?
  let dueProbe? := datagramAt? dueActions? 0
  let next1 := deadline0 + RttState.pto RttState.initial 25_000_000 1
  let dueProbeOk :=
    initialFrameMatches? (initialKeys? .client) 1 dcid clientScid Frame.ping
      (dueProbe?.getD [])
  let now2 := next1
  let due2Res? := stepAt? dueSt? c1Script now2 .timerExpired
  let due2St? := due2Res?.bind resultState?
  let due2Actions? := due2Res?.bind resultActions?
  let due2Probe? := datagramAt? due2Actions? 0
  let next2 := now2 + RttState.pto RttState.initial 25_000_000 2
  let due2ProbeOk :=
    initialFrameMatches? (initialKeys? .client) 2 dcid clientScid Frame.ping
      (due2Probe?.getD [])
  let serverTimerRes? := stepAt? serverSt0? emptyScript tServer .timerExpired
  let serverTimerExpected? :=
    serverSt0?.map (fun st =>
      (.ok (st, ([] : List Action)) :
        Except ConnectionError (State FakeSession × List Action)))
  let hsScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .handshake .server .aes128GcmSha256 hsSecretServer] :
          Except HandshakeError (List HandshakeEvent)) }
  let hsSt0? := createState? clientConfig hsScript
  let hsRaw? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer) clientScid serverScid 0
    [Frame.ping]
  let tVal : Time := 1_000_000
  let hsRes? := receiveAt? hsSt0? hsScript tVal hsRaw?
  let hsSt? := hsRes?.bind resultState?
  let appScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .application .server .aes128GcmSha256 appSecretServer] :
          Except HandshakeError (List HandshakeEvent)) }
  let doneSt0? := createState? clientConfig appScript
  let doneRaw? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [Frame.handshakeDone]
  let doneRes? := receiveAt? doneSt0? appScript tVal doneRaw?
  let doneSt? := doneRes?.bind resultState?
  let pingSt0? := createState? clientConfig appScript
  let pingRaw? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [Frame.ping]
  let pingRes? := receiveAt? pingSt0? appScript tVal pingRaw?
  let pingSt? := pingRes?.bind resultState?
  [ checkEq "deadline/client-ok" (some true) (some (okFlag st0Res))
  , checkEq "deadline/client-relations" (some true) deadlineOk
  , checkEq "deadline/server-none" (some true) serverDeadlinesOk
  , checkEq "early/result" earlyExpected? earlyRes?
  , checkEq "due/ok" (some true) (dueRes?.map okFlag)
  , checkEq "due/actions-probe-and-arm" true (probeAndArmOk dueActions? next1)
  , checkEq "due/probe-valid" true dueProbeOk
  , checkEq "due/probe-length" (some 1200) (dueProbe?.map (fun bs => bs.length))
  , checkEq "due/pto-count" (some 1)
      (fieldOfState? dueSt? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "due/recovery-sent"
      (some
        [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 1, sentAt := deadline0, size := 1200, ackEliciting := true } ])
      (fieldOfState? dueSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "due/sent-frames"
      (some
        [ { packetNumber := 0, frames := [Frame.crypto off0 c1] }
        , { packetNumber := 1, frames := [Frame.ping] } ])
      (fieldOfState? dueSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "due/next-deadline" (some (some next1))
      (fieldOfState? dueSt? (fun st => State.nextDeadline st))
  , checkEq "second/ok" (some true) (due2Res?.map okFlag)
  , checkEq "second/actions-probe-and-arm" true (probeAndArmOk due2Actions? next2)
  , checkEq "second/probe-valid" true due2ProbeOk
  , checkEq "second/probe-length" (some 1200)
      (due2Probe?.map (fun bs => bs.length))
  , checkEq "second/pto-count" (some 2)
      (fieldOfState? due2St? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "second/recovery-sent"
      (some
        [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 1, sentAt := deadline0, size := 1200, ackEliciting := true }
        , { packetNumber := 2, sentAt := now2, size := 1200, ackEliciting := true } ])
      (fieldOfState? due2St? (fun st => st.initialSpace.recovery.sent))
  , checkEq "second/next-deadline"
      (some (some next2))
      (fieldOfState? due2St? (fun st => State.nextDeadline st))
  , checkEq "second/next-deadline-relation" (some true)
      (fieldOfState? due2St? (fun st =>
        State.nextDeadline st
            == some (now2 + RttState.pto RttState.initial
              st.initialSpace.recovery.maxAckDelay 2)))
  , checkEq "no-deadline/result" serverTimerExpected? serverTimerRes?
  , checkEq "validation/client-defaults" (some true)
      (st0?.map allSpacesUnvalidated)
  , checkEq "validation/server-defaults" (some true)
      (serverSt0?.map allSpacesValidated)
  , checkEq "validation/handshake-ok" (some true) (hsRes?.map okFlag)
  , checkEq "validation/handshake-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? hsRes?)
  , checkEq "validation/handshake-all-validated" (some true)
      (hsSt?.map allSpacesValidated)
  , checkEq "validation/handshake-confirmed-false" (some false)
      (fieldOfState? hsSt? (fun st => st.handshakeConfirmed))
  , checkEq "validation/done-ok" (some true) (doneRes?.map okFlag)
  , checkEq "validation/done-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? doneRes?)
  , checkEq "validation/done-all-validated" (some true)
      (doneSt?.map allSpacesValidated)
  , checkEq "validation/done-confirmed" (some true)
      (fieldOfState? doneSt? (fun st => st.handshakeConfirmed))
  , checkEq "validation/ping-control-ok" (some true) (pingRes?.map okFlag)
  , checkEq "validation/ping-control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? pingRes?)
  , checkEq "validation/ping-control-unvalidated" (some true)
      (pingSt?.map allSpacesUnvalidated)
  , checkEq "validation/ping-control-confirmed-false" (some false)
      (fieldOfState? pingSt? (fun st => st.handshakeConfirmed))
  ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/recovery-sent-accounting",
      cases := sentAccountingCases }
  , { name := "vector/connection-engine/recovery-ack-frame-roundtrip",
      cases := ackRoundtripCases }
  , { name := "vector/connection-engine/recovery-congestion-gating",
      cases := congestionGatingCases }
  , { name := "vector/connection-engine/recovery-timer-deadlines",
      cases := timerDeadlineCases }
  ]

end Recovery
end ConnectionEngine
end Vectors
end QuicCheck
