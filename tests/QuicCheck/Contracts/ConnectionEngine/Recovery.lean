import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for connection-engine ACK, loss, timer, and congestion behavior

Public-API checks through `Quic.Connection.Engine` for automatic ACK emission, ACK processing
and RTT sampling, packet- and time-threshold loss with retransmission, PTO timer expiry and
probe backoff, NewReno congestion transitions, and persistent-congestion collapse, bound to
delivered `Quic.Ack` and `Quic.Recovery` relations. Deterministic cryptographic primitives,
scripted pure handshake sessions, and explicit `Time` constants keep every check pure.
-/

namespace QuicCheck
namespace Contracts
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
private def h3 : Bytes := [0x68, 0x33]

private def clientHelloM : Bytes := [0x63, 0x6d, 0x31, 0x6d, 0x32]
private def sInit : Bytes := [0x73, 0x69, 0x01]
private def sInit2 : Bytes := [0x73, 0x69, 0x02]
private def c1 : Bytes := [0x63, 0x31, 0x01]
private def c2 : Bytes := [0x63, 0x32, 0x02]
private def c3 : Bytes := [0x63, 0x33, 0x03]
private def c4 : Bytes := [0x63, 0x34, 0x04]
private def c5 : Bytes := [0x63, 0x35, 0x05]
private def byteX : Bytes := [0x78]

private def secretBytes (n : Nat) : Bytes := List.replicate 32 (UInt8.ofNat n)
private def hsSecretClient : Bytes := secretBytes 0x31
private def hsSecretServer : Bytes := secretBytes 0x32
private def appSecretClient : Bytes := secretBytes 0x33
private def appSecretServer : Bytes := secretBytes 0x34

private def secretEvent (phase : TlsPhase) (direction : Direction) (suite : CipherSuite)
    (secret : Bytes) : HandshakeEvent :=
  .secret { phase := phase, direction := direction, suite := suite, secret := secret }

private def unitHandshake : Handshake Unit :=
  { start := fun _ => .ok ((), [])
    feed := fun _ _ _ => .ok ((), [])
    drain := fun _ => .ok ((), [])
    abort := fun _ => .ok ((), []) }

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

/-! ## Configuration and result helpers -/

private def clientConfig : Config :=
  { role := .client
    localTransportParameters := {}
    initialDcid := dcid
    localInitialScid := clientScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def serverConfig : Config :=
  { role := .server
    localTransportParameters := {}
    initialDcid := dcid
    localInitialScid := serverScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok value => some value
  | .error _ => none

private def okFlag (r : Except ConnectionError (State FakeSession × List Action)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

private def errorOfResult (r : Except ConnectionError (State FakeSession × List Action)) :
    Option ConnectionError :=
  match r with
  | .ok _ => none
  | .error e => some e

private def errorOfResultOpt? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option ConnectionError :=
  res?.bind errorOfResult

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

private def stepActionsOf (r : Except ConnectionError (State FakeSession × List Action)) :
    Except ConnectionError (List Action) :=
  match r with
  | .ok (_, actions) => .ok actions
  | .error e => .error e

private def actionsResultOf? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) :
    Option (Except ConnectionError (List Action)) :=
  res?.map stepActionsOf

private def createResult (cfg : Config) (script : FakeScript) :
    Except ConnectionError (State FakeSession × List Action) :=
  create cfg testPrimitives (scriptedHandshake script)

private def createState? (cfg : Config) (script : FakeScript) :
    Option (State FakeSession) :=
  resultState? (createResult cfg script)

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def fieldOfResult? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (f : State FakeSession → α) : Option α :=
  (res?.bind resultState?).map f

private def stepAt? (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (event : Event) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  st?.map (fun st => step testPrimitives (scriptedHandshake script) now st event)

private def receiveAt? (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (raw? : Option Bytes) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, raw? with
  | some st, some bs =>
      some (step testPrimitives (scriptedHandshake script) now st (.receiveDatagram bs))
  | _, _ => none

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

private def actionsAt2? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option (List Action) :=
  res?.bind resultActions?

private def twoSendOk (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  (actionsAt2? res?).map (fun acts => acts.length == 2 && allSendDatagrams acts)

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

private def parseShort? (prim : CryptoPrimitives) (recvKeys : PacketKeys)
    (dcidLen largest : Nat) (bs : Bytes) : Option ParsedShort :=
  let pnOffset := 1 + dcidLen
  match removeHeaderProtection prim recvKeys pnOffset bs with
  | .error _ => none
  | .ok unmasked =>
      match decodeShortHeader dcidLen unmasked with
      | .error _ => none
      | .ok (h, payload) =>
          let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
          let headerLen := 1 + dcidLen + h.pnLength
          let aad := unmasked.take headerLen
          match openPayload prim recvKeys fullPn aad payload with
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

private def paddedFramesOk (plaintext : Bytes) (frames : List Frame)
    (expectedFrames : List Frame) : Bool :=
  match encodeFrameList expectedFrames with
  | none => false
  | some encoded =>
      plaintext == encoded ++
          List.replicate (plaintext.length - encoded.length) (0 : UInt8)
        && frames == expectedFrames ++
          List.replicate (plaintext.length - encoded.length) Frame.padding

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

private def ackDatagramMatches? (keys? : Option PacketKeys) (short : Bool)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes)
    (st : State FakeSession) (space : PacketNumberSpace) (now : Time) (bytes : Bytes) : Bool :=
  let largest := if expectedPn == 0 then 0 else expectedPn - 1
  match keys? with
  | none => false
  | some keys =>
      if short then
        match parseShort? testPrimitives keys expectedDcid.length largest bytes with
        | none => false
        | some p =>
            p.fullPn == expectedPn && p.header.dcid == expectedDcid
              && p.header.spin == false && p.header.keyPhase == false
              && ackFramesMatch? st space now p.plaintext p.frames
      else
        match parseLong? testPrimitives keys largest bytes with
        | none => false
        | some p =>
            p.header.headerType ==
                (match space with | .initial => LongHeaderType.initial | _ => .handshake)
              && p.fullPn == expectedPn
              && p.header.dcid == expectedDcid
              && p.header.scid == expectedScid
              && p.header.token == []
              && p.rest == []
              && ackFramesMatch? st space now p.plaintext p.frames
              && (space != .initial || bytes.length == 1200)

private def singleAckState? (res? : Option
    (Except ConnectionError (State FakeSession × List Action)))
    (keys? : Option PacketKeys) (short : Bool) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) : Option (State FakeSession) :=
  match res? with
  | some (.ok (st, [.sendDatagram d])) =>
      if (st.packetSpace space).nextPacketNumber == expectedPn + 1
          && ackDatagramMatches? keys? short expectedPn expectedDcid expectedScid st space now d then
        some st
      else none
  | _ => none

private def ackActionAtOk (actions? : Option (List Action))
    (i : Nat) (keys? : Option PacketKeys) (short : Bool)
    (st? : Option (State FakeSession)) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) : Bool :=
  match datagramAt? actions? i, st? with
  | some d, some st =>
      ackDatagramMatches? keys? short expectedPn expectedDcid expectedScid st space now d
  | _, _ => false

private def initialFrameMatches? (keys? : Option PacketKeys) (expectedPn : Nat)
    (expectedDcid expectedScid : Bytes) (expectedFrame : Frame) (bytes : Bytes) : Bool :=
  let largest := if expectedPn == 0 then 0 else expectedPn - 1
  match keys? with
  | none => false
  | some keys =>
      match parseLong? testPrimitives keys largest bytes with
      | none => false
      | some p =>
          p.header.headerType == .initial && p.fullPn == expectedPn
            && p.header.dcid == expectedDcid && p.header.scid == expectedScid
            && p.header.token == [] && p.rest == []
            && bytes.length == 1200
            && paddedFramesOk p.plaintext p.frames [expectedFrame]

private def expectedAckRecovery? (pre : RecoveryState) (now : Time)
    (exponent largest delay first : Nat) (ranges : List (Nat × Nat))
    (confirmed : Bool) : Option RecoveryState :=
  match decodeAck exponent largest delay first ranges with
  | .error _ => none
  | .ok ack =>
      match RecoveryState.onAck pre now ack confirmed with
      | .error _ => none
      | .ok outcome => some outcome.state

private def initialAckRecorded (st : State FakeSession) (pn : Nat) (now : Time) : Bool :=
  let sp := st.packetSpace .initial
  sp.ack.ranges == [{ low := pn, high := pn }]
    && sp.ack.largestReceived == some pn
    && sp.ack.largestReceivedTime == some now
    && sp.nextPacketNumber == pn + 1
    && sp.recovery.sent
        == [{ packetNumber := pn, sentAt := now, size := 1200, ackEliciting := false }]
    && sp.sentFrames == []
    && sp.recovery.congestion.bytesInFlight == 1200
    && sp.recovery.congestion.bytesInFlight == RecoveryState.sentBytes sp.recovery.sent

private def spaceAckRecorded (st : State FakeSession) (space : PacketNumberSpace)
    (pn : Nat) (now : Time) : Bool :=
  let sp := st.packetSpace space
  sp.ack.ranges == [{ low := pn, high := pn }]
    && sp.ack.largestReceived == some pn
    && sp.ack.largestReceivedTime == some now
    && sp.nextPacketNumber == pn + 1
    && sp.recovery.sent == []
    && sp.sentFrames == []
    && sp.recovery.congestion.bytesInFlight == 0
    && sp.recovery.congestion.bytesInFlight == RecoveryState.sentBytes sp.recovery.sent

private def expectedAckDelayExponent (tp : TransportParameters) : Nat :=
  match tp.ackDelayExponent with
  | some value => value.value
  | none => 3

private def expectedMaxAckDelay (tp : TransportParameters) : Time :=
  match tp.maxAckDelay with
  | some value => value.value * 1_000_000
  | none => 25_000_000

private def recoveryParamsMatch (st : State FakeSession) (exp : Nat) (maxAck : Time) : Bool :=
  let ok (sp : PacketSpace) : Bool :=
    sp.recovery.ackDelayExponent == exp && sp.recovery.maxAckDelay == maxAck
  ok st.initialSpace && ok st.handshakeSpace && ok st.applicationSpace

private def sentEntryAt? (st : State FakeSession) (sentAt : Time) : Option SentPacket :=
  st.initialSpace.recovery.sent.find? (fun p => p.sentAt == sentAt)

/-! ## Group: recovery-ack-emission -/

private def ackEmissionCases : List CheckCase :=
  let t1 : Time := 1_000_000
  let t2 : Time := 5_000_000
  let secretsScript : FakeScript :=
    { startReply :=
        (.ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
          , secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient ] :
          Except HandshakeError (List HandshakeEvent)) }
  let rawInit? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.ping]
  let rawHs? := rawHandshake? (derivedKeys .aes128Gcm hsSecretClient) serverScid clientScid 0
    [Frame.ping]
  let rawApp? := rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0 [Frame.ping]
  let coalesced? :=
    match rawInit?, rawHs?, rawApp? with
    | some a, some b, some c => some (a ++ b ++ c)
    | _, _, _ => none
  let st0? := createState? serverConfig secretsScript
  let res? := receiveAt? st0? secretsScript t1 coalesced?
  let st? := res?.bind resultState?
  let actions? := res?.bind resultActions?
  let a0? := datagramAt? actions? 0
  let a1? := datagramAt? actions? 1
  let a2? := datagramAt? actions? 2
  let p0 := parseLongFrom? (initialKeys? .server) 0 a0?
  let p1 := parseLongFrom? (derivedKeys? .aes128Gcm hsSecretServer) 0 a1?
  let p2 := parseShortFrom? (derivedKeys? .aes128Gcm appSecretServer) clientScid.length 0 a2?
  let actionValidOk :=
    match st? with
    | some st =>
        ackActionAtOk actions? 0 (initialKeys? .server) false (some st) .initial t1 0
            clientScid serverScid
          && ackActionAtOk actions? 1 (derivedKeys? .aes128Gcm hsSecretServer) false
            (some st) .handshake t1 0 clientScid serverScid
          && ackActionAtOk actions? 2 (derivedKeys? .aes128Gcm appSecretServer) true
            (some st) .application t1 0 clientScid clientScid
    | none => false
  let bytesSentOk :=
    match st?, a0?, a1?, a2? with
    | some st, some d0, some d1, some d2 =>
        st.bytesSent == d0.length + d1.length + d2.length
    | _, _, _, _ => false
  let bytesReceivedOk :=
    match st?, coalesced? with
    | some st, some raw => st.bytesReceived == raw.length
    | _, _ => false
  let allSpacesOk :=
    st?.map (fun st =>
      initialAckRecorded st 0 t1
        && spaceAckRecorded st .handshake 0 t1
        && spaceAckRecorded st .application 0 t1)
  let padScript : FakeScript := { startReply := .ok [] }
  let padRaw? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let padSt0? := createState? serverConfig padScript
  let padRes? := receiveAt? padSt0? padScript t1 padRaw?
  let padSt? := padRes?.bind resultState?
  let padActions? := padRes?.bind resultActions?
  let expCfg : Config :=
    { clientConfig with
        localTransportParameters := { ackDelayExponent := some (v 2 (by decide)) } }
  let expScript : FakeScript := { startReply := .ok [] }
  let expSt0? := createState? expCfg expScript
  let expRaw2? := rawInitial? initialServerKeys clientScid serverScid 2 [Frame.ping]
  let expRes1? := receiveAt? expSt0? expScript t1 expRaw2?
  let expSt1? := singleAckState? expRes1? (initialKeys? .client) false .initial t1 0
    serverScid clientScid
  let expRaw1? := rawInitial? initialServerKeys clientScid serverScid 1 [Frame.ping]
  let expRes2? := receiveAt? expSt1? expScript t2 expRaw1?
  let expSt2? := singleAckState? expRes2? (initialKeys? .client) false .initial t2 1
    serverScid clientScid
  [ checkEq "three-space/ok" (some true) (res?.map okFlag)
  , checkEq "three-space/actions-three-send" (some true)
      (actions?.map (fun acts => acts.length == 3 && allSendDatagrams acts))
  , checkEq "three-space/action-valid" true actionValidOk
  , checkEq "three-space/action0-length" (some 1200) (a0?.map (fun bs => bs.length))
  , checkEq "three-space/action0-header" (some (LongHeaderType.initial, 0))
      (p0.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "three-space/action0-dcid" (some clientScid)
      (p0.map (fun p => p.header.dcid))
  , checkEq "three-space/action0-scid" (some serverScid)
      (p0.map (fun p => p.header.scid))
  , checkEq "three-space/action1-length-under-1200" true
      (a1?.map (fun bs => decide (0 < bs.length && bs.length < 1200)) |>.getD false)
  , checkEq "three-space/action1-header" (some (LongHeaderType.handshake, 0))
      (p1.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "three-space/action1-dcid" (some clientScid)
      (p1.map (fun p => p.header.dcid))
  , checkEq "three-space/action1-scid" (some serverScid)
      (p1.map (fun p => p.header.scid))
  , checkEq "three-space/action2-length-under-1200" true
      (a2?.map (fun bs => decide (0 < bs.length && bs.length < 1200)) |>.getD false)
  , checkEq "three-space/action2-header" (some 0)
      (p2.map (fun p => p.fullPn))
  , checkEq "three-space/action2-dcid" (some clientScid)
      (p2.map (fun p => p.header.dcid))
  , checkEq "three-space/spaces-recorded" (some true) allSpacesOk
  , checkEq "three-space/bytes-sent" true bytesSentOk
  , checkEq "three-space/bytes-received" true bytesReceivedOk
  , checkEq "three-space/initial-ack-exponent" (some 3)
      (fieldOfState? st? (fun st => st.initialSpace.ack.ackDelayExponent))
  , checkEq "padding-control/ok" (some true) (padRes?.map okFlag)
  , checkEq "padding-control/actions-empty" (some ([] : List Action)) padActions?
  , checkEq "padding-control/ack-ranges" (some [{ low := 0, high := 0 }])
      (fieldOfState? padSt? (fun st => st.initialSpace.ack.ranges))
  , checkEq "padding-control/ack-largest" (some (some 0))
      (fieldOfState? padSt? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "padding-control/next-pn" (some 0)
      (fieldOfState? padSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "padding-control/bytes-sent" (some 0)
      (fieldOfState? padSt? (fun st => st.bytesSent))
  , checkEq "padding-control/recovery-sent" (some ([] : List SentPacket))
      (fieldOfState? padSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "padding-control/sent-frames" (some ([] : List SentPacketFrames))
      (fieldOfState? padSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "local-exponent/first-ack" true expSt1?.isSome
  , checkEq "local-exponent/first-ack-fields"
      (some (some { largestAcked := 2, ackDelayRaw := 0, firstAckRange := 0, ranges := [] }))
      (fieldOfState? expSt1? (fun st => AckRanges.frameFields st.initialSpace.ack t1))
  , checkEq "local-exponent/state-ack-exponent" (some 2)
      (fieldOfState? expSt1? (fun st => st.initialSpace.ack.ackDelayExponent))
  , checkEq "local-exponent/second-ack" true expSt2?.isSome
  , checkEq "local-exponent/second-ack-fields"
      (some (some { largestAcked := 2, ackDelayRaw := 1000, firstAckRange := 1, ranges := [] }))
      (fieldOfState? expSt2? (fun st => AckRanges.frameFields st.initialSpace.ack t2))
  , checkEq "local-exponent/ranges" (some [{ low := 1, high := 2 }])
      (fieldOfState? expSt2? (fun st => st.initialSpace.ack.ranges))
  , checkEq "local-exponent/largest" (some (some 2))
      (fieldOfState? expSt2? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "local-exponent/largest-time" (some (some t1))
      (fieldOfState? expSt2? (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "local-exponent/next-pn" (some 2)
      (fieldOfState? expSt2? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "local-exponent/bytes-sent" (some 2400)
      (fieldOfState? expSt2? (fun st => st.bytesSent))
  , checkEq "local-exponent/recovery-sent"
      (some
        [ { packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }
        , { packetNumber := 1, sentAt := t2, size := 1200, ackEliciting := false } ])
      (fieldOfState? expSt2? (fun st => st.initialSpace.recovery.sent))
  , checkEq "local-exponent/bytes-in-flight" (some (2400, 2400))
      (fieldOfState? expSt2? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "local-exponent/sent-frames-empty" (some ([] : List SentPacketFrames))
      (fieldOfState? expSt2? (fun st => st.initialSpace.sentFrames))
  ]

/-! ## Group: recovery-ack-processing -/

private def ackProcessingCases : List CheckCase :=
  let t1 : Time := 1_000_000_000
  let c1Script : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent)) }
  let st0Res := createResult clientConfig c1Script
  let st0? := resultState? st0Res
  let createActions? := resultActions? st0Res
  let d0? := datagramAt? createActions? 0
  let st0SentOk :=
    match st0?, d0? with
    | some st, some d0 =>
        some
          (st.initialSpace.recovery.sent
              == [{ packetNumber := 0, sentAt := 0, size := d0.length,
                    ackEliciting := true }]
            && st.initialSpace.recovery.congestion.bytesInFlight == d0.length
            && st.initialSpace.recovery.congestion.bytesInFlight
                == RecoveryState.sentBytes st.initialSpace.recovery.sent
            && st.initialSpace.recovery.congestion.cwnd == kInitialWindow 1200
            && st.initialSpace.recovery.congestion.ssthresh == none
            && st.initialSpace.recovery.congestion.recoveryStartTime == none
            && st.initialSpace.recovery.largestSent == some 0
            && st.initialSpace.recovery.largestAcked == none
            && st.initialSpace.recovery.ptoCount == 0
            && st.initialSpace.recovery.ptoDeadline
                == some (RttState.pto RttState.initial 25_000_000 0)
            && st.initialSpace.sentFrames
                == [{ packetNumber := 0, frames := [Frame.crypto off0 c1] }])
    | _, _ => none
  let clientSpacesUnvalidated :=
    st0?.map (fun st =>
      !st.initialSpace.recovery.peerCompletedAddressValidation
        && !st.handshakeSpace.recovery.peerCompletedAddressValidation
        && !st.applicationSpace.recovery.peerCompletedAddressValidation)
  let emptyScript : FakeScript := { startReply := .ok [] }
  let serverSt0? := createState? serverConfig emptyScript
  let serverSpacesValidated :=
    serverSt0?.map (fun st =>
      st.initialSpace.recovery.peerCompletedAddressValidation
        && st.handshakeSpace.recovery.peerCompletedAddressValidation
        && st.applicationSpace.recovery.peerCompletedAddressValidation)
  let rawAck0? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 0 0 0 []]
  let ackRes? := receiveAt? st0? c1Script t1 rawAck0?
  let ackSt1? := ackRes?.bind resultState?
  let ackActions? := ackRes?.bind resultActions?
  let expectedRec? :=
    match st0? with
    | none => none
    | some st =>
        expectedAckRecovery? st.initialSpace.recovery t1 3 0 0 0 [] false
  let rttExpected := RttState.update RttState.initial 0 t1 0 false 25_000_000
  let interval := t1
  let noSentSt0? := createState? clientConfig emptyScript
  let rawUnsentAck? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 0 0 0 []]
  let noSentRes? := receiveAt? noSentSt0? emptyScript t1 rawUnsentAck?
  let rawLargest5? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 5 0 0 []]
  let largest5Res? := receiveAt? st0? c1Script t1 rawLargest5?
  let rawFirst1? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 0 0 1 []]
  let first1Res? := receiveAt? st0? c1Script t1 rawFirst1?
  let padRaw? := rawInitial? initialServerKeys clientScid serverScid 0 [Frame.padding]
  let padRes? := receiveAt? noSentSt0? emptyScript t1 padRaw?
  let padSt? := padRes?.bind resultState?
  let clientTpWithAckParams : TransportParameters :=
    { initialSourceConnectionId := some clientScid
      ackDelayExponent := some (v 2 (by decide))
      maxAckDelay := some (v 100 (by decide)) }
  let tpEnc? := exceptOk? (encodeTransportParameters clientTpWithAckParams)
  let twoFeedScript : FakeScript :=
    { startReply := .ok []
      feedReplies :=
        [ .ok
            [ HandshakeEvent.output .plaintext sInit
            , HandshakeEvent.complete
                { peerTransportParameters := tpEnc?
                  selectedAlpn := some h3 } ]
        , .ok [HandshakeEvent.output .plaintext sInit2] ] }
  let paramSt0? := createState? serverConfig twoFeedScript
  let rawClient0? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 clientHelloM]
  let paramRes1? := receiveAt? paramSt0? twoFeedScript t1 rawClient0?
  let paramSt1? := paramRes1?.bind resultState?
  let paramActions1? := paramRes1?.bind resultActions?
  let pA0? := datagramAt? paramActions1? 0
  let pA1? := datagramAt? paramActions1? 1
  let paramAction0Ok :=
    match paramSt1?, pA0? with
    | some st, some d =>
        initialFrameMatches? (initialKeys? .server) 0 clientScid serverScid
          (Frame.crypto off0 sInit) d
    | _, _ => false
  let paramAction1Ok :=
    match paramSt1? with
    | some st =>
        ackActionAtOk paramActions1? 1 (initialKeys? .server) false (some st)
          .initial t1 1 clientScid serverScid
    | none => false
  let paramRecoveryOk :=
    paramSt1?.map (fun st => recoveryParamsMatch st 2 100_000_000)
  let paramSentOk :=
    match paramSt1?, pA0? with
    | some st, some d0 =>
        some (st.initialSpace.recovery.sent
            == [ { packetNumber := 0, sentAt := t1, size := d0.length,
                   ackEliciting := true }
               , { packetNumber := 1, sentAt := t1, size := 1200,
                   ackEliciting := false } ]
          && d0.length == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight == 2400
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.recovery.congestion.cwnd == 12000
          && st.initialSpace.sentFrames
              == [{ packetNumber := 0, frames := [Frame.crypto off0 sInit] }])
    | _, _ => none
  let tA : Time := t1 + 1_000_000
  let t2 : Time := tA + 10_000_000
  let rawClient1? := rawInitial? initialClientKeys dcid clientScid 1
    [Frame.crypto (vn clientHelloM.length) [0x6d], ackFrame 0 0 0 []]
  let paramResA? := receiveAt? paramSt1? twoFeedScript tA rawClient1?
  let paramStA? := paramResA?.bind resultState?
  let paramActionsA? := paramResA?.bind resultActions?
  let pB0? := datagramAt? paramActionsA? 0
  let pB1? := datagramAt? paramActionsA? 1
  let paramActionA0Ok :=
    match paramStA?, pB0? with
    | some st, some d =>
        initialFrameMatches? (initialKeys? .server) 2 clientScid serverScid
          (Frame.crypto (vn sInit.length) sInit2) d
    | _, _ => false
  let paramActionA1Ok :=
    match paramStA? with
    | some st =>
        ackActionAtOk paramActionsA? 1 (initialKeys? .server) false (some st)
          .initial tA 3 clientScid serverScid
    | none => false
  let rawFinalAck? := rawInitial? initialClientKeys dcid clientScid 2
    [ackFrame 2 5 0 []]
  let finalRes? := receiveAt? paramStA? twoFeedScript t2 rawFinalAck?
  let finalSt? := finalRes?.bind resultState?
  let finalActions? := finalRes?.bind resultActions?
  let finalExpectedRec? :=
    match paramStA? with
    | none => none
    | some st =>
        expectedAckRecovery? st.initialSpace.recovery t2 2 2 5 0 [] st.handshakeConfirmed
  let decodeOk := decodeAck 2 2 5 0 []
  let expectedDecodedAck : ReceivedAck :=
    { ranges := [{ low := 2, high := 2 }], ackDelay := 20, largestAcked := 2 }
  let rawInvalidRange? := rawInitial? initialClientKeys dcid clientScid 2
    [ackFrame 2 0 3 []]
  let invalidRangeRes? := receiveAt? paramStA? twoFeedScript t2 rawInvalidRange?
  let rawDelayZero? := rawInitial? initialClientKeys dcid clientScid 2
    [ackFrame 2 0 0 []]
  let delayZeroRes? := receiveAt? paramStA? twoFeedScript t2 rawDelayZero?
  let delayZeroSt? := delayZeroRes?.bind resultState?
  let delayZeroExpected? :=
    match paramStA? with
    | none => none
    | some st =>
        expectedAckRecovery? st.initialSpace.recovery t2 2 2 0 0 [] st.handshakeConfirmed
  [ checkEq "record/ok" (some true) (some (okFlag st0Res))
  , checkEq "record/actions-single-send" (some true)
      (createActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "record/datagram-length" (some 1200) (d0?.map (fun bs => bs.length))
  , checkEq "record/next-pn" (some 1)
      (fieldOfState? st0? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "record/sent-and-congestion" (some true) st0SentOk
  , checkEq "record/client-spaces-unvalidated" (some true) clientSpacesUnvalidated
  , checkEq "record/server-spaces-validated" (some true) serverSpacesValidated
  , checkEq "ack/ok" (some true) (ackRes?.map okFlag)
  , checkEq "ack/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? ackRes?)
  , checkEq "ack/recovery-equals-delivered" (some expectedRec?)
      (fieldOfState? ackSt1? (fun st => some st.initialSpace.recovery))
  , checkEq "ack/sent-empty" (some ([] : List SentPacket))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.sent))
  , checkEq "ack/sent-frames-empty" (some ([] : List SentPacketFrames))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.sentFrames))
  , checkEq "ack/largest-acked" (some (some 0))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.largestAcked))
  , checkEq "ack/bytes-in-flight" (some 0)
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "ack/bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? ackSt1? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight
            == RecoveryState.sentBytes st.initialSpace.recovery.sent
          && st.initialSpace.recovery.congestion.bytesInFlight == 0))
  , checkEq "ack/cwnd" (some 13200)
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "ack/ssthresh" (some (none : Option Nat))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "ack/recovery-start-time" (some (none : Option Time))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.congestion.recoveryStartTime))
  , checkEq "ack/rtt-delivered" (some (some rttExpected))
      (fieldOfState? ackSt1? (fun st => some st.initialSpace.recovery.rtt))
  , checkEq "ack/rtt-latest" (some t1)
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.rtt.latestRtt))
  , checkEq "ack/rtt-smoothed" (some t1)
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.rtt.smoothedRtt))
  , checkEq "ack/rtt-var" (some (interval / 2))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.rtt.rttVar))
  , checkEq "ack/rtt-min" (some (some t1))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.rtt.minRtt))
  , checkEq "ack/first-rtt-sample" (some (some t1))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.firstRttSample))
  , checkEq "ack/pto-deadline" (some (none : Option Time))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.ptoDeadline))
  , checkEq "ack/loss-time" (some (none : Option Time))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.lossTime))
  , checkEq "ack/pto-count" (some 0)
      (fieldOfState? ackSt1? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "ack/ranges" (some [{ low := 0, high := 0 }])
      (fieldOfState? ackSt1? (fun st => st.initialSpace.ack.ranges))
  , checkEq "ack/largest-received" (some (some 0))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "ack/largest-received-time" (some (some t1))
      (fieldOfState? ackSt1? (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "ack/next-pn-unchanged" (some 1)
      (fieldOfState? ackSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "ack/bytes-sent-unchanged" true
      (match st0?, ackSt1? with
       | some before, some after => before.bytesSent == after.bytesSent
       | _, _ => false)
  , checkEq "refuse/ack-for-unsent" (some (.recovery .ackForUnsentPacket))
      (errorOfResultOpt? noSentRes?)
  , checkEq "refuse/largest-above-sent" (some (.recovery .ackForUnsentPacket))
      (errorOfResultOpt? largest5Res?)
  , checkEq "refuse/invalid-range" (some (.recovery .invalidRange))
      (errorOfResultOpt? first1Res?)
  , checkEq "refuse/paired-padding-ok" (some true) (padRes?.map okFlag)
  , checkEq "refuse/paired-padding-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? padRes?)
  , checkEq "refuse/paired-padding-range" (some [{ low := 0, high := 0 }])
      (fieldOfState? padSt? (fun st => st.initialSpace.ack.ranges))
  , checkEq "params/first-ok" (some true) (paramRes1?.map okFlag)
  , checkEq "params/first-actions-two-send" (some true) (twoSendOk paramRes1?)
  , checkEq "params/first-action0-valid" true paramAction0Ok
  , checkEq "params/first-action1-valid" true paramAction1Ok
  , checkEq "params/first-action0-length" (some 1200)
      (pA0?.map (fun bs => bs.length))
  , checkEq "params/first-action1-length" (some 1200)
      (pA1?.map (fun bs => bs.length))
  , checkEq "params/first-spaces-params" (some true) paramRecoveryOk
  , checkEq "params/first-established" (some true)
      (fieldOfState? paramSt1? (fun st => st.handshakeConfirmed && st.status == .established))
  , checkEq "params/first-sent" (some true) paramSentOk
  , checkEq "params/ack-adjust-actions-two-send" (some true) (twoSendOk paramResA?)
  , checkEq "params/ack-adjust-action0-valid" true paramActionA0Ok
  , checkEq "params/ack-adjust-action1-valid" true paramActionA1Ok
  , checkEq "params/ack-adjust-action0-length" (some 1200)
      (pB0?.map (fun bs => bs.length))
  , checkEq "params/ack-adjust-action1-length" (some 1200)
      (pB1?.map (fun bs => bs.length))
  , checkEq "params/ack-adjust-followup-ok" (some true) (paramResA?.map okFlag)
  , checkEq "params/decode-exponent" (some (.ok expectedDecodedAck))
      (some decodeOk)
  , checkEq "final/ok" (some true) (finalRes?.map okFlag)
  , checkEq "final/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? finalRes?)
  , checkEq "final/recovery-equals-delivered" (some finalExpectedRec?)
      (fieldOfState? finalSt? (fun st => some st.initialSpace.recovery))
  , checkEq "final/smoothed-rtt" (some 2_122_500)
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.rtt.smoothedRtt))
  , checkEq "final/rtt-var" (some 2_620_000)
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.rtt.rttVar))
  , checkEq "final/latest-rtt" (some 10_000_000)
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.rtt.latestRtt))
  , checkEq "final/min-rtt" (some (some 1_000_000))
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.rtt.minRtt))
  , checkEq "final/refuse-invalid-range" (some (.recovery .invalidRange))
      (errorOfResultOpt? invalidRangeRes?)
  , checkEq "final/delay-zero-ok" (some true) (delayZeroRes?.map okFlag)
  , checkEq "final/delay-zero-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? delayZeroRes?)
  , checkEq "final/delay-zero-recovery" (some delayZeroExpected?)
      (fieldOfState? delayZeroSt? (fun st => some st.initialSpace.recovery))
  , checkEq "final/delay-zero-smoothed-rtt" (some 2_125_000)
      (fieldOfState? delayZeroSt? (fun st => st.initialSpace.recovery.rtt.smoothedRtt))
  ]

/-! ## Group: recovery-loss-retransmit -/

private def initialFramesMatch? (keys? : Option PacketKeys) (expectedPn : Nat)
    (expectedDcid expectedScid : Bytes) (expectedFrames : List Frame)
    (bytes : Bytes) : Bool :=
  let largest := if expectedPn == 0 then 0 else expectedPn - 1
  match keys? with
  | none => false
  | some keys =>
      match parseLong? testPrimitives keys largest bytes with
      | none => false
      | some p =>
          p.header.headerType == .initial && p.fullPn == expectedPn
            && p.header.dcid == expectedDcid && p.header.scid == expectedScid
            && p.header.token == [] && p.rest == []
            && bytes.length == 1200
            && paddedFramesOk p.plaintext p.frames expectedFrames

private def assembleStep? (st? : Option (State FakeSession)) (space : PacketNumberSpace)
    (frames : List Frame) : Option (State FakeSession × Bytes) :=
  st?.bind (fun st =>
    match State.assembleDatagram testPrimitives st space frames with
    | .ok pair => some pair
    | .error _ => none)

private def lossRetransmitCases : List CheckCase :=
  let t1 : Time := 1_000_000
  let lossScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1,
              HandshakeEvent.output .plaintext c2,
              HandshakeEvent.output .plaintext c3,
              HandshakeEvent.output .plaintext c4] :
          Except HandshakeError (List HandshakeEvent)) }
  let lossCreate := createResult clientConfig lossScript
  let lossSt0? := resultState? lossCreate
  let lossRaw? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 3 0 0 []]
  let lossRes? := receiveAt? lossSt0? lossScript t1 lossRaw?
  let lossSt? := lossRes?.bind resultState?
  let lossActions? := lossRes?.bind resultActions?
  let retrans? := datagramAt? lossActions? 0
  let lossPreCongestion :=
    let c0 := CongestionState.initial 1200
    CongestionState.onSent (CongestionState.onSent (CongestionState.onSent
      (CongestionState.onSent c0 1200) 1200) 1200) 1200
  let lossLostPacket : SentPacket :=
    { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
  let lossExpectedCongestion :=
    CongestionState.onSent
      (CongestionState.onPacketsLost
        (CongestionState.onPacketAcked lossPreCongestion 0 1200) t1 [lossLostPacket])
      1200
  let lossControlScript := lossScript
  let lossControlSt0? := createState? clientConfig lossControlScript
  let lossControlRaw? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 3 0 3 []]
  let lossControlRes? := receiveAt? lossControlSt0? lossControlScript t1 lossControlRaw?
  let lossControlSt? := lossControlRes?.bind resultState?
  let timeScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent))
      feedReplies :=
        [.ok [HandshakeEvent.output .plaintext c2]] }
  let timeSt0? := createState? clientConfig timeScript
  let timeT1 : Time := 1_000_000_000
  let timeT2 : Time := 2_000_000_000
  let timeRaw1? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 byteX]
  let timeRes1? := receiveAt? timeSt0? timeScript timeT1 timeRaw1?
  let timeSt1? := timeRes1?.bind resultState?
  let timeActions1? := timeRes1?.bind resultActions?
  let timeD0? := datagramAt? timeActions1? 0
  let timeD1? := datagramAt? timeActions1? 1
  let timeAction0Ok :=
    match timeSt1?, timeD0? with
    | some st, some d =>
        initialFrameMatches? (initialKeys? .client) 1 serverScid clientScid
          (Frame.crypto (vn c1.length) c2) d
    | _, _ => false
  let timeAction1Ok :=
    match timeSt1? with
    | some st =>
        ackActionAtOk timeActions1? 1 (initialKeys? .client) false (some st)
          .initial timeT1 2 serverScid clientScid
    | none => false
  let timeRaw2? := rawInitial? initialServerKeys clientScid serverScid 1
    [ackFrame 1 0 0 []]
  let timeRes2? := receiveAt? timeSt1? timeScript timeT2 timeRaw2?
  let timeSt2? := timeRes2?.bind resultState?
  let timeActions2? := timeRes2?.bind resultActions?
  let timeRetrans? := datagramAt? timeActions2? 0
  let timeExpectedRec? :=
    match timeSt1? with
    | none => none
    | some st =>
        match expectedAckRecovery? st.initialSpace.recovery timeT2 3 1 0 0 [] false with
        | none => none
        | some afterAck => some (RecoveryState.onPacketSent afterAck 3 timeT2 1200 true)
  let twoScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1,
              HandshakeEvent.output .plaintext c2] :
          Except HandshakeError (List HandshakeEvent)) }
  let noLossSt0? := createState? clientConfig twoScript
  let noLossRaw? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 1 0 0 []]
  let noLossRes? := receiveAt? noLossSt0? twoScript 1_000_000 noLossRaw?
  let noLossSt? := noLossRes?.bind resultState?
  let emptyScript : FakeScript := { startReply := .ok [] }
  let ctrlSt0? := createState? clientConfig emptyScript
  let ctrlStep0 := assembleStep? ctrlSt0? .initial
    [Frame.crypto off0 c1, Frame.ping]
  let ctrlSt1? := ctrlStep0.map (fun p => p.1)
  let ctrlStep1 := assembleStep? ctrlSt1? .initial [Frame.ping]
  let ctrlSt2? := ctrlStep1.map (fun p => p.1)
  let ctrlStep2 := assembleStep? ctrlSt2? .initial [Frame.ping]
  let ctrlSt3? := ctrlStep2.map (fun p => p.1)
  let ctrlStep3 := assembleStep? ctrlSt3? .initial [Frame.ping]
  let ctrlSt4? := ctrlStep3.map (fun p => p.1)
  let ctrlRawAck? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 3 0 0 []]
  let ctrlRes? := receiveAt? ctrlSt4? emptyScript t1 ctrlRawAck?
  let ctrlSt? := ctrlRes?.bind resultState?
  let ctrlActions? := ctrlRes?.bind resultActions?
  let ctrlRetrans? := datagramAt? ctrlActions? 0
  let ctrlControlRaw? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 3 0 3 []]
  let ctrlControlRes? := receiveAt? ctrlSt4? emptyScript t1 ctrlControlRaw?
  let ctrlControlSt? := ctrlControlRes?.bind resultState?
  let ackOnlySt0? := createState? clientConfig emptyScript
  let ackOnlyStep := assembleStep? ackOnlySt0? .initial [ackFrame 0 0 0 []]
  let ackOnlySt? := ackOnlyStep.map (fun p => p.1)
  let ackOnlyD? := ackOnlyStep.map (fun p => p.2)
  let cryptoOnlyStep := assembleStep? ackOnlySt0? .initial [Frame.crypto off0 c1]
  let cryptoOnlySt? := cryptoOnlyStep.map (fun p => p.1)
  let cryptoOnlyD? := cryptoOnlyStep.map (fun p => p.2)
  [ checkEq "loss/actions-single-send" (some true)
      (lossActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "loss/retransmission-valid" true
      (initialFramesMatch? (initialKeys? .client) 4 serverScid clientScid
        [Frame.crypto off0 c1] (retrans?.getD []))
  , checkEq "loss/retransmission-length" (some 1200)
      (retrans?.map (fun bs => bs.length))
  , checkEq "loss/next-pn" (some 5)
      (fieldOfState? lossSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "loss/sent-frames"
      (some
        [ { packetNumber := 1, frames := [Frame.crypto (vn c1.length) c2] }
        , { packetNumber := 2, frames := [Frame.crypto (vn (c1.length + c2.length)) c3] }
        , { packetNumber := 4, frames := [Frame.crypto off0 c1] } ])
      (fieldOfState? lossSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "loss/recovery-sent"
      (some
        [ { packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 2, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 4, sentAt := t1, size := 1200, ackEliciting := true } ])
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "loss/sent-size-matches-action" true
      (match fieldOfState? lossSt? (fun st => st.initialSpace.recovery.sent), retrans? with
       | some sent, some d =>
           (sent.reverse.head?).map (fun p => p.size == d.length) |>.getD false
       | _, _ => false)
  , checkEq "loss/bytes-in-flight" (some 3600)
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "loss/bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? lossSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 3600
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "loss/largest-acked" (some (some 3))
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.largestAcked))
  , checkEq "loss/congestion-delivered" (some lossExpectedCongestion)
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.congestion))
  , checkEq "loss/ssthresh" (some (some 6600))
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "loss/cwnd" (some 6600)
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "loss/cwnd-at-least-minimum" (some true)
      (fieldOfState? lossSt? (fun st =>
        kMinimumWindow 1200 ≤ st.initialSpace.recovery.congestion.cwnd))
  , checkEq "loss/recovery-start-time" (some (some t1))
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.congestion.recoveryStartTime))
  , checkEq "loss/pto-count" (some 0)
      (fieldOfState? lossSt? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "loss/control-ok" (some true) (lossControlRes?.map okFlag)
  , checkEq "loss/control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? lossControlRes?)
  , checkEq "loss/control-sent-empty" (some ([] : List SentPacket))
      (fieldOfState? lossControlSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "loss/control-sent-frames-empty" (some ([] : List SentPacketFrames))
      (fieldOfState? lossControlSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "loss/control-bytes-in-flight" (some 0)
      (fieldOfState? lossControlSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "loss/control-cwnd" (some 16800)
      (fieldOfState? lossControlSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "time/step1-actions-two-send" (some true) (twoSendOk timeRes1?)
  , checkEq "time/step1-action0-valid" true timeAction0Ok
  , checkEq "time/step1-action1-valid" true timeAction1Ok
  , checkEq "time/step1-action0-length" (some 1200)
      (timeD0?.map (fun bs => bs.length))
  , checkEq "time/step1-action1-length" (some 1200)
      (timeD1?.map (fun bs => bs.length))
  , checkEq "time/step1-ok" (some true) (timeRes1?.map okFlag)
  , checkEq "time/step1-next-pn" (some 3)
      (fieldOfState? timeSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "time/step1-sent-entries"
      (some
        [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 1, sentAt := timeT1, size := 1200, ackEliciting := true }
        , { packetNumber := 2, sentAt := timeT1, size := 1200, ackEliciting := false } ])
      (fieldOfState? timeSt1? (fun st => st.initialSpace.recovery.sent))
  , checkEq "time/step2-ok" (some true) (timeRes2?.map okFlag)
  , checkEq "time/step2-actions-single-send" (some true)
      (timeActions2?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "time/step2-retransmission-valid" true
      (initialFramesMatch? (initialKeys? .client) 3 serverScid clientScid
        [Frame.crypto off0 c1] (timeRetrans?.getD []))
  , checkEq "time/step2-retransmission-length" (some 1200)
      (timeRetrans?.map (fun bs => bs.length))
  , checkEq "time/step2-next-pn" (some 4)
      (fieldOfState? timeSt2? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "time/step2-sent-frames"
      (some [{ packetNumber := 3, frames := [Frame.crypto off0 c1] }])
      (fieldOfState? timeSt2? (fun st => st.initialSpace.sentFrames))
  , checkEq "time/step2-sent-entries"
      (some
        [ { packetNumber := 2, sentAt := timeT1, size := 1200, ackEliciting := false }
        , { packetNumber := 3, sentAt := timeT2, size := 1200, ackEliciting := true } ])
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.sent))
  , checkEq "time/step2-bytes-in-flight" (some 2400)
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "time/step2-bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? timeSt2? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 2400
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "time/step2-cwnd" (some 6600)
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "time/step2-ssthresh" (some (some 6600))
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "time/step2-recovery-start" (some (some timeT2))
      (fieldOfState? timeSt2? (fun st =>
        st.initialSpace.recovery.congestion.recoveryStartTime))
  , checkEq "time/step2-rtt-smoothed" (some 1_000_000_000)
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.rtt.smoothedRtt))
  , checkEq "time/step2-rtt-var" (some 500_000_000)
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.rtt.rttVar))
  , checkEq "time/step2-rtt-min" (some (some 1_000_000_000))
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.rtt.minRtt))
  , checkEq "time/step2-first-rtt-sample" (some (some timeT2))
      (fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.firstRttSample))
  , checkEq "time/step2-loss-delay"
      true
      (match fieldOfState? timeSt2? (fun st => st.initialSpace.recovery.rtt) with
       | some rtt => RttState.lossDelay rtt == 1_125_000_000
       | none => false)
  , checkEq "time/step2-recovery-delivered" (some timeExpectedRec?)
      (fieldOfState? timeSt2? (fun st => some st.initialSpace.recovery))
  , checkEq "time/no-loss-ok" (some true) (noLossRes?.map okFlag)
  , checkEq "time/no-loss-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? noLossRes?)
  , checkEq "time/no-loss-sent-retains"
      (some [{ packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }])
      (fieldOfState? noLossSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "time/no-loss-sent-frames-retain"
      (some [{ packetNumber := 0, frames := [Frame.crypto off0 c1] }])
      (fieldOfState? noLossSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "time/no-loss-bytes-in-flight" (some 1200)
      (fieldOfState? noLossSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "time/no-loss-bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? noLossSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "ping/fixture-built" true ctrlSt4?.isSome
  , checkEq "ping/fixture-sent-frames"
      (some
        [ { packetNumber := 0, frames := [Frame.crypto off0 c1, Frame.ping] }
        , { packetNumber := 1, frames := [Frame.ping] }
        , { packetNumber := 2, frames := [Frame.ping] }
        , { packetNumber := 3, frames := [Frame.ping] } ])
      (fieldOfState? ctrlSt4? (fun st => st.initialSpace.sentFrames))
  , checkEq "ping/ok" (some true) (ctrlRes?.map okFlag)
  , checkEq "ping/actions-single-send" (some true)
      (ctrlActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "ping/retransmission-valid" true
      (initialFramesMatch? (initialKeys? .client) 4 serverScid clientScid
        [Frame.crypto off0 c1, Frame.ping] (ctrlRetrans?.getD []))
  , checkEq "ping/sent-frames"
      (some
        [ { packetNumber := 1, frames := [Frame.ping] }
        , { packetNumber := 2, frames := [Frame.ping] }
        , { packetNumber := 4, frames := [Frame.crypto off0 c1, Frame.ping] } ])
      (fieldOfState? ctrlSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "ping/bytes-in-flight" (some 3600)
      (fieldOfState? ctrlSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "ping/bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? ctrlSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 3600
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "ping/control-ok" (some true) (ctrlControlRes?.map okFlag)
  , checkEq "ping/control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? ctrlControlRes?)
  , checkEq "ping/control-sent-empty" (some ([] : List SentPacket))
      (fieldOfState? ctrlControlSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "ping/control-sent-frames-empty" (some ([] : List SentPacketFrames))
      (fieldOfState? ctrlControlSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "ping/control-bytes-in-flight" (some 0)
      (fieldOfState? ctrlControlSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "ack-only/assembled" true ackOnlySt?.isSome
  , checkEq "ack-only/next-pn" (some 1)
      (fieldOfState? ackOnlySt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "ack-only/bytes-sent" true
      (match ackOnlySt?, ackOnlyD? with
       | some st, some d => st.bytesSent == d.length
       | _, _ => false)
  , checkEq "ack-only/recovery-sent"
      (some (1200, [{ packetNumber := 0, sentAt := 0, size := 1200,
                      ackEliciting := false }]))
      (match ackOnlySt?, ackOnlyD? with
       | some st, some d => some (d.length, st.initialSpace.recovery.sent)
       | _, _ => none)
  , checkEq "ack-only/sent-frames-empty" (some ([] : List SentPacketFrames))
      (fieldOfState? ackOnlySt? (fun st => st.initialSpace.sentFrames))
  , checkEq "ack-only/bytes-in-flight" (some (1200, 1200))
      (fieldOfState? ackOnlySt? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "ack-only/largest-sent" (some (some 0))
      (fieldOfState? ackOnlySt? (fun st => st.initialSpace.recovery.largestSent))
  , checkEq "ack-only/pto-deadline" (some (none : Option Time))
      (fieldOfState? ackOnlySt? (fun st => st.initialSpace.recovery.ptoDeadline))
  , checkEq "ack-only/paired-crypto-recorded" true
      (match cryptoOnlySt?, cryptoOnlyD? with
       | some st, some d =>
           st.initialSpace.recovery.sent
               == [{ packetNumber := 0, sentAt := 0, size := d.length,
                     ackEliciting := true }]
             && st.initialSpace.sentFrames
                 == [{ packetNumber := 0, frames := [Frame.crypto off0 c1] }]
       | _, _ => false)
  ]

/-! ## Group: recovery-pto-timer -/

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

private def ptoTimerCases : List CheckCase :=
  let deadline0 := RttState.pto RttState.initial 25_000_000 0
  let tEarly : Time := 1_000_000
  let tLater : Time := 2_000_000_000
  let c1Script : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent)) }
  let st0Res := createResult clientConfig c1Script
  let st0? := resultState? st0Res
  let createActions? := resultActions? st0Res
  let d0? := datagramAt? createActions? 0
  let deadlineRelOk :=
    st0?.map (fun st =>
      st.initialSpace.recovery.ptoDeadline == some deadline0
        && State.ptoDeadline st .initial == some deadline0
        && st.initialSpace.nextDeadline == some deadline0
        && State.nextDeadline st == some deadline0
        && st.initialSpace.recovery.maxAckDelay == 25_000_000
        && st.initialSpace.recovery.ptoDeadline
            == some (RttState.pto RttState.initial
              st.initialSpace.recovery.maxAckDelay 0))
  let earlyRes? := stepAt? st0? c1Script tEarly .timerExpired
  let earlyExpected? :=
    st0?.map (fun st =>
      (.ok (st, [Action.armTimer deadline0]) :
        Except ConnectionError (State FakeSession × List Action)))
  let emptyScript : FakeScript := { startReply := .ok [] }
  let serverSt0? := createState? serverConfig emptyScript
  let noDeadlineRes? := stepAt? serverSt0? emptyScript tLater .timerExpired
  let noDeadlineExpected? :=
    serverSt0?.map (fun st =>
      (.ok (st, ([] : List Action)) :
        Except ConnectionError (State FakeSession × List Action)))
  let dueRes? := stepAt? st0? c1Script deadline0 .timerExpired
  let dueSt? := dueRes?.bind resultState?
  let dueActions? := dueRes?.bind resultActions?
  let dueProbe? := datagramAt? dueActions? 0
  let next1 := deadline0 + RttState.pto RttState.initial 25_000_000 1
  let dueProbeOk :=
    initialFramesMatch? (initialKeys? .client) 1 dcid clientScid [Frame.ping]
      (dueProbe?.getD [])
  let due2Res? := stepAt? dueSt? c1Script next1 .timerExpired
  let due2St? := due2Res?.bind resultState?
  let due2Actions? := due2Res?.bind resultActions?
  let due2Probe? := datagramAt? due2Actions? 0
  let next2 := next1 + RttState.pto RttState.initial 25_000_000 2
  let due2ProbeOk :=
    initialFramesMatch? (initialKeys? .client) 2 dcid clientScid [Frame.ping]
      (due2Probe?.getD [])
  let resetServerScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext sInit] :
          Except HandshakeError (List HandshakeEvent)) }
  let resetServerCreate := createResult serverConfig resetServerScript
  let resetServerCreateSt? := resultState? resetServerCreate
  let resetServerCreateActions? := resultActions? resetServerCreate
  let resetServerBase? := createState? serverConfig emptyScript
  let resetServerSt0? :=
    resetServerBase?.bind (fun st =>
      match State.assembleDatagram testPrimitives
          { st with peerAddressValidated := true } .initial
          [Frame.crypto off0 sInit] with
      | .ok (st1, _) =>
          some { st1 with
            initialSpace := { st1.initialSpace with cryptoSendOffset := sInit.length } }
      | .error _ => none)
  let resetServerSeedOk :=
    resetServerSt0?.map (fun st =>
      st.initialSpace.recovery.sent ==
          [{ packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }]
        && st.initialSpace.nextPacketNumber == 1
        && st.initialSpace.cryptoSendOffset == sInit.length
        && st.bytesSent == 1200)
  let resetServerDue? := stepAt? resetServerSt0? emptyScript deadline0 .timerExpired
  let resetServerProbeSt? := resetServerDue?.bind resultState?
  let resetServerProbeActions? := resetServerDue?.bind resultActions?
  let resetServerProbe? := datagramAt? resetServerProbeActions? 0
  let resetServerProbeOk :=
    initialFramesMatch? (initialKeys? .server) 1 dcid serverScid [Frame.ping]
      (resetServerProbe?.getD [])
  let nowReset := deadline0 + 1_000_000
  let rawResetAck? := rawInitial? initialClientKeys dcid clientScid 0
    [ackFrame 1 0 1 []]
  let resetServerRes? := receiveAt? resetServerProbeSt? emptyScript nowReset rawResetAck?
  let resetServerSt? := resetServerRes?.bind resultState?
  let resetServerExpected? :=
    match resetServerProbeSt? with
    | none => none
    | some st =>
        expectedAckRecovery? st.initialSpace.recovery nowReset 3 1 0 1 [] false
  let resetClientScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent)) }
  let resetClientSt0? := createState? clientConfig resetClientScript
  let resetClientDue? := stepAt? resetClientSt0? resetClientScript deadline0 .timerExpired
  let resetClientProbeSt? := resetClientDue?.bind resultState?
  let rawResetServerAck? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 1 0 1 []]
  let resetClientRes? := receiveAt? resetClientProbeSt? resetClientScript nowReset
    rawResetServerAck?
  let resetClientSt? := resetClientRes?.bind resultState?
  let resetClientExpected? :=
    match resetClientProbeSt? with
    | none => none
    | some st =>
        expectedAckRecovery? st.initialSpace.recovery nowReset 3 1 0 1 [] false
  let tVal : Time := 1_000_000
  let hsValScript : FakeScript :=
    { startReply :=
        (.ok
          [ HandshakeEvent.output .plaintext c1
          , secretEvent .handshake .server .aes128GcmSha256 hsSecretServer ] :
          Except HandshakeError (List HandshakeEvent)) }
  let hsValSt0? := createState? clientConfig hsValScript
  let hsValRaw? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer) clientScid serverScid 0
    [Frame.ping]
  let hsValRes? := receiveAt? hsValSt0? hsValScript tVal hsValRaw?
  let hsValSt? := hsValRes?.bind resultState?
  let appValScript : FakeScript :=
    { startReply :=
        (.ok
          [ HandshakeEvent.output .plaintext c1
          , secretEvent .application .server .aes128GcmSha256 appSecretServer ] :
          Except HandshakeError (List HandshakeEvent)) }
  let appValSt0? := createState? clientConfig appValScript
  let doneRaw? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [Frame.handshakeDone]
  let doneRes? := receiveAt? appValSt0? appValScript tVal doneRaw?
  let doneSt? := doneRes?.bind resultState?
  let pingRaw? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [Frame.ping]
  let pingControlScript : FakeScript :=
    { startReply :=
        (.ok
          [ HandshakeEvent.output .plaintext c1
          , secretEvent .application .server .aes128GcmSha256 appSecretServer ] :
          Except HandshakeError (List HandshakeEvent)) }
  let pingControlSt0? := createState? clientConfig pingControlScript
  let pingControlRes? := receiveAt? pingControlSt0? pingControlScript tVal pingRaw?
  let pingControlSt? := pingControlRes?.bind resultState?
  [ checkEq "deadline/create-ok" (some true) (some (okFlag st0Res))
  , checkEq "deadline/relations" (some true) deadlineRelOk
  , checkEq "deadline/create-datagram-length" (some 1200)
      (d0?.map (fun bs => bs.length))
  , checkEq "deadline/early-result" earlyExpected? earlyRes?
  , checkEq "no-deadline/result" noDeadlineExpected? noDeadlineRes?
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
  , checkEq "due/bytes-in-flight" (some 2400)
      (fieldOfState? dueSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "due/bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? dueSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 2400
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "due/cwnd" (some 12000)
      (fieldOfState? dueSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "due/next-deadline" (some (some next1))
      (fieldOfState? dueSt? (fun st => State.nextDeadline st))
  , checkEq "due/second-ok" (some true) (due2Res?.map okFlag)
  , checkEq "due/second-actions-probe-and-arm" true (probeAndArmOk due2Actions? next2)
  , checkEq "due/second-probe-valid" true due2ProbeOk
  , checkEq "due/second-probe-length" (some 1200)
      (due2Probe?.map (fun bs => bs.length))
  , checkEq "due/second-pto-count" (some 2)
      (fieldOfState? due2St? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "due/second-recovery-sent"
      (some
        [ { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
        , { packetNumber := 1, sentAt := deadline0, size := 1200, ackEliciting := true }
        , { packetNumber := 2, sentAt := next1, size := 1200, ackEliciting := true } ])
      (fieldOfState? due2St? (fun st => st.initialSpace.recovery.sent))
  , checkEq "due/second-bytes-in-flight" (some 3600)
      (fieldOfState? due2St? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "due/second-bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? due2St? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 3600
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "due/second-next-deadline" (some (some next2))
      (fieldOfState? due2St? (fun st => State.nextDeadline st))
  , checkEq "server-create/withheld-actions-empty" (some ([] : List Action))
      resetServerCreateActions?
  , checkEq "server-create/withheld-bytes-sent-zero" (some 0)
      (fieldOfState? resetServerCreateSt? (fun st => st.bytesSent))
  , checkEq "server-create/withheld-next-pn-zero" (some 0)
      (fieldOfState? resetServerCreateSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-create/withheld-send-offset-zero" (some 0)
      (fieldOfState? resetServerCreateSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "server-reset/seed-ok" (some true) resetServerSeedOk
  , checkEq "server-reset/ok" (some true) (resetServerRes?.map okFlag)
  , checkEq "server-reset/probe-actions" true
      (probeAndArmOk resetServerProbeActions? (deadline0 + RttState.pto RttState.initial 25_000_000 1))
  , checkEq "server-reset/probe-valid" true resetServerProbeOk
  , checkEq "server-reset/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? resetServerRes?)
  , checkEq "server-reset/sent-empty" (some ([] : List SentPacket))
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "server-reset/bytes-in-flight" (some 0)
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "server-reset/pto-count" (some 0)
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "server-reset/cwnd" (some 14400)
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "server-reset/ssthresh" (some (none : Option Nat))
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "server-reset/largest-acked" (some (some 1))
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.recovery.largestAcked))
  , checkEq "server-reset/ranges" (some [{ low := 0, high := 0 }])
      (fieldOfState? resetServerSt? (fun st => st.initialSpace.ack.ranges))
  , checkEq "server-reset/recovery-equals-delivered" (some resetServerExpected?)
      (fieldOfState? resetServerSt? (fun st => some st.initialSpace.recovery))
  , checkEq "client-control/ok" (some true) (resetClientRes?.map okFlag)
  , checkEq "client-control/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? resetClientRes?)
  , checkEq "client-control/sent-empty" (some ([] : List SentPacket))
      (fieldOfState? resetClientSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "client-control/bytes-in-flight" (some 0)
      (fieldOfState? resetClientSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "client-control/pto-count-stays" (some 1)
      (fieldOfState? resetClientSt? (fun st => st.initialSpace.recovery.ptoCount))
  , checkEq "client-control/cwnd" (some 14400)
      (fieldOfState? resetClientSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "client-control/recovery-equals-delivered" (some resetClientExpected?)
      (fieldOfState? resetClientSt? (fun st => some st.initialSpace.recovery))
  , checkEq "validation/before-unvalidated" (some true)
      (hsValSt0?.map allSpacesUnvalidated)
  , checkEq "validation/handshake-ok" (some true) (hsValRes?.map okFlag)
  , checkEq "validation/handshake-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? hsValRes?)
  , checkEq "validation/handshake-all-validated" (some true)
      (hsValSt?.map allSpacesValidated)
  , checkEq "validation/handshake-confirmed-false" (some false)
      (fieldOfState? hsValSt? (fun st => st.handshakeConfirmed))
  , checkEq "validation/done-ok" (some true) (doneRes?.map okFlag)
  , checkEq "validation/done-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? doneRes?)
  , checkEq "validation/done-all-validated" (some true)
      (doneSt?.map allSpacesValidated)
  , checkEq "validation/done-confirmed" (some true)
      (fieldOfState? doneSt? (fun st => st.handshakeConfirmed))
  , checkEq "validation/ping-control-ok" (some true) (pingControlRes?.map okFlag)
  , checkEq "validation/ping-control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? pingControlRes?)
  , checkEq "validation/ping-control-unvalidated" (some true)
      (pingControlSt?.map allSpacesUnvalidated)
  , checkEq "validation/ping-control-confirmed-false" (some false)
      (fieldOfState? pingControlSt? (fun st => st.handshakeConfirmed))
  ]

/-! ## Group: recovery-congestion -/

private def packetSpaceWellFormed (sp : PacketSpace) : Bool :=
  decide (PacketSpace.WellFormed sp)

private def stateWellFormed (st : State FakeSession) : Bool :=
  decide (State.WellFormed st)

private def congestionCases : List CheckCase :=
  let t1 : Time := 1_000_000
  let t2 : Time := 2_000_000_000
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
        some
          (st.initialSpace.recovery.congestion.cwnd == kInitialWindow 1200
            && st.initialSpace.recovery.congestion.cwnd == 12000
            && st.initialSpace.recovery.congestion.ssthresh == none
            && st.initialSpace.recovery.congestion.recoveryStartTime == none
            && st.initialSpace.recovery.congestion.bytesInFlight == d0.length
            && st.initialSpace.recovery.congestion.bytesInFlight
                == RecoveryState.sentBytes st.initialSpace.recovery.sent
            && st.initialSpace.recovery.sent
                == [{ packetNumber := 0, sentAt := 0, size := d0.length,
                      ackEliciting := true }]
            && stateWellFormed st
            && packetSpaceWellFormed st.initialSpace
            && packetSpaceWellFormed st.handshakeSpace
            && packetSpaceWellFormed st.applicationSpace)
    | _, _ => none
  let emptyScript : FakeScript := { startReply := .ok [] }
  let serverSt0? := createState? serverConfig emptyScript
  let serverInitialOk :=
    serverSt0?.map (fun st =>
      st.initialSpace.recovery.congestion.cwnd == kInitialWindow 1200
        && st.initialSpace.recovery.congestion.bytesInFlight == 0
        && st.initialSpace.recovery.sent == [])
  let lossScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1,
              HandshakeEvent.output .plaintext c2,
              HandshakeEvent.output .plaintext c3,
              HandshakeEvent.output .plaintext c4] :
          Except HandshakeError (List HandshakeEvent)) }
  let lossSt0? := createState? clientConfig lossScript
  let rawAck3? := rawInitial? initialServerKeys clientScid serverScid 0
    [ackFrame 3 0 0 []]
  let lossRes? := receiveAt? lossSt0? lossScript t1 rawAck3?
  let lossSt? := lossRes?.bind resultState?
  let lossActions? := lossRes?.bind resultActions?
  let preCongestion :=
    let c0 := CongestionState.initial 1200
    CongestionState.onSent (CongestionState.onSent (CongestionState.onSent
      (CongestionState.onSent c0 1200) 1200) 1200) 1200
  let lostPacket : SentPacket :=
    { packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true }
  let lossExpectedCongestion :=
    CongestionState.onSent
      (CongestionState.onPacketsLost
        (CongestionState.onPacketAcked preCongestion 0 1200) t1 [lostPacket])
      1200
  let lossCongestionOk :=
    lossSt?.map (fun st =>
      let c := st.initialSpace.recovery.congestion
      c.cwnd == 6600 && c.ssthresh == some 6600 && c.recoveryStartTime == some t1
        && c.bytesInFlight == 3600 && c.bytesInFlight == RecoveryState.sentBytes
            st.initialSpace.recovery.sent
        && kMinimumWindow 1200 ≤ c.cwnd
        && c == lossExpectedCongestion)
  let rawAck12? := rawInitial? initialServerKeys clientScid serverScid 1
    [ackFrame 2 0 1 []]
  let epochRes? := receiveAt? lossSt? lossScript t2 rawAck12?
  let epochSt? := epochRes?.bind resultState?
  let epochExpectedRec? :=
    match lossSt? with
    | none => none
    | some st =>
        expectedAckRecovery? st.initialSpace.recovery t2 3 2 0 1 [] false
  let gatingBlocked : Option (State FakeSession) :=
    st0?.map (fun st =>
      { st with
          initialSpace :=
            { st.initialSpace with
                recovery :=
                  { st.initialSpace.recovery with
                      congestion :=
                        { st.initialSpace.recovery.congestion with
                            cwnd := st.initialSpace.recovery.congestion.bytesInFlight } } } })
  let blockedCryptoRefused :=
    match gatingBlocked with
    | some blocked =>
        match State.assembleDatagram testPrimitives blocked .initial [Frame.crypto off0 c2] with
        | .error .invalidState => true
        | _ => false
    | none => false
  let blockedAckInitialRefused :=
    match gatingBlocked with
    | some blocked =>
        match State.assembleDatagram testPrimitives blocked .initial [ackFrame 0 0 0 []] with
        | .error .invalidState => true
        | _ => false
    | none => false
  let blockedEmptyInitialRefused :=
    match gatingBlocked with
    | some blocked =>
        match State.assembleDatagram testPrimitives blocked .initial [] with
        | .error .invalidState => true
        | _ => false
    | none => false
  let hsKeyScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .handshake .client .aes128GcmSha256 hsSecretClient] :
          Except HandshakeError (List HandshakeEvent)) }
  let hsBlocked? :=
    (createState? clientConfig hsKeyScript).map (fun st =>
      { st with
          handshakeSpace :=
            { st.handshakeSpace with
                recovery :=
                  { st.handshakeSpace.recovery with
                      congestion :=
                        { st.handshakeSpace.recovery.congestion with
                            cwnd := st.handshakeSpace.recovery.congestion.bytesInFlight } } } })
  let hsAckStep :=
    hsBlocked?.bind (fun blocked =>
      assembleStep? (some blocked) .handshake [ackFrame 0 0 0 []])
  let hsAckSt? := hsAckStep.map (fun p => p.1)
  let hsAckD? := hsAckStep.map (fun p => p.2)
  let hsAckFrame : Frame := ackFrame 0 0 0 []
  let hsAckParsed :=
    match hsAckD?, derivedKeys? .aes128Gcm hsSecretClient with
    | some d, some keys => parseLong? testPrimitives keys 0 d
    | _, _ => none
  let hsAckDecodeOk :=
    match hsAckParsed with
    | some p =>
        let encoded := (encodeFrameList [hsAckFrame]).getD []
        p.header.headerType == .handshake && p.fullPn == 0
          && p.header.dcid == dcid && p.header.scid == clientScid
          && p.header.token == [] && p.rest == []
          && p.plaintext == encoded
          && p.frames == [hsAckFrame]
    | none => false
  let hsAckOk :=
    match hsBlocked?, hsAckSt?, hsAckD? with
    | some before, some after, some d =>
        let beforeSp := before.handshakeSpace
        let afterSp := after.handshakeSpace
        let encryptedAdvanced :=
          match (before.keysAt .handshake).send, (after.keysAt .handshake).send with
          | some sb, some sa => sa.encrypted == sb.encrypted + 1 && sb.encrypted == 0
          | _, _ => false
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
          && encryptedAdvanced
          && d.length < 1200
          && hsAckDecodeOk)
    | _, _, _ => none
  let unmodifiedSendStep :=
    st0?.bind (fun st => assembleStep? (some st) .initial [Frame.crypto off0 c2])
  let unmodifiedSendSt? := unmodifiedSendStep.map (fun p => p.1)
  let unmodifiedSendD? := unmodifiedSendStep.map (fun p => p.2)
  let unmodifiedSendOk :=
    match st0?, unmodifiedSendSt?, unmodifiedSendD? with
    | some before, some after, some d =>
        some (after.initialSpace.nextPacketNumber == 2
          && after.initialSpace.recovery.sent
              == [ { packetNumber := 0, sentAt := 0, size := 1200,
                     ackEliciting := true }
                 , { packetNumber := 1, sentAt := 0, size := d.length,
                     ackEliciting := true } ]
          && after.initialSpace.recovery.congestion.bytesInFlight == 2400
          && after.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes after.initialSpace.recovery.sent
          && after.initialSpace.sentFrames
              == [ { packetNumber := 0, frames := [Frame.crypto off0 c1] }
                 , { packetNumber := 1, frames := [Frame.crypto off0 c2] } ])
    | _, _, _ => none
  [ checkEq "initial/ok" (some true) (some (okFlag st0Res))
  , checkEq "initial/observables" (some true) initialOk
  , checkEq "initial/server-control" (some true) serverInitialOk
  , checkEq "loss/ok" (some true) (lossRes?.map okFlag)
  , checkEq "loss/congestion-values" (some true) lossCongestionOk
  , checkEq "epoch/ok" (some true) (epochRes?.map okFlag)
  , checkEq "epoch/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? epochRes?)
  , checkEq "epoch/sent-entries"
      (some [{ packetNumber := 4, sentAt := t1, size := 1200, ackEliciting := true }])
      (fieldOfState? epochSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "epoch/sent-frames"
      (some [{ packetNumber := 4, frames := [Frame.crypto off0 c1] }])
      (fieldOfState? epochSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "epoch/bytes-in-flight" (some 1200)
      (fieldOfState? epochSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "epoch/bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? epochSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "epoch/cwnd-stays" (some 6600)
      (fieldOfState? epochSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "epoch/ssthresh-stays" (some (some 6600))
      (fieldOfState? epochSt? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "epoch/recovery-start-stays" (some (some t1))
      (fieldOfState? epochSt? (fun st => st.initialSpace.recovery.congestion.recoveryStartTime))
  , checkEq "epoch/recovery-equals-delivered" (some epochExpectedRec?)
      (fieldOfState? epochSt? (fun st => some st.initialSpace.recovery))
  , checkEq "gating/blocked-crypto-refused" true blockedCryptoRefused
  , checkEq "gating/blocked-ack-initial-refused" true blockedAckInitialRefused
  , checkEq "gating/blocked-empty-initial-refused" true blockedEmptyInitialRefused
  , checkEq "gating/blocked-handshake-ack-allowed" (some true) hsAckOk
  , checkEq "gating/unmodified-send-allowed" (some true) unmodifiedSendOk
  , checkEq "gating/unmodified-send-length" (some 1200)
      (unmodifiedSendD?.map (fun bs => bs.length))
  ]

/-! ## Group: recovery-persistent-congestion -/

private def stepOkPair? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) :
    Option (State FakeSession × List Action) :=
  match res? with
  | some (.ok pair) => some pair
  | _ => none

private def byteOfNat (n : Nat) : Bytes := [UInt8.ofNat n]

private structure PersistentStates where
  st1 : State FakeSession
  actions1 : List Action
  st2 : State FakeSession
  actions2 : List Action
  st3 : State FakeSession
  actions3 : List Action
  st4 : State FakeSession
  actions4 : List Action

private def persistentStates? (t2 t3 t4 : Time) : Option PersistentStates :=
  let script : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent))
      feedReplies :=
        [ .ok [HandshakeEvent.output .plaintext c2]
        , .ok [HandshakeEvent.output .plaintext c3]
        , .ok [HandshakeEvent.output .plaintext c4]
        , .ok [HandshakeEvent.output .plaintext c5] ] }
  let t1 : Time := 1_000_000_000
  let st0? := createState? clientConfig script
  let raw0? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 (byteOfNat 0x21), ackFrame 0 0 0 []]
  let raw1? := rawInitial? initialServerKeys clientScid serverScid 1
    [Frame.crypto (vn 1) (byteOfNat 0x22)]
  let raw2? := rawInitial? initialServerKeys clientScid serverScid 2
    [Frame.crypto (vn 2) (byteOfNat 0x23)]
  let raw3? := rawInitial? initialServerKeys clientScid serverScid 3
    [Frame.crypto (vn 3) (byteOfNat 0x24)]
  match stepOkPair? (receiveAt? st0? script t1 raw0?) with
  | none => none
  | some (st1, actions1) =>
      match stepOkPair? (receiveAt? (some st1) script t2 raw1?) with
      | none => none
      | some (st2, actions2) =>
          match stepOkPair? (receiveAt? (some st2) script t3 raw2?) with
          | none => none
          | some (st3, actions3) =>
              match stepOkPair? (receiveAt? (some st3) script t4 raw3?) with
              | none => none
              | some (st4, actions4) =>
                  some { st1 := st1, actions1 := actions1, st2 := st2,
                         actions2 := actions2, st3 := st3, actions3 := actions3,
                         st4 := st4, actions4 := actions4 }

private def outputAndAckOk (st : State FakeSession) (actions : List Action)
    (now : Time) (outPn ackPn : Nat) (outFrame : Frame) : Bool :=
  actions.length == 2 && allSendDatagrams actions
    && initialFramesMatch? (initialKeys? .client) outPn serverScid clientScid
        [outFrame] ((datagramAt? (some actions) 0).getD [])
    && ackActionAtOk (some actions) 1 (initialKeys? .client) false (some st)
        .initial now ackPn serverScid clientScid

private def persistentCongestionCases : List CheckCase :=
  let t1 : Time := 1_000_000_000
  let t2 : Time := 2_000_000_000
  let t3 : Time := 12_000_000_000
  let t4 : Time := 13_000_000_000
  let t5 : Time := 14_000_000_000
  let ps? := persistentStates? t2 t3 t4
  let st1? := ps?.map (fun ps => ps.st1)
  let st2? := ps?.map (fun ps => ps.st2)
  let st3? := ps?.map (fun ps => ps.st3)
  let st4? := ps?.map (fun ps => ps.st4)
  let step1Ok :=
    match ps? with
    | some ps =>
        outputAndAckOk ps.st1 ps.actions1 t1 1 2
          (Frame.crypto (vn c1.length) c2)
    | none => false
  let step2Ok :=
    match ps? with
    | some ps =>
        outputAndAckOk ps.st2 ps.actions2 t2 3 4
          (Frame.crypto (vn (c1.length + c2.length)) c3)
    | none => false
  let step3Ok :=
    match ps? with
    | some ps =>
        outputAndAckOk ps.st3 ps.actions3 t3 5 6
          (Frame.crypto (vn (c1.length + c2.length + c3.length)) c4)
    | none => false
  let step4Ok :=
    match ps? with
    | some ps =>
        outputAndAckOk ps.st4 ps.actions4 t4 7 8
          (Frame.crypto (vn (c1.length + c2.length + c3.length + c4.length)) c5)
    | none => false
  let beforeSentOk :=
    st4?.map (fun st =>
      st.initialSpace.recovery.sent
          == [ { packetNumber := 1, sentAt := t1, size := 1200, ackEliciting := true }
             , { packetNumber := 2, sentAt := t1, size := 1200, ackEliciting := false }
             , { packetNumber := 3, sentAt := t2, size := 1200, ackEliciting := true }
             , { packetNumber := 4, sentAt := t2, size := 1200, ackEliciting := false }
             , { packetNumber := 5, sentAt := t3, size := 1200, ackEliciting := true }
             , { packetNumber := 6, sentAt := t3, size := 1200, ackEliciting := false }
             , { packetNumber := 7, sentAt := t4, size := 1200, ackEliciting := true }
             , { packetNumber := 8, sentAt := t4, size := 1200, ackEliciting := false } ]
        && st.initialSpace.recovery.sent.map (fun p => p.sentAt)
            == [t1, t1, t2, t2, t3, t3, t4, t4]
        && st.initialSpace.recovery.congestion.bytesInFlight == 9600
        && st.initialSpace.recovery.congestion.bytesInFlight
            == RecoveryState.sentBytes st.initialSpace.recovery.sent
        && st.initialSpace.recovery.largestSent == some 8)
  let pnC? := st4?.bind (fun st =>
    (sentEntryAt? st t4).map (fun p => p.packetNumber))
  let rawFinal? :=
    pnC?.bind (fun pnC =>
      rawInitial? initialServerKeys clientScid serverScid 4 [ackFrame pnC 0 0 []])
  let finalScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext c1] :
          Except HandshakeError (List HandshakeEvent))
      feedReplies :=
        [ .ok [HandshakeEvent.output .plaintext c2]
        , .ok [HandshakeEvent.output .plaintext c3]
        , .ok [HandshakeEvent.output .plaintext c4]
        , .ok [HandshakeEvent.output .plaintext c5] ] }
  let finalRes2? := receiveAt? st4? finalScript t5 rawFinal?
  let finalSt? := finalRes2?.bind resultState?
  let finalActions? := finalRes2?.bind resultActions?
  let finalRetrans? := datagramAt? finalActions? 0
  let expectedPpn? := st4?.map (fun st => st.initialSpace.nextPacketNumber)
  let finalRetransOk :=
    match expectedPpn? with
    | some pn =>
        pn == 9
          && initialFramesMatch? (initialKeys? .client) pn serverScid clientScid
              [ Frame.crypto (vn c1.length) c2
              , Frame.crypto (vn (c1.length + c2.length)) c3
              , Frame.crypto (vn (c1.length + c2.length + c3.length)) c4 ]
              (finalRetrans?.getD [])
    | none => false
  let finalSentFrames :=
    [ { packetNumber := 9
        frames :=
          [ Frame.crypto (vn c1.length) c2
          , Frame.crypto (vn (c1.length + c2.length)) c3
          , Frame.crypto (vn (c1.length + c2.length + c3.length)) c4 ] } ]
  let finalExpectedRec? :=
    match st4?, pnC?, rawFinal? with
    | some st, some pnC, some _ =>
        match expectedAckRecovery? st.initialSpace.recovery t5 3 pnC 0 0 [] false with
        | none => none
        | some afterAck =>
            some (RecoveryState.onPacketSent afterAck 9 t5 1200 true)
    | _, _, _ => none
  let ctrlT2 : Time := 2_000_000_000
  let ctrlT3 : Time := 3_000_000_000
  let ctrlT4 : Time := 13_000_000_000
  let ctrlPs? := persistentStates? ctrlT2 ctrlT3 ctrlT4
  let ctrlSt4? := ctrlPs?.map (fun ps => ps.st4)
  let ctrlPnC? := ctrlSt4?.bind (fun st =>
    (sentEntryAt? st ctrlT4).map (fun p => p.packetNumber))
  let ctrlRawFinal? :=
    ctrlPnC?.bind (fun pnC =>
      rawInitial? initialServerKeys clientScid serverScid 4 [ackFrame pnC 0 0 []])
  let ctrlRes? := receiveAt? ctrlSt4? finalScript t5 ctrlRawFinal?
  let ctrlSt? := ctrlRes?.bind resultState?
  let ctrlActions? := ctrlRes?.bind resultActions?
  let ctrlExpectedRec? :=
    match ctrlSt4?, ctrlPnC? with
    | some st, some pnC =>
        match expectedAckRecovery? st.initialSpace.recovery t5 3 pnC 0 0 [] false with
        | none => none
        | some afterAck =>
            some (RecoveryState.onPacketSent afterAck 9 t5 1200 true)
    | _, _ => none
  [ checkEq "sequence/steps-1-to-4" true (step1Ok && step2Ok && step3Ok && step4Ok)
  , checkEq "before/sent-and-inflight" (some true) beforeSentOk
  , checkEq "before/largest-at-t4" (some (some 7)) (pnC?.map some)
  , checkEq "before/next-pn" (some 9) expectedPpn?
  , checkEq "final/actions-single-send" (some true)
      (finalActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "final/retransmission-valid" true finalRetransOk
  , checkEq "final/retransmission-length" (some 1200)
      (finalRetrans?.map (fun bs => bs.length))
  , checkEq "final/sent-entries"
      (some
        [ { packetNumber := 8, sentAt := t4, size := 1200, ackEliciting := false }
        , { packetNumber := 9, sentAt := t5, size := 1200, ackEliciting := true } ])
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "final/sent-frames" (some finalSentFrames)
      (fieldOfState? finalSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "final/cwnd" (some 2400)
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "final/cwnd-minimum-window" (some true)
      (fieldOfState? finalSt? (fun st =>
        st.initialSpace.recovery.congestion.cwnd == kMinimumWindow 1200))
  , checkEq "final/ssthresh" (some (some 7200))
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "final/recovery-start" (some (some t5))
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.congestion.recoveryStartTime))
  , checkEq "final/bytes-in-flight" (some 2400)
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.congestion.bytesInFlight))
  , checkEq "final/bytes-in-flight-equals-sent-bytes" (some true)
      (fieldOfState? finalSt? (fun st =>
        st.initialSpace.recovery.congestion.bytesInFlight == 2400
          && st.initialSpace.recovery.congestion.bytesInFlight
              == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "final/largest-acked" (some (some 7))
      (fieldOfState? finalSt? (fun st => st.initialSpace.recovery.largestAcked))
  , checkEq "final/recovery-equals-delivered" (some finalExpectedRec?)
      (fieldOfState? finalSt? (fun st => some st.initialSpace.recovery))
  , checkEq "control/actions-single-send" (some true)
      (ctrlActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "control/cwnd" (some 7200)
      (fieldOfState? ctrlSt? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "control/ssthresh" (some (some 7200))
      (fieldOfState? ctrlSt? (fun st => st.initialSpace.recovery.congestion.ssthresh))
  , checkEq "control/recovery-start" (some (some t5))
      (fieldOfState? ctrlSt? (fun st => st.initialSpace.recovery.congestion.recoveryStartTime))
  , checkEq "control/bytes-in-flight" (some (2400, 2400))
      (fieldOfState? ctrlSt? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "control/sent-entries"
      (some
        [ { packetNumber := 8, sentAt := ctrlT4, size := 1200, ackEliciting := false }
        , { packetNumber := 9, sentAt := t5, size := 1200, ackEliciting := true } ])
      (fieldOfState? ctrlSt? (fun st => st.initialSpace.recovery.sent))
  , checkEq "control/recovery-equals-delivered" (some ctrlExpectedRec?)
      (fieldOfState? ctrlSt? (fun st => some st.initialSpace.recovery))
  , checkEq "control/differs-from-persistent" true
      (match fieldOfState? finalSt? (fun st => st.initialSpace.recovery.congestion.cwnd),
             fieldOfState? ctrlSt? (fun st => st.initialSpace.recovery.congestion.cwnd) with
       | some a, some b => a == 2400 && b == 7200 && a != b
       | _, _ => false)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/recovery-ack-emission",
      cases := ackEmissionCases }
  , { name := "contract/connection-engine/recovery-ack-processing",
      cases := ackProcessingCases }
  , { name := "contract/connection-engine/recovery-loss-retransmit",
      cases := lossRetransmitCases }
  , { name := "contract/connection-engine/recovery-pto-timer",
      cases := ptoTimerCases }
  , { name := "contract/connection-engine/recovery-congestion",
      cases := congestionCases }
  , { name := "contract/connection-engine/recovery-persistent-congestion",
      cases := persistentCongestionCases }
  ]

end Recovery
end ConnectionEngine
end Contracts
end QuicCheck
