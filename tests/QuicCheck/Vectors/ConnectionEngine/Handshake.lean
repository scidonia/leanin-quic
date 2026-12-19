import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine handshake helper checks

Direct public-API checks for `Quic.Connection.Engine` handshake behavior: traffic-key
installation per role, suite, level, and direction, CRYPTO send offsets and queued output
flush, handshake close codes bound to the TLS binding mapping, and local and peer
connection-ID transitions bound to delivered `ConnectionIds` results and raw 1-RTT frames.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine
namespace Handshake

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
private def off5 : Varint := v 5 (by decide)
private def off3 : Varint := v 3 (by decide)

private def dcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
private def clientScid : Bytes := [0x01, 0x02, 0x03, 0x04]
private def serverScid : Bytes := [0x05, 0x06, 0x07, 0x08]
private def otherScid : Bytes := [0x11, 0x12, 0x13, 0x14]
private def h3 : Bytes := [0x68, 0x33]
private def otherAlpn : Bytes := [0x68, 0x32]

private def tokenA : Bytes :=
  [ 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
    0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f ]
private def tokenB : Bytes :=
  [ 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27,
    0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f ]
private def tokenC : Bytes :=
  [ 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37,
    0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f ]
private def token15 : Bytes := tokenA.take 15
private def token16 : Bytes := tokenA

private def cidA : Bytes := [0x21, 0x22, 0x23, 0x24]
private def cidB : Bytes := [0x25, 0x26, 0x27, 0x28]
private def cidC : Bytes := [0x29, 0x2a, 0x2b, 0x2c]
private def cid21 : Bytes := List.replicate 21 (0x33 : UInt8)

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000

private def clientHello : Bytes := [0x63, 0x68, 0x2d, 0x31]
private def serverHelloM : Bytes := [0x73, 0x6d, 0x31, 0x6d, 0x32]
private def clientHelloM : Bytes := [0x63, 0x6d, 0x31, 0x6d, 0x32]
private def c1 : Bytes := [0x63, 0x31, 0x01]
private def c2 : Bytes := [0x63, 0x32, 0x02]
private def h1 : Bytes := [0x68, 0x31, 0x03]
private def h2 : Bytes := [0x68, 0x32, 0x06]
private def appChunk : Bytes := [0x61, 0x70, 0x09]
private def msg1 : Bytes := [0x6d, 0x31, 0x01]
private def msg2 : Bytes := [0x6d, 0x32, 0x02]
private def serverHelloRaw : Bytes := [0x73, 0x72, 0x07]
private def serverHelloEvents : Bytes := [0x73, 0x68, 0x2d, 0x31]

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

/-! ## Configuration and result helpers -/

private def validClientTp : TransportParameters :=
  { initialSourceConnectionId := some clientScid }

private def validServerTp : TransportParameters :=
  { initialSourceConnectionId := some serverScid
    originalDestinationConnectionId := some dcid }

private def clientConfig : Config :=
  { role := .client
    localTransportParameters := { initialSourceConnectionId := some clientScid }
    initialDcid := dcid
    localInitialScid := clientScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def serverConfig : Config :=
  { role := .server
    localTransportParameters := { initialSourceConnectionId := some serverScid }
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

private def sessionOfState? (st? : Option (State FakeSession)) : Option FakeSession :=
  st?.bind (fun st => st.session)

private def abortedOfState? (st? : Option (State FakeSession)) : Option Bool :=
  (sessionOfState? st?).map (fun s => s.aborted)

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

private def paddingFramesOk (frames : List Frame) (plaintext : Bytes)
    (expectedFrames : List Frame) : Bool :=
  match encodeFrameList expectedFrames with
  | none => false
  | some encoded =>
      frames == expectedFrames ++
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

private def ackFramesMatch? (st : State FakeSession) (space : PacketNumberSpace) (now : Time)
    (plaintext : Bytes) (frames : List Frame) : Bool :=
  match AckRanges.frameFields (st.packetSpace space).ack now with
  | none => false
  | some fields =>
      match ackFrameFromFields? fields with
      | none => false
      | some ackFrame =>
          match encodeFrameList [ackFrame] with
          | none => false
          | some encoded =>
              plaintext == encoded ++
                  List.replicate (plaintext.length - encoded.length) (0 : UInt8)
                && frames == [ackFrame] ++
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

private def singleAckOk (res? : Option
    (Except ConnectionError (State FakeSession × List Action)))
    (keys? : Option PacketKeys) (short : Bool) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) : Bool :=
  (singleAckState? res? keys? short space now expectedPn expectedDcid expectedScid).isSome

private def ackActionAtOk (actions? : Option (List Action))
    (i : Nat) (keys? : Option PacketKeys) (short : Bool)
    (st? : Option (State FakeSession)) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) : Bool :=
  match datagramAt? actions? i, st? with
  | some d, some st =>
      ackDatagramMatches? keys? short expectedPn expectedDcid expectedScid st space now d
  | _, _ => false

private def parseLongFrom? (keys? : Option PacketKeys) (largest : Nat)
    (bs? : Option Bytes) : Option ParsedLong :=
  match keys?, bs? with
  | some keys, some bs => parseLong? testPrimitives keys largest bs
  | _, _ => none

private def transportClose (code : Nat) : CloseInfo :=
  { errorCode := code
    frameType := none
    reason := []
    source := .transportError }

private def closedChecks (label : String)
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (expectedCode : Nat) : List CheckCase :=
  let st? := res?.bind resultState?
  [ checkEq s!"{label}/ok" (some true) (res?.map okFlag)
  , checkEq s!"{label}/status" (some Status.closed)
      (fieldOfState? st? (fun st => st.status))
  , checkEq s!"{label}/close-code" (some (some expectedCode))
      (fieldOfState? st? (fun st => st.closeInfo.map (fun c => c.errorCode)))
  , checkEq s!"{label}/source" (some (some CloseSource.transportError))
      (fieldOfState? st? (fun st => st.closeInfo.map (fun c => c.source)))
  , checkEq s!"{label}/close-info" (some (some (transportClose expectedCode)))
      (fieldOfState? st? (fun st => st.closeInfo))
  , checkEq s!"{label}/handshake-complete" (some false)
      (fieldOfState? st? (fun st => st.handshakeComplete))
  , checkEq s!"{label}/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? res?)
  , checkEq s!"{label}/aborted" (some true) (abortedOfState? st?)
  ]

private def serverEventsRun? (cfg : Config) (events : List HandshakeEvent) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  let script : FakeScript :=
    { startReply := .ok []
      feedReplies := [.ok events] }
  let raw? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 clientHelloM]
  match createState? cfg script, raw? with
  | some st, some bs =>
      some (step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs))
  | _, _ => none

private def serverCompleteRun? (cfg : Config) (peerTp : Option Bytes)
    (selectedAlpn : Option Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  serverEventsRun? cfg
    [ HandshakeEvent.complete
        { peerTransportParameters := peerTp
          selectedAlpn := selectedAlpn } ]

private def serverFeedErrorRun? (cfg : Config) (error : HandshakeError) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  let script : FakeScript :=
    { startReply := .ok []
      feedReplies := [.error error] }
  let raw? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 clientHelloM]
  match createState? cfg script, raw? with
  | some st, some bs =>
      some (step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs))
  | _, _ => none

private def serverFeedErrorAbortRun? (cfg : Config) (error abortError : HandshakeError) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  let script : FakeScript :=
    { startReply := .ok []
      feedReplies := [.error error]
      abortReply := .error abortError }
  let raw? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 clientHelloM]
  match createState? cfg script, raw? with
  | some st, some bs =>
      some (step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs))
  | _, _ => none

private def tpEncoded? (tp : TransportParameters) : Option Bytes :=
  exceptOk? (encodeTransportParameters tp)

/-! ## Group 1: handshake-key-install -/

private def suiteAlg : CipherSuite → AeadAlgorithm
  | .aes128GcmSha256 => .aes128Gcm
  | .chacha20Poly1305Sha256 => .chacha20Poly1305
  | .aes256GcmSha384 => .aes128Gcm
  | .aes128Ccm8Sha256 => .aes128Gcm

private def keyInstallCase (label : String) (role : Endpoint) (suite : CipherSuite) :
    List CheckCase :=
  let alg := suiteAlg suite
  let cfg := match role with | .client => clientConfig | .server => serverConfig
  let script : FakeScript :=
    { startReply :=
        (.ok
          [ secretEvent .handshake .client suite hsSecretClient
          , secretEvent .handshake .server suite hsSecretServer
          , secretEvent .application .client suite appSecretClient
          , secretEvent .application .server suite appSecretServer ] :
          Except HandshakeError (List HandshakeEvent)) }
  let st? := createState? cfg script
  let hsSendSecret := match role with | .client => hsSecretClient | .server => hsSecretServer
  let hsRecvSecret := match role with | .client => hsSecretServer | .server => hsSecretClient
  let appSendSecret := match role with | .client => appSecretClient | .server => appSecretServer
  let appRecvSecret := match role with | .client => appSecretServer | .server => appSecretClient
  let hsSendKeys? := derivedKeys? alg hsSendSecret
  let hsRecvKeys? := derivedKeys? alg hsRecvSecret
  let appSendKeys? := derivedKeys? alg appSendSecret
  let appRecvKeys? := derivedKeys? alg appRecvSecret
  let expectedHsLevel? : Option LevelKeys :=
    match hsSendKeys?, hsRecvKeys? with
    | some sendKeys, some recvKeys =>
        some { send := some (PacketSendState.init sendKeys)
               receive := some recvKeys
               receiveKeyPhase := false
               discarded := false }
    | _, _ => none
  let expectedAppLevel? : Option LevelKeys :=
    match appSendKeys?, appRecvKeys? with
    | some sendKeys, some recvKeys =>
        some { send := some (PacketSendState.init sendKeys)
               receive := some recvKeys
               receiveKeyPhase := false
               discarded := false }
    | _, _ => none
  let observedHsLevel? := fieldOfState? st? (fun st => st.keysAt .handshake)
  let observedAppLevel? := fieldOfState? st? (fun st => st.keysAt .oneRtt)
  [ checkEq s!"{label}/derived-hs-send" true hsSendKeys?.isSome
  , checkEq s!"{label}/derived-hs-receive" true hsRecvKeys?.isSome
  , checkEq s!"{label}/derived-app-send" true appSendKeys?.isSome
  , checkEq s!"{label}/derived-app-receive" true appRecvKeys?.isSome
  , checkEq s!"{label}/keysAt-handshake" expectedHsLevel? observedHsLevel?
  , checkEq s!"{label}/keysAt-application" expectedAppLevel? observedAppLevel?
  , checkEq s!"{label}/handshake-send-keys" (some hsSendKeys?)
      (fieldOfState? st? (fun st => (st.keysAt .handshake).send.map (fun s => s.keys)))
  , checkEq s!"{label}/handshake-receive-keys" (some hsRecvKeys?)
      (fieldOfState? st? (fun st => (st.keysAt .handshake).receive))
  , checkEq s!"{label}/application-send-keys" (some appSendKeys?)
      (fieldOfState? st? (fun st => (st.keysAt .oneRtt).send.map (fun s => s.keys)))
  , checkEq s!"{label}/application-receive-keys" (some appRecvKeys?)
      (fieldOfState? st? (fun st => (st.keysAt .oneRtt).receive))
  , checkEq s!"{label}/encrypt-counters-zero" (some true)
      (fieldOfState? st? (fun st =>
        match (st.keysAt .handshake).send, (st.keysAt .oneRtt).send with
        | some hs, some app => hs.encrypted == 0 && app.encrypted == 0
        | _, _ => false))
  , checkEq s!"{label}/zero-rtt-all-none" (some true)
      (fieldOfState? st? (fun st =>
        let z := st.keysAt .zeroRtt
        z.send == none && z.receive == none
          && z.receiveKeyPhase == false && z.discarded == false))
  ]

private def handshakeKeyInstallCases : List CheckCase :=
  keyInstallCase "client/aes128" .client .aes128GcmSha256
  ++ keyInstallCase "client/chacha20" .client .chacha20Poly1305Sha256
  ++ keyInstallCase "server/aes128" .server .aes128GcmSha256
  ++ keyInstallCase "server/chacha20" .server .chacha20Poly1305Sha256
  ++ [ checkEq "refuse/disallowed-suite"
        (some (.tls .cipherSuiteNotAllowed))
        (errorOfResult (createResult clientConfig
          { startReply :=
              (.ok [secretEvent .handshake .client .aes256GcmSha384 hsSecretClient] :
                Except HandshakeError (List HandshakeEvent)) }))
     , checkEq "control/valid-install"
        (some true)
        ((createState? clientConfig
          { startReply :=
              (.ok [secretEvent .handshake .client .aes128GcmSha256 hsSecretClient] :
                Except HandshakeError (List HandshakeEvent)) }).map
          (fun st => (st.keysAt .handshake).send.isSome))
     ]

/-! ## Group 2: handshake-crypto-offsets -/

private def handshakeCryptoOffsetCases : List CheckCase :=
  let script : FakeScript :=
    { startReply :=
        (.ok
          [ HandshakeEvent.output .plaintext c1
          , HandshakeEvent.output .plaintext c2
          , HandshakeEvent.output .handshake h1
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient ] :
          Except HandshakeError (List HandshakeEvent))
      feedReplies :=
        [ .ok [HandshakeEvent.output .handshake h2] ] }
  let res := createResult clientConfig script
  let st? := resultState? res
  let actions? := resultActions? res
  let d0? := datagramAt? actions? 0
  let d1? := datagramAt? actions? 1
  let d2? := datagramAt? actions? 2
  let p0 := match d0?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let p1 := match d1?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let p2 := match d2?, derivedKeys? .aes128Gcm hsSecretClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let prevHsOffset? := fieldOfState? st? (fun st => st.handshakeSpace.cryptoSendOffset)
  let prevHsNextPn? := fieldOfState? st? (fun st => st.handshakeSpace.nextPacketNumber)
  let rawServer? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 serverHelloRaw]
  let stepRes? :=
    match st?, rawServer? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs))
    | _, _ => none
  let stepSt? := stepRes?.bind resultState?
  let stepActions? := stepRes?.bind resultActions?
  let stepD? := datagramAt? stepActions? 0
  let stepP :=
    match stepD? with
    | some bs => parseLong? testPrimitives (derivedKeys .aes128Gcm hsSecretClient) 0 bs
    | none => none
  let stepD1? := datagramAt? stepActions? 1
  let stepP1 :=
    match stepD1?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let stepAckOk :=
    ackActionAtOk stepActions? 1 (initialKeys? .client) false stepSt?
      .initial t1 2 serverScid clientScid
  let stepInitialSentOk :=
    match fieldOfState? stepSt? (fun st =>
        (st.initialSpace.recovery.sent, st.initialSpace.sentFrames,
         st.initialSpace.recovery.congestion.bytesInFlight)) with
    | some (sent, sf, inFlight) =>
        let expectedSent :=
          [{ packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true },
           { packetNumber := 1, sentAt := 0, size := 1200, ackEliciting := true },
           { packetNumber := 2, sentAt := t1, size := 1200, ackEliciting := false }]
        let expectedFrames :=
          [{ packetNumber := 0, frames := [Frame.crypto off0 c1] },
           { packetNumber := 1, frames := [Frame.crypto (vn c1.length) c2] }]
        some (sent == expectedSent && sf == expectedFrames
          && inFlight == 3600 && inFlight == RecoveryState.sentBytes sent)
    | none => none
  let queuedScript : FakeScript :=
    { startReply := .ok []
      feedReplies :=
        [ .ok [HandshakeEvent.output .application appChunk]
        , .ok [secretEvent .application .client .aes128GcmSha256 appSecretClient] ] }
  let qSt0? := createState? clientConfig queuedScript
  let qRaw0? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 msg1]
  let qRes1? :=
    match qSt0?, qRaw0? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake queuedScript) t0 st
          (.receiveDatagram bs))
    | _, _ => none
  let qSt1? := qRes1?.bind resultState?
  let qRaw1? := rawInitial? initialServerKeys clientScid serverScid 1
    [Frame.crypto (vn msg1.length) msg2]
  let qRes2? :=
    match qSt1?, qRaw1? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake queuedScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let qSt2? := qRes2?.bind resultState?
  let qActions1? := qRes1?.bind resultActions?
  let qActions2? := qRes2?.bind resultActions?
  let qD? := datagramAt? qActions2? 0
  let qParsed := match qD? with
    | some bs =>
        parseShort? testPrimitives (derivedKeys .aes128Gcm appSecretClient)
          serverScid.length 0 bs
    | none => none
  let qD1? := datagramAt? qActions2? 1
  let qP1 :=
    match qD1?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let qA1? := datagramAt? qActions1? 0
  let qA1Parsed :=
    match qA1?, initialKeys? .client with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let qStep1AckOk :=
    singleAckOk qRes1? (initialKeys? .client) false .initial t0 0 serverScid clientScid
  let qStep2AckOk :=
    ackActionAtOk qActions2? 1 (initialKeys? .client) false qSt2?
      .initial t1 1 serverScid clientScid
  let qAppSentOk :=
    match fieldOfState? qSt2? (fun st =>
        (st.applicationSpace.recovery.sent, st.applicationSpace.sentFrames,
         st.applicationSpace.recovery.congestion.bytesInFlight)), qD? with
    | some (sent, sf, inFlight), some d =>
        some (sent == [{ packetNumber := 0, sentAt := t1, size := d.length,
                         ackEliciting := true }]
          && sf == [{ packetNumber := 0, frames := [Frame.crypto off0 appChunk] }]
          && inFlight == d.length && inFlight == RecoveryState.sentBytes sent)
    | _, _ => none
  let qInitialRecoverySentOk :=
    qSt2?.map (fun st =>
      st.initialSpace.recovery.sent ==
          [{ packetNumber := 0, sentAt := t0, size := 1200, ackEliciting := false },
           { packetNumber := 1, sentAt := t1, size := 1200, ackEliciting := false }]
        && st.initialSpace.sentFrames == []
        && st.initialSpace.recovery.congestion.bytesInFlight == 2400
        && st.initialSpace.recovery.congestion.bytesInFlight
          == RecoveryState.sentBytes st.initialSpace.recovery.sent)
  [ checkEq "create/actions-three-send" (some true)
      (actions?.map (fun acts => acts.length == 3 && allSendDatagrams acts))
  , checkEq "create/initial0-length" (some 1200) (d0?.map (fun bs => bs.length))
  , checkEq "create/initial1-length" (some 1200) (d1?.map (fun bs => bs.length))
  , checkEq "create/handshake-under-1200" (some true)
      (d2?.map (fun bs => decide (bs.length < 1200)))
  , checkEq "create/initial0-pn-offset"
      (some ((0 : Nat), (0 : Nat)))
      (p0.map (fun p => (p.fullPn, match p.frames with
        | Frame.crypto offset _ :: _ => offset.value | _ => 999)))
  , checkEq "create/initial1-pn-offset"
      (some ((1 : Nat), c1.length))
      (p1.map (fun p => (p.fullPn, match p.frames with
        | Frame.crypto offset _ :: _ => offset.value | _ => 999)))
  , checkEq "create/handshake-pn-offset"
      (some ((0 : Nat), (0 : Nat)))
      (p2.map (fun p => (p.fullPn, match p.frames with
        | Frame.crypto offset _ :: _ => offset.value | _ => 999)))
  , checkEq "create/initial0-frames" true
      (match p0 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 c1]
       | none => false)
  , checkEq "create/initial1-frames" true
      (match p1 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto (vn c1.length) c2]
       | none => false)
  , checkEq "create/handshake-frames" true
      (match p2 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 h1]
       | none => false)
  , checkEq "create/initial-send-offset" (some (c1.length + c2.length))
      (fieldOfState? st? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "create/handshake-send-offset" (some h1.length)
      (fieldOfState? st? (fun st => st.handshakeSpace.cryptoSendOffset))
  , checkEq "create/initial-next-pn" (some 2)
      (fieldOfState? st? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "create/handshake-next-pn" (some 1)
      (fieldOfState? st? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "create/bytes-sent-sum" true
      (match st?, d0?, d1?, d2? with
       | some st, some d0, some d1, some d2 =>
           st.bytesSent == d0.length + d1.length + d2.length
       | _, _, _, _ => false)
  , checkEq "create/initial-encrypted" (some (some 2))
      (fieldOfState? st? (fun st => (st.keysAt .initial).send.map (fun s => s.encrypted)))
  , checkEq "create/handshake-encrypted" (some (some 1))
      (fieldOfState? st? (fun st => (st.keysAt .handshake).send.map (fun s => s.encrypted)))
  , checkEq "step/actions-two-send" (some true)
      (stepActions?.map (fun acts => acts.length == 2 && allSendDatagrams acts))
  , checkEq "step/handshake-offset" prevHsOffset?
      (stepP.map (fun p => match p.frames with
        | Frame.crypto offset _ :: _ => offset.value | _ => 999))
  , checkEq "step/handshake-pn" prevHsNextPn? (stepP.map (fun p => p.fullPn))
  , checkEq "step/handshake-frames" true
      (match stepP with
       | some p => paddingFramesOk p.frames p.plaintext
           [Frame.crypto (vn h1.length) h2]
       | none => false)
  , checkEq "step/handshake-send-offset-advanced"
      (some ((h1.length) + h2.length))
      (fieldOfState? stepSt? (fun st => st.handshakeSpace.cryptoSendOffset))
  , checkEq "step/handshake-next-pn-advanced" (some 2)
      (fieldOfState? stepSt? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "step/action1-length" (some 1200)
      (stepD1?.map (fun bs => bs.length))
  , checkEq "step/action1-header" (some (LongHeaderType.initial, 2))
      (stepP1.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "step/action1-dcid" (some serverScid)
      (stepP1.map (fun p => p.header.dcid))
  , checkEq "step/action1-scid" (some clientScid)
      (stepP1.map (fun p => p.header.scid))
  , checkEq "step/action1-frames" true
      (match stepSt?, stepP1 with
       | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
       | _, _ => false)
  , checkEq "step/action1-valid" true stepAckOk
  , checkEq "step/initial-next-pn-advanced" (some 3)
      (fieldOfState? stepSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "step/initial-sent-frames"
      (some
        [ { packetNumber := 0, frames := [Frame.crypto off0 c1] }
        , { packetNumber := 1, frames := [Frame.crypto (vn c1.length) c2] } ])
      (fieldOfState? stepSt? (fun st => st.initialSpace.sentFrames))
  , checkEq "step/initial-recovery-sent" (some true) stepInitialSentOk
  , checkEq "queued/step1-actions-single-ack" true qStep1AckOk
  , checkEq "queued/step1-action-length" (some 1200)
      (qA1?.map (fun bs => bs.length))
  , checkEq "queued/step1-action-header" (some (LongHeaderType.initial, 0))
      (qA1Parsed.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "queued/step1-action-dcid" (some serverScid)
      (qA1Parsed.map (fun p => p.header.dcid))
  , checkEq "queued/step1-action-scid" (some clientScid)
      (qA1Parsed.map (fun p => p.header.scid))
  , checkEq "queued/step1-action-frames" true
      (match qSt1?, qA1Parsed with
       | some st, some p => ackFramesMatch? st .initial t0 p.plaintext p.frames
       | _, _ => false)
  , checkEq "queued/step1-initial-next-pn" (some 1)
      (fieldOfState? qSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "queued/step1-initial-recovery-sent" (some true)
      (qSt1?.map (fun st =>
        st.initialSpace.recovery.sent ==
            [{ packetNumber := 0, sentAt := t0, size := 1200, ackEliciting := false }]
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.bytesInFlight == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight
            == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "queued/step1-app-offset-zero" (some 0)
      (fieldOfState? qSt1? (fun st => st.applicationSpace.cryptoSendOffset))
  , checkEq "queued/step2-actions-two-send" (some true)
      (qActions2?.map (fun acts =>
        acts.length == 2 && allSendDatagrams acts))
  , checkEq "queued/step2-short-dcid" (some serverScid)
      (qParsed.map (fun p => p.header.dcid))
  , checkEq "queued/step2-short-pn" (some 0)
      (qParsed.map (fun p => p.fullPn))
  , checkEq "queued/step2-short-frames" true
      (match qParsed with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 appChunk]
       | none => false)
  , checkEq "queued/step2-action1-length" (some 1200)
      (qD1?.map (fun bs => bs.length))
  , checkEq "queued/step2-action1-header" (some (LongHeaderType.initial, 1))
      (qP1.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "queued/step2-action1-dcid" (some serverScid)
      (qP1.map (fun p => p.header.dcid))
  , checkEq "queued/step2-action1-scid" (some clientScid)
      (qP1.map (fun p => p.header.scid))
  , checkEq "queued/step2-action1-frames" true
      (match qSt2?, qP1 with
       | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
       | _, _ => false)
  , checkEq "queued/step2-action1-valid" true qStep2AckOk
  , checkEq "queued/step2-initial-next-pn" (some 2)
      (fieldOfState? qSt2? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "queued/step2-application-recovery-sent" (some true) qAppSentOk
  , checkEq "queued/step2-initial-recovery-sent" (some true) qInitialRecoverySentOk
  , checkEq "queued/step2-app-offset" (some appChunk.length)
      (fieldOfState? qSt2? (fun st => st.applicationSpace.cryptoSendOffset))
  , checkEq "queued/step2-app-next-pn" (some 1)
      (fieldOfState? qSt2? (fun st => st.applicationSpace.nextPacketNumber))
  ]

/-! ## Group 3: handshake-close-codes -/

private def handshakeCloseCodeCases : List CheckCase :=
  let malformedCause :=
    match decodeTransportParameters [0x00] with
    | .error e => e
    | .ok _ => CodecError.truncated
  let malformedCode := closeErrorCode (.malformedTransportParameters malformedCause)
  let clientTpEnc? := tpEncoded? validClientTp
  let acceptRes? := serverCompleteRun? serverConfig clientTpEnc? (some h3)
  let acceptSt? := acceptRes?.bind resultState?
  let acceptEstablished? :=
    acceptSt?.map (fun st =>
      st.status == .established && st.closeInfo.isNone
        && st.handshakeComplete && st.handshakeConfirmed
        && st.peerTransportParameters == some validClientTp
        && st.selectedAlpn == some h3)
  let acceptA? := datagramAt? (acceptRes?.bind resultActions?) 0
  let acceptParsed := parseLongFrom? (initialKeys? .server) 0 acceptA?
  let acceptAckOk :=
    singleAckOk acceptRes? (initialKeys? .server) false .initial t1 0 clientScid serverScid
  let acceptChecks :=
    [ checkEq "accept/established" (some true) acceptEstablished?
    , checkEq "accept/status" (some Status.established)
        (fieldOfResult? acceptRes? (fun st => st.status))
    , checkEq "accept/close-info-none" (some (none : Option CloseInfo))
        (fieldOfResult? acceptRes? (fun st => st.closeInfo))
    , checkEq "accept/actions-single-ack" true acceptAckOk
    , checkEq "accept/action-length" (some 1200)
        (acceptA?.map (fun bs => bs.length))
    , checkEq "accept/action-header" (some (LongHeaderType.initial, 0))
        (acceptParsed.map (fun p => (p.header.headerType, p.fullPn)))
    , checkEq "accept/action-dcid" (some clientScid)
        (acceptParsed.map (fun p => p.header.dcid))
    , checkEq "accept/action-scid" (some serverScid)
        (acceptParsed.map (fun p => p.header.scid))
    , checkEq "accept/action-frames" true
        (match acceptSt?, acceptParsed with
         | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
         | _, _ => false)
    , checkEq "accept/initial-next-pn" (some 1)
        (fieldOfState? acceptSt? (fun st => st.initialSpace.nextPacketNumber))
    , checkEq "accept/bytes-sent" (some 1200)
        (fieldOfState? acceptSt? (fun st => st.bytesSent))
    , checkEq "accept/recovery-sent-ack-only"
        (some [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }])
        (fieldOfState? acceptSt? (fun st => st.initialSpace.recovery.sent))
    , checkEq "accept/bytes-in-flight" (some (1200, 1200))
        (fieldOfState? acceptSt? (fun st =>
          (st.initialSpace.recovery.congestion.bytesInFlight,
            RecoveryState.sentBytes st.initialSpace.recovery.sent)))
    , checkEq "accept/sent-frames-empty" (some ([] : List SentPacketFrames))
        (fieldOfState? acceptSt? (fun st => st.initialSpace.sentFrames))
    ]
  let forbiddenTp : TransportParameters :=
    { validClientTp with maxUdpPayloadSize := some (v 1000 (by decide)) }
  let forbiddenLimitTp : TransportParameters :=
    { validClientTp with activeConnectionIdLimit := some (v 1 (by decide)) }
  let transportParameterCode : Nat := 0x08
  let refusalCases :=
    closedChecks "alert" (serverFeedErrorRun? serverConfig (.alert 0x28))
        (closeErrorCode (.handshake (.alert 0x28)))
      ++ [ checkEq "alert/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "malformed-tp"
        (serverCompleteRun? serverConfig (some [0x00]) (some h3))
        malformedCode
      ++ [ checkEq "malformed-tp/mapped-code" 0x08 malformedCode
         , checkEq "malformed-tp/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "missing-tp"
        (serverCompleteRun? serverConfig none (some h3))
        (closeErrorCode .missingTransportParametersExtension)
      ++ [ checkEq "missing-tp/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "alpn"
        (serverCompleteRun? serverConfig clientTpEnc? none)
        (closeErrorCode .alpnNotNegotiated)
      ++ [ checkEq "alpn/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "early-output"
        (serverEventsRun? serverConfig [HandshakeEvent.output .early [0x01]])
        (closeErrorCode .cryptoInZeroRtt)
      ++ [ checkEq "early-output/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "disallowed-suite"
        (serverEventsRun? serverConfig
          [secretEvent .handshake .client .aes256GcmSha384 hsSecretClient])
        (closeErrorCode .cipherSuiteNotAllowed)
      ++ [ checkEq "disallowed-suite/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "tp-forbidden-max-udp"
        (serverCompleteRun? serverConfig (tpEncoded? forbiddenTp) (some h3))
        transportParameterCode
      ++ [ checkEq "tp-forbidden-max-udp/paired-accept" (some true) acceptEstablished? ]
      ++ closedChecks "tp-forbidden-active-limit"
        (serverCompleteRun? serverConfig (tpEncoded? forbiddenLimitTp) (some h3))
        transportParameterCode
      ++ [ checkEq "tp-forbidden-active-limit/paired-accept" (some true) acceptEstablished? ]
  let failAbortRes? := serverFeedErrorAbortRun? serverConfig (.alert 0x28) .keyUpdate
  let failAbortSt? := failAbortRes?.bind resultState?
  let successAbortRes? := serverFeedErrorRun? serverConfig (.alert 0x28)
  let failAbortCases :=
    [ checkEq "alert-fail-abort/ok" (some true) (failAbortRes?.map okFlag)
    , checkEq "alert-fail-abort/status" (some Status.closed)
        (fieldOfState? failAbortSt? (fun st => st.status))
    , checkEq "alert-fail-abort/close-info"
        (some (some (transportClose (closeErrorCode (.handshake (.alert 0x28))))))
        (fieldOfState? failAbortSt? (fun st => st.closeInfo))
    , checkEq "alert-fail-abort/close-code" (some (some (closeErrorCode (.handshake (.alert 0x28)))))
        (fieldOfState? failAbortSt? (fun st => st.closeInfo.map (fun c => c.errorCode)))
    , checkEq "alert-fail-abort/source" (some (some CloseSource.transportError))
        (fieldOfState? failAbortSt? (fun st => st.closeInfo.map (fun c => c.source)))
    , checkEq "alert-fail-abort/handshake-complete" (some false)
        (fieldOfState? failAbortSt? (fun st => st.handshakeComplete))
    , checkEq "alert-fail-abort/actions-empty" (some (.ok ([] : List Action)))
        (actionsResultOf? failAbortRes?)
    , checkEq "alert-fail-abort/session-cleared" (some true)
        (failAbortSt?.map (fun st => st.session.isNone))
    , checkEq "alert-fail-abort/paired-session-aborted" (some true)
        (fieldOfResult? successAbortRes?
          (fun st => st.session.map (fun s => s.aborted) == some true))
    , checkEq "alert-fail-abort/paired-session-present" (some true)
        (fieldOfResult? successAbortRes? (fun st => st.session.isSome))
    ]
  acceptChecks ++ refusalCases ++ failAbortCases

/-! ## Group 4: connection-id-events -/

private def connectionIdEventCases : List CheckCase :=
  let localScript : FakeScript := { startReply := .ok [] }
  let idsCfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 4 (by decide)) } }
  let idsSt0? := createState? idsCfg localScript
  let expectedIssue? :=
    idsSt0?.bind (fun st =>
      match ConnectionIds.issue st.localConnectionIds [0x09, 0x0a] (some token16) with
      | .ok (_, ids) => some ids
      | .error _ => none)
  let issueRes? :=
    idsSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t1 st
        (.issueConnectionId [0x09, 0x0a] (some token16)))
  let issueSt1? := issueRes?.bind resultState?
  let expectedRetire? :=
    idsSt0?.bind (fun st =>
      match ConnectionIds.retire st.localConnectionIds 0 with
      | .ok ids => some ids
      | .error _ => none)
  let retireRes? :=
    idsSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t1 st
        (.retireConnectionId 0))
  let retireSt1? := retireRes?.bind resultState?
  let retireSecond? :=
    retireSt1?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t2 st
        (.retireConnectionId 0))
  let limitCfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 2 (by decide)) } }
  let limitSt0? := createState? limitCfg localScript
  let limitFirst? :=
    limitSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t1 st
        (.issueConnectionId [0x0b] none))
  let limitSt1? := limitFirst?.bind resultState?
  let limitSecond? :=
    limitSt1?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t2 st
        (.issueConnectionId [0x0c] none))
  let firstIssue? :=
    idsSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t1 st
        (.issueConnectionId [0x0b] none))
  let firstIssueSt? := firstIssue?.bind resultState?
  let dupCidAfterFirst? :=
    firstIssueSt?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) t2 st
        (.issueConnectionId [0x0b] none))
  let duplicateTokenSecond? :=
    idsSt0?.bind (fun st0 =>
      match resultState? (step testPrimitives (scriptedHandshake localScript) t1 st0
          (.issueConnectionId [0x0b, 0x0c] (some token16))) with
      | some st1 =>
          some (step testPrimitives (scriptedHandshake localScript) t2 st1
            (.issueConnectionId [0x0d, 0x0e] (some token16)))
      | none => none)
  let issueIdStep? (st? : Option (State FakeSession)) (now : Time) (cid : Bytes) :
      Option (Except ConnectionError (State FakeSession × List Action)) :=
    st?.map (fun st =>
      step testPrimitives (scriptedHandshake localScript) now st
        (.issueConnectionId cid none))
  let local4Cfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { initialSourceConnectionId := some serverScid
            activeConnectionIdLimit := some (v 4 (by decide)) } }
  let local5Cfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { initialSourceConnectionId := some serverScid
            activeConnectionIdLimit := some (v 5 (by decide)) } }
  let local2Cfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { initialSourceConnectionId := some serverScid
            activeConnectionIdLimit := some (v 2 (by decide)) } }
  let local4St0? := createState? local4Cfg localScript
  let local5St0? := createState? local5Cfg localScript
  let local2St0? := createState? local2Cfg localScript
  let peerTp5 : TransportParameters :=
    { validClientTp with activeConnectionIdLimit := some (v 5 (by decide)) }
  let peerTp2 : TransportParameters :=
    { validClientTp with activeConnectionIdLimit := some (v 2 (by decide)) }
  let peer5Limit? := peerTp5.activeConnectionIdLimit.map (fun value => value.value)
  let peer2Limit? := peerTp2.activeConnectionIdLimit.map (fun value => value.value)
  let completeLocal2Peer5? := serverCompleteRun? local2Cfg (tpEncoded? peerTp5) (some h3)
  let completeLocal2Peer5St? := completeLocal2Peer5?.bind resultState?
  let completeLocal5Peer2? := serverCompleteRun? local5Cfg (tpEncoded? peerTp2) (some h3)
  let completeLocal5Peer2St? := completeLocal5Peer2?.bind resultState?
  let completeLocal5Absent? := serverCompleteRun? local5Cfg (tpEncoded? validClientTp) (some h3)
  let completeLocal5AbsentSt? := completeLocal5Absent?.bind resultState?
  let absentPeerIssue1? := issueIdStep? completeLocal5AbsentSt? t1 [0x0b]
  let absentPeerSt1? := absentPeerIssue1?.bind resultState?
  let absentPeerIssue2? := issueIdStep? absentPeerSt1? t2 [0x0c]
  let preLocal2First? := issueIdStep? local2St0? t1 [0x0b]
  let preLocal2St1? := preLocal2First?.bind resultState?
  let preLocal2Second? := issueIdStep? preLocal2St1? t2 [0x0c]
  let preLocal5First? := issueIdStep? local5St0? t1 [0x0b]
  let preLocal5St1? := preLocal5First?.bind resultState?
  let preLocal5Second? := issueIdStep? preLocal5St1? t2 [0x0c]
  let peer5Issue1? := issueIdStep? completeLocal2Peer5St? t1 [0x0b]
  let peer5St1? := peer5Issue1?.bind resultState?
  let peer5Issue2? := issueIdStep? peer5St1? t1 [0x0c]
  let peer5St2? := peer5Issue2?.bind resultState?
  let peer5Issue3? := issueIdStep? peer5St2? t1 [0x0d]
  let peer5St3? := peer5Issue3?.bind resultState?
  let peer5Issue4? := issueIdStep? peer5St3? t1 [0x0e]
  let peer5St4? := peer5Issue4?.bind resultState?
  let peer5Issue5? := issueIdStep? peer5St4? t2 [0x0f]
  let peer2Issue1? := issueIdStep? completeLocal5Peer2St? t1 [0x0b]
  let peer2St1? := peer2Issue1?.bind resultState?
  let peer2Issue2? := issueIdStep? peer2St1? t2 [0x0c]
  let peer2Retire? := peer2St1?.map (fun st =>
    step testPrimitives (scriptedHandshake localScript) t1 st (.retireConnectionId 0))
  let peer2RetireSt? := peer2Retire?.bind resultState?
  let peer2AfterRetireIssue? := issueIdStep? peer2RetireSt? t2 [0x0c]
  let peer2AfterRetireIssueSt? := peer2AfterRetireIssue?.bind resultState?
  let expectedPeer2AfterRetire? := peer2RetireSt?.bind (fun st =>
    match ConnectionIds.issue st.localConnectionIds [0x0c] none with
    | .ok (_, ids) => some ids
    | .error _ => none)
  let peerScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .application .server .aes128GcmSha256 appSecretServer] :
          Except HandshakeError (List HandshakeEvent)) }
  let peerSt0? := createState? clientConfig peerScript
  let peerRaw (pn : Nat) (frames : List Frame) : Option Bytes :=
    rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid pn frames
  let peerStep? (st? : Option (State FakeSession)) (pn : Nat) (frames : List Frame) :
      Option (Except ConnectionError (State FakeSession × List Action)) :=
    match st?, peerRaw pn frames with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake peerScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let entry0A : ConnectionIdEntry :=
    { sequence := 0, connectionId := cidA, statelessResetToken := some tokenA,
      status := .active }
  let entry1B : ConnectionIdEntry :=
    { sequence := 1, connectionId := cidB, statelessResetToken := some tokenB,
      status := .active }
  let frameSeq0A := Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidA tokenA
  let frameSeq1B := Frame.newConnectionId (v 1 (by decide)) (v 0 (by decide)) cidB tokenB
  let seq0Res? := peerStep? peerSt0? 0 [frameSeq0A]
  let seq0St? := seq0Res?.bind resultState?
  let seq1Res? := peerStep? seq0St? 1 [frameSeq1B]
  let seq1St? := seq1Res?.bind resultState?
  let seq2Res? :=
    peerStep? seq1St? 2
      [Frame.newConnectionId (v 2 (by decide)) (v 2 (by decide)) cidC tokenC]
  let seq2St? := seq2Res?.bind resultState?
  let dupExactRes? := peerStep? seq1St? 2 [frameSeq1B]
  let dupSeqCid? := peerStep? seq0St? 1
    [Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidB tokenB]
  let dupSeqToken? := peerStep? seq0St? 1
    [Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidA tokenB]
  let dupCid? := peerStep? seq0St? 1
    [Frame.newConnectionId (v 1 (by decide)) (v 0 (by decide)) cidA tokenB]
  let dupToken? := peerStep? seq0St? 1
    [Frame.newConnectionId (v 1 (by decide)) (v 0 (by decide)) cidB tokenA]
  let peerLimitCfg : Config :=
    { clientConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 2 (by decide)) } }
  let peerLimitSt0? := createState? peerLimitCfg peerScript
  let peerLimitSeq0? := peerStep? peerLimitSt0? 0 [frameSeq0A]
  let peerLimitSt1? := peerLimitSeq0?.bind resultState?
  let peerLimitSeq1? := peerStep? peerLimitSt1? 1 [frameSeq1B]
  let peerLimitSt2? := peerLimitSeq1?.bind resultState?
  let peerLimitRefuse? := peerStep? peerLimitSt2? 2
    [Frame.newConnectionId (v 2 (by decide)) (v 0 (by decide)) cidC tokenC]
  let peerLimitAccept? := peerStep? peerLimitSt2? 2
    [Frame.newConnectionId (v 2 (by decide)) (v 1 (by decide)) cidC tokenC]
  let peerLimitSt3? := peerLimitAccept?.bind resultState?
  let peerLimitLowest? :=
    fieldOfState? peerLimitSt3? (fun st =>
      (st.peerConnectionIds.filter (fun e => e.status == .active)).head?.map
        (fun e => e.connectionId))
  let peerHighCfg : Config :=
    { clientConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 4 (by decide)) } }
  let peerHighSt0? := createState? peerHighCfg peerScript
  let cidD : Bytes := [0x2d, 0x2e]
  let tokenD : Bytes := List.replicate 16 (0x44 : UInt8)
  let cidE : Bytes := [0x2f, 0x30]
  let tokenE : Bytes := List.replicate 16 (0x55 : UInt8)
  let peerHigh0? := peerStep? peerHighSt0? 0 [frameSeq0A]
  let peerHighSt1? := peerHigh0?.bind resultState?
  let peerHigh1? := peerStep? peerHighSt1? 1 [frameSeq1B]
  let peerHighSt2? := peerHigh1?.bind resultState?
  let peerHigh2? := peerStep? peerHighSt2? 2
    [Frame.newConnectionId (v 2 (by decide)) (v 0 (by decide)) cidC tokenC]
  let peerHighSt3? := peerHigh2?.bind resultState?
  let frameSeq3D :=
    Frame.newConnectionId (v 3 (by decide)) (v 0 (by decide)) cidD tokenD
  let peerHigh3? := peerStep? peerHighSt3? 3 [frameSeq3D]
  let peerHighSt4? := peerHigh3?.bind resultState?
  let frameSeq4E :=
    Frame.newConnectionId (v 4 (by decide)) (v 0 (by decide)) cidE tokenE
  let peerHigh4? := peerStep? peerHighSt4? 4 [frameSeq4E]
  let serverRetireScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .application .client .aes128GcmSha256 appSecretClient] :
          Except HandshakeError (List HandshakeEvent)) }
  let serverRetireSt0? := createState? serverConfig serverRetireScript
  let expectedServerRetire? :=
    serverRetireSt0?.bind (fun st =>
      match ConnectionIds.retire st.localConnectionIds 0 with
      | .ok ids => some ids
      | .error _ => none)
  let serverRetireRaw? := rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
    [Frame.retireConnectionId (v 0 (by decide))]
  let serverRetireRes? :=
    match serverRetireSt0?, serverRetireRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake serverRetireScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let serverRetireSt1? := serverRetireRes?.bind resultState?
  let serverRetireExtraSt0? :=
    serverRetireSt0?.bind (fun st =>
      match ConnectionIds.issue st.localConnectionIds [0x0b, 0x0c] none with
      | .ok (_, ids) => some { st with localConnectionIds := ids }
      | .error _ => none)
  let serverRetireExtraSt1? :=
    match serverRetireExtraSt0? with
    | some st =>
        match rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
            [Frame.retireConnectionId (v 0 (by decide))] with
        | some bs =>
            resultState? (step testPrimitives (scriptedHandshake serverRetireScript) t1 st
              (.receiveDatagram bs))
        | none => none
    | none => none
  let serverRetireSecond? :=
    match serverRetireExtraSt1? with
    | some st =>
        match rawShort (derivedKeys .aes128Gcm appSecretClient) [0x0b, 0x0c] 1
            [Frame.retireConnectionId (v 0 (by decide))] with
        | some bs =>
            some (step testPrimitives (scriptedHandshake serverRetireScript) t2 st
              (.receiveDatagram bs))
        | none => none
    | none => none
  let serverRetireUnknown? :=
    match serverRetireSt0? with
    | some st =>
        match rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
            [Frame.retireConnectionId (v 99 (by decide))] with
        | some bs =>
            some (step testPrimitives (scriptedHandshake serverRetireScript) t1 st
              (.receiveDatagram bs))
        | none => none
    | none => none
  [ checkEq "local/issue-ok" (some true) (issueRes?.map okFlag)
  , checkEq "local/issue-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? issueRes?)
  , checkEq "local/issue-manager" expectedIssue?
      (fieldOfState? issueSt1? (fun st => st.localConnectionIds))
  , checkEq "local/issue-next-sequence" (some 2)
      (fieldOfState? issueSt1? (fun st => ConnectionIds.nextSequence st.localConnectionIds))
  , checkEq "local/issue-active-entry"
      (some (some { sequence := 1, connectionId := [0x09, 0x0a],
                    statelessResetToken := some token16, status := .active }))
      (fieldOfState? issueSt1? (fun st =>
        (ConnectionIds.activeEntries st.localConnectionIds).find?
          (fun e => e.sequence == 1)))
  , checkEq "local/issue-seq0-retained"
      (idsSt0?.map (fun st => st.localConnectionIds.entries.filter
        (fun e => e.sequence == 0)))
      (issueSt1?.map (fun st => st.localConnectionIds.entries.filter
        (fun e => e.sequence == 0)))
  , checkEq "local/refuse/duplicate-cid"
      (some (.connectionId .duplicateConnectionId))
      (idsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localScript) t1 st
          (.issueConnectionId serverScid none))))
  , checkEq "local/refuse/cid-21"
      (some (.connectionId .invalidCidLength))
      (idsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localScript) t1 st
          (.issueConnectionId cid21 none))))
  , checkEq "local/refuse/token-15"
      (some (.connectionId .invalidTokenLength))
      (idsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localScript) t1 st
          (.issueConnectionId [0x0b] (some token15)))))
  , checkEq "local/refuse/duplicate-token"
      (some (.connectionId .duplicateStatelessResetToken))
      (duplicateTokenSecond?.bind errorOfResult)
  , checkEq "local/refuse/active-limit"
      (some (.connectionId .activeLimitExceeded))
      (limitSecond?.bind errorOfResult)
  , checkEq "local/issue-control-accepted" (some true) (limitFirst?.map okFlag)
  , checkEq "local/retire-ok" (some true) (retireRes?.map okFlag)
  , checkEq "local/retire-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? retireRes?)
  , checkEq "local/retire-manager" expectedRetire?
      (fieldOfState? retireSt1? (fun st => st.localConnectionIds))
  , checkEq "local/retire-is-retired" (some true)
      (fieldOfState? retireSt1? (fun st => ConnectionIds.isRetired st.localConnectionIds 0))
  , checkEq "local/retire-active-empty" (some ([] : List ConnectionIdEntry))
      (fieldOfState? retireSt1? (fun st => ConnectionIds.activeEntries st.localConnectionIds))
  , checkEq "local/retire-next-sequence-unchanged" true
      (match idsSt0?, retireSt1? with
       | some before, some after =>
           ConnectionIds.nextSequence before.localConnectionIds
             == ConnectionIds.nextSequence after.localConnectionIds
       | _, _ => false)
  , checkEq "local/refuse/retire-unknown"
      (some (.connectionId .unknownSequence))
      (idsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localScript) t1 st
          (.retireConnectionId 99))))
  , checkEq "local/refuse/retire-already"
      (some (.connectionId .alreadyRetired))
      (retireSecond?.bind errorOfResult)
  , checkEq "peer/accept-seq0" (some true) (seq0Res?.map okFlag)
  , checkEq "peer/accept-seq0-table" (some [entry0A])
      (fieldOfState? seq0St? (fun st => st.peerConnectionIds))
  , checkEq "peer/accept-seq0-active-dcid" (some cidA)
      (fieldOfState? seq0St? (fun st => st.activeDcid))
  , checkEq "peer/accept-seq1" (some true) (seq1Res?.map okFlag)
  , checkEq "peer/accept-seq1-table" (some [entry0A, entry1B])
      (fieldOfState? seq1St? (fun st => st.peerConnectionIds))
  , checkEq "peer/accept-seq1-active-dcid" (some cidA)
      (fieldOfState? seq1St? (fun st => st.activeDcid))
  , checkEq "peer/accept-seq2" (some true) (seq2Res?.map okFlag)
  , checkEq "peer/accept-seq2-table"
      (some [ { entry0A with status := .retired }
            , { entry1B with status := .retired }
            , { sequence := 2, connectionId := cidC, statelessResetToken := some tokenC,
                status := .active } ])
      (fieldOfState? seq2St? (fun st => st.peerConnectionIds))
  , checkEq "peer/accept-seq2-active-dcid" (some cidC)
      (fieldOfState? seq2St? (fun st => st.activeDcid))
  , checkEq "peer/idempotent-ok" (some true) (dupExactRes?.map okFlag)
  , checkEq "peer/idempotent-table-unchanged"
      (fieldOfState? seq1St? (fun st => st.peerConnectionIds))
      (fieldOfResult? dupExactRes? (fun st => st.peerConnectionIds))
  , checkEq "peer/idempotent-active-dcid-unchanged"
      (fieldOfState? seq1St? (fun st => st.activeDcid))
      (fieldOfResult? dupExactRes? (fun st => st.activeDcid))
  , checkEq "peer/refuse/retire-prior-gt-seq" (some .invalidState)
      (peerStep? peerSt0? 0
        [Frame.newConnectionId (v 0 (by decide)) (v 1 (by decide)) cidA tokenA]
        |>.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-sequence-cid"
      (some (.connectionId .duplicateConnectionId))
      (dupSeqCid?.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-sequence-token"
      (some (.connectionId .duplicateStatelessResetToken))
      (dupSeqToken?.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-cid"
      (some (.connectionId .duplicateConnectionId))
      (dupCid?.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-token"
      (some (.connectionId .duplicateStatelessResetToken))
      (dupToken?.bind errorOfResult)
  , checkEq "peer/limit/refused" (some (.connectionId .activeLimitExceeded))
      (peerLimitRefuse?.bind errorOfResult)
  , checkEq "peer/limit/paired-accepted" (some true) (peerLimitAccept?.map okFlag)
  , checkEq "peer/limit/paired-seq0-retired"
      (some true)
      (fieldOfState? peerLimitSt3? (fun st =>
        st.peerConnectionIds.any (fun e => e.sequence == 0 && e.status == .retired)))
  , checkEq "peer/limit/paired-seq2-active"
      (some true)
      (fieldOfState? peerLimitSt3? (fun st =>
        st.peerConnectionIds.any (fun e => e.sequence == 2 && e.status == .active)))
  , checkEq "peer/limit/paired-active-dcid-lowest"
      peerLimitLowest?
      (fieldOfState? peerLimitSt3? (fun st => some st.activeDcid))
  , checkEq "peer/retire-ok" (some true) (serverRetireRes?.map okFlag)
  , checkEq "peer/retire-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? serverRetireRes?)
  , checkEq "peer/retire-manager" expectedServerRetire?
      (fieldOfState? serverRetireSt1? (fun st => st.localConnectionIds))
  , checkEq "peer/retire-is-retired" (some true)
      (fieldOfState? serverRetireSt1? (fun st =>
        ConnectionIds.isRetired st.localConnectionIds 0))
  , checkEq "peer/retire-active-empty" (some ([] : List ConnectionIdEntry))
      (fieldOfState? serverRetireSt1? (fun st =>
        ConnectionIds.activeEntries st.localConnectionIds))
  , checkEq "peer/refuse/retire-unknown"
      (some (.connectionId .unknownSequence))
      (serverRetireUnknown?.bind errorOfResult)
  , checkEq "peer/refuse/retire-already"
      (some (.connectionId .alreadyRetired))
      (serverRetireSecond?.bind errorOfResult)
  , checkEq "create-default/local-limit-4-active-limit" (some 2)
      (local4St0?.map (fun st => st.localConnectionIds.activeLimit))
  , checkEq "create-default/local-limit-5-active-limit" (some 2)
      (local5St0?.map (fun st => st.localConnectionIds.activeLimit))
  , checkEq "create-default/local-limit-2-active-limit" (some 2)
      (local2St0?.map (fun st => st.localConnectionIds.activeLimit))
  , checkEq "create-default/initial-active-count" (some 1)
      (local4St0?.map (fun st => ConnectionIds.activeCount st.localConnectionIds))
  , checkEq "pre-peer/local2-first-ok" (some true) (preLocal2First?.map okFlag)
  , checkEq "pre-peer/local2-second-refused" (some (.connectionId .activeLimitExceeded))
      (preLocal2Second?.bind errorOfResult)
  , checkEq "pre-peer/local5-first-ok" (some true) (preLocal5First?.map okFlag)
  , checkEq "pre-peer/local5-second-refused" (some (.connectionId .activeLimitExceeded))
      (preLocal5Second?.bind errorOfResult)
  , checkEq "post-peer/local2-peer5-ok" (some true) (completeLocal2Peer5?.map okFlag)
  , checkEq "post-peer/local2-peer5-active-limit-peer-value" peer5Limit?
      (completeLocal2Peer5St?.map (fun st => st.localConnectionIds.activeLimit))
  , checkEq "post-peer/local2-peer5-active-count" (some 1)
      (completeLocal2Peer5St?.map (fun st =>
        ConnectionIds.activeCount st.localConnectionIds))
  , checkEq "post-peer/local5-peer2-ok" (some true) (completeLocal5Peer2?.map okFlag)
  , checkEq "post-peer/local5-peer2-active-limit-peer-value" peer2Limit?
      (completeLocal5Peer2St?.map (fun st => st.localConnectionIds.activeLimit))
  , checkEq "post-peer/local2-peer5-issue1-ok" (some true) (peer5Issue1?.map okFlag)
  , checkEq "post-peer/local2-peer5-issue4-ok" (some true) (peer5Issue4?.map okFlag)
  , checkEq "post-peer/local2-peer5-active-count-5" (some 5)
      (peer5St4?.map (fun st => ConnectionIds.activeCount st.localConnectionIds))
  , checkEq "post-peer/local2-peer5-next-sequence" (some 5)
      (peer5St4?.map (fun st => ConnectionIds.nextSequence st.localConnectionIds))
  , checkEq "post-peer/local2-peer5-issue5-refused"
      (some (.connectionId .activeLimitExceeded))
      (peer5Issue5?.bind errorOfResult)
  , checkEq "post-peer/local5-peer2-issue1-ok" (some true) (peer2Issue1?.map okFlag)
  , checkEq "post-peer/local5-peer2-issue2-refused"
      (some (.connectionId .activeLimitExceeded))
      (peer2Issue2?.bind errorOfResult)
  , checkEq "post-peer/local5-absent-peer-tp-ok" (some true)
      (completeLocal5Absent?.map okFlag)
  , checkEq "post-peer/local5-absent-peer-active-limit-fallback" (some 2)
      (completeLocal5AbsentSt?.map (fun st => st.localConnectionIds.activeLimit))
  , checkEq "post-peer/local5-absent-peer-issue1-ok" (some true)
      (absentPeerIssue1?.map okFlag)
  , checkEq "post-peer/local5-absent-peer-issue2-refused"
      (some (.connectionId .activeLimitExceeded))
      (absentPeerIssue2?.bind errorOfResult)
  , checkEq "post-peer/retire-ok" (some true) (peer2Retire?.map okFlag)
  , checkEq "post-peer/retire-is-retired" (some true)
      (peer2RetireSt?.map (fun st => ConnectionIds.isRetired st.localConnectionIds 0))
  , checkEq "post-peer/post-retire-issue-ok" (some true)
      (peer2AfterRetireIssue?.map okFlag)
  , checkEq "post-peer/post-retire-manager" expectedPeer2AfterRetire?
      (peer2AfterRetireIssueSt?.map (fun st => st.localConnectionIds))
  , checkEq "peer-local-tp/accept-seq0-3-ok" (some true) (peerHigh3?.map okFlag)
  , checkEq "peer-local-tp/active-count-4" (some 4)
      (peerHighSt4?.map (fun st =>
        (st.peerConnectionIds.filter (fun e => e.status == .active)).length))
  , checkEq "peer-local-tp/limit-exceeded-refused"
      (some (.connectionId .activeLimitExceeded))
      (peerHigh4?.bind errorOfResult)
  ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/handshake-key-install",
      cases := handshakeKeyInstallCases }
  , { name := "vector/connection-engine/handshake-crypto-offsets",
      cases := handshakeCryptoOffsetCases }
  , { name := "vector/connection-engine/handshake-close-codes",
      cases := handshakeCloseCodeCases }
  , { name := "vector/connection-engine/connection-id-events",
      cases := connectionIdEventCases }
  ]

end Handshake
end ConnectionEngine
end Vectors
end QuicCheck
