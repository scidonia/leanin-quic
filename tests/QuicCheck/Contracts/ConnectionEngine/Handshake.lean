import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for connection-engine handshake exchange

Public-API checks through `Quic.Connection.Engine` for CRYPTO handshake construction and
stepping: handshake-session configuration and CRYPTO output flushing, per-space offsets and
datagram assembly, receiving raw peer Initial, Handshake, and 1-RTT packets, cross-level
coalesced decryption, contiguous CRYPTO reassembly feeding, transport-parameter and ALPN
validation for both roles, HANDSHAKE_DONE confirmation, local and peer connection-ID
handling, and TLS failure close codes. Deterministic cryptographic primitives and a pure
scripted fake handshake session keep every check independent of clocks, sockets, and native
code.
-/

namespace QuicCheck
namespace Contracts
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
private def off3 : Varint := v 3 (by decide)
private def off5 : Varint := v 5 (by decide)

private def dcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
private def clientScid : Bytes := [0x01, 0x02, 0x03, 0x04]
private def serverScid : Bytes := [0x05, 0x06, 0x07, 0x08]
private def otherScid : Bytes := [0x11, 0x12, 0x13, 0x14]
private def retryCid : Bytes := [0x15, 0x16, 0x17, 0x18]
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
private def serverHello : Bytes := [0x73, 0x68, 0x2d, 0x31]
private def clientHelloM : Bytes := [0x63, 0x6d, 0x31, 0x6d, 0x32]
private def serverHelloM : Bytes := [0x73, 0x6d, 0x31, 0x6d, 0x32]
private def c1 : Bytes := [0x63, 0x31, 0x01]
private def c2 : Bytes := [0x63, 0x32, 0x02]
private def h1 : Bytes := [0x68, 0x31, 0x03]
private def sInit : Bytes := [0x73, 0x69, 0x01]
private def sHs : Bytes := [0x73, 0x68, 0x02]
private def sApp : Bytes := [0x73, 0x61, 0x03]
private def cInit : Bytes := [0x63, 0x69, 0x04]
private def cHs : Bytes := [0x63, 0x68, 0x05]
private def initData : Bytes := [0x69, 0x6e, 0x01]
private def hsData : Bytes := [0x68, 0x73, 0x02]
private def appData : Bytes := [0x61, 0x70, 0x03]
private def msg1 : Bytes := [0x6d, 0x31, 0x01]
private def msg2 : Bytes := [0x6d, 0x32, 0x02]
private def abc : Bytes := [0x61, 0x62, 0x63]
private def de : Bytes := [0x64, 0x65]
private def fg : Bytes := [0x66, 0x67]
private def appChunk : Bytes := [0x61, 0x70, 0x09]
private def h2 : Bytes := [0x68, 0x32, 0x06]
private def serverHelloRaw : Bytes := [0x73, 0x72, 0x07]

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

private def preferredAddress : PreferredAddress :=
  { ipv4 := [0x7f, 0x00, 0x00, 0x01]
    ipv4Port := 443
    ipv6 := List.replicate 16 (0 : UInt8)
    ipv6Port := 443
    connectionId := [0x0a, 0x0b, 0x0c, 0x0d]
    statelessResetToken := tokenA }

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

private def runStep (st? : Option (State FakeSession)) (script : FakeScript) (now : Time)
    (event : Event) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  st?.map (fun st => step testPrimitives (scriptedHandshake script) now st event)

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def fieldOfResult? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (f : State FakeSession → α) : Option α :=
  (res?.bind resultState?).map f

private def sessionOfState? (st? : Option (State FakeSession)) : Option FakeSession :=
  st?.bind (fun st => st.session)

private def fedOfState? (st? : Option (State FakeSession)) : Option (List (TlsPhase × Bytes)) :=
  (sessionOfState? st?).map (fun s => s.fed)

private def abortedOfState? (st? : Option (State FakeSession)) : Option Bool :=
  (sessionOfState? st?).map (fun s => s.aborted)

private def sessionConfigOfState? (st? : Option (State FakeSession)) :
    Option HandshakeConfig :=
  (sessionOfState? st?).bind (fun s => s.config)

private def expectedHandshakeConfig? (cfg : Config) : Option HandshakeConfig :=
  match encodeTransportParameters cfg.localTransportParameters with
  | .error _ => none
  | .ok payload =>
      some
        { role :=
            match cfg.role with
            | .client => (HandshakeRole.client : HandshakeRole)
            | .server => (HandshakeRole.server : HandshakeRole)
          offeredCipherSuites := cfg.offeredCipherSuites
          localTransportParameters := some payload
          alpnProtocols := cfg.alpnProtocols }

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

private def contiguousData (sp : PacketSpace) : Bytes :=
  StreamTable.contiguousBytes sp.cryptoRecv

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
    (data plaintextTail : Bytes) (extra : Nat) : Option Bytes :=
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
  let _ := plaintextTail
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
      match rawLongOnce? prim keys headerType dcid scid fullPn data [] extra with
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

private def expectedAckDelayExponent (tp : TransportParameters) : Nat :=
  match tp.ackDelayExponent with
  | some value => value.value
  | none => 3

private def expectedMaxAckDelay (tp : TransportParameters) : Time :=
  match tp.maxAckDelay with
  | some value => value.value * 1_000_000
  | none => 25_000_000

private def recoveryParamsMatch (st : State FakeSession) (tp : TransportParameters) : Bool :=
  let exp := expectedAckDelayExponent tp
  let maxAck := expectedMaxAckDelay tp
  let ok (sp : PacketSpace) : Bool :=
    sp.recovery.ackDelayExponent == exp && sp.recovery.maxAckDelay == maxAck
  ok st.initialSpace && ok st.handshakeSpace && ok st.applicationSpace

private def plaintextPaddedOk (plaintext : Bytes) (expectedFrames : List Frame) : Bool :=
  match encodeFrameList expectedFrames with
  | none => false
  | some encoded =>
      plaintext == encoded ++
        List.replicate (plaintext.length - encoded.length) (0 : UInt8)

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
  , checkEq s!"{label}/close-info" (some (some (transportClose expectedCode)))
      (fieldOfState? st? (fun st => st.closeInfo))
  , checkEq s!"{label}/source" (some (some CloseSource.transportError))
      (fieldOfState? st? (fun st => st.closeInfo.map (fun c => c.source)))
  , checkEq s!"{label}/handshake-complete" (some false)
      (fieldOfState? st? (fun st => st.handshakeComplete))
  , checkEq s!"{label}/peer-tp-none" (some (none : Option TransportParameters))
      (fieldOfState? st? (fun st => st.peerTransportParameters))
  , checkEq s!"{label}/selected-alpn-none" (some (none : Option Bytes))
      (fieldOfState? st? (fun st => st.selectedAlpn))
  , checkEq s!"{label}/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? res?)
  , checkEq s!"{label}/aborted" (some true) (abortedOfState? st?)
  ]

/-! ## Group 1: handshake-create -/

private def handshakeCreateCases : List CheckCase :=
  let cfg := clientConfig
  let script := { startReply := (.ok [HandshakeEvent.output .plaintext clientHello] :
      Except HandshakeError (List HandshakeEvent)) }
  let res := createResult cfg script
  let st? := resultState? res
  let actions? := resultActions? res
  let d? := datagramAt? actions? 0
  let parsed := parseLongFrom? (initialKeys? .client) 0 d?
  let encoded? := encodeFrameList [Frame.crypto off0 clientHello]
  let expectedConfig? := expectedHandshakeConfig? cfg
  let encodedTp? := exceptOk? (encodeTransportParameters cfg.localTransportParameters)
  let initSendKeys? := (initialKeys? .client).map (fun k => some (k, false, 1))
  let initObserved? := fieldOfState? st?
    (fun st => (st.keysAt .initial).send.map (fun s => (s.keys, s.phase, s.encrypted)))
  let fifoScript :=
    { startReply :=
        (.ok
          [ HandshakeEvent.output .plaintext c1
          , HandshakeEvent.output .plaintext c2
          , HandshakeEvent.output .handshake h1
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient ] :
          Except HandshakeError (List HandshakeEvent)) }
  let fifoRes := createResult cfg fifoScript
  let fifoSt? := resultState? fifoRes
  let fifoActions? := resultActions? fifoRes
  let fd0? := datagramAt? fifoActions? 0
  let fd1? := datagramAt? fifoActions? 1
  let fd2? := datagramAt? fifoActions? 2
  let fp0 := parseLongFrom? (initialKeys? .client) 0 fd0?
  let fp1 := parseLongFrom? (initialKeys? .client) 0 fd1?
  let fp2 := parseLongFrom? (derivedKeys? .aes128Gcm hsSecretClient) 0 fd2?
  let serverScript :=
    { startReply := (.ok [HandshakeEvent.output .plaintext serverHello] :
        Except HandshakeError (List HandshakeEvent)) }
  let serverRes := createResult serverConfig serverScript
  let serverSt? := resultState? serverRes
  let serverActions? := resultActions? serverRes
  let rawRelease? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.padding]
  let releaseRes? :=
    match serverSt?, rawRelease? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake serverScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let releaseSt? := releaseRes?.bind resultState?
  let releaseActions? := releaseRes?.bind resultActions?
  let releasedD? := datagramAt? releaseActions? 0
  let releasedParsed := parseLongFrom? (initialKeys? .server) 0 releasedD?
  let releaseSingleSendOk? :=
    releaseRes?.map (fun r =>
      match r with
      | .ok (_, [.sendDatagram _]) => true
      | _ => false)
  [ checkEq "create/client/ok" (some true) (some (okFlag res))
  , checkEq "create/client/actions-single-send"
      (some true)
      (actions?.map (fun acts => acts.length == 1 && allSendDatagrams acts))
  , checkEq "create/client/datagram-length" (some 1200) (d?.map (fun bs => bs.length))
  , checkEq "create/client/session-started" (some true)
      (st?.map (fun st => st.session.isSome))
  , checkEq "create/client/session-config" expectedConfig?
      (sessionConfigOfState? st?)
  , checkEq "create/client/session-config-role"
      (expectedConfig?.map (fun c => c.role))
      ((sessionConfigOfState? st?).map (fun c => c.role))
  , checkEq "create/client/session-config-tp"
      (some encodedTp?)
      ((sessionConfigOfState? st?).map (fun c => c.localTransportParameters))
  , checkEq "create/client/session-config-suites"
      (some cfg.offeredCipherSuites)
      ((sessionConfigOfState? st?).map (fun c => c.offeredCipherSuites))
  , checkEq "create/client/session-config-alpn"
      (some cfg.alpnProtocols)
      ((sessionConfigOfState? st?).map (fun c => c.alpnProtocols))
  , checkEq "create/client/header-type" (some .initial)
      (parsed.map (fun p => p.header.headerType))
  , checkEq "create/client/version" (some 1)
      (parsed.map (fun p => p.header.version))
  , checkEq "create/client/dcid" (some cfg.initialDcid)
      (parsed.map (fun p => p.header.dcid))
  , checkEq "create/client/scid" (some cfg.localInitialScid)
      (parsed.map (fun p => p.header.scid))
  , checkEq "create/client/token" (some ([] : Bytes))
      (parsed.map (fun p => p.header.token))
  , checkEq "create/client/full-pn" (some 0)
      (parsed.map (fun p => p.fullPn))
  , checkEq "create/client/rest-empty" (some ([] : Bytes))
      (parsed.map (fun p => p.rest))
  , checkEq "create/client/plaintext-padded" true
      (match parsed with
       | some p => plaintextPaddedOk p.plaintext [Frame.crypto off0 clientHello]
       | none => false)
  , checkEq "create/client/frames-padded" true
      (match parsed with
       | some p =>
           paddingFramesOk p.frames p.plaintext [Frame.crypto off0 clientHello]
       | none => false)
  , checkEq "create/client/next-pn" (some 1)
      (fieldOfState? st? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "create/client/initial-encrypted"
      initSendKeys?
      (initObserved?)
  , checkEq "create/client/bytes-sent" (some 1200)
      (fieldOfState? st? (fun st => st.bytesSent))
  , checkEq "create/client/status" (some Status.handshaking)
      (fieldOfState? st? (fun st => st.status))
  , checkEq "fifo/actions-three-send"
      (some true)
      (fifoActions?.map (fun acts => acts.length == 3 && allSendDatagrams acts))
  , checkEq "fifo/initial0-length" (some 1200) (fd0?.map (fun bs => bs.length))
  , checkEq "fifo/initial1-length" (some 1200) (fd1?.map (fun bs => bs.length))
  , checkEq "fifo/handshake-under-1200" (some true)
      (fd2?.map (fun bs => decide (bs.length < 1200)))
  , checkEq "fifo/initial0-header" (some (LongHeaderType.initial, 0))
      (fp0.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "fifo/initial1-header" (some (LongHeaderType.initial, 1))
      (fp1.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "fifo/initial0-frames" true
      (match fp0 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 c1]
       | none => false)
  , checkEq "fifo/initial1-frames" true
      (match fp1 with
       | some p =>
           paddingFramesOk p.frames p.plaintext [Frame.crypto (vn c1.length) c2]
       | none => false)
  , checkEq "fifo/handshake-header-type" (some .handshake)
      (fp2.map (fun p => p.header.headerType))
  , checkEq "fifo/handshake-full-pn" (some 0)
      (fp2.map (fun p => p.fullPn))
  , checkEq "fifo/handshake-frames" true
      (match fp2 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 h1]
       | none => false)
  , checkEq "fifo/initial-send-offset" (some (c1.length + c2.length))
      (fieldOfState? fifoSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "fifo/handshake-send-offset" (some h1.length)
      (fieldOfState? fifoSt? (fun st => st.handshakeSpace.cryptoSendOffset))
  , checkEq "fifo/initial-next-pn" (some 2)
      (fieldOfState? fifoSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "fifo/handshake-next-pn" (some 1)
      (fieldOfState? fifoSt? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "fifo/bytes-sent-sum" true
      (match fifoSt?, fd0?, fd1?, fd2? with
       | some st, some d0, some d1, some d2 =>
           st.bytesSent == d0.length + d1.length + d2.length
       | _, _, _, _ => false)
  , checkEq "server/ok" (some true) (some (okFlag serverRes))
  , checkEq "server/create-actions-empty" (some true)
      (serverActions?.map (fun acts => acts == []))
  , checkEq "server/create-bytes-sent-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.bytesSent))
  , checkEq "server/create-next-pn-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server/create-send-offset-zero" (some 0)
      (fieldOfState? serverSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "server/release-actions-single-send" (some true)
      releaseSingleSendOk?
  , checkEq "server/datagram-length" (some 1200) (releasedD?.map (fun bs => bs.length))
  , checkEq "server/header-type" (some .initial)
      (releasedParsed.map (fun p => p.header.headerType))
  , checkEq "server/dcid" (some dcid)
      (releasedParsed.map (fun p => p.header.dcid))
  , checkEq "server/scid" (some serverScid)
      (releasedParsed.map (fun p => p.header.scid))
  , checkEq "server/full-pn" (some 0)
      (releasedParsed.map (fun p => p.fullPn))
  , checkEq "server/rest-empty" (some ([] : Bytes))
      (releasedParsed.map (fun p => p.rest))
  , checkEq "server/frames" true
      (match releasedParsed with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 serverHello]
       | none => false)
  , checkEq "server/release-bytes-sent" (some 1200)
      (fieldOfState? releaseSt? (fun st => st.bytesSent))
  , checkEq "server/release-next-pn" (some 1)
      (fieldOfState? releaseSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server/release-send-offset" (some serverHello.length)
      (fieldOfState? releaseSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "server/release-bytes-received"
      (rawRelease?.map (fun bs => bs.length))
      (fieldOfState? releaseSt? (fun st => st.bytesReceived))
  , checkEq "server/release-last-activity" (some t1)
      (fieldOfState? releaseSt? (fun st => st.lastActivity))
  , checkEq "server/session-started" (some true)
      (serverSt?.map (fun st => st.session.isSome))
  , checkEq "start-refuse/alert"
      (some (.handshake (.alert 0x70)))
      (errorOfResult (createResult cfg { startReply := .error (.alert 0x70) }))
  , checkEq "start-refuse/early-output"
      (some (.tls .cryptoInZeroRtt))
      (errorOfResult (createResult cfg
        { startReply := (.ok [HandshakeEvent.output .early [0x01]] :
            Except HandshakeError (List HandshakeEvent)) }))
  , checkEq "start-control/accepted" (some true) (some (okFlag res))
  ]

/-! ## Group 2: handshake-exchange -/

private def serverExchangeScript : FakeScript :=
  let clientTpEncoded? := exceptOk? (encodeTransportParameters validClientTp)
  { startReply := .ok []
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
          , secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , HandshakeEvent.output .plaintext sInit
          , HandshakeEvent.output .handshake sHs
          , HandshakeEvent.output .application sApp
          , HandshakeEvent.complete
              { peerTransportParameters := clientTpEncoded?
                selectedAlpn := some h3 } ] ] }

private def handshakeExchangeCases : List CheckCase :=
  let rawClientHello? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 clientHelloM]
  let serverSt0? := createState? serverConfig serverExchangeScript
  let serverRes? :=
    match serverSt0?, rawClientHello? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake serverExchangeScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let serverSt1? := serverRes?.bind resultState?
  let serverActions? := serverRes?.bind resultActions?
  let sd0? := datagramAt? serverActions? 0
  let sd1? := datagramAt? serverActions? 1
  let sd2? := datagramAt? serverActions? 2
  let sd3? := datagramAt? serverActions? 3
  let sd4? := datagramAt? serverActions? 4
  let sp0 := parseLongFrom? (initialKeys? .server) 0 sd0?
  let sp1 := parseLongFrom? (derivedKeys? .aes128Gcm hsSecretServer) 0 sd1?
  let sp2 := parseShortFrom? (derivedKeys? .aes128Gcm appSecretServer) clientScid.length 0 sd2?
  let sp3 := parseShortFrom? (derivedKeys? .aes128Gcm appSecretServer) clientScid.length 0 sd3?
  let sp4 := parseLongFrom? (initialKeys? .server) 1 sd4?
  let expectedAction3? :=
    rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 1 [Frame.handshakeDone]
  let serverAckActionOk :=
    ackActionAtOk serverActions? 4 (initialKeys? .server) false serverSt1?
      .initial t1 1 clientScid serverScid
  let serverInitialSentOk :=
    match fieldOfState? serverSt1? (fun st => st.initialSpace.recovery.sent), sd0? with
    | some sent, some d0 =>
        some (sent ==
            [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := true },
             { packetNumber := 1, sentAt := t1, size := 1200, ackEliciting := false }]
          && d0.length == 1200)
    | _, _ => none
  let serverInitialInFlightOk :=
    match fieldOfState? serverSt1? (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
         st.initialSpace.recovery.congestion.cwnd,
         st.initialSpace.recovery.sent)) with
    | some (inFlight, cwnd, sent) =>
        some (inFlight == 2400 && inFlight == RecoveryState.sentBytes sent
          && cwnd == 12000)
    | none => none
  let serverHsSentOk :=
    match fieldOfState? serverSt1? (fun st =>
        (st.handshakeSpace.recovery.sent, st.handshakeSpace.sentFrames)), sd1? with
    | some (sent, sf), some d1 =>
        some (sent == [{ packetNumber := 0, sentAt := t1, size := d1.length,
                         ackEliciting := true }]
          && sf == [{ packetNumber := 0, frames := [Frame.crypto off0 sHs] }])
    | _, _ => none
  let serverAppSentOk :=
    match fieldOfState? serverSt1? (fun st =>
        (st.applicationSpace.recovery.sent, st.applicationSpace.sentFrames)),
        sd2?, sd3? with
    | some (sent, sf), some d2, some d3 =>
        some (sent ==
              [{ packetNumber := 0, sentAt := t1, size := d2.length,
                 ackEliciting := true },
               { packetNumber := 1, sentAt := t1, size := d3.length,
                 ackEliciting := true }]
          && sf ==
              [{ packetNumber := 0, frames := [Frame.crypto off0 sApp] },
               { packetNumber := 1, frames := [Frame.handshakeDone] }])
    | _, _, _ => none
  let serverTpOk :=
    match fieldOfState? serverSt1? (fun st => st.peerTransportParameters) with
    | some (some tp) => tp == validClientTp
    | _ => false
  let clientServerTpEncoded? := exceptOk? (encodeTransportParameters validServerTp)
  let clientScript : FakeScript :=
    { startReply := (.ok [HandshakeEvent.output .plaintext clientHello] :
        Except HandshakeError (List HandshakeEvent))
      feedReplies :=
        [ .ok
            [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
            , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
            , secretEvent .application .server .aes128GcmSha256 appSecretServer
            , secretEvent .application .client .aes128GcmSha256 appSecretClient
            , HandshakeEvent.output .handshake cHs
            , HandshakeEvent.output .plaintext cInit
            , HandshakeEvent.complete
                { peerTransportParameters := clientServerTpEncoded?
                  selectedAlpn := some h3 } ] ] }
  let clientCreate := createResult clientConfig clientScript
  let clientSt0? := resultState? clientCreate
  let rawServerHello? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 serverHelloM]
  let clientRes? :=
    match clientSt0?, rawServerHello? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake clientScript) t2 st
          (.receiveDatagram bs))
    | _, _ => none
  let clientSt1? := clientRes?.bind resultState?
  let clientActions? := clientRes?.bind resultActions?
  let cd0? := datagramAt? clientActions? 0
  let cd1? := datagramAt? clientActions? 1
  let cd2? := datagramAt? clientActions? 2
  let cp0 := parseLongFrom? (derivedKeys? .aes128Gcm hsSecretClient) 0 cd0?
  let cp1 := parseLongFrom? (initialKeys? .client) 0 cd1?
  let cp2 := parseLongFrom? (initialKeys? .client) 0 cd2?
  let clientAckActionOk :=
    ackActionAtOk clientActions? 2 (initialKeys? .client) false clientSt1?
      .initial t2 2 serverScid clientScid
  let clientInitialSentOk :=
    match fieldOfState? clientSt1? (fun st =>
        (st.initialSpace.recovery.sent, st.initialSpace.sentFrames,
         st.initialSpace.recovery.congestion.bytesInFlight)) with
    | some (sent, sf, inFlight) =>
        let expectedSent :=
          [{ packetNumber := 0, sentAt := 0, size := 1200, ackEliciting := true },
           { packetNumber := 1, sentAt := t2, size := 1200, ackEliciting := true },
           { packetNumber := 2, sentAt := t2, size := 1200, ackEliciting := false }]
        let expectedFrames :=
          [{ packetNumber := 0, frames := [Frame.crypto off0 clientHello] },
           { packetNumber := 1, frames := [Frame.crypto (vn clientHello.length) cInit] }]
        some (sent == expectedSent && sf == expectedFrames
          && inFlight == 3600 && inFlight == RecoveryState.sentBytes sent)
    | none => none
  let clientPeerValidationOk :=
    clientSt1?.map (fun st =>
      !st.initialSpace.recovery.peerCompletedAddressValidation
        && !st.handshakeSpace.recovery.peerCompletedAddressValidation
        && !st.applicationSpace.recovery.peerCompletedAddressValidation)
  let clientHsSentOk :=
    match fieldOfState? clientSt1? (fun st =>
        (st.handshakeSpace.recovery.sent, st.handshakeSpace.sentFrames)), cd0? with
    | some (sent, sf), some d0 =>
        some (sent == [{ packetNumber := 0, sentAt := t2, size := d0.length,
                         ackEliciting := true }]
          && sf == [{ packetNumber := 0, frames := [Frame.crypto off0 cHs] }])
    | _, _ => none
  let clientAppEmptyOk :=
    clientSt1?.map (fun st =>
      st.applicationSpace.recovery.sent == [] && st.applicationSpace.sentFrames == [])
  let coalescedScript : FakeScript :=
    { startReply := .ok []
      feedReplies :=
        [ .ok
            [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
            , secretEvent .application .server .aes128GcmSha256 appSecretServer ]
        , .ok
            [ HandshakeEvent.complete
                { peerTransportParameters := clientServerTpEncoded?
                  selectedAlpn := some h3 } ]
        , .ok [] ] }
  let coalInit? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 initData]
  let coalHs? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer) clientScid serverScid 0
    [Frame.crypto off0 hsData]
  let coalApp? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [Frame.crypto off0 appData]
  let coalDatagram? :=
    match coalInit?, coalHs?, coalApp? with
    | some a, some b, some c => some (a ++ b ++ c)
    | _, _, _ => none
  let coalSt0? := createState? clientConfig coalescedScript
  let coalRes? :=
    match coalSt0?, coalDatagram? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake coalescedScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let coalAckParsed :=
    parseLongFrom? (initialKeys? .client) 0
      (datagramAt? (coalRes?.bind resultActions?) 0)
  let coalSt1? := singleAckState? coalRes? (initialKeys? .client) false
    .initial t1 0 serverScid clientScid
  let hsOnlyScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .handshake .server .aes128GcmSha256 hsSecretServer] :
          Except HandshakeError (List HandshakeEvent)) }
  let hsOnlySt0? := createState? clientConfig hsOnlyScript
  let hsOnlyRaw? := rawHandshake? (derivedKeys .aes128Gcm hsSecretServer)
    clientScid serverScid 0 [Frame.crypto off0 hsData]
  let hsOnlyRes? :=
    match hsOnlySt0?, hsOnlyRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake hsOnlyScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let hsOnlySt1? := hsOnlyRes?.bind resultState?
  let failScript : FakeScript :=
    { startReply := .ok []
      feedReplies := [.error (.alert 0x28)] }
  let failSt0? := createState? serverConfig failScript
  let failRes? :=
    match failSt0?, rawClientHello? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake failScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let failSt1? := failRes?.bind resultState?
  [ checkEq "server/ok" (some true) (serverRes?.map okFlag)
  , checkEq "server/actions-five-send" (some true)
      (serverActions?.map (fun acts => acts.length == 5 && allSendDatagrams acts))
  , checkEq "server/fed-log" (some [(.plaintext, clientHelloM)])
      (fedOfState? serverSt1?)
  , checkEq "server/peer-initial-scid" (some clientScid)
      (fieldOfState? serverSt1? (fun st => st.peerInitialScid))
  , checkEq "server/active-dcid" (some clientScid)
      (fieldOfState? serverSt1? (fun st => st.activeDcid))
  , checkEq "server/bytes-received" (rawClientHello?.map (fun bs => bs.length))
      (fieldOfState? serverSt1? (fun st => st.bytesReceived))
  , checkEq "server/raw-initial-length" (some 1200)
      (rawClientHello?.map (fun bs => bs.length))
  , checkEq "server/last-activity" (some t1)
      (fieldOfState? serverSt1? (fun st => st.lastActivity))
  , checkEq "server/initial-crypto-contiguous" (some clientHelloM.length)
      (fieldOfState? serverSt1? (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "server/initial-crypto-bytes" (some clientHelloM)
      (fieldOfState? serverSt1? (fun st => contiguousData st.initialSpace))
  , checkEq "server/initial-ack-largest" (some (some 0))
      (fieldOfState? serverSt1? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "server/handshake-send-keys"
      (some (derivedKeys? .aes128Gcm hsSecretServer))
      (fieldOfState? serverSt1?
        (fun st => (st.keysAt .handshake).send.map (fun s => s.keys)))
  , checkEq "server/handshake-receive-keys"
      (some (derivedKeys? .aes128Gcm hsSecretClient))
      (fieldOfState? serverSt1? (fun st => (st.keysAt .handshake).receive))
  , checkEq "server/app-send-keys"
      (some (derivedKeys? .aes128Gcm appSecretServer))
      (fieldOfState? serverSt1?
        (fun st => (st.keysAt .oneRtt).send.map (fun s => s.keys)))
  , checkEq "server/app-receive-keys"
      (some (derivedKeys? .aes128Gcm appSecretClient))
      (fieldOfState? serverSt1? (fun st => (st.keysAt .oneRtt).receive))
  , checkEq "server/status" (some Status.established)
      (fieldOfState? serverSt1? (fun st => st.status))
  , checkEq "server/handshake-complete" (some true)
      (fieldOfState? serverSt1? (fun st => st.handshakeComplete))
  , checkEq "server/handshake-confirmed" (some true)
      (fieldOfState? serverSt1? (fun st => st.handshakeConfirmed))
  , checkEq "server/peer-tp" true serverTpOk
  , checkEq "server/selected-alpn" (some (some h3))
      (fieldOfState? serverSt1? (fun st => st.selectedAlpn))
  , checkEq "server/key-update-confirmed" (some true)
      (fieldOfState? serverSt1? (fun st => st.keyUpdate.confirmed))
  , checkEq "server/close-info-none" (some (none : Option CloseInfo))
      (fieldOfState? serverSt1? (fun st => st.closeInfo))
  , checkEq "server/action0-length" (some 1200) (sd0?.map (fun bs => bs.length))
  , checkEq "server/action0-header" (some (LongHeaderType.initial, 0))
      (sp0.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "server/action0-dcid" (some clientScid)
      (sp0.map (fun p => p.header.dcid))
  , checkEq "server/action0-scid" (some serverScid)
      (sp0.map (fun p => p.header.scid))
  , checkEq "server/action0-frames" true
      (match sp0 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 sInit]
       | none => false)
  , checkEq "server/action1-under-1200" (some true)
      (sd1?.map (fun bs => decide (bs.length < 1200)))
  , checkEq "server/action1-header" (some (LongHeaderType.handshake, 0))
      (sp1.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "server/action1-frames" true
      (match sp1 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 sHs]
       | none => false)
  , checkEq "server/action2-dcid" (some clientScid)
      (sp2.map (fun p => p.header.dcid))
  , checkEq "server/action2-full-pn" (some 0)
      (sp2.map (fun p => p.fullPn))
  , checkEq "server/action2-frames" true
      (match sp2 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 sApp]
       | none => false)
  , checkEq "server/action3-length" true
      (match sd3?, expectedAction3? with
       | some d3, some expected =>
           decide (d3.length < 1200) && d3.length == expected.length
       | _, _ => false)
  , checkEq "server/action3-dcid" (some clientScid)
      (sp3.map (fun p => p.header.dcid))
  , checkEq "server/action3-full-pn" (some 1)
      (sp3.map (fun p => p.fullPn))
  , checkEq "server/action3-frames" true
      (match sp3 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.handshakeDone]
       | none => false)
  , checkEq "server/action4-length" (some 1200) (sd4?.map (fun bs => bs.length))
  , checkEq "server/action4-header" (some (LongHeaderType.initial, 1))
      (sp4.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "server/action4-dcid" (some clientScid)
      (sp4.map (fun p => p.header.dcid))
  , checkEq "server/action4-scid" (some serverScid)
      (sp4.map (fun p => p.header.scid))
  , checkEq "server/action4-frames" true
      (match serverSt1?, sp4 with
       | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
       | _, _ => false)
  , checkEq "server/action4-valid" true serverAckActionOk
  , checkEq "server/initial-send-offset" (some sInit.length)
      (fieldOfState? serverSt1? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "server/handshake-send-offset" (some sHs.length)
      (fieldOfState? serverSt1? (fun st => st.handshakeSpace.cryptoSendOffset))
  , checkEq "server/application-send-offset" (some sApp.length)
      (fieldOfState? serverSt1? (fun st => st.applicationSpace.cryptoSendOffset))
  , checkEq "server/initial-next-pn" (some 2)
      (fieldOfState? serverSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server/sent-frames-initial"
      (some [{ packetNumber := 0, frames := [Frame.crypto off0 sInit] }])
      (fieldOfState? serverSt1? (fun st => st.initialSpace.sentFrames))
  , checkEq "server/recovery-sent-initial" (some true) serverInitialSentOk
  , checkEq "server/initial-recovery-inflight" (some true) serverInitialInFlightOk
  , checkEq "server/initial-cwnd" (some 12000)
      (fieldOfState? serverSt1? (fun st => st.initialSpace.recovery.congestion.cwnd))
  , checkEq "server/handshake-recovery-sent" (some true) serverHsSentOk
  , checkEq "server/application-recovery-sent" (some true) serverAppSentOk
  , checkEq "server/handshake-next-pn" (some 1)
      (fieldOfState? serverSt1? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "server/application-next-pn" (some 2)
      (fieldOfState? serverSt1? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "client/ok" (some true) (clientRes?.map okFlag)
  , checkEq "client/create-action-single" (some true)
      ((resultActions? clientCreate).map (fun acts =>
        acts.length == 1 && allSendDatagrams acts))
  , checkEq "client/actions-three-send" (some true)
      (clientActions?.map (fun acts => acts.length == 3 && allSendDatagrams acts))
  , checkEq "client/fed-log" (some [(.plaintext, serverHelloM)])
      (fedOfState? clientSt1?)
  , checkEq "client/peer-initial-scid" (some serverScid)
      (fieldOfState? clientSt1? (fun st => st.peerInitialScid))
  , checkEq "client/active-dcid" (some serverScid)
      (fieldOfState? clientSt1? (fun st => st.activeDcid))
  , checkEq "client/handshake-send-keys"
      (some (derivedKeys? .aes128Gcm hsSecretClient))
      (fieldOfState? clientSt1?
        (fun st => (st.keysAt .handshake).send.map (fun s => s.keys)))
  , checkEq "client/handshake-receive-keys"
      (some (derivedKeys? .aes128Gcm hsSecretServer))
      (fieldOfState? clientSt1? (fun st => (st.keysAt .handshake).receive))
  , checkEq "client/app-send-keys"
      (some (derivedKeys? .aes128Gcm appSecretClient))
      (fieldOfState? clientSt1?
        (fun st => (st.keysAt .oneRtt).send.map (fun s => s.keys)))
  , checkEq "client/app-receive-keys"
      (some (derivedKeys? .aes128Gcm appSecretServer))
      (fieldOfState? clientSt1? (fun st => (st.keysAt .oneRtt).receive))
  , checkEq "client/status" (some Status.established)
      (fieldOfState? clientSt1? (fun st => st.status))
  , checkEq "client/handshake-complete" (some true)
      (fieldOfState? clientSt1? (fun st => st.handshakeComplete))
  , checkEq "client/handshake-confirmed" (some false)
      (fieldOfState? clientSt1? (fun st => st.handshakeConfirmed))
  , checkEq "client/peer-tp" (some (some validServerTp))
      (fieldOfState? clientSt1? (fun st => st.peerTransportParameters))
  , checkEq "client/selected-alpn" (some (some h3))
      (fieldOfState? clientSt1? (fun st => st.selectedAlpn))
  , checkEq "client/close-info-none" (some (none : Option CloseInfo))
      (fieldOfState? clientSt1? (fun st => st.closeInfo))
  , checkEq "client/action0-header" (some (LongHeaderType.handshake, 0))
      (cp0.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "client/action0-dcid" (some serverScid)
      (cp0.map (fun p => p.header.dcid))
  , checkEq "client/action0-scid" (some clientScid)
      (cp0.map (fun p => p.header.scid))
  , checkEq "client/action0-frames" true
      (match cp0 with
       | some p => paddingFramesOk p.frames p.plaintext [Frame.crypto off0 cHs]
       | none => false)
  , checkEq "client/action1-initial-pn" (some 1)
      (cp1.map (fun p => p.fullPn))
  , checkEq "client/action1-frames" true
      (match cp1 with
       | some p =>
           paddingFramesOk p.frames p.plaintext
             [Frame.crypto (vn clientHello.length) cInit]
       | none => false)
  , checkEq "client/action1-length" (some 1200) (cd1?.map (fun bs => bs.length))
  , checkEq "client/action2-length" (some 1200) (cd2?.map (fun bs => bs.length))
  , checkEq "client/action2-header" (some (LongHeaderType.initial, 2))
      (cp2.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "client/action2-dcid" (some serverScid)
      (cp2.map (fun p => p.header.dcid))
  , checkEq "client/action2-scid" (some clientScid)
      (cp2.map (fun p => p.header.scid))
  , checkEq "client/action2-frames" true
      (match clientSt1?, cp2 with
       | some st, some p => ackFramesMatch? st .initial t2 p.plaintext p.frames
       | _, _ => false)
  , checkEq "client/action2-valid" true clientAckActionOk
  , checkEq "client/handshake-send-offset" (some cHs.length)
      (fieldOfState? clientSt1? (fun st => st.handshakeSpace.cryptoSendOffset))
  , checkEq "client/initial-send-offset" (some (clientHello.length + cInit.length))
      (fieldOfState? clientSt1? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "client/handshake-next-pn" (some 1)
      (fieldOfState? clientSt1? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "client/initial-next-pn" (some 3)
      (fieldOfState? clientSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "client/initial-recovery-sent" (some true) clientInitialSentOk
  , checkEq "client/peer-completed-address-validation" (some true) clientPeerValidationOk
  , checkEq "client/handshake-recovery-sent" (some true) clientHsSentOk
  , checkEq "client/application-recovery-empty" (some true) clientAppEmptyOk
  , checkEq "coalesced/ok" (some true) (coalRes?.map okFlag)
  , checkEq "coalesced/actions-single-ack" true
      (singleAckOk coalRes? (initialKeys? .client) false .initial t1 0 serverScid clientScid)
  , checkEq "coalesced/action-length"
      (some 1200)
      ((datagramAt? (coalRes?.bind resultActions?) 0).map (fun bs => bs.length))
  , checkEq "coalesced/action-header" (some (LongHeaderType.initial, 0))
      (coalAckParsed.map (fun p => (p.header.headerType, p.fullPn)))
  , checkEq "coalesced/action-dcid" (some serverScid)
      (coalAckParsed.map (fun p => p.header.dcid))
  , checkEq "coalesced/action-scid" (some clientScid)
      (coalAckParsed.map (fun p => p.header.scid))
  , checkEq "coalesced/action-frames" true
      (match coalSt1?, coalAckParsed with
       | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
       | _, _ => false)
  , checkEq "coalesced/initial-next-pn" (some 1)
      (fieldOfState? coalSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "coalesced/bytes-sent" (some 1200)
      (fieldOfState? coalSt1? (fun st => st.bytesSent))
  , checkEq "coalesced/initial-recovery-sent" (some true)
      (coalSt1?.map (fun st =>
        st.initialSpace.recovery.sent ==
            [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }]
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.bytesInFlight == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight
            == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "coalesced/fed-order"
      (some [(.plaintext, initData), (.handshake, hsData), (.application, appData)])
      (fedOfState? coalSt1?)
  , checkEq "coalesced/initial-contiguous" (some initData.length)
      (fieldOfState? coalSt1? (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "coalesced/initial-bytes" (some initData)
      (fieldOfState? coalSt1? (fun st => contiguousData st.initialSpace))
  , checkEq "coalesced/handshake-contiguous" (some hsData.length)
      (fieldOfState? coalSt1? (fun st => st.handshakeSpace.cryptoRecv.contiguous))
  , checkEq "coalesced/handshake-bytes" (some hsData)
      (fieldOfState? coalSt1? (fun st => contiguousData st.handshakeSpace))
  , checkEq "coalesced/application-contiguous" (some appData.length)
      (fieldOfState? coalSt1? (fun st => st.applicationSpace.cryptoRecv.contiguous))
  , checkEq "coalesced/application-bytes" (some appData)
      (fieldOfState? coalSt1? (fun st => contiguousData st.applicationSpace))
  , checkEq "coalesced/initial-ack" (some (some 0))
      (fieldOfState? coalSt1? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "coalesced/handshake-ack" (some (some 0))
      (fieldOfState? coalSt1? (fun st => st.handshakeSpace.ack.largestReceived))
  , checkEq "coalesced/application-ack" (some (some 0))
      (fieldOfState? coalSt1? (fun st => st.applicationSpace.ack.largestReceived))
  , checkEq "coalesced/peer-initial-scid" (some serverScid)
      (fieldOfState? coalSt1? (fun st => st.peerInitialScid))
  , checkEq "coalesced/handshake-receive-keys"
      (some (derivedKeys? .aes128Gcm hsSecretServer))
      (fieldOfState? coalSt1? (fun st => (st.keysAt .handshake).receive))
  , checkEq "coalesced/application-receive-keys"
      (some (derivedKeys? .aes128Gcm appSecretServer))
      (fieldOfState? coalSt1? (fun st => (st.keysAt .oneRtt).receive))
  , checkEq "coalesced/status" (some Status.established)
      (fieldOfState? coalSt1? (fun st => st.status))
  , checkEq "coalesced/handshake-complete" (some true)
      (fieldOfState? coalSt1? (fun st => st.handshakeComplete))
  , checkEq "coalesced/handshake-confirmed" (some false)
      (fieldOfState? coalSt1? (fun st => st.handshakeConfirmed))
  , checkEq "handshake-only/under-1200" (some true)
      (hsOnlyRaw?.map (fun bs => decide (bs.length < 1200)))
  , checkEq "handshake-only/ok" (some true) (hsOnlyRes?.map okFlag)
  , checkEq "handshake-only/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? hsOnlyRes?)
  , checkEq "handshake-only/fed-log" (some [(.handshake, hsData)])
      (fedOfState? hsOnlySt1?)
  , checkEq "handshake-only/bytes-received" (hsOnlyRaw?.map (fun bs => bs.length))
      (fieldOfState? hsOnlySt1? (fun st => st.bytesReceived))
  , checkEq "failure/ok-closed" (some true) (failRes?.map okFlag)
  , checkEq "failure/close-info"
      (some (some (transportClose (closeErrorCode (.handshake (.alert 0x28))))))
      (fieldOfState? failSt1? (fun st => st.closeInfo))
  , checkEq "failure/close-code-value" (some (some 0x0128))
      (fieldOfState? failSt1? (fun st => st.closeInfo.map (fun c => c.errorCode)))
  , checkEq "failure/source" (some (some CloseSource.transportError))
      (fieldOfState? failSt1? (fun st => st.closeInfo.map (fun c => c.source)))
  , checkEq "failure/handshake-complete" (some false)
      (fieldOfState? failSt1? (fun st => st.handshakeComplete))
  , checkEq "failure/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? failRes?)
  , checkEq "failure/aborted" (some true) (abortedOfState? failSt1?)
  , checkEq "failure/paired-accept-established" (some true)
      (serverRes?.map okFlag)
  ]

/-! ## Group 3: handshake-crypto-reassembly -/

private def cryptoReassemblyCases : List CheckCase :=
  let script : FakeScript := { startReply := .ok [] }
  let raw0? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 abc]
  let raw1? := rawInitial? initialClientKeys dcid clientScid 1
    [Frame.crypto off5 fg]
  let raw2? := rawInitial? initialClientKeys dcid clientScid 2
    [Frame.crypto off3 de]
  let raw3? := rawInitial? initialClientKeys dcid clientScid 3
    [Frame.crypto off0 abc]
  let st0? := createState? serverConfig script
  let r0? := match st0?, raw0? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake script) t0 st (.receiveDatagram bs))
    | _, _ => none
  let st1? := r0?.bind resultState?
  let r1? := match st1?, raw1? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs))
    | _, _ => none
  let st2? := r1?.bind resultState?
  let r2? := match st2?, raw2? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake script) t2 st (.receiveDatagram bs))
    | _, _ => none
  let st3? := r2?.bind resultState?
  let r3? := match st3?, raw3? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake script) t2 st (.receiveDatagram bs))
    | _, _ => none
  let st4? := r3?.bind resultState?
  let pingScript : FakeScript := { startReply := .ok [] }
  let pingSt0? := createState? serverConfig pingScript
  let pingRaw? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.ping]
  let pingRes? := match pingSt0?, pingRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake pingScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let pingSt1? := pingRes?.bind resultState?
  let r0Ack := singleAckOk r0? (initialKeys? .server) false .initial t0 0 clientScid serverScid
  let r1Ack := singleAckOk r1? (initialKeys? .server) false .initial t1 1 clientScid serverScid
  let r2Ack := singleAckOk r2? (initialKeys? .server) false .initial t2 2 clientScid serverScid
  let r3Ack := singleAckOk r3? (initialKeys? .server) false .initial t2 3 clientScid serverScid
  let pingAck := singleAckOk pingRes? (initialKeys? .server) false .initial t1 0 clientScid serverScid
  [ checkEq "raw/pn0-length" (some 1200) (raw0?.map (fun bs => bs.length))
  , checkEq "raw/pn1-length" (some 1200) (raw1?.map (fun bs => bs.length))
  , checkEq "raw/pn2-length" (some 1200) (raw2?.map (fun bs => bs.length))
  , checkEq "raw/pn3-length" (some 1200) (raw3?.map (fun bs => bs.length))
  , checkEq "pn0/ok" (some true) (r0?.map okFlag)
  , checkEq "pn0/actions-single-ack" true r0Ack
  , checkEq "pn0/initial-next-pn" (some 1)
      (fieldOfState? st1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "pn0/fed" (some [(.plaintext, abc)]) (fedOfState? st1?)
  , checkEq "pn0/contiguous" (some 3)
      (fieldOfState? st1? (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "pn0/bytes" (some abc)
      (fieldOfState? st1? (fun st => contiguousData st.initialSpace))
  , checkEq "pn0/ack-largest" (some (some 0))
      (fieldOfState? st1? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "pn1/ok" (some true) (r1?.map okFlag)
  , checkEq "pn1/actions-single-ack" true r1Ack
  , checkEq "pn1/initial-next-pn" (some 2)
      (fieldOfState? st2? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "pn1/fed-unchanged" (some [(.plaintext, abc)]) (fedOfState? st2?)
  , checkEq "pn1/contiguous-stays" (some 3)
      (fieldOfState? st2? (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "pn1/bytes-stays" (some abc)
      (fieldOfState? st2? (fun st => contiguousData st.initialSpace))
  , checkEq "pn1/ack-largest" (some (some 1))
      (fieldOfState? st2? (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "pn2/ok" (some true) (r2?.map okFlag)
  , checkEq "pn2/actions-single-ack" true r2Ack
  , checkEq "pn2/initial-next-pn" (some 3)
      (fieldOfState? st3? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "pn2/fed-newly-contiguous"
      (some [(.plaintext, abc), (.plaintext, de ++ fg)])
      (fedOfState? st3?)
  , checkEq "pn2/contiguous" (some 7)
      (fieldOfState? st3? (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "pn2/bytes" (some (abc ++ de ++ fg))
      (fieldOfState? st3? (fun st => contiguousData st.initialSpace))
  , checkEq "pn2/ack-ranges" (some [{ low := 0, high := 2 }])
      (fieldOfState? st3? (fun st => st.initialSpace.ack.ranges))
  , checkEq "pn3/ok" (some true) (r3?.map okFlag)
  , checkEq "pn3/actions-single-ack" true r3Ack
  , checkEq "pn3/initial-next-pn" (some 4)
      (fieldOfState? st4? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "pn3/fed-unchanged"
      (some [(.plaintext, abc), (.plaintext, de ++ fg)])
      (fedOfState? st4?)
  , checkEq "pn3/contiguous-stays" (some 7)
      (fieldOfState? st4? (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "pn3/ack-ranges" (some [{ low := 0, high := 3 }])
      (fieldOfState? st4? (fun st => st.initialSpace.ack.ranges))
  , checkEq "final/bytes-received" (some (4 * 1200))
      (fieldOfState? st4? (fun st => st.bytesReceived))
  , checkEq "final/bytes-sent" (some (4 * 1200))
      (fieldOfState? st4? (fun st => st.bytesSent))
  , checkEq "final/initial-recovery-sent" (some true)
      (st4?.map (fun st =>
        st.initialSpace.recovery.sent ==
            [{ packetNumber := 0, sentAt := t0, size := 1200, ackEliciting := false },
             { packetNumber := 1, sentAt := t1, size := 1200, ackEliciting := false },
             { packetNumber := 2, sentAt := t2, size := 1200, ackEliciting := false },
             { packetNumber := 3, sentAt := t2, size := 1200, ackEliciting := false }]
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.bytesInFlight == 4800
          && st.initialSpace.recovery.congestion.bytesInFlight
            == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "final/last-activity" (some t2)
      (fieldOfState? st4? (fun st => st.lastActivity))
  , checkEq "final/peer-initial-scid" (some clientScid)
      (fieldOfState? st4? (fun st => st.peerInitialScid))
  , checkEq "control/ping/ok" (some true) (pingRes?.map okFlag)
  , checkEq "control/ping/actions-single-ack" true pingAck
  , checkEq "control/ping/initial-next-pn" (some 1)
      (fieldOfState? pingSt1? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "control/ping/initial-recovery-sent" (some true)
      (pingSt1?.map (fun st =>
        st.initialSpace.recovery.sent ==
            [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }]
          && st.initialSpace.sentFrames == []
          && st.initialSpace.recovery.congestion.bytesInFlight == 1200
          && st.initialSpace.recovery.congestion.bytesInFlight
            == RecoveryState.sentBytes st.initialSpace.recovery.sent))
  , checkEq "control/ping/fed-empty" (some ([] : List (TlsPhase × Bytes)))
      (fedOfState? pingSt1?)
  , checkEq "control/ping/contiguous-zero" (some 0)
      (fieldOfState? pingSt1? (fun st => st.initialSpace.cryptoRecv.contiguous))
  ]

/-! ## Group 4: handshake-tp-alpn -/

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

private def clientEventsRun? (cfg : Config) (scid : Bytes) (events : List HandshakeEvent) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  let script : FakeScript :=
    { startReply := .ok []
      feedReplies := [.ok events] }
  let raw? := rawInitial? initialServerKeys clientScid scid 0
    [Frame.crypto off0 serverHelloM]
  match createState? cfg script, raw? with
  | some st, some bs =>
      some (step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs))
  | _, _ => none

private def clientCompleteRun? (cfg : Config) (scid : Bytes) (peerTp : Option Bytes)
    (selectedAlpn : Option Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  clientEventsRun? cfg scid
    [ HandshakeEvent.complete
        { peerTransportParameters := peerTp
          selectedAlpn := selectedAlpn } ]

private def tpEncoded? (tp : TransportParameters) : Option Bytes :=
  exceptOk? (encodeTransportParameters tp)

private def serverAcceptEstablished? (res? : Option
    (Except ConnectionError (State FakeSession × List Action)))
    (expectedTp : TransportParameters) (expectedAlpn : Option Bytes) : Option Bool :=
  let st? := res?.bind resultState?
  st?.map (fun st =>
    st.status == .established && st.handshakeComplete && st.handshakeConfirmed
      && st.peerTransportParameters == some expectedTp
      && st.selectedAlpn == expectedAlpn && st.closeInfo.isNone
      && st.session.map (fun s => !s.aborted) == some true)

private def clientAcceptEstablished? (res? : Option
    (Except ConnectionError (State FakeSession × List Action)))
    (expectedTp : TransportParameters) (expectedAlpn : Option Bytes) : Option Bool :=
  let st? := res?.bind resultState?
  st?.map (fun st =>
    st.status == .established && st.handshakeComplete && !st.handshakeConfirmed
      && st.peerTransportParameters == some expectedTp
      && st.selectedAlpn == expectedAlpn && st.closeInfo.isNone
      && st.session.map (fun s => !s.aborted) == some true)

private def serverRefusalChecks (label : String)
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (expectedCode : Nat) (pairedAccept? : Option Bool) : List CheckCase :=
  closedChecks label res? expectedCode
    ++ [ checkEq s!"{label}/paired-accept" (some true) pairedAccept? ]

private def clientRefusalChecks (label : String)
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (expectedCode : Nat) (pairedAccept? : Option Bool) : List CheckCase :=
  closedChecks label res? expectedCode
    ++ [ checkEq s!"{label}/paired-accept" (some true) pairedAccept? ]

private def handshakeTpAlpnCases : List CheckCase :=
  let clientTpEnc? := tpEncoded? validClientTp
  let serverAcceptRes? := serverCompleteRun? serverConfig clientTpEnc? (some h3)
  let serverAcceptSt? := serverAcceptRes?.bind resultState?
  let serverAcceptOk? := serverAcceptEstablished? serverAcceptRes? validClientTp (some h3)
  let serverAcceptA? := datagramAt? (serverAcceptRes?.bind resultActions?) 0
  let serverAcceptParsed := parseLongFrom? (initialKeys? .server) 0 serverAcceptA?
  let serverAcceptAckOk :=
    singleAckOk serverAcceptRes? (initialKeys? .server) false .initial t1 0 clientScid serverScid
  let serverAcceptParamsOk :=
    serverAcceptSt?.map (fun st =>
      match st.peerTransportParameters with
      | none => false
      | some tp =>
          recoveryParamsMatch st tp
            && st.initialSpace.recovery.ackDelayExponent
                == expectedAckDelayExponent validClientTp
            && st.handshakeSpace.recovery.ackDelayExponent
                == expectedAckDelayExponent validClientTp
            && st.applicationSpace.recovery.ackDelayExponent
                == expectedAckDelayExponent validClientTp
            && st.initialSpace.recovery.maxAckDelay == expectedMaxAckDelay validClientTp
            && st.handshakeSpace.recovery.maxAckDelay == expectedMaxAckDelay validClientTp
            && st.applicationSpace.recovery.maxAckDelay == expectedMaxAckDelay validClientTp
            && expectedAckDelayExponent validClientTp == 3
            && expectedMaxAckDelay validClientTp == 25_000_000)
  let serverTpRefusals : List (String × TransportParameters) :=
    [ ("server/refuse/client-odcid",
        { validClientTp with originalDestinationConnectionId := some dcid })
    , ("server/refuse/client-token",
        { validClientTp with statelessResetToken := some token16 })
    , ("server/refuse/client-preferred-address",
        { validClientTp with preferredAddress := some preferredAddress })
    , ("server/refuse/client-retry-scid",
        { validClientTp with retrySourceConnectionId := some otherScid })
    , ("server/refuse/missing-initial-scid",
        { validClientTp with initialSourceConnectionId := none })
    , ("server/refuse/mismatched-initial-scid",
        { validClientTp with initialSourceConnectionId := some otherScid })
    , ("server/refuse/max-udp-payload",
        { validClientTp with maxUdpPayloadSize := some (v 1000 (by decide)) })
    , ("server/refuse/ack-delay-exponent",
        { validClientTp with ackDelayExponent := some (v 21 (by decide)) })
    , ("server/refuse/max-ack-delay",
        { validClientTp with maxAckDelay := some (v 16384 (by decide)) })
    , ("server/refuse/active-cid-limit",
        { validClientTp with activeConnectionIdLimit := some (v 1 (by decide)) }) ]
  let serverRefusalCases :=
    serverTpRefusals.foldl (fun acc entry =>
      acc ++ serverRefusalChecks entry.1
        (serverCompleteRun? serverConfig (tpEncoded? entry.2) (some h3))
        0x08 serverAcceptOk?) []
  let serverAcceptChecks :=
    [ checkEq "server/accept/ok" (some true) (serverAcceptRes?.map okFlag)
    , checkEq "server/accept/status" (some Status.established)
        (fieldOfState? serverAcceptSt? (fun st => st.status))
    , checkEq "server/accept/handshake-complete" (some true)
        (fieldOfState? serverAcceptSt? (fun st => st.handshakeComplete))
    , checkEq "server/accept/handshake-confirmed" (some true)
        (fieldOfState? serverAcceptSt? (fun st => st.handshakeConfirmed))
    , checkEq "server/accept/peer-tp" (some (some validClientTp))
        (fieldOfState? serverAcceptSt? (fun st => st.peerTransportParameters))
    , checkEq "server/accept/selected-alpn" (some (some h3))
        (fieldOfState? serverAcceptSt? (fun st => st.selectedAlpn))
    , checkEq "server/accept/close-info-none" (some (none : Option CloseInfo))
        (fieldOfState? serverAcceptSt? (fun st => st.closeInfo))
    , checkEq "server/accept/actions-single-ack" true serverAcceptAckOk
    , checkEq "server/accept/action-length" (some 1200)
        (serverAcceptA?.map (fun bs => bs.length))
    , checkEq "server/accept/action-header" (some (LongHeaderType.initial, 0))
        (serverAcceptParsed.map (fun p => (p.header.headerType, p.fullPn)))
    , checkEq "server/accept/action-dcid" (some clientScid)
        (serverAcceptParsed.map (fun p => p.header.dcid))
    , checkEq "server/accept/action-scid" (some serverScid)
        (serverAcceptParsed.map (fun p => p.header.scid))
    , checkEq "server/accept/action-frames" true
        (match serverAcceptSt?, serverAcceptParsed with
         | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
         | _, _ => false)
    , checkEq "server/accept/initial-next-pn" (some 1)
        (fieldOfState? serverAcceptSt? (fun st => st.initialSpace.nextPacketNumber))
    , checkEq "server/accept/bytes-sent" (some 1200)
        (fieldOfState? serverAcceptSt? (fun st => st.bytesSent))
    , checkEq "server/accept/recovery-sent-ack-only"
        (some [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }])
        (fieldOfState? serverAcceptSt? (fun st => st.initialSpace.recovery.sent))
    , checkEq "server/accept/bytes-in-flight" (some (1200, 1200))
        (fieldOfState? serverAcceptSt? (fun st =>
          (st.initialSpace.recovery.congestion.bytesInFlight,
            RecoveryState.sentBytes st.initialSpace.recovery.sent)))
    , checkEq "server/accept/sent-frames-empty" (some ([] : List SentPacketFrames))
        (fieldOfState? serverAcceptSt? (fun st => st.initialSpace.sentFrames))
    , checkEq "server/accept/recovery-params" (some true) serverAcceptParamsOk
    , checkEq "server/accept/established" (some true) serverAcceptOk?
    ]
  let serverTpValidClient : TransportParameters :=
    { initialSourceConnectionId := some clientScid
      maxUdpPayloadSize := some (v 1200 (by decide))
      ackDelayExponent := some (v 20 (by decide))
      maxAckDelay := some (v 16383 (by decide))
      activeConnectionIdLimit := some (v 4 (by decide))
      initialMaxData := some (v 1048576 (by decide)) }
  let listedTpAcceptRes? := serverCompleteRun? serverConfig (tpEncoded? serverTpValidClient) (some h3)
  let listedTpAcceptOk? :=
    serverAcceptEstablished? listedTpAcceptRes? serverTpValidClient (some h3)
  let listedTpAcceptChecks :=
    [ checkEq "server/refuse/paired-listed-tp-accept" (some true) listedTpAcceptOk? ]
  let serverTpRefusalCases :=
    serverTpRefusals.foldl (fun acc entry =>
      acc ++ serverRefusalChecks entry.1
        (serverCompleteRun? serverConfig (tpEncoded? entry.2) (some h3))
        0x08 listedTpAcceptOk?) []
  let clientServerTpEnc? := tpEncoded? validServerTp
  let clientAcceptRes? := clientCompleteRun? clientConfig serverScid clientServerTpEnc? (some h3)
  let clientAcceptSt? := clientAcceptRes?.bind resultState?
  let clientAcceptOk? := clientAcceptEstablished? clientAcceptRes? validServerTp (some h3)
  let clientAcceptA? := datagramAt? (clientAcceptRes?.bind resultActions?) 0
  let clientAcceptParsed := parseLongFrom? (initialKeys? .client) 0 clientAcceptA?
  let clientAcceptAckOk :=
    singleAckOk clientAcceptRes? (initialKeys? .client) false .initial t1 0 serverScid clientScid
  let clientAcceptParamsOk :=
    clientAcceptSt?.map (fun st =>
      match st.peerTransportParameters with
      | none => false
      | some tp =>
          recoveryParamsMatch st tp
            && st.initialSpace.recovery.ackDelayExponent
                == expectedAckDelayExponent validServerTp
            && st.handshakeSpace.recovery.ackDelayExponent
                == expectedAckDelayExponent validServerTp
            && st.applicationSpace.recovery.ackDelayExponent
                == expectedAckDelayExponent validServerTp
            && st.initialSpace.recovery.maxAckDelay == expectedMaxAckDelay validServerTp
            && st.handshakeSpace.recovery.maxAckDelay == expectedMaxAckDelay validServerTp
            && st.applicationSpace.recovery.maxAckDelay == expectedMaxAckDelay validServerTp
            && expectedAckDelayExponent validServerTp == 3
            && expectedMaxAckDelay validServerTp == 25_000_000)
  let clientAcceptChecks :=
    [ checkEq "client/accept/ok" (some true) (clientAcceptRes?.map okFlag)
    , checkEq "client/accept/status" (some Status.established)
        (fieldOfState? clientAcceptSt? (fun st => st.status))
    , checkEq "client/accept/handshake-complete" (some true)
        (fieldOfState? clientAcceptSt? (fun st => st.handshakeComplete))
    , checkEq "client/accept/handshake-confirmed" (some false)
        (fieldOfState? clientAcceptSt? (fun st => st.handshakeConfirmed))
    , checkEq "client/accept/peer-tp" (some (some validServerTp))
        (fieldOfState? clientAcceptSt? (fun st => st.peerTransportParameters))
    , checkEq "client/accept/selected-alpn" (some (some h3))
        (fieldOfState? clientAcceptSt? (fun st => st.selectedAlpn))
    , checkEq "client/accept/close-info-none" (some (none : Option CloseInfo))
        (fieldOfState? clientAcceptSt? (fun st => st.closeInfo))
    , checkEq "client/accept/actions-single-ack" true clientAcceptAckOk
    , checkEq "client/accept/action-length" (some 1200)
        (clientAcceptA?.map (fun bs => bs.length))
    , checkEq "client/accept/action-header" (some (LongHeaderType.initial, 0))
        (clientAcceptParsed.map (fun p => (p.header.headerType, p.fullPn)))
    , checkEq "client/accept/action-dcid" (some serverScid)
        (clientAcceptParsed.map (fun p => p.header.dcid))
    , checkEq "client/accept/action-scid" (some clientScid)
        (clientAcceptParsed.map (fun p => p.header.scid))
    , checkEq "client/accept/action-frames" true
        (match clientAcceptSt?, clientAcceptParsed with
         | some st, some p => ackFramesMatch? st .initial t1 p.plaintext p.frames
         | _, _ => false)
    , checkEq "client/accept/initial-next-pn" (some 1)
        (fieldOfState? clientAcceptSt? (fun st => st.initialSpace.nextPacketNumber))
    , checkEq "client/accept/bytes-sent" (some 1200)
        (fieldOfState? clientAcceptSt? (fun st => st.bytesSent))
    , checkEq "client/accept/recovery-sent-ack-only"
        (some [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }])
        (fieldOfState? clientAcceptSt? (fun st => st.initialSpace.recovery.sent))
    , checkEq "client/accept/bytes-in-flight" (some (1200, 1200))
        (fieldOfState? clientAcceptSt? (fun st =>
          (st.initialSpace.recovery.congestion.bytesInFlight,
            RecoveryState.sentBytes st.initialSpace.recovery.sent)))
    , checkEq "client/accept/sent-frames-empty" (some ([] : List SentPacketFrames))
        (fieldOfState? clientAcceptSt? (fun st => st.initialSpace.sentFrames))
    , checkEq "client/accept/recovery-params" (some true) clientAcceptParamsOk
    , checkEq "client/accept/established" (some true) clientAcceptOk?
    ]
  let clientTpRefusals : List (String × TransportParameters) :=
    [ ("client/refuse/missing-initial-scid",
        { validServerTp with initialSourceConnectionId := none })
    , ("client/refuse/mismatched-initial-scid",
        { validServerTp with initialSourceConnectionId := some otherScid })
    , ("client/refuse/missing-original-dcid",
        { validServerTp with originalDestinationConnectionId := none })
    , ("client/refuse/mismatched-original-dcid",
        { validServerTp with originalDestinationConnectionId := some otherScid })
    , ("client/refuse/unexpected-retry-scid",
        { validServerTp with retrySourceConnectionId := some otherScid })
    , ("client/refuse/max-udp-payload",
        { validServerTp with maxUdpPayloadSize := some (v 1000 (by decide)) })
    , ("client/refuse/active-cid-limit",
        { validServerTp with activeConnectionIdLimit := some (v 1 (by decide)) }) ]
  let clientRefusalCases :=
    clientTpRefusals.foldl (fun acc entry =>
      acc ++ clientRefusalChecks entry.1
        (clientCompleteRun? clientConfig serverScid (tpEncoded? entry.2) (some h3))
        0x08 clientAcceptOk?) []
  let retryCfg := { clientConfig with retrySourceCid := some retryCid }
  let retryValidTp := { validServerTp with retrySourceConnectionId := some retryCid }
  let retryAcceptRes? :=
    clientCompleteRun? retryCfg serverScid (tpEncoded? retryValidTp) (some h3)
  let retryAcceptEst? := clientAcceptEstablished? retryAcceptRes? retryValidTp (some h3)
  let retryAcceptChecks :=
    [ checkEq "client/retry/accept-established" (some true) retryAcceptEst?
    , checkEq "client/retry/accept-status" (some Status.established)
        (fieldOfState? (retryAcceptRes?.bind resultState?) (fun st => st.status))
    , checkEq "client/retry/accept-alpn" (some (some h3))
        (fieldOfState? (retryAcceptRes?.bind resultState?) (fun st => st.selectedAlpn))
    ]
  let retryRefusalCases :=
    clientRefusalChecks "client/refuse/missing-retry-scid"
      (clientCompleteRun? retryCfg serverScid
        (tpEncoded? { validServerTp with retrySourceConnectionId := none }) (some h3))
      0x08 retryAcceptEst?
    ++ clientRefusalChecks "client/refuse/mismatched-retry-scid"
      (clientCompleteRun? retryCfg serverScid
        (tpEncoded? { validServerTp with retrySourceConnectionId := some otherScid }) (some h3))
      0x08 retryAcceptEst?
  let zeroScidTp : TransportParameters :=
    { initialSourceConnectionId := some []
      originalDestinationConnectionId := some dcid
      preferredAddress := some preferredAddress }
  let zeroScidRefusal :=
    clientCompleteRun? clientConfig [] (tpEncoded? zeroScidTp) (some h3)
  let zeroScidCases :=
    clientRefusalChecks "client/refuse/preferred-address-zero-scid"
      zeroScidRefusal 0x08 clientAcceptOk?
  let alpnEmptyCfg := { serverConfig with alpnProtocols := [] }
  let alpnEmptySomeRes? := serverCompleteRun? alpnEmptyCfg clientTpEnc? (some h3)
  let alpnEmptyNoneRes? := serverCompleteRun? alpnEmptyCfg clientTpEnc? none
  let alpnEmptyCases :=
    [ checkEq "alpn/empty-offer-selected-established" (some true)
        (serverAcceptEstablished? alpnEmptySomeRes? validClientTp (some h3))
    , checkEq "alpn/empty-offer-selected-state" (some Status.established)
        (fieldOfState? (alpnEmptySomeRes?.bind resultState?) (fun st => st.status))
    , checkEq "alpn/empty-offer-selected-value" (some (some h3))
        (fieldOfState? (alpnEmptySomeRes?.bind resultState?) (fun st => st.selectedAlpn))
    , checkEq "alpn/empty-offer-selected-close-none" (some (none : Option CloseInfo))
        (fieldOfState? (alpnEmptySomeRes?.bind resultState?) (fun st => st.closeInfo))
    , checkEq "alpn/empty-offer-none-established" (some true)
        (serverAcceptEstablished? alpnEmptyNoneRes? validClientTp none)
    , checkEq "alpn/empty-offer-none-state" (some Status.established)
        (fieldOfState? (alpnEmptyNoneRes?.bind resultState?) (fun st => st.status))
    , checkEq "alpn/empty-offer-none-value" (some (none : Option Bytes))
        (fieldOfState? (alpnEmptyNoneRes?.bind resultState?) (fun st => st.selectedAlpn))
    , checkEq "alpn/empty-offer-none-close-none" (some (none : Option CloseInfo))
        (fieldOfState? (alpnEmptyNoneRes?.bind resultState?) (fun st => st.closeInfo))
    ]
  let alpnRefusalNone := serverCompleteRun? serverConfig clientTpEnc? none
  let alpnRefusalOther := serverCompleteRun? serverConfig clientTpEnc? (some otherAlpn)
  let alpnRefusalCases :=
    serverRefusalChecks "alpn/refuse/selected-none" alpnRefusalNone
      (closeErrorCode .alpnNotNegotiated)
      (serverAcceptEstablished? serverAcceptRes? validClientTp (some h3))
    ++ serverRefusalChecks "alpn/refuse/selected-unoffered" alpnRefusalOther
      (closeErrorCode .alpnNotNegotiated)
      (serverAcceptEstablished? serverAcceptRes? validClientTp (some h3))
  serverAcceptChecks ++ serverTpRefusalCases ++ clientAcceptChecks
    ++ clientRefusalCases ++ retryAcceptChecks ++ retryRefusalCases
    ++ zeroScidCases ++ alpnEmptyCases ++ alpnRefusalCases
    ++ listedTpAcceptChecks

/-! ## Group 5: handshake-done -/

private def handshakeDoneCases : List CheckCase :=
  let clientScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .application .server .aes128GcmSha256 appSecretServer] :
          Except HandshakeError (List HandshakeEvent)) }
  let clientSt0? := createState? clientConfig clientScript
  let doneRaw? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0
    [Frame.handshakeDone]
  let doneRes? :=
    match clientSt0?, doneRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake clientScript) t1 st (.receiveDatagram bs))
    | _, _ => none
  let doneSt1? := doneRes?.bind resultState?
  let pingRaw? := rawShort (derivedKeys .aes128Gcm appSecretServer) clientScid 0 [Frame.ping]
  let pingRes? :=
    match clientSt0?, pingRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake clientScript) t1 st (.receiveDatagram bs))
    | _, _ => none
  let pingSt1? := pingRes?.bind resultState?
  let serverScript : FakeScript :=
    { startReply :=
        (.ok [secretEvent .application .client .aes128GcmSha256 appSecretClient] :
          Except HandshakeError (List HandshakeEvent)) }
  let serverSt0? := createState? serverConfig serverScript
  let serverDoneRaw? := rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
    [Frame.handshakeDone]
  let serverDoneRes? :=
    match serverSt0?, serverDoneRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake serverScript) t1 st (.receiveDatagram bs))
    | _, _ => none
  let serverPingRaw? := rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
    [Frame.ping]
  let serverPingRes? :=
    match serverSt0?, serverPingRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake serverScript) t1 st (.receiveDatagram bs))
    | _, _ => none
  let serverPingSt1? := serverPingRes?.bind resultState?
  [ checkEq "client/before-session" (some true)
      (clientSt0?.map (fun st => st.session.isSome))
  , checkEq "client/before-confirmed" (some false)
      (fieldOfState? clientSt0? (fun st => st.handshakeConfirmed))
  , checkEq "client/before-key-update" (some false)
      (fieldOfState? clientSt0? (fun st => st.keyUpdate.confirmed))
  , checkEq "client/done-ok" (some true) (doneRes?.map okFlag)
  , checkEq "client/done-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? doneRes?)
  , checkEq "client/done-confirmed" (some true)
      (fieldOfState? doneSt1? (fun st => st.handshakeConfirmed))
  , checkEq "client/done-key-update" (some true)
      (fieldOfState? doneSt1? (fun st => st.keyUpdate.confirmed))
  , checkEq "client/done-status-unchanged" (some Status.handshaking)
      (fieldOfState? doneSt1? (fun st => st.status))
  , checkEq "client/done-status-before" (some Status.handshaking)
      (fieldOfState? clientSt0? (fun st => st.status))
  , checkEq "client/control-ok" (some true) (pingRes?.map okFlag)
  , checkEq "client/control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? pingRes?)
  , checkEq "client/control-confirmed" (some false)
      (fieldOfState? pingSt1? (fun st => st.handshakeConfirmed))
  , checkEq "client/control-key-update" (some false)
      (fieldOfState? pingSt1? (fun st => st.keyUpdate.confirmed))
  , checkEq "server/done-refused" (some .invalidState) (serverDoneRes?.bind errorOfResult)
  , checkEq "server/control-ok" (some true) (serverPingRes?.map okFlag)
  , checkEq "server/control-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? serverPingRes?)
  , checkEq "server/control-status" (some Status.handshaking)
      (fieldOfState? serverPingSt1? (fun st => st.status))
  , checkEq "server/control-confirmed" (some false)
      (fieldOfState? serverPingSt1? (fun st => st.handshakeConfirmed))
  , checkEq "server/control-key-update" (some false)
      (fieldOfState? serverPingSt1? (fun st => st.keyUpdate.confirmed))
  ]

/-! ## Group 6: connection-ids -/

private def localIdsScript : FakeScript := { startReply := .ok [] }

private def issueIdStep? (st? : Option (State FakeSession)) (now : Time) (cid : Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  st?.map (fun st =>
    step testPrimitives (scriptedHandshake localIdsScript) now st
      (.issueConnectionId cid none))

private def applyFrameOn? (st? : Option (State FakeSession)) (frame : Frame) :
    Option (Except ConnectionError (State FakeSession)) :=
  st?.map (fun st => applyReceivedFrame st .application frame)

private def errorOfStateResult (r : Except ConnectionError (State FakeSession)) :
    Option ConnectionError :=
  match r with
  | .ok _ => none
  | .error e => some e

private def handshakeConnectionIdsCases : List CheckCase :=
  let serverIdsCfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 4 (by decide)) } }
  let serverIdsSt0? := createState? serverIdsCfg localIdsScript
  let expectedIssueIds? :=
    serverIdsSt0?.bind (fun st =>
      match ConnectionIds.issue st.localConnectionIds [0x09, 0x0a] (some token16) with
      | .ok (_, ids) => some ids
      | .error _ => none)
  let issueRes? :=
    serverIdsSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t1 st
        (.issueConnectionId [0x09, 0x0a] (some token16)))
  let issueSt1? := issueRes?.bind resultState?
  let dupTokenFirst? :=
    serverIdsSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t1 st
        (.issueConnectionId [0x0b, 0x0c] (some token16)))
  let dupTokenSt? := dupTokenFirst?.bind resultState?
  let dupTokenSecond? :=
    dupTokenSt?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t2 st
        (.issueConnectionId [0x0d, 0x0e] (some token16)))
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
  let local4St0? := createState? local4Cfg localIdsScript
  let local5St0? := createState? local5Cfg localIdsScript
  let local2St0? := createState? local2Cfg localIdsScript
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
    step testPrimitives (scriptedHandshake localIdsScript) t1 st (.retireConnectionId 0))
  let peer2RetireSt? := peer2Retire?.bind resultState?
  let peer2AfterRetireIssue? := issueIdStep? peer2RetireSt? t2 [0x0c]
  let peer2AfterRetireIssueSt? := peer2AfterRetireIssue?.bind resultState?
  let expectedPeer2AfterRetire? := peer2RetireSt?.bind (fun st =>
    match ConnectionIds.issue st.localConnectionIds [0x0c] none with
    | .ok (_, ids) => some ids
    | .error _ => none)
  let limit2Cfg : Config :=
    { serverConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 2 (by decide)) } }
  let limit2St0? := createState? limit2Cfg localIdsScript
  let limitFirst? :=
    limit2St0?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t1 st
        (.issueConnectionId [0x0b] none))
  let limitSt1? := limitFirst?.bind resultState?
  let limitSecond? :=
    limitSt1?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t2 st
        (.issueConnectionId [0x0c] none))
  let expectedRetire? :=
    serverIdsSt0?.bind (fun st =>
      match ConnectionIds.retire st.localConnectionIds 0 with
      | .ok ids => some ids
      | .error _ => none)
  let retireRes? :=
    serverIdsSt0?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t1 st
        (.retireConnectionId 0))
  let retireSt1? := retireRes?.bind resultState?
  let retireSecond? :=
    retireSt1?.map (fun st =>
      step testPrimitives (scriptedHandshake localIdsScript) t2 st
        (.retireConnectionId 0))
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
    | some st, some bs => some (step testPrimitives (scriptedHandshake peerScript) t1 st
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
  let frameSeq2C := Frame.newConnectionId (v 2 (by decide)) (v 0 (by decide)) cidC tokenC
  let peerSeq0Res? := peerStep? peerSt0? 0 [frameSeq0A]
  let peerSeq1St? := peerSeq0Res?.bind resultState?
  let peerSeq0St1? := peerSeq0Res?.bind resultState?
  let peerSeq1Res? := peerStep? peerSeq1St? 1 [frameSeq1B]
  let peerSeq1St1? := peerSeq1Res?.bind resultState?
  let peerSeq2Res? :=
    peerStep? peerSeq1St1? 2
      [Frame.newConnectionId (v 2 (by decide)) (v 2 (by decide)) cidC tokenC]
  let peerSeq2St1? := peerSeq2Res?.bind resultState?
  let peerDupRes? :=
    peerStep? peerSeq1St1? 2
      [Frame.newConnectionId (v 1 (by decide)) (v 0 (by decide)) cidB tokenB]
  let peerLimitCfg : Config :=
    { clientConfig with
        localTransportParameters :=
          { activeConnectionIdLimit := some (v 2 (by decide)) } }
  let peerLimitSt0? := createState? peerLimitCfg peerScript
  let peerLimitSeq0Res? := peerStep? peerLimitSt0? 0 [frameSeq0A]
  let peerLimitSt1? := peerLimitSeq0Res?.bind resultState?
  let peerLimitSeq1Res? := peerStep? peerLimitSt1? 1 [frameSeq1B]
  let peerLimitSt2? := peerLimitSeq1Res?.bind resultState?
  let peerLimitRefuse? := peerStep? peerLimitSt2? 2
    [Frame.newConnectionId (v 2 (by decide)) (v 0 (by decide)) cidC tokenC]
  let peerLimitAccept? := peerStep? peerLimitSt2? 2
    [Frame.newConnectionId (v 2 (by decide)) (v 1 (by decide)) cidC tokenC]
  let peerLimitAcceptSt? := peerLimitAccept?.bind resultState?
  let peerLimitLowestActive? :=
    fieldOfState? peerLimitAcceptSt? (fun st =>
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
  let peerHigh2? := peerStep? peerHighSt2? 2 [frameSeq2C]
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
  let retirePeerSt0? := createState? serverConfig serverRetireScript
  let peerRetireRaw? := rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
    [Frame.retireConnectionId (v 0 (by decide))]
  let peerRetireRes? :=
    match retirePeerSt0?, peerRetireRaw? with
    | some st, some bs =>
        some (step testPrimitives (scriptedHandshake serverRetireScript) t1 st
          (.receiveDatagram bs))
    | _, _ => none
  let peerRetireSt1? := peerRetireRes?.bind resultState?
  let expectedPeerRetire? :=
    retirePeerSt0?.bind (fun st =>
      match ConnectionIds.retire st.localConnectionIds 0 with
      | .ok ids => some ids
      | .error _ => none)
  let retirePeerExtraSt0? :=
    (createState? serverConfig serverRetireScript).bind (fun st =>
      match ConnectionIds.issue st.localConnectionIds [0x0b, 0x0c] none with
      | .ok (_, ids) => some { st with localConnectionIds := ids }
      | .error _ => none)
  let retirePeerExtraSt1? :=
    match retirePeerExtraSt0? with
    | some st =>
        match rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
            [Frame.retireConnectionId (v 0 (by decide))] with
        | some bs =>
            resultState? (step testPrimitives (scriptedHandshake serverRetireScript) t1 st
              (.receiveDatagram bs))
        | none => none
    | none => none
  let peerRetireSecond? :=
    match retirePeerExtraSt1? with
    | some st =>
        match rawShort (derivedKeys .aes128Gcm appSecretClient) [0x0b, 0x0c] 1
            [Frame.retireConnectionId (v 0 (by decide))] with
        | some bs =>
            some (step testPrimitives (scriptedHandshake serverRetireScript) t2 st
              (.receiveDatagram bs))
        | none => none
    | none => none
  let peerRetireUnknown? :=
    match retirePeerSt0? with
    | some st =>
        match rawShort (derivedKeys .aes128Gcm appSecretClient) serverScid 0
            [Frame.retireConnectionId (v 99 (by decide))] with
        | some bs =>
            some (step testPrimitives (scriptedHandshake serverRetireScript) t1 st
              (.receiveDatagram bs))
        | none => none
    | none => none
  let duplicateCidFrame? := peerStep? peerSeq0St1? 1
    [Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidB tokenB]
  let duplicateSeqTokenFrame? := peerStep? peerSeq0St1? 1
    [Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidA tokenB]
  let duplicateCidNewSeqFrame? := peerStep? peerSeq0St1? 1
    [Frame.newConnectionId (v 1 (by decide)) (v 0 (by decide)) cidA tokenB]
  let duplicateTokenNewSeqFrame? := peerStep? peerSeq0St1? 1
    [Frame.newConnectionId (v 1 (by decide)) (v 0 (by decide)) cidB tokenA]
  let zeroCidRes? := applyFrameOn? peerSt0?
    (Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) [] tokenA)
  let cid21Res? := applyFrameOn? peerSt0?
    (Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cid21 tokenA)
  let token15Res? := applyFrameOn? peerSt0?
    (Frame.newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidA token15)
  [ checkEq "local/issue-ok" (some true) (issueRes?.map okFlag)
  , checkEq "local/issue-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? issueRes?)
  , checkEq "local/issue-manager" expectedIssueIds?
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
      (serverIdsSt0?.map (fun st => st.localConnectionIds.entries.filter
        (fun e => e.sequence == 0)))
      (issueSt1?.map (fun st => st.localConnectionIds.entries.filter
        (fun e => e.sequence == 0)))
  , checkEq "local/refuse/duplicate-cid"
      (some (.connectionId .duplicateConnectionId))
      (serverIdsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localIdsScript) t1 st
          (.issueConnectionId serverScid none))))
  , checkEq "local/refuse/cid-21"
      (some (.connectionId .invalidCidLength))
      (serverIdsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localIdsScript) t1 st
          (.issueConnectionId cid21 none))))
  , checkEq "local/refuse/token-15"
      (some (.connectionId .invalidTokenLength))
      (serverIdsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localIdsScript) t1 st
          (.issueConnectionId [0x0b] (some token15)))))
  , checkEq "local/refuse/duplicate-token"
      (some (.connectionId .duplicateStatelessResetToken))
      (dupTokenSecond?.bind errorOfResult)
  , checkEq "local/refuse/active-limit"
      (some (.connectionId .activeLimitExceeded))
      (limitSecond?.bind errorOfResult)
  , checkEq "local/limit-first-accepted" (some true) (limitFirst?.map okFlag)
  , checkEq "local/issue-control-delivered" (some true)
      (serverIdsSt0?.bind (fun st =>
        match ConnectionIds.issue st.localConnectionIds [0x09, 0x0a] (some token16) with
        | .ok _ => some true
        | .error _ => none))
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
      (match serverIdsSt0?, retireSt1? with
       | some before, some after =>
           ConnectionIds.nextSequence before.localConnectionIds
             == ConnectionIds.nextSequence after.localConnectionIds
       | _, _ => false)
  , checkEq "local/refuse/retire-unknown"
      (some (.connectionId .unknownSequence))
      (serverIdsSt0?.bind (fun st =>
        errorOfResult (step testPrimitives (scriptedHandshake localIdsScript) t1 st
          (.retireConnectionId 99))))
  , checkEq "local/refuse/retire-already"
      (some (.connectionId .alreadyRetired))
      (retireSecond?.bind errorOfResult)
  , checkEq "peer/accept-seq0-ok" (some true) (peerSeq0Res?.map okFlag)
  , checkEq "peer/accept-seq0-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? peerSeq0Res?)
  , checkEq "peer/accept-seq0-table" (some [entry0A])
      (fieldOfState? peerSeq0St1? (fun st => st.peerConnectionIds))
  , checkEq "peer/accept-seq0-active-dcid" (some cidA)
      (fieldOfState? peerSeq0St1? (fun st => st.activeDcid))
  , checkEq "peer/accept-seq1-ok" (some true) (peerSeq1Res?.map okFlag)
  , checkEq "peer/accept-seq1-table" (some [entry0A, entry1B])
      (fieldOfState? peerSeq1St1? (fun st => st.peerConnectionIds))
  , checkEq "peer/accept-seq1-active-dcid-stays" (some cidA)
      (fieldOfState? peerSeq1St1? (fun st => st.activeDcid))
  , checkEq "peer/accept-seq2-ok" (some true) (peerSeq2Res?.map okFlag)
  , checkEq "peer/accept-seq2-table"
      (some [ { entry0A with status := .retired }
            , { entry1B with status := .retired }
            , { sequence := 2, connectionId := cidC, statelessResetToken := some tokenC,
                status := .active } ])
      (fieldOfState? peerSeq2St1? (fun st => st.peerConnectionIds))
  , checkEq "peer/accept-seq2-active-dcid" (some cidC)
      (fieldOfState? peerSeq2St1? (fun st => st.activeDcid))
  , checkEq "peer/idempotent-ok" (some true) (peerDupRes?.map okFlag)
  , checkEq "peer/idempotent-actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? peerDupRes?)
  , checkEq "peer/idempotent-table-unchanged"
      (fieldOfState? peerSeq1St1? (fun st => st.peerConnectionIds))
      (fieldOfState? (peerDupRes?.bind resultState?)
        (fun st => st.peerConnectionIds))
  , checkEq "peer/idempotent-active-dcid-unchanged"
      (fieldOfState? peerSeq1St1? (fun st => st.activeDcid))
      (fieldOfState? (peerDupRes?.bind resultState?) (fun st => st.activeDcid))
  , checkEq "peer/refuse/retire-prior-gt-seq"
      (some .invalidState)
      (peerStep? peerSt0? 0
        [Frame.newConnectionId (v 0 (by decide)) (v 1 (by decide)) cidA tokenA]
        |>.bind errorOfResult)
  , checkEq "peer/refuse/zero-cid"
      (some (.connectionId .invalidCidLength))
      (zeroCidRes?.bind errorOfStateResult)
  , checkEq "peer/refuse/cid-21"
      (some (.connectionId .invalidCidLength))
      (cid21Res?.bind errorOfStateResult)
  , checkEq "peer/refuse/token-15"
      (some (.connectionId .invalidTokenLength))
      (token15Res?.bind errorOfStateResult)
  , checkEq "peer/refuse/duplicate-sequence-conflicting-cid"
      (some (.connectionId .duplicateConnectionId))
      (duplicateCidFrame?.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-sequence-conflicting-token"
      (some (.connectionId .duplicateStatelessResetToken))
      (duplicateSeqTokenFrame?.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-cid-new-sequence"
      (some (.connectionId .duplicateConnectionId))
      (duplicateCidNewSeqFrame?.bind errorOfResult)
  , checkEq "peer/refuse/duplicate-token-new-sequence"
      (some (.connectionId .duplicateStatelessResetToken))
      (duplicateTokenNewSeqFrame?.bind errorOfResult)
  , checkEq "peer/limit/refused"
      (some (.connectionId .activeLimitExceeded))
      (peerLimitRefuse?.bind errorOfResult)
  , checkEq "peer/limit/paired-accepted" (some true) (peerLimitAccept?.map okFlag)
  , checkEq "peer/limit/paired-seq0-retired"
      (some true)
      (fieldOfState? peerLimitAcceptSt? (fun st =>
        st.peerConnectionIds.any (fun e => e.sequence == 0 && e.status == .retired)))
  , checkEq "peer/limit/paired-seq2-active"
      (some true)
      (fieldOfState? peerLimitAcceptSt? (fun st =>
        st.peerConnectionIds.any (fun e => e.sequence == 2 && e.status == .active)))
  , checkEq "peer/limit/paired-active-dcid-lowest"
      peerLimitLowestActive?
      (fieldOfState? peerLimitAcceptSt? (fun st => some st.activeDcid))
  , checkEq "peer/retire/ok" (some true) (peerRetireRes?.map okFlag)
  , checkEq "peer/retire/actions-empty" (some (.ok ([] : List Action)))
      (actionsResultOf? peerRetireRes?)
  , checkEq "peer/retire/is-retired" (some true)
      (fieldOfState? peerRetireSt1? (fun st =>
        ConnectionIds.isRetired st.localConnectionIds 0))
  , checkEq "peer/retire/manager" expectedPeerRetire?
      (fieldOfState? peerRetireSt1? (fun st => st.localConnectionIds))
  , checkEq "peer/retire/active-empty" (some ([] : List ConnectionIdEntry))
      (fieldOfState? peerRetireSt1? (fun st =>
        ConnectionIds.activeEntries st.localConnectionIds))
  , checkEq "peer/refuse/retire-unknown"
      (some (.connectionId .unknownSequence))
      (peerRetireUnknown?.bind errorOfResult)
  , checkEq "peer/refuse/retire-already"
      (some (.connectionId .alreadyRetired))
      (peerRetireSecond?.bind errorOfResult)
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
      (completeLocal2Peer5St?.map (fun st => ConnectionIds.activeCount st.localConnectionIds))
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

/-! ## Group 7: handshake-tls-failures -/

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

private def createTimeError? (script : FakeScript) : Option ConnectionError :=
  errorOfResult (createResult clientConfig script)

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

private def handshakeTlsFailuresCases : List CheckCase :=
  let malformedCause :=
    match decodeTransportParameters [0x00] with
    | .error e => e
    | .ok _ => CodecError.truncated
  let malformedCode := closeErrorCode (.malformedTransportParameters malformedCause)
  let encodedClientTp := tpEncoded? validClientTp
  let acceptEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext serverHello
    , secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
    , HandshakeEvent.complete
        { peerTransportParameters := encodedClientTp
          selectedAlpn := some h3 } ]
  let acceptRes? := serverEventsRun? serverConfig acceptEvents
  let acceptSt? := acceptRes?.bind resultState?
  let acceptOk? :=
    match acceptSt? with
    | some st => some (st.status == .established && st.closeInfo.isNone
        && st.handshakeComplete)
    | none => none
  let acceptChecks :=
    [ checkEq "events/accept/ok" (some true) (acceptRes?.map okFlag)
    , checkEq "events/accept/status" (some Status.established)
        (fieldOfState? acceptSt? (fun st => st.status))
    , checkEq "events/accept/handshake-complete" (some true)
        (fieldOfState? acceptSt? (fun st => st.handshakeComplete))
    , checkEq "events/accept/close-info-none" (some (none : Option CloseInfo))
        (fieldOfState? acceptSt? (fun st => st.closeInfo))
    , checkEq "events/accept/established" (some true) acceptOk?
    ]
  let feedErrorCases :=
    closedChecks "feed-refuse/alert-28" (serverFeedErrorRun? serverConfig (.alert 0x28))
        (closeErrorCode (.handshake (.alert 0x28)))
      ++ [ checkEq "feed-refuse/alert-28/value" (some (some 0x0128))
            (fieldOfResult? (serverFeedErrorRun? serverConfig (.alert 0x28))
              (fun st => st.closeInfo.map (fun c => c.errorCode)))
         , checkEq "feed-refuse/alert-28/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "feed-refuse/alert-70" (serverFeedErrorRun? serverConfig (.alert 0x70))
        (closeErrorCode (.handshake (.alert 0x70)))
      ++ [ checkEq "feed-refuse/alert-70/value" (some (some 0x0170))
            (fieldOfResult? (serverFeedErrorRun? serverConfig (.alert 0x70))
              (fun st => st.closeInfo.map (fun c => c.errorCode)))
         , checkEq "feed-refuse/alert-70/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "feed-refuse/key-update" (serverFeedErrorRun? serverConfig .keyUpdate)
        (closeErrorCode (.handshake .keyUpdate))
      ++ [ checkEq "feed-refuse/key-update/value" (some (some 0x010a))
            (fieldOfResult? (serverFeedErrorRun? serverConfig .keyUpdate)
              (fun st => st.closeInfo.map (fun c => c.errorCode)))
         , checkEq "feed-refuse/key-update/paired-accept" (some true) acceptOk? ]
  let bindingEventCases :=
    closedChecks "events-refuse/early-output"
        (serverEventsRun? serverConfig [HandshakeEvent.output .early [0x01]])
        (closeErrorCode .cryptoInZeroRtt)
      ++ [ checkEq "events-refuse/early-output/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "events-refuse/early-secret"
        (serverEventsRun? serverConfig
          [secretEvent .early .client .aes128GcmSha256 hsSecretClient])
        (closeErrorCode .zeroRttUnsupported)
      ++ [ checkEq "events-refuse/early-secret/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "events-refuse/plaintext-secret"
        (serverEventsRun? serverConfig
          [secretEvent .plaintext .client .aes128GcmSha256 hsSecretClient])
        (closeErrorCode .secretPhaseNotApplicable)
      ++ [ checkEq "events-refuse/plaintext-secret/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "events-refuse/disallowed-suite"
        (serverEventsRun? serverConfig
          [secretEvent .handshake .client .aes256GcmSha384 hsSecretClient])
        (closeErrorCode .cipherSuiteNotAllowed)
      ++ [ checkEq "events-refuse/disallowed-suite/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "events-refuse/missing-tp"
        (serverEventsRun? serverConfig
          [HandshakeEvent.complete
            { peerTransportParameters := none
              selectedAlpn := some h3 }])
        (closeErrorCode .missingTransportParametersExtension)
      ++ [ checkEq "events-refuse/missing-tp/paired-accept" (some true) acceptOk? ]
      ++ closedChecks "events-refuse/malformed-tp"
        (serverEventsRun? serverConfig
          [HandshakeEvent.complete
            { peerTransportParameters := some [0x00]
              selectedAlpn := some h3 }])
        malformedCode
      ++ [ checkEq "events-refuse/malformed-tp/value" (some 0x08) (some malformedCode)
         , checkEq "events-refuse/malformed-tp/paired-accept" (some true) acceptOk? ]
  let acceptStartScript : FakeScript :=
    { startReply :=
        (.ok [HandshakeEvent.output .plaintext clientHello] :
          Except HandshakeError (List HandshakeEvent)) }
  let acceptStartRes := createResult clientConfig acceptStartScript
  let createFailureCases :=
    [ checkEq "create-refuse/start-key-update"
        (some (.handshake .keyUpdate))
        (createTimeError? { startReply := .error .keyUpdate })
    , checkEq "create-refuse/start-early-output"
        (some (.tls .cryptoInZeroRtt))
        (createTimeError? { startReply :=
            (.ok [HandshakeEvent.output .early [0x01]] :
              Except HandshakeError (List HandshakeEvent)) })
    , checkEq "create-refuse/start-plaintext-secret"
        (some (.tls .secretPhaseNotApplicable))
        (createTimeError? { startReply :=
            (.ok [secretEvent .plaintext .client .aes128GcmSha256 hsSecretClient] :
              Except HandshakeError (List HandshakeEvent)) })
    , checkEq "create-refuse/start-disallowed-suite"
        (some (.tls .cipherSuiteNotAllowed))
        (createTimeError? { startReply :=
            (.ok [secretEvent .handshake .client .aes256GcmSha384 hsSecretClient] :
              Except HandshakeError (List HandshakeEvent)) })
    , checkEq "create-refuse/drain-alert"
        (some (.tls (.handshake (.alert 0x28))))
        (createTimeError? { startReply := .ok []
                            drainReply := .error (.alert 0x28) })
    , checkEq "create-control/start-ok" (some true) (some (okFlag acceptStartRes))
    , checkEq "create-control/session-started" (some true)
        ((resultState? acceptStartRes).map (fun st => st.session.isSome))
    , checkEq "create-control/datagram-actions" (some true)
        ((resultActions? acceptStartRes).map (fun acts =>
          acts.length == 1 && allSendDatagrams acts))
    ]
  let failAbortRes? := serverFeedErrorAbortRun? serverConfig (.alert 0x28) .keyUpdate
  let failAbortSt? := failAbortRes?.bind resultState?
  let successAbortSt? := (serverFeedErrorRun? serverConfig (.alert 0x28)).bind resultState?
  let failAbortCases :=
    [ checkEq "fail-abort/alert-28/ok" (some true) (failAbortRes?.map okFlag)
    , checkEq "fail-abort/alert-28/status" (some Status.closed)
        (fieldOfState? failAbortSt? (fun st => st.status))
    , checkEq "fail-abort/alert-28/close-info"
        (some (some (transportClose (closeErrorCode (.handshake (.alert 0x28))))))
        (fieldOfState? failAbortSt? (fun st => st.closeInfo))
    , checkEq "fail-abort/alert-28/close-code-value" (some (some 0x0128))
        (fieldOfState? failAbortSt? (fun st => st.closeInfo.map (fun c => c.errorCode)))
    , checkEq "fail-abort/alert-28/source" (some (some CloseSource.transportError))
        (fieldOfState? failAbortSt? (fun st => st.closeInfo.map (fun c => c.source)))
    , checkEq "fail-abort/alert-28/handshake-complete" (some false)
        (fieldOfState? failAbortSt? (fun st => st.handshakeComplete))
    , checkEq "fail-abort/alert-28/actions-empty" (some (.ok ([] : List Action)))
        (actionsResultOf? failAbortRes?)
    , checkEq "fail-abort/alert-28/session-cleared" (some true)
        (failAbortSt?.map (fun st => st.session.isNone))
    , checkEq "fail-abort/alert-28/paired-session-aborted" (some true)
        (successAbortSt?.map (fun st => st.session.map (fun s => s.aborted) == some true))
    , checkEq "fail-abort/alert-28/paired-session-present" (some true)
        (successAbortSt?.map (fun st => st.session.isSome))
    ]
  acceptChecks ++ feedErrorCases ++ bindingEventCases ++ createFailureCases
    ++ failAbortCases

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/handshake-create", cases := handshakeCreateCases }
  , { name := "contract/connection-engine/handshake-exchange", cases := handshakeExchangeCases }
  , { name := "contract/connection-engine/handshake-crypto-reassembly",
      cases := cryptoReassemblyCases }
  , { name := "contract/connection-engine/handshake-tp-alpn", cases := handshakeTpAlpnCases }
  , { name := "contract/connection-engine/handshake-done", cases := handshakeDoneCases }
  , { name := "contract/connection-engine/connection-ids",
      cases := handshakeConnectionIdsCases }
  , { name := "contract/connection-engine/handshake-tls-failures",
      cases := handshakeTlsFailuresCases }
  ]

end Handshake
end ConnectionEngine
end Contracts
end QuicCheck
