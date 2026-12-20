import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine helper checks

Direct public-helper checks for `Quic.Connection.Engine`: empty packet-number space and key-table
construction, Initial key derivation per direction with typed refusal, long and short packet
assembly parsed independently through the delivered wire and protection codecs, protection-sample
padding minima for one- and two-byte packet numbers, frame-sequence encoding and decoding, and
typed datagram and long-header parse refusals beside accepted controls.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine
namespace Packet

open Quic
open QuicCheck
open QuicCheck.TestCrypto
open Quic.Connection.Engine

private def unitHandshake : Handshake Unit :=
  { start := fun _ => .ok ((), [])
    feed := fun _ _ _ => .ok ((), [])
    drain := fun _ => .ok ((), [])
    abort := fun _ => .ok ((), []) }

private def dcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
private def clientScid : Bytes := [0x01, 0x02, 0x03, 0x04]
private def serverScid : Bytes := [0x05, 0x06, 0x07, 0x08]
private def otherScid : Bytes := [0x11, 0x12, 0x13, 0x14]
private def payload : Bytes := [0xde, 0xad, 0xbe]
private def byteA : Bytes := [0x61]
private def byteB : Bytes := [0x62]

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def off0 : Varint := v 0 (by decide)

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

private def assembledBytes? (localScid activeDcid : Bytes) (space : PacketNumberSpace)
    (sendState : PacketSendState) (fullPn : Nat) (largestAcked : Option Nat)
    (frames : List Frame) : Option Bytes :=
  (exceptOk? (assemblePacket testPrimitives localScid activeDcid space sendState
    fullPn largestAcked frames)).map (fun p => p.1)

private def secretBytes (n : Nat) : Bytes :=
  List.replicate 32 (UInt8.ofNat n)

private def derivedKeys (n : Nat) : PacketKeys :=
  let secret := secretBytes n
  (exceptOk? (derivePacketKeys testPrimitives .aes128Gcm secret)).getD
    { algorithm := .aes128Gcm, secret := secret, key := [], iv := [], hpKey := [] }

private def hsKeys : PacketKeys := derivedKeys 0x21
private def appKeys : PacketKeys := derivedKeys 0x5a

private def initialClientKeys : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid .client)

private def initialServerKeys : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid .server)

private def initialSendKeys : PacketKeys :=
  initialClientKeys.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }

private def initialServerSendKeys : PacketKeys :=
  initialServerKeys.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }

private def baseConfig (role : Endpoint) : Config :=
  { role := role
    localTransportParameters := {}
    initialDcid := dcid
    localInitialScid :=
      match role with
      | .client => clientScid
      | .server => serverScid
    originalDcid := dcid }

private def serverState? : Option (State Unit) :=
  match create (baseConfig .server) testPrimitives unitHandshake with
  | .ok (st, _) => some st
  | .error _ => none

private def validatedServerState? : Option (State Unit) :=
  serverState?.map (fun st => { st with peerAddressValidated := true })

private def clientState? : Option (State Unit) :=
  match create (baseConfig .client) testPrimitives unitHandshake with
  | .ok (st, _) => some st
  | .error _ => none

private def stateAssemble? (st? : Option (State Unit)) (space : PacketNumberSpace)
    (frames : List Frame) : Option (State Unit × Bytes) :=
  st?.bind (fun st =>
    match State.assembleDatagram testPrimitives st space frames with
    | .ok p => some p
    | .error _ => none)

private def withHandshakeKeys (st : State Unit) : State Unit :=
  { st with
      keys := st.keys.setAt .handshake
        { send := some (PacketSendState.init hsKeys), receive := some hsKeys } }

private def withOneRttRecv (st : State Unit) : State Unit :=
  { st with keys := st.keys.setAt .oneRtt { receive := some appKeys } }

private def cryptoFrame (offset : Varint) (data : Bytes) : Frame :=
  .crypto offset data

private def encodeFrameList? : List Frame → Option Bytes
  | [] => some []
  | f :: fs =>
      match exceptOk? (encodeFrame f) with
      | none => none
      | some b =>
          match encodeFrameList? fs with
          | none => none
          | some rest => some (b ++ rest)

private def decodeAllFramesAux : Nat → Bytes → Except CodecError (List Frame)
  | 0, bs => if bs = [] then .ok [] else .error .truncated
  | fuel + 1, bs =>
      if bs = [] then .ok []
      else
        match decodeFrame bs with
        | .error e => .error e
        | .ok (f, rest) =>
            match decodeAllFramesAux fuel rest with
            | .error e => .error e
            | .ok fs => .ok (f :: fs)

private def decodeAllFrames? (bs : Bytes) : Option (List Frame) :=
  exceptOk? (decodeAllFramesAux (bs.length + 1) bs)

private structure ParsedLong where
  header : LongHeader
  fullPn : Nat
  plaintext : Bytes
  rest : Bytes
  deriving Repr, DecidableEq, BEq

private structure ParsedShort where
  header : ShortHeader
  fullPn : Nat
  plaintext : Bytes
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
                  some { header := h, fullPn := fullPn, plaintext := plaintext, rest := rest }

private def parseShort? (prim : CryptoPrimitives) (recvKeys : PacketKeys)
    (dcidLen largest : Nat) (bs : Bytes) : Option ParsedShort :=
  let pnOffset := 1 + dcidLen
  match removeHeaderProtection prim recvKeys pnOffset bs with
  | .error _ => none
  | .ok unmasked =>
      match decodeShortHeader dcidLen unmasked with
      | .error _ => none
      | .ok (h, payloadBytes) =>
          let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
          let headerLen := 1 + dcidLen + h.pnLength
          let aad := unmasked.take headerLen
          match openPayload prim recvKeys fullPn aad payloadBytes with
          | .error _ => none
          | .ok plaintext => some { header := h, fullPn := fullPn, plaintext := plaintext }

private def decodedError (st : State Unit) (bs : Bytes) : Option ConnectionError :=
  match decodeDatagram testPrimitives st bs with
  | .error e => some e
  | .ok _ => none

private def decodedPackets? (st : State Unit) (bs : Bytes) : Option (List DecodedPacket) :=
  exceptOk? (decodeDatagram testPrimitives st bs)

private def decodeErrorOf (st? : Option (State Unit)) (bs : Bytes) : Option ConnectionError :=
  match st? with
  | some st =>
      match decodeDatagram testPrimitives st bs with
      | .error e => some e
      | .ok _ => none
  | none => none

private def decodedPacketsFrom? (st? : Option (State Unit)) (bs : Bytes) :
    Option (List DecodedPacket) :=
  st?.bind (fun st => decodedPackets? st bs)

private def spaceChecks (tag : String) (space : PacketNumberSpace)
    (maxDatagramSize maxAckDelay ackDelayExponent : Nat) : List CheckCase :=
  let s := PacketSpace.empty space maxDatagramSize maxAckDelay ackDelayExponent
  [ checkEq s!"{tag}/space" space s.space
  , checkEq s!"{tag}/next-pn" 0 s.nextPacketNumber
  , checkEq s!"{tag}/sent-frames" ([] : List SentPacketFrames) s.sentFrames
  , checkEq s!"{tag}/discarded" false s.discarded
  , checkEq s!"{tag}/crypto-send-offset" 0 s.cryptoSendOffset
  , checkEq s!"{tag}/ack-exponent" ackDelayExponent s.ack.ackDelayExponent
  , checkEq s!"{tag}/ack-largest" (none : Option Nat) s.ack.largestReceived
  , checkEq s!"{tag}/crypto-contiguous" 0 s.cryptoRecv.contiguous
  , checkEq s!"{tag}/recovery"
      (RecoveryState.initial maxDatagramSize maxAckDelay ackDelayExponent) s.recovery
  ]

/-- Empty packet-number spaces carry the supplied space tag, zero counters, empty ACK ranges
with the supplied delay exponent, the matching initial recovery state, and empty CRYPTO
reassembly; key tables start empty; Initial key installation binds both directions to the key
schedule and refuses an oversized connection ID beside valid controls. -/
def spaceKeysCases : List CheckCase :=
  let maxDatagramSize := 1200
  let maxAckDelay := 25_000_000
  let ackExp := 3
  let clientKt := exceptOk? (KeyTable.withInitialKeys testPrimitives dcid .client)
  let serverKt := exceptOk? (KeyTable.withInitialKeys testPrimitives dcid .server)
  let levelEmpty : LevelKeys → Bool := fun lk =>
    lk.send == none && lk.receive == none
      && lk.receiveKeyPhase == false && lk.discarded == false
  let allEmpty (kt : KeyTable) : Bool :=
    levelEmpty kt.initial && levelEmpty kt.zeroRtt
      && levelEmpty kt.handshake && levelEmpty kt.oneRtt
  spaceChecks "initial" .initial maxDatagramSize maxAckDelay ackExp
    ++ spaceChecks "handshake" .handshake maxDatagramSize maxAckDelay ackExp
    ++ spaceChecks "application" .application maxDatagramSize maxAckDelay ackExp
    ++ [ checkEq "space-other-args/ack-exponent" 0
          (PacketSpace.empty .initial 1400 0 0).ack.ackDelayExponent
       , checkEq "space-other-args/recovery"
          (RecoveryState.initial 1400 0 0)
          (PacketSpace.empty .initial 1400 0 0).recovery
       , checkEq "level-keys-empty/send" (none : Option PacketSendState) LevelKeys.empty.send
       , checkEq "level-keys-empty/receive" (none : Option PacketKeys) LevelKeys.empty.receive
       , checkEq "level-keys-empty/receive-key-phase" false LevelKeys.empty.receiveKeyPhase
       , checkEq "level-keys-empty/discarded" false LevelKeys.empty.discarded
       , checkEq "key-table-empty/initial" LevelKeys.empty KeyTable.empty.initial
       , checkEq "key-table-empty/zero-rtt" LevelKeys.empty KeyTable.empty.zeroRtt
       , checkEq "key-table-empty/handshake" LevelKeys.empty KeyTable.empty.handshake
       , checkEq "key-table-empty/one-rtt" LevelKeys.empty KeyTable.empty.oneRtt
       , checkEq "key-table-empty/get-initial" LevelKeys.empty
          (KeyTable.empty.get .initial)
       , checkEq "key-table-empty/get-zero-rtt" LevelKeys.empty
          (KeyTable.empty.get .zeroRtt)
       , checkEq "key-table-empty/get-handshake" LevelKeys.empty
          (KeyTable.empty.get .handshake)
       , checkEq "key-table-empty/get-one-rtt" LevelKeys.empty
          (KeyTable.empty.get .oneRtt)
       , checkEq "key-table-empty/all-levels-empty" true (allEmpty KeyTable.empty)
       , checkEq "with-initial/client-ok" true clientKt.isSome
       , checkEq "with-initial/server-ok" true serverKt.isSome
       , checkEq "with-initial/client-send-keys"
          (initialClientKeys.map (fun k => some (k, false, 0)))
          (clientKt.map (fun kt =>
            kt.initial.send.map (fun s => (s.keys, s.phase, s.encrypted))))
       , checkEq "with-initial/client-receive-keys"
          (initialServerKeys.map some)
          (clientKt.map (fun kt => kt.initial.receive))
       , checkEq "with-initial/server-send-keys"
          (initialServerKeys.map (fun k => some (k, false, 0)))
          (serverKt.map (fun kt =>
            kt.initial.send.map (fun s => (s.keys, s.phase, s.encrypted))))
       , checkEq "with-initial/server-receive-keys"
          (initialClientKeys.map some)
          (serverKt.map (fun kt => kt.initial.receive))
       , checkEq "with-initial/client-other-levels-empty"
          (some (LevelKeys.empty, LevelKeys.empty, LevelKeys.empty))
          (clientKt.map (fun kt => (kt.zeroRtt, kt.handshake, kt.oneRtt)))
       , checkEq "with-initial/server-other-levels-empty"
          (some (LevelKeys.empty, LevelKeys.empty, LevelKeys.empty))
          (serverKt.map (fun kt => (kt.zeroRtt, kt.handshake, kt.oneRtt)))
       , checkEq "with-initial/client-send-differs-server" false
          (initialClientKeys == initialServerKeys)
       , checkEq "with-initial/refuse-dcid-21"
          (.error (.protection (.crypto .invalidCidLength)))
          (KeyTable.withInitialKeys testPrimitives (List.replicate 21 (0 : UInt8)) .client)
       , checkEq "with-initial/refuse-dcid-21-server"
          (.error (.protection (.crypto .invalidCidLength)))
          (KeyTable.withInitialKeys testPrimitives (List.replicate 21 (0 : UInt8)) .server)
       , checkEq "control/with-initial-valid-dcid"
          (initialServerKeys.map some)
          (clientKt.map (fun kt => kt.initial.receive))
       ]

/-- Long and short packet assembly parsed independently through the delivered codecs: header
fields and connection IDs, packet-number width, truncation and reconstruction, plaintext bytes
and frame round-trip, padded lengths at one- and two-byte widths, exact frame-sequence bytes,
and a malformed-frame refusal beside the valid round-trip control. -/
def packetRoundtripCases : List CheckCase :=
  let cryptoData := cryptoFrame off0 payload
  let longFrames : List Frame := [cryptoData]
  let longPlain := encodeFrameList? longFrames
  let pnLen1 := packetNumberLength 7 none
  let initialPacket :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 7 none longFrames
  let initialParsed :=
    match initialPacket with
    | some bs => parseLong? testPrimitives initialSendKeys 0 bs
    | none => none
  let hsPkt :=
    assembledBytes? clientScid dcid .handshake
      (PacketSendState.init hsKeys) 300 none longFrames
  let hsParsed :=
    match hsPkt with
    | some bs => parseLong? testPrimitives hsKeys 0 bs
    | none => none
  let shortFrames : List Frame :=
    [ .ping
    , .stream (v 0 (by decide)) (v 0 (by decide)) false byteA ]
  let shortPlain := encodeFrameList? shortFrames
  let shortPacket :=
    assembledBytes? clientScid serverScid .application
      (PacketSendState.init appKeys) 3 none shortFrames
  let shortParsed :=
    match shortPacket with
    | some bs => parseShort? testPrimitives appKeys serverScid.length 0 bs
    | none => none
  let tagLen := AeadAlgorithm.tagLength initialSendKeys.algorithm
  let stateFrames : List Frame := [cryptoData]
  let statePlain := encodeFrameList? stateFrames
  let clientInitialState := stateAssemble? clientState? .initial stateFrames
  let clientInitialDatagram := clientInitialState.map (fun p => p.2)
  let clientInitialParsed :=
    match clientInitialDatagram, initialClientKeys with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let clientInitialFrames := clientInitialParsed.bind (fun p => decodeAllFrames? p.plaintext)
  let serverInitialState := stateAssemble? validatedServerState? .initial stateFrames
  let serverUnvalidatedResult : Option (Except ConnectionError (State Unit × Bytes)) :=
    serverState?.map (fun st => State.assembleDatagram testPrimitives st .initial stateFrames)
  let serverInitialDatagram := serverInitialState.map (fun p => p.2)
  let serverInitialParsed :=
    match serverInitialDatagram, initialServerKeys with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let serverInitialFrames := serverInitialParsed.bind (fun p => decodeAllFrames? p.plaintext)
  let clientSmallControl :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 0 none stateFrames
  let serverSmallControl :=
    assembledBytes? serverScid dcid .initial
      (PacketSendState.init initialServerSendKeys) 0 none stateFrames
  let minLen1 := 20 - packetNumberLength 0 none - tagLen
  let minLen2 := 20 - packetNumberLength 300 none - tagLen
  let empty1Packet :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 0 none []
  let empty1Parsed :=
    match empty1Packet with
    | some bs => parseLong? testPrimitives initialSendKeys 0 bs
    | none => none
  let ping1Packet :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 0 none [.ping]
  let ping1Parsed :=
    match ping1Packet with
    | some bs => parseLong? testPrimitives initialSendKeys 0 bs
    | none => none
  let empty2Packet :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 300 none []
  let empty2Parsed :=
    match empty2Packet with
    | some bs => parseLong? testPrimitives initialSendKeys 0 bs
    | none => none
  let ping2Packet :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 300 none [.ping]
  let ping2Parsed :=
    match ping2Packet with
    | some bs => parseLong? testPrimitives initialSendKeys 0 bs
    | none => none
  let frameSeq : List Frame := [.padding, .ping, cryptoData]
  let frameSeqBytes : Bytes := [0x00, 0x01, 0x06, 0x00, 0x03, 0xde, 0xad, 0xbe]
  let encodedSeq := encodeFrames frameSeq
  let decodedSeq := decodeFrames frameSeqBytes
  [ checkEq "initial/assembled" true initialPacket.isSome
  , checkEq "initial/plain-encodes" true longPlain.isSome
  , checkEq "initial/header-type" (some .initial)
      (initialParsed.map (fun p => p.header.headerType))
  , checkEq "initial/version" (some 1)
      (initialParsed.map (fun p => p.header.version))
  , checkEq "initial/dcid" (some dcid)
      (initialParsed.map (fun p => p.header.dcid))
  , checkEq "initial/scid" (some clientScid)
      (initialParsed.map (fun p => p.header.scid))
  , checkEq "initial/token" (some ([] : Bytes))
      (initialParsed.map (fun p => p.header.token))
  , checkEq "initial/pn-length" (some pnLen1)
      (initialParsed.map (fun p => p.header.pnLength))
  , checkEq "initial/truncated-pn" (some (encodePacketNumber 7 pnLen1))
      (initialParsed.map (fun p => p.header.packetNumber))
  , checkEq "initial/full-pn"
      (some (decodePacketNumber 0 (encodePacketNumber 7 pnLen1) pnLen1))
      (initialParsed.map (fun p => p.fullPn))
  , checkEq "initial/plaintext" longPlain
      (initialParsed.map (fun p => p.plaintext))
  , checkEq "initial/frames" (some longFrames)
      (initialParsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "initial/payload-length"
      (longPlain.map (fun b => pnLen1 + b.length + tagLen))
      (initialParsed.map (fun p => p.header.payloadLength))
  , checkEq "handshake/assembled" true hsPkt.isSome
  , checkEq "handshake/header-type" (some .handshake)
      (hsParsed.map (fun p => p.header.headerType))
  , checkEq "handshake/pn-length" (some (packetNumberLength 300 none))
      (hsParsed.map (fun p => p.header.pnLength))
  , checkEq "handshake/truncated-pn"
      (some (encodePacketNumber 300 (packetNumberLength 300 none)))
      (hsParsed.map (fun p => p.header.packetNumber))
  , checkEq "handshake/full-pn"
      (some (decodePacketNumber 0
        (encodePacketNumber 300 (packetNumberLength 300 none))
        (packetNumberLength 300 none)))
      (hsParsed.map (fun p => p.fullPn))
  , checkEq "handshake/plaintext" longPlain
      (hsParsed.map (fun p => p.plaintext))
  , checkEq "handshake/payload-length"
      (longPlain.map (fun b => packetNumberLength 300 none + b.length + tagLen))
      (hsParsed.map (fun p => p.header.payloadLength))
  , checkEq "short/assembled" true shortPacket.isSome
  , checkEq "short/plain-encodes" true shortPlain.isSome
  , checkEq "short/dcid" (some serverScid)
      (shortParsed.map (fun p => p.header.dcid))
  , checkEq "short/spin" (some false)
      (shortParsed.map (fun p => p.header.spin))
  , checkEq "short/key-phase" (some false)
      (shortParsed.map (fun p => p.header.keyPhase))
  , checkEq "short/pn-length" (some (packetNumberLength 3 none))
      (shortParsed.map (fun p => p.header.pnLength))
  , checkEq "short/truncated-pn"
      (some (encodePacketNumber 3 (packetNumberLength 3 none)))
      (shortParsed.map (fun p => p.header.packetNumber))
  , checkEq "short/full-pn"
      (some (decodePacketNumber 0
        (encodePacketNumber 3 (packetNumberLength 3 none))
        (packetNumberLength 3 none)))
      (shortParsed.map (fun p => p.fullPn))
  , checkEq "short/plaintext" shortPlain
      (shortParsed.map (fun p => p.plaintext))
  , checkEq "short/frames" (some shortFrames)
      (shortParsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "padding/empty-1-byte-length" (some minLen1)
      (empty1Parsed.map (fun p => p.plaintext.length))
  , checkEq "padding/empty-1-byte-bytes"
      (some (List.replicate minLen1 (0 : UInt8)))
      (empty1Parsed.map (fun p => p.plaintext))
  , checkEq "padding/empty-1-byte-frames"
      (some (List.replicate minLen1 Frame.padding))
      (empty1Parsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "padding/empty-1-byte-full-pn" (some 0)
      (empty1Parsed.map (fun p => p.fullPn))
  , checkEq "padding/ping-1-byte-length" (some minLen1)
      (ping1Parsed.map (fun p => p.plaintext.length))
  , checkEq "padding/ping-1-byte-bytes"
      (some ([0x01] ++ List.replicate (minLen1 - 1) (0 : UInt8)))
      (ping1Parsed.map (fun p => p.plaintext))
  , checkEq "padding/ping-1-byte-frames"
      (some ([Frame.ping] ++ List.replicate (minLen1 - 1) Frame.padding))
      (ping1Parsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "padding/empty-2-byte-length" (some minLen2)
      (empty2Parsed.map (fun p => p.plaintext.length))
  , checkEq "padding/empty-2-byte-bytes"
      (some (List.replicate minLen2 (0 : UInt8)))
      (empty2Parsed.map (fun p => p.plaintext))
  , checkEq "padding/empty-2-byte-pn-width" (some 2)
      (empty2Parsed.map (fun p => p.header.pnLength))
  , checkEq "padding/empty-2-byte-full-pn" (some 300)
      (empty2Parsed.map (fun p => p.fullPn))
  , checkEq "padding/ping-2-byte-length" (some minLen2)
      (ping2Parsed.map (fun p => p.plaintext.length))
  , checkEq "padding/ping-2-byte-bytes"
      (some ([0x01] ++ List.replicate (minLen2 - 1) (0 : UInt8)))
      (ping2Parsed.map (fun p => p.plaintext))
  , checkEq "padding/ping-2-byte-full-pn" (some 300)
      (ping2Parsed.map (fun p => p.fullPn))
  , checkEq "frames/encode-exact" (.ok frameSeqBytes) encodedSeq
  , checkEq "frames/encode-matches-frame-concat" (encodeFrameList? frameSeq)
      (exceptOk? encodedSeq)
  , checkEq "frames/decode-exact" (.ok frameSeq) decodedSeq
  , checkEq "frames/decode-bytes-exact" (some frameSeqBytes)
      (exceptOk? encodedSeq)
  , checkEq "frames/refuse-unknown-type" (.error (.codec .unknownFrameType))
      (decodeFrames [0x3f])
  , checkEq "control/frames-decode-valid" (.ok frameSeq) decodedSeq
  , checkEq "state-initial/client-assembled" true clientInitialState.isSome
  , checkEq "state-initial/client-datagram-length" (some 1200)
      (clientInitialDatagram.map (fun bs => bs.length))
  , checkEq "state-initial/client-header-type" (some .initial)
      (clientInitialParsed.map (fun p => p.header.headerType))
  , checkEq "state-initial/client-version" (some 1)
      (clientInitialParsed.map (fun p => p.header.version))
  , checkEq "state-initial/client-dcid" (some dcid)
      (clientInitialParsed.map (fun p => p.header.dcid))
  , checkEq "state-initial/client-scid" (some clientScid)
      (clientInitialParsed.map (fun p => p.header.scid))
  , checkEq "state-initial/client-token" (some ([] : Bytes))
      (clientInitialParsed.map (fun p => p.header.token))
  , checkEq "state-initial/client-pn-length" (some (packetNumberLength 0 none))
      (clientInitialParsed.map (fun p => p.header.pnLength))
  , checkEq "state-initial/client-full-pn" (some 0)
      (clientInitialParsed.map (fun p => p.fullPn))
  , checkEq "state-initial/client-plaintext-padded" true
      (match statePlain, clientInitialParsed with
       | some enc, some p =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkEq "state-initial/client-frames-padded" true
      (match statePlain, clientInitialParsed with
       | some enc, some p =>
           clientInitialFrames == some (stateFrames ++
             List.replicate (p.plaintext.length - enc.length) Frame.padding)
       | _, _ => false)
  , checkEq "state-initial/client-payload-length" true
      (match clientInitialParsed with
       | some p =>
           p.header.payloadLength ==
             packetNumberLength 0 none + p.plaintext.length + tagLen
       | none => false)
  , checkEq "state-initial/client-rest-empty" (some ([] : Bytes))
      (clientInitialParsed.map (fun p => p.rest))
  , checkEq "state-initial/client-bytes-sent" (some 1200)
      (clientInitialState.map (fun p => p.1.bytesSent))
  , checkEq "state-initial/client-next-pn" (some 1)
      (clientInitialState.map (fun p => p.1.initialSpace.nextPacketNumber))
  , checkEq "state-initial/client-small-control-under-1200" (some true)
      (clientSmallControl.map (fun bs => decide (bs.length < 1200)))
  , checkEq "state-initial/server-assembled" true serverInitialState.isSome
  , checkEq "state-initial/server-datagram-length" (some 1200)
      (serverInitialDatagram.map (fun bs => bs.length))
  , checkEq "state-initial/server-header-type" (some .initial)
      (serverInitialParsed.map (fun p => p.header.headerType))
  , checkEq "state-initial/server-version" (some 1)
      (serverInitialParsed.map (fun p => p.header.version))
  , checkEq "state-initial/server-dcid" (some dcid)
      (serverInitialParsed.map (fun p => p.header.dcid))
  , checkEq "state-initial/server-scid" (some serverScid)
      (serverInitialParsed.map (fun p => p.header.scid))
  , checkEq "state-initial/server-token" (some ([] : Bytes))
      (serverInitialParsed.map (fun p => p.header.token))
  , checkEq "state-initial/server-pn-length" (some (packetNumberLength 0 none))
      (serverInitialParsed.map (fun p => p.header.pnLength))
  , checkEq "state-initial/server-full-pn" (some 0)
      (serverInitialParsed.map (fun p => p.fullPn))
  , checkEq "state-initial/server-plaintext-padded" true
      (match statePlain, serverInitialParsed with
       | some enc, some p =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkEq "state-initial/server-frames-padded" true
      (match statePlain, serverInitialParsed with
       | some enc, some p =>
           serverInitialFrames == some (stateFrames ++
             List.replicate (p.plaintext.length - enc.length) Frame.padding)
       | _, _ => false)
  , checkEq "state-initial/server-payload-length" true
      (match serverInitialParsed with
       | some p =>
           p.header.payloadLength ==
             packetNumberLength 0 none + p.plaintext.length + tagLen
       | none => false)
  , checkEq "state-initial/server-rest-empty" (some ([] : Bytes))
      (serverInitialParsed.map (fun p => p.rest))
  , checkEq "state-initial/server-bytes-sent" (some 1200)
      (serverInitialState.map (fun p => p.1.bytesSent))
  , checkEq "state-initial/server-next-pn" (some 1)
      (serverInitialState.map (fun p => p.1.initialSpace.nextPacketNumber))
  , checkEq "state-initial/server-small-control-under-1200" (some true)
      (serverSmallControl.map (fun bs => decide (bs.length < 1200)))
  , checkEq "state-initial/server-unvalidated-refused" (some (.error .invalidState))
      serverUnvalidatedResult
  ]

/-- Typed decode refusals for protected long headers and datagrams: empty and truncated wire
input, fixed bit and unsupported version, 0-RTT unsupported type and truncated Retry long
header, unknown short-header connection IDs, and a local short-header connection ID without
1-RTT receive keys, each paired with accepted controls in the same group. -/
def decodeRefusalCases : List CheckCase :=
  let cryptoData := cryptoFrame off0 payload
  let validInitial :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init initialSendKeys) 0 none [cryptoData]
  let shortPacket :=
    assembledBytes? clientScid serverScid .application
      (PacketSendState.init appKeys) 3 none [.ping]
  let shortKnown := [0x40] ++ serverScid ++ List.replicate 16 (0 : UInt8)
  let shortUnknown := [0x40] ++ otherScid ++ List.replicate 16 (0 : UInt8)
  let serverWithRtt := serverState?.map withOneRttRecv
  [ checkEq "empty/parse-long" (.error .truncated) (parseProtectedLong [])
  , checkEq "empty/datagram-zero-packets" (some ([] : List DecodedPacket))
      (decodedPacketsFrom? serverState? [])
  , checkEq "fixed-bit/parse-long" (.error .invalidFixedBit)
      (parseProtectedLong [0x80, 0x00, 0x00, 0x00, 0x01])
  , checkEq "fixed-bit/datagram" (some (.codec .invalidFixedBit))
      (decodeErrorOf serverState? [0x80, 0x00, 0x00, 0x00, 0x01])
  , checkEq "version/parse-long" (.error .unsupportedVersion)
      (parseProtectedLong [0xC0, 0x00, 0x00, 0x00, 0x02])
  , checkEq "version/datagram" (some (.codec .unsupportedVersion))
      (decodeErrorOf serverState? [0xC0, 0x00, 0x00, 0x00, 0x02])
  , checkEq "zero-rtt/type-unsupported" (some .unsupportedFeature)
      (decodeErrorOf serverState? [0xD0, 0x00, 0x00, 0x00, 0x01])
  , checkEq "retry/type-unsupported" (some (.codec .truncated))
      (decodeErrorOf serverState? [0xF0, 0x00, 0x00, 0x00, 0x01])
  , checkEq "truncated/long-header" (some (.codec .truncated))
      (decodeErrorOf serverState? [0xC0, 0x00, 0x00])
  , checkEq "truncated/parse-long" (.error .truncated)
      (parseProtectedLong [0xC0, 0x00, 0x00])
  , checkEq "short/unknown-cid" (some (.connectionId .unknownSequence))
      (decodeErrorOf serverState? shortUnknown)
  , checkEq "short/local-cid-no-key" (some .keysUnavailable)
      (decodeErrorOf serverState? shortKnown)
  , checkEq "short/with-key-accepted" (some true)
      (match serverWithRtt, shortPacket with
       | some st, some bs => (decodedPackets? st bs).map (fun ps => ps.length = 1)
       | _, _ => none)
  , checkEq "initial/accepted-summary"
      (some [(.initial, 0, [cryptoData])])
      (match serverState?, validInitial with
       | some st, some bs =>
           (decodedPackets? st bs).map (fun ps =>
             ps.map (fun p => (p.space, p.packetNumber, p.frames)))
       | _, _ => none)
  , checkEq "control/parse-long-valid" true
      (match validInitial with
       | some bs => (parseLong? testPrimitives initialSendKeys 0 bs).isSome
       | none => false)
  ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/space-keys", cases := spaceKeysCases }
  , { name := "vector/connection-engine/packet-roundtrip", cases := packetRoundtripCases }
  , { name := "vector/connection-engine/decode-refusals", cases := decodeRefusalCases }
  ]

end Packet
end ConnectionEngine
end Vectors
end QuicCheck
