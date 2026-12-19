import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine exchange wire-accounting and delivery-script checks

Direct public-API checks for `Quic.Connection.Engine` scripted exchanges: an explicit-time
engine client and server exchange with independently parsed wire packets, packet-number,
sent-frame, recovery-entry, byte-accounting, and replay-determinism relations, plus targeted
duplicate, reorder, delay, loss, and idle-reset delivery transforms over public state copies.
Deterministic cryptographic primitives, scripted pure handshake sessions, and explicit `Time`
constants keep every check pure.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine
namespace Exchange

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

private def clientHello : Bytes := [0x63, 0x68, 0x2d, 0x31]
private def sInit : Bytes := [0x73, 0x69, 0x01]
private def sHs : Bytes := [0x73, 0x68, 0x02]
private def cHs : Bytes := [0x63, 0x68, 0x05]
private def clientPayload : Bytes := [0x63, 0x31, 0x01, 0x02]
private def serverPayload : Bytes := [0x73, 0x31, 0x03, 0x04]
private def chunkA : Bytes := [0x61, 0x62]
private def chunkB : Bytes := [0x63]
private def chunkC : Bytes := [0x64]
private def chunkD : Bytes := [0x65]

private def sid0 : StreamId := ⟨0, by decide⟩
private def sid1 : StreamId := ⟨1, by decide⟩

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

/-! ## Loop configuration and scripts -/

private def tpFor (scid : Bytes) (odcid : Option Bytes) (idleMs : Nat) :
    TransportParameters :=
  { initialSourceConnectionId := some scid
    originalDestinationConnectionId := odcid
    maxIdleTimeout := some (vn idleMs)
    initialMaxData := some (v 65536 (by decide))
    initialMaxStreamDataBidiLocal := some (v 65536 (by decide))
    initialMaxStreamDataBidiRemote := some (v 65536 (by decide))
    initialMaxStreamDataUni := some (v 65536 (by decide))
    initialMaxStreamsBidi := some (v 4 (by decide))
    initialMaxStreamsUni := some (v 4 (by decide)) }

private def loopClientTp : TransportParameters := tpFor clientScid none 3000
private def loopServerTp : TransportParameters := tpFor serverScid (some dcid) 2000
private def loopClientConfig : Config :=
  { role := .client
    localTransportParameters := loopClientTp
    initialDcid := dcid
    localInitialScid := clientScid
    originalDcid := dcid
    alpnProtocols := [h3] }
private def loopServerConfig : Config :=
  { role := .server
    localTransportParameters := loopServerTp
    initialDcid := dcid
    localInitialScid := serverScid
    originalDcid := dcid
    alpnProtocols := [h3] }
private def loopIdleNs : Time := 2_000_000_000

private def encodeTp? (tp : TransportParameters) : Option Bytes :=
  match encodeTransportParameters tp with
  | .ok bytes => some bytes
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) : HandshakeEvent :=
  HandshakeEvent.complete
    { peerTransportParameters := encodeTp? peerTp
      selectedAlpn := some h3 }

private def loopClientScript : FakeScript :=
  { startReply := .ok [HandshakeEvent.output .plaintext clientHello]
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient ]
      , .ok
          [ secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , HandshakeEvent.output .handshake cHs
          , completeEvent loopServerTp ] ] }

private def loopServerScript : FakeScript :=
  { startReply := .ok []
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
          , HandshakeEvent.output .plaintext sInit
          , HandshakeEvent.output .handshake sHs ]
      , .ok
          [ secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , completeEvent loopClientTp ] ] }

/-! ## Helpers -/

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok value => some value
  | .error _ => none

private def sendDatagrams (actions : List Action) : List Bytes :=
  actions.filterMap fun
    | .sendDatagram d => some d
    | _ => none

private def nth? {α : Type} (xs : List α) (n : Nat) : Option α :=
  match n, xs with
  | 0, x :: _ => some x
  | n + 1, _ :: rest => nth? rest n
  | _, [] => none

private def frameAckEliciting : Frame → Bool
  | .padding => false
  | .ack _ _ _ _ => false
  | .ackEcn _ _ _ _ _ _ _ => false
  | .connectionClose _ _ _ => false
  | .connectionCloseApp _ _ => false
  | _ => true

private def frameRetransmittable : Frame → Bool
  | .padding => false
  | .ack _ _ _ _ => false
  | .ackEcn _ _ _ _ _ _ _ => false
  | _ => true

private def ackContains (ack : AckRanges) (pn : Nat) : Bool :=
  ack.ranges.any (fun r => decide (r.low ≤ pn && pn ≤ r.high))

private def streamAcceptedOf : List Action → Option StreamId
  | [] => none
  | .streamAccepted sid :: _ => some sid
  | _ :: rest => streamAcceptedOf rest

private def streamDataActionOf : List Action → Option (StreamId × Bytes × Bool)
  | [] => none
  | .streamData sid data fin :: _ => some (sid, data, fin)
  | _ :: rest => streamDataActionOf rest

private def idleDeadlineRelation (st : State FakeSession) (timeout : Time) : Bool :=
  st.idleDeadline == some (st.lastActivity + timeout)

private def entryRecvStats (st : State FakeSession) (sid : StreamId) :
    Option (Nat × Nat × Nat × Option Nat) :=
  match st.streams.findEntry sid with
  | none => none
  | some e => some (e.recv.contiguous, e.recv.stream.highestOffset, e.readOffset, e.finalSize)

/-! ## Wire codecs and emitted-packet parsing -/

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

private def derivedKeys? (secret : Bytes) : Option PacketKeys :=
  exceptOk? (derivePacketKeys testPrimitives .aes128Gcm secret)

private def derivedKeys (secret : Bytes) : PacketKeys :=
  (derivedKeys? secret).getD dummyKeys

private def initialKeys? (dir : Direction) : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid dir)

private def initialClientKeys : PacketKeys := (initialKeys? .client).getD dummyKeys
private def initialServerKeys : PacketKeys := (initialKeys? .server).getD dummyKeys

private def hsKeysClient : PacketKeys := derivedKeys hsSecretClient
private def hsKeysServer : PacketKeys := derivedKeys hsSecretServer
private def appKeysClient : PacketKeys := derivedKeys appSecretClient
private def appKeysServer : PacketKeys := derivedKeys appSecretServer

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

private structure EmittedPacket where
  bytes : Bytes
  space : PacketNumberSpace
  headerType : Option LongHeaderType
  dcid : Bytes
  scid : Option Bytes
  fullPn : Nat
  plaintext : Bytes
  frames : List Frame
  deriving Repr

private def emittedDirectionKeys (fromClient : Bool) (level : EncryptionLevel) :
    Option PacketKeys :=
  match level with
  | .initial => some (if fromClient then initialClientKeys else initialServerKeys)
  | .handshake => some (if fromClient then hsKeysClient else hsKeysServer)
  | .oneRtt => some (if fromClient then appKeysClient else appKeysServer)
  | .zeroRtt => none

private def parseEmitted (fromClient : Bool) (bytes : Bytes) : Option EmittedPacket :=
  match bytes with
  | [] => none
  | b0 :: _ =>
      if (b0.toNat / 128) % 2 == 1 then
        let typeBits := (b0.toNat / 16) % 4
        let level? : Option EncryptionLevel :=
          if typeBits == 0 then some .initial
          else if typeBits == 2 then some .handshake
          else none
        match level?, level? with
        | some level, some _ =>
            match emittedDirectionKeys fromClient level with
            | none => none
            | some keys =>
                match parseLong? testPrimitives keys 0 bytes with
                | none => none
                | some parsed =>
                    if parsed.rest != [] then none
                    else
                      match parsed.header.headerType with
                      | .initial =>
                          some { bytes := bytes
                                 space := .initial
                                 headerType := some .initial
                                 dcid := parsed.header.dcid
                                 scid := some parsed.header.scid
                                 fullPn := parsed.fullPn
                                 plaintext := parsed.plaintext
                                 frames := parsed.frames }
                      | .handshake =>
                          some { bytes := bytes
                                 space := .handshake
                                 headerType := some .handshake
                                 dcid := parsed.header.dcid
                                 scid := some parsed.header.scid
                                 fullPn := parsed.fullPn
                                 plaintext := parsed.plaintext
                                 frames := parsed.frames }
                      | _ => none
        | _, _ => none
      else
        let keys := if fromClient then appKeysClient else appKeysServer
        let dcidLen := if fromClient then serverScid.length else clientScid.length
        match parseShort? testPrimitives keys dcidLen 0 bytes with
        | none => none
        | some parsed =>
            some { bytes := bytes
                   space := .application
                   headerType := none
                   dcid := parsed.header.dcid
                   scid := none
                   fullPn := parsed.fullPn
                   plaintext := parsed.plaintext
                   frames := parsed.frames }

private def parsedActionDatagrams (fromClient : Bool) (actions : List Action) :
    List (Bytes × Option EmittedPacket) :=
  (sendDatagrams actions).map (fun bytes => (bytes, parseEmitted fromClient bytes))

/-! ## Explicit-time exchange driver -/

private structure Pending where
  deliverAt : Time
  toClient : Bool
  bytes : Bytes
  deriving Repr, DecidableEq, BEq

private structure TraceEntry where
  now : Time
  event : Event
  before : State FakeSession
  after : State FakeSession
  actions : List Action
  deriving Repr

private structure LoopWorld where
  client : State FakeSession
  server : State FakeSession
  queue : List Pending := []
  clock : Time := 0
  clientStates : List (State FakeSession) := []
  serverStates : List (State FakeSession) := []
  clientActions : List (List Action) := []
  serverActions : List (List Action) := []
  createClientActions : List Action := []
  createServerActions : List Action := []
  clientTrace : List TraceEntry := []
  serverTrace : List TraceEntry := []
  deriving Repr

private def enqueueFrom (fromClient : Bool) (now : Time) (actions : List Action)
    (queue : List Pending) : List Pending :=
  actions.foldl (fun acc act =>
    match act with
    | .sendDatagram bytes =>
        acc ++ [{ deliverAt := now + 1_000_000
                  toClient := !fromClient
                  bytes := bytes }]
    | _ => acc) queue

private def deliverPending (p : Pending) (w : LoopWorld) : Option LoopWorld :=
  if p.toClient then
    match step testPrimitives (scriptedHandshake loopClientScript) p.deliverAt w.client
        (.receiveDatagram p.bytes) with
    | .error _ => none
    | .ok (st, acts) =>
        some { w with
                client := st
                queue := enqueueFrom true p.deliverAt acts w.queue
                clock := max w.clock p.deliverAt
                clientStates := st :: w.clientStates
                clientActions := acts :: w.clientActions
                clientTrace :=
                  { now := p.deliverAt
                    event := .receiveDatagram p.bytes
                    before := w.client
                    after := st
                    actions := acts } :: w.clientTrace }
  else
    match step testPrimitives (scriptedHandshake loopServerScript) p.deliverAt w.server
        (.receiveDatagram p.bytes) with
    | .error _ => none
    | .ok (st, acts) =>
        some { w with
                server := st
                queue := enqueueFrom false p.deliverAt acts w.queue
                clock := max w.clock p.deliverAt
                serverStates := st :: w.serverStates
                serverActions := acts :: w.serverActions
                serverTrace :=
                  { now := p.deliverAt
                    event := .receiveDatagram p.bytes
                    before := w.server
                    after := st
                    actions := acts } :: w.serverTrace }

private def drainFuel (fuel : Nat) (w : LoopWorld) : Option LoopWorld :=
  match fuel with
  | 0 => if w.queue.isEmpty then some w else none
  | fuel + 1 =>
      match w.queue with
      | [] => some w
      | p :: rest =>
          match deliverPending p { w with queue := rest } with
          | some w' => drainFuel fuel w'
          | none => none

private def drainExactly (count : Nat) (w : LoopWorld) : Option LoopWorld :=
  match count with
  | 0 => some w
  | count + 1 =>
      match w.queue with
      | [] => none
      | p :: rest =>
          match deliverPending p { w with queue := rest } with
          | some w' => drainExactly count w'
          | none => none

private def takeFirstPending (w : LoopWorld) : Option (Pending × LoopWorld) :=
  match w.queue with
  | [] => none
  | p :: rest => some (p, { w with queue := rest })

private def extractPending (pred : Pending → Bool) (q : List Pending) :
    Option (Pending × List Pending) :=
  match q with
  | [] => none
  | p :: rest =>
      if pred p then some (p, rest)
      else
        match extractPending pred rest with
        | none => none
        | some (p', remaining) => some (p', p :: remaining)

private def takeMatchingPending (pred : Pending → Bool) (w : LoopWorld) :
    Option (Pending × LoopWorld) :=
  match extractPending pred w.queue with
  | none => none
  | some (p, rest) => some (p, { w with queue := rest })

private def clientEvent (now : Time) (ev : Event) (w : LoopWorld) :
    Option (LoopWorld × List Action) :=
  match step testPrimitives (scriptedHandshake loopClientScript) now w.client ev with
  | .error _ => none
  | .ok (st, acts) =>
      some ({ w with
                client := st
                queue := enqueueFrom true now acts w.queue
                clock := max w.clock now
                clientStates := st :: w.clientStates
                clientActions := acts :: w.clientActions
                clientTrace :=
                  { now := now
                    event := ev
                    before := w.client
                    after := st
                    actions := acts } :: w.clientTrace }, acts)

private def serverEvent (now : Time) (ev : Event) (w : LoopWorld) :
    Option (LoopWorld × List Action) :=
  match step testPrimitives (scriptedHandshake loopServerScript) now w.server ev with
  | .error _ => none
  | .ok (st, acts) =>
      some ({ w with
                server := st
                queue := enqueueFrom false now acts w.queue
                clock := max w.clock now
                serverStates := st :: w.serverStates
                serverActions := acts :: w.serverActions
                serverTrace :=
                  { now := now
                    event := ev
                    before := w.server
                    after := st
                    actions := acts } :: w.serverTrace }, acts)

private def initLoop : Option LoopWorld :=
  match create loopClientConfig testPrimitives (scriptedHandshake loopClientScript) with
  | .error _ => none
  | .ok (c0, cActs) =>
      match create loopServerConfig testPrimitives (scriptedHandshake loopServerScript) with
      | .error _ => none
      | .ok (s0, sActs) =>
          let q0 := enqueueFrom true 0 cActs []
          let q1 := enqueueFrom false 0 sActs q0
          some { client := c0
                 server := s0
                 queue := q1
                 clock := 0
                 clientStates := [c0]
                 serverStates := [s0]
                 clientActions := [cActs]
                 serverActions := [sActs]
                 createClientActions := cActs
                 createServerActions := sActs
                 clientTrace := []
                 serverTrace := [] }

private def runCleanStreams (w : LoopWorld) : Option LoopWorld := do
  let (w1, _) ← clientEvent (w.clock + 1_000_000) (.openStream .bidi) w
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 clientPayload false) w1
  let w3 ← drainFuel 300 w2
  let (w4, _) ← serverEvent (w3.clock + 1_000_000) .acceptStream w3
  let (w5, _) ← serverEvent (w4.clock + 1_000_000) (.readStream sid0 64) w4
  let (w6, _) ← serverEvent (w5.clock + 1_000_000) (.openStream .bidi) w5
  let (w7, _) ← serverEvent (w6.clock + 1_000_000)
    (.writeStream sid1 serverPayload false) w6
  let w8 ← drainFuel 300 w7
  let (w9, _) ← clientEvent (w8.clock + 1_000_000) .acceptStream w8
  let (w10, _) ← clientEvent (w9.clock + 1_000_000) (.readStream sid1 64) w9
  drainFuel 300 w10

private def cleanExchange : Option LoopWorld := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  runCleanStreams wHs

/-! ## Wire-accounting relations -/

private def traceOf (fromClient : Bool) (w : LoopWorld) : List TraceEntry :=
  if fromClient then w.clientTrace.reverse else w.serverTrace.reverse

private def stateOfEndpoint (fromClient : Bool) (w : LoopWorld) : State FakeSession :=
  if fromClient then w.client else w.server

private def emittedPacketsOf (fromClient : Bool) (w : LoopWorld) :
    List (Time × Bytes × Option EmittedPacket) :=
  let createActs := if fromClient then w.createClientActions else w.createServerActions
  let createEmitted :=
    (sendDatagrams createActs).map (fun bytes =>
      ((0 : Time), bytes, parseEmitted fromClient bytes))
  createEmitted ++ (traceOf fromClient w).flatMap (fun e =>
    (sendDatagrams e.actions).map (fun bytes => (e.now, bytes, parseEmitted fromClient bytes)))

private def packetAccountingOk (fromClient : Bool) (e : TraceEntry) (bytes : Bytes) :
    Bool :=
  match parseEmitted fromClient bytes with
  | none => false
  | some p =>
      let sp := e.after.packetSpace p.space
      let localScid := if fromClient then clientScid else serverScid
      let headerOk :=
        match p.headerType with
        | some .initial => p.scid == some localScid
        | some .handshake => p.scid == some localScid
        | none => p.dcid.length == (if fromClient then serverScid.length else clientScid.length)
        | _ => false
      let retransmittable := p.frames.any frameRetransmittable
      let sentFrameOk :=
        match sp.sentFrames.find? (fun sf => sf.packetNumber == p.fullPn) with
        | some sf => paddingFramesOk p.frames p.plaintext sf.frames
        | none => !retransmittable
      let ackEliciting := p.frames.any frameAckEliciting
      let recSentOk :=
        match sp.recovery.sent.find? (fun sent => sent.packetNumber == p.fullPn) with
        | some sent =>
            sent.sentAt == e.now && sent.size == bytes.length
              && sent.ackEliciting == ackEliciting
        | none => !ackEliciting
      let hasAck := p.frames.any (fun f => match f with | .ack _ _ _ _ => true | _ => false)
      let ackOk :=
        if hasAck then ackFramesMatch? e.after p.space e.now p.plaintext p.frames else true
      headerOk && sentFrameOk && recSentOk && ackOk

private def traceAccountingOk (fromClient : Bool) (w : LoopWorld) : Bool :=
  let trace := traceOf fromClient w
  trace.all (fun e =>
    decide (State.WellFormed e.before) && decide (State.WellFormed e.after)
      && (match e.event with
          | .receiveDatagram bytes => e.after.bytesReceived == e.before.bytesReceived + bytes.length
          | _ => e.after.bytesReceived == e.before.bytesReceived)
      && e.after.bytesSent == e.before.bytesSent +
          (sendDatagrams e.actions).foldl (fun acc bytes => acc + bytes.length) 0
      && (sendDatagrams e.actions).all (packetAccountingOk fromClient e)
      && (!fromClient → e.before.peerAddressValidated
          || decide (e.before.bytesSent ≤ 3 * e.before.bytesReceived))
      && (!fromClient → e.after.peerAddressValidated
          || decide (e.after.bytesSent ≤ 3 * e.after.bytesReceived)))

private def receivedSum (trace : List TraceEntry) : Nat :=
  trace.foldl (fun acc e =>
    match e.event with
    | .receiveDatagram bytes => acc + bytes.length
    | _ => acc) 0

private def sentSum (trace : List TraceEntry) : Nat :=
  trace.foldl (fun acc e =>
    acc + (sendDatagrams e.actions).foldl (fun a bytes => a + bytes.length) 0) 0

private def createSentSum (fromClient : Bool) (w : LoopWorld) : Nat :=
  let acts := if fromClient then w.createClientActions else w.createServerActions
  (sendDatagrams acts).foldl (fun acc bytes => acc + bytes.length) 0

private def createAccountingOk (fromClient : Bool) (w : LoopWorld) : Bool :=
  let states := if fromClient then w.clientStates.reverse else w.serverStates.reverse
  match states.head? with
  | none => false
  | some st =>
      let acts := if fromClient then w.createClientActions else w.createServerActions
      let e : TraceEntry :=
        { now := 0, event := .timerExpired, before := st, after := st, actions := acts }
      st.bytesSent == createSentSum fromClient w
        && (sendDatagrams acts).all (packetAccountingOk fromClient e)

private def emittedPns (fromClient : Bool) (w : LoopWorld)
    (space : PacketNumberSpace) : List Nat :=
  (emittedPacketsOf fromClient w).filterMap (fun entry =>
    match entry.2.2 with
    | some p => if p.space == space then some p.fullPn else none
    | none => none)

private def pnRangeExact (pns : List Nat) (next : Nat) : Bool :=
  pns.all (fun pn => decide (pn < next))
    && (List.range next).all (fun pn => (pns.filter (fun q => q == pn)).length == 1)

private def allEmittedParse (fromClient : Bool) (w : LoopWorld) : Bool :=
  (emittedPacketsOf fromClient w).all (fun entry =>
    match entry.2.2 with
    | some _ => true
    | none => false)

private def finalSentFramesOk (fromClient : Bool) (w : LoopWorld) : Bool :=
  let st := stateOfEndpoint fromClient w
  let emitted := emittedPacketsOf fromClient w
  let spaces : List PacketNumberSpace := [.initial, .handshake, .application]
  spaces.all (fun space =>
    let sp := st.packetSpace space
    sp.sentFrames.all (fun sf =>
      emitted.any (fun entry =>
        match entry.2.2 with
        | some p => p.space == space && p.fullPn == sf.packetNumber
            && paddingFramesOk p.frames p.plaintext sf.frames
        | none => false)))

private def finalRecoverySentOk (fromClient : Bool) (w : LoopWorld) : Bool :=
  let st := stateOfEndpoint fromClient w
  let emitted := emittedPacketsOf fromClient w
  let spaces : List PacketNumberSpace := [.initial, .handshake, .application]
  spaces.all (fun space =>
    let sp := st.packetSpace space
    sp.recovery.sent.all (fun sent =>
      emitted.any (fun entry =>
        match entry.2.2 with
        | some p =>
            let bytes := entry.2.1
            p.space == space && p.fullPn == sent.packetNumber
              && sent.sentAt == entry.1
              && sent.size == bytes.length
              && sent.ackEliciting == p.frames.any frameAckEliciting
        | none => false)))

private def handshakeDoneAccountingOk (w : LoopWorld) : Bool :=
  let trace := traceOf false w
  let matching := trace.filter (fun e =>
    (sendDatagrams e.actions).any (fun bytes =>
      match parseEmitted false bytes with
      | some p => p.space == .application && p.fullPn == 0
          && p.frames.any (fun f => f == Frame.handshakeDone)
      | none => false))
  match matching with
  | [e] =>
      let bytes? := (sendDatagrams e.actions).find? (fun bytes =>
        match parseEmitted false bytes with
        | some p => p.frames.any (fun f => f == Frame.handshakeDone)
        | none => false)
      match bytes? with
      | some bytes =>
          e.after.applicationSpace.nextPacketNumber == 1
            && e.after.applicationSpace.sentFrames ==
                [{ packetNumber := 0, frames := [Frame.handshakeDone] }]
            && (match e.after.applicationSpace.recovery.sent.find?
                  (fun p => p.packetNumber == 0) with
                | some sent => sent.sentAt == e.now && sent.ackEliciting
                    && sent.size == bytes.length
                | none => false)
      | none => false
  | _ => false

private def clientReady (st : State FakeSession) : Bool :=
  st.status == .established && st.handshakeComplete && st.handshakeConfirmed
    && st.keyUpdate.confirmed
    && st.peerTransportParameters == some loopServerTp
    && st.selectedAlpn == some h3
    && st.closeInfo.isNone

private def serverReady (st : State FakeSession) : Bool :=
  st.status == .established && st.handshakeComplete && st.handshakeConfirmed
    && st.keyUpdate.confirmed
    && st.peerTransportParameters == some loopClientTp
    && st.selectedAlpn == some h3
    && st.peerAddressValidated
    && st.closeInfo.isNone

private def cleanAccountingOk (w : LoopWorld) : Bool :=
  let ct := traceOf true w
  let stt := traceOf false w
  traceAccountingOk true w && traceAccountingOk false w
    && createAccountingOk true w && createAccountingOk false w
    && allEmittedParse true w && allEmittedParse false w
    && w.client.bytesReceived == receivedSum ct
    && w.server.bytesReceived == receivedSum stt
    && w.client.bytesSent == sentSum ct + createSentSum true w
    && w.server.bytesSent == sentSum stt + createSentSum false w
    && pnRangeExact (emittedPns true w .initial) w.client.initialSpace.nextPacketNumber
    && pnRangeExact (emittedPns true w .handshake) w.client.handshakeSpace.nextPacketNumber
    && pnRangeExact (emittedPns true w .application) w.client.applicationSpace.nextPacketNumber
    && pnRangeExact (emittedPns false w .initial) w.server.initialSpace.nextPacketNumber
    && pnRangeExact (emittedPns false w .handshake) w.server.handshakeSpace.nextPacketNumber
    && pnRangeExact (emittedPns false w .application)
        w.server.applicationSpace.nextPacketNumber
    && finalSentFramesOk true w && finalSentFramesOk false w
    && finalRecoverySentOk true w && finalRecoverySentOk false w
    && handshakeDoneAccountingOk w
    && w.clientStates.all (fun st => decide (State.WellFormed st))
    && w.serverStates.all (fun st => decide (State.WellFormed st))
    && w.serverStates.all (fun st =>
        st.peerAddressValidated || decide (st.bytesSent ≤ 3 * st.bytesReceived))
    && clientReady w.client && serverReady w.server

private def wireAccountingCases : List CheckCase :=
  match cleanExchange, cleanExchange with
  | some a, some b =>
      [ checkEq "trace/client-accounting" true (traceAccountingOk true a)
      , checkEq "trace/server-accounting" true (traceAccountingOk false a)
      , checkEq "trace/server-amp-while-unvalidated" true
          (a.serverTrace.all (fun e =>
            e.after.peerAddressValidated
              || decide (e.after.bytesSent ≤ 3 * e.after.bytesReceived)))
      , checkEq "bytes/client-received-sum" true
          (a.client.bytesReceived == receivedSum (traceOf true a))
      , checkEq "bytes/server-received-sum" true
          (a.server.bytesReceived == receivedSum (traceOf false a))
      , checkEq "bytes/client-sent-sum" true
          (a.client.bytesSent == sentSum (traceOf true a) + createSentSum true a)
      , checkEq "create/client-accounting" true (createAccountingOk true a)
      , checkEq "create/server-accounting" true (createAccountingOk false a)
      , checkEq "bytes/server-sent-sum" true
          (a.server.bytesSent == sentSum (traceOf false a))
      , checkEq "pn/client-initial-range" true
          (pnRangeExact (emittedPns true a .initial)
            a.client.initialSpace.nextPacketNumber)
      , checkEq "pn/client-handshake-range" true
          (pnRangeExact (emittedPns true a .handshake)
            a.client.handshakeSpace.nextPacketNumber)
      , checkEq "pn/client-application-range" true
          (pnRangeExact (emittedPns true a .application)
            a.client.applicationSpace.nextPacketNumber)
      , checkEq "pn/server-initial-range" true
          (pnRangeExact (emittedPns false a .initial)
            a.server.initialSpace.nextPacketNumber)
      , checkEq "pn/server-handshake-range" true
          (pnRangeExact (emittedPns false a .handshake)
            a.server.handshakeSpace.nextPacketNumber)
      , checkEq "pn/server-application-range" true
          (pnRangeExact (emittedPns false a .application)
            a.server.applicationSpace.nextPacketNumber)
      , checkEq "sent-frames/client-match-wire" true (finalSentFramesOk true a)
      , checkEq "sent-frames/server-match-wire" true (finalSentFramesOk false a)
      , checkEq "recovery/client-sent-match-wire" true (finalRecoverySentOk true a)
      , checkEq "recovery/server-sent-match-wire" true (finalRecoverySentOk false a)
      , checkEq "handshake-done/pn0-accounting" true (handshakeDoneAccountingOk a)
      , checkEq "well-formed/all-captured" true
          (a.clientStates.all (fun st => decide (State.WellFormed st))
            && a.serverStates.all (fun st => decide (State.WellFormed st)))
      , checkEq "final/client-ready" true (clientReady a.client)
      , checkEq "final/server-ready" true (serverReady a.server)
      , checkEq "replay/client-state-equal" true (a.client == b.client)
      , checkEq "replay/server-state-equal" true (a.server == b.server)
      , checkEq "replay/client-actions-equal" true (a.clientActions == b.clientActions)
      , checkEq "replay/server-actions-equal" true (a.serverActions == b.serverActions)
      , checkEq "full-clean-accounting" true (cleanAccountingOk a)
      ]
  | _, _ => [checkBool "script/executed" false]

/-! ## Delivery transforms -/

private structure DuplicateData where
  serverFirst : State FakeSession
  serverDup : State FakeSession
  clientFirstAck : State FakeSession
  clientDupAck : State FakeSession

private def duplicateData : Option DuplicateData := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  let (w1, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 chunkA false) w1
  let (pStream, w2q) ← takeFirstPending w2
  let w3 ← deliverPending pStream w2q
  let serverFirst := w3.server
  let w4 ← deliverPending { pStream with deliverAt := pStream.deliverAt + 1_000_000 } w3
  let serverDup := w4.server
  let (pAck, w4q) ← takeFirstPending w4
  let w5 ← deliverPending pAck w4q
  let clientFirstAck := w5.client
  let w6 ← deliverPending { pAck with deliverAt := pAck.deliverAt + 1_000_000 } w5
  let clientDupAck := w6.client
  some
    { serverFirst := serverFirst
      serverDup := serverDup
      clientFirstAck := clientFirstAck
      clientDupAck := clientDupAck }

private structure ReorderData where
  serverHigh : State FakeSession
  serverLow : State FakeSession
  pnLow : Nat
  pnHigh : Nat
  readOneActions : List Action
  readTwoActions : List Action
  readSt : State FakeSession

private def reorderData : Option ReorderData := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  let (w1, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 chunkA false) w1
  let (w3, _) ← clientEvent (w2.clock + 1_000_000)
    (.writeStream sid0 chunkB true) w2
  let (p1, w3a) ← takeFirstPending w3
  let (p2, w3b) ← takeFirstPending w3a
  let p1Parsed := parseShort? testPrimitives appKeysClient serverScid.length 0 p1.bytes
  let p2Parsed := parseShort? testPrimitives appKeysClient serverScid.length 0 p2.bytes
  let pnLow ← p1Parsed.map (fun p => p.fullPn)
  let pnHigh ← p2Parsed.map (fun p => p.fullPn)
  let tRe := 10_000_000
  let w4 ← deliverPending { p2 with deliverAt := tRe } w3b
  let serverHigh := w4.server
  let w5 ← deliverPending { p1 with deliverAt := tRe + 1_000_000 } w4
  let serverLow := w5.server
  let (w6, _) ← serverEvent (tRe + 2_000_000) .acceptStream w5
  let readOneRes := step testPrimitives (scriptedHandshake loopServerScript)
    (tRe + 3_000_000) w6.server (.readStream sid0 64)
  let (readOneSt, readOneActions) ← match readOneRes with
    | .ok (st, acts) => some (st, acts)
    | .error _ => none
  let readTwoRes := step testPrimitives (scriptedHandshake loopServerScript)
    (tRe + 4_000_000) readOneSt (.readStream sid0 64)
  let (readSt, readTwoActions) ← match readTwoRes with
    | .ok (st, acts) => some (st, acts)
    | .error _ => none
  some
    { serverHigh := serverHigh
      serverLow := serverLow
      pnLow := pnLow
      pnHigh := pnHigh
      readOneActions := readOneActions
      readTwoActions := readTwoActions
      readSt := readSt }

private structure DelayData where
  immediateState : State FakeSession
  immediateTime : Time
  delayedState : State FakeSession
  delayedTime : Time
  timerRes : Except ConnectionError (State FakeSession × List Action)

private def delayData : Option DelayData := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  let (w1, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 chunkA false) w1
  let (pStream, w2q) ← takeFirstPending w2
  let immediateTime := pStream.deliverAt
  let immediateState ←
    match deliverPending pStream w2q with
    | some w => some w.server
    | none => none
  let delayedTime := pStream.deliverAt + 100_000_000
  let delayedState ←
    match deliverPending { pStream with deliverAt := delayedTime } w2q with
    | some w => some w.server
    | none => none
  let timerRes := step testPrimitives (scriptedHandshake loopServerScript)
    (delayedTime + 1_000_000) delayedState .timerExpired
  some
    { immediateState := immediateState
      immediateTime := immediateTime
      delayedState := delayedState
      delayedTime := delayedTime
      timerRes := timerRes }

private def pendingIsInitialServerCrypto (p : Pending) : Bool :=
  match parseLong? testPrimitives initialServerKeys 0 p.bytes with
  | none => false
  | some parsed =>
      parsed.header.headerType == .initial
        && parsed.frames.any (fun f => match f with | .crypto _ _ => true | _ => false)

private def pendingIsServerHandshake (p : Pending) : Bool :=
  match parseLong? testPrimitives hsKeysServer 0 p.bytes with
  | none => false
  | some parsed => parsed.header.headerType == .handshake

private def pendingIsServerInitialAck (p : Pending) : Bool :=
  match parseLong? testPrimitives initialServerKeys 0 p.bytes with
  | none => false
  | some parsed =>
      parsed.header.headerType == .initial
        && parsed.frames.any (fun f => match f with | .ack _ _ _ _ => true | _ => false)

private def pendingIsClientInitial (p : Pending) : Bool :=
  match parseLong? testPrimitives initialClientKeys 0 p.bytes with
  | none => false
  | some parsed => parsed.header.headerType == .initial

private def pendingIsClientHandshake (p : Pending) : Bool :=
  match parseLong? testPrimitives hsKeysClient 0 p.bytes with
  | none => false
  | some parsed => parsed.header.headerType == .handshake

private structure LossData where
  droppedPn : Nat
  droppedBytes : Bytes
  serverAfterLater : State FakeSession
  clientAfterWrites : State FakeSession
  retransPre : State FakeSession
  retransBytes : Bytes
  retransParsed? : Option ParsedShort
  finalServer : State FakeSession
  readActions : List Action
  cryptoRetransBytes : Bytes
  cryptoRetransParsed? : Option ParsedLong

private def lossData : Option LossData := do
  let w0 ← initLoop
  let (pInit, w0q) ← takeFirstPending w0
  let w1 ← deliverPending { pInit with deliverAt := 1_000_000 } w0q
  let (pSInit, w1a) ← takeMatchingPending pendingIsInitialServerCrypto w1
  let (pSHs, w1b) ← takeMatchingPending pendingIsServerHandshake w1a
  let (pSAck, w1c) ← takeMatchingPending pendingIsServerInitialAck w1b
  let w2 ← deliverPending { pSInit with deliverAt := 2_000_000 } w1c
  let w3 ← deliverPending { pSAck with deliverAt := 2_000_000 } w2
  let (pClientAck, w3q) ← takeMatchingPending pendingIsClientInitial w3
  let w4 ← deliverPending { pClientAck with deliverAt := 3_000_000 } w3q
  let pto? := State.ptoDeadline w4.server .handshake
  let ptoTime ← pto?
  let timerRes := step testPrimitives (scriptedHandshake loopServerScript) ptoTime
    w4.server .timerExpired
  let (serverAfterTimer, timerActs) ← match timerRes with
    | .ok (st, acts) => some (st, acts)
    | .error _ => none
  let probe? := (sendDatagrams timerActs).head?
  let probeBytes ← probe?
  let w5 ← deliverPending { deliverAt := ptoTime + 1_000_000
                            toClient := true
                            bytes := probeBytes } { w4 with server := serverAfterTimer }
  let (pClientHsAck, w5q) ← takeMatchingPending pendingIsClientHandshake w5
  let ackTime := ptoTime + 100_000_000
  let w6 ← deliverPending { pClientHsAck with deliverAt := ackTime } w5q
  let cryptoRetransBytes? :=
    match w6.serverTrace with
    | e :: _ => (sendDatagrams e.actions).find? (fun bytes =>
        match parseLong? testPrimitives hsKeysServer 0 bytes with
        | some parsed => parsed.header.headerType == .handshake
            && parsed.frames.any (fun f => match f with
              | .crypto _ _ => true
              | _ => false)
        | none => false)
    | [] => none
  let cryptoRetransBytes ← cryptoRetransBytes?
  let cryptoRetransParsed? := parseLong? testPrimitives hsKeysServer 0 cryptoRetransBytes
  let w7 ← deliverPending { deliverAt := ackTime + 1_000_000
                            toClient := true
                            bytes := cryptoRetransBytes } w6
  let wHs ← drainFuel 400 w7
  -- stream loss on the recovered handshake
  let (w8, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w9, _) ← clientEvent (w8.clock + 1_000_000)
    (.writeStream sid0 chunkA false) w8
  let (w10, _) ← clientEvent (w9.clock + 1_000_000)
    (.writeStream sid0 chunkB false) w9
  let (w11, _) ← clientEvent (w10.clock + 1_000_000)
    (.writeStream sid0 chunkC false) w10
  let (w12, _) ← clientEvent (w11.clock + 1_000_000)
    (.writeStream sid0 chunkD false) w11
  let clientAfterWrites := w12.client
  let (p1, w12a) ← takeFirstPending w12
  let (p2, w12b) ← takeFirstPending w12a
  let (p3, w12c) ← takeFirstPending w12b
  let (p4, w12d) ← takeFirstPending w12c
  let p1Parsed := parseShort? testPrimitives appKeysClient serverScid.length 0 p1.bytes
  let droppedPn ← p1Parsed.map (fun p => p.fullPn)
  let w13 ← deliverPending p2 w12d
  let w14 ← deliverPending p3 w13
  let w15 ← deliverPending p4 w14
  let serverAfterLater := w15.server
  let w16 ← drainExactly 3 w15
  let retransPre := w16.client
  let (pRetrans, w16q) ← takeFirstPending w16
  let retransBytes := pRetrans.bytes
  let retransParsed? := parseShort? testPrimitives appKeysClient serverScid.length 0 retransBytes
  let w17 ← deliverPending pRetrans w16q
  let w18 ← drainFuel 300 w17
  let (w19, _) ← serverEvent (w18.clock + 1_000_000) .acceptStream w18
  let readRes := step testPrimitives (scriptedHandshake loopServerScript)
    (w19.clock + 1_000_000) w19.server (.readStream sid0 64)
  let (finalServer, readActions) ← match readRes with
    | .ok (st, acts) => some (st, acts)
    | .error _ => none
  let _ := pSHs
  some
    { droppedPn := droppedPn
      droppedBytes := p1.bytes
      serverAfterLater := serverAfterLater
      clientAfterWrites := clientAfterWrites
      retransPre := retransPre
      retransBytes := retransBytes
      retransParsed? := retransParsed?
      finalServer := finalServer
      readActions := readActions
      cryptoRetransBytes := cryptoRetransBytes
      cryptoRetransParsed? := cryptoRetransParsed? }

private def duplicateCases : List CheckCase :=
  match duplicateData with
  | none => [checkBool "script/executed" false]
  | some x =>
      [ checkEq "duplicate/server-ack-ranges-equal" true
          (x.serverDup.applicationSpace.ack.ranges ==
            x.serverFirst.applicationSpace.ack.ranges)
      , checkEq "duplicate/server-ack-extent-equal" true
          (x.serverDup.applicationSpace.ack.ranges.length ==
              x.serverFirst.applicationSpace.ack.ranges.length
            && x.serverDup.applicationSpace.ack.largestReceived ==
              x.serverFirst.applicationSpace.ack.largestReceived)
      , checkEq "duplicate/server-recv-stats-unchanged" true
          (entryRecvStats x.serverDup sid0 == entryRecvStats x.serverFirst sid0)
      , checkEq "duplicate/server-data-unchanged" true
          (State.streamDataAvailable x.serverDup sid0 == chunkA
            && State.streamDataAvailable x.serverFirst sid0 == chunkA)
      , checkEq "duplicate/server-well-formed" true
          (decide (State.WellFormed x.serverDup))
      , checkEq "duplicate/client-ack-recovery-sent-consistent" true
          (x.clientDupAck.applicationSpace.recovery.sent ==
              x.clientFirstAck.applicationSpace.recovery.sent
            && x.clientDupAck.applicationSpace.recovery.congestion.bytesInFlight ==
              x.clientFirstAck.applicationSpace.recovery.congestion.bytesInFlight
            && x.clientDupAck.applicationSpace.recovery.largestAcked ==
              x.clientFirstAck.applicationSpace.recovery.largestAcked)
      , checkEq "duplicate/client-well-formed" true
          (decide (State.WellFormed x.clientDupAck))
      ]

private def reorderCases : List CheckCase :=
  match reorderData with
  | none => [checkBool "script/executed" false]
  | some x =>
      let highAck := x.serverHigh.applicationSpace.ack
      let lowAck := x.serverLow.applicationSpace.ack
      let readOneOk :=
        match streamDataActionOf x.readOneActions with
        | some (sid, data, fin) => sid == sid0 && data == chunkA ++ chunkB && fin
        | none => false
      let readTwoOk :=
        match streamDataActionOf x.readTwoActions with
        | some (sid, data, fin) => sid == sid0 && data == [] && !fin
        | none => false
      [ checkEq "reorder/high-contiguous-zero" true
          (match x.serverHigh.streams.findEntry sid0 with
            | some e => e.recv.contiguous == 0
                && e.recv.stream.highestOffset == chunkA.length + chunkB.length
            | none => false)
      , checkEq "reorder/high-available-empty" true
          (State.streamDataAvailable x.serverHigh sid0 == [])
      , checkEq "reorder/high-ack-gap" true
          (!ackContains highAck x.pnLow && ackContains highAck x.pnHigh)
      , checkEq "reorder/low-contiguous-full" true
          (match x.serverLow.streams.findEntry sid0 with
            | some e => e.recv.contiguous == chunkA.length + chunkB.length
                && e.recv.stream.highestOffset == chunkA.length + chunkB.length
            | none => false)
      , checkEq "reorder/low-available-full" true
          (State.streamDataAvailable x.serverLow sid0 == chunkA ++ chunkB)
      , checkEq "reorder/ack-ranges-merged" true
          (ackContains lowAck x.pnLow && ackContains lowAck x.pnHigh
            && lowAck.ranges.length == 1 && highAck.ranges.length ≥ 2)
      , checkEq "reorder/read-exact-once" true readOneOk
      , checkEq "reorder/read-fin-once" true readTwoOk
      , checkEq "reorder/read-offset" true
          (match x.readSt.streams.findEntry sid0 with
            | some e => e.readOffset == chunkA.length + chunkB.length
                && e.finalSize == some (chunkA.length + chunkB.length)
            | none => false)
      , checkEq "reorder/well-formed" true
          (decide (State.WellFormed x.serverHigh)
            && decide (State.WellFormed x.serverLow)
            && decide (State.WellFormed x.readSt))
      ]

private def delayCases : List CheckCase :=
  match delayData with
  | none => [checkBool "script/executed" false]
  | some x =>
      [ checkEq "delay/immediate-last-activity" true
          (x.immediateState.lastActivity == x.immediateTime
            && x.immediateState.lastActivity < x.delayedState.lastActivity
            && x.immediateState.idleDeadline == some (x.immediateTime + loopIdleNs))
      , checkEq "delay/delayed-last-activity" true
          (x.delayedState.lastActivity == x.delayedTime)
      , checkEq "delay/delayed-idle-deadline" true
          (x.delayedState.idleDeadline == some (x.delayedTime + loopIdleNs))
      , checkEq "delay/delayed-idle-relation" true
          (idleDeadlineRelation x.delayedState loopIdleNs)
      , checkEq "delay/immediate-earlier-deadline" true
          (match x.immediateState.idleDeadline, x.delayedState.idleDeadline with
            | some a, some b => a < b
            | _, _ => false)
      , checkEq "delay/timer-before-deadline-rearms" true
          (match x.delayedState.idleDeadline, x.timerRes with
            | some deadline, .ok (st, acts) =>
                acts == [.armTimer deadline] && st == x.delayedState
                  && State.nextDeadline x.delayedState == some deadline
            | _, _ => false)
      , checkEq "delay/well-formed" true
          (decide (State.WellFormed x.immediateState)
            && decide (State.WellFormed x.delayedState))
      ]

private def lossCases : List CheckCase :=
  match lossData with
  | none => [checkBool "script/executed" false]
  | some x =>
      let payloadAll := chunkA ++ chunkB ++ chunkC ++ chunkD
      let retransP? := x.retransParsed?
      let cryptoP? := x.cryptoRetransParsed?
      let droppedBytes? := parseShort? testPrimitives appKeysClient serverScid.length 0
        x.droppedBytes
      let droppedFrameOk :=
        match droppedBytes? with
        | some p => paddingFramesOk p.frames p.plaintext
            [Frame.stream sid0.toVarint off0 false chunkA]
        | none => false
      let retransOk :=
        match retransP? with
        | some p =>
            p.fullPn > x.droppedPn
              && paddingFramesOk p.frames p.plaintext
                  [Frame.stream sid0.toVarint off0 false chunkA]
        | none => false
      let cryptoOk :=
        match cryptoP? with
        | some p =>
            p.header.headerType == .handshake && p.header.dcid == clientScid
              && p.header.scid == serverScid
              && paddingFramesOk p.frames p.plaintext [Frame.crypto off0 sHs]
        | none => false
      let readOk :=
        match streamDataActionOf x.readActions with
        | some (sid, data, fin) => sid == sid0 && data == payloadAll && !fin
        | none => false
      [ checkEq "loss/handshake-crypto-retrans-frame" true cryptoOk
      , checkEq "loss/handshake-crypto-retrans-new-pn" true
          (match cryptoP? with
            | some p => p.fullPn > 0
            | none => false)
      , checkEq "loss/dropped-frame" true droppedFrameOk
      , checkEq "loss/dropped-absent-from-receiver-ack" true
          (!ackContains x.serverAfterLater.applicationSpace.ack x.droppedPn)
      , checkEq "loss/sender-retains-dropped-until-ack" true
          (let pn := x.droppedPn
           x.clientAfterWrites.applicationSpace.recovery.sent.any
              (fun p => p.packetNumber == pn)
            && !x.retransPre.applicationSpace.recovery.sent.any
              (fun p => p.packetNumber == pn))
      , checkEq "loss/retrans-stream-new-pn" true
          (match retransP? with
            | some p => p.fullPn > x.droppedPn
            | none => false)
      , checkEq "loss/retrans-stream-same-frame" true retransOk
      , checkEq "loss/receiver-data-exact" true
          (State.streamDataAvailable x.finalServer sid0 == []
            && (match x.finalServer.streams.findEntry sid0 with
                | some e => e.recv.contiguous == payloadAll.length
                    && e.readOffset == payloadAll.length
                | none => false))
      , checkEq "loss/read-exact-payload" true readOk
      , checkEq "loss/well-formed" true
          (decide (State.WellFormed x.clientAfterWrites)
            && decide (State.WellFormed x.finalServer))
      ]

private def idleResetCases : List CheckCase :=
  match cleanExchange with
  | none => [checkBool "script/executed" false]
  | some wHs =>
      let tSend := wHs.clock + 2_000_000
      let openRes := clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
      match openRes with
      | none => [checkBool "script/executed" false]
      | some (wOpen, _) =>
          let writePre := wOpen.client
          let writeRes := clientEvent tSend (.writeStream sid0 chunkA false) wOpen
          match writeRes with
          | none => [checkBool "script/executed" false]
          | some (wWrite, writeActs) =>
              let cSend := wWrite.client
              let sentBytes := (sendDatagrams writeActs).foldl
                (fun acc bytes => acc + bytes.length) 0
              let tLater := tSend + 500_000_000
              let copy := { cSend with currentTime := tLater }
              let ackRes := State.assembleDatagram testPrimitives copy .application
                [Frame.ack (v 0 (by decide)) (v 0 (by decide)) (v 0 (by decide)) []]
              let nonAckOk :=
                match ackRes with
                | .ok (st', dgram) =>
                    st'.lastActivity == cSend.lastActivity
                      && st'.idleDeadline == cSend.idleDeadline
                      && st'.lastActivity == tSend
                      && st'.idleDeadline == some (tSend + loopIdleNs)
                      && st'.bytesSent == cSend.bytesSent + dgram.length
                      && st'.applicationSpace.nextPacketNumber ==
                          cSend.applicationSpace.nextPacketNumber + 1
                      && decide (State.WellFormed st')
                | .error _ => false
              [ checkEq "idle-reset/stream-send-last-activity" true
                  (cSend.lastActivity == tSend)
              , checkEq "idle-reset/stream-send-deadline" true
                  (cSend.idleDeadline == some (tSend + loopIdleNs))
              , checkEq "idle-reset/stream-send-bytes" true
                  (cSend.bytesSent == writePre.bytesSent + sentBytes
                    && sentBytes > 0)
              , checkEq "idle-reset/stream-send-pn" true
                  (cSend.applicationSpace.nextPacketNumber ==
                    writePre.applicationSpace.nextPacketNumber + 1)
              , checkEq "idle-reset/ack-send-leaves-unchanged" true nonAckOk
              , checkEq "idle-reset/well-formed" true
                  (decide (State.WellFormed cSend))
              ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/exchange-wire-accounting",
      cases := wireAccountingCases }
  , { name := "vector/connection-engine/exchange-delivery-scripts",
      cases := duplicateCases ++ reorderCases ++ delayCases ++ lossCases
        ++ idleResetCases }
  ]

end Exchange
end ConnectionEngine
end Vectors
end QuicCheck
