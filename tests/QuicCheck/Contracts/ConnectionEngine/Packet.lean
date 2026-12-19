import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for `Quic.Connection.Engine`

Public-API checks for pure connection construction and stepping: configuration validation and
initial state, per-level key availability and independent packet-number spaces, Initial and
short-header assembly and parsing, received datagram handling with ACK ranges and CRYPTO
reassembly, typed refusals for malformed and unsupported inputs, coalesced datagram parsing, and
closed-state and timer behavior. Deterministic cryptographic primitives and a pure fake handshake
session keep every check independent of clocks, sockets, and native code.
-/

namespace QuicCheck
namespace Contracts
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
private def hello : Bytes := [0x68, 0x65, 0x6c, 0x6c, 0x6f]
private def world : Bytes := [0x77, 0x6f, 0x72, 0x6c, 0x64]
private def xy : Bytes := [0x78, 0x79]
private def zeroByte : Bytes := [0x00]
private def byteA : Bytes := [0x61]
private def byteB : Bytes := [0x62]

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def off0 : Varint := v 0 (by decide)
private def off5 : Varint := v 5 (by decide)
private def off7 : Varint := v 7 (by decide)
private def sid0 : StreamId := ⟨0, by decide⟩

private def baseConfig (role : Endpoint) : Config :=
  { role := role
    localTransportParameters := {}
    initialDcid := dcid
    localInitialScid :=
      match role with
      | .client => clientScid
      | .server => serverScid
    originalDcid := dcid }

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

private def assembledBytes? (localScid activeDcid : Bytes) (space : PacketNumberSpace)
    (sendState : PacketSendState) (fullPn : Nat) (largestAcked : Option Nat)
    (frames : List Frame) : Option Bytes :=
  (exceptOk? (assemblePacket testPrimitives localScid activeDcid space sendState
    fullPn largestAcked frames)).map (fun p => p.1)

private def secretBytes : Nat → Bytes
  | n => List.replicate 32 (UInt8.ofNat n)

private def derivedKeys (n : Nat) : PacketKeys :=
  let secret := secretBytes n
  (exceptOk? (derivePacketKeys testPrimitives .aes128Gcm secret)).getD
    { algorithm := .aes128Gcm, secret := secret, key := [], iv := [], hpKey := [] }

private def hsKeys : PacketKeys := derivedKeys 0x21
private def appKeys : PacketKeys := derivedKeys 0x5a

private def createResult (cfg : Config) :
    Except ConnectionError (State Unit × List Action) :=
  create cfg testPrimitives unitHandshake

private def createActionsResult (cfg : Config) : Except ConnectionError (List Action) :=
  match createResult cfg with
  | .ok (_, actions) => .ok actions
  | .error e => .error e

private def createdState? (cfg : Config) : Option (State Unit) :=
  match createResult cfg with
  | .ok (st, actions) => if actions = [] then some st else none
  | .error _ => none

private def cfgOf (role : Endpoint) : Config := baseConfig role

private def clientState? : Option (State Unit) := createdState? (cfgOf .client)
private def serverState? : Option (State Unit) := createdState? (cfgOf .server)
private def validatedServerState? : Option (State Unit) :=
  serverState?.map (fun st => { st with peerAddressValidated := true })

private def fieldOf {α : Type} (o : Option (State Unit)) (f : State Unit → α) : Option α :=
  o.map f

private def stateField {α : Type} (role : Endpoint) (f : State Unit → α) : Option α :=
  fieldOf (createdState? (cfgOf role)) f

private def assembleResult (st : State Unit) (space : PacketNumberSpace)
    (frames : List Frame) : Except ConnectionError (State Unit × Bytes) :=
  State.assembleDatagram testPrimitives st space frames

private def assembleStep (st : State Unit) (space : PacketNumberSpace)
    (frames : List Frame) : Option (State Unit × Bytes) :=
  match assembleResult st space frames with
  | .ok p => some p
  | .error _ => none

private def assembleFrom (role : Endpoint) (space : PacketNumberSpace)
    (frames : List Frame) : Option (Except ConnectionError (State Unit × Bytes)) :=
  (createdState? (cfgOf role)).map (fun st => assembleResult st space frames)

private def assembleFlag (role : Endpoint) (space : PacketNumberSpace)
    (frames : List Frame) : Option Bool :=
  (createdState? (cfgOf role)).map (fun st =>
    match assembleResult st space frames with
    | .ok _ => true
    | .error _ => false)

private def stepResult (st : State Unit) (now : Time) (event : Event) :
    Except ConnectionError (State Unit × List Action) :=
  step testPrimitives unitHandshake now st event

private def stepFrom (role : Endpoint) (now : Time) (event : Event) :
    Option (Except ConnectionError (State Unit × List Action)) :=
  (createdState? (cfgOf role)).map (fun st => stepResult st now event)

private def stepOn? (st? : Option (State Unit)) (now : Time) (event : Event) :
    Option (Except ConnectionError (State Unit × List Action)) :=
  st?.map (fun st => stepResult st now event)

private def stepActions (r : Except ConnectionError (State Unit × List Action)) :
    Except ConnectionError (List Action) :=
  match r with
  | .ok (_, actions) => .ok actions
  | .error e => .error e

private def stepActionsFrom (role : Endpoint) (now : Time) (event : Event) :
    Option (Except ConnectionError (List Action)) :=
  (stepFrom role now event).map stepActions

private def stepOkState? (r : Except ConnectionError (State Unit × List Action)) :
    Option (State Unit) :=
  match r with
  | .ok (st, actions) => if actions = [] then some st else none
  | .error _ => none

private def withHandshakeKeys (st : State Unit) : State Unit :=
  { st with
      keys := st.keys.setAt .handshake
        { send := some (PacketSendState.init hsKeys), receive := some hsKeys } }

private def withHandshakeRecv (st : State Unit) : State Unit :=
  { st with keys := st.keys.setAt .handshake { receive := some hsKeys } }

private def withOneRttRecv (st : State Unit) : State Unit :=
  { st with keys := st.keys.setAt .oneRtt { receive := some appKeys } }

private def cryptoFrame (offset : Varint) (data : Bytes) : Frame :=
  .crypto offset data

private def crypto0Hello : Frame := cryptoFrame off0 hello
private def crypto0World : Frame := cryptoFrame off0 world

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

private def decodeAllFrames (bs : Bytes) : Except CodecError (List Frame) :=
  decodeAllFramesAux (bs.length + 1) bs

private def decodeAllFrames? (bs : Bytes) : Option (List Frame) :=
  exceptOk? (decodeAllFrames bs)

private def encodeFrameList? : List Frame → Option Bytes
  | [] => some []
  | f :: fs =>
      match exceptOk? (encodeFrame f) with
      | none => none
      | some b =>
          match encodeFrameList? fs with
          | none => none
          | some rest => some (b ++ rest)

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
      | .ok (h, payload) =>
          let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
          let headerLen := 1 + dcidLen + h.pnLength
          let aad := unmasked.take headerLen
          match openPayload prim recvKeys fullPn aad payload with
          | .error _ => none
          | .ok plaintext => some { header := h, fullPn := fullPn, plaintext := plaintext }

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

private def ackPlaintextOk (st : State Unit) (space : PacketNumberSpace) (now : Time)
    (plaintext : Bytes) : Bool :=
  match AckRanges.frameFields (st.packetSpace space).ack now with
  | none => false
  | some fields =>
      match ackFrameFromFields? fields with
      | none => false
      | some ackFrame =>
          match exceptOk? (encodeFrame ackFrame), decodeAllFrames? plaintext with
          | some encoded, some frames =>
              plaintext == encoded ++
                  List.replicate (plaintext.length - encoded.length) (0 : UInt8)
                && frames == [ackFrame] ++
                  List.replicate (plaintext.length - encoded.length) Frame.padding
          | _, _ => false

private def ackActionMatches? (st : State Unit) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) (senderKeys? : Option PacketKeys)
    (bytes : Bytes) : Bool :=
  let largest := if expectedPn == 0 then 0 else expectedPn - 1
  match senderKeys? with
  | none => false
  | some keys =>
      match space with
      | .application =>
          match parseShort? testPrimitives keys expectedDcid.length largest bytes with
          | none => false
          | some p =>
              p.fullPn == expectedPn && p.header.dcid == expectedDcid
                && p.header.spin == false && p.header.keyPhase == false
                && ackPlaintextOk st space now p.plaintext
      | .initial | .handshake =>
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
                && ackPlaintextOk st space now p.plaintext
                && (space != .initial || bytes.length == 1200)

private def stepAckState? (result : Except ConnectionError (State Unit × List Action))
    (senderKeys? : Option PacketKeys) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) : Option (State Unit) :=
  match result with
  | .ok (st, [.sendDatagram bytes]) =>
      if (st.packetSpace space).nextPacketNumber == expectedPn + 1
          && ackActionMatches? st space now expectedPn expectedDcid expectedScid
              senderKeys? bytes then
        some st
      else none
  | _ => none

private def stepAckOk (result : Except ConnectionError (State Unit × List Action))
    (senderKeys? : Option PacketKeys) (space : PacketNumberSpace) (now : Time)
    (expectedPn : Nat) (expectedDcid expectedScid : Bytes) : Bool :=
  (stepAckState? result senderKeys? space now expectedPn expectedDcid expectedScid).isSome

private def decodedPackets? (st : State Unit) (bs : Bytes) : Option (List DecodedPacket) :=
  exceptOk? (decodeDatagram testPrimitives st bs)

private def decodedError (st : State Unit) (bs : Bytes) : Option ConnectionError :=
  match decodeDatagram testPrimitives st bs with
  | .error e => some e
  | .ok _ => none

private def decodedSummary (st : State Unit) (bs : Bytes) :
    Option (List (PacketNumberSpace × Nat × List Frame)) :=
  (decodedPackets? st bs).map
    (fun pkts => pkts.map (fun p => (p.space, p.packetNumber, p.frames)))

private def materialize (segs : List Segment) : Bytes :=
  segs.foldl (fun acc seg =>
    acc ++ List.replicate (seg.offset - acc.length) (0 : UInt8) ++ seg.data) []

private def flipLastByte : Bytes → Bytes
  | [] => []
  | [b] => [b ^^^ 0xFF]
  | b :: rest => b :: flipLastByte rest

private def flipFirstByte : Bytes → Bytes
  | [] => []
  | b :: rest => (b ^^^ 0xFF) :: rest

private def handshakeFrames : List Frame := [crypto0Hello]

private def initialKeysClient : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid .client)

private def initialKeysServer : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid .server)

private def validClientInitial? : Option Bytes :=
  clientState?.bind (fun st => (assembleStep st .initial [crypto0Hello]).map (fun p => p.2))

private structure ClientPackets where
  first : Bytes
  second : Bytes
  afterFirst : State Unit
  afterSecond : State Unit

private def clientPacket? (frames0 : List Frame) (frames1 : List Frame) :
    Option ClientPackets :=
  clientState?.bind (fun st0 =>
    match assembleStep st0 .initial frames0 with
    | none => none
    | some (st1, d0) =>
        match assembleStep st1 .initial frames1 with
        | none => none
        | some (st2, d1) =>
            some { first := d0, second := d1, afterFirst := st1, afterSecond := st2 })

/-- Construction: valid client and server configuration yields a handshaking state with one
issued local Initial connection ID, role-directed Initial keys, empty spaces, and an empty
stream table; malformed configurations are refused with typed errors beside valid controls. -/
def createCases : List CheckCase :=
  let clientCfg := cfgOf .client
  let serverCfg := cfgOf .server
  let expectedEntry (cfg : Config) : ConnectionIdEntry :=
    { sequence := 0
      connectionId := cfg.localInitialScid
      statelessResetToken := cfg.localResetToken
      status := .active }
  let maxUdpSmall : TransportParameters := { maxUdpPayloadSize := some (v 1000 (by decide)) }
  [ checkEq "client/ok-empty-actions"
      (.ok ([] : List Action)) (createActionsResult clientCfg)
  , checkEq "server/ok-empty-actions"
      (.ok ([] : List Action)) (createActionsResult serverCfg)
  , checkEq "client/status" (some Status.handshaking)
      (fieldOf clientState? (fun st => st.status))
  , checkEq "server/status" (some Status.handshaking)
      (fieldOf serverState? (fun st => st.status))
  , checkEq "client/config-preserved" (some clientCfg)
      (fieldOf clientState? (fun st => st.config))
  , checkEq "server/config-preserved" (some serverCfg)
      (fieldOf serverState? (fun st => st.config))
  , checkEq "client/local-cid-active" (some [expectedEntry clientCfg])
      (fieldOf clientState? (fun st => st.localConnectionIds.activeEntries))
  , checkEq "client/local-cid-entries" (some [expectedEntry clientCfg])
      (fieldOf clientState? (fun st => st.localConnectionIds.entries))
  , checkEq "client/local-cid-next-sequence" (some 1)
      (fieldOf clientState? (fun st => st.localConnectionIds.nextSequence))
  , checkEq "server/local-cid-active" (some [expectedEntry serverCfg])
      (fieldOf serverState? (fun st => st.localConnectionIds.activeEntries))
  , checkEq "server/local-cid-next-sequence" (some 1)
      (fieldOf serverState? (fun st => st.localConnectionIds.nextSequence))
  , checkEq "client/active-dcid" (some clientCfg.initialDcid)
      (fieldOf clientState? (fun st => st.activeDcid))
  , checkEq "server/active-dcid" (some serverCfg.initialDcid)
      (fieldOf serverState? (fun st => st.activeDcid))
  , checkEq "client/original-dcid" (some clientCfg.originalDcid)
      (fieldOf clientState? (fun st => st.originalDcid))
  , checkEq "server/original-dcid" (some serverCfg.originalDcid)
      (fieldOf serverState? (fun st => st.originalDcid))
  , checkEq "client/peer-initial-scid" (some ([] : Bytes))
      (fieldOf clientState? (fun st => st.peerInitialScid))
  , checkEq "server/peer-initial-scid" (some ([] : Bytes))
      (fieldOf serverState? (fun st => st.peerInitialScid))
  , checkEq "client/peer-cids-empty" (some ([] : List ConnectionIdEntry))
      (fieldOf clientState? (fun st => st.peerConnectionIds))
  , checkEq "server/peer-cids-empty" (some ([] : List ConnectionIdEntry))
      (fieldOf serverState? (fun st => st.peerConnectionIds))
  , checkEq "client/session-started" (some (some ()))
      (fieldOf clientState? (fun st => st.session))
  , checkEq "client/handshake-complete-false" (some false)
      (fieldOf clientState? (fun st => st.handshakeComplete))
  , checkEq "client/handshake-confirmed-false" (some false)
      (fieldOf clientState? (fun st => st.handshakeConfirmed))
  , checkEq "client/peer-tp-none" (some (none : Option TransportParameters))
      (fieldOf clientState? (fun st => st.peerTransportParameters))
  , checkEq "client/alpn-none" (some (none : Option Bytes))
      (fieldOf clientState? (fun st => st.selectedAlpn))
  , checkEq "client/bytes-received-zero" (some 0)
      (fieldOf clientState? (fun st => st.bytesReceived))
  , checkEq "server/bytes-received-zero" (some 0)
      (fieldOf serverState? (fun st => st.bytesReceived))
  , checkEq "client/bytes-sent-zero" (some 0)
      (fieldOf clientState? (fun st => st.bytesSent))
  , checkEq "server/bytes-sent-zero" (some 0)
      (fieldOf serverState? (fun st => st.bytesSent))
  , checkEq "client/peer-validated-true" (some true)
      (fieldOf clientState? (fun st => st.peerAddressValidated))
  , checkEq "server/peer-validated-false" (some false)
      (fieldOf serverState? (fun st => st.peerAddressValidated))
  , checkEq "client/idle-deadline-none" (some (none : Option Time))
      (fieldOf clientState? (fun st => st.idleDeadline))
  , checkEq "client/close-info-none" (some (none : Option CloseInfo))
      (fieldOf clientState? (fun st => st.closeInfo))
  , checkEq "client/next-deadline-none" (some (none : Option Time))
      (fieldOf clientState? (fun st => st.nextDeadline))
  , checkEq "initial/space-tag" (some PacketNumberSpace.initial)
      (fieldOf clientState? (fun st => st.initialSpace.space))
  , checkEq "initial/next-pn" (some 0)
      (fieldOf clientState? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "initial/sent-frames" (some ([] : List SentPacketFrames))
      (fieldOf clientState? (fun st => st.initialSpace.sentFrames))
  , checkEq "initial/discarded" (some false)
      (fieldOf clientState? (fun st => st.initialSpace.discarded))
  , checkEq "handshake/space-tag" (some PacketNumberSpace.handshake)
      (fieldOf clientState? (fun st => st.handshakeSpace.space))
  , checkEq "handshake/next-pn" (some 0)
      (fieldOf clientState? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "handshake/sent-frames" (some ([] : List SentPacketFrames))
      (fieldOf clientState? (fun st => st.handshakeSpace.sentFrames))
  , checkEq "handshake/discarded" (some false)
      (fieldOf clientState? (fun st => st.handshakeSpace.discarded))
  , checkEq "application/space-tag" (some PacketNumberSpace.application)
      (fieldOf clientState? (fun st => st.applicationSpace.space))
  , checkEq "application/next-pn" (some 0)
      (fieldOf clientState? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "application/sent-frames" (some ([] : List SentPacketFrames))
      (fieldOf clientState? (fun st => st.applicationSpace.sentFrames))
  , checkEq "application/discarded" (some false)
      (fieldOf clientState? (fun st => st.applicationSpace.discarded))
  , checkEq "client/streams-role" (some Endpoint.client)
      (fieldOf clientState? (fun st => st.streams.role))
  , checkEq "server/streams-role" (some Endpoint.server)
      (fieldOf serverState? (fun st => st.streams.role))
  , checkEq "client/streams-recv-limit"
      (some (StreamTable.tpValue clientCfg.localTransportParameters.initialMaxData))
      (fieldOf clientState? (fun st => st.streams.recvFlow.maxData))
  , checkEq "server/streams-recv-limit"
      (some (StreamTable.tpValue serverCfg.localTransportParameters.initialMaxData))
      (fieldOf serverState? (fun st => st.streams.recvFlow.maxData))
  , checkEq "client/streams-local-bidi-endpoint" (some Endpoint.client)
      (fieldOf clientState? (fun st => st.streams.localBidi.endpoint))
  , checkEq "client/streams-local-uni-endpoint" (some Endpoint.client)
      (fieldOf clientState? (fun st => st.streams.localUni.endpoint))
  , checkEq "client/initial-send-keys"
      (initialKeysClient.map (fun k => some (PacketSendState.init k)))
      (fieldOf clientState? (fun st => st.keys.initial.send))
  , checkEq "client/initial-receive-keys" (initialKeysServer.map some)
      (fieldOf clientState? (fun st => st.keys.initial.receive))
  , checkEq "server/initial-send-keys"
      (initialKeysServer.map (fun k => some (PacketSendState.init k)))
      (fieldOf serverState? (fun st => st.keys.initial.send))
  , checkEq "server/initial-receive-keys" (initialKeysClient.map some)
      (fieldOf serverState? (fun st => st.keys.initial.receive))
  , checkEq "keys/client-send-differs-server" false
      (initialKeysClient == initialKeysServer)
  , checkEq "keys/client-send-state-differs-server" false
      (fieldOf clientState? (fun st => st.keys.initial.send)
        == fieldOf serverState? (fun st => st.keys.initial.send))
  , checkEq "keys/initial-keys-derived" true
      (initialKeysClient.isSome && initialKeysServer.isSome)
  , checkEq "refuse/initial-dcid-21" (.error .invalidConfiguration)
      (createResult { clientCfg with initialDcid := List.replicate 21 (0 : UInt8) })
  , checkEq "refuse/max-datagram-1199" (.error .invalidConfiguration)
      (createResult { clientCfg with maxDatagramSize := 1199 })
  , checkEq "refuse/max-udp-payload-1000" (.error .invalidConfiguration)
      (createResult { clientCfg with localTransportParameters := maxUdpSmall })
  , checkEq "refuse/local-scid-empty" (.error (.connectionId .invalidCidLength))
      (createResult { clientCfg with localInitialScid := [] })
  , checkEq "refuse/local-reset-token-15" (.error (.connectionId .invalidTokenLength))
      (createResult { clientCfg with
          localResetToken := some (List.replicate 15 (0 : UInt8)) })
  , checkEq "control/valid-client" (.ok ([] : List Action))
      (createActionsResult clientCfg)
  , checkEq "control/valid-server" (.ok ([] : List Action))
      (createActionsResult serverCfg)
  ]

/-- Per-level key availability: only Initial keys exist after construction, missing Handshake
and 1-RTT send keys refuse assembly, installed Handshake keys enable independent numbering,
and unsupported long-header types and unimplemented open-state events are refused beside an
accepted Initial control. -/
def keysSpacesCases : List CheckCase :=
  let hsFrame := crypto0Hello
  let hsPacket :=
    assembledBytes? clientScid dcid .handshake
      (PacketSendState.init hsKeys) 0 none [hsFrame]
  let clientWithHs := clientState?.map withHandshakeKeys
  let initStep := clientWithHs.bind (fun st => assembleStep st .initial [.ping])
  let afterInit := initStep.map (fun p => p.1)
  let hsStep0 := afterInit.bind (fun st => assembleStep st .handshake [.ping])
  let afterHs0 := hsStep0.map (fun p => p.1)
  let hsStep1 := afterHs0.bind (fun st => assembleStep st .handshake [.ping])
  let afterHs1 := hsStep1.map (fun p => p.1)
  let parsedHs :=
    match clientWithHs, hsPacket with
    | some st, some bs => decodedSummary st bs
    | _, _ => none
  let keylessHsError :=
    match clientState?, hsPacket with
    | some st, some bs => decodedError st bs
    | _, _ => none
  let validInitial := validClientInitial?
  let acceptedResult? :=
    match serverState?, validInitial with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let acceptedAfter :=
    acceptedResult?.bind (fun r =>
      stepAckState? r initialKeysServer .initial t1 0 clientScid serverScid)
  let expectedIssueIds? :=
    serverState?.bind (fun st =>
      match ConnectionIds.issue st.localConnectionIds [0x09] none with
      | .ok (_, ids) => some ids
      | .error _ => none)
  let expectedIssueState? :=
    match serverState?, expectedIssueIds? with
    | some st, some ids => some { st with localConnectionIds := ids }
    | _, _ => none
  let issueResult := stepFrom .server t0 (.issueConnectionId [0x09] none)
  let issueState? :=
    issueResult.bind (fun r =>
      match r with
      | .ok (st, actions) => if actions = [] then some st else none
      | .error _ => none)
  let expectedLocalClose : CloseInfo :=
    { errorCode := 0, frameType := none, reason := [], source := .local }
  let closeResult? := stepFrom .server t0 (.close 0 [])
  let closeState? :=
    closeResult?.bind (fun r =>
      match r with
      | .ok (st, _) => some st
      | .error _ => none)
  let closeOk? :=
    closeResult?.map (fun r =>
      match r with
      | .ok _ => true
      | .error _ => false)
  [ checkEq "handshake/send-absent" (some (none : Option PacketSendState))
      (stateField .client (fun st => (st.keysAt .handshake).send))
  , checkEq "handshake/receive-absent" (some (none : Option PacketKeys))
      (stateField .client (fun st => (st.keysAt .handshake).receive))
  , checkEq "one-rtt/send-absent" (some (none : Option PacketSendState))
      (stateField .client (fun st => (st.keysAt .oneRtt).send))
  , checkEq "one-rtt/receive-absent" (some (none : Option PacketKeys))
      (stateField .client (fun st => (st.keysAt .oneRtt).receive))
  , checkEq "zero-rtt/send-absent" (some (none : Option PacketSendState))
      (stateField .client (fun st => (st.keysAt .zeroRtt).send))
  , checkEq "zero-rtt/receive-absent" (some (none : Option PacketKeys))
      (stateField .client (fun st => (st.keysAt .zeroRtt).receive))
  , checkEq "initial/send-present"
      (some true) (stateField .client (fun st => (st.keysAt .initial).send.isSome))
  , checkEq "assemble/handshake-refused" (some (.error .keysUnavailable))
      (assembleFrom .client .handshake [.ping])
  , checkEq "assemble/application-refused" (some (.error .keysUnavailable))
      (assembleFrom .client .application [.ping])
  , checkEq "assemble/initial-accepted" (some true)
      (assembleFlag .client .initial [.ping])
  , checkEq "handshake/installed-initial-step" true initStep.isSome
  , checkEq "handshake/installed-hs-step0" true hsStep0.isSome
  , checkEq "handshake/installed-hs-step1" true hsStep1.isSome
  , checkEq "numbering/initial-after-init" (some 1)
      (fieldOf afterInit (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "numbering/handshake-after-init" (some 0)
      (fieldOf afterInit (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "numbering/application-after-init" (some 0)
      (fieldOf afterInit (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "numbering/handshake-after-first" (some 1)
      (fieldOf afterHs0 (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "numbering/initial-stays-after-first" (some 1)
      (fieldOf afterHs0 (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "numbering/handshake-after-second" (some 2)
      (fieldOf afterHs1 (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "numbering/initial-stays-after-second" (some 1)
      (fieldOf afterHs1 (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "numbering/application-stays-zero" (some 0)
      (fieldOf afterHs1 (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "counts/initial-encrypted-after-init" (some (some 1))
      (fieldOf afterInit (fun st =>
        (st.keysAt .initial).send.map (fun s => s.encrypted)))
  , checkEq "counts/handshake-encrypted-after-init" (some (some 0))
      (fieldOf afterInit (fun st =>
        (st.keysAt .handshake).send.map (fun s => s.encrypted)))
  , checkEq "counts/handshake-encrypted-after-first" (some (some 1))
      (fieldOf afterHs0 (fun st =>
        (st.keysAt .handshake).send.map (fun s => s.encrypted)))
  , checkEq "counts/initial-encrypted-after-first" (some (some 1))
      (fieldOf afterHs0 (fun st =>
        (st.keysAt .initial).send.map (fun s => s.encrypted)))
  , checkEq "counts/handshake-encrypted-after-second" (some (some 2))
      (fieldOf afterHs1 (fun st =>
        (st.keysAt .handshake).send.map (fun s => s.encrypted)))
  , checkEq "counts/initial-encrypted-after-second" (some (some 1))
      (fieldOf afterHs1 (fun st =>
        (st.keysAt .initial).send.map (fun s => s.encrypted)))
  , checkEq "counts/one-rtt-send-absent" (some (none : Option PacketSendState))
      (fieldOf afterHs1 (fun st => (st.keysAt .oneRtt).send))
  , checkEq "assemble-packet/handshake-produced" true hsPacket.isSome
  , checkEq "assemble-packet/handshake-decoded" (some [(.handshake, 0, [hsFrame])])
      parsedHs
  , checkEq "assemble-packet/handshake-keyless-refused" (some .keysUnavailable)
      keylessHsError
  , checkEq "zero-rtt/unsupported" (some (.error .unsupportedFeature))
      (stepFrom .server t0 (.receiveDatagram [0xD0, 0x00, 0x00, 0x00, 0x01]))
  , checkEq "retry/unsupported" (some (.error .unsupportedFeature))
      (stepFrom .server t0 (.receiveDatagram [0xF0, 0x00, 0x00, 0x00, 0x01]))
  , checkBool "initial/accepted-control"
      (match acceptedResult? with
       | some r => stepAckOk r initialKeysServer .initial t1 0 clientScid serverScid
       | none => false)
  , checkEq "initial/accepted-next-pn" (some 1)
      (fieldOf acceptedAfter (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "initial/accepted-bytes-sent" (some 1200)
      (fieldOf acceptedAfter (fun st => st.bytesSent))
  , checkEq "initial/accepted-recovery-sent"
      (some [{ packetNumber := 0, sentAt := t1, size := 1200, ackEliciting := false }])
      (fieldOf acceptedAfter (fun st => st.initialSpace.recovery.sent))
  , checkEq "initial/accepted-bytes-in-flight" (some (1200, 1200))
      (fieldOf acceptedAfter (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "initial/accepted-sent-frames" (some ([] : List SentPacketFrames))
      (fieldOf acceptedAfter (fun st => st.initialSpace.sentFrames))
  , checkEq "open-event/open-stream-credit-refused" (some (.error (.stream .streamLimitExceeded)))
      (stepFrom .server t0 (.openStream .bidi))
  , checkEq "open-event/close-ok" (some true) closeOk?
  , checkEq "open-event/close-status" (some .closing)
      (fieldOf closeState? (fun st => st.status))
  , checkEq "open-event/close-info" (some (some expectedLocalClose))
      (fieldOf closeState? (fun st => st.closeInfo))
  , checkEq "open-event/close-actions" (some (.ok [.connectionClosed expectedLocalClose]))
      (stepActionsFrom .server t0 (.close 0 []))
  , checkEq "open-event/close-no-send-held" (some (0, 0))
      (fieldOf closeState? (fun st => (st.bytesSent, st.initialSpace.nextPacketNumber)))
  , checkEq "open-event/close-drain-deadline" (some (some 3_000_000_000))
      (fieldOf closeState? (fun st => State.nextDeadline st))
  , checkEq "open-event/issue-cid"
      (expectedIssueState?.map (fun st =>
        (.ok (st, ([] : List Action)) : Except ConnectionError (State Unit × List Action))))
      issueResult
  , checkEq "open-event/issue-cid/actions" (some (.ok ([] : List Action)))
      (issueResult.map stepActions)
  , checkEq "open-event/issue-cid/next-sequence" (some 2)
      (issueState?.map (fun st => ConnectionIds.nextSequence st.localConnectionIds))
  , checkEq "open-event/issue-cid/issued-entry"
      (some ({ sequence := 1
               connectionId := [0x09]
               statelessResetToken := none
               status := ConnectionIdStatus.active } : ConnectionIdEntry))
      (issueState?.bind (fun st =>
        (ConnectionIds.activeEntries st.localConnectionIds).find? (fun e => e.sequence == 1)))
  , checkEq "open-event/issue-cid/initial-entry-retained"
      (serverState?.map (fun st =>
        st.localConnectionIds.entries.filter (fun e => e.sequence == 0)))
      (issueState?.map (fun st =>
        st.localConnectionIds.entries.filter (fun e => e.sequence == 0)))
  , checkEq "open-event/read-absent-stream" (some (.error .streamNotFound))
      (stepFrom .server t1 (.readStream sid0 0))
  ]

/-- Initial assembly: client Initial datagrams parse independently to the configured connection
IDs, valid packet number width and truncation, plaintext equal to the encoded frame bytes, and
independent numbering; short-header 1-RTT assembly parses with matching keys and refuses
without them; padding fills the protection sample minimum for 1-byte and 2-byte widths. -/
def assembleInitialCases : List CheckCase :=
  let a1 := clientState?.bind (fun st => assembleStep st .initial [crypto0Hello])
  let d1 := a1.map (fun p => p.2)
  let parsed1 :=
    match d1, initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let decoded1 := parsed1.bind (fun p => decodeAllFrames? p.plaintext)
  let firstPacketEnd :=
    match d1 with
    | some bs => (exceptOk? (parseProtectedLong bs)).map (fun info => info.packetEnd)
    | none => none
  let a2 := a1.bind (fun p => assembleStep p.1 .initial [.ping])
  let d2 := a2.map (fun p => p.2)
  let parsed2 :=
    match d2, initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let frames2 := parsed2.bind (fun p => decodeAllFrames? p.plaintext)
  let serverA1 :=
    validatedServerState?.bind (fun st => assembleStep st .initial [crypto0Hello])
  let serverUnvalidatedResult : Option (Except ConnectionError (State Unit × Bytes)) :=
    serverState?.map (fun st => assembleResult st .initial [crypto0Hello])
  let serverD := serverA1.map (fun p => p.2)
  let serverParsed :=
    match serverD, initialKeysServer with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let serverFrames := serverParsed.bind (fun p => decodeAllFrames? p.plaintext)
  let expectedPlain1 := exceptOk? (encodeFrames [crypto0Hello])
  let appFrames : List Frame :=
    [ .ping
    , .stream (v 0 (by decide)) (v 0 (by decide)) false byteA ]
  let appPacket :=
    assembledBytes? clientScid serverScid .application
      (PacketSendState.init appKeys) 3 none appFrames
  let appParsed :=
    match appPacket with
    | some bs => parseShort? testPrimitives appKeys serverScid.length 0 bs
    | none => none
  let appReceiver : Option (State Unit) :=
    serverState?.map withOneRttRecv
  let appDecoded :=
    match appReceiver, appPacket with
    | some st, some bs => decodedSummary st bs
    | _, _ => none
  let appKeyless :=
    match serverState?, appPacket with
    | some st, some bs => decodedError st bs
    | _, _ => none
  let expectedAppPlain := exceptOk? (encodeFrames appFrames)
  let minLen1 := 20 - packetNumberLength 0 none - AeadAlgorithm.tagLength .aes128Gcm
  let hsState := clientState?.map withHandshakeKeys
  let hsAssembled := hsState.bind (fun st => assembleStep st .handshake [.ping])
  let hsDatagram := hsAssembled.map (fun p => p.2)
  let hsParsed :=
    match hsDatagram with
    | some bs => parseLong? testPrimitives hsKeys 0 bs
    | none => none
  let hsFrames := hsParsed.bind (fun p => decodeAllFrames? p.plaintext)
  let emptySend := PacketSendState.init (initialKeysClient.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] })
  let emptyParsed :=
    match assembledBytes? clientScid dcid .initial emptySend 0 none [],
        initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let pingSend := PacketSendState.init (initialKeysClient.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] })
  let pingParsed :=
    match assembledBytes? clientScid dcid .initial pingSend 0 none [.ping],
        initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let minLen2 := 20 - packetNumberLength 300 none - AeadAlgorithm.tagLength .aes128Gcm
  let twoByteSend := PacketSendState.init (initialKeysClient.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] })
  let twoByteParsed :=
    match assembledBytes? clientScid dcid .initial twoByteSend 300 none [.ping],
        initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let stateEmpty := clientState?.bind (fun st => assembleStep st .initial [])
  let stateEmptyBytes := stateEmpty.map (fun p => p.2)
  let stateEmptyParsed :=
    match stateEmptyBytes, initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let stateEmptyFrames := stateEmptyParsed.bind (fun p => decodeAllFrames? p.plaintext)
  [ checkEq "first/assembled" true a1.isSome
  , checkEq "first/expected-plaintext-encodes" true expectedPlain1.isSome
  , checkEq "first/header-type" (some .initial)
      (parsed1.map (fun p => p.header.headerType))
  , checkEq "first/version" (some 1) (parsed1.map (fun p => p.header.version))
  , checkEq "first/dcid" (some dcid) (parsed1.map (fun p => p.header.dcid))
  , checkEq "first/scid" (some clientScid) (parsed1.map (fun p => p.header.scid))
  , checkEq "first/token" (some ([] : Bytes))
      (parsed1.map (fun p => p.header.token))
  , checkEq "first/pn-length" (some (packetNumberLength 0 none))
      (parsed1.map (fun p => p.header.pnLength))
  , checkEq "first/truncated-pn"
      (some (encodePacketNumber 0 (packetNumberLength 0 none)))
      (parsed1.map (fun p => p.header.packetNumber))
  , checkEq "first/full-pn"
      (some (decodePacketNumber 0
        (encodePacketNumber 0 (packetNumberLength 0 none))
        (packetNumberLength 0 none)))
      (parsed1.map (fun p => p.fullPn))
  , checkEq "first/datagram-length" (some 1200)
      (d1.map (fun bs => bs.length))
  , checkEq "first/packet-end" true
      (match d1, firstPacketEnd with
       | some bs, some pe => pe == bs.length
       | _, _ => false)
  , checkEq "first/plaintext" true
      (match expectedPlain1, parsed1 with
       | some enc, some p =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkEq "first/frames" true
      (match expectedPlain1, parsed1 with
       | some enc, some p =>
           decoded1 == some ([crypto0Hello] ++
             List.replicate (p.plaintext.length - enc.length) Frame.padding)
       | _, _ => false)
  , checkEq "first/rest-empty" (some ([] : Bytes))
      (parsed1.map (fun p => p.rest))
  , checkEq "first/bytes-sent" (some 1200)
      (fieldOf (a1.map (fun p => p.1)) (fun st => st.bytesSent))
  , checkEq "first/next-pn" (some 1)
      (fieldOf (a1.map (fun p => p.1)) (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "first/encrypted" (some (some 1))
      (fieldOf (a1.map (fun p => p.1)) (fun st =>
        (st.keysAt .initial).send.map (fun s => s.encrypted)))
  , checkEq "second/assembled" true a2.isSome
  , checkEq "second/datagram-length" (some 1200)
      (d2.map (fun bs => bs.length))
  , checkEq "second/plaintext" true
      (match parsed2 with
       | some p =>
           p.plaintext == [0x01] ++ List.replicate (p.plaintext.length - 1) (0 : UInt8)
       | none => false)
  , checkEq "second/frames" true
      (match parsed2 with
       | some p =>
           frames2 == some ([Frame.ping] ++
             List.replicate (p.plaintext.length - 1) Frame.padding)
       | none => false)
  , checkEq "second/full-pn"
      (some (decodePacketNumber 0
        (encodePacketNumber 1 (packetNumberLength 1 none))
        (packetNumberLength 1 none)))
      (parsed2.map (fun p => p.fullPn))
  , checkEq "second/next-pn" (some 2)
      (fieldOf (a2.map (fun p => p.1)) (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "second/bytes-sent"
      true
      (match a1, a2 with
       | some p1, some p2 => p2.1.bytesSent == p1.1.bytesSent + p2.2.length
       | _, _ => false)
  , checkEq "short/assembled" true appPacket.isSome
  , checkEq "short/datagram-length-under-1200" (some true)
      (appPacket.map (fun bs => decide (bs.length < 1200)))
  , checkEq "short/expected-plaintext-encodes" true expectedAppPlain.isSome
  , checkEq "short/parsed-header-dcid" (some serverScid)
      (appParsed.map (fun p => p.header.dcid))
  , checkEq "short/parsed-spin" (some false)
      (appParsed.map (fun p => p.header.spin))
  , checkEq "short/parsed-key-phase" (some false)
      (appParsed.map (fun p => p.header.keyPhase))
  , checkEq "short/parsed-pn-length" (some (packetNumberLength 3 none))
      (appParsed.map (fun p => p.header.pnLength))
  , checkEq "short/parsed-truncated-pn"
      (some (encodePacketNumber 3 (packetNumberLength 3 none)))
      (appParsed.map (fun p => p.header.packetNumber))
  , checkEq "short/parsed-full-pn"
      (some (decodePacketNumber 0
        (encodePacketNumber 3 (packetNumberLength 3 none))
        (packetNumberLength 3 none)))
      (appParsed.map (fun p => p.fullPn))
  , checkEq "short/parsed-plaintext" expectedAppPlain
      (appParsed.map (fun p => p.plaintext))
  , checkEq "short/parsed-frames" (some appFrames)
      (appParsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "short/decoded-summary" (some [(.application, 3, appFrames)])
      appDecoded
  , checkEq "short/keyless-refused" (some .keysUnavailable)
      appKeyless
  , checkEq "padding/empty-min-length"
      (some minLen1)
      (emptyParsed.map (fun p => p.plaintext.length))
  , checkEq "padding/empty-zero-bytes"
      (some (List.replicate minLen1 (0 : UInt8)))
      (emptyParsed.map (fun p => p.plaintext))
  , checkEq "padding/empty-only-padding-frames"
      (some (List.replicate minLen1 Frame.padding))
      (emptyParsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "padding/ping-min-length" (some minLen1)
      (pingParsed.map (fun p => p.plaintext.length))
  , checkEq "padding/ping-bytes"
      (some ([0x01] ++ List.replicate (minLen1 - 1) (0 : UInt8)))
      (pingParsed.map (fun p => p.plaintext))
  , checkEq "padding/ping-frame-walk"
      (some ([Frame.ping] ++ List.replicate (minLen1 - 1) Frame.padding))
      (pingParsed.bind (fun p => decodeAllFrames? p.plaintext))
  , checkEq "padding/crypto-longer-than-min" (some true)
      (parsed1.map (fun p => decide (p.plaintext.length > minLen1)))
  , checkEq "padding/state-empty-datagram-length" (some 1200)
      (stateEmptyBytes.map (fun bs => bs.length))
  , checkEq "padding/state-empty-bytes" true
      (match stateEmptyParsed with
       | some p => p.plaintext == List.replicate p.plaintext.length (0 : UInt8)
       | none => false)
  , checkEq "padding/state-empty-frames" true
      (match stateEmptyParsed with
       | some p =>
           stateEmptyFrames == some (List.replicate p.plaintext.length Frame.padding)
       | none => false)
  , checkEq "padding/two-byte-min-length" (some minLen2)
      (twoByteParsed.map (fun p => p.plaintext.length))
  , checkEq "padding/two-byte-pn-width" (some 2)
      (twoByteParsed.map (fun p => p.header.pnLength))
  , checkEq "padding/two-byte-full-pn"
      (some (decodePacketNumber 0 (encodePacketNumber 300 2) 2))
      (twoByteParsed.map (fun p => p.fullPn))
  , checkEq "padding/two-byte-bytes"
      (some ([0x01] ++ List.replicate (minLen2 - 1) (0 : UInt8)))
      (twoByteParsed.map (fun p => p.plaintext))
  , checkEq "server-initial/assembled" true serverA1.isSome
  , checkEq "server-initial/datagram-length" (some 1200)
      (serverD.map (fun bs => bs.length))
  , checkEq "server-initial/header-type" (some .initial)
      (serverParsed.map (fun p => p.header.headerType))
  , checkEq "server-initial/dcid" (some dcid)
      (serverParsed.map (fun p => p.header.dcid))
  , checkEq "server-initial/scid" (some serverScid)
      (serverParsed.map (fun p => p.header.scid))
  , checkEq "server-initial/token" (some ([] : Bytes))
      (serverParsed.map (fun p => p.header.token))
  , checkEq "server-initial/plaintext" true
      (match expectedPlain1, serverParsed with
       | some enc, some p =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkEq "server-initial/frames" true
      (match expectedPlain1, serverParsed with
       | some enc, some p =>
           serverFrames == some ([crypto0Hello] ++
             List.replicate (p.plaintext.length - enc.length) Frame.padding)
       | _, _ => false)
  , checkEq "server-initial/bytes-sent" (some 1200)
      (fieldOf (serverA1.map (fun p => p.1)) (fun st => st.bytesSent))
  , checkEq "server-initial/next-pn" (some 1)
      (fieldOf (serverA1.map (fun p => p.1)) (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-initial/unvalidated-refused" (some (.error .invalidState))
      serverUnvalidatedResult
  , checkEq "handshake-control/assembled" true hsAssembled.isSome
  , checkEq "handshake-control/datagram-length-under-1200" (some true)
      (hsDatagram.map (fun bs => decide (bs.length < 1200)))
  , checkEq "handshake-control/plaintext-min-length" (some minLen1)
      (hsParsed.map (fun p => p.plaintext.length))
  , checkEq "handshake-control/plaintext"
      (some ([0x01] ++ List.replicate (minLen1 - 1) (0 : UInt8)))
      (hsParsed.map (fun p => p.plaintext))
  , checkEq "handshake-control/frames"
      (some ([Frame.ping] ++ List.replicate (minLen1 - 1) Frame.padding))
      hsFrames
  ]

/-- Receive handling: a server accepts a client Initial, records first-Initial peer connection
IDs stickily, maintains ACK ranges across gaps and explicit times, reassembles CRYPTO data with
gaps and fills, and leaves spaces and timers unchanged where required. -/
def stepReceiveCases : List CheckCase :=
  let firstDatagram := validClientInitial?
  let server0 := serverState?
  let firstResult :=
    match server0, firstDatagram with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let afterFirst := firstResult.bind (fun r =>
    stepAckState? r initialKeysServer .initial t1 0 clientScid serverScid)
  let firstActions := firstResult.map stepActions
  let parsedAfterFirst :=
    match afterFirst, firstDatagram with
    | some st, some bs => some (st, bs)
    | _, _ => none
  let secondScidPacket :=
    let cfgOther := { cfgOf .client with localInitialScid := otherScid }
    match createResult cfgOther with
    | .ok (st, _) => (assembleStep st .initial [.ping]).map (fun p => p.2)
    | .error _ => none
  let afterSticky : Option (State Unit) :=
    match afterFirst, secondScidPacket with
    | some st, some bs =>
        stepAckState? (stepResult st t2 (.receiveDatagram bs))
          initialKeysServer .initial t2 1 clientScid serverScid
    | _, _ => none
  let ackPackets := clientPacket? [.ping] [.ping]
  let ackPackets2 :=
    match ackPackets with
    | some p =>
        match assembleStep p.afterSecond .initial [.ping] with
        | some (_, d2) => some (p.first, d2)
        | none => none
    | none => none
  let ackStep0 :=
    match serverState?, ackPackets with
    | some st, some p =>
        stepAckState? (stepResult st t0 (.receiveDatagram p.first))
          initialKeysServer .initial t0 0 clientScid serverScid
    | _, _ => none
  let ackStep1 :=
    match ackStep0, ackPackets2 with
    | some st, some (_, d2) =>
        stepAckState? (stepResult st t1 (.receiveDatagram d2))
          initialKeysServer .initial t1 1 clientScid serverScid
    | _, _ => none
  let ackStep2 :=
    match ackStep1, ackPackets with
    | some st, some p =>
        stepAckState? (stepResult st t2 (.receiveDatagram p.second))
          initialKeysServer .initial t2 2 clientScid serverScid
    | _, _ => none
  let reorderPairs := clientPacket? [cryptoFrame off0 hello] [cryptoFrame off7 world]
  let reorder2 :=
    match reorderPairs with
    | some p =>
        match assembleStep p.afterSecond .initial [cryptoFrame off5 xy] with
        | some (_, d5) => some (p.first, p.second, d5)
        | none => none
    | none => none
  let reorderStep0 :=
    match serverState?, reorderPairs with
    | some st, some p =>
        stepAckState? (stepResult st t0 (.receiveDatagram p.first))
          initialKeysServer .initial t0 0 clientScid serverScid
    | _, _ => none
  let reorderStep1 :=
    match reorderStep0, reorderPairs with
    | some st, some p =>
        stepAckState? (stepResult st t1 (.receiveDatagram p.second))
          initialKeysServer .initial t1 1 clientScid serverScid
    | _, _ => none
  let reorderStep2 :=
    match reorderStep1, reorder2 with
    | some st, some (_, _, d5) =>
        stepAckState? (stepResult st t2 (.receiveDatagram d5))
          initialKeysServer .initial t2 2 clientScid serverScid
    | _, _ => none
  let clientInitialSendKeys := initialKeysClient.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }
  let undersizedClientInitial :=
    assembledBytes? clientScid dcid .initial
      (PacketSendState.init clientInitialSendKeys) 0 none [crypto0Hello]
  let undersizedDecode :=
    match server0, undersizedClientInitial with
    | some st, some bs => decodedPackets? st bs
    | _, _ => none
  let undersizedStep :=
    match server0, undersizedClientInitial with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let undersizedReturned := undersizedStep.bind stepOkState?
  let paddedControl := validClientInitial?
  let paddedControlStep :=
    match server0, paddedControl with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let paddedControlAfter := paddedControlStep.bind (fun r =>
    stepAckState? r initialKeysServer .initial t1 0 clientScid serverScid)
  let serverInitialSendKeys := initialKeysServer.getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }
  let undersizedServerInitial :=
    assembledBytes? serverScid dcid .initial
      (PacketSendState.init serverInitialSendKeys) 0 none [crypto0Hello]
  let undersizedServerDecode :=
    match clientState?, undersizedServerInitial with
    | some st, some bs => decodedPackets? st bs
    | _, _ => none
  let undersizedClientStep :=
    match clientState?, undersizedServerInitial with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let undersizedClientReturned := undersizedClientStep.bind stepOkState?
  let paddedServerInitial :=
    ((server0.map (fun st => { st with peerAddressValidated := true })).bind
      (fun st => assembleStep st .initial [crypto0Hello])).map (fun p => p.2)
  let paddedServerUnvalidated :=
    server0.map (fun st => assembleResult st .initial [crypto0Hello])
  let clientControlStep :=
    match clientState?, paddedServerInitial with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let clientControlAfter := clientControlStep.bind (fun r =>
    stepAckState? r initialKeysClient .initial t1 0 serverScid clientScid)
  [ checkBool "first/single-ack" afterFirst.isSome
  , checkEq "first/datagram-length" (some 1200)
      (firstDatagram.map (fun bs => bs.length))
  , checkEq "first/peer-initial-scid" (some clientScid)
      (fieldOf afterFirst (fun st => st.peerInitialScid))
  , checkEq "first/active-dcid" (some clientScid)
      (fieldOf afterFirst (fun st => st.activeDcid))
  , checkEq "first/bytes-received" (firstDatagram.map (fun bs => bs.length))
      (fieldOf afterFirst (fun st => st.bytesReceived))
  , checkEq "first/last-activity" (some t1)
      (fieldOf afterFirst (fun st => st.lastActivity))
  , checkEq "first/ack-largest" (some (some 0))
      (fieldOf afterFirst (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "first/ack-largest-time" (some (some t1))
      (fieldOf afterFirst (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "first/ack-ranges" (some [{ low := 0, high := 0 }])
      (fieldOf afterFirst (fun st => st.initialSpace.ack.ranges))
  , checkEq "first/initial-next-pn" (some 1)
      (fieldOf afterFirst (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "first/crypto-contiguous" (some hello.length)
      (fieldOf afterFirst (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "first/crypto-segments" (some [{ offset := 0, data := hello }])
      (fieldOf afterFirst (fun st => st.initialSpace.cryptoRecv.segments))
  , checkEq "first/crypto-reassembled" (some hello)
      (fieldOf afterFirst (fun st => materialize st.initialSpace.cryptoRecv.segments))
  , checkEq "first/handshake-ack-untouched"
      (some ((none : Option Nat), 0))
      (fieldOf afterFirst (fun st =>
        (st.handshakeSpace.ack.largestReceived, st.handshakeSpace.nextPacketNumber)))
  , checkEq "first/application-ack-untouched"
      (some ((none : Option Nat), 0))
      (fieldOf afterFirst (fun st =>
        (st.applicationSpace.ack.largestReceived, st.applicationSpace.nextPacketNumber)))
  , checkEq "sticky/ok" true afterSticky.isSome
  , checkEq "sticky/peer-initial-scid-unchanged" (some clientScid)
      (fieldOf afterSticky (fun st => st.peerInitialScid))
  , checkEq "sticky/active-dcid-unchanged" (some clientScid)
      (fieldOf afterSticky (fun st => st.activeDcid))
  , checkBool "sticky/single-ack" afterSticky.isSome
  , checkEq "sticky/ack-ranges" (some [{ low := 0, high := 0 }])
      (fieldOf afterSticky (fun st => st.initialSpace.ack.ranges))
  , checkEq "sticky/ack-largest" (some (some 0))
      (fieldOf afterSticky (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "sticky/ack-largest-time" (some (some t1))
      (fieldOf afterSticky (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "sticky/ack-fields"
      (some (some { largestAcked := 0, ackDelayRaw := 125, firstAckRange := 0, ranges := [] }))
      (fieldOf afterSticky (fun st => AckRanges.frameFields st.initialSpace.ack t2))
  , checkEq "sticky/initial-next-pn" (some 2)
      (fieldOf afterSticky (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "ack/pn0-at-t0" (some [{ low := 0, high := 0 }])
      (fieldOf ackStep0 (fun st => st.initialSpace.ack.ranges))
  , checkEq "ack/pn0-largest" (some (some 0))
      (fieldOf ackStep0 (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "ack/pn0-largest-time" (some (some t0))
      (fieldOf ackStep0 (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "ack/gap-ranges" (some [{ low := 2, high := 2 }, { low := 0, high := 0 }])
      (fieldOf ackStep1 (fun st => st.initialSpace.ack.ranges))
  , checkEq "ack/gap-largest" (some (some 2))
      (fieldOf ackStep1 (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "ack/gap-largest-time" (some (some t1))
      (fieldOf ackStep1 (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "ack/merged-ranges" (some [{ low := 0, high := 2 }])
      (fieldOf ackStep2 (fun st => st.initialSpace.ack.ranges))
  , checkEq "ack/merged-largest" (some (some 2))
      (fieldOf ackStep2 (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "ack/merged-largest-time-stays" (some (some t1))
      (fieldOf ackStep2 (fun st => st.initialSpace.ack.largestReceivedTime))
  , checkEq "crypto/gap-contiguous" (some hello.length)
      (fieldOf reorderStep1 (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "crypto/gap-highest-offset" (some 12)
      (fieldOf reorderStep1 (fun st => st.initialSpace.cryptoRecv.stream.highestOffset))
  , checkEq "crypto/gap-segments"
      (some [{ offset := 0, data := hello }, { offset := 7, data := world }])
      (fieldOf reorderStep1 (fun st => st.initialSpace.cryptoRecv.segments))
  , checkEq "crypto/gap-materialized"
      (some (hello ++ List.replicate 2 (0 : UInt8) ++ world))
      (fieldOf reorderStep1 (fun st => materialize st.initialSpace.cryptoRecv.segments))
  , checkEq "crypto/filled-contiguous" (some 12)
      (fieldOf reorderStep2 (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "crypto/filled-materialized"
      (some (hello ++ xy ++ world))
      (fieldOf reorderStep2 (fun st => materialize st.initialSpace.cryptoRecv.segments))
  , checkEq "crypto/filled-highest-offset" (some 12)
      (fieldOf reorderStep2 (fun st => st.initialSpace.cryptoRecv.stream.highestOffset))
  , checkEq "undersized/under-1200" (some true)
      (undersizedClientInitial.map (fun bs => decide (bs.length < 1200)))
  , checkEq "undersized/decoded-summary" (some [(.initial, 0)])
      (undersizedDecode.map (fun ps =>
        ps.map (fun p => (p.space, p.packetNumber))))
  , checkEq "undersized/step-result"
      (server0.map (fun st =>
        (.ok (st, ([] : List Action)) : Except ConnectionError (State Unit × List Action))))
      undersizedStep
  , checkEq "undersized/bytes-received" (some 0)
      (fieldOf undersizedReturned (fun st => st.bytesReceived))
  , checkEq "undersized/last-activity" (some 0)
      (fieldOf undersizedReturned (fun st => st.lastActivity))
  , checkEq "undersized/ack-largest" (some (none : Option Nat))
      (fieldOf undersizedReturned (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "undersized/crypto-contiguous" (some 0)
      (fieldOf undersizedReturned (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "undersized/peer-initial-scid" (some ([] : Bytes))
      (fieldOf undersizedReturned (fun st => st.peerInitialScid))
  , checkEq "undersized/active-dcid"
      (server0.map (fun st => st.config.initialDcid))
      (fieldOf undersizedReturned (fun st => st.activeDcid))
  , checkEq "undersized/actions" (some (.ok ([] : List Action)))
      (undersizedStep.map stepActions)
  , checkEq "padded-control/datagram-length" (some 1200)
      (paddedControl.map (fun bs => bs.length))
  , checkBool "padded-control/actions" paddedControlAfter.isSome
  , checkEq "padded-control/bytes-received" (some 1200)
      (fieldOf paddedControlAfter (fun st => st.bytesReceived))
  , checkEq "padded-control/initial-next-pn" (some 1)
      (fieldOf paddedControlAfter (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "padded-control/bytes-sent" (some 1200)
      (fieldOf paddedControlAfter (fun st => st.bytesSent))
  , checkEq "padded-control/ack-largest" (some (some 0))
      (fieldOf paddedControlAfter (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "padded-control/crypto-contiguous" (some hello.length)
      (fieldOf paddedControlAfter (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "padded-control/peer-initial-scid" (some clientScid)
      (fieldOf paddedControlAfter (fun st => st.peerInitialScid))
  , checkEq "client-undersized/under-1200" (some true)
      (undersizedServerInitial.map (fun bs => decide (bs.length < 1200)))
  , checkEq "client-undersized/decoded-summary" (some [(.initial, 0)])
      (undersizedServerDecode.map (fun ps =>
        ps.map (fun p => (p.space, p.packetNumber))))
  , checkEq "client-undersized/step-result"
      (clientState?.map (fun st =>
        (.ok (st, ([] : List Action)) : Except ConnectionError (State Unit × List Action))))
      undersizedClientStep
  , checkEq "client-undersized/peer-initial-scid" (some ([] : Bytes))
      (fieldOf undersizedClientReturned (fun st => st.peerInitialScid))
  , checkEq "client-undersized/active-dcid"
      (clientState?.map (fun st => st.config.initialDcid))
      (fieldOf undersizedClientReturned (fun st => st.activeDcid))
  , checkEq "client-undersized/bytes-received" (some 0)
      (fieldOf undersizedClientReturned (fun st => st.bytesReceived))
  , checkEq "client-undersized/last-activity" (some 0)
      (fieldOf undersizedClientReturned (fun st => st.lastActivity))
  , checkEq "client-undersized/actions" (some (.ok ([] : List Action)))
      (undersizedClientStep.map stepActions)
  , checkEq "client-padded-control/datagram-length" (some 1200)
      (paddedServerInitial.map (fun bs => bs.length))
  , checkBool "client-padded-control/actions" clientControlAfter.isSome
  , checkEq "client-padded-control/peer-initial-scid" (some serverScid)
      (fieldOf clientControlAfter (fun st => st.peerInitialScid))
  , checkEq "client-padded-control/active-dcid" (some serverScid)
      (fieldOf clientControlAfter (fun st => st.activeDcid))
  , checkEq "client-padded-control/bytes-received" (some 1200)
      (fieldOf clientControlAfter (fun st => st.bytesReceived))
  , checkEq "client-padded-control/initial-next-pn" (some 1)
      (fieldOf clientControlAfter (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "client-padded-control/bytes-sent" (some 1200)
      (fieldOf clientControlAfter (fun st => st.bytesSent))
  , checkEq "client-padded-control/fixture-unvalidated-refused" (some (.error .invalidState))
      paddedServerUnvalidated
  ]

/-- Malformed and mismatched datagrams: empty and truncated wire input, corrupted payloads,
wrong-key and wrong-direction Initial packets, unknown short-header connection IDs, missing
1-RTT and Handshake keys, and invalid long-header types each return their typed refusal beside
accepted controls. -/
def malformedCases : List CheckCase :=
  let validInitial := validClientInitial?
  let corruptedInitial := validInitial.map flipLastByte
  let wrongKeyPacket : Option Bytes :=
    match initialKeysClient, createResult (cfgOf .client) with
    | some correctKeys, .ok (st, _) =>
        let wrongKeys := { correctKeys with key := flipFirstByte correctKeys.key }
        let lk := st.keys.get .initial
        let st' :=
          { st with
              keys := st.keys.setAt .initial
                { lk with send := some (PacketSendState.init wrongKeys) } }
        (assembleStep st' .initial [crypto0Hello]).map (fun p => p.2)
    | _, _ => none
  let wrongDirPacket : Option Bytes :=
    validatedServerState?.bind (fun st => (assembleStep st .initial [crypto0Hello]).map (fun p => p.2))
  let wrongDirUnvalidated : Option (Except ConnectionError (State Unit × Bytes)) :=
    serverState?.map (fun st => assembleResult st .initial [crypto0Hello])
  let hsFrame := crypto0Hello
  let hsPacket :=
    assembledBytes? clientScid serverScid .handshake
      (PacketSendState.init hsKeys) 0 none [hsFrame]
  let appPacket :=
    assembledBytes? clientScid serverScid .application
      (PacketSendState.init appKeys) 3 none [.ping]
  let shortKnown := [0x40] ++ serverScid ++ List.replicate 16 (0 : UInt8)
  let shortUnknown := [0x40] ++ otherScid ++ List.replicate 16 (0 : UInt8)
  let serverWithHs := serverState?.map withHandshakeRecv
  let serverWithRtt := serverState?.map withOneRttRecv
  let stepServer (bs : Bytes) := stepFrom .server t1 (.receiveDatagram bs)
  let stepOnServer (st? : Option (State Unit)) (bs : Bytes) :=
    match st? with
    | some st => some (stepResult st t1 (.receiveDatagram bs))
    | none => none
  let handshakeAcceptedState :=
    match serverWithHs, hsPacket with
    | some st, some bs => (stepOnServer (some st) bs).bind stepOkState?
    | _, _ => none
  let clientInitialResult? :=
    match serverState?, validInitial with
    | some st, some bs => some (stepResult st t1 (.receiveDatagram bs))
    | _, _ => none
  let clientInitialAfter := clientInitialResult?.bind (fun r =>
    stepAckState? r initialKeysServer .initial t1 0 clientScid serverScid)
  [ checkEq "empty/truncated" (some (.error (.codec .truncated)))
      (stepServer [])
  , checkEq "truncated/long-header" (some (.error (.codec .truncated)))
      (stepServer [0xC0, 0x00, 0x00])
  , checkEq "corrupt/datagram-length" (some 1200)
      (corruptedInitial.map (fun bs => bs.length))
  , checkEq "wrong-key/datagram-length" (some 1200)
      (wrongKeyPacket.map (fun bs => bs.length))
  , checkEq "wrong-direction/datagram-length" (some 1200)
      (wrongDirPacket.map (fun bs => bs.length))
  , checkEq "corrupt/auth-failed" (some (.error (.protection (.crypto .authenticationFailed))))
      (match corruptedInitial with
       | some bs => stepServer bs
       | none => none)
  , checkEq "wrong-key/auth-failed" (some (.error (.protection (.crypto .authenticationFailed))))
      (match wrongKeyPacket with
       | some bs => stepServer bs
       | none => none)
  , checkEq "wrong-direction/invalid-reserved-bits"
      (some (.error (.codec .invalidReservedBits)))
      (match wrongDirPacket with
       | some bs => stepServer bs
       | none => none)
  , checkEq "wrong-direction/fixture-unvalidated-refused" (some (.error .invalidState))
      wrongDirUnvalidated
  , checkEq "short/unknown-cid" (some (.error (.connectionId .unknownSequence)))
      (stepServer shortUnknown)
  , checkEq "short/local-cid-no-key" (some (.error .keysUnavailable))
      (stepServer shortKnown)
  , checkEq "handshake/under-1200" (some true)
      (hsPacket.map (fun bs => decide (bs.length < 1200)))
  , checkEq "short/under-1200" (some true)
      (appPacket.map (fun bs => decide (bs.length < 1200)))
  , checkEq "handshake/no-keys" (some (.error .keysUnavailable))
      (match hsPacket with
       | some bs => stepServer bs
       | none => none)
  , checkEq "handshake/with-keys-accepted" (some (.ok ([] : List Action)))
      (match serverWithHs, hsPacket with
       | some st, some bs =>
           match stepOnServer (some st) bs with
           | some r => some (stepActions r)
           | none => none
       | _, _ => none)
  , checkEq "handshake/with-keys-accepted-bytes-received" true
      (match handshakeAcceptedState, hsPacket with
       | some st, some bs => st.bytesReceived == bs.length && decide (bs.length > 0)
       | _, _ => false)
  , checkEq "short/with-1rtt-accepted" (some (.ok ([] : List Action)))
      (match serverWithRtt, appPacket with
       | some st, some bs =>
           match stepOnServer (some st) bs with
           | some r => some (stepActions r)
           | none => none
       | _, _ => none)
  , checkBool "control/client-initial-accepted" clientInitialAfter.isSome
  , checkEq "control/client-initial-next-pn" (some 1)
      (fieldOf clientInitialAfter (fun st => st.initialSpace.nextPacketNumber))
  ]

/-- Coalesced datagrams: independent parsing of concatenated Initial packets and cross-level
Initial/Handshake packets yields the expected packet numbers and header identities; stepping
records merged ACK ranges and separate CRYPTO buffers; a truncated second packet is refused
beside the complete datagram accepted. -/
def coalescedCases : List CheckCase :=
  let packets := clientPacket? [crypto0Hello] [cryptoFrame off5 world]
  let d0 := packets.map (fun p => p.first)
  let d1 := packets.map (fun p => p.second)
  let userFrames0 : List Frame := [crypto0Hello]
  let userFrames1 : List Frame := [cryptoFrame off5 world]
  let encoded0 := encodeFrameList? userFrames0
  let encoded1 := encodeFrameList? userFrames1
  let parsedD0 :=
    match d0, initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let parsedD1 :=
    match d1, initialKeysClient with
    | some bs, some keys => parseLong? testPrimitives keys 0 bs
    | _, _ => none
  let coalesced :=
    match d0, d1 with
    | some a, some b => some (a ++ b)
    | _, _ => none
  let truncated :=
    match d0, d1 with
    | some a, some b => some (a ++ b.take 5)
    | _, _ => none
  let serverDecode :=
    match serverState?, coalesced with
    | some st, some bs => decodedPackets? st bs
    | _, _ => none
  let decodedSummaryFull :=
    serverDecode.map (fun pkts =>
      pkts.map (fun p =>
        (p.space, p.packetNumber, p.frames, p.headerType, p.dcid, p.scid)))
  let stepCoalesced :=
    match serverState?, coalesced with
    | some st, some bs =>
        stepAckState? (stepResult st t2 (.receiveDatagram bs))
          initialKeysServer .initial t2 0 clientScid serverScid
    | _, _ => none
  let stepCoalescedActions :=
    match serverState?, coalesced with
    | some st, some bs => stepActionsFrom .server t2 (.receiveDatagram bs)
    | _, _ => none
  let stepTruncated :=
    match truncated with
    | some bs => stepFrom .server t2 (.receiveDatagram bs)
    | none => none
  let clientWithHs := clientState?.map withHandshakeKeys
  let crossPackets :=
    clientWithHs.bind (fun st0 =>
      match assembleStep st0 .initial [cryptoFrame off0 byteA] with
      | none => none
      | some (st1, dInit) =>
          match assembleStep st1 .handshake [cryptoFrame off0 byteB] with
          | none => none
          | some (_, dHs) => some (dInit, dHs))
  let crossCombined :=
    match crossPackets with
    | some (a, b) => some (a ++ b)
    | none => none
  let crossUserInit : List Frame := [cryptoFrame off0 byteA]
  let crossUserHs : List Frame := [cryptoFrame off0 byteB]
  let crossEncInit := encodeFrameList? crossUserInit
  let crossEncHs := encodeFrameList? crossUserHs
  let crossInitParsed :=
    match crossPackets, initialKeysClient with
    | some (dInit, _), some keys => parseLong? testPrimitives keys 0 dInit
    | _, _ => none
  let crossHsParsed :=
    match crossPackets with
    | some (_, dHs) => parseLong? testPrimitives hsKeys 0 dHs
    | none => none
  let crossHsFrames := crossHsParsed.bind (fun p => decodeAllFrames? p.plaintext)
  let serverWithHs := serverState?.map withHandshakeRecv
  let crossDecode :=
    match serverWithHs, crossCombined with
    | some st, some bs => decodedSummary st bs
    | _, _ => none
  let crossStepResult :=
    match serverWithHs, crossCombined with
    | some st, some bs => some (stepResult st t2 (.receiveDatagram bs))
    | _, _ => none
  let crossStep := crossStepResult.bind (fun r =>
    stepAckState? r initialKeysServer .initial t2 0 clientScid serverScid)
  let crossStepActions := crossStepResult.map stepActions
  [ checkEq "same-level/coalesced-built" true coalesced.isSome
  , checkEq "same-level/first-datagram-length" (some 1200)
      (d0.map (fun bs => bs.length))
  , checkEq "same-level/second-datagram-length" (some 1200)
      (d1.map (fun bs => bs.length))
  , checkEq "same-level/coalesced-length" (some 2400)
      (coalesced.map (fun bs => bs.length))
  , checkEq "same-level/decoded-count" (some 2)
      (serverDecode.map List.length)
  , checkEq "same-level/decoded-fields"
      (match parsedD0, parsedD1, encoded0, encoded1 with
       | some p0, some p1, some e0, some e1 =>
           some
             [ (.initial, 0,
                 userFrames0 ++ List.replicate (p0.plaintext.length - e0.length) Frame.padding,
                 some .initial, dcid, clientScid)
             , (.initial, 1,
                 userFrames1 ++ List.replicate (p1.plaintext.length - e1.length) Frame.padding,
                 some .initial, dcid, clientScid) ]
       | _, _, _, _ => none)
      decodedSummaryFull
  , checkEq "same-level/first-plaintext-padded" true
      (match parsedD0, encoded0 with
       | some p, some enc =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkEq "same-level/second-plaintext-padded" true
      (match parsedD1, encoded1 with
       | some p, some enc =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkBool "same-level/step-actions" stepCoalesced.isSome
  , checkEq "same-level/bytes-received" (some 2400)
      (fieldOf stepCoalesced (fun st => st.bytesReceived))
  , checkEq "same-level/initial-next-pn" (some 1)
      (fieldOf stepCoalesced (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "same-level/bytes-sent" (some 1200)
      (fieldOf stepCoalesced (fun st => st.bytesSent))
  , checkEq "same-level/recovery-sent"
      (some [{ packetNumber := 0, sentAt := t2, size := 1200, ackEliciting := false }])
      (fieldOf stepCoalesced (fun st => st.initialSpace.recovery.sent))
  , checkEq "same-level/bytes-in-flight" (some (1200, 1200))
      (fieldOf stepCoalesced (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "same-level/sent-frames" (some ([] : List SentPacketFrames))
      (fieldOf stepCoalesced (fun st => st.initialSpace.sentFrames))
  , checkEq "same-level/ack-ranges" (some [{ low := 0, high := 1 }])
      (fieldOf stepCoalesced (fun st => st.initialSpace.ack.ranges))
  , checkEq "same-level/crypto-contiguous" (some 10)
      (fieldOf stepCoalesced (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "same-level/crypto-materialized" (some (hello ++ world))
      (fieldOf stepCoalesced (fun st =>
        materialize st.initialSpace.cryptoRecv.segments))
  , checkEq "same-level/truncated-second-refused" (some (.error (.codec .truncated)))
      stepTruncated
  , checkEq "cross-level/coalesced-built" true crossCombined.isSome
  , checkEq "cross-level/initial-length" (some 1200)
      (crossPackets.map (fun p => p.1.length))
  , checkEq "cross-level/handshake-under-1200" (some true)
      (crossPackets.map (fun p => decide (p.2.length < 1200)))
  , checkEq "cross-level/combined-length" true
      (match crossPackets, crossCombined with
       | some (a, b), some c =>
           c.length == a.length + b.length && decide (c.length >= 1200)
       | _, _ => false)
  , checkEq "cross-level/initial-plaintext-padded" true
      (match crossInitParsed, crossEncInit with
       | some p, some enc =>
           p.plaintext == enc ++ List.replicate (p.plaintext.length - enc.length) (0 : UInt8)
       | _, _ => false)
  , checkEq "cross-level/handshake-plaintext" crossEncHs
      (crossHsParsed.map (fun p => p.plaintext))
  , checkEq "cross-level/handshake-frames" (some crossUserHs)
      crossHsFrames
  , checkEq "cross-level/decoded-summary"
      (match crossInitParsed, crossEncInit with
       | some p, some enc =>
           some [(.initial, 0,
                    crossUserInit ++ List.replicate (p.plaintext.length - enc.length) Frame.padding),
                 (.handshake, 0, crossUserHs)]
       | _, _ => none)
      crossDecode
  , checkBool "cross-level/step-actions" crossStep.isSome
  , checkEq "cross-level/initial-next-pn" (some 1)
      (fieldOf crossStep (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "cross-level/handshake-next-pn" (some 0)
      (fieldOf crossStep (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "cross-level/bytes-sent" (some 1200)
      (fieldOf crossStep (fun st => st.bytesSent))
  , checkEq "cross-level/recovery-sent"
      (some [{ packetNumber := 0, sentAt := t2, size := 1200, ackEliciting := false }])
      (fieldOf crossStep (fun st => st.initialSpace.recovery.sent))
  , checkEq "cross-level/bytes-in-flight" (some (1200, 1200))
      (fieldOf crossStep (fun st =>
        (st.initialSpace.recovery.congestion.bytesInFlight,
          RecoveryState.sentBytes st.initialSpace.recovery.sent)))
  , checkEq "cross-level/sent-frames" (some ([] : List SentPacketFrames))
      (fieldOf crossStep (fun st => st.initialSpace.sentFrames))
  , checkEq "cross-level/initial-ack" (some (some 0))
      (fieldOf crossStep (fun st => st.initialSpace.ack.largestReceived))
  , checkEq "cross-level/handshake-ack" (some (some 0))
      (fieldOf crossStep (fun st => st.handshakeSpace.ack.largestReceived))
  , checkEq "cross-level/initial-crypto-contiguous" (some byteA.length)
      (fieldOf crossStep (fun st => st.initialSpace.cryptoRecv.contiguous))
  , checkEq "cross-level/initial-crypto-materialized" (some byteA)
      (fieldOf crossStep (fun st => materialize st.initialSpace.cryptoRecv.segments))
  , checkEq "cross-level/handshake-crypto-contiguous" (some byteB.length)
      (fieldOf crossStep (fun st => st.handshakeSpace.cryptoRecv.contiguous))
  , checkEq "cross-level/handshake-crypto-materialized" (some byteB)
      (fieldOf crossStep (fun st => materialize st.handshakeSpace.cryptoRecv.segments))
  ]

/-- Closed-state absorption and timer handling: timer expiry leaves open state unchanged;
a closed connection absorbs datagrams and timers without state change or actions and refuses
application events with `connectionClosed`; open-state stream open without peer credit is
refused with `.stream .streamLimitExceeded`, and a valid datagram is accepted as the
open-state control. -/
def closedTimerCases : List CheckCase :=
  let validInitial := validClientInitial?
  let openState := serverState?
  let closedState := openState.map (fun st =>
    { st with
        status := .closed
        closeInfo := some { errorCode := 0, source := .local } })
  let openTimer :=
    match openState with
    | some st => some (stepResult st t2 .timerExpired)
    | none => none
  let openTimerUnchanged :=
    match openState, openTimer with
    | some st, some r =>
        some (r == (.ok (st, ([] : List Action))))
    | _, _ => none
  let openDatagramAfter :=
    match openState, validInitial with
    | some st, some bs =>
        stepAckState? (stepResult st t2 (.receiveDatagram bs))
          initialKeysServer .initial t2 0 clientScid serverScid
    | _, _ => none
  let openDatagramControl :=
    openDatagramAfter.map (fun st' => (st'.bytesReceived, st'.lastActivity))
  let closedDatagram :=
    match closedState, validInitial with
    | some st, some bs => some (stepResult st t2 (.receiveDatagram bs))
    | _, _ => none
  let closedDatagramUnchanged :=
    match closedState, closedDatagram with
    | some st, some r =>
        some (r == (.ok (st, ([] : List Action))))
    | _, _ => none
  let closedTimer :=
    match closedState with
    | some st => some (stepResult st t2 .timerExpired)
    | none => none
  let closedTimerUnchanged :=
    match closedState, closedTimer with
    | some st, some r =>
        some (r == (.ok (st, ([] : List Action))))
    | _, _ => none
  let closedOpenEvent :=
    match closedState with
    | some st => some (stepResult st t0 (.openStream .bidi))
    | none => none
  let openOpenEvent :=
    match openState with
    | some st => some (stepResult st t0 (.openStream .bidi))
    | none => none
  [ checkEq "timer/open-unchanged" (some true) openTimerUnchanged
  , checkEq "control/open-datagram-changes"
      (match validInitial with
       | some bs => some (bs.length, t2)
       | none => none)
      openDatagramControl
  , checkEq "closed/datagram-unchanged" (some true) closedDatagramUnchanged
  , checkEq "closed/timer-unchanged" (some true) closedTimerUnchanged
  , checkEq "closed/datagram-returned-state"
      (closedState.map (fun st => (.ok (st, ([] : List Action)) : Except ConnectionError (State Unit × List Action))))
      closedDatagram
  , checkEq "closed/timer-returned-state"
      (closedState.map (fun st => (.ok (st, ([] : List Action)) : Except ConnectionError (State Unit × List Action))))
      closedTimer
  , checkEq "closed/open-stream-refused" (some (.error .connectionClosed))
      closedOpenEvent
  , checkEq "control/open/open-stream-credit-refused" (some (.error (.stream .streamLimitExceeded)))
      openOpenEvent
  , checkBool "control/open/datagram-accepted" openDatagramAfter.isSome
  , checkEq "control/open/initial-next-pn" (some 1)
      (openDatagramAfter.map (fun st => st.initialSpace.nextPacketNumber))
  ]

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/create", cases := createCases }
  , { name := "contract/connection-engine/keys-spaces", cases := keysSpacesCases }
  , { name := "contract/connection-engine/assemble-initial", cases := assembleInitialCases }
  , { name := "contract/connection-engine/step-receive", cases := stepReceiveCases }
  , { name := "contract/connection-engine/malformed", cases := malformedCases }
  , { name := "contract/connection-engine/coalesced", cases := coalescedCases }
  , { name := "contract/connection-engine/closed-timer", cases := closedTimerCases }
  ]

end Packet
end ConnectionEngine
end Contracts
end QuicCheck
