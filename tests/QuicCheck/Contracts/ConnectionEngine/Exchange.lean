import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for scripted connection-engine exchanges

Public-API checks through `Quic.Connection.Engine` for scripted client/server exchanges against
independent raw peers built from the delivered packet, frame, protection, key, and handshake
codecs: engine client versus raw peer, engine server versus raw peer, an explicit-time engine
client/server loop under baseline, duplicate, reorder, and delay delivery scripts, and handshake
and stream loss recovery. Deterministic scripted handshake sessions and explicit `Time` constants
keep every check independent of clocks, sockets, and native code.
-/

namespace QuicCheck
namespace Contracts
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

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000
private def t3 : Time := 3_000_000
private def t4 : Time := 4_000_000
private def t5 : Time := 5_000_000
private def t6 : Time := 6_000_000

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

private def emptyScript : FakeScript := { startReply := .ok [] }

/-! ## Configurations, transport parameters, and scripts -/

private def tpFor (scid : Bytes) (odcid : Option Bytes) (idleMs? : Option Nat) :
    TransportParameters :=
  { initialSourceConnectionId := some scid
    originalDestinationConnectionId := odcid
    maxIdleTimeout := idleMs?.map vn
    initialMaxData := some (v 65536 (by decide))
    initialMaxStreamDataBidiLocal := some (v 65536 (by decide))
    initialMaxStreamDataBidiRemote := some (v 65536 (by decide))
    initialMaxStreamDataUni := some (v 65536 (by decide))
    initialMaxStreamsBidi := some (v 4 (by decide))
    initialMaxStreamsUni := some (v 4 (by decide)) }

private def clientTpOf (idleMs? : Option Nat) : TransportParameters :=
  tpFor clientScid none idleMs?

private def serverTpOf (idleMs? : Option Nat) : TransportParameters :=
  tpFor serverScid (some dcid) idleMs?

private def clientConfigOf (idleMs? : Option Nat) : Config :=
  { role := .client
    localTransportParameters := clientTpOf idleMs?
    initialDcid := dcid
    localInitialScid := clientScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def serverConfigOf (idleMs? : Option Nat) : Config :=
  { role := .server
    localTransportParameters := serverTpOf idleMs?
    initialDcid := dcid
    localInitialScid := serverScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def encodeTp? (tp : TransportParameters) : Option Bytes :=
  match encodeTransportParameters tp with
  | .ok bytes => some bytes
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) : HandshakeEvent :=
  HandshakeEvent.complete
    { peerTransportParameters := encodeTp? peerTp
      selectedAlpn := some h3 }

private def clientScriptFor (serverPeerTp : TransportParameters) : FakeScript :=
  { startReply := .ok [HandshakeEvent.output .plaintext clientHello]
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient ]
      , .ok
          [ secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , HandshakeEvent.output .handshake cHs
          , completeEvent serverPeerTp ] ] }

private def serverScriptFor (clientPeerTp : TransportParameters) : FakeScript :=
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
          , completeEvent clientPeerTp ] ] }

private def rawClientTp : TransportParameters := clientTpOf (some 400)
private def rawServerTp : TransportParameters := serverTpOf (some 400)
private def rawClientConfig : Config := clientConfigOf (some 1000)
private def rawServerConfig : Config := serverConfigOf (some 1000)
private def rawClientScript : FakeScript := clientScriptFor rawServerTp
private def rawServerScript : FakeScript := serverScriptFor rawClientTp

private def loopClientTp : TransportParameters := clientTpOf (some 3000)
private def loopServerTp : TransportParameters := serverTpOf (some 2000)
private def loopClientConfig : Config := clientConfigOf (some 3000)
private def loopServerConfig : Config := serverConfigOf (some 2000)
private def loopClientScript : FakeScript := clientScriptFor loopServerTp
private def loopServerScript : FakeScript := serverScriptFor loopClientTp
private def loopIdleNs : Time := 2_000_000_000

/-! ## Result and action helpers -/

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok value => some value
  | .error _ => none

private def createResult (cfg : Config) (script : FakeScript) :
    Except ConnectionError (State FakeSession × List Action) :=
  create cfg testPrimitives (scriptedHandshake script)

private def stepResult (st : State FakeSession) (script : FakeScript) (now : Time)
    (event : Event) : Except ConnectionError (State FakeSession × List Action) :=
  step testPrimitives (scriptedHandshake script) now st event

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

private def stateOf? (r? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option (State FakeSession) :=
  r?.bind resultState?

private def actionsOf? (r? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option (List Action) :=
  r?.bind resultActions?

private def errorOf? (r? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option ConnectionError :=
  r?.bind (fun r =>
    match r with
    | .ok _ => none
    | .error e => some e)

private def okFlag (r : Except ConnectionError (State FakeSession × List Action)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

private def stepOkFlag (r? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Bool :=
  match r? with
  | some r => okFlag r
  | none => false

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def fieldOfResult? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (f : State FakeSession → α) : Option α :=
  (res?.bind resultState?).map f

private def stepEventOn? (st? : Option (State FakeSession)) (script : FakeScript)
    (now : Time) (event : Event) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  st?.map (fun st => stepResult st script now event)

private def stepBytesOn? (st? : Option (State FakeSession)) (script : FakeScript)
    (now : Time) (bytes? : Option Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, bytes? with
  | some st, some bs => some (stepResult st script now (.receiveDatagram bs))
  | _, _ => none

private def sessionOf? (st? : Option (State FakeSession)) : Option FakeSession :=
  st?.bind (fun st => st.session)

private def abortedOf? (st? : Option (State FakeSession)) : Option Bool :=
  (sessionOf? st?).map (fun s => s.aborted)

private def sendDatagrams (actions : List Action) : List Bytes :=
  actions.filterMap fun
    | .sendDatagram d => some d
    | _ => none

private def nth? {α : Type} (xs : List α) (n : Nat) : Option α :=
  match n, xs with
  | 0, x :: _ => some x
  | n + 1, _ :: rest => nth? rest n
  | _, [] => none

private def datagramAt? (acts? : Option (List Action)) (i : Nat) : Option Bytes :=
  acts?.bind (fun acts => nth? (sendDatagrams acts) i)

private def actionAt? (acts? : Option (List Action)) (i : Nat) : Option Action :=
  acts?.bind (fun acts => nth? acts i)

private def allSendDatagrams (actions : List Action) : Bool :=
  actions.all fun
    | .sendDatagram _ => true
    | _ => false

private def actionsLengthOk? (acts? : Option (List Action)) (n : Nat) : Option Bool :=
  acts?.map (fun acts => acts.length == n && allSendDatagrams acts)

private def streamAcceptedOf : List Action → Option StreamId
  | [] => none
  | .streamAccepted sid :: _ => some sid
  | _ :: rest => streamAcceptedOf rest

private def streamDataActionOf : List Action → Option (StreamId × Bytes × Bool)
  | [] => none
  | .streamData sid data fin :: _ => some (sid, data, fin)
  | _ :: rest => streamDataActionOf rest

private def firstStreamDataOk? (acts? : Option (List Action)) (sid : StreamId)
    (data : Bytes) (fin : Bool) : Option Bool :=
  acts?.map (fun acts =>
    match streamDataActionOf acts with
    | some (s, d, f) => s == sid && d == data && f == fin
    | none => false)

private def allPeerCompleted (st : State FakeSession) : Bool :=
  st.initialSpace.recovery.peerCompletedAddressValidation
    && st.handshakeSpace.recovery.peerCompletedAddressValidation
    && st.applicationSpace.recovery.peerCompletedAddressValidation

private def activeDcidLen (st? : Option (State FakeSession)) : Nat :=
  match st? with
  | some st => st.activeDcid.length
  | none => 0

/-! ## Independent wire codecs and raw peer packets -/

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
          else rawLongSearch? prim keys headerType dcid scid fullPn minLength data fuel
            (extra + 1)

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

private def frameIsStream : Frame → Bool
  | .stream _ _ _ _ => true
  | _ => false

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
                 clientTrace := []
                 serverTrace := [] }

private def parseServerShort? (bytes : Bytes) : Option ParsedShort :=
  parseShort? testPrimitives appKeysServer clientScid.length 0 bytes

private def parseClientShort? (bytes : Bytes) : Option ParsedShort :=
  parseShort? testPrimitives appKeysClient serverScid.length 0 bytes

private def pendingIsServerStream (p : Pending) : Bool :=
  match parseServerShort? p.bytes with
  | none => false
  | some parsed => parsed.frames.any frameIsStream

private def pendingIsInitialServerCrypto (p : Pending) : Bool :=
  match parseLong? testPrimitives initialServerKeys 0 p.bytes with
  | none => false
  | some parsed =>
      parsed.header.headerType == .initial
        && parsed.frames.any (fun f =>
          match f with
          | .crypto _ _ => true
          | _ => false)

private def pendingIsServerHandshake (p : Pending) : Bool :=
  match parseLong? testPrimitives hsKeysServer 0 p.bytes with
  | none => false
  | some parsed => parsed.header.headerType == .handshake

private def pendingIsServerInitialAck (p : Pending) : Bool :=
  match parseLong? testPrimitives initialServerKeys 0 p.bytes with
  | none => false
  | some parsed =>
      parsed.header.headerType == .initial
        && parsed.frames.any (fun f =>
          match f with
          | .ack _ _ _ _ => true
          | _ => false)

private def worldWellFormed (w : LoopWorld) : Bool :=
  w.clientStates.all (fun st => decide (State.WellFormed st))
    && w.serverStates.all (fun st => decide (State.WellFormed st))
    && w.clientTrace.all (fun e =>
      decide (State.WellFormed e.before) && decide (State.WellFormed e.after))
    && w.serverTrace.all (fun e =>
      decide (State.WellFormed e.before) && decide (State.WellFormed e.after))

private def serverAmpHeld (w : LoopWorld) : Bool :=
  w.serverStates.all (fun st =>
    st.peerAddressValidated || decide (st.bytesSent ≤ 3 * st.bytesReceived))
    && w.serverTrace.all (fun e =>
      e.after.peerAddressValidated || decide (e.after.bytesSent ≤ 3 * e.after.bytesReceived))

private def clientHandshakeReady (st : State FakeSession) : Bool :=
  st.status == .established && st.handshakeComplete && st.handshakeConfirmed
    && st.keyUpdate.confirmed
    && st.peerTransportParameters == some loopServerTp
    && st.selectedAlpn == some h3
    && (st.keysAt .oneRtt).receive == derivedKeys? appSecretServer
    && (st.keysAt .oneRtt).send.map (fun s => s.keys) == derivedKeys? appSecretClient
    && st.closeInfo.isNone

private def serverHandshakeReady (st : State FakeSession) : Bool :=
  st.status == .established && st.handshakeComplete && st.handshakeConfirmed
    && st.keyUpdate.confirmed
    && st.peerTransportParameters == some loopClientTp
    && st.selectedAlpn == some h3
    && (st.keysAt .oneRtt).receive == derivedKeys? appSecretClient
    && (st.keysAt .oneRtt).send.map (fun s => s.keys) == derivedKeys? appSecretServer
    && st.peerAddressValidated
    && st.closeInfo.isNone

private def handshakeDoneReceiptOk (trace : List TraceEntry) : Bool :=
  let chronological := trace.reverse
  match chronological.find? (fun e =>
      match e.event with
      | .receiveDatagram bytes =>
          match parseServerShort? bytes with
          | some parsed => parsed.frames.any (fun f => f == Frame.handshakeDone)
          | none => false
      | _ => false) with
  | none => false
  | some e => !e.before.handshakeConfirmed && e.after.handshakeConfirmed

private def handshakeDoneDatagramCount (actsLists : List (List Action)) : Nat :=
  actsLists.foldl (fun acc acts =>
    acc + ((sendDatagrams acts).filter (fun bytes =>
      match parseServerShort? bytes with
      | some parsed => parsed.frames.any (fun f => f == Frame.handshakeDone)
      | none => false)).length) 0

private def serverHandshakeDoneSentFramesOk (trace : List TraceEntry) : Bool :=
  trace.any (fun e =>
    e.after.applicationSpace.sentFrames.any (fun sf =>
      sf.packetNumber == 0 && sf.frames == [Frame.handshakeDone])
      && e.after.applicationSpace.nextPacketNumber == 1)

private def serverHandshakeDoneRecoveryOk (trace : List TraceEntry) : Bool :=
  trace.any (fun e =>
    match e.after.applicationSpace.recovery.sent.find? (fun p => p.packetNumber == 0) with
    | some p => p.sentAt == e.now && p.ackEliciting
    | none => false)

private def idleDeadlineRelation (st : State FakeSession) (timeout : Time) : Bool :=
  st.idleDeadline == some (st.lastActivity + timeout)

private def ackContains (ack : AckRanges) (pn : Nat) : Bool :=
  ack.ranges.any (fun r => decide (r.low ≤ pn && pn ≤ r.high))

private def entryRecvStats (st : State FakeSession) (sid : StreamId) :
    Option (Nat × Nat × Nat × Option Nat) :=
  match st.streams.findEntry sid with
  | none => none
  | some e => some (e.recv.contiguous, e.recv.stream.highestOffset, e.readOffset, e.finalSize)

private def streamSendOffset (st : State FakeSession) (sid : StreamId) : Option Nat :=
  match st.streams.sendStream sid with
  | none => none
  | some s => some s.nextOffset

private def streamSendFinal (st : State FakeSession) (sid : StreamId) : Option (Option Nat) :=
  match st.streams.sendStream sid with
  | none => none
  | some s => some s.finalSize

private def streamRecvLimit (st : State FakeSession) (sid : StreamId) : Option Nat :=
  match st.streams.findEntry sid with
  | none => none
  | some e => some e.recv.stream.maxData

private def streamSendLimit (st : State FakeSession) (sid : StreamId) : Option Nat :=
  match st.streams.findEntry sid with
  | none => none
  | some e => match e.send with
    | none => none
    | some s => some s.maxData

private def streamAcceptedActionOk (acts? : Option (List Action)) (sid : StreamId) : Option Bool :=
  acts?.map (fun acts => acts == [.streamAccepted sid])

private def streamDataAndCreditOk? (pre? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (data : Bytes) (fin : Bool) (keys : PacketKeys)
    (expectedDcid : Bytes) : Option Bool :=
  match pre?, actionsOf? res? with
  | some pre, some acts =>
      match streamDataActionOf acts with
      | none => some false
      | some (s, d, f) =>
          let preStream? := streamRecvLimit pre sid
          let preConn? := some pre.streams.recvFlow.maxData
          let expectedFrames?
            := match preStream?, preConn? with
              | some preStream, some preConn =>
                  some [ .maxStreamData sid.toVarint (vn (preStream + data.length)),
                         .maxData (vn (preConn + data.length)) ]
              | _, _ => none
          match datagramAt? (some acts) 0, expectedFrames? with
          | some creditBytes, some expectedFrames =>
              let prePn := pre.applicationSpace.nextPacketNumber
              match parseShort? testPrimitives keys expectedDcid.length 0 creditBytes with
              | none => some false
              | some p =>
                  some (s == sid && d == data && f == fin
                    && p.fullPn == prePn && p.header.dcid == expectedDcid
                    && paddingFramesOk p.frames p.plaintext expectedFrames)
          | _, _ => some false
  | _, _ => none

/-! ## Group 1: engine client vs raw scripted peer -/

private structure RawClientData where
  createRes : Except ConnectionError (State FakeSession × List Action)
  createSt? : Option (State FakeSession)
  createActs? : Option (List Action)
  step1Res? : Option (Except ConnectionError (State FakeSession × List Action))
  step1St? : Option (State FakeSession)
  step1Acts? : Option (List Action)
  step2Res? : Option (Except ConnectionError (State FakeSession × List Action))
  step2St? : Option (State FakeSession)
  step2Acts? : Option (List Action)
  step3Res? : Option (Except ConnectionError (State FakeSession × List Action))
  step3St? : Option (State FakeSession)
  step3Acts? : Option (List Action)
  pingRes? : Option (Except ConnectionError (State FakeSession × List Action))
  pingSt? : Option (State FakeSession)
  pingActs? : Option (List Action)
  openRes? : Option (Except ConnectionError (State FakeSession × List Action))
  openSt? : Option (State FakeSession)
  openActs? : Option (List Action)
  writeRes? : Option (Except ConnectionError (State FakeSession × List Action))
  writePre? : Option (State FakeSession)
  writeSt? : Option (State FakeSession)
  writeActs? : Option (List Action)
  recvRes? : Option (Except ConnectionError (State FakeSession × List Action))
  recvPre? : Option (State FakeSession)
  recvSt? : Option (State FakeSession)
  recvActs? : Option (List Action)
  readRes? : Option (Except ConnectionError (State FakeSession × List Action))
  readPre? : Option (State FakeSession)
  readSt? : Option (State FakeSession)
  readActs? : Option (List Action)

private def rawClientTrace : Option RawClientData := do
  let res := createResult rawClientConfig rawClientScript
  let st0? := resultState? res
  let acts0? := resultActions? res
  let rawSInit? := rawInitial? initialServerKeys clientScid serverScid 0
    [Frame.crypto off0 sInit]
  let step1Res? := stepBytesOn? st0? rawClientScript t1 rawSInit?
  let step1St? := stateOf? step1Res?
  let step1Acts? := actionsOf? step1Res?
  let rawSHs? := rawHandshake? hsKeysServer clientScid serverScid 0
    [Frame.crypto off0 sHs]
  let step2Res? := stepBytesOn? step1St? rawClientScript t2 rawSHs?
  let step2St? := stateOf? step2Res?
  let step2Acts? := actionsOf? step2Res?
  let rawDone? := rawShort appKeysServer clientScid 0 [Frame.handshakeDone]
  let step3Res? := stepBytesOn? step2St? rawClientScript t3 rawDone?
  let step3St? := stateOf? step3Res?
  let step3Acts? := actionsOf? step3Res?
  let rawPing? := rawShort appKeysServer clientScid 0 [Frame.ping]
  let pingRes? := stepBytesOn? step2St? rawClientScript t3 rawPing?
  let pingSt? := stateOf? pingRes?
  let pingActs? := actionsOf? pingRes?
  let openRes? := stepEventOn? step3St? rawClientScript t4 (.openStream .bidi)
  let openSt? := stateOf? openRes?
  let openActs? := actionsOf? openRes?
  let writePre? := openSt?
  let writeRes? := stepEventOn? openSt? rawClientScript t5
    (.writeStream sid0 clientPayload false)
  let writeSt? := stateOf? writeRes?
  let writeActs? := actionsOf? writeRes?
  let rawResp? := rawShort appKeysServer clientScid 1
    [Frame.stream sid0.toVarint off0 true serverPayload]
  let recvPre? := writeSt?
  let recvRes? := stepBytesOn? writeSt? rawClientScript t6 rawResp?
  let recvSt? := stateOf? recvRes?
  let recvActs? := actionsOf? recvRes?
  let readPre? := recvSt?
  let readRes? := stepEventOn? recvSt? rawClientScript t6 (.readStream sid0 64)
  let readSt? := stateOf? readRes?
  let readActs? := actionsOf? readRes?
  some
    { createRes := res
      createSt? := st0?
      createActs? := acts0?
      step1Res? := step1Res?
      step1St? := step1St?
      step1Acts? := step1Acts?
      step2Res? := step2Res?
      step2St? := step2St?
      step2Acts? := step2Acts?
      step3Res? := step3Res?
      step3St? := step3St?
      step3Acts? := step3Acts?
      pingRes? := pingRes?
      pingSt? := pingSt?
      pingActs? := pingActs?
      openRes? := openRes?
      openSt? := openSt?
      openActs? := openActs?
      writeRes? := writeRes?
      writePre? := writePre?
      writeSt? := writeSt?
      writeActs? := writeActs?
      recvRes? := recvRes?
      recvPre? := recvPre?
      recvSt? := recvSt?
      recvActs? := recvActs?
      readRes? := readRes?
      readPre? := readPre?
      readSt? := readSt?
      readActs? := readActs? }

private def rawClientCases : List CheckCase :=
  let d := rawClientTrace
  let createSt? := d.bind (fun x => x.createSt?)
  let createActs? := d.bind (fun x => x.createActs?)
  let d0? := datagramAt? createActs? 0
  let p0 := parseLongFrom? (initialKeys? .client) 0 d0?
  let step1St? := d.bind (fun x => x.step1St?)
  let step1Acts? := d.bind (fun x => x.step1Acts?)
  let step1D0? := datagramAt? step1Acts? 0
  let step1P0 := parseLongFrom? (initialKeys? .client) 0 step1D0? 
  let step2St? := d.bind (fun x => x.step2St?)
  let step2Acts? := d.bind (fun x => x.step2Acts?)
  let step2D0? := datagramAt? step2Acts? 0
  let step2D1? := datagramAt? step2Acts? 1
  let step2P0 := parseLongFrom? (some hsKeysClient) 0 step2D0?
  let step2P1 := parseLongFrom? (some hsKeysClient) 0 step2D1?
  let step3St? := d.bind (fun x => x.step3St?)
  let step3Acts? := d.bind (fun x => x.step3Acts?)
  let step3D0? := datagramAt? step3Acts? 0
  let step3P0 := parseShortFrom? (some appKeysClient) serverScid.length 0 step3D0?
  let pingSt? := d.bind (fun x => x.pingSt?)
  let pingActs? := d.bind (fun x => x.pingActs?)
  let pingD0? := datagramAt? pingActs? 0
  let pingP0 := parseShortFrom? (some appKeysClient) serverScid.length 0 pingD0?
  let openSt? := d.bind (fun x => x.openSt?)
  let openActs? := d.bind (fun x => x.openActs?)
  let writePre? := d.bind (fun x => x.writePre?)
  let writeSt? := d.bind (fun x => x.writeSt?)
  let writeActs? := d.bind (fun x => x.writeActs?)
  let writeD0? := datagramAt? writeActs? 0
  let writeP0 := parseShortFrom? (some appKeysClient) serverScid.length 0 writeD0?
  let recvSt? := d.bind (fun x => x.recvSt?)
  let recvPre? := d.bind (fun x => x.recvPre?)
  let recvActs? := d.bind (fun x => x.recvActs?)
  let recvD0? := datagramAt? recvActs? 0
  let recvP0 := parseShortFrom? (some appKeysClient) serverScid.length 0 recvD0?
  let readPre? := d.bind (fun x => x.readPre?)
  let readSt? := d.bind (fun x => x.readSt?)
  let readActs? := d.bind (fun x => x.readActs?)
  let readRes? := d.bind (fun x => x.readRes?)
  let expectedAppPayload := [Frame.stream sid0.toVarint off0 false clientPayload]
  let expectedHandshakeCrypto := [Frame.crypto off0 cHs]
  let expectedCreditFrames? :=
    match readPre? with
    | some pre =>
        match streamRecvLimit pre sid0 with
        | some preStream =>
            some [ .maxStreamData sid0.toVarint (vn (preStream + serverPayload.length)),
                   .maxData (vn (pre.streams.recvFlow.maxData + serverPayload.length)) ]
        | none => none
    | none => none
  let readCreditOk? :=
    match readRes?, expectedCreditFrames? with
    | some res, some expectedFrames =>
        match actionsOf? (some res), datagramAt? (actionsOf? (some res)) 0 with
        | some _, some creditBytes =>
            match readPre? with
            | some pre =>
                match parseShort? testPrimitives appKeysClient serverScid.length 0 creditBytes with
                | some p =>
                    some (p.fullPn == pre.applicationSpace.nextPacketNumber
                      && p.header.dcid == serverScid
                      && paddingFramesOk p.frames p.plaintext expectedFrames)
                | none => some false
            | none => none
        | _, _ => none
    | _, _ => none
  [ checkEq "create/actions-single-send" (some true) (actionsLengthOk? createActs? 1)
  , checkEq "create/datagram-length" (some 1200) (d0?.map (fun bs => bs.length))
  , checkEq "create/header-type" (some (some .initial)) (p0.map (fun p => some p.header.headerType))
  , checkEq "create/dcid" (some dcid) (p0.map (fun p => p.header.dcid))
  , checkEq "create/scid" (some clientScid) (p0.map (fun p => p.header.scid))
  , checkEq "create/token-empty" (some true) (p0.map (fun p => p.header.token == []))
  , checkEq "create/packet-number" (some 0) (p0.map (fun p => p.fullPn))
  , checkEq "create/frames" (some true)
      (p0.map (fun p => paddingFramesOk p.frames p.plaintext
        [Frame.crypto off0 clientHello]))
  , checkEq "create/rest-empty" (some true) (p0.map (fun p => p.rest == []))
  , checkEq "create/status" (some .handshaking)
      (fieldOfState? createSt? (fun st => st.status))
  , checkEq "create/bytes-sent" (some 1200)
      (fieldOfState? createSt? (fun st => st.bytesSent))
  , checkEq "create/bytes-received" (some 0)
      (fieldOfState? createSt? (fun st => st.bytesReceived))
  , checkEq "create/peer-validated" (some true)
      (fieldOfState? createSt? (fun st => st.peerAddressValidated))
  , checkEq "create/idle-local" (some (some 1_000_000_000))
      (fieldOfState? createSt? (fun st => st.idleDeadline))
  , checkEq "create/last-activity" (some 0)
      (fieldOfState? createSt? (fun st => st.lastActivity))
  , checkEq "create/send-offset" (some clientHello.length)
      (fieldOfState? createSt? (fun st => st.initialSpace.cryptoSendOffset))
  , checkEq "create/initial-next-pn" (some 1)
      (fieldOfState? createSt? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "create/well-formed" (some true)
      (fieldOfState? createSt? (fun st => decide (State.WellFormed st)))
  , checkEq "server-initial/ok" (some true)
      (d.map (fun x => stepOkFlag x.step1Res?))
  , checkEq "server-initial/actions-one-ack" (some true) (actionsLengthOk? step1Acts? 1)
  , checkEq "server-initial/ack-length" (some 1200)
      (step1D0?.map (fun bs => bs.length))
  , checkEq "server-initial/ack-header" (some (some .initial))
      (step1P0.map (fun p => some p.header.headerType))
  , checkEq "server-initial/ack-dcid" (some serverScid)
      (step1P0.map (fun p => p.header.dcid))
  , checkEq "server-initial/ack-scid" (some clientScid)
      (step1P0.map (fun p => p.header.scid))
  , checkEq "server-initial/ack-pn" (some 1)
      (step1P0.map (fun p => p.fullPn))
  , checkEq "server-initial/ack-frames" (some true)
      (match step1St?, step1P0 with
        | some st, some p => some (ackFramesMatch? st .initial t1 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "server-initial/handshake-receive-key" (some true)
      (fieldOfState? step1St? (fun st =>
        (st.keysAt .handshake).receive == derivedKeys? hsSecretServer))
  , checkEq "server-initial/handshake-send-key" (some true)
      (fieldOfState? step1St? (fun st =>
        (st.keysAt .handshake).send == some (PacketSendState.init hsKeysClient)))
  , checkEq "server-initial/last-activity" (some t1)
      (fieldOfState? step1St? (fun st => st.lastActivity))
  , checkEq "server-initial/idle-deadline" (some (some (t1 + 1_000_000_000)))
      (fieldOfState? step1St? (fun st => st.idleDeadline))
  , checkEq "server-initial/bytes-received" (some 1200)
      (fieldOfState? step1St? (fun st => st.bytesReceived))
  , checkEq "server-initial/bytes-sent" (some 2400)
      (fieldOfState? step1St? (fun st => st.bytesSent))
  , checkEq "server-initial/well-formed" (some true)
      (fieldOfState? step1St? (fun st => decide (State.WellFormed st)))
  , checkEq "server-handshake/ok" (some true)
      (d.map (fun x => stepOkFlag x.step2Res?))
  , checkEq "server-handshake/actions-two-send" (some true)
      (actionsLengthOk? step2Acts? 2)
  , checkEq "server-handshake/crypto-header" (some (some .handshake))
      (step2P0.map (fun p => some p.header.headerType))
  , checkEq "server-handshake/crypto-dcid" (some serverScid)
      (step2P0.map (fun p => p.header.dcid))
  , checkEq "server-handshake/crypto-scid" (some clientScid)
      (step2P0.map (fun p => p.header.scid))
  , checkEq "server-handshake/crypto-pn" (some 0)
      (step2P0.map (fun p => p.fullPn))
  , checkEq "server-handshake/crypto-frames" (some true)
      (step2P0.map (fun p =>
        paddingFramesOk p.frames p.plaintext expectedHandshakeCrypto))
  , checkEq "server-handshake/ack-header" (some (some .handshake))
      (step2P1.map (fun p => some p.header.headerType))
  , checkEq "server-handshake/ack-pn" (some 1)
      (step2P1.map (fun p => p.fullPn))
  , checkEq "server-handshake/ack-frames" (some true)
      (match step2St?, step2P1 with
        | some st, some p => some (ackFramesMatch? st .handshake t2 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "server-handshake/status" (some .established)
      (fieldOfState? step2St? (fun st => st.status))
  , checkEq "server-handshake/complete" (some true)
      (fieldOfState? step2St? (fun st => st.handshakeComplete))
  , checkEq "server-handshake/not-confirmed" (some false)
      (fieldOfState? step2St? (fun st => st.handshakeConfirmed))
  , checkEq "server-handshake/key-update-unconfirmed" (some false)
      (fieldOfState? step2St? (fun st => st.keyUpdate.confirmed))
  , checkEq "server-handshake/peer-tp" (some (some rawServerTp))
      (fieldOfState? step2St? (fun st => st.peerTransportParameters))
  , checkEq "server-handshake/alpn" (some (some h3))
      (fieldOfState? step2St? (fun st => st.selectedAlpn))
  , checkEq "server-handshake/app-receive-key" (some true)
      (fieldOfState? step2St? (fun st =>
        (st.keysAt .oneRtt).receive == derivedKeys? appSecretServer))
  , checkEq "server-handshake/app-send-key" (some true)
      (fieldOfState? step2St? (fun st =>
        (st.keysAt .oneRtt).send == some (PacketSendState.init appKeysClient)))
  , checkEq "server-handshake/idle-min-negotiated"
      (some (some (t2 + 400_000_000)))
      (fieldOfState? step2St? (fun st => st.idleDeadline))
  , checkEq "server-handshake/last-activity" (some t2)
      (fieldOfState? step2St? (fun st => st.lastActivity))
  , checkEq "server-handshake/initial-next-pn" (some 2)
      (fieldOfState? step2St? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "server-handshake/handshake-next-pn" (some 2)
      (fieldOfState? step2St? (fun st => st.handshakeSpace.nextPacketNumber))
  , checkEq "server-handshake/application-next-pn" (some 0)
      (fieldOfState? step2St? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "server-handshake/bytes-accounting" (some true)
      (match step1St?, step2St?, step2Acts? with
        | some pre, some post, some acts =>
            some (post.bytesSent == pre.bytesSent +
                    (sendDatagrams acts).foldl (fun acc bs => acc + bs.length) 0
              && post.bytesReceived == pre.bytesReceived +
                    ((rawHandshake? hsKeysServer clientScid serverScid 0
                      [Frame.crypto off0 sHs]).map (fun b => b.length)).getD 0)
        | _, _, _ => none)
  , checkEq "server-handshake/well-formed" (some true)
      (fieldOfState? step2St? (fun st => decide (State.WellFormed st)))
  , checkEq "handshake-done/ok" (some true)
      (d.map (fun x => stepOkFlag x.step3Res?))
  , checkEq "handshake-done/actions-one-ack" (some true)
      (actionsLengthOk? step3Acts? 1)
  , checkEq "handshake-done/ack-header" (some true)
      (step3P0.map (fun p => p.header.dcid == serverScid && p.header.spin == false
        && p.header.keyPhase == false))
  , checkEq "handshake-done/ack-pn" (some 0)
      (step3P0.map (fun p => p.fullPn))
  , checkEq "handshake-done/ack-frames" (some true)
      (match step3St?, step3P0 with
        | some st, some p => some (ackFramesMatch? st .application t3 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "handshake-done/confirmed" (some true)
      (fieldOfState? step3St? (fun st => st.handshakeConfirmed))
  , checkEq "handshake-done/key-update-confirmed" (some true)
      (fieldOfState? step3St? (fun st => st.keyUpdate.confirmed))
  , checkEq "handshake-done/last-activity" (some t3)
      (fieldOfState? step3St? (fun st => st.lastActivity))
  , checkEq "handshake-done/idle-deadline"
      (some (some (t3 + 400_000_000)))
      (fieldOfState? step3St? (fun st => st.idleDeadline))
  , checkEq "handshake-done/well-formed" (some true)
      (fieldOfState? step3St? (fun st => decide (State.WellFormed st)))
  , checkEq "ping-control/not-confirmed" (some false)
      (fieldOfState? pingSt? (fun st => st.handshakeConfirmed))
  , checkEq "ping-control/key-update-unconfirmed" (some false)
      (fieldOfState? pingSt? (fun st => st.keyUpdate.confirmed))
  , checkEq "ping-control/one-ack" (some true) (actionsLengthOk? pingActs? 1)
  , checkEq "ping-control/ack-frames" (some true)
      (match pingSt?, pingP0 with
        | some st, some p => some (ackFramesMatch? st .application t3 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "open/actions" (some true) (streamAcceptedActionOk openActs? sid0)
  , checkEq "open/next-index" (some 1)
      (fieldOfState? openSt? (fun st => st.streams.localBidi.nextIndex))
  , checkEq "open/stream-present" (some true)
      (fieldOfState? openSt? (fun st => st.streams.hasStream sid0))
  , checkEq "write/actions-one" (some true) (actionsLengthOk? writeActs? 1)
  , checkEq "write/dcid" (some serverScid) (writeP0.map (fun p => p.header.dcid))
  , checkEq "write/spin-keyphase" (some true)
      (writeP0.map (fun p => p.header.spin == false && p.header.keyPhase == false))
  , checkEq "write/pn-relation" (some true)
      (match writePre?, writeP0 with
        | some pre, some p => some (p.fullPn == pre.applicationSpace.nextPacketNumber)
        | _, _ => none)
  , checkEq "write/frames" (some true)
      (writeP0.map (fun p => paddingFramesOk p.frames p.plaintext expectedAppPayload))
  , checkEq "write/send-offset" (some clientPayload.length)
      (writeSt?.bind (fun st => streamSendOffset st sid0))
  , checkEq "write/flow-total" (some clientPayload.length)
      (fieldOfState? writeSt? (fun st => st.streams.sendFlow.total))
  , checkEq "write/idle-reset" (some (some (t5 + 400_000_000)))
      (fieldOfState? writeSt? (fun st => st.idleDeadline))
  , checkEq "write/well-formed" (some true)
      (fieldOfState? writeSt? (fun st => decide (State.WellFormed st)))
  , checkEq "receive/ok" (some true)
      (d.map (fun x => stepOkFlag x.recvRes?))
  , checkEq "receive/one-ack" (some true) (actionsLengthOk? recvActs? 1)
  , checkEq "receive/ack-pn-relation" (some true)
      (match recvPre?, recvP0 with
        | some pre, some p => some (p.fullPn == pre.applicationSpace.nextPacketNumber)
        | _, _ => none)
  , checkEq "receive/ack-frames" (some true)
      (match recvSt?, recvP0 with
        | some st, some p => some (ackFramesMatch? st .application t6 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "receive/data-available" (some serverPayload)
      (fieldOfState? recvSt? (fun st => State.streamDataAvailable st sid0))
  , checkEq "receive/recv-contiguous" (some serverPayload.length)
      (recvSt?.bind (fun st =>
        match st.streams.findEntry sid0 with
        | some e => some e.recv.contiguous
        | none => none))
  , checkEq "receive/final-size" (some (some serverPayload.length))
      (fieldOfState? recvSt? (fun st => st.streams.findEntry sid0 |>.bind (fun e => e.finalSize)))
  , checkEq "receive/idle-reset" (some (some (t6 + 400_000_000)))
      (fieldOfState? recvSt? (fun st => st.idleDeadline))
  , checkEq "receive/well-formed" (some true)
      (fieldOfState? recvSt? (fun st => decide (State.WellFormed st)))
  , checkEq "read/ok" (some true)
      (d.map (fun x => stepOkFlag x.readRes?))
  , checkEq "read/stream-data-action" (some true)
      (firstStreamDataOk? readActs? sid0 serverPayload true)
  , checkEq "read/credit-datagram" (some true) readCreditOk?
  , checkEq "read/data-consumed" (some [])
      (fieldOfState? readSt? (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/read-offset" (some serverPayload.length)
      (readSt?.bind (fun st =>
        match st.streams.findEntry sid0 with
        | some e => some e.readOffset
        | none => none))
  , checkEq "read/idle-reset" (some (some (t6 + 400_000_000)))
      (fieldOfState? readSt? (fun st => st.idleDeadline))
  , checkEq "read/well-formed" (some true)
      (fieldOfState? readSt? (fun st => decide (State.WellFormed st)))
  , checkEq "read/stream-table-well-formed" (some true)
      (fieldOfState? readSt? (fun st => decide (StreamTable.WellFormed st.streams)))
  ]

/-! ## Group 2: engine server vs raw scripted client -/

private structure RawServerData where
  createRes : Except ConnectionError (State FakeSession × List Action)
  createSt? : Option (State FakeSession)
  createActs? : Option (List Action)
  step1Res? : Option (Except ConnectionError (State FakeSession × List Action))
  step1St? : Option (State FakeSession)
  step1Acts? : Option (List Action)
  step2Res? : Option (Except ConnectionError (State FakeSession × List Action))
  step2St? : Option (State FakeSession)
  step2Acts? : Option (List Action)
  badRes? : Option (Except ConnectionError (State FakeSession × List Action))
  badSt? : Option (State FakeSession)
  badErr? : Option ConnectionError
  validPadRes? : Option (Except ConnectionError (State FakeSession × List Action))
  validPadSt? : Option (State FakeSession)
  recvRes? : Option (Except ConnectionError (State FakeSession × List Action))
  recvPre? : Option (State FakeSession)
  recvSt? : Option (State FakeSession)
  recvActs? : Option (List Action)
  accRes? : Option (Except ConnectionError (State FakeSession × List Action))
  accSt? : Option (State FakeSession)
  accActs? : Option (List Action)
  readRes? : Option (Except ConnectionError (State FakeSession × List Action))
  readPre? : Option (State FakeSession)
  readSt? : Option (State FakeSession)
  readActs? : Option (List Action)
  openRes? : Option (Except ConnectionError (State FakeSession × List Action))
  openSt? : Option (State FakeSession)
  openActs? : Option (List Action)
  writePre? : Option (State FakeSession)
  writeRes? : Option (Except ConnectionError (State FakeSession × List Action))
  writeSt? : Option (State FakeSession)
  writeActs? : Option (List Action)

private def rawServerTrace : Option RawServerData := do
  let res := createResult rawServerConfig rawServerScript
  let st0? := resultState? res
  let acts0? := resultActions? res
  let rawHello? := rawInitial? initialClientKeys dcid clientScid 0
    [Frame.crypto off0 clientHello]
  let step1Res? := stepBytesOn? st0? rawServerScript t0 rawHello?
  let step1St? := stateOf? step1Res?
  let step1Acts? := actionsOf? step1Res?
  let rawCHs? := rawHandshake? hsKeysClient serverScid clientScid 0
    [Frame.crypto off0 cHs]
  let step2Res? := stepBytesOn? step1St? rawServerScript t1 rawCHs?
  let step2St? := stateOf? step2Res?
  let step2Acts? := actionsOf? step2Res?
  let rawBad? := rawHandshake? hsKeysClient serverScid clientScid 0
    [Frame.stream sid0.toVarint off0 false clientPayload]
  let badRes? := stepBytesOn? step1St? rawServerScript t1 rawBad?
  let badSt? := stateOf? badRes?
  let badErr? := errorOf? badRes?
  let rawPad? := rawHandshake? hsKeysClient serverScid clientScid 0 [Frame.padding]
  let validPadRes? := stepBytesOn? step1St? rawServerScript t1 rawPad?
  let validPadSt? := stateOf? validPadRes?
  let rawStream? := rawShort appKeysClient serverScid 0
    [Frame.stream sid0.toVarint off0 false clientPayload]
  let recvPre? := step2St?
  let recvRes? := stepBytesOn? step2St? rawServerScript t2 rawStream?
  let recvSt? := stateOf? recvRes?
  let recvActs? := actionsOf? recvRes?
  let accRes? := stepEventOn? recvSt? rawServerScript (t2 + 1_000_000) .acceptStream
  let accSt? := stateOf? accRes?
  let accActs? := actionsOf? accRes?
  let readPre? := accSt?
  let readRes? := stepEventOn? accSt? rawServerScript (t2 + 2_000_000)
    (.readStream sid0 64)
  let readSt? := stateOf? readRes?
  let readActs? := actionsOf? readRes?
  let openRes? := stepEventOn? readSt? rawServerScript (t2 + 3_000_000) (.openStream .bidi)
  let openSt? := stateOf? openRes?
  let openActs? := actionsOf? openRes?
  let writePre? := openSt?
  let writeRes? := stepEventOn? openSt? rawServerScript (t2 + 4_000_000)
    (.writeStream sid1 serverPayload false)
  let writeSt? := stateOf? writeRes?
  let writeActs? := actionsOf? writeRes?
  some
    { createRes := res
      createSt? := st0?
      createActs? := acts0?
      step1Res? := step1Res?
      step1St? := step1St?
      step1Acts? := step1Acts?
      step2Res? := step2Res?
      step2St? := step2St?
      step2Acts? := step2Acts?
      badRes? := badRes?
      badSt? := badSt?
      badErr? := badErr?
      validPadRes? := validPadRes?
      validPadSt? := validPadSt?
      recvRes? := recvRes?
      recvPre? := recvPre?
      recvSt? := recvSt?
      recvActs? := recvActs?
      accRes? := accRes?
      accSt? := accSt?
      accActs? := accActs?
      readRes? := readRes?
      readPre? := readPre?
      readSt? := readSt?
      readActs? := readActs?
      openRes? := openRes?
      openSt? := openSt?
      openActs? := openActs?
      writePre? := writePre?
      writeRes? := writeRes?
      writeSt? := writeSt?
      writeActs? := writeActs? }

private def rawServerCases : List CheckCase :=
  let d := rawServerTrace
  let createSt? := d.bind (fun x => x.createSt?)
  let createActs? := d.bind (fun x => x.createActs?)
  let step1St? := d.bind (fun x => x.step1St?)
  let step1Acts? := d.bind (fun x => x.step1Acts?)
  let sInitD? := datagramAt? step1Acts? 0
  let sHsD? := datagramAt? step1Acts? 1
  let ackD? := datagramAt? step1Acts? 2
  let sInitP := parseLongFrom? (initialKeys? .server) 0 sInitD?
  let sHsP := parseLongFrom? (some hsKeysServer) 0 sHsD?
  let ackP := parseLongFrom? (initialKeys? .server) 0 ackD?
  let step2St? := d.bind (fun x => x.step2St?)
  let step2Acts? := d.bind (fun x => x.step2Acts?)
  let rawCHsBytes? := rawHandshake? hsKeysClient serverScid clientScid 0
    [Frame.crypto off0 cHs]
  let doneD? := datagramAt? step2Acts? 0
  let ackHsD? := datagramAt? step2Acts? 1
  let doneP := parseShortFrom? (some appKeysServer) clientScid.length 0 doneD?
  let ackHsP := parseLongFrom? (some hsKeysServer) 0 ackHsD?
  let recvPre? := d.bind (fun x => x.recvPre?)
  let recvSt? := d.bind (fun x => x.recvSt?)
  let recvActs? := d.bind (fun x => x.recvActs?)
  let recvD? := datagramAt? recvActs? 0
  let recvP := parseShortFrom? (some appKeysServer) clientScid.length 0 recvD?
  let accRes? := d.bind (fun x => x.accRes?)
  let accSt? := d.bind (fun x => x.accSt?)
  let accActs? := d.bind (fun x => x.accActs?)
  let readRes? := d.bind (fun x => x.readRes?)
  let readPre? := d.bind (fun x => x.readPre?)
  let readSt? := d.bind (fun x => x.readSt?)
  let readActs? := d.bind (fun x => x.readActs?)
  let openSt? := d.bind (fun x => x.openSt?)
  let openActs? := d.bind (fun x => x.openActs?)
  let writePre? := d.bind (fun x => x.writePre?)
  let writeSt? := d.bind (fun x => x.writeSt?)
  let writeActs? := d.bind (fun x => x.writeActs?)
  let writeD? := datagramAt? writeActs? 0
  let writeP := parseShortFrom? (some appKeysServer) clientScid.length 0 writeD?
  let expectedServerStreamFrames := [Frame.stream sid1.toVarint off0 false serverPayload]
  [ checkEq "create/actions-empty" (some true)
      (createActs?.map (fun acts => acts == []))
  , checkEq "create/status" (some .handshaking)
      (fieldOfState? createSt? (fun st => st.status))
  , checkEq "create/peer-validated-false" (some false)
      (fieldOfState? createSt? (fun st => st.peerAddressValidated))
  , checkEq "create/bytes-zero" (some true)
      (fieldOfState? createSt? (fun st => st.bytesReceived == 0 && st.bytesSent == 0))
  , checkEq "create/idle-local" (some (some 1_000_000_000))
      (fieldOfState? createSt? (fun st => st.idleDeadline))
  , checkEq "create/peer-completed-validation" (some true)
      (fieldOfState? createSt? allPeerCompleted)
  , checkEq "create/well-formed" (some true)
      (fieldOfState? createSt? (fun st => decide (State.WellFormed st)))
  , checkEq "initial/ok" (some true)
      (d.map (fun x => stepOkFlag x.step1Res?))
  , checkEq "initial/actions-three-send" (some true)
      (actionsLengthOk? step1Acts? 3)
  , checkEq "initial/server-hello-length" (some 1200)
      (sInitD?.map (fun bs => bs.length))
  , checkEq "initial/server-hello-header" (some (some .initial))
      (sInitP.map (fun p => some p.header.headerType))
  , checkEq "initial/server-hello-dcid" (some clientScid)
      (sInitP.map (fun p => p.header.dcid))
  , checkEq "initial/server-hello-scid" (some serverScid)
      (sInitP.map (fun p => p.header.scid))
  , checkEq "initial/server-hello-pn" (some 0)
      (sInitP.map (fun p => p.fullPn))
  , checkEq "initial/server-hello-frames" (some true)
      (sInitP.map (fun p => paddingFramesOk p.frames p.plaintext
        [Frame.crypto off0 sInit]))
  , checkEq "initial/server-finished-header" (some (some .handshake))
      (sHsP.map (fun p => some p.header.headerType))
  , checkEq "initial/server-finished-dcid" (some clientScid)
      (sHsP.map (fun p => p.header.dcid))
  , checkEq "initial/server-finished-scid" (some serverScid)
      (sHsP.map (fun p => p.header.scid))
  , checkEq "initial/server-finished-pn" (some 0)
      (sHsP.map (fun p => p.fullPn))
  , checkEq "initial/server-finished-frames" (some true)
      (sHsP.map (fun p => paddingFramesOk p.frames p.plaintext
        [Frame.crypto off0 sHs]))
  , checkEq "initial/ack-length" (some 1200) (ackD?.map (fun bs => bs.length))
  , checkEq "initial/ack-header" (some (some .initial))
      (ackP.map (fun p => some p.header.headerType))
  , checkEq "initial/ack-dcid" (some clientScid)
      (ackP.map (fun p => p.header.dcid))
  , checkEq "initial/ack-scid" (some serverScid)
      (ackP.map (fun p => p.header.scid))
  , checkEq "initial/ack-pn" (some 1)
      (ackP.map (fun p => p.fullPn))
  , checkEq "initial/ack-frames" (some true)
      (match step1St?, ackP with
        | some st, some p => some (ackFramesMatch? st .initial t0 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "initial/unvalidated-after-step" (some false)
      (fieldOfState? step1St? (fun st => st.peerAddressValidated))
  , checkEq "initial/status-handshaking" (some .handshaking)
      (fieldOfState? step1St? (fun st => st.status))
  , checkEq "initial/idle-local-deadline" (some (some (t0 + 1_000_000_000)))
      (fieldOfState? step1St? (fun st => st.idleDeadline))
  , checkEq "initial/last-activity" (some t0)
      (fieldOfState? step1St? (fun st => st.lastActivity))
  , checkEq "initial/bytes-received" (some 1200)
      (fieldOfState? step1St? (fun st => st.bytesReceived))
  , checkEq "initial/bytes-sent-relation" (some true)
      (fieldOfState? step1St? (fun st =>
        st.bytesSent == 1200 + (sHsD?.map (fun b => b.length) |>.getD 0) + 1200
          && st.bytesSent ≤ 3 * st.bytesReceived))
  , checkEq "initial/peer-completed-validation" (some true)
      (fieldOfState? step1St? allPeerCompleted)
  , checkEq "initial/well-formed" (some true)
      (fieldOfState? step1St? (fun st => decide (State.WellFormed st)))
  , checkEq "handshake/ok" (some true)
      (d.map (fun x => stepOkFlag x.step2Res?))
  , checkEq "handshake/actions-two-send" (some true)
      (actionsLengthOk? step2Acts? 2)
  , checkEq "handshake/done-header" (some true)
      (doneP.map (fun p => p.header.dcid == clientScid && p.header.spin == false
        && p.header.keyPhase == false))
  , checkEq "handshake/done-pn" (some 0) (doneP.map (fun p => p.fullPn))
  , checkEq "handshake/done-frames" (some true)
      (doneP.map (fun p => paddingFramesOk p.frames p.plaintext [Frame.handshakeDone]))
  , checkEq "handshake/ack-header" (some (some .handshake))
      (ackHsP.map (fun p => some p.header.headerType))
  , checkEq "handshake/ack-dcid" (some clientScid)
      (ackHsP.map (fun p => p.header.dcid))
  , checkEq "handshake/ack-scid" (some serverScid)
      (ackHsP.map (fun p => p.header.scid))
  , checkEq "handshake/ack-pn" (some 1) (ackHsP.map (fun p => p.fullPn))
  , checkEq "handshake/ack-frames" (some true)
      (match step2St?, ackHsP with
        | some st, some p => some (ackFramesMatch? st .handshake t1 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "handshake/status" (some .established)
      (fieldOfState? step2St? (fun st => st.status))
  , checkEq "handshake/complete" (some true)
      (fieldOfState? step2St? (fun st => st.handshakeComplete))
  , checkEq "handshake/confirmed" (some true)
      (fieldOfState? step2St? (fun st => st.handshakeConfirmed))
  , checkEq "handshake/peer-validated" (some true)
      (fieldOfState? step2St? (fun st => st.peerAddressValidated))
  , checkEq "handshake/peer-completed-validation" (some true)
      (fieldOfState? step2St? allPeerCompleted)
  , checkEq "handshake/peer-tp" (some (some rawClientTp))
      (fieldOfState? step2St? (fun st => st.peerTransportParameters))
  , checkEq "handshake/alpn" (some (some h3))
      (fieldOfState? step2St? (fun st => st.selectedAlpn))
  , checkEq "handshake/idle-min-negotiated" (some (some (t1 + 400_000_000)))
      (fieldOfState? step2St? (fun st => st.idleDeadline))
  , checkEq "handshake/last-activity" (some t1)
      (fieldOfState? step2St? (fun st => st.lastActivity))
  , checkEq "handshake/application-next-pn" (some 1)
      (fieldOfState? step2St? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "handshake/application-sent-frames" (some true)
      (fieldOfState? step2St? (fun st =>
        st.applicationSpace.sentFrames == [{ packetNumber := 0, frames := [Frame.handshakeDone] }]))
  , checkEq "handshake/application-recovery-one" (some true)
      (match step2St?, doneD? with
        | some st, some dbytes =>
            match st.applicationSpace.recovery.sent with
            | [p] => some (p.packetNumber == 0 && p.sentAt == t1
                && p.size == dbytes.length && p.ackEliciting)
            | _ => some false
        | _, _ => none)
  , checkEq "handshake/application-recovery-length" (some 1)
      (fieldOfState? step2St? (fun st => st.applicationSpace.recovery.sent.length))
  , checkEq "handshake/bytes-accounting" (some true)
      (match step1St?, step2St?, step2Acts? with
        | some pre, some post, some acts =>
            some (post.bytesSent == pre.bytesSent +
                    (sendDatagrams acts).foldl (fun acc bs => acc + bs.length) 0
              && post.bytesReceived == pre.bytesReceived +
                    (rawCHsBytes?.map (fun b => b.length)).getD 0)
        | _, _, _ => none)
  , checkEq "handshake/well-formed" (some true)
      (fieldOfState? step2St? (fun st => decide (State.WellFormed st)))
  , checkEq "illegal-handshake/frame-refused" (some (some (ConnectionError.codec .invalidFrame)))
      (d.map (fun x => x.badErr?))
  , checkEq "illegal-handshake/pre-unvalidated" (some false)
      (fieldOfState? step1St? (fun st => st.peerAddressValidated))
  , checkEq "illegal-handshake/status-unchanged" (some .handshaking)
      (fieldOfState? step1St? (fun st => st.status))
  , checkEq "padding-handshake/ok" (some true)
      (d.map (fun x => stepOkFlag x.validPadRes?))
  , checkEq "padding-handshake/validated" (some true)
      (d.map (fun x => x.validPadSt?.map (fun st => st.peerAddressValidated) |>.getD false))
  , checkEq "padding-handshake/status-handshaking" (some .handshaking)
      (d.map (fun x => x.validPadSt?.map (fun st => st.status) |>.getD .handshaking))
  , checkEq "padding-handshake/peer-completed" (some true)
      (d.map (fun x => x.validPadSt?.map allPeerCompleted |>.getD false))
  , checkEq "padding-handshake/idle-local-only"
      (some (some (t1 + 1_000_000_000)))
      (d.map (fun x => x.validPadSt?.bind (fun st => st.idleDeadline)))
  , checkEq "stream-recv/ok" (some true)
      (d.map (fun x => stepOkFlag x.recvRes?))
  , checkEq "stream-recv/one-ack" (some true) (actionsLengthOk? recvActs? 1)
  , checkEq "stream-recv/ack-header" (some true)
      (recvP.map (fun p => p.header.dcid == clientScid && p.header.spin == false
        && p.header.keyPhase == false))
  , checkEq "stream-recv/ack-pn-relation" (some true)
      (match recvPre?, recvP with
        | some pre, some p => some (p.fullPn == pre.applicationSpace.nextPacketNumber)
        | _, _ => none)
  , checkEq "stream-recv/ack-frames" (some true)
      (match recvSt?, recvP with
        | some st, some p => some (ackFramesMatch? st .application t2 p.plaintext p.frames)
        | _, _ => none)
  , checkEq "stream-recv/data-available" (some clientPayload)
      (fieldOfState? recvSt? (fun st => State.streamDataAvailable st sid0))
  , checkEq "stream-recv/accept-queue" (some [sid0])
      (fieldOfState? recvSt? (fun st => State.acceptedStreams st))
  , checkEq "stream-recv/idle-reset" (some (some (t2 + 400_000_000)))
      (fieldOfState? recvSt? (fun st => st.idleDeadline))
  , checkEq "stream-recv/last-activity" (some t2)
      (fieldOfState? recvSt? (fun st => st.lastActivity))
  , checkEq "stream-recv/well-formed" (some true)
      (fieldOfState? recvSt? (fun st => decide (State.WellFormed st)))
  , checkEq "accept/actions" (some true) (streamAcceptedActionOk accActs? sid0)
  , checkEq "read/stream-data-action" (some true)
      (firstStreamDataOk? readActs? sid0 clientPayload false)
  , checkEq "read/read-offset" (some clientPayload.length)
      (readSt?.bind (fun st =>
        match st.streams.findEntry sid0 with
        | some e => some e.readOffset
        | none => none))
  , checkEq "read/last-activity" (some (t2 + 2_000_000))
      (fieldOfState? readSt? (fun st => st.lastActivity))
  , checkEq "read/idle-deadline"
      (some (some (t2 + 2_000_000 + 400_000_000)))
      (fieldOfState? readSt? (fun st => st.idleDeadline))
  , checkEq "read/well-formed" (some true)
      (fieldOfState? readSt? (fun st => decide (State.WellFormed st)))
  , checkEq "open/actions" (some true) (streamAcceptedActionOk openActs? sid1)
  , checkEq "write/actions-one" (some true) (actionsLengthOk? writeActs? 1)
  , checkEq "write/dcid" (some clientScid) (writeP.map (fun p => p.header.dcid))
  , checkEq "write/pn-relation" (some true)
      (match writePre?, writeP with
        | some pre, some p => some (p.fullPn == pre.applicationSpace.nextPacketNumber)
        | _, _ => none)
  , checkEq "write/frames" (some true)
      (writeP.map (fun p => paddingFramesOk p.frames p.plaintext expectedServerStreamFrames))
  , checkEq "write/send-offset" (some serverPayload.length)
      (writeSt?.bind (fun st => streamSendOffset st sid1))
  , checkEq "write/idle-reset"
      (some (some (t2 + 4_000_000 + 400_000_000)))
      (fieldOfState? writeSt? (fun st => st.idleDeadline))
  , checkEq "write/last-activity" (some (t2 + 4_000_000))
      (fieldOfState? writeSt? (fun st => st.lastActivity))
  , checkEq "write/well-formed" (some true)
      (fieldOfState? writeSt? (fun st => decide (State.WellFormed st)))
  , checkEq "write/amp-invariant" (some true)
      (fieldOfState? writeSt? (fun st =>
        st.peerAddressValidated || decide (st.bytesSent ≤ 3 * st.bytesReceived)))
  ]

/-! ## Group 3: engine client and engine server explicit-time loop -/

private structure BaselineData where
  hsWorld : LoopWorld
  openPre : State FakeSession
  openActions : List Action
  writePre : State FakeSession
  writeSt : State FakeSession
  writeActions : List Action
  serverAfterRecv : State FakeSession
  readPre : State FakeSession
  readSt : State FakeSession
  readActions : List Action
  serverOpenPre : State FakeSession
  serverOpenActions : List Action
  serverWritePre : State FakeSession
  serverWriteSt : State FakeSession
  serverWriteActions : List Action
  clientAfterRecv : State FakeSession
  clientAcceptPre : State FakeSession
  clientAcceptActions : List Action
  clientReadPre : State FakeSession
  clientReadSt : State FakeSession
  clientReadActions : List Action
  final : LoopWorld

private def baselineScript : Option BaselineData := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  let (w1, actsOpenC) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let sidC ← match streamAcceptedOf actsOpenC with
    | some s => some s
    | none => none
  let writePre := w1.client
  let (w2, actsWriteC) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sidC clientPayload false) w1
  let writeSt := w2.client
  let w3 ← drainFuel 300 w2
  let serverAfterRecv := w3.server
  let (w4, actsAccS) ← serverEvent (w3.clock + 1_000_000) .acceptStream w3
  let readPre := w4.server
  let (w5, actsReadS) ← serverEvent (w4.clock + 1_000_000) (.readStream sidC 64) w4
  let readSt := w5.server
  let serverOpenPre := w5.server
  let (w6, actsOpenS) ← serverEvent (w5.clock + 1_000_000) (.openStream .bidi) w5
  let sidS ← match streamAcceptedOf actsOpenS with
    | some s => some s
    | none => none
  let serverWritePre := w6.server
  let (w7, actsWriteS) ← serverEvent (w6.clock + 1_000_000)
    (.writeStream sidS serverPayload false) w6
  let serverWriteSt := w7.server
  let w8 ← drainFuel 300 w7
  let clientAfterRecv := w8.client
  let clientAcceptPre := w8.client
  let (w9, actsAccC) ← clientEvent (w8.clock + 1_000_000) .acceptStream w8
  let clientReadPre := w9.client
  let (w10, actsReadC) ← clientEvent (w9.clock + 1_000_000) (.readStream sidS 64) w9
  let clientReadSt := w10.client
  let wFinal ← drainFuel 300 w10
  let _ := actsAccS
  let _ := actsAccC
  some
    { hsWorld := wHs
      openPre := w1.client
      openActions := actsOpenC
      writePre := writePre
      writeSt := writeSt
      writeActions := actsWriteC
      serverAfterRecv := serverAfterRecv
      readPre := readPre
      readSt := readSt
      readActions := actsReadS
      serverOpenPre := serverOpenPre
      serverOpenActions := actsOpenS
      serverWritePre := serverWritePre
      serverWriteSt := serverWriteSt
      serverWriteActions := actsWriteS
      clientAfterRecv := clientAfterRecv
      clientAcceptPre := clientAcceptPre
      clientAcceptActions := actsAccC
      clientReadPre := clientReadPre
      clientReadSt := clientReadSt
      clientReadActions := actsReadC
      final := wFinal }

private structure DuplicateData where
  hsWorld : LoopWorld
  serverAfterFirst : State FakeSession
  serverAfterDup : State FakeSession
  clientAfterFirstSrv : State FakeSession
  clientAfterDupSrv : State FakeSession
  serverFinal : State FakeSession
  clientFinal : State FakeSession
  final : LoopWorld

private def duplicateScript : Option DuplicateData := do
  let w0 ← initLoop
  let (pInit, wEmpty) ← takeFirstPending w0
  let wA ← deliverPending { pInit with deliverAt := 1_000_000 } wEmpty
  let wB ← deliverPending { pInit with deliverAt := 2_000_000 } wA
  let wHs ← drainFuel 300 wB
  let (w1, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 clientPayload false) w1
  let (pStream, w2q) ← takeFirstPending w2
  let w3 ← deliverPending pStream w2q
  let serverAfterFirst := w3.server
  let w4 ← deliverPending { pStream with deliverAt := pStream.deliverAt + 1_000_000 } w3
  let serverAfterDup := w4.server
  let w5 ← drainFuel 300 w4
  let (w6, _) ← serverEvent (w5.clock + 1_000_000) .acceptStream w5
  let (w7, _) ← serverEvent (w6.clock + 1_000_000) (.readStream sid0 64) w6
  let (w8, _) ← serverEvent (w7.clock + 1_000_000) (.openStream .bidi) w7
  let (w9, _) ← serverEvent (w8.clock + 1_000_000)
    (.writeStream sid1 serverPayload false) w8
  let (pSrvStream, w9q) ← takeMatchingPending pendingIsServerStream w9
  let w10 ← deliverPending pSrvStream w9q
  let clientAfterFirstSrv := w10.client
  let w11 ← deliverPending
    { pSrvStream with deliverAt := pSrvStream.deliverAt + 1_000_000 } w10
  let clientAfterDupSrv := w11.client
  let w12 ← drainFuel 300 w11
  let (w13, _) ← clientEvent (w12.clock + 1_000_000) .acceptStream w12
  let (w14, _) ← clientEvent (w13.clock + 1_000_000) (.readStream sid1 64) w13
  let wFinal ← drainFuel 300 w14
  some
    { hsWorld := wHs
      serverAfterFirst := serverAfterFirst
      serverAfterDup := serverAfterDup
      clientAfterFirstSrv := clientAfterFirstSrv
      clientAfterDupSrv := clientAfterDupSrv
      serverFinal := wFinal.server
      clientFinal := wFinal.client
      final := wFinal }

private structure ReorderData where
  hsWorld : LoopWorld
  serverAfterHigh : State FakeSession
  serverAfterLow : State FakeSession
  readOneRes? : Option (Except ConnectionError (State FakeSession × List Action))
  readTwoRes? : Option (Except ConnectionError (State FakeSession × List Action))
  readOneSt? : Option (State FakeSession)
  readTwoSt? : Option (State FakeSession)
  readOneTime : Time
  clientReadActions : List Action
  final : LoopWorld

private def reorderScript : Option ReorderData := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  let (w1, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 chunkA false) w1
  let (w3, _) ← clientEvent (w2.clock + 1_000_000)
    (.writeStream sid0 chunkB true) w2
  let (p1, w3a) ← takeFirstPending w3
  let (p2, w3b) ← takeFirstPending w3a
  let tReorder := 10_000_000
  let w4 ← deliverPending { p2 with deliverAt := tReorder } w3b
  let serverAfterHigh := w4.server
  let w5 ← deliverPending { p1 with deliverAt := tReorder + 1_000_000 } w4
  let serverAfterLow := w5.server
  let (w6, _) ← serverEvent (tReorder + 2_000_000) .acceptStream w5
  let readOneTime := tReorder + 3_000_000
  let (w7, actsReadOne) ← serverEvent readOneTime (.readStream sid0 64) w6
  let readOneRes? := some (.ok (w7.server, actsReadOne))
  let readOneSt? := some w7.server
  let (w8, actsReadTwo) ← serverEvent (tReorder + 4_000_000) (.readStream sid0 64) w7
  let readTwoRes? := some (.ok (w8.server, actsReadTwo))
  let readTwoSt? := some w8.server
  let (w9, _) ← serverEvent (tReorder + 5_000_000) (.openStream .bidi) w8
  let (w10, _) ← serverEvent (tReorder + 6_000_000)
    (.writeStream sid1 serverPayload false) w9
  let w11 ← drainFuel 300 w10
  let (w12, _) ← clientEvent (w11.clock + 1_000_000) .acceptStream w11
  let (w13, actsReadC) ← clientEvent (w12.clock + 1_000_000) (.readStream sid1 64) w12
  let wFinal ← drainFuel 300 w13
  some
    { hsWorld := wHs
      serverAfterHigh := serverAfterHigh
      serverAfterLow := serverAfterLow
      readOneRes? := readOneRes?
      readTwoRes? := readTwoRes?
      readOneSt? := readOneSt?
      readTwoSt? := readTwoSt?
      readOneTime := readOneTime
      clientReadActions := actsReadC
      final := wFinal }

private structure DelayData where
  delayInitTime : Time
  streamDelayTime : Time
  delayedInitState : State FakeSession
  delayedServerRecv : State FakeSession
  delayedTimerRes?: Option (Except ConnectionError (State FakeSession × List Action))
  immediateInitState : State FakeSession
  immediateServerRecv : State FakeSession
  final : LoopWorld

private def delayScript : Option DelayData := do
  let w0 ← initLoop
  let (pInit, w0q) ← takeFirstPending w0
  let delayInitTime := 50_000_000
  let w1 ← deliverPending { pInit with deliverAt := delayInitTime } w0q
  let delayedInitState := w1.server
  let wHs ← drainFuel 300 w1
  let (w2, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w3, _) ← clientEvent (w2.clock + 1_000_000)
    (.writeStream sid0 clientPayload false) w2
  let (pStream, w3q) ← takeFirstPending w3
  let streamDelayTime := pStream.deliverAt + 100_000_000
  let w4 ← deliverPending { pStream with deliverAt := streamDelayTime } w3q
  let delayedServerRecv := w4.server
  let timerTime := streamDelayTime + 1_000_000
  let delayedTimerRes? := some (stepResult delayedServerRecv loopServerScript timerTime
    .timerExpired)
  let (w5, _) ← serverEvent (streamDelayTime + 2_000_000) .acceptStream w4
  let (w6, _) ← serverEvent (streamDelayTime + 3_000_000) (.readStream sid0 64) w5
  let (w7, _) ← serverEvent (streamDelayTime + 4_000_000) (.openStream .bidi) w6
  let (w8, _) ← serverEvent (streamDelayTime + 5_000_000)
    (.writeStream sid1 serverPayload false) w7
  let w9 ← drainFuel 300 w8
  let (w10, _) ← clientEvent (w9.clock + 1_000_000) .acceptStream w9
  let (w11, _) ← clientEvent (w10.clock + 1_000_000) (.readStream sid1 64) w10
  let wFinal ← drainFuel 300 w11
  -- paired immediate control
  let i0 ← initLoop
  let (iPInit, i0q) ← takeFirstPending i0
  let i1 ← deliverPending { iPInit with deliverAt := 1_000_000 } i0q
  let immediateInitState := i1.server
  let iHs ← drainFuel 300 i1
  let (i2, _) ← clientEvent (iHs.clock + 1_000_000) (.openStream .bidi) iHs
  let (i3, _) ← clientEvent (i2.clock + 1_000_000)
    (.writeStream sid0 clientPayload false) i2
  let (iPStream, i3q) ← takeFirstPending i3
  let i4 ← deliverPending iPStream i3q
  let immediateServerRecv := i4.server
  some
    { delayInitTime := delayInitTime
      streamDelayTime := streamDelayTime
      delayedInitState := delayedInitState
      delayedServerRecv := delayedServerRecv
      delayedTimerRes? := delayedTimerRes?
      immediateInitState := immediateInitState
      immediateServerRecv := immediateServerRecv
      final := wFinal }

private def firstStreamDataIs (acts : List Action) (sid : StreamId) (data : Bytes)
    (fin : Bool) : Bool :=
  match acts with
  | Action.streamData s d f :: _ => s == sid && d == data && f == fin
  | _ => false

private def streamDataThenDatagram (acts : List Action) : Bool :=
  match acts with
  | _ :: Action.sendDatagram _ :: _ => true
  | _ => false

private def baselineCases : List CheckCase :=
  match baselineScript with
  | none => [checkBool "script/executed" false]
  | some x =>
      let hsWorld := x.hsWorld
      let final := x.final
      let writeP? := datagramAt? (some x.writeActions) 0
      let writeParsed :=
        match writeP? with
        | some bytes => parseShort? testPrimitives appKeysClient serverScid.length 0 bytes
        | none => none
      let serverReadOk := firstStreamDataIs x.readActions sid0 clientPayload false
      let clientReadOk := firstStreamDataIs x.clientReadActions sid1 serverPayload false
      let clientReadCreditOk := streamDataThenDatagram x.clientReadActions
      let serverReadCreditOk := streamDataThenDatagram x.readActions
      let serverWriteP? := parseShortFrom? (some appKeysServer) clientScid.length 0
        (datagramAt? (some x.serverWriteActions) 0)
      let clientReadCreditP? := parseShortFrom? (some appKeysClient) serverScid.length 0
        (datagramAt? (some x.clientReadActions) 0)
      let serverReadCreditP? := parseShortFrom? (some appKeysServer) clientScid.length 0
        (datagramAt? (some x.readActions) 0)
      let writeOk :=
        match writeParsed with
        | some p => paddingFramesOk p.frames p.plaintext
            [Frame.stream sid0.toVarint off0 false clientPayload]
            && p.fullPn == x.writePre.applicationSpace.nextPacketNumber
        | none => false
      let serverWriteOk :=
        match serverWriteP? with
        | some p => paddingFramesOk p.frames p.plaintext
            [Frame.stream sid1.toVarint off0 false serverPayload]
            && p.fullPn == x.serverWritePre.applicationSpace.nextPacketNumber
        | none => false
      let readCreditFramesSigOk :=
        match serverReadCreditP?, clientReadCreditP? with
        | some sp, some cp =>
            sp.frames.any (fun f => match f with
              | .maxStreamData s _ => s == sid0.toVarint
              | .maxData _ => true
              | _ => false)
            && cp.frames.any (fun f => match f with
              | .maxStreamData s _ => s == sid1.toVarint
              | .maxData _ => true
              | _ => false)
        | _, _ => false
      [ checkEq "handshake/client-ready" true (clientHandshakeReady hsWorld.client)
      , checkEq "handshake/server-ready" true (serverHandshakeReady hsWorld.server)
      , checkEq "handshake/server-validated-trace" true
          (hsWorld.serverStates.any (fun st => st.peerAddressValidated)
            && hsWorld.serverStates.head?.map
              (fun st => st.peerAddressValidated) == some true)
      , checkEq "handshake/initial-server-unvalidated" true
          (hsWorld.serverStates.reverse.head?.map
            (fun st => !st.peerAddressValidated) == some true)
      , checkEq "handshake/well-formed" true (worldWellFormed hsWorld)
      , checkEq "handshake/server-amp-held" true (serverAmpHeld hsWorld)
      , checkEq "handshake/done-sent-once" 1
          (handshakeDoneDatagramCount hsWorld.serverActions)
      , checkEq "handshake/done-sent-frames" true
          (serverHandshakeDoneSentFramesOk hsWorld.serverTrace)
      , checkEq "handshake/done-recovery" true
          (serverHandshakeDoneRecoveryOk hsWorld.serverTrace)
      , checkEq "handshake/client-confirmation-trace" true
          (handshakeDoneReceiptOk hsWorld.clientTrace)
      , checkEq "handshake/idle-deadline-relations" true
          (idleDeadlineRelation final.client loopIdleNs
            && idleDeadlineRelation final.server loopIdleNs)
      , checkEq "open/sid" true (streamAcceptedOf x.openActions == some sid0)
      , checkEq "write/one-send" true ((sendDatagrams x.writeActions).length == 1)
      , checkEq "write/pn-relation" true
          (match writeParsed with
            | some p => p.fullPn == x.writePre.applicationSpace.nextPacketNumber
            | none => false)
      , checkEq "write/frames" true writeOk
      , checkEq "write/idle-relation" true
          (idleDeadlineRelation x.writeSt loopIdleNs)
      , checkEq "write/bytes-accounting" true
          (x.writeSt.bytesSent == x.writePre.bytesSent +
              ((writeP?).map (fun bs => bs.length)).getD 0)
      , checkEq "server-recv/stream-available" clientPayload
          (State.streamDataAvailable x.serverAfterRecv sid0)
      , checkEq "server-recv/idle-relation" true
          (idleDeadlineRelation x.serverAfterRecv loopIdleNs)
      , checkEq "server-read/payload" true serverReadOk
      , checkEq "server-read/credit-action" true serverReadCreditOk
      , checkEq "server-read/read-offset" clientPayload.length
          (match x.serverOpenPre.streams.findEntry sid0 with
            | some e => e.readOffset
            | none => 0)
      , checkEq "server-read/credit-frames" true
          (match serverReadCreditP? with
            | some p => p.frames.any (fun f => match f with
                | .maxStreamData s _ => s == sid0.toVarint
                | .maxData _ => true
                | _ => false)
            | none => false)
      , checkEq "server-open/sid" true
          (streamAcceptedOf x.serverOpenActions == some sid1)
      , checkEq "server-write/one-send" true
          ((sendDatagrams x.serverWriteActions).length == 1)
      , checkEq "server-write/frames" true serverWriteOk
      , checkEq "server-write/idle-relation" true
          (idleDeadlineRelation x.serverWriteSt loopIdleNs)
      , checkEq "client-recv/stream-available" serverPayload
          (State.streamDataAvailable x.clientAfterRecv sid1)
      , checkEq "client-accept/action" true
          (streamAcceptedOf x.clientAcceptActions == some sid1)
      , checkEq "client-read/payload" true clientReadOk
      , checkEq "client-read/credit-action" true clientReadCreditOk
      , checkEq "client-read/credit-frames" true readCreditFramesSigOk
      , checkEq "client-read/read-offset" serverPayload.length
          (match x.clientReadSt.streams.findEntry sid1 with
            | some e => e.readOffset
            | none => 0)
      , checkEq "client-read/idle-relation" true
          (idleDeadlineRelation x.clientReadSt loopIdleNs)
      , checkEq "final/well-formed" true (worldWellFormed final)
      , checkEq "final/server-amp-held" true (serverAmpHeld final)
      , checkEq "final/client-ready" true (clientHandshakeReady final.client)
      , checkEq "final/server-ready" true (serverHandshakeReady final.server)
      , checkEq "final/no-close-info" true
          (final.client.closeInfo.isNone && final.server.closeInfo.isNone)
      , checkEq "final/idle-relations" true
          (idleDeadlineRelation final.client loopIdleNs
            && idleDeadlineRelation final.server loopIdleNs)
      , checkEq "final/streams-client" true
          (final.client.streams.sendFlow.total == serverPayload.length
            && final.client.streams.recvFlow.total == clientPayload.length)
      , checkEq "final/streams-server" true
          (final.server.streams.sendFlow.total == serverPayload.length
            && final.server.streams.recvFlow.total == clientPayload.length)
      , checkEq "final/accept-queues-empty" true
          (final.client.streams.acceptQueue == []
            && final.server.streams.acceptQueue == [])
      , checkEq "final/read-offsets" true
          ((match final.client.streams.findEntry sid1 with
              | some e => e.readOffset == serverPayload.length
              | none => false)
            && (match final.server.streams.findEntry sid0 with
              | some e => e.readOffset == clientPayload.length
              | none => false))
      , checkEq "final/handshake-done-once" 1
          (handshakeDoneDatagramCount final.serverActions)
      ]

private def duplicateCases : List CheckCase :=
  let d := duplicateScript
  let final? := d.map (fun x => x.final)
  [ checkEq "handshake/ready" (some true)
      (d.map (fun x => clientHandshakeReady x.hsWorld.client
        && serverHandshakeReady x.hsWorld.server))
  , checkEq "handshake/well-formed" (some true)
      (d.map (fun x => worldWellFormed x.hsWorld))
  , checkEq "stream-recv/ack-ranges-unchanged" (some true)
      (d.map (fun x => x.serverAfterDup.applicationSpace.ack ==
        x.serverAfterFirst.applicationSpace.ack))
  , checkEq "stream-recv/data-unchanged" (some true)
      (d.map (fun x =>
        State.streamDataAvailable x.serverAfterDup sid0 ==
          State.streamDataAvailable x.serverAfterFirst sid0
        && State.streamDataAvailable x.serverAfterDup sid0 == clientPayload))
  , checkEq "stream-recv/recv-stats-unchanged" (some true)
      (d.map (fun x =>
        entryRecvStats x.serverAfterDup sid0 == entryRecvStats x.serverAfterFirst sid0))
  , checkEq "server-stream/ack-ranges-unchanged" (some true)
      (d.map (fun x =>
        x.clientAfterDupSrv.applicationSpace.ack ==
          x.clientAfterFirstSrv.applicationSpace.ack))
  , checkEq "server-stream/data-unchanged" (some true)
      (d.map (fun x =>
        State.streamDataAvailable x.clientAfterDupSrv sid1 == serverPayload
          && State.streamDataAvailable x.clientAfterFirstSrv sid1 == serverPayload))
  , checkEq "final/well-formed" (some true)
      (final?.map worldWellFormed)
  , checkEq "final/client-ready" (some true)
      (final?.map (fun w => clientHandshakeReady w.client))
  , checkEq "final/server-ready" (some true)
      (final?.map (fun w => serverHandshakeReady w.server))
  , checkEq "final/stream-data" (some true)
      (final?.map (fun w =>
        State.streamDataAvailable w.server sid0 == []
        && State.streamDataAvailable w.client sid1 == []
        && w.server.streams.recvFlow.total == clientPayload.length
        && w.client.streams.recvFlow.total == serverPayload.length))
  , checkEq "final/read-offsets" (some true)
      (final?.map (fun w =>
        (match w.server.streams.findEntry sid0 with
          | some e => e.readOffset == clientPayload.length
          | none => false)
        && (match w.client.streams.findEntry sid1 with
          | some e => e.readOffset == serverPayload.length
          | none => false)))
  , checkEq "final/server-amp-held" (some true)
      (final?.map serverAmpHeld)
  , checkEq "final/handshake-done-once" (some 1)
      (final?.map (fun w => handshakeDoneDatagramCount w.serverActions))
  ]

private def reorderCases : List CheckCase :=
  let d := reorderScript
  let highAck? := d.map (fun x =>
    match x.serverAfterHigh.streams.findEntry sid0 with
    | some e => e.recv.contiguous == 0
        && e.recv.stream.highestOffset == chunkA.length + chunkB.length
    | none => false)
  let lowAck? := d.map (fun x =>
    match x.serverAfterLow.streams.findEntry sid0 with
    | some e => e.recv.contiguous == chunkA.length + chunkB.length
    | none => false)
  let highAvail? := d.map (fun x =>
    State.streamDataAvailable x.serverAfterHigh sid0 == [])
  let lowAvail? := d.map (fun x =>
    State.streamDataAvailable x.serverAfterLow sid0 == chunkA ++ chunkB)
  let gapMerged? := d.map (fun x =>
    let highAck := x.serverAfterHigh.applicationSpace.ack
    let lowAck := x.serverAfterLow.applicationSpace.ack
    let pnHigh := x.serverAfterHigh.applicationSpace.nextPacketNumber
    -- the received client application packet numbers are below nextPacketNumber;
    -- the higher packet was received alone first and the lower one arrived second.
    highAck.ranges.length ≥ lowAck.ranges.length
      && ackContains lowAck (x.serverAfterLow.applicationSpace.ack.largestReceived.getD 0)
      && (x.serverAfterHigh.applicationSpace.ack.ranges.length > 1
          || x.serverAfterLow.applicationSpace.ack.ranges.length == 1))
  let readOne? := (d.bind (fun x => x.readOneRes?)).map (fun r =>
    match r with
    | .ok (_, acts) => acts.any (fun act =>
        match act with
        | .streamData s data fin => s == sid0 && data == chunkA ++ chunkB && fin
        | _ => false)
    | .error _ => false)
  let readTwo? := (d.bind (fun x => x.readTwoRes?)).map (fun r =>
    match r with
    | .ok (_, acts) => acts.any (fun act =>
        match act with
        | .streamData s data fin => s == sid0 && data == [] && !fin
        | _ => false)
    | .error _ => false)
  let clientRead? := d.map (fun x =>
    match streamDataActionOf x.clientReadActions with
    | some (s, data, fin) => s == sid1 && data == serverPayload && !fin
    | none => false)
  let finalReady? := d.map (fun x =>
    clientHandshakeReady x.final.client && serverHandshakeReady x.final.server
      && worldWellFormed x.final && serverAmpHeld x.final
      && x.final.client.closeInfo.isNone && x.final.server.closeInfo.isNone)
  let finalStreams? := d.map (fun x =>
    x.final.server.streams.recvFlow.total == chunkA.length + chunkB.length
      && x.final.client.streams.recvFlow.total == serverPayload.length
      && x.final.client.streams.sendFlow.total == chunkA.length + chunkB.length
      && x.final.server.streams.sendFlow.total == serverPayload.length
      && x.final.server.streams.acceptQueue == []
      && x.final.client.streams.acceptQueue == []
      && idleDeadlineRelation x.final.client loopIdleNs
      && idleDeadlineRelation x.final.server loopIdleNs)
  [ checkEq "handshake/ready" (some true)
      (d.map (fun x => clientHandshakeReady x.hsWorld.client
        && serverHandshakeReady x.hsWorld.server))
  , checkEq "reorder/high-gap-contiguous" (some true) highAck?
  , checkEq "reorder/high-gap-available" (some true) highAvail?
  , checkEq "reorder/low-merged-contiguous" (some true) lowAck?
  , checkEq "reorder/low-merged-available" (some true) lowAvail?
  , checkEq "reorder/ack-ranges-merge" (some true) gapMerged?
  , checkEq "reorder/read-exact-once" (some true) readOne?
  , checkEq "reorder/read-fin-once" (some true) readTwo?
  , checkEq "reorder/read-idle-reset" (some true)
      (d.map (fun x => match x.readOneSt? with
        | some st => st.lastActivity == x.readOneTime
            && idleDeadlineRelation st loopIdleNs
        | none => false))
  , checkEq "reorder/client-response-read" (some true) clientRead?
  , checkEq "reorder/final-ready" (some true) finalReady?
  , checkEq "reorder/final-streams-and-idle" (some true) finalStreams?
  , checkEq "reorder/well-formed" (some true)
      (d.map (fun x => decide (State.WellFormed x.serverAfterLow)
        && decide (State.WellFormed x.serverAfterHigh)))
  ]

private def delayCases : List CheckCase :=
  let d := delayScript
  [ checkEq "delay/init-last-activity" (some true)
      (d.map (fun x => x.delayedInitState.lastActivity == x.delayInitTime))
  , checkEq "delay/init-idle-deadline" (some true)
      (d.map (fun x => x.delayedInitState.idleDeadline ==
        some (x.delayInitTime + loopIdleNs)))
  , checkEq "delay/stream-last-activity" (some true)
      (d.map (fun x => x.delayedServerRecv.lastActivity == x.streamDelayTime))
  , checkEq "delay/stream-idle-deadline" (some true)
      (d.map (fun x => idleDeadlineRelation x.delayedServerRecv loopIdleNs))
  , checkEq "delay/immediate-earlier-deadline" (some true)
      (d.map (fun x =>
        match x.immediateInitState.idleDeadline, x.delayedInitState.idleDeadline with
        | some a, some b => a < b
        | _, _ => false))
  , checkEq "delay/immediate-stream-earlier" (some true)
      (d.map (fun x =>
        match x.immediateServerRecv.idleDeadline, x.delayedServerRecv.idleDeadline with
        | some a, some b => a < b
        | _, _ => false))
  , checkEq "delay/timer-before-deadline-rearms" (some true)
      (d.map (fun x =>
        match x.delayedTimerRes? with
        | some r =>
            match r with
            | .ok (_, acts) =>
                match x.delayedServerRecv.idleDeadline with
                | some deadline => acts == [.armTimer deadline]
                | none => false
            | .error _ => false
        | none => false))
  , checkEq "delay/final-ready" (some true)
      (d.map (fun x => clientHandshakeReady x.final.client
        && serverHandshakeReady x.final.server))
  , checkEq "delay/final-stream-data" (some true)
      (d.map (fun x =>
        x.final.server.streams.recvFlow.total == clientPayload.length
          && x.final.client.streams.recvFlow.total == serverPayload.length))
  , checkEq "delay/final-well-formed" (some true)
      (d.map (fun x => worldWellFormed x.final))
  , checkEq "delay/final-idle-relations" (some true)
      (d.map (fun x =>
        idleDeadlineRelation x.final.client loopIdleNs
          && idleDeadlineRelation x.final.server loopIdleNs))
  ]

/-! ## Group 4: explicit-time loop with handshake and stream loss -/

private structure HandshakeLossData where
  serverBeforeTimer : State FakeSession
  pto : Option Time
  timerRes? : Option (Except ConnectionError (State FakeSession × List Action))
  timerActs? : Option (List Action)
  probeDatagram? : Option Bytes
  retransPre? : Option (State FakeSession)
  retransRes? : Option (Except ConnectionError (State FakeSession × List Action))
  retransActs? : Option (List Action)
  retransDatagram? : Option Bytes
  final : LoopWorld
  baselineFinal? : Option LoopWorld

private def handshakeLossScript : Option HandshakeLossData := do
  let w0 ← initLoop
  let (pInit, w0q) ← takeFirstPending w0
  -- deliver client Initial to server at explicit time 1ms
  let w1 ← deliverPending { pInit with deliverAt := 1_000_000 } w0q
  -- extract server Initial crypto, server Handshake, and server Initial ACK respectively
  let (pSInit, w1a) ← takeMatchingPending pendingIsInitialServerCrypto w1
  let (pSHs, w1b) ← takeMatchingPending pendingIsServerHandshake w1a
  let (pSAck, w1c) ← takeMatchingPending pendingIsServerInitialAck w1b
  -- deliver server Initial to client at 2ms; drop server Handshake; deliver ACK at 2ms
  let w2 ← deliverPending { pSInit with deliverAt := 2_000_000 } w1c
  let w3 ← deliverPending { pSAck with deliverAt := 2_000_000 } w2
  -- deliver client's resulting Initial ACK to server
  let (pClientAck, w3q) ← takeMatchingPending (fun p =>
    match parseLong? testPrimitives initialClientKeys 0 p.bytes with
    | some parsed => parsed.header.headerType == .initial
    | none => false) w3
  let w4 ← deliverPending { pClientAck with deliverAt := 3_000_000 } w3q
  let _ := pSHs
  let serverBeforeTimer := w4.server
  let pto := State.ptoDeadline serverBeforeTimer .handshake
  let ptoTime ← pto
  let timerRes? := some (stepResult serverBeforeTimer loopServerScript ptoTime
    .timerExpired)
  let timerActs? := actionsOf? timerRes?
  let serverAfterTimer? := stateOf? timerRes?
  let probeDatagram? := datagramAt? timerActs? 0
  -- deliver PTO probe to client
  let w5? :=
    match serverAfterTimer?, probeDatagram? with
    | some st, some probe =>
        deliverPending { deliverAt := ptoTime + 1_000_000, toClient := true,
                         bytes := probe } { w4 with server := st }
    | _, _ => none
  let w5 ← w5?
  -- extract client's handshake ACK for the probe
  let (pClientHsAck, w5q) ← takeMatchingPending (fun p =>
    match parseLong? testPrimitives hsKeysClient 0 p.bytes with
    | some parsed => parsed.header.headerType == .handshake
    | none => false) w5
  let ackTime := ptoTime + 100_000_000
  let w6 ← deliverPending { pClientHsAck with deliverAt := ackTime } w5q
  let retransPre? := some w5.server
  let retransActs? := some (match w6.serverTrace with
    | entry :: _ => entry.actions
    | [] => [])
  let retransDatagram? := datagramAt? retransActs? 0
  -- deliver retransmission and drain remaining handshake exchange
  let w7? :=
    match retransDatagram? with
    | some rd =>
        deliverPending { deliverAt := ackTime + 1_000_000, toClient := true,
                         bytes := rd } w6
    | none => none
  let w7 ← w7?
  let wHs ← drainFuel 400 w7
  -- stream exchange on recovered handshake
  let (w8, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w9, _) ← clientEvent (w8.clock + 1_000_000)
    (.writeStream sid0 clientPayload false) w8
  let w10 ← drainFuel 300 w9
  let (w11, _) ← serverEvent (w10.clock + 1_000_000) .acceptStream w10
  let (w12, _) ← serverEvent (w11.clock + 1_000_000) (.readStream sid0 64) w11
  let (w13, _) ← serverEvent (w12.clock + 1_000_000) (.openStream .bidi) w12
  let (w14, _) ← serverEvent (w13.clock + 1_000_000)
    (.writeStream sid1 serverPayload false) w13
  let w15 ← drainFuel 300 w14
  let (w16, _) ← clientEvent (w15.clock + 1_000_000) .acceptStream w15
  let (w17, _) ← clientEvent (w16.clock + 1_000_000) (.readStream sid1 64) w16
  let wFinal ← drainFuel 300 w17
  some
    { serverBeforeTimer := serverBeforeTimer
      pto := pto
      timerRes? := timerRes?
      timerActs? := timerActs?
      probeDatagram? := probeDatagram?
      retransPre? := retransPre?
      retransRes? := none
      retransActs? := retransActs?
      retransDatagram? := retransDatagram?
      final := wFinal
      baselineFinal? := baselineScript.map (fun x => x.final) }

private structure StreamLossData where
  lastWriteTime : Time
  serverLaterReceiveTime : Time
  clientAfterAllWrites : State FakeSession
  droppedDatagram : Pending
  droppedParsed? : Option ParsedShort
  serverAfterLater : State FakeSession
  retransPre? : Option (State FakeSession)
  retransDatagram? : Option Bytes
  retransParsed? : Option ParsedShort
  serverAfterRetrans : State FakeSession
  readActions : List Action
  final : LoopWorld
  pairedFinal? : Option LoopWorld
  pairedReadActions : List Action

private def streamLossScript : Option StreamLossData := do
  let w0 ← initLoop
  let wHs ← drainFuel 300 w0
  let (w1, _) ← clientEvent (wHs.clock + 1_000_000) (.openStream .bidi) wHs
  let (w2, _) ← clientEvent (w1.clock + 1_000_000)
    (.writeStream sid0 chunkA false) w1
  let (w3, _) ← clientEvent (w2.clock + 1_000_000)
    (.writeStream sid0 chunkB false) w2
  let (w4, _) ← clientEvent (w3.clock + 1_000_000)
    (.writeStream sid0 chunkC false) w3
  let lastWriteTime := w4.clock + 1_000_000
  let (w5, _) ← clientEvent lastWriteTime
    (.writeStream sid0 chunkD false) w4
  let clientAfterAllWrites := w5.client
  let (p1, w5a) ← takeFirstPending w5
  let (p2, w5b) ← takeFirstPending w5a
  let (p3, w5c) ← takeFirstPending w5b
  let (p4, w5d) ← takeFirstPending w5c
  -- drop p1; deliver p2, p3, p4 to server
  let w6 ← deliverPending p2 w5d
  let w7 ← deliverPending p3 w6
  let w8 ← deliverPending p4 w7
  let serverAfterLater := w8.server
  let serverLaterReceiveTime := p4.deliverAt
  -- deliver the three server ACK datagrams to client; the third declares p1 lost
  let w9 ← drainExactly 3 w8
  let retransPre? := some w9.client
  let (pRetrans, w9q) ← takeFirstPending w9
  let retransDatagram? := some pRetrans.bytes
  -- deliver retransmission to server
  let w10 ← deliverPending pRetrans w9q
  let serverAfterRetrans := w10.server
  let w11 ← drainFuel 300 w10
  let (w12, _) ← serverEvent (w11.clock + 1_000_000) .acceptStream w11
  let (w13, actsRead) ← serverEvent (w12.clock + 1_000_000) (.readStream sid0 64) w12
  let wFinal ← drainFuel 300 w13
  -- paired no-loss control with all four chunks delivered in order
  let c0 ← initLoop
  let cHs ← drainFuel 300 c0
  let (c1, _) ← clientEvent (cHs.clock + 1_000_000) (.openStream .bidi) cHs
  let (c2, _) ← clientEvent (c1.clock + 1_000_000)
    (.writeStream sid0 chunkA false) c1
  let (c3, _) ← clientEvent (c2.clock + 1_000_000)
    (.writeStream sid0 chunkB false) c2
  let (c4, _) ← clientEvent (c3.clock + 1_000_000)
    (.writeStream sid0 chunkC false) c3
  let (c5, _) ← clientEvent (c4.clock + 1_000_000)
    (.writeStream sid0 chunkD false) c4
  let c6 ← drainFuel 300 c5
  let (c7, _) ← serverEvent (c6.clock + 1_000_000) .acceptStream c6
  let (c8, pairedReadActions) ← serverEvent (c7.clock + 1_000_000) (.readStream sid0 64) c7
  let cFinal ← drainFuel 300 c8
  some
    { lastWriteTime := lastWriteTime
      serverLaterReceiveTime := serverLaterReceiveTime
      clientAfterAllWrites := clientAfterAllWrites
      droppedDatagram := p1
      droppedParsed? := parseClientShort? p1.bytes
      serverAfterLater := serverAfterLater
      retransPre? := retransPre?
      retransDatagram? := retransDatagram?
      retransParsed? := retransDatagram?.bind parseClientShort?
      serverAfterRetrans := serverAfterRetrans
      readActions := actsRead
      final := wFinal
      pairedFinal? := some cFinal
      pairedReadActions := pairedReadActions }

private def handshakeLossCases : List CheckCase :=
  let d := handshakeLossScript
  let b := baselineScript.map (fun x => x.final)
  let _ := b
  let timerOk? := d.map (fun x =>
    match x.timerRes? with
    | some r =>
        match r with
        | .ok _ => true
        | .error _ => false
    | none => false)
  let probeParsed? := d.bind (fun x =>
    match x.probeDatagram? with
    | some bs => parseLong? testPrimitives hsKeysServer 0 bs
    | none => none)
  let probePtoRelation? := d.map (fun x =>
    match x.pto, x.probeDatagram? with
    | some ptoTime, some bs =>
        match parseLong? testPrimitives hsKeysServer 0 bs with
        | some parsed =>
            parsed.header.headerType == .handshake
              && parsed.fullPn == 1
              && parsed.header.dcid == clientScid
              && parsed.header.scid == serverScid
              && parsed.frames.any (fun f => f == Frame.ping)
        | none => false
    | _, _ => false)
  let retransParsed? := d.bind (fun x =>
    match x.retransDatagram? with
    | some bs => parseLong? testPrimitives hsKeysServer 0 bs
    | none => none)
  let retransRelation? := d.map (fun x =>
    match x.retransDatagram?, x.retransPre? with
    | some bs, some pre =>
        match parseLong? testPrimitives hsKeysServer 0 bs with
        | some parsed =>
            parsed.header.headerType == .handshake
              && parsed.fullPn == pre.handshakeSpace.nextPacketNumber
              && parsed.header.dcid == clientScid
              && parsed.header.scid == serverScid
              && paddingFramesOk parsed.frames parsed.plaintext
                  [Frame.crypto off0 sHs]
        | none => false
    | _, _ => false)
  let recovered? := d.map (fun x => clientHandshakeReady x.final.client
    && serverHandshakeReady x.final.server)
  let parity? := d.map (fun x =>
    match x.baselineFinal? with
    | some base =>
        State.streamDataAvailable x.final.server sid0 == []
          && State.streamDataAvailable x.final.client sid1 == []
          && x.final.server.streams.recvFlow.total == base.server.streams.recvFlow.total
          && x.final.client.streams.recvFlow.total == base.client.streams.recvFlow.total
          && x.final.server.streams.sendFlow.total == base.server.streams.sendFlow.total
          && x.final.client.streams.sendFlow.total == base.client.streams.sendFlow.total
          && x.final.client.handshakeConfirmed && x.final.server.handshakeConfirmed
          && x.final.client.closeInfo.isNone && x.final.server.closeInfo.isNone
    | none => false)
  let retransCount? := d.map (fun x =>
    match x.retransDatagram?, x.retransPre? with
    | some _, some _ => true
    | _, _ => false)
  [ checkEq "handshake-loss/pto-present" (some true)
      (d.map (fun x => x.pto.isSome))
  , checkEq "handshake-loss/timer-ok" (some true) timerOk?
  , checkEq "handshake-loss/probe-ping" (some true) probePtoRelation?
  , checkEq "handshake-loss/probe-header" (some true)
      (probeParsed?.map (fun p => p.header.headerType == .handshake
        && p.frames.any (fun f => f == Frame.ping)))
  , checkEq "handshake-loss/retrans-present" (some true) retransCount?
  , checkEq "handshake-loss/retrans-crypto" (some true) retransRelation?
  , checkEq "handshake-loss/retrans-pn-new-packet" (some true)
      (d.map (fun x =>
        match x.retransDatagram?, x.retransPre? with
        | some bs, some pre =>
            match parseLong? testPrimitives hsKeysServer 0 bs with
            | some parsed => parsed.fullPn == pre.handshakeSpace.nextPacketNumber
              && pre.handshakeSpace.nextPacketNumber > 0
            | none => false
        | _, _ => false))
  , checkEq "handshake-loss/recovered-ready" (some true) recovered?
  , checkEq "handshake-loss/final-well-formed" (some true)
      (d.map (fun x => worldWellFormed x.final))
  , checkEq "handshake-loss/amp-held" (some true)
      (d.map (fun x => serverAmpHeld x.final))
  , checkEq "handshake-loss/final-parity-with-baseline" (some true) parity?
  , checkEq "handshake-loss/done-sent-once" (some 1)
      (d.map (fun x => handshakeDoneDatagramCount x.final.serverActions))
  , checkEq "handshake-loss/final-idle-relations" (some true)
      (d.map (fun x => idleDeadlineRelation x.final.client loopIdleNs
        && idleDeadlineRelation x.final.server loopIdleNs))
  ]

private def streamLossCases : List CheckCase :=
  let d := streamLossScript
  let parsed? := d.bind (fun x => x.droppedParsed?)
  let retransParsed? := d.bind (fun x => x.retransParsed?)
  let payloadAll := chunkA ++ chunkB ++ chunkC ++ chunkD
  let droppedAbsent? := d.map (fun x =>
    let pn := x.droppedParsed?.map (fun p => p.fullPn) |>.getD 0
    !ackContains x.serverAfterLater.applicationSpace.ack pn)
  let droppedPn? := parsed?.map (fun p => p.fullPn)
  let senderRetainsBeforeAck? := d.map (fun x =>
    match droppedPn? with
    | some pn =>
        x.clientAfterAllWrites.applicationSpace.recovery.sent.any
            (fun p => p.packetNumber == pn)
          && (match x.retransPre? with
              | some pre => !pre.applicationSpace.recovery.sent.any
                  (fun p => p.packetNumber == pn)
              | none => false)
    | none => false)
  let retransFramesOk? := d.map (fun x =>
    match x.droppedParsed?, x.retransParsed? with
    | some dropped, some retrans =>
        retrans.fullPn == dropped.fullPn + 4
          && retrans.header.dcid == serverScid
          && paddingFramesOk retrans.frames retrans.plaintext
              [Frame.stream sid0.toVarint off0 false chunkA]
    | _, _ => false)
  let retransNewPn? := d.map (fun x =>
    match x.droppedParsed?, x.retransParsed? with
    | some dropped, some retrans => retrans.fullPn > dropped.fullPn
    | _, _ => false)
  let readExact? := d.map (fun x =>
    State.streamDataAvailable x.final.server sid0 == []
      && (match x.final.server.streams.findEntry sid0 with
          | some e => e.readOffset == payloadAll.length
              && e.recv.contiguous == payloadAll.length
          | none => false))
  let readActionOk? := d.map (fun x =>
    match streamDataActionOf x.readActions with
    | some (sid, data, fin) => sid == sid0 && data == payloadAll && !fin
    | none => false)
  let idleResetAlongScript? := d.map (fun x =>
    x.clientAfterAllWrites.lastActivity == x.lastWriteTime
      && idleDeadlineRelation x.clientAfterAllWrites loopIdleNs
      && x.serverAfterLater.lastActivity == x.serverLaterReceiveTime
      && idleDeadlineRelation x.serverAfterLater loopIdleNs
      && (match x.retransPre? with
          | some pre => idleDeadlineRelation pre loopIdleNs
          | none => false)
      && idleDeadlineRelation x.final.client loopIdleNs
      && idleDeadlineRelation x.final.server loopIdleNs)
  let paired? := d.map (fun x =>
    match x.pairedFinal? with
    | some paired =>
        x.final.server.streams.recvFlow.total == paired.server.streams.recvFlow.total
          && x.final.server.streams.recvFlow.total == payloadAll.length
          && x.final.server.streams.sendFlow.total == paired.server.streams.sendFlow.total
          && State.streamDataAvailable x.final.server sid0 ==
              State.streamDataAvailable paired.server sid0
          && (match x.readActions, x.pairedReadActions with
              | acts, pairedActs =>
                  match streamDataActionOf acts, streamDataActionOf pairedActs with
                  | some (s1, d1, f1), some (s2, d2, f2) =>
                      s1 == s2 && d1 == d2 && f1 == f2 && d1 == payloadAll
                  | _, _ => false)
    | none => false)
  [ checkEq "stream-loss/dropped-header" (some true)
      (parsed?.map (fun p => p.header.dcid == serverScid && p.header.spin == false))
  , checkEq "stream-loss/dropped-frame" (some true)
      (parsed?.map (fun p => paddingFramesOk p.frames p.plaintext
        [Frame.stream sid0.toVarint off0 false chunkA]))
  , checkEq "stream-loss/dropped-absent-from-ack" (some true) droppedAbsent?
  , checkEq "stream-loss/sender-retains-until-ack" (some true) senderRetainsBeforeAck?
  , checkEq "stream-loss/retrans-new-pn" (some true) retransNewPn?
  , checkEq "stream-loss/retrans-same-frame" (some true) retransFramesOk?
  , checkEq "stream-loss/read-exact" (some true) readExact?
  , checkEq "stream-loss/read-action-exact" (some true) readActionOk?
  , checkEq "stream-loss/server-well-formed" (some true)
      (d.map (fun x => decide (State.WellFormed x.final.server)))
  , checkEq "stream-loss/client-well-formed" (some true)
      (d.map (fun x => decide (State.WellFormed x.final.client)))
  , checkEq "stream-loss/paired-control-parity" (some true) paired?
  , checkEq "stream-loss/final-ready" (some true)
      (d.map (fun x => clientHandshakeReady x.final.client
        && serverHandshakeReady x.final.server))
  , checkEq "stream-loss/idle-relations" (some true) idleResetAlongScript?
  , checkEq "stream-loss/no-dup-bytes" (some true)
      (d.map (fun x => x.final.server.streams.recvFlow.total == payloadAll.length))
  ]

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/exchange-raw-peer-client",
      cases := rawClientCases }
  , { name := "contract/connection-engine/exchange-raw-peer-server",
      cases := rawServerCases }
  , { name := "contract/connection-engine/exchange-loop",
      cases := baselineCases ++ duplicateCases ++ reorderCases ++ delayCases }
  , { name := "contract/connection-engine/exchange-loss",
      cases := handshakeLossCases ++ streamLossCases }
  ]

end Exchange
end ConnectionEngine
end Contracts
end QuicCheck
