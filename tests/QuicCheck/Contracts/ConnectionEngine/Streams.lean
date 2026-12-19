import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for connection-engine stream multiplexing and flow control

Public-API checks through `Quic.Connection.Engine` for local and peer stream opening and
acceptance, contiguous stream-data reassembly and read credit replenishment, STREAM frame
writes within per-stream and connection send limits, stream reset and stop-sending
transitions, flow-control updates and blocked-frame responses, and multiplexed stream
accounting. Deterministic cryptographic primitives and a pure scripted fake handshake
session keep every check independent of clocks, sockets, and native code.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine
namespace Streams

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
private def cidA : Bytes := [0x09, 0x0a]
private def tokenA : Bytes := List.replicate 16 (0xa1 : UInt8)
private def pathData : Bytes := List.replicate 8 (0x62 : UInt8)
private def h3 : Bytes := [0x68, 0x33]

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000

private def sid0 : StreamId := ⟨0, by decide⟩
private def sid1 : StreamId := ⟨1, by decide⟩
private def sid2 : StreamId := ⟨2, by decide⟩
private def sid3 : StreamId := ⟨3, by decide⟩
private def sid4 : StreamId := ⟨4, by decide⟩
private def sid5 : StreamId := ⟨5, by decide⟩
private def sid6 : StreamId := ⟨6, by decide⟩
private def sid8 : StreamId := ⟨8, by decide⟩

private def pA : Bytes := [0x61]
private def pB : Bytes := [0x62]
private def pC : Bytes := [0x63]
private def pD : Bytes := [0x64]
private def pE : Bytes := [0x65]
private def pF : Bytes := [0x66]
private def pG : Bytes := [0x67]
private def pH : Bytes := [0x68]
private def pK : Bytes := [0x6b]
private def pL : Bytes := [0x6c]
private def pP : Bytes := [0x70]
private def pQ : Bytes := [0x71]
private def pR : Bytes := [0x72]
private def pS : Bytes := [0x73]
private def pT : Bytes := [0x74]
private def pU : Bytes := [0x75]
private def pX : Bytes := [0x78]
private def pY : Bytes := [0x79]
private def pZ : Bytes := [0x7a]

private def ab : Bytes := pA ++ pB
private def abc : Bytes := pA ++ pB ++ pC
private def abcd : Bytes := pA ++ pB ++ pC ++ pD
private def abcdexyz : Bytes := pA ++ pB ++ pC ++ pD ++ pE ++ pX ++ pY ++ pZ
private def bcd : Bytes := pB ++ pC ++ pD
private def cd : Bytes := pC ++ pD
private def de : Bytes := pD ++ pE
private def defBytes : Bytes := pD ++ pE ++ pF
private def efg : Bytes := pE ++ pF ++ pG
private def exyz : Bytes := pE ++ pX ++ pY ++ pZ
private def fg : Bytes := pF ++ pG
private def hByte : Bytes := pH
private def kl : Bytes := pK ++ pL
private def pq : Bytes := pP ++ pQ
private def rst : Bytes := pR ++ pS ++ pT
private def uByte : Bytes := pU
private def xy : Bytes := pX ++ pY
private def zByte : Bytes := pZ
private def sixBytes : Bytes := List.replicate 6 (0x06 : UInt8)
private def sevenBytes : Bytes := List.replicate 7 (0x07 : UInt8)
private def bytes17 : Bytes := List.replicate 17 (0x11 : UInt8)

private def serverLocalTp : TransportParameters :=
  { initialSourceConnectionId := some serverScid
    initialMaxStreamsBidi := some (v 2 (by decide))
    initialMaxStreamsUni := some (v 1 (by decide))
    initialMaxStreamDataBidiLocal := some (v 12 (by decide))
    initialMaxStreamDataBidiRemote := some (v 16 (by decide))
    initialMaxStreamDataUni := some (v 10 (by decide))
    initialMaxData := some (v 40 (by decide)) }

private def clientTp : TransportParameters :=
  { initialSourceConnectionId := some clientScid
    initialMaxStreamsBidi := some (v 2 (by decide))
    initialMaxStreamsUni := some (v 1 (by decide))
    initialMaxStreamDataBidiLocal := some (v 9 (by decide))
    initialMaxStreamDataBidiRemote := some (v 10 (by decide))
    initialMaxStreamDataUni := some (v 8 (by decide))
    initialMaxData := some (v 30 (by decide)) }

private def clientLocalTp : TransportParameters :=
  { initialSourceConnectionId := some clientScid
    initialMaxStreamsBidi := some (v 2 (by decide))
    initialMaxStreamsUni := some (v 1 (by decide))
    initialMaxStreamDataBidiLocal := some (v 12 (by decide))
    initialMaxStreamDataBidiRemote := some (v 16 (by decide))
    initialMaxStreamDataUni := some (v 10 (by decide))
    initialMaxData := some (v 40 (by decide)) }

private def serverTp : TransportParameters :=
  { initialSourceConnectionId := some serverScid
    originalDestinationConnectionId := some dcid
    initialMaxStreamsBidi := some (v 2 (by decide))
    initialMaxStreamsUni := some (v 1 (by decide))
    initialMaxStreamDataBidiLocal := some (v 9 (by decide))
    initialMaxStreamDataBidiRemote := some (v 10 (by decide))
    initialMaxStreamDataUni := some (v 8 (by decide))
    initialMaxData := some (v 30 (by decide)) }

private def serverConfig : Config :=
  { role := .server
    localTransportParameters := serverLocalTp
    initialDcid := dcid
    localInitialScid := serverScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def clientConfig : Config :=
  { role := .client
    localTransportParameters := clientLocalTp
    initialDcid := dcid
    localInitialScid := clientScid
    originalDcid := dcid
    alpnProtocols := [h3] }

private def secretBytes (n : Nat) : Bytes := List.replicate 32 (UInt8.ofNat n)
private def hsSecretClient : Bytes := secretBytes 0x31
private def hsSecretServer : Bytes := secretBytes 0x32
private def appSecretClient : Bytes := secretBytes 0x33
private def appSecretServer : Bytes := secretBytes 0x34

private def secretEvent (phase : TlsPhase) (direction : Direction) (suite : CipherSuite)
    (secret : Bytes) : HandshakeEvent :=
  .secret { phase := phase, direction := direction, suite := suite, secret := secret }

private def exceptOk? {ε α : Type} : Except ε α → Option α
  | .ok value => some value
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) : HandshakeEvent :=
  HandshakeEvent.complete
    { peerTransportParameters := exceptOk? (encodeTransportParameters peerTp)
      selectedAlpn := some h3 }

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

private def emptyScript : FakeScript :=
  { startReply := .ok []
    feedReplies := []
    drainReply := .ok []
    abortReply := .ok [] }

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

private def errorOfResult (r : Except ConnectionError (State FakeSession × List Action)) :
    Option ConnectionError :=
  match r with
  | .ok _ => none
  | .error e => some e

private def okFlag (r : Except ConnectionError (State FakeSession × List Action)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

private def createState? (cfg : Config) (script : FakeScript) : Option (State FakeSession) :=
  resultState? (createResult cfg script)

private def stateOf? (res? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option (State FakeSession) :=
  res?.bind resultState?

private def actionsOf? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option (List Action) :=
  res?.bind resultActions?

private def errorOf? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option ConnectionError :=
  res?.bind errorOfResult

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def fieldOf? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (f : State FakeSession → α) : Option α :=
  (stateOf? res?).map f

private def entryField? {α : Type} (st? : Option (State FakeSession)) (sid : StreamId)
    (f : StreamEntry → α) : Option α :=
  st?.bind (fun st => (st.streams.findEntry sid).map f)

private def entryFieldOf? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (f : StreamEntry → α) : Option α :=
  entryField? (stateOf? res?) sid f

private def sendField? {α : Type} (st? : Option (State FakeSession)) (sid : StreamId)
    (f : SendStream → α) : Option α :=
  st?.bind (fun st => (st.streams.sendStream sid).map f)

private def sendFieldOf? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (f : SendStream → α) : Option α :=
  sendField? (stateOf? res?) sid f

private def recvField? {α : Type} (st? : Option (State FakeSession)) (sid : StreamId)
    (f : RecvStream → α) : Option α :=
  st?.bind (fun st => (st.streams.findEntry sid).map (fun e => f e.recv.stream))

private def recvFieldOf? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (f : RecvStream → α) : Option α :=
  recvField? (stateOf? res?) sid f

private def sentDatagrams (actions : List Action) : List Bytes :=
  actions.filterMap fun
    | .sendDatagram d => some d
    | _ => none

private def allSendDatagrams (actions : List Action) : Bool :=
  actions.all fun
    | .sendDatagram _ => true
    | _ => false

private def singleSendDatagram? (actions? : Option (List Action)) : Option Bytes :=
  match actions? with
  | some [.sendDatagram d] => some d
  | _ => none

private def acceptedSid? (actions? : Option (List Action)) : Option StreamId :=
  match actions? with
  | some [.streamAccepted sid] => some sid
  | _ => none

private def isStreamAction : Action → Bool
  | .streamAccepted _ => true
  | .streamData _ _ _ => true
  | .streamReset _ _ => true
  | .streamStopped _ _ => true
  | _ => false

private def streamActionCount (actions : List Action) : Nat :=
  (actions.filter isStreamAction).length

private def nth? {α : Type} (xs : List α) (n : Nat) : Option α :=
  match n, xs with
  | 0, x :: _ => some x
  | n + 1, _ :: rest => nth? rest n
  | _, [] => none

private def datagramAt? (actions? : Option (List Action)) (i : Nat) : Option Bytes :=
  actions?.bind (fun actions => nth? (sentDatagrams actions) i)

private def derivedKeys? (secret : Bytes) : Option PacketKeys :=
  exceptOk? (derivePacketKeys testPrimitives .aes128Gcm secret)

private def derivedKeys (secret : Bytes) : PacketKeys :=
  (derivedKeys? secret).getD
    { algorithm := .aes128Gcm, secret := secret, key := [], iv := [], hpKey := [] }

private def appKeysClient : PacketKeys := derivedKeys appSecretClient
private def appKeysServer : PacketKeys := derivedKeys appSecretServer

private def initialKeys? (direction : Direction) : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives dcid direction)

private def initialClientKeys : PacketKeys :=
  (initialKeys? .client).getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }

private def initialServerKeys : PacketKeys :=
  (initialKeys? .server).getD
    { algorithm := .aes128Gcm, secret := [], key := [], iv := [], hpKey := [] }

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

private def decodeAllFrames? (bs : Bytes) : Option (List Frame) :=
  decodeAllFramesAux (bs.length + 1) bs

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

private structure ParsedLong where
  header : LongHeader
  fullPn : Nat
  plaintext : Bytes
  frames : List Frame
  rest : Bytes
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
                  match decodeAllFrames? plaintext with
                  | none => none
                  | some frames =>
                      some { header := h
                             fullPn := fullPn
                             plaintext := plaintext
                             frames := frames
                             rest := rest }

private structure ParsedShort where
  header : ShortHeader
  fullPn : Nat
  plaintext : Bytes
  frames : List Frame
  deriving Repr, DecidableEq, BEq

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
              match decodeAllFrames? plaintext with
              | none => none
              | some frames =>
                  some { header := h
                         fullPn := fullPn
                         plaintext := plaintext
                         frames := frames }

private def paddingFramesOk (frames : List Frame) (plaintext : Bytes)
    (expectedFrames : List Frame) : Bool :=
  match encodeFrameList expectedFrames with
  | none => false
  | some encoded =>
      frames == expectedFrames ++
          List.replicate (plaintext.length - encoded.length) Frame.padding
        && plaintext == encoded ++
          List.replicate (plaintext.length - encoded.length) (0 : UInt8)

private def shortParsed? (keys? : Option PacketKeys) (expectedDcid : Bytes)
    (expectedPn : Nat) (bytes? : Option Bytes) : Option ParsedShort :=
  match keys?, bytes? with
  | some keys, some bs =>
      let largest := if expectedPn == 0 then 0 else expectedPn - 1
      parseShort? testPrimitives keys expectedDcid.length largest bs
  | _, _ => none

private def shortDatagramCheck? (keys? : Option PacketKeys) (expectedDcid : Bytes)
    (expectedPn : Nat) (expectedFrames : List Frame) (bytes? : Option Bytes) : Option Bool :=
  match keys?, bytes? with
  | some _, some _ =>
      match shortParsed? keys? expectedDcid expectedPn bytes? with
      | none => some false
      | some p =>
          some (p.fullPn == expectedPn && p.header.dcid == expectedDcid
            && p.header.spin == false && p.header.keyPhase == false
            && paddingFramesOk p.frames p.plaintext expectedFrames)
  | _, _ => none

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

private def ackFramesMatch? (st : State FakeSession) (space : PacketNumberSpace)
    (now : Time) (plaintext : Bytes) (frames : List Frame) : Bool :=
  match AckRanges.frameFields (st.packetSpace space).ack now with
  | none => false
  | some fields =>
      match ackFrameFromFields? fields with
      | none => false
      | some ackFrame => paddingFramesOk frames plaintext [ackFrame]

private def ackDatagramOk? (st? : Option (State FakeSession))
    (actions? : Option (List Action)) (keys? : Option PacketKeys) (expectedPn : Nat)
    (expectedDcid : Bytes) (now : Time) : Option Bool :=
  match st?, datagramAt? actions? 0 with
  | some st, some bytes =>
      match keys? with
      | none => none
      | some keys =>
          let largest := if expectedPn == 0 then 0 else expectedPn - 1
          match parseShort? testPrimitives keys expectedDcid.length largest bytes with
          | none => some false
          | some p =>
              some (p.fullPn == expectedPn && p.header.dcid == expectedDcid
                && p.header.spin == false && p.header.keyPhase == false
                && ackFramesMatch? st .application now p.plaintext p.frames)
  | _, _ => none

private def runStep (st : State FakeSession) (now : Time) (event : Event) :
    Except ConnectionError (State FakeSession × List Action) :=
  step testPrimitives (scriptedHandshake emptyScript) now st event

private def completedServer? (localTp : TransportParameters)
    (events : List HandshakeEvent) : Option (State FakeSession) :=
  let cfg := { serverConfig with localTransportParameters := localTp }
  let script : FakeScript := { startReply := .ok [], feedReplies := [.ok events] }
  let raw? := rawInitial? initialClientKeys dcid clientScid 0 [Frame.crypto off0 [0x01]]
  match createState? cfg script, raw? with
  | some st, some bs =>
      match step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs) with
      | .ok (st', _) => some st'
      | .error _ => none
  | _, _ => none

private def completedClient? (localTp : TransportParameters)
    (events : List HandshakeEvent) : Option (State FakeSession) :=
  let cfg := { clientConfig with localTransportParameters := localTp }
  let script : FakeScript := { startReply := .ok [], feedReplies := [.ok events] }
  let raw? := rawInitial? initialServerKeys clientScid serverScid 0 [Frame.crypto off0 [0x02]]
  match createState? cfg script, raw? with
  | some st, some bs =>
      match step testPrimitives (scriptedHandshake script) t1 st (.receiveDatagram bs) with
      | .ok (st', _) => some st'
      | .error _ => none
  | _, _ => none

private def clientSecretEvent : HandshakeEvent :=
  secretEvent .application .client .aes128GcmSha256 appSecretClient

private def serverSecretEvent : HandshakeEvent :=
  secretEvent .application .server .aes128GcmSha256 appSecretServer

private def bothSecrets : List HandshakeEvent :=
  [clientSecretEvent, serverSecretEvent]

private def serverEvents (secretEvents : List HandshakeEvent)
    (peerTp : TransportParameters := clientTp) : List HandshakeEvent :=
  secretEvents ++ [completeEvent peerTp]

private def serverEventsRecvOnly (peerTp : TransportParameters := clientTp) :
    List HandshakeEvent :=
  [clientSecretEvent, completeEvent peerTp]

private def serverEventsNoSecrets (peerTp : TransportParameters := clientTp) :
    List HandshakeEvent :=
  [completeEvent peerTp]

private def stServer? : Option (State FakeSession) :=
  completedServer? serverLocalTp (serverEvents bothSecrets clientTp)

private def stClient? : Option (State FakeSession) :=
  completedClient? clientLocalTp
    [serverSecretEvent, clientSecretEvent, completeEvent serverTp]

private def handshakeSecretEvents : List HandshakeEvent :=
  [ secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
  , secretEvent .handshake .server .aes128GcmSha256 hsSecretServer ]

private def stServerHs? : Option (State FakeSession) :=
  completedServer? serverLocalTp (serverEvents (handshakeSecretEvents ++ bothSecrets) clientTp)

private def clientHsRecv? : Option (State FakeSession) :=
  completedClient? clientLocalTp
    [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
    , serverSecretEvent
    , completeEvent serverTp ]

private def serverReceiveOnly? : Option (State FakeSession) :=
  completedServer? serverLocalTp (serverEventsRecvOnly clientTp)

private def serverNoSecrets? : Option (State FakeSession) :=
  completedServer? serverLocalTp (serverEventsNoSecrets clientTp)

private def clientTpLowConn : TransportParameters :=
  { clientTp with initialMaxData := some (v 3 (by decide)) }

private def serverLowConn? : Option (State FakeSession) :=
  completedServer? serverLocalTp (serverEvents bothSecrets clientTpLowConn)

private def serverLocalTpLowRecv : TransportParameters :=
  { serverLocalTp with initialMaxData := some (v 5 (by decide)) }

private def serverLowRecv? : Option (State FakeSession) :=
  completedServer? serverLocalTpLowRecv (serverEvents bothSecrets clientTp)

private def openWorks? (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (expectedSid : StreamId) : Bool :=
  match res? with
  | some (.ok (_, actions)) => actions = [.streamAccepted expectedSid]
  | _ => false

private def frameRoundtripOk (frames : List Frame) : Bool :=
  match encodeFrameList frames with
  | some bs => decodeAllFrames? bs == some frames
  | none => false

private def allocatedMatches? (res? : Option
    (Except ConnectionError (State FakeSession × List Action)))
    (role : Endpoint) (kind : StreamType) (idx : Nat) (expectedSid : StreamId) : Bool :=
  match StreamId.ofParts role kind idx, res? with
  | .ok sid, some (.ok (st, actions)) =>
      sid == expectedSid && actions == [.streamAccepted sid]
        && (match kind with
            | .bidi => st.streams.localBidi.nextIndex == idx + 1
            | .uni => st.streams.localUni.nextIndex == idx + 1)
  | _, _ => false

private def refuseResult? (res? : Option
    (Except ConnectionError (State FakeSession × List Action)))
    (expected : ConnectionError) : Option Bool :=
  res?.map (fun r =>
    match r with
    | .error e => e == expected
    | .ok _ => false)

private def acceptNoop? (st? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  match st?, res? with
  | some st, some (.ok (st', actions)) => some (st' == st && actions = [])
  | some _, some (.error _) => some false
  | _, _ => none

private def actionAt? (actions? : Option (List Action)) (i : Nat) : Option Action :=
  actions?.bind (fun acts => nth? acts i)

private def actionCountOk? (actions? : Option (List Action)) (n : Nat) : Option Bool :=
  actions?.map (fun acts => acts.length == n)

private def firstStreamDataOk? (actions? : Option (List Action)) (sid : StreamId)
    (data : Bytes) (fin : Bool) : Option Bool :=
  match actionAt? actions? 0 with
  | some (.streamData s d f) => some (s == sid && d == data && f == fin)
  | some _ => some false
  | none => none

private def firstStreamResetOk? (actions? : Option (List Action)) (sid : StreamId)
    (code : Varint) : Option Bool :=
  match actionAt? actions? 0 with
  | some (.streamReset s c) => some (s == sid && c == code)
  | some _ => some false
  | none => none

private def firstStreamStoppedOk? (actions? : Option (List Action)) (sid : StreamId)
    (code : Varint) : Option Bool :=
  match actionAt? actions? 0 with
  | some (.streamStopped s c) => some (s == sid && c == code)
  | some _ => some false
  | none => none

private def singleSendOk? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  match actionsOf? res? with
  | some acts => some (acts.length == 1 && allSendDatagrams acts)
  | none => none

private def withZeroCwnd (st : State FakeSession) : State FakeSession :=
  let sp := st.applicationSpace
  { st with
      applicationSpace :=
        { sp with
            recovery :=
              { sp.recovery with
                  congestion := { sp.recovery.congestion with cwnd := 0 } } } }

private def receiveFromClient? (st? : Option (State FakeSession)) (pn : Nat)
    (frames : List Frame) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, rawShort appKeysClient serverScid pn frames with
  | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
  | _, _ => none

private def receiveFromServer? (st? : Option (State FakeSession)) (pn : Nat)
    (frames : List Frame) : Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, rawShort appKeysServer clientScid pn frames with
  | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
  | _, _ => none

private def recvStreamLimit? (st? : Option (State FakeSession)) (sid : StreamId) : Option Nat :=
  recvField? st? sid (fun r => r.maxData)

private def connRecvLimit? (st? : Option (State FakeSession)) : Option Nat :=
  st?.map (fun st => st.streams.recvFlow.maxData)

private def streamSendLimit? (st? : Option (State FakeSession)) (sid : StreamId) : Option Nat :=
  sendField? st? sid (fun s => s.maxData)

private def connSendLimit? (st? : Option (State FakeSession)) : Option Nat :=
  st?.map (fun st => st.streams.sendFlow.maxData)

private def creditDatagramCheck? (stPre? : Option (State FakeSession))
    (stPost? : Option (State FakeSession)) (res? : Option
      (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (consumed : Nat) (keys? : Option PacketKeys)
    (expectedDcid : Bytes) : Option Bool :=
  match stPre?, stPost?, actionsOf? res? with
  | some pre, some _, some acts =>
      let preStream :=
        match pre.streams.findEntry sid with
        | some e => e.recv.stream.maxData
        | none => 0
      let preConn := pre.streams.recvFlow.maxData
      let expectedFrames : List Frame :=
        [ .maxStreamData sid.toVarint (vn (preStream + consumed))
        , .maxData (vn (preConn + consumed)) ]
      shortDatagramCheck? keys? expectedDcid
        pre.applicationSpace.nextPacketNumber expectedFrames
        (datagramAt? (some acts) 0)
  | _, _, _ => none

private def limitIncreaseOk? (pre? post? : Option Nat) (consumed : Nat) : Option Bool :=
  match pre?, post? with
  | some pre, some post => some (post == pre + consumed)
  | _, _ => none

private def ignoredFlowOk? (pre? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option Bool :=
  match pre?, res? with
  | some pre, some (.ok (post, acts)) =>
      some (post.streams == pre.streams
        && decide (StreamTable.WellFormed post.streams)
        && acts.length == 1 && allSendDatagrams acts)
  | some _, some (.error _) => some false
  | _, _ => none

private def creditStateDatagramOk? (pre? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (keys? : Option PacketKeys) : Option Bool :=
  match pre?, actionsOf? res? with
  | some pre, some acts =>
      match recvStreamLimit? (some pre) sid, connRecvLimit? (some pre) with
      | some streamLimit, some connLimit =>
          shortDatagramCheck? keys? pre.activeDcid
            pre.applicationSpace.nextPacketNumber
            [.maxStreamData sid.toVarint (vn streamLimit), .maxData (vn connLimit)]
            (datagramAt? (some acts) 0)
      | _, _ => none
  | _, _ => none

private def ackDatagramBytesOk? (st? : Option (State FakeSession)) (bytes? : Option Bytes)
    (keys? : Option PacketKeys) (expectedPn : Nat) (expectedDcid : Bytes)
    (now : Time) : Option Bool :=
  match st?, bytes?, keys? with
  | some st, some bytes, some keys =>
      let largest := if expectedPn == 0 then 0 else expectedPn - 1
      match parseShort? testPrimitives keys expectedDcid.length largest bytes with
      | none => some false
      | some p =>
          some (p.fullPn == expectedPn && p.header.dcid == expectedDcid
            && p.header.spin == false && p.header.keyPhase == false
            && ackFramesMatch? st .application now p.plaintext p.frames)
  | _, _, _ => none

private def actionsAllSend? (actions? : Option (List Action)) : Option Bool :=
  actions?.map allSendDatagrams

private def stepBytes? (st? : Option (State FakeSession)) (bytes? : Option Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, bytes? with
  | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
  | _, _ => none

private def decodeSingleControl? (st? : Option (State FakeSession)) (bytes? : Option Bytes)
    (recvKeys? : Option PacketKeys) (largest : Nat) (expectedSpace : PacketNumberSpace)
    (expectedPn : Nat) (frame : Frame) : Option Bool :=
  match st?, bytes?, recvKeys?, exceptOk? (encodeFrame frame) with
  | some st, some bs, some recvKeys, some encodedFrame =>
      match decodeDatagram testPrimitives st bs, parseLong? testPrimitives recvKeys largest bs with
      | .ok [pkt], some p =>
          let padCount := p.plaintext.length - encodedFrame.length
          let expectedFrames := [frame] ++ List.replicate padCount Frame.padding
          some (pkt.space == expectedSpace && pkt.packetNumber == expectedPn
            && p.fullPn == expectedPn
            && p.plaintext == encodedFrame ++ List.replicate padCount (0 : UInt8)
            && p.frames == expectedFrames && pkt.frames == expectedFrames)
      | _, _ => some false
  | _, _, _, _ => none

private def longAckDatagramOk? (keys? : Option PacketKeys) (expectedPn : Nat)
    (expectedDcid expectedScid : Bytes) (st? : Option (State FakeSession))
    (space : PacketNumberSpace) (bytes? : Option Bytes) : Option Bool :=
  match keys?, st?, bytes? with
  | some keys, some st, some bytes =>
      let largest := if expectedPn == 0 then 0 else expectedPn - 1
      let expectedType :=
        match space with
        | .initial => LongHeaderType.initial
        | .handshake => LongHeaderType.handshake
        | .application => LongHeaderType.initial
      match parseLong? testPrimitives keys largest bytes with
      | none => some false
      | some p =>
          some (p.header.headerType == expectedType && p.fullPn == expectedPn
            && p.header.dcid == expectedDcid && p.header.scid == expectedScid
            && p.header.token == [] && p.rest == []
            && ackFramesMatch? st space t2 p.plaintext p.frames
            && (space != .initial || bytes.length == 1200))
  | _, _, _ => none

private def ackOnlyActionsOk? (pre? post? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  match pre?, post?, actionsOf? res? with
  | some pre, some post, some acts =>
      match ackDatagramOk? (some post) (some acts) (some appKeysServer)
          pre.applicationSpace.nextPacketNumber post.activeDcid t2 with
      | some ackOk => some (ackOk && acts.length == 1 && allSendDatagrams acts)
      | none => some false
  | _, _, _ => none

private def ackDatagramIndexOk? (pre? post? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (index : Nat) : Option Bool :=
  match pre?, post?, actionsOf? res? with
  | some pre, some post, some acts =>
      ackDatagramBytesOk? (some post) (datagramAt? (some acts) index)
        (some appKeysServer) (pre.applicationSpace.nextPacketNumber + index)
        post.activeDcid t2
  | _, _, _ => none

private def responseDatagramOk? (pre? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (expectedFrames : List Frame) : Option Bool :=
  match pre?, actionsOf? res? with
  | some pre, some acts =>
      shortDatagramCheck? (some appKeysServer) pre.activeDcid
        pre.applicationSpace.nextPacketNumber expectedFrames (datagramAt? (some acts) 0)
  | _, _ => none

private def retransmitCleared? (st? : Option (State FakeSession)) : Option Bool :=
  st?.map (fun st => st.applicationSpace.retransmitFrames == [])

private def writeStepCheck? (pre? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (sid : StreamId) (data : Bytes) (fin : Bool := false) : Option Bool :=
  match pre?, datagramAt? (actionsOf? res?) 0 with
  | some pre, some bytes =>
      let preOffset := match pre.streams.sendStream sid with
        | some s => s.nextOffset
        | none => 0
      shortDatagramCheck? (some appKeysServer) pre.activeDcid
        pre.applicationSpace.nextPacketNumber
        [.stream sid.toVarint (vn preOffset) fin data] (some bytes)
  | _, _ => none

private def nextOffsetRelation? (pre? post? : Option (State FakeSession))
    (sid : StreamId) (len : Nat) : Option Bool :=
  match pre?, post? with
  | some pre, some post =>
      match pre.streams.sendStream sid, post.streams.sendStream sid with
      | some ps, some qs => some (qs.nextOffset == ps.nextOffset + len)
      | _, _ => none
  | _, _ => none

private def streamOpenAcceptCases : List CheckCase :=
  let stS? := stServer?
  let stC? := stClient?
  let serverReady? :=
    stS?.map (fun st =>
      st.status == .established && st.handshakeComplete && st.handshakeConfirmed
        && st.peerTransportParameters == some clientTp
        && (st.keysAt .oneRtt).send.isSome && (st.keysAt .oneRtt).receive.isSome)
  let serverTpApplied? :=
    stS?.map (fun st =>
      st.streams.sendFlow.maxData == StreamTable.tpValue clientTp.initialMaxData
        && st.streams.localBidi.maxStreams
            == StreamTable.tpValue clientTp.initialMaxStreamsBidi
        && st.streams.localUni.maxStreams
            == StreamTable.tpValue clientTp.initialMaxStreamsUni
        && st.streams.recvFlow.maxData == StreamTable.tpValue serverLocalTp.initialMaxData
        && st.streams.peerBidiLimit
            == StreamTable.tpValue serverLocalTp.initialMaxStreamsBidi
        && st.streams.peerUniLimit
            == StreamTable.tpValue serverLocalTp.initialMaxStreamsUni
        && st.streams.localBidiLocalLimit
            == StreamTable.tpValue serverLocalTp.initialMaxStreamDataBidiLocal
        && st.streams.localBidiRemoteLimit
            == StreamTable.tpValue serverLocalTp.initialMaxStreamDataBidiRemote
        && st.streams.localUniLimit
            == StreamTable.tpValue serverLocalTp.initialMaxStreamDataUni
        && decide (StreamTable.WellFormed st.streams))
  let clientReady? :=
    stC?.map (fun st =>
      st.status == .established && st.handshakeComplete
        && st.peerTransportParameters == some serverTp
        && (st.keysAt .oneRtt).send.isSome && (st.keysAt .oneRtt).receive.isSome)
  let clientTpApplied? :=
    stC?.map (fun st =>
      st.streams.sendFlow.maxData == StreamTable.tpValue serverTp.initialMaxData
        && st.streams.localBidi.maxStreams
            == StreamTable.tpValue serverTp.initialMaxStreamsBidi
        && st.streams.localUni.maxStreams
            == StreamTable.tpValue serverTp.initialMaxStreamsUni
        && st.streams.recvFlow.maxData
            == StreamTable.tpValue clientLocalTp.initialMaxData
        && st.streams.localBidiLocalLimit
            == StreamTable.tpValue clientLocalTp.initialMaxStreamDataBidiLocal
        && st.streams.localBidiRemoteLimit
            == StreamTable.tpValue clientLocalTp.initialMaxStreamDataBidiRemote
        && st.streams.localUniLimit
            == StreamTable.tpValue clientLocalTp.initialMaxStreamDataUni
        && decide (StreamTable.WellFormed st.streams))
  let openRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let openSt? := stateOf? openRes?
  let openActs? := actionsOf? openRes?
  let openSid? := acceptedSid? openActs?
  let openDeriveOk? :=
    match stS?, openSid? with
    | some st, some sid =>
        some (match StreamId.ofParts st.streams.role .bidi 0 with
          | .ok expected => expected == sid && sid == sid1
          | .error _ => false)
    | _, _ => none
  let open2Res? := openSt?.map (fun st => runStep st t2 (.openStream .bidi))
  let open2St? := stateOf? open2Res?
  let open2Acts? := actionsOf? open2Res?
  let open3Res? := open2St?.map (fun st => runStep st t2 (.openStream .bidi))
  let uniRes? := stS?.map (fun st => runStep st t2 (.openStream .uni))
  let uniSt? := stateOf? uniRes?
  let uniActs? := actionsOf? uniRes?
  let uni2Res? := uniSt?.map (fun st => runStep st t2 (.openStream .uni))
  let acceptEmptyRes? := stS?.map (fun st => runStep st t2 .acceptStream)
  let rawPeerBidi? := rawShort appKeysClient serverScid 0
    [.stream sid4.toVarint off0 false ab]
  let peerOpenRes? :=
    match stS?, rawPeerBidi? with
    | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
    | _, _ => none
  let peerSt? := stateOf? peerOpenRes?
  let peerActs? := actionsOf? peerOpenRes?
  let peerAckOk? := ackDatagramOk? peerSt? peerActs? (some appKeysServer) 1 clientScid t2
  let rawPeerHigh? := rawShort appKeysClient serverScid 0
    [.stream sid8.toVarint off0 false ab]
  let peerHighRes? :=
    match stS?, rawPeerHigh? with
    | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
    | _, _ => none
  let accept1Res? := peerSt?.map (fun st => runStep st t2 .acceptStream)
  let accept1St? := stateOf? accept1Res?
  let accept2Res? := accept1St?.map (fun st => runStep st t2 .acceptStream)
  let accept2St? := stateOf? accept2Res?
  let accept3Res? := accept2St?.map (fun st => runStep st t2 .acceptStream)
  let rawPeerUni? := rawShort appKeysClient serverScid 0
    [.stream sid2.toVarint off0 false uByte]
  let peerUniRes? :=
    match stS?, rawPeerUni? with
    | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
    | _, _ => none
  let peerUniSt? := stateOf? peerUniRes?
  let peerUniActs? := actionsOf? peerUniRes?
  let peerUniAckOk? := ackDatagramOk? peerUniSt? peerUniActs? (some appKeysServer) 1 clientScid t2
  let rawPeerUniHigh? := rawShort appKeysClient serverScid 0
    [.stream sid6.toVarint off0 false uByte]
  let peerUniHighRes? :=
    match stS?, rawPeerUniHigh? with
    | some st, some bs => some (runStep st t2 (.receiveDatagram bs))
    | _, _ => none
  let acceptUniRes? := peerUniSt?.map (fun st => runStep st t2 .acceptStream)
  let expectedHandshakeDone? :=
    rawShort (derivedKeys appSecretServer) clientScid 0 [Frame.handshakeDone]
  let fixtureHandshakeDoneSentOk? :=
    match expectedHandshakeDone?, stS? with
    | some expected, some st =>
        some (st.applicationSpace.recovery.sent.length == 1
          && st.applicationSpace.recovery.sent ==
              [{ packetNumber := 0, sentAt := t1, size := expected.length,
                 ackEliciting := true }])
    | _, _ => none
  [ checkEq "fixture/server-completed" (some true) serverReady?
  , checkEq "fixture/server-handshake-done-next-pn" (some 1)
      (fieldOfState? stS? (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "fixture/server-handshake-done-sent-frames"
      (some [{ packetNumber := 0, frames := [Frame.handshakeDone] }])
      (fieldOfState? stS? (fun st => st.applicationSpace.sentFrames))
  , checkEq "fixture/server-handshake-done-recovery-sent" (some true)
      fixtureHandshakeDoneSentOk?
  , checkEq "fixture/server-stream-tp" (some true) serverTpApplied?
  , checkEq "fixture/client-completed" (some true) clientReady?
  , checkEq "fixture/client-stream-tp" (some true) clientTpApplied?
  , checkEq "fixture/client-state-well-formed" (some true)
      (stC?.map (fun st => decide (State.WellFormed st)))
  , checkEq "open/bidi-action" (some [Action.streamAccepted sid1]) openActs?
  , checkEq "open/bidi-allocated-id-relation" (some true) openDeriveOk?
  , checkEq "open/bidi-pre-next-index" (some 0)
      (stS?.map (fun st => (st.streams.localSpace .bidi).nextIndex))
  , checkEq "open/bidi-next-index" (some 1)
      (fieldOf? openRes? (fun st => st.streams.localBidi.nextIndex))
  , checkEq "open/bidi-max-streams" (some 2)
      (fieldOf? openRes? (fun st => st.streams.localBidi.maxStreams))
  , checkEq "open/bidi-has-stream" (some true)
      (openSt?.map (fun st => st.streams.hasStream sid1))
  , checkEq "open/bidi-absent-before" (some false)
      (stS?.map (fun st => st.streams.hasStream sid1))
  , checkEq "open/bidi-kind" (some StreamType.bidi) (entryFieldOf? openRes? sid1 (fun e => e.kind))
  , checkEq "open/bidi-initiator" (some Endpoint.server)
      (entryFieldOf? openRes? sid1 (fun e => e.initiator))
  , checkEq "open/bidi-accepted" (some true)
      (entryFieldOf? openRes? sid1 (fun e => e.accepted))
  , checkEq "open/bidi-send-present" (some true)
      (sendFieldOf? openRes? sid1 (fun _ => true))
  , checkEq "open/bidi-send-state" (some SendState.ready)
      (sendFieldOf? openRes? sid1 (fun s => s.state))
  , checkEq "open/bidi-send-next-offset" (some 0)
      (sendFieldOf? openRes? sid1 (fun s => s.nextOffset))
  , checkEq "open/bidi-send-max-data" (some 10)
      (sendFieldOf? openRes? sid1 (fun s => s.maxData))
  , checkEq "open/bidi-send-final-size" (some (none : Option Nat))
      (sendFieldOf? openRes? sid1 (fun s => s.finalSize))
  , checkEq "open/bidi-send-reset-code" (some (none : Option Varint))
      (sendFieldOf? openRes? sid1 (fun s => s.resetCode))
  , checkEq "open/bidi-recv-max-data" (some 12)
      (recvFieldOf? openRes? sid1 (fun r => r.maxData))
  , checkEq "open/bidi-well-formed" (some true)
      (openSt?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "open/second-action" (some [Action.streamAccepted sid5]) open2Acts?
  , checkEq "open/second-next-index" (some 2)
      (open2St?.map (fun st => st.streams.localBidi.nextIndex))
  , checkEq "open/second-both-present" (some true)
      (open2St?.map (fun st => st.streams.hasStream sid1 && st.streams.hasStream sid5))
  , checkEq "open/third-refused" (some true)
      (refuseResult? open3Res? (.stream .streamLimitExceeded))
  , checkEq "open/uni-action" (some [Action.streamAccepted sid3]) uniActs?
  , checkEq "open/uni-next-index" (some 1)
      (uniSt?.map (fun st => st.streams.localUni.nextIndex))
  , checkEq "open/uni-send-max-data" (some 8)
      (sendFieldOf? uniRes? sid3 (fun s => s.maxData))
  , checkEq "open/uni-send-present" (some true)
      (sendFieldOf? uniRes? sid3 (fun _ => true))
  , checkEq "open/uni-recv-max-data" (some 0)
      (recvFieldOf? uniRes? sid3 (fun r => r.maxData))
  , checkEq "open/uni-second-refused" (some true)
      (refuseResult? uni2Res? (.stream .streamLimitExceeded))
  , checkEq "accept/empty-noop" (some true) (acceptNoop? stS? acceptEmptyRes?)
  , checkEq "accept/empty-actions" (some ([] : List Action)) (actionsOf? acceptEmptyRes?)
  , checkEq "peer-open/ok" (some true) (peerOpenRes?.map okFlag)
  , checkEq "peer-open/stream-actions-empty" (some 0)
      (peerActs?.map streamActionCount)
  , checkEq "peer-open/ack-datagram" (some true) peerAckOk?
  , checkEq "peer-open/sid0-present" (some true)
      (peerSt?.map (fun st => st.streams.hasStream sid0))
  , checkEq "peer-open/sid4-present" (some true)
      (peerSt?.map (fun st => st.streams.hasStream sid4))
  , checkEq "peer-open/accept-queue" (some [sid0, sid4])
      (peerSt?.map (fun st => st.streams.acceptQueue))
  , checkEq "peer-open/peer-bidi-opened" (some 2)
      (peerSt?.map (fun st => st.streams.peerBidiOpened))
  , checkEq "peer-open/sid0-accepted" (some false)
      (entryField? peerSt? sid0 (fun e => e.accepted))
  , checkEq "peer-open/sid4-accepted" (some false)
      (entryField? peerSt? sid4 (fun e => e.accepted))
  , checkEq "peer-open/sid4-kind" (some StreamType.bidi)
      (entryField? peerSt? sid4 (fun e => e.kind))
  , checkEq "peer-open/sid4-initiator" (some Endpoint.client)
      (entryField? peerSt? sid4 (fun e => e.initiator))
  , checkEq "peer-open/sid4-contiguous" (some 2)
      (entryField? peerSt? sid4 (fun e => e.recv.contiguous))
  , checkEq "peer-open/sid4-bytes"
      (some ab)
      (entryField? peerSt? sid4 (fun e => StreamTable.contiguousBytes e.recv))
  , checkEq "peer-open/sid4-available" (some ab)
      (peerSt?.map (fun st => State.streamDataAvailable st sid4))
  , checkEq "peer-open/sid8-refused" (some true)
      (refuseResult? peerHighRes? (.stream .streamLimitExceeded))
  , checkEq "accept/queue-first-action" (some [Action.streamAccepted sid0])
      (actionsOf? accept1Res?)
  , checkEq "accept/queue-first-rest" (some [sid4])
      (accept1St?.map (fun st => st.streams.acceptQueue))
  , checkEq "accept/queue-first-sid0-accepted" (some true)
      (entryField? accept1St? sid0 (fun e => e.accepted))
  , checkEq "accept/queue-first-sid4-pending" (some false)
      (entryField? accept1St? sid4 (fun e => e.accepted))
  , checkEq "accept/queue-second-action" (some [Action.streamAccepted sid4])
      (actionsOf? accept2Res?)
  , checkEq "accept/queue-second-empty" (some ([] : List StreamId))
      (accept2St?.map (fun st => st.streams.acceptQueue))
  , checkEq "accept/queue-second-both-accepted" (some true)
      (accept2St?.map (fun st =>
        st.streams.hasStream sid0 && st.streams.hasStream sid4
          && (st.streams.findEntry sid0).map (fun e => e.accepted) == some true
          && (st.streams.findEntry sid4).map (fun e => e.accepted) == some true))
  , checkEq "accept/queue-third-noop" (some true) (acceptNoop? accept2St? accept3Res?)
  , checkEq "peer-uni/ok" (some true) (peerUniRes?.map okFlag)
  , checkEq "peer-uni/ack-datagram" (some true) peerUniAckOk?
  , checkEq "peer-uni/sid2-kind" (some StreamType.uni)
      (entryField? peerUniSt? sid2 (fun e => e.kind))
  , checkEq "peer-uni/sid2-initiator" (some Endpoint.client)
      (entryField? peerUniSt? sid2 (fun e => e.initiator))
  , checkEq "peer-uni/sid2-send-none" (some (none : Option SendStream))
      (peerUniSt?.map (fun st => st.streams.sendStream sid2))
  , checkEq "peer-uni/accept-queue" (some [sid2])
      (peerUniSt?.map (fun st => st.streams.acceptQueue))
  , checkEq "peer-uni/peer-uni-opened" (some 1)
      (peerUniSt?.map (fun st => st.streams.peerUniOpened))
  , checkEq "peer-uni/sid6-refused" (some true)
      (refuseResult? peerUniHighRes? (.stream .streamLimitExceeded))
  , checkEq "peer-uni/accept-action" (some [Action.streamAccepted sid2])
      (actionsOf? acceptUniRes?)
  , checkEq "peer-uni/accept-queue-empty" (some ([] : List StreamId))
      ((stateOf? acceptUniRes?).map (fun st => st.streams.acceptQueue))
  ]

private def streamReadCases : List CheckCase :=
  let stS? := stServer?
  let r0? := receiveFromClient? stS? 0 [.stream sid0.toVarint off0 false abc]
  let s1? := stateOf? r0?
  let r1? := receiveFromClient? s1? 1 [.stream sid0.toVarint (v 5 (by decide)) false xy]
  let s2? := stateOf? r1?
  let r2? := receiveFromClient? s2? 2 [.stream sid0.toVarint (v 3 (by decide)) false de]
  let s3? := stateOf? r2?
  let r3? := receiveFromClient? s3? 3 [.stream sid0.toVarint (v 1 (by decide)) false bcd]
  let s4? := stateOf? r3?
  let r4? := receiveFromClient? s4? 4 [.stream sid0.toVarint (v 7 (by decide)) true zByte]
  let stData? := stateOf? r4?
  let lastAckOk? :=
    match s4?, stData?, actionsOf? r4? with
    | some pre, some post, some acts =>
        ackDatagramOk? (some post) (some acts) (some appKeysServer)
          pre.applicationSpace.nextPacketNumber clientScid t2
    | _, _, _ => none
  let limitRes? := receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 false bytes17]
  let read1Res? := stData?.map (fun st => runStep st t2 (.readStream sid0 4))
  let stR1? := stateOf? read1Res?
  let read1Actions? := actionsOf? read1Res?
  let read1CreditOk? := creditDatagramCheck? stData? stR1? read1Res? sid0 abcd.length
    (some appKeysServer) clientScid
  let read2Res? := stR1?.map (fun st => runStep st t2 (.readStream sid0 10))
  let stR2? := stateOf? read2Res?
  let read2Actions? := actionsOf? read2Res?
  let read2CreditOk? := creditDatagramCheck? stR1? stR2? read2Res? sid0 exyz.length
    (some appKeysServer) clientScid
  let read3Res? := stR2?.map (fun st => runStep st t2 (.readStream sid0 10))
  let stR3? := stateOf? read3Res?
  let read3PnOk? :=
    match stR2?, stR3? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber == pre.applicationSpace.nextPacketNumber)
    | _, _ => none
  let readAbsentRes? := stS?.map (fun st => runStep st t0 (.readStream sid0 5))
  let uniOpenRes? := stS?.map (fun st => runStep st t0 (.openStream .uni))
  let uniOpenSt? := stateOf? uniOpenRes?
  let readUniRes? := uniOpenSt?.map (fun st => runStep st t2 (.readStream sid3 5))
  let stK? := stateOf? (receiveFromClient? stS? 0 [.stream sid4.toVarint off0 false kl])
  let readKRes? := stK?.map (fun st => runStep st t2 (.readStream sid4 5))
  let stF1? := stateOf? readKRes?
  let readKActions? := actionsOf? readKRes?
  let readKCreditOk? := creditDatagramCheck? stK? stF1? readKRes? sid4 kl.length
    (some appKeysServer) clientScid
  let finRes? := receiveFromClient? stF1? 1
    [.stream sid4.toVarint (v 2 (by decide)) true []]
  let stFin? := stateOf? finRes?
  let readFin0Res? := stFin?.map (fun st => runStep st t2 (.readStream sid4 0))
  let stFinRead? := stateOf? readFin0Res?
  let readFinAgainRes? := stFinRead?.map (fun st => runStep st t2 (.readStream sid4 0))
  let stFinAgain? := stateOf? readFinAgainRes?
  let recvOnlyRes? := receiveFromClient? serverReceiveOnly? 0
    [.stream sid0.toVarint off0 false abc]
  let stRv? := stateOf? recvOnlyRes?
  let readRvRes? := stRv?.map (fun st => runStep st t2 (.readStream sid0 5))
  let stRd? := stateOf? readRvRes?
  let resetRxRes? := receiveFromClient? stS? 0
    [.resetStream sid0.toVarint (v 3 (by decide)) (v 2 (by decide))]
  let stReset? := stateOf? resetRxRes?
  let resetAckOk? :=
    match stS?, stReset?, actionsOf? resetRxRes? with
    | some pre, some post, some acts =>
        ackDatagramOk? (some post) (some acts) (some appKeysServer)
          pre.applicationSpace.nextPacketNumber clientScid t2
    | _, _, _ => none
  let readResetRes? := stReset?.map (fun st => runStep st t2 (.readStream sid0 5))
  let stResetRead? := stateOf? readResetRes?
  let rxBase? := stateOf? (receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 false abc])
  let rxBlocked? := rxBase?.map withZeroCwnd
  let blockedReadRes? := rxBlocked?.map (fun st => runStep st t2 (.readStream sid0 2))
  let stBlockedRead? := stateOf? blockedReadRes?
  let normalReadRes? := rxBase?.map (fun st => runStep st t2 (.readStream sid0 2))
  let stNormalRead? := stateOf? normalReadRes?
  let normalReadCreditOk? := creditDatagramCheck? rxBase? stNormalRead? normalReadRes?
    sid0 ab.length (some appKeysServer) clientScid
  let blockedReadPnOk? :=
    match rxBlocked?, stBlockedRead? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber)
    | _, _ => none
  let blockedRelieved? := stBlockedRead?.map (fun st =>
    match rxBase? with
    | some base =>
        { st with
            applicationSpace :=
              { st.applicationSpace with
                  recovery :=
                    { st.applicationSpace.recovery with
                        congestion := base.applicationSpace.recovery.congestion } } }
    | none => st)
  let blockedReleaseRes? := blockedRelieved?.map (fun st =>
    runStep st t2 (.issueConnectionId [0x0b] none))
  let blockedReleaseSt? := stateOf? blockedReleaseRes?
  let blockedReleaseCreditOk? := creditStateDatagramOk? blockedRelieved? blockedReleaseRes?
    sid0 (some appKeysServer)
  let blockedReleaseSingleOk? := singleSendOk? blockedReleaseRes?
  let blockedReleasePnRelOk? :=
    match blockedRelieved?, blockedReleaseSt? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let blockedReleaseStreamsUnchangedOk? :=
    match stBlockedRead?, blockedReleaseSt? with
    | some pre, some post => some (post.streams == pre.streams)
    | _, _ => none
  let blockedPostReleaseRes? := blockedReleaseSt?.map (fun st =>
    runStep st t2 .acceptStream)
  let blockedRead2Res? := stBlockedRead?.map (fun st =>
    runStep st t2 (.readStream sid0 1))
  let blockedRead2St? := stateOf? blockedRead2Res?
  let blockedRead2ActionsOk? :=
    actionsOf? blockedRead2Res? == some [Action.streamData sid0 pC false]
  let blockedRead2NoDatagram? :=
    match actionsOf? blockedRead2Res? with
    | some acts => sentDatagrams acts == []
    | none => false
  let blockedRead2PnOk? :=
    match stBlockedRead?, blockedRead2St? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber)
    | _, _ => none
  let blockedRead2Relieved? := blockedRead2St?.map (fun st =>
    match rxBase? with
    | some base =>
        { st with
            applicationSpace :=
              { st.applicationSpace with
                  recovery :=
                    { st.applicationSpace.recovery with
                        congestion := base.applicationSpace.recovery.congestion } } }
    | none => st)
  let blockedRead2ExpectedFrames? :=
    match rxBase? with
    | some base =>
        match base.streams.findEntry sid0 with
        | some entry =>
            let preStream := entry.recv.stream.maxData
            let preConn := base.streams.recvFlow.maxData
            some [ .maxStreamData sid0.toVarint (vn (preStream + ab.length))
                 , .maxData (vn (preConn + ab.length))
                 , .maxStreamData sid0.toVarint
                     (vn (preStream + ab.length + pC.length))
                 , .maxData (vn (preConn + ab.length + pC.length)) ]
        | none => none
    | none => none
  let blockedRead2ReleaseRes? := blockedRead2Relieved?.map (fun st =>
    runStep st t2 (.issueConnectionId [0x0b] none))
  let blockedRead2ReleaseSt? := stateOf? blockedRead2ReleaseRes?
  let blockedRead2ReleaseCreditOk? :=
    match blockedRead2Relieved?, blockedRead2ExpectedFrames?, blockedRead2ReleaseRes? with
    | some pre, some frames, some res =>
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber frames
          (datagramAt? (actionsOf? (some res)) 0)
    | _, _, _ => none
  let blockedRead2ReleaseSingleOk? := singleSendOk? blockedRead2ReleaseRes?
  let blockedRead2ReleasePnRelOk? :=
    match blockedRead2Relieved?, blockedRead2ReleaseSt? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let blockedRead2ReleaseStreamsPreservedOk? :=
    match blockedRead2St?, blockedRead2ReleaseSt? with
    | some pre, some post => some (post.streams == pre.streams)
    | _, _ => none
  let recvOnlyReady? := stRd?.map (fun st =>
    match stS? with
    | some source => { st with keys := source.keys }
    | none => st)
  let recvOnlyReleaseRes? := recvOnlyReady?.map (fun st =>
    runStep st t2 (.issueConnectionId [0x0b] none))
  let recvOnlyReleaseSt? := stateOf? recvOnlyReleaseRes?
  let recvOnlyReleaseCreditOk? := creditStateDatagramOk? recvOnlyReady? recvOnlyReleaseRes?
    sid0 (some appKeysServer)
  let recvOnlyReleaseSingleOk? := singleSendOk? recvOnlyReleaseRes?
  let recvOnlyReleasePnRelOk? :=
    match recvOnlyReady?, recvOnlyReleaseSt? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let recvOnlyReleaseStreamsUnchangedOk? :=
    match stRd?, recvOnlyReleaseSt? with
    | some pre, some post => some (post.streams == pre.streams)
    | _, _ => none
  let recvOnlyPostReleaseRes? := recvOnlyReleaseSt?.map (fun st =>
    runStep st t2 .acceptStream)
  [ checkEq "read/receive-0-ok" (some true) (r0?.map okFlag)
  , checkEq "read/receive-1-ok" (some true) (r1?.map okFlag)
  , checkEq "read/receive-2-ok" (some true) (r2?.map okFlag)
  , checkEq "read/receive-3-ok" (some true) (r3?.map okFlag)
  , checkEq "read/receive-4-ok" (some true) (r4?.map okFlag)
  , checkEq "read/last-ack-datagram" (some true) lastAckOk?
  , checkEq "read/active-dcid-client" (some clientScid)
      (stData?.map (fun st => st.activeDcid))
  , checkEq "read/has-stream" (some true)
      (stData?.map (fun st => st.streams.hasStream sid0))
  , checkEq "read/entry-contiguous" (some 8)
      (entryField? stData? sid0 (fun e => e.recv.contiguous))
  , checkEq "read/entry-highest-offset" (some 8)
      (recvField? stData? sid0 (fun r => r.highestOffset))
  , checkEq "read/entry-final-size" (some (some 8))
      (recvField? stData? sid0 (fun r => r.finalSize))
  , checkEq "read/entry-segments"
      (some ([ { offset := 0, data := abc }
             , { offset := 1, data := bcd }
             , { offset := 3, data := de }
             , { offset := 5, data := xy }
             , { offset := 7, data := zByte } ] : List Segment))
      (entryField? stData? sid0 (fun e => e.recv.segments))
  , checkEq "read/segments-sorted" (some true)
      (entryField? stData? sid0 (fun e => segmentPairwiseLe e.recv.segments))
  , checkEq "read/contiguous-bytes" (some abcdexyz)
      (entryField? stData? sid0 (fun e => StreamTable.contiguousBytes e.recv))
  , checkEq "read/data-available" (some abcdexyz)
      (stData?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/read-offset-zero" (some 0)
      (entryField? stData? sid0 (fun e => e.readOffset))
  , checkEq "read/accepted-false" (some false)
      (entryField? stData? sid0 (fun e => e.accepted))
  , checkEq "read/accept-queue" (some [sid0])
      (stData?.map (fun st => st.streams.acceptQueue))
  , checkEq "read/well-formed" (some true)
      (stData?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/limit-refused" (some true)
      (refuseResult? limitRes? (.stream .flowControlExceeded))
  , checkEq "read/first-ok" (some true) (read1Res?.map okFlag)
  , checkEq "read/first-actions-count" (some true) (actionCountOk? read1Actions? 2)
  , checkEq "read/first-stream-data" (some true)
      (firstStreamDataOk? read1Actions? sid0 abcd false)
  , checkEq "read/first-credit-frames" (some true) read1CreditOk?
  , checkEq "read/first-read-offset"
      (some (0 + abcd.length))
      (entryField? stR1? sid0 (fun e => e.readOffset))
  , checkEq "read/first-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stData? sid0) (recvStreamLimit? stR1? sid0)
        abcd.length)
  , checkEq "read/first-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stData?) (connRecvLimit? stR1?) abcd.length)
  , checkEq "read/first-available" (some exyz)
      (stR1?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/first-well-formed" (some true)
      (stR1?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/second-ok" (some true) (read2Res?.map okFlag)
  , checkEq "read/second-actions-count" (some true) (actionCountOk? read2Actions? 2)
  , checkEq "read/second-stream-data" (some true)
      (firstStreamDataOk? read2Actions? sid0 exyz true)
  , checkEq "read/second-credit-frames" (some true) read2CreditOk?
  , checkEq "read/second-read-offset" (some 8)
      (entryField? stR2? sid0 (fun e => e.readOffset))
  , checkEq "read/second-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stR1? sid0) (recvStreamLimit? stR2? sid0)
        exyz.length)
  , checkEq "read/second-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stR1?) (connRecvLimit? stR2?) exyz.length)
  , checkEq "read/second-available-empty" (some ([] : Bytes))
      (stR2?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/second-fin-seen" (some true)
      (entryField? stR2? sid0 (fun e => e.finSeen))
  , checkEq "read/third-ok" (some true) (read3Res?.map okFlag)
  , checkEq "read/third-actions" (some [Action.streamData sid0 [] false])
      (actionsOf? read3Res?)
  , checkEq "read/third-no-datagram-pn" (some true) read3PnOk?
  , checkEq "read/third-read-offset" (some 8)
      (entryField? stR3? sid0 (fun e => e.readOffset))
  , checkEq "read/third-limits-unchanged" (some true)
      (match connRecvLimit? stR2?, connRecvLimit? stR3? with
       | some a, some b => some (a == b)
       | _, _ => none)
  , checkEq "read/refuse-absent" (some true)
      (refuseResult? readAbsentRes? .streamNotFound)
  , checkEq "read/refuse-uni" (some true)
      (refuseResult? readUniRes? (.stream .invalidTransition))
  , checkEq "read/fin-scenario-ok" (some true) (readKRes?.map okFlag)
  , checkEq "read/fin-scenario-actions-count" (some true) (actionCountOk? readKActions? 2)
  , checkEq "read/fin-scenario-stream-data" (some true)
      (firstStreamDataOk? readKActions? sid4 kl false)
  , checkEq "read/fin-scenario-credit" (some true) readKCreditOk?
  , checkEq "read/fin-scenario-read-offset" (some 2)
      (entryField? stF1? sid4 (fun e => e.readOffset))
  , checkEq "read/fin-scenario-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stK? sid4) (recvStreamLimit? stF1? sid4) kl.length)
  , checkEq "read/fin-scenario-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stK?) (connRecvLimit? stF1?) kl.length)
  , checkEq "read/fin-receive-ok" (some true) (finRes?.map okFlag)
  , checkEq "read/fin-final-size" (some (some 2))
      (entryField? stFin? sid4 (fun e => e.finalSize))
  , checkEq "read/fin-recv-final-size" (some (some 2))
      (recvField? stFin? sid4 (fun r => r.finalSize))
  , checkEq "read/fin-contiguous" (some 2)
      (entryField? stFin? sid4 (fun e => e.recv.contiguous))
  , checkEq "read/fin-recv-highest" (some 2)
      (recvField? stFin? sid4 (fun r => r.highestOffset))
  , checkEq "read/fin-read-zero-actions" (some [Action.streamData sid4 [] true])
      (actionsOf? readFin0Res?)
  , checkEq "read/fin-read-zero-offset" (some 2)
      (entryField? stFinRead? sid4 (fun e => e.readOffset))
  , checkEq "read/fin-read-zero-limits-unchanged" (some true)
      (match recvStreamLimit? stFin? sid4, recvStreamLimit? stFinRead? sid4,
          connRecvLimit? stFin?, connRecvLimit? stFinRead? with
       | some a, some b, some c, some d => some (a == b && c == d)
       | _, _, _, _ => none)
  , checkEq "read/fin-read-again-actions" (some [Action.streamData sid4 [] false])
      (actionsOf? readFinAgainRes?)
  , checkEq "read/fin-read-again-offset" (some 2)
      (entryField? stFinAgain? sid4 (fun e => e.readOffset))
  , checkEq "read/congestion-blocked-ok" (some true) (blockedReadRes?.map okFlag)
  , checkEq "read/congestion-blocked-actions"
      (some [Action.streamData sid0 ab false]) (actionsOf? blockedReadRes?)
  , checkEq "read/congestion-blocked-offset" (some 2)
      (entryField? stBlockedRead? sid0 (fun e => e.readOffset))
  , checkEq "read/congestion-blocked-available" (some pC)
      (stBlockedRead?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/congestion-blocked-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? rxBase? sid0) (recvStreamLimit? stBlockedRead? sid0)
        ab.length)
  , checkEq "read/congestion-blocked-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? rxBase?) (connRecvLimit? stBlockedRead?) ab.length)
  , checkEq "read/congestion-blocked-no-credit-datagram" true
      (match actionsOf? blockedReadRes? with
       | some acts => sentDatagrams acts == []
       | none => false)
  , checkEq "read/congestion-blocked-actions-count" (some true)
      (actionCountOk? (actionsOf? blockedReadRes?) 1)
  , checkEq "read/congestion-blocked-no-datagram-pn" (some true) blockedReadPnOk?
  , checkEq "read/congestion-blocked-well-formed" (some true)
      (stBlockedRead?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/congestion-control-ok" (some true) (normalReadRes?.map okFlag)
  , checkEq "read/congestion-control-actions-count" (some true)
      (actionCountOk? (actionsOf? normalReadRes?) 2)
  , checkEq "read/congestion-control-data" (some true)
      (firstStreamDataOk? (actionsOf? normalReadRes?) sid0 ab false)
  , checkEq "read/congestion-control-credit" (some true) normalReadCreditOk?
  , checkEq "read/congestion-control-stream-limit" (some true)
      (limitIncreaseOk? (recvStreamLimit? rxBase? sid0) (recvStreamLimit? stNormalRead? sid0)
        ab.length)
  , checkEq "read/congestion-control-conn-limit" (some true)
      (limitIncreaseOk? (connRecvLimit? rxBase?) (connRecvLimit? stNormalRead?) ab.length)
  , checkEq "read/congestion-control-offset" (some 2)
      (entryField? stNormalRead? sid0 (fun e => e.readOffset))
  , checkEq "read/blocked-release-ok" (some true) (blockedReleaseRes?.map okFlag)
  , checkEq "read/blocked-release-single-datagram" (some true) blockedReleaseSingleOk?
  , checkEq "read/blocked-release-credit-frames" (some true) blockedReleaseCreditOk?
  , checkEq "read/blocked-release-pn-relation" (some true) blockedReleasePnRelOk?
  , checkEq "read/blocked-release-streams-preserved" (some true)
      blockedReleaseStreamsUnchangedOk?
  , checkEq "read/blocked-release-well-formed" (some true)
      (blockedReleaseSt?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/blocked-release-followup-ok" (some true)
      (blockedPostReleaseRes?.map okFlag)
  , checkEq "read/blocked-release-followup-actions"
      (some [Action.streamAccepted sid0])
      (actionsOf? blockedPostReleaseRes?)
  , checkEq "read/repeated-blocked-ok" (some true) (blockedRead2Res?.map okFlag)
  , checkEq "read/repeated-blocked-actions" true blockedRead2ActionsOk?
  , checkEq "read/repeated-blocked-offset" (some 3)
      (entryField? blockedRead2St? sid0 (fun e => e.readOffset))
  , checkEq "read/repeated-blocked-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stBlockedRead? sid0)
        (recvStreamLimit? blockedRead2St? sid0) pC.length)
  , checkEq "read/repeated-blocked-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stBlockedRead?) (connRecvLimit? blockedRead2St?)
        pC.length)
  , checkEq "read/repeated-blocked-total-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? rxBase? sid0)
        (recvStreamLimit? blockedRead2St? sid0) (ab.length + pC.length))
  , checkEq "read/repeated-blocked-total-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? rxBase?) (connRecvLimit? blockedRead2St?)
        (ab.length + pC.length))
  , checkEq "read/repeated-blocked-no-credit-datagram" true blockedRead2NoDatagram?
  , checkEq "read/repeated-blocked-no-datagram-pn" (some true) blockedRead2PnOk?
  , checkEq "read/repeated-blocked-well-formed" (some true)
      (blockedRead2St?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/repeated-release-ok" (some true)
      (blockedRead2ReleaseRes?.map okFlag)
  , checkEq "read/repeated-release-single-datagram" (some true)
      blockedRead2ReleaseSingleOk?
  , checkEq "read/repeated-release-credit-frames-order" (some true)
      blockedRead2ReleaseCreditOk?
  , checkEq "read/repeated-release-pn-relation" (some true)
      blockedRead2ReleasePnRelOk?
  , checkEq "read/repeated-release-streams-preserved" (some true)
      blockedRead2ReleaseStreamsPreservedOk?
  , checkEq "read/repeated-release-well-formed" (some true)
      (blockedRead2ReleaseSt?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/recv-only-ok" (some true) (recvOnlyRes?.map okFlag)
  , checkEq "read/recv-only-actions-empty" (some ([] : List Action))
      (actionsOf? recvOnlyRes?)
  , checkEq "read/recv-only-read-actions"
      (some [Action.streamData sid0 abc false])
      (actionsOf? readRvRes?)
  , checkEq "read/recv-only-read-offset" (some 3)
      (entryField? stRd? sid0 (fun e => e.readOffset))
  , checkEq "read/recv-only-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stRv? sid0) (recvStreamLimit? stRd? sid0)
        abc.length)
  , checkEq "read/recv-only-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stRv?) (connRecvLimit? stRd?) abc.length)
  , checkEq "read/recv-only-available-empty" (some ([] : Bytes))
      (stRd?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/recv-only-release-ok" (some true)
      (recvOnlyReleaseRes?.map okFlag)
  , checkEq "read/recv-only-release-single-datagram" (some true)
      recvOnlyReleaseSingleOk?
  , checkEq "read/recv-only-release-credit-frames" (some true)
      recvOnlyReleaseCreditOk?
  , checkEq "read/recv-only-release-pn-relation" (some true)
      recvOnlyReleasePnRelOk?
  , checkEq "read/recv-only-release-streams-preserved" (some true)
      recvOnlyReleaseStreamsUnchangedOk?
  , checkEq "read/recv-only-release-well-formed" (some true)
      (recvOnlyReleaseSt?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/recv-only-release-followup-ok" (some true)
      (recvOnlyPostReleaseRes?.map okFlag)
  , checkEq "read/recv-only-release-followup-actions"
      (some [Action.streamAccepted sid0])
      (actionsOf? recvOnlyPostReleaseRes?)
  , checkEq "read/reset-rx-ok" (some true) (resetRxRes?.map okFlag)
  , checkEq "read/reset-rx-actions-count" (some true)
      (actionCountOk? (actionsOf? resetRxRes?) 2)
  , checkEq "read/reset-rx-stream-reset" (some true)
      (firstStreamResetOk? (actionsOf? resetRxRes?) sid0 (v 3 (by decide)))
  , checkEq "read/reset-rx-ack" (some true) resetAckOk?
  , checkEq "read/reset-rx-entry" (some true)
      (stReset?.map (fun st =>
        st.streams.hasStream sid0
          && (st.streams.findEntry sid0).map (fun e =>
              e.kind == .bidi && e.initiator == .client && !e.accepted
                && e.recv.stream.state == .reset
                && e.recv.stream.finalSize == some 2
                && e.finalSize == some 2
                && e.resetCode == some (v 3 (by decide))
                && e.recv.stream.resetCode == some (v 3 (by decide))) == some true
          && st.streams.acceptQueue == [sid0]))
  , checkEq "read/reset-rx-limits" (some true)
      (stReset?.map (fun st =>
        st.streams.recvFlow.maxData == 40
          && (st.streams.findEntry sid0).map (fun e => e.recv.stream.maxData) == some 16))
  , checkEq "read/reset-read-ok" (some true) (readResetRes?.map okFlag)
  , checkEq "read/reset-read-actions" (some [Action.streamData sid0 [] false])
      (actionsOf? readResetRes?)
  , checkEq "read/reset-read-state" (some true)
      (stResetRead?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.readOffset == 0
            && e.recv.stream.state == .reset
            && e.finalSize == some 2
            && e.resetCode == some (v 3 (by decide))
            && e.recv.stream.maxData == 16) == some true
          && st.streams.recvFlow.maxData == 40))
  ]

private def streamWriteCases : List CheckCase :=
  let stS? := stServer?
  let openRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO? := stateOf? openRes?
  let write1Res? := stO?.map (fun st => runStep st t2 (.writeStream sid1 abcd false))
  let stW1? := stateOf? write1Res?
  let write1Actions? := actionsOf? write1Res?
  let write1D? := datagramAt? write1Actions? 0
  let write1Check? :=
    match stO?, write1D? with
    | some pre, some bytes =>
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stream sid1.toVarint off0 false abcd] (some bytes)
    | _, _ => none
  let write1DcidOk? :=
    match stO?, write1D? with
    | some pre, some bytes =>
        match shortParsed? (some appKeysServer) pre.activeDcid
            pre.applicationSpace.nextPacketNumber (some bytes) with
        | some p => some (p.header.dcid == pre.activeDcid && pre.activeDcid == clientScid)
        | none => some false
    | _, _ => none
  let write1PrePn? := stO?.map (fun st => st.applicationSpace.nextPacketNumber)
  let write1PostPnOk? :=
    match stO?, stW1? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber == pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let expectedHandshakeDone? :=
    rawShort (derivedKeys appSecretServer) clientScid 0 [Frame.handshakeDone]
  let write1SentOk? :=
    match stO?, stW1?, write1D? with
    | some _, some post, some bytes =>
        let expectedFrames : List Frame := [.stream sid1.toVarint off0 false abcd]
        match expectedHandshakeDone? with
        | some expected =>
            some (post.applicationSpace.sentFrames ==
                [ { packetNumber := 0, frames := [Frame.handshakeDone] }
                , { packetNumber := 1, frames := expectedFrames } ]
              && post.applicationSpace.recovery.sent ==
                [ { packetNumber := 0, sentAt := t1, size := expected.length,
                    ackEliciting := true }
                , { packetNumber := 1, sentAt := t2, size := bytes.length,
                    ackEliciting := true } ])
        | none => none
    | _, _, _ => none
  let write1BytesOk? :=
    match stO?, stW1?, write1D? with
    | some pre, some post, some bytes =>
        some (post.bytesSent == pre.bytesSent + bytes.length)
    | _, _, _ => none
  let write2Res? := stW1?.map (fun st => runStep st t2 (.writeStream sid1 efg false))
  let stW2? := stateOf? write2Res?
  let write2Check? :=
    match stW1?, datagramAt? (actionsOf? write2Res?) 0 with
    | some pre, some bytes =>
        let preOffset := match pre.streams.sendStream sid1 with
          | some s => s.nextOffset
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stream sid1.toVarint (vn preOffset) false efg] (some bytes)
    | _, _ => none
  let openBidi2Res? := stO?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO2? := stateOf? openBidi2Res?
  let writePQRes? := stO2?.map (fun st => runStep st t2 (.writeStream sid5 pq false))
  let stPQ? := stateOf? writePQRes?
  let finishRes? := stPQ?.map (fun st => runStep st t2 (.finishStream sid5))
  let stF? := stateOf? finishRes?
  let finishCheck? :=
    match stPQ?, datagramAt? (actionsOf? finishRes?) 0 with
    | some pre, some bytes =>
        let preOffset := match pre.streams.sendStream sid5 with
          | some s => s.nextOffset
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stream sid5.toVarint (vn preOffset) true []] (some bytes)
    | _, _ => none
  let finishAgainRes? := stF?.map (fun st => runStep st t2 (.finishStream sid5))
  let writeAfterFinishRes? := stF?.map (fun st => runStep st t2 (.writeStream sid5 pR false))
  let limit7Res? := stW1?.map (fun st => runStep st t2 (.writeStream sid1 sevenBytes false))
  let limit6Res? := stW1?.map (fun st => runStep st t2 (.writeStream sid1 sixBytes false))
  let stLimit6? := stateOf? limit6Res?
  let limit6Check? :=
    match stW1?, datagramAt? (actionsOf? limit6Res?) 0 with
    | some pre, some bytes =>
        let preOffset := match pre.streams.sendStream sid1 with
          | some s => s.nextOffset
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stream sid1.toVarint (vn preOffset) false sixBytes] (some bytes)
    | _, _ => none
  let lowOpen1? := serverLowConn?.map (fun st => runStep st t2 (.openStream .bidi))
  let lowSt1? := stateOf? lowOpen1?
  let lowOpen2? := lowSt1?.map (fun st => runStep st t2 (.openStream .bidi))
  let lowSt2? := stateOf? lowOpen2?
  let lowWrite1? := lowSt2?.map (fun st => runStep st t2 (.writeStream sid1 ab false))
  let lowStW1? := stateOf? lowWrite1?
  let lowWrite2Ref? := lowStW1?.map (fun st => runStep st t2 (.writeStream sid5 cd false))
  let lowWrite2Ok? := lowStW1?.map (fun st => runStep st t2 (.writeStream sid5 pA false))
  let lowStW2? := stateOf? lowWrite2Ok?
  let lowWrite2Check? :=
    match lowStW1?, datagramAt? (actionsOf? lowWrite2Ok?) 0 with
    | some pre, some bytes =>
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stream sid5.toVarint off0 false pA] (some bytes)
    | _, _ => none
  let noKeyOpen? := serverNoSecrets?.map (fun st => runStep st t2 (.openStream .bidi))
  let stNoKey? := stateOf? noKeyOpen?
  let noKeyWrite? := stNoKey?.map (fun st => runStep st t2 (.writeStream sid1 pA false))
  let noKeyFinish? := stNoKey?.map (fun st => runStep st t2 (.finishStream sid1))
  let noKeyReset? := stNoKey?.map (fun st => runStep st t2 (.resetStream sid1 (v 1 (by decide))))
  let noKeyStop? := stNoKey?.map (fun st => runStep st t2 (.stopSending sid1 (v 1 (by decide))))
  let ctrlWrite? := stO?.map (fun st => runStep st t2 (.writeStream sid1 pA false))
  let ctrlFinish? := stO?.map (fun st => runStep st t2 (.finishStream sid1))
  let ctrlReset? := stO?.map (fun st => runStep st t2 (.resetStream sid1 (v 1 (by decide))))
  let ctrlStop? := stO?.map (fun st => runStep st t2 (.stopSending sid1 (v 1 (by decide))))
  let blockedSt? := stO?.map withZeroCwnd
  let blockedWrite? := blockedSt?.map (fun st => runStep st t2 (.writeStream sid1 pA false))
  let blockedReset? := blockedSt?.map (fun st => runStep st t2 (.resetStream sid1 (v 1 (by decide))))
  let blockedStop? := blockedSt?.map (fun st => runStep st t2 (.stopSending sid1 (v 1 (by decide))))
  let blockedFinSt? := stO2?.map withZeroCwnd
  let blockedFinish? := blockedFinSt?.map (fun st => runStep st t2 (.finishStream sid5))
  let ctrlFinish5? := stO2?.map (fun st => runStep st t2 (.finishStream sid5))
  let absentWrite? := stS?.map (fun st => runStep st t2 (.writeStream sid1 pA false))
  let absentFinish? := stS?.map (fun st => runStep st t2 (.finishStream sid1))
  let absentReset? := stS?.map (fun st => runStep st t2 (.resetStream sid1 (v 1 (by decide))))
  let absentStop? := stS?.map (fun st => runStep st t2 (.stopSending sid1 (v 1 (by decide))))
  let peerUniRes? := receiveFromClient? stS? 0
    [.stream sid2.toVarint off0 false uByte]
  let stPeerUni? := stateOf? peerUniRes?
  let peerUniWrite? := stPeerUni?.map (fun st => runStep st t2 (.writeStream sid2 pA false))
  let peerUniReset? := stPeerUni?.map (fun st => runStep st t2 (.resetStream sid2 (v 1 (by decide))))
  let peerUniFinish? := stPeerUni?.map (fun st => runStep st t2 (.finishStream sid2))
  [ checkEq "write/open-ok" (some true) (openRes?.map okFlag)
  , checkEq "write/first-ok" (some true) (write1Res?.map okFlag)
  , checkEq "write/first-actions-single" (some true) (singleSendOk? write1Res?)
  , checkEq "write/first-frame" (some true) write1Check?
  , checkEq "write/first-dcid-peer-active" (some true) write1DcidOk?
  , checkEq "write/first-pn-relation" (some true) write1PostPnOk?
  , checkEq "write/first-pre-pn" (some 1) write1PrePn?
  , checkEq "write/first-send-state" (some SendState.send)
      (sendField? stW1? sid1 (fun s => s.state))
  , checkEq "write/first-next-offset" (some 4)
      (sendField? stW1? sid1 (fun s => s.nextOffset))
  , checkEq "write/first-send-limit" (some 10)
      (sendField? stW1? sid1 (fun s => s.maxData))
  , checkEq "write/first-final-size" (some (none : Option Nat))
      (sendField? stW1? sid1 (fun s => s.finalSize))
  , checkEq "write/first-highest" (some 4)
      (stW1?.map (fun st => st.streams.sendFlow.highest sid1))
  , checkEq "write/first-total" (some 4)
      (stW1?.map (fun st => st.streams.sendFlow.total))
  , checkEq "write/first-conn-limit" (some 30)
      (stW1?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "write/first-well-formed" (some true)
      (stW1?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "write/first-sent-frames" (some true) write1SentOk?
  , checkEq "write/first-bytes-sent" (some true) write1BytesOk?
  , checkEq "write/second-ok" (some true) (write2Res?.map okFlag)
  , checkEq "write/second-frame" (some true) write2Check?
  , checkEq "write/second-next-offset" (some 7)
      (sendField? stW2? sid1 (fun s => s.nextOffset))
  , checkEq "write/second-highest" (some 7)
      (stW2?.map (fun st => st.streams.sendFlow.highest sid1))
  , checkEq "write/second-total" (some 7)
      (stW2?.map (fun st => st.streams.sendFlow.total))
  , checkEq "write/finish-ok" (some true) (finishRes?.map okFlag)
  , checkEq "write/finish-frame" (some true) finishCheck?
  , checkEq "write/finish-state" (some SendState.sent)
      (sendField? stF? sid5 (fun s => s.state))
  , checkEq "write/finish-next-offset" (some 2)
      (sendField? stF? sid5 (fun s => s.nextOffset))
  , checkEq "write/finish-final-size" (some (some 2))
      (sendField? stF? sid5 (fun s => s.finalSize))
  , checkEq "write/finish-again-refused" (some true)
      (refuseResult? finishAgainRes? (.stream .invalidTransition))
  , checkEq "write/after-finish-refused" (some true)
      (refuseResult? writeAfterFinishRes? (.stream .invalidTransition))
  , checkEq "write/limit7-refused" (some true)
      (refuseResult? limit7Res? (.stream .flowControlExceeded))
  , checkEq "write/limit7-pre-unchanged" (some true)
      (stW1?.map (fun st =>
        (st.streams.sendStream sid1).map (fun s => s.nextOffset) == some 4
          && st.streams.sendFlow.highest sid1 == 4
          && st.streams.sendFlow.total == 4))
  , checkEq "write/limit6-ok" (some true) (limit6Res?.map okFlag)
  , checkEq "write/limit6-frame" (some true) limit6Check?
  , checkEq "write/limit6-next-offset" (some 10)
      (sendField? stLimit6? sid1 (fun s => s.nextOffset))
  , checkEq "write/limit6-highest" (some 10)
      (stLimit6?.map (fun st => st.streams.sendFlow.highest sid1))
  , checkEq "write/limit6-total" (some 10)
      (stLimit6?.map (fun st => st.streams.sendFlow.total))
  , checkEq "write/conn-first-open-ok" (some true) (lowOpen1?.map okFlag)
  , checkEq "write/conn-second-open-ok" (some true) (lowOpen2?.map okFlag)
  , checkEq "write/conn-first-write-ok" (some true) (lowWrite1?.map okFlag)
  , checkEq "write/conn-first-total" (some 2)
      (lowStW1?.map (fun st => st.streams.sendFlow.total))
  , checkEq "write/conn-over-limit-refused" (some true)
      (refuseResult? lowWrite2Ref? (.stream .flowControlExceeded))
  , checkEq "write/conn-exact-ok" (some true) (lowWrite2Ok?.map okFlag)
  , checkEq "write/conn-exact-frame" (some true) lowWrite2Check?
  , checkEq "write/conn-exact-total" (some 3)
      (lowStW2?.map (fun st => st.streams.sendFlow.total))
  , checkEq "write/conn-exact-highest-sid5" (some 1)
      (lowStW2?.map (fun st => st.streams.sendFlow.highest sid5))
  , checkEq "write/conn-total-within-limit" (some true)
      (lowStW2?.map (fun st => st.streams.sendFlow.total ≤ st.streams.sendFlow.maxData))
  , checkEq "write/conn-well-formed" (some true)
      (lowStW2?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "write/nokey-open-ok" (some true) (noKeyOpen?.map okFlag)
  , checkEq "write/nokey-write-refused" (some true)
      (refuseResult? noKeyWrite? .keysUnavailable)
  , checkEq "write/nokey-finish-refused" (some true)
      (refuseResult? noKeyFinish? .keysUnavailable)
  , checkEq "write/nokey-reset-refused" (some true)
      (refuseResult? noKeyReset? .keysUnavailable)
  , checkEq "write/nokey-stop-refused" (some true)
      (refuseResult? noKeyStop? .keysUnavailable)
  , checkEq "write/ctrl-write-ok" (some true) (ctrlWrite?.map okFlag)
  , checkEq "write/ctrl-write-single-datagram" (some true) (singleSendOk? ctrlWrite?)
  , checkEq "write/ctrl-finish-ok" (some true) (ctrlFinish?.map okFlag)
  , checkEq "write/ctrl-finish-single-datagram" (some true) (singleSendOk? ctrlFinish?)
  , checkEq "write/ctrl-reset-ok" (some true) (ctrlReset?.map okFlag)
  , checkEq "write/ctrl-reset-single-datagram" (some true) (singleSendOk? ctrlReset?)
  , checkEq "write/ctrl-stop-ok" (some true) (ctrlStop?.map okFlag)
  , checkEq "write/ctrl-stop-single-datagram" (some true) (singleSendOk? ctrlStop?)
  , checkEq "write/congestion-write-refused" (some true)
      (refuseResult? blockedWrite? .invalidState)
  , checkEq "write/congestion-write-control" (some true) (ctrlWrite?.map okFlag)
  , checkEq "write/congestion-finish-refused" (some true)
      (refuseResult? blockedFinish? .invalidState)
  , checkEq "write/congestion-finish-control" (some true) (ctrlFinish5?.map okFlag)
  , checkEq "write/congestion-reset-refused" (some true)
      (refuseResult? blockedReset? .invalidState)
  , checkEq "write/congestion-stop-refused" (some true)
      (refuseResult? blockedStop? .invalidState)
  , checkEq "write/congestion-reset-control" (some true) (ctrlReset?.map okFlag)
  , checkEq "write/congestion-stop-control" (some true) (ctrlStop?.map okFlag)
  , checkEq "write/absent-write" (some true)
      (refuseResult? absentWrite? .streamNotFound)
  , checkEq "write/absent-finish" (some true)
      (refuseResult? absentFinish? .streamNotFound)
  , checkEq "write/absent-reset" (some true)
      (refuseResult? absentReset? .streamNotFound)
  , checkEq "write/absent-stop" (some true)
      (refuseResult? absentStop? .streamNotFound)
  , checkEq "write/peer-uni-invalid-write" (some true)
      (refuseResult? peerUniWrite? (.stream .invalidTransition))
  , checkEq "write/peer-uni-invalid-reset" (some true)
      (refuseResult? peerUniReset? (.stream .invalidTransition))
  , checkEq "write/peer-uni-invalid-finish" (some true)
      (refuseResult? peerUniFinish? (.stream .invalidTransition))
  ]

private def streamResetStopCases : List CheckCase :=
  let stS? := stServer?
  let openRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO? := stateOf? openRes?
  let writeRes? := stO?.map (fun st => runStep st t2 (.writeStream sid1 abcd false))
  let stW? := stateOf? writeRes?
  let resetRes? := stW?.map (fun st => runStep st t2 (.resetStream sid1 (v 7 (by decide))))
  let stR? := stateOf? resetRes?
  let resetCheck? :=
    match stW?, datagramAt? (actionsOf? resetRes?) 0 with
    | some pre, some bytes =>
        let preOffset := match pre.streams.sendStream sid1 with
          | some s => s.nextOffset
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.resetStream sid1.toVarint (v 7 (by decide)) (vn preOffset)] (some bytes)
    | _, _ => none
  let afterWrite? := stR?.map (fun st => runStep st t2 (.writeStream sid1 pX false))
  let afterFinish? := stR?.map (fun st => runStep st t2 (.finishStream sid1))
  let afterReset2? := stR?.map (fun st => runStep st t2 (.resetStream sid1 (v 8 (by decide))))
  let open2Res? := stO?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO2? := stateOf? open2Res?
  let writePQRes? := stO2?.map (fun st => runStep st t2 (.writeStream sid5 pq false))
  let stPQ? := stateOf? writePQRes?
  let finish5Res? := stPQ?.map (fun st => runStep st t2 (.finishStream sid5))
  let stF5? := stateOf? finish5Res?
  let resetAfterFinRes? := stF5?.map (fun st => runStep st t2 (.resetStream sid5 (v 9 (by decide))))
  let stRAF? := stateOf? resetAfterFinRes?
  let resetAfterFinCheck? :=
    match stF5?, datagramAt? (actionsOf? resetAfterFinRes?) 0 with
    | some pre, some bytes =>
        let preFinal := match pre.streams.sendStream sid5 with
          | some s => (match s.finalSize with | some f => f | none => 0)
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.resetStream sid5.toVarint (v 9 (by decide)) (vn preFinal)] (some bytes)
    | _, _ => none
  let stopRes? := stO?.map (fun st => runStep st t2 (.stopSending sid1 (v 9 (by decide))))
  let stS1? := stateOf? stopRes?
  let stopCheck? :=
    match stO?, datagramAt? (actionsOf? stopRes?) 0 with
    | some pre, some bytes =>
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stopSending sid1.toVarint (v 9 (by decide))] (some bytes)
    | _, _ => none
  let stopSendUnchanged? :=
    match stO?, stS1? with
    | some pre, some post => some (post.streams.sendStream sid1 == pre.streams.sendStream sid1)
    | _, _ => none
  let uniOpenRes? := stS?.map (fun st => runStep st t2 (.openStream .uni))
  let stUni? := stateOf? uniOpenRes?
  let stopUniRes? := stUni?.map (fun st => runStep st t2 (.stopSending sid3 (v 9 (by decide))))
  let openWRes? := stO?.map (fun st => runStep st t2 (.writeStream sid1 ab false))
  let stOpenW? := stateOf? openWRes?
  let incomingStopRes? := receiveFromClient? stOpenW? 0
    [.stopSending sid1.toVarint (v 5 (by decide))]
  let stInStop? := stateOf? incomingStopRes?
  let inStopActs? := actionsOf? incomingStopRes?
  let inStopRespOk? :=
    match stOpenW?, datagramAt? inStopActs? 0 with
    | some pre, some bytes =>
        let preOffset := match pre.streams.sendStream sid1 with
          | some s => s.nextOffset
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.resetStream sid1.toVarint (v 5 (by decide)) (vn preOffset)] (some bytes)
    | _, _ => none
  let inStopAckOk? :=
    match stOpenW?, stInStop?, inStopActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 1)
          (some appKeysServer) (pre.applicationSpace.nextPacketNumber + 1)
          pre.activeDcid t2
    | _, _, _ => none
  let incomingStop2Res? := receiveFromClient? stInStop? 1
    [.stopSending sid1.toVarint (v 6 (by decide))]
  let stInStop2? := stateOf? incomingStop2Res?
  let inStop2Acts? := actionsOf? incomingStop2Res?
  let inStop2AckOk? :=
    match stInStop?, stInStop2?, inStop2Acts? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 0)
          (some appKeysServer) pre.applicationSpace.nextPacketNumber
          pre.activeDcid t2
    | _, _, _ => none
  let stopPeerUniRes? := receiveFromClient? stS? 0
    [.stopSending sid2.toVarint (v 5 (by decide))]
  let stopLocalAbsentRes? := receiveFromClient? stS? 0
    [.stopSending sid5.toVarint (v 5 (by decide))]
  let resetRxRes? := receiveFromClient? stS? 0
    [.resetStream sid0.toVarint (v 3 (by decide)) (v 2 (by decide))]
  let stInReset? := stateOf? resetRxRes?
  let resetRxAckOk? :=
    match stS?, stInReset?, actionsOf? resetRxRes? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 0)
          (some appKeysServer) pre.applicationSpace.nextPacketNumber
          pre.activeDcid t2
    | _, _, _ => none
  let resetReadRes? := stInReset?.map (fun st => runStep st t2 (.readStream sid0 5))
  let stResetRead? := stateOf? resetReadRes?
  let afterStreamRes? := receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 false abc]
  let stAfterStream? := stateOf? afterStreamRes?
  let resetMismatchRes? := receiveFromClient? stAfterStream? 1
    [.resetStream sid0.toVarint (v 3 (by decide)) (v 2 (by decide))]
  let resetFlowRes? := receiveFromClient? stS? 0
    [.resetStream sid0.toVarint (v 3 (by decide)) (v 17 (by decide))]
  let uniOpen0Res? := stS?.map (fun st => runStep st t0 (.openStream .uni))
  let stUni0? := stateOf? uniOpen0Res?
  let resetUniRes? := receiveFromClient? stUni0? 0
    [.resetStream sid3.toVarint (v 3 (by decide)) off0]
  let resetHighRes? := receiveFromClient? stS? 0
    [.resetStream sid8.toVarint (v 3 (by decide)) off0]
  let resetAfterDataRes? := receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 false pA]
  let stAfterData? := stateOf? resetAfterDataRes?
  let resetAfterDataValid? := receiveFromClient? stAfterData? 1
    [.resetStream sid0.toVarint (v 3 (by decide)) (v 1 (by decide))]
  let stResetData? := stateOf? resetAfterDataValid?
  let readResetDataRes? := stResetData?.map (fun st => runStep st t2 (.readStream sid0 5))
  let finStreamRes? := receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 true ab]
  let stFinStream? := stateOf? finStreamRes?
  let finMismatchRes? := receiveFromClient? stFinStream? 1
    [.stream sid0.toVarint (v 3 (by decide)) false pC]
  let overlapRes? := receiveFromClient? stFinStream? 1
    [.stream sid0.toVarint (v 1 (by decide)) false pB]
  let stOverlap? := stateOf? overlapRes?
  [ checkEq "reset/local-ok" (some true) (resetRes?.map okFlag)
  , checkEq "reset/local-actions-single" (some true) (singleSendOk? resetRes?)
  , checkEq "reset/local-frame" (some true) resetCheck?
  , checkEq "reset/local-state" (some SendState.reset)
      (sendField? stR? sid1 (fun s => s.state))
  , checkEq "reset/local-next-offset" (some 4)
      (sendField? stR? sid1 (fun s => s.nextOffset))
  , checkEq "reset/local-final-size" (some (some 4))
      (sendField? stR? sid1 (fun s => s.finalSize))
  , checkEq "reset/local-reset-code" (some (some (v 7 (by decide))))
      (sendField? stR? sid1 (fun s => s.resetCode))
  , checkEq "reset/after-write-refused" (some true)
      (refuseResult? afterWrite? (.stream .invalidTransition))
  , checkEq "reset/after-finish-refused" (some true)
      (refuseResult? afterFinish? (.stream .invalidTransition))
  , checkEq "reset/after-reset-refused" (some true)
      (refuseResult? afterReset2? (.stream .invalidTransition))
  , checkEq "reset/after-fin-final-size"
      (some (some 2))
      (sendField? stF5? sid5 (fun s => s.finalSize))
  , checkEq "reset/after-fin-ok" (some true) (resetAfterFinRes?.map okFlag)
  , checkEq "reset/after-fin-frame" (some true) resetAfterFinCheck?
  , checkEq "reset/after-fin-state" (some true)
      (stRAF?.map (fun st =>
        (st.streams.sendStream sid5).map (fun s =>
          s.state == .reset && s.finalSize == some 2
            && s.resetCode == some (v 9 (by decide))) == some true))
  , checkEq "stop/local-ok" (some true) (stopRes?.map okFlag)
  , checkEq "stop/local-frame" (some true) stopCheck?
  , checkEq "stop/local-code" (some (some (v 9 (by decide))))
      (entryField? stS1? sid1 (fun e => e.stopSendingCode))
  , checkEq "stop/local-send-unchanged" (some true) stopSendUnchanged?
  , checkEq "stop/uni-refused" (some true)
      (refuseResult? stopUniRes? (.stream .invalidTransition))
  , checkEq "stop/incoming-ok" (some true) (incomingStopRes?.map okFlag)
  , checkEq "stop/incoming-actions-count" (some true) (actionCountOk? inStopActs? 3)
  , checkEq "stop/incoming-stopped-action" (some true)
      (firstStreamStoppedOk? inStopActs? sid1 (v 5 (by decide)))
  , checkEq "stop/incoming-response-frame" (some true) inStopRespOk?
  , checkEq "stop/incoming-ack-frame" (some true) inStopAckOk?
  , checkEq "stop/incoming-state" (some true)
      (stInStop?.map (fun st =>
        (st.streams.sendStream sid1).map (fun s =>
          s.state == .reset && s.finalSize == some 2
            && s.resetCode == some (v 5 (by decide))) == some true
          && (st.streams.findEntry sid1).map (fun e =>
              e.stopSendingCode == some (v 5 (by decide))) == some true))
  , checkEq "stop/incoming-second-ok" (some true) (incomingStop2Res?.map okFlag)
  , checkEq "stop/incoming-second-actions-count" (some true)
      (actionCountOk? inStop2Acts? 2)
  , checkEq "stop/incoming-second-stopped" (some true)
      (firstStreamStoppedOk? inStop2Acts? sid1 (v 6 (by decide)))
  , checkEq "stop/incoming-second-ack" (some true) inStop2AckOk?
  , checkEq "stop/incoming-second-state" (some true)
      (stInStop2?.map (fun st =>
        (st.streams.findEntry sid1).map (fun e =>
          e.stopSendingCode == some (v 6 (by decide))
            && e.send.map (fun s => s.state == .reset && s.finalSize == some 2
              && s.resetCode == some (v 5 (by decide))) == some true) == some true))
  , checkEq "stop/peer-uni-refused" (some true)
      (refuseResult? stopPeerUniRes? (.stream .invalidTransition))
  , checkEq "stop/local-absent-refused" (some true)
      (refuseResult? stopLocalAbsentRes? (.stream .invalidTransition))
  , checkEq "reset-rx/ok" (some true) (resetRxRes?.map okFlag)
  , checkEq "reset-rx/actions-count" (some true)
      (actionCountOk? (actionsOf? resetRxRes?) 2)
  , checkEq "reset-rx/stream-reset-action" (some true)
      (firstStreamResetOk? (actionsOf? resetRxRes?) sid0 (v 3 (by decide)))
  , checkEq "reset-rx/ack-frame" (some true) resetRxAckOk?
  , checkEq "reset-rx/state" (some true)
      (stInReset?.map (fun st =>
        st.streams.hasStream sid0
          && (st.streams.findEntry sid0).map (fun e =>
              e.kind == .bidi && e.initiator == .client && !e.accepted
                && e.recv.stream.state == .reset
                && e.recv.stream.finalSize == some 2
                && e.finalSize == some 2
                && e.resetCode == some (v 3 (by decide))) == some true
          && st.streams.acceptQueue == [sid0]))
  , checkEq "reset-rx/read-actions" (some [Action.streamData sid0 [] false])
      (actionsOf? resetReadRes?)
  , checkEq "reset-rx/read-state" (some true)
      (stResetRead?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.readOffset == 0 && e.recv.stream.state == .reset
            && e.finalSize == some 2
            && e.resetCode == some (v 3 (by decide))
            && e.recv.stream.maxData == 16) == some true
          && st.streams.recvFlow.maxData == 40))
  , checkEq "reset-rx/after-stream-ok" (some true)
      (afterStreamRes?.map okFlag)
  , checkEq "reset-rx/final-size-mismatch" (some true)
      (refuseResult? resetMismatchRes? (.stream .finalSizeMismatch))
  , checkEq "reset-rx/flow-over-limit" (some true)
      (refuseResult? resetFlowRes? (.stream .flowControlExceeded))
  , checkEq "reset-rx/local-uni-refused" (some true)
      (refuseResult? resetUniRes? (.stream .invalidTransition))
  , checkEq "reset-rx/peer-high-refused" (some true)
      (refuseResult? resetHighRes? (.stream .streamLimitExceeded))
  , checkEq "reset-rx/after-data-ok" (some true)
      (resetAfterDataValid?.map okFlag)
  , checkEq "reset-rx/after-data-action" (some true)
      (firstStreamResetOk? (actionsOf? resetAfterDataValid?) sid0 (v 3 (by decide)))
  , checkEq "reset-rx/after-data-state" (some true)
      (stResetData?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.recv.stream.state == .reset
            && e.recv.stream.finalSize == some 1
            && e.finalSize == some 1
            && e.readOffset == 0
            && e.resetCode == some (v 3 (by decide))) == some true))
  , checkEq "reset-rx/after-data-read-actions"
      (some [Action.streamData sid0 [] false])
      (actionsOf? readResetDataRes?)
  , checkEq "reset-rx/after-data-read-offset" (some 0)
      (entryField? (stateOf? readResetDataRes?) sid0 (fun e => e.readOffset))
  , checkEq "stream-fin/mismatch-first-ok" (some true)
      (finStreamRes?.map okFlag)
  , checkEq "stream-fin/mismatch-refused" (some true)
      (refuseResult? finMismatchRes? (.stream .finalSizeMismatch))
  , checkEq "stream-fin/overlap-ok" (some true) (overlapRes?.map okFlag)
  , checkEq "stream-fin/overlap-ack" (some true) (singleSendOk? overlapRes?)
  , checkEq "stream-fin/overlap-state" (some true)
      (stOverlap?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.finalSize == some 2 && e.recv.stream.highestOffset == 2
            && e.recv.contiguous == 2
            && StreamTable.contiguousBytes e.recv == ab) == some true))
  ]

private def streamFlowUpdateCases : List CheckCase :=
  let stS? := stServer?
  let maxDataRes? := receiveFromClient? stS? 0 [.maxData (v 45 (by decide))]
  let stMd? := stateOf? maxDataRes?
  let mdActs? := actionsOf? maxDataRes?
  let mdAckOk? :=
    match stS?, stMd?, mdActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 0)
          (some appKeysServer) pre.applicationSpace.nextPacketNumber
          pre.activeDcid t2
    | _, _, _ => none
  let maxDataDecRes? := receiveFromClient? stS? 0 [.maxData (v 29 (by decide))]
  let stMdDec? := stateOf? maxDataDecRes?
  let maxDataEqRes? := receiveFromClient? stS? 0 [.maxData (v 30 (by decide))]
  let stMdEq? := stateOf? maxDataEqRes?
  let openRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO? := stateOf? openRes?
  let maxStreamDataRes? := receiveFromClient? stO? 0
    [.maxStreamData sid1.toVarint (v 20 (by decide))]
  let stMs? := stateOf? maxStreamDataRes?
  let msActs? := actionsOf? maxStreamDataRes?
  let msAckOk? :=
    match stO?, stMs?, msActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 0)
          (some appKeysServer) pre.applicationSpace.nextPacketNumber
          pre.activeDcid t2
    | _, _, _ => none
  let maxStreamDataDecRes? := receiveFromClient? stMs? 1
    [.maxStreamData sid1.toVarint (v 19 (by decide))]
  let stMsDec? := stateOf? maxStreamDataDecRes?
  let maxStreamDataEqRes? := receiveFromClient? stMs? 1
    [.maxStreamData sid1.toVarint (v 20 (by decide))]
  let stMsEq? := stateOf? maxStreamDataEqRes?
  let maxStreamDataAbsentRes? := receiveFromClient? stS? 0
    [.maxStreamData sid5.toVarint (v 20 (by decide))]
  let maxStreamsBidiRes? := receiveFromClient? stS? 0 [.maxStreams true (v 4 (by decide))]
  let stMst? := stateOf? maxStreamsBidiRes?
  let mso1? := stMst?.map (fun st => runStep st t2 (.openStream .bidi))
  let sm1? := stateOf? mso1?
  let mso2? := sm1?.map (fun st => runStep st t2 (.openStream .bidi))
  let sm2? := stateOf? mso2?
  let mso3? := sm2?.map (fun st => runStep st t2 (.openStream .bidi))
  let sm3? := stateOf? mso3?
  let mso4? := sm3?.map (fun st => runStep st t2 (.openStream .bidi))
  let sm4? := stateOf? mso4?
  let mso5? := sm4?.map (fun st => runStep st t2 (.openStream .bidi))
  let maxStreamsDecRes? := receiveFromClient? stMst? 1
    [.maxStreams true (v 2 (by decide))]
  let stMstDec? := stateOf? maxStreamsDecRes?
  let maxStreamsBidiEqRes? := receiveFromClient? stMst? 1
    [.maxStreams true (v 4 (by decide))]
  let stMstEq? := stateOf? maxStreamsBidiEqRes?
  let maxStreamsUniRes? := receiveFromClient? stS? 0 [.maxStreams false (v 2 (by decide))]
  let stMstU? := stateOf? maxStreamsUniRes?
  let msu1? := stMstU?.map (fun st => runStep st t2 (.openStream .uni))
  let su1? := stateOf? msu1?
  let msu2? := su1?.map (fun st => runStep st t2 (.openStream .uni))
  let su2? := stateOf? msu2?
  let msu3? := su2?.map (fun st => runStep st t2 (.openStream .uni))
  let maxStreamsUniDecRes? := receiveFromClient? stMstU? 1
    [.maxStreams false (v 1 (by decide))]
  let stMstUDec? := stateOf? maxStreamsUniDecRes?
  let maxStreamsUniEqRes? := receiveFromClient? stMstU? 1
    [.maxStreams false (v 2 (by decide))]
  let stMstUEq? := stateOf? maxStreamsUniEqRes?
  let peerUniStreamRes? := receiveFromClient? stS? 0
    [.stream sid2.toVarint off0 false uByte]
  let stPeerUni? := stateOf? peerUniStreamRes?
  let maxStreamDataNoSendRes? := receiveFromClient? stPeerUni? 1
    [.maxStreamData sid2.toVarint (v 5 (by decide))]
  let dataBlockedRes? := receiveFromClient? stS? 0 [.dataBlocked (v 99 (by decide))]
  let stDb? := stateOf? dataBlockedRes?
  let dbActs? := actionsOf? dataBlockedRes?
  let dbRespOk? :=
    match stS?, stDb?, dbActs? with
    | some pre, some post, some acts =>
        let expectedLimit := post.streams.recvFlow.maxData
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.maxData (vn expectedLimit)] (datagramAt? (some acts) 0)
    | _, _, _ => none
  let dbAckOk? :=
    match stS?, stDb?, dbActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 1)
          (some appKeysServer) (pre.applicationSpace.nextPacketNumber + 1)
          pre.activeDcid t2
    | _, _, _ => none
  let dbRecvUnchanged? :=
    match stS?, stDb? with
    | some pre, some post =>
        some (post.streams.recvFlow.maxData == pre.streams.recvFlow.maxData)
    | _, _ => none
  let sdbRes? := receiveFromClient? stO? 0
    [.streamDataBlocked sid1.toVarint (v 99 (by decide))]
  let stSdb? := stateOf? sdbRes?
  let sdbActs? := actionsOf? sdbRes?
  let sdbRespOk? :=
    match stO?, stSdb?, sdbActs? with
    | some pre, some post, some acts =>
        let postLimit := match post.streams.findEntry sid1 with
          | some e => e.recv.stream.maxData
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.maxStreamData sid1.toVarint (vn postLimit)] (datagramAt? (some acts) 0)
    | _, _, _ => none
  let sdbAckOk? :=
    match stO?, stSdb?, sdbActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 1)
          (some appKeysServer) (pre.applicationSpace.nextPacketNumber + 1)
          pre.activeDcid t2
    | _, _, _ => none
  let sdbLimitUnchanged? :=
    match stO?, stSdb? with
    | some pre, some post =>
        some ((pre.streams.findEntry sid1).map (fun e => e.recv.stream.maxData)
          == (post.streams.findEntry sid1).map (fun e => e.recv.stream.maxData))
    | _, _ => none
  let uniOpenRes? := stS?.map (fun st => runStep st t2 (.openStream .uni))
  let stUni? := stateOf? uniOpenRes?
  let sdbUniRes? := receiveFromClient? stUni? 0
    [.streamDataBlocked sid3.toVarint (v 99 (by decide))]
  let sbBidiRes? := receiveFromClient? stS? 0 [.streamsBlocked true off0]
  let stSbB? := stateOf? sbBidiRes?
  let sbBActs? := actionsOf? sbBidiRes?
  let sbBRespOk? :=
    match stS?, stSbB?, sbBActs? with
    | some pre, some post, some acts =>
        let limit := post.streams.peerBidiLimit
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.maxStreams true (vn limit)] (datagramAt? (some acts) 0)
    | _, _, _ => none
  let sbBAckOk? :=
    match stS?, stSbB?, sbBActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 1)
          (some appKeysServer) (pre.applicationSpace.nextPacketNumber + 1)
          pre.activeDcid t2
    | _, _, _ => none
  let sbUniRes? := receiveFromClient? stS? 0 [.streamsBlocked false off0]
  let stSbU? := stateOf? sbUniRes?
  let sbUActs? := actionsOf? sbUniRes?
  let sbURespOk? :=
    match stS?, stSbU?, sbUActs? with
    | some pre, some post, some acts =>
        let limit := post.streams.peerUniLimit
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.maxStreams false (vn limit)] (datagramAt? (some acts) 0)
    | _, _, _ => none
  let sbUAckOk? :=
    match stS?, stSbU?, sbUActs? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 1)
          (some appKeysServer) (pre.applicationSpace.nextPacketNumber + 1)
          pre.activeDcid t2
    | _, _, _ => none
  let qRes? := receiveFromClient? serverReceiveOnly? 0 [.dataBlocked (v 99 (by decide))]
  let stQ? := stateOf? qRes?
  let qRetransmitOk? :=
    match serverReceiveOnly?, stQ? with
    | some pre, some post =>
        let expectedLimit := post.streams.recvFlow.maxData
        some (post.applicationSpace.retransmitFrames
            == [.maxData (vn expectedLimit)]
          && post.applicationSpace.retransmitFrames == [.maxData (v 40 (by decide))]
          && post.applicationSpace.nextPacketNumber == 0
          && post.bytesSent == pre.bytesSent
          && post.streams.recvFlow.maxData == pre.streams.recvFlow.maxData)
    | _, _ => none
  let lowRecvFirst? := receiveFromClient? serverLowRecv? 0
    [.stream sid0.toVarint off0 false abc]
  let stL1? := stateOf? lowRecvFirst?
  let lowRecvOver? := receiveFromClient? stL1? 1
    [.stream sid4.toVarint off0 false defBytes]
  let lowRecvOk? := receiveFromClient? stL1? 1
    [.stream sid4.toVarint off0 false de]
  let stL2? := stateOf? lowRecvOk?
  let lowRecvReadRes? := stL2?.map (fun st => runStep st t2 (.readStream sid4 5))
  let stL2R? := stateOf? lowRecvReadRes?
  let lowRecvCreditOk? := creditDatagramCheck? stL2? stL2R? lowRecvReadRes? sid4 de.length
    (some appKeysServer) clientScid
  let lowOpen1? := serverLowConn?.map (fun st => runStep st t2 (.openStream .bidi))
  let lowSt1? := stateOf? lowOpen1?
  let lowOpen2? := lowSt1?.map (fun st => runStep st t2 (.openStream .bidi))
  let lowSt2? := stateOf? lowOpen2?
  let lowWrite1? := lowSt2?.map (fun st => runStep st t2 (.writeStream sid1 ab false))
  let lowStW1? := stateOf? lowWrite1?
  let lowRef? := lowStW1?.map (fun st => runStep st t2 (.writeStream sid5 cd false))
  let lowRaiseRes? := receiveFromClient? lowStW1? 0 [.maxData (v 10 (by decide))]
  let lowStMD? := stateOf? lowRaiseRes?
  let lowWriteAfterRes? := lowStMD?.map (fun st => runStep st t2 (.writeStream sid5 cd false))
  let lowStAfter? := stateOf? lowWriteAfterRes?
  let lowAfterCheck? := writeStepCheck? lowStMD? lowWriteAfterRes? sid5 cd false
  [ checkEq "max-data/ok" (some true) (maxDataRes?.map okFlag)
  , checkEq "max-data/ack" (some true) mdAckOk?
  , checkEq "max-data/limit" (some 45)
      (stMd?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data/well-formed" (some true)
      (stMd?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-data/decrease-ok" (some true) (maxDataDecRes?.map okFlag)
  , checkEq "max-data/decrease-unchanged" (some true)
      (ignoredFlowOk? stS? maxDataDecRes?)
  , checkEq "max-data/decrease-limit-relation"
      (stS?.map (fun st => st.streams.sendFlow.maxData))
      (stMdDec?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data/decrease-well-formed" (some true)
      (stMdDec?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-data/decrease-ack" (some true)
      (ackDatagramIndexOk? stS? stMdDec? maxDataDecRes? 0)
  , checkEq "max-data/equal-ok" (some true) (maxDataEqRes?.map okFlag)
  , checkEq "max-data/equal-unchanged" (some true)
      (ignoredFlowOk? stS? maxDataEqRes?)
  , checkEq "max-data/equal-limit-relation"
      (stS?.map (fun st => st.streams.sendFlow.maxData))
      (stMdEq?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data/equal-limit" (some 30)
      (stMdEq?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data/equal-ack" (some true)
      (ackDatagramIndexOk? stS? stMdEq? maxDataEqRes? 0)
  , checkEq "max-stream-data/ok" (some true) (maxStreamDataRes?.map okFlag)
  , checkEq "max-stream-data/ack" (some true) msAckOk?
  , checkEq "max-stream-data/limit" (some 20)
      (sendField? stMs? sid1 (fun s => s.maxData))
  , checkEq "max-stream-data/increase-ack" (some true)
      (ackDatagramIndexOk? stO? stMs? maxStreamDataRes? 0)
  , checkEq "max-stream-data/decrease-ok" (some true)
      (maxStreamDataDecRes?.map okFlag)
  , checkEq "max-stream-data/decrease-unchanged" (some true)
      (ignoredFlowOk? stMs? maxStreamDataDecRes?)
  , checkEq "max-stream-data/decrease-limit-relation"
      (sendField? stMs? sid1 (fun s => s.maxData))
      (sendField? stMsDec? sid1 (fun s => s.maxData))
  , checkEq "max-stream-data/decrease-well-formed" (some true)
      (stMsDec?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-stream-data/decrease-ack" (some true)
      (ackDatagramIndexOk? stMs? stMsDec? maxStreamDataDecRes? 0)
  , checkEq "max-stream-data/equal-ok" (some true)
      (maxStreamDataEqRes?.map okFlag)
  , checkEq "max-stream-data/equal-unchanged" (some true)
      (ignoredFlowOk? stMs? maxStreamDataEqRes?)
  , checkEq "max-stream-data/equal-limit-relation"
      (sendField? stMs? sid1 (fun s => s.maxData))
      (sendField? stMsEq? sid1 (fun s => s.maxData))
  , checkEq "max-stream-data/equal-ack" (some true)
      (ackDatagramIndexOk? stMs? stMsEq? maxStreamDataEqRes? 0)
  , checkEq "max-stream-data/absent-refused" (some true)
      (refuseResult? maxStreamDataAbsentRes? (.stream .invalidTransition))
  , checkEq "max-stream-data/no-send-refused" (some true)
      (refuseResult? maxStreamDataNoSendRes? (.stream .invalidTransition))
  , checkEq "max-streams/bidi-ok" (some true) (maxStreamsBidiRes?.map okFlag)
  , checkEq "max-streams/bidi-limit" (some true)
      (stMst?.map (fun st =>
        st.streams.localBidi.maxStreams == 4 && st.streams.localUni.maxStreams == 1))
  , checkEq "max-streams/bidi-increase-ack" (some true)
      (ackDatagramIndexOk? stS? stMst? maxStreamsBidiRes? 0)
  , checkEq "max-streams/bidi-open1" (some true) (mso1?.map okFlag)
  , checkEq "max-streams/bidi-open2" (some true) (mso2?.map okFlag)
  , checkEq "max-streams/bidi-open3" (some true) (mso3?.map okFlag)
  , checkEq "max-streams/bidi-open4" (some true) (mso4?.map okFlag)
  , checkEq "max-streams/bidi-four-index" (some 4)
      (sm4?.map (fun st => st.streams.localBidi.nextIndex))
  , checkEq "max-streams/bidi-five-refused" (some true)
      (refuseResult? mso5? (.stream .streamLimitExceeded))
  , checkEq "max-streams/bidi-decrease-ok" (some true) (maxStreamsDecRes?.map okFlag)
  , checkEq "max-streams/bidi-decrease-unchanged" (some true)
      (ignoredFlowOk? stMst? maxStreamsDecRes?)
  , checkEq "max-streams/bidi-decrease-limits-relation"
      (stMst?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (stMstDec?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/bidi-decrease-well-formed" (some true)
      (stMstDec?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-streams/bidi-decrease-ack" (some true)
      (ackDatagramIndexOk? stMst? stMstDec? maxStreamsDecRes? 0)
  , checkEq "max-streams/bidi-equal-ok" (some true) (maxStreamsBidiEqRes?.map okFlag)
  , checkEq "max-streams/bidi-equal-unchanged" (some true)
      (ignoredFlowOk? stMst? maxStreamsBidiEqRes?)
  , checkEq "max-streams/bidi-equal-limits-relation"
      (stMst?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (stMstEq?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/bidi-equal-ack" (some true)
      (ackDatagramIndexOk? stMst? stMstEq? maxStreamsBidiEqRes? 0)
  , checkEq "max-streams/uni-ok" (some true) (maxStreamsUniRes?.map okFlag)
  , checkEq "max-streams/uni-limit" (some true)
      (stMstU?.map (fun st =>
        st.streams.localUni.maxStreams == 2 && st.streams.localBidi.maxStreams == 2))
  , checkEq "max-streams/uni-increase-ack" (some true)
      (ackDatagramIndexOk? stS? stMstU? maxStreamsUniRes? 0)
  , checkEq "max-streams/uni-open1" (some true) (msu1?.map okFlag)
  , checkEq "max-streams/uni-open2" (some true) (msu2?.map okFlag)
  , checkEq "max-streams/uni-two-index" (some 2)
      (su2?.map (fun st => st.streams.localUni.nextIndex))
  , checkEq "max-streams/uni-three-refused" (some true)
      (refuseResult? msu3? (.stream .streamLimitExceeded))
  , checkEq "max-streams/uni-decrease-ok" (some true) (maxStreamsUniDecRes?.map okFlag)
  , checkEq "max-streams/uni-decrease-unchanged" (some true)
      (ignoredFlowOk? stMstU? maxStreamsUniDecRes?)
  , checkEq "max-streams/uni-decrease-limits-relation"
      (stMstU?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (stMstUDec?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/uni-decrease-well-formed" (some true)
      (stMstUDec?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-streams/uni-decrease-ack" (some true)
      (ackDatagramIndexOk? stMstU? stMstUDec? maxStreamsUniDecRes? 0)
  , checkEq "max-streams/uni-equal-ok" (some true) (maxStreamsUniEqRes?.map okFlag)
  , checkEq "max-streams/uni-equal-unchanged" (some true)
      (ignoredFlowOk? stMstU? maxStreamsUniEqRes?)
  , checkEq "max-streams/uni-equal-limits-relation"
      (stMstU?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (stMstUEq?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/uni-equal-ack" (some true)
      (ackDatagramIndexOk? stMstU? stMstUEq? maxStreamsUniEqRes? 0)
  , checkEq "data-blocked/ok" (some true) (dataBlockedRes?.map okFlag)
  , checkEq "data-blocked/actions-count" (some true) (actionCountOk? dbActs? 2)
  , checkEq "data-blocked/all-send" (some true) (actionsAllSend? dbActs?)
  , checkEq "data-blocked/response-frame" (some true) dbRespOk?
  , checkEq "data-blocked/ack-frame" (some true) dbAckOk?
  , checkEq "data-blocked/retransmit-cleared" (some ([] : List Frame))
      (stDb?.map (fun st => st.applicationSpace.retransmitFrames))
  , checkEq "data-blocked/limits-unchanged" (some true) dbRecvUnchanged?
  , checkEq "stream-data-blocked/ok" (some true) (sdbRes?.map okFlag)
  , checkEq "stream-data-blocked/actions-count" (some true) (actionCountOk? sdbActs? 2)
  , checkEq "stream-data-blocked/response-frame" (some true) sdbRespOk?
  , checkEq "stream-data-blocked/ack-frame" (some true) sdbAckOk?
  , checkEq "stream-data-blocked/limit-unchanged" (some true) sdbLimitUnchanged?
  , checkEq "stream-data-blocked/uni-refused" (some true)
      (refuseResult? sdbUniRes? (.stream .invalidTransition))
  , checkEq "streams-blocked/bidi-ok" (some true) (sbBidiRes?.map okFlag)
  , checkEq "streams-blocked/bidi-response" (some true) sbBRespOk?
  , checkEq "streams-blocked/bidi-ack" (some true) sbBAckOk?
  , checkEq "streams-blocked/bidi-limit-bound" (some true)
      (stSbB?.map (fun st => st.streams.peerBidiLimit == 2 && st.streams.peerUniLimit == 1))
  , checkEq "streams-blocked/uni-ok" (some true) (sbUniRes?.map okFlag)
  , checkEq "streams-blocked/uni-response" (some true) sbURespOk?
  , checkEq "streams-blocked/uni-ack" (some true) sbUAckOk?
  , checkEq "blocked-queue/ok" (some true) (qRes?.map okFlag)
  , checkEq "blocked-queue/actions-empty" (some ([] : List Action))
      (actionsOf? qRes?)
  , checkEq "blocked-queue/retransmit-state" (some true) qRetransmitOk?
  , checkEq "recv-flow/first-ok" (some true) (lowRecvFirst?.map okFlag)
  , checkEq "recv-flow/first-total" (some 3)
      (stL1?.map (fun st => st.streams.recvFlow.total))
  , checkEq "recv-flow/over-refused" (some true)
      (refuseResult? lowRecvOver? (.stream .flowControlExceeded))
  , checkEq "recv-flow/exact-ok" (some true) (lowRecvOk?.map okFlag)
  , checkEq "recv-flow/exact-total" (some true)
      (stL2?.map (fun st =>
        st.streams.recvFlow.total == 5 && st.streams.recvFlow.maxData == 5))
  , checkEq "recv-flow/well-formed" (some true)
      (stL2?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "recv-flow/accept-queue" (some [sid0, sid4])
      (stL2?.map (fun st => st.streams.acceptQueue))
  , checkEq "recv-flow/read-ok" (some true) (lowRecvReadRes?.map okFlag)
  , checkEq "recv-flow/read-actions-count" (some true)
      (actionCountOk? (actionsOf? lowRecvReadRes?) 2)
  , checkEq "recv-flow/read-data" (some true)
      (firstStreamDataOk? (actionsOf? lowRecvReadRes?) sid4 de false)
  , checkEq "recv-flow/read-credit" (some true) lowRecvCreditOk?
  , checkEq "recv-flow/read-offset" (some 2)
      (entryField? stL2R? sid4 (fun e => e.readOffset))
  , checkEq "recv-flow/read-available-empty" (some ([] : Bytes))
      (stL2R?.map (fun st => State.streamDataAvailable st sid4))
  , checkEq "max-data-raise/refused-before" (some true)
      (refuseResult? lowRef? (.stream .flowControlExceeded))
  , checkEq "max-data-raise/ok" (some true) (lowRaiseRes?.map okFlag)
  , checkEq "max-data-raise/limit" (some 10)
      (lowStMD?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data-raise/write-ok" (some true) (lowWriteAfterRes?.map okFlag)
  , checkEq "max-data-raise/write-frame" (some true) lowAfterCheck?
  , checkEq "max-data-raise/write-total" (some 4)
      (lowStAfter?.map (fun st => st.streams.sendFlow.total))
  , checkEq "max-data-raise/write-limit" (some 10)
      (lowStAfter?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data-raise/well-formed" (some true)
      (lowStAfter?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  ]

private def streamMultiplexCases : List CheckCase :=
  let stS? := stServer?
  let open1? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let sO1? := stateOf? open1?
  let open2? := sO1?.map (fun st => runStep st t2 (.openStream .bidi))
  let sO2? := stateOf? open2?
  let open3? := sO2?.map (fun st => runStep st t2 (.openStream .uni))
  let sO3? := stateOf? open3?
  let idsViaOfParts? :=
    match sO3? with
    | some st =>
        some (match StreamId.ofParts .server .bidi 0, StreamId.ofParts .server .bidi 1,
            StreamId.ofParts .server .uni 0 with
          | .ok a, .ok b, .ok c =>
              a == sid1 && b == sid5 && c == sid3
                && st.streams.entries.map (fun e => e.id) == [sid1, sid5, sid3]
          | _, _, _ => false)
    | none => none
  let w1? := sO3?.map (fun st => runStep st t2 (.writeStream sid1 abc false))
  let sM1? := stateOf? w1?
  let w2? := sM1?.map (fun st => runStep st t2 (.writeStream sid5 de false))
  let sM2? := stateOf? w2?
  let w3? := sM2?.map (fun st => runStep st t2 (.writeStream sid1 fg false))
  let sM3? := stateOf? w3?
  let w4? := sM3?.map (fun st => runStep st t2 (.writeStream sid3 hByte false))
  let sM4? := stateOf? w4?
  let sumHighestOk? :=
    sM4?.map (fun st =>
      let flow := st.streams.sendFlow
      flow.total == flow.highest sid1 + flow.highest sid5 + flow.highest sid3
        && flow.total ≤ flow.maxData)
  let rA? := receiveFromClient? stS? 0 [.stream sid0.toVarint off0 false pq]
  let sPA? := stateOf? rA?
  let rB? := receiveFromClient? sPA? 1 [.stream sid4.toVarint off0 false rst]
  let sPB? := stateOf? rB?
  let rC? := receiveFromClient? sPB? 2 [.stream sid0.toVarint (v 2 (by decide)) false uByte]
  let sPC? := stateOf? rC?
  let rR0? := sPC?.map (fun st => runStep st t2 (.readStream sid0 2))
  let sPR0? := stateOf? rR0?
  let rR4? := sPR0?.map (fun st => runStep st t2 (.readStream sid4 10))
  let sPR4? := stateOf? rR4?
  let rR0CreditOk? := creditDatagramCheck? sPC? sPR0? rR0? sid0 pq.length
    (some appKeysServer) clientScid
  let rR4CreditOk? := creditDatagramCheck? sPR0? sPR4? rR4? sid4 rst.length
    (some appKeysServer) clientScid
  let mxO1? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let mx1? := stateOf? mxO1?
  let mxO2? := mx1?.map (fun st => runStep st t2 (.openStream .uni))
  let mx2? := stateOf? mxO2?
  let mxR1? := receiveFromClient? mx2? 0 [.stream sid0.toVarint off0 false pq]
  let mx3? := stateOf? mxR1?
  let mxR2? := receiveFromClient? mx3? 1 [.stream sid2.toVarint off0 false uByte]
  let stMix? := stateOf? mxR2?
  let mixAccept1? := stMix?.map (fun st => runStep st t2 .acceptStream)
  let stMixA1? := stateOf? mixAccept1?
  let mixAccept2? := stMixA1?.map (fun st => runStep st t2 .acceptStream)
  let stMixA2? := stateOf? mixAccept2?
  let cOpen1? := stClient?.map (fun st => runStep st t2 (.openStream .bidi))
  let cO1? := stateOf? cOpen1?
  let cOpen2? := cO1?.map (fun st => runStep st t2 (.openStream .uni))
  let cO2? := stateOf? cOpen2?
  let cWRes? := cO2?.map (fun st => runStep st t2 (.writeStream sid0 ab false))
  let cW? := stateOf? cWRes?
  let cWriteCheck? :=
    match cO2?, datagramAt? (actionsOf? cWRes?) 0 with
    | some pre, some bytes =>
        shortDatagramCheck? (some appKeysClient) serverScid
          pre.applicationSpace.nextPacketNumber
          [.stream sid0.toVarint off0 false ab] (some bytes)
    | _, _ => none
  let cPeerRes? := receiveFromServer? stClient? 0
    [.stream sid1.toVarint off0 false pq, .stream sid3.toVarint off0 false uByte]
  let cP? := stateOf? cPeerRes?
  let cReadRes? := cP?.map (fun st => runStep st t2 (.readStream sid1 1))
  let cRead? := stateOf? cReadRes?
  let cReadCreditOk? := creditDatagramCheck? cP? cRead? cReadRes? sid1 pP.length
    (some appKeysClient) serverScid
  [ checkEq "open/action1" (some [Action.streamAccepted sid1]) (actionsOf? open1?)
  , checkEq "open/action2" (some [Action.streamAccepted sid5]) (actionsOf? open2?)
  , checkEq "open/action3" (some [Action.streamAccepted sid3]) (actionsOf? open3?)
  , checkEq "open/ids-via-of-parts" (some true) idsViaOfParts?
  , checkEq "open/local-bidi-next" (some 2)
      (sO3?.map (fun st => st.streams.localBidi.nextIndex))
  , checkEq "open/local-uni-next" (some 1)
      (sO3?.map (fun st => st.streams.localUni.nextIndex))
  , checkEq "open/entry-sid1-kind" (some StreamType.bidi)
      (entryField? sO3? sid1 (fun e => e.kind))
  , checkEq "open/entry-sid1-initiator" (some Endpoint.server)
      (entryField? sO3? sid1 (fun e => e.initiator))
  , checkEq "open/entry-sid5-kind" (some StreamType.bidi)
      (entryField? sO3? sid5 (fun e => e.kind))
  , checkEq "open/entry-sid5-initiator" (some Endpoint.server)
      (entryField? sO3? sid5 (fun e => e.initiator))
  , checkEq "open/entry-sid3-kind" (some StreamType.uni)
      (entryField? sO3? sid3 (fun e => e.kind))
  , checkEq "open/entry-sid3-initiator" (some Endpoint.server)
      (entryField? sO3? sid3 (fun e => e.initiator))
  , checkEq "open/send-limit-sid1" (some 10)
      (sendField? sO3? sid1 (fun s => s.maxData))
  , checkEq "open/send-limit-sid5" (some 10)
      (sendField? sO3? sid5 (fun s => s.maxData))
  , checkEq "open/send-limit-sid3" (some 8)
      (sendField? sO3? sid3 (fun s => s.maxData))
  , checkEq "interleave/w1-ok" (some true) (w1?.map okFlag)
  , checkEq "interleave/w1-frame" (some true) (writeStepCheck? sO3? w1? sid1 abc false)
  , checkEq "interleave/w1-offset" (some true) (nextOffsetRelation? sO3? sM1? sid1 abc.length)
  , checkEq "interleave/w2-ok" (some true) (w2?.map okFlag)
  , checkEq "interleave/w2-frame" (some true) (writeStepCheck? sM1? w2? sid5 de false)
  , checkEq "interleave/w2-offset" (some true) (nextOffsetRelation? sM1? sM2? sid5 de.length)
  , checkEq "interleave/w3-ok" (some true) (w3?.map okFlag)
  , checkEq "interleave/w3-frame" (some true) (writeStepCheck? sM2? w3? sid1 fg false)
  , checkEq "interleave/w3-offset" (some true) (nextOffsetRelation? sM2? sM3? sid1 fg.length)
  , checkEq "interleave/w4-ok" (some true) (w4?.map okFlag)
  , checkEq "interleave/w4-frame" (some true) (writeStepCheck? sM3? w4? sid3 hByte false)
  , checkEq "interleave/w4-offset" (some true) (nextOffsetRelation? sM3? sM4? sid3 hByte.length)
  , checkEq "interleave/final-offsets-sid1" (some 5)
      (sendField? sM4? sid1 (fun s => s.nextOffset))
  , checkEq "interleave/final-offsets-sid5" (some 2)
      (sendField? sM4? sid5 (fun s => s.nextOffset))
  , checkEq "interleave/final-offsets-sid3" (some 1)
      (sendField? sM4? sid3 (fun s => s.nextOffset))
  , checkEq "interleave/final-highest-sid1" (some 5)
      (sM4?.map (fun st => st.streams.sendFlow.highest sid1))
  , checkEq "interleave/final-highest-sid5" (some 2)
      (sM4?.map (fun st => st.streams.sendFlow.highest sid5))
  , checkEq "interleave/final-highest-sid3" (some 1)
      (sM4?.map (fun st => st.streams.sendFlow.highest sid3))
  , checkEq "interleave/final-total" (some 8)
      (sM4?.map (fun st => st.streams.sendFlow.total))
  , checkEq "interleave/total-sum-bound" (some true) sumHighestOk?
  , checkEq "interleave/well-formed" (some true)
      (sM4?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "peer-interleave/a-ok" (some true) (rA?.map okFlag)
  , checkEq "peer-interleave/b-ok" (some true) (rB?.map okFlag)
  , checkEq "peer-interleave/c-ok" (some true) (rC?.map okFlag)
  , checkEq "peer-interleave/accept-queue" (some [sid0, sid4])
      (sPC?.map (fun st => st.streams.acceptQueue))
  , checkEq "peer-interleave/peer-opened" (some 2)
      (sPC?.map (fun st => st.streams.peerBidiOpened))
  , checkEq "peer-interleave/sid0-contiguous" (some 3)
      (entryField? sPC? sid0 (fun e => e.recv.contiguous))
  , checkEq "peer-interleave/sid4-contiguous" (some 3)
      (entryField? sPC? sid4 (fun e => e.recv.contiguous))
  , checkEq "peer-interleave/sid0-available" (some (pq ++ uByte))
      (sPC?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "peer-interleave/sid4-available" (some rst)
      (sPC?.map (fun st => State.streamDataAvailable st sid4))
  , checkEq "peer-interleave/sid0-highest" (some 3)
      (sPC?.map (fun st => st.streams.recvFlow.highest sid0))
  , checkEq "peer-interleave/sid4-highest" (some 3)
      (sPC?.map (fun st => st.streams.recvFlow.highest sid4))
  , checkEq "peer-interleave/total" (some 6)
      (sPC?.map (fun st => st.streams.recvFlow.total))
  , checkEq "peer-interleave/read0-ok" (some true) (rR0?.map okFlag)
  , checkEq "peer-interleave/read0-actions-count" (some true)
      (actionCountOk? (actionsOf? rR0?) 2)
  , checkEq "peer-interleave/read0-data" (some true)
      (firstStreamDataOk? (actionsOf? rR0?) sid0 pq false)
  , checkEq "peer-interleave/read0-credit" (some true) rR0CreditOk?
  , checkEq "peer-interleave/read0-offset" (some 2)
      (entryField? sPR0? sid0 (fun e => e.readOffset))
  , checkEq "peer-interleave/read0-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? sPC? sid0) (recvStreamLimit? sPR0? sid0) pq.length)
  , checkEq "peer-interleave/read0-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? sPC?) (connRecvLimit? sPR0?) pq.length)
  , checkEq "peer-interleave/read0-sid0-available" (some uByte)
      (sPR0?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "peer-interleave/read0-sid4-still-available" (some rst)
      (sPR0?.map (fun st => State.streamDataAvailable st sid4))
  , checkEq "peer-interleave/read4-ok" (some true) (rR4?.map okFlag)
  , checkEq "peer-interleave/read4-actions-count" (some true)
      (actionCountOk? (actionsOf? rR4?) 2)
  , checkEq "peer-interleave/read4-data" (some true)
      (firstStreamDataOk? (actionsOf? rR4?) sid4 rst false)
  , checkEq "peer-interleave/read4-credit" (some true) rR4CreditOk?
  , checkEq "peer-interleave/read4-offset" (some 3)
      (entryField? sPR4? sid4 (fun e => e.readOffset))
  , checkEq "peer-interleave/read4-sid0-offset-unchanged" (some 2)
      (entryField? sPR4? sid0 (fun e => e.readOffset))
  , checkEq "peer-interleave/read4-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? sPR0? sid4) (recvStreamLimit? sPR4? sid4) rst.length)
  , checkEq "peer-interleave/read4-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? sPR0?) (connRecvLimit? sPR4?) rst.length)
  , checkEq "peer-interleave/well-formed" (some true)
      (sPR4?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "mixed/local-open1-ok" (some true) (mxO1?.map okFlag)
  , checkEq "mixed/local-open2-ok" (some true) (mxO2?.map okFlag)
  , checkEq "mixed/peer-recv1-ok" (some true) (mxR1?.map okFlag)
  , checkEq "mixed/peer-recv2-ok" (some true) (mxR2?.map okFlag)
  , checkEq "mixed/both-initiators" (some true)
      (stMix?.map (fun st =>
        st.streams.entries.any (fun e => e.initiator == .server)
          && st.streams.entries.any (fun e => e.initiator == .client)))
  , checkEq "mixed/ids-present" (some true)
      (stMix?.map (fun st =>
        st.streams.hasStream sid1 && st.streams.hasStream sid3
          && st.streams.hasStream sid0 && st.streams.hasStream sid2))
  , checkEq "mixed/send-halves" (some true)
      (stMix?.map (fun st =>
        st.streams.entries.all (fun e =>
          e.send.isSome == (e.kind == StreamType.bidi || e.initiator == st.streams.role))
          && (st.streams.sendStream sid1).isSome && (st.streams.sendStream sid3).isSome
          && (st.streams.sendStream sid0).isSome && (st.streams.sendStream sid2).isNone))
  , checkEq "mixed/accepted-local" (some true)
      (stMix?.map (fun st =>
        (st.streams.findEntry sid1).map (fun e => e.accepted) == some true
          && (st.streams.findEntry sid3).map (fun e => e.accepted) == some true))
  , checkEq "mixed/accepted-peer-pending" (some true)
      (stMix?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e => e.accepted) == some false
          && (st.streams.findEntry sid2).map (fun e => e.accepted) == some false))
  , checkEq "mixed/accept-queue" (some [sid0, sid2])
      (stMix?.map (fun st => st.streams.acceptQueue))
  , checkEq "mixed/state-data-available" (some true)
      (stMix?.map (fun st =>
        State.streamDataAvailable st sid0 == pq
          && State.streamDataAvailable st sid2 == uByte))
  , checkEq "mixed/accepted-streams-observation" (some true)
      (stMix?.map (fun st =>
        State.acceptedStreams st == st.streams.acceptQueue
          && State.streamTable st == st.streams))
  , checkEq "mixed/well-formed" (some true)
      (stMix?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "mixed/accept1-action" (some [Action.streamAccepted sid0])
      (actionsOf? mixAccept1?)
  , checkEq "mixed/accept1-queue" (some [sid2])
      (stMixA1?.map (fun st => st.streams.acceptQueue))
  , checkEq "mixed/accept1-accepted" (some true)
      (entryField? stMixA1? sid0 (fun e => e.accepted))
  , checkEq "mixed/accept1-pending" (some false)
      (entryField? stMixA1? sid2 (fun e => e.accepted))
  , checkEq "mixed/accept2-action" (some [Action.streamAccepted sid2])
      (actionsOf? mixAccept2?)
  , checkEq "mixed/accept2-queue" (some ([] : List StreamId))
      (stMixA2?.map (fun st => st.streams.acceptQueue))
  , checkEq "client/open-bidi-action" (some [Action.streamAccepted sid0])
      (actionsOf? cOpen1?)
  , checkEq "client/open-bidi-of-parts" (some true)
      (cOpen1?.map (fun _ =>
        match StreamId.ofParts .client .bidi 0 with
        | .ok id => id == sid0
        | .error _ => false))
  , checkEq "client/open-bidi-next" (some true)
      (cO1?.map (fun st =>
        st.streams.localBidi.nextIndex == 1 && st.streams.localBidi.maxStreams == 2))
  , checkEq "client/open-bidi-send-limit" (some 10)
      (sendField? cO1? sid0 (fun s => s.maxData))
  , checkEq "client/open-bidi-recv-limit" (some 12)
      (recvField? cO1? sid0 (fun r => r.maxData))
  , checkEq "client/open-uni-action" (some [Action.streamAccepted sid2])
      (actionsOf? cOpen2?)
  , checkEq "client/open-uni-of-parts" (some true)
      (cOpen2?.map (fun _ =>
        match StreamId.ofParts .client .uni 0 with
        | .ok id => id == sid2
        | .error _ => false))
  , checkEq "client/open-uni-next" (some true)
      (cO2?.map (fun st =>
        st.streams.localUni.nextIndex == 1 && st.streams.localUni.maxStreams == 1))
  , checkEq "client/open-uni-send-limit" (some 8)
      (sendField? cO2? sid2 (fun s => s.maxData))
  , checkEq "client/open-uni-recv-limit" (some 0)
      (recvField? cO2? sid2 (fun r => r.maxData))
  , checkEq "client/write-ok" (some true) (cWRes?.map okFlag)
  , checkEq "client/write-single" (some true) (singleSendOk? cWRes?)
  , checkEq "client/write-frame" (some true) cWriteCheck?
  , checkEq "client/active-dcid-server" (some serverScid)
      (cO2?.map (fun st => st.activeDcid))
  , checkEq "client/write-offset" (some 2)
      (sendField? cW? sid0 (fun s => s.nextOffset))
  , checkEq "client/write-highest" (some 2)
      (cW?.map (fun st => st.streams.sendFlow.highest sid0))
  , checkEq "client/write-total" (some 2)
      (cW?.map (fun st => st.streams.sendFlow.total))
  , checkEq "client/write-well-formed" (some true)
      (cW?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "client/write-state-well-formed" (some true)
      (cW?.map (fun st => decide (State.WellFormed st)))
  , checkEq "client/peer-open-ok" (some true) (cPeerRes?.map okFlag)
  , checkEq "client/peer-open-of-parts" (some true)
      (cP?.map (fun st =>
        match StreamId.ofParts .server .bidi 0, StreamId.ofParts .server .uni 0 with
        | .ok b, .ok u =>
            b == sid1 && u == sid3 && st.streams.hasStream sid1
              && st.streams.hasStream sid3
        | _, _ => false))
  , checkEq "client/peer-open-entries" (some true)
      (cP?.map (fun st =>
        (st.streams.findEntry sid1).map (fun e =>
          e.kind == .bidi && e.initiator == .server && e.send.isSome && !e.accepted
            && e.recv.stream.maxData == 16) == some true
          && (st.streams.findEntry sid3).map (fun e =>
              e.kind == .uni && e.initiator == .server && e.send.isNone && !e.accepted
                && e.recv.stream.maxData == 10) == some true))
  , checkEq "client/peer-open-queue" (some [sid1, sid3])
      (cP?.map (fun st => st.streams.acceptQueue))
  , checkEq "client/peer-open-counts" (some true)
      (cP?.map (fun st => st.streams.peerBidiOpened == 1 && st.streams.peerUniOpened == 1))
  , checkEq "client/peer-open-available" (some true)
      (cP?.map (fun st =>
        State.streamDataAvailable st sid1 == pq
          && State.streamDataAvailable st sid3 == uByte))
  , checkEq "client/read-ok" (some true) (cReadRes?.map okFlag)
  , checkEq "client/read-actions-count" (some true)
      (actionCountOk? (actionsOf? cReadRes?) 2)
  , checkEq "client/read-data" (some true)
      (firstStreamDataOk? (actionsOf? cReadRes?) sid1 pP false)
  , checkEq "client/read-credit" (some true) cReadCreditOk?
  , checkEq "client/read-offset" (some 1)
      (entryField? cRead? sid1 (fun e => e.readOffset))
  , checkEq "client/read-available" (some pQ)
      (cRead?.map (fun st => State.streamDataAvailable st sid1))
  , checkEq "client/read-stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? cP? sid1) (recvStreamLimit? cRead? sid1) pP.length)
  , checkEq "client/read-conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? cP?) (connRecvLimit? cRead?) pP.length)
  , checkEq "client/read-well-formed" (some true)
      (cRead?.map (fun st =>
        decide (StreamTable.WellFormed st.streams) && decide (State.WellFormed st)))
  ]

private def framePacketSpaceLegalityCases : List CheckCase :=
  let stS? := stServerHs?
  let stC? := clientHsRecv?
  let streamFrame : Frame := .stream sid0.toVarint off0 false pA
  let resetFrame : Frame := .resetStream sid0.toVarint (v 3 (by decide)) (v 1 (by decide))
  let stopFrame : Frame := .stopSending sid0.toVarint (v 5 (by decide))
  let maxDataFrame : Frame := .maxData (v 45 (by decide))
  let maxStreamDataFrame : Frame := .maxStreamData sid0.toVarint (v 20 (by decide))
  let maxStreamsBidiFrame : Frame := .maxStreams true (v 4 (by decide))
  let maxStreamsUniFrame : Frame := .maxStreams false (v 2 (by decide))
  let dataBlockedFrame : Frame := .dataBlocked (v 99 (by decide))
  let streamDataBlockedFrame : Frame := .streamDataBlocked sid0.toVarint (v 99 (by decide))
  let streamsBlockedBidiFrame : Frame := .streamsBlocked true (v 99 (by decide))
  let streamsBlockedUniFrame : Frame := .streamsBlocked false (v 99 (by decide))
  let newCidFrame : Frame :=
    .newConnectionId (v 0 (by decide)) (v 0 (by decide)) cidA tokenA
  let retireCidFrame : Frame := .retireConnectionId (v 0 (by decide))
  let closeAppFrame : Frame := .connectionCloseApp (v 2 (by decide)) pB
  let closeTransportFrame : Frame := .connectionClose (v 2 (by decide)) (v 0 (by decide)) pB
  let initRef? (frames : List Frame) :=
    stepBytes? stS? (rawInitial? initialClientKeys dcid clientScid 1 frames)
  let hsRef? (frames : List Frame) :=
    stepBytes? stS? (rawHandshake? (derivedKeys hsSecretClient) serverScid clientScid 0 frames)
  let appRef? (frames : List Frame) := receiveFromClient? stS? 0 frames
  let refusalPair (label : String) (frame : Frame) : List CheckCase :=
    [ checkEq s!"refuse/initial/{label}" (some true)
        (refuseResult? (initRef? [frame]) (.codec .invalidFrame))
    , checkEq s!"refuse/handshake/{label}" (some true)
        (refuseResult? (hsRef? [frame]) (.codec .invalidFrame))
    ]
  let serverHsReady? :=
    stS?.map (fun st =>
      st.status == .established && st.handshakeComplete && st.handshakeConfirmed
        && st.activeDcid == clientScid
        && (st.keysAt .handshake).send.isSome && (st.keysAt .handshake).receive.isSome
        && (st.keysAt .oneRtt).send.isSome && (st.keysAt .oneRtt).receive.isSome
        && (ConnectionIds.activeEntries st.localConnectionIds).any
            (fun e => e.sequence == 0 && e.connectionId == serverScid)
        && decide (StreamTable.WellFormed st.streams))
  let clientHsReady? :=
    stC?.map (fun st =>
      !st.handshakeConfirmed
        && (st.keysAt .handshake).receive.isSome
        && (st.keysAt .oneRtt).receive == derivedKeys? appSecretServer
        && (st.keysAt .oneRtt).send.isNone
        && (st.keysAt .handshake).send.isNone
        && st.peerTransportParameters == some serverTp
        && st.handshakeComplete)
  let decodeStreamInit? := decodeSingleControl? stS?
    (rawInitial? initialClientKeys dcid clientScid 1 [streamFrame])
    (some initialClientKeys) 0 .initial 1 streamFrame
  let decodeStreamHs? := decodeSingleControl? stS?
    (rawHandshake? (derivedKeys hsSecretClient) serverScid clientScid 0 [streamFrame])
    (some (derivedKeys hsSecretClient)) 0 .handshake 0 streamFrame
  let decodeCloseAppInit? := decodeSingleControl? stS?
    (rawInitial? initialClientKeys dcid clientScid 1 [closeAppFrame])
    (some initialClientKeys) 0 .initial 1 closeAppFrame
  let decodeDoneHs? := decodeSingleControl? stC?
    (rawHandshake? (derivedKeys hsSecretServer) clientScid serverScid 0 [Frame.handshakeDone])
    (some (derivedKeys hsSecretServer)) 0 .handshake 0 Frame.handshakeDone
  let mixedInitRes? := initRef? [.crypto off0 [0x01], streamFrame]
  let appStreamRes? := appRef? [streamFrame]
  let appStreamPost? := stateOf? appStreamRes?
  let appResetRes? := appRef? [resetFrame]
  let appResetPost? := stateOf? appResetRes?
  let appStopRes? := appRef? [stopFrame]
  let appStopPost? := stateOf? appStopRes?
  let appMaxDataRes? := appRef? [maxDataFrame]
  let appMaxDataPost? := stateOf? appMaxDataRes?
  let appMaxStreamDataRes? := appRef? [maxStreamDataFrame]
  let appMaxStreamDataPost? := stateOf? appMaxStreamDataRes?
  let appMaxStreamsBidiRes? := appRef? [maxStreamsBidiFrame]
  let appMaxStreamsBidiPost? := stateOf? appMaxStreamsBidiRes?
  let appMaxStreamsUniRes? := appRef? [maxStreamsUniFrame]
  let appMaxStreamsUniPost? := stateOf? appMaxStreamsUniRes?
  let appDataBlockedRes? := appRef? [dataBlockedFrame]
  let appDataBlockedPost? := stateOf? appDataBlockedRes?
  let appStreamDataBlockedRes? := appRef? [streamDataBlockedFrame]
  let appStreamDataBlockedPost? := stateOf? appStreamDataBlockedRes?
  let appStreamsBlockedBidiRes? := appRef? [streamsBlockedBidiFrame]
  let appStreamsBlockedBidiPost? := stateOf? appStreamsBlockedBidiRes?
  let appStreamsBlockedUniRes? := appRef? [streamsBlockedUniFrame]
  let appStreamsBlockedUniPost? := stateOf? appStreamsBlockedUniRes?
  let appNewCidRes? := appRef? [newCidFrame]
  let appNewCidPost? := stateOf? appNewCidRes?
  let appRetireCidRes? := appRef? [retireCidFrame]
  let appRetireCidPost? := stateOf? appRetireCidRes?
  let appCloseAppRes? := appRef? [closeAppFrame]
  let appCloseRes? := appRef? [closeTransportFrame]
  let initCloseRes? := initRef? [closeTransportFrame]
  let hsCloseRes? := hsRef? [closeTransportFrame]
  let peerAppClose : CloseInfo :=
    { errorCode := 2, frameType := none, reason := pB, source := .peer }
  let peerTransportClose : CloseInfo :=
    { errorCode := 2, frameType := some 0, reason := pB, source := .peer }
  let sessionAborted? (st? : Option (State FakeSession)) : Option Bool :=
    st?.bind (fun st => st.session.map (fun s => s.aborted))
  let absorbRaw? := rawInitial? initialClientKeys dcid clientScid 1 [Frame.ping]
  let closedAbsorbOk? (closedRes? : Option
      (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
    match stateOf? closedRes?, absorbRaw? with
    | some closedSt, some bs =>
        match stepBytes? (some closedSt) (some bs) with
        | some (.ok (st', acts)) => some (st' == closedSt && acts == [])
        | some (.error _) => some false
        | none => none
    | _, _ => none
  let initNewTokenRes? := initRef? [.newToken pB]
  let initPathChallengeRes? := initRef? [.pathChallenge pathData]
  let dataBlockedRespOk? :=
    match appDataBlockedPost? with
    | some post =>
        responseDatagramOk? stS? appDataBlockedRes?
          [.maxData (vn post.streams.recvFlow.maxData)]
    | none => none
  let dataBlockedLimitOk? :=
    match stS?, appDataBlockedPost? with
    | some pre, some post =>
        some (post.streams.recvFlow.maxData == pre.streams.recvFlow.maxData
          && post.streams.recvFlow.maxData == 40)
    | _, _ => none
  let streamDataBlockedRespOk? :=
    match appStreamDataBlockedPost? with
    | some post =>
        match (post.streams.findEntry sid0).map (fun e => e.recv.stream.maxData) with
        | some limit =>
            responseDatagramOk? stS? appStreamDataBlockedRes?
              [.maxStreamData sid0.toVarint (vn limit)]
        | none => none
    | none => none
  let streamDataBlockedLimitOk? :=
    appStreamDataBlockedPost?.map (fun st =>
      (st.streams.findEntry sid0).map (fun e => e.recv.stream.maxData) == some 16)
  let streamsBlockedBidiRespOk? :=
    match appStreamsBlockedBidiPost? with
    | some post =>
        responseDatagramOk? stS? appStreamsBlockedBidiRes?
          [.maxStreams true (vn post.streams.peerBidiLimit)]
    | none => none
  let streamsBlockedBidiLimitOk? :=
    match stS?, appStreamsBlockedBidiPost? with
    | some pre, some post =>
        some (post.streams.peerBidiLimit == pre.streams.peerBidiLimit
          && post.streams.peerBidiLimit == 2)
    | _, _ => none
  let streamsBlockedUniRespOk? :=
    match appStreamsBlockedUniPost? with
    | some post =>
        responseDatagramOk? stS? appStreamsBlockedUniRes?
          [.maxStreams false (vn post.streams.peerUniLimit)]
    | none => none
  let streamsBlockedUniLimitOk? :=
    match stS?, appStreamsBlockedUniPost? with
    | some pre, some post =>
        some (post.streams.peerUniLimit == pre.streams.peerUniLimit
          && post.streams.peerUniLimit == 1)
    | _, _ => none
  let newCidEntryOk? :=
    appNewCidPost?.map (fun st =>
      st.peerConnectionIds.any (fun e =>
        e.sequence == 0 && e.connectionId == cidA
          && e.statelessResetToken == some tokenA && e.status == .active)
        && st.activeDcid == cidA)
  let newCidLocalUnchanged? :=
    match stS?, appNewCidPost? with
    | some pre, some post => some (post.localConnectionIds == pre.localConnectionIds)
    | _, _ => none
  let expectedRetire? :=
    stS?.bind (fun st =>
      match ConnectionIds.retire st.localConnectionIds 0 with
      | .ok ids => some ids
      | .error _ => none)
  let retireStateOk? :=
    appRetireCidPost?.map (fun st =>
      ConnectionIds.isRetired st.localConnectionIds 0
        && !(ConnectionIds.activeEntries st.localConnectionIds).any
            (fun e => e.sequence == 0))
  let clientInitDoneRes? :=
    stepBytes? stC? (rawInitial? initialServerKeys clientScid serverScid 0 [Frame.handshakeDone])
  let clientHsDoneRes? :=
    stepBytes? stC? (rawHandshake? (derivedKeys hsSecretServer) clientScid serverScid 0
      [Frame.handshakeDone])
  let clientAppDoneRes? := receiveFromServer? stC? 0 [Frame.handshakeDone]
  let clientAppDonePost? := stateOf? clientAppDoneRes?
  let clientAppDoneActions? := actionsOf? clientAppDoneRes?
  let clientDoneStatusUnchanged? :=
    match stC?, clientAppDonePost? with
    | some pre, some post => some (post.status == pre.status)
    | _, _ => none
  let clientHsPingRes? := stepBytes? stC?
    (rawHandshake? (derivedKeys hsSecretServer) clientScid serverScid 0 [.ping])
  let clientHsPingPost? := stateOf? clientHsPingRes?
  let initPingRes? := initRef? [.ping]
  let initPingPost? := stateOf? initPingRes?
  let initPingActions? := actionsOf? initPingRes?
  let initPingActionsOk? :=
    initPingActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts)
  let initPingAckOk? :=
    match initPingPost?, initPingActions? with
    | some post, some acts =>
        longAckDatagramOk? (some initialServerKeys)
          (match stS? with | some pre => pre.initialSpace.nextPacketNumber | none => 0)
          clientScid serverScid (some post) .initial (datagramAt? (some acts) 0)
    | _, _ => none
  let initCryptoRes? := initRef? [.crypto (v 1 (by decide)) [0x02]]
  let initCryptoPost? := stateOf? initCryptoRes?
  let initCryptoActions? := actionsOf? initCryptoRes?
  let initCryptoActionsOk? :=
    initCryptoActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts)
  let initCryptoDataOk? :=
    match stS?, initCryptoPost? with
    | some pre, some post =>
        some (StreamTable.contiguousBytes pre.initialSpace.cryptoRecv == ([0x01] : Bytes)
          && StreamTable.contiguousBytes post.initialSpace.cryptoRecv == ([0x01, 0x02] : Bytes)
          && post.initialSpace.cryptoRecv.contiguous
              == pre.initialSpace.cryptoRecv.contiguous + 1)
    | _, _ => none
  let initCryptoAckOk? :=
    match initCryptoPost?, initCryptoActions? with
    | some post, some acts =>
        longAckDatagramOk? (some initialServerKeys)
          (match stS? with | some pre => pre.initialSpace.nextPacketNumber | none => 0)
          clientScid serverScid (some post) .initial (datagramAt? (some acts) 0)
    | _, _ => none
  let hsPingRes? := hsRef? [.ping]
  let hsPingPost? := stateOf? hsPingRes?
  let hsPingActions? := actionsOf? hsPingRes?
  let hsPingActionsOk? :=
    hsPingActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts)
  let hsPingAckOk? :=
    match hsPingPost?, hsPingActions? with
    | some post, some acts =>
        longAckDatagramOk? (some (derivedKeys hsSecretServer))
          (match stS? with | some pre => pre.handshakeSpace.nextPacketNumber | none => 0)
          clientScid serverScid (some post) .handshake (datagramAt? (some acts) 0)
    | _, _ => none
  let hsCryptoRes? := hsRef? [.crypto off0 [0x03]]
  let hsCryptoPost? := stateOf? hsCryptoRes?
  let hsCryptoActions? := actionsOf? hsCryptoRes?
  let hsCryptoActionsOk? :=
    hsCryptoActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts)
  let hsCryptoDataOk? :=
    match stS?, hsCryptoPost? with
    | some pre, some post =>
        some (StreamTable.contiguousBytes pre.handshakeSpace.cryptoRecv == ([] : Bytes)
          && StreamTable.contiguousBytes post.handshakeSpace.cryptoRecv == ([0x03] : Bytes)
          && post.handshakeSpace.cryptoRecv.contiguous
              == pre.handshakeSpace.cryptoRecv.contiguous + 1)
    | _, _ => none
  let hsCryptoAckOk? :=
    match hsCryptoPost?, hsCryptoActions? with
    | some post, some acts =>
        longAckDatagramOk? (some (derivedKeys hsSecretServer))
          (match stS? with | some pre => pre.handshakeSpace.nextPacketNumber | none => 0)
          clientScid serverScid (some post) .handshake (datagramAt? (some acts) 0)
    | _, _ => none
  let initPaddingRes? := initRef? [.padding]
  let initPaddingPost? := stateOf? initPaddingRes?
  let hsPaddingRes? := hsRef? [.padding]
  let hsPaddingPost? := stateOf? hsPaddingRes?
  let initAckRes? :=
    initRef? [.ack (v 0 (by decide)) (v 0 (by decide)) (v 0 (by decide))
      ([] : List (Varint × Varint))]
  [ checkEq "fixture/server-hs-ready" (some true) serverHsReady?
  , checkEq "fixture/client-hs-recv-ready" (some true) clientHsReady?
  , checkEq "fixture/client-hs-confirmed-false" (some false)
      (fieldOfState? stC? (fun st => st.handshakeConfirmed))
  ] ++ refusalPair "stream" streamFrame
    ++ refusalPair "reset-stream" resetFrame
    ++ refusalPair "stop-sending" stopFrame
    ++ refusalPair "max-data" maxDataFrame
    ++ refusalPair "max-stream-data" maxStreamDataFrame
    ++ refusalPair "max-streams-bidi" maxStreamsBidiFrame
    ++ refusalPair "max-streams-uni" maxStreamsUniFrame
    ++ refusalPair "data-blocked" dataBlockedFrame
    ++ refusalPair "stream-data-blocked" streamDataBlockedFrame
    ++ refusalPair "streams-blocked-bidi" streamsBlockedBidiFrame
    ++ refusalPair "streams-blocked-uni" streamsBlockedUniFrame
    ++ refusalPair "new-connection-id" newCidFrame
    ++ refusalPair "retire-connection-id" retireCidFrame
    ++ refusalPair "connection-close-app" closeAppFrame
    ++ [ checkEq "refuse/initial/mixed-crypto-stream" (some true)
          (refuseResult? mixedInitRes? (.codec .invalidFrame))
      , checkEq "refuse/client-initial/handshake-done" (some true)
          (refuseResult? clientInitDoneRes? (.codec .invalidFrame))
      , checkEq "refuse/client-handshake/handshake-done" (some true)
          (refuseResult? clientHsDoneRes? (.codec .invalidFrame))
      , checkEq "decode/initial/stream-space-and-frames" (some true) decodeStreamInit?
      , checkEq "decode/handshake/stream-space-and-frames" (some true) decodeStreamHs?
      , checkEq "decode/initial/close-app-space-and-frames" (some true) decodeCloseAppInit?
      , checkEq "decode/handshake/handshake-done-space-and-frames" (some true) decodeDoneHs?
      , checkEq "app/stream/ok" (some true) (appStreamRes?.map okFlag)
      , checkEq "app/stream/ack-only" (some true)
          (ackOnlyActionsOk? stS? appStreamPost? appStreamRes?)
      , checkEq "app/stream/sid0-present" (some true)
          (appStreamPost?.map (fun st => st.streams.hasStream sid0))
      , checkEq "app/stream/sid0-not-accepted" (some false)
          (entryField? appStreamPost? sid0 (fun e => e.accepted))
      , checkEq "app/stream/accept-queue" (some [sid0])
          (appStreamPost?.map (fun st => st.streams.acceptQueue))
      , checkEq "app/stream/highest-offset" (some 1)
          (entryField? appStreamPost? sid0 (fun e => e.recv.stream.highestOffset))
      , checkEq "app/stream/data-available" (some pA)
          (appStreamPost?.map (fun st => State.streamDataAvailable st sid0))
      , checkEq "app/stream/recv-total" (some 1)
          (appStreamPost?.map (fun st => st.streams.recvFlow.total))
      , checkEq "app/stream/well-formed" (some true)
          (appStreamPost?.map (fun st => decide (StreamTable.WellFormed st.streams)))
      , checkEq "app/reset-stream/ok" (some true) (appResetRes?.map okFlag)
      , checkEq "app/reset-stream/actions-count" (some true)
          (actionCountOk? (actionsOf? appResetRes?) 2)
      , checkEq "app/reset-stream/reset-action" (some true)
          (firstStreamResetOk? (actionsOf? appResetRes?) sid0 (v 3 (by decide)))
      , checkEq "app/reset-stream/ack" (some true)
          (ackDatagramIndexOk? stS? appResetPost? appResetRes? 0)
      , checkEq "app/reset-stream/recv-state" (some RecvState.reset)
          (entryField? appResetPost? sid0 (fun e => e.recv.stream.state))
      , checkEq "app/reset-stream/final-size" (some (some 1))
          (entryField? appResetPost? sid0 (fun e => e.finalSize))
      , checkEq "app/reset-stream/reset-code" (some (some (v 3 (by decide))))
          (entryField? appResetPost? sid0 (fun e => e.resetCode))
      , checkEq "app/reset-stream/recv-code" (some (some (v 3 (by decide))))
          (entryField? appResetPost? sid0 (fun e => e.recv.stream.resetCode))
      , checkEq "app/stop-sending/ok" (some true) (appStopRes?.map okFlag)
      , checkEq "app/stop-sending/actions-count" (some true)
          (actionCountOk? (actionsOf? appStopRes?) 3)
      , checkEq "app/stop-sending/stopped-action" (some true)
          (firstStreamStoppedOk? (actionsOf? appStopRes?) sid0 (v 5 (by decide)))
      , checkEq "app/stop-sending/send-state" (some SendState.reset)
          (sendField? appStopPost? sid0 (fun s => s.state))
      , checkEq "app/stop-sending/send-final-size" (some (some 0))
          (sendField? appStopPost? sid0 (fun s => s.finalSize))
      , checkEq "app/stop-sending/send-reset-code" (some (some (v 5 (by decide))))
          (sendField? appStopPost? sid0 (fun s => s.resetCode))
      , checkEq "app/stop-sending/stop-code" (some (some (v 5 (by decide))))
          (entryField? appStopPost? sid0 (fun e => e.stopSendingCode))
      , checkEq "app/stop-sending/response-frame" (some true)
          (responseDatagramOk? stS? appStopRes?
            [.resetStream sid0.toVarint (v 5 (by decide)) off0])
      , checkEq "app/stop-sending/ack" (some true)
          (ackDatagramIndexOk? stS? appStopPost? appStopRes? 1)
      , checkEq "app/stop-sending/retransmit-cleared" (some true)
          (retransmitCleared? appStopPost?)
      , checkEq "app/max-data/ok" (some true) (appMaxDataRes?.map okFlag)
      , checkEq "app/max-data/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxDataPost? appMaxDataRes?)
      , checkEq "app/max-data/limit" (some 45)
          (appMaxDataPost?.map (fun st => st.streams.sendFlow.maxData))
      , checkEq "app/max-data/well-formed" (some true)
          (appMaxDataPost?.map (fun st => decide (StreamTable.WellFormed st.streams)))
      , checkEq "app/max-stream-data/ok" (some true) (appMaxStreamDataRes?.map okFlag)
      , checkEq "app/max-stream-data/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxStreamDataPost? appMaxStreamDataRes?)
      , checkEq "app/max-stream-data/limit" (some 20)
          (sendField? appMaxStreamDataPost? sid0 (fun s => s.maxData))
      , checkEq "app/max-stream-data/well-formed" (some true)
          (appMaxStreamDataPost?.map (fun st => decide (StreamTable.WellFormed st.streams)))
      , checkEq "app/max-streams-bidi/ok" (some true)
          (appMaxStreamsBidiRes?.map okFlag)
      , checkEq "app/max-streams-bidi/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxStreamsBidiPost? appMaxStreamsBidiRes?)
      , checkEq "app/max-streams-bidi/limit" (some true)
          (appMaxStreamsBidiPost?.map (fun st =>
            st.streams.localBidi.maxStreams == 4 && st.streams.localUni.maxStreams == 1))
      , checkEq "app/max-streams-uni/ok" (some true) (appMaxStreamsUniRes?.map okFlag)
      , checkEq "app/max-streams-uni/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxStreamsUniPost? appMaxStreamsUniRes?)
      , checkEq "app/max-streams-uni/limit" (some true)
          (appMaxStreamsUniPost?.map (fun st =>
            st.streams.localUni.maxStreams == 2 && st.streams.localBidi.maxStreams == 2))
      , checkEq "app/data-blocked/ok" (some true) (appDataBlockedRes?.map okFlag)
      , checkEq "app/data-blocked/actions-count" (some true)
          (actionCountOk? (actionsOf? appDataBlockedRes?) 2)
      , checkEq "app/data-blocked/response-frame" (some true) dataBlockedRespOk?
      , checkEq "app/data-blocked/limit-relation" (some true) dataBlockedLimitOk?
      , checkEq "app/data-blocked/ack" (some true)
          (ackDatagramIndexOk? stS? appDataBlockedPost? appDataBlockedRes? 1)
      , checkEq "app/data-blocked/retransmit-cleared" (some true)
          (retransmitCleared? appDataBlockedPost?)
      , checkEq "app/stream-data-blocked/ok" (some true)
          (appStreamDataBlockedRes?.map okFlag)
      , checkEq "app/stream-data-blocked/actions-count" (some true)
          (actionCountOk? (actionsOf? appStreamDataBlockedRes?) 2)
      , checkEq "app/stream-data-blocked/response-frame" (some true)
          streamDataBlockedRespOk?
      , checkEq "app/stream-data-blocked/limit" (some true) streamDataBlockedLimitOk?
      , checkEq "app/stream-data-blocked/ack" (some true)
          (ackDatagramIndexOk? stS? appStreamDataBlockedPost? appStreamDataBlockedRes? 1)
      , checkEq "app/stream-data-blocked/retransmit-cleared" (some true)
          (retransmitCleared? appStreamDataBlockedPost?)
      , checkEq "app/streams-blocked-bidi/ok" (some true)
          (appStreamsBlockedBidiRes?.map okFlag)
      , checkEq "app/streams-blocked-bidi/actions-count" (some true)
          (actionCountOk? (actionsOf? appStreamsBlockedBidiRes?) 2)
      , checkEq "app/streams-blocked-bidi/response-frame" (some true)
          streamsBlockedBidiRespOk?
      , checkEq "app/streams-blocked-bidi/limit-relation" (some true)
          streamsBlockedBidiLimitOk?
      , checkEq "app/streams-blocked-bidi/ack" (some true)
          (ackDatagramIndexOk? stS? appStreamsBlockedBidiPost?
            appStreamsBlockedBidiRes? 1)
      , checkEq "app/streams-blocked-bidi/retransmit-cleared" (some true)
          (retransmitCleared? appStreamsBlockedBidiPost?)
      , checkEq "app/streams-blocked-uni/ok" (some true)
          (appStreamsBlockedUniRes?.map okFlag)
      , checkEq "app/streams-blocked-uni/actions-count" (some true)
          (actionCountOk? (actionsOf? appStreamsBlockedUniRes?) 2)
      , checkEq "app/streams-blocked-uni/response-frame" (some true)
          streamsBlockedUniRespOk?
      , checkEq "app/streams-blocked-uni/limit-relation" (some true)
          streamsBlockedUniLimitOk?
      , checkEq "app/streams-blocked-uni/ack" (some true)
          (ackDatagramIndexOk? stS? appStreamsBlockedUniPost?
            appStreamsBlockedUniRes? 1)
      , checkEq "app/streams-blocked-uni/retransmit-cleared" (some true)
          (retransmitCleared? appStreamsBlockedUniPost?)
      , checkEq "app/new-connection-id/ok" (some true) (appNewCidRes?.map okFlag)
      , checkEq "app/new-connection-id/ack-only" (some true)
          (ackOnlyActionsOk? stS? appNewCidPost? appNewCidRes?)
      , checkEq "app/new-connection-id/entry" (some true) newCidEntryOk?
      , checkEq "app/new-connection-id/local-unchanged" (some true) newCidLocalUnchanged?
      , checkEq "app/retire-connection-id/ok" (some true)
          (appRetireCidRes?.map okFlag)
      , checkEq "app/retire-connection-id/ack-only" (some true)
          (ackOnlyActionsOk? stS? appRetireCidPost? appRetireCidRes?)
      , checkEq "app/retire-connection-id/manager" expectedRetire?
          (fieldOf? appRetireCidRes? (fun st => st.localConnectionIds))
      , checkEq "app/retire-connection-id/retired" (some true) retireStateOk?
      , checkEq "app/connection-close-app/ok" (some true)
          (appCloseAppRes?.map okFlag)
      , checkEq "app/connection-close-app/status-closed" (some Status.closed)
          (fieldOf? appCloseAppRes? (fun st => st.status))
      , checkEq "app/connection-close-app/close-info" (some (some peerAppClose))
          (fieldOf? appCloseAppRes? (fun st => st.closeInfo))
      , checkEq "app/connection-close-app/actions"
          (some [Action.connectionClosed peerAppClose])
          (actionsOf? appCloseAppRes?)
      , checkEq "app/connection-close-app/aborted" (some true)
          (sessionAborted? (stateOf? appCloseAppRes?))
      , checkEq "app/connection-close-app/closed-absorbs" (some true)
          (closedAbsorbOk? appCloseAppRes?)
      , checkEq "app/connection-close/ok" (some true)
          (appCloseRes?.map okFlag)
      , checkEq "app/connection-close/status-closed" (some Status.closed)
          (fieldOf? appCloseRes? (fun st => st.status))
      , checkEq "app/connection-close/close-info" (some (some peerTransportClose))
          (fieldOf? appCloseRes? (fun st => st.closeInfo))
      , checkEq "app/connection-close/actions"
          (some [Action.connectionClosed peerTransportClose])
          (actionsOf? appCloseRes?)
      , checkEq "control/initial/connection-close-ok" (some true)
          (initCloseRes?.map okFlag)
      , checkEq "control/initial/connection-close/status-closed" (some Status.closed)
          (fieldOf? initCloseRes? (fun st => st.status))
      , checkEq "control/initial/connection-close/close-info"
          (some (some peerTransportClose))
          (fieldOf? initCloseRes? (fun st => st.closeInfo))
      , checkEq "control/initial/connection-close/actions"
          (some [Action.connectionClosed peerTransportClose])
          (actionsOf? initCloseRes?)
      , checkEq "control/handshake/connection-close-ok" (some true)
          (hsCloseRes?.map okFlag)
      , checkEq "control/handshake/connection-close/status-closed" (some Status.closed)
          (fieldOf? hsCloseRes? (fun st => st.status))
      , checkEq "control/handshake/connection-close/close-info"
          (some (some peerTransportClose))
          (fieldOf? hsCloseRes? (fun st => st.closeInfo))
      , checkEq "control/handshake/connection-close/actions"
          (some [Action.connectionClosed peerTransportClose])
          (actionsOf? hsCloseRes?)
      , checkEq "control/initial/new-token" (some true)
          (refuseResult? initNewTokenRes? .unsupportedFeature)
      , checkEq "control/initial/path-challenge" (some true)
          (refuseResult? initPathChallengeRes? .unsupportedFeature)
      , checkEq "client-hs/input-confirmed-false" (some false)
          (fieldOfState? stC? (fun st => st.handshakeConfirmed))
      , checkEq "client-hs/input-key-update-false" (some false)
          (fieldOfState? stC? (fun st => st.keyUpdate.confirmed))
      , checkEq "client-hs/app-done-ok" (some true) (clientAppDoneRes?.map okFlag)
      , checkEq "client-hs/app-done-actions-empty" (some ([] : List Action))
          clientAppDoneActions?
      , checkEq "client-hs/app-done-confirmed" (some true)
          (fieldOfState? clientAppDonePost? (fun st => st.handshakeConfirmed))
      , checkEq "client-hs/app-done-key-update" (some true)
          (fieldOfState? clientAppDonePost? (fun st => st.keyUpdate.confirmed))
      , checkEq "client-hs/app-done-status-unchanged" (some true)
          clientDoneStatusUnchanged?
      , checkEq "client-hs/handshake-ping-ok" (some true) (clientHsPingRes?.map okFlag)
      , checkEq "client-hs/handshake-ping-actions-empty" (some ([] : List Action))
          (actionsOf? clientHsPingRes?)
      , checkEq "client-hs/handshake-ping-confirmed-false" (some false)
          (fieldOfState? clientHsPingPost? (fun st => st.handshakeConfirmed))
      , checkEq "client-hs/handshake-ping-key-update-false" (some false)
          (fieldOfState? clientHsPingPost? (fun st => st.keyUpdate.confirmed))
      , checkEq "client-hs/handshake-ping-received" (some (some 0))
          (fieldOfState? clientHsPingPost? (fun st => st.handshakeSpace.ack.largestReceived))
      , checkEq "allowed/initial-ping-ok" (some true) (initPingRes?.map okFlag)
      , checkEq "allowed/initial-ping-actions" (some true) initPingActionsOk?
      , checkEq "allowed/initial-ping-ack-frame" (some true) initPingAckOk?
      , checkEq "allowed/initial-crypto-ok" (some true) (initCryptoRes?.map okFlag)
      , checkEq "allowed/initial-crypto-actions" (some true) initCryptoActionsOk?
      , checkEq "allowed/initial-crypto-data" (some true) initCryptoDataOk?
      , checkEq "allowed/initial-crypto-ack-frame" (some true) initCryptoAckOk?
      , checkEq "allowed/handshake-ping-ok" (some true) (hsPingRes?.map okFlag)
      , checkEq "allowed/handshake-ping-actions" (some true) hsPingActionsOk?
      , checkEq "allowed/handshake-ping-ack-frame" (some true) hsPingAckOk?
      , checkEq "allowed/handshake-crypto-ok" (some true) (hsCryptoRes?.map okFlag)
      , checkEq "allowed/handshake-crypto-actions" (some true) hsCryptoActionsOk?
      , checkEq "allowed/handshake-crypto-data" (some true) hsCryptoDataOk?
      , checkEq "allowed/handshake-crypto-ack-frame" (some true) hsCryptoAckOk?
      , checkEq "allowed/initial-padding-ok" (some true) (initPaddingRes?.map okFlag)
      , checkEq "allowed/initial-padding-actions-empty" (some ([] : List Action))
          (actionsOf? initPaddingRes?)
      , checkEq "allowed/initial-padding-no-send"
          (stS?.map (fun st => some st.initialSpace.nextPacketNumber))
          (initPaddingPost?.map (fun st => some st.initialSpace.nextPacketNumber))
      , checkEq "allowed/handshake-padding-ok" (some true) (hsPaddingRes?.map okFlag)
      , checkEq "allowed/handshake-padding-actions-empty" (some ([] : List Action))
          (actionsOf? hsPaddingRes?)
      , checkEq "allowed/handshake-padding-no-send"
          (stS?.map (fun st => some st.handshakeSpace.nextPacketNumber))
          (hsPaddingPost?.map (fun st => some st.handshakeSpace.nextPacketNumber))
      , checkEq "allowed/initial-ack-ok" (some true) (initAckRes?.map okFlag)
      , checkEq "allowed/initial-ack-actions-empty" (some ([] : List Action))
          (actionsOf? initAckRes?)
      , checkEq "allowed/initial-ack-largest-acked" (some (some 0))
          (fieldOf? initAckRes?
            (fun st => st.initialSpace.recovery.largestAcked))
      ]

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/stream-open-accept"
      cases := streamOpenAcceptCases }
  , { name := "contract/connection-engine/stream-read"
      cases := streamReadCases }
  , { name := "contract/connection-engine/stream-write"
      cases := streamWriteCases }
  , { name := "contract/connection-engine/stream-reset-stop"
      cases := streamResetStopCases }
  , { name := "contract/connection-engine/stream-flow-updates"
      cases := streamFlowUpdateCases }
  , { name := "contract/connection-engine/stream-multiplex"
      cases := streamMultiplexCases }
  , { name := "contract/connection-engine/frame-packet-space-legality"
      cases := framePacketSpaceLegalityCases } ]

end Streams
end ConnectionEngine
end Contracts
end QuicCheck
