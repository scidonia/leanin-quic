import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine stream helper checks

Direct public-API checks for `Quic.Connection.Engine` stream behavior: public stream-table
observation helpers matched against raw table fields, independent short-header and frame
round-trips for emitted and received stream frames, and connection/per-stream flow-control
accounting matched against delivered flow-table and stream-ID allocation results.
-/

namespace QuicCheck
namespace Vectors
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

private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000

private def sid0 : StreamId := ⟨0, by decide⟩
private def sid1 : StreamId := ⟨1, by decide⟩
private def sid2 : StreamId := ⟨2, by decide⟩
private def sid3 : StreamId := ⟨3, by decide⟩
private def sid4 : StreamId := ⟨4, by decide⟩
private def sid5 : StreamId := ⟨5, by decide⟩

private def pA : Bytes := [0x61]
private def pB : Bytes := [0x62]
private def pC : Bytes := [0x63]
private def pD : Bytes := [0x64]
private def pE : Bytes := [0x65]
private def pF : Bytes := [0x66]
private def pG : Bytes := [0x67]
private def pH : Bytes := [0x68]
private def pP : Bytes := [0x70]
private def pQ : Bytes := [0x71]
private def pR : Bytes := [0x72]
private def pS : Bytes := [0x73]
private def pT : Bytes := [0x74]
private def pU : Bytes := [0x75]
private def pX : Bytes := [0x78]
private def pY : Bytes := [0x79]

private def ab : Bytes := pA ++ pB
private def abc : Bytes := pA ++ pB ++ pC
private def abcd : Bytes := pA ++ pB ++ pC ++ pD
private def cd : Bytes := pC ++ pD
private def de : Bytes := pD ++ pE
private def defBytes : Bytes := pD ++ pE ++ pF
private def ef : Bytes := pE ++ pF
private def efg : Bytes := pE ++ pF ++ pG
private def fg : Bytes := pF ++ pG
private def hByte : Bytes := pH
private def pq : Bytes := pP ++ pQ
private def rst : Bytes := pR ++ pS ++ pT
private def uByte : Bytes := pU
private def xy : Bytes := pX ++ pY
private def sixBytes : Bytes := List.replicate 6 (0x06 : UInt8)
private def sevenBytes : Bytes := List.replicate 7 (0x07 : UInt8)
private def eightBytes : Bytes := List.replicate 8 (0x08 : UInt8)
private def nineBytes : Bytes := List.replicate 9 (0x09 : UInt8)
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

private def entryField? {α : Type} (st? : Option (State FakeSession)) (sid : StreamId)
    (f : StreamEntry → α) : Option α :=
  st?.bind (fun st => (st.streams.findEntry sid).map f)

private def sendField? {α : Type} (st? : Option (State FakeSession)) (sid : StreamId)
    (f : SendStream → α) : Option α :=
  st?.bind (fun st => (st.streams.sendStream sid).map f)

private def recvField? {α : Type} (st? : Option (State FakeSession)) (sid : StreamId)
    (f : RecvStream → α) : Option α :=
  st?.bind (fun st => (st.streams.findEntry sid).map (fun e => f e.recv.stream))

private def sentDatagrams (actions : List Action) : List Bytes :=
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
  actions?.bind (fun actions => nth? (sentDatagrams actions) i)

private def actionAt? (actions? : Option (List Action)) (i : Nat) : Option Action :=
  actions?.bind (fun acts => nth? acts i)

private def actionCountOk? (actions? : Option (List Action)) (n : Nat) : Option Bool :=
  actions?.map (fun acts => acts.length == n)

private def actionsAllSend? (actions? : Option (List Action)) : Option Bool :=
  actions?.map allSendDatagrams

private def singleSendOk? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  match actionsOf? res? with
  | some acts => some (acts.length == 1 && allSendDatagrams acts)
  | none => none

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

private def acceptedSid? (actions? : Option (List Action)) : Option StreamId :=
  match actions? with
  | some [.streamAccepted sid] => some sid
  | _ => none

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

private def frameRoundtripOk (frames : List Frame) : Bool :=
  match encodeFrameList frames with
  | some bs => decodeAllFrames? bs == some frames
  | none => false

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

private def rawLongData? (keys : PacketKeys) (headerType : LongHeaderType)
    (dcid scid : Bytes) (fullPn minLength : Nat) (data : Bytes) : Option Bytes :=
  let pnLength := packetNumberLength fullPn none
  let tagLength := keys.algorithm.tagLength
  let need :=
    if data.length + pnLength + tagLength < 20 then
      20 - data.length - pnLength - tagLength
    else 0
  rawLongSearch? testPrimitives keys headerType dcid scid fullPn minLength data 1300 need

private def rawInitialData? (keys : PacketKeys) (dcid scid : Bytes) (fullPn : Nat)
    (data : Bytes) : Option Bytes :=
  rawLongData? keys .initial dcid scid fullPn 0 data

private def rawHandshakeData? (keys : PacketKeys) (dcid scid : Bytes) (fullPn : Nat)
    (data : Bytes) : Option Bytes :=
  rawLongData? keys .handshake dcid scid fullPn 0 data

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

private def stServer? : Option (State FakeSession) :=
  completedServer? serverLocalTp
    [clientSecretEvent, serverSecretEvent, completeEvent clientTp]

private def stClient? : Option (State FakeSession) :=
  completedClient? clientLocalTp
    [serverSecretEvent, clientSecretEvent, completeEvent serverTp]

private def handshakeSecretEvents : List HandshakeEvent :=
  [ secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
  , secretEvent .handshake .server .aes128GcmSha256 hsSecretServer ]

private def stServerHs? : Option (State FakeSession) :=
  completedServer? serverLocalTp
    (handshakeSecretEvents ++ [clientSecretEvent, serverSecretEvent, completeEvent clientTp])

private def clientHsRecv? : Option (State FakeSession) :=
  completedClient? clientLocalTp
    [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
    , serverSecretEvent
    , completeEvent serverTp ]

private def serverReceiveOnly? : Option (State FakeSession) :=
  completedServer? serverLocalTp [clientSecretEvent, completeEvent clientTp]

private def clientTpLowConn : TransportParameters :=
  { clientTp with initialMaxData := some (v 3 (by decide)) }

private def serverLowConn? : Option (State FakeSession) :=
  completedServer? serverLocalTp
    [clientSecretEvent, serverSecretEvent, completeEvent clientTpLowConn]

private def serverLocalTpLowRecv : TransportParameters :=
  { serverLocalTp with initialMaxData := some (v 5 (by decide)) }

private def serverLowRecv? : Option (State FakeSession) :=
  completedServer? serverLocalTpLowRecv
    [clientSecretEvent, serverSecretEvent, completeEvent clientTp]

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

private def creditDatagramCheck? (stPre? : Option (State FakeSession))
    (stPost? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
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

private def nextOffsetRelation? (pre? post? : Option (State FakeSession))
    (sid : StreamId) (len : Nat) : Option Bool :=
  match pre?, post? with
  | some pre, some post =>
      match pre.streams.sendStream sid, post.streams.sendStream sid with
      | some ps, some qs => some (qs.nextOffset == ps.nextOffset + len)
      | _, _ => none
  | _, _ => none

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

private def flowAdvanceMatches? (pre? post? : Option (State FakeSession))
    (sid : StreamId) : Option Bool :=
  match pre?, post? with
  | some pre, some post =>
      match post.streams.sendStream sid with
      | some s =>
          match FlowTable.advance pre.streams.sendFlow sid s.nextOffset s.maxData with
          | .ok flow' => some (post.streams.sendFlow == flow')
          | .error _ => some false
      | none => some false
  | _, _ => none

private def allocationMatches? (st? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (kind : StreamType) : Option Bool :=
  match st?, res? with
  | some pre, some (.ok (post, acts)) =>
      let space := StreamTable.localSpace pre.streams kind
      some (match StreamIdSpace.allocate space with
        | .ok (sid, space') =>
            acts == [.streamAccepted sid]
              && (match kind with
                  | .bidi =>
                      post.streams.localBidi == space'
                        && StreamTable.localSpace post.streams .bidi == space'
                  | .uni =>
                      post.streams.localUni == space'
                        && StreamTable.localSpace post.streams .uni == space')
              && (match StreamId.ofParts pre.streams.role kind space.nextIndex with
                  | .ok expectedSid => expectedSid == sid
                  | .error _ => false)
        | .error _ => false)
  | _, _ => none

private def sumSendHighest (st : State FakeSession) : Nat :=
  st.streams.entries.foldl (fun acc e => acc + st.streams.sendFlow.highest e.id) 0

private def sumRecvHighest (st : State FakeSession) : Nat :=
  st.streams.entries.foldl (fun acc e => acc + st.streams.recvFlow.highest e.id) 0

private def sendAccountingOk? (st? : Option (State FakeSession)) : Option Bool :=
  st?.map (fun st =>
    let flow := st.streams.sendFlow
    flow.total == sumSendHighest st
      && flow.total ≤ flow.maxData
      && st.streams.entries.all (fun e =>
          match e.send with
          | some s => flow.highest e.id == s.nextOffset && s.nextOffset ≤ s.maxData
          | none => true)
      && decide flow.WellFormed)

private def recvAccountingOk? (st? : Option (State FakeSession)) : Option Bool :=
  st?.map (fun st =>
    let flow := st.streams.recvFlow
    flow.total == sumRecvHighest st
      && flow.total ≤ flow.maxData
      && st.streams.entries.all (fun e => flow.highest e.id == e.recv.stream.highestOffset)
      && decide flow.WellFormed)

private def serverTpApplied? (st? : Option (State FakeSession)) : Option Bool :=
  st?.map (fun st =>
    st.streams.sendFlow.maxData == StreamTable.tpValue clientTp.initialMaxData
      && st.streams.localBidi.maxStreams == StreamTable.tpValue clientTp.initialMaxStreamsBidi
      && st.streams.localUni.maxStreams == StreamTable.tpValue clientTp.initialMaxStreamsUni
      && st.streams.recvFlow.maxData == StreamTable.tpValue serverLocalTp.initialMaxData
      && st.streams.localBidiLocalLimit
          == StreamTable.tpValue serverLocalTp.initialMaxStreamDataBidiLocal
      && st.streams.localBidiRemoteLimit
          == StreamTable.tpValue serverLocalTp.initialMaxStreamDataBidiRemote
      && st.streams.localUniLimit
          == StreamTable.tpValue serverLocalTp.initialMaxStreamDataUni
      && st.streams.peerBidiLimit == StreamTable.tpValue serverLocalTp.initialMaxStreamsBidi
      && st.streams.peerUniLimit == StreamTable.tpValue serverLocalTp.initialMaxStreamsUni
      && decide (StreamTable.WellFormed st.streams))

private def clientTpApplied? (st? : Option (State FakeSession)) : Option Bool :=
  st?.map (fun st =>
    st.streams.sendFlow.maxData == StreamTable.tpValue serverTp.initialMaxData
      && st.streams.localBidi.maxStreams == StreamTable.tpValue serverTp.initialMaxStreamsBidi
      && st.streams.localUni.maxStreams == StreamTable.tpValue serverTp.initialMaxStreamsUni
      && st.streams.recvFlow.maxData == StreamTable.tpValue clientLocalTp.initialMaxData
      && st.streams.localBidiLocalLimit
          == StreamTable.tpValue clientLocalTp.initialMaxStreamDataBidiLocal
      && st.streams.localBidiRemoteLimit
          == StreamTable.tpValue clientLocalTp.initialMaxStreamDataBidiRemote
      && st.streams.localUniLimit
          == StreamTable.tpValue clientLocalTp.initialMaxStreamDataUni
      && decide (StreamTable.WellFormed st.streams))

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

private def decodedSpaces? (st? : Option (State FakeSession)) (bytes? : Option Bytes) :
    Option (List PacketNumberSpace) :=
  match st?, bytes? with
  | some st, some bs =>
      match decodeDatagram testPrimitives st bs with
      | .ok pkts => some (pkts.map (fun p => p.space))
      | .error _ => none
  | _, _ => none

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

private def neverInvalidFrame? (res? : Option
    (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  res?.map (fun r =>
    match r with
    | .error e => e != .codec .invalidFrame
    | .ok _ => true)

private def okSameStateNoActions? (pre? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  match pre?, res? with
  | some pre, some (.ok (post, acts)) => some (post == pre && acts == [])
  | some _, some (.error _) => some false
  | _, _ => none

private def firstStreamStoppedOk? (actions? : Option (List Action)) (sid : StreamId)
    (code : Varint) : Option Bool :=
  match actionAt? actions? 0 with
  | some (.streamStopped s c) => some (s == sid && c == code)
  | some _ => some false
  | none => none

private def ackOnlyActionsOk? (pre? post? : Option (State FakeSession))
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) : Option Bool :=
  match pre?, post?, actionsOf? res? with
  | some pre, some post, some acts =>
      match ackDatagramBytesOk? (some post) (datagramAt? (some acts) 0)
          (some appKeysServer) pre.applicationSpace.nextPacketNumber post.activeDcid t2 with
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

private def streamTableObservationCases : List CheckCase :=
  let stS? := stServer?
  let stC? := stClient?
  let openRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO? := stateOf? openRes?
  let sendMatch? :=
    stO?.map (fun st =>
      let fromEntry := (st.streams.findEntry sid1).bind (fun e => e.send)
      StreamTable.sendStream st.streams sid1 == fromEntry
        && (match fromEntry with
            | some s =>
                s.state == .ready && s.nextOffset == 0 && s.maxData == 10
                  && s.finalSize == none && s.resetCode == none
            | none => false))
  let entryOpenOk? :=
    stO?.map (fun st =>
      (st.streams.findEntry sid1).map (fun e =>
        e.id == sid1 && e.kind == .bidi && e.initiator == .server && e.accepted
          && e.readOffset == 0 && !e.finSeen && e.finalSize == none
          && e.resetCode == none && e.stopSendingCode == none
          && e.recv.stream.state == .recv && e.recv.stream.highestOffset == 0
          && e.recv.stream.finalSize == none && e.recv.stream.maxData == 12
          && e.recv.stream.resetCode == none
          && e.recv.contiguous == 0 && e.recv.segments == []
          && StreamTable.contiguousBytes e.recv == []) == some true)
  let acceptEmptyRes? := stS?.map (fun st => runStep st t2 .acceptStream)
  let writeRes? := stO?.map (fun st => runStep st t2 (.writeStream sid1 ab false))
  let stW? := stateOf? writeRes?
  let overRes? := stW?.map (fun st => runStep st t2 (.writeStream sid1 nineBytes false))
  let underRes? := stW?.map (fun st => runStep st t2 (.writeStream sid1 eightBytes false))
  let stUnder? := stateOf? underRes?
  let writeEntryOk? :=
    stW?.map (fun st =>
      (st.streams.findEntry sid1).map (fun e =>
        (match e.send with
          | some s => s.state == .send && s.nextOffset == 2 && s.maxData == 10
              && s.finalSize == none && s.resetCode == none
          | none => false)
          && e.readOffset == 0 && e.accepted
          && e.recv.stream.state == .recv && e.recv.stream.maxData == 12
          && StreamTable.contiguousBytes e.recv == []) == some true)
  let open2Res? := stO?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO2? := stateOf? open2Res?
  let write5Res? := stO2?.map (fun st => runStep st t2 (.writeStream sid5 pq false))
  let stW5? := stateOf? write5Res?
  let finish5Res? := stW5?.map (fun st => runStep st t2 (.finishStream sid5))
  let stF5? := stateOf? finish5Res?
  let reset5Res? := stF5?.map (fun st => runStep st t2 (.resetStream sid5 (v 7 (by decide))))
  let stR5? := stateOf? reset5Res?
  let stop5Res? := stR5?.map (fun st => runStep st t2 (.stopSending sid5 (v 9 (by decide))))
  let stStop5? := stateOf? stop5Res?
  let recvRes? := receiveFromClient? stS? 0 [.stream sid0.toVarint off0 false pq]
  let stRecv? := stateOf? recvRes?
  let acceptRes? := stRecv?.map (fun st => runStep st t2 .acceptStream)
  let stAcc? := stateOf? acceptRes?
  let readRes? := stAcc?.map (fun st => runStep st t2 (.readStream sid0 1))
  let stRead? := stateOf? readRes?
  let dataAvailableRelation? :=
    match stRead? with
    | some st =>
        some (State.streamDataAvailable st sid0 ==
          ((st.streams.findEntry sid0).map (fun e =>
            (StreamTable.contiguousBytes e.recv).drop e.readOffset)).getD [])
    | none => none
  let cOpenRes? := stC?.map (fun st => runStep st t2 (.openStream .bidi))
  let cO? := stateOf? cOpenRes?
  let cWriteRes? := cO?.map (fun st => runStep st t2 (.writeStream sid0 ab false))
  let cW? := stateOf? cWriteRes?
  let cRecvRes? := receiveFromServer? stC? 0 [.stream sid1.toVarint off0 false pq]
  let cRecv? := stateOf? cRecvRes?
  let cAcceptRes? := cRecv?.map (fun st => runStep st t2 .acceptStream)
  let cAcc? := stateOf? cAcceptRes?
  let cReadRes? := cAcc?.map (fun st => runStep st t2 (.readStream sid1 1))
  let cRead? := stateOf? cReadRes?
  let cAvailableRelation? :=
    match cRead? with
    | some st =>
        some (State.streamDataAvailable st sid1 ==
          ((st.streams.findEntry sid1).map (fun e =>
            (StreamTable.contiguousBytes e.recv).drop e.readOffset)).getD [])
    | none => none
  [ checkEq "fixture/server-established" (some true)
      (stS?.map (fun st => st.status == .established && st.handshakeConfirmed))
  , checkEq "fixture/server-tp-applied" (some true) (serverTpApplied? stS?)
  , checkEq "fixture/server-tp-values" (some true)
      (stS?.map (fun st =>
        st.streams.sendFlow.maxData == 30
          && st.streams.localBidi.maxStreams == 2 && st.streams.localUni.maxStreams == 1
          && st.streams.recvFlow.maxData == 40
          && st.streams.localBidiLocalLimit == 12
          && st.streams.localBidiRemoteLimit == 16 && st.streams.localUniLimit == 10))
  , checkEq "fixture/client-tp-applied" (some true) (clientTpApplied? stC?)
  , checkEq "fixture/client-tp-values" (some true)
      (stC?.map (fun st =>
        st.streams.sendFlow.maxData == 30
          && st.streams.localBidi.maxStreams == 2 && st.streams.localUni.maxStreams == 1
          && st.streams.recvFlow.maxData == 40
          && st.streams.localBidiLocalLimit == 12
          && st.streams.localBidiRemoteLimit == 16 && st.streams.localUniLimit == 10))
  , checkEq "fixture/client-state-well-formed" (some true)
      (stC?.map (fun st => decide (State.WellFormed st)))
  , checkEq "fixture/client-stream-table-well-formed" (some true)
      (stC?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "open/action" (some [Action.streamAccepted sid1]) (actionsOf? openRes?)
  , checkEq "open/has-stream" (some true)
      (stO?.map (fun st =>
        StreamTable.hasStream st.streams sid1
          && (StreamTable.hasStream st.streams sid1
            == st.streams.entries.any (fun e => e.id == sid1))))
  , checkEq "open/pre-absent" (some false)
      (stS?.map (fun st => StreamTable.hasStream st.streams sid1))
  , checkEq "open/send-stream-match" (some true) sendMatch?
  , checkEq "open/entry-fields" (some true) entryOpenOk?
  , checkEq "open/local-space-bidi" (some true)
      (stO?.map (fun st =>
        StreamTable.localSpace st.streams .bidi == st.streams.localBidi
          && st.streams.localBidi.nextIndex == 1 && st.streams.localBidi.maxStreams == 2))
  , checkEq "open/observation-helpers" (some true)
      (stO?.map (fun st =>
        State.streamDataAvailable st sid1 == []
          && State.acceptedStreams st == st.streams.acceptQueue
          && st.streams.acceptQueue == []
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "accept/empty-noop" (some true) (acceptNoop? stS? acceptEmptyRes?)
  , checkEq "accept/empty-helpers-stable" (some true)
      (stS?.map (fun st =>
        StreamTable.localSpace st.streams .bidi == st.streams.localBidi
          && State.acceptedStreams st == st.streams.acceptQueue
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "write/ok" (some true) (writeRes?.map okFlag)
  , checkEq "write/actions-single" (some true) (singleSendOk? writeRes?)
  , checkEq "write/entry-fields" (some true) writeEntryOk?
  , checkEq "write/send-stream-field" (some true)
      (stW?.map (fun st =>
        match StreamTable.sendStream st.streams sid1 with
        | some s => s.state == .send && s.nextOffset == 2 && s.maxData == 10
            && s.finalSize == none && s.resetCode == none
        | none => false))
  , checkEq "write/send-flow-relations" (some true)
      (stW?.map (fun st =>
        st.streams.sendFlow.highest sid1 == 2
          && st.streams.sendFlow.total == 2
          && st.streams.sendFlow.total ≤ st.streams.sendFlow.maxData
          && st.streams.sendFlow.maxData == 30
          && decide st.streams.sendFlow.WellFormed))
  , checkEq "write/observation-helpers" (some true)
      (stW?.map (fun st =>
        State.streamDataAvailable st sid1 == []
          && State.acceptedStreams st == st.streams.acceptQueue
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "write/over-refused" (some true)
      (refuseResult? overRes? (.stream .flowControlExceeded))
  , checkEq "write/over-source-unchanged" (some true)
      (stW?.map (fun st =>
        (StreamTable.sendStream st.streams sid1).map (fun s => s.nextOffset) == some 2
          && st.streams.sendFlow.highest sid1 == 2
          && st.streams.sendFlow.total == 2
          && (st.streams.findEntry sid1).map (fun e => e.readOffset) == some 0))
  , checkEq "write/control-ok" (some true) (underRes?.map okFlag)
  , checkEq "write/control-offset" (some 10)
      (sendField? stUnder? sid1 (fun s => s.nextOffset))
  , checkEq "write/control-highest" (some 10)
      (stUnder?.map (fun st => st.streams.sendFlow.highest sid1))
  , checkEq "write/control-total" (some 10)
      (stUnder?.map (fun st => st.streams.sendFlow.total))
  , checkEq "write/control-relations" (some true)
      (stUnder?.map (fun st =>
        st.streams.sendFlow.highest sid1 == 10
          && st.streams.sendFlow.total == 10
          && st.streams.sendFlow.total ≤ st.streams.sendFlow.maxData
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "finish/ok" (some true) (finish5Res?.map okFlag)
  , checkEq "finish/send-fields" (some true)
      (stF5?.map (fun st =>
        match StreamTable.sendStream st.streams sid5 with
        | some s => s.state == .sent && s.nextOffset == 2 && s.maxData == 10
            && s.finalSize == some 2 && s.resetCode == none
        | none => false))
  , checkEq "finish/flow-relations" (some true)
      (stF5?.map (fun st =>
        st.streams.sendFlow.highest sid5 == 2 && st.streams.sendFlow.total == 2
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "reset/ok" (some true) (reset5Res?.map okFlag)
  , checkEq "reset/send-fields" (some true)
      (stR5?.map (fun st =>
        match StreamTable.sendStream st.streams sid5 with
        | some s => s.state == .reset && s.nextOffset == 2 && s.finalSize == some 2
            && s.resetCode == some (v 7 (by decide))
        | none => false))
  , checkEq "reset/entry-receive-code-none" (some (none : Option Varint))
      (entryField? stR5? sid5 (fun e => e.resetCode))
  , checkEq "reset/flow-relations" (some true)
      (stR5?.map (fun st =>
        st.streams.sendFlow.highest sid5 == 2 && st.streams.sendFlow.total == 2
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "stop/ok" (some true) (stop5Res?.map okFlag)
  , checkEq "stop/code" (some (some (v 9 (by decide))))
      (entryField? stStop5? sid5 (fun e => e.stopSendingCode))
  , checkEq "stop/send-unchanged" (some true)
      (match stR5?, stStop5? with
       | some pre, some post =>
           some (post.streams.sendStream sid5 == pre.streams.sendStream sid5)
       | _, _ => none)
  , checkEq "stop/flow-relations" (some true)
      (stStop5?.map (fun st =>
        st.streams.sendFlow.highest sid5 == 2 && st.streams.sendFlow.total == 2
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "peer-recv/ok" (some true) (recvRes?.map okFlag)
  , checkEq "peer-recv/entry-fields" (some true)
      (stRecv?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.accepted == false && e.readOffset == 0
            && e.recv.stream.state == .recv && e.recv.stream.highestOffset == 2
            && e.recv.stream.finalSize == none
            && e.recv.stream.maxData == 16 && e.recv.stream.resetCode == none
            && e.recv.contiguous == 2
            && StreamTable.contiguousBytes e.recv == pq) == some true))
  , checkEq "peer-recv/helpers" (some true)
      (stRecv?.map (fun st =>
        StreamTable.hasStream st.streams sid0
          && StreamTable.sendStream st.streams sid0 ==
              ((st.streams.findEntry sid0).bind (fun e => e.send))
          && (StreamTable.sendStream st.streams sid0).map (fun s => s.maxData) == some 9
          && State.streamDataAvailable st sid0 == pq
          && State.acceptedStreams st == [sid0]
          && st.streams.acceptQueue == [sid0]
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "accept/queued-action" (some [Action.streamAccepted sid0])
      (actionsOf? acceptRes?)
  , checkEq "accept/queued-state" (some true)
      (stAcc?.map (fun st =>
        st.streams.acceptQueue == []
          && State.acceptedStreams st == []
          && (st.streams.findEntry sid0).map (fun e =>
              e.accepted && e.readOffset == 0 && e.recv.contiguous == 2
                && e.recv.stream.highestOffset == 2) == some true
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/ok" (some true) (readRes?.map okFlag)
  , checkEq "read/actions-count" (some true)
      (actionCountOk? (actionsOf? readRes?) 2)
  , checkEq "read/data" (some true)
      (firstStreamDataOk? (actionsOf? readRes?) sid0 pP false)
  , checkEq "read/read-offset" (some 1)
      (entryField? stRead? sid0 (fun e => e.readOffset))
  , checkEq "read/stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stAcc? sid0) (recvStreamLimit? stRead? sid0) 1)
  , checkEq "read/conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stAcc?) (connRecvLimit? stRead?) 1)
  , checkEq "read/available" (some pQ)
      (stRead?.map (fun st => State.streamDataAvailable st sid0))
  , checkEq "read/available-relation" (some true) dataAvailableRelation?
  , checkEq "read/helpers" (some true)
      (stRead?.map (fun st =>
        State.acceptedStreams st == st.streams.acceptQueue
          && State.streamDataAvailable st sid0 == pQ
          && (st.streams.findEntry sid0).map (fun e =>
              e.accepted && StreamTable.contiguousBytes e.recv == pq) == some true
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "client/open-ok" (some true) (cOpenRes?.map okFlag)
  , checkEq "client/open-fields" (some true)
      (cO?.map (fun st =>
        StreamTable.hasStream st.streams sid0
          && StreamTable.localSpace st.streams .bidi == st.streams.localBidi
          && st.streams.localBidi.nextIndex == 1 && st.streams.localBidi.maxStreams == 2
          && (st.streams.findEntry sid0).map (fun e =>
              e.kind == .bidi && e.initiator == .client && e.accepted
                && e.recv.stream.maxData == 12) == some true
          && (StreamTable.sendStream st.streams sid0).map (fun s =>
              s.state == .ready && s.nextOffset == 0 && s.maxData == 10) == some true
          && State.acceptedStreams st == [] && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "client/write-ok" (some true) (cWriteRes?.map okFlag)
  , checkEq "client/write-fields" (some true)
      (cW?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          (match e.send with
            | some s => s.state == .send && s.nextOffset == 2 && s.maxData == 10
                && s.finalSize == none && s.resetCode == none
            | none => false)
            && e.readOffset == 0) == some true
          && st.streams.sendFlow.highest sid0 == 2 && st.streams.sendFlow.total == 2
          && st.streams.sendFlow.total ≤ st.streams.sendFlow.maxData
          && State.streamDataAvailable st sid0 == []
          && State.acceptedStreams st == st.streams.acceptQueue
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)
          && decide (State.WellFormed st)))
  , checkEq "client/recv-ok" (some true) (cRecvRes?.map okFlag)
  , checkEq "client/recv-fields" (some true)
      (cRecv?.map (fun st =>
        (st.streams.findEntry sid1).map (fun e =>
          e.accepted == false && e.readOffset == 0
            && e.kind == .bidi && e.initiator == .server
            && e.recv.stream.highestOffset == 2 && e.recv.contiguous == 2
            && e.recv.stream.maxData == 16
            && StreamTable.contiguousBytes e.recv == pq) == some true
          && State.streamDataAvailable st sid1 == pq
          && State.acceptedStreams st == [sid1]
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)
          && decide (State.WellFormed st)))
  , checkEq "client/accept-action" (some [Action.streamAccepted sid1])
      (actionsOf? cAcceptRes?)
  , checkEq "client/accept-fields" (some true)
      (cAcc?.map (fun st =>
        st.streams.acceptQueue == []
          && (st.streams.findEntry sid1).map (fun e => e.accepted) == some true
          && State.acceptedStreams st == []
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)
          && decide (State.WellFormed st)))
  , checkEq "client/read-ok" (some true) (cReadRes?.map okFlag)
  , checkEq "client/read-actions-count" (some true)
      (actionCountOk? (actionsOf? cReadRes?) 2)
  , checkEq "client/read-data" (some true)
      (firstStreamDataOk? (actionsOf? cReadRes?) sid1 pP false)
  , checkEq "client/read-offset" (some 1)
      (entryField? cRead? sid1 (fun e => e.readOffset))
  , checkEq "client/read-limits-relation" (some true)
      (match recvStreamLimit? cAcc? sid1, recvStreamLimit? cRead? sid1,
          connRecvLimit? cAcc?, connRecvLimit? cRead? with
       | some a, some b, some c, some d =>
           some (b == a + 1 && d == c + 1)
       | _, _, _, _ => none)
  , checkEq "client/read-available" (some pQ)
      (cRead?.map (fun st => State.streamDataAvailable st sid1))
  , checkEq "client/read-available-relation" (some true) cAvailableRelation?
  , checkEq "client/read-fields" (some true)
      (cRead?.map (fun st =>
        State.acceptedStreams st == st.streams.acceptQueue
          && State.streamTable st == st.streams
          && decide (StreamTable.WellFormed st.streams)
          && decide (State.WellFormed st)))
  ]

private def streamFrameRoundtripCases : List CheckCase :=
  let stS? := stServer?
  let stC? := stClient?
  let openRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO? := stateOf? openRes?
  let write1Res? := stO?.map (fun st => runStep st t2 (.writeStream sid1 abcd false))
  let stW1? := stateOf? write1Res?
  let write1HeaderOk? :=
    match stO?, datagramAt? (actionsOf? write1Res?) 0 with
    | some pre, some bytes =>
        match shortParsed? (some appKeysServer) pre.activeDcid
            pre.applicationSpace.nextPacketNumber (some bytes) with
        | some p =>
            some (p.fullPn == pre.applicationSpace.nextPacketNumber
              && p.header.dcid == pre.activeDcid
              && p.header.spin == false && p.header.keyPhase == false)
        | none => some false
    | _, _ => none
  let write1PnRel? :=
    match stO?, stW1? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let write2Res? := stW1?.map (fun st => runStep st t2 (.writeStream sid1 efg false))
  let stW2? := stateOf? write2Res?
  let write2PnRel? :=
    match stW1?, stW2? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let open2Res? := stO?.map (fun st => runStep st t2 (.openStream .bidi))
  let stO2? := stateOf? open2Res?
  let write5Res? := stO2?.map (fun st => runStep st t2 (.writeStream sid5 pq false))
  let stW5? := stateOf? write5Res?
  let finishRes? := stW5?.map (fun st => runStep st t2 (.finishStream sid5))
  let stFin? := stateOf? finishRes?
  let finishPnRel? :=
    match stW5?, stFin? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let resetRes? := stW1?.map (fun st => runStep st t2 (.resetStream sid1 (v 7 (by decide))))
  let stReset? := stateOf? resetRes?
  let resetFrameCheck? :=
    match stW1?, datagramAt? (actionsOf? resetRes?) 0 with
    | some pre, some bytes =>
        let preOffset := match pre.streams.sendStream sid1 with
          | some s => s.nextOffset
          | none => 0
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.resetStream sid1.toVarint (v 7 (by decide)) (vn preOffset)] (some bytes)
    | _, _ => none
  let resetFinalRel? :=
    match stW1?, stReset? with
    | some pre, some post =>
        let preOffset := match pre.streams.sendStream sid1 with
          | some s => s.nextOffset
          | none => 0
        some (match post.streams.sendStream sid1 with
          | some s => s.finalSize == some preOffset
          | none => false)
    | _, _ => none
  let resetPnRel? :=
    match stW1?, stReset? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let stopRes? := stO?.map (fun st => runStep st t2 (.stopSending sid1 (v 9 (by decide))))
  let stStop? := stateOf? stopRes?
  let stopFrameCheck? :=
    match stO?, datagramAt? (actionsOf? stopRes?) 0 with
    | some pre, some bytes =>
        shortDatagramCheck? (some appKeysServer) pre.activeDcid
          pre.applicationSpace.nextPacketNumber
          [.stopSending sid1.toVarint (v 9 (by decide))] (some bytes)
    | _, _ => none
  let stopPnRel? :=
    match stO?, stStop? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let rxDataRes? := receiveFromClient? stS? 0 [.stream sid0.toVarint off0 false abcd]
  let stRx? := stateOf? rxDataRes?
  let readRes? := stRx?.map (fun st => runStep st t2 (.readStream sid0 4))
  let stRead? := stateOf? readRes?
  let readCreditOk? := creditDatagramCheck? stRx? stRead? readRes? sid0 abcd.length
    (some appKeysServer) clientScid
  let readPnRel? :=
    match stRx?, stRead? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let cOpenRes? := stC?.map (fun st => runStep st t2 (.openStream .bidi))
  let cO? := stateOf? cOpenRes?
  let cWriteRes? := cO?.map (fun st => runStep st t2 (.writeStream sid0 ab false))
  let cW? := stateOf? cWriteRes?
  let cWriteFrameOk? :=
    match cO?, datagramAt? (actionsOf? cWriteRes?) 0 with
    | some pre, some bytes =>
        shortDatagramCheck? (some appKeysClient) serverScid
          pre.applicationSpace.nextPacketNumber
          [.stream sid0.toVarint off0 false ab] (some bytes)
    | _, _ => none
  let cWritePnRel? :=
    match cO?, cW? with
    | some pre, some post =>
        some (post.applicationSpace.nextPacketNumber ==
          pre.applicationSpace.nextPacketNumber + 1)
    | _, _ => none
  let inFrames : List Frame :=
    [.maxData (v 45 (by decide)), .maxStreamData sid1.toVarint (v 20 (by decide))]
  let inRes? := receiveFromClient? stO? 0 inFrames
  let stIn? := stateOf? inRes?
  let inAckOk? :=
    match stO?, stIn?, actionsOf? inRes? with
    | some pre, some post, some acts =>
        ackDatagramBytesOk? (some post) (datagramAt? (some acts) 0)
          (some appKeysServer) pre.applicationSpace.nextPacketNumber
          pre.activeDcid t2
    | _, _, _ => none
  let streamFrame : Frame := .stream sid0.toVarint off0 false ab
  let rxStreamRes? := receiveFromClient? stS? 0 [streamFrame]
  let stRxStream? := stateOf? rxStreamRes?
  let resetRxFrame : Frame :=
    .resetStream sid0.toVarint (v 3 (by decide)) (v 2 (by decide))
  let rxResetRes? := receiveFromClient? stS? 0 [resetRxFrame]
  let stRxReset? := stateOf? rxResetRes?
  let maxStreamsRes? := receiveFromClient? stS? 0 [.maxStreams true (v 4 (by decide))]
  let stMaxStreams? := stateOf? maxStreamsRes?
  let codecFrames : List Frame :=
    [ .stream sid0.toVarint off0 false ab
    , .resetStream sid0.toVarint (v 3 (by decide)) (v 2 (by decide))
    , .stopSending sid1.toVarint (v 9 (by decide))
    , .maxStreamData sid1.toVarint (v 20 (by decide))
    , .maxData (v 45 (by decide))
    , .maxStreams true (v 4 (by decide))
    , .maxStreams false (v 1 (by decide))
    , .dataBlocked (v 99 (by decide))
    , .streamDataBlocked sid1.toVarint (v 99 (by decide))
    , .streamsBlocked true off0 ]
  let maxDataDecRes? := receiveFromClient? stS? 0 [.maxData (v 29 (by decide))]
  let stMdDec? := stateOf? maxDataDecRes?
  let maxDataEqRes? := receiveFromClient? stS? 0 [.maxData (v 30 (by decide))]
  let stMdEq? := stateOf? maxDataEqRes?
  let maxStreamDataDecRes? := receiveFromClient? stO? 0
    [.maxStreamData sid1.toVarint (v 9 (by decide))]
  let stMsDec? := stateOf? maxStreamDataDecRes?
  let maxStreamDataEqRes? := receiveFromClient? stO? 0
    [.maxStreamData sid1.toVarint (v 10 (by decide))]
  let stMsEq? := stateOf? maxStreamDataEqRes?
  let peerUniStreamRes? := receiveFromClient? stS? 0
    [.stream sid2.toVarint off0 false uByte]
  let stPeerUni? := stateOf? peerUniStreamRes?
  let maxStreamDataNoSendRes? := receiveFromClient? stPeerUni? 1
    [.maxStreamData sid2.toVarint (v 5 (by decide))]
  let streamOverRes? := receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 false bytes17]
  let maxStreamDataAbsentRes? := receiveFromClient? stS? 0
    [.maxStreamData sid5.toVarint (v 20 (by decide))]
  let finFirstRes? := receiveFromClient? stS? 0
    [.stream sid0.toVarint off0 true ab]
  let stFinFirst? := stateOf? finFirstRes?
  let finMismatchRes? := receiveFromClient? stFinFirst? 1
    [.stream sid0.toVarint (v 3 (by decide)) false pC]
  let overlapRes? := receiveFromClient? stFinFirst? 1
    [.stream sid0.toVarint (v 1 (by decide)) false pB]
  let stOverlap? := stateOf? overlapRes?
  [ checkEq "write/ok" (some true) (write1Res?.map okFlag)
  , checkEq "write/actions-single" (some true) (singleSendOk? write1Res?)
  , checkEq "write/frame-binds-offset-data" (some true)
      (writeStepCheck? stO? write1Res? sid1 abcd false)
  , checkEq "write/header-and-pn" (some true) write1HeaderOk?
  , checkEq "write/pre-pn" (some 1)
      (stO?.map (fun st => st.applicationSpace.nextPacketNumber))
  , checkEq "write/post-pn-relation" (some true) write1PnRel?
  , checkEq "write/dcid-peer-active" (some clientScid)
      (stO?.map (fun st => st.activeDcid))
  , checkEq "write/offset-relation" (some true)
      (nextOffsetRelation? stO? stW1? sid1 abcd.length)
  , checkEq "write/state" (some (SendState.send, 4, none, none))
      (sendField? stW1? sid1 (fun s => (s.state, s.nextOffset, s.finalSize, s.resetCode)))
  , checkEq "write/entry-unchanged" (some true)
      (stW1?.map (fun st =>
        (st.streams.findEntry sid1).map (fun e =>
          e.readOffset == 0 && e.accepted && e.recv.contiguous == 0) == some true))
  , checkEq "write/second-ok" (some true) (write2Res?.map okFlag)
  , checkEq "write/second-frame" (some true)
      (writeStepCheck? stW1? write2Res? sid1 efg false)
  , checkEq "write/second-pn-relation" (some true) write2PnRel?
  , checkEq "write/second-offset-relation" (some true)
      (nextOffsetRelation? stW1? stW2? sid1 efg.length)
  , checkEq "write/second-next-offset" (some 7)
      (sendField? stW2? sid1 (fun s => s.nextOffset))
  , checkEq "finish/ok" (some true) (finishRes?.map okFlag)
  , checkEq "finish/actions-single" (some true) (singleSendOk? finishRes?)
  , checkEq "finish/frame-binds-offset-fin" (some true)
      (writeStepCheck? stW5? finishRes? sid5 [] true)
  , checkEq "finish/pn-relation" (some true) finishPnRel?
  , checkEq "finish/state" (some (SendState.sent, 2, some 2, none))
      (sendField? stFin? sid5 (fun s => (s.state, s.nextOffset, s.finalSize, s.resetCode)))
  , checkEq "reset/ok" (some true) (resetRes?.map okFlag)
  , checkEq "reset/actions-single" (some true) (singleSendOk? resetRes?)
  , checkEq "reset/frame-binds-code-final" (some true) resetFrameCheck?
  , checkEq "reset/final-size-relation" (some true) resetFinalRel?
  , checkEq "reset/pn-relation" (some true) resetPnRel?
  , checkEq "reset/state" (some (SendState.reset, some 4, some (v 7 (by decide))))
      (sendField? stReset? sid1 (fun s => (s.state, s.finalSize, s.resetCode)))
  , checkEq "stop/ok" (some true) (stopRes?.map okFlag)
  , checkEq "stop/actions-single" (some true) (singleSendOk? stopRes?)
  , checkEq "stop/frame-binds-code" (some true) stopFrameCheck?
  , checkEq "stop/pn-relation" (some true) stopPnRel?
  , checkEq "stop/code" (some (some (v 9 (by decide))))
      (entryField? stStop? sid1 (fun e => e.stopSendingCode))
  , checkEq "stop/send-unchanged" (some true)
      (match stO?, stStop? with
       | some pre, some post =>
           some (post.streams.sendStream sid1 == pre.streams.sendStream sid1)
       | _, _ => none)
  , checkEq "read/ok" (some true) (readRes?.map okFlag)
  , checkEq "read/actions-count" (some true)
      (actionCountOk? (actionsOf? readRes?) 2)
  , checkEq "read/data" (some true)
      (firstStreamDataOk? (actionsOf? readRes?) sid0 abcd false)
  , checkEq "read/credit-frames-order" (some true) readCreditOk?
  , checkEq "read/pn-relation" (some true) readPnRel?
  , checkEq "read/pre-active-dcid" (some clientScid)
      (stRx?.map (fun st => st.activeDcid))
  , checkEq "read/stream-limit-relation" (some true)
      (limitIncreaseOk? (recvStreamLimit? stRx? sid0) (recvStreamLimit? stRead? sid0)
        abcd.length)
  , checkEq "read/conn-limit-relation" (some true)
      (limitIncreaseOk? (connRecvLimit? stRx?) (connRecvLimit? stRead?) abcd.length)
  , checkEq "read/read-offset" (some 4)
      (entryField? stRead? sid0 (fun e => e.readOffset))
  , checkEq "read/well-formed" (some true)
      (stRead?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "client/write-ok" (some true) (cWriteRes?.map okFlag)
  , checkEq "client/write-frame" (some true) cWriteFrameOk?
  , checkEq "client/write-pn-relation" (some true) cWritePnRel?
  , checkEq "client/dcid-peer-active" (some serverScid)
      (cO?.map (fun st => st.activeDcid))
  , checkEq "client/write-offset" (some 2)
      (sendField? cW? sid0 (fun s => s.nextOffset))
  , checkEq "client/well-formed" (some true)
      (cW?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "codec/roundtrip-control" true (frameRoundtripOk codecFrames)
  , checkEq "incoming/max-updates-ok" (some true) (inRes?.map okFlag)
  , checkEq "incoming/max-updates-actions" (some true) (singleSendOk? inRes?)
  , checkEq "incoming/max-updates-ack" (some true) inAckOk?
  , checkEq "incoming/max-updates-limits" (some true)
      (stIn?.map (fun st =>
        st.streams.sendFlow.maxData == 45
          && (StreamTable.sendStream st.streams sid1).map (fun s => s.maxData)
              == some 20
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "incoming/stream-frame-roundtrip" (some true)
      (some (frameRoundtripOk [streamFrame]))
  , checkEq "incoming/stream-ok" (some true) (rxStreamRes?.map okFlag)
  , checkEq "incoming/stream-state" (some true)
      (stRxStream?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.recv.contiguous == 2 && StreamTable.contiguousBytes e.recv == ab
            && e.recv.stream.highestOffset == 2) == some true
          && State.streamDataAvailable st sid0 == ab
          && st.streams.recvFlow.highest sid0 == 2
          && st.streams.recvFlow.total == 2
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "incoming/reset-frame-roundtrip" (some true)
      (some (frameRoundtripOk [resetRxFrame]))
  , checkEq "incoming/reset-ok" (some true) (rxResetRes?.map okFlag)
  , checkEq "incoming/reset-state" (some true)
      (stRxReset?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.recv.stream.state == .reset && e.recv.stream.finalSize == some 2
            && e.finalSize == some 2
            && e.resetCode == some (v 3 (by decide))) == some true
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "incoming/reset-action" (some true)
      (firstStreamResetOk? (actionsOf? rxResetRes?) sid0 (v 3 (by decide)))
  , checkEq "incoming/max-streams-ok" (some true) (maxStreamsRes?.map okFlag)
  , checkEq "incoming/max-streams-state" (some true)
      (stMaxStreams?.map (fun st =>
        st.streams.localBidi.maxStreams == 4 && st.streams.localUni.maxStreams == 1
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "paired/max-data-decrease-ok" (some true) (maxDataDecRes?.map okFlag)
  , checkEq "paired/max-data-decrease-unchanged" (some true)
      (ignoredFlowOk? stS? maxDataDecRes?)
  , checkEq "paired/max-data-decrease-ack" (some true)
      (ackDatagramIndexOk? stS? stMdDec? maxDataDecRes? 0)
  , checkEq "paired/max-data-source-unchanged" (some true)
      (stS?.map (fun st => st.streams.sendFlow.maxData == 30
        && decide (StreamTable.WellFormed st.streams)))
  , checkEq "paired/max-data-equal-ok" (some true) (maxDataEqRes?.map okFlag)
  , checkEq "paired/max-data-equal-unchanged" (some true)
      (ignoredFlowOk? stS? maxDataEqRes?)
  , checkEq "paired/max-data-equal-ack" (some true)
      (ackDatagramIndexOk? stS? stMdEq? maxDataEqRes? 0)
  , checkEq "paired/max-stream-data-decrease-ok" (some true)
      (maxStreamDataDecRes?.map okFlag)
  , checkEq "paired/max-stream-data-decrease-unchanged" (some true)
      (ignoredFlowOk? stO? maxStreamDataDecRes?)
  , checkEq "paired/max-stream-data-decrease-ack" (some true)
      (ackDatagramIndexOk? stO? stMsDec? maxStreamDataDecRes? 0)
  , checkEq "paired/max-stream-data-source-unchanged" (some true)
      (stO?.map (fun st =>
        (StreamTable.sendStream st.streams sid1).map (fun s => s.maxData) == some 10))
  , checkEq "paired/max-stream-data-equal-ok" (some true)
      (maxStreamDataEqRes?.map okFlag)
  , checkEq "paired/max-stream-data-equal-unchanged" (some true)
      (ignoredFlowOk? stO? maxStreamDataEqRes?)
  , checkEq "paired/max-stream-data-equal-ack" (some true)
      (ackDatagramIndexOk? stO? stMsEq? maxStreamDataEqRes? 0)
  , checkEq "paired/stream-over-limit-refused" (some true)
      (refuseResult? streamOverRes? (.stream .flowControlExceeded))
  , checkEq "paired/max-stream-data-absent-refused" (some true)
      (refuseResult? maxStreamDataAbsentRes? (.stream .invalidTransition))
  , checkEq "paired/max-stream-data-no-send-refused" (some true)
      (refuseResult? maxStreamDataNoSendRes? (.stream .invalidTransition))
  , checkEq "paired/fin-first-ok" (some true) (finFirstRes?.map okFlag)
  , checkEq "paired/fin-mismatch-refused" (some true)
      (refuseResult? finMismatchRes? (.stream .finalSizeMismatch))
  , checkEq "paired/overlap-ok" (some true) (overlapRes?.map okFlag)
  , checkEq "paired/overlap-state" (some true)
      (stOverlap?.map (fun st =>
        (st.streams.findEntry sid0).map (fun e =>
          e.finalSize == some 2 && e.recv.stream.highestOffset == 2
            && e.recv.stream.finalSize == some 2
            && StreamTable.contiguousBytes e.recv == ab) == some true
          && decide (StreamTable.WellFormed st.streams)))
  ]

private def streamCreditAccountingCases : List CheckCase :=
  let stS? := stServer?
  let stC? := stClient?
  let openBidiRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let openUniRes? := stS?.map (fun st => runStep st t2 (.openStream .uni))
  let ob1Res? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let sO1? := stateOf? ob1Res?
  let ob2Res? := sO1?.map (fun st => runStep st t2 (.openStream .bidi))
  let sO2? := stateOf? ob2Res?
  let ob3Res? := sO2?.map (fun st => runStep st t2 (.openStream .uni))
  let sO3? := stateOf? ob3Res?
  let w1Res? := sO3?.map (fun st => runStep st t2 (.writeStream sid1 abc false))
  let sM1? := stateOf? w1Res?
  let w2Res? := sM1?.map (fun st => runStep st t2 (.writeStream sid5 de false))
  let sM2? := stateOf? w2Res?
  let w3Res? := sM2?.map (fun st => runStep st t2 (.writeStream sid1 fg false))
  let sM3? := stateOf? w3Res?
  let w4Res? := sM3?.map (fun st => runStep st t2 (.writeStream sid3 hByte false))
  let sM4? := stateOf? w4Res?
  let rx1Res? := receiveFromClient? stS? 0 [.stream sid0.toVarint off0 false abcd]
  let sR1? := stateOf? rx1Res?
  let rx2Res? := receiveFromClient? sR1? 1 [.stream sid4.toVarint off0 false de]
  let sR2? := stateOf? rx2Res?
  let readRes? := sR2?.map (fun st => runStep st t2 (.readStream sid0 3))
  let sRd? := stateOf? readRes?
  let readCreditOk? := creditDatagramCheck? sR2? sRd? readRes? sid0 abc.length
    (some appKeysServer) clientScid
  let lowFirstRes? := receiveFromClient? serverLowRecv? 0
    [.stream sid0.toVarint off0 false abc]
  let sL1? := stateOf? lowFirstRes?
  let lowOverRes? := receiveFromClient? sL1? 1
    [.stream sid4.toVarint off0 false defBytes]
  let lowOkRes? := receiveFromClient? sL1? 1 [.stream sid4.toVarint off0 false de]
  let sL2? := stateOf? lowOkRes?
  let wOpenRes? := stS?.map (fun st => runStep st t2 (.openStream .bidi))
  let wO? := stateOf? wOpenRes?
  let w4Res? := wO?.map (fun st => runStep st t2 (.writeStream sid1 abcd false))
  let wW? := stateOf? w4Res?
  let w7Res? := wW?.map (fun st => runStep st t2 (.writeStream sid1 sevenBytes false))
  let w6Res? := wW?.map (fun st => runStep st t2 (.writeStream sid1 sixBytes false))
  let wW6? := stateOf? w6Res?
  let mdDecRes? := receiveFromClient? stS? 0 [.maxData (v 29 (by decide))]
  let mdEqRes? := receiveFromClient? stS? 0 [.maxData (v 30 (by decide))]
  let sEq? := stateOf? mdEqRes?
  let msDecRes? := receiveFromClient? wO? 0
    [.maxStreamData sid1.toVarint (v 9 (by decide))]
  let msIncRes? := receiveFromClient? wO? 0
    [.maxStreamData sid1.toVarint (v 20 (by decide))]
  let sMs? := stateOf? msIncRes?
  let mstBidiRes? := receiveFromClient? stS? 0 [.maxStreams true (v 4 (by decide))]
  let sMst? := stateOf? mstBidiRes?
  let mstDecRes? := receiveFromClient? sMst? 1 [.maxStreams true (v 2 (by decide))]
  let sMdDec? := stateOf? mdDecRes?
  let sMsDec? := stateOf? msDecRes?
  let msEqRes? := receiveFromClient? wO? 0
    [.maxStreamData sid1.toVarint (v 10 (by decide))]
  let sMsEq? := stateOf? msEqRes?
  let sMstDec? := stateOf? mstDecRes?
  let mstBidiEqRes? := receiveFromClient? sMst? 1
    [.maxStreams true (v 4 (by decide))]
  let sMstEq? := stateOf? mstBidiEqRes?
  let mstUniRes? := receiveFromClient? stS? 0 [.maxStreams false (v 2 (by decide))]
  let sMstU? := stateOf? mstUniRes?
  let mstUniDecRes? := receiveFromClient? sMstU? 1
    [.maxStreams false (v 1 (by decide))]
  let sMstUDec? := stateOf? mstUniDecRes?
  let mstUniEqRes? := receiveFromClient? sMstU? 1
    [.maxStreams false (v 2 (by decide))]
  let sMstUEq? := stateOf? mstUniEqRes?
  let peerUniRes? := receiveFromClient? stS? 0
    [.stream sid2.toVarint off0 false pq]
  let sPeerUni? := stateOf? peerUniRes?
  let msNoSendRes? := receiveFromClient? sPeerUni? 1
    [.maxStreamData sid2.toVarint (v 5 (by decide))]
  let lowO1Res? := serverLowConn?.map (fun st => runStep st t2 (.openStream .bidi))
  let lO1? := stateOf? lowO1Res?
  let lowO2Res? := lO1?.map (fun st => runStep st t2 (.openStream .bidi))
  let lO2? := stateOf? lowO2Res?
  let lowW1Res? := lO2?.map (fun st => runStep st t2 (.writeStream sid1 ab false))
  let lW1? := stateOf? lowW1Res?
  let lowRefRes? := lW1?.map (fun st => runStep st t2 (.writeStream sid5 cd false))
  let lowRaiseRes? := receiveFromClient? lW1? 0 [.maxData (v 10 (by decide))]
  let lMD? := stateOf? lowRaiseRes?
  let lowW2Res? := lMD?.map (fun st => runStep st t2 (.writeStream sid5 cd false))
  let lW2? := stateOf? lowW2Res?
  let cOpenRes? := stC?.map (fun st => runStep st t2 (.openStream .bidi))
  let cO? := stateOf? cOpenRes?
  let cWriteRes? := cO?.map (fun st => runStep st t2 (.writeStream sid0 ab false))
  let cW? := stateOf? cWriteRes?
  let cRxRes? := receiveFromServer? stC? 0 [.stream sid1.toVarint off0 false pq]
  let cRx? := stateOf? cRxRes?
  let cReadRes? := cRx?.map (fun st => runStep st t2 (.readStream sid1 1))
  let cRd? := stateOf? cReadRes?
  let cReadCreditOk? := creditDatagramCheck? cRx? cRd? cReadRes? sid1 pP.length
    (some appKeysClient) serverScid
  [ checkEq "server/tp-applied" (some true) (serverTpApplied? stS?)
  , checkEq "server/tp-exact-values" (some true)
      (stS?.map (fun st =>
        st.streams.sendFlow.maxData == 30
          && st.streams.localBidi.maxStreams == 2 && st.streams.localUni.maxStreams == 1
          && st.streams.recvFlow.maxData == 40
          && st.streams.localBidiLocalLimit == 12
          && st.streams.localBidiRemoteLimit == 16 && st.streams.localUniLimit == 10))
  , checkEq "server/initial-accounting" (some true) (sendAccountingOk? stS?)
  , checkEq "server/initial-recv-accounting" (some true) (recvAccountingOk? stS?)
  , checkEq "server/initial-well-formed" (some true)
      (stS?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "client/tp-applied" (some true) (clientTpApplied? stC?)
  , checkEq "client/initial-accounting" (some true) (sendAccountingOk? stC?)
  , checkEq "client/initial-recv-accounting" (some true) (recvAccountingOk? stC?)
  , checkEq "client/state-well-formed" (some true)
      (stC?.map (fun st => decide (State.WellFormed st)))
  , checkEq "allocate/bidi-matches" (some true)
      (allocationMatches? stS? openBidiRes? .bidi)
  , checkEq "allocate/uni-matches" (some true)
      (allocationMatches? stS? openUniRes? .uni)
  , checkEq "writes/interleaved-ok1" (some true) (w1Res?.map okFlag)
  , checkEq "writes/interleaved-ok2" (some true) (w2Res?.map okFlag)
  , checkEq "writes/interleaved-ok3" (some true) (w3Res?.map okFlag)
  , checkEq "writes/interleaved-ok4" (some true) (w4Res?.map okFlag)
  , checkEq "writes/advance1-matches" (some true) (flowAdvanceMatches? sO3? sM1? sid1)
  , checkEq "writes/advance2-matches" (some true) (flowAdvanceMatches? sM1? sM2? sid5)
  , checkEq "writes/advance3-matches" (some true) (flowAdvanceMatches? sM2? sM3? sid1)
  , checkEq "writes/advance4-matches" (some true) (flowAdvanceMatches? sM3? sM4? sid3)
  , checkEq "writes/accounting1" (some true) (sendAccountingOk? sM1?)
  , checkEq "writes/accounting2" (some true) (sendAccountingOk? sM2?)
  , checkEq "writes/accounting3" (some true) (sendAccountingOk? sM3?)
  , checkEq "writes/accounting4" (some true) (sendAccountingOk? sM4?)
  , checkEq "writes/final-offsets" (some true)
      (sM4?.map (fun st =>
        (StreamTable.sendStream st.streams sid1).map (fun s => s.nextOffset) == some 5
          && (StreamTable.sendStream st.streams sid5).map (fun s => s.nextOffset) == some 2
          && (StreamTable.sendStream st.streams sid3).map (fun s => s.nextOffset) == some 1))
  , checkEq "writes/final-highest" (some true)
      (sM4?.map (fun st =>
        st.streams.sendFlow.highest sid1 == 5
          && st.streams.sendFlow.highest sid5 == 2
          && st.streams.sendFlow.highest sid3 == 1
          && st.streams.sendFlow.total == 8
          && st.streams.sendFlow.total
              == st.streams.sendFlow.highest sid1 + st.streams.sendFlow.highest sid5
                + st.streams.sendFlow.highest sid3
          && st.streams.sendFlow.total ≤ st.streams.sendFlow.maxData))
  , checkEq "writes/well-formed" (some true)
      (sM4?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "receives/ok1" (some true) (rx1Res?.map okFlag)
  , checkEq "receives/ok2" (some true) (rx2Res?.map okFlag)
  , checkEq "receives/accounting" (some true) (recvAccountingOk? sR2?)
  , checkEq "receives/highest-total" (some true)
      (sR2?.map (fun st =>
        st.streams.recvFlow.highest sid0 == 4
          && st.streams.recvFlow.highest sid4 == 2
          && st.streams.recvFlow.total == 6
          && st.streams.recvFlow.total ≤ st.streams.recvFlow.maxData
          && st.streams.recvFlow.maxData == 40
          && (st.streams.findEntry sid0).map (fun e =>
              e.recv.stream.highestOffset == 4) == some true
          && (st.streams.findEntry sid4).map (fun e =>
              e.recv.stream.highestOffset == 2) == some true))
  , checkEq "receives/well-formed" (some true)
      (sR2?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "read/ok" (some true) (readRes?.map okFlag)
  , checkEq "read/actions-count" (some true)
      (actionCountOk? (actionsOf? readRes?) 2)
  , checkEq "read/data" (some true)
      (firstStreamDataOk? (actionsOf? readRes?) sid0 abc false)
  , checkEq "read/credit-order" (some true) readCreditOk?
  , checkEq "read/stream-limit-consumed" (some true)
      (limitIncreaseOk? (recvStreamLimit? sR2? sid0) (recvStreamLimit? sRd? sid0)
        abc.length)
  , checkEq "read/conn-limit-consumed" (some true)
      (limitIncreaseOk? (connRecvLimit? sR2?) (connRecvLimit? sRd?) abc.length)
  , checkEq "read/post-limits" (some true)
      (sRd?.map (fun st =>
        st.streams.recvFlow.maxData == 43
          && (st.streams.findEntry sid0).map (fun e => e.recv.stream.maxData) == some 19
          && (st.streams.findEntry sid0).map (fun e => e.readOffset) == some 3))
  , checkEq "read/accounting-still-holds" (some true) (recvAccountingOk? sRd?)
  , checkEq "read/well-formed" (some true)
      (sRd?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "recv-limit/first-ok" (some true) (lowFirstRes?.map okFlag)
  , checkEq "recv-limit/first-accounting" (some true) (recvAccountingOk? sL1?)
  , checkEq "recv-limit/first-total" (some true)
      (sL1?.map (fun st =>
        st.streams.recvFlow.total == 3 && st.streams.recvFlow.maxData == 5))
  , checkEq "recv-limit/over-refused" (some true)
      (refuseResult? lowOverRes? (.stream .flowControlExceeded))
  , checkEq "recv-limit/source-unchanged" (some true)
      (match recvAccountingOk? sL1?, sL1? with
       | some ok, some st =>
           some (ok && st.streams.recvFlow.total == 3
             && st.streams.recvFlow.maxData == 5)
       | _, _ => none)
  , checkEq "recv-limit/exact-ok" (some true) (lowOkRes?.map okFlag)
  , checkEq "recv-limit/exact-accounting" (some true) (recvAccountingOk? sL2?)
  , checkEq "recv-limit/exact-total" (some true)
      (sL2?.map (fun st =>
        st.streams.recvFlow.total == 5 && st.streams.recvFlow.maxData == 5
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "write-limit/open-ok" (some true) (wOpenRes?.map okFlag)
  , checkEq "write-limit/four-ok" (some true) (w4Res?.map okFlag)
  , checkEq "write-limit/four-accounting" (some true) (sendAccountingOk? wW?)
  , checkEq "write-limit/seven-refused" (some true)
      (refuseResult? w7Res? (.stream .flowControlExceeded))
  , checkEq "write-limit/seven-source-unchanged" (some true)
      (match sendAccountingOk? wW?, wW? with
       | some ok, some st =>
           some (ok && st.streams.sendFlow.total == 4
             && st.streams.sendFlow.highest sid1 == 4
             && (st.streams.sendStream sid1).map (fun s => s.nextOffset) == some 4)
       | _, _ => none)
  , checkEq "write-limit/six-ok" (some true) (w6Res?.map okFlag)
  , checkEq "write-limit/six-advance-matches" (some true)
      (flowAdvanceMatches? wW? wW6? sid1)
  , checkEq "write-limit/six-accounting" (some true) (sendAccountingOk? wW6?)
  , checkEq "write-limit/six-fields" (some true)
      (wW6?.map (fun st =>
        st.streams.sendFlow.total == 10
          && st.streams.sendFlow.highest sid1 == 10
          && (st.streams.sendStream sid1).map (fun s => s.nextOffset) == some 10
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-data/decrease-ok" (some true) (mdDecRes?.map okFlag)
  , checkEq "max-data/decrease-unchanged" (some true)
      (ignoredFlowOk? stS? mdDecRes?)
  , checkEq "max-data/decrease-limit-relation"
      (stS?.map (fun st => st.streams.sendFlow.maxData))
      (sMdDec?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data/decrease-ack" (some true)
      (ackDatagramIndexOk? stS? sMdDec? mdDecRes? 0)
  , checkEq "max-data/source-unchanged" (some true)
      (match sendAccountingOk? stS?, stS? with
       | some ok, some st =>
           some (ok && st.streams.sendFlow.maxData == 30)
       | _, _ => none)
  , checkEq "max-data/equal-ok" (some true) (mdEqRes?.map okFlag)
  , checkEq "max-data/equal-unchanged" (some true)
      (ignoredFlowOk? stS? mdEqRes?)
  , checkEq "max-data/equal-limit-relation"
      (stS?.map (fun st => st.streams.sendFlow.maxData))
      (sEq?.map (fun st => st.streams.sendFlow.maxData))
  , checkEq "max-data/equal-ack" (some true)
      (ackDatagramIndexOk? stS? sEq? mdEqRes? 0)
  , checkEq "max-data/equal-accounting" (some true) (sendAccountingOk? sEq?)
  , checkEq "max-data/equal-well-formed" (some true)
      (sEq?.map (fun st => decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-stream-data/decrease-ok" (some true) (msDecRes?.map okFlag)
  , checkEq "max-stream-data/decrease-unchanged" (some true)
      (ignoredFlowOk? wO? msDecRes?)
  , checkEq "max-stream-data/decrease-limit-relation"
      (sendField? wO? sid1 (fun s => s.maxData))
      (sendField? sMsDec? sid1 (fun s => s.maxData))
  , checkEq "max-stream-data/decrease-ack" (some true)
      (ackDatagramIndexOk? wO? sMsDec? msDecRes? 0)
  , checkEq "max-stream-data/source-unchanged" (some true)
      (wO?.map (fun st =>
        (st.streams.sendStream sid1).map (fun s => s.maxData) == some 10
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-stream-data/increase-ok" (some true) (msIncRes?.map okFlag)
  , checkEq "max-stream-data/increase-ack" (some true)
      (ackDatagramIndexOk? wO? sMs? msIncRes? 0)
  , checkEq "max-stream-data/increase-state" (some true)
      (sMs?.map (fun st =>
        (st.streams.sendStream sid1).map (fun s =>
          s.maxData == 20 && s.nextOffset == 0) == some true
          && st.streams.sendFlow.highest sid1 == 0
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-stream-data/increase-accounting" (some true) (sendAccountingOk? sMs?)
  , checkEq "max-stream-data/equal-ok" (some true) (msEqRes?.map okFlag)
  , checkEq "max-stream-data/equal-unchanged" (some true)
      (ignoredFlowOk? wO? msEqRes?)
  , checkEq "max-stream-data/equal-limit-relation"
      (sendField? wO? sid1 (fun s => s.maxData))
      (sendField? sMsEq? sid1 (fun s => s.maxData))
  , checkEq "max-stream-data/equal-ack" (some true)
      (ackDatagramIndexOk? wO? sMsEq? msEqRes? 0)
  , checkEq "max-stream-data/no-send-refused" (some true)
      (refuseResult? msNoSendRes? (.stream .invalidTransition))
  , checkEq "max-streams/increase-ok" (some true) (mstBidiRes?.map okFlag)
  , checkEq "max-streams/increase-ack" (some true)
      (ackDatagramIndexOk? stS? sMst? mstBidiRes? 0)
  , checkEq "max-streams/increase-state" (some true)
      (sMst?.map (fun st =>
        st.streams.localBidi.maxStreams == 4 && st.streams.localUni.maxStreams == 1
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-streams/increase-accounting" (some true) (sendAccountingOk? sMst?)
  , checkEq "max-streams/bidi-decrease-ok" (some true) (mstDecRes?.map okFlag)
  , checkEq "max-streams/bidi-decrease-unchanged" (some true)
      (ignoredFlowOk? sMst? mstDecRes?)
  , checkEq "max-streams/bidi-decrease-limits-relation"
      (sMst?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (sMstDec?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/bidi-decrease-ack" (some true)
      (ackDatagramIndexOk? sMst? sMstDec? mstDecRes? 0)
  , checkEq "max-streams/source-unchanged" (some true)
      (sMst?.map (fun st =>
        st.streams.localBidi.maxStreams == 4 && st.streams.localUni.maxStreams == 1))
  , checkEq "max-streams/bidi-equal-ok" (some true) (mstBidiEqRes?.map okFlag)
  , checkEq "max-streams/bidi-equal-unchanged" (some true)
      (ignoredFlowOk? sMst? mstBidiEqRes?)
  , checkEq "max-streams/bidi-equal-limits-relation"
      (sMst?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (sMstEq?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/bidi-equal-ack" (some true)
      (ackDatagramIndexOk? sMst? sMstEq? mstBidiEqRes? 0)
  , checkEq "max-streams/uni-increase-ok" (some true) (mstUniRes?.map okFlag)
  , checkEq "max-streams/uni-increase-state" (some true)
      (sMstU?.map (fun st =>
        st.streams.localBidi.maxStreams == 2 && st.streams.localUni.maxStreams == 2
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-streams/uni-increase-accounting" (some true) (sendAccountingOk? sMstU?)
  , checkEq "max-streams/uni-increase-ack" (some true)
      (ackDatagramIndexOk? stS? sMstU? mstUniRes? 0)
  , checkEq "max-streams/uni-decrease-ok" (some true) (mstUniDecRes?.map okFlag)
  , checkEq "max-streams/uni-decrease-unchanged" (some true)
      (ignoredFlowOk? sMstU? mstUniDecRes?)
  , checkEq "max-streams/uni-decrease-limits-relation"
      (sMstU?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (sMstUDec?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/uni-decrease-ack" (some true)
      (ackDatagramIndexOk? sMstU? sMstUDec? mstUniDecRes? 0)
  , checkEq "max-streams/uni-equal-ok" (some true) (mstUniEqRes?.map okFlag)
  , checkEq "max-streams/uni-equal-unchanged" (some true)
      (ignoredFlowOk? sMstU? mstUniEqRes?)
  , checkEq "max-streams/uni-equal-limits-relation"
      (sMstU?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
      (sMstUEq?.map (fun st =>
        (st.streams.localBidi.maxStreams, st.streams.localUni.maxStreams)))
  , checkEq "max-streams/uni-equal-ack" (some true)
      (ackDatagramIndexOk? sMstU? sMstUEq? mstUniEqRes? 0)
  , checkEq "max-raise/low-refused" (some true)
      (refuseResult? lowRefRes? (.stream .flowControlExceeded))
  , checkEq "max-raise/low-source-accounting" (some true)
      (match sendAccountingOk? lW1?, lW1? with
       | some ok, some st =>
           some (ok && st.streams.sendFlow.total == 2
             && st.streams.sendFlow.maxData == 3)
       | _, _ => none)
  , checkEq "max-raise/ok" (some true) (lowRaiseRes?.map okFlag)
  , checkEq "max-raise/state" (some true)
      (lMD?.map (fun st =>
        st.streams.sendFlow.maxData == 10 && decide (StreamTable.WellFormed st.streams)))
  , checkEq "max-raise/accounting" (some true) (sendAccountingOk? lMD?)
  , checkEq "max-raise/write-ok" (some true) (lowW2Res?.map okFlag)
  , checkEq "max-raise/advance-matches" (some true)
      (flowAdvanceMatches? lMD? lW2? sid5)
  , checkEq "max-raise/write-accounting" (some true) (sendAccountingOk? lW2?)
  , checkEq "max-raise/write-total" (some true)
      (lW2?.map (fun st =>
        st.streams.sendFlow.total == 4 && st.streams.sendFlow.maxData == 10
          && st.streams.sendFlow.highest sid5 == 2
          && decide (StreamTable.WellFormed st.streams)))
  , checkEq "client/open-ok" (some true) (cOpenRes?.map okFlag)
  , checkEq "client/write-ok" (some true) (cWriteRes?.map okFlag)
  , checkEq "client/write-accounting" (some true) (sendAccountingOk? cW?)
  , checkEq "client/write-total" (some true)
      (cW?.map (fun st =>
        st.streams.sendFlow.total == 2 && st.streams.sendFlow.highest sid0 == 2
          && decide (State.WellFormed st)))
  , checkEq "client/recv-ok" (some true) (cRxRes?.map okFlag)
  , checkEq "client/recv-accounting" (some true) (recvAccountingOk? cRx?)
  , checkEq "client/recv-total" (some true)
      (cRx?.map (fun st =>
        st.streams.recvFlow.total == 2 && st.streams.recvFlow.highest sid1 == 2
          && decide (State.WellFormed st)))
  , checkEq "client/read-ok" (some true) (cReadRes?.map okFlag)
  , checkEq "client/read-credit-order" (some true) cReadCreditOk?
  , checkEq "client/read-limits" (some true)
      (match recvStreamLimit? cRx? sid1, recvStreamLimit? cRd? sid1,
          connRecvLimit? cRx?, connRecvLimit? cRd? with
       | some a, some b, some c, some d =>
           some (b == a + 1 && d == c + 1)
       | _, _, _, _ => none)
  , checkEq "client/read-accounting" (some true) (recvAccountingOk? cRd?)
  , checkEq "client/read-state" (some true)
      (cRd?.map (fun st =>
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
  let initRef? (frames : List Frame) :=
    stepBytes? stS? (rawInitial? initialClientKeys dcid clientScid 1 frames)
  let hsRef? (frames : List Frame) :=
    stepBytes? stS? (rawHandshake? (derivedKeys hsSecretClient) serverScid clientScid 0 frames)
  let appRef? (frames : List Frame) := receiveFromClient? stS? 0 frames
  let cInitRef? (frames : List Frame) :=
    stepBytes? stC? (rawInitial? initialServerKeys clientScid serverScid 0 frames)
  let cHsRef? (frames : List Frame) :=
    stepBytes? stC?
      (rawHandshake? (derivedKeys hsSecretServer) clientScid serverScid 0 frames)
  let refusalPair (label : String) (frame : Frame) : List CheckCase :=
    [ checkEq s!"refuse/initial/{label}" (some true)
        (refuseResult? (initRef? [frame]) (.codec .invalidFrame))
    , checkEq s!"refuse/handshake/{label}" (some true)
        (refuseResult? (hsRef? [frame]) (.codec .invalidFrame))
    ]
  let decodeStreamInit? := decodeSingleControl? stS?
    (rawInitial? initialClientKeys dcid clientScid 1 [streamFrame])
    (some initialClientKeys) 0 .initial 1 streamFrame
  let decodeStreamHs? := decodeSingleControl? stS?
    (rawHandshake? (derivedKeys hsSecretClient) serverScid clientScid 0 [streamFrame])
    (some (derivedKeys hsSecretClient)) 0 .handshake 0 streamFrame
  let decodeDoneInit? := decodeSingleControl? stC?
    (rawInitial? initialServerKeys clientScid serverScid 0 [Frame.handshakeDone])
    (some initialServerKeys) 0 .initial 0 Frame.handshakeDone
  let decodeDoneHs? := decodeSingleControl? stC?
    (rawHandshake? (derivedKeys hsSecretServer) clientScid serverScid 0 [Frame.handshakeDone])
    (some (derivedKeys hsSecretServer)) 0 .handshake 0 Frame.handshakeDone
  let decodeCloseAppInit? := decodeSingleControl? stS?
    (rawInitial? initialClientKeys dcid clientScid 1 [closeAppFrame])
    (some initialClientKeys) 0 .initial 1 closeAppFrame
  let decodeCloseAppHs? := decodeSingleControl? stS?
    (rawHandshake? (derivedKeys hsSecretClient) serverScid clientScid 0 [closeAppFrame])
    (some (derivedKeys hsSecretClient)) 0 .handshake 0 closeAppFrame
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
  let closeTransportFrame : Frame := .connectionClose (v 2 (by decide)) (v 0 (by decide)) pB
  let peerAppClose : CloseInfo :=
    { errorCode := 2, frameType := none, reason := pB, source := .peer }
  let peerTransportClose : CloseInfo :=
    { errorCode := 2, frameType := some 0, reason := pB, source := .peer }
  let appCloseAppRes? := appRef? [closeAppFrame]
  let appCloseRes? := appRef? [closeTransportFrame]
  let appServerDoneRes? := appRef? [Frame.handshakeDone]
  let appClientDoneRes? := receiveFromServer? stC? 0 [Frame.handshakeDone]
  let appClientDonePost? := stateOf? appClientDoneRes?
  let dataBlockedRespOk? :=
    match appDataBlockedPost? with
    | some post =>
        responseDatagramOk? stS? appDataBlockedRes?
          [.maxData (vn post.streams.recvFlow.maxData)]
    | none => none
  let streamDataBlockedRespOk? :=
    match appStreamDataBlockedPost? with
    | some post =>
        match (post.streams.findEntry sid0).map (fun e => e.recv.stream.maxData) with
        | some limit =>
            responseDatagramOk? stS? appStreamDataBlockedRes?
              [.maxStreamData sid0.toVarint (vn limit)]
        | none => none
    | none => none
  let streamsBlockedBidiRespOk? :=
    match appStreamsBlockedBidiPost? with
    | some post =>
        responseDatagramOk? stS? appStreamsBlockedBidiRes?
          [.maxStreams true (vn post.streams.peerBidiLimit)]
    | none => none
  let streamsBlockedUniRespOk? :=
    match appStreamsBlockedUniPost? with
    | some post =>
        responseDatagramOk? stS? appStreamsBlockedUniRes?
          [.maxStreams false (vn post.streams.peerUniLimit)]
    | none => none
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
  let clientDoneStatusUnchanged? :=
    match stC?, appClientDonePost? with
    | some pre, some post => some (post.status == pre.status)
    | _, _ => none
  let unknownInitRes? :=
    stepBytes? stS? (rawInitialData? initialClientKeys dcid clientScid 1 [0x3f])
  let unknownHsRes? :=
    stepBytes? stS?
      (rawHandshakeData? (derivedKeys hsSecretClient) serverScid clientScid 0 [0x3f])
  let truncResetInitRes? :=
    stepBytes? stS? (rawInitialData? initialClientKeys dcid clientScid 1 [0x04, 0x00])
  let truncResetHsRes? :=
    stepBytes? stS?
      (rawHandshakeData? (derivedKeys hsSecretClient) serverScid clientScid 0 [0x04, 0x00])
  let undersizedStreamRes? :=
    stepBytes? stS?
      (rawLongPacket? testPrimitives initialClientKeys .initial dcid clientScid 1 0 [streamFrame])
  let initPingPacket? := rawInitial? initialClientKeys dcid clientScid 1 [.ping]
  let hsIllegalPacket? :=
    rawHandshake? (derivedKeys hsSecretClient) serverScid clientScid 0 [streamFrame]
  let coalesced? :=
    match initPingPacket?, hsIllegalPacket? with
    | some a, some b => some (a ++ b)
    | _, _ => none
  let coalRes? := stepBytes? stS? coalesced?
  let singleMixedRes? := initRef? [.crypto off0 [0x01], streamFrame]
  let legalCryptoRes? := initRef? [.crypto (v 1 (by decide)) [0x02]]
  let legalCryptoPost? := stateOf? legalCryptoRes?
  let legalCryptoDataOk? :=
    match stS?, legalCryptoPost? with
    | some pre, some post =>
        some (StreamTable.contiguousBytes post.initialSpace.cryptoRecv
            == ([0x01, 0x02] : Bytes)
          && post.initialSpace.cryptoRecv.contiguous
              == pre.initialSpace.cryptoRecv.contiguous + 1)
    | _, _ => none
  let legalPingRes? := initRef? [.ping]
  let legalPingPost? := stateOf? legalPingRes?
  let legalPingActions? := actionsOf? legalPingRes?
  let legalPingActionsOk? :=
    legalPingActions?.map (fun acts => acts.length == 1 && allSendDatagrams acts)
  let legalPingAckOk? :=
    match stS?, legalPingPost?, legalPingActions? with
    | some pre, some post, some acts =>
        longAckDatagramOk? (some initialServerKeys) pre.initialSpace.nextPacketNumber
          clientScid serverScid (some post) .initial (datagramAt? (some acts) 0)
    | _, _, _ => none
  [ checkEq "fixture/server-hs-ready" (some true)
      (stS?.map (fun st =>
        st.status == .established && st.handshakeConfirmed
          && (st.keysAt .handshake).receive.isSome
          && (st.keysAt .oneRtt).receive.isSome
          && !(st.streams.hasStream sid0)))
  , checkEq "fixture/client-hs-recv-ready" (some true)
      (stC?.map (fun st =>
        !st.handshakeConfirmed
          && (st.keysAt .handshake).receive.isSome
          && (st.keysAt .oneRtt).receive == derivedKeys? appSecretServer
          && (st.keysAt .oneRtt).send.isNone))
  , checkEq "decode/initial/stream" (some true) decodeStreamInit?
  , checkEq "decode/handshake/stream" (some true) decodeStreamHs?
  , checkEq "decode/initial/handshake-done" (some true) decodeDoneInit?
  , checkEq "decode/handshake/handshake-done" (some true) decodeDoneHs?
  , checkEq "decode/initial/close-app" (some true) decodeCloseAppInit?
  , checkEq "decode/handshake/close-app" (some true) decodeCloseAppHs?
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
    ++ [ checkEq "refuse/client-initial/handshake-done" (some true)
          (refuseResult? (cInitRef? [Frame.handshakeDone]) (.codec .invalidFrame))
      , checkEq "refuse/client-handshake/handshake-done" (some true)
          (refuseResult? (cHsRef? [Frame.handshakeDone]) (.codec .invalidFrame))
      , checkEq "app/stream/ok" (some true) (appStreamRes?.map okFlag)
      , checkEq "app/stream/never-invalid-frame" (some true)
          (neverInvalidFrame? appStreamRes?)
      , checkEq "app/stream/ack-only" (some true)
          (ackOnlyActionsOk? stS? appStreamPost? appStreamRes?)
      , checkEq "app/stream/accept-queue" (some [sid0])
          (appStreamPost?.map (fun st => st.streams.acceptQueue))
      , checkEq "app/stream/highest-offset" (some 1)
          (entryField? appStreamPost? sid0 (fun e => e.recv.stream.highestOffset))
      , checkEq "app/stream/data-available" (some pA)
          (appStreamPost?.map (fun st => State.streamDataAvailable st sid0))
      , checkEq "app/reset-stream/ok" (some true) (appResetRes?.map okFlag)
      , checkEq "app/reset-stream/never-invalid-frame" (some true)
          (neverInvalidFrame? appResetRes?)
      , checkEq "app/reset-stream/recv-state" (some RecvState.reset)
          (entryField? appResetPost? sid0 (fun e => e.recv.stream.state))
      , checkEq "app/reset-stream/reset-action" (some true)
          (firstStreamResetOk? (actionsOf? appResetRes?) sid0 (v 3 (by decide)))
      , checkEq "app/reset-stream/ack" (some true)
          (ackDatagramIndexOk? stS? appResetPost? appResetRes? 0)
      , checkEq "app/stop-sending/ok" (some true) (appStopRes?.map okFlag)
      , checkEq "app/stop-sending/never-invalid-frame" (some true)
          (neverInvalidFrame? appStopRes?)
      , checkEq "app/stop-sending/send-state" (some SendState.reset)
          (sendField? appStopPost? sid0 (fun s => s.state))
      , checkEq "app/stop-sending/stop-code" (some (some (v 5 (by decide))))
          (entryField? appStopPost? sid0 (fun e => e.stopSendingCode))
      , checkEq "app/stop-sending/stopped-action" (some true)
          (firstStreamStoppedOk? (actionsOf? appStopRes?) sid0 (v 5 (by decide)))
      , checkEq "app/stop-sending/response-frame" (some true)
          (responseDatagramOk? stS? appStopRes?
            [.resetStream sid0.toVarint (v 5 (by decide)) off0])
      , checkEq "app/stop-sending/ack" (some true)
          (ackDatagramIndexOk? stS? appStopPost? appStopRes? 1)
      , checkEq "app/max-data/ok" (some true) (appMaxDataRes?.map okFlag)
      , checkEq "app/max-data/never-invalid-frame" (some true)
          (neverInvalidFrame? appMaxDataRes?)
      , checkEq "app/max-data/limit" (some 45)
          (appMaxDataPost?.map (fun st => st.streams.sendFlow.maxData))
      , checkEq "app/max-data/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxDataPost? appMaxDataRes?)
      , checkEq "app/max-stream-data/ok" (some true)
          (appMaxStreamDataRes?.map okFlag)
      , checkEq "app/max-stream-data/never-invalid-frame" (some true)
          (neverInvalidFrame? appMaxStreamDataRes?)
      , checkEq "app/max-stream-data/limit" (some 20)
          (sendField? appMaxStreamDataPost? sid0 (fun s => s.maxData))
      , checkEq "app/max-stream-data/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxStreamDataPost? appMaxStreamDataRes?)
      , checkEq "app/max-streams-bidi/ok" (some true)
          (appMaxStreamsBidiRes?.map okFlag)
      , checkEq "app/max-streams-bidi/never-invalid-frame" (some true)
          (neverInvalidFrame? appMaxStreamsBidiRes?)
      , checkEq "app/max-streams-bidi/limit" (some 4)
          (appMaxStreamsBidiPost?.map (fun st => st.streams.localBidi.maxStreams))
      , checkEq "app/max-streams-bidi/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxStreamsBidiPost? appMaxStreamsBidiRes?)
      , checkEq "app/max-streams-uni/ok" (some true)
          (appMaxStreamsUniRes?.map okFlag)
      , checkEq "app/max-streams-uni/never-invalid-frame" (some true)
          (neverInvalidFrame? appMaxStreamsUniRes?)
      , checkEq "app/max-streams-uni/limit" (some 2)
          (appMaxStreamsUniPost?.map (fun st => st.streams.localUni.maxStreams))
      , checkEq "app/max-streams-uni/ack-only" (some true)
          (ackOnlyActionsOk? stS? appMaxStreamsUniPost? appMaxStreamsUniRes?)
      , checkEq "app/data-blocked/ok" (some true) (appDataBlockedRes?.map okFlag)
      , checkEq "app/data-blocked/never-invalid-frame" (some true)
          (neverInvalidFrame? appDataBlockedRes?)
      , checkEq "app/data-blocked/limit" (some 40)
          (appDataBlockedPost?.map (fun st => st.streams.recvFlow.maxData))
      , checkEq "app/data-blocked/response-frame" (some true) dataBlockedRespOk?
      , checkEq "app/data-blocked/ack" (some true)
          (ackDatagramIndexOk? stS? appDataBlockedPost? appDataBlockedRes? 1)
      , checkEq "app/data-blocked/retransmit-cleared" (some true)
          (retransmitCleared? appDataBlockedPost?)
      , checkEq "app/stream-data-blocked/ok" (some true)
          (appStreamDataBlockedRes?.map okFlag)
      , checkEq "app/stream-data-blocked/never-invalid-frame" (some true)
          (neverInvalidFrame? appStreamDataBlockedRes?)
      , checkEq "app/stream-data-blocked/limit" (some 16)
          (entryField? appStreamDataBlockedPost? sid0
            (fun e => e.recv.stream.maxData))
      , checkEq "app/stream-data-blocked/response-frame" (some true)
          streamDataBlockedRespOk?
      , checkEq "app/stream-data-blocked/ack" (some true)
          (ackDatagramIndexOk? stS? appStreamDataBlockedPost?
            appStreamDataBlockedRes? 1)
      , checkEq "app/stream-data-blocked/retransmit-cleared" (some true)
          (retransmitCleared? appStreamDataBlockedPost?)
      , checkEq "app/streams-blocked-bidi/ok" (some true)
          (appStreamsBlockedBidiRes?.map okFlag)
      , checkEq "app/streams-blocked-bidi/never-invalid-frame" (some true)
          (neverInvalidFrame? appStreamsBlockedBidiRes?)
      , checkEq "app/streams-blocked-bidi/limit" (some 2)
          (appStreamsBlockedBidiPost?.map (fun st => st.streams.peerBidiLimit))
      , checkEq "app/streams-blocked-bidi/response-frame" (some true)
          streamsBlockedBidiRespOk?
      , checkEq "app/streams-blocked-bidi/ack" (some true)
          (ackDatagramIndexOk? stS? appStreamsBlockedBidiPost?
            appStreamsBlockedBidiRes? 1)
      , checkEq "app/streams-blocked-bidi/retransmit-cleared" (some true)
          (retransmitCleared? appStreamsBlockedBidiPost?)
      , checkEq "app/streams-blocked-uni/ok" (some true)
          (appStreamsBlockedUniRes?.map okFlag)
      , checkEq "app/streams-blocked-uni/never-invalid-frame" (some true)
          (neverInvalidFrame? appStreamsBlockedUniRes?)
      , checkEq "app/streams-blocked-uni/limit" (some 1)
          (appStreamsBlockedUniPost?.map (fun st => st.streams.peerUniLimit))
      , checkEq "app/streams-blocked-uni/response-frame" (some true)
          streamsBlockedUniRespOk?
      , checkEq "app/streams-blocked-uni/ack" (some true)
          (ackDatagramIndexOk? stS? appStreamsBlockedUniPost?
            appStreamsBlockedUniRes? 1)
      , checkEq "app/streams-blocked-uni/retransmit-cleared" (some true)
          (retransmitCleared? appStreamsBlockedUniPost?)
      , checkEq "app/new-connection-id/ok" (some true)
          (appNewCidRes?.map okFlag)
      , checkEq "app/new-connection-id/never-invalid-frame" (some true)
          (neverInvalidFrame? appNewCidRes?)
      , checkEq "app/new-connection-id/entry" (some true) newCidEntryOk?
      , checkEq "app/new-connection-id/local-unchanged" (some true)
          newCidLocalUnchanged?
      , checkEq "app/new-connection-id/ack-only" (some true)
          (ackOnlyActionsOk? stS? appNewCidPost? appNewCidRes?)
      , checkEq "app/retire-connection-id/ok" (some true)
          (appRetireCidRes?.map okFlag)
      , checkEq "app/retire-connection-id/never-invalid-frame" (some true)
          (neverInvalidFrame? appRetireCidRes?)
      , checkEq "app/retire-connection-id/manager" expectedRetire?
          ((stateOf? appRetireCidRes?).map (fun st => st.localConnectionIds))
      , checkEq "app/retire-connection-id/retired" (some true) retireStateOk?
      , checkEq "app/retire-connection-id/ack-only" (some true)
          (ackOnlyActionsOk? stS? appRetireCidPost? appRetireCidRes?)
      , checkEq "app/connection-close-app/never-invalid-frame" (some true)
          (neverInvalidFrame? appCloseAppRes?)
      , checkEq "app/connection-close-app/ok" (some true)
          (appCloseAppRes?.map okFlag)
      , checkEq "app/connection-close-app/status-closed" (some Status.closed)
          ((stateOf? appCloseAppRes?).map (fun st => st.status))
      , checkEq "app/connection-close-app/close-info" (some (some peerAppClose))
          ((stateOf? appCloseAppRes?).map (fun st => st.closeInfo))
      , checkEq "app/connection-close-app/actions"
          (some [Action.connectionClosed peerAppClose])
          (actionsOf? appCloseAppRes?)
      , checkEq "app/connection-close/ok" (some true)
          (appCloseRes?.map okFlag)
      , checkEq "app/connection-close/status-closed" (some Status.closed)
          ((stateOf? appCloseRes?).map (fun st => st.status))
      , checkEq "app/connection-close/close-info" (some (some peerTransportClose))
          ((stateOf? appCloseRes?).map (fun st => st.closeInfo))
      , checkEq "app/connection-close/actions"
          (some [Action.connectionClosed peerTransportClose])
          (actionsOf? appCloseRes?)
      , checkEq "app/server-handshake-done/never-invalid-frame" (some true)
          (neverInvalidFrame? appServerDoneRes?)
      , checkEq "app/server-handshake-done/invalid-state" (some true)
          (refuseResult? appServerDoneRes? .invalidState)
      , checkEq "app/client-handshake-done/ok" (some true)
          (appClientDoneRes?.map okFlag)
      , checkEq "app/client-handshake-done/never-invalid-frame" (some true)
          (neverInvalidFrame? appClientDoneRes?)
      , checkEq "app/client-handshake-done/confirmed" (some true)
          (appClientDonePost?.map (fun st => st.handshakeConfirmed))
      , checkEq "app/client-handshake-done/key-update" (some true)
          (appClientDonePost?.map (fun st => st.keyUpdate.confirmed))
      , checkEq "app/client-handshake-done/status-unchanged" (some true)
          clientDoneStatusUnchanged?
      , checkEq "app/client-handshake-done/actions-empty" (some ([] : List Action))
          (actionsOf? appClientDoneRes?)
      , checkEq "malformed/unknown-initial" (some (.codec .unknownFrameType))
          (errorOf? unknownInitRes?)
      , checkEq "malformed/unknown-handshake" (some (.codec .unknownFrameType))
          (errorOf? unknownHsRes?)
      , checkEq "malformed/truncated-reset-initial" (some (.codec .truncated))
          (errorOf? truncResetInitRes?)
      , checkEq "malformed/truncated-reset-handshake" (some (.codec .truncated))
          (errorOf? truncResetHsRes?)
      , checkEq "malformed/undersized-initial-stream-discarded" (some true)
          (okSameStateNoActions? stS? undersizedStreamRes?)
      , checkEq "malformed/sized-initial-stream-refused" (some true)
          (refuseResult? (initRef? [streamFrame]) (.codec .invalidFrame))
      , checkEq "coalesced/decode-spaces" (some [.initial, .handshake])
          (decodedSpaces? stS? coalesced?)
      , checkEq "coalesced/step-refused" (some true)
          (refuseResult? coalRes? (.codec .invalidFrame))
      , checkEq "coalesced/single-mixed-refused" (some true)
          (refuseResult? singleMixedRes? (.codec .invalidFrame))
      , checkEq "coalesced/legal-crypto-ok" (some true)
          (legalCryptoRes?.map okFlag)
      , checkEq "coalesced/legal-crypto-data" (some true) legalCryptoDataOk?
      , checkEq "coalesced/legal-ping-ok" (some true) (legalPingRes?.map okFlag)
      , checkEq "coalesced/legal-ping-actions" (some true) legalPingActionsOk?
      , checkEq "coalesced/legal-ping-ack-frame" (some true) legalPingAckOk?
      ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/stream-table-observations"
      cases := streamTableObservationCases }
  , { name := "vector/connection-engine/stream-frame-roundtrip"
      cases := streamFrameRoundtripCases }
  , { name := "vector/connection-engine/stream-credit-accounting"
      cases := streamCreditAccountingCases }
  , { name := "vector/connection-engine/frame-packet-space-legality"
      cases := framePacketSpaceLegalityCases } ]

end Streams
end ConnectionEngine
end Vectors
end QuicCheck
