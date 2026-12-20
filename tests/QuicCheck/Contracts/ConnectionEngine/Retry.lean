import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for client-side QUIC Retry handling

Public-API checks through `Quic.Connection.Engine` for a client receiving a server Retry over
`Event.receiveDatagram`: Retry Integrity Tag verification against the original destination
connection ID, adoption of the Retry Source Connection ID and token with re-derived Initial keys
and a padded Initial resend at packet number zero, typed refusals for tampered, malformed,
duplicate, and unexpected Retry packets, preservation of the original destination connection ID
for transport-parameter validation, and the existing event/action surface. Deterministic pure
cryptographic primitives, scripted fake handshake sessions, and explicit `Time` constants keep
every check independent of clocks, sockets, and native code.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine
namespace Retry

open Quic
open QuicCheck
open QuicCheck.TestCrypto
open Quic.Connection.Engine

/-! ## Fixtures and scripted fake handshake session -/

private def v (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def vn (n : Nat) : Varint :=
  match Varint.ofNat? n with
  | .ok value => value
  | .error _ => ⟨0, by decide⟩

private def off0 : Varint := v 0 (by decide)

private def originalDcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
private def clientScid : Bytes := [0x01, 0x02, 0x03, 0x04]
private def serverScid : Bytes := [0x05, 0x06, 0x07, 0x08]
private def retryScid : Bytes := [0x15, 0x16, 0x17, 0x18]
private def retryScid2 : Bytes := [0x21, 0x22, 0x23, 0x24]
private def wrongScid : Bytes := [0x31, 0x32, 0x33, 0x34]
private def retryToken : Bytes := [0x74, 0x6f, 0x6b, 0x65, 0x6e]
private def h3 : Bytes := [0x68, 0x33]

private def clientHello : Bytes := [0x63, 0x68, 0x2d, 0x31]
private def sInit : Bytes := [0x73, 0x69, 0x01]
private def cHs : Bytes := [0x63, 0x68, 0x05]

private def t0 : Time := 0
private def t1 : Time := 1_000_000
private def t2 : Time := 2_000_000

private def secretBytes (n : Nat) : Bytes := List.replicate 32 (UInt8.ofNat n)
private def hsSecretClient : Bytes := secretBytes 0x31
private def hsSecretServer : Bytes := secretBytes 0x32
private def appSecretClient : Bytes := secretBytes 0x33
private def appSecretServer : Bytes := secretBytes 0x34

private def secretEvent (phase : TlsPhase) (direction : Direction) (suite : CipherSuite)
    (secret : Bytes) : HandshakeEvent :=
  .secret { phase := phase, direction := direction, suite := suite, secret := secret }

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

/-! ## Configurations, transport parameters, and scripts -/

private def tpFor (scid : Bytes) (odcid : Option Bytes) (retryCid : Option Bytes) :
    TransportParameters :=
  { initialSourceConnectionId := some scid
    originalDestinationConnectionId := odcid
    retrySourceConnectionId := retryCid
    maxIdleTimeout := some (vn 3000)
    initialMaxData := some (v 65536 (by decide))
    initialMaxStreamDataBidiLocal := some (v 65536 (by decide))
    initialMaxStreamDataBidiRemote := some (v 65536 (by decide))
    initialMaxStreamDataUni := some (v 65536 (by decide))
    initialMaxStreamsBidi := some (v 4 (by decide))
    initialMaxStreamsUni := some (v 4 (by decide)) }

private def clientTp : TransportParameters := tpFor clientScid none none

private def clientConfig : Config :=
  { role := .client
    localTransportParameters := clientTp
    initialDcid := originalDcid
    localInitialScid := clientScid
    originalDcid := originalDcid
    alpnProtocols := [h3] }

private def clientHelloScript : FakeScript :=
  { startReply := .ok [HandshakeEvent.output .plaintext clientHello] }

private def encodeTp? (tp : TransportParameters) : Option Bytes :=
  match encodeTransportParameters tp with
  | .ok bytes => some bytes
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) : HandshakeEvent :=
  HandshakeEvent.complete
    { peerTransportParameters := encodeTp? peerTp
      selectedAlpn := some h3 }

private def completionScript (serverTp : TransportParameters) : FakeScript :=
  { startReply := .ok [HandshakeEvent.output .plaintext clientHello]
    feedReplies :=
      [ .ok
          [ secretEvent .handshake .server .aes128GcmSha256 hsSecretServer
          , secretEvent .handshake .client .aes128GcmSha256 hsSecretClient
          , secretEvent .application .server .aes128GcmSha256 appSecretServer
          , secretEvent .application .client .aes128GcmSha256 appSecretClient
          , HandshakeEvent.output .handshake cHs
          , completeEvent serverTp ] ] }

/-! ## Scenario-local Retry Integrity Tag fixture helper -/

private def fixtureRetryKey : Bytes :=
  hexBytes "be0c690b9f66575a1d766b54e368c84e"

private def fixtureRetryNonce : Bytes :=
  hexBytes "461599d35d632bf2239825bb"

private def fixtureRetryPseudoPacket (odcid retryNoTag : Bytes) : Bytes :=
  [UInt8.ofNat odcid.length] ++ odcid ++ retryNoTag

private def fixtureRetryTag? (odcid retryNoTag : Bytes) : Option Bytes :=
  match testPrimitives.aeadSeal .aes128Gcm fixtureRetryKey fixtureRetryNonce
      (fixtureRetryPseudoPacket odcid retryNoTag) [] with
  | .ok tag => if tag.length = 16 then some tag else none
  | .error _ => none

private def a4Od : Bytes := hexBytes "8394c8f03e515708"
private def a4RetryNoTag : Bytes :=
  hexBytes "ff000000010008f067a5502a4262b5746f6b656e"
private def a4RetryTag : Bytes :=
  hexBytes "04a265ba2eff4d829058fb3f0f2496ba"

private def longHeaderForRetry (dcid scid token tag : Bytes) : LongHeader :=
  { headerType := .retry
    version := 1
    dcid := dcid
    scid := scid
    token := token
    integrityTag := tag
    pnLength := 0
    packetNumber := 0
    payloadLength := 0 }

private def retryPacketWithTagOver? (tagOd dcid scid token : Bytes) : Option Bytes :=
  let base := longHeaderForRetry dcid scid token (List.replicate 16 (0 : UInt8))
  match encodeLongHeader base [] with
  | .error _ => none
  | .ok placeholder =>
      let noTag := placeholder.take (placeholder.length - 16)
      match fixtureRetryTag? tagOd noTag with
      | none => none
      | some tag =>
          match encodeLongHeader { base with integrityTag := tag } [] with
          | .ok packet => some packet
          | .error _ => none

private def flipLastByte (bs : Bytes) : Bytes :=
  match bs.reverse with
  | [] => []
  | b :: rest => rest.reverse ++ [b ^^^ 1]

/-! ## Result and wire helpers -/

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

private def resultError? (r : Except ConnectionError (State FakeSession × List Action)) :
    Option ConnectionError :=
  match r with
  | .ok _ => none
  | .error e => some e

private def okFlag (r : Except ConnectionError (State FakeSession × List Action)) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

private def stepBytesOn? (st? : Option (State FakeSession)) (script : FakeScript)
    (now : Time) (bytes? : Option Bytes) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, bytes? with
  | some st, some bytes => some (stepResult st script now (.receiveDatagram bytes))
  | _, _ => none

private def stepEventOn? (st? : Option (State FakeSession)) (script : FakeScript)
    (now : Time) (event? : Option Event) :
    Option (Except ConnectionError (State FakeSession × List Action)) :=
  match st?, event? with
  | some st, some event => some (stepResult st script now event)
  | _, _ => none

private def fieldOfState? {α : Type} (st? : Option (State FakeSession))
    (f : State FakeSession → α) : Option α :=
  st?.map f

private def fieldOfResult? {α : Type}
    (res? : Option (Except ConnectionError (State FakeSession × List Action)))
    (f : State FakeSession → α) : Option α :=
  (res?.bind resultState?).map f

private def actionsOfResult?
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option (List Action) :=
  res?.bind resultActions?

private def sendDatagrams (actions : List Action) : List Bytes :=
  actions.filterMap fun
    | .sendDatagram bytes => some bytes
    | _ => none

private def allSendDatagrams (actions : List Action) : Bool :=
  actions.all fun
    | .sendDatagram _ => true
    | _ => false

private def firstDatagram?
    (res? : Option (Except ConnectionError (State FakeSession × List Action))) :
    Option Bytes :=
  match res?.bind resultActions? with
  | some actions =>
      match sendDatagrams actions with
      | bytes :: _ => some bytes
      | [] => none
  | none => none

private def initialKeys? (cid : Bytes) (dir : Direction) : Option PacketKeys :=
  exceptOk? (deriveInitialKeys testPrimitives cid dir)

private def serverInitialDatagram? (cid scid data : Bytes) : Option Bytes :=
  match initialKeys? cid .server with
  | none => none
  | some keys =>
      let frames : List Frame := [.crypto off0 data] ++ List.replicate 1300 .padding
      match assemblePacket testPrimitives scid cid .initial
          (PacketSendState.init keys) 0 none frames with
      | .ok (packet, _) => if packet.length >= 1200 then some packet else none
      | .error _ => none

private def framesHaveClientHello (frames : List Frame) : Bool :=
  frames.any (fun frame =>
    match frame with
    | .crypto offset data => offset.value == 0 && data == clientHello
    | _ => false) &&
  frames.all (fun frame =>
    match frame with
    | .padding => true
    | .crypto offset data => offset.value == 0 && data == clientHello
    | _ => false)

private def parseInitial? (keys : PacketKeys) (largest : Nat) (bs : Bytes) :
    Option (LongHeader × Nat × Bytes × List Frame) :=
  match parseProtectedLong bs with
  | .error _ => none
  | .ok info =>
      let packetBytes := bs.take info.packetEnd
      match removeHeaderProtection testPrimitives keys info.pnOffset packetBytes with
      | .error _ => none
      | .ok unmasked =>
          match decodeLongHeader unmasked with
          | .error _ => none
          | .ok (header, body, _) =>
              let fullPn := decodePacketNumber largest header.packetNumber header.pnLength
              let aad := unmasked.take (unmasked.length - body.length)
              match openPayload testPrimitives keys fullPn aad body with
              | .error _ => none
              | .ok plaintext =>
                  match decodeFrames plaintext with
                  | .error _ => none
                  | .ok frames => some (header, fullPn, plaintext, frames)

private def openFailsWithWrongKeys? (rightKeys wrongKeys : PacketKeys) (bs : Bytes) :
    Option Bool :=
  match parseProtectedLong bs with
  | .error _ => none
  | .ok info =>
      let packetBytes := bs.take info.packetEnd
      match removeHeaderProtection testPrimitives rightKeys info.pnOffset packetBytes with
      | .error _ => none
      | .ok unmasked =>
          match decodeLongHeader unmasked with
          | .error _ => none
          | .ok (header, body, _) =>
              let fullPn := decodePacketNumber 0 header.packetNumber header.pnLength
              let aad := unmasked.take (unmasked.length - body.length)
              match openPayload testPrimitives wrongKeys fullPn aad body with
              | .ok _ => some false
              | .error e => some (e == .authenticationFailed)

private def errorStepChecks (label : String) (st? : Option (State FakeSession))
    (script : FakeScript) (now : Time) (bytes? : Option Bytes)
    (expected : ConnectionError) : List CheckCase :=
  let res? := stepBytesOn? st? script now bytes?
  [ checkEq s!"{label}/error" (some (some expected)) (res?.map resultError?)
  , checkEq s!"{label}/not-ok" (some false) (res?.map okFlag)
  , checkEq s!"{label}/actions" (none : Option (List Action)) (actionsOfResult? res?)
  ]

/-! ## S1-RETRY-1: valid Retry adoption, new Initial keys, token resend, original DCID -/

/-- A client whose ClientHello Initial was sent at packet number zero accepts a valid Retry with
Retry Destination Connection ID `clientScid`, Retry Source Connection ID `retryScid`, token
`retryToken`, and a fixture tag over the original Destination Connection ID: the returned state
adopts `retryScid` and its token while preserving `originalDcid`, installs Initial keys derived
from `retryScid`, resets the Initial packet-number space, and emits a padded Initial resend at
packet number zero decrypting under the new keys and rejecting the old ones. -/
def adoptCases : List CheckCase :=
  let createRes := createResult clientConfig clientHelloScript
  let st0? := resultState? createRes
  let retryBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let stepRes? := stepBytesOn? st0? clientHelloScript t1 retryBytes?
  let stepSt? := stepRes?.bind resultState?
  let resend? := firstDatagram? stepRes?
  let newClientKeys? := initialKeys? retryScid .client
  let newServerKeys? := initialKeys? retryScid .server
  let oldClientKeys? := initialKeys? originalDcid .client
  let oldServerKeys? := initialKeys? originalDcid .server
  let sendKeysObserved? :=
    stepSt?.map (fun st => (st.keys.get .initial).send.map (fun s => s.keys))
  let recvKeysObserved? :=
    stepSt?.map (fun st => (st.keys.get .initial).receive)
  let sendKeyDiffersOld? :=
    match stepSt?, oldClientKeys? with
    | some st, some old =>
        some (match (st.keys.get .initial).send with
              | some s => s.keys != old
              | none => false)
    | _, _ => none
  let recvKeyDiffersOld? :=
    match stepSt?, oldServerKeys? with
    | some st, some old =>
        some (match (st.keys.get .initial).receive with
              | some keys => keys != old
              | none => false)
    | _, _ => none
  let parsedR? :=
    match resend?, initialKeys? retryScid .client with
    | some bs, some keys => parseInitial? keys 0 bs
    | _, _ => none
  let oldKeysReject? :=
    match resend?, initialKeys? retryScid .client, oldClientKeys? with
    | some bs, some rightKeys, some wrongKeys => openFailsWithWrongKeys? rightKeys wrongKeys bs
    | _, _, _ => none
  [ checkEq "adopt/create/result" (some (none : Option ConnectionError))
      (some (resultError? createRes))
  , checkEq "adopt/create/initial-next-pn" (some 1)
      (fieldOfState? st0? (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "adopt/step-result" (some (none : Option ConnectionError))
      (stepRes?.map resultError?)
  , checkEq "adopt/active-dcid" (some retryScid)
      (fieldOfResult? stepRes? (fun st => st.activeDcid))
  , checkEq "adopt/retry-source-cid" (some (some retryScid))
      (fieldOfResult? stepRes? (fun st => st.retrySourceCid))
  , checkEq "adopt/original-dcid" (some originalDcid)
      (fieldOfResult? stepRes? (fun st => st.originalDcid))
  , checkEq "adopt/send-keys" (newClientKeys?.map some) sendKeysObserved?
  , checkEq "adopt/receive-keys" (newServerKeys?.map some) recvKeysObserved?
  , checkEq "adopt/send-keys-differ-original-dcid" (some true) sendKeyDiffersOld?
  , checkEq "adopt/receive-keys-differ-original-dcid" (some true) recvKeyDiffersOld?
  , checkEq "adopt/initial-next-pn-reset" (some 1)
      (stepSt?.map (fun st => st.initialSpace.nextPacketNumber))
  , checkEq "adopt/initial-sent-packet-numbers" (some [0])
      (stepSt?.map (fun st => st.initialSpace.recovery.sent.map (fun p => p.packetNumber)))
  , checkEq "adopt/resend-min-1200" (some true)
      (resend?.map (fun bs => decide (bs.length >= 1200)))
  , checkEq "adopt/resend-header-type" (some .initial)
      (parsedR?.map (fun p => p.1.headerType))
  , checkEq "adopt/resend-header-dcid" (some retryScid)
      (parsedR?.map (fun p => p.1.dcid))
  , checkEq "adopt/resend-header-token" (some retryToken)
      (parsedR?.map (fun p => p.1.token))
  , checkEq "adopt/resend-packet-number" (some 0)
      (parsedR?.map (fun p => p.2.1))
  , checkEq "adopt/resend-client-hello-frame" (some true)
      (parsedR?.map (fun p => framesHaveClientHello p.2.2.2))
  , checkEq "adopt/resend-old-keys-authentication-failed" (some true) oldKeysReject?
  ]

/-! ## S1-RETRY-2: Retry Integrity Tag failure rejected typed -/

/-- A client rejects a Retry whose tag byte is flipped and a Retry whose tag was computed over
the Retry Source Connection ID instead of the preserved original Destination Connection ID with
`.codec .invalidIntegrityTag`, returning no state or action; the correctly tagged packet is
accepted as the positive control in the same group, and the RFC 9001 Appendix A.4 known-answer
fixture control passes beside it. -/
def integrityCases : List CheckCase :=
  let createRes := createResult clientConfig clientHelloScript
  let st0? := resultState? createRes
  let validBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let tamperedBytes? := validBytes?.map flipLastByte
  let wrongOdBytes? := retryPacketWithTagOver? retryScid clientScid retryScid retryToken
  let validRes? := stepBytesOn? st0? clientHelloScript t1 validBytes?
  [ checkEq "integrity/a.4-fixture-control" (some a4RetryTag)
      (fixtureRetryTag? a4Od a4RetryNoTag)
  ]
  ++ errorStepChecks "integrity/tampered" st0? clientHelloScript t1 tamperedBytes?
      (.codec .invalidIntegrityTag)
  ++ errorStepChecks "integrity/wrong-odcid" st0? clientHelloScript t1 wrongOdBytes?
      (.codec .invalidIntegrityTag)
  ++ [ checkEq "integrity/control/result" (some (none : Option ConnectionError))
        (validRes?.map resultError?)
     , checkEq "integrity/control/active-dcid" (some retryScid)
        (fieldOfResult? validRes? (fun st => st.activeDcid))
     , checkEq "integrity/control/retry-source-cid" (some (some retryScid))
        (fieldOfResult? validRes? (fun st => st.retrySourceCid))
     ]

/-! ## S1-RETRY-3: malformed Retry rejected with exact typed causes -/

/-- A client rejects malformed Retry packets with exact typed causes and emits no action:
truncated header or tag, unsupported version, empty token, empty Retry Source Connection ID,
Retry Destination Connection ID differing from the client's Initial Source Connection ID, and
Retry Source Connection ID equal to the client's original Destination Connection ID. A valid
Retry is accepted as the positive control in the same group. -/
def malformedCases : List CheckCase :=
  let createRes := createResult clientConfig clientHelloScript
  let st0? := resultState? createRes
  let minimalTruncated : Bytes := [0xF0, 0x00, 0x00, 0x00, 0x01]
  let shortTag : Bytes :=
    [0xF0, 0x00, 0x00, 0x00, 0x01]
      ++ [UInt8.ofNat clientScid.length] ++ clientScid
      ++ [UInt8.ofNat retryScid.length] ++ retryScid
      ++ List.replicate 15 (0 : UInt8)
  let validBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let unsupportedVersion? := validBytes?.map (fun bs =>
    bs.take 1 ++ [0x00, 0x00, 0x00, 0x02] ++ bs.drop 5)
  let emptyToken? := retryPacketWithTagOver? originalDcid clientScid retryScid []
  let emptyScid? := retryPacketWithTagOver? originalDcid clientScid [] retryToken
  let wrongDcid? := retryPacketWithTagOver? originalDcid serverScid retryScid retryToken
  let scidEqualsOd? := retryPacketWithTagOver? originalDcid clientScid originalDcid retryToken
  let validRes? := stepBytesOn? st0? clientHelloScript t1 validBytes?
  errorStepChecks "malformed/truncated-minimal" st0? clientHelloScript t1
      (some minimalTruncated) (.codec .truncated)
  ++ errorStepChecks "malformed/truncated-tag" st0? clientHelloScript t1
      (some shortTag) (.codec .truncated)
  ++ errorStepChecks "malformed/unsupported-version" st0? clientHelloScript t1
      unsupportedVersion? (.codec .unsupportedVersion)
  ++ errorStepChecks "malformed/empty-token" st0? clientHelloScript t1
      emptyToken? (.codec .invalidTokenLength)
  ++ errorStepChecks "malformed/empty-scid" st0? clientHelloScript t1
      emptyScid? (.codec .invalidCidLength)
  ++ errorStepChecks "malformed/wrong-dcid" st0? clientHelloScript t1
      wrongDcid? (.codec .invalidHeader)
  ++ errorStepChecks "malformed/scid-equals-original-dcid" st0? clientHelloScript t1
      scidEqualsOd? (.codec .invalidHeader)
  ++ [ checkEq "malformed/control/result" (some (none : Option ConnectionError))
        (validRes?.map resultError?)
     , checkEq "malformed/control/active-dcid" (some retryScid)
        (fieldOfResult? validRes? (fun st => st.activeDcid))
     ]

/-! ## S1-RETRY-4: duplicate and unexpected Retry rejected typed -/

/-- A client created with `retrySourceCid` already present, a client that already accepted one
Retry, a server-role engine, and a client that has already processed a server Initial each
reject a Retry with `.invalidState`, returning no state or action; the server-Initial exchange
and the first accepted Retry are asserted inside the same group. -/
def duplicateUnexpectedCases : List CheckCase :=
  let createRes := createResult clientConfig clientHelloScript
  let st0? := resultState? createRes
  let retryBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let priorConfig : Config := { clientConfig with retrySourceCid := some retryScid2 }
  let priorCreate := createResult priorConfig clientHelloScript
  let priorSt? := resultState? priorCreate
  let priorChecks :=
    [ checkEq "duplicate/prior/create-result" (some (none : Option ConnectionError))
        (some (resultError? priorCreate))
    ]
    ++ errorStepChecks "duplicate/prior" priorSt? clientHelloScript t1 retryBytes?
        .invalidState
  let firstRes? := stepBytesOn? st0? clientHelloScript t1 retryBytes?
  let firstSt? := firstRes?.bind resultState?
  let secondBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid2 retryToken
  let afterAcceptChecks :=
    [ checkEq "duplicate/after-accept/first-result" (some (none : Option ConnectionError))
        (firstRes?.map resultError?)
    , checkEq "duplicate/after-accept/first-active-dcid" (some retryScid)
        (fieldOfResult? firstRes? (fun st => st.activeDcid))
    ]
    ++ errorStepChecks "duplicate/after-accept" firstSt? clientHelloScript t2 secondBytes?
        .invalidState
  let serverTp : TransportParameters := tpFor serverScid (some originalDcid) none
  let serverConfig : Config :=
    { role := .server
      localTransportParameters := serverTp
      initialDcid := originalDcid
      localInitialScid := serverScid
      originalDcid := originalDcid
      alpnProtocols := [h3] }
  let serverScript : FakeScript := { startReply := .ok [] }
  let serverCreate := createResult serverConfig serverScript
  let serverSt? := resultState? serverCreate
  let serverRetryBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let serverChecks :=
    [ checkEq "unexpected/server/create-result" (some (none : Option ConnectionError))
        (some (resultError? serverCreate))
    ]
    ++ errorStepChecks "unexpected/server" serverSt? serverScript t1 serverRetryBytes?
        .invalidState
  let serverInit? := serverInitialDatagram? originalDcid serverScid sInit
  let initRes? := stepBytesOn? st0? clientHelloScript t1 serverInit?
  let initSt? := initRes?.bind resultState?
  let afterInitRetryBytes? :=
    retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let afterInitialChecks :=
    [ checkEq "unexpected/after-initial/initial-result" (some (none : Option ConnectionError))
        (initRes?.map resultError?)
    , checkEq "unexpected/after-initial/peer-scid" (some serverScid)
        (fieldOfResult? initRes? (fun st => st.peerInitialScid))
    ]
    ++ errorStepChecks "unexpected/after-initial" initSt? clientHelloScript t2
        afterInitRetryBytes? .invalidState
  priorChecks ++ afterAcceptChecks ++ serverChecks ++ afterInitialChecks

/-! ## S1-RETRY-5: original DCID preserved and Retry SCID adopted for TP validation -/

private structure RetryCompletion where
  createRes : Except ConnectionError (State FakeSession × List Action)
  retryRes? : Option (Except ConnectionError (State FakeSession × List Action))
  completionRes? : Option (Except ConnectionError (State FakeSession × List Action))

private def retryCompletionRun (serverTp : TransportParameters) : RetryCompletion :=
  let script := completionScript serverTp
  let createRes := createResult clientConfig script
  let st0? := resultState? createRes
  let retryBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let retryRes? := stepBytesOn? st0? script t1 retryBytes?
  let retrySt? := match retryRes? with
    | some r => resultState? r
    | none => none
  let serverInit? := serverInitialDatagram? retryScid serverScid sInit
  let completionRes? := stepBytesOn? retrySt? script t2 serverInit?
  { createRes := createRes, retryRes? := retryRes?, completionRes? := completionRes? }

private def validCompletionCases : List CheckCase :=
  let serverTp := tpFor serverScid (some originalDcid) (some retryScid)
  let run := retryCompletionRun serverTp
  let retrySt? := run.retryRes?.bind resultState?
  let compSt? := run.completionRes?.bind resultState?
  [ checkEq "tp/valid/create-result" (some (none : Option ConnectionError))
      (some (resultError? run.createRes))
  , checkEq "tp/valid/retry-result" (some (none : Option ConnectionError))
      (run.retryRes?.map resultError?)
  , checkEq "tp/valid/retry-active-dcid" (some retryScid)
      (retrySt?.map (fun st => st.activeDcid))
  , checkEq "tp/valid/retry-source-cid" (some (some retryScid))
      (retrySt?.map (fun st => st.retrySourceCid))
  , checkEq "tp/valid/retry-original-dcid" (some originalDcid)
      (retrySt?.map (fun st => st.originalDcid))
  , checkEq "tp/valid/completion-result" (some (none : Option ConnectionError))
      (run.completionRes?.map resultError?)
  , checkEq "tp/valid/status" (some .established)
      (compSt?.map (fun st => st.status))
  , checkEq "tp/valid/peer-transport-parameters" (some (some serverTp))
      (compSt?.map (fun st => st.peerTransportParameters))
  , checkEq "tp/valid/no-close" (some (none : Option CloseInfo))
      (compSt?.map (fun st => st.closeInfo))
  , checkEq "tp/valid/original-dcid-preserved" (some originalDcid)
      (compSt?.map (fun st => st.originalDcid))
  , checkEq "tp/valid/retry-source-cid-preserved" (some (some retryScid))
      (compSt?.map (fun st => st.retrySourceCid))
  ]

private def invalidCompletionCases (label : String) (serverTp : TransportParameters) :
    List CheckCase :=
  let run := retryCompletionRun serverTp
  let retrySt? := run.retryRes?.bind resultState?
  let compSt? := run.completionRes?.bind resultState?
  [ checkEq s!"{label}/retry-result" (some (none : Option ConnectionError))
      (run.retryRes?.map resultError?)
  , checkEq s!"{label}/retry-active-dcid" (some retryScid)
      (retrySt?.map (fun st => st.activeDcid))
  , checkEq s!"{label}/completion-result" (some (none : Option ConnectionError))
      (run.completionRes?.map resultError?)
  , checkEq s!"{label}/close-code" (some (some 0x08))
      (compSt?.map (fun st => st.closeInfo.map (fun info => info.errorCode)))
  , checkEq s!"{label}/close-source" (some (some CloseSource.transportError))
      (compSt?.map (fun st => st.closeInfo.map (fun info => info.source)))
  , checkEq s!"{label}/status" (some .closed)
      (compSt?.map (fun st => st.status))
  ]

def transportParameterCases : List CheckCase :=
  validCompletionCases
  ++ invalidCompletionCases "tp/bad-original-dcid"
      (tpFor serverScid (some retryScid) (some retryScid))
  ++ invalidCompletionCases "tp/wrong-retry-scid"
      (tpFor serverScid (some originalDcid) (some wrongScid))
  ++ invalidCompletionCases "tp/missing-retry-scid"
      (tpFor serverScid (some originalDcid) none)

/-! ## S1-RETRY-6: pure driver event/action surface unchanged for Retry -/

/-- Retry handling reaches the engine solely through the existing `Event.receiveDatagram` event
and returns actions drawn only from the existing `Action.sendDatagram` constructor. -/
def eventSurfaceCases : List CheckCase :=
  let createRes := createResult clientConfig clientHelloScript
  let st0? := resultState? createRes
  let retryBytes? := retryPacketWithTagOver? originalDcid clientScid retryScid retryToken
  let retryEvent? : Option Event := retryBytes?.map (fun bytes => .receiveDatagram bytes)
  let stepRes? := stepEventOn? st0? clientHelloScript t1 retryEvent?
  let acts? := actionsOfResult? stepRes?
  [ checkEq "surface/create-result" (some (none : Option ConnectionError))
      (some (resultError? createRes))
  , checkEq "surface/retry-step-result" (some (none : Option ConnectionError))
      (stepRes?.map resultError?)
  , checkEq "surface/actions-only-send-datagram" (some true)
      (acts?.map allSendDatagrams)
  , checkEq "surface/actions-have-datagram" (some true)
      (acts?.map (fun actions => decide (sendDatagrams actions != [])))
  , checkEq "surface/result-active-dcid" (some retryScid)
      (fieldOfResult? stepRes? (fun st => st.activeDcid))
  ]

def groups : List CheckGroup :=
  [ { name := "contract/connection-engine/retry-adopt", cases := adoptCases }
  , { name := "contract/connection-engine/retry-integrity", cases := integrityCases }
  , { name := "contract/connection-engine/retry-malformed", cases := malformedCases }
  , { name := "contract/connection-engine/retry-duplicate-unexpected",
      cases := duplicateUnexpectedCases }
  , { name := "contract/connection-engine/retry-transport-params",
      cases := transportParameterCases }
  , { name := "contract/connection-engine/retry-event-surface",
      cases := eventSurfaceCases }
  ]

end Retry
end ConnectionEngine
end Contracts
end QuicCheck
