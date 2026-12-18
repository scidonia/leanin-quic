import Quic.Handshake
import QuicCheck.Check

/-!
# TLS handshake seam check vectors

Public `Quic.Handshake` checks over a pure scripted fake handshake session: phase-tagged output
ordering and arbitrary chunk boundaries, traffic-secret events with phase/direction/suite,
completion with absent versus present-empty peer extension payloads and selected ALPN, alert and
`KeyUpdate` error surfacing paired with valid controls, and `outputList`/`secretList` extraction.
-/

namespace QuicCheck
namespace Vectors
namespace Handshake

open Quic
open QuicCheck

/-- One scripted reply from the fake handshake session. -/
inductive FakeReply where
  | events (events : List HandshakeEvent)
  | fail (error : HandshakeError)
  deriving Repr, DecidableEq, BEq

/-- Replies scripted for each fake handshake operation. -/
structure FakeScript where
  startReply : FakeReply := .events []
  feedReplies : List FakeReply := []
  drainReply : FakeReply := .events []
  abortReply : FakeReply := .events []
  deriving Repr, DecidableEq, BEq

/-- Pure state of the scripted fake handshake session. -/
structure FakeHandshakeState where
  config : Option HandshakeConfig := none
  fed : List (TlsPhase × Bytes) := []
  pendingFeeds : List FakeReply := []
  drainReply : FakeReply := .events []
  abortReply : FakeReply := .events []
  aborted : Bool := false
  deriving Repr, DecidableEq, BEq

private def fakeFeed (state : FakeHandshakeState) (phase : TlsPhase) (bytes : Bytes) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  let recorded := { state with fed := state.fed ++ [(phase, bytes)] }
  match state.pendingFeeds with
  | reply :: rest =>
      let updated := { recorded with pendingFeeds := rest }
      match reply with
      | .events events => .ok (updated, events)
      | .fail error => .error error
  | [] =>
      .ok (recorded, [HandshakeEvent.output phase bytes])

private def fakeDrain (state : FakeHandshakeState) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  match state.drainReply with
  | .events events => .ok (state, events)
  | .fail error => .error error

private def fakeAbort (state : FakeHandshakeState) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  let updated := { state with aborted := true }
  match state.abortReply with
  | .events events => .ok (updated, events)
  | .fail error => .error error

/-- A scripted fake handshake session. -/
def scriptedHandshake (script : FakeScript) : Quic.Handshake FakeHandshakeState where
  start := fun config =>
    match script.startReply with
    | .events events =>
        .ok ({ config := some config
               fed := []
               pendingFeeds := script.feedReplies
               drainReply := script.drainReply
               abortReply := script.abortReply
               aborted := false }, events)
    | .fail error => .error error
  feed := fakeFeed
  drain := fakeDrain
  abort := fakeAbort

/-- The default scripted fake handshake session; each feed echoes its chunk as an output event. -/
def fakeHandshake : Quic.Handshake FakeHandshakeState := scriptedHandshake {}

private def errResult (e : HandshakeError) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  .error e

private def outputOf (r : Except HandshakeError (FakeHandshakeState × List HandshakeEvent)) :
    List (TlsPhase × Bytes) :=
  match r with
  | .ok (_, events) => HandshakeEvent.outputList events
  | .error _ => []

private def secretOf (r : Except HandshakeError (FakeHandshakeState × List HandshakeEvent)) :
    List TrafficSecret :=
  match r with
  | .ok (_, events) => HandshakeEvent.secretList events
  | .error _ => []

private def stateOf (r : Except HandshakeError (FakeHandshakeState × List HandshakeEvent)) :
    Option FakeHandshakeState :=
  match r with
  | .ok (state, _) => some state
  | .error _ => none

private def configOf (r : Except HandshakeError (FakeHandshakeState × List HandshakeEvent)) :
    Option HandshakeConfig :=
  match stateOf r with
  | some state => state.config
  | none => none

private def completeList (events : List HandshakeEvent) : List HandshakeComplete :=
  events.filterMap fun
    | .complete completion => some completion
    | _ => none

private def completeOf (r : Except HandshakeError (FakeHandshakeState × List HandshakeEvent)) :
    List HandshakeComplete :=
  match r with
  | .ok (_, events) => completeList events
  | .error _ => []

private def runFeeds (h : Quic.Handshake FakeHandshakeState) (state : FakeHandshakeState)
    (chunks : List (TlsPhase × Bytes)) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  match chunks with
  | [] => .ok (state, [])
  | chunk :: rest =>
      match h.feed state chunk.1 chunk.2 with
      | .error e => .error e
      | .ok (state', events) =>
          match runFeeds h state' rest with
          | .error e => .error e
          | .ok (state'', events') => .ok (state'', events ++ events')

private def startAndFeed (script : FakeScript) (config : HandshakeConfig)
    (phase : TlsPhase) (bytes : Bytes) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, _) => h.feed state phase bytes

private def startAndAbort (script : FakeScript) (config : HandshakeConfig) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, _) => h.abort state

private def configClient : HandshakeConfig :=
  { role := .client
    offeredCipherSuites := [.aes128GcmSha256, .chacha20Poly1305Sha256]
    localTransportParameters := some []
    alpnProtocols := [[0x68, 0x33]] }

private def secretHandshake : TrafficSecret :=
  { phase := .handshake
    direction := .client
    suite := .aes128GcmSha256
    secret := List.replicate 32 (0x11 : UInt8) }

private def secretApplication : TrafficSecret :=
  { phase := .application
    direction := .server
    suite := .chacha20Poly1305Sha256
    secret := List.replicate 32 (0x22 : UInt8) }

private def completionAbsent : HandshakeComplete :=
  { peerTransportParameters := none, selectedAlpn := some [0x68, 0x33] }

private def completionPresentEmpty : HandshakeComplete :=
  { peerTransportParameters := some [], selectedAlpn := none }

private def completionPresentEmptyAlpn : HandshakeComplete :=
  { peerTransportParameters := some [0x39], selectedAlpn := some [] }

private def chunkScript : List (TlsPhase × Bytes) :=
  [ (.plaintext, [0x01])
  , (.plaintext, [0x02, 0x03])
  , (.handshake, [0x0b])
  , (.application, [0x04, 0x05]) ]

/-- Phase-tagged output ordering, arbitrary chunk boundaries, and local payload presence. -/
def phaseOutputCases : List CheckCase :=
  let absentConfig := { configClient with localTransportParameters := none }
  let emptyConfig := { configClient with localTransportParameters := some [] }
  let absentResult := fakeHandshake.start absentConfig
  let emptyResult := fakeHandshake.start emptyConfig
  let chunkedResult :=
    match fakeHandshake.start configClient with
    | .error e => .error e
    | .ok (state, _) => runFeeds fakeHandshake state chunkScript
  let script : FakeScript :=
    { startReply := .events [HandshakeEvent.output .plaintext [0x01, 0x00]]
      feedReplies :=
        [.events
          [ HandshakeEvent.output .handshake [0x02]
          , HandshakeEvent.secret secretHandshake
          , HandshakeEvent.output .application [0x03] ]] }
  let scripted := scriptedHandshake script
  let scriptedStart := scripted.start configClient
  let scriptedFeed :=
    match scriptedStart with
    | .error e => .error e
    | .ok (state, _) => scripted.feed state .plaintext [0x00, 0x00]
  [ checkEq "config/client-recorded" (some configClient) (configOf (fakeHandshake.start configClient))
  , checkEq "config/absent-recorded" (some absentConfig) (configOf absentResult)
  , checkEq "config/present-empty-recorded" (some emptyConfig) (configOf emptyResult)
  , checkEq "config/absent-distinct-present-empty" false
      (some absentConfig == some emptyConfig)
  , checkEq "chunks/output-order-and-boundaries" chunkScript (outputOf chunkedResult)
  , checkEq "chunks/fed-recorded-exactly" chunkScript
      (match stateOf chunkedResult with
       | some state => state.fed
       | none => [])
  , checkEq "scripted/start-output-order" [(.plaintext, [0x01, 0x00])]
      (outputOf scriptedStart)
  , checkEq "scripted/feed-output-order"
      [(.handshake, [0x02]), (.application, [0x03])]
      (outputOf scriptedFeed)
  , checkEq "scripted/feed-secret-extraction" [secretHandshake] (secretOf scriptedFeed)
  , checkEq "scripted/fed-input-recorded" [(.plaintext, [0x00, 0x00])]
      (match stateOf scriptedFeed with
       | some state => state.fed
       | none => [])
  ]

/-- Traffic-secret events preserve phase, direction, suite, payload, and order. -/
def secretCases : List CheckCase :=
  let events : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret secretHandshake
    , HandshakeEvent.secret secretApplication
    , HandshakeEvent.complete completionAbsent
    , HandshakeEvent.output .application [0x05] ]
  let h := scriptedHandshake { drainReply := .events events }
  let drained :=
    match h.start configClient with
    | .error e => .error e
    | .ok (state, _) => h.drain state
  [ checkEq "drain/secret-list" [secretHandshake, secretApplication] (secretOf drained)
  , checkEq "drain/secret-phase-direction-suite"
      [ (.handshake, .client, .aes128GcmSha256)
      , (.application, .server, .chacha20Poly1305Sha256) ]
      (match drained with
       | .ok (_, evs) =>
           (HandshakeEvent.secretList evs).map (fun ts => (ts.phase, ts.direction, ts.suite))
       | .error _ => [])
  , checkEq "drain/secret-payload-lengths" [32, 32]
      (match drained with
       | .ok (_, evs) => (HandshakeEvent.secretList evs).map (fun ts => ts.secret.length)
       | .error _ => [])
  , checkEq "drain/outputs-exclude-secrets"
      [(.plaintext, [0x01]), (.application, [0x05])]
      (outputOf drained)
  ]

/-- Completion keeps absent and present-empty peer payloads and ALPN selections distinct. -/
def completionCases : List CheckCase :=
  let h := scriptedHandshake
    { feedReplies :=
        [ .events [HandshakeEvent.complete completionAbsent]
        , .events [HandshakeEvent.complete completionPresentEmpty]
        , .events [HandshakeEvent.complete completionPresentEmptyAlpn] ] }
  let fed :=
    match h.start configClient with
    | .error e => .error e
    | .ok (state, _) =>
        runFeeds h state
          [ (.handshake, [0x02])
          , (.application, [0x03])
          , (.application, [0x04]) ]
  [ checkEq "complete/events-in-order"
      [completionAbsent, completionPresentEmpty, completionPresentEmptyAlpn]
      (completeOf fed)
  , checkEq "complete/absent-payload" none completionAbsent.peerTransportParameters
  , checkEq "complete/present-empty-payload" (some []) completionPresentEmpty.peerTransportParameters
  , checkEq "complete/payloads-distinct" false
      (completionAbsent.peerTransportParameters == completionPresentEmpty.peerTransportParameters)
  , checkEq "complete/selected-alpn-present" (some [0x68, 0x33]) completionAbsent.selectedAlpn
  , checkEq "complete/selected-alpn-absent" none completionPresentEmpty.selectedAlpn
  , checkEq "complete/selected-alpn-empty" (some []) completionPresentEmptyAlpn.selectedAlpn
  , checkEq "complete/alpn-absent-distinct-empty" false
      (completionPresentEmpty.selectedAlpn == completionPresentEmptyAlpn.selectedAlpn)
  , checkEq "complete/present-payload-value" (some [0x39])
      completionPresentEmptyAlpn.peerTransportParameters
  , checkEq "complete/excluded-from-streams"
      (outputOf fed == [] && secretOf fed == []) true
  ]

/-- Alert and KeyUpdate refusals surface as errors, each paired with a valid control. -/
def errorCases : List CheckCase :=
  let alertRefused := startAndFeed
    { feedReplies := [.fail (.alert 0x70)] } configClient .handshake [0x15]
  let alertControl := startAndFeed
    { feedReplies := [.events [HandshakeEvent.output .handshake [0x01]]] }
    configClient .handshake [0x15]
  let keyUpdateRefused := startAndFeed
    { feedReplies := [.fail .keyUpdate] } configClient .handshake [0x18]
  let keyUpdateControl := startAndFeed
    { feedReplies := [.events [HandshakeEvent.output .application [0x02]]] }
    configClient .application [0x18]
  let abortRefused := startAndAbort
    { abortReply := .fail (.alert 0x50) } configClient
  let abortControl := startAndAbort
    { abortReply := .events [HandshakeEvent.output .application [0x03]] } configClient
  let startRefused := (scriptedHandshake { startReply := .fail (.alert 0x28) }).start configClient
  let startControl := fakeHandshake.start configClient
  [ checkEq "alert/feed-refused" (errResult (.alert 0x70)) alertRefused
  , checkEq "alert/feed-control-ok"
      (match alertControl with | .ok _ => true | .error _ => false) true
  , checkEq "alert/feed-control-output" [(.handshake, [0x01])] (outputOf alertControl)
  , checkEq "keyUpdate/feed-refused" (errResult .keyUpdate) keyUpdateRefused
  , checkEq "keyUpdate/feed-control-ok"
      (match keyUpdateControl with | .ok _ => true | .error _ => false) true
  , checkEq "keyUpdate/feed-control-output" [(.application, [0x02])]
      (outputOf keyUpdateControl)
  , checkEq "alert/abort-refused" (errResult (.alert 0x50)) abortRefused
  , checkEq "alert/abort-control-ok"
      (match abortControl with | .ok _ => true | .error _ => false) true
  , checkEq "alert/abort-control-output" [(.application, [0x03])] (outputOf abortControl)
  , checkEq "alert/abort-control-recorded"
      (match stateOf abortControl with
       | some state => state.aborted
       | none => false) true
  , checkEq "alert/start-refused" (errResult (.alert 0x28)) startRefused
  , checkEq "alert/start-control-ok"
      (match startControl with | .ok _ => true | .error _ => false) true
  , checkEq "alert/start-control-state" (some configClient) (configOf startControl)
  , checkEq "keyUpdate/distinct-from-alert" false
      (HandshakeError.keyUpdate == HandshakeError.alert 0x0a)
  ]

/-- `outputList` and `secretList` filter by event kind, preserving order and duplicates. -/
def extractionCases : List CheckCase :=
  let events : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret secretHandshake
    , HandshakeEvent.output .handshake [0x02]
    , HandshakeEvent.complete completionPresentEmpty
    , HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret secretApplication ]
  [ checkEq "output/list-order-and-duplicates"
      [ (.plaintext, [0x01])
      , (.handshake, [0x02])
      , (.plaintext, [0x01]) ]
      (HandshakeEvent.outputList events)
  , checkEq "secret/list-order" [secretHandshake, secretApplication]
      (HandshakeEvent.secretList events)
  , checkEq "output/all-four-phases"
      [ (.plaintext, [0x01])
      , (.early, [0x02])
      , (.handshake, [0x03])
      , (.application, [0x04]) ]
      (HandshakeEvent.outputList
        [ HandshakeEvent.output .plaintext [0x01]
        , HandshakeEvent.output .early [0x02]
        , HandshakeEvent.output .handshake [0x03]
        , HandshakeEvent.output .application [0x04] ])
  , checkEq "extract/empty-output" []
      (HandshakeEvent.outputList ([] : List HandshakeEvent))
  , checkEq "extract/empty-secret" []
      (HandshakeEvent.secretList ([] : List HandshakeEvent))
  , checkEq "extract/outputs-only-no-secrets" []
      (HandshakeEvent.secretList
        [ HandshakeEvent.complete completionAbsent
        , HandshakeEvent.output .application [0x05] ])
  , checkEq "extract/secrets-only-no-outputs" []
      (HandshakeEvent.outputList
        [ HandshakeEvent.secret secretHandshake
        , HandshakeEvent.complete completionAbsent ])
  ]

def groups : List CheckGroup :=
  [ { name := "handshake/phase-output", cases := phaseOutputCases }
  , { name := "handshake/secrets", cases := secretCases }
  , { name := "handshake/completion", cases := completionCases }
  , { name := "handshake/errors", cases := errorCases }
  , { name := "handshake/extraction", cases := extractionCases }
  ]

end Handshake
end Vectors
end QuicCheck
