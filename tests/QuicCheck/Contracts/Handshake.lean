import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Handshake

/-!
# Behavior contracts for `Quic.Handshake`

Public-API scenarios over the pure scripted fake handshake session: phase-tagged output ordering
and arbitrary chunk boundaries, traffic-secret events preserving phase, direction, suite, and
payload, completion retaining absent versus present-empty transport-parameters payloads and ALPN
selections, alert and `KeyUpdate` refusals paired with valid controls, and `outputList` /
`secretList` extraction semantics.
-/

namespace QuicCheck
namespace Contracts
namespace Handshake

open Quic
open QuicCheck
open QuicCheck.Vectors.Handshake

private def clientConfig : HandshakeConfig :=
  { role := .client
    offeredCipherSuites := [.aes128GcmSha256, .chacha20Poly1305Sha256]
    localTransportParameters := some []
    alpnProtocols := [[0x68, 0x33]] }

private def secretHsClientAes : TrafficSecret :=
  { phase := .handshake
    direction := .client
    suite := .aes128GcmSha256
    secret := List.replicate 32 (0x11 : UInt8) }

private def secretAppServerCha : TrafficSecret :=
  { phase := .application
    direction := .server
    suite := .chacha20Poly1305Sha256
    secret := List.replicate 32 (0x22 : UInt8) }

private def secretAppServerAes : TrafficSecret :=
  { phase := .application
    direction := .server
    suite := .aes128GcmSha256
    secret := [0x33, 0x34, 0x35] }

private def secretHsClientCha : TrafficSecret :=
  { phase := .handshake
    direction := .client
    suite := .chacha20Poly1305Sha256
    secret := [0x44, 0x45] }

private def completionAbsent : HandshakeComplete :=
  { peerTransportParameters := none, selectedAlpn := none }

private def completionEmptyParamsNonEmptyAlpn : HandshakeComplete :=
  { peerTransportParameters := some [], selectedAlpn := some [0x68, 0x33] }

private def completionNonEmptyParamsEmptyAlpn : HandshakeComplete :=
  { peerTransportParameters := some [0x39], selectedAlpn := some [] }

private def errResult (e : HandshakeError) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  .error e

private def outputOf (r : Except HandshakeError (FakeHandshakeState × List HandshakeEvent)) :
    Option (List (TlsPhase × Bytes)) :=
  match r with
  | .ok (_, events) => some (HandshakeEvent.outputList events)
  | .error _ => none

private def completionList (events : List HandshakeEvent) : List HandshakeComplete :=
  events.filterMap fun
    | .complete completion => some completion
    | _ => none

private def outputsOf (events : Option (List HandshakeEvent)) :
    Option (List (TlsPhase × Bytes)) :=
  events.map HandshakeEvent.outputList

private def secretsOf (events : Option (List HandshakeEvent)) :
    Option (List TrafficSecret) :=
  events.map HandshakeEvent.secretList

private def completionsOf (events : Option (List HandshakeEvent)) :
    Option (List HandshakeComplete) :=
  events.map completionList

private def secretFields (ts : TrafficSecret) :
    TlsPhase × Direction × CipherSuite × Bytes :=
  (ts.phase, ts.direction, ts.suite, ts.secret)

private structure FeedTrace where
  startEvents : List HandshakeEvent
  feedEvents : List (List HandshakeEvent)

private def feedChunks (h : Quic.Handshake FakeHandshakeState) (state : FakeHandshakeState)
    (chunks : List (TlsPhase × Bytes)) :
    Except HandshakeError (FakeHandshakeState × List (List HandshakeEvent)) :=
  match chunks with
  | [] => .ok (state, [])
  | (phase, bytes) :: rest =>
      match h.feed state phase bytes with
      | .error e => .error e
      | .ok (state', events) =>
          match feedChunks h state' rest with
          | .error e => .error e
          | .ok (finalState, stepEvents) => .ok (finalState, events :: stepEvents)

private def startThenFeed (h : Quic.Handshake FakeHandshakeState) (config : HandshakeConfig)
    (chunks : List (TlsPhase × Bytes)) : Except HandshakeError FeedTrace :=
  match h.start config with
  | .error e => .error e
  | .ok (state, startEvents) =>
      match feedChunks h state chunks with
      | .error e => .error e
      | .ok (_, feedEvents) => .ok { startEvents := startEvents, feedEvents := feedEvents }

private def startFeed (script : FakeScript) (config : HandshakeConfig)
    (chunks : List (TlsPhase × Bytes)) : Except HandshakeError FeedTrace :=
  startThenFeed (scriptedHandshake script) config chunks

private def startThenFeedOne (h : Quic.Handshake FakeHandshakeState) (config : HandshakeConfig)
    (phase : TlsPhase) (bytes : Bytes) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  match h.start config with
  | .error e => .error e
  | .ok (state, _) => h.feed state phase bytes

private def startEventsOf (r : Except HandshakeError FeedTrace) :
    Option (List HandshakeEvent) :=
  match r with
  | .ok trace => some trace.startEvents
  | .error _ => none

private def stepOutputsOf (r : Except HandshakeError FeedTrace) :
    Option (List (List (TlsPhase × Bytes))) :=
  match r with
  | .ok trace => some (trace.feedEvents.map HandshakeEvent.outputList)
  | .error _ => none

private def combinedEventsOf (r : Except HandshakeError FeedTrace) :
    Option (List HandshakeEvent) :=
  match r with
  | .ok trace => some (trace.startEvents ++ trace.feedEvents.flatten)
  | .error _ => none

private structure FeedDrainTrace where
  startEvents : List HandshakeEvent
  feedEvents : List (List HandshakeEvent)
  drainEvents : List HandshakeEvent

private def startFeedDrain (script : FakeScript) (config : HandshakeConfig)
    (chunks : List (TlsPhase × Bytes)) : Except HandshakeError FeedDrainTrace :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, startEvents) =>
      match feedChunks h state chunks with
      | .error e => .error e
      | .ok (state', feedEvents) =>
          match h.drain state' with
          | .error e => .error e
          | .ok (_, drainEvents) =>
              .ok { startEvents := startEvents, feedEvents := feedEvents,
                    drainEvents := drainEvents }

private def feedEventsAt (r : Except HandshakeError FeedDrainTrace) (index : Nat) :
    Option (List HandshakeEvent) :=
  match r with
  | .ok trace => trace.feedEvents[index]?
  | .error _ => none

private def feedEventsAllOf (r : Except HandshakeError FeedDrainTrace) :
    Option (List HandshakeEvent) :=
  match r with
  | .ok trace => some trace.feedEvents.flatten
  | .error _ => none

private def drainEventsOf (r : Except HandshakeError FeedDrainTrace) :
    Option (List HandshakeEvent) :=
  match r with
  | .ok trace => some trace.drainEvents
  | .error _ => none

private def feedStepSecretsOf (r : Except HandshakeError FeedDrainTrace) :
    Option (List (List TrafficSecret)) :=
  match r with
  | .ok trace => some (trace.feedEvents.map HandshakeEvent.secretList)
  | .error _ => none

private def startThenDrain (script : FakeScript) (config : HandshakeConfig) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, _) => h.drain state

private def startThenAbort (script : FakeScript) (config : HandshakeConfig) :
    Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
  let h := scriptedHandshake script
  match h.start config with
  | .error e => .error e
  | .ok (state, _) => h.abort state

/-- Phase-tagged output pairs follow the supplied order and exact phases and bytes across empty,
one-byte, and multi-byte chunks, and scripted start and feed replies keep their output order while
non-output events stay out of `outputList`. -/
def phaseOutputCases : List CheckCase :=
  let echoChunks : List (TlsPhase × Bytes) :=
    [ (.plaintext, [])
    , (.plaintext, [0x01])
    , (.handshake, [0x02, 0x03])
    , (.handshake, [])
    , (.application, [0x04, 0x05, 0x06])
    , (.application, [])
    , (.plaintext, [0x07, 0x08]) ]
  let echoTrace := startThenFeed fakeHandshake clientConfig echoChunks
  let emptyChunkTrace := startThenFeed fakeHandshake clientConfig [(.application, [])]
  let singleChunkTrace := startThenFeed fakeHandshake clientConfig [(.application, [0x09])]
  let scriptedChunks : List (TlsPhase × Bytes) :=
    [ (.plaintext, [0xaa])
    , (.handshake, [0xbb, 0xcc])
    , (.application, [0xdd, 0xee]) ]
  let phaseScript : FakeScript :=
    { startReply := .events
        [ HandshakeEvent.output .plaintext [0x01]
        , HandshakeEvent.output .plaintext [0x01, 0x02] ]
      feedReplies :=
        [ .events [HandshakeEvent.output .plaintext [0x10]]
        , .events
            [ HandshakeEvent.output .handshake [0x20]
            , HandshakeEvent.secret secretHsClientAes
            , HandshakeEvent.output .handshake [0x21, 0x22] ]
        , .events [HandshakeEvent.output .application [0x30]] ] }
  let scriptedTrace := startFeed phaseScript clientConfig scriptedChunks
  let scriptedSingleTrace :=
    startFeed
      { feedReplies := [.events [HandshakeEvent.output .handshake [0x55]]] }
      clientConfig [(.plaintext, [0x00])]
  [ checkEq "echo/start-output" (some []) (outputsOf (startEventsOf echoTrace))
  , checkEq "echo/each-step-output"
      (some (echoChunks.map (fun pair => [pair])))
      (stepOutputsOf echoTrace)
  , checkEq "echo/combined-output" (some echoChunks) (outputsOf (combinedEventsOf echoTrace))
  , checkEq "echo/empty-chunk-retained" (some [(.application, [])])
      (outputsOf (combinedEventsOf emptyChunkTrace))
  , checkEq "echo/single-chunk-control"
      (some [[(.application, [0x09])]])
      (stepOutputsOf singleChunkTrace)
  , checkEq "echo/single-chunk-combined" (some [(.application, [0x09])])
      (outputsOf (combinedEventsOf singleChunkTrace))
  , checkEq "scripted/start-output"
      (some [(.plaintext, [0x01]), (.plaintext, [0x01, 0x02])])
      (outputsOf (startEventsOf scriptedTrace))
  , checkEq "scripted/each-step-output"
      (some
        [ [(.plaintext, [0x10])]
        , [(.handshake, [0x20]), (.handshake, [0x21, 0x22])]
        , [(.application, [0x30])] ])
      (stepOutputsOf scriptedTrace)
  , checkEq "scripted/combined-output"
      (some
        [ (.plaintext, [0x01])
        , (.plaintext, [0x01, 0x02])
        , (.plaintext, [0x10])
        , (.handshake, [0x20])
        , (.handshake, [0x21, 0x22])
        , (.application, [0x30]) ])
      (outputsOf (combinedEventsOf scriptedTrace))
  , checkEq "scripted/single-chunk-control"
      (some [[(.handshake, [0x55])]])
      (stepOutputsOf scriptedSingleTrace)
  ]

/-- Traffic-secret events returned through feed and drain preserve every record field, order,
and duplicates while remaining absent from `outputList`; a feed without secrets yields an empty
`secretList` beside its adjacent output. -/
def secretCases : List CheckCase :=
  let secretScript : FakeScript :=
    { feedReplies :=
        [ .events
            [ HandshakeEvent.output .handshake [0x01]
            , HandshakeEvent.secret secretHsClientAes
            , HandshakeEvent.secret secretAppServerCha
            , HandshakeEvent.secret secretAppServerCha ]
        , .events
            [ HandshakeEvent.secret secretAppServerAes
            , HandshakeEvent.output .application [0x02]
            , HandshakeEvent.secret secretHsClientCha ]
        ]
      drainReply := .events
        [ HandshakeEvent.secret secretHsClientCha
        , HandshakeEvent.secret secretHsClientAes
        , HandshakeEvent.output .application [0x03] ] }
  let trace := startFeedDrain secretScript clientConfig
    [ (.handshake, [0xaa]), (.application, [0xbb, 0xcc]) ]
  let controlScript : FakeScript :=
    { feedReplies := [.events [HandshakeEvent.output .application [0x09]]] }
  let controlTrace := startFeedDrain controlScript clientConfig [(.application, [0x00])]
  [ checkEq "feed/step-secret-lists"
      (some
        [ [secretHsClientAes, secretAppServerCha, secretAppServerCha]
        , [secretAppServerAes, secretHsClientCha] ])
      (feedStepSecretsOf trace)
  , checkEq "feed/step-0-field-bindings"
      (some
        [ (.handshake, .client, .aes128GcmSha256, List.replicate 32 (0x11 : UInt8))
        , (.application, .server, .chacha20Poly1305Sha256, List.replicate 32 (0x22 : UInt8))
        , (.application, .server, .chacha20Poly1305Sha256, List.replicate 32 (0x22 : UInt8)) ])
      ((secretsOf (feedEventsAt trace 0)).map (fun secrets => secrets.map secretFields))
  , checkEq "feed/step-1-field-bindings"
      (some
        [ (.application, .server, .aes128GcmSha256, [0x33, 0x34, 0x35])
        , (.handshake, .client, .chacha20Poly1305Sha256, [0x44, 0x45]) ])
      ((secretsOf (feedEventsAt trace 1)).map (fun secrets => secrets.map secretFields))
  , checkEq "drain/secret-list"
      (some [secretHsClientCha, secretHsClientAes])
      (secretsOf (drainEventsOf trace))
  , checkEq "drain/field-bindings"
      (some
        [ (.handshake, .client, .chacha20Poly1305Sha256, [0x44, 0x45])
        , (.handshake, .client, .aes128GcmSha256, List.replicate 32 (0x11 : UInt8)) ])
      ((secretsOf (drainEventsOf trace)).map (fun secrets => secrets.map secretFields))
  , checkEq "feed/outputs-exclude-secrets"
      (some [(.handshake, [0x01]), (.application, [0x02])])
      (outputsOf (feedEventsAllOf trace))
  , checkEq "drain/outputs-exclude-secrets" (some [(.application, [0x03])])
      (outputsOf (drainEventsOf trace))
  , checkEq "control/no-secrets" (some []) (secretsOf (feedEventsAt controlTrace 0))
  , checkEq "control/output-retained" (some [(.application, [0x09])])
      (outputsOf (feedEventsAllOf controlTrace))
  ]

/-- Scripted completion events preserve exact absent, present-empty, and non-empty
transport-parameters payloads and ALPN selections in emission order, remain distinct across
absent and present-empty values, and stay out of both extraction lists; mixed replies beside
adjacent output and secret events keep each extraction to its own event kind. -/
def completionCases : List CheckCase :=
  let completionScript : FakeScript :=
    { feedReplies :=
        [ .events [HandshakeEvent.complete completionAbsent]
        , .events
            [ HandshakeEvent.output .handshake [0x0a]
            , HandshakeEvent.complete completionEmptyParamsNonEmptyAlpn
            , HandshakeEvent.secret secretHsClientAes ]
        , .events [HandshakeEvent.complete completionNonEmptyParamsEmptyAlpn] ]
      drainReply := .events
        [ HandshakeEvent.secret secretAppServerCha
        , HandshakeEvent.complete completionNonEmptyParamsEmptyAlpn
        , HandshakeEvent.output .application [0x0b] ] }
  let trace := startFeedDrain completionScript clientConfig
    [ (.handshake, [0x01]), (.application, [0x02]), (.application, [0x03]) ]
  let feedCompletions := completionsOf (feedEventsAllOf trace)
  let returnedDistinctions : Option (Bool × Bool) :=
    match feedCompletions with
    | some (absent :: emptyParams :: nonEmptyParams :: _) =>
        some (absent.peerTransportParameters != emptyParams.peerTransportParameters,
              absent.selectedAlpn != nonEmptyParams.selectedAlpn)
    | _ => none
  [ checkEq "feed/completion-order"
      (some
        [ completionAbsent
        , completionEmptyParamsNonEmptyAlpn
        , completionNonEmptyParamsEmptyAlpn ])
      feedCompletions
  , checkEq "feed/peer-transport-parameter-fields"
      (some ([none, some [], some [0x39]] : List (Option Bytes)))
      (feedCompletions.map
        (fun completions => completions.map fun completion =>
          completion.peerTransportParameters))
  , checkEq "feed/selected-alpn-fields"
      (some ([none, some [0x68, 0x33], some []] : List (Option Bytes)))
      (feedCompletions.map
        (fun completions => completions.map fun completion => completion.selectedAlpn))
  , checkEq "feed/absent-distinct-present-empty" (some (true, true)) returnedDistinctions
  , checkEq "feed/outputs-exclude-completions" (some [(.handshake, [0x0a])])
      (outputsOf (feedEventsAllOf trace))
  , checkEq "feed/secrets-exclude-completions" (some [secretHsClientAes])
      (secretsOf (feedEventsAllOf trace))
  , checkEq "control/mixed-reply-output-list" (some [(.handshake, [0x0a])])
      (outputsOf (feedEventsAt trace 1))
  , checkEq "control/mixed-reply-secret-list" (some [secretHsClientAes])
      (secretsOf (feedEventsAt trace 1))
  , checkEq "control/mixed-reply-completion-list"
      (some [completionEmptyParamsNonEmptyAlpn])
      (completionsOf (feedEventsAt trace 1))
  , checkEq "drain/completion-list"
      (some [completionNonEmptyParamsEmptyAlpn])
      (completionsOf (drainEventsOf trace))
  , checkEq "drain/outputs-exclude-completions" (some [(.application, [0x0b])])
      (outputsOf (drainEventsOf trace))
  , checkEq "drain/secrets-exclude-completions" (some [secretAppServerCha])
      (secretsOf (drainEventsOf trace))
  ]

/-- Alert and `KeyUpdate` failures surface as exact errors with no success result, each paired
with a valid control on the same operation and configuration, and `keyUpdate` stays distinct
from `.alert 0x0a`. -/
def errorCases : List CheckCase :=
  let startRefused : Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
    (scriptedHandshake { startReply := .fail (.alert 0x28) }).start clientConfig
  let startControl : Except HandshakeError (FakeHandshakeState × List HandshakeEvent) :=
    (scriptedHandshake
      { startReply := .events [HandshakeEvent.output .plaintext [0x01]] }).start clientConfig
  let feedAlertRefused :=
    startThenFeedOne (scriptedHandshake { feedReplies := [.fail (.alert 0x70)] })
      clientConfig .handshake [0x15]
  let feedAlertControl :=
    startThenFeedOne
      (scriptedHandshake
        { feedReplies := [.events [HandshakeEvent.output .handshake [0x02]]] })
      clientConfig .handshake [0x15]
  let feedKeyUpdateRefused :=
    startThenFeedOne (scriptedHandshake { feedReplies := [.fail .keyUpdate] })
      clientConfig .handshake [0x18]
  let feedKeyUpdateControl :=
    startThenFeedOne
      (scriptedHandshake
        { feedReplies := [.events [HandshakeEvent.output .application [0x02]]] })
      clientConfig .application [0x18]
  let drainRefused :=
    startThenDrain { drainReply := .fail (.alert 0x50) } clientConfig
  let drainControl :=
    startThenDrain
      { drainReply := .events [HandshakeEvent.output .application [0x03]] } clientConfig
  let abortRefused :=
    startThenAbort { abortReply := .fail .keyUpdate } clientConfig
  let abortControl :=
    startThenAbort
      { abortReply := .events [HandshakeEvent.output .application [0x04]] } clientConfig
  [ checkEq "start/alert-0x28-refused" (errResult (.alert 0x28)) startRefused
  , checkEq "start/alert-0x28-control" (some [(.plaintext, [0x01])]) (outputOf startControl)
  , checkEq "feed/alert-0x70-refused" (errResult (.alert 0x70)) feedAlertRefused
  , checkEq "feed/alert-0x70-control" (some [(.handshake, [0x02])]) (outputOf feedAlertControl)
  , checkEq "feed/key-update-refused" (errResult .keyUpdate) feedKeyUpdateRefused
  , checkEq "feed/key-update-control" (some [(.application, [0x02])])
      (outputOf feedKeyUpdateControl)
  , checkEq "drain/alert-0x50-refused" (errResult (.alert 0x50)) drainRefused
  , checkEq "drain/alert-0x50-control" (some [(.application, [0x03])]) (outputOf drainControl)
  , checkEq "abort/key-update-refused" (errResult .keyUpdate) abortRefused
  , checkEq "abort/key-update-control" (some [(.application, [0x04])]) (outputOf abortControl)
  , checkEq "key-update-distinct-from-alert-0x0a" false
      (HandshakeError.keyUpdate == HandshakeError.alert 0x0a) ]

/-- `outputList` and `secretList` return the exact ordered sublist of their own event kind,
preserving duplicates and all four TLS phases while excluding other event kinds, with empty,
output-only, secret-only, and completion-only controls. -/
def extractionCases : List CheckCase :=
  let mixedEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret secretHsClientAes
    , HandshakeEvent.output .early [0x02]
    , HandshakeEvent.complete completionAbsent
    , HandshakeEvent.output .handshake [0x03]
    , HandshakeEvent.secret secretAppServerCha
    , HandshakeEvent.output .application [0x04]
    , HandshakeEvent.output .plaintext [0x01]
    , HandshakeEvent.secret secretHsClientAes
    , HandshakeEvent.complete completionEmptyParamsNonEmptyAlpn
    , HandshakeEvent.output .handshake [0x03]
    , HandshakeEvent.secret secretAppServerCha ]
  let outputOnlyEvents : List HandshakeEvent :=
    [ HandshakeEvent.output .plaintext [0x11]
    , HandshakeEvent.output .plaintext [0x11]
    , HandshakeEvent.output .application [0x12] ]
  let secretOnlyEvents : List HandshakeEvent :=
    [ HandshakeEvent.secret secretHsClientAes
    , HandshakeEvent.secret secretHsClientAes
    , HandshakeEvent.secret secretAppServerCha ]
  let completionOnlyEvents : List HandshakeEvent :=
    [ HandshakeEvent.complete completionAbsent
    , HandshakeEvent.complete completionNonEmptyParamsEmptyAlpn ]
  [ checkEq "mixed/output-list-order-and-duplicates"
      [ (.plaintext, [0x01])
      , (.early, [0x02])
      , (.handshake, [0x03])
      , (.application, [0x04])
      , (.plaintext, [0x01])
      , (.handshake, [0x03]) ]
      (HandshakeEvent.outputList mixedEvents)
  , checkEq "mixed/secret-list-order-and-duplicates"
      [secretHsClientAes, secretAppServerCha, secretHsClientAes, secretAppServerCha]
      (HandshakeEvent.secretList mixedEvents)
  , checkEq "mixed/all-four-phases-in-order"
      [ (.plaintext, [0x01])
      , (.early, [0x02])
      , (.handshake, [0x03])
      , (.application, [0x04]) ]
      ((HandshakeEvent.outputList mixedEvents).take 4)
  , checkEq "empty/output-list" [] (HandshakeEvent.outputList ([] : List HandshakeEvent))
  , checkEq "empty/secret-list" [] (HandshakeEvent.secretList ([] : List HandshakeEvent))
  , checkEq "control/output-only-list-with-duplicates"
      [ (.plaintext, [0x11]), (.plaintext, [0x11]), (.application, [0x12]) ]
      (HandshakeEvent.outputList outputOnlyEvents)
  , checkEq "output-only/secret-list-empty" []
      (HandshakeEvent.secretList outputOnlyEvents)
  , checkEq "control/secret-only-list-with-duplicates"
      [secretHsClientAes, secretHsClientAes, secretAppServerCha]
      (HandshakeEvent.secretList secretOnlyEvents)
  , checkEq "secret-only/output-list-empty" []
      (HandshakeEvent.outputList secretOnlyEvents)
  , checkEq "completion-only/output-list-empty" []
      (HandshakeEvent.outputList completionOnlyEvents)
  , checkEq "completion-only/secret-list-empty" []
      (HandshakeEvent.secretList completionOnlyEvents)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/handshake/phase-output", cases := phaseOutputCases }
  , { name := "contract/handshake/secrets", cases := secretCases }
  , { name := "contract/handshake/completion", cases := completionCases }
  , { name := "contract/handshake/errors", cases := errorCases }
  , { name := "contract/handshake/extraction", cases := extractionCases }
  ]

end Handshake
end Contracts
end QuicCheck
