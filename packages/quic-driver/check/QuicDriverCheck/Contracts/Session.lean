import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# SESS — owner-lane client session turn hook and deterministic step seam

Behavior of the public `QuicDriver` client session seam over real loopback UDP and TLS 1.3:
the synchronous turn hook receives bounded batches with the owner-lane identity, is invoked once
per non-idle owner turn, applies returned stream actions in the same turn, and is not invoked on
idle turns; the retained UDP receive and idle-parking counters stay stable across quiet commands;
`ConnectionHandle.step` runs one deterministic explicit-input turn with no clock, UDP, or timer
side effects; degenerate zero `TurnConfig` caps clamp to one with capacity deferral reported and
applied on the next non-idle turn; and the generic `stepWith` core applies actions sequentially
in order with the same clamped caps as pure `step`.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Session

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def sid1 : Quic.StreamId := ⟨1, by decide⟩

private def sid2 : Quic.StreamId := ⟨3, by decide⟩

private def packetOne : Quic.Bytes := [0x01, 0x11]

private def isPacketEvent : TurnEvent → Bool
  | .packet _ => true
  | _ => false

private def packetCount (events : List TurnEvent) : Nat :=
  events.foldl (fun count event => if isPacketEvent event then count + 1 else count) 0

private def markerSid? (marker : Quic.Bytes) (events : List TurnEvent) :
    Option Quic.StreamId :=
  match events with
  | [] => none
  | .streamData sid data _ :: rest =>
      if data == marker then some sid else markerSid? marker rest
  | _ :: rest => markerSid? marker rest

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def hasStreamAccepted (actions : List Quic.Connection.Engine.Action) : Bool :=
  actions.any fun action =>
    match action with
    | .streamAccepted _ => true
    | _ => false

private partial def readAtLeast (label : String) (handle : StreamHandle)
    (needed : Nat) (maxBytes : Nat) : IOAsync Quic.Bytes := do
  let mut acc : Quic.Bytes := []
  let mut fuel := 16
  while acc.length < needed && fuel > 0 do
    let result ← mustDriver s!"{label} read" (StreamHandle.read handle maxBytes)
    match result with
    | .data bytes _ => acc := acc ++ bytes
    | .reset code =>
        throw (.userError s!"{label}: unexpected reset result with code {code}")
    | .stopped code =>
        throw (.userError s!"{label}: unexpected stopped result with code {code}")
    fuel := fuel - 1
  liftIO (ensure s!"{label}: received at least {needed} bytes within bounded reads"
    (acc.length >= needed))
  pure acc

private partial def readUntilFin (label : String) (handle : StreamHandle)
    (maxBytes : Nat) : IOAsync (Quic.Bytes × Bool) := do
  let mut acc : Quic.Bytes := []
  let mut finSeen := false
  let mut fuel := 16
  while !finSeen && fuel > 0 do
    let result ← mustDriver s!"{label} read" (StreamHandle.read handle maxBytes)
    match result with
    | .data bytes fin =>
        acc := acc ++ bytes
        finSeen := fin
    | .reset code =>
        throw (.userError s!"{label}: unexpected reset result with code {code}")
    | .stopped code =>
        throw (.userError s!"{label}: unexpected stopped result with code {code}")
    fuel := fuel - 1
  liftIO (ensure s!"{label}: FIN observed within bounded reads" finSeen)
  pure (acc, finSeen)

private def teardownPair (label : String) (hc : LeanIn.Runtime.HarnessClock)
    (client serverConn : ConnectionHandle) (server : ServerHandle) : IOAsync Unit := do
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq s!"{label} client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label} server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label} server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"{label} no harness timers remain" (0 : Nat) pending)

private def sess1Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane ← currentLane
  let markerBytes := bytesOf "sess1-marker"
  let replyBytes := bytesOf "sess1-reply"
  let hook : TurnHook := fun batch =>
    let laneOK := OwnerLane.same batch.ownerLane lane
    let bounded := batch.events.length <= 4 && packetCount batch.events <= 2
    match markerSid? markerBytes batch.events with
    | some sid =>
        if laneOK && bounded then
          { actions := [.write sid replyBytes true false] }
        else
          { actions := [] }
    | none => { actions := [] }
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "SESS1 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "SESS1 Client.startWithOptions"
    (Client.startWithOptions config
      { hook := some hook
        turnConfig :=
          { maxEventsPerTurn := 4, maxPacketsPerTurn := 2, maxActionsPerTurn := 4 } })
  let serverConn ← mustDriver "SESS1 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "SESS1 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "SESS1 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let to0 ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensure "SESS1 handshake ran non-idle owner turns" (to0.ownerTurns > 0)
    ensureEq "SESS1 hookInvocations equals ownerTurns" to0.ownerTurns to0.hookInvocations
    ensure "SESS1 batchEventsHighWater within configured events cap"
      (to0.batchEventsHighWater <= 4)
    ensure "SESS1 batchPacketsHighWater within configured packets cap"
      (to0.batchPacketsHighWater <= 2)
    ensure "SESS1 batchActionsHighWater within configured actions cap"
      (to0.batchActionsHighWater <= 4))
  for _ in List.range 3 do
    let ready ← captureDriver (ConnectionHandle.waitEstablished client)
    liftIO (ensureEq "SESS1 quiet waitEstablished resolves .ok ()"
      (.ok () : Except DriverError Unit) ready)
  let to1 ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensureEq "SESS1 quiet control turns leave ownerTurns unchanged"
      to0.ownerTurns to1.ownerTurns
    ensureEq "SESS1 quiet control turns leave hookInvocations unchanged"
      to0.hookInvocations to1.hookInvocations)
  let clientStream ← mustDriver "SESS1 client openStream"
    (ConnectionHandle.openStream client .bidi)
  let greeting := bytesOf "sess1-hello"
  let _ ← mustDriver "SESS1 client write greeting" (StreamHandle.write clientStream greeting)
  let _ ← mustDriver "SESS1 client flush greeting" (StreamHandle.flush clientStream)
  let serverStream ← mustDriver "SESS1 server acceptStream"
    (ConnectionHandle.acceptStream serverConn)
  let receivedGreeting ← readAtLeast "SESS1 server read greeting" serverStream
    greeting.length 64
  liftIO (ensureEq "SESS1 server consumes the initial client stream bytes" greeting
    receivedGreeting)
  let clientReadTask ← spawnAsync (captureDriver (StreamHandle.read clientStream 64))
  let _ ← mustDriver "SESS1 server write marker" (StreamHandle.write serverStream markerBytes)
  let _ ← mustDriver "SESS1 server finish marker" (StreamHandle.finish serverStream)
  let (reply, finSeen) ← readUntilFin "SESS1 server read reply" serverStream 64
  liftIO (do
    ensureEq "SESS1 server receives replyBytes in the hook turn" replyBytes reply
    ensure "SESS1 server receives FIN with the reply" finSeen)
  let to2 ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensureEq "SESS1 hookInvocations equals ownerTurns after the marker turn"
      to2.ownerTurns to2.hookInvocations
    ensure "SESS1 marker turn invoked the hook"
      (to2.hookInvocations > to1.hookInvocations)
    ensure "SESS1 high-water events remain within configured cap"
      (to2.batchEventsHighWater <= 4)
    ensure "SESS1 high-water packets remain within configured cap"
      (to2.batchPacketsHighWater <= 2)
    ensure "SESS1 high-water actions remain within configured cap"
      (to2.batchActionsHighWater <= 4))
  let clientRead ← awaitAsync clientReadTask
  liftIO (do
    match clientRead with
    | .ok (.data bytes true) =>
        ensureEq "SESS1 client read receives markerBytes with FIN" markerBytes bytes
    | .ok (.data _ false) =>
        throw (IO.userError "SESS1 client read: expected marker FIN in ReadResult.data")
    | .ok (.reset code) =>
        throw (IO.userError s!"SESS1 client read: unexpected reset result with code {code}")
    | .ok (.stopped code) =>
        throw (IO.userError s!"SESS1 client read: unexpected stopped result with code {code}")
    | .error error =>
        throw (IO.userError s!"SESS1 client read failed: {reprStr error}"))
  teardownPair "SESS1" hc client serverConn server

private def sess2Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let neutralHook : TurnHook := fun _ => { actions := [] }
  let server ← mustDriver "SESS2 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "SESS2 Client.startWithOptions"
    (Client.startWithOptions config { hook := some neutralHook, turnConfig := {} })
  let serverConn ← mustDriver "SESS2 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "SESS2 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "SESS2 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let to0 ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensure "SESS2 retained receive flag is true" to0.udpReceiveRetained
    ensure "SESS2 retained receive started at least once" (to0.udpReceivesStarted >= 1)
    ensure "SESS2 handshake ran non-idle owner turns" (to0.ownerTurns > 0)
    ensureEq "SESS2 hookInvocations equals ownerTurns" to0.ownerTurns to0.hookInvocations
    ensure "SESS2 batchEventsHighWater within default events cap"
      (to0.batchEventsHighWater <= 64)
    ensure "SESS2 batchPacketsHighWater within default packets cap"
      (to0.batchPacketsHighWater <= 16)
    ensure "SESS2 batchActionsHighWater within default actions cap"
      (to0.batchActionsHighWater <= 64))
  let obs0 ← observationOf client
  let pending0 ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  for _ in List.range 4 do
    let ready ← captureDriver (ConnectionHandle.waitEstablished client)
    liftIO (ensureEq "SESS2 quiet waitEstablished resolves .ok ()"
      (.ok () : Except DriverError Unit) ready)
  let to1 ← liftIO (ConnectionHandle.turnObservation client)
  let obs1 ← observationOf client
  let pending1 ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "SESS2 quiet commands neither cancel nor reissue the retained receive"
      to0.udpReceivesStarted to1.udpReceivesStarted
    ensure "SESS2 receive remains retained across quiet commands" to1.udpReceiveRetained
    ensureEq "SESS2 quiet commands run no owner turns" to0.ownerTurns to1.ownerTurns
    ensureEq "SESS2 quiet commands invoke no hook" to0.hookInvocations to1.hookInvocations
    ensureEq "SESS2 deferredPending unchanged across quiet commands"
      to0.deferredPending to1.deferredPending
    ensureEq "SESS2 deferredApplied unchanged across quiet commands"
      to0.deferredApplied to1.deferredApplied
    ensureEq "SESS2 connection observation unchanged across quiet commands" obs0 obs1
    ensureEq "SESS2 pending harness timers unchanged across quiet commands" pending0 pending1)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let toAfter ← liftIO (ConnectionHandle.turnObservation client)
  let _obsAfter ← observationOf client
  liftIO (do
    ensureEq "SESS2 client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensure "SESS2 turnObservation readable after shutdown with receive not retained"
      (!toAfter.udpReceiveRetained))
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "SESS2 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "SESS2 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "SESS2 no harness timers remain" (0 : Nat) pending)

private def sess3Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane ← currentLane
  let markerBytes := bytesOf "sess3-marker"
  let markerEvent : TurnEvent := .streamData sid1 markerBytes false
  let hook : TurnHook := fun batch =>
    let laneOK := OwnerLane.same batch.ownerLane lane
    if laneOK && batch.events.contains markerEvent then
      { actions := [.openStream .bidi] }
    else
      { actions := [] }
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "SESS3 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "SESS3 Client.startWithOptions"
    (Client.startWithOptions config { hook := some hook, turnConfig := {} })
  let serverConn ← mustDriver "SESS3 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "SESS3 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "SESS3 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let t0 ← liftIO (ConnectionHandle.turnObservation client)
  let o0 ← observationOf client
  let now0 ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let pending0 ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let explicitNowA : Quic.Time := 1000000
  let explicitNowB : Quic.Time := 2000000
  let idle ← mustDriver "SESS3 idle step" (ConnectionHandle.step client explicitNowA [])
  liftIO (do
    ensureEq "SESS3 idle step hookInvoked" false idle.hookInvoked
    ensure "SESS3 idle step batch is none" idle.batch.isNone
    ensureEq "SESS3 idle step response" (none : Option TurnResponse) idle.response
    ensureEq "SESS3 idle step applied" ([] : List TurnAction) idle.applied
    ensureEq "SESS3 idle step deferred" ([] : List DeferredOutcome) idle.deferred
    ensureEq "SESS3 idle step pendingDeferred"
      ([] : List DeferredOutcome) idle.pendingDeferred
    ensureEq "SESS3 idle step pendingEvents" (0 : Nat) idle.pendingEvents
    ensureEq "SESS3 idle step ownerTurns unchanged"
      t0.ownerTurns idle.observation.ownerTurns
    ensureEq "SESS3 idle step hookInvocations unchanged"
      t0.hookInvocations idle.observation.hookInvocations)
  let out ← mustDriver "SESS3 marker step"
    (ConnectionHandle.step client explicitNowB [markerEvent])
  liftIO (do
    ensureEq "SESS3 non-idle step hookInvoked" true out.hookInvoked
    match out.batch with
    | some batch =>
        ensureEq "SESS3 step batch now equals explicitNowB" explicitNowB batch.now
        ensure "SESS3 step batch ownerLane matches the owner lane"
          (OwnerLane.same batch.ownerLane lane)
        ensure "SESS3 step batch contains the marker event"
          (batch.events.contains markerEvent)
        ensureEq "SESS3 step batch deferred is empty"
          ([] : List DeferredOutcome) batch.deferred
    | none =>
        throw (IO.userError "SESS3 step: expected a non-idle batch, observed none")
    ensureEq "SESS3 step response carries the hook openStream action"
      (some { actions := [.openStream .bidi] } : Option TurnResponse) out.response
    ensureEq "SESS3 step applied the returned action in the same turn"
      ([.openStream .bidi] : List TurnAction) out.applied
    ensureEq "SESS3 step deferred" ([] : List DeferredOutcome) out.deferred
    ensureEq "SESS3 step pendingDeferred"
      ([] : List DeferredOutcome) out.pendingDeferred
    ensureEq "SESS3 step pendingEvents" (0 : Nat) out.pendingEvents
    ensure "SESS3 step engineActions contain streamAccepted"
      (hasStreamAccepted out.engineActions)
    ensureEq "SESS3 step ownerTurns increments by one"
      (t0.ownerTurns + 1) out.observation.ownerTurns
    ensureEq "SESS3 step hookInvocations increments by one"
      (t0.hookInvocations + 1) out.observation.hookInvocations)
  let nowAfter ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let o1 ← observationOf client
  liftIO (do
    ensureEq "SESS3 step does not read or advance the harness clock" now0 nowAfter
    ensureEq "SESS3 step does not arm or retire harness timers" pending0 pendingAfter
    ensureEq "SESS3 step leaves datagramsSent unchanged" o0.datagramsSent o1.datagramsSent
    ensureEq "SESS3 step leaves datagramsReceived unchanged"
      o0.datagramsReceived o1.datagramsReceived
    ensureEq "SESS3 step leaves bytesSent unchanged" o0.bytesSent o1.bytesSent
    ensureEq "SESS3 step leaves bytesReceived unchanged" o0.bytesReceived o1.bytesReceived
    ensureEq "SESS3 step leaves status unchanged" o0.status o1.status
    ensureEq "SESS3 step leaves handshakeComplete unchanged"
      o0.handshakeComplete o1.handshakeComplete
    ensureEq "SESS3 step leaves handshakeConfirmed unchanged"
      o0.handshakeConfirmed o1.handshakeConfirmed
    ensureEq "SESS3 step leaves closeInfo unchanged" o0.closeInfo o1.closeInfo)
  teardownPair "SESS3" hc client serverConn server

private def sess4Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let lane ← currentLane
  let markerBytes1 := bytesOf "sess4-marker1"
  let markerBytes2 := bytesOf "sess4-marker2"
  let markerEvent1 : TurnEvent := .streamData sid1 markerBytes1 false
  let markerEvent2 : TurnEvent := .streamData sid2 markerBytes2 false
  let hook : TurnHook := fun batch =>
    if !batch.deferred.isEmpty then
      { actions := [] }
    else if batch.events.contains markerEvent1 || batch.events.contains markerEvent2 then
      { actions := [.openStream .bidi, .openStream .bidi] }
    else
      { actions := [] }
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "SESS4 Server.start" (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "SESS4 Client.startWithOptions"
    (Client.startWithOptions config
      { hook := some hook
        turnConfig :=
          { maxEventsPerTurn := 0, maxPacketsPerTurn := 0, maxActionsPerTurn := 0 } })
  let serverConn ← mustDriver "SESS4 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "SESS4 client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "SESS4 server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  settleEstablished client serverConn
  let t0 ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensure "SESS4 zero caps still complete handshake in non-idle turns"
      (t0.ownerTurns > 0)
    ensureEq "SESS4 hookInvocations equals ownerTurns" t0.ownerTurns t0.hookInvocations
    ensureEq "SESS4 zero event cap clamps each non-idle batch to one event"
      (1 : Nat) t0.batchEventsHighWater
    ensure "SESS4 zero packet cap clamps packets per batch to at most one"
      (t0.batchPacketsHighWater <= 1)
    ensure "SESS4 zero action cap clamps actions attempted per turn to at most one"
      (t0.batchActionsHighWater <= 1))
  let now0 ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let pending0 ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let o0 ← observationOf client
  let explicitNow1 : Quic.Time := 1000000
  let explicitNow2 : Quic.Time := 2000000
  let out1 ← mustDriver "SESS4 step 1"
    (ConnectionHandle.step client explicitNow1 [markerEvent1])
  liftIO (do
    ensureEq "SESS4 step 1 hookInvoked" true out1.hookInvoked
    match out1.batch with
    | some batch =>
        ensureEq "SESS4 step 1 batch takes one event under zero cap"
          (1 : Nat) batch.events.length
        ensure "SESS4 step 1 batch contains markerEvent1"
          (batch.events.contains markerEvent1)
        ensureEq "SESS4 step 1 batch.deferred is empty"
          ([] : List DeferredOutcome) batch.deferred
        ensureEq "SESS4 step 1 batch now equals explicitNow1" explicitNow1 batch.now
        ensure "SESS4 step 1 batch ownerLane matches the owner lane"
          (OwnerLane.same batch.ownerLane lane)
    | none =>
        throw (IO.userError "SESS4 step 1: expected a non-idle batch, observed none")
    ensureEq "SESS4 step 1 applies one action despite a zero action cap"
      ([.openStream .bidi] : List TurnAction) out1.applied
    ensureEq "SESS4 step 1 defers the over-budget action with .capacity"
      ([{ action := .openStream .bidi, cause := .capacity }] : List DeferredOutcome)
      out1.deferred
    ensureEq "SESS4 step 1 pendingDeferred equals deferred"
      out1.deferred out1.pendingDeferred
    ensureEq "SESS4 step 1 deferredApplied is empty"
      ([] : List TurnAction) out1.deferredApplied
    ensureEq "SESS4 step 1 pendingEvents" (0 : Nat) out1.pendingEvents
    ensure "SESS4 step 1 engineActions contain streamAccepted"
      (hasStreamAccepted out1.engineActions)
    ensureEq "SESS4 step 1 ownerTurns increments by one"
      (t0.ownerTurns + 1) out1.observation.ownerTurns
    ensureEq "SESS4 step 1 batchEventsHighWater" (1 : Nat)
      out1.observation.batchEventsHighWater
    ensureEq "SESS4 step 1 batchActionsHighWater" (1 : Nat)
      out1.observation.batchActionsHighWater
    ensureEq "SESS4 step 1 deferredPending" (1 : Nat)
      out1.observation.deferredPending
    ensureEq "SESS4 step 1 deferredApplied" (0 : Nat)
      out1.observation.deferredApplied)
  let out2 ← mustDriver "SESS4 step 2"
    (ConnectionHandle.step client explicitNow2 [])
  liftIO (do
    ensureEq "SESS4 step 2 hookInvoked" true out2.hookInvoked
    match out2.batch with
    | some batch =>
        ensureEq "SESS4 step 2 batch.deferred reports the earlier deferred outcome"
          out1.deferred batch.deferred
    | none =>
        throw (IO.userError "SESS4 step 2: expected a non-idle batch, observed none")
    ensureEq "SESS4 step 2 retries and applies the deferred action"
      ([.openStream .bidi] : List TurnAction) out2.deferredApplied
    ensureEq "SESS4 step 2 applied contains the retried action"
      ([.openStream .bidi] : List TurnAction) out2.applied
    ensureEq "SESS4 step 2 deferred is empty"
      ([] : List DeferredOutcome) out2.deferred
    ensureEq "SESS4 step 2 pendingDeferred is empty"
      ([] : List DeferredOutcome) out2.pendingDeferred
    ensureEq "SESS4 step 2 pendingEvents" (0 : Nat) out2.pendingEvents
    ensure "SESS4 step 2 engineActions contain streamAccepted"
      (hasStreamAccepted out2.engineActions)
    ensureEq "SESS4 step 2 deferredPending" (0 : Nat)
      out2.observation.deferredPending
    ensureEq "SESS4 step 2 deferredApplied" (1 : Nat)
      out2.observation.deferredApplied)
  let nowAfter ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let pendingAfter ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let o1 ← observationOf client
  liftIO (do
    ensureEq "SESS4 steps do not read or advance the harness clock" now0 nowAfter
    ensureEq "SESS4 steps do not arm or retire harness timers" pending0 pendingAfter
    ensureEq "SESS4 steps leave datagramsSent unchanged" o0.datagramsSent o1.datagramsSent
    ensureEq "SESS4 steps leave datagramsReceived unchanged"
      o0.datagramsReceived o1.datagramsReceived
    ensureEq "SESS4 steps leave bytesSent unchanged" o0.bytesSent o1.bytesSent
    ensureEq "SESS4 steps leave bytesReceived unchanged" o0.bytesReceived o1.bytesReceived
    ensureEq "SESS4 steps leave status unchanged" o0.status o1.status)
  teardownPair "SESS4" hc client serverConn server

private def mappedSentinel : TurnAction → List Quic.Connection.Engine.Action
  | .openStream kind => [.armTimer (match kind with | .bidi => 51 | .uni => 52)]
  | .write sid data fin _ => [.streamData sid data fin]
  | .flush sid => [.sendDatagram [UInt8.ofNat (sid.value % 256), 0x5a]]
  | .resetStream sid code => [.streamReset sid (varintOf code)]
  | .stopSending sid code => [.streamStopped sid (varintOf code)]
  | .close application code reason =>
      [.connectionClosed (closeInfoOf (if application then .local else .peer) code reason)]

private def sess5Program : IOAsync Unit := do
  let lane ← currentLane
  let data1 : Quic.Bytes := [0x41, 0x42]
  let data2 : Quic.Bytes := [0x43]
  let a1 : TurnAction := .write sid1 data1 false false
  let a2 : TurnAction := .flush sid2
  let a3 : TurnAction := .resetStream sid2 5
  let a4 : TurnAction := .stopSending sid1 9
  let event1 : TurnEvent := .packet packetOne
  let event2 : TurnEvent := .timerExpired 202
  let config : TurnConfig :=
    { maxEventsPerTurn := 8, maxPacketsPerTurn := 8, maxActionsPerTurn := 2 }
  let hook1 : TurnHook := fun _ => { actions := [a1, a2, a3] }
  let log1 ← liftIO (IO.mkRef ([] : List TurnAction))
  let apply1 : TurnAction → IO TurnApplication := fun action => do
    log1.modify (fun actions => actions ++ [action])
    pure (.applied (mappedSentinel action))
  let (state1, out1) ← liftIO
    (stepWith (m := IO) TurnState.empty config (some hook1) lane 101 [event1] apply1)
  let logged1 ← liftIO log1.get
  let pureApply : TurnApply := fun action => .applied (mappedSentinel action)
  let (pureState, pureOut) :=
    step TurnState.empty config (some hook1) lane 101 [event1] pureApply
  liftIO (do
    ensureEq "SESS5 sequential callback order stops at the action budget"
      [a1, a2] logged1
    ensureEq "SESS5 positive hookInvoked" true out1.hookInvoked
    ensureEq "SESS5 positive response carries the hook actions"
      (some { actions := [a1, a2, a3] } : Option TurnResponse) out1.response
    ensureEq "SESS5 positive applied" [a1, a2] out1.applied
    ensureEq "SESS5 positive deferred"
      ([{ action := a3, cause := .capacity }] : List DeferredOutcome) out1.deferred
    ensureEq "SESS5 positive pendingDeferred"
      out1.deferred out1.pendingDeferred
    ensureEq "SESS5 positive engineActions"
      (mappedSentinel a1 ++ mappedSentinel a2) out1.engineActions
    ensureEq "SESS5 positive pendingEvents" (0 : Nat) out1.pendingEvents
    ensureEq "SESS5 positive state observation ownerTurns" (1 : Nat)
      (TurnState.observation state1).ownerTurns
    ensureEq "SESS5 positive state observation hookInvocations" (1 : Nat)
      (TurnState.observation state1).hookInvocations
    ensureEq "SESS5 positive state observation batchActionsHighWater" (2 : Nat)
      (TurnState.observation state1).batchActionsHighWater
    ensureEq "SESS5 positive state observation deferredPending" (1 : Nat)
      (TurnState.observation state1).deferredPending
    ensureEq "SESS5 positive state observation deferredApplied" (0 : Nat)
      (TurnState.observation state1).deferredApplied
    ensureEq "SESS5 positive hookInvoked matches pure step"
      pureOut.hookInvoked out1.hookInvoked
    ensureEq "SESS5 positive response matches pure step"
      pureOut.response out1.response
    ensureEq "SESS5 positive applied matches pure step"
      pureOut.applied out1.applied
    ensureEq "SESS5 positive deferred matches pure step"
      pureOut.deferred out1.deferred
    ensureEq "SESS5 positive pendingDeferred matches pure step"
      pureOut.pendingDeferred out1.pendingDeferred
    ensureEq "SESS5 positive engineActions matches pure step"
      pureOut.engineActions out1.engineActions
    ensureEq "SESS5 positive pendingEvents matches pure step"
      pureOut.pendingEvents out1.pendingEvents
    ensureEq "SESS5 positive observation matches pure step"
      pureOut.observation out1.observation
    ensureEq "SESS5 positive state observation matches pure step"
      (TurnState.observation pureState) (TurnState.observation state1)
    match out1.batch, pureOut.batch with
    | some b1, some b2 =>
        ensureEq "SESS5 positive batch events match pure step"
          b2.events b1.events
        ensureEq "SESS5 positive batch now matches pure step"
          b2.now b1.now
        ensure "SESS5 positive batches carry the owner lane"
          (OwnerLane.same b1.ownerLane lane && OwnerLane.same b2.ownerLane lane)
    | _, _ =>
        throw (IO.userError "SESS5 positive: expected batches from both cores"))
  let hook2 : TurnHook := fun _ => { actions := [a4] }
  let log2 ← liftIO (IO.mkRef ([] : List TurnAction))
  let apply2 : TurnAction → IO TurnApplication := fun action => do
    log2.modify (fun actions => actions ++ [action])
    pure (.applied (mappedSentinel action))
  let (_, out2) ← liftIO
    (stepWith (m := IO) state1 config (some hook2) lane 102 [event2] apply2)
  let logged2 ← liftIO log2.get
  liftIO (do
    ensureEq "SESS5 deferred-then-new callback order" [a3, a4] logged2
    ensureEq "SESS5 deferred-then-new deferredApplied" [a3] out2.deferredApplied
    ensureEq "SESS5 deferred-then-new applied" [a3, a4] out2.applied
    match out2.batch with
    | some batch =>
        ensureEq "SESS5 deferred-then-new batch.deferred reports the deferred outcome"
          ([{ action := a3, cause := .capacity }] : List DeferredOutcome)
          batch.deferred
    | none =>
        throw (IO.userError "SESS5 deferred-then-new: expected a non-idle batch, observed none")
    ensureEq "SESS5 deferred-then-new deferred is empty"
      ([] : List DeferredOutcome) out2.deferred
    ensureEq "SESS5 deferred-then-new pendingDeferred is empty"
      ([] : List DeferredOutcome) out2.pendingDeferred)
  let zeroConfig : TurnConfig :=
    { maxEventsPerTurn := 0, maxPacketsPerTurn := 0, maxActionsPerTurn := 0 }
  let b1 : TurnAction := .flush sid1
  let b2 : TurnAction := .write sid2 data2 true false
  let hook3 : TurnHook := fun _ => { actions := [b1, b2] }
  let log3 ← liftIO (IO.mkRef ([] : List TurnAction))
  let apply3 : TurnAction → IO TurnApplication := fun action => do
    log3.modify (fun actions => actions ++ [action])
    pure (.applied (mappedSentinel action))
  let (state3, out3) ← liftIO
    (stepWith (m := IO) TurnState.empty zeroConfig (some hook3) lane 103
      [event1, event2] apply3)
  let logged3 ← liftIO log3.get
  liftIO (do
    match out3.batch with
    | some batch =>
        ensureEq "SESS5 zero-cap batch takes one event under the clamped event cap"
          [event1] batch.events
        ensureEq "SESS5 zero-cap batch events length" (1 : Nat) batch.events.length
    | none =>
        throw (IO.userError "SESS5 zero-cap first call: expected a non-idle batch")
    ensureEq "SESS5 zero-cap pendingEvents" (1 : Nat) out3.pendingEvents
    ensureEq "SESS5 zero-cap applied"
      ([b1] : List TurnAction) out3.applied
    ensureEq "SESS5 zero-cap deferred"
      ([{ action := b2, cause := .capacity }] : List DeferredOutcome) out3.deferred
    ensureEq "SESS5 zero-cap callback log" [b1] logged3)
  let hook4 : TurnHook := fun _ => { actions := [] }
  let log4 ← liftIO (IO.mkRef ([] : List TurnAction))
  let apply4 : TurnAction → IO TurnApplication := fun action => do
    log4.modify (fun actions => actions ++ [action])
    pure (.applied (mappedSentinel action))
  let (_, out4) ← liftIO
    (stepWith (m := IO) state3 zeroConfig (some hook4) lane 104 [] apply4)
  let logged4 ← liftIO log4.get
  liftIO (do
    match out4.batch with
    | some batch =>
        ensureEq "SESS5 zero-cap second turn takes the pending event"
          [event2] batch.events
    | none =>
        throw (IO.userError "SESS5 zero-cap second call: expected a non-idle batch")
    ensureEq "SESS5 zero-cap second callback log" [b2] logged4
    ensureEq "SESS5 zero-cap second deferredApplied"
      ([b2] : List TurnAction) out4.deferredApplied
    ensureEq "SESS5 zero-cap second pendingEvents" (0 : Nat) out4.pendingEvents
    ensureEq "SESS5 zero-cap second deferred is empty"
      ([] : List DeferredOutcome) out4.deferred)

def group : CheckGroup :=
  { name := "contract/drv-session1"
    cases := []
    ioCases :=
      [ checkIO "SESS1 live session turn hook, bounded batch, owner lane, same-turn action, idle no hook"
          (runScenario "SESS1" sess1Program),
        checkIO "SESS2 retained single UDP receive and idle parking counters across quiet commands"
          (runScenario "SESS2" sess2Program),
        checkIO "SESS3 deterministic explicit-input ConnectionHandle.step with no side effects"
          (runScenario "SESS3" sess3Program),
        checkIO "SESS4 zero caps clamp to one with capacity deferral reported and applied next turn"
          (runScenario "SESS4" sess4Program),
        checkIO "SESS5 generic stepWith sequential action order, clamped caps, and pure-step agreement"
          (runScenario "SESS5" sess5Program) ] }

end Session
end Contracts
end QuicDriverCheck
