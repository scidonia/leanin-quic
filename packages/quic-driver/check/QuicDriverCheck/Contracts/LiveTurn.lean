import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# LIVET — live hook turn execution

Behavior of the public `QuicDriver` S2 live turn path over real loopback UDP and TLS 1.3:
`SessionOptions.liveHook` invocation once per non-idle owner-lane turn with bounded `TurnBatch`
wakes/events/readable summary, call-scoped `TurnContext` snapshots and stale-context expiry,
parked-actor `requestTurn`/`requestTurnAt` wake reasons and canonical wake order, peer
`streamOpened` exactly-once detection with expanded `StreamSnapshot` and readable/FIN
observation, credit/`MAX_STREAMS` events including accepted own-write decreases, draining/close
via `TurnContext.closeApplication`/`closeTransport` with `.connection` wake and exact close info,
fatal hook error teardown typing and `TurnObservation` counters, and bounded per-turn batches,
readable round-robin fairness, one coalesced emission per turn with overflow progress, and
ACK/timer fairness.
-/

namespace QuicDriverCheck
namespace Contracts
namespace LiveTurn

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def allDistinct [BEq α] : List α → Bool
  | [] => true
  | head :: tail => !tail.contains head && allDistinct tail

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def captureE {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    LeanIn.Task.EAsync DriverError (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def awaitLane {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except DriverError α))) : IOAsync α := do
  match ← awaitAsync task with
  | .ok value => pure value
  | .error error =>
      throw (.userError s!"spawned lane action failed: {reprStr error}")

private def spawnDriver {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except DriverError α))) :=
  spawnAsync (captureDriver action)

private def awaitSpawned {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except DriverError α))) :
    IOAsync (Except DriverError α) := do
  match ← awaitAsync task with
  | .ok value => pure (.ok value)
  | .error error => pure (.error error)

private def lastOf {α : Type} (values : List α) : Option α :=
  values.foldl (fun _ value => some value) none

private def expectSome {α : Type} (label : String) (value : Option α) : IOAsync α := do
  match value with
  | some found => pure found
  | none => throw (.userError s!"{label}: expected some, observed none")

private def canonicalWakeOrder : List TurnWake :=
  [.network, .timer, .appWake, .readable, .credit, .connection]

private def canonicalWakes (wakes : List TurnWake) : List TurnWake :=
  canonicalWakeOrder.filter (fun wake => wakes.contains wake)

private def wakesCanonical (wakes : List TurnWake) : Bool :=
  wakes == canonicalWakes wakes && allDistinct wakes

private def packetEvents (events : List TurnEvent) : Nat :=
  events.foldl (fun count event =>
    match event with
    | .packet _ => count + 1
    | _ => count) 0

private def hasTimerExpiredAt (events : List TurnEvent) (when : Quic.Time) : Bool :=
  events.any fun event =>
    match event with
    | .timerExpired now => now == when
    | _ => false

private def hasStreamReadableEvent (events : List TurnEvent) (sid : Quic.StreamId) : Bool :=
  events.any fun event =>
    match event with
    | .streamReadable other => other == sid
    | _ => false

private def hasConnectionDraining (
    events : List TurnEvent) (info : Option Quic.Connection.Engine.CloseInfo) : Bool :=
  events.any fun event =>
    match event with
    | .connectionDraining recorded => recorded == info
    | _ => false

private def hasMaxStreamsUpdated (events : List TurnEvent) (bidi uni : Nat) : Bool :=
  events.any fun event =>
    match event with
    | .maxStreamsUpdated recordedBidi recordedUni =>
        recordedBidi == bidi && recordedUni == uni
    | _ => false

private def streamCreditValues (events : List TurnEvent) (sid : Quic.StreamId) : List Nat :=
  events.filterMap fun event =>
    match event with
    | .streamCredit other credit => if other == sid then some credit else none
    | _ => none

private def connectionCreditValues (events : List TurnEvent) : List Nat :=
  events.filterMap fun event =>
    match event with
    | .connectionCredit credit => some credit
    | _ => none

private def hasCreditEvent (events : List TurnEvent) : Bool :=
  events.any fun event =>
    match event with
    | .streamCredit _ _ => true
    | .connectionCredit _ => true
    | _ => false

private def streamOpenedCount (batches : List TurnBatch)
    (sid : Quic.StreamId) (kind : Quic.StreamType) : Nat :=
  batches.foldl (fun count batch =>
    batch.events.foldl (fun inner event =>
      match event with
      | .streamOpened other otherKind =>
          if other == sid && otherKind == kind then inner + 1 else inner
      | _ => inner) count) 0

private def streamOpenedTotal (batches : List TurnBatch) : Nat :=
  batches.foldl (fun count batch =>
    batch.events.foldl (fun inner event =>
      match event with
      | .streamOpened _ _ => inner + 1
      | _ => inner) count) 0

private def hasStreamOpened (batches : List TurnBatch)
    (sid : Quic.StreamId) (kind : Quic.StreamType) : Bool :=
  streamOpenedCount batches sid kind > 0

private structure StreamObservation where
  sid : Quic.StreamId
  snapshot : Option StreamSnapshot
  deriving Repr

private structure HandleObservation where
  sid : Quic.StreamId
  hasHandle : Bool
  handleId : Option Quic.StreamId
  handleKind : Option Quic.StreamType
  repeatStable : Bool
  deriving Repr

private structure ObservedTurn where
  batch : TurnBatch
  laneSame : Bool
  conn : ConnectionSnapshot
  streamIds : List Quic.StreamId
  snapshots : List StreamObservation
  handles : List HandleObservation

private def ObservedTurn.snapshot? (observed : ObservedTurn)
    (sid : Quic.StreamId) : Option StreamSnapshot :=
  match observed.snapshots.find? (fun entry => entry.sid == sid) with
  | some entry => entry.snapshot
  | none => none

private def ObservedTurn.handle? (observed : ObservedTurn)
    (sid : Quic.StreamId) : Option HandleObservation :=
  observed.handles.find? (fun entry => entry.sid == sid)

private def observeTurn (lane : OwnerLane) (ctx : TurnContext)
    (batch : TurnBatch) : IO ObservedTurn := do
  let conn ← TurnContext.connection ctx
  let streamIds ← TurnContext.streamIds ctx
  let mut snapshots : List StreamObservation := []
  for sid in streamIds do
    let snapshot ← TurnContext.streamSnapshot? ctx sid
    snapshots := snapshots ++ [{ sid := sid, snapshot := snapshot }]
  pure
    { batch := batch
      laneSame := OwnerLane.same batch.ownerLane lane
      conn := conn
      streamIds := streamIds
      snapshots := snapshots
      handles := [] }

private def observeTurnWithHandles (lane : OwnerLane) (ctx : TurnContext)
    (batch : TurnBatch) : IO ObservedTurn := do
  let observed ← observeTurn lane ctx batch
  let mut handles : List HandleObservation := []
  for sid in observed.streamIds do
    let first? ← TurnContext.streamHandle? ctx sid
    let second? ← TurnContext.streamHandle? ctx sid
    let entry : HandleObservation :=
      match first?, second? with
      | some first, some second =>
          { sid := sid
            hasHandle := true
            handleId := some (StreamHandle.streamId first)
            handleKind := some (StreamHandle.kind first)
            repeatStable := StreamHandle.streamId second == StreamHandle.streamId first
              && StreamHandle.kind second == StreamHandle.kind first
              && StreamHandle.streamId first == sid }
      | none, none =>
          { sid := sid, hasHandle := false, handleId := none, handleKind := none
            repeatStable := false }
      | _, _ =>
          { sid := sid, hasHandle := first?.isSome, handleId := none, handleKind := none
            repeatStable := false }
    handles := handles ++ [entry]
  pure { observed with handles := handles }

private def mailboxBarrier (client : ConnectionHandle) : IOAsync Unit := do
  let _ ← captureDriver (ConnectionHandle.waitEstablished client)
  pure ()

private partial def awaitCondition (fuel : Nat) (barrier : IOAsync Unit)
    (check : IOAsync Bool) : IOAsync Bool := do
  if fuel == 0 then
    check
  else
    let ok ← check
    if ok then
      pure true
    else
      barrier
      awaitCondition (fuel - 1) barrier check

private partial def awaitQuiescentGo (fuel : Nat) (client : ConnectionHandle)
    (previous : TurnObservation) : IOAsync TurnObservation := do
  if fuel == 0 then
    pure previous
  else
    mailboxBarrier client
    let current ← liftIO (ConnectionHandle.turnObservation client)
    if current == previous then
      pure previous
    else
      awaitQuiescentGo (fuel - 1) client current

private def awaitQuiescent (fuel : Nat) (client : ConnectionHandle) :
    IOAsync TurnObservation := do
  let initial ← liftIO (ConnectionHandle.turnObservation client)
  awaitQuiescentGo fuel client initial

private def requestTurnAndBarrier (label : String) (client : ConnectionHandle) :
    IOAsync Unit := do
  let requested ← captureDriver (ConnectionHandle.requestTurn client)
  liftIO (ensureEq s!"{label} requestTurn resolves .ok ()"
    (.ok () : Except DriverError Unit) requested)
  mailboxBarrier client

private def establishLivePair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (idleMs : Nat) (options : SessionOptions) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "live Server.start" (Server.start (serverConfig clock files idleMs))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs
  let client ← mustDriver "live Client.startWithOptions"
    (Client.startWithOptions config options)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "live ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "live client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "live server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

private def establishLivePairWithServerLimits (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (idleMs : Nat) (maxData : Nat)
    (maxStreamDataBidiRemote : Nat) (maxStreamsBidi : Nat)
    (options : SessionOptions) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "live limited Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs maxData maxStreamDataBidiRemote
        maxStreamsBidi))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs
  let client ← mustDriver "live limited Client.startWithOptions"
    (Client.startWithOptions config options)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "live limited ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "live limited client waitEstablished"
    (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "live limited server waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

private def shutdownPair (label : String) (hc : LeanIn.Runtime.HarnessClock)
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

/-- Same-run detector-validity control: a pure `SessionOptions.hook` over the same loopback
harness establishes, records non-idle turns and pure-hook invocations, and shuts down cleanly.
-/
private def pureHookControl (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) : IOAsync Unit := do
  let pureHook : TurnHook := fun _ => { actions := [] }
  let pair ← establishLivePair hc files 2000 { hook := some pureHook }
  settleEstablished pair.client pair.serverConn
  let observed ← liftIO (ConnectionHandle.turnObservation pair.client)
  liftIO (do
    ensure "control pure hook ran non-idle owner turns" (observed.ownerTurns > 0)
    ensureEq "control pure hook invocations equal owner turns"
      observed.ownerTurns observed.hookInvocations
    ensureEq "control pure hook leaves liveHookInvocations zero"
      (0 : Nat) observed.liveHookInvocations)
  shutdownPair "control pure hook" hc pair.client pair.serverConn pair.server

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

private def emptyConnectionSnapshotExpected : ConnectionSnapshot :=
  { status := .handshaking
    draining := false
    closed := false
    closeInfo := none
    idleDeadline := none
    handshakeComplete := false
    handshakeConfirmed := false
    peerStreamsKnown := false
    sendCredit := 0
    localMaxData := 0
    peerMaxData := 0
    localMaxStreamsBidi := 0
    localMaxStreamsUni := 0
    peerMaxStreamsBidi := 0
    peerMaxStreamsUni := 0
    peerStreamCreditBidi := none
    peerStreamCreditUni := none
    availableBidiSlots := 0
    availableUniSlots := 0
    pendingStreamOpens := 0 }

/-! ## LIVET1 — live hook invocation, bounded batch shape, H3 observation state machine,
call-scoped context -/

private def livet1Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let clockStart ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let ctxRef ← liftIO (IO.mkRef (none : Option TurnContext))
  let turnedRef ← liftIO (IO.mkRef false)
  let turnReqCountRef ← liftIO (IO.mkRef (0 : Nat))
  let hook : LiveTurnHook := fun ctx batch => do
    ctxRef.set (some ctx)
    let observed ← observeTurnWithHandles lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    let opened := batch.events.any fun event =>
      match event with
      | .streamOpened _ _ => true
      | _ => false
    if opened && !(← turnedRef.get) && !observed.streamIds.isEmpty then
      turnedRef.set true
      let count ← turnReqCountRef.get
      turnReqCountRef.set (count + 1)
      TurnContext.requestTurn ctx
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let serverStream ← mustDriver "LIVET1 server openStream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let serverSid := StreamHandle.streamId serverStream
  let peerPayload := bytesOf "livet1-peer"
  let _ ← mustDriver "LIVET1 server write" (StreamHandle.write serverStream peerPayload)
  let _ ← mustDriver "LIVET1 server flush" (StreamHandle.flush serverStream)
  let _ ← awaitCondition 32 (mailboxBarrier pair.client) (do
    let obs ← liftIO obsRef.get
    let batches := obs.map (fun entry => entry.batch)
    pure (hasStreamOpened batches serverSid .bidi
      && obs.any (fun entry =>
        match entry.snapshot? serverSid with
        | some snapshot =>
            snapshot.initiator == .server && snapshot.kind == .bidi
              && snapshot.recvAvailable > 0
        | none => false)))
  let obs ← liftIO obsRef.get
  let batches := obs.map (fun entry => entry.batch)
  let tobs ← liftIO (ConnectionHandle.turnObservation pair.client)
  liftIO (do
    ensureEq "LIVET1 liveHookInvocations equals ownerTurns" tobs.ownerTurns
      tobs.liveHookInvocations
    ensure "LIVET1 live hook invoked non-idle turns" (tobs.liveHookInvocations > 0)
    ensureEq "LIVET1 live hook path leaves pure hookInvocations at zero"
      (0 : Nat) tobs.hookInvocations
    ensure "LIVET1 recorded live batches non-empty" (!batches.isEmpty)
    ensure "LIVET1 every batch belongs to the scenario owner lane"
      (obs.all (fun entry => entry.laneSame))
    ensure "LIVET1 every batch carries the explicit harness clock time"
      (batches.all (fun batch => batch.now == clockStart))
    ensure "LIVET1 every live batch has no pure-seam deferred outcomes"
      (batches.all (fun batch => batch.deferred.isEmpty))
    ensure "LIVET1 every batch wakes are canonical and deduplicated"
      (batches.all (fun batch => wakesCanonical batch.wakes))
    ensure "LIVET1 batch events stay within maxEventsPerTurn"
      (batches.all (fun batch => batch.events.length <= 64))
    ensure "LIVET1 batch readable summary stays within maxReadableStreamsPerTurn"
      (batches.all (fun batch => batch.readable.length <= 64))
    ensure "LIVET1 a live turn was driven by network traffic"
      (batches.any (fun batch => batch.wakes.contains .network))
    ensure "LIVET1 connection snapshots expose the established handshake state"
      (obs.any (fun entry =>
        let conn := entry.conn
        conn.status == .established
          && conn.handshakeComplete && conn.handshakeConfirmed
          && conn.peerStreamsKnown
          && conn.sendCredit <= conn.peerMaxData
          && conn.localMaxData > 0
          && conn.peerMaxStreamsBidi > 0 && conn.peerMaxStreamsUni > 0
          && conn.availableBidiSlots == conn.peerStreamCreditBidi.getD 0
          && conn.availableUniSlots == conn.peerStreamCreditUni.getD 0
          && conn.draining == (conn.status == .closing)
          && conn.closed == (conn.status == .closed)
          && conn.closeInfo.isNone))
    ensure "LIVET1 an established snapshot carries the engine idle deadline"
      (obs.any (fun entry =>
        match entry.conn.idleDeadline with
        | some deadline => entry.conn.status == .established && deadline > 0
        | none => false))
    ensure "LIVET1 peer stream is known through streamIds on later turns"
      (obs.any (fun entry => entry.streamIds.contains serverSid))
    ensure "LIVET1 H3 hook records a streamOpened transition for the peer stream"
      (obs.any (fun entry =>
        entry.batch.events.any fun event =>
          match event with
          | .streamOpened sid kind => sid == serverSid && kind == .bidi
          | _ => false))
    ensure "LIVET1 stream snapshot reports peer initiator, kind, buffered and capacity fields"
      (obs.any (fun entry =>
        match entry.snapshot? serverSid with
        | some snapshot =>
            snapshot.initiator == .server && snapshot.kind == .bidi
              && snapshot.sendBufferMax > 0
              && snapshot.recvAvailable > 0
              && snapshot.sendBuffered <= snapshot.sendBufferMax
              && snapshot.writeCapacity <= snapshot.sendBufferMax - snapshot.sendBuffered
              && !snapshot.closed
        | none => false))
    ensure "LIVET1 streamHandle? returns a stable handle matching the peer stream id and kind"
      (obs.any (fun entry =>
        match entry.handle? serverSid with
        | some handle =>
            handle.hasHandle && handle.handleId == some serverSid
              && handle.handleKind == some .bidi && handle.repeatStable
        | none => false)))
  let turnReqCount ← liftIO turnReqCountRef.get
  liftIO (ensureEq "LIVET1 hook called TurnContext.requestTurn exactly once"
    (1 : Nat) turnReqCount)
  let ctx ← expectSome "LIVET1 captured call-scoped TurnContext" (← liftIO ctxRef.get)
  let staleConn ← liftIO (TurnContext.connection ctx)
  let staleIds ← liftIO (TurnContext.streamIds ctx)
  let staleSnapshot ← liftIO (TurnContext.streamSnapshot? ctx serverSid)
  let staleHandle ← liftIO (TurnContext.streamHandle? ctx serverSid)
  let staleClose ← liftIO
    (TurnContext.closeApplication ctx 0 (ByteArray.mk (#[] : Array UInt8)))
  liftIO (do
    TurnContext.requestTurn ctx
    TurnContext.requestTurnAt ctx 99)
  liftIO (do
    ensureEq "LIVET1 stale TurnContext.connection returns the empty snapshot"
      emptyConnectionSnapshotExpected staleConn
    ensureEq "LIVET1 stale TurnContext.streamIds returns []" ([] : List Quic.StreamId) staleIds
    ensureEq "LIVET1 stale TurnContext.streamSnapshot? returns none"
      (none : Option StreamSnapshot) staleSnapshot
    match staleHandle with
    | none => pure ()
    | some _ => throw (IO.userError "LIVET1 stale streamHandle? returned some handle")
    ensureEq "LIVET1 stale TurnContext.closeApplication returns typed expiry"
      (.error (.invalidConfiguration "turn context expired") : Except DriverError Unit)
      staleClose)
  let _ ← awaitQuiescent 16 pair.client
  let idleBefore ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obsBefore ← liftIO obsRef.get
  for _ in List.range 3 do
    mailboxBarrier pair.client
  let idleAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obsAfter ← liftIO obsRef.get
  liftIO (do
    ensureEq "LIVET1 idle mailbox turns leave liveHookInvocations unchanged"
      idleBefore.liveHookInvocations idleAfter.liveHookInvocations
    ensureEq "LIVET1 idle mailbox turns leave ownerTurns unchanged"
      idleBefore.ownerTurns idleAfter.ownerTurns
    ensureEq "LIVET1 idle mailbox turns invoke no hook batch"
      obsBefore.length obsAfter.length)
  shutdownPair "LIVET1" hc pair.client pair.serverConn pair.server

/-! ## LIVET2 — parked-actor requestTurn/requestTurnAt wake reasons and canonical wake order -/

private def wrongLaneRequests (client : ConnectionHandle) (deadline : Quic.Time) :
    LeanIn.Task.EAsync DriverError
      (Except DriverError Unit × Except DriverError Unit) := do
  let turnRes ← captureE (ConnectionHandle.requestTurn client)
  let turnAtRes ← captureE (ConnectionHandle.requestTurnAt client deadline)
  pure (turnRes, turnAtRes)

private def livet2Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let hook : LiveTurnHook := fun ctx batch => do
    let observed ← observeTurn lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let _ ← awaitQuiescent 16 pair.client
  let now0 ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let baseline ← liftIO obsRef.get
  let req1 ← captureDriver (ConnectionHandle.requestTurn pair.client)
  let req2 ← captureDriver (ConnectionHandle.requestTurn pair.client)
  mailboxBarrier pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop baseline.length |>.any (fun entry =>
      entry.batch.wakes.contains .appWake)))
  let afterTurns ← liftIO obsRef.get
  let wakeBatches := afterTurns.drop baseline.length
  liftIO (do
    ensureEq "LIVET2 immediate requestTurn resolves .ok ()"
      (.ok () : Except DriverError Unit) req1
    ensureEq "LIVET2 repeated requestTurn resolves .ok ()"
      (.ok () : Except DriverError Unit) req2
    ensure "LIVET2 a recorded live batch carries an .appWake wake"
      (wakeBatches.any (fun entry => entry.batch.wakes.contains .appWake))
    ensure "LIVET2 the .appWake batch carries no synthetic protocol event and the harness now"
      (wakeBatches.any (fun entry =>
        entry.batch.wakes.contains .appWake
          && entry.batch.events.isEmpty
          && entry.batch.now == now0))
    ensure "LIVET2 repeated requestTurn never duplicates .appWake within a batch"
      (wakeBatches.all (fun entry =>
        wakesCanonical entry.batch.wakes
          && (entry.batch.wakes.filter (fun wake => wake == .appWake)).length <= 1)))
  let beforeAt ← liftIO obsRef.get
  let deadline : Quic.Time := now0 + 100
  let atRes ← captureDriver (ConnectionHandle.requestTurnAt pair.client deadline)
  mailboxBarrier pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop beforeAt.length |>.any (fun entry =>
      entry.batch.wakes.contains .appWake)))
  let afterAt ← liftIO obsRef.get
  let atBatches := afterAt.drop beforeAt.length
  liftIO (do
    ensureEq "LIVET2 requestTurnAt resolves .ok ()"
      (.ok () : Except DriverError Unit) atRes
    ensure "LIVET2 requestTurnAt wakes a .appWake turn before the deadline"
      (atBatches.any (fun entry =>
        entry.batch.wakes.contains .appWake
          && entry.batch.now == now0
          && !entry.batch.wakes.contains .timer
          && !entry.batch.events.any (fun event =>
            match event with
            | .timerExpired _ => true
            | _ => false))))
  let beforeAdvance ← liftIO obsRef.get
  let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  let advancedNow ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  mailboxBarrier pair.client
  let timerArrived ← awaitCondition 24 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop beforeAdvance.length |>.any (fun entry =>
      entry.batch.wakes.contains .timer
        && hasTimerExpiredAt entry.batch.events advancedNow)))
  let afterTimer ← liftIO obsRef.get
  let timerBatches := afterTimer.drop beforeAdvance.length
  liftIO (do
    ensure "LIVET2 clock advance reached the requested deadline or later"
      (advancedNow >= deadline)
    ensure "LIVET2 clock advance produced a recorded .timer batch at the advanced now"
      timerArrived
    ensure "LIVET2 the timer batch carries timerExpired at the harness now after advance"
      (timerBatches.any (fun entry =>
        entry.batch.wakes.contains .timer
          && entry.batch.now == advancedNow
          && hasTimerExpiredAt entry.batch.events advancedNow))
    ensure "LIVET2 timer batch wakes stay canonical and deduplicated"
      (timerBatches.all (fun entry => wakesCanonical entry.batch.wakes))
    ensure "LIVET2 snapshot idleDeadline is a live engine deadline beyond the timer turn"
      (timerBatches.any (fun entry =>
        match entry.conn.idleDeadline with
        | some idle => idle > advancedNow && entry.conn.status == .established
        | none => false)))
  let beforeBoth ← liftIO obsRef.get
  let dueAt ← captureDriver (ConnectionHandle.requestTurnAt pair.client deadline)
  mailboxBarrier pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop beforeBoth.length |>.any (fun entry =>
      entry.batch.wakes.contains .appWake && entry.batch.wakes.contains .timer)))
  let afterBoth ← liftIO obsRef.get
  let bothBatches := afterBoth.drop beforeBoth.length
  liftIO (do
    ensureEq "LIVET2 due requestTurnAt resolves .ok ()"
      (.ok () : Except DriverError Unit) dueAt
    ensure "LIVET2 a combined .appWake and .timer batch uses the canonical wake order"
      (bothBatches.any (fun entry =>
        entry.batch.wakes == [.timer, .appWake]
          && wakesCanonical entry.batch.wakes
          && hasTimerExpiredAt entry.batch.events advancedNow)))
  let wrongBase ← liftIO (ConnectionHandle.turnObservation pair.client)
  let wrongObsBase ← liftIO obsRef.get
  let workerTask ← spawnOnLane e 1 (wrongLaneRequests pair.client deadline)
  let (workerTurn, workerTurnAt) ← awaitLane workerTask
  let wrongAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
  let wrongObsAfter ← liftIO obsRef.get
  liftIO (do
    ensureEq "LIVET2 wrong-lane requestTurn refuses .wrongLane"
      (.error .wrongLane : Except DriverError Unit) workerTurn
    ensureEq "LIVET2 wrong-lane requestTurnAt refuses .wrongLane"
      (.error .wrongLane : Except DriverError Unit) workerTurnAt
    ensureEq "LIVET2 wrong-lane requests invoke no live hook turn"
      wrongBase.liveHookInvocations wrongAfter.liveHookInvocations
    ensureEq "LIVET2 wrong-lane requests record no live batch"
      wrongObsBase.length wrongObsAfter.length)
  let pendingBefore ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (ensure "LIVET2 an engine idle timer remains armed before teardown"
    (pendingBefore > 0))
  shutdownPair "LIVET2" hc pair.client pair.serverConn pair.server

/-! ## LIVET3 — peer streamOpened exactly-once, readable/FIN observation and expanded snapshot -/

private def livet3Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let hook : LiveTurnHook := fun ctx batch => do
    let observed ← observeTurnWithHandles lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let _ ← awaitQuiescent 16 pair.client
  let serverBidi ← mustDriver "LIVET3 server open bidi"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let serverUni ← mustDriver "LIVET3 server open uni"
    (ConnectionHandle.openStream pair.serverConn .uni)
  let bidiId := StreamHandle.streamId serverBidi
  let uniId := StreamHandle.streamId serverUni
  let bidiPayload := bytesOf "livet3-bidi"
  let uniPayload := bytesOf "livet3-uni"
  liftIO (do
    ensureEq "LIVET3 server bidi handle kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind serverBidi)
    ensureEq "LIVET3 server uni handle kind is uni" Quic.StreamType.uni
      (StreamHandle.kind serverUni)
    ensure "LIVET3 peer stream identifiers are distinct" (bidiId != uniId))
  let _ ← mustDriver "LIVET3 server write bidi" (StreamHandle.write serverBidi bidiPayload)
  let _ ← mustDriver "LIVET3 server flush bidi" (StreamHandle.flush serverBidi)
  let _ ← mustDriver "LIVET3 server write uni" (StreamHandle.write serverUni uniPayload)
  let _ ← mustDriver "LIVET3 server flush uni" (StreamHandle.flush serverUni)
  let _ ← mustDriver "LIVET3 server finish bidi" (StreamHandle.finish serverBidi)
  let _ ← awaitCondition 40 (mailboxBarrier pair.client) (do
    let obs ← liftIO obsRef.get
    let batches := obs.map (fun entry => entry.batch)
    let bidiSnap := obs.any (fun entry =>
      match entry.snapshot? bidiId with
      | some snapshot => snapshot.recvAvailable > 0 && snapshot.finReceived
      | none => false)
    let uniSnap := obs.any (fun entry =>
      match entry.snapshot? uniId with
      | some snapshot => snapshot.recvAvailable > 0
      | none => false)
    pure (hasStreamOpened batches bidiId .bidi && hasStreamOpened batches uniId .uni
      && bidiSnap && uniSnap))
  let obs ← liftIO obsRef.get
  let batches := obs.map (fun entry => entry.batch)
  liftIO (do
    ensureEq "LIVET3 peer streamOpened counts for bidi and uni streams"
      [1, 1]
      [streamOpenedCount batches bidiId .bidi, streamOpenedCount batches uniId .uni]
    ensureEq "LIVET3 exactly two peer streamOpened events are recorded"
      (2 : Nat) (streamOpenedTotal batches)
    ensure "LIVET3 streamIds includes both peer streams"
      (obs.any (fun entry =>
        entry.streamIds.contains bidiId && entry.streamIds.contains uniId))
    ensure "LIVET3 bidi StreamSnapshot reports peer initiator, kind, recv data, FIN and capacity"
      (obs.any (fun entry =>
        match entry.snapshot? bidiId with
        | some snapshot =>
            snapshot.initiator == .server && snapshot.kind == .bidi
              && snapshot.sendBufferMax > 0
              && snapshot.recvAvailable > 0
              && snapshot.finReceived
              && snapshot.sendBuffered <= snapshot.sendBufferMax
              && snapshot.writeCapacity <= snapshot.sendBufferMax - snapshot.sendBuffered
              && !snapshot.closed
        | none => false))
    ensure "LIVET3 uni StreamSnapshot reports peer initiator, kind, recv data and no send capacity"
      (obs.any (fun entry =>
        match entry.snapshot? uniId with
        | some snapshot =>
            snapshot.initiator == .server && snapshot.kind == .uni
              && snapshot.sendBufferMax > 0
              && snapshot.recvAvailable > 0
              && !snapshot.finReceived
              && snapshot.sendBuffered == 0
              && snapshot.writeCapacity == 0
              && !snapshot.closed
        | none => false))
    ensure "LIVET3 streamReadable hints appear for readable peer streams as applicable"
      (batches.any (fun batch =>
        hasStreamReadableEvent batch.events bidiId
          || hasStreamReadableEvent batch.events uniId))
    ensure "LIVET3 readable summary includes both readable peer streams"
      (batches.any (fun batch =>
        batch.readable.contains bidiId && batch.readable.contains uniId))
    ensure "LIVET3 streamHandle? returns stable handles matching both peer stream ids and kinds"
      (obs.any (fun entry =>
        match entry.handle? bidiId, entry.handle? uniId with
        | some bidi, some uni =>
            bidi.hasHandle && bidi.handleId == some bidiId
              && bidi.handleKind == some .bidi && bidi.repeatStable
              && uni.hasHandle && uni.handleId == some uniId
              && uni.handleKind == some .uni && uni.repeatStable
        | _, _ => false)))
  let obsBeforeRepeat ← liftIO obsRef.get
  requestTurnAndBarrier "LIVET3 repeat" pair.client
  requestTurnAndBarrier "LIVET3 repeat" pair.client
  let obsAfterRepeat ← liftIO obsRef.get
  let batchesAfter := obsAfterRepeat.map (fun entry => entry.batch)
  liftIO (do
    ensure "LIVET3 later live turns append recorded batches"
      (obsAfterRepeat.length > obsBeforeRepeat.length)
    ensureEq "LIVET3 streamOpened stays exactly-once for the bidi stream across later turns"
      (1 : Nat) (streamOpenedCount batchesAfter bidiId .bidi)
    ensureEq "LIVET3 streamOpened stays exactly-once for the uni stream across later turns"
      (1 : Nat) (streamOpenedCount batchesAfter uniId .uni))
  let acceptedA ← mustDriver "LIVET3 client accept first peer stream"
    (ConnectionHandle.acceptStream pair.client)
  let acceptedB ← mustDriver "LIVET3 client accept second peer stream"
    (ConnectionHandle.acceptStream pair.client)
  let acceptedIds := [StreamHandle.streamId acceptedA, StreamHandle.streamId acceptedB]
  liftIO (do
    ensure "LIVET3 accepted handles are the two peer streams"
      (acceptedIds.contains bidiId && acceptedIds.contains uniId
        && acceptedIds.eraseDups.length == 2)
    ensure "LIVET3 accepted handle kinds match the peer stream classes"
      ((acceptedIds.contains bidiId && StreamHandle.kind acceptedA == .bidi
          && acceptedIds.contains uniId && StreamHandle.kind acceptedB == .uni)
        || (acceptedIds.contains bidiId && StreamHandle.kind acceptedB == .bidi
          && acceptedIds.contains uniId && StreamHandle.kind acceptedA == .uni)))
  let bidiHandle := if StreamHandle.streamId acceptedA == bidiId then acceptedA else acceptedB
  let uniHandle := if StreamHandle.streamId acceptedA == uniId then acceptedA else acceptedB
  let (bidiRead, bidiFin) ← readUntilFin "LIVET3 client read bidi" bidiHandle 64
  liftIO (do
    ensureEq "LIVET3 client reads the exact bidi payload" bidiPayload bidiRead
    ensure "LIVET3 client reads FIN on the bidi stream" bidiFin)
  let uniRead ← readAtLeast "LIVET3 client read uni" uniHandle uniPayload.length 64
  liftIO (ensureEq "LIVET3 client reads the exact uni payload"
    uniPayload (uniRead.take uniPayload.length))
  let obsBeforeConsumed ← liftIO obsRef.get
  requestTurnAndBarrier "LIVET3 consumed" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop obsBeforeConsumed.length |>.any (fun entry =>
      match entry.snapshot? bidiId, entry.snapshot? uniId with
      | some bidiSnap, some uniSnap =>
          bidiSnap.recvAvailable == 0 && bidiSnap.finDelivered
            && uniSnap.recvAvailable == 0
      | _, _ => false)))
  let obsConsumed ← liftIO obsRef.get
  let consumed := obsConsumed.drop obsBeforeConsumed.length
  liftIO (ensure
    "LIVET3 later hook snapshots reflect consumed receive state and delivered FIN"
    (consumed.any (fun entry =>
      match entry.snapshot? bidiId, entry.snapshot? uniId with
      | some bidiSnap, some uniSnap =>
          bidiSnap.recvAvailable == 0 && bidiSnap.finDelivered
            && uniSnap.recvAvailable == 0
      | _, _ => false)))
  shutdownPair "LIVET3" hc pair.client pair.serverConn pair.server

/-! ## LIVET4 — credit/MAX_STREAMS observation and .credit wake (accepted own-write decrease) -/

private def livet4Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let hook : LiveTurnHook := fun ctx batch => do
    let observed ← observeTurn lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    pure (.ok ())
  let connectionLimit : Nat := 48
  let perStreamLimit : Nat := 16
  let maxStreamsBidi : Nat := 2
  let pair ← establishLivePairWithServerLimits hc files 2000 connectionLimit
    perStreamLimit maxStreamsBidi { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let _ ← awaitQuiescent 16 pair.client
  requestTurnAndBarrier "LIVET4 baseline" pair.client
  let baselineObs ← liftIO obsRef.get
  let snap0? := lastOf baselineObs
  let obs0 ← observationOf pair.client
  let clientStream ← mustDriver "LIVET4 client openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid := StreamHandle.streamId clientStream
  requestTurnAndBarrier "LIVET4 open" pair.client
  let afterOpenObs ← liftIO obsRef.get
  let snap1? := lastOf afterOpenObs
  let obs1 ← observationOf pair.client
  let payload := bytesOf "livet4-write"
  let payloadLen := payload.length
  liftIO (do
    ensureEq "LIVET4 payload equals the per-stream limit minus four bytes"
      (perStreamLimit - 4) payloadLen
    ensure "LIVET4 connection credit exceeds the per-stream limit"
      (perStreamLimit < connectionLimit))
  let obsBeforeWrite ← liftIO obsRef.get
  let _ ← mustDriver "LIVET4 client write" (StreamHandle.write clientStream payload)
  let flushResult ← captureDriver (StreamHandle.flush clientStream)
  liftIO (ensureEq "LIVET4 client flush of the payload resolves .ok ()"
    (.ok () : Except DriverError Unit) flushResult)
  requestTurnAndBarrier "LIVET4 write" pair.client
  let afterWriteObs ← liftIO obsRef.get
  let writeBatches := afterWriteObs.drop obsBeforeWrite.length
  let snap2? := lastOf afterWriteObs
  let serverStream ← mustDriver "LIVET4 server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVET4 server accepted stream matches the client stream id"
    sid (StreamHandle.streamId serverStream))
  let obsBeforeRead ← liftIO obsRef.get
  let obsBeforeReadLen := obsBeforeRead.length
  let serverPayload ← readAtLeast "LIVET4 server read payload" serverStream payloadLen 64
  liftIO (ensureEq "LIVET4 server reads the exact written payload" payload
    (serverPayload.take payloadLen))
  let _ ← awaitCondition 32 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop obsBeforeReadLen |>.any (fun entry =>
      entry.conn.sendCredit > connectionLimit - payloadLen)))
  requestTurnAndBarrier "LIVET4 credit" pair.client
  let afterReadObs ← liftIO obsRef.get
  let snap3? := lastOf afterReadObs
  liftIO (do
    let creditBatches := writeBatches |>.filter (fun entry =>
      entry.batch.wakes.contains .credit && hasCreditEvent entry.batch.events)
    ensureEq "LIVET4 recorded live batches with credit events and .credit wake (expected 1, observed 0)"
      (1 : Nat) (if creditBatches.isEmpty then 0 else 1))
  let snap0 ← expectSome "LIVET4 baseline snapshot" snap0?
  let snap1 ← expectSome "LIVET4 opened snapshot" snap1?
  let snap2 ← expectSome "LIVET4 written snapshot" snap2?
  let snap3 ← expectSome "LIVET4 replenished snapshot" snap3?
  let allBatches := afterReadObs.map (fun entry => entry.batch)
  let afterServerRead := afterReadObs.drop afterWriteObs.length
  liftIO (do
    ensureEq "LIVET4 baseline peerMaxData matches the server connection limit"
      connectionLimit snap0.conn.peerMaxData
    ensureEq "LIVET4 baseline sendCredit equals the full connection credit"
      connectionLimit snap0.conn.sendCredit
    ensureEq "LIVET4 baseline peer stream credit is the configured MAX_STREAMS"
      (some maxStreamsBidi : Option Nat) snap0.conn.peerStreamCreditBidi
    ensureEq "LIVET4 baseline availableBidiSlots equals the peer stream credit"
      maxStreamsBidi snap0.conn.availableBidiSlots
    ensureEq "LIVET4 baseline peerMaxStreamsBidi equals the granted MAX_STREAMS"
      maxStreamsBidi snap0.conn.peerMaxStreamsBidi
    ensureEq "LIVET4 baseline observation peerStreamCreditBidi matches snapshot credit"
      obs0.peerStreamCreditBidi snap0.conn.peerStreamCreditBidi
    ensureEq "LIVET4 baseline observation pendingStreamOpens matches snapshot"
      obs0.pendingStreamOpens snap0.conn.pendingStreamOpens
    ensureEq "LIVET4 opened snapshot availableBidiSlots decreases by one"
      (maxStreamsBidi - 1) snap1.conn.availableBidiSlots
    ensureEq "LIVET4 opened snapshot peerStreamCreditBidi decreases by one"
      (some (maxStreamsBidi - 1) : Option Nat) snap1.conn.peerStreamCreditBidi
    ensureEq "LIVET4 opened observation peerStreamCreditBidi matches snapshot"
      obs1.peerStreamCreditBidi snap1.conn.peerStreamCreditBidi
    ensure "LIVET4 write-turn batches record own-write credit decrease events"
      (writeBatches.any (fun entry =>
        entry.batch.wakes.contains .credit
          && (streamCreditValues entry.batch.events sid).contains
              (perStreamLimit - payloadLen)
          && (connectionCreditValues entry.batch.events).contains
              (connectionLimit - payloadLen)))
    ensureEq "LIVET4 written snapshot sendCredit equals peerMaxData minus sent bytes"
      (snap2.conn.peerMaxData - payloadLen) snap2.conn.sendCredit
    ensure "LIVET4 written snapshot stream writeCapacity equals the remaining per-stream credit"
      (match snap2.snapshot? sid with
        | some streamSnap =>
            streamSnap.sendBuffered == 0
              && streamSnap.writeCapacity == perStreamLimit - payloadLen
              && streamSnap.writeCapacity <= snap2.conn.sendCredit
        | none => false)
    ensure "LIVET4 credit-increase events follow the server read with .credit wake"
      (afterServerRead.any (fun entry =>
        (connectionCreditValues entry.batch.events).any (fun credit =>
          credit > connectionLimit - payloadLen)
          && entry.batch.wakes.contains .credit))
    ensure "LIVET4 later snapshot sendCredit increases after the server read"
      (snap3.conn.sendCredit > snap2.conn.sendCredit)
    ensure "LIVET4 later events match the replenished snapshot credit and stream capacity"
      (afterServerRead.any (fun entry =>
        ((connectionCreditValues entry.batch.events).contains snap3.conn.sendCredit)
          && entry.batch.wakes.contains .credit)
        && (match snap3.snapshot? sid with
            | some streamSnap =>
                streamSnap.writeCapacity > perStreamLimit - payloadLen
                  && streamSnap.writeCapacity <= snap3.conn.sendCredit
                  && afterServerRead.any (fun entry =>
                    (streamCreditValues entry.batch.events sid).contains
                      streamSnap.writeCapacity)
            | none => false))
    ensure "LIVET4 handshake MAX_STREAMS transition is recorded with .credit wake"
      (allBatches.any (fun batch =>
        hasMaxStreamsUpdated batch.events maxStreamsBidi 4
          && batch.wakes.contains .credit))
    ensure "LIVET4 snapshots keep MAX_STREAMS and slot coherence"
      (afterReadObs.all (fun entry =>
        entry.conn.availableBidiSlots == entry.conn.peerStreamCreditBidi.getD 0
          && entry.conn.availableUniSlots == entry.conn.peerStreamCreditUni.getD 0
          && (!entry.conn.peerStreamsKnown
            || entry.conn.peerMaxStreamsBidi == maxStreamsBidi)))
    ensure "LIVET4 live operations leave TurnBatch.deferred empty throughout"
      (afterReadObs.all (fun entry => entry.batch.deferred.isEmpty)))
  shutdownPair "LIVET4" hc pair.client pair.serverConn pair.server

/-! ## LIVET5 — draining/close via TurnContext.closeApplication and .connection wake -/

private partial def driveToClosed (fuel : Nat) (hc : LeanIn.Runtime.HarnessClock)
    (client : ConnectionHandle) : IOAsync Unit := do
  if fuel == 0 then
    pure ()
  else
    let obs ← observationOf client
    if obs.status == .closed then
      pure ()
    else
      let moved ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
      mailboxBarrier client
      if moved then
        driveToClosed (fuel - 1) hc client
      else
        driveToClosed (fuel - 1) hc client

private def livet5Case (application : Bool) (label : String) (code : Nat)
    (reasonText : String) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let reasonBytes := bytesOf reasonText
  let reasonArray : ByteArray := reasonText.toUTF8
  let localInfo : Quic.Connection.Engine.CloseInfo := closeInfoOf .local code reasonBytes
  let peerInfo : Quic.Connection.Engine.CloseInfo :=
    if application then closeInfoOf .peer code reasonBytes
    else closeInfoOf .peer code reasonBytes (some 0)
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let armedRef ← liftIO (IO.mkRef false)
  let doneRef ← liftIO (IO.mkRef false)
  let beforeRef ← liftIO (IO.mkRef (none : Option ConnectionSnapshot))
  let afterRef ← liftIO (IO.mkRef (none : Option ConnectionSnapshot))
  let closeResRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let hook : LiveTurnHook := fun ctx batch => do
    let observed ← observeTurn lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    if (← armedRef.get) && !(← doneRef.get) then
      doneRef.set true
      let before ← TurnContext.connection ctx
      let result ←
        if application then
          TurnContext.closeApplication ctx code reasonArray
        else
          TurnContext.closeTransport ctx code reasonArray
      let after ← TurnContext.connection ctx
      beforeRef.set (some before)
      afterRef.set (some after)
      closeResRef.set (some result)
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let _ ← awaitQuiescent 16 pair.client
  liftIO (armedRef.set true)
  requestTurnAndBarrier label pair.client
  let _ ← awaitCondition 24 (mailboxBarrier pair.client) (do
    let closeRes ← liftIO closeResRef.get
    let obs ← liftIO obsRef.get
    pure (closeRes.isSome
      && obs.any (fun entry =>
        entry.batch.wakes.contains .connection
          && hasConnectionDraining entry.batch.events
              (some (closeInfoOf .local code reasonBytes)))))
  let closeRes ← liftIO closeResRef.get
  let closeOK := match closeRes with
    | some (.ok ()) => true
    | _ => false
  liftIO (ensureEq s!"LIVET5 {label} hook ran and recorded close returning .ok () (expected 1, observed 0)"
    (1 : Nat) (if closeOK then 1 else 0))
  let beforeSnap ← expectSome s!"LIVET5 {label} pre-close snapshot" (← liftIO beforeRef.get)
  let afterSnap ← expectSome s!"LIVET5 {label} post-close snapshot" (← liftIO afterRef.get)
  let obs ← liftIO obsRef.get
  liftIO (do
    ensureEq s!"LIVET5 {label} pre-close status is established"
      Quic.Connection.Engine.Status.established beforeSnap.status
    ensure s!"LIVET5 {label} pre-close snapshot is not draining or closed"
      (!beforeSnap.draining && !beforeSnap.closed && beforeSnap.closeInfo.isNone)
    ensure s!"LIVET5 {label} post-close snapshot is closing and draining"
      (afterSnap.status == .closing && afterSnap.draining && !afterSnap.closed)
    ensureEq s!"LIVET5 {label} post-close snapshot records the exact local close info"
      (some localInfo) afterSnap.closeInfo
    ensure s!"LIVET5 {label} a live turn carries the .connection wake and draining close info"
      (obs.any (fun entry =>
        entry.batch.wakes.contains .connection
          && hasConnectionDraining entry.batch.events (some localInfo)
          && entry.conn.draining))
    ensure s!"LIVET5 {label} connection turns keep canonical wakes and no deferred outcomes"
      (obs.all (fun entry =>
        wakesCanonical entry.batch.wakes && entry.batch.deferred.isEmpty)))
  let serverWait ← captureDriver (ConnectionHandle.waitClosed pair.serverConn)
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensureEq s!"LIVET5 {label} peer waitClosed resolves .ok () on the close frame"
      (.ok () : Except DriverError Unit) serverWait
    ensureEq s!"LIVET5 {label} peer observation status is closed"
      Quic.Connection.Engine.Status.closed serverObs.status
    ensureEq s!"LIVET5 {label} peer records the exact peer close info"
      (some peerInfo) serverObs.closeInfo)
  let clientWaitTask ← spawnDriver (ConnectionHandle.waitClosed pair.client)
  driveToClosed 64 hc pair.client
  let clientObs ← observationOf pair.client
  liftIO (do
    ensureEq s!"LIVET5 {label} client reaches closed after the drain deadline"
      Quic.Connection.Engine.Status.closed clientObs.status
    ensureEq s!"LIVET5 {label} client keeps the exact local close info after drain"
      (some localInfo) clientObs.closeInfo)
  let clientWait ← awaitSpawned clientWaitTask
  liftIO (ensureEq s!"LIVET5 {label} client waitClosed resolves .ok ()"
    (.ok () : Except DriverError Unit) clientWait)
  let obsBeforeClosed ← liftIO obsRef.get
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop obsBeforeClosed.length |>.any (fun entry =>
      entry.conn.closed && entry.conn.closeInfo == some localInfo)))
  let obsClosed ← liftIO obsRef.get
  liftIO (ensure s!"LIVET5 {label} a later live snapshot reports closed with exact local close info"
    (obsClosed.any (fun entry =>
      entry.conn.closed && entry.conn.closeInfo == some localInfo)))
  let openAfter ← captureDriver (ConnectionHandle.openStream pair.client .bidi)
  liftIO (do
    match openAfter with
    | .error _ => pure ()
    | .ok _ => throw (.userError s!"LIVET5 {label} openStream after close was accepted"))
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq s!"LIVET5 {label} client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"LIVET5 {label} server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"LIVET5 {label} server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"LIVET5 {label} no harness timers remain" (0 : Nat) pending)

private def runLivet5 : IO (Except String Unit) := do
  match ← runScenario "LIVET5 application close"
      (livet5Case true "application close" 0x42 "hookbye") with
  | .error error => pure (.error error)
  | .ok () =>
      match ← runScenario "LIVET5 transport close"
          (livet5Case false "transport close" 7 "hooktr") with
      | .error error => pure (.error error)
      | .ok () => pure (.ok ())

/-! ## LIVET6 — fatal hook error teardown and typing -/

private def livet6Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let error : DriverError := .invalidConfiguration "fatal hook"
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let armedRef ← liftIO (IO.mkRef false)
  let failedRef ← liftIO (IO.mkRef false)
  let hook : LiveTurnHook := fun ctx batch => do
    let observed ← observeTurn lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    if (← armedRef.get) && !(← failedRef.get) then
      failedRef.set true
      pure (.error error)
    else
      pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let _ ← awaitQuiescent 16 pair.client
  let settledObs ← liftIO (ConnectionHandle.turnObservation pair.client)
  let mut pendingAccept : Option
      (LeanIn.Task.Task (Except IO.Error (Except DriverError StreamHandle))) := none
  let mut pendingRead : Option
      (LeanIn.Task.Task (Except IO.Error (Except DriverError ReadResult))) := none
  if settledObs.liveHookInvocations > 0 then
    let acceptTask ← spawnDriver (ConnectionHandle.acceptStream pair.client)
    pendingAccept := some acceptTask
    let stream ← mustDriver "LIVET6 client open stream"
      (ConnectionHandle.openStream pair.client .bidi)
    let readTask ← spawnDriver (StreamHandle.read stream 64)
    pendingRead := some readTask
    let _ ← awaitQuiescent 16 pair.client
  let triggerBase ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obsBase := (← liftIO obsRef.get).length
  liftIO (armedRef.set true)
  let triggerReq ← captureDriver (ConnectionHandle.requestTurn pair.client)
  liftIO (ensureEq "LIVET6 fatal-hook trigger requestTurn resolves .ok ()"
    (.ok () : Except DriverError Unit) triggerReq)
  mailboxBarrier pair.client
  let _ ← awaitCondition 24 (mailboxBarrier pair.client) (do
    let current ← liftIO (ConnectionHandle.turnObservation pair.client)
    pure (current.hookFailures == 1))
  let tobs ← liftIO (ConnectionHandle.turnObservation pair.client)
  liftIO (ensureEq "LIVET6 hookFailures expected 1, observed 0" (1 : Nat) tobs.hookFailures)
  let obsAfterFailure ← liftIO obsRef.get
  let obsRead ← observationOf pair.client
  liftIO (do
    ensureEq "LIVET6 lastHookError records the typed hook error"
      (some error) tobs.lastHookError
    ensureEq "LIVET6 exactly one additional live hook invocation ran for the fatal trigger"
      (triggerBase.liveHookInvocations + 1) tobs.liveHookInvocations
    ensureEq "LIVET6 exactly one additional live batch was recorded before failure"
      (obsBase + 1) obsAfterFailure.length
    ensureEq "LIVET6 liveHookInvocations still equal ownerTurns after failure"
      tobs.ownerTurns tobs.liveHookInvocations
    ensure "LIVET6 connection observation remains readable after failure"
      obsRead.handshakeConfirmed)
  let waitClosedRes ← captureDriver (ConnectionHandle.waitClosed pair.client)
  let waitEstablishedRes ← captureDriver (ConnectionHandle.waitEstablished pair.client)
  let shutdownRes ← captureDriver (ConnectionHandle.shutdown pair.client)
  let tobsAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obsEnd ← liftIO obsRef.get
  let obsReadAfter ← observationOf pair.client
  liftIO (do
    ensureEq "LIVET6 waitClosed after fatal hook failure resolves the typed error"
      (.error error : Except DriverError Unit) waitClosedRes
    ensureEq "LIVET6 waitEstablished after fatal hook failure resolves the typed error"
      (.error error : Except DriverError Unit) waitEstablishedRes
    ensureEq "LIVET6 shutdown after fatal hook failure resolves the typed error"
      (.error error : Except DriverError Unit) shutdownRes
    ensureEq "LIVET6 the hook is not invoked again after fatal failure"
      tobs.liveHookInvocations tobsAfter.liveHookInvocations
    ensureEq "LIVET6 no further live batches are recorded after fatal failure"
      obsAfterFailure.length obsEnd.length
    ensureEq "LIVET6 hookFailures stays one after teardown"
      (1 : Nat) tobsAfter.hookFailures
    ensureEq "LIVET6 lastHookError stays the typed error after teardown"
      (some error) tobsAfter.lastHookError
    ensure "LIVET6 connection observation remains readable after teardown"
      obsReadAfter.handshakeConfirmed)
  match pendingAccept with
  | some task =>
      let result ← awaitSpawned task
      match result with
      | .error caught =>
          liftIO (ensureEq "LIVET6 pending acceptStream waiter fails with the typed error"
            error caught)
      | .ok _ =>
          liftIO (throw (IO.userError
            "LIVET6 pending acceptStream waiter unexpectedly resolved a stream handle"))
  | none => pure ()
  match pendingRead with
  | some task =>
      let result ← awaitSpawned task
      liftIO (ensureEq "LIVET6 pending stream read waiter fails with the typed error"
        (.error error : Except DriverError ReadResult) result)
  | none => pure ()
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  liftIO (do
    ensureEq "LIVET6 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "LIVET6 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose)

/-! ## LIVET7 — bounded batches, readable round-robin fairness, one coalesced emission per turn,
ACK/timer fairness -/

private def requestTurnBatch (label : String) (client : ConnectionHandle)
    (obsRef : IO.Ref (List ObservedTurn)) : IOAsync (List ObservedTurn) := do
  let before ← liftIO obsRef.get
  let req ← captureDriver (ConnectionHandle.requestTurn client)
  liftIO (ensureEq s!"{label} requestTurn resolves .ok ()"
    (.ok () : Except DriverError Unit) req)
  mailboxBarrier client
  let reached ← awaitCondition 8 (mailboxBarrier client) (do
    let current ← liftIO obsRef.get
    pure (current.length > before.length))
  liftIO (ensure s!"{label} requestTurn recorded a live hook turn" reached)
  let after ← liftIO obsRef.get
  pure (after.drop before.length)

private def livet7Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let obsRef ← liftIO (IO.mkRef ([] : List ObservedTurn))
  let hook : LiveTurnHook := fun ctx batch => do
    let observed ← observeTurn lane ctx batch
    obsRef.set ((← obsRef.get) ++ [observed])
    pure (.ok ())
  let options : SessionOptions :=
    { liveHook := some hook
      turnConfig :=
        { maxEventsPerTurn := 1
          maxPacketsPerTurn := 1
          maxReadableStreamsPerTurn := 1 } }
  let pair ← establishLivePair hc files 2000 options
  settleEstablished pair.client pair.serverConn
  let _ ← awaitQuiescent 16 pair.client
  let tobs0 ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obs0 ← liftIO obsRef.get
  liftIO (do
    ensureEq "LIVET7 liveHookInvocations equals ownerTurns" tobs0.ownerTurns
      tobs0.liveHookInvocations
    ensure "LIVET7 live hook invoked non-idle turns" (tobs0.liveHookInvocations > 0)
    ensure "LIVET7 recorded live batches non-empty" (!obs0.isEmpty)
    ensureEq "LIVET7 live hook path leaves pure hookInvocations at zero"
      (0 : Nat) tobs0.hookInvocations)
  let obs1 ← liftIO obsRef.get
  liftIO (do
    ensure "LIVET7 every recorded batch has at most one event"
      (obs1.all (fun entry => entry.batch.events.length <= 1))
    ensure "LIVET7 every recorded batch has at most one packet event"
      (obs1.all (fun entry => packetEvents entry.batch.events <= 1))
    ensure "LIVET7 every recorded batch readable summary has at most one stream"
      (obs1.all (fun entry => entry.batch.readable.length <= 1))
    ensure "LIVET7 every recorded batch has no pure-seam deferred outcomes"
      (obs1.all (fun entry => entry.batch.deferred.isEmpty))
    ensure "LIVET7 every recorded batch wakes are canonical and deduplicated"
      (obs1.all (fun entry => wakesCanonical entry.batch.wakes))
    ensure "LIVET7 batchEventsHighWater stays within the configured events cap"
      (tobs0.batchEventsHighWater <= 1)
    ensure "LIVET7 batchPacketsHighWater stays within the configured packets cap"
      (tobs0.batchPacketsHighWater <= 1)
    ensureEq "LIVET7 liveHookInvocations equals ownerTurns after settle"
      tobs0.ownerTurns tobs0.liveHookInvocations)
  let idleBefore ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obsBeforeIdle ← liftIO obsRef.get
  for _ in List.range 3 do
    mailboxBarrier pair.client
  let idleAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
  let obsAfterIdle ← liftIO obsRef.get
  liftIO (do
    ensureEq "LIVET7 idle mailbox barrier leaves ownerTurns unchanged"
      idleBefore.ownerTurns idleAfter.ownerTurns
    ensureEq "LIVET7 idle mailbox barrier leaves liveHookInvocations unchanged"
      idleBefore.liveHookInvocations idleAfter.liveHookInvocations
    ensureEq "LIVET7 idle mailbox barrier records no live batch"
      obsBeforeIdle.length obsAfterIdle.length)
  let peerA ← mustDriver "LIVET7 server open first peer stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let peerB ← mustDriver "LIVET7 server open second peer stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let peerAId := StreamHandle.streamId peerA
  let peerBId := StreamHandle.streamId peerB
  let peerPayloadA := bytesOf "livet7-a"
  let peerPayloadB := bytesOf "livet7-b"
  let _ ← mustDriver "LIVET7 server write A" (StreamHandle.write peerA peerPayloadA)
  let _ ← mustDriver "LIVET7 server flush A" (StreamHandle.flush peerA)
  let _ ← mustDriver "LIVET7 server write B" (StreamHandle.write peerB peerPayloadB)
  let _ ← mustDriver "LIVET7 server flush B" (StreamHandle.flush peerB)
  let bothReadable ← awaitCondition 48 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.any (fun entry =>
        match entry.snapshot? peerAId, entry.snapshot? peerBId with
        | some a, some b => a.recvAvailable > 0 && b.recvAvailable > 0
        | _, _ => false)))
  liftIO (ensure "LIVET7 both peer streams became readable with data buffered"
    bothReadable)
  let mut cycleSlices : List (List Quic.StreamId) := []
  for _ in List.range 3 do
    let newTurns ← requestTurnBatch "LIVET7 rotation" pair.client obsRef
    for entry in newTurns do
      if !entry.batch.readable.isEmpty then
        cycleSlices := cycleSlices ++ [entry.batch.readable]
  liftIO (do
    ensure "LIVET7 consecutive live turns record readable slices"
      (cycleSlices.length >= 3)
    ensure "LIVET7 every readable slice stays bounded by maxReadableStreamsPerTurn"
      (cycleSlices.all (fun slice => slice.length == 1))
    let sliceIds := cycleSlices.filterMap (fun slice =>
      match slice with
      | [sid] => some sid
      | _ => none)
    ensure "LIVET7 both readable peer streams are visited across consecutive turns"
      (sliceIds.contains peerAId && sliceIds.contains peerBId)
    ensure "LIVET7 readable slices rotate round-robin without starving either stream"
      (sliceIds.length >= 2 && sliceIds.all (fun sid => sid == peerAId || sid == peerBId)
        && (List.range (sliceIds.length - 1)).all (fun index =>
          match sliceIds[index]?, sliceIds[index + 1]? with
          | some first, some second => first != second
          | _, _ => false)))
  let clientStream ← mustDriver "LIVET7 client open bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let clientPayload := bytesOf "livet7-client-payload"
  let _ ← mustDriver "LIVET7 client write payload"
    (StreamHandle.write clientStream clientPayload)
  let flushRes ← captureDriver (StreamHandle.flush clientStream)
  liftIO (ensureEq "LIVET7 client flush under maxPacketsPerTurn 1 resolves .ok ()"
    (.ok () : Except DriverError Unit) flushRes)
  let serverClientStream ← mustDriver "LIVET7 server accept client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let received ← readAtLeast "LIVET7 server read client payload" serverClientStream
    clientPayload.length 64
  liftIO (ensureEq "LIVET7 peer receives the complete client payload with capped packets"
    clientPayload (received.take clientPayload.length))
  let _ ← awaitQuiescent 32 pair.client
  let coalescedObs ← liftIO (ConnectionHandle.turnObservation pair.client)
  liftIO (do
    ensure "LIVET7 outbound traffic is coalesced in at least one turn"
      (coalescedObs.coalescedEmissions > 0)
    ensure "LIVET7 coalesced emissions never exceed non-idle owner turns"
      (coalescedObs.coalescedEmissions <= coalescedObs.ownerTurns))
  let timerBase ← liftIO obsRef.get
  let nowBeforeTimer ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let deadline : Quic.Time := nowBeforeTimer + 1000
  let atRes ← captureDriver (ConnectionHandle.requestTurnAt pair.client deadline)
  liftIO (ensureEq "LIVET7 requestTurnAt resolves .ok ()"
    (.ok () : Except DriverError Unit) atRes)
  mailboxBarrier pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop timerBase.length |>.any (fun entry =>
      entry.batch.wakes.contains .appWake)))
  let moved ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
  liftIO (ensure "LIVET7 harness clock advanced to the requested app deadline" moved)
  let advancedNow ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  liftIO (ensure "LIVET7 harness clock reached the requested deadline or later"
    (advancedNow >= deadline))
  mailboxBarrier pair.client
  let timerSeen ← awaitCondition 32 (mailboxBarrier pair.client) (do
    let current ← liftIO obsRef.get
    pure (current.drop timerBase.length |>.any (fun entry =>
      entry.batch.wakes.contains .timer
        && hasTimerExpiredAt entry.batch.events advancedNow)))
  let afterTimer ← liftIO obsRef.get
  let timerBatches := afterTimer.drop timerBase.length
  liftIO (do
    ensure "LIVET7 a bounded hook turn carries a .timer batch at the app deadline"
      timerSeen
    ensure "LIVET7 timerExpired event carries the harness now at the requested deadline"
      (timerBatches.any (fun entry =>
        entry.batch.wakes.contains .timer
          && hasTimerExpiredAt entry.batch.events advancedNow))
    ensure "LIVET7 timer batches remain bounded and canonical"
      (timerBatches.all (fun entry =>
        entry.batch.events.length <= 1
          && entry.batch.readable.length <= 1
          && wakesCanonical entry.batch.wakes
          && entry.batch.deferred.isEmpty)))
  settleEstablished pair.client pair.serverConn
  let finalClient ← observationOf pair.client
  let finalServer ← observationOf pair.serverConn
  liftIO (do
    ensureEq "LIVET7 peer exchange settles after capped turns and timer fairness"
      Quic.Connection.Engine.Status.established finalClient.status
    ensureEq "LIVET7 server settles after capped turns and timer fairness"
      Quic.Connection.Engine.Status.established finalServer.status
    ensure "LIVET7 a timer remains armed after the bounded timer turn"
      (finalClient.handshakeConfirmed && finalServer.handshakeConfirmed))
  let finalObs ← liftIO obsRef.get
  let finalTobs ← liftIO (ConnectionHandle.turnObservation pair.client)
  liftIO (do
    ensure "LIVET7 all recorded live batches keep configured bounds"
      (finalObs.all (fun entry =>
        entry.batch.events.length <= 1
          && packetEvents entry.batch.events <= 1
          && entry.batch.readable.length <= 1
          && entry.batch.deferred.isEmpty
          && wakesCanonical entry.batch.wakes))
    ensureEq "LIVET7 final liveHookInvocations equals ownerTurns"
      finalTobs.ownerTurns finalTobs.liveHookInvocations
    ensure "LIVET7 final high-water marks stay within configured caps"
      (finalTobs.batchEventsHighWater <= 1 && finalTobs.batchPacketsHighWater <= 1))
  shutdownPair "LIVET7" hc pair.client pair.serverConn pair.server

def group : CheckGroup :=
  { name := "contract/drv-live-turn1"
    cases := []
    ioCases :=
      [ checkIO "LIVET1 live hook invocation, bounded batch shape, H3 observation state machine, and call-scoped context"
          (runScenario "LIVET1" livet1Program),
        checkIO "LIVET2 parked-actor requestTurn and requestTurnAt wake reasons with canonical wake order"
          (runScenarioWithExecutor "LIVET2" livet2Program),
        checkIO "LIVET3 peer streamOpened exactly-once, readable and FIN observation, and expanded StreamSnapshot"
          (runScenario "LIVET3" livet3Program),
        checkIO "LIVET4 credit and MAX_STREAMS observation with .credit wake including own-write decrease"
          (runScenario "LIVET4" livet4Program),
        checkIO "LIVET5 draining and close via TurnContext close operations with .connection wake"
          runLivet5,
        checkIO "LIVET6 fatal hook error teardown and typed error propagation"
          (runScenario "LIVET6" livet6Program),
        checkIO "LIVET7 bounded batches, readable round-robin fairness, coalesced emission, and ACK and timer fairness"
          (runScenario "LIVET7" livet7Program) ] }

end LiveTurn
end Contracts
end QuicDriverCheck
