import QuicDriver.Types
import LeanIn

/-!
# Shared stream state, handles, admission and cancelable waits

This module owns the opaque `StreamHandle` wrapper and the stream-local state shared by the
client session and the server loop: bounded per-stream send buffers with backpressure, local
close/reset/stop/connection-close/idle-timeout terminal causes, deterministic post-FIN EOF,
pending-read withdrawal, the bounded FIFO for parked stream opens over peer `MAX_STREAMS`
credit, and the stream-view backend seam.

`StreamHandle`'s representation is opaque: its `Impl`/`Spec` are `private` and there are no
public fields or projections of `Impl`. Construction and connection plumbing
(`StreamHandle.mkInternal`, `StreamLocal`, `StreamCore` types and helpers, and the backend
`make` functions) are package-internal seam declarations used only by `QuicDriver.Session` and
`QuicDriver.Loop`, because Lean 4 exposes only file-local `private` visibility; they are not
public API.
-/

namespace QuicDriver

private def streamLiftIO {ε α : Type} (action : IO α) : LeanIn.Task.EAsync ε α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

/-! ## Shared stream-local state -/

private structure StreamLocalState where
  /-- Ordered locally written chunks not yet accepted by a flush submission. -/
  chunks : Array ByteArray := #[]
  /-- Exact total byte length of `chunks`. -/
  sendBuffered : Nat := 0
  /-- Whether this handle can no longer be used (local close, shutdown, or connection close). -/
  closed : Bool := false
  /-- Whether this handle was released locally, or its driver loop shut down. -/
  localClosed : Bool := false
  /-- Whether the owning connection closed by protocol close, peer close, or transport error. -/
  connectionClosed : Bool := false
  /-- Whether the owning connection closed by the negotiated idle timeout. -/
  idleTimedOut : Bool := false
  /-- Application error code from a peer RESET_STREAM action, when received. -/
  peerReset : Option Nat := none
  /-- Application error code from a peer STOP_SENDING action, when received. -/
  peerStopped : Option Nat := none
  /-- Whether this handle has already delivered the peer's FIN to its caller. -/
  finDelivered : Bool := false
  /-- Whether a local `takeData` call has already delivered a pending peer reset. -/
  resetDelivered : Bool := false
  /-- Whether a local `takeData` call has already delivered a pending peer stop-sending. -/
  stoppedDelivered : Bool := false
  /-- Whether a local `takeData` call has already delivered a pending closed terminal. -/
  closedDelivered : Bool := false
  /-- Application error code of a locally sent STOP_SENDING, when recorded. -/
  stopSendingSent : Option Nat := none
  /-- Whether a local write-half finish has already succeeded on this handle. -/
  finished : Bool := false
  /-- Configured bound on the local unsent write buffer in bytes. -/
  maxBuffer : Nat := 16384
  /-- Writers parked while the bounded buffer cannot accept their bytes. -/
  writers : List (LeanIn.Task.Join Unit) := []
  /-- Local counter for pending-read withdrawal tokens on this stream. -/
  nextPendingReadToken : Nat := 0

namespace StreamLocal

private structure Impl where
  state : Std.Mutex StreamLocalState
  /-- The shared scheduling route used to wake a parked writer from plain `IO`. -/
  wakePush : LeanIn.Task.Item → BaseIO Unit

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end StreamLocal

/-- Read-only view of one stream's local state for live snapshot construction. -/
structure StreamLocalView where
  bufferLength : Nat
  maxBuffer : Nat
  closed : Bool
  localClosed : Bool
  idleTimedOut : Bool
  connectionClosed : Bool
  peerReset : Option Nat
  peerStopped : Option Nat
  finDelivered : Bool
  resetDelivered : Bool
  stoppedDelivered : Bool
  closedDelivered : Bool
  stopSendingSent : Option Nat
  finished : Bool
  deriving Repr, DecidableEq, BEq

/-- Opaque stream-local state shared by a stream handle and its owning connection. Its
representation is private (`Impl`/`Spec` and `StreamLocalState` are `private`), with no public
field, projection or eliminator. The namespace helpers are package-internal seam for
`QuicDriver.Session` and `QuicDriver.Loop`. -/
def StreamLocal : Type := (StreamLocal.spec).ty

namespace StreamLocal

private def ofImpl (impl : Impl) : StreamLocal := (spec).ofImpl impl
private def toImpl (streamLocal : StreamLocal) : Impl := (spec).toImpl streamLocal

/-- Snapshot this stream-local state for live `StreamSnapshot` construction. -/
def view (streamLocal : StreamLocal) : IO StreamLocalView :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    pure
      { bufferLength := st.sendBuffered
        maxBuffer := st.maxBuffer
        closed := st.closed
        localClosed := st.localClosed
        idleTimedOut := st.idleTimedOut
        connectionClosed := st.connectionClosed
        peerReset := st.peerReset
        peerStopped := st.peerStopped
        finDelivered := st.finDelivered
        resetDelivered := st.resetDelivered
        stoppedDelivered := st.stoppedDelivered
        closedDelivered := st.closedDelivered
        stopSendingSent := st.stopSendingSent
        finished := st.finished }

/-- Create fresh stream-local state with the configured send-buffer bound. -/
def new (maxBuffer : Nat) (wakePush : LeanIn.Task.Item → BaseIO Unit) : IO StreamLocal := do
  pure (ofImpl
    { state := ← Std.Mutex.new ({ maxBuffer := maxBuffer } : StreamLocalState)
      wakePush := wakePush })

private def wakeWriters (impl : Impl) : IO Unit := do
  let writers ← impl.state.atomically do
    let st ← get
    set { st with writers := [] }
    pure st.writers
  for join in writers do
    LeanIn.Task.Join.resolveFirst join impl.wakePush ()

private def wakeWritersOf (streamLocal : StreamLocal) : IO Unit :=
  wakeWriters (toImpl streamLocal)

/-- Materialize the ordered chunk queue into one byte list for an engine boundary. -/
private def materializeChunks (chunks : Array ByteArray) : Quic.Bytes :=
  (chunks.foldl (fun acc (chunk : ByteArray) => acc ++ chunk.data) (#[] : Array UInt8)).toList

/-- Consume a byte prefix from an ordered chunk list, returning the remaining chunks and the
number of bytes consumed, or `none` when the chunks do not start with the given prefix. -/
private partial def consumeChunks (chunks : List ByteArray) (data : List UInt8)
    (consumed : Nat) : Option (List ByteArray × Nat) :=
  match data with
  | [] => some (chunks, consumed)
  | _ =>
      match chunks with
      | [] => none
      | chunk :: rest =>
          let chunkBytes := chunk.toList
          if data.length < chunkBytes.length then
            if chunkBytes.take data.length == data then
              let suffix := chunkBytes.drop data.length
              some (ByteArray.mk suffix.toArray :: rest, consumed + data.length)
            else
              none
          else
            if chunkBytes == data.take chunkBytes.length then
              consumeChunks rest (data.drop chunkBytes.length)
                (consumed + chunkBytes.length)
            else
              none

private def checkOpen (st : StreamLocalState) : Except DriverError Unit :=
  if st.localClosed then
    .error .handleClosed
  else if st.idleTimedOut then
    .error .idleTimeout
  else if st.connectionClosed then
    .error (.engine .connectionClosed)
  else
    match st.peerReset with
    | some code => .error (.streamReset code)
    | none =>
        match st.peerStopped with
        | some code => .error (.streamStopped code)
        | none => .ok ()

private inductive WriteStep where
  | accepted
  | parked
  | failed (error : DriverError)

private def awaitUnitJoin (join : LeanIn.Task.Join Unit) :
    LeanIn.Task.EAsync DriverError Unit :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun _ ctx' => k (.ok ()) ctx')⟩

private partial def writeLoop (streamLocal : StreamLocal) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl streamLocal
  let waiter ← streamLiftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let step : WriteStep ← streamLiftIO (impl.state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.failed error)
    | .ok () =>
        if bytes.length > st.maxBuffer then
          pure (.failed .sendBufferLimitExceeded)
        else if st.sendBuffered + bytes.length ≤ st.maxBuffer then
          set { st with
                chunks := st.chunks.push (ByteArray.mk bytes.toArray)
                sendBuffered := st.sendBuffered + bytes.length }
          pure .accepted
        else
          set { st with writers := waiter :: st.writers }
          pure .parked)
  match step with
  | .accepted => pure ()
  | .failed error => throw error
  | .parked =>
      awaitUnitJoin waiter
      writeLoop streamLocal bytes

/-- Buffer bytes for later submission on this stream. Accepts the whole buffer when it fits
within the configured bound, parks while buffered bytes plus the write exceed the bound until a
flush acceptance, reset, local release or connection close wakes the writer, and refuses a
single write larger than the bound with `sendBufferLimitExceeded` without mutating the buffer. -/
def write (streamLocal : StreamLocal) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError Unit :=
  writeLoop streamLocal bytes

def flushSnapshot (streamLocal : StreamLocal) :
    IO (Except DriverError (Option Quic.Bytes)) :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        if st.sendBuffered == 0 then pure (.ok none)
        else pure (.ok (some (materializeChunks st.chunks)))

def clearFlush (streamLocal : StreamLocal) (data : Quic.Bytes) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    let st ← get
    if st.sendBuffered >= data.length then
      match consumeChunks st.chunks.toList data 0 with
      | some (rest, consumed) =>
          set { st with
                chunks := rest.toArray
                sendBuffered := st.sendBuffered - consumed }
      | none => pure ()
    else
      pure ()
  wakeWriters impl

def clearBuffer (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    modify fun st => { st with chunks := #[], sendBuffered := 0 }
  wakeWriters impl

/-- Append owned non-empty chunks to the ordered send queue with no ingress copy. -/
def appendChunks (streamLocal : StreamLocal) (chunks : Array ByteArray) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    let nonEmpty := chunks.filter (fun chunk => chunk.size > 0)
    let total := nonEmpty.foldl (fun acc chunk => acc + chunk.size) 0
    modify fun st => { st with
      chunks := st.chunks ++ nonEmpty
      sendBuffered := st.sendBuffered + total }

/-- Record that a local STOP_SENDING error code was sent. -/
def markStopSendingSent (streamLocal : StreamLocal) (code : Nat) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with stopSendingSent := some code }

def markResetDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with resetDelivered := true }

def markStoppedDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with stoppedDelivered := true }

def markClosedDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with closedDelivered := true }

def precheck (streamLocal : StreamLocal) : IO (Except DriverError Unit) :=
  (toImpl streamLocal).state.atomically do
    pure (checkOpen (← get))

/-- Check whether a write-half finish may run: termination errors refuse first, an already
finished open stream reports `ok true`, and an unfinished open stream reports `ok false`. -/
def beginFinish (streamLocal : StreamLocal) : IO (Except DriverError Bool) :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () => pure (.ok st.finished)

/-- Record that a local write-half finish succeeded on this handle. -/
def markFinished (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with finished := true }

def close (streamLocal : StreamLocal) : IO Bool := do
  let impl := toImpl streamLocal
  let changed ← impl.state.atomically do
    let st ← get
    if st.closed then pure false
    else
      set { st with closed := true, localClosed := true }
      pure true
  if changed then wakeWriters impl
  pure changed

def markClosed (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    modify fun st => { st with closed := true, localClosed := true }
  wakeWriters impl

def markConnectionClosed (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    modify fun st => { st with closed := true, connectionClosed := true }
  wakeWriters impl

def markIdleTimeout (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    modify fun st => { st with closed := true, idleTimedOut := true }
  wakeWriters impl

def markReset (streamLocal : StreamLocal) (code : Nat) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    modify fun st => { st with peerReset := some code }
  wakeWriters impl

def markStopped (streamLocal : StreamLocal) (code : Nat) : IO Unit := do
  let impl := toImpl streamLocal
  impl.state.atomically do
    modify fun st => { st with peerStopped := some code }
  wakeWriters impl

def markFinDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).state.atomically do
    modify fun st => { st with finDelivered := true }

def isClosed (streamLocal : StreamLocal) : IO Bool :=
  (toImpl streamLocal).state.atomically do
    pure (← get).closed

def readPrecheck (streamLocal : StreamLocal) :
    IO (Except DriverError (Option ReadResult)) :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    if st.localClosed then pure (.error .handleClosed)
    else if st.idleTimedOut then pure (.error .idleTimeout)
    else if st.connectionClosed then pure (.error (.engine .connectionClosed))
    else
      match st.peerReset with
      | some code => pure (.ok (some (.reset code)))
      | none =>
          match st.peerStopped with
          | some code => pure (.ok (some (.stopped code)))
          | none =>
              if st.finDelivered then
                pure (.ok (some (.data [] false)))
              else
                pure (.ok none)

/-- Allocate a local token identifying one pending read registration on this stream. -/
def allocPendingToken (streamLocal : StreamLocal) : IO Nat :=
  (toImpl streamLocal).state.atomically do
    let st ← get
    let token := st.nextPendingReadToken
    set { st with nextPendingReadToken := token + 1 }
    pure token

end StreamLocal

/-! ## Internal shared stream-core types -/

namespace StreamCore

def awaitJoin {α : Type} (join : LeanIn.Task.Join (Except DriverError α)) :
    LeanIn.Task.EAsync DriverError α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error error) ctx')⟩

/-- One parked stream-open request in the FIFO admission queue. -/
structure PendingOpen where
  token : Nat
  kind : Quic.StreamType
  reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)

/-- One parked stream read in the connection owner lane. -/
structure PendingStreamRead where
  id : Nat
  sid : Quic.StreamId
  token : Nat
  maxBytes : Nat
  reply : LeanIn.Task.Join (Except DriverError ReadResult)

private structure AdmissionQueueImpl where
  entries : List PendingOpen := []

private structure AdmissionQueueSpec where
  ty : Type
  ofImpl : AdmissionQueueImpl → ty
  toImpl : ty → AdmissionQueueImpl

private def admissionQueueSpecImpl : AdmissionQueueSpec where
  ty := AdmissionQueueImpl
  ofImpl := id
  toImpl := id

private opaque admissionQueueSpec : AdmissionQueueSpec := admissionQueueSpecImpl

/-- Opaque bounded-FIFO admission queue of parked stream-open requests. -/
def AdmissionQueue : Type := (admissionQueueSpec).ty

namespace AdmissionQueue

private def ofImpl (impl : AdmissionQueueImpl) : AdmissionQueue :=
  (admissionQueueSpec).ofImpl impl
private def toImpl (queue : AdmissionQueue) : AdmissionQueueImpl :=
  (admissionQueueSpec).toImpl queue

def empty : AdmissionQueue := ofImpl {}

def depth (queue : AdmissionQueue) : Nat :=
  (toImpl queue).entries.length

def isEmpty (queue : AdmissionQueue) : Bool :=
  depth queue == 0

def head? (queue : AdmissionQueue) : Option PendingOpen :=
  match (toImpl queue).entries with
  | [] => none
  | entry :: _ => some entry

/-- Append a request when the queue is below `capacity`; refuse with `none` when full. -/
def enqueueBounded (queue : AdmissionQueue) (capacity : Nat) (entry : PendingOpen) :
    Option AdmissionQueue :=
  if depth queue < capacity then
    some (ofImpl { entries := (toImpl queue).entries ++ [entry] })
  else
    none

def dropHead (queue : AdmissionQueue) : AdmissionQueue :=
  ofImpl
    { entries :=
        match (toImpl queue).entries with
        | [] => []
        | _ :: rest => rest }

def removeToken (queue : AdmissionQueue) (token : Nat) :
    AdmissionQueue × Option PendingOpen :=
  let entries := (toImpl queue).entries
  match entries.find? (fun entry => entry.token == token) with
  | none => (queue, none)
  | some found =>
      (ofImpl { entries := entries.filter (fun entry => entry.token != token) },
        some found)

def takeAll (queue : AdmissionQueue) : AdmissionQueue × List PendingOpen :=
  (empty, (toImpl queue).entries)

def replies (queue : AdmissionQueue) :
    List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) :=
  (toImpl queue).entries.map (fun entry => entry.reply)

end AdmissionQueue

/-- Shared per-connection stream bookkeeping held by the owner-lane client session and server
connection loop: local handles, pending reads and accepts, parked opens, and peer reset/stop
notifications. -/
structure StreamSideState where
  nextReadId : Nat := 0
  nextOpenToken : Nat := 0
  locals : List (Quic.StreamId × StreamLocal) := []
  pendingReads : List PendingStreamRead := []
  pendingAccepts : List (LeanIn.Task.Join (Except DriverError Quic.StreamId)) := []
  pendingOpens : AdmissionQueue := AdmissionQueue.empty
  resets : List (Quic.StreamId × Nat) := []
  stops : List (Quic.StreamId × Nat) := []

def StreamSideState.findLocal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option StreamLocal :=
  (streams.locals.find? (fun entry => entry.1 == sid)).map Prod.snd

def StreamSideState.terminal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option ReadResult :=
  match streams.resets.find? (fun entry => entry.1 == sid) with
  | some entry => some (.reset entry.2)
  | none =>
      match streams.stops.find? (fun entry => entry.1 == sid) with
      | some entry => some (.stopped entry.2)
      | none => none

def StreamSideState.appendCode (entries : List (Quic.StreamId × Nat))
    (sid : Quic.StreamId) (code : Nat) : List (Quic.StreamId × Nat) :=
  if entries.any (fun entry => entry.1 == sid) then entries
  else entries ++ [(sid, code)]

/-- Remaining peer-granted stream credit for each direction, or `(none, none)` before the peer's
transport parameters are known. -/
def peerStreamCredits {S : Type} (state : Quic.Connection.Engine.State S) :
    Option Nat × Option Nat :=
  match state.peerTransportParameters with
  | none => (none, none)
  | some _ =>
      let bidi := state.streams.localBidi.maxStreams - state.streams.localBidi.nextIndex
      let uni := state.streams.localUni.maxStreams - state.streams.localUni.nextIndex
      (some bidi, some uni)

/-- Build the read-only stream-credit observation fields from a driver state. -/
def observationCredits {S : Type} (state : Quic.Connection.Engine.State S) :
    (Option Nat × Option Nat) :=
  peerStreamCredits state

/-- Typed cause reported to stream operations and pending stream waiters when a connection
closes: `idleTimeout` for a negotiated idle timeout, `.engine .connectionClosed` for every
other local, peer, transport or application close. -/
def connectionCloseError (closed? : Option Quic.Connection.Engine.CloseInfo)
    (closeInfo : Option Quic.Connection.Engine.CloseInfo) : DriverError :=
  match closed? <|> closeInfo with
  | some info =>
      if info.source == Quic.Connection.Engine.CloseSource.idleTimeout then
        .idleTimeout
      else .engine .connectionClosed
  | none => .engine .connectionClosed

/-! ## Stream-handle backend seam -/

/-- Connection-supplied operations behind the public `StreamHandle` interface. -/
structure StreamBackendOps where
  /-- The connection's access check (client owner-lane affinity; unconditional on the server). -/
  guard : LeanIn.Task.EAsync DriverError Unit
  flush : Quic.StreamId → StreamLocal → LeanIn.Task.EAsync DriverError Unit
  finish : Quic.StreamId → StreamLocal → LeanIn.Task.EAsync DriverError Unit
  reset : Quic.StreamId → StreamLocal → Nat → LeanIn.Task.EAsync DriverError Unit
  stopSending : Quic.StreamId → StreamLocal → Nat → LeanIn.Task.EAsync DriverError Unit
  /-- Enqueue a read request carrying a withdrawal token and reply cell, returning once the
  request is queued on the owner lane. -/
  beginRead : Quic.StreamId → StreamLocal → Nat → Nat →
      LeanIn.Task.Join (Except DriverError ReadResult) → LeanIn.Task.EAsync DriverError Unit
  /-- Withdraw a still-pending read registration on the owner lane without consuming bytes. -/
  withdrawRead : Quic.StreamId → Nat → LeanIn.Task.EAsync DriverError Unit

private structure StreamBackendImpl where
  ops : StreamBackendOps

private structure StreamBackendSpec where
  ty : Type
  ofImpl : StreamBackendImpl → ty
  toImpl : ty → StreamBackendImpl

private def streamBackendSpecImpl : StreamBackendSpec where
  ty := StreamBackendImpl
  ofImpl := id
  toImpl := id

private opaque streamBackendSpec : StreamBackendSpec := streamBackendSpecImpl

/-- Opaque backend seam of one connection behind `StreamHandle`; package-internal to
`QuicDriver.Session` and `QuicDriver.Loop`, not public API. -/
def StreamBackend : Type := (streamBackendSpec).ty

/-- Package-internal seam: `Loop.lean` constructs connection backends through this. -/
def StreamBackend.make (ops : StreamBackendOps) : StreamBackend :=
  (streamBackendSpec).ofImpl { ops := ops }

private def StreamBackend.opsOf (backend : StreamBackend) : StreamBackendOps :=
  ((streamBackendSpec).toImpl backend).ops

/-- Connection-supplied operations behind parked and cancelable stream opens. -/
structure OpenBackendOps where
  /-- The connection's access check (client owner-lane affinity; unconditional on the server). -/
  guard : LeanIn.Task.EAsync DriverError Unit
  /-- Allocate a local token identifying one open request for withdrawal. -/
  allocOpenToken : IO Nat
  /-- Enqueue an open request carrying its withdrawal token and reply cell. -/
  beginOpen : Quic.StreamType → Nat →
      LeanIn.Task.Join (Except DriverError Quic.StreamId) →
      LeanIn.Task.EAsync DriverError Unit
  /-- Withdraw a still-pending open registration on the owner lane without consuming credit or
  stream index. -/
  withdrawOpen : Nat → LeanIn.Task.EAsync DriverError Unit

private structure OpenBackendImpl where
  ops : OpenBackendOps

private structure OpenBackendSpec where
  ty : Type
  ofImpl : OpenBackendImpl → ty
  toImpl : ty → OpenBackendImpl

private def openBackendSpecImpl : OpenBackendSpec where
  ty := OpenBackendImpl
  ofImpl := id
  toImpl := id

private opaque openBackendSpec : OpenBackendSpec := openBackendSpecImpl

/-- Opaque backend seam of one connection behind parked and cancelable stream opens;
package-internal to `QuicDriver.Session` and `QuicDriver.Loop`, not public API. -/
def OpenBackend : Type := (openBackendSpec).ty

/-- Package-internal seam: `Loop.lean` constructs connection backends through this. -/
def OpenBackend.make (ops : OpenBackendOps) : OpenBackend :=
  (openBackendSpec).ofImpl { ops := ops }

private def OpenBackend.opsOf (backend : OpenBackend) : OpenBackendOps :=
  ((openBackendSpec).toImpl backend).ops

/-! ## Cancelable wait race -/

inductive RaceOutcome (α : Type) where
  | reply (value : Except DriverError α)
  | stopped
  | timedOut

private def spawnAsync {α : Type} (action : LeanIn.Task.Async α) :
    LeanIn.Task.EAsync DriverError (LeanIn.Task.Task α) :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.spawn action)

/-- Race a pending reply join against the caller's stop handle and optional deadline using the
LeanIn leaf race and first-wins join resolution. The reply join is observed through a spawned
wrapper so cancelling a losing watcher never writes into the pending registration. -/
def awaitReplyRace {α : Type}
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit) (deadline : Option Std.Time.Millisecond.Offset)
    (reply : LeanIn.Task.Join (Except DriverError α)) :
    LeanIn.Task.EAsync DriverError (RaceOutcome α) := do
  let replyAction : LeanIn.Task.Async (Except DriverError α) :=
    ⟨fun k ctx => LeanIn.Task.Join.onReady reply ctx k⟩
  let hReply ← spawnAsync replyAction
  let stopAction : LeanIn.Task.Async (Except DriverError α) := do
    let _ ← LeanIn.Task.Async.await stop
    pure (.error .cancelled)
  let hStop ← spawnAsync stopAction
  let others ← match deadline with
    | none => pure ([hStop] : List (LeanIn.Task.Task (Except DriverError α)))
    | some offset =>
        let expiry : LeanIn.Task.Async (Except DriverError α) := do
          let _ ← clock.sleep offset
          pure (.error .deadline)
        let hExpiry ← spawnAsync expiry
        pure [hStop, hExpiry]
  let loser : Except DriverError α := .error .cancelled
  let (winner, result) ← LeanIn.Task.EAsync.ofAsync
    (LeanIn.Runtime.Leaf.race hooks loser hReply others)
  if winner == 0 then
    pure (.reply result)
  else if winner == 1 then
    pure .stopped
  else
    pure .timedOut

end StreamCore

/-! ## Opaque stream handle and public operations -/

namespace StreamHandle

private structure Impl where
  id : Quic.StreamId
  streamLocal : StreamLocal
  backend : StreamCore.StreamBackend

private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

end StreamHandle

/-- Opaque owner-lane stream handle. Its representation is opaque: `Impl` and `Spec` are
`private`, with no public fields, projections or eliminator of `Impl`. The public operations are
the consumer interface; `mkInternal` and the backend seam are package-internal declarations for
`QuicDriver.Session` and `QuicDriver.Loop`, not public API. -/
def StreamHandle : Type := (StreamHandle.spec).ty

namespace StreamHandle

private def ofImpl (impl : Impl) : StreamHandle := (spec).ofImpl impl
private def toImpl (handle : StreamHandle) : Impl := (spec).toImpl handle

/-- Internal producer used by the client and server connection backends. -/
def mkInternal (id : Quic.StreamId) (streamLocal : StreamLocal)
    (backend : StreamCore.StreamBackend) : StreamHandle :=
  ofImpl { id := id, streamLocal := streamLocal, backend := backend }

/-- The stream's identifier. -/
def streamId (handle : StreamHandle) : Quic.StreamId :=
  (toImpl handle).id

/-- The stream's direction class (bidirectional or unidirectional). -/
def kind (handle : StreamHandle) : Quic.StreamType :=
  Quic.StreamId.kind (streamId handle)

/-- Whether this local stream handle has been closed. -/
def closed (handle : StreamHandle) : IO Bool :=
  StreamLocal.isClosed (toImpl handle).streamLocal

/-- Buffer bytes for later submission on this stream, within the configured bound and with
backpressure while the bound is reached. Refuses a locally closed handle, an owning connection
that closed or timed out, a peer reset/stop notification, or a single write larger than the
configured bound with the matching typed error. -/
def write (handle : StreamHandle) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  (StreamCore.StreamBackend.opsOf impl.backend).guard
  StreamLocal.write impl.streamLocal bytes

/-- Submit the buffered bytes with an engine `writeStream` (`fin = false`) event and clear the
submitted prefix only when the engine accepts it. The owner-lane loop takes the buffer snapshot
when it processes the queued command, so overlapping flushes serialize and the bytes are
submitted once; an empty buffer is a successful no-op, and a refused submission leaves the
buffer intact so the caller may retry. Refuses a locally closed handle, a closed connection,
or a peer reset/stop notification with its typed error code. -/
def flush (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  ops.flush impl.id impl.streamLocal

/-- Finish this stream's sending half. The owner-lane loop snapshots the current local buffer
when it processes the queued command: a non-empty buffer is submitted with FIN in one engine
`writeStream` event and its prefix cleared only when the engine accepts it, while an empty
buffer submits the engine `finishStream` event. Refuses a locally closed handle, a closed
connection, or a peer reset/stop notification with its typed error code. A refused submission
leaves the buffer intact so the caller may retry. After success a repeat finish succeeds
without a second engine or wire operation. -/
def finish (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ← streamLiftIO (StreamLocal.beginFinish impl.streamLocal) with
  | .error error => throw error
  | .ok true => pure ()
  | .ok false =>
      ops.finish impl.id impl.streamLocal
      streamLiftIO (StreamLocal.markFinished impl.streamLocal)

/-- Reset this stream's sending half with application error code `code`, mapping to the engine
`resetStream` event. A locally closed handle or peer reset/stop notification refuses before the
engine; an unrepresentable application error code is refused with the engine's codec refusal.
Engine refusals, including a repeated reset, are preserved. On an accepted reset any locally
buffered unsent bytes are discarded; a refused reset leaves them intact. -/
def reset (handle : StreamHandle) (code : Nat) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  ops.reset impl.id impl.streamLocal code

/-- Ask the peer to stop sending on this stream by sending `stopSending` with application
error code `code`, mapping to the engine `stopSending` event. Refuses a locally closed handle,
a peer reset/stop notification, an unrepresentable application error code (engine codec
refusal), or an engine stream refusal. Local buffered bytes are unaffected. -/
def stopSending (handle : StreamHandle) (code : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  ops.stopSending impl.id impl.streamLocal code

private def finishReadResult (streamLocal : StreamLocal)
    (result : Except DriverError ReadResult) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  match result with
  | .ok r =>
      match r with
      | .data _ true =>
          streamLiftIO (StreamLocal.markFinDelivered streamLocal)
          pure r
      | _ => pure r
  | .error error => throw error

private def retireRead (id : Quic.StreamId) (streamLocal : StreamLocal)
    (ops : StreamCore.StreamBackendOps) (token : Nat)
    (reply : LeanIn.Task.Join (Except DriverError ReadResult)) (cause : DriverError) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  match ← streamLiftIO (LeanIn.Task.Join.value? reply) with
  | some result => finishReadResult streamLocal result
  | none =>
      let withdrawal : Except DriverError Unit ←
        try
          ops.withdrawRead id token
          pure (.ok ())
        catch error => pure (.error error)
      match ← streamLiftIO (LeanIn.Task.Join.value? reply) with
      | some result => finishReadResult streamLocal result
      | none =>
          match withdrawal with
          | .error error => throw error
          | .ok () => throw cause

/-- Read up to `maxBytes` contiguous bytes from this stream. Waits while no data, FIN, reset, or
stop-sending outcome is available; a zero-byte bound returns the current engine read result
immediately. A peer RESET_STREAM or STOP_SENDING action is delivered as `ReadResult.reset` or
`ReadResult.stopped` with its application error code. Consumed bytes advance the engine's
receive credit frames. -/
def read (handle : StreamHandle) (maxBytes : Nat) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ← streamLiftIO (StreamLocal.readPrecheck impl.streamLocal) with
  | .error error => throw error
  | .ok (some result) => pure result
  | .ok none =>
      let reply ← streamLiftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError ReadResult)))
      let token ← streamLiftIO (StreamLocal.allocPendingToken impl.streamLocal)
      ops.beginRead impl.id impl.streamLocal maxBytes token reply
      let result ← StreamCore.awaitJoin reply
      finishReadResult impl.streamLocal (.ok result)

/-- Cancelable, deadline-bounded read mirroring LeanIn's `recv?` idiom. A winning stop throws
`DriverError.cancelled`; a winning deadline throws `DriverError.deadline`; both withdraw the
pending read registration on the owner lane without consuming bytes, while an already-resolved
read result stands. -/
def read? (handle : StreamHandle) (maxBytes : Nat)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ← streamLiftIO (StreamLocal.readPrecheck impl.streamLocal) with
  | .error error => throw error
  | .ok (some result) => pure result
  | .ok none =>
      let reply ← streamLiftIO
        (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except DriverError ReadResult)))
      let token ← streamLiftIO (StreamLocal.allocPendingToken impl.streamLocal)
      ops.beginRead impl.id impl.streamLocal maxBytes token reply
      match ← StreamCore.awaitReplyRace hooks clock stop deadline reply with
      | .reply result => finishReadResult impl.streamLocal result
      | .stopped => retireRead impl.id impl.streamLocal ops token reply .cancelled
      | .timedOut => retireRead impl.id impl.streamLocal ops token reply .deadline

/-- Release this local handle idempotently. No FIN, RESET_STREAM, or STOP_SENDING frame is
sent and the engine's stream state is untouched; later operations on the handle refuse with
`DriverError.handleClosed`. -/
def close (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let _ ← streamLiftIO (StreamLocal.close (toImpl handle).streamLocal)
  pure ()

end StreamHandle

namespace StreamCore

/-- Wait for one admitted stream-open identifier. -/
private def awaitOpen (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) :
    LeanIn.Task.EAsync DriverError Quic.StreamId :=
  awaitJoin reply

/-- Validate and begin an open request, returning its reply cell and withdrawal token. -/
private def beginOpenRequest (backend : OpenBackend) (kind : Quic.StreamType) :
    LeanIn.Task.EAsync DriverError
      (Nat × LeanIn.Task.Join (Except DriverError Quic.StreamId)) := do
  let ops := OpenBackend.opsOf backend
  ops.guard
  let reply ← streamLiftIO (LeanIn.Task.Join.new :
    IO (LeanIn.Task.Join (Except DriverError Quic.StreamId)))
  let token ← streamLiftIO (ops.allocOpenToken)
  ops.beginOpen kind token reply
  pure (token, reply)

/-- Park and wait for a stream-open admission, unbounded, returning its stream identifier. -/
def openUnbounded (backend : OpenBackend) (kind : Quic.StreamType) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  let (_, reply) ← beginOpenRequest backend kind
  awaitOpen reply

private def retireOpen (ops : OpenBackendOps) (token : Nat)
    (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) (cause : DriverError) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  match ← streamLiftIO (LeanIn.Task.Join.value? reply) with
  | some result =>
      match result with
      | .ok sid => pure sid
      | .error error => throw error
  | none =>
      let withdrawal : Except DriverError Unit ←
        try
          ops.withdrawOpen token
          pure (.ok ())
        catch error => pure (.error error)
      match ← streamLiftIO (LeanIn.Task.Join.value? reply) with
      | some result =>
          match result with
          | .ok sid => pure sid
          | .error error => throw error
      | none =>
          match withdrawal with
          | .error error => throw error
          | .ok () => throw cause

/-- Cancelable, deadline-bounded stream open. A winning stop throws `DriverError.cancelled`; a
winning deadline throws `DriverError.deadline`; both withdraw the parked FIFO entry without
consuming stream credit or index, while an already-admitted open stands. -/
def openCancelable (backend : OpenBackend) (kind : Quic.StreamType)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  let ops := OpenBackend.opsOf backend
  let (token, reply) ← beginOpenRequest backend kind
  match ← awaitReplyRace hooks clock stop deadline reply with
  | .reply result =>
      match result with
      | .ok sid => pure sid
      | .error error => throw error
  | .stopped => retireOpen ops token reply .cancelled
  | .timedOut => retireOpen ops token reply .deadline

end StreamCore

end QuicDriver
