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

namespace StreamCore

/-- A bounded slice of an owned `ByteArray` used by the local send queue. The invariant is
`offset + length ≤ bytes.size`, and empty slices are never stored. -/
structure ChunkSlice where
  bytes : ByteArray
  offset : Nat := 0
  length : Nat := 0
  deriving Inhabited, DecidableEq, BEq

instance : Repr ChunkSlice where
  reprPrec slice _ :=
    s!"ChunkSlice({reprStr slice.bytes.toList}, {slice.offset}, {slice.length})"

namespace ChunkSlice

/-- Whole non-empty `ByteArray` as a slice, or `none` for an empty chunk. -/
def whole? (bytes : ByteArray) : Option ChunkSlice :=
  if bytes.size == 0 then none
  else some { bytes := bytes, offset := 0, length := bytes.size }

end ChunkSlice

/-- Exact total byte length of an ordered slice queue. -/
def slicesLength (slices : Array ChunkSlice) : Nat :=
  slices.foldl (fun acc slice => acc + slice.length) 0

/-- Copy the bytes of one slice into a fresh array. -/
def sliceData (slice : ChunkSlice) : Array UInt8 :=
  slice.bytes.data.extract slice.offset (slice.offset + slice.length)

/-- Wrap one owned `ByteArray` as an ordered slice queue, normalizing empty bytes away. -/
def slicesOfByteArray (bytes : ByteArray) : Array ChunkSlice :=
  match ChunkSlice.whole? bytes with
  | none => #[]
  | some slice => #[slice]

/-- Materialize the ordered slices into one byte list at the engine boundary. -/
def materializeSlices (slices : Array ChunkSlice) : Quic.Bytes :=
  (slices.foldl (fun acc slice => acc ++ sliceData slice) (#[] : Array UInt8)).toList

private partial def materializeSlicesByteArrayAux (slices : Array ChunkSlice) (i : Nat)
    (acc : Array UInt8) : Array UInt8 :=
  if i >= slices.size then acc
  else
    let slice := slices[i]!
    materializeSlicesByteArrayAux slices (i + 1) (acc ++ sliceData slice)

/-- Materialize ordered slices into one fresh owned `ByteArray` without a list conversion. -/
def materializeSlicesByteArray (slices : Array ChunkSlice) : ByteArray :=
  ByteArray.mk (materializeSlicesByteArrayAux slices 0 #[])

private partial def takePrefixAux (slices : Array ChunkSlice) (i remaining : Nat)
    (acc : Array UInt8) (consumed : Nat) : Array UInt8 × Array ChunkSlice × Nat :=
  if i >= slices.size then
    (acc, #[], consumed)
  else if remaining == 0 then
    (acc, slices.extract i slices.size, consumed)
  else
    let slice := slices[i]!
    if slice.length <= remaining then
      takePrefixAux slices (i + 1) (remaining - slice.length)
        (acc ++ sliceData slice) (consumed + slice.length)
    else
      let taken :=
        slice.bytes.data.extract slice.offset (slice.offset + remaining)
      let kept : ChunkSlice :=
        { slice with
            offset := slice.offset + remaining
            length := slice.length - remaining }
      (acc ++ taken, #[kept] ++ slices.extract (i + 1) slices.size,
        consumed + remaining)

/-- Take at most the first `n` bytes from the front of the ordered slice queue as a fresh owned
`ByteArray`, returning the remaining slices and the consumed byte count. A partially consumed
slice keeps its adjusted offset and length. -/
def takePrefixSlices (slices : Array ChunkSlice) (n : Nat) :
    ByteArray × Array ChunkSlice × Nat :=
  let (acc, rest, consumed) := takePrefixAux slices 0 n #[] 0
  (ByteArray.mk acc, rest, consumed)

private partial def materializePrefixAux (slices : Array ChunkSlice) (i remaining : Nat)
    (acc : Array UInt8) : Array UInt8 :=
  if i >= slices.size || remaining == 0 then acc
  else
    let slice := slices[i]!
    let count := min slice.length remaining
    let next :=
      if count == 0 then acc
      else acc ++ slice.bytes.data.extract slice.offset (slice.offset + count)
    materializePrefixAux slices (i + 1) (remaining - count) next

/-- Materialize at most the first `n` bytes of the ordered slices at the engine boundary. -/
def materializePrefix (slices : Array ChunkSlice) (n : Nat) : Quic.Bytes :=
  (materializePrefixAux slices 0 n #[]).toList

private partial def dropPrefixAux (slices : Array ChunkSlice) (i remaining : Nat)
    (acc : Array ChunkSlice) (consumed : Nat) : Array ChunkSlice × Nat :=
  if i >= slices.size then
    (acc, consumed)
  else if remaining == 0 then
    (acc ++ slices.extract i slices.size, consumed)
  else
    let slice := slices[i]!
    if slice.length <= remaining then
      dropPrefixAux slices (i + 1) (remaining - slice.length) acc (consumed + slice.length)
    else
      let kept := { slice with
        offset := slice.offset + remaining
        length := slice.length - remaining }
      (acc.push kept ++ slices.extract (i + 1) slices.size, consumed + remaining)

/-- Drop up to `n` bytes from the front of the ordered slice queue and report the consumed
byte count, adjusting a partially consumed slice's offset and length. -/
def dropPrefix (slices : Array ChunkSlice) (n : Nat) : Array ChunkSlice × Nat :=
  dropPrefixAux slices 0 n #[] 0

/-- A non-locking single-writer cell over `OwnerLaneCell`: all access happens on the session's
owner lane, with no mutex on the read/modify/write path. -/
structure OwnerCell (α : Type) where
  private cell : LeanIn.Runtime.OwnerLaneCell α
  private ne : Nonempty α

namespace OwnerCell

/-- Allocate a published owner-lane cell holding `initial`. -/
def new {α : Type} (initial : α) : IO (OwnerCell α) := do
  let cell ← LeanIn.Runtime.OwnerLaneCell.new initial
  LeanIn.Runtime.OwnerLaneCell.markOnPublish cell
  pure { cell := cell, ne := ⟨initial⟩ }

/-- Run one state action directly against the cell, storing the resulting state. -/
def atomically {α β : Type} (owner : OwnerCell α) (k : StateT α IO β) : IO β := do
  let _ : Nonempty α := owner.ne
  let s0 ← LeanIn.Runtime.OwnerLaneCell.get owner.cell
  let (b, s1) ← k s0
  LeanIn.Runtime.OwnerLaneCell.set owner.cell s1
  pure b

/-- Read the stored value directly without a lock. -/
def read {α : Type} (owner : OwnerCell α) : IO α := do
  let _ : Nonempty α := owner.ne
  let value ← LeanIn.Runtime.OwnerLaneCell.get owner.cell
  pure value

/-- Replace the stored value directly without a lock. -/
def write {α : Type} (owner : OwnerCell α) (value : α) : IO Unit := do
  LeanIn.Runtime.OwnerLaneCell.set owner.cell value

end OwnerCell

/-- Owner-lane pool of reusable outgoing datagram buffers keyed by exact datagram length.
LeanIn v0.29's owner-lane `PinnedClient.sendTo` takes a whole `ByteArray` and copies it
synchronously into the native request shim before returning, with no offset/length argument or
reusable native send buffer. The driver therefore reuses its own `ByteArray` of the requested
length: a matching buffer is filled in place at the engine-action boundary, sent through the
owner-lane send path, and returned to the pool only after that send completes. Reuse counts
driver buffers only, not any allocation or copy inside LeanIn. The pool is accessed only on the
owner lane that owns the session or server loop. -/
structure OutputBufferPool where
  private buffers : IO.Ref (List ByteArray)
  private ne : Nonempty (List ByteArray)

namespace OutputBufferPool

/-- Allocate an empty owner-lane output buffer pool. -/
def new : IO OutputBufferPool := do
  let buffers ← IO.mkRef ([] : List ByteArray)
  pure { buffers := buffers, ne := ⟨[]⟩ }

private partial def fillAux (buffer : ByteArray) (bytes : Quic.Bytes) (index : Nat) :
    ByteArray :=
  match bytes with
  | [] => buffer
  | byte :: rest => fillAux (buffer.set! index byte) rest (index + 1)

/-- Acquire a buffer holding exactly `bytes`. A pooled buffer of the same length is filled in
place and reported as reused; otherwise a fresh buffer is allocated. -/
def acquire (pool : OutputBufferPool) (bytes : Quic.Bytes) : IO (ByteArray × Bool) := do
  let length := bytes.length
  let pooled ← pool.buffers.get
  match pooled.find? (fun buffer => buffer.size == length) with
  | some buffer =>
      pool.buffers.set (pooled.filter fun existing => existing.size != length)
      pure (fillAux buffer bytes 0, true)
  | none => pure (ByteArray.mk bytes.toArray, false)

/-- Return a completed send buffer to the pool, keeping at most one buffer per exact length. -/
def release (pool : OutputBufferPool) (buffer : ByteArray) : IO Unit := do
  let pooled ← pool.buffers.get
  unless pooled.any (fun existing => existing.size == buffer.size) do
    pool.buffers.set (buffer :: pooled)

end OutputBufferPool

end StreamCore

/-! ## Shared stream-local state -/

private structure StreamLocalState where
  /-- Ordered locally written chunks not yet accepted by a flush submission. -/
  chunks : Array StreamCore.ChunkSlice := #[]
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
  /-- Whether a local `takeData` call has already delivered a pending closed terminal. -/
  closedDelivered : Bool := false
  /-- Unread receive-side bytes mirrored from the engine as owned `ByteArray` slices for
  complete-response delivery. -/
  recvChunks : Array StreamCore.ChunkSlice := #[]
  /-- Whether the mirrored receive bytes reach a received FIN boundary not yet delivered. -/
  recvFin : Bool := false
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

private inductive LocalStorage where
  | mutex (state : Std.Mutex StreamLocalState)
  | owner (cell : LeanIn.Runtime.OwnerLaneCell StreamLocalState)

private def LocalStorage.atomically {α : Type} (storage : LocalStorage)
    (k : StateT StreamLocalState IO α) : IO α :=
  match storage with
  | .mutex stateMutex =>
      stateMutex.atomically do
        let st ← get
        let (result, st') ← k st
        set st'
        pure result
  | .owner cell => do
      let _ : Nonempty StreamLocalState := ({ } : StreamLocalState) |> Nonempty.intro
      let s0 ← LeanIn.Runtime.OwnerLaneCell.get cell
      let (result, s1) ← k s0
      LeanIn.Runtime.OwnerLaneCell.set cell s1
      pure result

private structure Impl where
  storage : LocalStorage
  /-- The shared scheduling route used to wake a parked writer from plain `IO`. -/
  wakePush : LeanIn.Task.Item → BaseIO Unit
  /-- Published read-only closed flag readable from any lane without touching `storage`. -/
  closedFlag : LeanIn.Runtime.AtomicUInt64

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
  closedDelivered : Bool
  recvUnreadLength : Nat
  recvFin : Bool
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
  (toImpl streamLocal).storage.atomically do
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
        closedDelivered := st.closedDelivered
        recvUnreadLength := StreamCore.slicesLength st.recvChunks
        recvFin := st.recvFin
        stopSendingSent := st.stopSendingSent
        finished := st.finished }

/-- Create fresh stream-local state with the configured send-buffer bound. -/
def new (maxBuffer : Nat) (wakePush : LeanIn.Task.Item → BaseIO Unit) : IO StreamLocal := do
  let state ← Std.Mutex.new ({ maxBuffer := maxBuffer } : StreamLocalState)
  let closedFlag ← LeanIn.Runtime.AtomicUInt64.new 0
  pure (ofImpl { storage := .mutex state, wakePush := wakePush, closedFlag := closedFlag })

/-- Create fresh owner-lane single-writer stream-local state with the configured send-buffer
bound. Used by the client connection; no mutex sits on the owner-lane access path. -/
def newOwner (maxBuffer : Nat) (wakePush : LeanIn.Task.Item → BaseIO Unit) : IO StreamLocal := do
  let cell ← LeanIn.Runtime.OwnerLaneCell.new ({ maxBuffer := maxBuffer } : StreamLocalState)
  LeanIn.Runtime.OwnerLaneCell.markOnPublish cell
  let closedFlag ← LeanIn.Runtime.AtomicUInt64.new 0
  pure (ofImpl { storage := .owner cell, wakePush := wakePush, closedFlag := closedFlag })

private def wakeWriters (impl : Impl) : IO Unit := do
  let writers ← impl.storage.atomically do
    let st ← get
    set { st with writers := [] }
    pure st.writers
  for join in writers do
    LeanIn.Task.Join.resolveFirst join impl.wakePush ()

private def wakeWritersOf (streamLocal : StreamLocal) : IO Unit :=
  wakeWriters (toImpl streamLocal)

/-- Normalize owned chunks to non-empty whole slices without copying their bytes. -/
private def normalizeOwnedChunks (chunks : Array ByteArray) :
    Array StreamCore.ChunkSlice × Nat :=
  chunks.foldl
    (fun (acc : Array StreamCore.ChunkSlice × Nat) (chunk : ByteArray) =>
      match StreamCore.ChunkSlice.whole? chunk with
      | none => acc
      | some slice => (acc.1.push slice, acc.2 + slice.length))
    (#[], 0)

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

/-- Send-side check for a local `stopSending` request: peer STOP_SENDING is a send-side
signal and does not prevent asking the peer to stop sending to us. -/
private def checkStopSending (st : StreamLocalState) : Except DriverError Unit :=
  if st.localClosed then
    .error .handleClosed
  else if st.idleTimedOut then
    .error .idleTimeout
  else if st.connectionClosed then
    .error (.engine .connectionClosed)
  else
    match st.peerReset with
    | some code => .error (.streamReset code)
    | none => .ok ()

/-- Preserve an unread complete received response across a peer reset or connection close;
partial unread data without FIN is discarded. Local close clears every mirrored byte. -/
private def preserveOrClearRecv (st : StreamLocalState) : StreamLocalState :=
  if st.recvFin && !st.finDelivered then st
  else { st with recvChunks := #[], recvFin := false }

/-- Consume up to `maxBytes` from the mirrored unread receive slices, returning a fresh owned
`ByteArray` prefix and whether it reached the stream's FIN boundary. -/
private def takeMirrorFrom (st : StreamLocalState) (maxBytes : Nat) :
    Option (ByteArray × Bool) × StreamLocalState :=
  if !(st.recvFin && !st.finDelivered) then
    (none, st)
  else if maxBytes == 0 then
    (none, st)
  else
    let (taken, rest, _) := StreamCore.takePrefixSlices st.recvChunks maxBytes
    let reachesFin := rest.isEmpty && st.recvFin
    let st' :=
      { st with
          recvChunks := rest
          recvFin := if reachesFin then false else st.recvFin
          finDelivered := st.finDelivered || reachesFin }
    (some (taken, reachesFin), st')

private inductive WriteStep where
  | accepted
  | parked
  | failed (error : DriverError)

private def awaitUnitJoin (join : LeanIn.Task.Join Unit) :
    LeanIn.Task.EAsync DriverError Unit :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady join ctx (fun _ ctx' => k (.ok ()) ctx')⟩

private partial def writeSlicesLoop (streamLocal : StreamLocal)
    (slices : Array StreamCore.ChunkSlice) (total : Nat) :
    LeanIn.Task.EAsync DriverError Nat := do
  let impl := toImpl streamLocal
  let attempt : WriteStep ← streamLiftIO (impl.storage.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.failed error)
    | .ok () =>
        if total > st.maxBuffer then
          pure (.failed .sendBufferLimitExceeded)
        else if total == 0 then
          pure .accepted
        else if st.sendBuffered + total ≤ st.maxBuffer then
          set { st with
                chunks := st.chunks ++ slices
                sendBuffered := st.sendBuffered + total }
          pure .accepted
        else
          pure .parked)
  match attempt with
  | .accepted => pure total
  | .failed error => throw error
  | .parked =>
      let waiter ← streamLiftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
      let step : WriteStep ← streamLiftIO (impl.storage.atomically do
        let st ← get
        match checkOpen st with
        | .error error => pure (.failed error)
        | .ok () =>
            if total > st.maxBuffer then
              pure (.failed .sendBufferLimitExceeded)
            else if total == 0 then
              pure .accepted
            else if st.sendBuffered + total ≤ st.maxBuffer then
              set { st with
                    chunks := st.chunks ++ slices
                    sendBuffered := st.sendBuffered + total }
              pure .accepted
            else
              set { st with writers := waiter :: st.writers }
              pure .parked)
      match step with
      | .accepted => pure total
      | .failed error => throw error
      | .parked =>
          awaitUnitJoin waiter
          writeSlicesLoop streamLocal slices total

/-- Buffer a borrowed `ByteArray` for later submission on this stream. The input is copied once
into an owned chunk at acceptance (no list conversion); the bounded backpressure, writer parking,
and typed refusal semantics match the legacy list write. -/
def writeBytes (streamLocal : StreamLocal) (bytes : ByteArray) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl streamLocal
  let pre : Except DriverError Unit ← streamLiftIO (impl.storage.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        if bytes.size > st.maxBuffer then
          pure (.error .sendBufferLimitExceeded)
        else
          pure (.ok ()))
  match pre with
  | .error error => throw error
  | .ok () =>
      if bytes.size == 0 then
        let _ ← writeSlicesLoop streamLocal #[] 0
        pure ()
      else
        let owned := bytes.extract 0 bytes.size
        let slice : StreamCore.ChunkSlice :=
          { bytes := owned, offset := 0, length := owned.size }
        let _ ← writeSlicesLoop streamLocal #[slice] owned.size
        pure ()

/-- Append owned chunks all-or-nothing into the bounded send buffer with no ingress copy,
skipping empty chunks. Returns the number of accepted bytes; refuses with
`sendBufferLimitExceeded` without mutating when the non-empty total exceeds the bound, and parks
under backpressure until room is released. The chunks remain buffered until a later flush or
finish submits them. -/
def writeOwned (streamLocal : StreamLocal) (chunks : Array ByteArray) :
    LeanIn.Task.EAsync DriverError Nat := do
  let (slices, total) := normalizeOwnedChunks chunks
  writeSlicesLoop streamLocal slices total

def flushSnapshot (streamLocal : StreamLocal) :
    IO (Except DriverError (Option (Array StreamCore.ChunkSlice))) :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        if st.sendBuffered == 0 then pure (.ok none)
        else pure (.ok (some st.chunks))

/-- Clear the accepted prefix of `n` bytes from the send buffer by byte count, adjusting a
partially consumed slice's offset and length without materializing or comparing lists. -/
def clearAcceptedPrefix (streamLocal : StreamLocal) (n : Nat) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    let st ← get
    if n == 0 then
      pure ()
    else
      let (remaining, consumed) := StreamCore.dropPrefix st.chunks n
      set { st with
            chunks := remaining
            sendBuffered :=
              if st.sendBuffered >= consumed then st.sendBuffered - consumed else 0 }
  wakeWriters impl

def clearBuffer (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    modify fun st => { st with chunks := #[], sendBuffered := 0 }
  wakeWriters impl

/-- Append owned non-empty chunks all-or-nothing into the bounded send queue with no ingress
copy, returning the accepted byte count or a typed refusal without mutating on failure. -/
def appendOwnedChunks (streamLocal : StreamLocal) (chunks : Array ByteArray) :
    IO (Except DriverError Nat) := do
  let (slices, total) := normalizeOwnedChunks chunks
  (toImpl streamLocal).storage.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () =>
        if total > st.maxBuffer then
          pure (.error .sendBufferLimitExceeded)
        else if total == 0 then
          pure (.ok 0)
        else if st.sendBuffered + total ≤ st.maxBuffer then
          set { st with
                chunks := st.chunks ++ slices
                sendBuffered := st.sendBuffered + total }
          pure (.ok total)
        else
          pure (.error .sendBufferLimitExceeded)

/-- Record that a local STOP_SENDING error code was sent. -/
def markStopSendingSent (streamLocal : StreamLocal) (code : Nat) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    modify fun st => { st with stopSendingSent := some code }

def markResetDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    modify fun st => { st with resetDelivered := true }

def markClosedDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    modify fun st => { st with closedDelivered := true }

def precheck (streamLocal : StreamLocal) : IO (Except DriverError Unit) :=
  (toImpl streamLocal).storage.atomically do
    pure (checkOpen (← get))

/-- Send-side precheck for a local `stopSending` request, ignoring a received peer
STOP_SENDING. -/
def stopSendingPrecheck (streamLocal : StreamLocal) : IO (Except DriverError Unit) :=
  (toImpl streamLocal).storage.atomically do
    pure (checkStopSending (← get))

/-- Update the unread receive mirror from engine receive state for an active stream. -/
def syncRecv (streamLocal : StreamLocal) (unread : Array StreamCore.ChunkSlice)
    (completeFin : Bool) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    if st.localClosed || st.peerReset.isSome || st.connectionClosed || st.idleTimedOut then
      pure ()
    else
      set { st with
            recvChunks := unread
            recvFin := completeFin && !st.finDelivered }

/-- Seed the unread receive mirror when a local handle is created for an existing stream. -/
def seedRecv (streamLocal : StreamLocal) (unread : Array StreamCore.ChunkSlice)
    (completeFin : Bool) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    set { st with
          recvChunks := unread
          recvFin := completeFin && !st.finDelivered }

/-- Record a complete FIN-bearing response before a terminal transition whose engine receive
state no longer carries those bytes, leaving terminal or already-delivered handles untouched. -/
def seedCompleteResponse (streamLocal : StreamLocal) (unread : Array StreamCore.ChunkSlice) :
    IO Unit :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    if st.localClosed || st.peerReset.isSome || st.connectionClosed || st.idleTimedOut
        || st.finDelivered then
      pure ()
    else
      set { st with recvChunks := unread, recvFin := true }

/-- Consume a bounded prefix of a preserved complete response from the receive mirror as a fresh
owned `ByteArray`. -/
def takeMirror (streamLocal : StreamLocal) (maxBytes : Nat) :
    IO (Option (ByteArray × Bool)) :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    match takeMirrorFrom st maxBytes with
    | (result, st') =>
        if result.isSome then set st' else pure ()
        pure result

/-- Check whether a write-half finish may run: termination errors refuse first, an already
finished open stream reports `ok true`, and an unfinished open stream reports `ok false`. -/
def beginFinish (streamLocal : StreamLocal) : IO (Except DriverError Bool) :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    match checkOpen st with
    | .error error => pure (.error error)
    | .ok () => pure (.ok st.finished)

/-- Record that a local write-half finish succeeded on this handle. -/
def markFinished (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    modify fun st => { st with finished := true }

private def publishClosed (impl : Impl) : IO Unit := do
  LeanIn.Runtime.AtomicUInt64.storeRelease impl.closedFlag 1

def close (streamLocal : StreamLocal) : IO Bool := do
  let impl := toImpl streamLocal
  let changed ← impl.storage.atomically do
    let st ← get
    if st.closed then pure false
    else
      set { st with
              closed := true, localClosed := true,
              recvChunks := #[], recvFin := false }
      pure true
  if changed then
    publishClosed impl
    wakeWriters impl
  pure changed

def markClosed (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    modify fun st => { st with
      closed := true, localClosed := true, recvChunks := #[], recvFin := false }
  publishClosed impl
  wakeWriters impl

def markConnectionClosed (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    modify fun st =>
      let st := preserveOrClearRecv st
      { st with closed := true, connectionClosed := true }
  publishClosed impl
  wakeWriters impl

def markIdleTimeout (streamLocal : StreamLocal) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    modify fun st =>
      let st := preserveOrClearRecv st
      { st with closed := true, idleTimedOut := true }
  publishClosed impl
  wakeWriters impl

def markReset (streamLocal : StreamLocal) (code : Nat) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    modify fun st =>
      let st := preserveOrClearRecv st
      { st with peerReset := some code }
  wakeWriters impl

def markStopped (streamLocal : StreamLocal) (code : Nat) : IO Unit := do
  let impl := toImpl streamLocal
  impl.storage.atomically do
    modify fun st => { st with peerStopped := some code }
  wakeWriters impl

def markFinDelivered (streamLocal : StreamLocal) : IO Unit :=
  (toImpl streamLocal).storage.atomically do
    modify fun st => { st with finDelivered := true }

/-- Whether this handle is closed, read from the published flag so any lane can observe it
without touching the owner-lane state or a lock. -/
def isClosed (streamLocal : StreamLocal) : IO Bool := do
  let flag ← LeanIn.Runtime.AtomicUInt64.loadAcquire (toImpl streamLocal).closedFlag
  pure (flag != 0)

def readPrecheck (streamLocal : StreamLocal) (maxBytes : Nat) :
    IO (Except DriverError (Option ReadBytesResult)) :=
  (toImpl streamLocal).storage.atomically do
    let st ← get
    if st.localClosed then
      pure (.error .handleClosed)
    else if (st.peerReset.isSome || st.connectionClosed || st.idleTimedOut)
        && st.recvFin && !st.finDelivered then
      if maxBytes == 0 then
        pure (.ok (some (.data ByteArray.empty false)))
      else
        match takeMirrorFrom st maxBytes with
        | (some (bytes, reachesFin), st') =>
            set st'
            pure (.ok (some (.data bytes reachesFin)))
        | (none, _) => pure (.ok none)
    else if st.idleTimedOut then
      pure (.error .idleTimeout)
    else if st.connectionClosed then
      pure (.error (.engine .connectionClosed))
    else
      match st.peerReset with
      | some code => pure (.ok (some (.reset code)))
      | none =>
          if st.finDelivered then
            pure (.ok (some (.data ByteArray.empty false)))
          else
            pure (.ok none)

/-- Allocate a local token identifying one pending read registration on this stream. -/
def allocPendingToken (streamLocal : StreamLocal) : IO Nat :=
  (toImpl streamLocal).storage.atomically do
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

/-- Absolute arm payload stored on one parked read/open. `deadlineAt?` is an absolute
`Quic.Time` (monotone nanoseconds), not a relative offset; `none` means no arm. -/
structure CancelArm where
  stop? : Option (LeanIn.Task.Task Unit) := none
  deadlineAt? : Option Quic.Time := none

private structure CompletionImpl (α : Type) where
  deliver : (LeanIn.Task.Item → BaseIO Unit) → Except DriverError α → IO Unit

private structure CompletionSpec (α : Type) where
  ty : Type
  ofImpl : CompletionImpl α → ty
  toImpl : ty → CompletionImpl α

private def completionSpecImpl (α : Type) : CompletionSpec α where
  ty := CompletionImpl α
  ofImpl := id
  toImpl := id

private opaque completionSpec (α : Type) : CompletionSpec α := completionSpecImpl α

/-- One-shot parked awaitable: either a captured `EAsync` continuation delivered through a push
route or an S1 compatibility adapter over a `Join`. It allocates no `Task.Join`, spawns no task,
and never calls `Leaf.race`. -/
def Completion (α : Type) : Type := (completionSpec α).ty

namespace Completion

private def ofImpl {α : Type} (impl : CompletionImpl α) : Completion α :=
  (completionSpec α).ofImpl impl

private def toImpl {α : Type} (completion : Completion α) : CompletionImpl α :=
  (completionSpec α).toImpl completion

/-- Capture the parked `EAsync` continuation and its context in a one-shot cell. -/
def ofStep {α : Type} (ctx : LeanIn.Task.Ctx)
    (k : Except DriverError α → LeanIn.Task.Ctx → IO Unit) : IO (Completion α) := do
  let state ← Std.Mutex.new
    (some (ctx, k) :
      Option (LeanIn.Task.Ctx × (Except DriverError α → LeanIn.Task.Ctx → IO Unit)))
  pure (ofImpl
    { deliver := fun push result => do
        let entry? ← state.atomically do
          let current ← get
          match current with
          | some entry =>
              set (none : Option
                (LeanIn.Task.Ctx × (Except DriverError α → LeanIn.Task.Ctx → IO Unit)))
              pure (some entry)
          | none => pure none
        match entry? with
        | some (ctx, k) =>
            let _ ← (push (LeanIn.Task.Item.ofDeferred ctx (fun ctx' => k result ctx')) :
              BaseIO Unit)
            pure ()
        | none => pure () })

/-- S1 compatibility adapter over a Join-backed reply. -/
def fromJoin {α : Type} (reply : LeanIn.Task.Join (Except DriverError α)) :
    Completion α :=
  ofImpl
    { deliver := fun push result =>
        LeanIn.Task.Join.resolveFirst reply push result }

/-- Deliver the result once through `push`; later deliveries are inert. -/
def deliver {α : Type} (completion : Completion α)
    (push : LeanIn.Task.Item → BaseIO Unit) (result : Except DriverError α) : IO Unit :=
  (toImpl completion).deliver push result

end Completion

/-- Run `body` with the current `EAsync` continuation captured in a completion. If `body`
finishes with `.error e`, resume the caller with `.error e`; if `body` returns `.ok ()`, the
caller stays suspended until `completion.deliver` pushes the result. `body` must register the
completion before returning `.ok ()`. -/
def suspend {α : Type}
    (body : Completion α → LeanIn.Task.EAsync DriverError Unit) :
    LeanIn.Task.EAsync DriverError α :=
  ⟨fun k ctx => do
    let completion ← Completion.ofStep ctx k
    (body completion).step (fun result ctx' =>
      match result with
      | .ok () => pure ()
      | .error error => k (.error error) ctx') ctx⟩

/-- One parked stream-open request in the FIFO admission queue. -/
structure PendingOpen where
  token : Nat
  kind : Quic.StreamType
  completion : Completion Quic.StreamId
  arm : CancelArm := {}

/-- One parked stream read in the connection owner lane. -/
structure PendingStreamRead where
  id : Nat
  sid : Quic.StreamId
  token : Nat
  maxBytes : Nat
  completion : Completion ReadBytesResult
  arm : CancelArm := {}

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

def entries (queue : AdmissionQueue) : List PendingOpen :=
  (toImpl queue).entries

def completions (queue : AdmissionQueue) : List (Completion Quic.StreamId) :=
  (toImpl queue).entries.map (fun entry => entry.completion)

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
  /-- Engine-derived unread receive mirror per stream: owned unread slices and complete-FIN
  state. -/
  recvMirrors : List (Quic.StreamId × Array ChunkSlice × Bool) := []

def StreamSideState.findLocal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option StreamLocal :=
  (streams.locals.find? (fun entry => entry.1 == sid)).map Prod.snd

/-- Read-side terminal lookup: only peer RESET_STREAM is a read terminal; peer STOP_SENDING is
send-side only. -/
def StreamSideState.terminal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option ReadBytesResult :=
  match streams.resets.find? (fun entry => entry.1 == sid) with
  | some entry => some (.reset entry.2)
  | none => none

/-- Send-side terminal lookup: both peer RESET_STREAM and peer STOP_SENDING refuse send
operations. -/
def StreamSideState.sendTerminal? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option ReadBytesResult :=
  match streams.terminal? sid with
  | some result => some result
  | none =>
      match streams.stops.find? (fun entry => entry.1 == sid) with
      | some entry => some (.stopped entry.2)
      | none => none

def StreamSideState.peerStopped? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option Nat :=
  (streams.stops.find? (fun entry => entry.1 == sid)).map Prod.snd

def StreamSideState.mirrorOf? (streams : StreamSideState) (sid : Quic.StreamId) :
    Option (Array ChunkSlice × Bool) :=
  match streams.recvMirrors.find? (fun entry => entry.1 == sid) with
  | none => none
  | some entry => some (entry.2.1, entry.2.2)

def StreamSideState.setMirror (streams : StreamSideState) (sid : Quic.StreamId)
    (unread : Array ChunkSlice) (completeFin : Bool) : StreamSideState :=
  { streams with
      recvMirrors :=
        (streams.recvMirrors.filter (fun entry => entry.1 != sid)) ++
          [(sid, unread, completeFin)] }

/-- Preserve a complete mirrored response across a terminal event, clearing partial bytes. -/
def StreamSideState.preserveMirror (streams : StreamSideState) (sid : Quic.StreamId) :
    StreamSideState :=
  match streams.mirrorOf? sid with
  | some (_, completeFin) =>
      if completeFin then streams else streams.setMirror sid #[] false
  | none => streams

def StreamSideState.preserveAllMirrors (streams : StreamSideState) : StreamSideState :=
  { streams with
      recvMirrors :=
        streams.recvMirrors.map (fun entry =>
          if entry.2.2 then entry else (entry.1, (#[] : Array ChunkSlice), false)) }

/-- Unread receive state derived from an engine stream entry: contiguous unread bytes converted
once into owned slices and whether they reach a received, undelivered FIN boundary. -/
def engineRecvMirror {S : Type} (state : Quic.Connection.Engine.State S)
    (sid : Quic.StreamId) : Option (Array ChunkSlice × Bool) :=
  match state.streams.entries.find? (fun entry => entry.id == sid) with
  | none => none
  | some entry =>
      let unread := state.streamDataAvailable sid
      let reachesFin :=
        entry.finSeen && !entry.finDelivered &&
          match entry.finalSize with
          | some finalSize => decide (finalSize ≤ entry.readOffset + unread.length)
          | none => false
      some (slicesOfByteArray (ByteArray.mk unread.toArray), reachesFin)

def StreamSideState.syncMirrorsFromEngine {S : Type} (streams : StreamSideState)
    (state : Quic.Connection.Engine.State S) (skip : List Quic.StreamId) :
    StreamSideState × List (Quic.StreamId × Array ChunkSlice × Bool) :=
  state.streams.entries.foldl
    (fun (current, updates) entry =>
      if skip.contains entry.id then (current, updates)
      else
        match engineRecvMirror state entry.id with
        | some (unread, completeFin) =>
            (current.setMirror entry.id unread completeFin,
              updates ++ [(entry.id, unread, completeFin)])
        | none => (current, updates))
    (streams, [])

/-- Seed complete FIN-bearing responses scanned from a received datagram into the side mirror. -/
def StreamSideState.seedCompleteMirrors (streams : StreamSideState)
    (complete : List (Quic.StreamId × Array ChunkSlice)) : StreamSideState :=
  complete.foldl (fun current (sid, unread) => current.setMirror sid unread true) streams

/-- Receive reassembly accumulated for one stream while scanning a received datagram. -/
private structure PreScanStream where
  recv : Quic.RecvData
  readOffset : Nat
  finSeen : Bool
  finDelivered : Bool

private structure PreScanState where
  streams : List (Quic.StreamId × PreScanStream) := []
  resetSids : List Quic.StreamId := []
  touched : List Quic.StreamId := []
  closed : Bool := false

private def preScanInitial (table : Quic.Connection.Engine.StreamTable)
    (sid : Quic.StreamId) : Option PreScanStream :=
  match table.entries.find? (fun entry => entry.id == sid) with
  | some entry =>
      if entry.recv.stream.state == .reset then
        none
      else
        some
          { recv := entry.recv
            readOffset := entry.readOffset
            finSeen := entry.finSeen
            finDelivered := entry.finDelivered }
  | none =>
      some
        { recv := Quic.RecvData.initial (2 ^ 62)
          readOffset := 0
          finSeen := false
          finDelivered := false }

private def preScanPut (streams : List (Quic.StreamId × PreScanStream))
    (sid : Quic.StreamId) (entry : PreScanStream) :
    List (Quic.StreamId × PreScanStream) :=
  if streams.any (fun item => item.1 == sid) then
    streams.map (fun item => if item.1 == sid then (sid, entry) else item)
  else
    streams ++ [(sid, entry)]

private def preScanFrame (table : Quic.Connection.Engine.StreamTable)
    (frame : Quic.Frame) (acc : PreScanState) : PreScanState :=
  match frame with
  | .connectionClose _ _ _ | .connectionCloseApp _ _ =>
      { acc with closed := true }
  | .resetStream streamId _ _ =>
      let sid : Quic.StreamId := ⟨streamId.value, streamId.isLt⟩
      { acc with
          resetSids :=
            if acc.resetSids.contains sid then acc.resetSids else acc.resetSids ++ [sid] }
  | .stream streamId offset fin data =>
      let sid : Quic.StreamId := ⟨streamId.value, streamId.isLt⟩
      if acc.resetSids.contains sid then
        acc
      else
        let current? :=
          match acc.streams.find? (fun item => item.1 == sid) with
          | some item => some item.2
          | none => preScanInitial table sid
        match current? with
        | none => acc
        | some current =>
            match Quic.RecvData.receiveData current.recv offset.value data fin with
            | .error _ => acc
            | .ok recv' =>
                let updated : PreScanStream :=
                  { current with
                      recv := recv'
                      finSeen := current.finSeen || fin }
                { acc with
                    streams := preScanPut acc.streams sid updated
                    touched :=
                      if acc.touched.contains sid then acc.touched else acc.touched ++ [sid] }
  | _ => acc

private partial def preScanDecodeIter {S : Type} (prim : Quic.CryptoPrimitives)
    (state : Quic.Connection.Engine.State S) (fuel : Nat) (remaining : Quic.Bytes)
    (acc : List Quic.Connection.Engine.DecodedPacket) :
    List Quic.Connection.Engine.DecodedPacket :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
      match remaining with
      | [] => acc
      | _ =>
          match Quic.Connection.Engine.decodeFirstPacket prim state remaining with
          | .error _ => acc
          | .ok (pkt, rest) =>
              let acc' := acc ++ [pkt]
              if rest.length >= remaining.length then acc'
              else preScanDecodeIter prim state fuel rest acc'

private def preScanPackets {S : Type} (prim : Quic.CryptoPrimitives)
    (state : Quic.Connection.Engine.State S) (bytes : Quic.Bytes) :
    List Quic.Connection.Engine.DecodedPacket :=
  if !(state.status == .handshaking || state.status == .established) then
    []
  else if bytes.length < 1200 then
    match Quic.Connection.Engine.decodeDatagram prim state bytes with
    | .error _ => []
    | .ok packets =>
        if packets.any (fun pkt => pkt.space == .initial) then [] else packets
  else
    match Quic.Connection.Engine.decodeDatagram prim state bytes with
    | .ok packets => packets
    | .error _ => preScanDecodeIter prim state (bytes.length + 1) bytes []

/-- Scan the STREAM frames of a received datagram against the pre-transition engine receive
state and return each touched stream whose in-order unread bytes now reach FIN. This preserves a
complete response even when the same engine transition applies RESET_STREAM or connection close
and discards the engine's buffered receive segments. -/
def preScanCompleteResponses {S : Type} (prim : Quic.CryptoPrimitives)
    (state : Quic.Connection.Engine.State S) (bytes : Quic.Bytes) :
    List (Quic.StreamId × Array ChunkSlice) :=
  let packets := preScanPackets prim state bytes
  let scanned := packets.foldl
    (fun (acc : PreScanState) (pkt : Quic.Connection.Engine.DecodedPacket) =>
      if acc.closed then
        acc
      else
        pkt.frames.foldl
          (fun (inner : PreScanState) (frame : Quic.Frame) =>
            if inner.closed then inner else preScanFrame state.streams frame inner)
          acc)
    ({ } : PreScanState)
  scanned.touched.filterMap fun sid =>
    match scanned.streams.find? (fun item => item.1 == sid) with
    | none => none
    | some (_, current) =>
        let unread :=
          (Quic.Connection.Engine.StreamTable.contiguousBytes current.recv).drop
            current.readOffset
        let reachesFin :=
          current.finSeen && !current.finDelivered &&
            match current.recv.stream.finalSize with
            | some finalSize => decide (finalSize ≤ current.readOffset + unread.length)
            | none => false
        if reachesFin then
          some (sid, slicesOfByteArray (ByteArray.mk unread.toArray))
        else none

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

/-- Owner-lane direct operations behind the public `StreamHandle` interface for the client
session. Each closure executes synchronously on the session's owner lane and resolves
immediately with an already-settled `EAsync` when the operation can be applied inline; only a
parked wait awaits a `Join` registered inline on owner-lane state. Absent for the server queue
path. -/
structure DirectStreamOps where
  writeBytes : Quic.StreamId → StreamLocal → ByteArray →
      LeanIn.Task.EAsync DriverError Unit
  writeOwned : Quic.StreamId → StreamLocal → Array ByteArray →
      LeanIn.Task.EAsync DriverError Nat
  flush : Quic.StreamId → StreamLocal → LeanIn.Task.EAsync DriverError Unit
  finish : Quic.StreamId → StreamLocal → LeanIn.Task.EAsync DriverError Unit
  reset : Quic.StreamId → StreamLocal → Nat → LeanIn.Task.EAsync DriverError Unit
  stopSending : Quic.StreamId → StreamLocal → Nat → LeanIn.Task.EAsync DriverError Unit
  read : Quic.StreamId → StreamLocal → Nat → LeanIn.Task.EAsync DriverError ReadBytesResult
  readCancelable : Quic.StreamId → StreamLocal → Nat → LeanIn.Runtime.Hooks →
      LeanIn.Runtime.Clock → LeanIn.Task.Task Unit → Option Std.Time.Millisecond.Offset →
      LeanIn.Task.EAsync DriverError ReadBytesResult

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
      LeanIn.Task.Join (Except DriverError ReadBytesResult) → LeanIn.Task.EAsync DriverError Unit
  /-- Withdraw a still-pending read registration on the owner lane without consuming bytes. -/
  withdrawRead : Quic.StreamId → Nat → LeanIn.Task.EAsync DriverError Unit
  /-- Release the local handle idempotently: direct inline on the owner lane, or through the
  connection's safe cross-lane route (client mailbox / server queue). Defaults to the local
  mutex-backed close used by the server path. -/
  close : Quic.StreamId → StreamLocal → LeanIn.Task.EAsync DriverError Unit :=
    fun _ streamLocal => do
      let _ ← streamLiftIO (StreamLocal.close streamLocal)
      pure ()
  /-- Owner-lane direct stream operations, dispatched only after `guard` confirms the owner
  lane. Absent on the server queue path. -/
  direct : Option DirectStreamOps := none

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

/-- Owner-lane direct stream-open operations for the client session; absent on the server
queue path. -/
structure DirectOpenOps where
  /-- Immediate open result, or suspend/register on the owner-lane pending open arm set.
  `stop? = none` and `deadline? = none` is the unbounded open; cancelable open passes the
  caller's stop and relative deadline offset. -/
  «open» : Quic.StreamType → Option (LeanIn.Task.Task Unit) →
      Option Std.Time.Millisecond.Offset →
      LeanIn.Task.EAsync DriverError Quic.StreamId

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
  /-- Owner-lane direct open operations, dispatched only after `guard` confirms the owner lane. -/
  direct : Option DirectOpenOps := none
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

/-- Buffer a borrowed `ByteArray` for later submission on this stream, copying it once into an
owned chunk without list conversion. Accepts the whole buffer when it fits within the configured
bound, parks while buffered bytes plus the write exceed the bound until a flush acceptance, reset,
local release or connection close wakes the writer, and refuses a single write larger than the
bound with `sendBufferLimitExceeded` without mutating the buffer. -/
def writeBytes (handle : StreamHandle) (bytes : ByteArray) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ops.direct with
  | some direct => direct.writeBytes impl.id impl.streamLocal bytes
  | none => StreamLocal.writeBytes impl.streamLocal bytes

/-- Append owned chunks all-or-nothing into this stream's bounded send buffer with no ingress
copy, skipping empty chunks and returning the accepted byte count. Refuses with
`sendBufferLimitExceeded` without mutating when the non-empty total exceeds the configured bound,
parks under backpressure until room is released, and leaves submission to `flush` and `finish`.
Refuses a locally closed handle, a closed or idle-timed-out connection, or a peer reset or
STOP_SENDING with the matching typed error. -/
def writeOwned (handle : StreamHandle) (chunks : Array ByteArray) :
    LeanIn.Task.EAsync DriverError Nat := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ops.direct with
  | some direct => direct.writeOwned impl.id impl.streamLocal chunks
  | none => StreamLocal.writeOwned impl.streamLocal chunks

/-- Compatibility adapter for the list-based write: converts the list once into a `ByteArray`
and delegates to `writeBytes` with identical bounded backpressure and typed refusal behavior. -/
def write (handle : StreamHandle) (bytes : Quic.Bytes) :
    LeanIn.Task.EAsync DriverError Unit :=
  writeBytes handle (ByteArray.mk bytes.toArray)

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
  match ops.direct with
  | some direct => direct.flush impl.id impl.streamLocal
  | none => ops.flush impl.id impl.streamLocal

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
  match ops.direct with
  | some direct => direct.finish impl.id impl.streamLocal
  | none =>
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
  match ops.direct with
  | some direct => direct.reset impl.id impl.streamLocal code
  | none => ops.reset impl.id impl.streamLocal code

/-- Ask the peer to stop sending on this stream by sending `stopSending` with application
error code `code`, mapping to the engine `stopSending` event. This is a receive-side request
independent of a peer STOP_SENDING: it refuses a locally closed handle, a peer reset, an
unrepresentable application error code (engine codec refusal), or an engine stream refusal.
Local buffered bytes and read state are unaffected. -/
def stopSending (handle : StreamHandle) (code : Nat) :
    LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ops.direct with
  | some direct => direct.stopSending impl.id impl.streamLocal code
  | none => ops.stopSending impl.id impl.streamLocal code

private def finishReadResult (streamLocal : StreamLocal)
    (result : Except DriverError ReadBytesResult) :
    LeanIn.Task.EAsync DriverError ReadBytesResult := do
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
    (reply : LeanIn.Task.Join (Except DriverError ReadBytesResult)) (cause : DriverError) :
    LeanIn.Task.EAsync DriverError ReadBytesResult := do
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

/-- Read up to `maxBytes` contiguous bytes from this stream as a `ByteArray` result with its FIN
marker, or a reset/stopped terminal code, without list conversion. Waits while no data, FIN,
reset, close, or complete-response outcome is available; a zero-byte bound returns the current
engine read result immediately. A preserved unread complete received response is delivered
before a later reset or connection-close terminal; a peer RESET_STREAM is delivered as
`ReadBytesResult.reset` with its application error code. Peer STOP_SENDING is send-side only and
is never a read result. Consumed bytes advance the engine's receive credit frames. -/
def readBytes (handle : StreamHandle) (maxBytes : Nat) :
    LeanIn.Task.EAsync DriverError ReadBytesResult := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ops.direct with
  | some direct => direct.read impl.id impl.streamLocal maxBytes
  | none =>
      match ← streamLiftIO (StreamLocal.readPrecheck impl.streamLocal maxBytes) with
      | .error error => throw error
      | .ok (some result) => pure result
      | .ok none =>
          let reply ← streamLiftIO
            (LeanIn.Task.Join.new :
              IO (LeanIn.Task.Join (Except DriverError ReadBytesResult)))
          let token ← streamLiftIO (StreamLocal.allocPendingToken impl.streamLocal)
          ops.beginRead impl.id impl.streamLocal maxBytes token reply
          let result ← StreamCore.awaitJoin reply
          finishReadResult impl.streamLocal (.ok result)

/-- Cancelable, deadline-bounded `ByteArray` read mirroring LeanIn's `recv?` idiom. A winning
stop throws `DriverError.cancelled`; a winning deadline throws `DriverError.deadline`; both
withdraw the pending read registration on the owner lane without consuming bytes, while an
already-resolved read result stands. -/
def readBytes? (handle : StreamHandle) (maxBytes : Nat)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError ReadBytesResult := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.guard
  match ops.direct with
  | some direct =>
      direct.readCancelable impl.id impl.streamLocal maxBytes hooks clock stop deadline
  | none =>
      match ← streamLiftIO (StreamLocal.readPrecheck impl.streamLocal maxBytes) with
      | .error error => throw error
      | .ok (some result) => pure result
      | .ok none =>
          let reply ← streamLiftIO
            (LeanIn.Task.Join.new :
              IO (LeanIn.Task.Join (Except DriverError ReadBytesResult)))
          let token ← streamLiftIO (StreamLocal.allocPendingToken impl.streamLocal)
          ops.beginRead impl.id impl.streamLocal maxBytes token reply
          match ← StreamCore.awaitReplyRace hooks clock stop deadline reply with
          | .reply result => finishReadResult impl.streamLocal result
          | .stopped => retireRead impl.id impl.streamLocal ops token reply .cancelled
          | .timedOut => retireRead impl.id impl.streamLocal ops token reply .deadline

private def adaptReadResult : ReadBytesResult → ReadResult
  | .data bytes fin => .data bytes.toList fin
  | .reset code => .reset code
  | .stopped code => .stopped code

/-- Compatibility adapter for the legacy list-based read: delegates to `readBytes` and converts
only the returned data bytes to `Quic.Bytes` at this public list-facing edge, preserving the
`ReadResult` constructors including `ReadResult.stopped`. -/
def read (handle : StreamHandle) (maxBytes : Nat) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  pure (adaptReadResult (← readBytes handle maxBytes))

/-- Compatibility adapter for the legacy cancelable list-based read: delegates to `readBytes?`
and converts only the returned data bytes to `Quic.Bytes` at this public list-facing edge,
preserving the cancellation, deadline, withdrawal and `ReadResult.stopped` behavior. -/
def read? (handle : StreamHandle) (maxBytes : Nat)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError ReadResult := do
  pure (adaptReadResult (← readBytes? handle maxBytes hooks clock stop deadline))

/-- Release this local handle idempotently. No FIN, RESET_STREAM, or STOP_SENDING frame is
sent and the engine's stream state is untouched; later operations on the handle refuse with
`DriverError.handleClosed`. -/
def close (handle : StreamHandle) : LeanIn.Task.EAsync DriverError Unit := do
  let impl := toImpl handle
  let ops := StreamCore.StreamBackend.opsOf impl.backend
  ops.close impl.id impl.streamLocal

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
  let ops := OpenBackend.opsOf backend
  match ops.direct with
  | some direct =>
      ops.guard
      direct.«open» kind none none
  | none =>
      let (_, reply) ← beginOpenRequest backend kind
      awaitOpen reply

private def retireOpenWith (withdraw : LeanIn.Task.EAsync DriverError Unit)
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
          withdraw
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

private def retireOpen (ops : OpenBackendOps) (token : Nat)
    (reply : LeanIn.Task.Join (Except DriverError Quic.StreamId)) (cause : DriverError) :
    LeanIn.Task.EAsync DriverError Quic.StreamId :=
  retireOpenWith (ops.withdrawOpen token) reply cause

/-- Cancelable, deadline-bounded stream open. A winning stop throws `DriverError.cancelled`; a
winning deadline throws `DriverError.deadline`; both withdraw the parked FIFO entry without
consuming stream credit or index, while an already-admitted open stands. -/
def openCancelable (backend : OpenBackend) (kind : Quic.StreamType)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError Quic.StreamId := do
  let ops := OpenBackend.opsOf backend
  match ops.direct with
  | some direct =>
      ops.guard
      direct.«open» kind (some stop) deadline
  | none =>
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
