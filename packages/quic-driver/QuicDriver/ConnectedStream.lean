import QuicDriver.Types
import QuicDriver.Stream
import LeanIn

/-!
# Directional `ConnectedStream` views over QUIC stream handles

This module supplies the two directional LeanIn `ConnectedStream` dictionaries over the opaque
`StreamHandle` carrier: `readView` reads and releases the stream, refusing writes, and `writeView`
buffers, flushes and finishes the stream, refusing reads. The views carry `DriverError` as their
error channel, so peer reset, peer stop-sending, connection close, idle timeout, caller deadline,
local release and wrong-direction refusals reach `BufReader` and `BufferedWriter` callers as typed
values without exposing `StreamHandle` internals or introducing mutable public state.

Read-view `read` maps a non-empty data result, with or without FIN, to `some bytes` and an empty or
post-FIN result to `none`; its `recv?` field maps a winning caller stop to the outer `none`, a
winning deadline to `DriverError.deadline`, FIN or empty data to `some none`, data to `some (some
bytes)`, and stream failures to their typed errors. Read-view `close` is local release, its `flush`
is a no-op, and it offers no `finish?`. Write-view `write` accepts the whole buffer through the
bounded stream buffer and reports its length, `flush` submits it, `finish?` maps to
`StreamHandle.finish` for the write-half FIN after accepted writes, and `close` is local release
without a wire frame; its `flush`, `finish` and `close` refusals surface typed.

All operations are `Task.EAsync` and awaitable as machine operations; each is documented with its
awaitability below. No operation blocks the calling thread or uses a special awaitable wrapper.
-/

namespace QuicDriver

private def bytesToByteArray (bytes : Quic.Bytes) : ByteArray :=
  ByteArray.mk bytes.toArray

/-- The maximum unsized chunk a read-view `recv?` asks the stream for, matching LeanIn's native
read cap. -/
private def recvChunkSize : Nat := 65536

private def readResultToView (result : ReadResult) :
    LeanIn.Task.EAsync DriverError (Option ByteArray) := do
  match result with
  | .data bytes _ =>
      if bytes.isEmpty then
        pure none
      else
        pure (some (bytesToByteArray bytes))
  | .reset code => throw (.streamReset code)
  | .stopped code => throw (.streamStopped code)

private def wrongDirection {α : Type} : LeanIn.Task.EAsync DriverError α :=
  throw .wrongDirection

/-- Read up to `size` bytes from the stream through the read view; non-empty data becomes
`some bytes` (with FIN left for the next read's EOF), and an empty or post-FIN read becomes `none`.
Peer reset and stop-sending become typed errors.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def readViewRead (handle : StreamHandle) (size : UInt64) :
    LeanIn.Task.EAsync DriverError (Option ByteArray) := do
  match ← StreamHandle.read handle size.toNat with
  | result => readResultToView result

/-- Cancelable read through the read view's `recv?` field. A winning caller stop reports the outer
`none`, a winning deadline throws `DriverError.deadline`, data reports `some (some bytes)`, FIN or
empty data reports `some none`, and peer reset, stop-sending, connection close, idle timeout and
local release throw their typed errors.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def readViewRecv? (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (handle : StreamHandle) (stop : LeanIn.Task.Task Unit)
    (deadline : Option Std.Time.Millisecond.Offset) :
    LeanIn.Task.EAsync DriverError (Option (Option ByteArray)) := do
  let outcome : Except DriverError ReadResult ←
    try
      pure (.ok (← StreamHandle.read? handle recvChunkSize hooks clock stop deadline))
    catch error =>
      pure (.error error)
  match outcome with
  | .error .cancelled => pure none
  | .error error => throw error
  | .ok (.data bytes _) =>
      if bytes.isEmpty then
        pure (some none)
      else
        pure (some (some (bytesToByteArray bytes)))
  | .ok (.reset code) => throw (.streamReset code)
  | .ok (.stopped code) => throw (.streamStopped code)

/-- Refuse a write through the read-only view with `DriverError.wrongDirection`.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def readViewWrite (_handle : StreamHandle) (_bytes : ByteArray) :
    LeanIn.Task.EAsync DriverError Nat :=
  wrongDirection

/-- A read view has nothing to flush; completes without work.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def readViewFlush (_handle : StreamHandle) :
    LeanIn.Task.EAsync DriverError Unit :=
  pure ()

/-- Release the local stream handle through the read view, without sending wire frames.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def readViewClose (handle : StreamHandle) :
    LeanIn.Task.EAsync DriverError Unit :=
  StreamHandle.close handle

/-- Buffer `bytes` through the write view on the bounded per-stream send buffer, reporting the
accepted count (the whole buffer) once accepted; a full buffer parks with backpressure and typed
refusals surface unchanged.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def writeViewWrite (handle : StreamHandle) (bytes : ByteArray) :
    LeanIn.Task.EAsync DriverError Nat := do
  StreamHandle.write handle bytes.toList
  pure bytes.size

/-- Submit the stream's buffered bytes through the write view.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def writeViewFlush (handle : StreamHandle) :
    LeanIn.Task.EAsync DriverError Unit :=
  StreamHandle.flush handle

/-- Finish the stream's write half through the write view, submitting the write-half FIN after
accepted writes while leaving the read side and handle open.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def writeViewFinish (handle : StreamHandle) :
    LeanIn.Task.EAsync DriverError Unit :=
  StreamHandle.finish handle

/-- Release the local stream handle through the write view, without sending wire frames.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def writeViewClose (handle : StreamHandle) :
    LeanIn.Task.EAsync DriverError Unit :=
  StreamHandle.close handle

/-- Refuse a read through the write-only view with `DriverError.wrongDirection`.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
private def writeViewRead (_handle : StreamHandle) (_size : UInt64) :
    LeanIn.Task.EAsync DriverError (Option ByteArray) :=
  wrongDirection

/-- **The read-directional `ConnectedStream` view over a QUIC stream handle.** `read` maps data
and FIN to `Option ByteArray` and stream failures to typed `DriverError`; `recv?` is present and
maps a caller stop to outer `none`, a deadline to `.deadline`, FIN to `some none`, data to
`some (some bytes)`, and stream failures to their typed errors; `write` refuses
`.wrongDirection`; `flush` is a no-op; `close` is local release through `StreamHandle.close`.
`recvUntil?` stays `none`, so `BufReader.recvUntil?` falls back through `recv?`.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
def readView : LeanIn.Net.ConnectedStream DriverError StreamHandle where
  read := readViewRead
  write := readViewWrite
  flush := readViewFlush
  close := readViewClose
  recv? := some readViewRecv?

/-- **The write-directional `ConnectedStream` view over a QUIC stream handle.** `write` buffers
through the bounded stream send buffer and reports the accepted byte count; `flush` submits the
buffer; `finish?` maps to `StreamHandle.finish` (write-half FIN after accepted writes, leaving the
read side and handle open); `close` is local release through `StreamHandle.close` with no wire
frame; `read` refuses `.wrongDirection`; `recv?` and `recvUntil?` are `none`.
**Awaitability:** machine-op — await via Machine.awaitOp push; monadic via Task.Async.await. -/
def writeView : LeanIn.Net.ConnectedStream DriverError StreamHandle where
  read := writeViewRead
  write := writeViewWrite
  flush := writeViewFlush
  close := writeViewClose
  finish? := some writeViewFinish

end QuicDriver
