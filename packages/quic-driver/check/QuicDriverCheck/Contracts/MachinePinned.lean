import QuicDriverCheck
import QuicDriverCheck.Contracts.Support
import LeanIn.Net.BufWriter

/-!
# ST17 — compiled pinned-body machine awaits BufReader/BufferedWriter over QUIC views

A compiled `async def` whose carried first parameter is exactly `LeanIn.Runtime.PinnedConn`
runs inside a real loopback `Runtime.connectPinned` episode (obtained through LeanIn's public
pinned route from a local loopback TCP peer served by `Runtime.serveGroupCarriers`) and awaits
`BufReader.read`/`read?` and `BufferedWriter.write`/`flush`/`finish` over the QUIC driver's
directional `readView`/`writeView`, verifying exact request/reply bytes, write-half FIN via
first-class finish, a typed peer-reset stream error, and clean harness/hook teardown.

The pinned body drives the server-side QUIC handle through the views while a scenario-spawned
peer task drives the client-side handle through the opposite-direction views concurrently; the
server-side handle's operations are unconditional in the lane guard while the client-side handle
keeps its client owner-lane guard on its own task.
-/

namespace QuicDriverCheck
namespace Contracts
namespace MachinePinned

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def writerThreshold : Nat := 4
private def resetCode : Nat := 0x3579

private def requestText : String := "machine-request-payload"
private def requestBytes : ByteArray := requestText.toUTF8
private def requestChunk1Text : String := "machine-"
private def requestChunk2Text : String := "request-"
private def requestChunk3Text : String := "payload"
private def requestChunk1 := requestChunk1Text.toUTF8
private def requestChunk2 := requestChunk2Text.toUTF8
private def requestChunk3 := requestChunk3Text.toUTF8

private def replyText : String := "machine-reply-payload"
private def replyBytes : ByteArray := replyText.toUTF8
private def replyChunk1Text : String := "machine-"
private def replyChunk2Text : String := "reply-"
private def replyChunk3Text : String := "payload"
private def replyChunk1 := replyChunk1Text.toUTF8
private def replyChunk2 := replyChunk2Text.toUTF8
private def replyChunk3 := replyChunk3Text.toUTF8

private def seedBytes : Quic.Bytes := bytesOf "seed"

private def awaitJoinUnit (cell : LeanIn.Task.Join Unit) : LeanIn.Task.Async Unit :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx (fun value ctx' => k value ctx')⟩

/-- Advance the server connection's owner lane until the stream handle reports the peer reset
(a side-effect-free empty flush refuses `streamReset`), so the following read observes it. -/
private partial def awaitServerResetObserved (serverConn : ConnectionHandle)
    (serverHandle : StreamHandle) (fuel : Nat) : IOAsync Unit := do
  if fuel == 0 then
    pure ()
  else
    let result ← captureDriver (StreamHandle.flush serverHandle)
    match result with
    | .error (.streamReset _) => pure ()
    | _ =>
        let _ ← captureDriver (ConnectionHandle.waitEstablished serverConn)
        awaitServerResetObserved serverConn serverHandle (fuel - 1)

private structure MachineResult where
  serverRequestRead : Except DriverError (Option ByteArray)
  serverRequestEof : Except DriverError (Option ByteArray)
  replyWrite1 : Except (LeanIn.Net.WriterError DriverError) Nat
  replyWrite2 : Except (LeanIn.Net.WriterError DriverError) Nat
  replyWrite3 : Except (LeanIn.Net.WriterError DriverError) Nat
  replyFlush : Except (LeanIn.Net.WriterError DriverError) Unit
  replyFinish : Except (LeanIn.Net.FinishError DriverError) Unit
  serverResetRead : Except DriverError (Option (Option ByteArray))

private structure PeerResult where
  requestWrite1 : Except (LeanIn.Net.WriterError DriverError) Nat
  requestWrite2 : Except (LeanIn.Net.WriterError DriverError) Nat
  requestWrite3 : Except (LeanIn.Net.WriterError DriverError) Nat
  requestFlush : Except (LeanIn.Net.WriterError DriverError) Unit
  requestFinish : Except (LeanIn.Net.FinishError DriverError) Unit
  clientReplyRead : Except DriverError (Option (Option ByteArray))
  clientReplyEof : Except DriverError (Option (Option ByteArray))
  clientReset : Except DriverError Unit

/-- The compiled pinned-body machine. Its carried first parameter's declared type is exactly
`LeanIn.Runtime.PinnedConn`; every operation is awaited through the public machine-op form. -/
private async def pinnedStreamMachine
    (c : LeanIn.Runtime.PinnedConn)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (serverHandle : StreamHandle)
    (serverConn : ConnectionHandle)
    (hc : LeanIn.Runtime.HarnessClock)
    (hooks : LeanIn.Runtime.Hooks)
    (stop : LeanIn.Task.Task Unit)
    (threshold : Nat)
    (request : ByteArray)
    (replyChunk1 : ByteArray)
    (replyChunk2 : ByteArray)
    (replyChunk3 : ByteArray)
    (resetCode : Nat)
    (resetCell : LeanIn.Task.Join Unit) : MachineResult := do
  let _carried : LeanIn.Runtime.PinnedConn := c
  let clock : LeanIn.Runtime.Clock := LeanIn.Runtime.HarnessClock.clock hc
  let serverReader : LeanIn.Net.BufReader DriverError StreamHandle :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Task.Async.ofIO (LeanIn.Net.BufReader.create readView serverHandle)))
  let serverWriter : LeanIn.Net.BufferedWriter DriverError StreamHandle :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Task.Async.ofIO
        (LeanIn.Net.BufferedWriter.new writeView serverHandle threshold)))
  let serverRequestRead : Except DriverError (Option ByteArray) :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Net.BufReader.read serverReader request.size.toUInt64))
  let serverRequestEof : Except DriverError (Option ByteArray) :=
    await (LeanIn.Async.awaitOp push (LeanIn.Net.BufReader.read serverReader 1))
  let replyWrite1 : Except (LeanIn.Net.WriterError DriverError) Nat :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Net.BufferedWriter.write serverWriter replyChunk1))
  let replyWrite2 : Except (LeanIn.Net.WriterError DriverError) Nat :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Net.BufferedWriter.write serverWriter replyChunk2))
  let replyWrite3 : Except (LeanIn.Net.WriterError DriverError) Nat :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Net.BufferedWriter.write serverWriter replyChunk3))
  let replyFlush : Except (LeanIn.Net.WriterError DriverError) Unit :=
    await (LeanIn.Async.awaitOp push (LeanIn.Net.BufferedWriter.flush serverWriter))
  let replyFinish : Except (LeanIn.Net.FinishError DriverError) Unit :=
    await (LeanIn.Async.awaitOp push (LeanIn.Net.BufferedWriter.finish serverWriter))
  let _resetSignal : Unit :=
    await (LeanIn.Async.awaitOp push (awaitJoinUnit resetCell))
  let _resetBarrier : Except IO.Error Unit :=
    await (LeanIn.Async.awaitOp push
      (awaitServerResetObserved serverConn serverHandle 64))
  let serverResetRead : Except DriverError (Option (Option ByteArray)) :=
    await (LeanIn.Async.awaitOp push
      (LeanIn.Net.BufReader.read? serverReader hooks clock stop none 8))
  let result : MachineResult :=
    { serverRequestRead := serverRequestRead
      serverRequestEof := serverRequestEof
      replyWrite1 := replyWrite1
      replyWrite2 := replyWrite2
      replyWrite3 := replyWrite3
      replyFlush := replyFlush
      replyFinish := replyFinish
      serverResetRead := serverResetRead }
  return result

private def newStop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def captureWriter {α : Type}
    (action : LeanIn.Task.EAsync (LeanIn.Net.WriterError DriverError) α) :
    IOAsync (Except (LeanIn.Net.WriterError DriverError) α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def captureFinish {α : Type}
    (action : LeanIn.Task.EAsync (LeanIn.Net.FinishError DriverError) α) :
    IOAsync (Except (LeanIn.Net.FinishError DriverError) α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def openSeedAcceptedBidi (pair : Pair) :
    IOAsync (StreamHandle × StreamHandle) := do
  let streamC ← mustDriver "ST17 client open bidi" (ConnectionHandle.openStream pair.client .bidi)
  let _ ← mustDriver "ST17 client write seed" (StreamHandle.write streamC seedBytes)
  let _ ← mustDriver "ST17 client flush seed" (StreamHandle.flush streamC)
  let streamS ← mustDriver "ST17 server accept" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "ST17 accepted streamId equals opener streamId"
    (StreamHandle.streamId streamC) (StreamHandle.streamId streamS))
  let seedRead ← mustDriver "ST17 server read seed" (StreamHandle.read streamS seedBytes.length)
  liftIO (ensureEq "ST17 server reads the exact seed payload without FIN"
    (ReadResult.data seedBytes false) seedRead)
  pure (streamC, streamS)

/-- Hold the accepted pinned TCP connection open until the client closes it. -/
private partial def holdPeer (pc : LeanIn.Runtime.PinnedConn) : LeanIn.Runtime.Pinned Unit := do
  match ← LeanIn.Runtime.PinnedConn.recv pc 4096 with
  | some _ => holdPeer pc
  | none => pure ()

private def connectPinnedEpisode {α : Type} (e : LeanIn.Runtime.Executor 256)
    (addr : Std.Net.SocketAddress)
    (body : LeanIn.Runtime.PinnedConn → LeanIn.Runtime.Pinned (Except IO.Error α)) :
    IOAsync (Except LeanIn.Runtime.Io.ConnectFailure (LeanIn.Runtime.PinnedBodyExit α)) :=
  ⟨fun k ctx =>
    (LeanIn.Runtime.connectPinned e addr 5000 body).step
      (fun result ctx' => k (.ok result) ctx') ctx⟩

private def connectFailureText : LeanIn.Runtime.Io.ConnectFailure → String
  | .timedOut => "timedOut"
  | .failed message => s!"failed: {message}"
  | .local message => s!"local: {message}"

private def bytesText (bytes : ByteArray) : String :=
  "[" ++ String.intercalate "," (bytes.toList.map (fun b => toString b.toNat)) ++ "]"

private def optBytesText : Option ByteArray → String
  | none => "none"
  | some bytes => s!"some {bytesText bytes}"

private def optOptBytesText : Option (Option ByteArray) → String
  | none => "none"
  | some inner => s!"some ({optBytesText inner})"

private def exceptOptBytesText (result : Except DriverError (Option ByteArray)) : String :=
  match result with
  | .ok inner => s!".ok ({optBytesText inner})"
  | .error error => s!".error ({reprStr error})"

private def exceptOptOptBytesText
    (result : Except DriverError (Option (Option ByteArray))) : String :=
  match result with
  | .ok inner => s!".ok ({optOptBytesText inner})"
  | .error error => s!".error ({reprStr error})"

private def expectOptBytesResult (label : String)
    (expected observed : Except DriverError (Option ByteArray)) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {exceptOptBytesText expected}, observed {exceptOptBytesText observed}")

private def expectOptOptBytesResult (label : String)
    (expected observed : Except DriverError (Option (Option ByteArray))) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {exceptOptOptBytesText expected}, observed {exceptOptOptBytesText observed}")

private def ensureByteArrayEq (label : String) (expected observed : ByteArray) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {bytesText expected}, observed {bytesText observed}")

private def checkWriterNat (label : String) (expected : Nat)
    (result : Except (LeanIn.Net.WriterError DriverError) Nat) : IO Unit :=
  match result with
  | .ok observed => ensureEq label expected observed
  | .error error =>
      throw (IO.userError
        s!"{label}: expected .ok {expected}, observed .error {reprStr error}")

private def checkWriterUnit (label : String)
    (result : Except (LeanIn.Net.WriterError DriverError) Unit) : IO Unit :=
  match result with
  | .ok () => pure ()
  | .error error =>
      throw (IO.userError s!"{label}: expected .ok (), observed .error {reprStr error}")

private def checkFinishUnit (label : String)
    (result : Except (LeanIn.Net.FinishError DriverError) Unit) : IO Unit :=
  match result with
  | .ok () => pure ()
  | .error error =>
      throw (IO.userError s!"{label}: expected .ok (), observed .error {reprStr error}")

private def teardown (hc : LeanIn.Runtime.HarnessClock) (pair : Pair) : IOAsync Unit := do
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "ST17 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "ST17 client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq "ST17 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "ST17 no harness timers remain after teardown" (0 : Nat) pending)

/-- The client-side peer task driving the opposite-direction views concurrently with the
pinned-body machine: writes the named request chunks, finishes its write half through
`BufferedWriter.finish`, reads the reply and EOF through `BufReader.read?`, and resets the
stream with the named code. A finish refusal at this pre-fix boundary resets the stream and
resolves the reset barrier before reporting the refusal, so the peer machine cannot remain
parked on a write-half FIN that was never submitted. -/
private def peerProgram (clientHandle : StreamHandle) (hc : LeanIn.Runtime.HarnessClock)
    (hooks : LeanIn.Runtime.Hooks) (stop : LeanIn.Task.Task Unit)
    (resetCell : LeanIn.Task.Join Unit)
    (peerPush : LeanIn.Task.Item → BaseIO Unit) : IOAsync PeerResult := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let clientWriter ← liftIO
    (LeanIn.Net.BufferedWriter.new writeView clientHandle writerThreshold)
  let clientReader ← liftIO (LeanIn.Net.BufReader.create readView clientHandle)
  let requestWrite1 ← captureWriter
    (LeanIn.Net.BufferedWriter.write clientWriter requestChunk1)
  let requestWrite2 ← captureWriter
    (LeanIn.Net.BufferedWriter.write clientWriter requestChunk2)
  let requestWrite3 ← captureWriter
    (LeanIn.Net.BufferedWriter.write clientWriter requestChunk3)
  let requestFlush ← captureWriter (LeanIn.Net.BufferedWriter.flush clientWriter)
  let requestFinish ← captureFinish (LeanIn.Net.BufferedWriter.finish clientWriter)
  match requestFinish with
  | .error error =>
      let _ ← captureDriver (StreamHandle.reset clientHandle resetCode)
      liftIO (LeanIn.Task.Join.resolveFirst resetCell peerPush ())
      throw (.userError
        s!"ST17 peer client BufferedWriter.finish resolves .ok (): expected .ok (), observed .error {reprStr error}")
  | .ok () =>
      let clientReplyRead ← captureDriver
        (LeanIn.Net.BufReader.read? clientReader hooks clock stop none replyBytes.size.toUInt64)
      let clientReplyEof ← captureDriver
        (LeanIn.Net.BufReader.read? clientReader hooks clock stop none 1)
      let clientReset ← captureDriver (StreamHandle.reset clientHandle resetCode)
      liftIO (LeanIn.Task.Join.resolveFirst resetCell peerPush ())
      pure
        { requestWrite1 := requestWrite1
          requestWrite2 := requestWrite2
          requestWrite3 := requestWrite3
          requestFlush := requestFlush
          requestFinish := requestFinish
          clientReplyRead := clientReplyRead
          clientReplyEof := clientReplyEof
          clientReset := clientReset }

private def machineProgram (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  liftIO (do
    ensureByteArrayEq "ST17 named request chunks concatenate to the named request payload"
      requestBytes (requestChunk1 ++ requestChunk2 ++ requestChunk3)
    ensureByteArrayEq "ST17 named reply chunks concatenate to the named reply payload"
      replyBytes (replyChunk1 ++ replyChunk2 ++ replyChunk3))
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let (clientHandle, serverHandle) ← openSeedAcceptedBidi pair
  let hooks ← liftIO LeanIn.Runtime.Hooks.new
  let stop ← newStop
  let resetCell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let peerTask ← spawnAsync
    (peerProgram clientHandle hc hooks stop resetCell (LeanIn.Runtime.sharedPush e))

  -- A dedicated executor serves one local loopback TCP connection through the public pinned
  -- route solely to obtain a real `PinnedConn` for the machine episode.
  let eTcp : LeanIn.Runtime.Executor 256 ←
    liftIO (LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1)
  let tcpHooks ← liftIO LeanIn.Runtime.Hooks.new
  let addrCell ← liftIO
    (LeanIn.Task.Join.new : IO (LeanIn.Task.Join (Except IO.Error Std.Net.SocketAddress)))
  let addrCancel ← liftIO LeanIn.Task.Cancel.new
  let announce : Std.Net.SocketAddress → LeanIn.Runtime.ListenerRoute → IO Unit :=
    fun addr _ => do
      LeanIn.Task.Join.resolveFirst addrCell (LeanIn.Runtime.sharedPush e) (.ok addr)
  let peerRunner : IO (LeanIn.Runtime.Carriers 256 × Except IO.Error Unit) := do
    try
      LeanIn.Runtime.serveGroupCarriers eTcp tcpHooks 1 (LeanIn.Runtime.loopback 0)
        (some 1) true announce holdPeer
    catch error =>
      LeanIn.Task.Join.resolveFirst addrCell (LeanIn.Runtime.sharedPush e) (.error error)
      throw error
  let tcpTask ← liftIO (IO.asTask peerRunner _root_.Task.Priority.dedicated)
  let addrTask : LeanIn.Task.Task (Except IO.Error Std.Net.SocketAddress) :=
    LeanIn.Task.Task.mk addrCell addrCancel
  let tcpAddr ← awaitAsync addrTask

  let body : LeanIn.Runtime.PinnedConn → LeanIn.Runtime.Pinned (Except IO.Error MachineResult) :=
    fun pc => do
      (LeanIn.Runtime.PinnedConn.route pc).run
        (fun pc' => pinnedStreamMachine pc' (LeanIn.Runtime.sharedPush e)
          serverHandle pair.serverConn hc hooks stop writerThreshold
          requestBytes replyChunk1 replyChunk2 replyChunk3 resetCode resetCell)
  let pinnedExit ← connectPinnedEpisode e tcpAddr body
  let _ ← liftIO eTcp.stop
  let _ ← liftIO (IO.wait tcpTask)
  let peerResult ← awaitAsync peerTask
  let hooksPending ← liftIO (LeanIn.Runtime.pending hooks)
  match pinnedExit with
  | .ok (.done result) =>
      liftIO (do
        expectOptBytesResult "ST17 machine server BufReader.read returns exactly the named request payload"
          (.ok (some requestBytes) : Except DriverError (Option ByteArray))
          result.serverRequestRead
        expectOptBytesResult "ST17 machine server BufReader.read at write-half FIN returns exactly none"
          (.ok (none : Option ByteArray) : Except DriverError (Option ByteArray))
          result.serverRequestEof
        checkWriterNat "ST17 machine server BufferedWriter.write reply chunk 1 accepted exact length"
          replyChunk1.size result.replyWrite1
        checkWriterNat "ST17 machine server BufferedWriter.write reply chunk 2 accepted exact length"
          replyChunk2.size result.replyWrite2
        checkWriterNat "ST17 machine server BufferedWriter.write reply chunk 3 accepted exact length"
          replyChunk3.size result.replyWrite3
        checkWriterUnit "ST17 machine server BufferedWriter.flush resolves .ok ()"
          result.replyFlush
        checkFinishUnit "ST17 machine server BufferedWriter.finish resolves .ok ()"
          result.replyFinish
        expectOptOptBytesResult "ST17 machine server BufReader.read? after peer reset returns exactly .error (.streamReset resetCode)"
          (.error (.streamReset resetCode) : Except DriverError (Option (Option ByteArray)))
          result.serverResetRead
        checkWriterNat "ST17 peer client BufferedWriter.write chunk 1 accepted exact length"
          requestChunk1.size peerResult.requestWrite1
        checkWriterNat "ST17 peer client BufferedWriter.write chunk 2 accepted exact length"
          requestChunk2.size peerResult.requestWrite2
        checkWriterNat "ST17 peer client BufferedWriter.write chunk 3 accepted exact length"
          requestChunk3.size peerResult.requestWrite3
        checkWriterUnit "ST17 peer client BufferedWriter.flush resolves .ok ()"
          peerResult.requestFlush
        checkFinishUnit "ST17 peer client BufferedWriter.finish resolves .ok ()"
          peerResult.requestFinish
        expectOptOptBytesResult "ST17 peer client BufReader.read? returns exactly the named reply payload"
          (.ok (some (some replyBytes)) : Except DriverError (Option (Option ByteArray)))
          peerResult.clientReplyRead
        expectOptOptBytesResult "ST17 peer client BufReader.read? at write-half FIN returns exactly .ok (some none)"
          (.ok (some (none : Option ByteArray)) : Except DriverError (Option (Option ByteArray)))
          peerResult.clientReplyEof
        ensureEq "ST17 peer client StreamHandle.reset resolves .ok ()"
          (.ok () : Except DriverError Unit) peerResult.clientReset
        ensureEq "ST17 no hooks registrations remain after the machine episode"
          (0 : Nat) hooksPending)
  | .ok (.lost cause) =>
      throw (IO.userError s!"ST17 pinned body ended lost: {cause}")
  | .error failure =>
      throw (IO.userError
        s!"ST17 connectPinned episode failed: {connectFailureText failure}")
  teardown hc pair

def group : CheckGroup :=
  { name := "contract/drv-st-machine1"
    cases := []
    ioCases :=
      [ checkIO "ST17 compiled PinnedConn async def machine awaits BufReader/BufferedWriter over QUIC views with first-class finish, exact bytes, write-half FIN, typed stream error and clean teardown"
          (runScenarioWithExecutor "ST17 pinned-body machine" machineProgram) ] }

end MachinePinned
end Contracts
end QuicDriverCheck
