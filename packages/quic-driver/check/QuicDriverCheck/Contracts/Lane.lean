import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# LDIR — owner-lane direct `StreamHandle` bridge, ordering, and equivalence

Behavior of the public `QuicDriver` S4 owner-lane direct stream/open/accept path over real
loopback UDP and TLS 1.3: direct same-lane versus queued/cross-lane equivalence and typed
errors, direct operations scheduling one follow-up `.appWake` turn outside a live hook (with
buffered writes alone scheduling nothing), immediate resolution versus parked waits with no
stranded writes, hook/direct/cross-lane ordering and hook-consumed data not waking parked
reads, cancelable read/open withdrawal and published closed-flag teardown, and the preserved
server queue path with a single stream registry.
-/

namespace QuicDriverCheck
namespace Contracts
namespace Lane

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def bytesOfBA (text : String) : ByteArray := text.toUTF8

private def byteArrayText (bytes : ByteArray) : String :=
  "[" ++ String.intercalate "," (bytes.toList.map (fun b => toString b.toNat)) ++ "]"

private def expectTakeDataData (label : String) (expectedText : String)
    (expectedFin : Bool) (result : TakeDataResult) : IO Unit := do
  match result with
  | .data bytes fin =>
      if bytes == bytesOfBA expectedText && fin == expectedFin then
        pure ()
      else
        throw (IO.userError
          s!"{label}: expected TakeDataResult.data {byteArrayText (bytesOfBA expectedText)} {expectedFin}, observed {reprStr result}")
  | _ =>
      throw (IO.userError
        s!"{label}: expected TakeDataResult.data {byteArrayText (bytesOfBA expectedText)} {expectedFin}, observed {reprStr result}")

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def expectToken {α : Type} (label : String) (value : Option α) : IOAsync α := do
  match value with
  | some found => pure found
  | none => throw (.userError s!"{label}: expected some, observed none")

private def driverLiftIO {α : Type} (action : IO α) : LeanIn.Task.EAsync DriverError α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO action)

private def captureE {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    LeanIn.Task.EAsync DriverError (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

private def awaitLane {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except DriverError α))) :
    IOAsync α := do
  match ← awaitAsync task with
  | .ok value => pure value
  | .error error => throw (.userError s!"spawned lane action failed: {reprStr error}")

private def refLen {α : Type} (ref : IO.Ref (List α)) : IOAsync Nat :=
  liftIO (do
    let values ← ref.get
    pure values.length)

private def expectErrorHandle (label : String) (expected : DriverError)
    (result : Except DriverError StreamHandle) : IO Unit := do
  match result with
  | .error error => ensureEq label expected error
  | .ok _ => throw (IO.userError s!"{label}: expected .error {reprStr expected}, observed .ok")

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

private def awaitRefValue {α : Type} (label : String) (fuel : Nat)
    (barrier : IOAsync Unit) (ref : IO.Ref (Option α)) : IOAsync α := do
  let ok ← awaitCondition fuel barrier (do pure ((← liftIO ref.get).isSome))
  liftIO (ensure s!"{label}: awaited value was not produced within {fuel} barriers" ok)
  match ← liftIO ref.get with
  | some value => pure value
  | none => throw (.userError s!"{label}: expected some, observed none")

private def requestTurnAndBarrier (label : String) (client : ConnectionHandle) :
    IOAsync Unit := do
  let requested ← captureDriver (ConnectionHandle.requestTurn client)
  liftIO (ensureEq s!"{label} requestTurn resolves .ok ()"
    (.ok () : Except DriverError Unit) requested)
  mailboxBarrier client

private def establishLivePairFull (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (idleMs : Nat) (maxData : Nat)
    (maxStreamDataBidiRemote : Nat) (maxStreamsBidi : Nat)
    (maxSendBufferBytes : Nat) (options : SessionOptions) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "live Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs maxData maxStreamDataBidiRemote
        maxStreamsBidi))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config :=
    { clientConfig clock files serverAddr idleMs with
        maxSendBufferBytes := maxSendBufferBytes }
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

private def establishLivePair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (idleMs : Nat) (options : SessionOptions) : IOAsync Pair :=
  establishLivePairFull hc files idleMs 65536 65536 4 16384 options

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

private def shutdownPairQuiet (label : String)
    (client serverConn : ConnectionHandle) (server : ServerHandle) : IOAsync Unit := do
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown client)
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown serverConn)
  let serverClose ← captureDriver (ServerHandle.close server)
  liftIO (do
    ensureEq s!"{label} client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label} server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label} server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose)

private def pureHookControl (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) : IOAsync Unit := do
  let pureHook : TurnHook := fun _ => { actions := [] }
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "control pure hook Server.start"
    (Server.start (serverConfig clock files 2000))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr 2000
  let client ← mustDriver "control pure hook Client.startWithOptions"
    (Client.startWithOptions config { hook := some pureHook })
  let serverConn ← mustDriver "control pure hook acceptConnection"
    (ServerHandle.acceptConnection server)
  settleEstablished client serverConn
  let observed ← liftIO (ConnectionHandle.turnObservation client)
  liftIO (do
    ensure "control pure hook ran non-idle owner turns" (observed.ownerTurns > 0)
    ensureEq "control pure hook invocations equal owner turns"
      observed.ownerTurns observed.hookInvocations)
  shutdownPair "control pure hook" hc client serverConn server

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

private def revealAndAccept (label : String) (pair : Pair)
    (clientHandle : StreamHandle) : IOAsync StreamHandle := do
  let sid := StreamHandle.streamId clientHandle
  let _ ← mustDriver s!"{label} reveal write" (StreamHandle.write clientHandle (bytesOf "r"))
  let _ ← mustDriver s!"{label} reveal flush" (StreamHandle.flush clientHandle)
  let serverHandle ← mustDriver s!"{label} server accept"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq s!"{label} server accepts opened stream id" sid
    (StreamHandle.streamId serverHandle))
  let seed ← readAtLeast s!"{label} server read reveal" serverHandle 1 64
  liftIO (ensureEq s!"{label} reveal byte delivered" (bytesOf "r") seed)
  pure serverHandle

/-! ## LDIR1 — direct same-lane vs queued/cross-lane equivalence and error outcomes -/

private def lane1Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let batchesRef ← liftIO (IO.mkRef ([] : List TurnBatch))
  let hook : LiveTurnHook := fun _ctx batch => do
    batchesRef.set ((← batchesRef.get) ++ [batch])
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let baselineLen ← refLen batchesRef
  let direct ← mustDriver "LDIR1 direct owner-lane openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let directSid := StreamHandle.streamId direct
  liftIO (do
    ensureEq "LDIR1 direct open kind is bidi" Quic.StreamType.bidi
      (StreamHandle.kind direct)
    ensureEq "LDIR1 direct open has client bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (directSid.value % 4))
  mailboxBarrier pair.client
  let afterOpen ← liftIO (batchesRef.get)
  let newAfterOpen := afterOpen.drop baselineLen
  liftIO (ensure "LDIR1 direct owner-lane openStream schedules a follow-up appWake live turn"
    (newAfterOpen.any (fun batch => batch.wakes.contains .appWake)))
  -- Direct buffered write alone schedules no emission turn.
  let beforeBuffered ← refLen batchesRef
  let _ ← mustDriver "LDIR1 direct buffered write"
    (StreamHandle.write direct (bytesOf "direct"))
  mailboxBarrier pair.client
  let afterBuffered ← refLen batchesRef
  liftIO (ensureEq "LDIR1 direct buffered write alone schedules no live turn"
    beforeBuffered afterBuffered)
  let beforeFlush ← refLen batchesRef
  let _ ← mustDriver "LDIR1 direct flush" (StreamHandle.flush direct)
  mailboxBarrier pair.client
  let afterFlush ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR1 direct owner-lane flush schedules a follow-up appWake live turn"
    ((afterFlush.drop beforeFlush).any (fun batch => batch.wakes.contains .appWake)))
  let directServer ← mustDriver "LDIR1 server accepts direct stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LDIR1 server accepted direct stream id" directSid
    (StreamHandle.streamId directServer))
  let delivered ← readAtLeast "LDIR1 server reads direct payload" directServer 6 64
  liftIO (ensureEq "LDIR1 direct path delivers exact peer bytes" (bytesOf "direct") delivered)
  let _ ← mustDriver "LDIR1 direct finish" (StreamHandle.finish direct)
  let (directFinBytes, directFin) ← readUntilFin "LDIR1 server reads direct FIN" directServer 64
  liftIO (do
    ensure "LDIR1 direct path delivers FIN" directFin
    ensureEq "LDIR1 direct path delivers no extra bytes after payload" ([] : Quic.Bytes)
      directFinBytes)
  -- Equivalence control on an ordinary (queued) connection pair.
  let controlPair ← establishPair hc files 2000
  settleEstablished controlPair.client controlPair.serverConn
  let control ← mustDriver "LDIR1 control openStream"
    (ConnectionHandle.openStream controlPair.client .bidi)
  liftIO (ensureEq "LDIR1 control kind matches direct kind" (StreamHandle.kind direct)
    (StreamHandle.kind control))
  let _ ← mustDriver "LDIR1 control buffered write"
    (StreamHandle.write control (bytesOf "direct"))
  let _ ← mustDriver "LDIR1 control flush" (StreamHandle.flush control)
  let controlServer ← mustDriver "LDIR1 control server accepts"
    (ConnectionHandle.acceptStream controlPair.serverConn)
  liftIO (ensureEq "LDIR1 control server accepted stream id equals opener"
    (StreamHandle.streamId control) (StreamHandle.streamId controlServer))
  let controlDelivered ← readAtLeast "LDIR1 control server reads payload" controlServer 6 64
  liftIO (ensureEq "LDIR1 control path matches direct peer bytes" delivered controlDelivered)
  let _ ← mustDriver "LDIR1 control finish" (StreamHandle.finish control)
  let (controlFinBytes, controlFin) ← readUntilFin "LDIR1 control FIN" controlServer 64
  liftIO (do
    ensureEq "LDIR1 control path matches direct FIN" directFin controlFin
    ensureEq "LDIR1 control path matches direct trailing bytes" directFinBytes controlFinBytes)
  -- Typed errors match: local handle release refuses later writes; peer reset and stop-sending.
  let _ ← mustDriver "LDIR1 direct close local" (StreamHandle.close direct)
  let directClosedWrite ← captureDriver (StreamHandle.write direct (bytesOf "x"))
  let _ ← mustDriver "LDIR1 control close local" (StreamHandle.close control)
  let controlClosedWrite ← captureDriver (StreamHandle.write control (bytesOf "x"))
  liftIO (do
    ensureEq "LDIR1 direct closed-handle write refuses handleClosed"
      (.error .handleClosed : Except DriverError Unit) directClosedWrite
    ensureEq "LDIR1 control closed-handle write matches direct refusal"
      directClosedWrite controlClosedWrite)
  let directResetStream ← mustDriver "LDIR1 direct open reset stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let directResetServer ← revealAndAccept "LDIR1 direct reset" pair directResetStream
  let _ ← mustDriver "LDIR1 direct reset" (StreamHandle.reset directResetStream 7)
  let directPeerReset ← captureDriver (StreamHandle.read directResetServer 8)
  let controlResetStream ← mustDriver "LDIR1 control open reset stream"
    (ConnectionHandle.openStream controlPair.client .bidi)
  let controlResetServer ← revealAndAccept "LDIR1 control reset" controlPair controlResetStream
  let _ ← mustDriver "LDIR1 control reset" (StreamHandle.reset controlResetStream 7)
  let controlPeerReset ← captureDriver (StreamHandle.read controlResetServer 8)
  liftIO (do
    ensureEq "LDIR1 direct reset reaches peer as .reset 7"
      (.ok (.reset 7) : Except DriverError ReadResult) directPeerReset
    ensureEq "LDIR1 control reset outcome matches direct" directPeerReset controlPeerReset)
  let directStopStream ← mustDriver "LDIR1 direct open stop stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let directStopServer ← revealAndAccept "LDIR1 direct stop" pair directStopStream
  let _ ← mustDriver "LDIR1 direct stopSending"
    (StreamHandle.stopSending directStopStream 9)
  mailboxBarrier pair.client
  for _ in List.range 4 do
    mailboxBarrier pair.serverConn
  let directPeerStopped ← captureDriver (StreamHandle.write directStopServer (bytesOf "x"))
  let controlStopStream ← mustDriver "LDIR1 control open stop stream"
    (ConnectionHandle.openStream controlPair.client .bidi)
  let controlStopServer ← revealAndAccept "LDIR1 control stop" controlPair controlStopStream
  let _ ← mustDriver "LDIR1 control stopSending"
    (StreamHandle.stopSending controlStopStream 9)
  mailboxBarrier controlPair.client
  for _ in List.range 4 do
    mailboxBarrier controlPair.serverConn
  let controlPeerStopped ← captureDriver (StreamHandle.write controlStopServer (bytesOf "x"))
  liftIO (do
    ensureEq "LDIR1 direct stopSending reaches peer write as streamStopped 9"
      (.error (.streamStopped 9) : Except DriverError Unit) directPeerStopped
    ensureEq "LDIR1 control stopSending outcome matches direct"
      directPeerStopped controlPeerStopped)
  -- Wrong-lane/unbound client data operations refuse .wrongLane and mutate nothing.
  let wrongBefore ← liftIO (ConnectionHandle.turnObservation pair.client)
  let workerWrite ← spawnOnLane e 1
    (captureE (StreamHandle.write directStopStream (bytesOf "bad")))
  let wrongLaneWrite ← awaitLane workerWrite
  liftIO (ensureEq "LDIR1 wrong-lane client StreamHandle.write refuses .wrongLane"
    (.error .wrongLane : Except DriverError Unit) wrongLaneWrite)
  let unpinnedWrong ← spawnUnpinned e
    (captureE (StreamHandle.write directStopStream (bytesOf "y")))
  let unboundWrite ← awaitLane unpinnedWrong
  let wrongAfter ← liftIO (ConnectionHandle.turnObservation pair.client)
  liftIO (do
    ensureEq "LDIR1 unbound client StreamHandle.write refuses .wrongLane"
      (.error .wrongLane : Except DriverError Unit) unboundWrite
    ensureEq "LDIR1 wrong-lane refusals do not mutate turn observation"
      wrongBefore wrongAfter)
  shutdownPairQuiet "LDIR1 live" pair.client pair.serverConn pair.server
  shutdownPair "LDIR1 control" hc controlPair.client controlPair.serverConn controlPair.server

/-! ## LDIR2 — immediate resolution, parked waits and no stranded direct writes -/

private def lane2WorkerWrite (handle : StreamHandle) (bytes : Quic.Bytes)
    (done : IO.Ref (Option (Except DriverError Unit))) : IOAsync Unit := do
  let result ← captureDriver (StreamHandle.write handle bytes)
  liftIO (done.set (some result))

private def lane2WorkerRead (handle : StreamHandle)
    (done : IO.Ref (Option (Except DriverError ReadResult))) : IOAsync Unit := do
  let result ← captureDriver (StreamHandle.read handle 64)
  liftIO (done.set (some result))

private def lane2WorkerAccept (client : ConnectionHandle)
    (done : IO.Ref (Option (Except DriverError StreamHandle))) : IOAsync Unit := do
  let result ← captureDriver (ConnectionHandle.acceptStream client)
  liftIO (done.set (some result))

private def lane2Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let batchesRef ← liftIO (IO.mkRef ([] : List TurnBatch))
  let watchedSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let availRef ← liftIO (IO.mkRef (0 : Nat))
  let hook : LiveTurnHook := fun ctx batch => do
    batchesRef.set ((← batchesRef.get) ++ [batch])
    match ← watchedSidRef.get with
    | some sid =>
        match ← TurnContext.streamSnapshot? ctx sid with
        | some snap => availRef.set snap.recvAvailable
        | none => pure ()
    | none => pure ()
    pure (.ok ())
  let pair ← establishLivePairFull hc files 2000 65536 65536 4 4 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let baselineLen ← refLen batchesRef
  -- Immediate owner-lane direct open schedules one follow-up .appWake turn.
  let handle ← mustDriver "LDIR2 direct openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid := StreamHandle.streamId handle
  liftIO (watchedSidRef.set (some sid))
  mailboxBarrier pair.client
  let afterOpen ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR2 direct owner-lane openStream schedules a follow-up appWake live turn"
    ((afterOpen.drop baselineLen).any (fun batch => batch.wakes.contains .appWake)))
  -- Direct buffered write fits bound and schedules no live turn.
  let beforeWrite ← refLen batchesRef
  let _ ← mustDriver "LDIR2 direct buffered write" (StreamHandle.write handle (bytesOf "ab"))
  mailboxBarrier pair.client
  let afterWrite ← refLen batchesRef
  liftIO (ensureEq "LDIR2 direct buffered write alone schedules no live turn"
    beforeWrite afterWrite)
  -- Direct flush queues datagrams and schedules a follow-up appWake turn.
  let beforeFlush ← refLen batchesRef
  let _ ← mustDriver "LDIR2 direct flush" (StreamHandle.flush handle)
  mailboxBarrier pair.client
  let afterFlush ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR2 direct owner-lane flush schedules a follow-up appWake live turn"
    ((afterFlush.drop beforeFlush).any (fun batch => batch.wakes.contains .appWake)))
  let serverHandle ← mustDriver "LDIR2 server accepts"
    (ConnectionHandle.acceptStream pair.serverConn)
  let openedServer ← readAtLeast "LDIR2 server reads buffered payload" serverHandle 2 64
  liftIO (ensureEq "LDIR2 direct write/flush delivers exact bytes" (bytesOf "ab") openedServer)
  -- Direct immediate read returns exact buffered bytes without awaiting a mailbox turn.
  let _ ← mustDriver "LDIR2 server writes readable payload"
    (StreamHandle.write serverHandle (bytesOf "wxyz"))
  let _ ← mustDriver "LDIR2 server flushes readable payload"
    (StreamHandle.flush serverHandle)
  let arrived ← awaitCondition 32 (mailboxBarrier pair.client) (do
    pure ((← liftIO availRef.get) >= 4))
  liftIO (ensure "LDIR2 peer payload arrived at the owner-lane engine within bounded barriers"
    arrived)
  let beforeRead ← refLen batchesRef
  let read1 ← mustDriver "LDIR2 direct immediate read prefix"
    (StreamHandle.read handle 2)
  let read1Batches ← refLen batchesRef
  let read2 ← mustDriver "LDIR2 direct immediate read suffix"
    (StreamHandle.read handle 2)
  mailboxBarrier pair.client
  let afterRead ← liftIO (batchesRef.get)
  liftIO (do
    ensureEq "LDIR2 direct immediate read returns exact first prefix"
      (.data (bytesOf "wx") false : ReadResult) read1
    ensureEq "LDIR2 direct immediate read returns exact next consumed suffix"
      (.data (bytesOf "yz") false : ReadResult) read2
    ensureEq "LDIR2 direct immediate read settles before the follow-up turn is observed"
      beforeRead read1Batches
    ensure "LDIR2 direct immediate read schedules a follow-up appWake live turn"
      ((afterRead.drop beforeRead).any (fun batch => batch.wakes.contains .appWake)))
  -- Parked writer: buffer full within bound registers inline and wakes on flush; no strand.
  let _ ← mustDriver "LDIR2 fill send buffer" (StreamHandle.write handle (bytesOf "1234"))
  let parkedWriteDone ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let parkedWriteTask ← spawnAsync
    (lane2WorkerWrite handle (bytesOf "XY") parkedWriteDone)
  for _ in List.range 2 do
    mailboxBarrier pair.client
  liftIO (ensureEq "LDIR2 buffer-full writer parks without completing immediately"
    (none : Option (Except DriverError Unit)) (← parkedWriteDone.get))
  let _ ← mustDriver "LDIR2 flush releases parked writer" (StreamHandle.flush handle)
  let parkedWriteRes ← awaitRefValue "LDIR2 parked writer resolution" 16
    (mailboxBarrier pair.client) parkedWriteDone
  let _ ← awaitAsync parkedWriteTask
  liftIO (ensureEq "LDIR2 parked writer resolves .ok () after flush acceptance"
    (.ok () : Except DriverError Unit) parkedWriteRes)
  let _ ← mustDriver "LDIR2 finish after parked writer" (StreamHandle.finish handle)
  let (parkedBytes, parkedFin) ← readUntilFin "LDIR2 server reads parked-writer bytes"
    serverHandle 64
  liftIO (do
    ensureEq "LDIR2 no stranded bytes from direct write/flush and parked writer"
      (bytesOf "1234XY") parkedBytes
    ensure "LDIR2 finish delivers FIN after parked write" parkedFin)
  -- Parked empty read registers inline and resolves on later data.
  let readStream ← mustDriver "LDIR2 open read stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let readSid := StreamHandle.streamId readStream
  let _ ← mustDriver "LDIR2 reveal read stream" (StreamHandle.write readStream (bytesOf "r"))
  let _ ← mustDriver "LDIR2 flush read stream" (StreamHandle.flush readStream)
  let readServer ← mustDriver "LDIR2 server accepts read stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LDIR2 read stream server id" readSid
    (StreamHandle.streamId readServer))
  let _ ← readAtLeast "LDIR2 server reads read-stream reveal" readServer 1 64
  let parkedReadDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let parkedReadTask ← spawnAsync (lane2WorkerRead readStream parkedReadDone)
  for _ in List.range 2 do
    mailboxBarrier pair.client
  liftIO (ensureEq "LDIR2 empty read parks without completing immediately"
    (none : Option (Except DriverError ReadResult)) (← parkedReadDone.get))
  let _ ← mustDriver "LDIR2 server writes for parked read"
    (StreamHandle.write readServer (bytesOf "Z"))
  let _ ← mustDriver "LDIR2 server flushes for parked read"
    (StreamHandle.flush readServer)
  let parkedReadRes ← awaitRefValue "LDIR2 parked read resolution" 32
    (mailboxBarrier pair.client) parkedReadDone
  let _ ← awaitAsync parkedReadTask
  liftIO (ensureEq "LDIR2 parked read resolves with later peer data"
    (.ok (.data (bytesOf "Z") false) : Except DriverError ReadResult) parkedReadRes)
  -- Parked empty accept registers inline and resolves when a peer stream queues.
  let acceptDone ← liftIO (IO.mkRef (none : Option (Except DriverError StreamHandle)))
  let parkedAcceptTask ← spawnAsync (lane2WorkerAccept pair.client acceptDone)
  for _ in List.range 2 do
    mailboxBarrier pair.client
  match ← liftIO acceptDone.get with
  | none => pure ()
  | some _ =>
      liftIO (throw (IO.userError "LDIR2 empty accept completed while no peer stream queued"))
  let serverStream ← mustDriver "LDIR2 server opens peer stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let _ ← mustDriver "LDIR2 server reveals peer stream"
    (StreamHandle.write serverStream (bytesOf "peer"))
  let _ ← mustDriver "LDIR2 server flushes peer stream"
    (StreamHandle.flush serverStream)
  let acceptRes ← awaitRefValue "LDIR2 parked accept resolution" 32
    (mailboxBarrier pair.client) acceptDone
  let _ ← awaitAsync parkedAcceptTask
  match acceptRes with
  | .ok accepted =>
      let acceptedSid := StreamHandle.streamId accepted
      liftIO (ensureEq "LDIR2 parked accept returns queued peer stream id"
        (StreamHandle.streamId serverStream) acceptedSid)
      let peerBytes ← readAtLeast "LDIR2 accepted stream reads peer bytes" accepted 4 64
      liftIO (ensureEq "LDIR2 accepted stream delivers exact peer bytes"
        (bytesOf "peer") peerBytes)
  | .error error =>
      throw (.userError s!"LDIR2 parked accept resolved error: {reprStr error}")
  shutdownPair "LDIR2" hc pair.client pair.serverConn pair.server

/-! ## LDIR3 — hook/same-lane direct ordering, cross-lane boundary, no parked-read wake -/

private structure Gate where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def Gate.new : IO Gate := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def Gate.signal (gate : Gate) : IO Unit := do
  gate.state.atomically do
    set true
    gate.cv.notifyAll

private def Gate.wait (gate : Gate) : IO Unit :=
  gate.state.atomicallyOnce gate.cv (pred := do return (← get)) (k := pure ())

private def lane3WorkerWait (client : ConnectionHandle) (gate aboutToStart : Gate)
    (resultRef : IO.Ref (Option (Except DriverError Unit))) :
    LeanIn.Task.EAsync DriverError Unit := do
  driverLiftIO (gate.wait)
  driverLiftIO (aboutToStart.signal)
  let result ← captureE (ConnectionHandle.waitEstablished client)
  driverLiftIO (resultRef.set (some result))

private def lane3Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let stageRef ← liftIO (IO.mkRef (0 : Nat))
  let batchesRef ← liftIO (IO.mkRef ([] : List TurnBatch))
  let sid1Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sendBufferedBeforeRef ← liftIO (IO.mkRef (none : Option Nat))
  let hookHandleRef ← liftIO (IO.mkRef (none : Option (Quic.StreamId × Quic.StreamType)))
  let singleBufferedRef ← liftIO (IO.mkRef (none : Option Nat))
  let clientRef ← liftIO (IO.mkRef (none : Option ConnectionHandle))
  let gate ← liftIO Gate.new
  let aboutToStart ← liftIO Gate.new
  let workerResultRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let workerResultDuringHook ← liftIO (IO.mkRef (none : Option (Option (Except DriverError Unit))))
  let hookRanCross ← liftIO (IO.mkRef false)
  let hook : LiveTurnHook := fun ctx batch => do
    batchesRef.set ((← batchesRef.get) ++ [batch])
    let stage ← stageRef.get
    if stage == 1 then
      match ← sid1Ref.get with
      | some sid =>
          match ← TurnContext.streamSnapshot? ctx sid with
          | some snap =>
              sendBufferedBeforeRef.set (some snap.sendBuffered)
              let _ ← TurnContext.write ctx sid (bytesOfBA "C") false
              stageRef.set 2
          | none => pure ()
      | none => pure ()
    else if stage == 10 then
      gate.signal
      aboutToStart.wait
      let during ← workerResultRef.get
      workerResultDuringHook.set (some during)
      hookRanCross.set true
      stageRef.set 11
    else if stage == 30 then
      match ← sid1Ref.get with
      | some sid =>
          match ← TurnContext.streamHandle? ctx sid with
          | some handle =>
              hookHandleRef.set
                (some (StreamHandle.streamId handle, StreamHandle.kind handle))
          | none => pure ()
          match ← TurnContext.streamSnapshot? ctx sid with
          | some snap => singleBufferedRef.set (some snap.sendBuffered)
          | none => pure ()
          stageRef.set 31
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  liftIO (clientRef.set (some pair.client))
  settleEstablished pair.client pair.serverConn
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let baselineLen ← refLen batchesRef
  let handle ← mustDriver "LDIR3 direct openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid1 := StreamHandle.streamId handle
  liftIO (sid1Ref.set (some sid1))
  let _ ← mustDriver "LDIR3 reveal write" (StreamHandle.write handle (bytesOf "R"))
  let _ ← mustDriver "LDIR3 direct flush reveal" (StreamHandle.flush handle)
  mailboxBarrier pair.client
  let afterReveal ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR3 direct owner-lane flush schedules a follow-up appWake live turn"
    ((afterReveal.drop baselineLen).any (fun batch => batch.wakes.contains .appWake)))
  let server1 ← mustDriver "LDIR3 server accepts stream 1"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LDIR3 server accepts stream 1 id" sid1
    (StreamHandle.streamId server1))
  let revealBytes ← readAtLeast "LDIR3 server reads reveal" server1 1 64
  liftIO (ensureEq "LDIR3 reveal delivered" (bytesOf "R") revealBytes)
  -- Direct buffered write before a hook turn is visible to that hook and ordered before it.
  let _ ← mustDriver "LDIR3 direct buffered write before hook"
    (StreamHandle.write handle (bytesOf "AB"))
  liftIO (stageRef.set 1)
  requestTurnAndBarrier "LDIR3 ordering hook" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO stageRef.get) == 2))
  let bufferedBefore ← expectToken "LDIR3 hook snapshot sendBuffered before write"
    (← liftIO sendBufferedBeforeRef.get)
  let ordered ← readAtLeast "LDIR3 server reads direct-before-hook bytes"
    server1 3 64
  liftIO (do
    ensureEq "LDIR3 hook observes direct buffered write before its own TurnContext write"
      (2 : Nat) bufferedBefore
    ensureEq "LDIR3 direct write and hook TurnContext.write deliver peer bytes in order"
      (bytesOf "ABC") ordered)
  -- Direct op after the hook returns applies after the hook and schedules the next turn.
  let beforeAfterHook ← refLen batchesRef
  let _ ← mustDriver "LDIR3 direct buffered write after hook"
    (StreamHandle.write handle (bytesOf "D"))
  let _ ← mustDriver "LDIR3 direct flush after hook" (StreamHandle.flush handle)
  let afterHookBatches ← awaitCondition 16 (mailboxBarrier pair.client) (do
    let len ← refLen batchesRef
    pure (len > beforeAfterHook))
  let afterHookList ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR3 direct op after hook schedules a follow-up appWake turn"
    (afterHookBatches
      && (afterHookList.drop beforeAfterHook).any (fun batch =>
        batch.wakes.contains .appWake)))
  let afterHookBytes ← readAtLeast "LDIR3 server reads after-hook bytes" server1 1 64
  liftIO (ensureEq "LDIR3 direct op after hook delivers its bytes after hook bytes"
    (bytesOf "D") afterHookBytes)
  -- Cross-lane control command posted while the hook is active is not applied inside it.
  let worker ← spawnOnLane e 1
    (lane3WorkerWait pair.client gate aboutToStart workerResultRef)
  liftIO (stageRef.set 10)
  requestTurnAndBarrier "LDIR3 cross-lane hook" pair.client
  let during ← expectToken "LDIR3 cross-lane result recorded inside hook"
    (← liftIO workerResultDuringHook.get)
  let hookRan ← liftIO hookRanCross.get
  liftIO (do
    ensure "LDIR3 cross-lane hook turn ran" hookRan
    ensureEq "LDIR3 cross-lane mailbox command is not applied inside the active hook"
      (none : Option (Except DriverError Unit)) during)
  let workerRes ← awaitRefValue "LDIR3 cross-lane command resolution" 16
    (mailboxBarrier pair.client) workerResultRef
  let _ ← awaitAsync worker
  liftIO (ensureEq "LDIR3 cross-lane mailbox command applies at the next turn boundary"
    (.ok () : Except DriverError Unit) workerRes)
  -- Single registry: hook streamHandle? and public handle share state on the same sid.
  let _ ← mustDriver "LDIR3 single-registry buffered write"
    (StreamHandle.write handle (bytesOf "E"))
  liftIO (stageRef.set 30)
  let beforeSingle ← refLen batchesRef
  requestTurnAndBarrier "LDIR3 single-registry hook" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO stageRef.get) == 31))
  let singleHandle ← expectToken "LDIR3 hook streamHandle? observation"
    (← liftIO hookHandleRef.get)
  let singleBuffered ← expectToken "LDIR3 hook snapshot sendBuffered"
    (← liftIO singleBufferedRef.get)
  let _ ← mustDriver "LDIR3 single-registry public flush" (StreamHandle.flush handle)
  mailboxBarrier pair.client
  let singleBatches ← liftIO (batchesRef.get)
  liftIO (do
    ensureEq "LDIR3 hook streamHandle? id matches public handle id" sid1 singleHandle.1
    ensureEq "LDIR3 hook streamHandle? kind matches public handle kind"
      Quic.StreamType.bidi singleHandle.2
    ensureEq "LDIR3 hook snapshot sees the public handle buffered bytes"
      (1 : Nat) singleBuffered
    ensure "LDIR3 single-registry public flush schedules appWake turn"
      ((singleBatches.drop beforeSingle).any (fun batch => batch.wakes.contains .appWake)))
  let _ ← mustDriver "LDIR3 single-registry finish stream" (StreamHandle.finish handle)
  let (singleBytes, singleFin) ← readUntilFin "LDIR3 single-registry read" server1 64
  liftIO (do
    ensureEq "LDIR3 single-registry public finish delivers the shared buffered bytes"
      (bytesOf "E") singleBytes
    ensure "LDIR3 single-registry public finish delivers FIN" singleFin)
  -- Hook takeData consumes payload A without waking a parked read; later B resolves it.
  let payloadA := "hook-A"
  let payloadB := "read-B"
  let readStageRef ← liftIO (IO.mkRef (0 : Nat))
  let sARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let takeARef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let snapAfterARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  -- Replace hook with a stage-aware payload consumer for the remaining live turns by
  -- recording into a fresh pair with its own hook.
  let readHook : LiveTurnHook := fun ctx batch => do
    batchesRef.set ((← batchesRef.get) ++ [batch])
    let stage ← readStageRef.get
    if stage == 1 then
      match ← sARef.get with
      | some sid =>
          match ← TurnContext.streamSnapshot? ctx sid with
          | some snap =>
              if snap.recvAvailable >= payloadA.length then
                let res ← TurnContext.takeData ctx sid 64
                takeARef.set (some res)
                snapARef.set (some snap)
                snapAfterARef.set (← TurnContext.streamSnapshot? ctx sid)
                readStageRef.set 2
          | none => pure ()
      | none => pure ()
    else if stage == 2 then
      match ← sARef.get with
      | some sid =>
          snapAfterARef.set (← TurnContext.streamSnapshot? ctx sid)
      | none => pure ()
    pure (.ok ())
  let readPair ← establishLivePair hc files 2000 { liveHook := some readHook }
  settleEstablished readPair.client readPair.serverConn
  for _ in List.range 2 do
    mailboxBarrier readPair.client
  let pubA ← mustDriver "LDIR3 open parked-read stream"
    (ConnectionHandle.openStream readPair.client .bidi)
  let sA := StreamHandle.streamId pubA
  liftIO (sARef.set (some sA))
  let _ ← mustDriver "LDIR3 reveal parked-read stream"
    (StreamHandle.write pubA (bytesOf "r"))
  let _ ← mustDriver "LDIR3 flush parked-read stream"
    (StreamHandle.flush pubA)
  let srvA ← mustDriver "LDIR3 server accepts parked-read stream"
    (ConnectionHandle.acceptStream readPair.serverConn)
  liftIO (ensureEq "LDIR3 parked-read stream id" sA (StreamHandle.streamId srvA))
  let _ ← readAtLeast "LDIR3 server reads parked-read reveal" srvA 1 64
  let readADone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readATask ← spawnAsync (lane2WorkerRead pubA readADone)
  for _ in List.range 2 do
    mailboxBarrier readPair.client
  liftIO (readStageRef.set 1)
  let _ ← mustDriver "LDIR3 server writes payload A"
    (StreamHandle.write srvA (bytesOf payloadA))
  let _ ← mustDriver "LDIR3 server flushes payload A"
    (StreamHandle.flush srvA)
  let _ ← awaitCondition 32 (mailboxBarrier readPair.client) (do
    pure ((← liftIO takeARef.get).isSome))
  let takeA ← expectToken "LDIR3 hook takeData A result" (← liftIO takeARef.get)
  liftIO (expectTakeDataData "LDIR3 hook takeData consumes payload A"
    payloadA false takeA)
  let snapA ← expectToken "LDIR3 snapshot before hook takeData A"
    (← liftIO snapARef.get)
  let snapAfterA ← expectToken "LDIR3 snapshot after hook takeData A"
    (← liftIO snapAfterARef.get)
  liftIO (ensure "LDIR3 hook takeData drains recvAvailable by consumed length"
    (snapA.recvAvailable >= payloadA.length
      && snapAfterA.recvAvailable == snapA.recvAvailable - payloadA.length))
  for _ in List.range 3 do
    mailboxBarrier readPair.client
  liftIO (ensureEq "LDIR3 hook-consumed payload A does not wake or deliver to parked read"
    (none : Option (Except DriverError ReadResult)) (← readADone.get))
  let _ ← mustDriver "LDIR3 server writes payload B"
    (StreamHandle.write srvA (bytesOf payloadB))
  let _ ← mustDriver "LDIR3 server flushes payload B"
    (StreamHandle.flush srvA)
  let _ ← mustDriver "LDIR3 server finishes payload B" (StreamHandle.finish srvA)
  let readRes ← awaitRefValue "LDIR3 parked read B resolution" 32
    (mailboxBarrier readPair.client) readADone
  let _ ← awaitAsync readATask
  liftIO (match readRes with
    | .ok (.data bytes _) =>
        ensureEq "LDIR3 parked read resolves with payload B only"
          (bytesOf payloadB) bytes
    | other =>
        throw (IO.userError
          s!"LDIR3 parked read did not resolve payload B: observed {reprStr other}"))
  shutdownPairQuiet "LDIR3 parked-read" readPair.client readPair.serverConn readPair.server
  shutdownPair "LDIR3 live" hc pair.client pair.serverConn pair.server

/-! ## LDIR4 — direct read?/openStream? cancellation and clean teardown -/

private def lane4Stop : IOAsync (LeanIn.Task.Task Unit) := do
  let cell ← liftIO (LeanIn.Task.Join.new : IO (LeanIn.Task.Join Unit))
  let token ← liftIO LeanIn.Task.Cancel.new
  pure (LeanIn.Task.Task.mk cell token)

private def lane4FireStop (stop : LeanIn.Task.Task Unit) : IOAsync Unit := do
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.push
  liftIO (LeanIn.Task.Task.cancel stop push ())

private def schedulerYield (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let task ← spawnUnpinned e (do pure () : LeanIn.Task.EAsync DriverError Unit)
  let _ ← awaitLane task

private def lane4WaitDeadlineArmed (label : String)
    (hc : LeanIn.Runtime.HarnessClock) (handle : ConnectionHandle)
    (baseline : Nat) (fuel : Nat := 64) : IOAsync Unit := do
  let mut remaining := fuel
  let mut armed := false
  while !armed && remaining > 0 do
    let _ ← mustDriver s!"{label} deadline-arm turn"
      (ConnectionHandle.waitEstablished handle)
    let pendingNow ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
    if pendingNow > baseline then
      armed := true
    remaining := remaining - 1
  liftIO (ensure s!"{label}: deadline timer armed before advance" armed)
private partial def lane4AdvanceTo (label : String)
    (hc : LeanIn.Runtime.HarnessClock) (target : Nat) (fuel : Nat := 128) : IOAsync Unit := do
  let now ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  if now >= target then
    pure ()
  else if fuel == 0 then
    throw (.userError s!"{label}: clock did not reach target instant")
  else
    let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
    lane4AdvanceTo label hc target (fuel - 1)

private def lane4WorkerClosed (handle : StreamHandle) (client : ConnectionHandle) :
    LeanIn.Task.EAsync DriverError (Bool × Bool × Quic.Connection.Engine.Status) := do
  let closed ← driverLiftIO (StreamHandle.closed handle)
  let obs ← driverLiftIO (ConnectionHandle.observation client)
  let turnObs ← driverLiftIO (ConnectionHandle.turnObservation client)
  pure (closed, turnObs.ownerTurns >= 0, obs.status)

private def lane4OpenDeadlineWorker (client : ConnectionHandle)
    (hooks : LeanIn.Runtime.Hooks) (clock : LeanIn.Runtime.Clock)
    (stop : LeanIn.Task.Task Unit) (deadline : Option Std.Time.Millisecond.Offset)
    (done : IO.Ref (Option (Except DriverError StreamHandle))) :
    LeanIn.Task.EAsync DriverError Unit := do
  let r ← captureE (ConnectionHandle.openStream? client .bidi hooks clock stop deadline)
  driverLiftIO (done.set (some r))

private def lane4Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let batchesRef ← liftIO (IO.mkRef ([] : List TurnBatch))
  let hook : LiveTurnHook := fun _ctx batch => do
    batchesRef.set ((← batchesRef.get) ++ [batch])
    pure (.ok ())
  let pair ← establishLivePairFull hc files 2000 65536 65536 1 16384 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let baselineLen ← refLen batchesRef
  let streamC ← mustDriver "LDIR4 direct openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid := StreamHandle.streamId streamC
  mailboxBarrier pair.client
  let afterOpen ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR4 direct owner-lane openStream schedules a follow-up appWake live turn"
    ((afterOpen.drop baselineLen).any (fun batch => batch.wakes.contains .appWake)))
  let _ ← mustDriver "LDIR4 reveal client stream" (StreamHandle.write streamC (bytesOf "r"))
  let _ ← mustDriver "LDIR4 flush client stream" (StreamHandle.flush streamC)
  let streamS ← mustDriver "LDIR4 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LDIR4 server accepts stream id" sid (StreamHandle.streamId streamS))
  let _ ← readAtLeast "LDIR4 server reads reveal" streamS 1 64
  -- Direct read? cancellation withdraws without consuming bytes; later direct read? usable.
  let hooks1 ← liftIO LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let stop1 ← lane4Stop
  let readCancelDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readCancelTask ← spawnAsync do
    let r ← captureDriver (StreamHandle.read? streamC 8 hooks1 clock stop1 none)
    liftIO (readCancelDone.set (some r))
  for _ in List.range 2 do
    mailboxBarrier pair.client
  liftIO (ensureEq "LDIR4 parked read? does not complete before stop"
    (none : Option (Except DriverError ReadResult)) (← readCancelDone.get))
  lane4FireStop stop1
  let _ ← awaitAsync readCancelTask
  let readCancelRes ← expectToken "LDIR4 cancelled read? resolution"
    (← liftIO readCancelDone.get)
  let hooks1Pending ← liftIO (LeanIn.Runtime.pending hooks1)
  liftIO (do
    ensureEq "LDIR4 owner-lane direct read? resolves .error .cancelled on stop"
      (.error .cancelled : Except DriverError ReadResult) readCancelRes
    ensureEq "LDIR4 cancelled read? leaves no runtime hook registrations"
      (0 : Nat) hooks1Pending)
  -- Deadline-bounded direct read?.
  let hooks2 ← liftIO LeanIn.Runtime.Hooks.new
  let stop2 ← lane4Stop
  let deadline := some (Std.Time.Millisecond.Offset.ofNat 100)
  let pendingBaseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let nowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let target := nowBefore + 100 * 1000000
  let readDeadlineDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readDeadlineTask ← spawnAsync do
    let r ← captureDriver (StreamHandle.read? streamC 8 hooks2 clock stop2 deadline)
    liftIO (readDeadlineDone.set (some r))
  lane4WaitDeadlineArmed "LDIR4 deadline read?" hc pair.client pendingBaseline
  lane4AdvanceTo "LDIR4 deadline read?" hc target
  let _ ← awaitAsync readDeadlineTask
  let readDeadlineRes ← expectToken "LDIR4 deadline read? resolution"
    (← liftIO readDeadlineDone.get)
  let hooks2Pending ← liftIO (LeanIn.Runtime.pending hooks2)
  liftIO (do
    ensureEq "LDIR4 owner-lane direct read? resolves .error .deadline on expiry"
      (.error .deadline : Except DriverError ReadResult) readDeadlineRes
    ensureEq "LDIR4 deadline read? leaves no runtime hook registrations"
      (0 : Nat) hooks2Pending)
  -- Later read? remains usable and delivers peer data immediately.
  let _ ← mustDriver "LDIR4 server writes payload for later read"
    (StreamHandle.write streamS (bytesOf "usable"))
  let _ ← mustDriver "LDIR4 server flushes payload for later read"
    (StreamHandle.flush streamS)
  let hooks3 ← liftIO LeanIn.Runtime.Hooks.new
  let stop3 ← lane4Stop
  let laterRead ← captureDriver (StreamHandle.read? streamC 8 hooks3 clock stop3 none)
  liftIO (ensureEq "LDIR4 later direct read? resolves later peer payload"
    (.ok (.data (bytesOf "usable") false) : Except DriverError ReadResult) laterRead)
  let openHooks2 ← liftIO LeanIn.Runtime.Hooks.new
  let openStop2 ← lane4Stop
  let openCancelDone ← liftIO (IO.mkRef (none : Option (Except DriverError StreamHandle)))
  let openCancelTask ← spawnAsync do
    let r ← captureDriver
      (ConnectionHandle.openStream? pair.client .bidi openHooks2 clock openStop2 none)
    liftIO (openCancelDone.set (some r))
  requestTurnAndBarrier "LDIR4 open? cancel park" pair.client
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let laterOpenObs ← liftIO (ConnectionHandle.observation pair.client)
  liftIO (ensureEq "LDIR4 later openStream? parks again (pending slot reusable)"
    (1 : Nat) laterOpenObs.pendingStreamOpens)
  lane4FireStop openStop2
  let _ ← awaitAsync openCancelTask
  let openCancelRes ← expectToken "LDIR4 cancelled open? resolution"
    (← liftIO openCancelDone.get)
  let afterOpenCancel ← liftIO (ConnectionHandle.observation pair.client)
  let openHooks2Pending ← liftIO (LeanIn.Runtime.pending openHooks2)
  liftIO (do
    expectErrorHandle "LDIR4 owner-lane direct openStream? resolves .error .cancelled on stop"
      .cancelled openCancelRes
    ensureEq "LDIR4 cancelled open? withdraws pending open inline"
      (0 : Nat) afterOpenCancel.pendingStreamOpens
    ensureEq "LDIR4 cancelled open? does not consume stream credit"
      (some (0 : Nat)) afterOpenCancel.peerStreamCreditBidi
    ensureEq "LDIR4 cancelled open? leaves no runtime hook registrations"
      (0 : Nat) openHooks2Pending)
  -- Direct close is idempotent and immediately reflected by published closed flag cross-lane.
  let closeRes ← captureDriver (StreamHandle.close streamC)
  let closedImmediately ← liftIO (StreamHandle.closed streamC)
  let closeAgain ← captureDriver (StreamHandle.close streamC)
  let workerClosedTask ← spawnOnLane e 1 (lane4WorkerClosed streamC pair.client)
  let (workerClosed, workerObsReadable, workerStatus) ← awaitLane workerClosedTask
  liftIO (do
    ensureEq "LDIR4 owner-lane direct close resolves .ok ()"
      (.ok () : Except DriverError Unit) closeRes
    ensure "LDIR4 direct close immediately publishes StreamHandle.closed true"
      closedImmediately
    ensureEq "LDIR4 owner-lane direct close is idempotent .ok ()"
      (.ok () : Except DriverError Unit) closeAgain
    ensure "LDIR4 published closed flag is readable from another lane" workerClosed
    ensure "LDIR4 observation remains readable from another lane" workerObsReadable
    ensureEq "LDIR4 connection remains established after local close"
      Quic.Connection.Engine.Status.established workerStatus)
  -- Cross-lane close and shutdown mailbox paths still complete with existing outcomes.
  let serverStream ← mustDriver "LDIR4 server opens peer stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let _ ← mustDriver "LDIR4 server reveals peer stream"
    (StreamHandle.write serverStream (bytesOf "p"))
  let _ ← mustDriver "LDIR4 server flushes peer stream"
    (StreamHandle.flush serverStream)
  let clientPeer ← mustDriver "LDIR4 client accepts peer stream"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (ensureEq "LDIR4 client accepts peer stream id"
    (StreamHandle.streamId serverStream) (StreamHandle.streamId clientPeer))
  let crossCloseTask ← spawnUnpinned e (captureE (StreamHandle.close clientPeer))
  let crossClose ← awaitLane crossCloseTask
  let peerClosedNow ← liftIO (StreamHandle.closed clientPeer)
  liftIO (do
    ensureEq "LDIR4 cross-lane close resolves .ok ()"
      (.ok () : Except DriverError Unit) crossClose
    ensure "LDIR4 cross-lane close publishes closed true" peerClosedNow)
  -- Credit-exhausted direct openStream? deadline and stop withdraw without consuming credit.
  let openHooks1 ← liftIO LeanIn.Runtime.Hooks.new
  let openStop1 ← lane4Stop
  let pendingOpenBaseline ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  let openNowBefore ← liftIO (LeanIn.Runtime.HarnessClock.now hc)
  let openTarget := openNowBefore + 100 * 1000000
  let openDeadlineDone ← liftIO
    (IO.mkRef (none : Option (Except DriverError StreamHandle)))
  let openDeadlineTask ← spawnOnLane e 0
    (lane4OpenDeadlineWorker pair.client openHooks1 clock openStop1 deadline
      openDeadlineDone)
  for _ in List.range 4 do
    requestTurnAndBarrier "LDIR4 open? park" pair.client
  for _ in List.range 8 do
    schedulerYield e
  lane4WaitDeadlineArmed "LDIR4 deadline open?" hc pair.client pendingOpenBaseline
  let parkedOpenObs ← liftIO (ConnectionHandle.observation pair.client)
  liftIO (ensureEq "LDIR4 direct openStream? parks one pending open under exhausted credit"
    (1 : Nat) parkedOpenObs.pendingStreamOpens)
  lane4AdvanceTo "LDIR4 deadline open?" hc openTarget
  let _ ← awaitLane openDeadlineTask
  let openDeadlineRes ← expectToken "LDIR4 deadline open? resolution"
    (← liftIO openDeadlineDone.get)
  let afterOpenDeadline ← liftIO (ConnectionHandle.observation pair.client)
  let openHooks1Pending ← liftIO (LeanIn.Runtime.pending openHooks1)
  liftIO (do
    expectErrorHandle "LDIR4 owner-lane direct openStream? resolves .error .deadline on expiry"
      .deadline openDeadlineRes
    ensureEq "LDIR4 deadline open? withdraws pending open inline"
      (0 : Nat) afterOpenDeadline.pendingStreamOpens
    ensureEq "LDIR4 deadline open? does not consume stream credit"
      (some (0 : Nat)) afterOpenDeadline.peerStreamCreditBidi
    ensureEq "LDIR4 deadline open? leaves no runtime hook registrations"
      (0 : Nat) openHooks1Pending)
  let crossShutdownTask ← spawnUnpinned e (captureE (ConnectionHandle.shutdown pair.client))
  let crossShutdown ← awaitLane crossShutdownTask
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "LDIR4 cross-lane client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) crossShutdown
    ensureEq "LDIR4 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "LDIR4 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "LDIR4 teardown leaves no harness timers" (0 : Nat) pending)

/-! ## LDIR5 — server queue path preserved, single registry, no-strand across planes -/

private def lane5Program (e : LeanIn.Runtime.Executor 256) : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let batchesRef ← liftIO (IO.mkRef ([] : List TurnBatch))
  let stageRef ← liftIO (IO.mkRef (0 : Nat))
  let handleRef ← liftIO (IO.mkRef (none : Option (Quic.StreamId × Quic.StreamType)))
  let hook : LiveTurnHook := fun ctx batch => do
    batchesRef.set ((← batchesRef.get) ++ [batch])
    if (← stageRef.get) == 1 then
      let ids ← TurnContext.streamIds ctx
      let mut seen : Option (Quic.StreamId × Quic.StreamType) := none
      for sid in ids do
        match ← TurnContext.streamHandle? ctx sid with
        | some handle =>
            seen := some (StreamHandle.streamId handle, StreamHandle.kind handle)
        | none => pure ()
      handleRef.set seen
      stageRef.set 2
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let baselineLen ← refLen batchesRef
  let clientHandle ← mustDriver "LDIR5 direct openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid := StreamHandle.streamId clientHandle
  mailboxBarrier pair.client
  let afterOpen ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR5 direct owner-lane openStream schedules a follow-up appWake live turn"
    ((afterOpen.drop baselineLen).any (fun batch => batch.wakes.contains .appWake)))
  let _ ← mustDriver "LDIR5 reveal client stream"
    (StreamHandle.write clientHandle (bytesOf "r"))
  let _ ← mustDriver "LDIR5 flush client stream" (StreamHandle.flush clientHandle)
  let serverHandle ← mustDriver "LDIR5 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LDIR5 server accepts client stream id" sid
    (StreamHandle.streamId serverHandle))
  let _ ← readAtLeast "LDIR5 server reads reveal" serverHandle 1 64
  -- Server-accepted handle queue path: peer bytes, FIN, reset, stopSending, close.
  let _ ← mustDriver "LDIR5 server writes queued payload"
    (StreamHandle.write serverHandle (bytesOf "srv"))
  let _ ← mustDriver "LDIR5 server flushes queued payload" (StreamHandle.flush serverHandle)
  let _ ← mustDriver "LDIR5 server finishes queued payload" (StreamHandle.finish serverHandle)
  let (clientBytes, clientFin) ← readUntilFin "LDIR5 client reads server payload"
    clientHandle 64
  let serverTurnObs ← liftIO (ConnectionHandle.turnObservation pair.serverConn)
  liftIO (do
    ensureEq "LDIR5 server-accepted queue path delivers exact bytes"
      (bytesOf "srv") clientBytes
    ensure "LDIR5 server-accepted queue path delivers FIN" clientFin
    ensureEq "LDIR5 server connection keeps default turn observation"
      (0 : Nat) serverTurnObs.liveHookInvocations)
  let serverPeer ← mustDriver "LDIR5 server opens peer stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let _ ← mustDriver "LDIR5 server reveals peer stream"
    (StreamHandle.write serverPeer (bytesOf "q"))
  let _ ← mustDriver "LDIR5 server flushes peer stream" (StreamHandle.flush serverPeer)
  let clientPeer ← mustDriver "LDIR5 client accepts peer stream"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (ensureEq "LDIR5 client accepted peer stream id"
    (StreamHandle.streamId serverPeer) (StreamHandle.streamId clientPeer))
  let _ ← readAtLeast "LDIR5 client reads peer reveal" clientPeer 1 64
  let _ ← mustDriver "LDIR5 server stopSending on peer stream"
    (StreamHandle.stopSending serverPeer 5)
  for _ in List.range 4 do
    mailboxBarrier pair.client
  let peerWrite ← captureDriver (StreamHandle.write clientPeer (bytesOf "x"))
  liftIO (ensureEq "LDIR5 server stopSending reaches client write as streamStopped 5"
    (.error (.streamStopped 5) : Except DriverError Unit) peerWrite)
  let _ ← mustDriver "LDIR5 server closes peer stream" (StreamHandle.close serverPeer)
  -- Single registry/no shadowing: hook streamHandle? shares state with public direct ops.
  let direct2 ← mustDriver "LDIR5 second direct openStream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid2 := StreamHandle.streamId direct2
  let _ ← mustDriver "LDIR5 reveal second stream"
    (StreamHandle.write direct2 (bytesOf "r"))
  let _ ← mustDriver "LDIR5 flush second stream" (StreamHandle.flush direct2)
  let server2 ← mustDriver "LDIR5 server accepts second stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LDIR5 second stream accepted id" sid2
    (StreamHandle.streamId server2))
  let _ ← readAtLeast "LDIR5 server reads second reveal" server2 1 64
  liftIO (stageRef.set 1)
  let beforeHookHandle ← refLen batchesRef
  requestTurnAndBarrier "LDIR5 hook streamHandle? turn" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO stageRef.get) == 2))
  let observedHandle ← expectToken "LDIR5 hook streamHandle? observation"
    (← liftIO handleRef.get)
  let hookBatches ← liftIO (batchesRef.get)
  liftIO (do
    ensureEq "LDIR5 hook streamHandle? reports a handle over a known sid"
      true (observedHandle.1 == sid2)
    ensureEq "LDIR5 hook streamHandle? reports bidi kind"
      Quic.StreamType.bidi observedHandle.2
    ensure "LDIR5 streamHandle? turn ran as a live turn"
      ((hookBatches.drop beforeHookHandle).length > 0))
  let _ ← mustDriver "LDIR5 public buffered write after hook handle"
    (StreamHandle.write direct2 (bytesOf "shadow"))
  let beforeShadow ← refLen batchesRef
  let _ ← mustDriver "LDIR5 public direct flush after hook handle"
    (StreamHandle.flush direct2)
  mailboxBarrier pair.client
  let shadowBatches ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR5 public direct flush schedules appWake turn"
    ((shadowBatches.drop beforeShadow).any (fun batch => batch.wakes.contains .appWake)))
  let _ ← mustDriver "LDIR5 public finish after hook handle" (StreamHandle.finish direct2)
  let (shadowBytes, shadowFin) ← readUntilFin "LDIR5 server reads shadow payload"
    server2 64
  liftIO (do
    ensureEq "LDIR5 single registry delivers exact public bytes with no shadowing"
      (bytesOf "shadow") shadowBytes
    ensure "LDIR5 single registry delivers FIN once" shadowFin)
  -- Owner-lane direct ops plus cross-lane lifecycle command and wrong-lane refusal.
  let waitWorker ← spawnUnpinned e (captureE (ConnectionHandle.waitEstablished pair.client))
  let wrongWorker ← spawnOnLane e 1
    (captureE (StreamHandle.write direct2 (bytesOf "bad")))
  let wrongRes ← awaitLane wrongWorker
  liftIO (ensureEq "LDIR5 wrong-lane client data op remains .wrongLane"
    (.error .wrongLane : Except DriverError Unit) wrongRes)
  let waitRes ← awaitLane waitWorker
  liftIO (ensureEq "LDIR5 cross-lane lifecycle command resolves .ok ()"
    (.ok () : Except DriverError Unit) waitRes)
  let beforeFinalFlush ← refLen batchesRef
  let _ ← mustDriver "LDIR5 direct flush final stream" (StreamHandle.flush clientHandle)
  let _ ← mustDriver "LDIR5 direct finish final stream" (StreamHandle.finish clientHandle)
  mailboxBarrier pair.client
  let finalBatches ← liftIO (batchesRef.get)
  liftIO (ensure "LDIR5 final direct flush queues follow-up appWake without stranding"
    ((finalBatches.drop beforeFinalFlush).any (fun batch => batch.wakes.contains .appWake)))
  -- Cross-lane shutdown plus server teardown leaves no harness timers.
  let crossShutdownTask ← spawnUnpinned e (captureE (ConnectionHandle.shutdown pair.client))
  let crossShutdown ← awaitLane crossShutdownTask
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq "LDIR5 cross-lane client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) crossShutdown
    ensureEq "LDIR5 server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq "LDIR5 server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq "LDIR5 teardown leaves no harness timers" (0 : Nat) pending)

def group : CheckGroup :=
  { name := "contract/drv-lane1"
    cases := []
    ioCases :=
      [ checkIO "LDIR1 direct same-lane vs queued/cross-lane equivalence, typed errors, and direct scheduling"
          (runScenarioWithExecutor "LDIR1" lane1Program),
        checkIO "LDIR2 immediate direct resolution vs parked waits and no stranded direct writes"
          (runScenarioWithExecutor "LDIR2" lane2Program),
        checkIO "LDIR3 hook/direct/cross-lane ordering and hook-consumed data not waking parked reads"
          (runScenarioWithExecutor "LDIR3" lane3Program),
        checkIO "LDIR4 direct read?/openStream? cancellation, published closed flag, and clean teardown"
          (runScenarioWithExecutor "LDIR4" lane4Program),
        checkIO "LDIR5 server queue path preserved, single registry, and no-strand across both planes"
          (runScenarioWithExecutor "LDIR5" lane5Program) ] }

end Lane
end Contracts
end QuicDriverCheck
