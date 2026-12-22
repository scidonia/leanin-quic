import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# LIVOP — live TurnContext stream operations, ownership, terminals, registry bridge

Behavior of the public `QuicDriver` S3 live stream operations over real loopback UDP and
TLS 1.3: `open`/`acceptStream` with `MAX_STREAMS` deferral and the single owner-lane stream
registry bridge, partial `write` with suffix resubmission and empty/fin semantics, all-or-nothing
owned-chunk `writeOwned` with immutability and deferral causes, owned-copy `takeData` with
exactly-once terminal precedence and per-turn byte budget, `flush`/`finish`/`reset`/
`stopSending` semantics with snapshot coherence, and hook-before-parked-read ordering.
-/

namespace QuicDriverCheck
namespace Contracts
namespace LiveOps

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def bytesOfBA (text : String) : ByteArray := text.toUTF8

private def byteArrayText (bytes : ByteArray) : String :=
  "[" ++ String.intercalate "," (bytes.toList.map (fun b => toString b.toNat)) ++ "]"

private def ensureByteArrayEq (label : String) (expected observed : ByteArray) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {byteArrayText expected}, observed {byteArrayText observed}")

private def streamOpSummary {α : Type} [Repr α] : StreamOp α → String
  | .ok value => s!".ok {reprStr value}"
  | .deferred cause => s!".deferred {reprStr cause}"
  | .refused error => s!".refused {reprStr error}"

private def expectWriteOk (label : String) (accepted : Nat) (finApplied : Bool)
    (result : StreamOp WriteAccepted) : IO Unit := do
  match result with
  | .ok value =>
      if value.accepted == accepted && value.finApplied == finApplied then
        pure ()
      else
        throw (IO.userError
          s!"{label}: expected accepted={accepted} finApplied={finApplied}, observed {streamOpSummary result}")
  | _ =>
      throw (IO.userError
        s!"{label}: expected accepted={accepted} finApplied={finApplied}, observed {streamOpSummary result}")

private def expectDeferred {α : Type} [Repr α] (label : String) (expected : OpDeferCause)
    (result : StreamOp α) : IO Unit := do
  match result with
  | .deferred cause =>
      if cause == expected then pure ()
      else throw (IO.userError
        s!"{label}: expected .deferred {reprStr expected}, observed {streamOpSummary result}")
  | _ =>
      throw (IO.userError
        s!"{label}: expected .deferred {reprStr expected}, observed {streamOpSummary result}")

private def expectRefused {α : Type} [Repr α] (label : String) (expected : DriverError)
    (result : StreamOp α) : IO Unit := do
  match result with
  | .refused error =>
      if error == expected then pure ()
      else throw (IO.userError
        s!"{label}: expected .refused {reprStr expected}, observed {streamOpSummary result}")
  | _ =>
      throw (IO.userError
        s!"{label}: expected .refused {reprStr expected}, observed {streamOpSummary result}")

private def expectStreamOpEq {α : Type} [BEq α] [Repr α] (label : String)
    (expected observed : StreamOp α) : IO Unit := do
  let same :=
    match expected, observed with
    | .ok a, .ok b => a == b
    | .deferred a, .deferred b => a == b
    | .refused a, .refused b => a == b
    | _, _ => false
  if same then pure ()
  else throw (IO.userError
    s!"{label}: expected {streamOpSummary expected}, observed {streamOpSummary observed}")

private def expectOpenOk (label : String) (result : StreamOp Quic.StreamId) :
    IOAsync Quic.StreamId := do
  match result with
  | .ok sid => pure sid
  | _ =>
      throw (.userError
        s!"{label}: expected .ok stream id, observed {reprStr result}")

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

private def expectTakeDataEq (label : String) (expected observed : TakeDataResult) : IO Unit := do
  let same :=
    match expected, observed with
    | .data eb ef, .data ob ofl => eb == ob && ef == ofl
    | .fin, .fin => true
    | .reset ec, .reset oc => ec == oc
    | .stopped ec, .stopped oc => ec == oc
    | .closed ec, .closed oc => ec == oc
    | .empty, .empty => true
    | _, _ => false
  if same then pure ()
  else throw (IO.userError
    s!"{label}: expected {reprStr expected}, observed {reprStr observed}")

private def expectToken {α : Type} (label : String) (value : Option α) : IOAsync α := do
  match value with
  | some found => pure found
  | none => throw (.userError s!"{label}: expected some, observed none")

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def spawnDriver {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error (Except DriverError α))) :=
  spawnAsync (captureDriver action)

private def awaitSpawned {α : Type}
    (task : LeanIn.Task.Task (Except IO.Error (Except DriverError α))) :
    IOAsync (Except DriverError α) := do
  match ← awaitAsync task with
  | .ok value => pure (.ok value)
  | .error error => pure (.error error)

private def mailboxBarrier (client : ConnectionHandle) : IOAsync Unit := do
  let _ ← captureDriver (ConnectionHandle.waitEstablished client)
  pure ()

private def serverBarrier (serverConn : ConnectionHandle) : IOAsync Unit := do
  let _ ← captureDriver (ConnectionHandle.waitEstablished serverConn)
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

private def snapshotOf (ctx : TurnContext) (sid : Quic.StreamId) :
    IO (Option StreamSnapshot) :=
  TurnContext.streamSnapshot? ctx sid

/-! ## LIVOP1 — open/acceptStream, MAX_STREAMS deferral, single registry and streamHandle?
bridge with public flush/finish/read -/

private def livop1Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let openResultRef ← liftIO (IO.mkRef (none : Option (StreamOp Quic.StreamId)))
  let sid1Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let idsRef ← liftIO (IO.mkRef ([] : List Quic.StreamId))
  let handle1Ref ← liftIO (IO.mkRef (none : Option StreamHandle))
  let handle1ObsRef ← liftIO
    (IO.mkRef (none : Option (Bool × Option Quic.StreamId × Option Quic.StreamType)))
  let secondOpenRef ← liftIO (IO.mkRef (none : Option (StreamOp Quic.StreamId)))
  let acceptEmptyRef ← liftIO (IO.mkRef (none : Option (StreamOp Quic.StreamId)))
  let peerInfoRef ← liftIO (IO.mkRef (none : Option (Quic.StreamId × Quic.StreamType)))
  let peerHandleObsRef ← liftIO
    (IO.mkRef (none : Option (Bool × Option Quic.StreamId × Option Quic.StreamType)))
  let shadowSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let shadowHandleObsRef ← liftIO (IO.mkRef (none : Option Bool))
  let hook : LiveTurnHook := fun ctx batch => do
    let stage ← stageRef.get
    if stage == 0 then
      stageRef.set 1
      let opened ← TurnContext.open ctx .bidi
      openResultRef.set (some opened)
      match opened with
      | .ok sid =>
          sid1Ref.set (some sid)
          let ids ← TurnContext.streamIds ctx
          idsRef.set ids
          let h? ← TurnContext.streamHandle? ctx sid
          handle1Ref.set h?
          match h? with
          | some h =>
              handle1ObsRef.set (some
                (StreamHandle.streamId h == sid && StreamHandle.kind h == .bidi,
                  some (StreamHandle.streamId h), some (StreamHandle.kind h)))
          | none => handle1ObsRef.set (some (false, none, none))
          let second ← TurnContext.open ctx .bidi
          secondOpenRef.set (some second)
      | _ => pure ()
      let accepted ← TurnContext.acceptStream ctx
      acceptEmptyRef.set (some accepted)
    else if stage == 1 then
      let openedEvent := batch.events.find? fun event =>
        match event with
        | .streamOpened _ _ => true
        | _ => false
      match openedEvent with
      | some (.streamOpened psid pkind) =>
          if (← peerInfoRef.get).isNone then
            let h? ← TurnContext.streamHandle? ctx psid
            peerInfoRef.set (some (psid, pkind))
            match h? with
            | some h =>
                peerHandleObsRef.set (some
                  (StreamHandle.streamId h == psid && StreamHandle.kind h == pkind,
                    some (StreamHandle.streamId h), some (StreamHandle.kind h)))
            | none => peerHandleObsRef.set (some (false, none, none))
      | _ => pure ()
    else if stage == 2 then
      stageRef.set 3
      match ← shadowSidRef.get with
      | some psid =>
          let h? ← TurnContext.streamHandle? ctx psid
          shadowHandleObsRef.set (some
            (match h? with
              | some h => StreamHandle.streamId h == psid && StreamHandle.kind h == .bidi
              | none => false))
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePairFull hc files 2000 65536 65536 1 16384
    { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  liftIO (stageRef.set 0)
  requestTurnAndBarrier "LIVOP1 initial" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO openResultRef.get).isSome))
  let openResult ← expectToken "LIVOP1 open result"
    (← liftIO openResultRef.get)
  let sid1 ← expectOpenOk "LIVOP1 TurnContext.open .bidi" openResult
  let ids ← liftIO idsRef.get
  let handle1Obs? ← liftIO handle1ObsRef.get
  let handle1? ← liftIO handle1Ref.get
  let secondOpen ← expectToken "LIVOP1 second open result"
    (← liftIO secondOpenRef.get)
  let acceptEmpty ← expectToken "LIVOP1 empty accept result"
    (← liftIO acceptEmptyRef.get)
  liftIO (do
    ensureEq "LIVOP1 hook-opened stream has client-bidi class bits"
      (Quic.StreamId.classBits .client .bidi) (sid1.value % 4)
    ensureEq "LIVOP1 hook-opened stream is bidirectional"
      Quic.StreamType.bidi (Quic.StreamId.kind sid1)
    ensure "LIVOP1 streamIds contains the hook-opened stream" (ids.contains sid1)
    expectStreamOpEq "LIVOP1 second open defers .streamLimit"
      (.deferred .streamLimit) secondOpen
    expectStreamOpEq "LIVOP1 empty peer accept queue refuses invalidConfiguration"
      (.refused (.invalidConfiguration "no peer stream available to accept"))
      acceptEmpty
    match handle1Obs? with
    | some (good, some hid, some hkind) =>
        ensure "LIVOP1 streamHandle? returns a handle matching sid and bidi kind"
          (good && hid == sid1 && hkind == .bidi)
    | _ => throw (IO.userError "LIVOP1 streamHandle? did not return a matching handle"))
  let handle1 ← expectToken "LIVOP1 captured hook-opened handle" handle1?
  let serverPeer ← mustDriver "LIVOP1 server open peer stream"
    (ConnectionHandle.openStream pair.serverConn .bidi)
  let serverPeerSid := StreamHandle.streamId serverPeer
  let _ ← mustDriver "LIVOP1 server write peer payload"
    (StreamHandle.write serverPeer (bytesOf "livop1-peer"))
  let _ ← mustDriver "LIVOP1 server flush peer payload"
    (StreamHandle.flush serverPeer)
  let _ ← mustDriver "LIVOP1 server finish peer payload"
    (StreamHandle.finish serverPeer)
  let _ ← awaitCondition 40 (mailboxBarrier pair.client) (do
    pure ((← liftIO peerInfoRef.get).isSome))
  let peerInfo ← expectToken "LIVOP1 peer streamOpened observation"
    (← liftIO peerInfoRef.get)
  let peerHandleObs? ← liftIO peerHandleObsRef.get
  liftIO (do
    ensureEq "LIVOP1 peer streamOpened reports the server stream id"
      serverPeerSid peerInfo.1
    ensureEq "LIVOP1 peer streamOpened reports bidi" Quic.StreamType.bidi peerInfo.2
    match peerHandleObs? with
    | some (good, some hid, some hkind) =>
        ensure "LIVOP1 streamHandle? for peer stream matches id and kind"
          (good && hid == serverPeerSid && hkind == .bidi)
    | _ => throw (IO.userError "LIVOP1 streamHandle? for peer stream missing"))
  let acceptedPeer ← mustDriver "LIVOP1 client accept peer stream"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (do
    ensureEq "LIVOP1 public acceptStream returns the peer stream id"
      serverPeerSid (StreamHandle.streamId acceptedPeer)
    ensureEq "LIVOP1 public acceptStream returns bidi"
      Quic.StreamType.bidi (StreamHandle.kind acceptedPeer))
  let (peerRead, peerFin) ← readUntilFin "LIVOP1 client read peer" acceptedPeer 64
  liftIO (do
    ensureEq "LIVOP1 public read returns the exact peer payload"
      (bytesOf "livop1-peer") peerRead
    ensure "LIVOP1 public read observes FIN" peerFin)
  let publicPayload := bytesOf "livop1-from-public"
  let _ ← mustDriver "LIVOP1 public write on hook-opened stream"
    (StreamHandle.write handle1 publicPayload)
  let _ ← mustDriver "LIVOP1 public flush on hook-opened stream"
    (StreamHandle.flush handle1)
  let _ ← mustDriver "LIVOP1 public finish on hook-opened stream"
    (StreamHandle.finish handle1)
  let serverAccepted ← mustDriver "LIVOP1 server accept hook-opened stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP1 server accepts the hook-opened stream id"
    sid1 (StreamHandle.streamId serverAccepted))
  let (hookOpenedRead, hookOpenedFin) ←
    readUntilFin "LIVOP1 server read hook-opened" serverAccepted 64
  liftIO (do
    ensureEq "LIVOP1 single registry delivers public write bytes on hook-opened stream"
      publicPayload hookOpenedRead
    ensure "LIVOP1 single registry delivers public FIN on hook-opened stream" hookOpenedFin)
  shutdownPair "LIVOP1 hook" hc pair.client pair.serverConn pair.server
  -- Separate pair: a public openStream sid bridged through hook streamHandle? keeps one local.
  let pairB ← establishLivePairFull hc files 2000 65536 65536 1 16384
    { liveHook := some hook }
  settleEstablished pairB.client pairB.serverConn
  let pub2 ← mustDriver "LIVOP1 public open for registry bridge"
    (ConnectionHandle.openStream pairB.client .bidi)
  let pub2Sid := StreamHandle.streamId pub2
  let _ ← mustDriver "LIVOP1 public buffer before hook streamHandle?"
    (StreamHandle.write pub2 (bytesOf "shadow"))
  liftIO (shadowSidRef.set (some pub2Sid))
  liftIO (stageRef.set 2)
  requestTurnAndBarrier "LIVOP1 shadow" pairB.client
  let shadowObs? ← liftIO shadowHandleObsRef.get
  let _ ← mustDriver "LIVOP1 public flush after hook streamHandle?"
    (StreamHandle.flush pub2)
  let serverShadow ← mustDriver "LIVOP1 server accept shadow"
    (ConnectionHandle.acceptStream pairB.serverConn)
  liftIO (ensureEq "LIVOP1 server accepts the publicly opened stream id"
    pub2Sid (StreamHandle.streamId serverShadow))
  let shadowRead ← readAtLeast "LIVOP1 server read shadow" serverShadow 6 64
  liftIO (do
    match shadowObs? with
    | some true => pure ()
    | _ => throw (IO.userError
      "LIVOP1 hook streamHandle? on publicly opened sid did not resolve the same id/kind")
    ensureEq "LIVOP1 single registry public flush delivers buffered bytes after hook bridge"
      (bytesOf "shadow") (shadowRead.take 6))
  shutdownPair "LIVOP1" hc pairB.client pairB.serverConn pairB.server

/-! ## LIVOP2 — partial write with suffix resubmission, full/partial/empty fin, budget -/

private def livop2Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let payloadText := "0123456789AB"
  let payloadBytes := bytesOfBA payloadText
  let suffixText := "89AB"
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let write1Ref ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let deferRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let snap1Ref ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let suffixResRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let suffixSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let write1DoneRef ← liftIO (IO.mkRef false)
  let mutationRef ← liftIO (IO.mkRef false)
  let fullResRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let fullSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let emptyFalseRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let emptyTrueRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let emptySnapFalseRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let emptySnapTrueRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let sid1Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sid2Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sid3Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let hook : LiveTurnHook := fun ctx _batch => do
    let stage ← stageRef.get
    if stage == 0 then
      stageRef.set 1
      let opened ← TurnContext.open ctx .bidi
      match opened with
      | .ok sid1 =>
          sid1Ref.set (some sid1)
          let payload := payloadBytes
          let first ← TurnContext.write ctx sid1 payload true
          write1Ref.set (some first)
          let snap ← snapshotOf ctx sid1
          snap1Ref.set snap
          let mutated := payload.set! 0 (UInt8.ofNat 0x21)
          if mutated.toList.head? == some (UInt8.ofNat 0x21) then
            mutationRef.set true
          let second ← TurnContext.write ctx sid1 (bytesOfBA "zz") false
          deferRef.set (some second)
          write1DoneRef.set true
      | _ =>
          let fallback : Quic.StreamId := ⟨0, by decide⟩
          let first ← TurnContext.write ctx fallback payloadBytes true
          write1Ref.set (some first)
          let second ← TurnContext.write ctx fallback (bytesOfBA "zz") false
          deferRef.set (some second)
    else if stage == 1 then
      match ← sid1Ref.get with
      | some sid1 =>
          let res ← TurnContext.write ctx sid1 (bytesOfBA suffixText) true
          match res with
          | .ok value =>
              suffixResRef.set (some res)
              suffixSnapRef.set (← snapshotOf ctx sid1)
              stageRef.set 2
          | .deferred _ =>
              suffixResRef.set (none)
          | _ =>
              suffixResRef.set (some res)
              stageRef.set 2
      | none => pure ()
    else if stage == 2 then
      stageRef.set 3
      let opened ← TurnContext.open ctx .bidi
      match opened with
      | .ok sid2 =>
          sid2Ref.set (some sid2)
          let res ← TurnContext.write ctx sid2 (bytesOfBA "FULL") true
          fullResRef.set (some res)
          fullSnapRef.set (← snapshotOf ctx sid2)
      | _ => pure ()
    else if stage == 3 then
      stageRef.set 4
      let opened ← TurnContext.open ctx .bidi
      match opened with
      | .ok sid3 =>
          sid3Ref.set (some sid3)
          let emptyFalse ← TurnContext.write ctx sid3 (ByteArray.mk #[]) false
          emptyFalseRef.set (some emptyFalse)
          emptySnapFalseRef.set (← snapshotOf ctx sid3)
          let emptyTrue ← TurnContext.write ctx sid3 (ByteArray.mk #[]) true
          emptyTrueRef.set (some emptyTrue)
          emptySnapTrueRef.set (← snapshotOf ctx sid3)
      | _ => pure ()
    pure (.ok ())
  let pair ← establishLivePairFull hc files 2000 65536 8 8 16384
    { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  liftIO (stageRef.set 0)
  requestTurnAndBarrier "LIVOP2 first write" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO write1Ref.get).isSome))
  let firstRes ← expectToken "LIVOP2 first write result" (← liftIO write1Ref.get)
  liftIO (expectWriteOk "LIVOP2 partial write accepts 8 of 12 without FIN"
    8 false firstRes)
  let deferRes ← expectToken "LIVOP2 zero-credit write result" (← liftIO deferRef.get)
  liftIO (expectDeferred "LIVOP2 zero stream credit defers streamFlowControl"
    .streamFlowControl deferRes)
  let snap1 ← expectToken "LIVOP2 first write snapshot" (← liftIO snap1Ref.get)
  liftIO (do
    ensure "LIVOP2 snapshot after partial write is unfinished with no local buffer"
      (!snap1.finished && snap1.sendBuffered == 0 && snap1.writeCapacity == 0))
  let sid1 ← expectToken "LIVOP2 stream id" (← liftIO sid1Ref.get)
  let server1 ← mustDriver "LIVOP2 server accept partial stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let firstChunk ← readAtLeast "LIVOP2 server read prefix" server1 8 64
  liftIO (ensureEq "LIVOP2 peer receives the exact accepted prefix"
    (bytesOf "01234567") (firstChunk.take 8))
  let mut suffixDone := false
  let mut attempts := 0
  while !suffixDone && attempts < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP2 suffix" pair.client
    let suffixValue ← liftIO suffixResRef.get
    suffixDone := suffixValue.isSome
    attempts := attempts + 1
  let suffixRes ← expectToken "LIVOP2 suffix write result"
    (← liftIO suffixResRef.get)
  liftIO (expectWriteOk "LIVOP2 suffix write accepts remaining 4 with FIN"
    4 true suffixRes)
  let suffixSnap ← expectToken "LIVOP2 suffix snapshot"
    (← liftIO suffixSnapRef.get)
  liftIO (ensure "LIVOP2 snapshot after full write and FIN is finished"
    (suffixSnap.finished && suffixSnap.sendBuffered == 0))
  let (restBytes, restFin) ← readUntilFin "LIVOP2 server read suffix" server1 64
  liftIO (do
    ensureEq "LIVOP2 peer receives the exact unaccepted suffix"
      (bytesOf suffixText) restBytes
    ensure "LIVOP2 peer observes exactly one FIN on the suffix" restFin
    ensureEq "LIVOP2 reconstructed payload equals the original once"
      (bytesOf payloadText) (firstChunk.take 8 ++ restBytes)
    ensure "LIVOP2 caller input reuse after partial write did not alter delivered bytes"
      (← mutationRef.get))
  requestTurnAndBarrier "LIVOP2 full write" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO fullResRef.get).isSome))
  let fullRes ← expectToken "LIVOP2 full write result" (← liftIO fullResRef.get)
  liftIO (expectWriteOk "LIVOP2 full write with FIN accepts all bytes"
    4 true fullRes)
  let fullSnap ← expectToken "LIVOP2 full write snapshot"
    (← liftIO fullSnapRef.get)
  liftIO (ensure "LIVOP2 full write snapshot is finished"
    (fullSnap.finished && fullSnap.sendBuffered == 0))
  let sid2 ← expectToken "LIVOP2 full stream id" (← liftIO sid2Ref.get)
  let server2 ← mustDriver "LIVOP2 server accept full stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP2 server accepts full-write stream id" sid2
    (StreamHandle.streamId server2))
  let (fullBytes, fullFinObs) ← readUntilFin "LIVOP2 server read full" server2 64
  liftIO (do
    ensureEq "LIVOP2 peer reads exact full-write payload" (bytesOf "FULL") fullBytes
    ensure "LIVOP2 peer observes FIN on full write" fullFinObs)
  requestTurnAndBarrier "LIVOP2 empty writes" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO emptyTrueRef.get).isSome))
  let emptyFalse ← expectToken "LIVOP2 empty write fin=false result"
    (← liftIO emptyFalseRef.get)
  let emptyTrue ← expectToken "LIVOP2 empty write fin=true result"
    (← liftIO emptyTrueRef.get)
  let emptySnapFalse ← expectToken "LIVOP2 empty fin=false snapshot"
    (← liftIO emptySnapFalseRef.get)
  let emptySnapTrue ← expectToken "LIVOP2 empty fin=true snapshot"
    (← liftIO emptySnapTrueRef.get)
  liftIO (do
    expectStreamOpEq "LIVOP2 empty write fin=false accepts zero without FIN"
      (.ok { accepted := 0, finApplied := false } : StreamOp WriteAccepted)
      emptyFalse
    expectStreamOpEq "LIVOP2 empty write fin=true accepts zero with FIN"
      (.ok { accepted := 0, finApplied := true } : StreamOp WriteAccepted)
      emptyTrue
    ensure "LIVOP2 empty write fin=false leaves snapshot unfinished"
      (!emptySnapFalse.finished)
    ensure "LIVOP2 empty write fin=true marks snapshot finished"
      emptySnapTrue.finished)
  let sid3 ← expectToken "LIVOP2 empty stream id" (← liftIO sid3Ref.get)
  let server3 ← mustDriver "LIVOP2 server accept empty-fin stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP2 server accepts empty-fin stream id" sid3
    (StreamHandle.streamId server3))
  let (emptyRead, emptyFinObs) ← readUntilFin "LIVOP2 server read empty-fin" server3 64
  liftIO (do
    ensureEq "LIVOP2 empty write with FIN delivers no bytes" (bytesOf "") emptyRead
    ensure "LIVOP2 empty write with FIN delivers one FIN" emptyFinObs)
  shutdownPair "LIVOP2" hc pair.client pair.serverConn pair.server
  -- Separate pair with a small per-turn write budget to observe .turnBudget.
  let budgetStageRef ← liftIO (IO.mkRef (999 : Nat))
  let budgetFirstRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let budgetDeferRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let budgetSuffixRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let budgetSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let budgetHook : LiveTurnHook := fun ctx _batch => do
    let stage ← budgetStageRef.get
    if stage == 0 then
      budgetStageRef.set 1
      match ← TurnContext.open ctx .bidi with
      | .ok sid =>
          budgetSidRef.set (some sid)
          let first ← TurnContext.write ctx sid (bytesOfBA "12345678") true
          budgetFirstRef.set (some first)
          let second ← TurnContext.write ctx sid (bytesOfBA "ab") true
          budgetDeferRef.set (some second)
      | _ => pure ()
    else if stage == 1 then
      match ← budgetSidRef.get with
      | some sid =>
          let res ← TurnContext.write ctx sid (bytesOfBA "5678") true
          budgetSuffixRef.set (some res)
          budgetStageRef.set 2
      | none => pure ()
    pure (.ok ())
  let budgetPair ← establishLivePairFull hc files 2000 65536 8 4 16384
    { liveHook := some budgetHook,
      turnConfig := { maxWriteBytesPerTurn := 4 } }
  settleEstablished budgetPair.client budgetPair.serverConn
  liftIO (budgetStageRef.set 0)
  requestTurnAndBarrier "LIVOP2 budget" budgetPair.client
  let _ ← awaitCondition 16 (mailboxBarrier budgetPair.client) (do
    pure ((← liftIO budgetDeferRef.get).isSome))
  let budgetFirst ← expectToken "LIVOP2 budget first write"
    (← liftIO budgetFirstRef.get)
  let budgetDefer ← expectToken "LIVOP2 budget deferred write"
    (← liftIO budgetDeferRef.get)
  liftIO (do
    expectWriteOk "LIVOP2 per-turn write budget accepts 4 of 8 without FIN"
      4 false budgetFirst
    expectDeferred "LIVOP2 exhausted per-turn write budget defers turnBudget"
      .turnBudget budgetDefer)
  requestTurnAndBarrier "LIVOP2 budget suffix" budgetPair.client
  let _ ← awaitCondition 16 (mailboxBarrier budgetPair.client) (do
    pure ((← liftIO budgetSuffixRef.get).isSome))
  let budgetSuffix ← expectToken "LIVOP2 budget suffix write"
    (← liftIO budgetSuffixRef.get)
  liftIO (expectWriteOk "LIVOP2 budget suffix resubmission accepts remaining 4 with FIN"
    4 true budgetSuffix)
  let budgetSid ← expectToken "LIVOP2 budget stream id" (← liftIO budgetSidRef.get)
  let budgetServer ← mustDriver "LIVOP2 budget server accept"
    (ConnectionHandle.acceptStream budgetPair.serverConn)
  liftIO (ensureEq "LIVOP2 budget server accepts stream id" budgetSid
    (StreamHandle.streamId budgetServer))
  let (budgetBytes, budgetFinObs) ←
    readUntilFin "LIVOP2 budget server read" budgetServer 64
  liftIO (do
    ensureEq "LIVOP2 budget peer reconstructs exact 8-byte payload"
      (bytesOf "12345678") budgetBytes
    ensure "LIVOP2 budget peer observes FIN" budgetFinObs)
  shutdownPair "LIVOP2 budget" hc budgetPair.client budgetPair.serverConn budgetPair.server

/-! ## LIVOP3 — writeOwned chunks, ownership/immutability, all-or-nothing deferral -/

private def livop3Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  -- Pair A: accepted chunks and empty-chunk/fin semantics.
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let acceptedRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let acceptedSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let chunksIntactRef ← liftIO (IO.mkRef false)
  let sid1Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let emptyFalseRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let emptyTrueRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let emptySnapBeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let emptySnapAfterRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let sid2Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let hook : LiveTurnHook := fun ctx _batch => do
    let stage ← stageRef.get
    if stage == 0 then
      stageRef.set 1
      match ← TurnContext.open ctx .bidi with
      | .ok sid1 =>
          sid1Ref.set (some sid1)
          let chunks : Array ByteArray :=
            #[bytesOfBA "ab", ByteArray.mk #[], bytesOfBA "cde", bytesOfBA "f"]
          let snapshotExpected : Array ByteArray := chunks
          let res ← TurnContext.writeOwned ctx sid1 chunks true
          acceptedRef.set (some res)
          acceptedSnapRef.set (← snapshotOf ctx sid1)
          let intact :=
            snapshotExpected.size == chunks.size &&
              (List.range chunks.size).all (fun i =>
                match snapshotExpected[i]?, chunks[i]? with
                | some before, some after => before == after
                | _, _ => false)
          chunksIntactRef.set intact
      | _ =>
          let chunks : Array ByteArray :=
            #[bytesOfBA "ab", ByteArray.mk #[], bytesOfBA "cde", bytesOfBA "f"]
          let res ← TurnContext.writeOwned ctx ⟨0, by decide⟩ chunks true
          acceptedRef.set (some res)
    else if stage == 1 then
      stageRef.set 2
      match ← TurnContext.open ctx .bidi with
      | .ok sid2 =>
          sid2Ref.set (some sid2)
          let emptyFalse ← TurnContext.writeOwned ctx sid2 #[ByteArray.mk #[], ByteArray.mk #[]] false
          emptyFalseRef.set (some emptyFalse)
          emptySnapBeforeRef.set (← snapshotOf ctx sid2)
          let emptyTrue ← TurnContext.writeOwned ctx sid2 #[ByteArray.mk #[]] true
          emptyTrueRef.set (some emptyTrue)
          emptySnapAfterRef.set (← snapshotOf ctx sid2)
      | _ => pure ()
    pure (.ok ())
  let pairA ← establishLivePairFull hc files 2000 65536 64 8 16384
    { liveHook := some hook }
  settleEstablished pairA.client pairA.serverConn
  liftIO (stageRef.set 0)
  requestTurnAndBarrier "LIVOP3 chunks" pairA.client
  let _ ← awaitCondition 16 (mailboxBarrier pairA.client) (do
    pure ((← liftIO acceptedRef.get).isSome))
  let acceptedRes ← expectToken "LIVOP3 writeOwned result"
    (← liftIO acceptedRef.get)
  liftIO (expectWriteOk "LIVOP3 writeOwned accepts whole non-empty chunks total 6 with FIN"
    6 true acceptedRes)
  let acceptedSnap ← expectToken "LIVOP3 writeOwned snapshot"
    (← liftIO acceptedSnapRef.get)
  liftIO (do
    ensure "LIVOP3 accepted chunks leave no residual local buffer and mark finished"
      (acceptedSnap.sendBuffered == 0 && acceptedSnap.finished)
    ensure "LIVOP3 driver did not mutate caller-held chunks"
      (← chunksIntactRef.get))
  let sid1 ← expectToken "LIVOP3 stream id" (← liftIO sid1Ref.get)
  let server1 ← mustDriver "LIVOP3 server accept chunks"
    (ConnectionHandle.acceptStream pairA.serverConn)
  liftIO (ensureEq "LIVOP3 server accepts hook-opened stream id" sid1
    (StreamHandle.streamId server1))
  let (chunkBytes, chunkFin) ← readUntilFin "LIVOP3 server read chunks" server1 64
  liftIO (do
    ensureEq "LIVOP3 peer reads exact concatenated chunks with empty chunk skipped"
      (bytesOf "abcdef") chunkBytes
    ensure "LIVOP3 peer observes one FIN for writeOwned" chunkFin)
  requestTurnAndBarrier "LIVOP3 empty" pairA.client
  let _ ← awaitCondition 16 (mailboxBarrier pairA.client) (do
    pure ((← liftIO emptyTrueRef.get).isSome))
  let emptyFalse ← expectToken "LIVOP3 empty writeOwned fin=false"
    (← liftIO emptyFalseRef.get)
  let emptyTrue ← expectToken "LIVOP3 empty writeOwned fin=true"
    (← liftIO emptyTrueRef.get)
  let emptySnapBefore ← expectToken "LIVOP3 empty snapshot before fin"
    (← liftIO emptySnapBeforeRef.get)
  let emptySnapAfter ← expectToken "LIVOP3 empty snapshot after fin"
    (← liftIO emptySnapAfterRef.get)
  liftIO (do
    expectStreamOpEq "LIVOP3 empty chunks fin=false returns accepted 0 no FIN"
      (.ok { accepted := 0, finApplied := false } : StreamOp WriteAccepted)
      emptyFalse
    expectStreamOpEq "LIVOP3 empty chunks fin=true returns accepted 0 with FIN"
      (.ok { accepted := 0, finApplied := true } : StreamOp WriteAccepted)
      emptyTrue
    ensure "LIVOP3 empty fin=false leaves snapshot unfinished"
      (!emptySnapBefore.finished)
    ensure "LIVOP3 empty fin=true marks snapshot finished"
      emptySnapAfter.finished)
  let sid2 ← expectToken "LIVOP3 empty stream id" (← liftIO sid2Ref.get)
  let server2 ← mustDriver "LIVOP3 server accept empty-fin"
    (ConnectionHandle.acceptStream pairA.serverConn)
  liftIO (ensureEq "LIVOP3 server accepts empty-fin stream id" sid2
    (StreamHandle.streamId server2))
  let (emptyBytes, emptyFinObs) ← readUntilFin "LIVOP3 server read empty-fin" server2 64
  liftIO (do
    ensureEq "LIVOP3 empty+fin delivers no bytes" (bytesOf "") emptyBytes
    ensure "LIVOP3 empty+fin delivers one FIN" emptyFinObs)
  shutdownPair "LIVOP3 A" hc pairA.client pairA.serverConn pairA.server
  -- Pair B: send-buffer bound refusal consumes nothing.
  let limitStageRef ← liftIO (IO.mkRef (999 : Nat))
  let limitRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let limitSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let limitIntactRef ← liftIO (IO.mkRef false)
  let limitOkRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let limitSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let limitHook : LiveTurnHook := fun ctx _batch => do
    let stage ← limitStageRef.get
    if stage == 0 then
      limitStageRef.set 1
      match ← TurnContext.open ctx .bidi with
      | .ok sid =>
          limitSidRef.set (some sid)
          let chunks : Array ByteArray := #[bytesOfBA "ab", bytesOfBA "cde"]
          let res ← TurnContext.writeOwned ctx sid chunks false
          limitRef.set (some res)
          limitSnapRef.set (← snapshotOf ctx sid)
          limitIntactRef.set (chunks[0]!.size == 2 && chunks[1]!.size == 3)
          let okRes ← TurnContext.writeOwned ctx sid #[bytesOfBA "ok"] true
          limitOkRef.set (some okRes)
      | _ => pure ()
    pure (.ok ())
  let pairB ← establishLivePairFull hc files 2000 65536 64 4 4
    { liveHook := some limitHook }
  settleEstablished pairB.client pairB.serverConn
  liftIO (limitStageRef.set 0)
  requestTurnAndBarrier "LIVOP3 limit" pairB.client
  let _ ← awaitCondition 16 (mailboxBarrier pairB.client) (do
    pure ((← liftIO limitRef.get).isSome))
  let limitRes ← expectToken "LIVOP3 limit result" (← liftIO limitRef.get)
  let limitSnap ← expectToken "LIVOP3 limit snapshot" (← liftIO limitSnapRef.get)
  let limitOk ← expectToken "LIVOP3 post-limit result" (← liftIO limitOkRef.get)
  liftIO (do
    expectRefused "LIVOP3 chunk total above send-buffer bound refuses sendBufferLimitExceeded"
      .sendBufferLimitExceeded limitRes
    ensure "LIVOP3 refused writeOwned leaves no local buffer and retained chunks"
      (limitSnap.sendBuffered == 0 && (← limitIntactRef.get))
    expectWriteOk "LIVOP3 writeOwned after refusal accepts only new chunks" 2 true limitOk)
  let limitSid ← expectToken "LIVOP3 limit stream id" (← liftIO limitSidRef.get)
  let limitServer ← mustDriver "LIVOP3 limit server accept"
    (ConnectionHandle.acceptStream pairB.serverConn)
  liftIO (ensureEq "LIVOP3 limit server accepts stream id" limitSid
    (StreamHandle.streamId limitServer))
  let (limitBytes, limitFinObs) ←
    readUntilFin "LIVOP3 limit server read" limitServer 64
  liftIO (do
    ensureEq "LIVOP3 refused chunks contributed no wire bytes" (bytesOf "ok") limitBytes
    ensure "LIVOP3 post-refusal write delivers FIN" limitFinObs)
  shutdownPair "LIVOP3 B" hc pairB.client pairB.serverConn pairB.server
  -- Pair C: stream-credit deferral consumes nothing and is all-or-nothing.
  let scStageRef ← liftIO (IO.mkRef (999 : Nat))
  let scDeferRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let scDeferSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let scRetainRef ← liftIO (IO.mkRef false)
  let scSmallRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let scSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let scHook : LiveTurnHook := fun ctx _batch => do
    let stage ← scStageRef.get
    if stage == 0 then
      scStageRef.set 1
      match ← TurnContext.open ctx .bidi with
      | .ok sid =>
          scSidRef.set (some sid)
          let chunks : Array ByteArray := #[bytesOfBA "abc", bytesOfBA "de"]
          let res ← TurnContext.writeOwned ctx sid chunks false
          scDeferRef.set (some res)
          scDeferSnapRef.set (← snapshotOf ctx sid)
          scRetainRef.set (chunks[0]!.size == 3 && chunks[1]!.size == 2)
          let small ← TurnContext.writeOwned ctx sid #[bytesOfBA "abc", bytesOfBA "d"] false
          scSmallRef.set (some small)
      | _ => pure ()
    pure (.ok ())
  let pairC ← establishLivePairFull hc files 2000 65536 4 4 16384
    { liveHook := some scHook }
  settleEstablished pairC.client pairC.serverConn
  liftIO (scStageRef.set 0)
  requestTurnAndBarrier "LIVOP3 stream credit" pairC.client
  let _ ← awaitCondition 16 (mailboxBarrier pairC.client) (do
    pure ((← liftIO scDeferRef.get).isSome))
  let scDefer ← expectToken "LIVOP3 sc defer" (← liftIO scDeferRef.get)
  let scSnap ← expectToken "LIVOP3 sc snapshot" (← liftIO scDeferSnapRef.get)
  let scSmall ← expectToken "LIVOP3 sc small" (← liftIO scSmallRef.get)
  liftIO (do
    expectDeferred "LIVOP3 chunks above stream credit defer streamFlowControl"
      .streamFlowControl scDefer
    ensure "LIVOP3 stream-credit deferral consumes no chunk or buffer"
      (scSnap.sendBuffered == 0 && (← scRetainRef.get))
    expectWriteOk "LIVOP3 smaller all-or-nothing chunks fit stream credit"
      4 false scSmall)
  let scSid ← expectToken "LIVOP3 sc stream id" (← liftIO scSidRef.get)
  let scServer ← mustDriver "LIVOP3 sc server accept"
    (ConnectionHandle.acceptStream pairC.serverConn)
  liftIO (ensureEq "LIVOP3 sc server accepts stream id" scSid
    (StreamHandle.streamId scServer))
  let scRead ← readAtLeast "LIVOP3 sc server read" scServer 4 64
  liftIO (ensureEq "LIVOP3 deferred chunks sent no bytes before later accepted chunks"
    (bytesOf "abcd") (scRead.take 4))
  shutdownPair "LIVOP3 C" hc pairC.client pairC.serverConn pairC.server
  -- Pair D: per-turn budget deferral with same-chunk resubmission.
  let tbStageRef ← liftIO (IO.mkRef (999 : Nat))
  let tbStartRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let tbDeferRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let tbRetainRef ← liftIO (IO.mkRef false)
  let tbResubmitRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let tbSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let tbHook : LiveTurnHook := fun ctx _batch => do
    let stage ← tbStageRef.get
    if stage == 0 then
      tbStageRef.set 1
      match ← TurnContext.open ctx .bidi with
      | .ok sid =>
          tbSidRef.set (some sid)
          let start ← TurnContext.write ctx sid (bytesOfBA "x") false
          tbStartRef.set (some start)
          let chunks : Array ByteArray := #[bytesOfBA "ab", bytesOfBA "c"]
          let deferred ← TurnContext.writeOwned ctx sid chunks true
          tbDeferRef.set (some deferred)
          tbRetainRef.set (chunks[0]!.size == 2 && chunks[1]!.size == 1)
      | _ => pure ()
    else if stage == 1 then
      match ← tbSidRef.get with
      | some sid =>
          let chunks : Array ByteArray := #[bytesOfBA "ab", bytesOfBA "c"]
          let res ← TurnContext.writeOwned ctx sid chunks true
          tbResubmitRef.set (some res)
          tbStageRef.set 2
      | none => pure ()
    pure (.ok ())
  let pairD ← establishLivePairFull hc files 2000 65536 64 4 16384
    { liveHook := some tbHook,
      turnConfig := { maxWriteBytesPerTurn := 3 } }
  settleEstablished pairD.client pairD.serverConn
  liftIO (tbStageRef.set 0)
  requestTurnAndBarrier "LIVOP3 turn budget" pairD.client
  let _ ← awaitCondition 16 (mailboxBarrier pairD.client) (do
    pure ((← liftIO tbDeferRef.get).isSome))
  let tbStart ← expectToken "LIVOP3 tb start" (← liftIO tbStartRef.get)
  let tbDefer ← expectToken "LIVOP3 tb defer" (← liftIO tbDeferRef.get)
  liftIO (do
    expectWriteOk "LIVOP3 budget consumed one byte before writeOwned" 1 false tbStart
    expectDeferred "LIVOP3 writeOwned exceeding remaining per-turn budget defers turnBudget"
      .turnBudget tbDefer
    ensure "LIVOP3 budget deferral retains caller chunks"
      (← tbRetainRef.get))
  requestTurnAndBarrier "LIVOP3 resubmit" pairD.client
  let _ ← awaitCondition 16 (mailboxBarrier pairD.client) (do
    pure ((← liftIO tbResubmitRef.get).isSome))
  let tbResubmit ← expectToken "LIVOP3 tb resubmit" (← liftIO tbResubmitRef.get)
  liftIO (expectWriteOk "LIVOP3 same chunks resubmit after budget reset with FIN"
    3 true tbResubmit)
  let tbSid ← expectToken "LIVOP3 tb stream id" (← liftIO tbSidRef.get)
  let tbServer ← mustDriver "LIVOP3 tb server accept"
    (ConnectionHandle.acceptStream pairD.serverConn)
  liftIO (ensureEq "LIVOP3 tb server accepts stream id" tbSid
    (StreamHandle.streamId tbServer))
  let (tbBytes, tbFinObs) ← readUntilFin "LIVOP3 tb server read" tbServer 64
  liftIO (do
    ensureEq "LIVOP3 budget resubmission delivers exact bytes once"
      (bytesOf "xabc") tbBytes
    ensure "LIVOP3 budget resubmission delivers FIN" tbFinObs)
  shutdownPair "LIVOP3 D" hc pairD.client pairD.serverConn pairD.server

/-! ## LIVOP4 — takeData owned copy, exactly-once terminals/precedence, budgets -/

private def livop4Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let sARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let maxZeroRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let maxZeroBeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let maxZeroAfterRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let prefixRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let prefixBeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let prefixAfterRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let finDataRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let finDataSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let afterFinRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let sDRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let stopFirstRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let stopSecondRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let stopSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let stopWriteRef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let stopFinishRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let stopResetRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let stopResponseRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let stopAfterResponseRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let stopResponseSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let stopStopRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let stopSnapAfterStopRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let sERef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let resetRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let afterResetRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let resetSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let sFRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let dataSeenRef ← liftIO (IO.mkRef false)
  let closeRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let afterCloseRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let closeSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let sGRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let bareFinRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let afterBareFinRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let bareFinSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    let stage ← stageRef.get
    if stage == 10 then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some before =>
              if before.recvAvailable > 0 then
                let res ← TurnContext.takeData ctx sid 0
                maxZeroRef.set (some res)
                maxZeroBeforeRef.set (some before)
                maxZeroAfterRef.set (← snapshotOf ctx sid)
                stageRef.set 11
          | none => pure ()
      | none => pure ()
    else if stage == 11 then
      match ← sARef.get with
      | some sid =>
          let before? ← snapshotOf ctx sid
          let res ← TurnContext.takeData ctx sid 2
          prefixRef.set (some res)
          prefixBeforeRef.set before?
          prefixAfterRef.set (← snapshotOf ctx sid)
          stageRef.set 12
      | none => pure ()
    else if stage == 12 then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.finReceived then
                let res ← TurnContext.takeData ctx sid 64
                finDataRef.set (some res)
                finDataSnapRef.set (← snapshotOf ctx sid)
                stageRef.set 13
          | none => pure ()
      | none => pure ()
    else if stage == 13 then
      match ← sARef.get with
      | some sid =>
          let res ← TurnContext.takeData ctx sid 64
          afterFinRef.set (some res)
          stageRef.set 14
      | none => pure ()
    else if stage == 20 then
      match ← sDRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.stopSendingReceived == some 7 && snap.finReceived then
                let first ← TurnContext.takeData ctx sid 64
                let second ← TurnContext.takeData ctx sid 64
                stopFirstRef.set (some first)
                stopSecondRef.set (some second)
                stopSnapRef.set (some snap)
                stopWriteRef.set (some (← TurnContext.write ctx sid (bytesOfBA "x") false))
                stopFinishRef.set (some (← TurnContext.finish ctx sid))
                stopResetRef.set (some (← TurnContext.reset ctx sid 5))
                let stopResult ← TurnContext.stopSending ctx sid 6
                let afterStopSnap ← snapshotOf ctx sid
                stopStopRef.set (some stopResult)
                stopSnapAfterStopRef.set afterStopSnap
                stageRef.set 22
          | none => pure ()
      | none => pure ()
    else if stage == 30 then
      match ← sERef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.resetReceived == some 9 then
                let first ← TurnContext.takeData ctx sid 8
                let second ← TurnContext.takeData ctx sid 8
                resetRef.set (some first)
                afterResetRef.set (some second)
                resetSnapRef.set (← snapshotOf ctx sid)
                stageRef.set 31
          | none => pure ()
      | none => pure ()
    else if stage == 40 then
      match ← sFRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.recvAvailable > 0 then
                dataSeenRef.set true
          | none => pure ()
      | none => pure ()
    else if stage == 41 then
      match ← sFRef.get with
      | some sid =>
          let first ← TurnContext.takeData ctx sid 8
          let second ← TurnContext.takeData ctx sid 8
          closeRef.set (some first)
          afterCloseRef.set (some second)
          closeSnapRef.set (← snapshotOf ctx sid)
          stageRef.set 42
      | none => pure ()
    else if stage == 50 then
      match ← sGRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.finReceived && snap.recvAvailable == 0 then
                let first ← TurnContext.takeData ctx sid 8
                let second ← TurnContext.takeData ctx sid 8
                bareFinRef.set (some first)
                afterBareFinRef.set (some second)
                bareFinSnapRef.set (← snapshotOf ctx sid)
                stageRef.set 51
          | none => pure ()
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePairFull hc files 2000 65536 65536 8 16384
    { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  liftIO (stageRef.set 10)
  let pubA ← mustDriver "LIVOP4 open sA" (ConnectionHandle.openStream pair.client .bidi)
  let sA := StreamHandle.streamId pubA
  liftIO (sARef.set (some sA))
  let _ ← mustDriver "LIVOP4 reveal sA" (StreamHandle.write pubA (bytesOf "r"))
  let _ ← mustDriver "LIVOP4 reveal flush sA" (StreamHandle.flush pubA)
  let srvA ← mustDriver "LIVOP4 server accept sA" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP4 server accepts sA" sA (StreamHandle.streamId srvA))
  let _ ← mustDriver "LIVOP4 peer write 8 bytes"
    (StreamHandle.write srvA (bytesOf "abcdefgh"))
  let _ ← mustDriver "LIVOP4 peer flush 8 bytes" (StreamHandle.flush srvA)
  let _ ← awaitCondition 40 (mailboxBarrier pair.client) (do
    pure ((← liftIO maxZeroRef.get).isSome))
  let maxZero ← expectToken "LIVOP4 maxBytes=0 result" (← liftIO maxZeroRef.get)
  let maxZeroBefore ← expectToken "LIVOP4 maxBytes=0 before snapshot"
    (← liftIO maxZeroBeforeRef.get)
  let maxZeroAfter ← expectToken "LIVOP4 maxBytes=0 after snapshot"
    (← liftIO maxZeroAfterRef.get)
  liftIO (do
    expectTakeDataEq "LIVOP4 maxBytes=0 returns .empty on pending non-FIN data"
      .empty maxZero
    ensure "LIVOP4 maxBytes=0 consumes nothing and leaves recvAvailable unchanged"
      (maxZeroBefore.recvAvailable > 0
        && maxZeroAfter.recvAvailable == maxZeroBefore.recvAvailable))
  requestTurnAndBarrier "LIVOP4 prefix" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO prefixRef.get).isSome))
  let prefixRes ← expectToken "LIVOP4 prefix result" (← liftIO prefixRef.get)
  let prefixBefore ← expectToken "LIVOP4 prefix before snapshot"
    (← liftIO prefixBeforeRef.get)
  let prefixAfter ← expectToken "LIVOP4 prefix after snapshot"
    (← liftIO prefixAfterRef.get)
  liftIO (do
    expectTakeDataData "LIVOP4 bounded takeData returns owned prefix without FIN"
      "ab" false prefixRes
    ensure "LIVOP4 takeData decreases recvAvailable by consumed length"
      (prefixAfter.recvAvailable + 2 == prefixBefore.recvAvailable)
    -- Mutating the returned owned copy must not affect the live snapshot.
    match prefixRes with
    | .data bytes _ =>
        let mutated := bytes.set! 0 (UInt8.ofNat 0xFF)
        ensure "LIVOP4 returned takeData bytes are mutable copies"
          (mutated.toList.head? == some (UInt8.ofNat 0xFF))
        ensure "LIVOP4 mutating returned bytes leaves the live snapshot unchanged"
          (prefixAfter.recvAvailable + 2 == prefixBefore.recvAvailable)
    | _ => pure ())
  let _ ← mustDriver "LIVOP4 peer finish sA" (StreamHandle.finish srvA)
  let mut finDone := false
  let mut attempts := 0
  while !finDone && attempts < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP4 fin data" pair.client
    let finValue ← liftIO finDataRef.get
    finDone := finValue.isSome
    attempts := attempts + 1
  let finRes ← expectToken "LIVOP4 data+fin result" (← liftIO finDataRef.get)
  let finSnap ← expectToken "LIVOP4 data+fin snapshot" (← liftIO finDataSnapRef.get)
  liftIO (do
    expectTakeDataData "LIVOP4 remaining data with FIN returns .data bytes true"
      "cdefgh" true finRes
    ensure "LIVOP4 snapshot after data+fin keeps terminal visible with no recv bytes"
      (finSnap.finReceived && finSnap.finDelivered && finSnap.recvAvailable == 0))
  requestTurnAndBarrier "LIVOP4 after fin" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO afterFinRef.get).isSome))
  let afterFin ← expectToken "LIVOP4 post-terminal result" (← liftIO afterFinRef.get)
  liftIO (expectTakeDataEq "LIVOP4 call after FIN terminal returns .empty" .empty afterFin)
  -- (d) Peer STOP_SENDING terminal.
  let pubD ← mustDriver "LIVOP4 open sD" (ConnectionHandle.openStream pair.client .bidi)
  let sD := StreamHandle.streamId pubD
  liftIO (sDRef.set (some sD))
  let _ ← mustDriver "LIVOP4 reveal sD" (StreamHandle.write pubD (bytesOf "r"))
  let _ ← mustDriver "LIVOP4 reveal flush sD" (StreamHandle.flush pubD)
  let srvD ← mustDriver "LIVOP4 server accept sD" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP4 server accepts sD" sD (StreamHandle.streamId srvD))
  let _ ← mustDriver "LIVOP4 server write response sD" (StreamHandle.write srvD (bytesOf "reply"))
  let _ ← mustDriver "LIVOP4 server flush response sD" (StreamHandle.flush srvD)
  let _ ← mustDriver "LIVOP4 server finish response sD" (StreamHandle.finish srvD)
  liftIO (stageRef.set 20)
  let _ ← mustDriver "LIVOP4 server stopSending sD" (StreamHandle.stopSending srvD 7)
  let mut stopDone := false
  let mut sa := 0
  while !stopDone && sa < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP4 stop" pair.client
    let stopValue ← liftIO stopResetRef.get
    stopDone := stopValue.isSome
    sa := sa + 1
  let stopFirst ← expectToken "LIVOP4 stopped first takeData" (← liftIO stopFirstRef.get)
  let stopSecond ← expectToken "LIVOP4 stopped second takeData" (← liftIO stopSecondRef.get)
  let stopSnap ← expectToken "LIVOP4 stopped snapshot" (← liftIO stopSnapRef.get)
  let stopWriteSome ← liftIO stopWriteRef.get
  let stopFinishSome ← liftIO stopFinishRef.get
  let stopResetSome ← liftIO stopResetRef.get
  let stopStopSome ← liftIO stopStopRef.get
  let stopSnapAfterStop ← expectToken "LIVOP4 stopped after local stopSending snapshot"
    (← liftIO stopSnapAfterStopRef.get)
  let stopWrite := stopWriteSome.getD (.refused .handleClosed)
  let stopFinish := stopFinishSome.getD (.ok ())
  let stopReset := stopResetSome.getD (.ok ())
  let stopStop := stopStopSome.getD (.error .handleClosed)
  liftIO (do
    expectTakeDataData "LIVOP4 peer response data+FIN remains readable after STOP_SENDING"
      "reply" true stopFirst
    expectTakeDataEq "LIVOP4 takeData after response remains .empty (no .stopped terminal)"
      .empty stopSecond
    ensureEq "LIVOP4 snapshot exposes peer stopSendingReceived code 7"
      (some 7 : Option Nat) stopSnap.stopSendingReceived
    ensureEq "LIVOP4 peer STOP_SENDING alone leaves stopSendingSent none"
      (none : Option Nat) stopSnap.stopSendingSent
    ensure "LIVOP4 response snapshot records complete FIN delivery"
      (stopSnapAfterStop.finReceived && stopSnapAfterStop.finDelivered
        && stopSnapAfterStop.recvAvailable == 0 && !stopSnapAfterStop.closed)
    expectRefused "LIVOP4 write after STOP_SENDING refuses streamStopped 7"
      (.streamStopped 7) stopWrite
    ensureEq "LIVOP4 finish after STOP_SENDING refuses streamStopped 7"
      (.error (.streamStopped 7) : Except DriverError Unit) stopFinish
    ensureEq "LIVOP4 reset after STOP_SENDING refuses streamStopped 7"
      (.error (.streamStopped 7) : Except DriverError Unit) stopReset
    ensureEq "LIVOP4 local TurnContext.stopSending succeeds independently after peer STOP_SENDING"
      (.ok () : Except DriverError Unit) stopStop
    ensureEq "LIVOP4 snapshot separates local stopSendingSent 6 from peer stopSendingReceived 7"
      (some 6 : Option Nat) stopSnapAfterStop.stopSendingSent
    ensureEq "LIVOP4 snapshot retains peer stopSendingReceived 7 after local stopSending"
      (some 7 : Option Nat) stopSnapAfterStop.stopSendingReceived)
  -- (e) Peer RESET_STREAM over buffered data.
  let pubE ← mustDriver "LIVOP4 open sE" (ConnectionHandle.openStream pair.client .bidi)
  let sE := StreamHandle.streamId pubE
  liftIO (sERef.set (some sE))
  let _ ← mustDriver "LIVOP4 reveal sE" (StreamHandle.write pubE (bytesOf "r"))
  let _ ← mustDriver "LIVOP4 reveal flush sE" (StreamHandle.flush pubE)
  let srvE ← mustDriver "LIVOP4 server accept sE" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP4 server accepts sE" sE (StreamHandle.streamId srvE))
  liftIO (stageRef.set 30)
  let _ ← mustDriver "LIVOP4 server write sE" (StreamHandle.write srvE (bytesOf "zz"))
  let _ ← mustDriver "LIVOP4 server flush sE" (StreamHandle.flush srvE)
  mailboxBarrier pair.client
  mailboxBarrier pair.client
  let _ ← mustDriver "LIVOP4 server reset sE" (StreamHandle.reset srvE 9)
  let mut resetDone := false
  let mut ra := 0
  while !resetDone && ra < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP4 reset" pair.client
    let resetValue ← liftIO resetRef.get
    resetDone := resetValue.isSome
    ra := ra + 1
  let resetRes ← expectToken "LIVOP4 reset result" (← liftIO resetRef.get)
  let afterReset ← expectToken "LIVOP4 after reset result" (← liftIO afterResetRef.get)
  let resetSnap ← expectToken "LIVOP4 reset snapshot" (← liftIO resetSnapRef.get)
  liftIO (do
    expectTakeDataEq "LIVOP4 peer RESET_STREAM returns .reset 9 once"
      (.reset 9) resetRes
    expectTakeDataEq "LIVOP4 second takeData after RESET_STREAM returns .empty"
      .empty afterReset
    ensureEq "LIVOP4 snapshot exposes resetReceived code 9"
      (some 9 : Option Nat) resetSnap.resetReceived)
  -- (f) Local close precedence over buffered data.
  let pubF ← mustDriver "LIVOP4 open sF" (ConnectionHandle.openStream pair.client .bidi)
  let sF := StreamHandle.streamId pubF
  liftIO (sFRef.set (some sF))
  let _ ← mustDriver "LIVOP4 reveal sF" (StreamHandle.write pubF (bytesOf "r"))
  let _ ← mustDriver "LIVOP4 reveal flush sF" (StreamHandle.flush pubF)
  let srvF ← mustDriver "LIVOP4 server accept sF" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP4 server accepts sF" sF (StreamHandle.streamId srvF))
  liftIO (stageRef.set 40)
  let _ ← mustDriver "LIVOP4 server write sF" (StreamHandle.write srvF (bytesOf "qrst"))
  let _ ← mustDriver "LIVOP4 server flush sF" (StreamHandle.flush srvF)
  let mut seen := false
  let mut fa := 0
  while !seen && fa < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP4 data seen" pair.client
    seen ← liftIO dataSeenRef.get
    fa := fa + 1
  let seenNow ← liftIO dataSeenRef.get
  liftIO (ensure "LIVOP4 observe buffered data before local close" seenNow)
  let _ ← mustDriver "LIVOP4 local close sF" (StreamHandle.close pubF)
  liftIO (stageRef.set 41)
  requestTurnAndBarrier "LIVOP4 closed takeData" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO closeRef.get).isSome))
  let closeRes ← expectToken "LIVOP4 local close result" (← liftIO closeRef.get)
  let afterClose ← expectToken "LIVOP4 after close result" (← liftIO afterCloseRef.get)
  let closeSnap ← expectToken "LIVOP4 close snapshot" (← liftIO closeSnapRef.get)
  liftIO (do
    expectTakeDataEq "LIVOP4 local close with buffered data returns .closed .handleClosed once"
      (.closed .handleClosed) closeRes
    expectTakeDataEq "LIVOP4 second takeData after local close returns .empty"
      .empty afterClose
    ensure "LIVOP4 snapshot reports the stream closed" closeSnap.closed)
  -- (f continued) Bare FIN returns .fin once.
  let pubG ← mustDriver "LIVOP4 open sG" (ConnectionHandle.openStream pair.client .bidi)
  let sG := StreamHandle.streamId pubG
  liftIO (sGRef.set (some sG))
  let _ ← mustDriver "LIVOP4 reveal sG" (StreamHandle.write pubG (bytesOf "r"))
  let _ ← mustDriver "LIVOP4 reveal flush sG" (StreamHandle.flush pubG)
  let srvG ← mustDriver "LIVOP4 server accept sG" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP4 server accepts sG" sG (StreamHandle.streamId srvG))
  liftIO (stageRef.set 50)
  let _ ← mustDriver "LIVOP4 server finish sG" (StreamHandle.finish srvG)
  let mut bareDone := false
  let mut ga := 0
  while !bareDone && ga < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP4 bare fin" pair.client
    let bareValue ← liftIO bareFinRef.get
    bareDone := bareValue.isSome
    ga := ga + 1
  let bareFin ← expectToken "LIVOP4 bare fin result" (← liftIO bareFinRef.get)
  let afterBareFin ← expectToken "LIVOP4 after bare fin result"
    (← liftIO afterBareFinRef.get)
  let bareSnap ← expectToken "LIVOP4 bare fin snapshot" (← liftIO bareFinSnapRef.get)
  liftIO (do
    expectTakeDataEq "LIVOP4 bare FIN returns .fin" .fin bareFin
    expectTakeDataEq "LIVOP4 second takeData after bare FIN returns .empty"
      .empty afterBareFin
    ensure "LIVOP4 snapshot after bare FIN keeps FIN visible with zero recv bytes"
      (bareSnap.finReceived && bareSnap.finDelivered && bareSnap.recvAvailable == 0))
  shutdownPair "LIVOP4" hc pair.client pair.serverConn pair.server
  -- Pair B: per-turn maxDataBytesPerTurn budget = 4 with 8 peer bytes plus FIN.
  let budgetStageRef ← liftIO (IO.mkRef (999 : Nat))
  let budgetFirstRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let budgetFirstSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let budgetSecondRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let budgetSecondSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let budgetSidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let budgetHook : LiveTurnHook := fun ctx _batch => do
    let stage ← budgetStageRef.get
    if stage == 0 then
      match ← budgetSidRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.recvAvailable > 0 then
                let first ← TurnContext.takeData ctx sid 8
                budgetFirstRef.set (some first)
                budgetFirstSnapRef.set (← snapshotOf ctx sid)
                budgetStageRef.set 1
          | none => pure ()
      | none => pure ()
    else if stage == 1 then
      match ← budgetSidRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.finReceived then
                let second ← TurnContext.takeData ctx sid 8
                budgetSecondRef.set (some second)
                budgetSecondSnapRef.set (← snapshotOf ctx sid)
                budgetStageRef.set 2
          | none => pure ()
      | none => pure ()
    pure (.ok ())
  let budgetPair ← establishLivePairFull hc files 2000 65536 65536 4 16384
    { liveHook := some budgetHook,
      turnConfig := { maxDataBytesPerTurn := 4 } }
  settleEstablished budgetPair.client budgetPair.serverConn
  liftIO (budgetStageRef.set 0)
  let pubB ← mustDriver "LIVOP4 open sB" (ConnectionHandle.openStream budgetPair.client .bidi)
  let sB := StreamHandle.streamId pubB
  liftIO (budgetSidRef.set (some sB))
  let _ ← mustDriver "LIVOP4 reveal sB" (StreamHandle.write pubB (bytesOf "r"))
  let _ ← mustDriver "LIVOP4 reveal flush sB" (StreamHandle.flush pubB)
  let srvB ← mustDriver "LIVOP4 server accept sB"
    (ConnectionHandle.acceptStream budgetPair.serverConn)
  liftIO (ensureEq "LIVOP4 server accepts sB" sB (StreamHandle.streamId srvB))
  let _ ← mustDriver "LIVOP4 server write 8 budget bytes"
    (StreamHandle.write srvB (bytesOf "12345678"))
  let _ ← mustDriver "LIVOP4 server flush budget bytes" (StreamHandle.flush srvB)
  let _ ← mustDriver "LIVOP4 server finish budget stream" (StreamHandle.finish srvB)
  let _ ← awaitCondition 40 (mailboxBarrier budgetPair.client) (do
    pure ((← liftIO budgetFirstRef.get).isSome))
  let budgetFirst ← expectToken "LIVOP4 budget first takeData"
    (← liftIO budgetFirstRef.get)
  let budgetFirstSnap ← expectToken "LIVOP4 budget first snapshot"
    (← liftIO budgetFirstSnapRef.get)
  liftIO (do
    expectTakeDataData "LIVOP4 maxDataBytesPerTurn=4 caps first takeData to 4 bytes"
      "1234" false budgetFirst
    ensure "LIVOP4 first budget call leaves remaining bytes pending"
      (budgetFirstSnap.recvAvailable == 4))
  let mut budgetDone := false
  let mut ba := 0
  while !budgetDone && ba < 16 do
    mailboxBarrier budgetPair.client
    requestTurnAndBarrier "LIVOP4 budget second" budgetPair.client
    let budgetValue ← liftIO budgetSecondRef.get
    budgetDone := budgetValue.isSome
    ba := ba + 1
  let budgetSecond ← expectToken "LIVOP4 budget second takeData"
    (← liftIO budgetSecondRef.get)
  let budgetSecondSnap ← expectToken "LIVOP4 budget second snapshot"
    (← liftIO budgetSecondSnapRef.get)
  liftIO (do
    expectTakeDataData "LIVOP4 next turn returns remaining 4 bytes with FIN"
      "5678" true budgetSecond
    ensure "LIVOP4 second budget call consumes all remaining bytes"
      (budgetSecondSnap.recvAvailable == 0))
  shutdownPair "LIVOP4 budget" hc budgetPair.client budgetPair.serverConn budgetPair.server

/-! ## LIVOP5 — flush/finish/reset/stopSending semantics, partial flush, snapshots -/

private def livop5Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let payloadText := "0123456789AB"
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let s1Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let flush1Ref ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let flush1SnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let flush2Ref ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let flush2SnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let s2Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let finish1Ref ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let finish2Ref ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let finishSnap1Ref ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let finishSnap2Ref ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let s3Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let overflowRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let resetBufBeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let resetResRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let resetSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let s4Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let closedFlushRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let closedFinishRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let s5Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let stopResRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let stopSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let stopInvalidRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let stopSnapAfterInvalidRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    let stage ← stageRef.get
    if stage == 10 then
      match ← s1Ref.get with
      | some sid =>
          let res ← TurnContext.flush ctx sid
          flush1Ref.set (some res)
          flush1SnapRef.set (← snapshotOf ctx sid)
          stageRef.set 11
      | none => pure ()
    else if stage == 11 then
      match ← s1Ref.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.writeCapacity > 0 then
                let res ← TurnContext.flush ctx sid
                flush2Ref.set (some res)
                flush2SnapRef.set (← snapshotOf ctx sid)
                stageRef.set 12
          | none => pure ()
      | none => pure ()
    else if stage == 20 then
      stageRef.set 21
      match ← s2Ref.get with
      | some sid =>
          let res1 ← TurnContext.finish ctx sid
          finishSnap1Ref.set (← snapshotOf ctx sid)
          let res2 ← TurnContext.finish ctx sid
          finishSnap2Ref.set (← snapshotOf ctx sid)
          finish1Ref.set (some res1)
          finish2Ref.set (some res2)
      | none => pure ()
    else if stage == 30 then
      stageRef.set 31
      match ← s3Ref.get with
      | some sid =>
          let overflow ← TurnContext.reset ctx sid (1 <<< 64)
          overflowRef.set (some overflow)
          resetBufBeforeRef.set (← snapshotOf ctx sid)
          let res ← TurnContext.reset ctx sid 13
          resetResRef.set (some res)
          resetSnapRef.set (← snapshotOf ctx sid)
      | none => pure ()
    else if stage == 50 then
      stageRef.set 51
      match ← s5Ref.get with
      | some sid =>
          let res ← TurnContext.stopSending ctx sid 11
          stopResRef.set (some res)
          stopSnapRef.set (← snapshotOf ctx sid)
          let invalid ← TurnContext.stopSending ctx sid (1 <<< 64)
          stopInvalidRef.set (some invalid)
          stopSnapAfterInvalidRef.set (← snapshotOf ctx sid)
      | none => pure ()
    else if stage == 60 then
      stageRef.set 61
      match ← s5Ref.get with
      | some sid =>
          closedFlushRef.set (some (← TurnContext.flush ctx sid))
          closedFinishRef.set (some (← TurnContext.finish ctx sid))
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePairFull hc files 2000 65536 8 12 16384
    { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  liftIO (stageRef.set 10)
  -- 1. Partial flush with limited per-stream credit and remainder.
  let pub1 ← mustDriver "LIVOP5 open s1" (ConnectionHandle.openStream pair.client .bidi)
  let s1 := StreamHandle.streamId pub1
  liftIO (s1Ref.set (some s1))
  let _ ← mustDriver "LIVOP5 public buffer s1"
    (StreamHandle.write pub1 (bytesOf payloadText))
  requestTurnAndBarrier "LIVOP5 flush1" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO flush1Ref.get).isSome))
  let flush1 ← expectToken "LIVOP5 flush1 result" (← liftIO flush1Ref.get)
  let flush1Snap ← expectToken "LIVOP5 flush1 snapshot" (← liftIO flush1SnapRef.get)
  liftIO (do
    ensureEq "LIVOP5 TurnContext.flush drains within credit and resolves .ok ()"
      (.ok () : Except DriverError Unit) flush1
    ensureEq "LIVOP5 limited credit leaves the remainder buffered"
      (4 : Nat) flush1Snap.sendBuffered
    ensure "LIVOP5 remainder snapshot has zero write capacity exhausted by stream credit"
      (flush1Snap.writeCapacity == 0))
  let srv1 ← mustDriver "LIVOP5 server accept s1" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP5 server accepts s1" s1 (StreamHandle.streamId srv1))
  let prefixRead ← readAtLeast "LIVOP5 server read flushed prefix" srv1 8 64
  liftIO (ensureEq "LIVOP5 peer reads the accepted prefix"
    (bytesOf (payloadText.take 8).toString) (prefixRead.take 8))
  let mut flush2Done := false
  let mut fa := 0
  while !flush2Done && fa < 16 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP5 flush2" pair.client
    let flush2Value ← liftIO flush2Ref.get
    flush2Done := flush2Value.isSome
    fa := fa + 1
  let flush2 ← expectToken "LIVOP5 flush2 result" (← liftIO flush2Ref.get)
  let flush2Snap ← expectToken "LIVOP5 flush2 snapshot" (← liftIO flush2SnapRef.get)
  liftIO (do
    ensureEq "LIVOP5 second TurnContext.flush after credit replenishes resolves .ok ()"
      (.ok () : Except DriverError Unit) flush2
    ensureEq "LIVOP5 second flush drains the remainder to zero buffered bytes"
      (0 : Nat) flush2Snap.sendBuffered)
  let restRead ← readAtLeast "LIVOP5 server read flushed remainder" srv1 4 64
  liftIO (ensureEq "LIVOP5 peer reads the remaining suffix after second flush"
    (bytesOf (payloadText.drop 8).toString) (restRead.take 4))
  -- 2. Finish with buffered bytes is idempotent and delivers one FIN.
  let pub2 ← mustDriver "LIVOP5 open s2" (ConnectionHandle.openStream pair.client .bidi)
  let s2 := StreamHandle.streamId pub2
  liftIO (s2Ref.set (some s2))
  let _ ← mustDriver "LIVOP5 public buffer s2" (StreamHandle.write pub2 (bytesOf "fin"))
  liftIO (stageRef.set 20)
  requestTurnAndBarrier "LIVOP5 finish" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO finish2Ref.get).isSome))
  let finish1 ← expectToken "LIVOP5 finish1 result" (← liftIO finish1Ref.get)
  let finish2 ← expectToken "LIVOP5 finish2 result" (← liftIO finish2Ref.get)
  let finishSnap1 ← expectToken "LIVOP5 finish1 snapshot" (← liftIO finishSnap1Ref.get)
  let finishSnap2 ← expectToken "LIVOP5 finish2 snapshot" (← liftIO finishSnap2Ref.get)
  liftIO (do
    ensureEq "LIVOP5 finish with buffered bytes resolves .ok ()"
      (.ok () : Except DriverError Unit) finish1
    ensureEq "LIVOP5 repeated finish resolves .ok ()"
      (.ok () : Except DriverError Unit) finish2
    ensure "LIVOP5 finish snapshot marks finished and finSent with no buffered bytes"
      (finishSnap1.finished && finishSnap1.finSent && finishSnap1.sendBuffered == 0
        && finishSnap2.finished && finishSnap2.finSent))
  let srv2 ← mustDriver "LIVOP5 server accept s2" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP5 server accepts s2" s2 (StreamHandle.streamId srv2))
  let (finBytes, finObs) ← readUntilFin "LIVOP5 server read s2" srv2 64
  liftIO (do
    ensureEq "LIVOP5 peer reads exact buffered payload on finish" (bytesOf "fin") finBytes
    ensure "LIVOP5 peer observes one FIN on finish" finObs)
  -- 3. Reset overflow preserves buffer; valid reset discards buffer and peer sees reset.
  let pub3 ← mustDriver "LIVOP5 open s3" (ConnectionHandle.openStream pair.client .bidi)
  let s3 := StreamHandle.streamId pub3
  liftIO (s3Ref.set (some s3))
  let _ ← mustDriver "LIVOP5 reveal s3" (StreamHandle.write pub3 (bytesOf "r"))
  let _ ← mustDriver "LIVOP5 reveal flush s3" (StreamHandle.flush pub3)
  let srv3 ← mustDriver "LIVOP5 server accept s3" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP5 server accepts s3" s3 (StreamHandle.streamId srv3))
  let _ ← readAtLeast "LIVOP5 server read reveal s3" srv3 1 64
  let _ ← mustDriver "LIVOP5 public buffer s3" (StreamHandle.write pub3 (bytesOf "bulk"))
  liftIO (stageRef.set 30)
  requestTurnAndBarrier "LIVOP5 reset" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO resetResRef.get).isSome))
  let overflowRes ← expectToken "LIVOP5 reset overflow result"
    (← liftIO overflowRef.get)
  let resetBufBefore ← expectToken "LIVOP5 reset buffer-before snapshot"
    (← liftIO resetBufBeforeRef.get)
  let resetRes ← expectToken "LIVOP5 reset result" (← liftIO resetResRef.get)
  let resetSnap ← expectToken "LIVOP5 reset snapshot" (← liftIO resetSnapRef.get)
  liftIO (do
    ensureEq "LIVOP5 unrepresentable reset code refuses engine codec overflow"
      (.error (.engine (.codec .overflow)) : Except DriverError Unit) overflowRes
    ensureEq "LIVOP5 overflow reset preserves buffered bytes"
      (4 : Nat) resetBufBefore.sendBuffered
    ensureEq "LIVOP5 valid reset resolves .ok ()"
      (.ok () : Except DriverError Unit) resetRes
    ensureEq "LIVOP5 accepted reset discards locally buffered bytes"
      (0 : Nat) resetSnap.sendBuffered
    ensureEq "LIVOP5 snapshot records resetSent code 13"
      (some 13 : Option Nat) resetSnap.resetSent)
  let serverResetRead ← captureDriver (StreamHandle.read srv3 64)
  liftIO (ensureEq "LIVOP5 peer reads .reset 13 after TurnContext.reset"
    (.ok (.reset 13) : Except DriverError ReadResult) serverResetRead)
  -- 4. stopSending sends STOP_SENDING, records snapshot, leaves local buffer untouched.
  let pub5 ← mustDriver "LIVOP5 open s5" (ConnectionHandle.openStream pair.client .bidi)
  let s5 := StreamHandle.streamId pub5
  liftIO (s5Ref.set (some s5))
  let _ ← mustDriver "LIVOP5 reveal s5" (StreamHandle.write pub5 (bytesOf "r"))
  let _ ← mustDriver "LIVOP5 reveal flush s5" (StreamHandle.flush pub5)
  let srv5 ← mustDriver "LIVOP5 server accept s5" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP5 server accepts s5" s5 (StreamHandle.streamId srv5))
  let _ ← readAtLeast "LIVOP5 server read reveal s5" srv5 1 64
  let _ ← mustDriver "LIVOP5 public buffer s5" (StreamHandle.write pub5 (bytesOf "keep"))
  liftIO (stageRef.set 50)
  requestTurnAndBarrier "LIVOP5 stopSending" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO stopSnapAfterInvalidRef.get).isSome))
  let stopRes ← expectToken "LIVOP5 stopSending result" (← liftIO stopResRef.get)
  let stopSnap ← expectToken "LIVOP5 stopSending snapshot" (← liftIO stopSnapRef.get)
  let stopInvalid ← expectToken "LIVOP5 invalid stopSending result"
    (← liftIO stopInvalidRef.get)
  let stopSnapAfterInvalid ← expectToken "LIVOP5 invalid stopSending snapshot"
    (← liftIO stopSnapAfterInvalidRef.get)
  liftIO (do
    ensureEq "LIVOP5 stopSending resolves .ok ()"
      (.ok () : Except DriverError Unit) stopRes
    ensureEq "LIVOP5 snapshot records stopSendingSent code 11"
      (some 11 : Option Nat) stopSnap.stopSendingSent
    ensure "LIVOP5 stopSending leaves local buffer untouched and stream open"
      (stopSnap.sendBuffered == 4 && !stopSnap.closed)
    ensureEq "LIVOP5 unrepresentable stopSending code refuses codec overflow"
      (.error (.engine (.codec .overflow)) : Except DriverError Unit) stopInvalid
    ensureEq "LIVOP5 invalid stopSending preserves earlier stopSendingSent"
      (some 11 : Option Nat) stopSnapAfterInvalid.stopSendingSent)
  for _ in List.range 4 do
    serverBarrier pair.serverConn
  let serverWrite ← captureDriver (StreamHandle.write srv5 (bytesOf "x"))
  liftIO (ensureEq "LIVOP5 peer write after STOP_SENDING refuses streamStopped 11"
    (.error (.streamStopped 11) : Except DriverError Unit) serverWrite)
  -- 5. Locally closed stream refuses flush and finish with handleClosed.
  let _ ← mustDriver "LIVOP5 public close s5" (StreamHandle.close pub5)
  liftIO (stageRef.set 60)
  requestTurnAndBarrier "LIVOP5 closed" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO closedFinishRef.get).isSome))
  let closedFlush ← expectToken "LIVOP5 closed flush result"
    (← liftIO closedFlushRef.get)
  let closedFinish ← expectToken "LIVOP5 closed finish result"
    (← liftIO closedFinishRef.get)
  liftIO (do
    ensureEq "LIVOP5 flush on locally closed stream refuses handleClosed"
      (.error .handleClosed : Except DriverError Unit) closedFlush
    ensureEq "LIVOP5 finish on locally closed stream refuses handleClosed"
      (.error .handleClosed : Except DriverError Unit) closedFinish)
  shutdownPair "LIVOP5" hc pair.client pair.serverConn pair.server

/-! ## LIVOP6 — hook-consumed data does not wake parked reads; remaining data resolves -/

private def livop6Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let lane ← currentLane
  let payloadA := "hook-A"
  let payloadB := "read-B"
  let payloadC := "prefix-suffix"
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let sidARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let takeARef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let snapAfterARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let takeCheckRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let probeRef ← liftIO (IO.mkRef false)
  let sid2Ref ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let prefixRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapAfterPrefixRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    let stage ← stageRef.get
    if stage == 10 then
      match ← sidARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.recvAvailable >= payloadA.length then
                let res ← TurnContext.takeData ctx sid 64
                takeARef.set (some res)
                snapARef.set (some snap)
                snapAfterARef.set (← snapshotOf ctx sid)
                stageRef.set 11
              else if (← probeRef.get) && (← takeARef.get).isNone then
                let res ← TurnContext.takeData ctx sid 64
                takeARef.set (some res)
                snapARef.set (some snap)
                snapAfterARef.set (← snapshotOf ctx sid)
                stageRef.set 11
          | none => pure ()
      | none => pure ()
    else if stage == 11 then
      match ← sidARef.get with
      | some sid =>
          snapAfterARef.set (← snapshotOf ctx sid)
      | none => pure ()
    else if stage == 12 then
      match ← sidARef.get with
      | some sid =>
          let res ← TurnContext.takeData ctx sid 64
          takeCheckRef.set (some res)
          stageRef.set 13
      | none => pure ()
    else if stage == 20 then
      match ← sid2Ref.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.recvAvailable >= payloadC.length then
                let res ← TurnContext.takeData ctx sid 3
                prefixRef.set (some res)
                snapAfterPrefixRef.set (← snapshotOf ctx sid)
                stageRef.set 21
          | none => pure ()
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  liftIO (stageRef.set 10)
  let pubA ← mustDriver "LIVOP6 open sA" (ConnectionHandle.openStream pair.client .bidi)
  let sA := StreamHandle.streamId pubA
  liftIO (sidARef.set (some sA))
  let _ ← mustDriver "LIVOP6 reveal sA" (StreamHandle.write pubA (bytesOf "r"))
  let _ ← mustDriver "LIVOP6 reveal flush sA" (StreamHandle.flush pubA)
  let srvA ← mustDriver "LIVOP6 server accept sA" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP6 server accepts sA" sA (StreamHandle.streamId srvA))
  let readADone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readATask ← spawnAsync (do
    let res ← captureDriver (StreamHandle.read pubA 64)
    liftIO (readADone.set (some res)))
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let _ ← mustDriver "LIVOP6 server write payload A"
    (StreamHandle.write srvA (bytesOf payloadA))
  let _ ← mustDriver "LIVOP6 server flush payload A" (StreamHandle.flush srvA)
  let mut takeSeen := false
  let mut ta := 0
  while !takeSeen && ta < 16 do
    mailboxBarrier pair.client
    let takeValue ← liftIO takeARef.get
    takeSeen := takeValue.isSome
    ta := ta + 1
  if !takeSeen then
    liftIO (probeRef.set true)
    requestTurnAndBarrier "LIVOP6 probe" pair.client
    mailboxBarrier pair.client
  let takeA ← expectToken "LIVOP6 hook takeData A result" (← liftIO takeARef.get)
  liftIO (expectTakeDataData "LIVOP6 hook takeData consumes all of payload A"
    payloadA false takeA)
  let snapA ← expectToken "LIVOP6 snapshot before takeData A" (← liftIO snapARef.get)
  let snapAfterA ← expectToken "LIVOP6 snapshot after takeData A" (← liftIO snapAfterARef.get)
  liftIO (ensure "LIVOP6 hook takeData drains recvAvailable to zero"
    (snapA.recvAvailable >= payloadA.length
      && snapAfterA.recvAvailable == snapA.recvAvailable - payloadA.length))
  for _ in List.range 3 do
    mailboxBarrier pair.client
    requestTurnAndBarrier "LIVOP6 after A" pair.client
  let readAAfter ← liftIO readADone.get
  let snapAfterA2 ← expectToken "LIVOP6 snapshot on later turn" (← liftIO snapAfterARef.get)
  liftIO (do
    ensureEq "LIVOP6 hook-consumed payload A does not wake or deliver to parked read"
      (none : Option (Except DriverError ReadResult)) readAAfter
    ensureEq "LIVOP6 snapshot shows no remaining A bytes" (0 : Nat)
      snapAfterA2.recvAvailable)
  let _ ← mustDriver "LIVOP6 server write payload B"
    (StreamHandle.write srvA (bytesOf payloadB))
  let _ ← mustDriver "LIVOP6 server flush payload B" (StreamHandle.flush srvA)
  let _ ← mustDriver "LIVOP6 server finish sA" (StreamHandle.finish srvA)
  let _ ← awaitCondition 40 (mailboxBarrier pair.client) (do
    pure ((← liftIO readADone.get).isSome))
  let readARes ← expectToken "LIVOP6 parked read result" (← liftIO readADone.get)
  liftIO (match readARes with
    | .ok (.data bytes _) =>
        ensureEq "LIVOP6 parked read resolves with payload B only"
          (bytesOf payloadB) bytes
    | other =>
        throw (IO.userError
          s!"LIVOP6 parked read did not resolve .data payload B: observed {reprStr other}"))
  let _ ← awaitAsync readATask
  liftIO (stageRef.set 12)
  requestTurnAndBarrier "LIVOP6 check no A" pair.client
  let _ ← awaitCondition 16 (mailboxBarrier pair.client) (do
    pure ((← liftIO takeCheckRef.get).isSome))
  let takeCheck ← expectToken "LIVOP6 later takeData result" (← liftIO takeCheckRef.get)
  liftIO (expectTakeDataEq "LIVOP6 later hook takeData sees no payload A remaining"
    .empty takeCheck)
  -- Second case: hook consumes a prefix; parked read gets the remaining suffix.
  let pub2 ← mustDriver "LIVOP6 open s2" (ConnectionHandle.openStream pair.client .bidi)
  let s2 := StreamHandle.streamId pub2
  liftIO (sid2Ref.set (some s2))
  let _ ← mustDriver "LIVOP6 reveal s2" (StreamHandle.write pub2 (bytesOf "r"))
  let _ ← mustDriver "LIVOP6 reveal flush s2" (StreamHandle.flush pub2)
  let srv2 ← mustDriver "LIVOP6 server accept s2" (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "LIVOP6 server accepts s2" s2 (StreamHandle.streamId srv2))
  let read2Done ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let read2Task ← spawnAsync (do
    let res ← captureDriver (StreamHandle.read pub2 64)
    liftIO (read2Done.set (some res)))
  for _ in List.range 2 do
    mailboxBarrier pair.client
  liftIO (stageRef.set 20)
  let _ ← mustDriver "LIVOP6 server write payload C"
    (StreamHandle.write srv2 (bytesOf payloadC))
  let _ ← mustDriver "LIVOP6 server flush payload C" (StreamHandle.flush srv2)
  let _ ← awaitCondition 40 (mailboxBarrier pair.client) (do
    pure ((← liftIO prefixRef.get).isSome))
  let prefixRes ← expectToken "LIVOP6 hook prefix result" (← liftIO prefixRef.get)
  liftIO (expectTakeDataData "LIVOP6 hook consumes prefix of payload C before parked read"
    (payloadC.take 3).toString false prefixRes)
  let _ ← awaitCondition 40 (mailboxBarrier pair.client) (do
    pure ((← liftIO read2Done.get).isSome))
  let read2Res ← expectToken "LIVOP6 suffix parked read result" (← liftIO read2Done.get)
  liftIO (ensureEq "LIVOP6 parked read resolves with exactly the remaining suffix"
    (.ok (.data (bytesOf (payloadC.drop 3).toString) false) : Except DriverError ReadResult)
    read2Res)
  let _ ← awaitAsync read2Task
  let snapAfterPrefix ← expectToken "LIVOP6 prefix snapshot"
    (← liftIO snapAfterPrefixRef.get)
  liftIO (ensure "LIVOP6 snapshot after prefix takeData accounts for consumed bytes"
    (snapAfterPrefix.recvAvailable == payloadC.length - 3))
  shutdownPair "LIVOP6" hc pair.client pair.serverConn pair.server

def group : CheckGroup :=
  { name := "contract/drv-live-ops1"
    cases := []
    ioCases :=
      [ checkIO "LIVOP1 TurnContext open/acceptStream, MAX_STREAMS deferral, single registry streamHandle? bridge"
          (runScenario "LIVOP1" livop1Program),
        checkIO "LIVOP2 partial write with suffix resubmission, full/partial/empty fin, and write budget causes"
          (runScenario "LIVOP2" livop2Program),
        checkIO "LIVOP3 writeOwned chunk ownership, immutability, all-or-nothing deferral, and empty chunks"
          (runScenario "LIVOP3" livop3Program),
        checkIO "LIVOP4 takeData owned copy, exactly-once terminals and precedence, directional STOP_SENDING, and byte budget"
          (runScenario "LIVOP4" livop4Program),
        checkIO "LIVOP5 flush, finish, reset, stopSending semantics, partial flush remainder, and snapshots"
          (runScenario "LIVOP5" livop5Program),
        checkIO "LIVOP6 hook-consumed data does not wake parked reads and remaining data resolves them"
          (runScenario "LIVOP6" livop6Program) ] }

end LiveOps
end Contracts
end QuicDriverCheck
