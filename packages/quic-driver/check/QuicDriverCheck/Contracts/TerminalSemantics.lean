import QuicDriverCheck
import QuicDriverCheck.Contracts.Support
import LeanIn.Net.BufReader
import LeanIn.Net.BufWriter

/-!
# TERM — directional STOP_SENDING and complete-response terminal precedence

Behavior of the public `QuicDriver` Revision 2 stream terminal semantics over real loopback UDP
and TLS 1.3: peer STOP_SENDING stops only our sending side and is never a receive/read/takeData
terminal; local `stopSending` remains independent on receive-capable streams; a complete unread
response ending at FIN is delivered before later peer reset or connection-close/idle-timeout
terminals; local handle close retains highest precedence and partial data without FIN is
discarded on reset or close.
-/

namespace QuicDriverCheck
namespace Contracts
namespace TerminalSemantics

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

private def expectToken {α : Type} (label : String) (value : Option α) : IOAsync α := do
  match value with
  | some found => pure found
  | none => throw (.userError s!"{label}: expected some, observed none")

private def optBytesText : Option ByteArray → String
  | none => "none"
  | some bytes => s!"some ({byteArrayText bytes})"

private def viewReadText (result : Except DriverError (Option ByteArray)) : String :=
  match result with
  | .ok inner => s!".ok ({optBytesText inner})"
  | .error error => s!".error ({reprStr error})"

private def expectViewReadEq (label : String)
    (expected observed : Except DriverError (Option ByteArray)) : IO Unit := do
  let same :=
    match expected, observed with
    | .ok none, .ok none => true
    | .ok (some a), .ok (some b) => a == b
    | .error a, .error b => a == b
    | _, _ => false
  if same then pure ()
  else throw (IO.userError
    s!"{label}: expected {viewReadText expected}, observed {viewReadText observed}")

private def expectNoViewRead (label : String)
    (observed : Option (Except DriverError (Option ByteArray))) : IO Unit := do
  match observed with
  | none => pure ()
  | some result =>
      throw (IO.userError
        s!"{label}: expected no result yet, observed {viewReadText result}")

private def currentLane : IOAsync OwnerLane := do
  match ← mustDriver "OwnerLane.ofCurrent?" OwnerLane.ofCurrent? with
  | some lane => pure lane
  | none => throw (.userError "OwnerLane.ofCurrent?: no owner lane on the caller lane")

private def mailboxBarrier (client : ConnectionHandle) : IOAsync Unit := do
  let _ ← captureDriver (ConnectionHandle.waitEstablished client)
  pure ()

private def requestTurnAndBarrier (label : String) (client : ConnectionHandle) :
    IOAsync Unit := do
  let requested ← captureDriver (ConnectionHandle.requestTurn client)
  liftIO (ensureEq s!"{label} requestTurn resolves .ok ()"
    (.ok () : Except DriverError Unit) requested)
  mailboxBarrier client

private def liveBarrier (label : String) (client : ConnectionHandle) : IOAsync Unit := do
  requestTurnAndBarrier label client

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

private def snapshotOf (ctx : TurnContext) (sid : Quic.StreamId) :
    IO (Option StreamSnapshot) :=
  TurnContext.streamSnapshot? ctx sid

private def establishLivePair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (idleMs : Nat) (options : SessionOptions) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "live Server.start"
    (Server.start (serverConfigWithLimits clock files idleMs 65536 65536 16))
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

private def revealAcceptedBidi (label : String) (pair : Pair) :
    IOAsync (StreamHandle × StreamHandle) := do
  let clientStream ← mustDriver s!"{label} client open bidi"
    (ConnectionHandle.openStream pair.client .bidi)
  let _ ← mustDriver s!"{label} client reveal write" (StreamHandle.write clientStream (bytesOf "r"))
  let _ ← mustDriver s!"{label} client reveal flush" (StreamHandle.flush clientStream)
  let serverStream ← mustDriver s!"{label} server accept"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq s!"{label} accepted streamId equals opener streamId"
    (StreamHandle.streamId clientStream) (StreamHandle.streamId serverStream))
  let seed ← mustDriver s!"{label} server read reveal" (StreamHandle.read serverStream 1)
  liftIO (ensureEq s!"{label} server reads reveal seed without FIN"
    (ReadResult.data (bytesOf "r") false) seed)
  pure (clientStream, serverStream)

private def readDataChunk (label : String) (handle : StreamHandle) (maxBytes : Nat) :
    IOAsync (Quic.Bytes × Bool) := do
  let result ← mustDriver s!"{label} read" (StreamHandle.read handle maxBytes)
  match result with
  | .data bytes fin =>
      liftIO (ensure s!"{label}: chunk length {bytes.length} exceeds maxBytes {maxBytes}"
        (bytes.length ≤ maxBytes))
      pure (bytes, fin)
  | .reset code =>
      liftIO (throw (IO.userError s!"{label}: unexpected reset result with code {code}"))
  | .stopped code =>
      liftIO (throw (IO.userError s!"{label}: unexpected stopped result with code {code}"))

private partial def readChunksUntilFin (label : String) (handle : StreamHandle)
    (maxBytes : Nat) (fuel : Nat := 64) : IOAsync (List (Quic.Bytes × Bool)) := do
  let mut chunks : List (Quic.Bytes × Bool) := []
  let mut finSeen := false
  let mut remaining := fuel
  while !finSeen && remaining > 0 do
    let chunk ← readDataChunk label handle maxBytes
    chunks := chunks ++ [chunk]
    finSeen := chunk.2
    remaining := remaining - 1
  liftIO (ensure s!"{label}: FIN observed within {fuel} bounded reads" finSeen)
  pure chunks

private partial def collectUntilFinFromFirst (label : String) (handle : StreamHandle)
    (first : Quic.Bytes × Bool) (maxBytes : Nat) (fuel : Nat := 64) :
    IOAsync (List (Quic.Bytes × Bool)) := do
  if first.2 then
    pure [first]
  else
    let mut chunks : List (Quic.Bytes × Bool) := [first]
    let mut finSeen := false
    let mut remaining := fuel
    while !finSeen && remaining > 0 do
      let chunk ← readDataChunk label handle maxBytes
      chunks := chunks ++ [chunk]
      finSeen := chunk.2
      remaining := remaining - 1
    liftIO (ensure s!"{label}: FIN observed within {fuel} bounded reads" finSeen)
    pure chunks

private def validateChunks (label : String) (expected : Quic.Bytes)
    (chunks : List (Quic.Bytes × Bool)) : IO Unit := do
  let combined := chunks.foldl (fun acc chunk => acc ++ chunk.1) []
  ensureEq s!"{label}: concatenated bounded reads equal the sent payload" expected combined
  let finals := chunks.filter (fun chunk => chunk.2)
  ensure s!"{label}: FIN appears on exactly one chunk" (finals.length == 1)
  match chunks.reverse with
  | [] => throw (IO.userError s!"{label}: no chunks observed")
  | last :: earlier =>
      ensure s!"{label}: FIN is carried by the last chunk" last.2
      ensure s!"{label}: no earlier chunk carries FIN"
        (earlier.all (fun chunk => !chunk.2))

private def driveToIdleClose (hc : LeanIn.Runtime.HarnessClock)
    (client serverConn : ConnectionHandle) : IOAsync Nat := do
  let mut steps := 0
  let mut moves := 0
  let mut quiet := 0
  let mut closed := false
  let mut previousClient ← observationOf client
  let mut previousServer ← observationOf serverConn
  while !closed && steps < 128 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished client)
    let _ ← captureDriver (ConnectionHandle.waitEstablished serverConn)
    let clientObs ← observationOf client
    let serverObs ← observationOf serverConn
    if clientObs.status == .closed && serverObs.status == .closed then
      closed := true
    else
      if clientObs == previousClient && serverObs == previousServer then
        quiet := quiet + 1
      else
        quiet := 0
      previousClient := clientObs
      previousServer := serverObs
      if quiet >= 2 then
        let moved ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
        if moved then
          moves := moves + 1
        quiet := 0
    steps := steps + 1
  liftIO (ensure "advancing the harness clock closes both endpoints by idle timeout" closed)
  pure moves

private partial def driveClientToClosed (hc : LeanIn.Runtime.HarnessClock)
    (client : ConnectionHandle) : IOAsync Unit := do
  let waitTask ← spawnAsync (captureDriver (ConnectionHandle.waitClosed client))
  let mut closed := false
  let mut rounds := 0
  while !closed && rounds < 64 do
    let _ ← captureDriver (ConnectionHandle.waitEstablished client)
    let observed ← observationOf client
    if observed.status == .closed then
      closed := true
    else
      let _ ← liftIO (LeanIn.Runtime.HarnessClock.advance hc)
      rounds := rounds + 1
  liftIO (ensure "client reaches the closed state" closed)
  let waitRes ← awaitAsync waitTask
  liftIO (ensureEq "client waitClosed resolves .ok ()"
    (.ok () : Except DriverError Unit) waitRes)

/-! ## TERM1 — directional peer STOP_SENDING on bidi and unidirectional streams -/

private def term1Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let peerStopA : Nat := 0x71
  let peerStopB : Nat := 0x72
  let localStopA : Nat := 0x81
  let localStopB : Nat := 0x82
  let localStopUni : Nat := 0x83
  let responseA := "response-A"
  let responseB := "response-B"
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let sARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sBRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let finSeenARef ← liftIO (IO.mkRef false)
  let snapBBeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let takeBEmptyRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeAEmpty1Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeAEmpty2Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapABeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let writeARef ← liftIO (IO.mkRef (none : Option (StreamOp WriteAccepted)))
  let flushARef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let finishARef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let resetARef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let takeARespRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeAAfterRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapARespRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let localStopARef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let snapAAfterStopRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let stopBSeenRef ← liftIO (IO.mkRef false)
  let snapBAfterStopRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    if !(← finSeenARef.get) then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.finReceived then finSeenARef.set true
          | none => pure ()
      | none => pure ()
    let stage ← stageRef.get
    if stage == 1 then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.stopSendingReceived == some peerStopA then
                let snapBefore ← snapshotOf ctx sid
                let first ← TurnContext.takeData ctx sid 64
                let second ← TurnContext.takeData ctx sid 64
                let snapAfter ← snapshotOf ctx sid
                let writeRes ← TurnContext.write ctx sid (bytesOfBA "x") false
                let flushRes ← TurnContext.flush ctx sid
                let finishRes ← TurnContext.finish ctx sid
                let resetRes ← TurnContext.reset ctx sid 9
                let localStop ← TurnContext.stopSending ctx sid localStopA
                let afterStopSnap ← snapshotOf ctx sid
                takeAEmpty1Ref.set (some first)
                takeAEmpty2Ref.set (some second)
                snapABeforeRef.set snapBefore
                snapARespRef.set snapAfter
                writeARef.set (some writeRes)
                flushARef.set (some flushRes)
                finishARef.set (some finishRes)
                resetARef.set (some resetRes)
                localStopARef.set (some localStop)
                snapAAfterStopRef.set afterStopSnap
                stageRef.set 3
          | none => pure ()
      | none => pure ()
    else if stage == 4 then
      match ← sBRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.stopSendingReceived == some peerStopB then
                let snapBefore ← snapshotOf ctx sid
                let taken ← TurnContext.takeData ctx sid 8
                snapBBeforeRef.set snapBefore
                takeBEmptyRef.set (some taken)
                stageRef.set 41
          | none => pure ()
      | none => pure ()
    else if stage == 41 then
      match ← sBRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | none => pure ()
          | some snap => snapBAfterStopRef.set (some snap)
      | none => pure ()
    if !(← stopBSeenRef.get) then
      match ← sBRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.stopSendingReceived == some peerStopB then
                stopBSeenRef.set true
          | none => pure ()
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  -- Stream A: server response is buffered unread, then peer STOP_SENDING arrives; hook takeData
  -- delivers the complete response despite the peer STOP_SENDING signal.
  let (pubA, srvA) ← revealAcceptedBidi "TERM1 A" pair
  let sA := StreamHandle.streamId pubA
  liftIO (sARef.set (some sA))
  let _ ← mustDriver "TERM1 server write response A" (StreamHandle.write srvA (bytesOf responseA))
  let _ ← mustDriver "TERM1 server flush response A" (StreamHandle.flush srvA)
  let _ ← mustDriver "TERM1 server finish response A" (StreamHandle.finish srvA)
  let _ ← awaitCondition 24 (liveBarrier "TERM1 fin A" pair.client)
    (do pure (← liftIO finSeenARef.get))
  let finSeenA ← liftIO finSeenARef.get
  liftIO (ensure "TERM1 complete response A reached client before peer STOP_SENDING" finSeenA)
  liftIO (stageRef.set 1)
  let stopA ← captureDriver (StreamHandle.stopSending srvA peerStopA)
  liftIO (ensureEq "TERM1 server STOP_SENDING A resolves .ok ()"
    (.ok () : Except DriverError Unit) stopA)
  let _ ← awaitRefValue "TERM1 stage 1" 24 (liveBarrier "TERM1 stop A" pair.client) resetARef
  let takeAResp ← expectToken "TERM1 takeData A response" (← liftIO takeAEmpty1Ref.get)
  let takeAAfter ← expectToken "TERM1 takeData A after response" (← liftIO takeAEmpty2Ref.get)
  let snapABefore ← expectToken "TERM1 snapshot A before read" (← liftIO snapABeforeRef.get)
  let snapAResp ← expectToken "TERM1 snapshot A after read" (← liftIO snapARespRef.get)
  let writeARes ← expectToken "TERM1 write A refusal" (← liftIO writeARef.get)
  let flushARes ← expectToken "TERM1 flush A refusal" (← liftIO flushARef.get)
  let finishARes ← expectToken "TERM1 finish A refusal" (← liftIO finishARef.get)
  let resetARes ← expectToken "TERM1 reset A refusal" (← liftIO resetARef.get)
  let localStopARes ← expectToken "TERM1 local stopSending A" (← liftIO localStopARef.get)
  let snapAAfterStop ← expectToken "TERM1 snapshot A after stopSending"
    (← liftIO snapAAfterStopRef.get)
  liftIO (do
    expectTakeDataData "TERM1 peer response data+FIN is readable after peer STOP_SENDING"
      responseA true takeAResp
    expectTakeDataEq "TERM1 takeData after response remains .empty (no .stopped terminal)"
      .empty takeAAfter
    ensureEq "TERM1 peer STOP_SENDING records stopSendingReceived code"
      (some peerStopA : Option Nat) snapABefore.stopSendingReceived
    ensureEq "TERM1 peer STOP_SENDING leaves stopSendingSent none before local request"
      (none : Option Nat) snapABefore.stopSendingSent
    ensure "TERM1 response snapshot records complete FIN delivery"
      (snapAResp.finReceived && snapAResp.finDelivered && snapAResp.recvAvailable == 0
        && !snapAResp.closed)
    expectRefused "TERM1 TurnContext.write refuses streamStopped"
      (.streamStopped peerStopA) writeARes
    ensureEq "TERM1 TurnContext.flush refuses streamStopped"
      (.error (.streamStopped peerStopA) : Except DriverError Unit) flushARes
    ensureEq "TERM1 TurnContext.finish refuses streamStopped"
      (.error (.streamStopped peerStopA) : Except DriverError Unit) finishARes
    ensureEq "TERM1 TurnContext.reset refuses streamStopped"
      (.error (.streamStopped peerStopA) : Except DriverError Unit) resetARes
    ensureEq "TERM1 TurnContext.stopSending succeeds after peer STOP_SENDING"
      (.ok () : Except DriverError Unit) localStopARes
    ensureEq "TERM1 snapshot records local stopSendingSent code"
      (some localStopA : Option Nat) snapAAfterStop.stopSendingSent
    ensureEq "TERM1 snapshot retains peer stopSendingReceived code"
      (some peerStopA : Option Nat) snapAAfterStop.stopSendingReceived
    ensure "TERM1 local stopSending does not close the stream" (!snapAAfterStop.closed))
  -- Stream B: no response yet; takeData is .empty, a parked StreamHandle.read stays parked,
  -- and STOP_SENDING alone leaves peerClosed/closed false.
  let (pubB, srvB) ← revealAcceptedBidi "TERM1 B" pair
  let sB := StreamHandle.streamId pubB
  liftIO (sBRef.set (some sB))
  let readBDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readBTask ← spawnAsync (do
    let result ← captureDriver (StreamHandle.read pubB 8)
    liftIO (readBDone.set (some result)))
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let stopB ← captureDriver (StreamHandle.stopSending srvB peerStopB)
  liftIO (ensureEq "TERM1 server STOP_SENDING B resolves .ok ()"
    (.ok () : Except DriverError Unit) stopB)
  let _ ← awaitCondition 24 (liveBarrier "TERM1 stop B" pair.client)
    (do pure (← liftIO stopBSeenRef.get))
  liftIO (stageRef.set 4)
  let _ ← awaitRefValue "TERM1 B takeData stage" 24
    (liveBarrier "TERM1 B takeData" pair.client) takeBEmptyRef
  for _ in List.range 2 do
    liveBarrier "TERM1 parked B" pair.client
  let takeBEmpty ← expectToken "TERM1 takeData B empty after STOP" (← liftIO takeBEmptyRef.get)
  let snapBBefore ← expectToken "TERM1 snapshot B before local stop"
    (← liftIO snapBBeforeRef.get)
  let parkedAfterStop ← liftIO readBDone.get
  liftIO (do
    expectTakeDataEq "TERM1 takeData with no response returns .empty after peer STOP_SENDING"
      .empty takeBEmpty
    ensureEq "TERM1 B snapshot records peer stopSendingReceived code"
      (some peerStopB : Option Nat) snapBBefore.stopSendingReceived
    ensure "TERM1 peer STOP_SENDING alone does not set peerClosed or closed"
      (!snapBBefore.peerClosed && !snapBBefore.closed)
    ensureEq "TERM1 pending StreamHandle.read stays parked after peer STOP_SENDING"
      (none : Option (Except DriverError ReadResult)) parkedAfterStop)
  let localStopBRes ← captureDriver (StreamHandle.stopSending pubB localStopB)
  liftIO (ensureEq "TERM1 StreamHandle.stopSending succeeds on receive-capable bidi stream"
    (.ok () : Except DriverError Unit) localStopBRes)
  liftIO (stageRef.set 41)
  liveBarrier "TERM1 snapshot B after stop" pair.client
  let snapBAfterStop ← awaitRefValue "TERM1 snapshot B after stop" 16
    (liveBarrier "TERM1 snapshot B" pair.client) snapBAfterStopRef
  liftIO (do
    ensureEq "TERM1 StreamHandle.stopSending records local stopSendingSent code"
      (some localStopB : Option Nat) snapBAfterStop.stopSendingSent
    ensureEq "TERM1 StreamHandle.stopSending keeps peer stopSendingReceived code"
      (some peerStopB : Option Nat) snapBAfterStop.stopSendingReceived)
  let _ ← captureDriver (StreamHandle.close pubB)
  let _ ← awaitCondition 4 (mailboxBarrier pair.client)
    (do pure (← liftIO readBDone.get).isSome)
  if (← liftIO readBDone.get).isSome then
    let _ ← awaitAsync readBTask
    pure ()
  else
    pure ()
  let pubBClosed ← liftIO (StreamHandle.closed pubB)
  liftIO (ensure "TERM1 StreamHandle reports closed == true after cleanup close" pubBClosed)
  -- Receive-only peer-initiated unidirectional stream allows local stopSending.
  let serverUni ← mustDriver "TERM1 server open uni"
    (ConnectionHandle.openStream pair.serverConn .uni)
  let serverUniId := StreamHandle.streamId serverUni
  let _ ← mustDriver "TERM1 server write uni seed" (StreamHandle.write serverUni (bytesOf "u"))
  let _ ← mustDriver "TERM1 server flush uni seed" (StreamHandle.flush serverUni)
  let clientUni ← mustDriver "TERM1 client accept peer uni"
    (ConnectionHandle.acceptStream pair.client)
  liftIO (do
    ensureEq "TERM1 peer uni streamId matches opener" serverUniId (StreamHandle.streamId clientUni)
    ensureEq "TERM1 peer uni kind is uni" Quic.StreamType.uni (StreamHandle.kind clientUni))
  let uniStop ← captureDriver (StreamHandle.stopSending clientUni localStopUni)
  liftIO (ensureEq "TERM1 peer-initiated receive-only uni allows local stopSending"
    (.ok () : Except DriverError Unit) uniStop)
  -- Locally initiated send-only unidirectional stream refuses local stopSending as before.
  let clientUni ← mustDriver "TERM1 client open local uni"
    (ConnectionHandle.openStream pair.client .uni)
  let sendOnlyStop ← captureDriver (StreamHandle.stopSending clientUni 0x84)
  liftIO (ensureEq "TERM1 locally initiated send-only uni refuses stopSending invalidTransition"
    (.error (.engine (.stream .invalidTransition)) : Except DriverError Unit) sendOnlyStop)
  shutdownPair "TERM1" hc pair.client pair.serverConn pair.server

/-! ## TERM2 — complete response data+FIN before connection close and idle timeout -/

private def term2Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let responseA := "term2-response-A"
  let responseB := "term2-response-B"
  let responseC := "term2-response-C"
  let closeCode : Nat := 0x42
  let closeReason := bytesOf "term2-bye"
  let stageARef ← liftIO (IO.mkRef (999 : Nat))
  let sARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sCRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let dataFinSeenARef ← liftIO (IO.mkRef false)
  let dataFinSeenCRef ← liftIO (IO.mkRef false)
  let snapBeforeARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let connBeforeARef ← liftIO (IO.mkRef (none : Option ConnectionSnapshot))
  let takeA1Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeA2Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeA3Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapAfterARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    if !(← dataFinSeenARef.get) then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.finReceived then dataFinSeenARef.set true
          | none => pure ()
      | none => pure ()
    if !(← dataFinSeenCRef.get) then
      match ← sCRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.finReceived then dataFinSeenCRef.set true
          | none => pure ()
      | none => pure ()
    let stage ← stageARef.get
    if stage == 1 then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.closed && snap.finReceived then
                let conn ← TurnContext.connection ctx
                let first ← TurnContext.takeData ctx sid 64
                let second ← TurnContext.takeData ctx sid 64
                let third ← TurnContext.takeData ctx sid 64
                let snapAfter ← snapshotOf ctx sid
                snapBeforeARef.set (some snap)
                connBeforeARef.set (some conn)
                takeA1Ref.set (some first)
                takeA2Ref.set (some second)
                takeA3Ref.set (some third)
                snapAfterARef.set snapAfter
                stageARef.set 2
          | none => pure ()
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  -- Streams A, B, C carry complete responses that the client does not read before close.
  let (pubA, srvA) ← revealAcceptedBidi "TERM2 A" pair
  let (pubB, srvB) ← revealAcceptedBidi "TERM2 B" pair
  let (pubC, srvC) ← revealAcceptedBidi "TERM2 C" pair
  let sA := StreamHandle.streamId pubA
  let sC := StreamHandle.streamId pubC
  liftIO (do
    sARef.set (some sA)
    sCRef.set (some sC))
  let readCDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readCTask ← spawnAsync (do
    let result ← captureDriver (StreamHandle.read pubC (responseC.length + 8))
    liftIO (readCDone.set (some result)))
  for _ in List.range 2 do
    mailboxBarrier pair.client
  let _ ← mustDriver "TERM2 server write response A" (StreamHandle.write srvA (bytesOf responseA))
  let _ ← mustDriver "TERM2 server flush response A" (StreamHandle.flush srvA)
  let _ ← mustDriver "TERM2 server finish response A" (StreamHandle.finish srvA)
  let _ ← mustDriver "TERM2 server write response B" (StreamHandle.write srvB (bytesOf responseB))
  let _ ← mustDriver "TERM2 server flush response B" (StreamHandle.flush srvB)
  let _ ← mustDriver "TERM2 server finish response B" (StreamHandle.finish srvB)
  let _ ← mustDriver "TERM2 server write response C" (StreamHandle.write srvC (bytesOf responseC))
  let _ ← mustDriver "TERM2 server flush response C" (StreamHandle.flush srvC)
  let _ ← mustDriver "TERM2 server finish response C" (StreamHandle.finish srvC)
  let _ ← awaitCondition 24 (liveBarrier "TERM2 response A" pair.client)
    (do pure (← liftIO dataFinSeenARef.get))
  let dataFinA ← liftIO dataFinSeenARef.get
  liftIO (ensure "TERM2 client processed complete response A before close" dataFinA)
  liftIO (stageARef.set 1)
  let closeRes ← captureDriver
    (ConnectionHandle.closeApplication pair.serverConn closeCode closeReason)
  liftIO (ensureEq "TERM2 server closeApplication resolves .ok ()"
    (.ok () : Except DriverError Unit) closeRes)
  driveClientToClosed hc pair.client
  let takeA1 ← awaitRefValue "TERM2 takeData A complete response" 24
    (liveBarrier "TERM2 takeData A" pair.client) takeA1Ref
  let takeA2 ← expectToken "TERM2 takeData A terminal" (← liftIO takeA2Ref.get)
  let takeA3 ← expectToken "TERM2 takeData A after terminal" (← liftIO takeA3Ref.get)
  let snapBeforeA ← expectToken "TERM2 snapshot A before read" (← liftIO snapBeforeARef.get)
  let connBeforeA ← expectToken "TERM2 connection snapshot before read"
    (← liftIO connBeforeARef.get)
  let snapAfterA ← expectToken "TERM2 snapshot A after read" (← liftIO snapAfterARef.get)
  liftIO (do
    expectTakeDataData "TERM2 takeData delivers complete response data+FIN before connectionClosed"
      responseA true takeA1
    expectTakeDataEq "TERM2 takeData then returns connectionClosed exactly once"
      (.closed (.engine .connectionClosed)) takeA2
    expectTakeDataEq "TERM2 takeData after connectionClosed returns .empty" .empty takeA3
    ensure "TERM2 pre-read snapshot records complete FIN and closed connection state"
      (snapBeforeA.finReceived && !snapBeforeA.finDelivered && snapBeforeA.closed
        && snapBeforeA.recvAvailable == responseA.length)
    ensure "TERM2 post-read snapshot records FIN delivered and zero recvAvailable"
      (snapAfterA.finReceived && snapAfterA.finDelivered
        && snapAfterA.recvAvailable == 0 && snapAfterA.closed)
    ensure "TERM2 connection snapshot records closed peer application close info"
      (connBeforeA.closed
        && connBeforeA.closeInfo == some (closeInfoOf .peer closeCode closeReason)))
  let chunksB ← readChunksUntilFin "TERM2 StreamHandle.read B" pubB 6
  liftIO (validateChunks "TERM2 StreamHandle.read B" (bytesOf responseB) chunksB)
  let readBError1 ← captureDriver (StreamHandle.read pubB 8)
  let readBError2 ← captureDriver (StreamHandle.read pubB 8)
  liftIO (do
    ensureEq "TERM2 StreamHandle.read returns sticky connectionClosed after complete response"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) readBError1
    ensureEq "TERM2 following StreamHandle.read returns the same connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) readBError2)
  let readCRes ← awaitRefValue "TERM2 parked read C response" 24
    (liveBarrier "TERM2 parked C" pair.client) readCDone
  let _ ← awaitAsync readCTask
  let firstC ← match readCRes with
    | .ok (.data bytes fin) => pure (bytes, fin)
    | other => throw (.userError
        s!"TERM2 parked StreamHandle.read expected response data, observed {reprStr other}")
  let chunksC ← collectUntilFinFromFirst "TERM2 parked read C" pubC firstC 8
  liftIO (validateChunks "TERM2 parked StreamHandle.read C" (bytesOf responseC) chunksC)
  let readCErr1 ← captureDriver (StreamHandle.read pubC 8)
  let readCErr2 ← captureDriver (StreamHandle.read pubC 8)
  liftIO (do
    ensureEq "TERM2 parked stream read after complete response returns sticky connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) readCErr1
    ensureEq "TERM2 parked stream following read returns the same connectionClosed"
      (.error (.engine .connectionClosed) : Except DriverError ReadResult) readCErr2)
  shutdownPair "TERM2 peer close" hc pair.client pair.serverConn pair.server
  -- Idle-timeout case: complete response precedes the idleTimeout terminal.
  let hc2 := hc
  let responseD := "term2-response-D"
  let responseE := "term2-response-E"
  let idleStageRef ← liftIO (IO.mkRef (999 : Nat))
  let sDRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let idleDataSeenRef ← liftIO (IO.mkRef false)
  let idleSnapBeforeRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let idleTake1Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let idleTake2Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let idleTake3Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let idleHook : LiveTurnHook := fun ctx _batch => do
    match ← sDRef.get with
    | some sid =>
        match ← snapshotOf ctx sid with
        | some snap =>
            if snap.finReceived then idleDataSeenRef.set true
            if (← idleStageRef.get) == 1 then
              if snap.closed && snap.finReceived then
                let first ← TurnContext.takeData ctx sid 64
                let second ← TurnContext.takeData ctx sid 64
                let third ← TurnContext.takeData ctx sid 64
                idleSnapBeforeRef.set (some snap)
                idleTake1Ref.set (some first)
                idleTake2Ref.set (some second)
                idleTake3Ref.set (some third)
                idleStageRef.set 2
        | none => pure ()
    | none => pure ()
    pure (.ok ())
  let pair2 ← establishLivePair hc2 files 2000 { liveHook := some idleHook }
  settleEstablished pair2.client pair2.serverConn
  let (pubD, srvD) ← revealAcceptedBidi "TERM2 D" pair2
  let (pubE, srvE) ← revealAcceptedBidi "TERM2 E" pair2
  let sD := StreamHandle.streamId pubD
  liftIO (sDRef.set (some sD))
  let _ ← mustDriver "TERM2 server write response D" (StreamHandle.write srvD (bytesOf responseD))
  let _ ← mustDriver "TERM2 server flush response D" (StreamHandle.flush srvD)
  let _ ← mustDriver "TERM2 server finish response D" (StreamHandle.finish srvD)
  let _ ← mustDriver "TERM2 server write response E" (StreamHandle.write srvE (bytesOf responseE))
  let _ ← mustDriver "TERM2 server flush response E" (StreamHandle.flush srvE)
  let _ ← mustDriver "TERM2 server finish response E" (StreamHandle.finish srvE)
  let _ ← awaitCondition 24 (liveBarrier "TERM2 idle data D" pair2.client)
    (do pure (← liftIO idleDataSeenRef.get))
  let idleDataSeen ← liftIO idleDataSeenRef.get
  liftIO (ensure "TERM2 client processed complete response D before idle timeout" idleDataSeen)
  liftIO (idleStageRef.set 1)
  let moves ← driveToIdleClose hc2 pair2.client pair2.serverConn
  let idleTake1 ← awaitRefValue "TERM2 idle takeData D" 24
    (mailboxBarrier pair2.client) idleTake1Ref
  let idleTake2 ← expectToken "TERM2 idle takeData D terminal" (← liftIO idleTake2Ref.get)
  let idleTake3 ← expectToken "TERM2 idle takeData D after terminal" (← liftIO idleTake3Ref.get)
  let idleSnapBefore ← expectToken "TERM2 idle snapshot D before read"
    (← liftIO idleSnapBeforeRef.get)
  liftIO (do
    ensure "TERM2 idle clock advanced to close both endpoints" (moves > 0)
    expectTakeDataData "TERM2 idle timeout delivers complete response data+FIN first"
      responseD true idleTake1
    expectTakeDataEq "TERM2 takeData then returns idleTimeout exactly once"
      (.closed .idleTimeout) idleTake2
    expectTakeDataEq "TERM2 takeData after idleTimeout returns .empty" .empty idleTake3
    ensure "TERM2 idle pre-read snapshot keeps complete response with closed state"
      (idleSnapBefore.finReceived && !idleSnapBefore.finDelivered
        && idleSnapBefore.closed && idleSnapBefore.recvAvailable == responseD.length))
  let chunksE ← readChunksUntilFin "TERM2 StreamHandle.read E" pubE 5
  liftIO (validateChunks "TERM2 StreamHandle.read E" (bytesOf responseE) chunksE)
  let readEError1 ← captureDriver (StreamHandle.read pubE 8)
  let readEError2 ← captureDriver (StreamHandle.read pubE 8)
  liftIO (do
    ensureEq "TERM2 StreamHandle.read returns sticky idleTimeout after complete response"
      (.error .idleTimeout : Except DriverError ReadResult) readEError1
    ensureEq "TERM2 following StreamHandle.read returns the same idleTimeout"
      (.error .idleTimeout : Except DriverError ReadResult) readEError2)
  shutdownPair "TERM2 idle" hc2 pair2.client pair2.serverConn pair2.server

/-! ## TERM3 — complete response data+FIN before peer RESET_STREAM, partial discard control -/

private def term3Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let resetCodeA : Nat := 0x51
  let resetCodeB : Nat := 0x52
  let resetCodeC : Nat := 0x53
  let partialCodeD : Nat := 0x54
  let partialCodeE : Nat := 0x55
  let responseA := "term3-response-A"
  let responseB := "term3-response-B"
  let responseC := "term3-response-C"
  let partialPayload := "partial"
  let stageARef ← liftIO (IO.mkRef (999 : Nat))
  let sARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sBRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sCRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sDRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sERef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let finSeenARef ← liftIO (IO.mkRef false)
  let finSeenBRef ← liftIO (IO.mkRef false)
  let finSeenCRef ← liftIO (IO.mkRef false)
  let resetSeenCRef ← liftIO (IO.mkRef false)
  let partialSeenDRef ← liftIO (IO.mkRef false)
  let partialSeenERef ← liftIO (IO.mkRef false)
  let resetSeenERef ← liftIO (IO.mkRef false)
  let takeA1Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeA2Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeA3Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let takeDRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapDRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let partialResetSeenDRef ← liftIO (IO.mkRef false)
  let hook : LiveTurnHook := fun ctx _batch => do
    if !(← finSeenARef.get) then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.finReceived then finSeenARef.set true
          | none => pure ()
      | none => pure ()
    if !(← finSeenBRef.get) then
      match ← sBRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.finReceived then finSeenBRef.set true
          | none => pure ()
      | none => pure ()
    if !(← finSeenCRef.get) then
      match ← sCRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.finReceived then finSeenCRef.set true
          | none => pure ()
      | none => pure ()
    if !(← resetSeenCRef.get) then
      match ← sCRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.resetReceived == some resetCodeC then resetSeenCRef.set true
          | none => pure ()
      | none => pure ()
    if !(← partialSeenDRef.get) then
      match ← sDRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.recvAvailable > 0 then partialSeenDRef.set true
          | none => pure ()
      | none => pure ()
    if !(← partialSeenERef.get) then
      match ← sERef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.recvAvailable > 0 then partialSeenERef.set true
          | none => pure ()
      | none => pure ()
    if !(← resetSeenERef.get) then
      match ← sERef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.resetReceived == some partialCodeE then resetSeenERef.set true
          | none => pure ()
      | none => pure ()
    let stage ← stageARef.get
    if stage == 1 then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.resetReceived == some resetCodeA && snap.finReceived then
                let first ← TurnContext.takeData ctx sid 64
                let second ← TurnContext.takeData ctx sid 64
                let third ← TurnContext.takeData ctx sid 64
                let snapAfter ← snapshotOf ctx sid
                takeA1Ref.set (some first)
                takeA2Ref.set (some second)
                takeA3Ref.set (some third)
                snapARef.set snapAfter
                stageARef.set 2
          | none => pure ()
      | none => pure ()
    else if stage == 3 then
      match ← sDRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.resetReceived == some partialCodeD then
                let result ← TurnContext.takeData ctx sid 64
                let snapAfter ← snapshotOf ctx sid
                takeDRef.set (some result)
                snapDRef.set snapAfter
                partialResetSeenDRef.set true
                stageARef.set 4
          | none => pure ()
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let (pubA, srvA) ← revealAcceptedBidi "TERM3 A" pair
  let (pubB, srvB) ← revealAcceptedBidi "TERM3 B" pair
  let (pubC, srvC) ← revealAcceptedBidi "TERM3 C" pair
  let sA := StreamHandle.streamId pubA
  let sB := StreamHandle.streamId pubB
  let sC := StreamHandle.streamId pubC
  liftIO (do
    sARef.set (some sA)
    sBRef.set (some sB)
    sCRef.set (some sC))
  let readCDone ← liftIO (IO.mkRef (none : Option (Except DriverError ReadResult)))
  let readCTask ← spawnAsync (do
    let result ← captureDriver (StreamHandle.read pubC (responseC.length + 8))
    liftIO (readCDone.set (some result)))
  for _ in List.range 2 do
    mailboxBarrier pair.client
  liftIO (stageARef.set 1)
  let _ ← mustDriver "TERM3 server write response A" (StreamHandle.write srvA (bytesOf responseA))
  let _ ← mustDriver "TERM3 server flush response A" (StreamHandle.flush srvA)
  let _ ← mustDriver "TERM3 server finish response A" (StreamHandle.finish srvA)
  let _ ← mustDriver "TERM3 server write response B" (StreamHandle.write srvB (bytesOf responseB))
  let _ ← mustDriver "TERM3 server flush response B" (StreamHandle.flush srvB)
  let _ ← mustDriver "TERM3 server finish response B" (StreamHandle.finish srvB)
  let _ ← mustDriver "TERM3 server write response C" (StreamHandle.write srvC (bytesOf responseC))
  let _ ← mustDriver "TERM3 server flush response C" (StreamHandle.flush srvC)
  let _ ← mustDriver "TERM3 server finish response C" (StreamHandle.finish srvC)
  let _ ← awaitCondition 24 (liveBarrier "TERM3 A fin" pair.client)
    (do pure (← liftIO finSeenARef.get))
  let _ ← awaitCondition 24 (liveBarrier "TERM3 B fin" pair.client)
    (do pure (← liftIO finSeenBRef.get))
  let _ ← awaitCondition 24 (liveBarrier "TERM3 C fin" pair.client)
    (do pure (← liftIO finSeenCRef.get))
  let resetA ← captureDriver (StreamHandle.reset srvA resetCodeA)
  let resetB ← captureDriver (StreamHandle.reset srvB resetCodeB)
  let resetC ← captureDriver (StreamHandle.reset srvC resetCodeC)
  liftIO (do
    ensureEq "TERM3 server reset A resolves .ok ()"
      (.ok () : Except DriverError Unit) resetA
    ensureEq "TERM3 server reset B resolves .ok ()"
      (.ok () : Except DriverError Unit) resetB
    ensureEq "TERM3 server reset C resolves .ok ()"
      (.ok () : Except DriverError Unit) resetC)
  let _ ← awaitCondition 24 (liveBarrier "TERM3 reset C" pair.client)
    (do pure (← liftIO resetSeenCRef.get))
  let takeA1 ← awaitRefValue "TERM3 takeData A complete response" 24
    (liveBarrier "TERM3 takeData A" pair.client) takeA1Ref
  let takeA2 ← expectToken "TERM3 takeData A reset terminal" (← liftIO takeA2Ref.get)
  let takeA3 ← expectToken "TERM3 takeData A after terminal" (← liftIO takeA3Ref.get)
  let snapA ← expectToken "TERM3 snapshot A after reset read" (← liftIO snapARef.get)
  liftIO (do
    expectTakeDataData "TERM3 takeData delivers complete response data+FIN before peer reset"
      responseA true takeA1
    expectTakeDataEq "TERM3 takeData then returns peer reset code once"
      (.reset resetCodeA) takeA2
    expectTakeDataEq "TERM3 takeData after reset terminal returns .empty" .empty takeA3
    ensureEq "TERM3 snapshot records resetReceived code" (some resetCodeA : Option Nat)
      snapA.resetReceived
    ensure "TERM3 snapshot records complete FIN and zero recvAvailable without closing"
      (snapA.finReceived && snapA.finDelivered && snapA.recvAvailable == 0 && !snapA.closed))
  let chunksB ← readChunksUntilFin "TERM3 StreamHandle.read B" pubB 5
  liftIO (validateChunks "TERM3 StreamHandle.read B" (bytesOf responseB) chunksB)
  let readBReset1 ← captureDriver (StreamHandle.read pubB 8)
  let readBReset2 ← captureDriver (StreamHandle.read pubB 8)
  liftIO (do
    ensureEq "TERM3 StreamHandle.read returns sticky reset after complete response"
      (.ok (.reset resetCodeB) : Except DriverError ReadResult) readBReset1
    ensureEq "TERM3 following StreamHandle.read returns the same reset"
      (.ok (.reset resetCodeB) : Except DriverError ReadResult) readBReset2)
  let readCRes ← awaitRefValue "TERM3 parked read C response" 24
    (liveBarrier "TERM3 parked C" pair.client) readCDone
  let _ ← awaitAsync readCTask
  let firstC ← match readCRes with
    | .ok (.data bytes fin) => pure (bytes, fin)
    | other => throw (.userError
        s!"TERM3 parked StreamHandle.read expected response data, observed {reprStr other}")
  let chunksC ← collectUntilFinFromFirst "TERM3 parked read C" pubC firstC 8
  liftIO (validateChunks "TERM3 parked StreamHandle.read C" (bytesOf responseC) chunksC)
  let readCReset ← captureDriver (StreamHandle.read pubC 8)
  liftIO (ensureEq "TERM3 parked stream next read returns reset code after complete response"
    (.ok (.reset resetCodeC) : Except DriverError ReadResult) readCReset)
  let pubAClosed ← liftIO (StreamHandle.closed pubA)
  let pubBClosed ← liftIO (StreamHandle.closed pubB)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensure "TERM3 handles report closed == false after peer reset" (!pubAClosed && !pubBClosed)
    ensureEq "TERM3 client connection remains established after peer reset"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "TERM3 server connection remains established after peer reset"
      Quic.Connection.Engine.Status.established serverObs.status)
  -- Control: partial data without FIN is discarded on reset (takeData and public read).
  let (pubD, srvD) ← revealAcceptedBidi "TERM3 D" pair
  let (pubE, srvE) ← revealAcceptedBidi "TERM3 E" pair
  let sD := StreamHandle.streamId pubD
  let sE := StreamHandle.streamId pubE
  liftIO (do
    sDRef.set (some sD)
    sERef.set (some sE))
  let _ ← mustDriver "TERM3 server write partial D"
    (StreamHandle.write srvD (bytesOf partialPayload))
  let _ ← mustDriver "TERM3 server flush partial D" (StreamHandle.flush srvD)
  let _ ← mustDriver "TERM3 server write partial E"
    (StreamHandle.write srvE (bytesOf partialPayload))
  let _ ← mustDriver "TERM3 server flush partial E" (StreamHandle.flush srvE)
  let _ ← awaitCondition 24 (liveBarrier "TERM3 partial D" pair.client)
    (do pure (← liftIO partialSeenDRef.get))
  let _ ← awaitCondition 24 (liveBarrier "TERM3 partial E" pair.client)
    (do pure (← liftIO partialSeenERef.get))
  liftIO (stageARef.set 3)
  let resetD ← captureDriver (StreamHandle.reset srvD partialCodeD)
  let resetE ← captureDriver (StreamHandle.reset srvE partialCodeE)
  liftIO (do
    ensureEq "TERM3 server reset D resolves .ok ()" (.ok () : Except DriverError Unit) resetD
    ensureEq "TERM3 server reset E resolves .ok ()" (.ok () : Except DriverError Unit) resetE)
  let _ ← awaitCondition 24 (liveBarrier "TERM3 reset E" pair.client)
    (do pure (← liftIO resetSeenERef.get))
  let _ ← awaitCondition 24 (liveBarrier "TERM3 partial D reset" pair.client)
    (do pure (← liftIO partialResetSeenDRef.get))
  let takeD ← expectToken "TERM3 control takeData D reset" (← liftIO takeDRef.get)
  let snapD ← expectToken "TERM3 control snapshot D" (← liftIO snapDRef.get)
  liftIO (do
    expectTakeDataEq "TERM3 partial data without FIN is discarded on reset (takeData returns reset directly)"
      (.reset partialCodeD) takeD
    ensureEq "TERM3 control snapshot recvAvailable is zero after partial discard"
      (0 : Nat) snapD.recvAvailable)
  let readEReset1 ← captureDriver (StreamHandle.read pubE 8)
  let readEReset2 ← captureDriver (StreamHandle.read pubE 8)
  liftIO (do
    ensureEq "TERM3 partial data without FIN is discarded on reset (StreamHandle.read returns reset directly)"
      (.ok (.reset partialCodeE) : Except DriverError ReadResult) readEReset1
    ensureEq "TERM3 control StreamHandle.read repeats reset" 
      (.ok (.reset partialCodeE) : Except DriverError ReadResult) readEReset2)
  shutdownPair "TERM3" hc pair.client pair.serverConn pair.server

/-! ## TERM4 — local close precedence, send-side independence and no .stopped terminal control -/

private def term4Program : IOAsync Unit := do
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let files ← liftIO readCredentials
  pureHookControl hc files
  let _lane ← currentLane
  let peerStopC : Nat := 0x61
  let localStopC : Nat := 0x62
  let peerStopD : Nat := 0x63
  let localStopD : Nat := 0x64
  let responseA := "term4-response-A"
  let partialB := "term4-partial-B"
  let responseD := "term4-response-D"
  let stageRef ← liftIO (IO.mkRef (999 : Nat))
  let sARef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sBRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sCRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let sDRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let finSeenARef ← liftIO (IO.mkRef false)
  let partialSeenBRef ← liftIO (IO.mkRef false)
  let finSeenDRef ← liftIO (IO.mkRef false)
  let stopSeenDRef ← liftIO (IO.mkRef false)
  let takeA1Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let takeA2Ref ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapARef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let takeBRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let snapBRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let takeCRef ← liftIO (IO.mkRef (none : Option TakeDataResult))
  let stopCRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let snapCRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let snapDRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let snapDSeenRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    if !(← finSeenARef.get) then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.finReceived then finSeenARef.set true
          | none => pure ()
      | none => pure ()
    if !(← partialSeenBRef.get) then
      match ← sBRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.recvAvailable > 0 then partialSeenBRef.set true
          | none => pure ()
      | none => pure ()
    if !(← finSeenDRef.get) then
      match ← sDRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap => if snap.finReceived then finSeenDRef.set true
          | none => pure ()
      | none => pure ()
    if !(← stopSeenDRef.get) then
      match ← sDRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.stopSendingReceived == some peerStopD then
                stopSeenDRef.set true
                snapDRef.set (some snap)
          | none => pure ()
      | none => pure ()
    let stage ← stageRef.get
    if stage == 1 then
      match ← sARef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.closed then
                let first ← TurnContext.takeData ctx sid 64
                let second ← TurnContext.takeData ctx sid 64
                let snapAfter ← snapshotOf ctx sid
                takeA1Ref.set (some first)
                takeA2Ref.set (some second)
                snapARef.set snapAfter
                stageRef.set 2
          | none => pure ()
      | none => pure ()
    else if stage == 3 then
      match ← sBRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.closed then
                let result ← TurnContext.takeData ctx sid 64
                let snapAfter ← snapshotOf ctx sid
                takeBRef.set (some result)
                snapBRef.set snapAfter
                stageRef.set 4
          | none => pure ()
      | none => pure ()
    else if stage == 5 then
      match ← sCRef.get with
      | some sid =>
          match ← snapshotOf ctx sid with
          | some snap =>
              if snap.stopSendingReceived == some peerStopC then
                let first ← TurnContext.takeData ctx sid 8
                let stopResult ← TurnContext.stopSending ctx sid localStopC
                let snapAfter ← snapshotOf ctx sid
                takeCRef.set (some first)
                stopCRef.set (some stopResult)
                snapCRef.set snapAfter
                stageRef.set 6
          | none => pure ()
      | none => pure ()
    else if stage == 7 then
      match ← sDRef.get with
      | some sid =>
          snapDSeenRef.set (← snapshotOf ctx sid)
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePair hc files 2000 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  -- Stream A: local close precedes an unread complete response for both takeData and StreamHandle.read.
  let (pubA, srvA) ← revealAcceptedBidi "TERM4 A" pair
  let sA := StreamHandle.streamId pubA
  liftIO (sARef.set (some sA))
  let _ ← mustDriver "TERM4 server write complete response A"
    (StreamHandle.write srvA (bytesOf responseA))
  let _ ← mustDriver "TERM4 server flush complete response A" (StreamHandle.flush srvA)
  let _ ← mustDriver "TERM4 server finish complete response A" (StreamHandle.finish srvA)
  let _ ← awaitCondition 24 (liveBarrier "TERM4 A fin" pair.client)
    (do pure (← liftIO finSeenARef.get))
  let finA ← liftIO finSeenARef.get
  liftIO (ensure "TERM4 complete response A reached client before local close" finA)
  let closeA ← captureDriver (StreamHandle.close pubA)
  liftIO (ensureEq "TERM4 local StreamHandle.close A resolves .ok ()"
    (.ok () : Except DriverError Unit) closeA)
  liftIO (stageRef.set 1)
  let takeA1 ← awaitRefValue "TERM4 takeData A after local close" 24
    (liveBarrier "TERM4 takeData A" pair.client) takeA1Ref
  let takeA2 ← expectToken "TERM4 takeData A second" (← liftIO takeA2Ref.get)
  let snapA ← expectToken "TERM4 snapshot A after local close" (← liftIO snapARef.get)
  let readAErr ← captureDriver (StreamHandle.read pubA 8)
  liftIO (do
    expectTakeDataEq "TERM4 local close takes precedence over unread complete response (takeData)"
      (.closed .handleClosed) takeA1
    expectTakeDataEq "TERM4 takeData after handleClosed terminal returns .empty" .empty takeA2
    ensure "TERM4 local close snapshot reports the stream localClosed and closed"
      (snapA.localClosed && snapA.closed)
    ensureEq "TERM4 local close takes precedence for StreamHandle.read"
      (.error .handleClosed : Except DriverError ReadResult) readAErr)
  -- Stream B: partial unread data without FIN is discarded on local close.
  let (pubB, srvB) ← revealAcceptedBidi "TERM4 B" pair
  let sB := StreamHandle.streamId pubB
  liftIO (sBRef.set (some sB))
  let _ ← mustDriver "TERM4 server write partial B"
    (StreamHandle.write srvB (bytesOf partialB))
  let _ ← mustDriver "TERM4 server flush partial B" (StreamHandle.flush srvB)
  let _ ← awaitCondition 24 (liveBarrier "TERM4 partial B" pair.client)
    (do pure (← liftIO partialSeenBRef.get))
  let partialBSeen ← liftIO partialSeenBRef.get
  liftIO (ensure "TERM4 partial B data reached client before local close" partialBSeen)
  let closeB ← captureDriver (StreamHandle.close pubB)
  liftIO (ensureEq "TERM4 local StreamHandle.close B resolves .ok ()"
    (.ok () : Except DriverError Unit) closeB)
  liftIO (stageRef.set 3)
  let takeB ← awaitRefValue "TERM4 takeData B after local close" 24
    (liveBarrier "TERM4 takeData B" pair.client) takeBRef
  let snapB ← expectToken "TERM4 snapshot B after local close" (← liftIO snapBRef.get)
  liftIO (do
    expectTakeDataEq "TERM4 local close discards partial unread data (takeData handleClosed)"
      (.closed .handleClosed) takeB
    ensure "TERM4 snapshot B reports the stream closed after partial discard" snapB.closed)
  -- Stream C: local TurnContext.stopSending after peer STOP_SENDING succeeds without a read terminal.
  let (pubC, srvC) ← revealAcceptedBidi "TERM4 C" pair
  let sC := StreamHandle.streamId pubC
  liftIO (sCRef.set (some sC))
  liftIO (stageRef.set 5)
  let stopC ← captureDriver (StreamHandle.stopSending srvC peerStopC)
  liftIO (ensureEq "TERM4 server STOP_SENDING C resolves .ok ()"
    (.ok () : Except DriverError Unit) stopC)
  let takeC ← awaitRefValue "TERM4 C stop stage" 24
    (liveBarrier "TERM4 stop C" pair.client) stopCRef
  let takeCValue ← expectToken "TERM4 takeData C after peer STOP_SENDING"
    (← liftIO takeCRef.get)
  let snapC ← expectToken "TERM4 snapshot C after local stopSending" (← liftIO snapCRef.get)
  liftIO (do
    expectTakeDataEq "TERM4 peer STOP_SENDING never delivers TakeDataResult.stopped"
      .empty takeCValue
    ensureEq "TERM4 local TurnContext.stopSending succeeds after peer STOP_SENDING"
      (.ok () : Except DriverError Unit) takeC
    ensureEq "TERM4 snapshot C records local stopSendingSent code"
      (some localStopC : Option Nat) snapC.stopSendingSent
    ensureEq "TERM4 snapshot C retains peer stopSendingReceived code"
      (some peerStopC : Option Nat) snapC.stopSendingReceived
    ensure "TERM4 peer STOP_SENDING does not close stream C"
      (!snapC.peerClosed && !snapC.closed))
  -- Stream D: server response data+FIN is buffered unread, then peer STOP_SENDING arrives;
  -- the directional read view delivers the response (never .streamStopped).
  let (pubD, srvD) ← revealAcceptedBidi "TERM4 D" pair
  let sD := StreamHandle.streamId pubD
  liftIO (sDRef.set (some sD))
  let _ ← mustDriver "TERM4 server write response D" (StreamHandle.write srvD (bytesOf responseD))
  let _ ← mustDriver "TERM4 server flush response D" (StreamHandle.flush srvD)
  let _ ← mustDriver "TERM4 server finish response D" (StreamHandle.finish srvD)
  let _ ← awaitCondition 24 (liveBarrier "TERM4 fin D" pair.client)
    (do pure (← liftIO finSeenDRef.get))
  let finDSeen ← liftIO finSeenDRef.get
  liftIO (ensure "TERM4 complete response D observed before peer STOP_SENDING" finDSeen)
  let stopD ← captureDriver (StreamHandle.stopSending srvD peerStopD)
  liftIO (ensureEq "TERM4 server STOP_SENDING D resolves .ok ()"
    (.ok () : Except DriverError Unit) stopD)
  let _ ← awaitCondition 24 (liveBarrier "TERM4 stop D" pair.client)
    (do pure (← liftIO stopSeenDRef.get))
  let stopDSeen ← liftIO stopSeenDRef.get
  liftIO (ensure "TERM4 peer STOP_SENDING D observed after buffered response" stopDSeen)
  let readerD ← liftIO (LeanIn.Net.BufReader.create readView pubD)
  let readDRes ← captureDriver
    (LeanIn.Net.BufReader.read readerD responseD.length.toUInt64)
  liftIO (expectViewReadEq
    "TERM4 directional readView returns exact peer response bytes after peer STOP_SENDING"
    (.ok (some (bytesOfBA responseD))) readDRes)
  let readDEof ← captureDriver (LeanIn.Net.BufReader.read readerD 1)
  liftIO (expectViewReadEq "TERM4 directional readView after response FIN returns .ok none"
    (.ok none) readDEof)
  let publicStopD ← captureDriver (StreamHandle.stopSending pubD localStopD)
  liftIO (ensureEq "TERM4 public StreamHandle.stopSending succeeds after peer STOP_SENDING"
    (.ok () : Except DriverError Unit) publicStopD)
  liftIO (stageRef.set 7)
  liveBarrier "TERM4 snapshot D" pair.client
  let snapD ← awaitRefValue "TERM4 snapshot D after public stopSending" 16
    (liveBarrier "TERM4 snapshot D" pair.client) snapDSeenRef
  liftIO (do
    ensureEq "TERM4 public stopSending records local stopSendingSent code"
      (some localStopD : Option Nat) snapD.stopSendingSent
    ensureEq "TERM4 public stopSending keeps peer stopSendingReceived code"
      (some peerStopD : Option Nat) snapD.stopSendingReceived)
  let snapDBefore ← expectToken "TERM4 snapshot D at STOP_SENDING" (← liftIO snapDRef.get)
  liftIO (do
    ensureEq "TERM4 D snapshot at STOP_SENDING records peer code"
      (some peerStopD : Option Nat) snapDBefore.stopSendingReceived
    ensure "TERM4 D snapshot at STOP_SENDING keeps buffered complete response readable"
      (snapDBefore.finReceived && snapDBefore.recvAvailable == responseD.length
        && !snapDBefore.closed))
  shutdownPair "TERM4" hc pair.client pair.serverConn pair.server

def group : CheckGroup :=
  { name := "contract/drv-term1"
    cases := []
    ioCases :=
      [ checkIO "TERM1 peer STOP_SENDING is send-side-only on bidi/uni while response data+FIN and local stopSending remain valid"
          (runScenario "TERM1" term1Program),
        checkIO "TERM2 complete response data+FIN precedes peer connection close and idle timeout terminals across takeData, StreamHandle.read and parked reads"
          (runScenario "TERM2" term2Program),
        checkIO "TERM3 complete response data+FIN precedes peer RESET_STREAM while partial unread data without FIN is discarded"
          (runScenario "TERM3" term3Program),
        checkIO "TERM4 local close precedence, send-side independence, directional readView response and no .stopped terminal"
          (runScenario "TERM4" term4Program) ] }

end TerminalSemantics
end Contracts
end QuicDriverCheck
