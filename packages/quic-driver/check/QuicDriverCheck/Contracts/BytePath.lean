import QuicDriverCheck
import QuicDriverCheck.Contracts.Support

/-!
# BYTE — owned `ByteArray` send buffers, ByteArray-first writes, and chunk slicing

Public consumer behavior of the additive `StreamHandle.writeOwned` and
`StreamHandle.writeBytes` APIs over real loopback LeanIn UDP endpoints and real TLS 1.3:
owned-chunk buffering with empty-chunk skipping and caller-mutation isolation,
all-or-nothing over-bound refusal without buffer mutation, byte-identical peer delivery through
the ByteArray-first and legacy list write paths, and a live-hook mid-chunk credit slice with
exact suffix and FIN delivery.
-/

namespace QuicDriverCheck
namespace Contracts
namespace BytePath

open QuicDriver
open QuicDriverCheck
open QuicDriverCheck.Contracts

private def idleMs : Nat := 2000
private def smallBound : Nat := 8

private def bytesOfBA (text : String) : ByteArray := text.toUTF8

private def byteArrayText (bytes : ByteArray) : String :=
  "[" ++ String.intercalate "," (bytes.toList.map (fun b => toString b.toNat)) ++ "]"

private def ensureByteArrayEq (label : String) (expected observed : ByteArray) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError
      s!"{label}: expected {byteArrayText expected}, observed {byteArrayText observed}")

private def firstByte? (bytes : ByteArray) : Option UInt8 := bytes.toList[0]?

private def expectToken {α : Type} (label : String) (value : Option α) : IOAsync α := do
  match value with
  | some found => pure found
  | none => throw (.userError s!"{label}: expected some, observed none")

private def expectOkUnit (label : String)
    (action : LeanIn.Task.EAsync DriverError Unit) : IOAsync Unit := do
  let result ← captureDriver action
  liftIO (ensureEq label (.ok () : Except DriverError Unit) result)

private def barrier (client : ConnectionHandle) : IOAsync Unit := do
  let _ ← captureDriver (ConnectionHandle.waitEstablished client)
  pure ()

private partial def awaitCondition (fuel : Nat) (step : IOAsync Unit)
    (check : IOAsync Bool) : IOAsync Bool := do
  if fuel == 0 then
    check
  else
    let ok ← check
    if ok then
      pure true
    else
      step
      awaitCondition (fuel - 1) step check

private def requestTurnAndBarrier (label : String) (client : ConnectionHandle) :
    IOAsync Unit := do
  let requested ← captureDriver (ConnectionHandle.requestTurn client)
  liftIO (ensureEq s!"{label} requestTurn resolves .ok ()"
    (.ok () : Except DriverError Unit) requested)
  barrier client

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

private def teardown (label : String) (hc : LeanIn.Runtime.HarnessClock) (pair : Pair) :
    IOAsync Unit := do
  let serverConnShutdown ← captureDriver (ConnectionHandle.shutdown pair.serverConn)
  let clientShutdown ← captureDriver (ConnectionHandle.shutdown pair.client)
  let serverClose ← captureDriver (ServerHandle.close pair.server)
  let pending ← liftIO (LeanIn.Runtime.HarnessClock.pending hc)
  liftIO (do
    ensureEq s!"{label}: server connection shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) serverConnShutdown
    ensureEq s!"{label}: client shutdown resolves .ok ()"
      (.ok () : Except DriverError Unit) clientShutdown
    ensureEq s!"{label}: server close resolves .ok ()"
      (.ok () : Except DriverError Unit) serverClose
    ensureEq s!"{label}: no harness timers remain after teardown" (0 : Nat) pending)

/-- Start a server and a client on loopback whose client and server configurations bound each
stream's local send buffer to `bound`, then accept and settle the connection. -/
private def establishBoundPair (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (bound : Nat) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "BYTE Server.start"
    (Server.start
      { serverConfig clock files idleMs with maxSendBufferBytes := bound })
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config :=
    { clientConfig clock files serverAddr idleMs with maxSendBufferBytes := bound }
  liftIO (ensure "BYTE client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "BYTE Client.start" (Client.start config)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "BYTE ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "BYTE client waitEstablished" (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "BYTE server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

/-- Local live-hook pair helper: real loopback server with caller-chosen client-initiated send
limits and a client with `SessionOptions`. -/
private def establishLivePairWithLimits (hc : LeanIn.Runtime.HarnessClock)
    (files : CredentialFiles) (maxData : Nat) (maxStreamDataBidiRemote : Nat)
    (maxStreamsBidi : Nat) (options : SessionOptions) : IOAsync Pair := do
  let clock := LeanIn.Runtime.HarnessClock.clock hc
  let server ← mustDriver "BYTE4 Server.start"
    (Server.start
      (serverConfigWithLimits clock files idleMs maxData maxStreamDataBidiRemote
        maxStreamsBidi))
  let serverAddr ← liftIO (ServerHandle.localAddr server)
  let config := clientConfig clock files serverAddr idleMs
  liftIO (ensure "BYTE4 client configured remoteAddr is the server's bound address"
    (decide (config.remoteAddr = serverAddr)))
  let client ← mustDriver "BYTE4 Client.startWithOptions"
    (Client.startWithOptions config options)
  let clientAddr ← liftIO (ConnectionHandle.localAddr client)
  let serverConn ← mustDriver "BYTE4 ServerHandle.acceptConnection"
    (ServerHandle.acceptConnection server)
  let _ ← mustDriver "BYTE4 client waitEstablished"
    (ConnectionHandle.waitEstablished client)
  let _ ← mustDriver "BYTE4 server connection waitEstablished"
    (ConnectionHandle.waitEstablished serverConn)
  pure { server := server, client := client, serverConn := serverConn,
         serverAddr := serverAddr, clientAddr := clientAddr }

/-! ## BYTE1 — writeOwned buffers owned chunks, skips empty chunks, isolates mutation -/

private def byte1Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let s1 ← mustDriver "BYTE1 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let c1 := bytesOfBA "hello"
  let c2 := bytesOfBA "world"
  let empty := ByteArray.empty
  let chunks : Array ByteArray := #[c1, empty, c2, empty]
  let acceptedResult ← captureDriver (StreamHandle.writeOwned s1 chunks)
  liftIO (ensureEq
    "BYTE1 writeOwned buffers owned chunks all-or-nothing and returns exact non-empty total 10"
    (.ok 10 : Except DriverError Nat) acceptedResult)
  let c1Mutated := c1.set! 0 (UInt8.ofNat 0x58)
  let c2Mutated := c2.set! 0 (UInt8.ofNat 0x58)
  let chunksMutated := (chunks.set! 0 c1Mutated).set! 2 c2Mutated
  liftIO (do
    ensureEq "BYTE1 mutated caller c1 differs at index 0 from original"
      (some (UInt8.ofNat 0x58) : Option UInt8) (firstByte? c1Mutated)
    ensureEq "BYTE1 original caller c1 still reads h (0x68) at index 0"
      (some (UInt8.ofNat 0x68)) (firstByte? c1)
    ensureEq "BYTE1 mutated caller c2 differs at index 0 from original"
      (some (UInt8.ofNat 0x58)) (firstByte? c2Mutated)
    ensureEq "BYTE1 original caller c2 still reads w (0x77) at index 0"
      (some (UInt8.ofNat 0x77)) (firstByte? c2)
    ensure "BYTE1 replaced caller chunks entry 0 differs at index 0"
      (match chunksMutated[0]? with
       | some bytes => bytes == c1Mutated && bytes != c1
       | none => false)
    ensure "BYTE1 replaced caller chunks entry 2 differs at index 0"
      (match chunksMutated[2]? with
       | some bytes => bytes == c2Mutated && bytes != c2
       | none => false))
  let flushRes ← captureDriver (StreamHandle.flush s1)
  let finishRes ← captureDriver (StreamHandle.finish s1)
  liftIO (do
    ensureEq "BYTE1 flush resolves .ok ()" (.ok () : Except DriverError Unit) flushRes
    ensureEq "BYTE1 finish resolves .ok ()" (.ok () : Except DriverError Unit) finishRes)
  let serverS1 ← mustDriver "BYTE1 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE1 accepted streamId equals opener streamId"
    (StreamHandle.streamId s1) (StreamHandle.streamId serverS1))
  let chunks1 ← readChunksUntilFin "BYTE1 server read" serverS1 64
  liftIO (validateChunks "BYTE1 server read" (bytesOf "helloworld") chunks1)
  let afterFin1 ← mustDriver "BYTE1 server read after FIN" (StreamHandle.read serverS1 16)
  liftIO (ensureEq "BYTE1 read after FIN returns .data [] false"
    (ReadResult.data ([] : Quic.Bytes) false) afterFin1)

  let s2 ← mustDriver "BYTE1 open sibling bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  barrier pair.client
  let beforeObs ← observationOf pair.client
  let emptyOwnedRes ← captureDriver (StreamHandle.writeOwned s2 #[])
  let emptyChunksRes ← captureDriver (StreamHandle.writeOwned s2 #[empty, empty])
  let emptyFlushRes ← captureDriver (StreamHandle.flush s2)
  barrier pair.client
  let afterObs ← observationOf pair.client
  liftIO (do
    ensureEq "BYTE1 empty chunk array writeOwned resolves .ok 0"
      (.ok 0 : Except DriverError Nat) emptyOwnedRes
    ensureEq "BYTE1 all-empty chunks writeOwned resolves .ok 0"
      (.ok 0 : Except DriverError Nat) emptyChunksRes
    ensureEq "BYTE1 empty-buffer flush resolves .ok ()"
      (.ok () : Except DriverError Unit) emptyFlushRes
    ensureEq "BYTE1 empty chunks and flush leave datagramsSent unchanged across barrier"
      beforeObs.datagramsSent afterObs.datagramsSent
    ensureEq "BYTE1 empty chunks and flush leave bytesSent unchanged across barrier"
      beforeObs.bytesSent afterObs.bytesSent
    ensureEq "BYTE1 connection stays established after empty chunks"
      Quic.Connection.Engine.Status.established afterObs.status)
  teardown "BYTE1" hc pair

/-! ## BYTE2 — over-bound writeOwned refuses all-or-nothing without mutating the buffer -/

private def byte2Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishBoundPair hc files smallBound
  settleEstablished pair.client pair.serverConn
  let s ← mustDriver "BYTE2 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  expectOkUnit "BYTE2 three-byte writeBytes pre-buffer resolves .ok ()"
    (StreamHandle.writeBytes s (bytesOfBA "abc"))
  let overChunks : Array ByteArray := #[bytesOfBA "12345", bytesOfBA "6789"]
  let overTotal := overChunks.foldl (fun acc (chunk : ByteArray) => acc + chunk.size) 0
  liftIO (do
    ensureEq "BYTE2 over-bound chunk total equals 9" (9 : Nat) overTotal
    ensure "BYTE2 every over-bound chunk fits the bound while the total exceeds it"
      (overChunks.all (fun chunk => chunk.size ≤ smallBound) && overTotal > smallBound))
  let refused ← captureDriver (StreamHandle.writeOwned s overChunks)
  liftIO (ensureEq
    "BYTE2 over-bound writeOwned refuses .error .sendBufferLimitExceeded all-or-nothing"
    (.error .sendBufferLimitExceeded : Except DriverError Nat) refused)
  let deRef ← liftIO (IO.mkRef (none : Option (Except DriverError Nat)))
  let deTask ← spawnAsync do
    let r ← captureDriver (StreamHandle.writeOwned s #[bytesOfBA "de"])
    liftIO (deRef.set (some r))
  let resolved ← awaitCondition 16 (barrier pair.client) (do
    pure ((← liftIO deRef.get).isSome))
  liftIO (ensure
    "BYTE2 accepted suffix write resolves within bounded turn budget without parking" resolved)
  let _ ← awaitAsync deTask
  let deRes ← expectToken "BYTE2 suffix write result" (← liftIO deRef.get)
  liftIO (ensureEq
    "BYTE2 suffix write returns .ok 2 without partial refused bytes or charged bound"
    (.ok 2 : Except DriverError Nat) deRes)
  let flushRes ← captureDriver (StreamHandle.flush s)
  let finishRes ← captureDriver (StreamHandle.finish s)
  liftIO (do
    ensureEq "BYTE2 flush resolves .ok ()" (.ok () : Except DriverError Unit) flushRes
    ensureEq "BYTE2 finish resolves .ok ()" (.ok () : Except DriverError Unit) finishRes)
  let serverS ← mustDriver "BYTE2 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE2 accepted streamId equals opener streamId"
    (StreamHandle.streamId s) (StreamHandle.streamId serverS))
  let chunks ← readChunksUntilFin "BYTE2 server read" serverS 64
  liftIO (validateChunks "BYTE2 server read" (bytesOf "abcde") chunks)
  let afterFin ← mustDriver "BYTE2 server read after FIN" (StreamHandle.read serverS 16)
  liftIO (ensureEq "BYTE2 read after FIN returns .data [] false"
    (ReadResult.data ([] : Quic.Bytes) false) afterFin)
  let closeRes ← captureDriver (StreamHandle.close s)
  let afterClose ← captureDriver (StreamHandle.writeOwned s #[bytesOfBA "x"])
  liftIO (do
    ensureEq "BYTE2 close resolves .ok ()" (.ok () : Except DriverError Unit) closeRes
    ensureEq "BYTE2 writeOwned after close refuses .error .handleClosed"
      (.error .handleClosed : Except DriverError Nat) afterClose)
  teardown "BYTE2" hc pair

/-! ## BYTE3 — writeBytes and legacy list write produce identical peer bytes and FIN -/

private def byte3Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let pair ← establishPair hc files idleMs
  settleEstablished pair.client pair.serverConn
  let sBytes ← mustDriver "BYTE3 open writeBytes stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sList ← mustDriver "BYTE3 open legacy list stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let alphaBA := bytesOfBA "alpha"
  let betaBA := bytesOfBA "beta"
  let gammaBA := bytesOfBA "gamma"
  expectOkUnit "BYTE3 writeBytes alpha resolves .ok ()"
    (StreamHandle.writeBytes sBytes alphaBA)
  let alphaMutated := alphaBA.set! 0 (UInt8.ofNat 0x58)
  liftIO (do
    ensureEq "BYTE3 caller alpha source differs at index 0 after accepted writeBytes"
      (some (UInt8.ofNat 0x58) : Option UInt8) (firstByte? alphaMutated)
    ensureEq "BYTE3 caller alpha original retains a (0x61) at index 0"
      (some (UInt8.ofNat 0x61)) (firstByte? alphaBA))
  expectOkUnit "BYTE3 writeBytes empty resolves .ok ()"
    (StreamHandle.writeBytes sBytes ByteArray.empty)
  expectOkUnit "BYTE3 writeBytes beta resolves .ok ()"
    (StreamHandle.writeBytes sBytes betaBA)
  let betaMutated := betaBA.set! 0 (UInt8.ofNat 0x58)
  expectOkUnit "BYTE3 writeBytes gamma resolves .ok ()"
    (StreamHandle.writeBytes sBytes gammaBA)
  let gammaMutated := gammaBA.set! 0 (UInt8.ofNat 0x58)
  liftIO (do
    ensureEq "BYTE3 mutated beta caller source differs at index 0"
      (some (UInt8.ofNat 0x58) : Option UInt8) (firstByte? betaMutated)
    ensureEq "BYTE3 mutated gamma caller source differs at index 0"
      (some (UInt8.ofNat 0x58)) (firstByte? gammaMutated)
    ensureEq "BYTE3 caller beta original retains b (0x62) at index 0"
      (some (UInt8.ofNat 0x62)) (firstByte? betaBA)
    ensureEq "BYTE3 caller gamma original retains g (0x67) at index 0"
      (some (UInt8.ofNat 0x67)) (firstByte? gammaBA))
  expectOkUnit "BYTE3 legacy list write alpha resolves .ok ()"
    (StreamHandle.write sList (bytesOf "alpha"))
  expectOkUnit "BYTE3 legacy list write empty resolves .ok ()"
    (StreamHandle.write sList (bytesOf ""))
  expectOkUnit "BYTE3 legacy list write beta resolves .ok ()"
    (StreamHandle.write sList (bytesOf "beta"))
  expectOkUnit "BYTE3 legacy list write gamma resolves .ok ()"
    (StreamHandle.write sList (bytesOf "gamma"))
  expectOkUnit "BYTE3 flush writeBytes stream resolves .ok ()" (StreamHandle.flush sBytes)
  expectOkUnit "BYTE3 finish writeBytes stream resolves .ok ()" (StreamHandle.finish sBytes)
  expectOkUnit "BYTE3 flush legacy list stream resolves .ok ()" (StreamHandle.flush sList)
  expectOkUnit "BYTE3 finish legacy list stream resolves .ok ()" (StreamHandle.finish sList)
  let srvFirst ← mustDriver "BYTE3 server accept first stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let srvSecond ← mustDriver "BYTE3 server accept second stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  let idBytes := StreamHandle.streamId sBytes
  let idList := StreamHandle.streamId sList
  let (srvBytes, srvList) :=
    if StreamHandle.streamId srvFirst == idBytes && StreamHandle.streamId srvSecond == idList then
      (srvFirst, srvSecond)
    else if StreamHandle.streamId srvFirst == idList
        && StreamHandle.streamId srvSecond == idBytes then
      (srvSecond, srvFirst)
    else
      (srvFirst, srvSecond)
  liftIO (do
    ensureEq "BYTE3 server accepts writeBytes stream id" idBytes (StreamHandle.streamId srvBytes)
    ensureEq "BYTE3 server accepts legacy list stream id" idList (StreamHandle.streamId srvList))
  let chunksBytes ← readChunksUntilFin "BYTE3 server read writeBytes stream" srvBytes 64
  let chunksList ← readChunksUntilFin "BYTE3 server read legacy list stream" srvList 64
  let expected := bytesOf "alphabetagamma"
  let combinedBytes := chunksBytes.foldl (fun acc chunk => acc ++ chunk.1) []
  let combinedList := chunksList.foldl (fun acc chunk => acc ++ chunk.1) []
  liftIO (do
    validateChunks "BYTE3 server read writeBytes stream" expected chunksBytes
    validateChunks "BYTE3 server read legacy list stream" expected chunksList
    ensureEq "BYTE3 writeBytes and legacy list peer bytes equal each other"
      combinedBytes combinedList)
  let afterBytes ← mustDriver "BYTE3 read after FIN on writeBytes stream"
    (StreamHandle.read srvBytes 16)
  let afterList ← mustDriver "BYTE3 read after FIN on legacy list stream"
    (StreamHandle.read srvList 16)
  let clientObs ← observationOf pair.client
  let serverObs ← observationOf pair.serverConn
  liftIO (do
    ensureEq "BYTE3 writeBytes stream read after FIN returns .data [] false"
      (ReadResult.data ([] : Quic.Bytes) false) afterBytes
    ensureEq "BYTE3 legacy list stream read after FIN returns .data [] false"
      (ReadResult.data ([] : Quic.Bytes) false) afterList
    ensureEq "BYTE3 client connection remains established until teardown"
      Quic.Connection.Engine.Status.established clientObs.status
    ensureEq "BYTE3 server connection remains established until teardown"
      Quic.Connection.Engine.Status.established serverObs.status)
  teardown "BYTE3" hc pair

/-! ## BYTE4 — mid-chunk credit slice across buffered writeOwned + TurnContext.flush/finish -/

private def byte4Program : IOAsync Unit := do
  let files ← liftIO readCredentials
  let hc ← liftIO LeanIn.Runtime.HarnessClock.new
  let stageRef ← liftIO (IO.mkRef (0 : Nat))
  let sidRef ← liftIO (IO.mkRef (none : Option Quic.StreamId))
  let flushResRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let flushSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let finishResRef ← liftIO (IO.mkRef (none : Option (Except DriverError Unit)))
  let finishSnapRef ← liftIO (IO.mkRef (none : Option StreamSnapshot))
  let hook : LiveTurnHook := fun ctx _batch => do
    let stage ← stageRef.get
    if stage == 1 then
      stageRef.set 2
      match ← sidRef.get with
      | some sid =>
          let res ← TurnContext.flush ctx sid
          flushResRef.set (some res)
          flushSnapRef.set (← TurnContext.streamSnapshot? ctx sid)
      | none => pure ()
    else if stage == 3 then
      stageRef.set 4
      match ← sidRef.get with
      | some sid =>
          let res ← TurnContext.finish ctx sid
          finishResRef.set (some res)
          finishSnapRef.set (← TurnContext.streamSnapshot? ctx sid)
      | none => pure ()
    pure (.ok ())
  let pair ← establishLivePairWithLimits hc files 64 4 4 { liveHook := some hook }
  settleEstablished pair.client pair.serverConn
  let s ← mustDriver "BYTE4 open client bidi stream"
    (ConnectionHandle.openStream pair.client .bidi)
  let sid := StreamHandle.streamId s
  liftIO (sidRef.set (some sid))
  let buffered ← captureDriver
    (StreamHandle.writeOwned s #[bytesOfBA "abc", bytesOfBA "defg"])
  liftIO (ensureEq "BYTE4 writeOwned buffers both owned chunks and returns .ok 7"
    (.ok 7 : Except DriverError Nat) buffered)
  liftIO (stageRef.set 1)
  requestTurnAndBarrier "BYTE4 flush" pair.client
  let _ ← awaitCondition 16 (barrier pair.client) (do
    pure ((← liftIO flushResRef.get).isSome))
  let flushRes ← expectToken "BYTE4 hook flush result" (← liftIO flushResRef.get)
  let flushSnap ← expectToken "BYTE4 hook flush snapshot" (← liftIO flushSnapRef.get)
  liftIO (do
    ensureEq "BYTE4 TurnContext.flush resolves .ok ()"
      (.ok () : Except DriverError Unit) flushRes
    ensureEq "BYTE4 mid-chunk credit slice leaves 3-byte suffix buffered"
      (3 : Nat) flushSnap.sendBuffered
    ensure "BYTE4 snapshot after partial flush is not finished" (!flushSnap.finished))
  let serverS ← mustDriver "BYTE4 server accepts client stream"
    (ConnectionHandle.acceptStream pair.serverConn)
  liftIO (ensureEq "BYTE4 server accepts matching streamId" sid (StreamHandle.streamId serverS))
  settleEstablished pair.client pair.serverConn
  let obsBeforeRead ← observationOf pair.client
  let firstRead ← mustDriver "BYTE4 server first bounded read" (StreamHandle.read serverS 16)
  liftIO (ensureEq "BYTE4 server first read returns exact 4-byte credit slice without FIN"
    (ReadResult.data (bytesOf "abcd") false) firstRead)
  let creditsAdvanced ← awaitCondition 32 (barrier pair.client) (do
    let obs ← observationOf pair.client
    pure (obs.datagramsReceived > obsBeforeRead.datagramsReceived))
  liftIO (ensure
    "BYTE4 client observation datagramsReceived advances after server read credit update"
    creditsAdvanced)
  liftIO (stageRef.set 3)
  requestTurnAndBarrier "BYTE4 finish" pair.client
  let _ ← awaitCondition 16 (barrier pair.client) (do
    pure ((← liftIO finishResRef.get).isSome))
  let finishRes ← expectToken "BYTE4 hook finish result" (← liftIO finishResRef.get)
  let finishSnap ← expectToken "BYTE4 hook finish snapshot" (← liftIO finishSnapRef.get)
  liftIO (do
    ensureEq "BYTE4 TurnContext.finish resolves .ok ()"
      (.ok () : Except DriverError Unit) finishRes
    ensureEq "BYTE4 finish drains buffered suffix to zero" (0 : Nat) finishSnap.sendBuffered
    ensure "BYTE4 finish snapshot marks finished" finishSnap.finished)
  let secondRead ← mustDriver "BYTE4 server second bounded read" (StreamHandle.read serverS 16)
  liftIO (ensureEq "BYTE4 server second read returns exact 3-byte suffix with FIN"
    (ReadResult.data (bytesOf "efg") true) secondRead)
  let afterFin ← mustDriver "BYTE4 server read after FIN" (StreamHandle.read serverS 16)
  let firstBytes : Quic.Bytes :=
    match firstRead with
    | .data bytes _ => bytes
    | _ => []
  let secondBytes : Quic.Bytes :=
    match secondRead with
    | .data bytes _ => bytes
    | _ => []
  liftIO (do
    ensureEq "BYTE4 concatenated first and second reads equal exact seven sent bytes"
      (bytesOf "abcdefg") (firstBytes ++ secondBytes)
    ensure "BYTE4 FIN appears once and on the final chunk"
      (match firstRead, secondRead with
       | .data _ firstFin, .data _ secondFin => !firstFin && secondFin
       | _, _ => false)
    ensureEq "BYTE4 read after FIN returns .data [] false"
      (ReadResult.data ([] : Quic.Bytes) false) afterFin)
  teardown "BYTE4" hc pair

def group : CheckGroup :=
  { name := "contract/drv-byte1"
    cases := []
    ioCases :=
      [ checkIO "BYTE1 writeOwned buffers owned chunks all-or-nothing, skips empty chunks, and isolates caller mutation"
          (runScenario "BYTE1" byte1Program),
        checkIO "BYTE2 writeOwned refuses an over-bound chunk total with .sendBufferLimitExceeded without mutating the buffer"
          (runScenario "BYTE2" byte2Program),
        checkIO "BYTE3 writeBytes and legacy list write deliver identical wire bytes and FIN for the same payloads"
          (runScenario "BYTE3" byte3Program),
        checkIO "BYTE4 buffered writeOwned chunks drain through TurnContext.flush across a mid-chunk credit slice and finish with exact suffix"
          (runScenario "BYTE4" byte4Program) ] }

end BytePath
end Contracts
end QuicDriverCheck
