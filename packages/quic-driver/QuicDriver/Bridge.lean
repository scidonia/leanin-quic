import QuicDriver.Types
import Quic.Connection.Engine
import QuicLeanin.Driver
import QuicTls

/-!
# Pure handshake trace seam and native TLS transition bridge

The pure connection engine consumes a `Quic.Handshake` value. This module supplies a scripted
trace implementation of that seam over `QuicTls.adapter`: a pure transition that needs a native
TLS operation records the request and returns neutral success, and the IO fixed-point executor
performs only the first unresolved request through the adapter, records its outcome, and re-runs
the transition from its pre-transition state until no request remains unresolved. Every native
operation therefore executes exactly once in the engine's order, and no native call is made
speculatively.

Open-state received datagrams are processed packet by packet and with the fixed point applied to
one `applyOnePacket` at a time, so keys installed by an earlier coalesced packet are committed
before the next packet is decoded. The driver owns the native session lifetime: `free` is called
exactly once per opened session when the connection closes or the loop tears it down, and on a
`create` failure after a native start opened a session.

Adapter refusals that map to a `Quic.HandshakeError` (including the alert-valued binding refusals
for ALPN, cipher suite, and missing transport parameters) are returned through the trace so the
engine maps them to the exact close code. All other adapter refusals short-circuit the bridge and
surface as `DriverError.tls` with the original `QuicTls.Error`, without fabricating a close code.
-/

namespace QuicDriver
namespace Bridge

/-- One native TLS operation requested by a pure handshake transition. -/
inductive OpRequest where
  | start (config : Quic.HandshakeConfig)
  | feed (phase : Quic.TlsPhase) (data : Quic.Bytes)
  | drain
  | abort
  deriving Repr, DecidableEq, BEq

/-- A recorded outcome of one native TLS operation. -/
inductive OpOutcome where
  | events (events : List Quic.HandshakeEvent)
  | handshakeError (cause : Quic.HandshakeError)
  deriving Repr, DecidableEq, BEq

/-- A recorded native outcome paired with the request it answers. -/
structure OpRecord where
  request : OpRequest
  outcome : OpOutcome
  deriving Repr, DecidableEq, BEq

/-- The pure session state of the scripted trace handshake: candidate native outcomes for the
current transition and the requests that remain unresolved. -/
structure Trace where
  results : List OpRecord := []
  pending : List OpRequest := []
  deriving Repr, DecidableEq, BEq

private def takeMatching (request : OpRequest) :
    List OpRecord → Option (OpRecord × List OpRecord)
  | [] => none
  | record :: rest =>
      if record.request == request then
        some (record, rest)
      else
        match takeMatching request rest with
        | none => none
        | some (found, remaining) => some (found, record :: remaining)

private def applyRecord (record : OpRecord) (remaining : List OpRecord) :
    Except Quic.HandshakeError (Trace × List Quic.HandshakeEvent) :=
  match record.outcome with
  | .events events => .ok ({ results := remaining, pending := [] }, events)
  | .handshakeError cause => .error cause

private def consume (trace : Trace) (request : OpRequest) :
    Except Quic.HandshakeError (Trace × List Quic.HandshakeEvent) :=
  match takeMatching request trace.results with
  | some (record, remaining) => applyRecord record remaining
  | none => .ok ({ trace with pending := trace.pending ++ [request] }, [])

/-- The pure `Quic.Handshake` seam over recorded native outcomes. `start` takes its candidate
outcomes from the transition-scoped value because `Handshake.start` receives no session state;
the remaining operations consume the trace carried in the engine state. -/
def traceHandshake (startResults : List OpRecord) : Quic.Handshake Trace where
  start := fun config =>
    let request := OpRequest.start config
    match takeMatching request startResults with
    | some (record, remaining) => applyRecord record remaining
    | none => .ok ({ results := startResults, pending := [request] }, [])
  feed := fun trace phase data => consume trace (OpRequest.feed phase data)
  drain := fun trace => consume trace .drain
  abort := fun trace => consume trace .abort

/-- The native session and adapter for one connection. `sessionRef` holds the opened session
exactly while it is owned by the driver and has not been freed. -/
structure Context where
  adapter : QuicTls.Adapter
  engineConfig : Quic.Connection.Engine.Config
  credentials : TlsCredentials
  sessionRef : IO.Ref (Option QuicTls.Session)

/-- Create the native bridge context for one engine configuration. No native session is opened
and no credential file is read until a `start` request is executed. -/
def Context.new (config : Quic.Connection.Engine.Config) (credentials : TlsCredentials) :
    IO Context := do
  let sessionRef ← IO.mkRef (none : Option QuicTls.Session)
  pure
    { adapter := QuicTls.adapter
      engineConfig := config
      credentials := credentials
      sessionRef := sessionRef }

private def tlsConfigOf (ctx : Context) : QuicTls.Config :=
  let binding := Quic.Connection.Engine.tlsConfigOf ctx.engineConfig
  { binding := binding
    host := ctx.credentials.host
    caFile := ctx.credentials.caFile
    clientCertFile := ctx.credentials.clientCertFile
    clientKeyFile := ctx.credentials.clientKeyFile
    serverCertFile := ctx.credentials.serverCertFile
    serverKeyFile := ctx.credentials.serverKeyFile
    postHandshakeAuth := ctx.credentials.postHandshakeAuth }

private def handshakeConfigMatches (ctx : Context) (actual : Quic.HandshakeConfig) : Bool :=
  match Quic.makeHandshakeConfig (Quic.Connection.Engine.tlsConfigOf ctx.engineConfig) with
  | .ok expected => expected == actual
  | .error _ => false

/-- Map an adapter refusal to either a trace handshake error or a short-circuit driver TLS
error. The alert-valued binding refusals map to `HandshakeError.alert` with the exact alert byte
preserving `Quic.closeErrorCode`; all other binding and native refusals keep their original
`QuicTls.Error`. -/
private def mapTlsError (cause : QuicTls.Error) :
    Except DriverError OpOutcome :=
  match cause.toHandshakeError with
  | some error => .ok (.handshakeError error)
  | none =>
      match cause.toTlsError with
      | some .alpnNotNegotiated =>
          .ok (.handshakeError (.alert 0x78))
      | some .cipherSuiteNotAllowed =>
          .ok (.handshakeError (.alert 0x2f))
      | some .missingTransportParametersExtension =>
          .ok (.handshakeError (.alert 0x6d))
      | _ => .error (.tls cause)

private def performRequest (ctx : Context) (request : OpRequest) :
    IO (Except DriverError OpOutcome) := do
  match request with
  | .start config =>
      if !handshakeConfigMatches ctx config then
        pure (.error (.invalidConfiguration
          "handshake configuration does not match the engine configuration"))
      else
        match ← ctx.adapter.start (tlsConfigOf ctx) with
        | .ok (session, events) =>
            ctx.sessionRef.set (some session)
            pure (.ok (.events events))
        | .error cause => pure (mapTlsError cause)
  | .feed phase data =>
      match ← ctx.sessionRef.get with
      | none => pure (.error (.endpoint "TLS session is not open for feed"))
      | some session =>
          match ← ctx.adapter.feed session phase data with
          | .ok events => pure (.ok (.events events))
          | .error cause => pure (mapTlsError cause)
  | .drain =>
      match ← ctx.sessionRef.get with
      | none => pure (.error (.endpoint "TLS session is not open for drain"))
      | some session =>
          match ← ctx.adapter.drain session with
          | .ok events => pure (.ok (.events events))
          | .error cause => pure (mapTlsError cause)
  | .abort =>
      match ← ctx.sessionRef.get with
      | none => pure (.error (.endpoint "TLS session is not open for abort"))
      | some session =>
          match ← ctx.adapter.abort session with
          | .ok events => pure (.ok (.events events))
          | .error cause => pure (mapTlsError cause)

/-- Free the native session if one is open. Idempotent: the reference is cleared before the
adapter call, so every opened session is freed exactly once. -/
def freeSession (ctx : Context) : IO Unit := do
  match ← ctx.sessionRef.get with
  | none => pure ()
  | some session =>
      ctx.sessionRef.set none
      ctx.adapter.free session

private def pendingRequests (state : Quic.Connection.Engine.State Trace) : List OpRequest :=
  match state.session with
  | some trace => trace.pending
  | none => []

private def clearTrace (state : Quic.Connection.Engine.State Trace) :
    Quic.Connection.Engine.State Trace :=
  match state.session with
  | some _ => { state with session := some { results := [], pending := [] } }
  | none => state

private def seedTrace (state : Quic.Connection.Engine.State Trace) (candidates : List OpRecord) :
    Quic.Connection.Engine.State Trace :=
  match state.session with
  | some _ => { state with session := some { results := candidates, pending := [] } }
  | none => state

/-- Outcome of one fixed-point transition: a converged state and action list with the number of
native operations executed, a pure engine refusal with that count, or a driver-level failure. -/
inductive FixedResult where
  | ok (state : Quic.Connection.Engine.State Trace)
       (actions : List Quic.Connection.Engine.Action) (nativeCount : Nat)
  | pureError (cause : Quic.ConnectionError) (nativeCount : Nat)
  | failed (error : DriverError)

private partial def fixedPoint (ctx : Context) (initialCount : Nat)
    (run : List OpRecord → Except Quic.ConnectionError
      (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action)) :
    IO FixedResult := do
  let rec go (candidates : List OpRecord) (count : Nat) : IO FixedResult := do
    match run candidates with
    | .error cause => pure (.pureError cause count)
    | .ok (state, actions) =>
        match pendingRequests state with
        | [] => pure (.ok (clearTrace state) actions count)
        | request :: _ =>
            match ← performRequest ctx request with
            | .error error => pure (.failed error)
            | .ok outcome =>
                let record : OpRecord :=
                  match outcome with
                  | .events events => { request := request, outcome := .events events }
                  | .handshakeError cause =>
                      { request := request, outcome := .handshakeError cause }
                go (candidates ++ [record]) (count + 1)
  go [] initialCount

private def transitionError (cause : Quic.ConnectionError) (nativeCount : Nat) : DriverError :=
  if nativeCount == 0 then
    .engine cause
  else
    .endpoint s!"driver bridge transition failed after native handshake operations: {reprStr cause}"

private def finishOpen (prim : Quic.CryptoPrimitives) (now : Quic.Time)
    (state : Quic.Connection.Engine.State Trace)
    (actions : List Quic.Connection.Engine.Action) (nativeCount : Nat) :
    Except DriverError (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action) :=
  match Quic.Connection.Engine.flushAfterOpenHandler prim now (.ok (state, actions)) with
  | .error cause => .error (transitionError cause nativeCount)
  | .ok (state', actions') => .ok (clearTrace state', actions')

private def finishOpenWithDrain (prim : Quic.CryptoPrimitives) (now : Quic.Time)
    (state : Quic.Connection.Engine.State Trace)
    (actions : List Quic.Connection.Engine.Action) (nativeCount : Nat) :
    Except DriverError (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action) :=
  match Quic.Connection.Engine.drainAfterReceive prim now state actions with
  | .error cause => .error (transitionError cause nativeCount)
  | .ok (state', actions') => finishOpen prim now state' actions' nativeCount

private partial def processPacketList (ctx : Context) (prim : Quic.CryptoPrimitives)
    (tlsConfig : Quic.TlsConfig) (now : Quic.Time)
    (state : Quic.Connection.Engine.State Trace)
    (actions : List Quic.Connection.Engine.Action)
    (ackSpaces : List Quic.Connection.Engine.PacketNumberSpace)
    (packets : List Quic.Connection.Engine.DecodedPacket) (count : Nat) :
    IO FixedResult := do
  match packets with
  | [] =>
      match Quic.Connection.Engine.emitAcks prim now state actions ackSpaces with
      | .error cause => pure (.pureError cause count)
      | .ok (state', actions') => pure (.ok state' actions' count)
  | pkt :: rest =>
      if state.status == .closed then
        pure (.ok state actions count)
      else
        let result ← fixedPoint ctx count fun candidates =>
          let seeded := seedTrace state candidates
          Quic.Connection.Engine.applyOnePacket prim (traceHandshake []) tlsConfig now seeded pkt
        match result with
        | .ok state' actions' count' =>
            processPacketList ctx prim tlsConfig now state' (actions ++ actions')
              (Quic.Connection.Engine.noteAckSpace ackSpaces pkt) rest count'
        | .pureError cause count' => pure (.pureError cause count')
        | .failed error => pure (.failed error)

private partial def processIncremental (ctx : Context) (prim : Quic.CryptoPrimitives)
    (tlsConfig : Quic.TlsConfig) (now : Quic.Time) (fuel : Nat)
    (remaining : Quic.Bytes) (state : Quic.Connection.Engine.State Trace)
    (actions : List Quic.Connection.Engine.Action)
    (ackSpaces : List Quic.Connection.Engine.PacketNumberSpace) (count : Nat) :
    IO FixedResult := do
  if state.status == .closed then
    pure (.ok state actions count)
  else
    match remaining with
    | [] =>
        match Quic.Connection.Engine.emitAcks prim now state actions ackSpaces with
        | .error cause => pure (.pureError cause count)
        | .ok (state', actions') => pure (.ok state' actions' count)
    | _ :: _ =>
        match fuel with
        | 0 => pure (.pureError (.codec .truncated) count)
        | fuel + 1 =>
            match Quic.Connection.Engine.decodeFirstPacket prim state remaining with
            | .error cause => pure (.pureError cause count)
            | .ok (pkt, rest) =>
                let result ← fixedPoint ctx count fun candidates =>
                  let seeded := seedTrace state candidates
                  Quic.Connection.Engine.applyOnePacket prim (traceHandshake []) tlsConfig now
                    seeded pkt
                match result with
                | .ok state' actions' count' =>
                    processIncremental ctx prim tlsConfig now fuel rest state'
                      (actions ++ actions')
                      (Quic.Connection.Engine.noteAckSpace ackSpaces pkt) count'
                | .pureError cause count' => pure (.pureError cause count')
                | .failed error => pure (.failed error)

private def runOpenReceive (ctx : Context) (prim : Quic.CryptoPrimitives) (now : Quic.Time)
    (base : Quic.Connection.Engine.State Trace) (bytes : Quic.Bytes) :
    IO (Except DriverError
      (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action)) := do
  if bytes = [] then
    pure (.error (.engine (.codec .truncated)))
  else
    let tlsConfig := Quic.Connection.Engine.tlsConfigOf base.config
    if bytes.length < 1200 then
      match Quic.Connection.Engine.decodeDatagram prim base bytes with
      | .error cause => pure (.error (.engine cause))
      | .ok packets =>
          if packets.any (fun pkt => pkt.space == .initial) then
            pure (finishOpen prim now base [] 0)
          else
            let accepted0 : Quic.Connection.Engine.State Trace :=
              { base with
                  bytesReceived := base.bytesReceived + bytes.length
                  currentTime := now }
            let accepted := Quic.Connection.Engine.State.touchActivity accepted0 now
            match Quic.Connection.Engine.releaseHeldSends prim now accepted [] with
            | .error cause => pure (.error (.engine cause))
            | .ok (stRel, relActs) =>
                let result ← processPacketList ctx prim tlsConfig now stRel relActs [] packets 0
                pure (match result with
                  | .ok state actions count => finishOpenWithDrain prim now state actions count
                  | .pureError cause count => .error (transitionError cause count)
                  | .failed error => .error error)
    else
      let accepted0 : Quic.Connection.Engine.State Trace :=
        { base with
            bytesReceived := base.bytesReceived + bytes.length
            currentTime := now }
      let accepted := Quic.Connection.Engine.State.touchActivity accepted0 now
      match Quic.Connection.Engine.releaseHeldSends prim now accepted [] with
      | .error cause => pure (.error (.engine cause))
      | .ok (stRel, relActs) =>
          let result ← processIncremental ctx prim tlsConfig now (bytes.length + 1) bytes
            stRel relActs [] 0
          pure (match result with
            | .ok state actions count => finishOpenWithDrain prim now state actions count
            | .pureError cause count => .error (transitionError cause count)
            | .failed error => .error error)

private def runGenericStep (ctx : Context) (prim : Quic.CryptoPrimitives) (now : Quic.Time)
    (base : Quic.Connection.Engine.State Trace) (event : Quic.Connection.Engine.Event) :
    IO (Except DriverError
      (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action)) := do
  let result ← fixedPoint ctx 0 fun candidates =>
    let seeded := seedTrace base candidates
    Quic.Connection.Engine.step prim (traceHandshake []) now seeded event
  pure (match result with
    | .ok state actions _ => .ok (state, actions)
    | .pureError cause count => .error (transitionError cause count)
    | .failed error => .error error)

/-- Create a connection engine state through the fixed-point transition executor and its native
TLS start/drain operations. On failure after a native session was opened, the session is freed
before the error is returned. -/
def create (ctx : Context) (prim : Quic.CryptoPrimitives) :
    IO (Except DriverError
      (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action)) := do
  let config := ctx.engineConfig
  let result ← fixedPoint ctx 0 fun candidates =>
    Quic.Connection.Engine.create config prim (traceHandshake candidates)
  match result with
  | .ok state actions _ => pure (.ok (state, actions))
  | .pureError cause _ =>
      freeSession ctx
      pure (.error (.engine cause))
  | .failed error =>
      freeSession ctx
      pure (.error error)

/-- Advance one connection by one engine event at explicit time `now` through the fixed-point
transition executor. Open-state received datagrams are processed packet by packet with the fixed
point applied per packet; other events use the engine step directly. -/
def step (ctx : Context) (prim : Quic.CryptoPrimitives) (now : Quic.Time)
    (state : Quic.Connection.Engine.State Trace) (event : Quic.Connection.Engine.Event) :
    IO (Except DriverError
      (Quic.Connection.Engine.State Trace × List Quic.Connection.Engine.Action)) := do
  match event with
  | .receiveDatagram bytes =>
      match state.status with
      | .handshaking | .established =>
          runOpenReceive ctx prim now state bytes
      | _ => runGenericStep ctx prim now state event
  | _ => runGenericStep ctx prim now state event

end Bridge
end QuicDriver
