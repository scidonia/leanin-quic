import QuicDriver
import QuicCrypto
import QuicTls
import LeanIn
import LeanIn.Net.Udp

/-!
# Shared bench support: options, timing, statistics, async helpers, and byte accounting

This module is imported by the pure microbenchmark module and the live loopback module. It
contains no driver instrumentation: timings come from the Lean monotonic nanosecond clock, and
copy/datagram accounting is derived from operation sizes and public observation counters.
-/

namespace Bench

open QuicDriver

instance [BEq α] [BEq β] : BEq (Except α β) where
  beq a b :=
    match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

abbrev IOAsync := LeanIn.Task.EAsync IO.Error

/-- Run a scenario option alongside the bounded measurement loops. -/
structure Options where
  legs : List Nat := [1, 2, 3, 4, 5]
  warmup : Nat := 50
  iterations : Nat := 300
  sizes : List Nat := [64, 512, 4096, 16384]
  connections : Nat := 1
  deriving Repr, BEq

def liftIO {α : Type} (action : IO α) : IOAsync α :=
  ⟨fun k ctx => do
    try
      let value ← action
      k (.ok value) ctx
    catch error =>
      k (.error error) ctx⟩

def captureDriver {α : Type} (action : LeanIn.Task.EAsync DriverError α) :
    IOAsync (Except DriverError α) :=
  ⟨fun k ctx => action.step (fun result ctx' => k (.ok result) ctx') ctx⟩

def mustDriver {α : Type} (label : String)
    (action : LeanIn.Task.EAsync DriverError α) : IOAsync α := do
  match ← captureDriver action with
  | .ok value => pure value
  | .error error => throw (.userError s!"{label}: {reprStr error}")

def spawnIOAsync {α : Type} (action : IOAsync α) :
    IOAsync (LeanIn.Task.Task (Except IO.Error α)) :=
  LeanIn.Task.MonadAsync.spawn action

def awaitAsync {α : Type} (task : LeanIn.Task.Task (Except IO.Error α)) :
    IOAsync α :=
  LeanIn.Task.Async.await task

def ensure (message : String) (condition : Bool) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

def ensureEq [BEq α] [Repr α] (what : String) (expected observed : α) : IO Unit := do
  if expected == observed then
    pure ()
  else
    throw (IO.userError s!"{what}: expected {reprStr expected}, observed {reprStr observed}")

/-- Monotonic wall-clock nanoseconds currently. -/
def nanoNow : IO Nat := IO.monoNanosNow

/-- Force a `ByteArray` result with an O(1) access to its last byte so construction cannot be
eliminated or deferred past the stop reading. -/
def forceByteArray (value : ByteArray) : Nat :=
  if value.size == 0 then 0
  else value.size + (value.get! (value.size - 1)).toNat

/-- Force a `List UInt8` result to its first constructor cell; Lean's `List` construction is
eager in its tail. -/
def forceList (value : List UInt8) : Nat :=
  match value with
  | [] => 0
  | head :: _ => head.toNat + 1

/-- Time one pure computation, forcing the result with `force` before taking the stop reading,
returning the result and elapsed nanoseconds. The branch prevents the pure computation from
being deferred past the stop reading. -/
def timePureIO {α : Type} (force : α → Nat) (action : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value := action ()
  let observed := force value
  if observed == 4000000000 then
    pure (value, 0)
  else
    let stop ← IO.monoNanosNow
    pure (value, stop - start)

/-- Time one async operation until it settles, returning its value and elapsed nanoseconds. -/
def timeAsync {α : Type} (action : IOAsync α) : IOAsync (α × Nat) := do
  let start ← liftIO IO.monoNanosNow
  let value ← action
  let stop ← liftIO IO.monoNanosNow
  pure (value, stop - start)

/-- Time one typed driver operation, failing loudly on a driver refusal. -/
def timeDriver {α : Type} (label : String)
    (action : LeanIn.Task.EAsync DriverError α) : IOAsync (α × Nat) := do
  let (result, ns) ← timeAsync (captureDriver action)
  match result with
  | .ok value => pure (value, ns)
  | .error error => throw (.userError s!"{label}: unexpected driver error {reprStr error}")

/-- Collect `warmup` ignored and `iterations` kept samples from a synchronous action. -/
partial def collectIoSamples (warmup iterations : Nat)
    (action : Nat → IO Nat) : IO (List Nat) := do
  let mut samples : List Nat := []
  let mut index := 0
  let bound := warmup + iterations
  while index < bound do
    let ns ← action index
    if index >= warmup then
      samples := ns :: samples
    index := index + 1
  pure samples.reverse

/-- Collect `warmup` ignored and `iterations` kept samples from an async action. -/
partial def collectAsyncSamples (warmup iterations : Nat)
    (action : Nat → IOAsync Nat) : IOAsync (List Nat) := do
  let mut samples : List Nat := []
  let mut index := 0
  let bound := warmup + iterations
  while index < bound do
    let ns ← action index
    if index >= warmup then
      samples := ns :: samples
    index := index + 1
  pure samples.reverse

structure Stats where
  count : Nat
  totalNs : Nat
  minNs : Nat
  medianNs : Nat
  p95Ns : Nat
  meanNs : Nat
  maxNs : Nat
  deriving Repr

/-- Summarise raw nanosecond samples. Median is the upper-middle sorted sample; p95 is the
nearest-rank 95th percentile. -/
def statsOf (samples : List Nat) : Stats :=
  let sorted := samples.mergeSort (fun a b => a ≤ b)
  let count := sorted.length
  if count == 0 then
    { count := 0, totalNs := 0, minNs := 0, medianNs := 0, p95Ns := 0,
      meanNs := 0, maxNs := 0 }
  else
    let total := sorted.foldl (fun acc value => acc + value) 0
    let p95Index := (count * 95 + 99) / 100 - 1
    { count := count
      totalNs := total
      minNs := sorted.getD 0 0
      medianNs := sorted.getD (count / 2) 0
      p95Ns := sorted.getD (Nat.min p95Index (count - 1)) 0
      meanNs := total / count
      maxNs := sorted.getD (count - 1) 0 }

def pad3 (value : Nat) : String :=
  if value < 10 then s!"00{value}"
  else if value < 100 then s!"0{value}"
  else toString value

/-- Format `num / den` as a fixed-point decimal with three fractional digits. -/
def fixed3 (num den : Nat) : String :=
  if den == 0 then "0.000"
  else
    let scaled := (num * 1000 + den / 2) / den
    s!"{scaled / 1000}.{pad3 (scaled % 1000)}"

/-- Format one stable `BENCH` record line. -/
def recordLine (leg : Nat) (op : String) (warmup iterations : Nat)
    (fields : List (String × String)) (samples : List Nat) : String :=
  let st := statsOf samples
  let extras := String.join (fields.map fun (key, value) => s!" {key}={value}")
  s!"BENCH leg={leg} op={op} warmup={warmup} iterations={iterations} count={st.count} total_ns={st.totalNs} min_ns={st.minNs} mean_ns={st.meanNs} median_ns={st.medianNs} p95_ns={st.p95Ns} max_ns={st.maxNs}{extras}"

def printRecord (leg : Nat) (op : String) (warmup iterations : Nat)
    (fields : List (String × String)) (samples : List Nat) : IO Unit := do
  IO.println (recordLine leg op warmup iterations fields samples)
  (← IO.getStdout).flush

/-- Print one stable `BENCH` event record that carries workload counters rather than timing
samples. -/
def printEventRecord (leg : Nat) (op : String) (warmup iterations : Nat)
    (fields : List (String × String)) : IO Unit := do
  let extras := String.join (fields.map fun (key, value) => s!" {key}={value}")
  IO.println s!"BENCH leg={leg} op={op} warmup={warmup} iterations={iterations}{extras}"
  (← IO.getStdout).flush

/-! ## Deterministic byte-copy accounting

These formulas mirror the `StreamLocal` buffer operations in `QuicDriver.Stream`: a write of
`n` bytes appends to a buffer of `b` bytes (`buffer ++ bytes`), copying `b + n` bytes; a flush
clear comparing an `f`-byte submitted prefix against a buffer of length `b` compares `f`
bytes and drops the `b - f`-byte suffix. Conversion accounting counts one list/array crossing
per application byte at the boundary and one per wire byte at the datagram boundary. -/

def writeConversionBytes (n : Nat) : Nat := n

def writeAppendCopyBytes (bufferBytes n : Nat) : Nat := bufferBytes + n

def flushCompareBytes (f : Nat) : Nat := f

def flushDropBytes (bufferBytes f : Nat) : Nat :=
  if bufferBytes >= f then bufferBytes - f else 0

def bytesOf (text : String) : Quic.Bytes := text.toUTF8.toList

def mkPayloadBytesSeed (seed size : Nat) : Quic.Bytes :=
  (List.range size).map fun index =>
    UInt8.ofNat ((index + seed * 37) % 251)

def mkPayloadBytes (size : Nat) : Quic.Bytes :=
  mkPayloadBytesSeed 0 size

def mkPayloadByteArray (size : Nat) : ByteArray :=
  ByteArray.mk (mkPayloadBytes size).toArray

def listHeadNat : List UInt8 → Nat
  | [] => 0
  | value :: _ => value.toNat

/-! ## Scenario runner on a LeanIn carrier executor -/

private structure Latch where
  state : Std.Mutex Bool
  cv : Std.Condvar

private def Latch.new : IO Latch := do
  pure { state := ← Std.Mutex.new false, cv := ← Std.Condvar.new }

private def Latch.signal (latch : Latch) : IO Unit := do
  latch.state.atomically do
    set true
    latch.cv.notifyAll

private def Latch.wait (latch : Latch) : IO Unit :=
  latch.state.atomicallyOnce latch.cv (pred := do return (← get)) (k := pure ())

/-- Run one bench leg on a LeanIn carrier executor, returning its assertion outcome. -/
def runBenchScenario (name : String) (program : IOAsync Unit) : IO (Except String Unit) := do
  let e : LeanIn.Runtime.Executor 256 ←
    LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let carriers ← LeanIn.Runtime.startCarriers e 2
  let done ← Latch.new
  let resultRef ← IO.mkRef (none : Option (Except String Unit))
  let runProgram : IOAsync Unit := do
    try
      program
      liftIO (resultRef.set (some (.ok ())))
    catch error =>
      liftIO (resultRef.set (some (.error (toString error))))
    liftIO done.signal
  let _ ← LeanIn.Runtime.Spawn.spawnCallerLane e runProgram
  done.wait
  let teardown ←
    try
      LeanIn.Runtime.Carriers.stop carriers
      LeanIn.Runtime.Carriers.join carriers
      pure (none : Option IO.Error)
    catch error =>
      pure (some error)
  match teardown with
  | some error =>
      pure (.error s!"{name}: runtime teardown failed: {error}")
  | none =>
      match ← resultRef.get with
      | some (.ok ()) => pure (.ok ())
      | some (.error message) => pure (.error s!"{name}: {message}")
      | none => pure (.error s!"{name}: bench produced no result")

end Bench
