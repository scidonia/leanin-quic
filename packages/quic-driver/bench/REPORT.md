# Driver hot-path measurement report (work item M)

This report records a measurement-only harness and the observed results on the current
`packages/quic-driver` bytes. No production source, check contract, test, root file, or
`lake-manifest.json` was changed.

## Measurement state and environment

- Repository: checkout on branch `wi/m-hotpath-measure`; base revision: `16ac1245e97ca7f000aaa15f94c6c17a53058f86`
- Measurement revision: the working tree on that base, containing only the added
  `packages/quic-driver/bench/` harness and the non-default bench targets in
  `packages/quic-driver/lakefile.lean`.
- Host: `guanyin`, Linux 6.18.68, `x86_64`, 32 logical CPUs.
- Toolchain: Lean 4.35.0 (`leanprover/lean4:v4.35.0`) through the repository flake
  (`nix develop "path:$PWD"`).
- Clock: Lean `IO.monoNanosNow` (monotonic nanoseconds, host wall clock).
- Recorded run configuration: `--legs=1,2,3,4,5`, `--warmup=50`, `--iterations=300`,
  `--sizes=64,512,4096,16384` (the defaults).
- Build tree: warmed incremental tree. The first bench build compiled the dependency graph from
  scratch (`392` jobs); the bench modules were rebuilt after the final edits, and the canonical
  command below ran `lake build quic-driver-bench` (up to date) before `bash bench/run.sh`.
- All timings are host- and load-dependent observations, not fixed performance promises. Every
  timing loop is bounded (warmup + measured iterations, bounded settle rounds, bounded read/drain
  fuel, bounded clock advancement).

## Canonical command and complete observed output

Run from the repository root:

```bash
flock /tmp/maren-heavy-build.lock nix develop "path:$PWD" -c bash -c \
  'cd packages/quic-driver && lake build quic-driver-bench && bash bench/run.sh'
```

Observed exit status: `0`. Complete `BENCH` output captured from that run:

```text
BENCH_CONFIG legs=[1, 2, 3, 4, 5] warmup=50 iterations=300 sizes=[64, 512, 4096, 16384]
BENCH leg=1 op=flush_empty warmup=50 iterations=300 count=300 total_ns=5391767 min_ns=17153 mean_ns=17972 median_ns=17513 p95_ns=19106 max_ns=73850
BENCH leg=1 op=read_zero warmup=50 iterations=300 count=300 total_ns=6773695 min_ns=21541 mean_ns=22578 median_ns=22042 p95_ns=23525 max_ns=74191 delta_above_flush_mean_ns=4606 delta_above_flush_median_ns=4529
BENCH leg=1 op=finish warmup=50 iterations=300 count=300 total_ns=56292432 min_ns=171547 mean_ns=187641 median_ns=185714 p95_ns=207415 max_ns=260627 delta_above_flush_mean_ns=169669 delta_above_flush_median_ns=168201
BENCH leg=1 op=reset warmup=50 iterations=300 count=300 total_ns=67032208 min_ns=202636 mean_ns=223440 median_ns=222594 p95_ns=239256 max_ns=384833 delta_above_flush_mean_ns=205468 delta_above_flush_median_ns=205081
BENCH leg=1 op=stopSending warmup=50 iterations=300 count=300 total_ns=83559925 min_ns=139366 mean_ns=278533 median_ns=275935 p95_ns=400163 max_ns=1107380 delta_above_flush_mean_ns=260561 delta_above_flush_median_ns=258422
BENCH leg=1 op=flush_data warmup=50 iterations=300 count=300 total_ns=60915108 min_ns=177958 mean_ns=203050 median_ns=200702 p95_ns=223586 max_ns=254936 delta_above_flush_mean_ns=185078 delta_above_flush_median_ns=183189
BENCH leg=1 op=read_data warmup=50 iterations=300 count=300 total_ns=196912723 min_ns=598760 mean_ns=656375 median_ns=647313 p95_ns=702297 max_ns=1005035 delta_above_flush_mean_ns=638403 delta_above_flush_median_ns=629800
BENCH leg=1 op=openStream warmup=50 iterations=300 count=300 total_ns=21840252 min_ns=63872 mean_ns=72800 median_ns=71797 p95_ns=84391 max_ns=116332 delta_above_flush_mean_ns=54828 delta_above_flush_median_ns=54284
BENCH leg=2 op=list_to_bytearray warmup=50 iterations=300 count=300 total_ns=259171 min_ns=791 mean_ns=863 median_ns=842 p95_ns=972 max_ns=1703 size=64 ns_per_byte_milli=13498 mib_per_s=70
BENCH leg=2 op=bytearray_to_list warmup=50 iterations=300 count=300 total_ns=227993 min_ns=671 mean_ns=759 median_ns=751 p95_ns=852 max_ns=1052 size=64 ns_per_byte_milli=11874 mib_per_s=80
BENCH leg=2 op=conversion_roundtrip warmup=50 iterations=300 count=300 total_ns=772162 min_ns=1893 mean_ns=2573 median_ns=2094 p95_ns=3266 max_ns=8065 size=64 ns_per_byte_milli=40216 mib_per_s=23
BENCH leg=2 op=buffer_append_empty warmup=50 iterations=300 count=300 total_ns=27235 min_ns=20 mean_ns=90 median_ns=90 p95_ns=130 max_ns=371 size=64 buffer_bytes=0 copy_bytes=64
BENCH leg=2 op=buffer_append_at_bound warmup=50 iterations=300 count=300 total_ns=24259572 min_ns=60355 mean_ns=80865 median_ns=79011 p95_ns=87206 max_ns=344486 size=64 buffer_bytes=16320 copy_bytes=16384
BENCH leg=2 op=buffer_clear_flush warmup=50 iterations=300 count=300 total_ns=257436 min_ns=671 mean_ns=858 median_ns=831 p95_ns=1062 max_ns=5210 size=64 buffer_bytes=16384 flush_bytes=64 compare_bytes=64 drop_bytes=16320
BENCH leg=2 op=list_to_bytearray warmup=50 iterations=300 count=300 total_ns=724929 min_ns=2044 mean_ns=2416 median_ns=2525 p95_ns=2615 max_ns=20269 size=512 ns_per_byte_milli=4719 mib_per_s=202
BENCH leg=2 op=bytearray_to_list warmup=50 iterations=300 count=300 total_ns=518284 min_ns=1312 mean_ns=1727 median_ns=1703 p95_ns=1903 max_ns=6693 size=512 ns_per_byte_milli=3374 mib_per_s=282
BENCH leg=2 op=conversion_roundtrip warmup=50 iterations=300 count=300 total_ns=1288707 min_ns=3908 mean_ns=4295 median_ns=4188 p95_ns=4318 max_ns=11812 size=512 ns_per_byte_milli=8390 mib_per_s=113
BENCH leg=2 op=buffer_append_empty warmup=50 iterations=300 count=300 total_ns=6848 min_ns=20 mean_ns=22 median_ns=20 p95_ns=30 max_ns=140 size=512 buffer_bytes=0 copy_bytes=512
BENCH leg=2 op=buffer_append_at_bound warmup=50 iterations=300 count=300 total_ns=19725646 min_ns=55966 mean_ns=65752 median_ns=65765 p95_ns=76295 max_ns=111923 size=512 buffer_bytes=15872 copy_bytes=16384
BENCH leg=2 op=buffer_clear_flush warmup=50 iterations=300 count=300 total_ns=1558187 min_ns=4329 mean_ns=5193 median_ns=5100 p95_ns=5751 max_ns=41318 size=512 buffer_bytes=16384 flush_bytes=512 compare_bytes=512 drop_bytes=15872
BENCH leg=2 op=list_to_bytearray warmup=50 iterations=300 count=300 total_ns=5397824 min_ns=16231 mean_ns=17992 median_ns=19086 p95_ns=19297 max_ns=38474 size=4096 ns_per_byte_milli=4392 mib_per_s=217
BENCH leg=2 op=bytearray_to_list warmup=50 iterations=300 count=300 total_ns=5074111 min_ns=15840 mean_ns=16913 median_ns=16843 p95_ns=17363 max_ns=41829 size=4096 ns_per_byte_milli=4129 mib_per_s=230
BENCH leg=2 op=conversion_roundtrip warmup=50 iterations=300 count=300 total_ns=11894650 min_ns=38002 mean_ns=39648 median_ns=39284 p95_ns=43532 max_ns=88769 size=4096 ns_per_byte_milli=9679 mib_per_s=98
BENCH leg=2 op=buffer_append_empty warmup=50 iterations=300 count=300 total_ns=6229 min_ns=20 mean_ns=20 median_ns=20 p95_ns=30 max_ns=31 size=4096 buffer_bytes=0 copy_bytes=4096
BENCH leg=2 op=buffer_append_at_bound warmup=50 iterations=300 count=300 total_ns=14813119 min_ns=40336 mean_ns=49377 median_ns=52119 p95_ns=62529 max_ns=93097 size=4096 buffer_bytes=12288 copy_bytes=16384
BENCH leg=2 op=buffer_clear_flush warmup=50 iterations=300 count=300 total_ns=10500627 min_ns=32392 mean_ns=35002 median_ns=34375 p95_ns=38433 max_ns=66066 size=4096 buffer_bytes=16384 flush_bytes=4096 compare_bytes=4096 drop_bytes=12288
BENCH leg=2 op=list_to_bytearray warmup=50 iterations=300 count=300 total_ns=18066594 min_ns=45687 mean_ns=60221 median_ns=71095 p95_ns=76686 max_ns=95522 size=16384 ns_per_byte_milli=3675 mib_per_s=259
BENCH leg=2 op=bytearray_to_list warmup=50 iterations=300 count=300 total_ns=13198491 min_ns=42671 mean_ns=43994 median_ns=43403 p95_ns=47210 max_ns=83479 size=16384 ns_per_byte_milli=2685 mib_per_s=355
BENCH leg=2 op=conversion_roundtrip warmup=50 iterations=300 count=300 total_ns=33786529 min_ns=109047 mean_ns=112621 median_ns=110189 p95_ns=123204 max_ns=168391 size=16384 ns_per_byte_milli=6873 mib_per_s=138
BENCH leg=2 op=buffer_append_empty warmup=50 iterations=300 count=300 total_ns=6926 min_ns=10 mean_ns=23 median_ns=20 p95_ns=21 max_ns=832 size=16384 buffer_bytes=0 copy_bytes=16384
BENCH leg=2 op=buffer_append_at_bound warmup=50 iterations=300 count=300 total_ns=8563 min_ns=20 mean_ns=28 median_ns=20 p95_ns=80 max_ns=341 size=16384 buffer_bytes=0 copy_bytes=16384
BENCH leg=2 op=buffer_clear_flush warmup=50 iterations=300 count=300 total_ns=20150781 min_ns=64163 mean_ns=67169 median_ns=67178 p95_ns=72188 max_ns=80614 size=16384 buffer_bytes=16384 flush_bytes=16384 compare_bytes=16384 drop_bytes=0
BENCH leg=2 op=live_view_roundtrip warmup=50 iterations=300 count=300 total_ns=220466524 min_ns=470857 mean_ns=734888 median_ns=711325 p95_ns=957794 max_ns=1127428 size=64 write_chunk_size=64 write_chunks=1 write_conversion_bytes=64 write_append_copy_bytes=64 flush_compare_bytes=64 flush_drop_bytes=0 read_conversion_bytes=64 account_total_bytes=256 ns_per_byte_milli=11482631
BENCH leg=2 op=live_view_roundtrip warmup=50 iterations=300 count=300 total_ns=746941278 min_ns=968044 mean_ns=2489804 median_ns=2469213 p95_ns=3893597 max_ns=4589422 size=512 write_chunk_size=512 write_chunks=1 write_conversion_bytes=512 write_append_copy_bytes=512 flush_compare_bytes=512 flush_drop_bytes=0 read_conversion_bytes=512 account_total_bytes=2048 ns_per_byte_milli=4862898
BENCH leg=2 op=live_view_roundtrip warmup=50 iterations=300 count=300 total_ns=7109423784 min_ns=4899252 mean_ns=23698079 median_ns=23738898 p95_ns=40305755 max_ns=44876761 size=4096 write_chunk_size=4096 write_chunks=1 write_conversion_bytes=4096 write_append_copy_bytes=4096 flush_compare_bytes=4096 flush_drop_bytes=0 read_conversion_bytes=4096 account_total_bytes=16384 ns_per_byte_milli=5785663
BENCH leg=2 op=live_view_roundtrip warmup=50 iterations=300 count=300 total_ns=115542345643 min_ns=86854351 mean_ns=385141152 median_ns=380613168 p95_ns=648385936 max_ns=702385767 size=16384 write_chunk_size=4096 write_chunks=4 write_conversion_bytes=16384 write_append_copy_bytes=16384 flush_compare_bytes=16384 flush_drop_bytes=0 read_conversion_bytes=16384 account_total_bytes=65536 ns_per_byte_milli=23507150
BENCH leg=3 op=live_workload warmup=50 iterations=300 chunks=16 chunk_bytes=4096 payload_bytes=65536 datagrams_sent_delta=33 datagrams_received_delta=33 bytes_sent_delta=66599 bytes_received_delta=987 owner_turns_delta=34 hook_invocations_delta=34 events_hw_before=1 events_hw_after=1 events_hw_delta=0 packets_hw_before=1 packets_hw_after=1 packets_hw_delta=0 actions_hw_before=0 actions_hw_after=0 actions_hw_delta=0 datagrams_sent_per_turn=0.971 datagrams_received_per_turn=0.971 datagrams_total_per_turn=1.941 bytes_sent_per_datagram=2018.152 bytes_received_per_datagram=29.909 wire_bytes_per_turn=1987.824 account_app_write_conversion_bytes=65536 account_app_write_append_copy_bytes=65536 account_app_flush_compare_bytes=65536 account_app_flush_drop_bytes=0 account_wire_sent_bytes=66599 account_wire_received_bytes=987
BENCH leg=4 op=turn_no_hook warmup=50 iterations=300 count=300 total_ns=2176515 min_ns=2906 mean_ns=7255 median_ns=8175 p95_ns=10560 max_ns=18324 events=128 turns=2 ns_per_turn=3627.500 ns_per_event=56.680 events_hw=64 packets_hw=16 actions_hw=0 packets_per_turn=16.000 hook_invocations=0
BENCH leg=4 op=turn_accept_hook warmup=50 iterations=300 count=300 total_ns=976412 min_ns=3026 mean_ns=3254 median_ns=3197 p95_ns=3496 max_ns=5610 events=128 turns=2 ns_per_turn=1627.000 ns_per_event=25.422 events_hw=64 packets_hw=16 actions_hw=4 packets_per_turn=16.000 hook_invocations=2 applied=8
BENCH leg=4 op=turn_defer_hook warmup=50 iterations=300 count=300 total_ns=1001796 min_ns=3045 mean_ns=3339 median_ns=3276 p95_ns=3537 max_ns=6553 events=128 turns=2 ns_per_turn=1669.500 ns_per_event=26.086 events_hw=64 packets_hw=16 actions_hw=8 packets_per_turn=16.000 hook_invocations=2 deferred=8 deferred_pending=8
BENCH leg=4 op=turn_defer_retry warmup=50 iterations=300 count=300 total_ns=139788 min_ns=441 mean_ns=465 median_ns=461 p95_ns=491 max_ns=551 events=2 turns=2 ns_per_turn=232.500 ns_per_event=232.500 deferred_per_cycle=4 retried_per_cycle=4 events_hw=64 packets_hw=16 actions_hw=4
BENCH leg=4 op=live_turn_observation warmup=50 iterations=300 owner_turns_delta=10 hook_invocations_delta=10 events_hw_before=1 events_hw_after=1 packets_hw_before=1 packets_hw_after=1 actions_hw_before=1 actions_hw_after=1 events_cap=64 packets_cap=16 actions_cap=64
BENCH leg=5 op=cancel_prefired warmup=50 iterations=300 count=300 total_ns=12268429 min_ns=39325 mean_ns=40894 median_ns=40027 p95_ns=47160 max_ns=64603 spawned_tasks=2 withdraw_roundtrips=1 floor_source=leg1 delta_above_floor_mean_ns=22922 delta_above_floor_median_ns=22514
BENCH leg=5 op=cancel_after_park warmup=50 iterations=300 count=300 total_ns=13196883 min_ns=41919 mean_ns=43989 median_ns=42762 p95_ns=51087 max_ns=77057 spawned_tasks=2 withdraw_roundtrips=1 floor_source=leg1 delta_above_floor_mean_ns=26017 delta_above_floor_median_ns=25249
BENCH leg=5 op=deadline_expiry warmup=50 iterations=300 count=300 total_ns=16890100 min_ns=50927 mean_ns=56300 median_ns=57269 p95_ns=63040 max_ns=86515 spawned_tasks=3 withdraw_roundtrips=1 deadline_ms=100 floor_source=leg1 delta_above_floor_mean_ns=38328 delta_above_floor_median_ns=39756
```

Per-leg invocation for focused reruns (each leg can be selected alone; `leg5` measures its own
inline flush floor when leg 1 is not selected):

```bash
cd packages/quic-driver
bash bench/run.sh --legs=1 --warmup=50 --iterations=300
bash bench/run.sh --legs=2 --warmup=50 --iterations=300 --sizes=64,512,4096,16384
bash bench/run.sh --legs=3 --warmup=50 --iterations=300
bash bench/run.sh --legs=4 --warmup=50 --iterations=300
bash bench/run.sh --legs=5 --warmup=50 --iterations=300
```

The direct executable form is `lake exe quic-driver-bench` with the five `QUIC_DRIVER_*`
credential variables set; a missing variable exits nonzero naming that variable, for example:

```text
quic-driver-bench: required environment variable QUIC_DRIVER_CA is missing
```

## Leg findings

### Leg 1 — per-operation command mailbox + `Task.Join` overhead

Measured on established loopback pairs over a `HarnessClock` with a high idle timeout
(`10000000 ms`) and peer `MAX_STREAMS` credit 4096 / data credit 16777216 bytes. Fresh seeded
streams were prepared before timing; local close and owner-lane barriers were outside the timed
region. The empty-command floor is `flush_empty`:

| operation | median ns | mean ns | p95 ns | delta median above flush floor |
| --- | ---: | ---: | ---: | ---: |
| `flush_empty` (empty buffer command + Join floor) | 17,513 | 17,972 | 19,106 | — |
| `read_zero` (maxBytes 0 command floor) | 22,042 | 22,578 | 23,525 | +4,529 |
| `openStream` | 71,797 | 72,800 | 84,391 | +54,284 |
| `finish` | 185,714 | 187,641 | 207,415 | +168,201 |
| `flush_data` (16 bytes buffered + engine write) | 200,702 | 203,050 | 223,586 | +183,189 |
| `reset` | 222,594 | 223,440 | 239,256 | +205,081 |
| `stopSending` | 275,935 | 278,533 | 400,163 | +258,422 |
| `read_data` (64 bytes available) | 647,313 | 656,375 | 702,297 | +629,800 |

The `flush_empty` measurement is the measured empty command + `Task.Join` round-trip; it does
not isolate every scheduler cost. Operation-specific engine work is included in each operation's
own number and shown as the delta. `read_data` and `finish`/`reset`/`stopSending` carry the
largest command-path cost in this leg.

### Leg 2 — `List UInt8` ↔ `ByteArray` conversions and stream buffer copies

Pure microbenchmarks (payload sizes 64, 512, 4096, 16384; payloads alternated per iteration to
prevent the compiler from hoisting the conversion; each result is forced with an O(1) access
before the stop reading). Observed medians:

| operation | 64 B | 512 B | 4096 B | 16384 B |
| --- | ---: | ---: | ---: | ---: |
| `list_to_bytearray` (median ns) | 842 | 2,525 | 19,086 | 71,095 |
| `bytearray_to_list` (median ns) | 751 | 1,703 | 16,843 | 43,403 |
| `conversion_roundtrip` (median ns) | 2,094 | 4,188 | 39,284 | 110,189 |
| `list_to_bytearray` (MiB/s) | 70 | 202 | 217 | 259 |
| `bytearray_to_list` (MiB/s) | 80 | 282 | 230 | 355 |
| `conversion_roundtrip` (MiB/s) | 23 | 113 | 98 | 138 |

`StreamLocal` buffer copy pattern (reproducing `buffer ++ bytes`, `take`/`==`/`drop` within the
16384-byte bound):

| operation | 64 B | 512 B | 4096 B | 16384 B |
| --- | ---: | ---: | ---: | ---: |
| `buffer_append_empty` median ns (b=0) | 90 | 20 | 20 | 20 |
| `buffer_append_at_bound` median ns (copy `b+n`) | 79,011 (b=16320) | 65,765 (b=15872) | 52,119 (b=12288) | 20 (b=0) |
| `buffer_clear_flush` median ns (b=16384) | 831 | 5,100 | 34,375 | 67,178 |

The empty-buffer append is the nil fast path (`[] ++ bytes` returns the right operand without
copying), including at 16384 bytes where `b = 0`; the bounded-copy costs are the non-empty
appends and full-buffer clears. `buffer_clear_flush` includes `take`, `==`, and `drop`; the
`drop_bytes` column reports the accounted suffix bytes.

Live directional-view integration used `writeView`/`readView` over loopback with exact
byte-equality assertions per chunk and for the complete payload. Live payloads were transferred
in chunks of at most 4096 bytes (write into an empty buffer, flush, server read via `readView`,
with the client owner-lane barrier outside the timed region) so cold 16 KiB flushes do not hit
the engine's initial congestion window refusal (`DriverError.engine .invalidState`). `write_chunks`
is 1 for 64/512/4096 and 4 for 16384; accounted totals are preserved. The observed live
round-trip medians are 0.71 ms (64 B), 2.47 ms (512 B), 23.7 ms (4096 B), and 380.6 ms
(16384 B, 4 chunks). These live-loopback numbers sit on one long-lived pair/stream reused for
350 warmup+measured iterations and include network/scheduling/connection state accumulated over
the run; they are reported as observed end-to-end view costs and are not pure conversion costs.
The pure conversion/append numbers above are the basis for conversion-cost comparisons.

Deterministic copy/byte accounting formulas (validated on the crafted two-write example, 64 + 64
bytes into an empty buffer):

- conversion bytes for a write of `n`: `n` (`writeConversionBytes n = n`)
- append copy bytes for a write of `n` to a buffer of `b`: `b + n`
  (`writeAppendCopyBytes b n = b + n`)
- flush clear of an `f`-byte prefix from a buffer of length `b`: `f` comparison bytes and
  `b - f` drop bytes (`flushCompareBytes f = f`, `flushDropBytes b f = if b >= f then b - f else 0`)
- validated example: conversions `64 + 64 = 128`; append copies `(0 + 64) + (64 + 64) = 192`;
  full clear of `f = 128` from `b = 128`: compare 128, drop 0.
- live datagram conversions: each wire byte crosses one list/array boundary in the selected
  direction, accounted from `ConnectionObservation.bytesSent` and `bytesReceived`.
- live view per payload size: write conversion `size`, append copy `size` (every chunk written
  to an empty buffer), flush compare `size`, flush drop `0`, read conversion `size`;
  `account_total_bytes = 4 * size`.

### Leg 3 — datagram counts per turn and bytes copied

One bounded live workload: 16 writes of 4096 bytes with flushes, server drain after each chunk,
client finish, exact payload/FIN receipt, then bounded settle. Client hook: neutral
`TurnHook` returning no actions. Observed deltas (client observation and turn counters):

- payload bytes: 65536; received payload equals sent payload exactly
- client datagrams sent: 33; received: 33
- client wire bytes sent: 66599; received: 987
- owner turns delta: 34; hook invocations delta: 34 (`hookInvocations == ownerTurns`)
- high-water before/after: events 1/1, packets 1/1, actions 0/0 (the workload used a neutral
  hook; the pure leg 4 exercises nonzero action high-water marks)
- datagrams per owner turn: sent `0.971`, received `0.971`, total `1.941`
- average wire bytes per datagram: sent `2018.152`, received `29.909`
- wire bytes per owner turn: `1987.824`
- accounted conversion/copy bytes for the run:
  - application writes: conversion 65536, append copy 65536, flush compare 65536, flush drop 0
    (16 chunks × 4096, each written into an empty buffer and flushed)
  - wire sent bytes: 66599; wire received bytes: 987 (one list/array crossing per wire byte in
    the selected direction)
- protocol counters (`ConnectionObservation`) and turn counters (`TurnObservation`) are named
  separately in the record; pure deterministic packet-event counts per bounded turn are reported
  in leg 4 (`packets_per_turn=16.000`, high-water packets 16 at cap 16).

### Leg 4 — turn dispatch/hook time and high-water marks

Pure deterministic `TurnState.step` over 128 synthetic events (packet bytes, stream data,
timer expiry, reset, stop) with `TurnConfig { maxEventsPerTurn := 64, maxPacketsPerTurn := 16,
maxActionsPerTurn := 64 }`, two bounded turns to drain, excess events carried to the next turn:

| mode | median ns / drain | mean ns / drain | ns/turn (mean) | ns/event (mean) | events_hw | packets_hw | actions_hw | hook_invocations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| no hook | 8,175 | 7,255 | 3,627.5 | 56.68 | 64 | 16 | 0 | 0 |
| accept hook (4 actions/turn) | 3,197 | 3,254 | 1,627.0 | 25.42 | 64 | 16 | 4 | 2 |
| defer hook (`TurnApply.refuse .capacity`) | 3,276 | 3,339 | 1,669.5 | 26.09 | 64 | 16 | 8 | 2 |
| defer then retry (2-turn cycle) | 461 | 465 | 232.5 | 232.5 | 64 (borrowed) | 16 (borrowed) | 4 (borrowed) | — |

The retry row's `events_hw`/`packets_hw`/`actions_hw` values (`64`/`16`/`4`) are borrowed from the
drain-mode high-water state of the other leg-4 modes (the recorded output prints the same
high-water fields on the retry record); they are not the retry cycle's own per-turn values. The
retry cycle itself processes one deferred event per turn (`events=2` over `turns=2`, deferring 4
actions on turn 1 and retrying/applying all 4 on turn 2).

The no-hook line shows a noisy mean (`mean_ns=7255`, `median_ns=8175`, `min_ns=2906`); all
high-water marks are bounded by their configured caps and events/packets/actions are nonzero in
the hook modes as required (actions are zero for the no-hook and neutral-hook workloads). The
defer mode reports 8 newly deferred outcomes and 8 still pending; the retry cycle defers 4
actions on turn 1 and retries/applies all 4 on turn 2 with none pending. Idle turns were
asserted to invoke no hook and leave zero observation; the first bounded turn asserts its batch
respects both caps and partitions the event list. `packets_per_turn=16.000` is the pure packet
event count per turn; live network datagrams per owner turn are recorded in leg 3 (`0.971`
sent, `0.971` received, `1.941` total). Live hook test (4 chunks of 64 bytes, hook returning one
bounded action) observed `owner_turns_delta=10`, `hook_invocations_delta=10`, and nonzero bounded
high waters (events 1, packets 1, actions 1; caps 64/16/64). Live hook wall time is included in
turn dispatch; only the pure leg measures dispatch directly.

### Leg 5 — read cancel/deadline spawn race cost

On an established pair with an open stream and no peer data, `StreamHandle.read?` with fresh
stop tasks and a `HarnessClock`:

| case | median ns | mean ns | p95 ns | delta median above leg-1 floor | spawned tasks | withdraw round-trips |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `cancel_prefired` | 40,027 | 40,894 | 47,160 | +22,514 | 2 (reply + stop) | 1 |
| `cancel_after_park` | 42,762 | 43,989 | 51,087 | +25,249 | 2 (reply + stop) | 1 |
| `deadline_expiry` (100 ms configured virtual deadline) | 57,269 | 56,300 | 63,040 | +39,756 | 3 (reply + stop + expiry) | 1 |

The leg-1 flush floor was 17,513 ns median / 17,972 ns mean (`floor_source=leg1`). Cancel cases
asserted exact `DriverError.cancelled`, deadline asserted exact `DriverError.deadline`, zero
pending `Runtime.Hooks` registrations after resolution, the stream handle staying open, and a
successful positive-control `read?` after cancellation returning the exact payload with FIN
(`"leg5-positive-control"`). The timed deadline settlement excludes the intentional 100 ms
virtual wait (advanced on the harness clock after the deadline timer was armed) and includes
the expiry wake, race resolution, and read-registration withdrawal.

## Sanity-invariant results

All invariant assertions passed in the canonical run (exit 0):

- conversion results and view transfers are byte-identical to inputs; lengths match; the
  accounting example matches the formulas;
- live payloads received equal payloads sent; observation counters are nonzero and
  `bytes >= datagrams` on active traffic; no unexpected close/error; connections stay
  established through each leg's assertions and teardown;
- per-turn high-water marks are bounded by the configured caps and nonzero where actions are
  returned; excess events remain pending and are drained; idle turns invoke no hook;
- cancel/deadline outcomes are the exact typed errors, zero pending hooks remain, the stream
  stays usable, and the positive-control read consumes exact bytes;
- every loop is bounded (warmup+iterations, settle rounds, read/drain fuel, clock advancement)
  and teardown always runs (server/client shutdowns and server close resolve `.ok ()`; no
  harness timers remain after teardown);
- any invariant failure exits nonzero with the failing leg and context (for example the
  missing-credential diagnostic above).

## Verification and no-production-change confirmation

- Canonical bench command (above): exit `0`, all 45 `BENCH` records plus `BENCH_CONFIG`
  emitted, full output recorded verbatim in this report.
- Driver package build and contract check:

  ```bash
  flock /tmp/maren-heavy-build.lock nix develop "path:$PWD" -c bash -c \
    'cd packages/quic-driver && lake build && lake exe quic-driver-check'
  ```

  Observed exit `0`: 22 contract groups (`ok   contract/...`), 215 cases, all passed
  (`all checks passed` for every group: 23 + 15 + 5 + 3 + 5 + 164 = 215).
- Root library build and check:

  ```bash
  flock /tmp/maren-heavy-build.lock nix develop "path:$PWD" -c bash -c \
    'lake build && lake exe quic-check'
  ```

  Observed exit `0`: 249 groups, 8124 cases, `all checks passed (8124 cases)`; root remains
  FFI-free and unchanged.
- No-production-change inspection:

  ```bash
  git diff -- packages/quic-driver/QuicDriver packages/quic-driver/check \
    packages/quic-driver/tests lakefile.lean packages/quic-driver/lake-manifest.json
  ```

  Observed empty diff. `packages/quic-driver/lake-manifest.json` and root `lakefile.lean` are
  unchanged. `lake build` default target still builds only `QuicDriver`; `quic-driver-bench` is
  non-default and links the same `-lssl -lcrypto -luv` arguments as `quic-driver-check`.

## Prioritized dominant costs (observed)

1. **Live owner-lane read/wait path beats the empty-command floor by an order of magnitude.**
   `read_data` median 647 µs and `read_data`/`finish`/`reset`/`stopSending`/`flush_data` are
   186–278 µs, while the measured empty command + Join floor is 17.5 µs. The command channel
   itself is cheap; the engine/owner-lane execution and reply path behind each stream command
   carries the weight. `read_data` (a timed read of available bytes) is the single largest
   per-operation driver command in leg 1.
2. **16 KiB `List UInt8`/`ByteArray` conversions and buffer copies cost tens of microseconds.**
   At 16384 bytes: `list_to_bytearray` median 71 µs, `bytearray_to_list` 43 µs, round-trip
   110 µs; `buffer_append_at_bound` 52–79 µs for non-empty appends; `buffer_clear_flush` 67 µs.
   These are comparable to or larger than the 17.5 µs command floor and roughly one-third of a
   buffered flush (`200 µs`; 71 µs ≈ 0.35×) and about 10–17% of a timed read (`647 µs`; 71 µs
   ≈ 0.11×, round-trip 110 µs ≈ 0.17×) at the same size.
   `List` append on an empty buffer is a near-zero nil fast path (20 ns), so the copy cost is
   in non-empty appends and clear/prefix comparisons, not the first write.
3. **Loopback view round-trip adds scheduling/connection-state accumulation.** Reusing one
   connection/stream over 350 warmup+measured iterations, observed view round-trip medians grew
   from 0.71 ms (64 B) to 23.7 ms (4096 B) and 380.6 ms (16384 B in 4 chunks). This is an
   end-to-end live-loopback measurement (scheduling, UDP, owner-lane barriers outside the timed
   region, and accumulated connection state), not a pure conversion cost; it shows that live
   orchestration, not just representation, dominates long warm sequences.
4. **Turn dispatch is microseconds per turn; hook/deferral work is small at these bounds.**
   Pure deterministic drain is ~3.3–3.6 µs/turn (roughly 25–57 ns/event) for 128 events at
   caps 64/16/64, with the action-returning modes near 1.6–1.7 µs/turn in the recorded run;
   deferral/retry is ~0.23 µs/turn in the two-turn cycle. High-water marks hit the event and
   packet caps (64/16), while returned actions stayed at 4–8 per turn (cap 64). Live workload
   saw 0.97 sent and 0.97 received datagrams per owner turn (~1.94 total), ~2018 wire bytes per
   sent datagram and ~1988 wire bytes per turn.
5. **Cancel/deadline races cost 40–57 µs, about 23–40 µs above the 17.5 µs command floor.**
   Spawning 2 watchers (cancel) or 3 watchers (deadline), the leaf race, and one withdrawal
   round-trip account for the delta; deadline adds the expiry watcher and settlement. All three
   are far below the larger live read/flush costs but measurable relative to the empty command.

## Decision input for item M

Observed costs do not by themselves justify changing the pure core's `List UInt8`
representation. At the recorded 16384-byte size, pure conversion/copy work is on the order of
40–110 µs per operation, while owner-lane/engine commands on a live loopback pair are on the
order of 18 µs for an empty command floor and 190–650 µs for buffered flush, finish/reset/stop,
and available-data reads; live directional-view round-trips on a warm connection are larger
still and dominated by orchestration/connection state. Addressing driver-level `ByteArray`
chunks and reducing owner-lane/read/command round-trips therefore targets the larger observed
costs first; pure-core representation work is justified only if later measurements, after
owner-lane overhead is reduced or at larger payloads, show conversion/copy bytes dominating the
end-to-end path. This is an inference from this host's bounded observations, not a universal
performance claim.

## Known limits

- Loopback only (`127.0.0.1`), no public network; no sockets outside loopback.
- Timings are host-, load-, and iteration-history-dependent; only the recorded run is reported,
  and timing variation is reported rather than asserted against a fixed threshold.
- Bounded default iterations (50 warmup, 300 measured) and fixed synthetic event/turn bounds;
  results are not a universal compliance or throughput guarantee.
- Live leg 2 view round-trips accumulate connection/stream state over the warm repeated stream;
  pure microbenchmarks are the source for isolated conversion and copy costs. Live view writes
  are capped at 4096-byte chunks to avoid cold-start congestion refusal while preserving total
  byte accounting.
- Copy/datagram accounting is deterministic from public operation sizes and public
  observation/turn counters; it is not an internal production counter. A decisive claim needing
  internal counters is outside this harness's boundary.
- No claim is made that `flush_empty` isolates every scheduler cost; it is the measured empty
  command + `Task.Join` round-trip.

## Implementation deviations noted

- The bench executable entry module is `bench/BenchMain.lean` (module `BenchMain`) rather than
  `bench/Main.lean`: Lake rejects two executables sharing root module `Main` with
  `quic-driver-check` in the same package.
- `bench/QuicDriverBenchSupport.lean` is the support library root module, mirroring
  `check/QuicDriverCheckSupport.lean`, so the precompiled-imports shared library carries its
  expected initializer.
- Leg 2 live transfers use bounded chunks (`min(size, 4096)`) and owner-lane barrier commands
  outside timed regions; leg 1/leg 4/leg 5 insert owner-lane barriers after server-side awaits
  because server operation completions can resume the caller on another carrier worker.
 - `leg5` measures its own inline flush floor when leg 1 is not selected; when leg 1 runs, it
  reports deltas against leg 1's recorded floor (`floor_source=leg1` in the canonical output).

## Milestone 8 LS — multi-connection owner-lane scaling and fairness

### Measurement state and environment

- Repository checkout on branch `wi/ls-lane-scale`; base revision
  `ff7f3dcce19f9fc3a2c5ad509a69399d5056ca86`; pre-fairness benchmark commit
  `705c1b36c9581a5238f81c59b0137ec82cb31618`; fairness commit
  `c897c3c5f0d6646eb7034e03134331f6e4f3af55`.
- Host: Linux 6.18.68, `x86_64`. Toolchain: Lean 4.35.0 (`leanprover/lean4:v4.35.0`)
  through the repository flake (`nix develop "path:$PWD"`).
- Clock: host monotonic nanoseconds (`IO.monoNanosNow`); engine deadlines use a
  `Clock.live` wrapper shifted to start near zero so the configured idle deadline does not
  fire immediately.
- Build tree: warmed incremental tree; `lake build quic-driver-bench` was up to date before
  the measured runs. Each N ran in a fresh process as its own short invocation under the
  host heavy-build lock, with the lock released between legs.
- All timings are host- and load-dependent observations, not fixed performance promises.
  Every wait, read, and settle loop is bounded; fresh processes avoid RSS contamination
  between N values.

### Workload and metric definitions

- Executor: 3 workers. All N client connections start on worker lane 0; the loopback server
  endpoint and its connections run on worker lane 1; the orchestrator and observation
  polling run on worker lane 2. Every run asserts
  `clients_same_owner_lane=true`, `server_connections_same_lane=true`,
  `client_server_lanes_distinct=true`, and `orchestrator_distinct=true`.
- Per connection: two paired client-initiated bidirectional streams. The server emits 8
  pieces of 1024 bytes (8192 bytes per connection) in 2 rounds of 4 pieces per connection
  as a burst, with one scheduled 15 ms idle gap between rounds, then finishes the inbound
  stream. The client live hook validates every piece's connection index, piece index, and
  payload bytes, and forwards it with `writeOwned` to the paired outbound stream, carrying
  FIN. Payloads and forwarded byte streams are validated exactly at client and server,
  including FIFO piece order `0..7` and FIN; no bypass or skipped piece is accepted.
- Turn bounds: `TurnConfig` caps are `maxEventsPerTurn=3`, `maxPacketsPerTurn=2`,
  `maxActionsPerTurn=4`, `maxDataBytesPerTurn=1024`, `maxWriteBytesPerTurn=512`,
  `maxOpsPerTurn=3`, and `maxReadableStreamsPerTurn=1`. Forwarding uses 512-byte hook chunks,
  so pieces require multiple turns; bounded `.turnBudget` deferrals retain pending pieces
  and request follow-up turns. Every connection asserts its observed turn maxima stay
  within every configured cap.
- Throughput: `measured_window_ns` runs from server workload start through server
  validation end and includes the 15 ms scheduled idle gap and the server's post-emission
  validation reads. Aggregate throughput is total forwarded bytes divided by that shared
  window. Per-connection throughput in the tables is that connection's forwarded bytes
  divided by the same shared window; per-connection rows also emit
  `active_transfer_throughput_bytes_per_sec` over first-to-last client progress for
  comparison. N=1 is the baseline.
- Latency: per-turn latency is the host monotonic duration of each live-hook turn, summarised
  per connection and across all connections (nearest-rank p50/p99). Per-packet (piece)
  latency is the drain-free interval from the server's piece emission timestamp, published
  before the piece can become observable to the client hook, to the client forward
  acceptance (`writeOwned` success), summarised per connection and across all connections.
  At co-located scale this includes queueing behind other connections' forwarding turns.
- Wake counts: per-batch wake kinds (`network`, `timer`, `appWake`, `readable`, `credit`,
  `connection`) summed per connection and in the aggregate, plus `TurnObservation`
  counters (owner turns, live-hook invocations, high-water marks, deferrals, coalesced
  emissions). RSS: `/proc/self/status` `VmRSS` (`vm_rss_kb`) and `VmHWM` (`vm_hwm_kb`)
  sampled at start, after setup, and after teardown.
- Fairness: the structural metric is
  `max_same_connection_run_turns_while_other_queued` — the longest run of consecutive
  live-hook turns by one connection while at least one other connection has server-emitted
  unforwarded pieces in the progress-turn snapshot — with per-connection maxima and the
  count of connections exceeding 1. `max_wait_turns_while_queued` and no-progress gap
  distributions are observational only and are not pass/fail thresholds.

### Canonical commands and observed results

Each invocation ran under the host heavy-build lock; the lock was released between legs.
All observed exit statuses were `0`.

```bash
cd packages/quic-driver
lake build quic-driver-bench
bash bench/run.sh --legs=6 --connections=1
bash bench/run.sh --legs=6 --connections=16
bash bench/run.sh --legs=6 --connections=64
bash bench/run.sh --fairness-contract=FAIR1
bash bench/run.sh --legs=1 --warmup=1 --iterations=2
```

The leg 6 executable emits `BENCH_CONFIG`, per-N `rss_start`, `config`, `lane`,
`rss_after_setup`, one `conn` record per connection, one `aggregate` record, and
`rss_after_teardown`. Complete per-connection rows are reproduced in the tables below; the
verbatim aggregate fields are quoted in the aggregate table. The leg 1 smoke run preserved
the existing record format and exit 0.

#### Aggregate observations (verbatim fields from the observed aggregate records)

| metric | N=1 | N=16 | N=64 | N=64 vs N=1 |
|---|---:|---:|---:|---:|
| forwarded pieces total | 8 | 128 | 512 | 64× |
| forwarded bytes total | 8192 | 131072 | 524288 | 64× |
| forwarded bytes per connection | 8192 | 8192 | 8192 | equal |
| measured window (ns) | 31634215 | 364071226 | 2629172396 | 83.1× |
| emission window (ns) | 17302389 | 31697461 | 100448633 | 5.81× |
| validation window (ns) | 14331826 | 332373765 | 2528723763 | 176.4× |
| aggregate throughput (bytes/s) | 258960 | 360017 | 199411 | 0.770× |
| aggregate throughput (MiB/s) | 0.247 | 0.343 | 0.190 | 0.770× |
| per-connection shared-window throughput (bytes/s) | 258960 | 22501 | 3115 | 0.012× |
| turn latency count | 31 | 337 | 1295 | |
| turn p50 (ns) | 157751 | 293650 | 310132 | 1.966× |
| turn p99 (ns) | 772193 | 601096 | 793152 | 1.027× |
| turn mean (ns) | 266647 | 309915 | 336368 | 1.261× |
| turn max (ns) | 772193 | 702249 | 1278718 | 1.656× |
| packet latency count | 8 | 128 | 512 | |
| packet p50 (ns) | 4770716 | 77081014 | 352145837 | 73.8× |
| packet p99 (ns) | 8213680 | 195245763 | 956036609 | 116.4× |
| packet mean (ns) | 4971593 | 95224954 | 435653483 | 87.6× |
| packet max (ns) | 8213680 | 196247834 | 1110894992 | 135.3× |
| wakes: network total | 15 | 81 | 268 | |
| wakes: timer total | 0 | 0 | 161 | |
| wakes: appWake total | 14 | 224 | 896 | |
| wakes: readable total | 3 | 48 | 192 | |
| wakes: credit total | 16 | 256 | 1024 | |
| wakes: connection total | 0 | 0 | 0 | |
| deferrals total (all turn-budget) | 14 | 224 | 896 | |
| max same-connection run while other queued | 0 | 2 | 2 | |
| connections exceeding run 1 | 0 | 1 | 1 | |
| max wait turns while queued (observational) | 0 | 15 | 45 | |
| max no-progress gap (ns, observational) | 13606122 | 58945860 | 259611773 | |
| RSS start (kB) | 67660 | 67660 | 67660 | |
| RSS after setup (kB) | 85804 | 122568 | 237700 | |
| RSS after teardown (kB) | 94360 | 147596 | 283784 | |
| VmHWM after teardown (kB) | 94360 | 147596 | 284416 | |
| duplicate server connections discarded (setup only) | 0 | 0 | 21 | |
| pending driver timers after teardown | 0 | 0 | 0 | |
| zero-progress / under-budget connections | 0 / 0 | 0 / 0 | 0 / 0 | |

Observed throughput relative to the single-connection baseline is 1.39× at N=16 and 0.77×
at N=64. The N=64 shared window is dominated by the post-emission validation window
(2528723763 ns of 2629172396 ns), which includes server-side `readBytes?` validation and
timer/yield turns; the emission window grew 5.81× from N=1 to N=64. Every connection
forwarded its full equal budget with exact bytes, FIFO order, and FIN.

#### Per-connection bounded-turn observations

Every connection reported `bounds_ok=true`; maxima across all connections at N=1/16/64 were
events 2/2/3 (cap 3), packets 1/1/1 (cap 2), readable streams 1/1/1 (cap 1), taken bytes
1024/1024/1024 (cap 1024), written bytes 512/512/512 (cap 512), and operations 3/3/3
(cap 3), with 14 deferrals per connection (7 consecutive pending turns), and zero
`hookFailures`. All connections observed `stress_deferral_connections`,
`stress_sustained_pending_connections`, and `stress_cap_reach_connections` equal to N; all
connections forwarded 8/8 pieces (8192/8192 bytes) and FIN.

#### Per-connection details (observed `conn` records)

Each row's `wake` columns are the batch wake kinds for that connection; `max run` is
`max_same_connection_run_turns_while_other_queued`; `shared B/s` is that connection's
8192 bytes divided by the shared measured window; every row's `bounds_ok=true`.

### N=1

| conn | bytes | turns | turn p50 ns | turn p99 ns | packet p50 ns | packet p99 ns | wake net | wake timer | wake app | wake read | wake credit | wake conn | deferrals | max run | shared B/s | bounds |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| 0 | 8192 | 31 | 157751 | 772193 | 4770716 | 8213680 | 15 | 0 | 14 | 3 | 16 | 0 | 14 | 0 | 258960 | true |

### N=16

| conn | bytes | turns | turn p50 ns | turn p99 ns | packet p50 ns | packet p99 ns | wake net | wake timer | wake app | wake read | wake credit | wake conn | deferrals | max run | shared B/s | bounds |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| 0 | 8192 | 23 | 296055 | 702249 | 59032705 | 181031884 | 7 | 0 | 14 | 3 | 16 | 0 | 14 | 2 | 22501 | true |
| 1 | 8192 | 22 | 286015 | 601096 | 62937209 | 182050316 | 6 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 2 | 8192 | 22 | 284112 | 558665 | 63447391 | 183018562 | 6 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 3 | 8192 | 22 | 287458 | 532545 | 63959568 | 183990685 | 6 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 4 | 8192 | 21 | 304491 | 544228 | 67491742 | 185006282 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 5 | 8192 | 21 | 297016 | 532986 | 68017444 | 185989086 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 6 | 8192 | 21 | 288199 | 537585 | 68538307 | 186976237 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 7 | 8192 | 21 | 281547 | 535331 | 69041927 | 187959372 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 8 | 8192 | 21 | 301175 | 533487 | 69557280 | 188939080 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 9 | 8192 | 21 | 293279 | 548435 | 70053516 | 189936671 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 10 | 8192 | 21 | 293650 | 534158 | 70549612 | 190922231 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 11 | 8192 | 21 | 286586 | 537254 | 71028515 | 191920263 | 5 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 12 | 8192 | 20 | 295043 | 618730 | 75500801 | 193255699 | 4 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 13 | 8192 | 20 | 294823 | 549308 | 76042815 | 194258360 | 4 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 14 | 8192 | 20 | 284953 | 581849 | 76557205 | 195245763 | 4 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |
| 15 | 8192 | 20 | 281687 | 535671 | 77081014 | 196247834 | 4 | 0 | 14 | 3 | 16 | 0 | 14 | 1 | 22501 | true |

### N=64

| conn | bytes | turns | turn p50 ns | turn p99 ns | packet p50 ns | packet p99 ns | wake net | wake timer | wake app | wake read | wake credit | wake conn | deferrals | max run | shared B/s | bounds |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| 0 | 8192 | 23 | 311393 | 883384 | 228597115 | 791406606 | 7 | 1 | 14 | 3 | 16 | 0 | 14 | 2 | 3115 | true |
| 1 | 8192 | 22 | 311654 | 579635 | 254668940 | 792324777 | 6 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 2 | 8192 | 22 | 296475 | 1278718 | 255212797 | 793243238 | 6 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 3 | 8192 | 21 | 330911 | 766872 | 267001302 | 794317446 | 5 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 4 | 8192 | 21 | 306925 | 632776 | 267557552 | 795255113 | 5 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 5 | 8192 | 21 | 301224 | 618369 | 268085268 | 796166742 | 5 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 6 | 8192 | 21 | 310562 | 621335 | 268620629 | 797092797 | 5 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 7 | 8192 | 21 | 305913 | 705836 | 269142383 | 798011488 | 5 | 1 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 8 | 8192 | 20 | 328226 | 1041316 | 288457387 | 804046274 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 9 | 8192 | 20 | 310772 | 834080 | 288926231 | 805041371 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 10 | 8192 | 20 | 315552 | 635661 | 289371670 | 805990420 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 11 | 8192 | 20 | 315832 | 1175491 | 289828731 | 806989825 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 12 | 8192 | 20 | 306334 | 1140595 | 290303005 | 807983059 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 13 | 8192 | 20 | 310132 | 839291 | 290761820 | 808976983 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 14 | 8192 | 20 | 325761 | 710345 | 291225163 | 810296058 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 15 | 8192 | 20 | 301846 | 639429 | 291676394 | 811312706 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 16 | 8192 | 20 | 302777 | 606336 | 292142272 | 812326790 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 17 | 8192 | 20 | 312506 | 594404 | 292591989 | 813354340 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 18 | 8192 | 20 | 307005 | 610965 | 293058038 | 814376388 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 19 | 8192 | 20 | 299601 | 648777 | 293521762 | 815397394 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 20 | 8192 | 20 | 294131 | 694875 | 293986158 | 816388463 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 21 | 8192 | 20 | 304951 | 647104 | 294445193 | 817404290 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 22 | 8192 | 20 | 300904 | 601697 | 294913095 | 818436739 | 4 | 2 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 23 | 8192 | 21 | 325230 | 1126568 | 305118651 | 918234049 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 24 | 8192 | 21 | 344818 | 704383 | 305804449 | 920055502 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 25 | 8192 | 21 | 315512 | 641673 | 306371560 | 921273765 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 26 | 8192 | 20 | 309880 | 843928 | 306882423 | 922494863 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 27 | 8192 | 20 | 308157 | 666921 | 307396945 | 923652159 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 28 | 8192 | 20 | 293580 | 683012 | 307902879 | 924808514 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 29 | 8192 | 20 | 298288 | 745241 | 308423663 | 925900455 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 30 | 8192 | 20 | 298689 | 685998 | 308949435 | 927170066 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 31 | 8192 | 20 | 297637 | 628067 | 309475337 | 928419858 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 32 | 8192 | 20 | 309339 | 573974 | 310011619 | 929508474 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 33 | 8192 | 20 | 299371 | 552043 | 310538454 | 930506557 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 34 | 8192 | 20 | 300142 | 566019 | 311072141 | 931511883 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 35 | 8192 | 20 | 297046 | 743948 | 311594748 | 932759812 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 36 | 8192 | 20 | 302847 | 635471 | 312131642 | 934110258 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 37 | 8192 | 20 | 302136 | 632606 | 312670349 | 935166310 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 38 | 8192 | 20 | 308398 | 793152 | 313210768 | 936774175 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 39 | 8192 | 20 | 309901 | 893313 | 313744466 | 938062873 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 40 | 8192 | 20 | 314780 | 565498 | 314268996 | 939120729 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 41 | 8192 | 20 | 322765 | 549117 | 314811360 | 940165091 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 42 | 8192 | 20 | 290133 | 681980 | 315326492 | 941424051 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 43 | 8192 | 20 | 294561 | 531383 | 315822658 | 942382428 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 44 | 8192 | 20 | 298178 | 557563 | 316283557 | 943345003 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 45 | 8192 | 20 | 291275 | 550128 | 316748153 | 944267692 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 46 | 8192 | 20 | 292968 | 549518 | 317213169 | 945150415 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 47 | 8192 | 20 | 291335 | 541212 | 317684498 | 946035452 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 48 | 8192 | 20 | 307125 | 575006 | 318156577 | 946981676 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 49 | 8192 | 20 | 314039 | 544118 | 318628327 | 947875560 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 50 | 8192 | 20 | 300834 | 548165 | 319101239 | 948771809 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 51 | 8192 | 20 | 301455 | 544458 | 319567999 | 949661425 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 52 | 8192 | 20 | 306475 | 810896 | 320011434 | 950521535 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 53 | 8192 | 20 | 311574 | 1218683 | 320479376 | 951406061 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 54 | 8192 | 20 | 318928 | 744770 | 320934824 | 952484207 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 55 | 8192 | 20 | 315101 | 618178 | 321398278 | 953368853 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 56 | 8192 | 20 | 290484 | 614321 | 321885086 | 954244913 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 57 | 8192 | 20 | 297458 | 595295 | 322350123 | 955160590 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 58 | 8192 | 20 | 290594 | 594143 | 322818907 | 956036609 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 59 | 8192 | 20 | 291786 | 616445 | 323273814 | 956939972 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 60 | 8192 | 20 | 294993 | 625814 | 366769988 | 1107152868 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 61 | 8192 | 20 | 303268 | 611946 | 367405129 | 1108318531 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 62 | 8192 | 20 | 317305 | 631615 | 368078844 | 1109584394 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |
| 63 | 8192 | 20 | 314440 | 654437 | 368719475 | 1110894992 | 4 | 3 | 14 | 3 | 16 | 0 | 14 | 1 | 3115 | true |

#### Fairness observation and fairness point

The strengthened workload keeps pending work on every co-located connection across multiple
turns (7 consecutive pending turns per connection, cap-reaching deferrals). With the
pre-fairness client session actor loop, a busy actor immediately re-entered its next turn
while pending work existed; the FAIR1 scenario observes a two-turn same-connection run while
the other connection has queued unforwarded work at the pre-fix benchmark commit. The client
session actor loop now passes through one owner-lane scheduling slice after each busy turn when
pending work remains: `yieldActorSlice` enqueues its own continuation with
`LeanIn.Task.Item.ofDeferred` on the owner-lane route (`ctx.ownerWake?`, falling back to
`ctx.resume`), retaining pending queues, events, retained receive/mailbox/deadline arms, and
wake state unchanged. Turn contents, `TurnConfig` caps, stream ordering, teardown, server
loop, and public `QuicDriver` API/observations are unchanged.

FAIR1 pre-fix failure (revision `705c1b36c9581a5238f81c59b0137ec82cb31618`, isolated throwaway
archive, same contract bytes, exit 1):

```text
BENCH leg=0 op=FAIR1_fairness warmup=0 iterations=0 turn_count=18 turn_sequence=0,0,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1 per_connection_turns=0:9,1:9 per_connection_max_same_connection_run_while_other_queued=0:2,1:2 max_same_connection_run_turns_while_other_queued=2 fairness_relevant_turns=17 pending_driver_timers_after_teardown=0
quic-driver-bench: FAIR1 fairness assertion failed: max consecutive same-connection live-hook turns while the other connection had queued unforwarded work = 2 (expected <= 1); per_connection_max_run=0:2,1:2; per_connection_turns=0:9,1:9; turn_sequence=0,0,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1
```

FAIR1 green on the fixed tree (same contract bytes, exit 0):

```text
BENCH leg=0 op=FAIR1_fairness warmup=0 iterations=0 turn_count=18 turn_sequence=1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0 per_connection_turns=0:9,1:9 per_connection_max_same_connection_run_while_other_queued=0:1,1:1 max_same_connection_run_turns_while_other_queued=1 fairness_relevant_turns=17 pending_driver_timers_after_teardown=0
BENCH leg=0 op=FAIR1_result warmup=0 iterations=0 forwarded_pieces_per_connection=4 forwarded_bytes_per_connection=4096 payload_exact=true fifo_progress_sequence=true fin_forwarded=true max_same_connection_run_turns_while_other_queued=1 pending_driver_timers_after_teardown=0 fairness_ok=true
```

In the post-fix benchmark the structural maximum same-connection run is 0 at N=1 and 2 at
N=16/64, with only connection 0 at 2 and every other connection at 1
(`per_connection_max_same_connection_run_turns_while_other_queued` is
`0` at N=1, `2,1,...,1` at N=16, and `2,1,...,1` at N=64). Connection 0's extra turn occurs at
the first-wake boundary: server-emitted pieces are already queued for all connections before
the other client actors become runnable, so connection 0 yields and runs one additional turn
while no co-located client actor is ready yet. The gated FAIR1 scenario holds both
connections queued before observation and asserts the steady-state maximum of 1. The earlier
four-turn wait-count criterion was replaced because under round-robin a queued connection
can legitimately wait up to N-1 other connections' turns; `max_wait_turns_while_queued`
(0/15/45) and the no-progress gap distributions are retained as observations only.

#### Limits

- Loopback only (`127.0.0.1`), real TLS 1.3 with temporary credentials; no public network.
- Timings and RSS are host-, load-, and iteration-history-dependent observations, not
  universal performance promises. The shared measured window includes the scheduled idle
  gap and the server's post-emission validation reads; per-connection rows also report the
  active first-to-last client-progress window and throughput.
- During N=64 setup, client Initial retransmissions under concurrent setup produced stale
  handshaking server connections that were shut down through the public API; the count is
  recorded as `duplicate_server_connections_discarded` with
  `duplicate_server_connections_scope=setup_only_excluded_from_window` (0 at N=1/16 and 20–22
  observed across N=64 runs). This is setup-only cleanup outside the measured window and not
  a steady-state client-scaling measurement.
- The `quic-driver-check` suite remains 31 groups/279 cases with
  `packages/quic-driver/tests/driver-check.sh` and
  `packages/quic-driver/tests/driver-contract.md` unchanged; the FAIR1 contract lives
  bench-side at `packages/quic-driver/bench/tests/fairness-contract.md`.

### Final gate

The final code tree (benchmark and fairness commits together with the documentation edits)
was checked in one invocation under the host heavy-build lock on the warmed incremental
build tree: root `lake build` and `lake exe quic-check` (exit 0, 8124 cases), `packages/quic-crypto`
build/check (457 cases), `packages/leanin-quic` build/check (1598 cases),
`packages/quic-tls` build/check (310 pure cases plus its peer groups), `packages/quic-driver`
build/check (31 groups/279 cases), the crypto/TLS/driver `contract-package.sh` and
`contract-root-ffi-free.sh` checks (all `PKG1`/`FFI1` green), and
`packages/quic-interop/interop.sh` (exit 0, `interop: ok client->server=47 bytes
server->client=47 bytes`). `packages/quic-driver/tests/driver-check.sh`,
`packages/quic-driver/tests/driver-contract.md`, and the 31-group/279-case driver register
are unchanged.

## PB receive-path before/after (LeanIn v0.29.0 → v0.30.0)

This section records the PB receive-path before/after observation on the unchanged bench
harness. No production API adoption, instrumentation, or harness code change was made;
`git diff 32adc65 -- packages/quic-driver/bench/Bench packages/quic-driver/bench/BenchMain.lean packages/quic-driver/bench/run.sh` is empty for the measured tree.

### Context

- Host: `guanyin`, Linux 6.18.68, `x86_64`, 32 logical CPUs; same host and same session
  for both sides, under the shared heavy-build lock with the lock released between legs.
- Toolchain: Lean 4.35.0 (`leanprover/lean4:v4.35.0`) through the repository flake
  (`nix develop "path:$PWD"`); clock Lean `IO.monoNanosNow` (monotonic nanoseconds).
- Before: isolated base copy `/tmp/pb-before-base` at base revision
  `32adc65b691e06104ab2c0bd5ab4ce707238ef23` with LeanIn v0.29.0 materialized at
  `494592a7937e45527a676d200f78b5e298e671c5` (carrier lakefile/manifests pin v0.29.0); fresh
  `lake build quic-driver-bench` (396 jobs).
- After: worktree at commit `0aa17383d3331377a6a9342ce8af3f1081d99dd6` ("carrier: pin LeanIn
  v0.30.0") with LeanIn v0.30.0 materialized at `6d07ef3f43296b257f7798846d05a051069c976c`;
  `lake build quic-driver-bench` (402 jobs, warmed/rebuilt).
- Selected receive-path rows: leg 1 `read_data` (timed driver read/consume path over prepared
  bytes, with `read_zero`/`flush_data`/`flush_empty` context) and leg 3 `live_workload`
  (live loopback receive counters). Both commands exited 0 on both sides.

### Exact commands

Before, from the isolated base copy:

```bash
flock /tmp/maren-heavy-build.lock nix develop "path:/tmp/pb-before-base" -c bash -c \
  'cd packages/quic-driver && bash bench/run.sh --legs=1 --warmup=10 --iterations=50'
flock /tmp/maren-heavy-build.lock nix develop "path:/tmp/pb-before-base" -c bash -c \
  'cd packages/quic-driver && bash bench/run.sh --legs=3'
```

After, from the worktree:

```bash
flock /tmp/maren-heavy-build.lock nix develop "path:$PWD" -c bash -c \
  'cd packages/quic-driver && bash bench/run.sh --legs=1 --warmup=10 --iterations=50'
flock /tmp/maren-heavy-build.lock nix develop "path:$PWD" -c bash -c \
  'cd packages/quic-driver && bash bench/run.sh --legs=3'
```

Observed exit statuses: `0` for all four invocations.

### Complete observed output

Before, leg 1 (exit `0`):

```text
BENCH_CONFIG legs=[1] warmup=10 iterations=50 sizes=[64, 512, 4096, 16384]
BENCH leg=1 op=flush_empty warmup=10 iterations=50 count=50 total_ns=48216 min_ns=400 mean_ns=964 median_ns=491 p95_ns=2354 max_ns=3587
BENCH leg=1 op=read_zero warmup=10 iterations=50 count=50 total_ns=285438 min_ns=4308 mean_ns=5708 median_ns=4950 p95_ns=7625 max_ns=33093 delta_above_flush_mean_ns=4744 delta_above_flush_median_ns=4459
BENCH leg=1 op=finish warmup=10 iterations=50 count=50 total_ns=15427373 min_ns=298309 mean_ns=308547 median_ns=306654 p95_ns=323957 max_ns=340328 delta_above_flush_mean_ns=307583 delta_above_flush_median_ns=306163
BENCH leg=1 op=reset warmup=10 iterations=50 count=50 total_ns=29036182 min_ns=563002 mean_ns=580723 median_ns=578342 p95_ns=608249 max_ns=619250 delta_above_flush_mean_ns=579759 delta_above_flush_median_ns=577851
BENCH leg=1 op=stopSending warmup=10 iterations=50 count=50 total_ns=46406487 min_ns=408408 mean_ns=928129 median_ns=782551 p95_ns=1494277 max_ns=1495991 delta_above_flush_mean_ns=927165 delta_above_flush_median_ns=782060
BENCH leg=1 op=flush_data warmup=10 iterations=50 count=50 total_ns=27816686 min_ns=366388 mean_ns=556333 median_ns=429288 p95_ns=757423 max_ns=788482 delta_above_flush_mean_ns=555369 delta_above_flush_median_ns=428797
BENCH leg=1 op=read_data warmup=10 iterations=50 count=50 total_ns=71831755 min_ns=1372756 mean_ns=1436635 median_ns=1436166 p95_ns=1483096 max_ns=1537510 delta_above_flush_mean_ns=1435671 delta_above_flush_median_ns=1435675
BENCH leg=1 op=openStream warmup=10 iterations=50 count=50 total_ns=27408893 min_ns=423957 mean_ns=548177 median_ns=556480 p95_ns=670558 max_ns=693040 delta_above_flush_mean_ns=547213 delta_above_flush_median_ns=555989
```

Before, leg 3 (exit `0`):

```text
BENCH_CONFIG legs=[3] warmup=50 iterations=300 sizes=[64, 512, 4096, 16384]
BENCH leg=3 op=live_workload warmup=50 iterations=300 chunks=16 chunk_bytes=4096 payload_bytes=65536 datagrams_sent_delta=33 datagrams_received_delta=33 bytes_sent_delta=66599 bytes_received_delta=987 owner_turns_delta=33 hook_invocations_delta=33 events_hw_before=1 events_hw_after=2 events_hw_delta=1 packets_hw_before=1 packets_hw_after=1 packets_hw_delta=0 actions_hw_before=0 actions_hw_after=0 actions_hw_delta=0 datagrams_sent_per_turn=1.000 datagrams_received_per_turn=1.000 datagrams_total_per_turn=2.000 bytes_sent_per_datagram=2018.152 bytes_received_per_datagram=29.909 wire_bytes_per_turn=2048.061 account_app_write_conversion_bytes=65536 account_app_write_append_copy_bytes=65536 account_app_flush_compare_bytes=65536 account_app_flush_drop_bytes=0 account_wire_sent_bytes=66599 account_wire_received_bytes=987
```

After, leg 1 (exit `0`):

```text
BENCH_CONFIG legs=[1] warmup=10 iterations=50 sizes=[64, 512, 4096, 16384]
BENCH leg=1 op=flush_empty warmup=10 iterations=50 count=50 total_ns=67328 min_ns=381 mean_ns=1346 median_ns=470 p95_ns=3407 max_ns=11351
BENCH leg=1 op=read_zero warmup=10 iterations=50 count=50 total_ns=265413 min_ns=4498 mean_ns=5308 median_ns=5129 p95_ns=6934 max_ns=7163 delta_above_flush_mean_ns=3962 delta_above_flush_median_ns=4659
BENCH leg=1 op=finish warmup=10 iterations=50 count=50 total_ns=19094878 min_ns=315791 mean_ns=381897 median_ns=343414 p95_ns=486157 max_ns=756231 delta_above_flush_mean_ns=380551 delta_above_flush_median_ns=342944
BENCH leg=1 op=reset warmup=10 iterations=50 count=50 total_ns=34561308 min_ns=595565 mean_ns=691226 median_ns=630331 p95_ns=923559 max_ns=934110 delta_above_flush_mean_ns=689880 delta_above_flush_median_ns=629861
BENCH leg=1 op=stopSending warmup=10 iterations=50 count=50 total_ns=56090582 min_ns=430260 mean_ns=1121811 median_ns=1110195 p95_ns=2167018 max_ns=2410874 delta_above_flush_mean_ns=1120465 delta_above_flush_median_ns=1109725
BENCH leg=1 op=flush_data warmup=10 iterations=50 count=50 total_ns=30529293 min_ns=376478 mean_ns=610585 median_ns=726965 p95_ns=927898 max_ns=1322810 delta_above_flush_mean_ns=609239 delta_above_flush_median_ns=726495
BENCH leg=1 op=read_data warmup=10 iterations=50 count=50 total_ns=74232581 min_ns=1440655 mean_ns=1484651 median_ns=1483366 p95_ns=1520958 max_ns=1591703 delta_above_flush_mean_ns=1483305 delta_above_flush_median_ns=1482896
BENCH leg=1 op=openStream warmup=10 iterations=50 count=50 total_ns=27659668 min_ns=431262 mean_ns=553193 median_ns=548685 p95_ns=662913 max_ns=728699 delta_above_flush_mean_ns=551847 delta_above_flush_median_ns=548215
```

After, leg 3 (exit `0`):

```text
BENCH_CONFIG legs=[3] warmup=50 iterations=300 sizes=[64, 512, 4096, 16384]
BENCH leg=3 op=live_workload warmup=50 iterations=300 chunks=16 chunk_bytes=4096 payload_bytes=65536 datagrams_sent_delta=33 datagrams_received_delta=33 bytes_sent_delta=66599 bytes_received_delta=987 owner_turns_delta=33 hook_invocations_delta=33 events_hw_before=1 events_hw_after=2 events_hw_delta=1 packets_hw_before=1 packets_hw_after=1 packets_hw_delta=0 actions_hw_before=0 actions_hw_after=0 actions_hw_delta=0 datagrams_sent_per_turn=1.000 datagrams_received_per_turn=1.000 datagrams_total_per_turn=2.000 bytes_sent_per_datagram=2018.152 bytes_received_per_datagram=29.909 wire_bytes_per_turn=2048.061 account_app_write_conversion_bytes=65536 account_app_write_append_copy_bytes=65536 account_app_flush_compare_bytes=65536 account_app_flush_drop_bytes=0 account_wire_sent_bytes=66599 account_wire_received_bytes=987
```

### Paired comparison

Leg 1 medians (ns), same host and session:

| operation | before median ns | after median ns | delta median ns | delta % |
| --- | ---: | ---: | ---: | ---: |
| `flush_empty` | 491 | 470 | -21 | -4.3% |
| `read_zero` | 4,950 | 5,129 | +179 | +3.6% |
| `finish` | 306,654 | 343,414 | +36,760 | +12.0% |
| `reset` | 578,342 | 630,331 | +51,989 | +9.0% |
| `stopSending` | 782,551 | 1,110,195 | +327,644 | +41.9% |
| `flush_data` | 429,288 | 726,965 | +297,677 | +69.3% |
| `read_data` | 1,436,166 | 1,483,366 | +47,200 | +3.3% |
| `openStream` | 556,480 | 548,685 | -7,795 | -1.4% |

`read_data` mean changed 1,436,635 → 1,484,651 ns (+48,016 ns, +3.3%), p95 1,483,096 →
1,520,958 ns, min 1,372,756 → 1,440,655 ns, max 1,537,510 → 1,591,703 ns. The other leg-1
rows moved both directions with wide single-session variance (`flush_data` and `stopSending`
show the largest increases; `openStream` is slightly lower), consistent with host/load noise
on 50-iteration runs.

Leg 3 live receive counters were identical before and after:

| counter | before | after |
| --- | ---: | ---: |
| `datagrams_sent_delta` | 33 | 33 |
| `datagrams_received_delta` | 33 | 33 |
| `bytes_sent_delta` | 66,599 | 66,599 |
| `bytes_received_delta` | 987 | 987 |
| `owner_turns_delta` | 33 | 33 |
| `hook_invocations_delta` | 33 | 33 |
| `datagrams_received_per_turn` | 1.000 | 1.000 |
| `bytes_received_per_datagram` | 29.909 | 29.909 |
| `wire_bytes_per_turn` | 2048.061 | 2048.061 |
| `account_wire_received_bytes` | 987 | 987 |

### Result and limits

- The primary receive-path row, leg 1 `read_data` median, is 1,436,166 ns before and
  1,483,366 ns after: a +47,200 ns (+3.3%) difference within host/load noise. No
  performance-improvement claim is made from these observations.
- Leg 3 live received datagram/byte/turn counters and per-turn/per-datagram ratios are
  identical before and after.
- Timings are host- and load-dependent observations from a single session of 50-iteration
  leg-1 runs and the default leg-3 run; they are not universal performance promises or
  thresholds. The unchanged harness's byte/FIN/teardown invariants are the assertions, and
  all four runs exited `0`.
- The harness bytes are identical before and after (`git diff 32adc65 -- packages/quic-driver/bench` empty
  for the measured tree); no bench code, production API adoption, or instrumentation was
  added.

## PIN receive-path before/after (LeanIn v0.30.0 → v0.34.1; sc-tls-lean v0.8.0 → v0.9.0)

### Setup and revisions

- Before: isolated base copy at revision
  `c0e1c747cc8051aea057573b5f2c1610e278fc1a` with LeanIn v0.30.0
  `6d07ef3f43296b257f7798846d05a051069c976c` and `sc-tls-lean` v0.8.0
  `766d720d0cc55416b634772b192f807265c2e6c2` materialized from its tracked fixture bundles.
- After: worktree at branch `wi/pin-0341` with commits
  `b08f25d0aa2958f9b0c3006072bdfa48cbda02a3` (carrier LeanIn v0.34.1) and
  `4199423654271846ee1ed9d879f5c6a0161dceb7` (`sc-tls-lean` v0.9.0), with the driver/interop
  manifest and fixture pin changes present in the worktree at measurement time (pin tree with
  LeanIn v0.34.1 `8fd028ee28d00368e40c2fcfad1c31258f4ef099` and `sc-tls-lean` v0.9.0
  `d6496a88f9a08288b9fb418a40144095175deb86`).
- Host and session: `guanyin`, Linux 6.18.68 `x86_64`, 32 logical CPUs, same session
  2026-12-26.
- Toolchain: Lean 4.35.0 (`leanprover/lean4:v4.35.0`, observed as
  `leanin-quic: Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
  eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`) through the repository flake
  (`nix develop --offline`, the isolated copy before and the worktree after);
  clock Lean `IO.monoNanosNow` (monotonic nanoseconds).
- Build-tree state: before — isolated copy with dependency
  checkouts in `.lake/packages/` (`leanin` at `6d07ef3f43296b257f7798846d05a051069c976c`,
  `tls` at `766d720d0cc55416b634772b192f807265c2e6c2`, `sc-crypto-ffi` at
  `8541e02454cc9202f4bc681607d2ef726efc6662`), and `lake build quic-driver-bench` completed
  `402` jobs (the log contains `326` `Built` lines and `85` `Replayed` lines); after — warmed
  incremental worktree tree with dependency checkouts in `.lake/packages/` (`leanin` at
  `8fd028ee28d00368e40c2fcfad1c31258f4ef099`, `tls` at
  `d6496a88f9a08288b9fb418a40144095175deb86`, `sc-crypto-ffi` at
  `8541e02454cc9202f4bc681607d2ef726efc6662`), and `lake build quic-driver-bench` completed
  `402` jobs (the log contains `30` `Built` lines and `80` `Replayed` lines).
- Run windows (UTC, 2026-12-26): before leg 1 build+run started `09:48:06`, before leg 3
  started `09:50:39`, and before finished at `09:53:42`; after leg 1 ran `13:22:22`–`13:22:53`
  and after leg 3 ran `13:23:02`–`13:23:06`.
- Lock: each outer invocation ran under the shared `flock` heavy-build lock; the lock was
  released between benchmark legs; no nested lock was used.
- Offline dependency rewrites: before `GIT_CONFIG_COUNT=3` maps
  `https://github.com/scidonia/sc-crypto-lean.git`, `.../sc-tls-lean.git`, and
  `.../leanin.git` to local bare repositories materialized from the old fixture bundles;
  after the same URLs map to local bare repositories materialized from the new fixture
  bundles; both use `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`,
  `GIT_ALLOW_PROTOCOL=file`, and `GIT_TERMINAL_PROMPT=0`. The exact URL rewrites are in
  the command blocks below.
- Harness bytes: `git diff c0e1c747cc8051aea057573b5f2c1610e278fc1a -- packages/quic-driver/bench/Bench packages/quic-driver/bench/BenchMain.lean packages/quic-driver/bench/run.sh`
  = `empty (0 bytes)`.

### Exact commands and exit statuses

After commands ran from the worktree root, so `path:$PWD` resolves to that tree.

Before, leg 1:

```bash
GIT_CONFIG_COUNT=3 \
GIT_CONFIG_KEY_0="url.file:///tmp/pin-bare-base/crypto.git.insteadOf" \
GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git" \
GIT_CONFIG_KEY_1="url.file:///tmp/pin-bare-base/tls.git.insteadOf" \
GIT_CONFIG_VALUE_1="https://github.com/scidonia/sc-tls-lean.git" \
GIT_CONFIG_KEY_2="url.file:///tmp/pin-bare-base/leanin.git.insteadOf" \
GIT_CONFIG_VALUE_2="https://github.com/scidonia/leanin.git" \
GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 \
flock /tmp/maren-heavy-build.lock nix develop --offline "path:/tmp/pin-before-base" -c bash -c \
  'cd packages/quic-driver && lake build quic-driver-bench && bash bench/run.sh --legs=1 --warmup=10 --iterations=50'
```

- exit: `0`
- output:

```text
BENCH_CONFIG legs=[1] warmup=10 iterations=50 sizes=[64, 512, 4096, 16384]
BENCH leg=1 op=flush_empty warmup=10 iterations=50 count=50 total_ns=67978 min_ns=400 mean_ns=1359 median_ns=531 p95_ns=4128 max_ns=5731
BENCH leg=1 op=read_zero warmup=10 iterations=50 count=50 total_ns=293123 min_ns=4569 mean_ns=5862 median_ns=5330 p95_ns=8175 max_ns=15359 delta_above_flush_mean_ns=4503 delta_above_flush_median_ns=4799
BENCH leg=1 op=finish warmup=10 iterations=50 count=50 total_ns=16669078 min_ns=323246 mean_ns=333381 median_ns=329718 p95_ns=351750 max_ns=378380 delta_above_flush_mean_ns=332022 delta_above_flush_median_ns=329187
BENCH leg=1 op=reset warmup=10 iterations=50 count=50 total_ns=36074392 min_ns=592188 mean_ns=721487 median_ns=629409 p95_ns=958987 max_ns=3518481 delta_above_flush_mean_ns=720128 delta_above_flush_median_ns=628878
BENCH leg=1 op=stopSending warmup=10 iterations=50 count=50 total_ns=49263837 min_ns=437152 mean_ns=985276 median_ns=807217 p95_ns=1599095 max_ns=1697573 delta_above_flush_mean_ns=983917 delta_above_flush_median_ns=806686
BENCH leg=1 op=flush_data warmup=10 iterations=50 count=50 total_ns=31168636 min_ns=395213 mean_ns=623372 median_ns=762081 p95_ns=891719 max_ns=933057 delta_above_flush_mean_ns=622013 delta_above_flush_median_ns=761550
BENCH leg=1 op=read_data warmup=10 iterations=50 count=50 total_ns=81296595 min_ns=1483296 mean_ns=1625931 median_ns=1551495 p95_ns=2032832 max_ns=2563663 delta_above_flush_mean_ns=1624572 delta_above_flush_median_ns=1550964
BENCH leg=1 op=openStream warmup=10 iterations=50 count=50 total_ns=28005382 min_ns=443324 mean_ns=560107 median_ns=559005 p95_ns=664466 max_ns=677511 delta_above_flush_mean_ns=558748 delta_above_flush_median_ns=558474
```

Before, leg 3:

```bash
GIT_CONFIG_COUNT=3 \
GIT_CONFIG_KEY_0="url.file:///tmp/pin-bare-base/crypto.git.insteadOf" \
GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git" \
GIT_CONFIG_KEY_1="url.file:///tmp/pin-bare-base/tls.git.insteadOf" \
GIT_CONFIG_VALUE_1="https://github.com/scidonia/sc-tls-lean.git" \
GIT_CONFIG_KEY_2="url.file:///tmp/pin-bare-base/leanin.git.insteadOf" \
GIT_CONFIG_VALUE_2="https://github.com/scidonia/leanin.git" \
GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 \
flock /tmp/maren-heavy-build.lock nix develop --offline "path:/tmp/pin-before-base" -c bash -c \
  'cd packages/quic-driver && bash bench/run.sh --legs=3'
```

- exit: `0`
- output:

```text
BENCH_CONFIG legs=[3] warmup=50 iterations=300 sizes=[64, 512, 4096, 16384]
BENCH leg=3 op=live_workload warmup=50 iterations=300 chunks=16 chunk_bytes=4096 payload_bytes=65536 datagrams_sent_delta=33 datagrams_received_delta=33 bytes_sent_delta=66599 bytes_received_delta=987 owner_turns_delta=33 hook_invocations_delta=33 events_hw_before=1 events_hw_after=2 events_hw_delta=1 packets_hw_before=1 packets_hw_after=1 packets_hw_delta=0 actions_hw_before=0 actions_hw_after=0 actions_hw_delta=0 datagrams_sent_per_turn=1.000 datagrams_received_per_turn=1.000 datagrams_total_per_turn=2.000 bytes_sent_per_datagram=2018.152 bytes_received_per_datagram=29.909 wire_bytes_per_turn=2048.061 account_app_write_conversion_bytes=65536 account_app_write_append_copy_bytes=65536 account_app_flush_compare_bytes=65536 account_app_flush_drop_bytes=0 account_wire_sent_bytes=66599 account_wire_received_bytes=987
```

After, leg 1:

```bash
GIT_CONFIG_COUNT=3 \
GIT_CONFIG_KEY_0="url.file:///tmp/pin-0341-deps/sc-crypto-lean.git.insteadOf" \
GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git" \
GIT_CONFIG_KEY_1="url.file:///tmp/pin-0341-deps/tls.git.insteadOf" \
GIT_CONFIG_VALUE_1="https://github.com/scidonia/sc-tls-lean.git" \
GIT_CONFIG_KEY_2="url.file:///tmp/pin-0341-deps/leanin.git.insteadOf" \
GIT_CONFIG_VALUE_2="https://github.com/scidonia/leanin.git" \
GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 \
flock /tmp/maren-heavy-build.lock nix develop --offline "path:$PWD" -c bash -c \
  'cd packages/quic-driver && lake build quic-driver-bench && bash bench/run.sh --legs=1 --warmup=10 --iterations=50'
```

- exit: `0`
- output:

```text
BENCH_CONFIG legs=[1] warmup=10 iterations=50 sizes=[64, 512, 4096, 16384]
BENCH leg=1 op=flush_empty warmup=10 iterations=50 count=50 total_ns=43793 min_ns=421 mean_ns=875 median_ns=501 p95_ns=1964 max_ns=3386
BENCH leg=1 op=read_zero warmup=10 iterations=50 count=50 total_ns=244572 min_ns=4359 mean_ns=4891 median_ns=4839 p95_ns=5290 max_ns=6933 delta_above_flush_mean_ns=4016 delta_above_flush_median_ns=4338
BENCH leg=1 op=finish warmup=10 iterations=50 count=50 total_ns=15023748 min_ns=294441 mean_ns=300474 median_ns=299371 p95_ns=309770 max_ns=321934 delta_above_flush_mean_ns=299599 delta_above_flush_median_ns=298870
BENCH leg=1 op=reset warmup=10 iterations=50 count=50 total_ns=29126426 min_ns=566028 mean_ns=582528 median_ns=581537 p95_ns=599482 max_ns=610393 delta_above_flush_mean_ns=581653 delta_above_flush_median_ns=581036
BENCH leg=1 op=stopSending warmup=10 iterations=50 count=50 total_ns=45057657 min_ns=405692 mean_ns=901153 median_ns=748696 p95_ns=1450673 max_ns=1462516 delta_above_flush_mean_ns=900278 delta_above_flush_median_ns=748195
BENCH leg=1 op=flush_data warmup=10 iterations=50 count=50 total_ns=27124024 min_ns=357360 mean_ns=542480 median_ns=380054 p95_ns=741412 max_ns=752182 delta_above_flush_mean_ns=541605 delta_above_flush_median_ns=379553
BENCH leg=1 op=read_data warmup=10 iterations=50 count=50 total_ns=69354522 min_ns=1341025 mean_ns=1387090 median_ns=1389467 p95_ns=1416449 max_ns=1424743 delta_above_flush_mean_ns=1386215 delta_above_flush_median_ns=1388966
BENCH leg=1 op=openStream warmup=10 iterations=50 count=50 total_ns=25956080 min_ns=404160 mean_ns=519121 median_ns=512697 p95_ns=639888 max_ns=642314 delta_above_flush_mean_ns=518246 delta_above_flush_median_ns=512196
```

After, leg 3:

```bash
GIT_CONFIG_COUNT=3 \
GIT_CONFIG_KEY_0="url.file:///tmp/pin-0341-deps/sc-crypto-lean.git.insteadOf" \
GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git" \
GIT_CONFIG_KEY_1="url.file:///tmp/pin-0341-deps/tls.git.insteadOf" \
GIT_CONFIG_VALUE_1="https://github.com/scidonia/sc-tls-lean.git" \
GIT_CONFIG_KEY_2="url.file:///tmp/pin-0341-deps/leanin.git.insteadOf" \
GIT_CONFIG_VALUE_2="https://github.com/scidonia/leanin.git" \
GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file GIT_TERMINAL_PROMPT=0 \
flock /tmp/maren-heavy-build.lock nix develop --offline "path:$PWD" -c bash -c \
  'cd packages/quic-driver && bash bench/run.sh --legs=3'
```

- exit: `0`
- output:

```text
BENCH_CONFIG legs=[3] warmup=50 iterations=300 sizes=[64, 512, 4096, 16384]
BENCH leg=3 op=live_workload warmup=50 iterations=300 chunks=16 chunk_bytes=4096 payload_bytes=65536 datagrams_sent_delta=33 datagrams_received_delta=33 bytes_sent_delta=66599 bytes_received_delta=987 owner_turns_delta=33 hook_invocations_delta=33 events_hw_before=1 events_hw_after=2 events_hw_delta=1 packets_hw_before=1 packets_hw_after=1 packets_hw_delta=0 actions_hw_before=0 actions_hw_after=0 actions_hw_delta=0 datagrams_sent_per_turn=1.000 datagrams_received_per_turn=1.000 datagrams_total_per_turn=2.000 bytes_sent_per_datagram=2018.152 bytes_received_per_datagram=29.909 wire_bytes_per_turn=2048.061 account_app_write_conversion_bytes=65536 account_app_write_append_copy_bytes=65536 account_app_flush_compare_bytes=65536 account_app_flush_drop_bytes=0 account_wire_sent_bytes=66599 account_wire_received_bytes=987
```

### Paired comparison

| leg / row | before | after | delta |
| --- | ---: | ---: | ---: |
| leg 1 `read_data` median (ns) | 1,551,495 | 1,389,467 | -162,028 (-10.4%) |
| leg 1 `read_zero` median (ns) | 5,330 | 4,839 | -491 |
| leg 1 `flush_data` median (ns) | 762,081 | 380,054 | -382,027 |
| leg 1 `flush_empty` median (ns) | 531 | 501 | -30 |
| leg 1 `openStream` median (ns) | 559,005 | 512,697 | -46,308 |
| leg 1 `stopSending` median (ns) | 807,217 | 748,696 | -58,521 |
| leg 3 `datagrams_sent_delta` | 33 | 33 | 0 |
| leg 3 `datagrams_received_delta` | 33 | 33 | 0 |
| leg 3 `bytes_sent_delta` | 66,599 | 66,599 | 0 |
| leg 3 `bytes_received_delta` | 987 | 987 | 0 |
| leg 3 `owner_turns_delta` | 33 | 33 | 0 |
| leg 3 `hook_invocations_delta` | 33 | 33 | 0 |
| leg 3 `datagrams_received_per_turn` | 1.000 | 1.000 | 0.000 |
| leg 3 `bytes_received_per_datagram` | 29.909 | 29.909 | 0.000 |

Leg-1 mean/p95/min/max rows (ns), all observed leg-1 operations (the operations in the table
above plus `finish` and `reset`):

| operation | before mean | before p95 | before min | before max | after mean | after p95 | after min | after max |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `flush_empty` | 1,359 | 4,128 | 400 | 5,731 | 875 | 1,964 | 421 | 3,386 |
| `read_zero` | 5,862 | 8,175 | 4,569 | 15,359 | 4,891 | 5,290 | 4,359 | 6,933 |
| `finish` | 333,381 | 351,750 | 323,246 | 378,380 | 300,474 | 309,770 | 294,441 | 321,934 |
| `reset` | 721,487 | 958,987 | 592,188 | 3,518,481 | 582,528 | 599,482 | 566,028 | 610,393 |
| `stopSending` | 985,276 | 1,599,095 | 437,152 | 1,697,573 | 901,153 | 1,450,673 | 405,692 | 1,462,516 |
| `flush_data` | 623,372 | 891,719 | 395,213 | 933,057 | 542,480 | 741,412 | 357,360 | 752,182 |
| `read_data` | 1,625,931 | 2,032,832 | 1,483,296 | 2,563,663 | 1,387,090 | 1,416,449 | 1,341,025 | 1,424,743 |
| `openStream` | 560,107 | 664,466 | 443,324 | 677,511 | 519,121 | 639,888 | 404,160 | 642,314 |

Other observed rows: the `total_ns` values are in the complete output above; leg 3 also
reported `events_hw_before=1`, `events_hw_after=2`, `events_hw_delta=1`,
`packets_hw_before=1`, `packets_hw_after=1`, `packets_hw_delta=0`, `actions_hw_before=0`,
`actions_hw_after=0`, `actions_hw_delta=0`, `datagrams_sent_per_turn=1.000`,
`datagrams_total_per_turn=2.000`, `bytes_sent_per_datagram=2018.152`,
`wire_bytes_per_turn=2048.061`, `account_app_write_conversion_bytes=65536`,
`account_app_write_append_copy_bytes=65536`, `account_app_flush_compare_bytes=65536`,
`account_app_flush_drop_bytes=0`, `account_wire_sent_bytes=66599`, and
`account_wire_received_bytes=987`, identical before and after.

### Result and limits

- Observed result (honest, no performance-improvement claim unless directly observed):
  leg 1 `read_data` median is 1,551,495 ns before and 1,389,467 ns after, a -162,028 ns
  (-10.4%) difference observed in this single same-host session under the shared lock; the
  other leg-1 medians also moved downward in the same observation (`flush_empty` 531→501,
  `read_zero` 5,330→4,839, `finish` 329,718→299,371, `reset` 629,409→581,537, `stopSending`
  807,217→748,696, `flush_data` 762,081→380,054, `openStream` 559,005→512,697). The
  `read_data` mean/p95/min/max were 1,625,931/2,032,832/1,483,296/2,563,663 ns before and
  1,387,090/1,416,449/1,341,025/1,424,743 ns after. Leg 3 live counters were identical
  before and after: 33 datagrams sent and received, 66,599 bytes sent, 987 bytes received,
  33 owner turns, 33 hook invocations, 1.000 datagrams received per turn, 2.000 total
  datagrams per turn, and 29.909 bytes received per datagram. These are observations from
  this session, not a performance-improvement promise.
- Limits: before and after are separate single-session invocations on the same host under
  the shared lock, with the lock released between legs; leg 1 used `--warmup=10
  --iterations=50` and leg 3 used the default `--warmup=50 --iterations=300`. Timings are
  host- and load-dependent observations, not universal thresholds or performance promises.
  The harness asserts byte/FIN/teardown invariants rather than latency thresholds. No
  lane-scaling leg (`--legs=6`) ran. The before side was an isolated copy at `c0e1c74`
  without a `.git` directory; the after side was the worktree at branch `wi/pin-0341` with
  the driver/interop manifest and fixture pin changes present in the worktree at
  measurement time. Offline dependency rewrites pointed at local bare repositories; no
  network was used.
- The harness was unchanged; no lane-scaling leg (`--legs=6`) ran; before and after readings
  were taken in the same host/session under the shared lock, with the lock released between
  legs. These timings are host- and load-dependent observations, not universal thresholds.
