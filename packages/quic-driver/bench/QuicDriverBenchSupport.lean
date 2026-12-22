import Bench.Stats
import Bench.Pure
import Bench.Live
import Bench.Scale

/-!
# Bench support root

Root module for the `QuicDriverBenchSupport` library so its shared library carries the
initializer the precompiled-imports path expects; the `quic-driver-bench` executable imports the
same bench modules directly.
-/
