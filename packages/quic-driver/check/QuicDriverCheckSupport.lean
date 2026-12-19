import QuicDriverCheck
import QuicDriverCheck.Contracts

/-!
# Check support root

Root module for the `QuicDriverCheckSupport` library so its shared library carries the
initializer the precompiled-imports path expects; the `quic-driver-check` executable imports the
same check modules directly.
-/
