import QuicLeaninCheck.Check
import QuicLeaninCheck.Crypto
import QuicLeaninCheck.Handshake
import QuicLeaninCheck.Loopback

/-!
# Check support root

Root module for the `QuicLeaninCheckSupport` library so its shared library carries the initializer
Lean's precompiled-imports path expects; the `quic-leanin-check` executable imports the same check
modules directly.
-/
