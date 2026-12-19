import QuicTls.Config
import QuicTls.Mapping
import QuicTls.Adapter

/-!
# Quic TLS binding configuration, native mapping, and concrete adapter

`packages/quic-tls` exposes `QuicTls.Config`, `handshakeConfig`, `checkOfferedCipherSuites`, and
`toNativeConfig`, mapping the pure `Quic` TLS binding configuration onto `sc-tls-lean`'s
`Tls.Handshake.Config`. `QuicTls.Error`, `tlsPhaseOfNative`, `nativePhaseOf`,
`directionOfNative`, `suiteOfNative`, `eventOfNative`, `eventsOfNative`, `errorOfNative`, and
`processNativeEvents` translate native handshake events and errors into the `Quic` handshake
seam and project them through `Quic.processEvents`.

The concrete IO adapter `QuicTls.Adapter` and its instance `QuicTls.adapter` expose `start`,
`feed`, `drain`, `abort`, and `free` over the upstream opaque `Tls.Handshake.Session` capability
(`QuicTls.Session`); the package defines no pure `Quic.Handshake` instance.
-/
