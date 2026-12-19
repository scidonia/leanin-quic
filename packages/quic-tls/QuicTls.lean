import QuicTls.Config
import QuicTls.Mapping

/-!
# Quic TLS binding configuration and native mapping

`packages/quic-tls` exposes `QuicTls.Config`, `handshakeConfig`, `checkOfferedCipherSuites`, and
`toNativeConfig`, mapping the pure `Quic` TLS binding configuration onto `sc-tls-lean`'s
`Tls.Handshake.Config`. `QuicTls.Error`, `tlsPhaseOfNative`, `nativePhaseOf`,
`directionOfNative`, `suiteOfNative`, `eventOfNative`, `eventsOfNative`, `errorOfNative`, and
`processNativeEvents` translate native handshake events and errors into the `Quic` handshake
seam and project them through `Quic.processEvents`.
-/
