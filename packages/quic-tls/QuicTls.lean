import QuicTls.Config

/-!
# Quic TLS binding configuration mapping

`packages/quic-tls` exposes `QuicTls.Config`, `handshakeConfig`, `checkOfferedCipherSuites`, and
`toNativeConfig`, mapping the pure `Quic` TLS binding configuration onto `sc-tls-lean`'s
`Tls.Handshake.Config`.
-/
