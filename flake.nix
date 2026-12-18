{
  description = "leanin-quic — a pure, FFI-free QUIC protocol core for Lean 4, with the LeanIn carrier planned separately";

  inputs = {
    # nixpkgs tracks `nixos-unstable`; no revision is written here. flake.lock records the
    # revision actually resolved, and `nix flake update nixpkgs` advances it.
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

    flake-parts.url = "github:hercules-ci/flake-parts";

    treefmt-nix.url = "github:numtide/treefmt-nix";
    treefmt-nix.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs =
    inputs@{ flake-parts, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "x86_64-linux"
        "aarch64-linux"
      ];

      imports = [ inputs.treefmt-nix.flakeModule ];

      perSystem =
        { config, pkgs, ... }:
        let
          # The official binary release of Lean v4.35.0, the version `lean-toolchain` names. The
          # nixpkgs derivation along this line is a release candidate; overriding it to the final
          # tag would compile Lean from source. This tarball is the exact build, so a store that
          # lacks it downloads the release rather than building a toolchain.
          #
          # Each system has its own release tarball, named by the suffix below.
          leanRelease =
            {
              x86_64-linux = {
                suffix = "linux";
                hash = "sha256-colZekRUMkbJInuMrlAXZ+CVzhf21Ei5X8So3Jcmj20=";
              };
              aarch64-linux = {
                suffix = "linux_aarch64";
                hash = "sha256-yPD4o5IOg5cYsTQ+Z4H9gKPpsQJPvNcHjrMPVOgGsCg=";
              };
            }
            .${pkgs.stdenv.hostPlatform.system};
          lean4 = pkgs.stdenv.mkDerivation {
            pname = "lean4";
            version = "4.35.0";
            src = pkgs.fetchurl {
              url = "https://releases.lean-lang.org/lean4/v4.35.0/lean-4.35.0-${leanRelease.suffix}.tar.zst";
              inherit (leanRelease) hash;
            };
            nativeBuildInputs = [
              pkgs.autoPatchelfHook
              pkgs.zstd
            ];
            buildInputs = [
              pkgs.stdenv.cc.cc.lib
              pkgs.zlib
            ];
            sourceRoot = "lean-4.35.0-${leanRelease.suffix}";
            unpackPhase = ''
              tar --zstd -xf $src
            '';
            dontStrip = true;
            installPhase = ''
              mkdir -p $out
              cp -a ./. $out/
            '';
          };
        in
        {
          treefmt = {
            projectRootFile = "flake.nix";

            programs = {
              deadnix.enable = true;
              mdformat.enable = true;
              nixfmt.enable = true;
              shellcheck.enable = true;
              shfmt.enable = true;
              statix.enable = true;
              taplo.enable = true;
            };
          };

          # The dev shell carries the pinned toolchain and the natives later work is expected to
          # need: OpenSSL (the locked nixpkgs carries 3.5, whose external QUIC TLS interface is a
          # candidate for the RFC 9001 handshake seam), libuv (LeanIn's socket shim), pkg-config,
          # and a C compiler. The library build today needs none of them. Interop peers
          # (ngtcp2/nghttp3, quiche, a curl with HTTP/3) are added when interop work starts.
          devShells.default = pkgs.mkShell {
            name = "leanin-quic";

            packages = [
              lean4
              pkgs.stdenv.cc
              pkgs.git
              pkgs.bash
              pkgs.coreutils
              pkgs.pkg-config
              config.treefmt.build.wrapper
            ];

            buildInputs = [
              pkgs.openssl
              pkgs.openssl.dev
              pkgs.libuv
              pkgs.libuv.dev
            ];

            shellHook = ''
              printf 'leanin-quic: %s\n' "$(lean --version)"
            '';
          };
        };
    };
}
