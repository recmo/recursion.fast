{
  description = "recursion.fast submission development on x86-64 Linux";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/02c087f3fe673c9e317f206a627cb6b910336dbe";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      # nixpkgs' rustc 1.99 uses LLVM 21. The submitted assembly needs
      # upstream Rust's LLVM 23.1.1 and the corresponding standard library.
      rust = pkgs.stdenv.mkDerivation rec {
        pname = "rust-yukon";
        version = (builtins.fromTOML (builtins.readFile ./service/rust-toolchain.toml)).toolchain.channel;
        srcs = pkgs.lib.mapAttrsToList (component: hash: pkgs.fetchurl {
          url = "https://static.rust-lang.org/dist/2026-10-01/${component}-${version}-x86_64-unknown-linux-gnu.tar.xz";
          inherit hash;
        }) {
          rustc = "sha256-dxcboqA0X98qvE/t2lXW3geNrnpoUnwovox33MlgS9U=";
          rust-std = "sha256-Pljf8tC3IZa16k6QU24XTUAN6IVkpSaUaGuB4JEWmTM=";
          cargo = "sha256-12dJGNKAkwl2FM2XKLbKYNueowOPZA8L0emkGIx1aM4=";
        };
        sourceRoot = ".";
        nativeBuildInputs = [ pkgs.autoPatchelfHook ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
        dontConfigure = true;
        dontBuild = true;
        dontStrip = true;
        installPhase = ''
          for component in rustc rust-std cargo; do
            bash "$component-${version}-x86_64-unknown-linux-gnu/install.sh" \
              --prefix="$out" --disable-ldconfig
          done
        '';
        doInstallCheck = true;
        installCheckPhase = ''
          "$out/bin/rustc" -vV | grep -Fx 'LLVM version: 23.1.1'
          "$out/bin/cargo" --version
        '';
      };
      # Keep the upstream binaries and oleans together for Mathlib cache compatibility.
      lean = pkgs.stdenv.mkDerivation rec {
        pname = "lean";
        version = pkgs.lib.removePrefix "leanprover/lean4:v"
          (pkgs.lib.trim (builtins.readFile ./lean-toolchain));
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
          hash = "sha256-K3qx7YuS0uar+vQTRII7UQBk28nAJgysc+tJarLepus=";
        };
        nativeBuildInputs = [ pkgs.zstd pkgs.patchelf pkgs.makeWrapper ];
        dontConfigure = true;
        dontBuild = true;
        dontFixup = true;
        installPhase = ''
          mkdir -p "$out"
          mv * "$out/"
          for exe in "$out"/bin/*; do
            if patchelf --print-interpreter "$exe" >/dev/null 2>&1; then
              patchelf --set-interpreter "$(cat "$NIX_CC/nix-support/dynamic-linker")" "$exe"
            fi
          done
          # Lean uses its own clang and sysroot to link Lake executables.
          wrapProgram "$out/bin/clang" \
            --add-flags "-Wl,--dynamic-linker=$(cat "$NIX_CC/nix-support/dynamic-linker")"
        '';
      };
      yukon = import ./nix/yukon.nix { inherit pkgs lean rust; };
      # Use the same assembler, linker and static libc as rf-cert. Keep the
      # Ubuntu toolchain scoped to the prover link, away from Cargo's builds.
      proverGcc = pkgs.writeShellScript "rf-gcc" ''
        exec ${pkgs.bubblewrap}/bin/bwrap --die-with-parent --unshare-net \
          --ro-bind ${yukon.ubuntu}/usr /usr --symlink usr/bin /bin \
          --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
          --proc /proc --dev /dev --bind /tmp /tmp --bind "$PWD" "$PWD" \
          --chdir "$PWD" --clearenv --setenv PATH /usr/bin --setenv LC_ALL C \
          -- /usr/bin/gcc "$@"
      '';
    in {
      devShells.${system}.default = pkgs.mkShell {
        packages = with pkgs; [
          rust binutils python3 git curl jq zstd which
          bubblewrap util-linux
          yukon.cert yukon.run
        ];
        shellHook = ''
          export PATH="${lean}/bin:$PATH"
          export GCC="${proverGcc}"
          export LEAN_NUM_THREADS="''${LEAN_NUM_THREADS:-4}"
          export CARGO_HOME="$PWD/.lake/cargo"
          export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
        '';
      };
    };
}
