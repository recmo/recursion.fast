{
  description = "recursion.fast submission development on x86-64 Linux";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/02c087f3fe673c9e317f206a627cb6b910336dbe";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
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
      # Only the prover link needs static libc. Keep it off Cargo's library path.
      proverGcc = pkgs.writeShellScript "rf-gcc" ''
        exec ${pkgs.stdenv.cc}/bin/gcc -L${pkgs.glibc.static}/lib "$@"
      '';
    in {
      devShells.${system}.default = pkgs.mkShell {
        packages = with pkgs; [
          rustc cargo binutils python3 git curl jq zstd which
          bubblewrap util-linux
          (import ./nix/yukon.nix { inherit pkgs lean; })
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
