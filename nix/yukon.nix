{ pkgs, lean, rust }:
let
  # The inner build sandboxes mount /usr and the Lean prefix, without /nix/store.
  # Use native Ubuntu binaries there, including the upstream Lean interpreter.
  upstream = lean.overrideAttrs {
    pname = "lean-yukon";
    installPhase = ''
      mkdir -p "$out"
      mv * "$out/"
      # The inner sandbox clears the shell environment. Limit Lake's workers
      # under prlimit even on hosts reporting a large number of CPUs.
      mv "$out/bin/lake" "$out/bin/lake.real"
      cat > "$out/bin/lake" <<EOF
      #!/bin/bash
      export LEAN_NUM_THREADS=2
      export LEAN_STACK_SIZE_KB=65536
      exec "$out/bin/lake.real" "\$@"
      EOF
      chmod +x "$out/bin/lake"
    '';
  };
  # The gate is a standalone Lean executable, launched without Lake's environment.
  gateLauncher = pkgs.writeTextFile {
    name = "gate-launcher";
    executable = true;
    text = ''
      #!/bin/bash
      export LEAN_NUM_THREADS=2 LEAN_STACK_SIZE_KB=65536
      exec "''${0%/*}/gate.real" "$@"
    '';
  };
  debs = pkgs.lib.mapAttrsToList (path: sha256: pkgs.fetchurl {
    url = "https://snapshot.ubuntu.com/ubuntu/20261221T000000Z/${path}";
    inherit sha256;
  }) (builtins.fromJSON (builtins.readFile ./noble.json));
  ubuntu = pkgs.runCommand "yukon-noble" {
    nativeBuildInputs = [ pkgs.dpkg ];
  } ''
    mkdir "$out"
    for deb in ${builtins.toString debs}; do
      dpkg-deb -x "$deb" "$out"
    done
    ln -s bash "$out/usr/bin/sh"
    ln -s gcc "$out/usr/bin/cc"
  '';
  # These executables run with Ubuntu's dynamic loader inside Bubblewrap.
  nativeRust = rust.overrideAttrs {
    pname = "rust-yukon-native";
    nativeBuildInputs = [];
    dontFixup = true;
    doInstallCheck = false;
  };
  launch = command: ''
    exec ${pkgs.bubblewrap}/bin/bwrap --die-with-parent --unshare-pid \
      --ro-bind /nix/store /nix/store --ro-bind /etc /etc --ro-bind /sys /sys \
      --proc /proc --dev /dev --tmpfs /tmp --dir /tmp/home --setenv HOME /tmp/home \
      --setenv TMPDIR /tmp --setenv TMP /tmp --setenv TEMP /tmp \
      --bind "$PWD" "$PWD" "''${opts[@]}" --chdir "$PWD" \
      --ro-bind ${ubuntu}/usr /usr --ro-bind ${ubuntu}/usr/bin /bin --ro-bind ${ubuntu}/usr/sbin /sbin \
      --ro-bind ${ubuntu}/usr/lib /lib --ro-bind ${ubuntu}/usr/lib64 /lib64 \
      --setenv PATH "${nativeRust}/bin:${upstream}/bin:${pkgs.coreutils}/bin:${pkgs.git}/bin:/usr/bin:$PATH" \
      --setenv GCC /usr/bin/gcc --setenv CC /usr/bin/gcc \
      -- ${command} "$@"
  '';
  cert = pkgs.writeShellScriptBin "rf-cert" ''
    set -euo pipefail
    export LEAN_STACK_SIZE_KB=65536
    [[ -f harness/evaluate.py && -f lean-toolchain ]] || {
      echo "Run rf-cert from the recursion.fast repository root." >&2
      exit 2
    }
    # Only dependency preparation needs network access. The harness further
    # isolates each build, kernel export and gate in its own sandbox.
    opts=(--unshare-net)
    if [[ "''${1:-}" == setup ]]; then
      opts=()
    else
      # Keep large builds on disk and outside the organiser mount seen by Lean.
      mkdir -p "$PWD/logs/cert"
      scratch=$(mktemp -d "$PWD/logs/cert/run.XXXXXXXX")
      echo "Results: $scratch"
      opts+=(--bind "$scratch" /results --tmpfs "$PWD/logs/cert")
      # Only the mount namespace sees the launcher. Run the exact Lake-built gate.
      bin="$PWD/harness/lean-tools/.lake/build/bin"
      if [[ -x "$bin/gate" ]]; then
        opts+=(--tmpfs "$bin" --ro-bind "$bin/gate" "$bin/gate.real"
               --ro-bind ${gateLauncher} "$bin/gate")
      fi
    fi
    ${launch "python3 -I scripts/check-submission.py"}
  '';
in {
  inherit ubuntu cert;
  run = pkgs.writeShellScriptBin "rf-yukon" ''
    set -euo pipefail
    opts=(--unshare-net)
    ${launch ""}
  '';
}
