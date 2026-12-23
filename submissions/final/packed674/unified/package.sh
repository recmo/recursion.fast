#!/usr/bin/env bash
# Assemble the final-proof-size candidate in a fresh staging directory.
set -euo pipefail
u=submissions/final/packed674/unified
run=$(realpath "${1:?certified joint run directory}")
native=$(realpath "${2:?entry containing prover/ from terminal/package-native.sh}")
out=$(realpath -m "${3:?fresh output directory}")
mkdir "$out"
entry="$out/submissions/final"
mkdir -p "$entry"
test -f "$native/prover/unified-portable.s"
test -f "$native/prover/unified-accelerated.s"
cp -r "$native/prover" "$entry/"
python3 -B "$u/package.py" "$run" "$entry" --wiring TerminalWiring Packed674.Unified.Terminal.wiring
python3 -I scripts/source-rule.py "$entry/lean"
(
  cd "$out"
  find submissions/final -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
  tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - submissions/final |
    gzip -n > unified.tar.gz
  sha256sum unified.tar.gz
)
