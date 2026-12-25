#!/usr/bin/env bash
# Assemble the final-proof-size candidate in a fresh staging directory.
set -euo pipefail
native=$(realpath "${1:?entry containing prover/ from terminal/package-native.sh}")
out=$(realpath -m "${2:?fresh output directory}")
tail -n4 "$native/prover/unified-accelerated.s" | grep -Fx '# terminal-cpu=v4'
tail -n1 "$native/prover/unified-accelerated.s" | grep -Fx '# unified-wire=fast11-compact'
grep -Fq '.Lunsupported_terminal:' "$native/prover/dispatch.s"
mkdir "$out"
entry="$out/submissions/final"
mkdir -p "$entry/prover"
cp -R submissions/final/{claim.json,lean} "$entry/"
cp "$native"/prover/*.s "$entry/prover/"
python3 -I scripts/source-rule.py "$entry/lean"
(
  cd "$out"
  find submissions/final -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
  tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - submissions/final |
    gzip -n > unified.tar.gz
  sha256sum unified.tar.gz
)
