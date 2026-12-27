#!/usr/bin/env bash
# Assemble the final-proof-size candidate in a fresh staging directory.
set -euo pipefail
native=$(realpath "${1:?entry containing prover/ from terminal/package-native.sh}")
out=$(realpath -m "${2:?fresh output directory}")
tail -n4 "$native/prover/unified-accelerated.s" | grep -Fx '# terminal-cpu=v4'
wire=$(tail -n1 "$native/prover/unified-accelerated.s")
case $wire in
    '# unified-wire=fast11-compact'|'# unified-wire=fast14-compact-15-12-9'|'# unified-wire=fast14-compact-15-12-9-graded'|'# unified-wire=fast14-compact-15-12-9-shared'|'# unified-wire=fast14-compact-15-12-9-bits') ;;
    '# unified-wire=fast14-compact-15-12-9-private-1841'|'# unified-wire=fast14-compact-15-12-9-private-1600') ;;
    *) echo "Unknown terminal wire format" >&2; exit 2 ;;
esac
grep -Fq '.Lunsupported_terminal:' "$native/prover/dispatch.s"
mkdir "$out"
entry="$out/submissions/final"
mkdir -p "$entry/prover"
cp submissions/final/claim.json "$entry/"
if [[ $wire == '# unified-wire=fast14-compact-15-12-9-private-'* ]]; then
    python3 -B submissions/final/rs-guess/internal/package.py \
        "$entry/lean" --split "${wire##*-}"
elif [[ $wire == '# unified-wire=fast14-compact-15-12-9-bits' ]]; then
    python3 -B submissions/final/rs-guess/package_shared.py "$entry/lean" --bits
elif [[ $wire == '# unified-wire=fast14-compact-15-12-9-shared' ]]; then
    python3 -B submissions/final/rs-guess/package_shared.py "$entry/lean"
elif [[ $wire == '# unified-wire=fast14-compact-15-12-9-graded' ]]; then
    python3 -B submissions/final/rs-guess/package_joint.py --graded "$entry/lean"
elif [[ $wire == '# unified-wire=fast14-compact-15-12-9' ]]; then
    python3 -B submissions/final/rs-guess/package_joint.py "$entry/lean"
else
    cp -R submissions/final/lean "$entry/"
fi
cp "$native"/prover/*.s "$entry/prover/"
python3 -I scripts/source-rule.py "$entry/lean"
(
  cd "$out"
  find submissions/final -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
  tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - submissions/final |
    gzip -n > unified.tar.gz
  sha256sum unified.tar.gz
)
