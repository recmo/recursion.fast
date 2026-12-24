#!/usr/bin/env bash
# Stage separately after ../release.sh has prepared the pinned assembly and Lean sources.
set -euo pipefail
p=submissions/final/packed674
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
out=$(mktemp -d .lake/674work/handoff-XXXXXXXX)
mkdir "$out/prover"
cp "$stage/prover"/{dispatch,qblob,qblob_leaf,portable,pack}.s "$out/prover/"
python3 -B "$p/unary/transcode.py" "$stage/submissions/final/prover" "$out/prover"
python3 -B "$p/stage.py" --release --prover "$out/prover" | tee "$out/stage.log"
entry=$(awk 'NR == 1 && $1 == "stage" {print $2}' "$out/stage.log")
test -n "$entry"
python3 "$p/package.py" "$entry"
