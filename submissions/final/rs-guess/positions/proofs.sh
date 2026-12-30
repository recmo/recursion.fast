#!/usr/bin/env bash
# Check the 7/6 ladder, standard-domain opening, batch and private refinement.
set -euo pipefail
out=$(realpath "${1:?existing scratch directory}")
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$out:${LEAN_PATH:?use the staged certificate tree}"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
python3 -B "$src/specialize.py" "$out"
cd "$src"
lean -j1 -s524288 -o "$out/Ladder.olean" Ladder.lean
cd "$out"
for m in Candidates76 Cantor76 Batch76 Twin76; do
    lean -j1 -s524288 -o "$m.olean" "$m.lean"
done
