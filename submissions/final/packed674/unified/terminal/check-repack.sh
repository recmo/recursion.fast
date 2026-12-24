#!/usr/bin/env bash
# Targeted geometry checks against a compiled baseline import tree.
# The complete clean certification is a separate release check.
set -euo pipefail
u=$(realpath submissions/final/packed674/unified)
tree=$(realpath "${1:?compiled joint work/tree}")
out=$(realpath -m "${2:?fresh overlay directory}")
fixture=$(realpath "${3:?native terminal fixture directory}")
mkdir "$out"
python3 -B "$u/repack.py" "$tree/submission" "$out"
cd "$tree"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd "$out"
for name in 0301 0308 0331 0335 0338 PackedExtChainRecover 0339 0341 0342 \
    0348 0349 PackedExtChain 0354 0356 0359 0361; do
    if [[ $name == 0* ]]; then name="PackedBundle$name"; fi
    echo "Checking $name"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    nice -n 19 lean -j1 -s524288 -o "$name.olean" "$name.lean"
done
ps -eo pid,etime,rss,comm --sort=-rss | head
nice -n 19 lean -j1 -s524288 --run "$u/terminal/CheckRepack.lean" "$fixture"
