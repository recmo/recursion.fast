#!/usr/bin/env bash
# Build the sparse input overlay above an already compiled 17/12/10 tree.
set -euo pipefail
sp=$(realpath submissions/final/packed674/unified/sparse)
tree=$(realpath "${1:?compiled work/tree}")
base=$(realpath "${2:?unary lean source directory}")
short=$(realpath "${3:?logical short schedule overlay}")
out=$(realpath -m "${4:?sparse output directory}")
fixture=$(realpath "${5:?real sparse fixture directory}")
mkdir -p "$out"
python3 -B "$sp/slots.py" "$base" "$out"
python3 -B "$sp/slots.py" "$short" "$out"
cp "$base/PackedExtChainRecover.lean" "$out/"
cd "$tree"
export LEAN_PATH="$out:$short:${SPARSE_BASE_PATH:+$SPARSE_BASE_PATH:}$(lake env printenv LEAN_PATH)"
cd "$out"
for name in PackedBundle0338 PackedExtChainRecover PackedBundle0341 PackedExtChain \
    PackedBundle0343 PackedBundle0344 PackedBundle0345 PackedBundle0352 \
    PackedBundle0353 PackedBundle0354 PackedExtCascadeTerminal PackedBundle0362; do
    echo "Checking $name"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    nice -n 19 lean -j1 -s524288 -o "$name.olean" "$name.lean"
done
ps -eo pid,etime,rss,comm --sort=-rss | head
nice -n 19 lean -j1 -s524288 --run "$sp/CheckSparse.lean" "$fixture"
