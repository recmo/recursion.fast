#!/usr/bin/env bash
# Specialize the matrix on the public bytes from TestReplay.lean.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(realpath "${1:?benchmark directory}")
export WHIR_REVEAL="$base/76/reveal"
test "$(wc -c < "$WHIR_REVEAL")" = 59
mkdir "$base/matrix"
cd "$base/matrix"
name=20-31-20-20-20-2
ps -eo pid,etime,rss,comm --sort=-rss | head || true
lean -j1 -s524288 --run "$src/Generate.lean" "$name" | tee sizes
python3 -B "$src/census.py" < sizes | tee allresults
g++ -O3 -mpclmul -std=c++20 "$src/check.cpp" -o check
g++ -O3 -mpclmul -std=c++20 "$src/kernels.cpp" -o kernels
kept=$(cut -d' ' -f8 allresults)
python3 -B "$src/linear.py" "$name.reduced" "$kept" 4 tight > one
./check "$name.reduced" tight "$kept"
kept=$(($(cut -d' ' -f4 one)-2046))
python3 -B "$src/linear.py" tight "$kept" 4 tight2 | sed "s/^tight/$name.reduced/" > dense2
./check tight tight2 "$kept"
./kernels tight2
python3 -B "$src/placement.py" allresults dense2 --aligned
