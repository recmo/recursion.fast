#!/usr/bin/env bash
# Run in nix develop with the staged submission modules on LEAN_PATH.
set -euo pipefail
: "${LEAN_PATH:?set LEAN_PATH to the staged certificate tree and dependencies}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?pass a fresh output directory}")
mkdir "$out"
export LEAN_PATH="$out:$LEAN_PATH"
ps -eo pid,etime,rss,comm --sort=-rss | head
cd "$src"
lean -j1 -s524288 -o "$out/Matrix.olean" Matrix.lean
lean -j1 -s524288 Checks.lean
lean -j1 -s524288 Fuel.lean | tee "$out/fuel"
python3 -B search.py > "$out/search"
cd "$out"
printf 'import Matrix\n#eval Trial.constants.toList.map fun (a,b) => (a.val,b.val)\n' > Constants.lean
lean -j1 Constants.lean > constants
python3 "$src/native.py" constants > Native.lean
lean -j1 -c Native.c Native.lean
leanc -O3 -o dynamic Native.c
./dynamic | tee native
g++ -O3 -mpclmul -std=c++20 "$src/kernels.cpp" -o kernels
g++ -O3 -mpclmul -std=c++20 "$src/check.cpp" -o check
lean -j1 -s524288 --run "$src/Generate.lean" \
    20-27-20-21-20-0 20-31-20-20-20-2 20-31-20-20-20-1 \
    21-31-19-20-16-2 19-31-22-20-20-2 20-32-21-17-14-2 \
    18-31-25-20-18-2 20-31-21-20-14-2 | tee sizes
python3 -B "$src/census.py" < sizes | tee allresults
./kernels *.reduced | tee bench
while read -r name queries pi signed trace blocks raw kept rest; do
    python3 -B "$src/linear.py" "$name.reduced" "$kept" 4 tight > one
    ./check "$name.reduced" tight "$kept" >> one
    ./kernels tight >> one
    cat one >> dense
    k=$(($(head -1 one | cut -d' ' -f4)-2046))
    python3 -B "$src/linear.py" tight "$k" 4 tight2 | sed "s/^tight/$name.reduced/" >> dense2
    ./check tight tight2 "$k" >> dense2
    ./kernels tight2 >> dense2
done < allresults
python3 -B "$src/placement.py" allresults dense | tee packed
python3 -B "$src/placement.py" allresults dense2 --aligned | tee aligned
python3 "$src/report.py" > results.csv
