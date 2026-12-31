#!/usr/bin/env bash
# Check the concrete, uncombined public entry against a staged release tree.
set -euo pipefail
src=$(dirname "$(realpath "$0")")
kernel=$(realpath "${1:?compiled speed_replay.py overlay}")
radius=$(realpath "${2:?price76.py output directory}")
driver=$(realpath "${3:?joined 14/11/9 driver source directory containing terminal/}")
fixtures=$(realpath "${4:?recovered plan directory}")
out=$(realpath -m "${5:?new scratch directory}")
mkdir "$out"
cd "$out"
export LEAN_PATH="$out:$radius:$kernel:${LEAN_PATH:?set staged release import path}"
python3 -B "$src/matrix_fixture76.py" "$driver" template.bin
python3 -B "$src/matrix_fixture76.py" --embed template.bin "$fixtures" DynamicMatrix76StaticData.lean
cp "$src/Solution76.lean.in" Solution.lean
cp "$src/claim76.json" claim.json
cat > Check.lean <<'LEAN'
import Solution
#print axioms RecursionFast.Challenge.certified
#print axioms Trial.Entry.Public.extractor_size
LEAN
for name in DynamicMatrix76StaticData Solution; do
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    lean -j1 -s524288 -o "$name.olean" "$name.lean"
done
lean -j1 -s524288 Check.lean | tee axioms.log
grep -Fq "'RecursionFast.Challenge.certified' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
mapfile -t bounds < "$radius/order.txt"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
lean -j1 -s524288 --run "$src/../RadiusReplay.lean" DynamicMatrix76StaticData "${bounds[@]}" Refit76 Solution
