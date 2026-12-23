#!/usr/bin/env bash
# Use the untouched packed release rf-cert build as the import tree.
set -euo pipefail
j=submissions/final/packed674/joint
tree=$(realpath "${1:?packed rf-cert run directory}/work/tree")
out=${2:?output directory}
mkdir -p "$out"
out=$(realpath "$out")
export LEAN_PATH="$out:$(cd "$tree" && lake env printenv LEAN_PATH)"
for name in Unary Fast Joint JointInner JointWitness JointPrivate JointDispatch JointFront JointChain JointResources JointLayout JointCapacity JointStack JointSecurity JointCheck JointEntry; do
    src=$j
    if [[ $name == Unary || $name == Fast ]]; then src=$j/../unary; fi
    ps -eo pid,etime,rss,comm --sort=-rss | head
    lean -j1 -R "$src" -o "$out/$name.olean" "$src/$name.lean"
done
if [[ $# -ge 3 ]]; then
    lean -j1 -s131072 --run "$j/Replay.lean" "$3" "${4:-3}"
fi
# The half-stack profile is separate from the current verifier.
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -R "$j/.." -o "$out/Parameters.olean" "$j/../Parameters.lean"
lean -j1 -R "$j" -o "$out/JointParameters.olean" "$j/JointParameters.lean"
python3 -B "$j/price.py" "$tree/submission/PackedBands.lean" > "$out/JointBands.lean"
lean -j1 -R "$out" -o "$out/JointBands.olean" "$out/JointBands.lean"
