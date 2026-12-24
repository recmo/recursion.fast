#!/usr/bin/env bash
# Run in the repository Nix shell. The first argument is the built joint
# work/tree directory. All generated modules go in the second directory.
set -euo pipefail
tree=$(realpath "${1:?built joint work/tree}")
out=$(realpath -m "${2:?output directory}")
src=$(realpath "$(dirname "$0")")
mkdir -p "$out"
cp "$src/../../Parameters.lean" "$src/schedule.lean" "$out/"
python3 -B "$src/schedule_bands.py" "$tree/submission/PackedBands.lean" > "$out/scheduleBands.lean"
ps -eo pid,etime,rss,comm --sort=-rss | head
cd "$tree"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd "$out"
lean -j1 -s131072 -o Parameters.olean Parameters.lean
lean -j1 -s131072 -o schedule.olean schedule.lean
lean -j1 -s131072 scheduleBands.lean
