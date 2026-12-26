#!/usr/bin/env bash
# Run in the devshell with a prepared packed release and a signed intermediate.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../.." && pwd)
source "$src/../packed674/unified/terminal/cpu.sh"
out=$(realpath -m "${1:?new output directory}")
matrix=$(realpath "${2:?terminal matrix}")
packet=$(realpath "${3:?signed intermediate}")
profile=${4:-14}
case "$profile" in 11|14) ;; *) echo "Choose 11 or 14 columns" >&2; exit 2 ;; esac
mkdir "$out"
cd "$repo"
p=submissions/final/packed674
t=$p/unified/terminal
bash "$src/stage_pin.sh" "$out"
export PACKED674_STAGE="$out/pin"
crates=$PACKED674_STAGE/src/crates
export TERMINAL_SRC="$out/terminal"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
python3 -B "$t/stage_fast11.py" "$crates" "$TERMINAL_SRC" "$matrix"
if [[ $profile == 14 ]]; then
    python3 -B "$src/stage_opening.py" --terminal "$TERMINAL_SRC"
fi
export TERMINAL_THREADS=8
export CHECK_PROJECTION="$out/projection.bin"
export CARGO_TARGET_DIR="$out/target"
bash "$p/unified/sparse/run.sh" "$out" "$matrix" "$packet"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
cargo test --offline --release -j1 --manifest-path "$out/Cargo.toml" -- --test-threads=1
