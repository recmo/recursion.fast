#!/usr/bin/env bash
# Independent native intermediate and RRS opening measurements.
set -euo pipefail
: "${LEAN_PATH:?use the packed certificate environment}"
: "${MASTER_NATIVE:?staged master asm-accelerated with its pin}"
: "${STREAM:?stream with checkpoint 15, statements, vk.hex, setup and leaf-16.bin}"
out=$(realpath -m "${1:?new output directory}")
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
u=submissions/final/packed674/unified
mkdir "$out"
unset CARGO_TARGET_DIR
export PACKED674_STAGE="$MASTER_NATIVE/pin" JOINT_DIR="$out"
export RUSTFLAGS="-C target-cpu=native" LEAN_PATH="$out:$LEAN_PATH"
check_load() { ps -eo pid,etime,rss,comm --sort=-rss | head || true; }
check_load
(
 cd "$src"
 lean -j1 -s524288 -o "$out/Matrix.olean" Matrix.lean
 lean -j1 -s524288 -o "$out/Replay.olean" Replay.lean
 lean -j1 -s524288 Checks.lean
 bash proofs.sh "$out"
)
printf 'import Replay\n#eval Trial.Replay.lengths76.forM (fun x => IO.println x)\n' > "$out/Lengths.lean"
lean -j1 -s524288 "$out/Lengths.lean" > "$out/lengths76"
for side in master 76; do
    mkdir "$out/$side"
    bash "$u/witness/stage.sh" "$out/full" joint
    python3 -B "$src/intermediate.py" "$out/full" "$side"
    check_load
    cargo build --offline -j1 --release --manifest-path "$out/full/Cargo.toml"
    cp "$out/full/target/release/unified_joint" "$out/$side/gen"
done
for rep in 1 2 3; do
    for side in master 76; do
        "$out/$side/gen" "$STREAM" "$STREAM/leaf-16.bin" "$out/$side" | tee "$out/$side/run$rep"
        (cd "$out/$side" && if [[ $rep == 1 ]]; then sha256sum joint.bin joint.trace > hashes; else sha256sum -c hashes; fi)
    done
done
check_load
if [[ -n ${LEAN_STAGE:-} ]]; then
    CHECK_PATHS_ONLY=1 lean -j1 -s524288 --run "$src/TestReplay.lean"
    bash "$src/reader.sh" "$out" | tee "$out/replay"
else
    lean -j1 -s524288 --run "$src/TestReplay.lean" | tee "$out/replay"
fi
bash "$src/actual.sh" "$out"
export CARGO_TARGET_DIR="$out/tt"
for cols in 14 13 12 9; do
    check_load
    python3 -B "$src/terminal.py" "$MASTER_NATIVE" "$out/t$cols" "$cols"
    cargo build --offline -j1 --release --manifest-path "$out/t$cols/Cargo.toml"
    cp "$out/tt/release/bench_$cols" "$out/t$cols/open"
done
for seed in 739391 739392 739393; do
    for cols in 14 13 12 9; do
        export OPENING_FIXTURE="$out/t$cols/$seed"
        mkdir "$OPENING_FIXTURE"
        "$out/t$cols/open" "$seed" 2>&1 | tee "$OPENING_FIXTURE/log"
    done
done
python3 -B "$src/timings.py" "$out" > "$out/timings.csv"
