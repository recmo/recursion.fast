#!/usr/bin/env bash
# Development test, run in the repository Nix shell with the certificate LEAN_PATH.
set -euo pipefail
: "${MASTER_NATIVE:?absolute staged 26-window release with pinned dependencies}"
: "${RF_SETUP:?absolute path to the release setup containing lvm6-q*.bin}"
: "${LEAN_PATH:?packed certificate libraries}"
src=$(dirname "$(realpath "$0")")
root=$(realpath "$src/../../../..")
here="$root/submissions/final/packed674/unified/terminal/compact_l0/local_avx2"
prover="$root/submissions/final/prover"
out=$(realpath -m "${1:?new experiment directory}")
mkdir "$out"
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH" RUSTFLAGS="-C target-cpu=native"
export CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_RELEASE_LTO=false
rustc $RUSTFLAGS --print cfg | grep -Fx 'target_feature="avx2"'
load_check(){ ps -eo pid,etime,rss,comm --sort=-rss | head || true; }
case ${DRAWS:-15-12-9} in
    15-12-9) ;;
    14-11-9|recovered)
        load_check
        (cd "$src/.."; lean -j1 -o "$out/BitLabels.olean" BitLabels.lean)
        if [[ $DRAWS == recovered ]]; then
            python3 -B -c 'import numpy'
            python3 -B "$src/speed_replay.py" "$out/kernel" | tee kernel.log
            export LEAN_PATH="$out/kernel:$LEAN_PATH"
            lean -j1 -s524288 --run "$src/Recovered.lean" >params
        else
            lean -j1 -s524288 --run "$src/Draw14.lean" >draw14.jsonl
        fi
        ;;
    *) echo "DRAWS must be 15-12-9, 14-11-9 or recovered" >&2; exit 2 ;;
esac
load_check
cargo build --offline -j1 --release --manifest-path "$root/service/Cargo.toml" --bin rf-oracle --target-dir "$out/service"
sed -n '/^python3 -B - "/,/^PY$/p' "$here/link_local.sh" >guard.sh
source ./guard.sh
# Step 16 is run independently so both final drivers get the same checkpoint.
cat > early.c <<'EOF'
#include <sys/stat.h>
#include <stdlib.h>
void unified_step_lvm_unifiedaccelerated(void) {
    struct stat s;
    if (!stat("prev.bin",&s) && s.st_size==613952) abort();
}
EOF
load_check
python3 -B "$here/local_avx2.py" intermediate.s
gcc -O2 -pthread dispatch.s "$prover"/{handoff,prover-v4,qblob,qblob_leaf}.s intermediate.s early.c -o avx2 -lm
for tool in reduce check equivalence; do
    g++ -O3 -mavx2 -mpclmul -std=c++20 "$src/$tool.cpp" -o "$tool"
done
for module in Matrix Replay Chain Checks; do
    load_check
    (cd "$src"; lean -j1 -s524288 -o "$out/$module.olean" "$module.lean")
done
printf 'import Replay\n#eval Trial.Replay.lengths76.forM (fun x => IO.println x)\n' > Lengths.lean
lean -j1 -s524288 Lengths.lean > lengths76
python3 -B "$src/combined.py" "$MASTER_NATIVE" trial lengths76
python3 -B "$src/finish.py"
printf 'import Matrix\n#eval Trial.constants.toList.map (fun p => (p.1.val.toNat,p.2.val.toNat))\n' > CW.lean
lean -j1 -s524288 CW.lean > cw
load_check
python3 -B "$src/calibrate.py"
python3 -B "$src/template.py"
python3 -B "$src/test_template.py" fixture3
python3 -B "$src/native_template.py"
if [[ ${DRAWS:-15-12-9} == 14-11-9 ]]; then
    python3 -B "$src/draw14.py" end draw14.jsonl
    load_check
    cargo test --offline --release -j1 --manifest-path end/Cargo.toml terminal:: -- --test-threads=1
fi
build_driver(){
    load_check
    # Staged crates share a package name and target directory. Cargo may
    # reuse another driver's binary if this copy has older source timestamps.
    touch "$1/src/main.rs"
    cargo build --offline -j1 --release --manifest-path "$1/Cargo.toml"
    cp target/release/unified_final "$2"
}
build_driver base master16
build_driver trial child
build_driver control reader-master
if [[ ${DRAWS:-} == recovered ]]; then
    OPENBLAS_NUM_THREADS=1 python3 -B "$src/recovered.py" params
    for q in 14 15; do
        build_driver "recovered$q" "dense$q"
        python3 -B "$src/speed_stage.py" "recovered$q"
        build_driver "recovered$q" "finish$q"
        grep -aqF "WHIR-P76-R$q" "finish$q"
        load_check
        cargo test --offline --release -j1 --manifest-path "recovered$q/Cargo.toml" terminal:: -- --test-threads=1
    done
else
    build_driver end finish
fi
unset POSITION_MATRIX
python3 -B "$src/signed_stream.py" "$out" "$RF_SETUP" 2>&1 | tee stream.log
bash "$src/verify_signed.sh"
if [[ ${DRAWS:-} == recovered ]]; then
    load_check
    CHECK_PREFIX_ONLY=1 lean -j1 -s524288 "$src/TestDispatch76.lean" | tee prefix.log
    python3 -B "$src/bench_speed.py" | tee timings.log
fi
