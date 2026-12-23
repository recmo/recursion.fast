#!/usr/bin/env bash
# Build the witness-sending checkpoint after the packed release build.
set -euo pipefail
p=submissions/final/packed674/unified
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
out=${1:?output directory}
steps=${2:-15}
src=$stage/src
base=$stage/submissions/final/prover
ex=$src/crates/r3core/examples
mkdir -p "$out" "$ex/handoff674"
cp "$p"/{main,checkpoint,rows}.rs "$ex/handoff674/"
cp "$ex/packed674"/{format,keccak,service}.rs "$ex/handoff674/"
python3 -B "$p/assemble.py" "$base" "$out" "$steps"
ps -eo pid,etime,rss,comm --sort=-rss | head
target=$stage/target-portable
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo rustc --offline \
    --manifest-path "$src/Cargo.toml" --target-dir "$target" --release \
    --example handoff674 -p r3core --features p17 -j1 -- --emit=asm -C linker-plugin-lto=no
python3 "$src/tools/asm-compat.py" "$target"/release/examples/handoff674-*.s "$out/handoff.tmp"
python3 "$src/tools/suffix-asm.py" handoff "$out/handoff.tmp" "$out/handoff.s"
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
gcc "${static[@]}" -static -pthread -O2 "$base"/{dispatch,qblob,qblob_leaf}.s \
    "$out"/prover-{v2,v4,v4p}.s "$out/handoff.s" -o "$out/prover" -lm
