#!/usr/bin/env bash
set -euo pipefail
j=submissions/final/packed674/joint/native
stage=${PACKED674_STAGE:?set PACKED674_STAGE to the prepared packed674 workspace}
out=${1:?output directory}
steps=${2:-16}
src=$stage/src
base=$stage/submissions/final
dest=$src/crates/r3typed/examples/joint_terminal
mkdir -p "$out/prover"
python3 -B "$j/prepare.py" "$src"
python3 -B "$j/placement.py" "$base/lean/Lvm6NodeBView.lean" > "$dest/moves.rs"
python3 -B "$j/tau.py" "$base/lean/Lvm6TowerBridge.lean" > "$dest/tau.rs"
cp "$base/prover"/{dispatch,qblob,qblob_leaf}.s "$out/prover/"
cp "$base/prover"/LICENSE-{APACHE,MIT} "$out/prover/"
python3 -B "$j/install.py" "$base/prover" "$out/prover" "$steps" "${3:-}"
for name in portable pack; do
    if [[ $name == portable ]]; then
        export RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2"
    elif [[ ${3:-} == --portable ]]; then
        break
    else
        export RUSTFLAGS="-C target-cpu=x86-64-v4 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi"
    fi
    target="$stage/target-$name"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    cargo rustc --offline --manifest-path "$src/Cargo.toml" --target-dir "$target" \
        --release --example joint_terminal -p r3typed --features p17 -j1 -- \
        --emit=asm -C linker-plugin-lto=no
    python3 "$src/tools/asm-compat.py" "$target"/release/examples/joint_terminal-*.s "$out/$name.tmp"
    python3 "$src/tools/suffix-asm.py" "$name" "$out/$name.tmp" "$out/prover/$name.s"
done
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
gcc "${static[@]}" -static -pthread -O2 "$out"/prover/*.s -o "$out/prover.bin" -lm
