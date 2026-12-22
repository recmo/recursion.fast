#!/usr/bin/env bash
# From the repository root, build a candidate outside the scored submission.
set -euo pipefail
p=submissions/final/packed674
stage=${PACKED674_STAGE:-.lake/674work/integrated}
out=$stage/prover
src=$stage/src
base=$stage/submissions/final/prover
lock=${PACKED674_BUILD_LOCK:-/tmp/rf674-shared-build2.lock}
heavy() {
    ps -eo pid,etime,rss,comm --sort=-rss | head
    flock -o "$lock" "$@"
}
PACKED674_STAGE=$stage PACKED674_PREPARE_ONLY=1 bash "$p/build.sh"
python3 "$p/integrated/prepare.py" "$src"
mkdir -p "$out"
cp "$base"/{dispatch,qblob,qblob_leaf}.s "$out/"
python3 "$p/integrated/splice.py" "$base" "$out"
for name in portable pack; do
    case "$name" in
        portable) export RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" ;;
        pack) export RUSTFLAGS="-C target-cpu=x86-64-v4 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi" ;;
    esac
    target="$stage/target-$name"
    heavy cargo rustc --offline --manifest-path "$src/Cargo.toml" --target-dir "$target" \
        --release --example packed674 -p r3core --features p17 -j2 -- \
        --emit=asm -C linker-plugin-lto=no
    python3 "$src/tools/asm-compat.py" "$target"/release/examples/packed674-*.s "$stage/$name.tmp"
    python3 "$src/tools/suffix-asm.py" "$name" "$stage/$name.tmp" "$out/$name.s"
done
# Match the existing #674 development builder when glibc is split in the Nix shell.
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
heavy gcc "${static[@]}" -static -pthread -O2 "$out"/*.s -o "$stage/prover.bin" -lm
