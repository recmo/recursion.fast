#!/usr/bin/env bash
# Run from the repository root with a prepared packed kernel.
set -euo pipefail
t=submissions/final/packed674/unified/terminal
sp=$t/../sparse
out=$(realpath -m "${1:?new output directory}")
matrix=$(realpath "${2:?packed matrix}")
packet=$(realpath "${3:?signed intermediate}")
[[ $# == 3 ]] || { echo "usage: $0 OUT MATRIX SIGNED_INTERMEDIATE" >&2; exit 2; }
mkdir "$out"
unset TERMINAL_SRC
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$out/target}"
bash "$sp/run.sh" "$out" "$matrix" "$packet"
RUSTFLAGS="-C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq -C opt-level=2" \
    cargo test --offline --manifest-path "$out/Cargo.toml" --release -j1
# Set LEAN_PATH to a matching submission build for the extractor check.
if [[ -n ${LEAN_PATH:-} ]]; then
    lean -j1 -s131072 --run "$t/CheckCompact.lean" "$out"
fi
