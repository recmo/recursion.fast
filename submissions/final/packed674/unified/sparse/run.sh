#!/usr/bin/env bash
# Full isolated prover experiment. Run in a Nix shell from the repo root.
set -euo pipefail
out=$(realpath -m "${1:?output directory}")
u=submissions/final/packed674/unified
crates=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}/src/crates")
mkdir -p "$out"
test ! -e "$out/inplace.bin"
if [[ -z ${TERMINAL_SRC:-} ]]; then
    TERMINAL_SRC="$out/terminal"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    python3 -B "$u/terminal/stage_fast11.py" "$crates" "$TERMINAL_SRC" "${2:?packed matrix}"
fi
python3 -B "$u/sparse/stage.py" "$crates" "$out" "$TERMINAL_SRC"
cat > "$out/Cargo.toml" <<EOF2
[package]
name = "unified_sparse_open"
version = "0.1.0"
edition = "2024"
[dependencies]
r3core = { path = "$crates/r3core", features = ["p17"] }
fs6 = { path = "$crates/fs6", features = ["p17"] }
verifier = { path = "$crates/verifier" }
keccak256 = { path = "$crates/keccak256" }
primitives = { package = "experimental_primitives", path = "$crates/primitives" }
parallel = { package = "experimental_parallel", path = "$crates/parallel" }
[profile.release]
panic = "abort"
EOF2
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$out/target}"
date -u
echo 'Waiting for native lock'
exec 9>/tmp/rf674-native.lock
flock 9
date -u
ps -eo pid,etime,rss,comm --sort=-rss | head
if [[ -z ${TERMINAL_RUSTFLAGS:-} ]]; then source "$u/terminal/cpu.sh"; fi
RUSTFLAGS="$TERMINAL_RUSTFLAGS" nice -n 19 cargo build --offline \
    --manifest-path "$out/Cargo.toml" --release -j1
date -u
/run/current-system/sw/bin/time -v nice -n 19 "$CARGO_TARGET_DIR/release/unified_sparse_open" \
    "${2:?packed matrix}" "${3:?signed J}" "$out" "${@:4}"
date -u
python3 -B "$u/terminal/check_front.py" "$crates/r3core/examples/packed674/slots.rs" "$out" --trace
