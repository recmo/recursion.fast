#!/usr/bin/env bash
# Run from the repo root. Outputs are confined to the specified staging directory.
set -euo pipefail
out=$(realpath -m "${1:?output directory}")
u=submissions/final/packed674/unified
crates=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}/src/crates")
dest=$out/src/terminal
mkdir -p "$dest"
cp "$u/rows.rs" "$crates/r3core/examples/packed674"/{format,keccak}.rs "$out/src/"
python3 -B "$u/terminal/stage_open.py" "$crates" "$dest"
cp "$u/sparse"/{layout,check}.rs "$dest/"
cp "$u/sparse/codec.rs" "$dest/compact_wire.rs"
echo 'mod layout; mod compact_wire; pub mod check;' >> "$dest/mod.rs"
echo >> "$dest/tree.rs"
cat "$u/sparse/check_tree.rs" >> "$dest/tree.rs"
sed -e 's/read, write/read/;s/set_num_threads(4)/set_num_threads(1)/' -e '/let (pi, tr)/,$d' "$u/terminal/open_check.rs" > "$out/src/main.rs"
echo 'terminal::check::check(oracle,&packet,vk,f,&matrix); }' >> "$out/src/main.rs"
cat > "$out/Cargo.toml" <<EOF2
[package]
name = "unified_sparse"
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
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq -C opt-level=2" nice -n 19 cargo run --offline \
    --manifest-path "$out/Cargo.toml" --release -j1 -- "${2:?packed matrix}" "${3:?signed J}" "${4:?terminal fixture directory}"
