#!/usr/bin/env bash
# Stage a stand-alone joint argument crate. A service driver can replace
# src/main.rs, retaining the witness, reductions and shared opening modules.
set -euo pipefail
u=submissions/final/packed674/unified
stage=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}")
out=$(realpath -m "${1:?output directory}")
mkdir -p "$out/src"
cp "$u"/witness/{tree,sponge,tree_check,witness}.rs "$u"/{checkpoint,rows}.rs "$stage/src/crates/r3core/examples/packed674"/{format,keccak}.rs "$out/src/"
bin=unified_tree
if [[ ${2:-joint} == joint ]]; then
    bin=unified_joint
    python3 -B "$u/native/stage.py" "$stage/src/crates/r3core" "$out/src"
    cp "$u/native/typed.rs" "$u/witness/prove.rs" "$out/src/"
    cp "$u/witness/integrated.rs" "$out/src/main.rs"
else
    cp "$out/src/tree_check.rs" "$out/src/main.rs"
fi
crates="$stage/src/crates"
python3 -B "$u/witness/stage_gkr.py" "$crates" "$out/gkr"
cat > "$out/Cargo.toml" <<EOF
[package]
name = "$bin"
version = "0.1.0"
edition = "2024"
[dependencies]
pcs = { package = "experimental_pcs", path = "$crates/pcs" }
verifier = { path = "$crates/verifier" }
fs6 = { path = "$crates/fs6", features = ["p17"] }
r3typed = { path = "$crates/r3typed", features = ["p17"] }
r3core = { path = "$crates/r3core", features = ["p17"] }
keccak256 = { path = "$crates/keccak256" }
keccak_gkr = { package = "experimental_keccak_gkr", path = "$out/gkr", features = ["every"] }
primitives = { package = "experimental_primitives", path = "$crates/primitives" }
parallel = { package = "experimental_parallel", path = "$crates/parallel" }
[profile.release]
panic = "abort"
EOF
