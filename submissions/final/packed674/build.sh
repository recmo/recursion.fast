#!/usr/bin/env bash
# Run from the repository root in nix develop. Keep the two source trees isolated.
set -euo pipefail
here=submissions/final/packed674
stage=${PACKED674_STAGE:-.lake/674work}
base=ce3abc6515a8e818858b22dbd99c5a7c0316f843
src=$stage/src
mkdir -p "$stage" "$src"
if [[ -n "${PACKED674_INPUTS:-}" ]]; then
    (cd "$PACKED674_INPUTS" && sha256sum --check "$OLDPWD/$here/inputs.sha256")
    tar -xf "$PACKED674_INPUTS/base.tar" -C "$stage"
    tar -xf "$PACKED674_INPUTS/encoder.tar" --strip-components=3 -C "$src"
else
    git -C "${BASE_REPO:-.lake/upstream}" archive "$base" submissions/final | tar -C "$stage" -x
    git archive 3d5149fbee10d5ccc9f4071c217c8fde5c576aea submissions/final/prover-src |
        tar --strip-components=3 -C "$src" -x
fi
kernel=()
if [[ ${PACKED674_MONOMIAL:-0} == 1 ]]; then kernel+=(--monomial); fi
python3 -B "$here/stage_kernel.py" "$src" "${kernel[@]}"
mkdir -p "$src/crates/r3core/examples/packed674"
cp "$here"/*.rs "$src/crates/r3core/examples/packed674/"
python3 "$here/front.py" --rust "$stage/submissions/final/lean" > "$src/crates/r3core/examples/packed674/slots.rs"
sed -i '/^\[dependencies\]/a keccak256.workspace = true' "$src/crates/r3core/Cargo.toml"
cp "$src/prover/src/"{format,keccak,service}.rs "$src/crates/r3core/examples/packed674/"
sed -i 's/use crate::oracle::Trace;/use fs6::Trace;/' "$src/crates/r3core/examples/packed674/format.rs"
if [[ ${PACKED674_PREPARE_ONLY:-0} == 1 ]]; then exit 0; fi
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq,+vpclmulqdq}"
cargo build --manifest-path "$src/Cargo.toml" --example packed674 -p r3core --features p17 --offline --release -j2
