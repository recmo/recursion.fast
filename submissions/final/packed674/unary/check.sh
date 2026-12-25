#!/usr/bin/env bash
# Run in the Nix dev shell after the packed release build and rf-cert final.
# Arguments: directory containing the certificate.json, stream directory, step.
set -euo pipefail
p=submissions/final/packed674/unary
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
out=$PWD/.lake/674work/unary
tree=$(realpath "${1:?certificate run directory}/work/tree")
stream=$(realpath "${2:?stream directory}")
i=${3:-16}
mkdir -p "$out"
ps -eo pid,etime,rss,comm --sort=-rss | head
src="$stage/src"
example="$src/crates/r3core/examples/unary"
mkdir -p "$example"
cp "$p/driver.rs" "$example/main.rs"
cp "$p"/{witness,opening}.rs "$example/"
mkdir -p "$example/opening"
cp "$p/../"{tree,tree_shared}.rs "$example/opening/"
cp "$src/crates/r3core/examples/packed674/"{format,keccak}.rs "$example/"
rustc --edition 2024 --test "$p/witness.rs" -o "$out/test-witness"
"$out/test-witness"
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo build --offline \
  --manifest-path "$src/Cargo.toml" --target-dir "$stage/target-portable" \
  --release --example unary -p r3core --features p17 -j2
dd if="$stream/statements" of="$out/statement-$i.bin" bs=32 skip=$((i-1)) count=1 status=none
"$stage/target-portable/release/examples/unary" "$stream/proof-$i.bin" "$out/rust-$i.bin" \
  "$out/statement-$i.bin" "$out/opening-$i.bin"
export LEAN_PATH="$out:$(cd "$tree" && lake env printenv LEAN_PATH)"
lean -R "$p" -o "$out/Unary.olean" "$p/Unary.lean"
lean -R "$p" -o "$out/Handoff.olean" "$p/Handoff.lean"
lean -R "$p" -o "$out/Fast.olean" "$p/Fast.lean"
lean -j1 -s131072 --run "$p/Replay.lean" "$stream" "$i" "$out/input-$i.bin"
cmp "$out/rust-$i.bin" "$out/input-$i.bin"
sha256sum "$out/input-$i.bin"
# Run the full compiled Pure4 decision on the identical, regenerated proof and trace.
rf-yukon python3 "$p/badge.py" "$tree/badge/.lake/build/bin/verify" "$stream" "$i"
