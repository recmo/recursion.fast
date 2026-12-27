#!/usr/bin/env bash
# Build the maintained P17 source with its corresponding Compact43 circuit.
set -euo pipefail
f=submissions/final
source "$f/packed674/unified/terminal/cpu.sh"
if [[ $tier == v3 ]]; then
    [[ $flags == *" vpclmulqdq "* ]] || { echo "VPCLMULQDQ required" >&2; exit 1; }
    export RUSTFLAGS="$RUSTFLAGS -C target-feature=+vpclmulqdq"
fi
out=$(realpath -m "${1:?output directory}")
mkdir -p "$out"
# The current release carries a different circuit for the unified prefix.
git show "da9a118c88be9bcd098cf130fd47c237b078ca95:$f/prover/qblob.s" >"$out/p17.s"
echo "1feeb117237d63641c56cbf28ecbfd1d444bb924da0d02ff3b2d56cb1ff8aec1  $out/p17.s" | sha256sum -c
gcc -c "$out/p17.s" -o "$out/p17.o"
for variant in base steal defer both; do
    features=p17,embedded-q,avx2-fill
    case "$variant" in
        steal) features+=,tree-steal ;;
        defer) features+=,tree-defer ;;
        both) features+=,tree-steal,tree-defer ;;
    esac
    ps -eo pid,etime,rss,comm --sort=-rss | head
    cargo rustc --offline --locked --manifest-path "$f/prover-src/Cargo.toml" \
        --release --target-dir "$out/target" -j1 -p lvm6-prover --bin lvm6-prover \
        --features "$features" -- -C link-arg="$out/p17.o"
    cp "$out/target/release/lvm6-prover" "$out/$variant"
    "$out/$variant" info
done
