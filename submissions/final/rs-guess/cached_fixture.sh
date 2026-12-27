#!/usr/bin/env bash
# Compile only a modified fixture crate. Never ask Cargo to rebuild dependencies.
set -euo pipefail
cache=$(realpath "${1:?existing fixture target directory}")/release
main=$(realpath "${2:?changed main.rs}")
output=$(realpath -m "${3:?output executable}")
shopt -s nullglob
meta=("$cache"/.fingerprint/shared_fixture-*/bin-shared_fixture.json)
[[ ${#meta[@]} == 1 ]] || { echo "Need one cached shared fixture build" >&2; exit 1; }
args=()
for name in fs6 primitives keccak256 r3core r3typed parallel pcs keccak_gkr verifier; do
    case "$name" in
        primitives|parallel|pcs|keccak_gkr) lib=experimental_$name ;;
        *) lib=$name ;;
    esac
    files=("$cache"/deps/lib"$lib"-*.rlib)
    [[ ${#files[@]} == 1 ]] || { echo "Missing or ambiguous cached $name" >&2; exit 1; }
    args+=(--extern "$name=${files[0]}")
done
mapfile -t flags < <(jq -r '.rustflags[]' "${meta[0]}")
[[ " ${flags[*]} " == *' target-cpu=x86-64-v'[34]' '* ]] || { echo "Missing accelerated cache" >&2; exit 1; }
ps -eo pid,etime,rss,comm --sort=-rss | head
rustc --edition 2024 --crate-name shared_fixture -C panic=abort \
    -C incremental="$output.incremental" -L "dependency=$cache/deps" \
    "${flags[@]}" "${args[@]}" "$main" -o "$output"
