#!/usr/bin/env bash
# Development comparison. No Lake rebuild, sandbox, official gate or badge.
set -euo pipefail
p=$PWD/submissions/final/packed674
stage=$PWD/.lake/674work
cmp=${COMPARATOR_HOME:-$PWD/.lake/yukon/kernels/comparator}
exporter=$cmp/.lake/packages/lean4export/.lake/build
test -x "$exporter/bin/lean4export"
tree=${1:-fast120}
[[ "$tree" = /* ]] || tree=$stage/$tree
claim=${2:-$tree/entry/claim.json}
if [[ $# -lt 2 && ! -d "$tree/entry" ]]; then claim=$stage/submissions/final/claim.json; fi
test -s "$tree/olean/Solution.olean"
test -s "$claim"
base=${LEAN_PATH:-$(lake env printenv LEAN_PATH)}
dir=$tree/exports
mkdir -p "$dir"
python3 -I harness/render-challenge.py harness/challenge/Challenge.lean.in "$claim" "$dir/Challenge.lean"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
cd "$dir"
export LEAN_PATH="$tree/olean:$base"
export LEAN_STACK_SIZE_KB=131072 LEAN_NUM_THREADS=1
lean -o Challenge.olean Challenge.lean
export LEAN_PATH="$tree/olean:$dir:$base"
targets=(Quot Quot.mk Quot.lift Quot.ind RecursionFast.Challenge.certified
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
  semiOutParam outParam RecursionFast.Challenge.submission)
loader=()
if [[ -f "${NIX_CC:-}/nix-support/dynamic-linker" ]]; then
  loader=("$(cat "$NIX_CC/nix-support/dynamic-linker")")
fi
for mod in Challenge Solution; do
  ps -eo pid,etime,rss,comm --sort=-rss | head || true
  time "${loader[@]}" "$exporter/bin/lean4export" "$mod" -- "${targets[@]}" >"${mod,,}.export"
done
export LEAN_PATH="$cmp/.lake/build/lib/lean:$exporter/lib/lean:$LEAN_PATH"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
native=()
if [[ -n ${RF_COMPARATOR_PLUGIN:-} ]]; then
  native=("--plugin=$RF_COMPARATOR_PLUGIN=initialize_Comparator_Main")
fi
time lean -s131072 "${native[@]}" "$p/CompareExports.lean"
