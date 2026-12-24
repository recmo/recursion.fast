#!/usr/bin/env bash
# Run after check_front.sh. The profile covers the submission's reachable
# theorems and definitions. The comparator separately starts from an empty kernel.
set -euo pipefail
p=$PWD/submissions/final/packed674
stage=$PWD/.lake/674work
tree=${1:-profile120}
if (($#)); then shift; fi
reuse="$stage/reuse"
if [[ "$tree" == fast120 ]]; then reuse="$stage/reuse-fast120"; fi
export LEAN_PATH="${RF_JOINT:+$RF_JOINT:}$stage/$tree/olean:$reuse:${LEAN_PATH:-$(lake env printenv LEAN_PATH)}"
export LEAN_STACK_SIZE_KB=131072
cd "$stage"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
log="${RF_MODULE:-$tree}.timing"
if [[ "${RF_INCLUDE_BASE:-0}" == 1 ]]; then log="${RF_MODULE:-$tree}-base.timing"; fi
if [[ "$tree" == fast120 && -n "${RF_MODULE:-}" ]]; then log="fast120-$log"; fi
time lean -j2 -s131072 --run "$p/Profile674.lean" "$@" >"$log"
if grep '^error ' "$log"; then exit 1; fi
grep '^checked ' "$log"
awk '$1=="total"{s+=$2}END{print s " ms summed module time"}' "$log"
grep -E '^(total|decl) ' "$log" | sort -rnk2 | sed -n '1,20p'
