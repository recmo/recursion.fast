#!/usr/bin/env bash
# Assemble the final-proof-size candidate in a fresh staging directory.
set -euo pipefail
u=submissions/final/packed674/unified
run=$(realpath "${1:?certified joint run directory}")
native=$(realpath "${2:?entry containing prover/ from terminal/package-native.sh}")
out=$(realpath -m "${3:?fresh output directory}")
mkdir "$out"
entry="$out/submissions/final"
mkdir -p "$entry"
tiers=(portable accelerated)
if [[ ${UNIFIED_WIRE:-} == fast* ]]; then
    tiers=(accelerated)
    [[ ${UNIFIED_UPLOAD:-0} == 0 ]]
    tail -n4 "$native/prover/unified-accelerated.s" | grep -Fx '# terminal-cpu=v4'
    grep -Fq '.Lunsupported_terminal:' "$native/prover/dispatch.s"
fi
test -f "$native/prover/unified-accelerated.s"
for tier in "${tiers[@]}"; do
    marker=$(tail -n1 "$native/prover/unified-$tier.s")
    adaptive=$(tail -n3 "$native/prover/unified-$tier.s" | grep '^# adaptive-chunks=' || true)
    expected=
    if [[ ${UNIFIED_SEARCH:-window} == adaptive ]]; then
        expected="# adaptive-chunks=${UNIFIED_CHUNKS:?shared search budget required}"
    fi
    if [[ $adaptive != "$expected" ]]; then
        echo "native $tier adaptive budget differs from requested search" >&2
        exit 2
    fi
    # Legacy dense tiers predate the wire marker.
    if [[ $marker != "# unified-wire=${UNIFIED_WIRE:-dense}" ]] &&
       [[ ${UNIFIED_WIRE:-dense} != dense || $marker == "# unified-wire="* ]]; then
        echo "native $tier wire differs from UNIFIED_WIRE" >&2
        exit 2
    fi
done
case ${UNIFIED_UPLOAD:-0} in
    0) cp -r "$native/prover" "$entry/" ;;
    1) python3 -B "$u/terminal/upload.py" "$native/prover" "$entry/prover" ;;
    *) echo "unknown UNIFIED_UPLOAD" >&2; exit 2 ;;
esac
case ${UNIFIED_WIRE:-dense} in
    dense) python3 -B "$u/package.py" "$run" "$entry" --wiring TerminalWiring Packed674.Unified.Terminal.wiring ;;
    sparse|nine|eleven|eleven132|eleven130|fast11|fast12|fast17|fast18)
        if [[ $UNIFIED_WIRE != sparse && ${UNIFIED_BUNDLE:-0} != compact ]]; then
            echo "$UNIFIED_WIRE requires UNIFIED_BUNDLE=compact" >&2
            exit 2
        fi
        case ${UNIFIED_BUNDLE:-0} in
            0) python3 -B "$u/sparse/assemble.py" "$run" "$entry" ;;
            1|compact)
                stage="$out/unbundled"
                python3 -B "$u/sparse/assemble.py" "$run" "$stage"
                if [[ $UNIFIED_BUNDLE == compact ]]; then
                    python3 -B "$u/sparse/prune.py" "$stage" "$out/pruned"
                    python3 -B "$u/sparse/bandcost.py" "$out/pruned"
                    python3 -B "$u/sparse/earlier.py" "$out/pruned" "$out/early" --early-imports
                    python3 -B "$u/sparse/earlycost.py" "$out/early" "$out/cost"
                    python3 -B "$u/sparse/exactsizes.py" "$out/cost"
                    python3 -B "$u/sparse/share_cost.py" "$out/cost"
                    python3 -B "$u/sparse/lane_index.py" "$out/cost"
                    python3 -B "$u/sparse/front_output.py" "$out/cost"
                    python3 -B "$u/sparse/explicit_ops.py" "$out/cost"
                    python3 -B "$u/sparse/prune_profiles.py" "$out/cost"
                    python3 -B "$u/sparse/share_rows.py" "$out/cost" "$out/rows"
                    python3 -B "$u/sparse/earlyframes.py" "$out/rows"
                    python3 -B "$u/sparse/twinruns.py" "$out/rows"
                    python3 -B "$u/sparse/locality.py" "$out/rows"
                    python3 -B "$u/sparse/products.py" "$out/rows"
                    python3 -B "$u/sparse/diagonal.py" "$out/rows"
                    python3 -B "$u/sparse/fixedrows.py" "$out/rows"
                    python3 -B "$u/sparse/legacy_twin.py" "$out/rows"
                    python3 -B "$u/sparse/node_parts.py" "$out/rows"
                    python3 -B "$u/sparse/kernel_walk.py" "$out/rows"
                    python3 -B "$u/sparse/startup.py" "$out/rows"
                    python3 -B "$u/sparse/fast_ptr.py" "$out/rows"
                    python3 -B "$u/sparse/materialize.py" "$out/rows"
                    python3 -B "$u/sparse/carry_input.py" "$out/rows" "$out/carry"
                    python3 -B "$u/sparse/tensor_context.py" "$out/carry"
                    python3 -B "$u/sparse/cached_factors.py" "$out/carry"
                    python3 -B "$u/sparse/segmented_lanes.py" "$out/carry"
                    python3 -B "$u/sparse/rank_bank.py" "$out/carry"
                    python3 -B "$u/sparse/shared_windows.py" "$out/carry"
                    python3 -B "$u/sparse/endpoint_tables.py" "$out/carry"
                    if [[ $UNIFIED_WIRE != sparse ]]; then
                        python3 -B "$u/sparse/nine.py" lean "$out/carry/lean"
                        python3 -B "$u/sparse/draw_price.py" "$out/carry"
                        if [[ $UNIFIED_WIRE == fast12 || $UNIFIED_WIRE == fast17 || $UNIFIED_WIRE == fast18 ]]; then
                            [[ ${UNIFIED_SEARCH:-} == first ]] || exit 2
                            schedule=fast_schedule
                            if [[ $UNIFIED_WIRE == fast12 ]]; then schedule=fallback12; fi
                            python3 -B "$u/sparse/$schedule.py" lean "$out/carry/lean"
                            if [[ $UNIFIED_WIRE == fast18 ]]; then
                                python3 -B "$u/sparse/fast_schedule18.py" lean "$out/carry/lean"
                            fi
                            python3 -B "$u/sparse/page_lanes.py" "$out/carry"
                            python3 -B "$u/sparse/fast_open.py" "$out/carry/lean"
                            python3 -B "$u/sparse/fast_word.py" "$out/carry/lean"
                            python3 -B "$u/sparse/rs130/stage.py" "$out/carry/lean"
                            python3 -B "$u/sparse/rs/by_band.py" "$out/carry/lean"
                        elif [[ $UNIFIED_WIRE == eleven || $UNIFIED_WIRE == eleven132 || $UNIFIED_WIRE == eleven130 || $UNIFIED_WIRE == fast11 ]]; then
                            python3 -B "$u/sparse/eleven_wire.py" lean "$out/carry/lean"
                            python3 -B "$u/sparse/eleven_domain.py" lean "$out/carry/lean"
                            python3 -B "$u/sparse/page_lanes.py" "$out/carry"
                            python3 -B "$u/sparse/fast_open.py" "$out/carry/lean"
                            python3 -B "$u/sparse/fast_word.py" "$out/carry/lean"
                            if [[ $UNIFIED_WIRE == eleven132 ]]; then
                                python3 -B "$u/sparse/rs/stage.py" "$out/carry/lean"
                                python3 -B "$u/sparse/rs/by_band.py" "$out/carry/lean"
                                python3 -B "$u/sparse/tight_l0.py" lean "$out/carry/lean"
                            elif [[ $UNIFIED_WIRE == eleven130 || $UNIFIED_WIRE == fast11 ]]; then
                                python3 -B "$u/sparse/rs130/stage.py" "$out/carry/lean"
                                python3 -B "$u/sparse/rs/by_band.py" "$out/carry/lean"
                                python3 -B "$u/sparse/tight_l0.py" lean "$out/carry/lean" --width
                                if [[ $UNIFIED_WIRE == fast11 ]]; then
                                    [[ ${UNIFIED_SEARCH:-} == first ]] || exit 2
                                    python3 -B "$u/sparse/revive_l1/stage.py" "$out/carry/lean" --l2
                                    python3 -B "$u/sparse/revive.py" lean "$out/carry/lean"
                                fi
                            fi
                        fi
                    fi
                    python3 -B "$u/sparse/broad.py" "$out/carry" "$out/broad"
                    stage="$out/broad"
                fi
                python3 -B "$u/sparse/bundle.py" "$stage" "$entry"
                ;;
            *) echo "unknown UNIFIED_BUNDLE" >&2; exit 2 ;;
        esac
        ;;
    *) echo "unknown UNIFIED_WIRE" >&2; exit 2 ;;
esac
python3 -I scripts/source-rule.py "$entry/lean"
(
  cd "$out"
  find submissions/final -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
  tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - submissions/final |
    gzip -n > unified.tar.gz
  sha256sum unified.tar.gz
)
