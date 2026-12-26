#!/usr/bin/env bash
# Run in the development shell. Optionally pass a native fixture directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../.." && pwd)
base=${RS_BASE:-$repo/.lake/lean-audit/out}
fixture=${1:+$(realpath "$1")}
if (( $# )); then shift; fi
mkdir -p "$repo/.lake"
out=$(mktemp -d "$repo/.lake/opening14.XXXXXXXX")
echo "Opening build directory $out"
for step in columns placement; do
    bash "$src/verify_$step.sh" | tee "$out/$step.log"
done
columns=$(awk '/^Build directory /{print $3; exit}' "$out/columns.log")
placement=$(awk '/^Build directory /{print $3; exit}' "$out/placement.log")
export LEAN_PATH="$out:$placement:$columns:$(realpath "$base"):$(cd "${RS_LAKE_ROOT:-$repo}" && lake env printenv LEAN_PATH)"
cd "$src/../lean"
# Rebuild the shared certificate path against the current sources, even when
# RS_BASE points at a cache from before the extractor refactor.
for mod in PackedBundle0304 PackedBundle0323 PackedBundle0328 PackedBundle0343 PackedBundle0359 PackedBundle0362 Lvm6Inner4Whir4Ext Lvm6UnifiedPot UnifiedForest SparseVerifier JointDispatch \
           UnifiedDispatch UnifiedDecoderSound UnifiedEntry UnifiedEmitBudget UnifiedUnpack \
           UnifiedSimulation UnifiedSecurity UnifiedCertificate TerminalWiring PackedExtChain \
           Solution ColumnTerminal ColumnWire ColumnChain ColumnReader ColumnInputs \
           ColumnProjection ColumnLaw ColumnTables ColumnProgram ColumnSubmission \
           ColumnLayers ColumnHistory ColumnCandidates ColumnRouting ColumnQuota \
           ColumnTrail ColumnLater ColumnCoverage ColumnStart ColumnPosted \
           ColumnCertificate; do
    echo "Checking $mod"
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    lean -j1 -s131072 -o "$out/$mod.olean" "$mod.lean" | tee "$out/$mod.log"
    echo "import $mod" >> "$out/Audit.lean"
done
for decl in schedule guarded unbatch project_low recovery_bound lower_unbatch terminal_projection \
            excess_bound draw_limit recovery_quota Wire.readNonce_eq Reader.opening_trace Reader.first_auth_run Reader.high_offsets Reader.execution Reader.Run.layout Transcript.folds_trace Transcript.history Transcript.HistoryAt.captured Input.high_guards Accepted.receipt Receipt.executed Reader.firstRows_valid Reader.recover14 project14_spec project14_weight applyPages_eq fastProject_eq cachedProject_eq fastCheck_spec fastCheck_weight extractor_window queries14 queriesFast14 \
            Extractor.read_word Extractor.resources Extractor.prefix_eq Transcript.target_eq Extractor.recover_sem \
            Transcript.stage_static Transcript.stage_sem Install.install_sem Install.finish_static \
            Input.restored_root Input.restored_high Input.stageInputs_sem Input.resources Input.build_sem Input.rebuild_static Input.rebuild_last Input.rebuild_after_lower Install.finish_sem accepted after_seed checked14 emit14 \
            terminal_accepted query_bound computes complete14 recover_log certificate_of_recovery \
            child_route checked_rel Input.terminal_eq Input.prefix_quiet finish_of_recovered intermediate Draw.mass Draw.risk_le Draw.trial_run Draw.draw_quota Domain.joint Domain.plans_outside Policy.excess_le Policy.law Policy.choose Input.init14_scan Input.read14 Input.Matches.decode Input.last14 Input.early14 Input.beforeEmit_layers Input.Facts.run Input.folded_at Input.matches_of_pulls Input.HighBytes.degree Input.visibility_loss Seed.chart_list Seed.conflict_count Seed.joint_card Seed.forward Seed.good Seed.pure_candidate Seed.recover_rows Seed.planned_joint_seed Seed.rounds_assigned Policy.slot_injective Policy.Posted.assigned Policy.Posted.recover Policy.quota Transcript.At.trail Transcript.Trail.seed_samples Transcript.post_layer Transcript.Trail.messageAt Transcript.FrontData.unique Transcript.first_weight Transcript.Trail.rowsAt Transcript.Trail.mix_input Transcript.Trail.next_weight recovered_of_rows Transcript.route Transcript.final_draw_history Transcript.bind_tree Transcript.leafReader_of_width \
            Transcript.DrawHistory.coverage Transcript.DrawHistory.recover Transcript.switch_clear14 Transcript.endpoint Transcript.Start.good \
            Transcript.Start.roots Transcript.Start.finish Transcript.Roots.unhide Transcript.Start.posts Transcript.Start.recover_last \
            Transcript.recover_early Transcript.Start.rows decoded14 certificate_of_decoder certificate_at_width; do
    echo "#print axioms Packed674.Columns14.$decl" >> "$out/Audit.lean"
done
echo "#print axioms RecursionFast.Challenge.certified" >> "$out/Audit.lean"
lean -j1 "$out/Audit.lean" | tee "$out/audit.log"
if grep -E 'sorryAx|declaration uses .sorry.' "$out"/*.log; then exit 1; fi
cd "$src"
# Separate smoke check for the shared Merkle index at the new payload size.
# This overlay checks the edited modules. It is not a clean certificate build.
if [[ ${RS_MERKLE14:-0} == 1 ]]; then
    staged="$out/merkle14"
    python3 -B stage_merkle.py "$staged"
    (
        export LEAN_PATH="$staged:$LEAN_PATH"
        cd "$staged"
        for mod in BipartiteMerkle BipartiteIndex PackedBundle0301 PackedBundle0303 PackedBundle0318; do
            ps -eo pid,etime,rss,comm --sort=-rss | head || true
            lean -j1 -s131072 -o "$mod.olean" "$mod.lean" > "$mod.log" || { tail -50 "$mod.log"; exit 1; }
        done
        cd "$src"
        lean -j1 -s131072 CheckColumnMerkle.lean | tee "$staged/test.log"
        if grep -E 'sorryAx|declaration uses .sorry.' "$staged"/*.log; then exit 1; fi
    )
fi
if [[ -n "$fixture" ]]; then
    if [[ -f "$fixture/compact.bin" ]]; then lean -j1 --run CheckColumnWire.lean "$fixture"; fi
    lean -j1 -s131072 --run CheckColumnReader.lean "$fixture" "$@"
fi
