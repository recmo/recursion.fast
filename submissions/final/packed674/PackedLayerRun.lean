import PackedProbeRun

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The finite family covers every possible selection of duplicate coordinates.
theorem recover_layer (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (visible : Position k → Bool)
    (data : Position k → ByteArray) (cov : Coverage k r root s.M visible x data)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (S : Finset (Position k)) (loss : Nat)
    (miss : (S \ ((List.finRange _).filter (accepts visible x data cs P)).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ S.card)
    (B : Tup E2 4 → Prop) (A : Nat → Nat)
    (good : ∀ R ∈ Charts.choices x, ¬ pulls (Charts.domain x) (m := 0) A (Recovery.degree k) 0 4 (cs.toList.map roundOf)
      (lanesWord (Charts.rows x data R)) B (fun _ => P)) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  refine load_recover k r root s hs cov.staged x _ data probe (probe_static k 0).1
    (probe_ok cov tb) hr S loss miss enough ?_ B A cs (fun _ => P) tb.ch.1
    (fun _ => Nat.le_of_lt_succ tb.tab.1) good ?_
  · intro j hj
    exact (cov.hit j (Bool.and_eq_true_iff.mp hj).1).2
  · intro j hj
    exact ⟨RowFold.pointK (x j),rfl,(of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2).symm⟩

end
end Packed674.Machine
