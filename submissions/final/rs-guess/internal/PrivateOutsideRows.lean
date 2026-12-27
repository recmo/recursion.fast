import PrivateFinish
namespace Packed674.Columns14.Input
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open Recovery (extension values)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {k : Fin 3} {L pre : Log} {root : Digest} {cs : Array (FE2 × FE2)}
  {P : E2[X]} {T U : Tup E2 4} {x y : JointDomain.Position k → Word}

private theorem unique_batch {n : Nat} (dom : Fin n ↪ K) (rows : Fin n → ByteArray)
    (len : n = Recovery.degree k + 2 * 4 + 1)
    (ht : DegLE (Recovery.degree k) T) (hu : DegLE (Recovery.degree k) U)
    (a : (univ \ agree (extension dom) (lanesPoly T) (values rows)).card ≤ 4)
    (b : (univ \ agree (extension dom) (lanesPoly U) (values rows)).card ≤ 4) : T = U := by
  rw [lanes_agree] at a b
  by_contra ne
  have bound := card_agree_inter_le (extension dom) ht hu ne (lanesWord rows)
  let A := agree (extension dom) T (lanesWord rows)
  let B := agree (extension dom) U (lanesWord rows)
  have miss : univ \ (A ∩ B) = (univ \ A) ∪ (univ \ B) := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  have size := card_sdiff_add_card_inter univ (A ∩ B)
  rw [miss,univ_inter,card_univ,Fintype.card_fin] at size
  have cap := card_union_le (univ \ A) (univ \ B)
  change (univ \ A).card ≤ 4 at a
  change (univ \ B).card ≤ 4 at b
  change (A ∩ B).card ≤ Recovery.degree k at bound
  omega

-- Visible coordinates come from the log. Unobserved coordinates may
-- differ between the two domain completions.
theorem TrialMatches.unique (a : TrialMatches k L pre root cs P T x)
    (b : TrialMatches k L pre root cs P U y) : T = U := by
  let S := trial_sites k pre root x cs P
  let ok := fun i : JointDomain.Position k =>
    decide (i ∈ S ∧ ((tree k).point i.val).runLog L ≠ none)
  let xs := List.finRange (JointPrice.points k)
  have miss : (S \ (xs.filter ok).toFinset).card ≤ Future.slack (tree k) := by
    have eq : S \ (xs.filter ok).toFinset =
        S.filter fun j => ((tree k).point j.val).runLog L = none := by
      ext j
      by_cases hj : j ∈ S <;> simp [xs,ok,hj]
    rw [eq]
    exact a.hidden
  let ys := Select.pick x ok xs (Rows.quota k)
  obtain ⟨hd,hq,ha⟩ := Select.pick_spec x ok xs (Rows.quota k)
    (Select.enough_visible x ok xs (Rows.quota k) _ a.distinct S miss a.enough)
  have len : ys.length = Rows.quota k := hq
  let ix := fun j : Fin (Rows.quota k) => (⟨j.val,by rw [len]; exact j.isLt⟩ : Fin ys.length)
  let pos := fun j => ys.get (ix j)
  let dom : Fin (Rows.quota k) ↪ K := {
    toFun := fun j => wK (x (pos j))
    inj' := by
      intro i j e
      have eq := (Select.points x ys hd).injective (a₁ := ix i) (a₂ := ix j) (wK_inj.mp e)
      exact Fin.ext (congrArg (@Fin.val ys.length) eq) }
  have hits (i) : pos i ∈ S ∧ ((tree k).point (pos i).val).runLog L ≠ none :=
    of_decide_eq_true (ha _ (List.get_mem ys (ix i))).2
  have same (i) : x (pos i) = y (pos i) := by
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp (hits i).2
    exact BitVec.toNat_inj.mp ((a.points _ z hz).symm.trans (b.points _ z hz))
  have inY (i) : pos i ∈ trial_sites k pre root y cs P := by
    obtain ⟨row,hr,he⟩ := (mem_filter.mp (hits i).1).2
    exact mem_filter.mpr ⟨mem_univ _,row,hr,by rw [← same]; exact he⟩
  exact unique_batch dom _ (Recovery.quota_eq k) a.degree b.degree
    (a.errors pos dom (fun i => (hits i).1) (fun _ => rfl))
    (b.errors pos dom inY (fun i => congrArg wK (same i)))

end
end Packed674.Columns14.Input
