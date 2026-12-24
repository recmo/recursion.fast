import PackedBook

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6 Lvm6.CompactB Lvm6.CombinedCert LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

variable {policy : Policy} {L tail : Log} {q : ByteArray} {a : Digest}

theorem account_live (h : (account policy (L ++ [(q,a)])).failed = false) (ne : L ≠ []) :
    (account policy L).failed = false ∧ ((policy L q).response a).failed = false ∧
    ¬ due (account policy L).pending q a := by
  rw [account_add,ite_eq_right ne] at h
  simpa [post,and_assoc] using h

theorem prefix_live (h : (account policy (L ++ tail)).failed = false) :
    (account policy L).failed = false := by
  induction tail using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton tail e ih =>
    rw [← List.append_assoc] at h
    obtain ⟨q,a⟩ := e
    by_cases ne : L ++ tail = []
    · simp [account,List.reverseRecOn,blank] at ne ⊢
      simp [ne.1]
    · exact ih (account_live h ne).1

theorem pending_through (ne : L ≠ []) {p : Pending} (mem : p ∈ (account policy L).pending)
    (fresh : p.query ∉ tail.map Prod.fst) : p ∈ (account policy (L ++ tail)).pending := by
  induction tail using List.reverseRecOn with
  | nil => simpa using mem
  | append_singleton tail e ih =>
    obtain ⟨q,a⟩ := e
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,
      not_or] at fresh
    rw [← List.append_assoc,account_add,ite_eq_right (by simp [ne])]
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨ih fresh.1,decide_eq_true (Ne.symm fresh.2)⟩)

theorem pending_safe (ne : L ≠ []) {p : Pending} (mem : p ∈ (account policy L).pending)
    (h : (account policy (L ++ tail)).failed = false)
    (unique : ((L ++ tail).map Prod.fst).Nodup) {b : Digest} (seen : (p.query,b) ∈ tail) :
    p.loss b < 1 := by
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem seen
  have fresh : p.query ∉ xs.map Prod.fst := by
    simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at unique
    exact fun hm => unique.2.1.2.2 _ hm _ (List.mem_cons_self ..) rfl
  have pay := pending_through ne mem fresh
  rw [← List.append_assoc,show (p.query,b)::ys = [(p.query,b)] ++ ys from rfl,← List.append_assoc] at h
  have hl := account_live (prefix_live h) (by simp [ne])
  exact lt_of_not_ge (fun bad => hl.2.2 ⟨p,pay,rfl,bad⟩)

attribute [local irreducible] Wire.fieldOf Wire.ticket Wire.fee account Wire.pairCharge Wire.charged
theorem field_safe (ne : L ≠ []) (h : (account policy ((L ++ [(q,a)]) ++ tail)).failed = false)
    {chain : Chain L q} {price : Nat} {bad : Finset E2} {bound : bad.card ≤ price}
    (issue : policy L q = Action.field chain price bad bound) (paid : Wire.ticket a < Wire.fee price) :
    Wire.fieldOf a ∉ bad := by
  have live := (account_live (prefix_live h) ne).2.1
  rw [issue] at live
  change decide (a ∈ Wire.charged price bad) = false at live
  intro hit
  have badmem : a ∈ Wire.charged price bad := by unfold Wire.charged; exact Finset.mem_filter.mpr ⟨mem_univ _,paid,hit⟩
  exact of_decide_eq_false live badmem

theorem pair_safe (ne : L ≠ []) (h : (account policy ((L ++ [(q,a)]) ++ tail)).failed = false)
    (unique : (((L ++ [(q,a)]) ++ tail).map Prod.fst).Nodup)
    {chain : Chain L q} {price : Nat} {bad : Finset (E2 × E2)} {bound : bad.card ≤ price*2^128}
    (issue : policy L q = Action.pair chain price bad bound) (paid : Wire.ticket a < Wire.fee price)
    {b : Digest} (seen : (digestBytes a ++ ByteArray.empty,b) ∈ tail) :
    (Wire.fieldOf a,Wire.fieldOf b) ∉ bad := by
  let p := pairPending (digestBytes a ++ ByteArray.empty) (Wire.pairCharge price bad) a
  have mem : p ∈ (account policy (L ++ [(q,a)])).pending := by
    rw [account_add,ite_eq_right ne,issue]
    exact List.mem_append_right _ (.head _)
  have safe := pending_safe (p := p) (L := L ++ [(q,a)]) (tail := tail) (by simp) mem h unique (b := b) seen
  intro hit
  have hit' : (a,b) ∈ Wire.pairCharge price bad := by
    simp [Wire.pairCharge,paid,hit]
  change (if (a,b) ∈ Wire.pairCharge price bad then (1 : ℝ≥0) else 0) < 1 at safe
  rw [ite_eq_left hit'] at safe
  exact (lt_irrefl _) safe

end
end Packed674.Machine
