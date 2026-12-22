import PackedHistoryAt

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L t : Log} {v : Proof} {p : Nat} {s : Digest}

-- The prior requests determine every already absorbed proof slice.
structure Trail (L : Log) (v : Proof) (t : Log) (p : Nat) (s : Digest) : Prop where
  len : t.length = p
  last : ∃ q, t.head? = some (q,s)
  data : ∀ i < p, ∃ d a, t.reverse[i]? = some (target v i d,a) ∧ fmAns (target v) zeroDL L i = some a

attribute [local irreducible] span
theorem At.trail (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ Trail L v t p s := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      refine ⟨_,.start mem ver (size_target v 1 s),rfl,⟨_,rfl⟩,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨d,s,rfl,a.answer⟩
    | succ p =>
      obtain ⟨t,h,tr⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      refine ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ tr.len,⟨_,rfl⟩,?_⟩
      intro i hi
      rw [List.reverse_cons]
      by_cases lt : i < p+1
      · rw [List.getElem?_append_left (by rw [List.length_reverse,tr.len]; exact lt)]
        exact tr.data i lt
      · have : i = p+1 := by omega
        subst i
        refine ⟨d,s,?_,a.answer⟩
        rw [List.getElem?_append_right (by rw [List.length_reverse,tr.len]),List.length_reverse,
          tr.len,Nat.sub_self]; rfl

theorem Trail.pieces {R : Log} {w : Proof} {q : Nat} {d : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (lo : 0 < i) (hi : i < p) :
    piece v (span i) = piece w (span i) := by
  obtain ⟨x,y,h,_⟩ := a.data i hi
  obtain ⟨z,u,g,_⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  have eq := g.1
  rw [target,target,ite_eq_right lo.ne',ite_eq_right lo.ne'] at eq
  exact (previous_eq eq).2

end Packed674.Machine.Chain
