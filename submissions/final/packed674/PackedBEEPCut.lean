import PackedBEEPFoldHistory

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {q r : ByteArray} {p m : Nat} {s d : Digest} {v : Proof}

def through (t : Log) (p : Nat) := t.drop (t.length-p)

theorem through_history (h : History L q t) (hp : 0 < p) (e : t.reverse[p]? = some (r,d)) :
    History L (digestBytes d) (through t (p+1)) := by
  induction h with
  | start =>
    have := (List.getElem?_eq_some_iff.mp e).1
    simp at this; omega
  | @next z a u buf past mem size ih =>
    rw [List.reverse_cons] at e
    have le : p ≤ u.length := by
      have := (List.getElem?_eq_some_iff.mp e).1
      simp only [List.length_append,List.length_reverse,List.length_singleton] at this
      omega
    by_cases he : p < u.length
    · rw [List.getElem?_append_left (by simpa using he)] at e
      have hh := ih e
      unfold through at hh ⊢
      rw [List.length_cons,show u.length+1-(p+1) = (u.length-(p+1))+1 by omega,List.drop_succ_cons]
      exact hh
    · have eq : p = u.length := by omega
      rw [List.getElem?_append_right (by rw [List.length_reverse,eq]),List.length_reverse,eq,Nat.sub_self] at e
      change some (z,a) = some (r,d) at e
      cases e
      rw [through,List.length_cons,eq,Nat.sub_self,List.drop_zero]
      have cap : (digestBytes d ++ ByteArray.empty).size ≤ queryCap := by
        rw [ByteArray.append_empty,show (digestBytes d).size = 32 from d.size_toArray]; decide
      simpa only [ByteArray.append_empty] using History.next past mem cap

theorem Trail.through (tr : Trail L v t m s) (h : History L q t) (hp : 0 < p) (hi : p+1 ≤ m)
    (a : At L v (p+1) d) : History L (digestBytes d) (Chain.through t (p+1)) := by
  obtain ⟨z,u,hz,hu⟩ := tr.data p hi
  have eq : u = d := Option.some.inj (hu.symm.trans a.answer)
  subst u
  exact through_history h hp hz

end
end Packed674.Machine.Chain
