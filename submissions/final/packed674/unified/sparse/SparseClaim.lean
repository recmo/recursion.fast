import SparseWeight

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

def physical (c : FClaim) : FClaim := ⟨reindex c.f,c.v⟩

private theorem ma_sum {n : Nat} {α : Type} (s : Finset α) (f : α → List E2 → E2)
    (h : ∀ i, IsMA n (f i)) : IsMA n (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMA_const 0 n
  | @insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

private theorem from_mle {n : Nat} {c : StackClaim6} (h : Ring.Claim.Mle n c) :
    IsMA n c.1 := by
  have hm := (multiaffine_iff_mle n c).mpr h
  refine (ma_sum univ (fun i : Fin (2^n) => fun p => c.1 (boolPt n i) * eqPt (boolPt n i) p)
    (fun i => (isMA_eqPt _ n).smul _)).congr ?_
  exact fun p hp => (hm p hp).symm

private theorem freeze {m : Nat} (s : List E2) :
    ∀ {f : List E2 → E2}, IsMA (m+s.length) f → IsMA m (fun p => f (p ++ s)) := by
  induction m with
  | zero => intro f _; trivial
  | succ m ih =>
    intro f h
    rw [show m+1+s.length=m+s.length+1 by omega] at h
    exact ⟨fun t p hp => h.1 t (p ++ s) (by rw [List.length_append,hp]),ih h.2.1,ih h.2.2⟩

theorem cube_map (n d : Nat) :
    (boolPt n d).map FE2.ofE2 = bitsF d n := by
  rw [Ty.boolPt_eq_bitsF,← map_bitsF tE d n]
  exact map_ofE2_toE2 _

theorem physical_cube (c : FClaim) (i : Nat) (hi : i < 2^21) :
    (physical c).dec.1 (boolPt 21 i) =
      c.dec.1 (boolPt 21 (SparsePages.move SparsePages.src 8192 i)) := by
  simp only [physical,FClaim.dec,cube_map,reindex_cube _ _ hi]

attribute [local irreducible] IsMA

set_option maxHeartbeats 55000 in
private theorem mixed (k m : Nat) (t : List E2) (ht : t.length = m)
    (g : List E2 → E2) (h : IsMA (k+m) g) (d : Nat) :
    IsMA (k+m) (fun p => g (p.take k ++ t) * eqAtF (p.drop k) d) := by
  subst m
  exact (isMA_eqAtF t.length d).mul_split k (f := fun a => g (a ++ t)) (freeze (m := k) t (f := g) h)

set_option maxHeartbeats 90000 in
theorem physical_mle (c : FClaim) (h : Ring.Claim.Mle 21 c.dec) :
    Ring.Claim.Mle 21 (physical c).dec := by
  have hc := from_mle h
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  let f := fun d : Nat => fun p : List E2 =>
    c.dec.1 (p.take 13 ++ boolPt 8 d) * eqAtF (p.drop 13) (SparsePages.dst d)
  have aff (d : Nat) : IsMA 21 (f d) := by
    exact mixed 13 8 (boolPt 8 d) (by simp [boolPt]) c.dec.1 hc (SparsePages.dst d)
  refine (ma_sum (range 256) f aff).congr ?_
  intro p _
  simp only [physical,FClaim.dec,reindex,← coe_tE,map_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [f,FClaim.dec,coe_tE,toE2_mul',eqAtFB_eq,toE2_eqAtF,
    ← List.map_drop,← List.map_take,List.map_append,cube_map,map_toE2_ofE2,mul_comm]

end Packed674.Unified.Terminal.Grid
