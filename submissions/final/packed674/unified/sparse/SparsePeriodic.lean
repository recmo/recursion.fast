import SparseFused

namespace Packed674.Unified.Terminal.Grid.Periodic
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- On the 3,000 pages occupied by state rows the sparse permutation never
    changes a low digit. A crossing row spans at most two high digits. -/
theorem move (j : Nat) (hj : j < 3000) :
    SparsePages.move SparsePages.dst 32 (j%8192) =
      128 * (SparsePages.dst (4*(j/128))/4) + j%128 := by
  unfold SparsePages.move SparsePages.dst SparsePages.packed SparsePages.transpose
  simp only [ite_eq_left (show j%8192/32 < 94 by omega),ite_eq_left (show 4*(j/128) < 94 by omega)]
  omega

structure Basis where
  high : Pages
  digit : Pages
  digits : Array GatherFactor
  prepared : digits = prepareGather 128 digit

def Supports (b : Basis) (ctx : DotContext) : Prop :=
  ∀ j < 3000, ctx.page j = b.high (j/128) * b.digit (j%128)

def basis (high : Pages) (vs : Array FE2) : Basis :=
  let digit := fun i => vs.getD i 0
  ⟨fun q => high (SparsePages.dst (4*q)/4),digit,prepareGather 128 digit,rfl⟩

theorem supports (lo hi : List FE2) (vs : Array FE2) :
    Supports (basis (eqAtFB hi) vs) (sparseContext lo hi vs) := by
  intro j hj
  rw [sparseContext_eq]
  simp only [sparsePage,pageDot,move j hj,basis]
  rw [Nat.mul_add_div (by decide : 0 < 128),Nat.div_eq_of_lt (by omega : j%128 < 128),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_mod]

def split (w digits : Array GatherFactor) (a : Nat) : FE2 × FE2 :=
  let cut := min 20 (128-a)
  (dotGFArr w digits 0 a cut, dotGFArr w digits cut 0 (20-cut))

def table (w digits : Array GatherFactor) :=
  Array.ofFn fun i : Fin 32 => split w digits (20*i.val%128)

def row (t : Array (FE2 × FE2)) (high : Pages) (l : Nat) : FE2 :=
  let x := t.getD (l%32) (0,0)
  let q := 20*l/128
  m2B (high q) x.1 + m2B (high (q+1)) x.2

theorem row_eq (b : Basis) (ctx : DotContext) (hb : Supports b ctx)
    (w : Pages) (l : Nat) (hl : l < 150) :
    row (table (prepareGather 20 w) b.digits) b.high l =
      ∑ i ∈ range 20, w i * ctx.page (20*l+i) := by
  let a := 20*l%128
  let cut := min 20 (128-a)
  have hc : cut ≤ 20 := min_le_left _ _
  have fit : a+cut ≤ 128 := by unfold cut a; omega
  have ha : 20*(l%32)%128 = a := by unfold a; omega
  simp only [row,table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (show l%32 < 32 by omega),Option.getD_some,ha,split,m2B_mul]
  rw [b.prepared,gather_sum _ _ _ _ _ _ _ (by omega) fit,
      gather_sum _ _ _ _ cut _ _ (by omega) (by omega)]
  have hs (f : Nat → FE2) : (∑ i ∈ range 20, f i) =
      (∑ i ∈ range cut, f i) + ∑ i ∈ range (20-cut), f (cut+i) := by
    simpa only [Nat.add_sub_of_le hc] using sum_range_add f cut (20-cut)
  rw [hs (fun i => w i * ctx.page (20*l+i)),mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [hb _ (by omega),show (20*l+i)/128=20*l/128 by unfold a at fit; omega,
      show (20*l+i)%128=a+i by unfold a at fit ⊢; omega,Nat.zero_add]
    ac_rfl
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hc' : cut = 128-a := by unfold cut at *; omega
    rw [hb _ (by omega),show (20*l+(cut+i))/128=20*l/128+1 by unfold a at hc'; omega,
        show (20*l+(cut+i))%128=i by unfold a at hc'; omega,Nat.zero_add]
    ac_rfl

end Packed674.Unified.Terminal.Grid.Periodic
