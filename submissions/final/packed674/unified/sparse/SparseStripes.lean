import SparsePeriodic

namespace Packed674.Unified.Terminal.Grid.Stripes
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Split the repeated 449-word reads at the page crossings of both tapes. -/
def spansX : List (Nat × Nat) := [(0,68),(68,128),(196,128),(324,125)]
def spansY : List (Nat × Nat) :=
  [(0,68),(68,56),(124,72),(196,56),(252,72),(324,56),(380,69)]

def covers (off : Nat) (i : Nat) : List (Nat × Nat) → Bool
  | [] => i == 449
  | (a,n)::xs => decide (i = a ∧ 0 < n ∧ a+n ≤ 449 ∧
      (60+a)%128+n ≤ 128 ∧ (off+a)%128+n ≤ 128) && covers off (a+n) xs

theorem coversX : covers 60 0 spansX = true := by decide
theorem coversY : covers 4 0 spansY = true := by decide

def prepare (u low : Pages) (off : Nat) (xs : List (Nat × Nat)) :=
  xs.map fun (a,n) =>
    (a,sumRangeFE2 n fun i => m2B (u ((60+a)%128+i)) (low ((off+a)%128+i)))

def apply (weights : List (Nat × FE2)) (v page : Pages) (a b : Nat) : FE2 :=
  (weights.map fun (s,x) => m2B x (m2B (v ((a+s)/128)) (page ((b+s)/128)))).sum

def Period (f : Pages) := ∀ j, f j = f (j%128)

theorem eq_period (p : List FE2) (hp : p.length = 7) : Period (eqAtFB p) := by
  intro j
  rw [eqAtFB_eq,eqAtFB_eq,eqAtF_mod p j,hp]
  rfl

theorem valid (u low v page : Pages) (hu : Period u) (hl : Period low)
    (a b off : Nat) (ha : a%128 = 60) (hb : b%128 = off)
    (xs : List (Nat × Nat)) (j : Nat) (hx : covers off j xs = true) :
    apply (prepare u low off xs) v page a b =
      ∑ i ∈ range (449-j), u (a+(j+i)) * v ((a+(j+i))/128) *
        (low (b+(j+i)) * page ((b+(j+i))/128)) := by
  induction xs generalizing j with
  | nil =>
    simp only [covers,beq_iff_eq] at hx
    simp [apply,prepare,hx]
  | cons pair xs ih =>
    obtain ⟨s,n⟩ := pair
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨⟨rfl,hn,hle,hu',hl'⟩,ht⟩ := hx
    simp only [prepare,List.map_cons,apply,List.sum_cons,m2B_mul,sumRangeFE2_eq]
    simp only [prepare,apply,m2B_mul,sumRangeFE2_eq] at ih
    rw [ih _ ht,show 449-j=n+(449-(j+n)) by omega,sum_range_add,sum_mul]
    simp only [Nat.add_assoc]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have eq (z r : Nat) (hz : z%128=r) (hf : (r+j)%128+n ≤ 128) :
        (z+(j+i))%128=(r+j)%128+i ∧ (z+(j+i))/128=(z+j)/128 := by omega
    obtain ⟨h1,h2⟩ := eq a 60 ha hu'
    obtain ⟨h3,h4⟩ := eq b off hb hl'
    rw [hu (a+(j+i)),hl (b+(j+i)),h1,h2,h3,h4]
    ac_rfl

theorem block (u low v page : Pages) (hu : Period u) (hl : Period low)
    (a b off : Nat) (ha : a%128 = 60) (hb : b%128 = off)
    (xs : List (Nat × Nat)) (hx : covers off 0 xs = true) :
    apply (prepare u low off xs) v page a b =
      sumRangeFE2 449 fun i => m2B (m2B (u (a+i)) (v ((a+i)/128)))
        (m2B (low (b+i)) (page ((b+i)/128))) := by
  simpa only [sumRangeFE2_eq,Nat.zero_add,Nat.sub_zero,m2B_mul] using
    valid u low v page hu hl a b off ha hb xs 0 hx

def reduce (wx wy : List (Nat × FE2)) (v page : Pages) (last : FE2) :=
  sumRangeFE2 17 (fun l => apply wx v page (xsY+512*l+60) (xAddr 0 l)) +
    (sumRangeFE2 4 (fun l => apply wy v page (ysY+512*l+60) (yAddr 2052 l)) + last)

def full (u low v page : Pages) (n : Nat) (last : FE2) :=
  let cell := fun a b => m2B (m2B (u a) (v (a/n))) (m2B (low b) (page (b/128)))
  sumRangeFE2 17 (fun l => sumRangeFE2 449 fun i => cell (xsY+512*l+60+i) (xAddr 0 l+i)) +
    (sumRangeFE2 4 (fun l => sumRangeFE2 449 fun i => cell (ysY+512*l+60+i) (yAddr 2052 l+i)) + last)

def reads (u low v page : Pages) (n m : Nat) (last : FE2) :=
  if n = 128 ∧ m = 7 then
    reduce (prepare u low 60 spansX) (prepare u low 4 spansY) v page last
  else full u low v page n last

theorem reads_eq (r lo : List FE2) (v page : Pages) (last : FE2) :
    reads (eqAtFB (r.take 7)) (eqAtFB lo) v page (2^(r.take 7).length) lo.length last =
    full (eqAtFB (r.take 7)) (eqAtFB lo) v page (2^(r.take 7).length) last := by
  unfold reads
  split
  next h =>
    have len : (r.take 7).length = 7 := by
      by_contra hn
      have hh : (r.take 7).length < 7 := by simp only [List.length_take] at *; omega
      have le := Nat.pow_le_pow_right (n:=2) (by decide) (show (r.take 7).length ≤ 6 by omega)
      omega
    have hu := eq_period _ len
    have hl := eq_period _ h.2
    have x (l : Nat) := block _ _ v page hu hl (xsY+512*l+60) (xAddr 0 l) 60
      (by unfold xsY pubY sigY trY; omega) (by unfold xAddr xBase; omega) _ coversX
    have y (l : Nat) := block _ _ v page hu hl (ysY+512*l+60) (yAddr 2052 l) 4
      (by unfold ysY xsY pubY sigY trY; omega) (by unfold yAddr states rows; omega) _ coversY
    simp only [reduce,full,h.1,x,y]
  · rfl

/-- Only one contiguous interval contributes to each signature page. -/
def slice (f : Nat → FE2) (q : Fin 4) :=
  let a := 128*q.val-60
  let b := min 449 (128*(q.val+1)-60)
  sumRangeFE2 (b-a) (fun i => f (a+i))

theorem slice_eq (f : Nat → FE2) (q : Fin 4) :
    slice f q = sumRangeFE2 449 fun i => if (60+i)/128 = q.val then f i else 0 := by
  let a := 128*q.val-60
  let b := min 449 (128*(q.val+1)-60)
  let g := fun i : Nat => if (60+i)/128 = q.val then f i else 0
  have ha : a ≤ b := by unfold a b; omega
  have hb : b ≤ 449 := min_le_left _ _
  rw [slice,sumRangeFE2_eq,sumRangeFE2_eq]
  change _ = ∑ i ∈ range 449, g i
  conv_rhs => rw [show 449 = a+((b-a)+(449-b)) by omega,sum_range_add,sum_range_add]
  have before : ∑ i ∈ range a, g i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by unfold a at *; omega)
  have after : ∑ i ∈ range (449-b), g (a+(b-a+i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    exact ite_eq_right (by unfold b at *; omega)
  rw [before,after,zero_add,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  exact (ite_eq_left (by unfold a b at *; omega)).symm

end Packed674.Unified.Terminal.Grid.Stripes

namespace Packed674.Unified.Terminal.Grid.Periodic
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Absorb the lane-independent scaling and the last repeated row before
    contracting with high page weights. Only four of 32 residues cross. -/
def scaled (w : Array GatherFactor) (b : Basis) (low tail : FE2) :=
  Array.ofFn fun i : Fin 32 =>
    let a := 20*i.val%128
    let x := Periodic.split w b.digits a
    let extra := m2B tail (b.digit ((a+19)%128))
    if a+19 < 128 then (m2B low x.1 + extra,m2B low x.2)
    else (m2B low x.1,m2B low x.2 + extra)

def fastRow (t : Array (FE2 × FE2)) (high : Pages) (l : Nat) : FE2 :=
  let x := t.getD (l%32) (0,0)
  let q := 20*l/128
  let left := m2B (high q) x.1
  if x.2 = 0 then left else left + m2B (high (q+1)) x.2

theorem fastRow_eq (t : Array (FE2 × FE2)) (high : Pages) (l : Nat) :
    fastRow t high l = row t high l := by
  simp only [fastRow,row,m2B_mul]
  split <;> simp_all

theorem scaled_eq (b : Basis) (ctx : DotContext) (hb : Supports b ctx)
    (w : Array GatherFactor) (low tail : FE2) (l : Nat) (hl : l < 150) :
    fastRow (scaled w b low tail) b.high l =
      m2B low (row (table w b.digits) b.high l) + m2B tail (ctx.page (20*l+19)) := by
  rw [fastRow_eq,hb _ (by omega)]
  simp only [row,scaled,table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left (show l%32 < 32 by omega),Option.getD_some,
    show 20*(l%32)%128=20*l%128 by omega,
    show (20*l%128+19)%128=(20*l+19)%128 by omega,m2B_mul]
  split
  · rw [show (20*l+19)/128=20*l/128 by omega]
    simp only [mul_add]
    ac_rfl
  · rw [show (20*l+19)/128=20*l/128+1 by omega]
    simp only [mul_add]
    ac_rfl

/- Twenty slots start at a multiple of four. Contract the two low bits of
   their equality polynomial once per digit block, leaving five weights
   for each of the 32 possible starts. This works for arbitrary digits. -/
def blocks (u : Pages) (b : Basis) : Array GatherFactor :=
  let w := prepareGather 4 u
  prepareGather 32 fun j => dotGFArr w b.digits 0 (4*j) 4

def blockRows (u v : Pages) (b : Basis) (low tail : FE2) :=
  let d := blocks u b
  let w := prepareGather 5 (fun j => m2B low (v j))
  Array.ofFn fun i : Fin 32 =>
    let a := 5*i.val%32
    let cut := min 5 (32-a)
    let x := dotGFArr w d 0 a cut
    let extra := m2B tail (b.digit ((4*a+19)%128))
    if cut = 5 then (x + extra, 0)
    else (x, dotGFArr w d cut 0 (5-cut) + extra)

private theorem block_dot (p : List FE2) (hp : 2 ≤ p.length) (b : Basis) (low : FE2)
    (a c n : Nat) (ha : a+n ≤ 5) (hc : c+n ≤ 32) :
    dotGFArr (prepareGather 5 (fun j => m2B low (eqAtFB (p.drop 2) j)))
      (blocks (eqAtFB (p.take 2)) b) a c n =
    m2B low (dotGFArr (prepareGather 20 (eqAtFB p)) b.digits (4*a) (4*c) (4*n)) := by
  rw [blocks,b.prepared,gather_sum _ _ _ _ _ _ _ ha hc,
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sum_range_mulW,m2B_mul,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by omega),mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have ht : (p.take 2).length = 2 := by simp [Nat.min_eq_left hp]
  have hs (k : Nat) : eqAtFB p k = eqAtFB (p.take 2) (k%4) * eqAtFB (p.drop 2) (k/4) := by
    simp only [eqAtFB_eq]
    conv_lhs => rw [← List.take_append_drop 2 p,eqAtF_append,eqAtF_mod (p.take 2),ht]
    rfl
  rw [m2B_mul,Nat.zero_add,hs,show (4*a+(j+4*i))%4=j by omega,
    show (4*a+(j+4*i))/4=a+i by omega,show 4*(c+i)+j=4*c+(j+4*i) by omega]
  ac_rfl

theorem blockRows_eq (p : List FE2) (hp : 2 ≤ p.length) (b : Basis) (low tail : FE2) :
    blockRows (eqAtFB (p.take 2)) (eqAtFB (p.drop 2)) b low tail =
      scaled (prepareGather 20 (eqAtFB p)) b low tail := by
  unfold blockRows scaled
  dsimp only
  congr 1
  funext i
  let a := 5*i.val%32
  let c := min 5 (32-a)
  have hc : c ≤ 5 := min_le_left _ _
  have fit : a+c ≤ 32 := by unfold c a; omega
  rw [show 20*i.val%128=4*a by unfold a; omega]
  rw [Periodic.split,show min 20 (128-4*a) = 4*c by unfold c a; omega,
    block_dot p hp b low 0 a c (by omega) fit,Nat.mul_zero]
  by_cases h : c = 5
  · have h' : 4*a+19 < 128 := by omega
    rw [ite_eq_left h,ite_eq_left h',h]
    rw [b.prepared,gather_sum _ _ _ _ (4*5) 0 (20-4*5) (by omega) (by omega)]
    simp [m2B_mul,a]
  · have h' : ¬ 4*a+19 < 128 := by unfold c at h; omega
    rw [ite_eq_right h,ite_eq_right h',block_dot p hp b low c 0 (5-c) (by omega) (by omega),
      Nat.mul_zero,show 4*(5-c)=20-4*c by omega]

end Packed674.Unified.Terminal.Grid.Periodic
