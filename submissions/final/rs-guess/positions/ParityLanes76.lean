import Parity76

namespace Trial.Parity
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
open private Packed674.Columns14.compactTile Packed674.Columns14.compactWeight
  Packed674.Columns14.pairedTailWeight from SpeedLanes3
open private Packed674.Columns14.smallTable Packed674.Columns14.rows3
  Packed674.Columns14.groupedGather Packed674.Columns14.blockWeights
  Packed674.Columns14.weightPair_eq Packed674.Columns14.w3
  Packed674.Columns14.tripleDot_eq from SpeedLanes4
open private Packed674.Unified.Terminal.Grid.Tables.blend
  Packed674.Unified.Terminal.Grid.Tables.laneContract from SparsePack023
open private Packed674.Unified.Terminal.Grid.prep_read
  Packed674.Unified.Terminal.Grid.list_range_sum from SparsePack021
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Factors := Array GatherFactor
def pack (t : Nat → Pages) (off p n : Nat) : Factors :=
  prepareGather (3*n) fun i => t (off+(2*(i%n)+p)) (i/n)

def packed (t : Nat → Pages) :=
  Array.ofFn fun s : Fin 6 => (pack t (25*s.val) 0 13, pack t (25*s.val) 1 12)

structure Bank where
  tile : Pages
  rows : Array (Factors × Factors)
  valid : rows = packed (Packed674.Columns14.compactTile tile)

def bank (tile : Pages) : Bank := ⟨tile,_,rfl⟩

def contract (w data : Factors) (coef : Pages) (n : Nat) : FE2 :=
  sumRangeFE2 3 fun j => m2B (coef j) (dotGFArr w data 0 (j*n) n)

def weights (w : Pages) (p n : Nat) := prepareGather n fun i => w (2*i+p)

theorem contract_eq (w : Pages) (t : Nat → Pages) (coef : Pages) (off p n : Nat) :
    contract (weights w p n) (pack t off p n) coef n = columns w t coef off p n := by
  simp only [contract,columns,weights,pack,sumRangeFE2_eq,m2B_mul]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [gather_sum _ _ _ _ _ _ _ (by omega) (by nlinarith),
      gather_sum _ _ _ _ _ _ _ (by omega) (by omega)]
  apply congrArg (coef j * ·)
  refine sum_congr rfl fun i hi => ?_
  have lt := mem_range.mp hi
  rw [Nat.mul_comm j n,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,
      Nat.mul_add_div (by omega : 0 < n),Nat.div_eq_of_lt lt,Nat.add_zero,zero_add]

inductive State where
  | plain (f : Pages)
  | rows (b : Bank) (coef : Nat → Pages) (rest : Pages)

def view : State → Pages
  | .plain f => f
  | .rows b coef rest => fun l =>
    if l < 150 then ∑ j ∈ range 3, coef (l%2) j * Packed674.Columns14.compactTile b.tile l j
    else rest l

-- Materialize both three-element tables before constructing the read closure.
-- Keeping v outside the closure prevents rebuilding the small kernel per column.
@[noinline] def cache (v : Pages) (common last f : FE2) : Built (Nat → Pages) :=
  let w := fun j => if j = 4 then m2B common (v j) + last else m2B common (v j)
  let c := Packed674.Columns14.compactWeight w f
  let a := c 0 0
  let b := c 0 1
  let d := c 0 2
  let e := c 1 0
  let g := c 1 1
  let h := c 1 2
  ⟨fun p i => match p, i with
    | 0, 0 => a | 0, 1 => b | 0, 2 => d
    | 1, 0 => e | 1, 1 => g | 1, 2 => h
    | _, _ => c p i⟩

theorem cache_eq (v : Pages) (common last f : FE2) :
    (cache v common last f).read = Packed674.Columns14.compactWeight
      (fun j => if j = 4 then m2B common (v j) + last else m2B common (v j)) f := by
  funext p i
  simp only [cache]
  split <;> rfl

def make (f : FE2) (top : Pages) (b : Bank) (r lo : List FE2) (ctx : DotContext) : State :=
  let p := r.drop 7
  if 2 ≤ p.length then
    let u := (Packed674.Columns14.smallTable (p.take 2)).read
    let v := (Packed674.Columns14.smallTable (p.drop 2)).read
    let common := m2B (digitPair 7 r lo) (sumRangeFE2 4 fun j => m2B (u j) (top j))
    let rep := Packed674.Columns14.pairedTailWeight u v
    let last := m2B (m2B rep (ctx.low 127)) (top 3)
    .rows b (cache v common last f).read (stateRuns r lo ctx)
  else .plain (Packed674.Columns14.gather14 r lo ctx (prepareGather 3000 ctx.page)).read

theorem view_make (f : FE2) (top tile : Pages) (r lo : List FE2) (ctx : DotContext) :
    view (make f top (bank tile) r lo ctx) =
    (Packed674.Columns14.groupedGather f top (Packed674.Columns14.rows3 tile) r lo ctx).read := by
  unfold make Packed674.Columns14.groupedGather
  dsimp only
  split
  · funext l
    simp only [view,bank,cache_eq,Packed674.Columns14.rows3,Array.size_ofFn,
      Packed674.Columns14.blockWeights,Packed674.Columns14.weightPair_eq]
    split
    · rename_i h
      simp only [Array.getElem_ofFn]
      rcases Nat.mod_two_eq_zero_or_one l with e|e <;>
        simp only [e,↓reduceIte,Nat.one_ne_zero,Packed674.Columns14.w3,
          Packed674.Columns14.tripleDot_eq]
    · rename_i h
      rfl
  · rfl

def slow (w eval : Pages) (s : Nat) :=
  let a := prepareGather 25 w
  sumU (fun j => multiplyGatherFactors (a.getD j gf0)
    (prepareGatherFactor (eval (j+25*s)))) 0 25

def fast (b : Bank) (coef : Nat → Pages) (x y : Factors) (s : Nat) :=
  let data := b.rows.getD s (#[],#[])
  contract x data.1 (coef (25*s%2)) 13 +
    contract y data.2 (coef ((25*s+1)%2)) 12

theorem fast_eq (b : Bank) (coef : Nat → Pages) (w : Pages) (s : Nat) (hs : s < 6) :
    fast b coef (weights w 0 13) (weights w 1 12) s =
    ∑ i ∈ range 25, w i * ∑ j ∈ range 3,
      coef ((25*s+i)%2) j * Packed674.Columns14.compactTile b.tile (25*s+i) j := by
  simp only [fast,b.valid,packed,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hs,Option.getD_some,contract_eq]
  exact segment_eq w _ coef (25*s)

theorem slow_eq (w eval : Pages) (s : Nat) :
    slow w eval s = ∑ i ∈ range 25, w i * eval (i+25*s) := by
  rw [slow,sumU_eq,Nat.sub_zero,← List.range_eq_range',Packed674.Unified.Terminal.Grid.list_range_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Packed674.Unified.Terminal.Grid.prep_read _ _ _ (mem_range.mp hj),
      multiplyGatherFactors_eq,fin_m2U_eq]

def withFirst (eval : Pages) (first : Option Pages) : Pages :=
  match first with
  | none => eval
  | some bottom => fun l => if l < 25 then bottom l else eval (l-25)

def part (b : Bank) (coef : Nat → Pages) (first : Option Pages)
    (w : Pages) (x y : Factors) (s : Nat) :=
  match first with
  | none => fast b coef x y s
  | some bottom => if s = 0 then slow w bottom 0 else fast b coef x y (s-1)

theorem part_eq (b : Bank) (coef : Nat → Pages) (rest w : Pages)
    (first : Option Pages) (s : Nat) (hs : s < 6) :
    part b coef first w (weights w 0 13) (weights w 1 12) s =
      slow w (withFirst (view (.rows b coef rest)) first) s := by
  rw [slow_eq]
  cases first with
  | none =>
    rw [part,fast_eq _ _ _ _ hs]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [withFirst,view,ite_eq_left (show 25*s+i < 150 by omega),Nat.add_comm i (25*s)]
  | some bottom =>
    rw [part]
    split
    · subst s
      rw [slow_eq]
      refine sum_congr rfl fun i hi => ?_
      simp only [withFirst,Nat.mul_zero,Nat.add_zero,ite_eq_left (mem_range.mp hi)]
    · rw [fast_eq _ _ _ _ (by omega)]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      simp only [withFirst,view,ite_eq_right (show ¬i+25*s < 25 by omega),
        ite_eq_left (show 25*(s-1)+i < 150 by omega),show i+25*s-25 = 25*(s-1)+i by omega]

def lanes (col : LaneRow) (lo : List FE2) (state : State) (first : Option Pages) : FE2 :=
  match state with
  | .plain f => Tables.lanes col lo f first
  | .rows b coef _ =>
    let a := eqAtFB (lo.take 1) 0
    let d := eqAtFB (lo.take 1) 1
    let complement := decide (a = 1+d)
    let w := fun l => Packed674.Unified.Terminal.Grid.Tables.blend complement a d
      (col.left.getD l 0) (col.right.getD l 0)
    let x := weights w 0 13
    let y := weights w 1 12
    sumRangeFE2 6 fun s => m2B (col.seg.getD s 0) (part b coef first w x y s)

theorem lanes_eq (col : LaneRow) (lo : List FE2) (state : State) (first : Option Pages) :
    lanes col lo state first = Tables.lanes col lo (view state) first := by
  cases state with
  | plain => rfl
  | rows b coef rest =>
    simp only [lanes,Tables.lanes,Packed674.Unified.Terminal.Grid.Tables.laneContract,sumRangeFE2_eq]
    refine sum_congr rfl fun s hs => ?_
    rw [part_eq b coef rest _ first s (mem_range.mp hs)]
    rfl

end Trial.Parity
