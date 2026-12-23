import TerminalView
import TerminalGuard

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Typed
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Placement
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def words (q : Stack) (pub : Nat → K) (y : Nat) : FK := FK.ofBF64 (Placement.view q pub y)

structure Cells (M : Mem) (q : Stack) (pub : Nat → K) : Prop where
  x : ∀ r < 449, ∀ l < 17,
    M.k (sigI4.xs + 17 * r + l) = FK.ofBF64 (msg q (2052+r) l)
  y : ∀ r < 449, ∀ l < 4,
    M.k (sigI4.ys + 4 * r + l) = FK.ofBF64 (unpackStack32 q (yAddr (2052+r) l))
  md : ∀ l < 4, M.k (sigI4.md+l) = FK.ofBF64 (unpackStack32 q (yAddr 2051 l))
  stream : ∀ i < 65536, M.k (sbC+i) = FK.ofBF64 (Placement.stream q i)
  sigma : ∀ i < 597, M.k (sigI4.sg+i) = words q pub (sigY+i)
  input : ∀ i < 1024, M.k (pbC+i) = FK.ofBF64 (pub i)

def lanes (c w n stride : Nat) : DReg :=
  ⟨.K, c, n*stride, [w], n, (List.range n).map fun i => w + stride*i⟩

/-- Check each lane family once. The result holds for every row in that family. -/
def laneCheck (ly : Lay) (c w n stride : Nat) : Bool :=
  ly.blocks.all (fun b => decide (b.stK + b.twK * 2 ^ b.l ≤ c ∨ c + n*stride ≤ b.stK)) &&
  ly.cst.all (fun r => decide (r.1 + r.2.length ≤ c ∨ c + n*stride ≤ r.1)) &&
  firstCover c (n*stride) (ly.dense ++ ly.inp) == some (lanes c w n stride)

theorem laneCheck_sound {ly : Lay} {c w n stride : Nat} (h : laneCheck ly c w n stride = true)
    (wide : 1 < n) (z : Nat → FK) {r l : Nat} (hr : r < stride) (hl : l < n) :
    (memOf ly z).k (c+n*r+l) = z (w+stride*l+r) := by
  simp only [laneCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hB,hC⟩,hd⟩ := h
  have hm := Nat.mul_le_mul_left n hr
  rw [Nat.mul_succ] at hm
  have hj : n*r+l < n*stride := by omega
  have hcst : ly.cst? (c + (n*r+l)) = none := by
    simp only [Lay.cst?, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and, not_lt]
    intro a ha h1
    have := hC _ ha
    omega
  have hown : ly.owner? .K (c + (n*r+l)) = none := by
    simp only [Lay.owner?, List.find?_eq_none, List.mem_range, decide_eq_true_eq, not_and, not_lt]
    intro b hb h1
    have hm' : ly.blocks.getD b default ∈ ly.blocks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      exact List.getElem_mem hb
    have := hB _ hm'
    simp only [BLay.st, BLay.tw] at h1 ⊢
    omega
  have hdr : ly.dreg? .K (c + (n*r+l)) = some (lanes c w n stride) :=
    (firstCover_find c (n*stride) _ _ hd _ hj).1
  rw [Nat.add_assoc]
  change (ly.cst? _).getD (z (ly.wordK _)) = _
  rw [hcst, Option.getD_none, Lay.wordK, hown]
  simp only [Lay.wordD, hdr, DReg.word, lanes, ite_eq_right (by omega : ¬ n ≤ 1), Nat.add_sub_cancel_left]
  simp only [
    Nat.add_comm (n*r), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ (by omega : n > 0), Nat.div_eq_of_lt hl, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl,
    Option.map_some, Option.getD_some]

def aliases (ly : Lay) : Bool :=
  cellsAtRB ly sbC trY 65536 && cellsAtRB ly sgC sigY 597 && cellsAtRB ly pbC pubY 1024 &&
  laneCheck ly xsC xsY 17 512 && laneCheck ly ysC ysY 4 512 && laneCheck ly mdC mdY 4 1 &&
  aligned ly

private theorem cell {ly : Lay} {c w n : Nat} (h : cellsAtRB ly c w n = true) (z : Nat → FK)
    {i : Nat} (hi : i < n) : (memOf ly z).k (c+i) = z (w+i) := by
  obtain ⟨nc,addr⟩ := cellsAtRB_sound h i hi
  change (ly.cst? _).getD (z (ly.wordK _)) = _
  rw [nc,Option.getD_none,addr]

theorem aliases_sound {ly : Lay} (ok : aliases ly = true) (q : Stack) (pub : Nat → K) :
    Cells (memOf ly (words q pub)) q pub := by
  simp only [aliases,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨tr,sg⟩,pb⟩,x⟩,y⟩,md⟩,_⟩ := ok
  refine ⟨?_,?_,?_,?_,fun i hi => cell sg _ hi,?_⟩
  · intro r hr l hl
    have eq : sigI4.xs + 17*r+l = xsC + 17*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound x (by decide) _ (by omega) hl,words,
      show xsY+512*l+(60+r) = xsY+(512*l+60+r) by omega,x_view q pub hr hl]
  · intro r hr l hl
    have eq : sigI4.ys + 4*r+l = ysC + 4*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound y (by decide) _ (by omega) hl,words,
      show ysY+512*l+(60+r) = ysY+(512*l+60+r) by omega,y_view q pub hr hl]
  · intro l hl
    have h := laneCheck_sound md (by decide) (words q pub) (by decide : 0 < 1) hl
    simpa only [sigI4,sigI,mul_zero,Nat.add_zero,one_mul,words,digest_view q pub hl] using h
  · intro i hi
    rw [cell tr _ hi,words,Placement.view,ite_eq_right (by omega),ite_eq_left (by unfold sigY; omega),
      Nat.add_sub_cancel_left]
  · intro i hi
    rw [cell pb _ hi,words,public_view q pub hi]

end Packed674.Unified.Terminal
