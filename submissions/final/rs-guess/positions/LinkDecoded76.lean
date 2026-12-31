import Decoded76
import DynamicMatrix76Rows

namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

def emitted (z : Idx → E2) (ts : Array Bridge.Term) :=
  (ts.toList.map fun t => t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum

theorem emit_word (z : Idx → E2) (ts : Array Bridge.Term) (n : Nat) (w : FE2) :
    emitted z (emitWord ts n w) = emitted z ts + w.toE2 * ofK2 (stack z n) := by
  simp only [emitted,emitWord,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_singleton,FE2.fe2_mul_eq,FE2.toE2_ofK,FK_x_toBF64,
    stack,unpackStack32,ofK2,map_add,map_mul,mul_add,mul_assoc,add_assoc]
  rfl

theorem emit_pair (z : Idx → E2) (ts : Array Bridge.Term) (n : Nat) (w : FE2) :
    emitted z (emitPair ts n w) =
      emitted z ts + w.toE2 * pairAt (stack z) n := by
  rw [emitPair,emit_word,emit_word,FE2.fe2_mul_eq,pairAt,mul_add,mul_assoc,add_assoc]
  rfl

theorem moved_pair (z : Idx → E2) (ts : Array Bridge.Term) (a : Nat) (w : FE2)
    (lo : accStart ≤ a) :
    emitted z (emitPair ts (moved76 a) w) =
      emitted z ts + w.toE2 * pairAt (stack z ∘ moved76) a := by
  have next : moved76 (a+1) = moved76 a + 1 := by unfold moved76; omega
  rw [emit_pair]
  simp only [pairAt,Compact.Matrix.embed,Function.comp_apply,next]

def oldLayout (z : Nat → K) (a : Nat) := z (base76 + (a - accStart))

theorem original_pair (z : Nat → K) (a : Nat) (lo : accStart ≤ a) :
    pairAt (oldLayout z) a = pairAt z (base76 + (a - accStart)) := by
  have next : base76 + (a + 1 - accStart) = base76 + (a - accStart) + 1 := by omega
  simp only [pairAt,Compact.Matrix.embed,oldLayout,next]

theorem original_products (z : Nat → K)
    (sat : ∀ r ∈ physical, satisfied z (DynamicMatrix.translate r)) :
    ∀ r ∈ physical, satisfied (oldLayout z) r := by
  intro r hr
  have insideRow := List.all_eq_true.mp physical_check.2 r hr
  simp [inside] at insideRow
  rw [satisfied,original_pair _ _ (by omega),original_pair _ _ (by omega),
    original_pair _ _ (by omega)]
  exact sat r hr

open Algebra in
theorem translated_group (z : Nat → K)
    (sat : ∀ r ∈ physical, satisfied z (DynamicMatrix.translate r))
    (b : Columns14.Internal.Block) (hb : b ∈ blocks.toList) (xs : List Coord) (hx : xs.length = b.width)
    (inputs : ∀ i, i < xs.length → pairAt (oldLayout z) (accStart+2*(b.offset+i)) =
      ((xs[i]?).getD (0,0,0)).2.2) :
    ((Algebra.coefficients xs).zipWith (· * ·)
      ((List.range b.addr.size).map (readCell (pairAt (oldLayout z)) b))).sum = groupEval xs := by
  apply read_group _ _ hb _ hx inputs
  intro i _ hi ne
  have prod := original_products z sat (rowOf b i) (physical_contains b hb i hi ne)
  exact prod

end
end Trial.Entry.Capture
