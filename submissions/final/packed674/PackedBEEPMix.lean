import PackedBEEPBatch
import PackedBEEPTerm

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Polynomial Finset
open Machine Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

abbrev MixState := FE2 × Array Term × FE2

def mixStep (bits : Nat) (r : FE2) (tail : Array FE2) (st : MixState) (s : Sample) : MixState :=
  (st.1 + st.2.2 * (s.target + overflow (factors s.z) bits tail),
    st.2.1.push ⟨s.z, st.2.2, bits-7⟩, st.2.2*r)

def mix (bits : Nat) (r : FE2) (tail : Array FE2) (t : FE2) (terms : Array Term)
    (ss : List Sample) : MixState :=
  ss.foldl (mixStep bits r tail) (t,terms,r)

def valueTerm (bits : Nat) (tail : Array FE2) (s : Sample) : E2 :=
  s.target.toE2 + (overflow (factors s.z) bits tail).toE2

def termSum (F : FE2 → Nat → E2) (ts : Array Term) :=
  (ts.toList.map fun t => t.scale.toE2 * F t.z t.skip).sum

theorem mix_read (bits : Nat) (r : FE2) (tail : Array FE2) (ss : List Sample)
    (st : MixState) (F : FE2 → Nat → E2) :
    let out := ss.foldl (mixStep bits r tail) st
    out.1.toE2 = st.1.toE2 + st.2.2.toE2 * (batchPoly (valueTerm bits tail) ss).eval r.toE2 ∧
    termSum F out.2.1 = termSum F st.2.1 +
      st.2.2.toE2 * (batchPoly (fun s => F s.z (bits-7)) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons]
    obtain ⟨v,w⟩ := ih (mixStep bits r tail st s)
    dsimp only
    rw [v,w]
    simp only [mixStep,valueTerm,batchPoly,termSum,Array.toList_push,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_singleton,FE2.toE2_add,FE2.fe2_mul_eq,eval_add,eval_C,eval_mul,eval_X]
    constructor <;> ring

theorem unbatch (k : Fin 3) (hk : k ≠ 2) (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Sample) (lo : Nat → E2) (x : E2)
    (safe : (fun _ => r.toE2) ∉ switchEvent (x-t.toE2) (polynomial k lo (highE tail)) (ss++rows).toList)
    (eq : (batchWith x (fun s => (Basis.message (2^Basis.bits k) lo).eval s.z.toE2) (ss++rows).toList).eval r.toE2 =
      (mix (Basis.bits k) r tail t terms (ss++rows).toList).1.toE2) :
    x = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => polynomial k lo (highE tail)) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (polynomial k lo (highE tail)).eval s.z.toE2 := by
  have v := (mix_read (Basis.bits k) r tail (ss++rows).toList (t,terms,r) (fun _ _ => 0)).1
  have he : (mix (Basis.bits k) r tail t terms (ss++rows).toList).1.toE2 =
      (batchWith t.toE2 (valueTerm (Basis.bits k) tail) (ss++rows).toList).eval r.toE2 := by
    simpa only [mix,batchWith,eval_add,eval_C,eval_mul,eval_X] using v
  rw [he] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← eval_sub,← batch_sub] at zero
  have ee : (fun s : Sample => (Basis.message (2^Basis.bits k) lo).eval s.z.toE2 -
      valueTerm (Basis.bits k) tail s) =
      fun s => (polynomial k lo (highE tail)).eval s.z.toE2 - s.target.toE2 := by
    funext s
    rw [polynomial_early k hk,valueTerm]
    simp only [CharTwo.sub_eq_add]
    ring
  rw [ee] at zero
  obtain ⟨hx,h⟩ := switch_clear safe zero
  refine ⟨sub_eq_zero.mp hx,fun s hs => (h s (by simp [hs])).symm,fun s hs => h s (by simp [hs])⟩

end
end Packed674.BEEP
