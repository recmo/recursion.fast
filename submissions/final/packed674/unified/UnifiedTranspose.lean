import UnifiedReads

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 100000
noncomputable section

def Read.weight (c : Nat) (p : List E2) : Read → E2
  | .tap i => eqPt (bitsF (2*i+c) 21) p
  | .const _ => 0
  | .add a b => a.weight c p + b.weight c p

theorem Read.ma (c : Nat) (r : Read) : IsMA 21 (fun p => r.weight c p) := by
  induction r with
  | tap i => exact isMA_eqPt _ 21
  | const _ => exact isMA_const _ 21
  | add a b ha hb => exact ha.add hb

theorem Read.dot {n : Nat} (hn : n = 2^21) (q : Stack) {c : Nat} (hc : c < 2) {r : Read} (hr : r.ok) :
    (∑ i : Fin n, r.weight c (boolPt 21 i) * ofK2 (q i)) + ofK2 (r.limb (fun _ => 0) c) =
      ofK2 (r.limb q c) := by
  induction r with
  | const a => simp only [weight, limb, zero_mul, sum_const_zero, zero_add]
  | add a b ha hb =>
    change a.ok ∧ b.ok at hr
    simp only [weight, limb, add_mul, sum_add_distrib, ofK2, map_add]
    have a1 := ha hr.1
    have b1 := hb hr.2
    unfold ofK2 at a1 b1
    rw [← a1, ← b1]
    ac_rfl
  | tap j =>
    change j < 2^20 at hr
    let a : Fin n := ⟨2*j+c, by omega⟩
    have e (i : Fin n) : eqPt (bitsF (2*j+c) 21) (boolPt 21 i) = if i = a then 1 else 0 := by
      have h := eqPt_boolPt (bitsF (2*j+c) 21) i
      rw [bitsF_length, eqAtF_bitsF_lt (show 2*j+c < 2^21 by omega) (show i.val < 2^21 by omega)] at h
      simpa only [Fin.ext_iff, a] using h
    simp only [weight, limb, e, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [show ofK2 0 = 0 by simp [ofK2], add_zero]

def transpose {n : Nat} (top : Bool) (w : Fin n → E2) (p : List E2) :=
  ∑ i : Fin n, w i * (readAt top (i.val/2)).weight (i.val%2) p

theorem transpose_ma {n : Nat} (top : Bool) (w : Fin n → E2) : IsMA 21 (transpose top w) := by
  have hma_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → List E2 → E2),
      (∀ i ∈ s, IsMA 21 (f i)) → IsMA 21 (fun pt ↦ ∑ i ∈ s, f i pt) := fun s f hf ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using isMA_const (0 : E2) 21
    | insert a s ha ih =>
      have : (fun pt ↦ ∑ i ∈ insert a s, f i pt) = fun pt ↦ f a pt + ∑ i ∈ s, f i pt :=
        funext fun pt ↦ Finset.sum_insert ha
      rw [this]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  unfold transpose
  exact hma_sum _ _ (fun _ _ => (Read.ma _ _).smul _)

theorem transpose_dot {n : Nat} (hn : n = 2^21) (top : Bool) (w : Fin n → E2) (q : Stack) :
    (∑ i : Fin n, transpose top w (boolPt 21 i) * ofK2 (q i)) +
    (∑ i : Fin n, w i * ofK2 (virtualStack top (fun _ => 0) i)) =
    ∑ i : Fin n, w i * ofK2 (virtualStack top q i) := by
  simp only [transpose, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← mul_sum, ← mul_add]
  exact congrArg (w i * ·) (Read.dot hn q (Nat.mod_lt i.val (by decide : 0 < 2))
    (read_ok top (i := i.val/2) (by have := i.isLt; omega)))

end
end Packed674.Unified.Terminal.Placement
