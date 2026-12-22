import PackedBEEPGridMass
import PackedBEEPGridSpec

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    (h : List Ev) (n : Nat)

def window : Finset (Draw (n+1)) :=
  if P.Reach initial h ∧ S.V initial h ≤ Params17BS.εIB_enn then
    phaseDraw (phaseFails S h (n+1)) else ∅

theorem window_rate : density (window S h n) ≤ ε4_nn := by
  unfold window
  split
  next ok =>
    apply ENNReal.coe_le_coe.mp
    rw [phase_density_ennreal]
    exact (phase_mass S _ _ ok.1).trans (ok.2.trans_eq Params17BS.εIB_coe.symm)
  next => simp [density]

def sampleTest : Test where
  run := vector (window S h n)
  away := fun a => follow_away _ a
  cost := by
    intro L q quiet
    apply Issued.bounded quiet
    apply le_of_mul_le_mul_right _ (show (0:ℝ≥0) < (2^256)^n by positivity)
    rw [vector_mass]
    have rate := window_rate S h n
    rw [density,Fintype.card_fun,Fintype.card_fin,fintype_card_digest,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ',div_le_iff₀ (by positivity)] at rate
    rwa [mul_assoc]

end
end Packed674.BEEP.Grid
