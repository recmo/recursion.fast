import PackedRaggedSum

namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Binding Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
attribute [local irreducible] Finset.univ

def retroUnits (q : ByteArray) : Nat :=
  match classify q with
  | some (_,_,_,_,w) => if w < 31 then 1893 else 0
  | none => 0

structure RetroLaw (retro : Log → Prop) : Prop where
  empty : ¬retro []
  first : ∀ q a, ¬retro [(q,a)]
  step : ∀ {L : Log} {q : ByteArray}, L.length < logCap → ¬FullBad L →
    ¬ragBadTop28 L → ¬ragBadMchg L → ¬retro L → q ∉ L.map Prod.fst →
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤
      ((retroUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256

def bindingCost (retro : Log → Prop) (L : Log) : ℝ≥0 :=
  if ragBadTop28 L ∨ retro L then 1 else PTop (ragMTop L) + ragSumHMchg L

def topUnits (q : ByteArray) : Nat := if ragIsTopMchg q then 1024 else 0
def jointUnits (L : Log) (q : ByteArray) :=
  topUnits q + ragStepDeltaH q + (if L = [] then 0 else retroUnits q)

theorem drift_one (t d : Nat) : drift t d ≤ 1 := by
  unfold drift bytes
  split_ifs <;> decide

theorem jointUnits_le (L : Log) (q : ByteArray) :
    jointUnits L q ≤ (if L = [] then 1026 else 1895) := by
  unfold jointUnits topUnits ragIsTopMchg ragStepDeltaH retroUnits
  cases h : classify q with
  | none => simp
  | some v =>
    obtain ⟨b,t,d,j,w⟩ := v
    have d₁ := drift_one t d
    have d₂ := drift_one t (d+1)
    simp only [show mchgTopBytes = 31 by decide,decide_eq_true_eq]
    split_ifs <;> omega

theorem jointUnits_none (L : Log) {q : ByteArray} (h : classify q = none) :
    jointUnits L q = 0 := by
  simp [jointUnits,topUnits,ragIsTopMchg,ragStepDeltaH,retroUnits,h]

end
end Packed674.Machine
