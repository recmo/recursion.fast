import PackedExtTarget
import PackedExtTransfer

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Basis Transfer

def lowCount (l : Fin 3) : Nat := if l = 2 then 0 else dim l
def highCount (l : Fin 3) : Nat := if l = 2 then 132 else 4
def supplied (l : Fin 3) := lowCount l + highCount l
def highBase (l : Fin 3) := 2^33+2^30+512*l.val

def highLayout (l : Fin 3) : Layout :=
  ⟨highBase l,lowBase+2*lowCount l,1,1,2*highCount l,false⟩

theorem highFits (l : Fin 3) : Fits (highLayout l) := by
  constructor <;> fin_cases l <;> decide

-- Adaptation of #901's padded additive-basis transform. Two trailing
-- coefficients of the widest degree bound are identically zero.
def padInput (l : Fin 3) : XIR :=
  Zero.clearTarget (lowBase+2*supplied l) (2*(2^stages l-supplied l))

theorem padInput_static (l : Fin 3) :
    WF (padInput l) ∧ NoLoopT (padInput l) ∧ hasOut (padInput l) = false ∧
    sizeIR (padInput l) = 24 ∧ (∀ t, cost (padInput l) t = 14+18*(2^stages l-supplied l)) ∧
    ∀ z, 35 < z → ¬ Writes (padInput l) z := by
  have hb : 2*(2^stages l-supplied l) < 2^64 := by fin_cases l <;> decide
  simpa only [padInput,← Nat.mul_assoc] using Zero.clearTarget_static (lowBase+2*supplied l) _ hb

theorem padInput_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (a : Nat → E2)
    (h : ∀ i < supplied l, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (padInput l) s
    Inv t.M ∧ (∀ i < 2^stages l, rdE2 t.M (lowBase+2*i) = pad (supplied l) a i) ∧
    (∀ z, regs ≤ z → (z < lowBase ∨ lowBase+2*2^stages l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  have hl : regs ≤ lowBase := by decide
  have hb : lowBase+2*2^stages l ≤ XB.mem6B := by fin_cases l <;> decide
  have ht : supplied l ≤ 2^stages l := by fin_cases l <;> decide
  have he := Zero.clearTarget_words (lowBase+2*supplied l) (2*(2^stages l-supplied l))
    (by omega) (by omega) I s hs hz
  have hr : 209 < regs := by decide
  refine ⟨he.inv,?_,fun z hz' ho => he.keep z (by omega) (by omega),
    he.keep 209 (by decide) (.inl (by omega))⟩
  intro i hi
  unfold pad
  split
  · rename_i hlt
    exact (rdE2_of_frame (he.keep _ (by omega) (.inl (by omega)))
      (he.keep _ (by omega) (.inl (by omega)))).trans (h i hlt)
  · rename_i hge
    have zero (k : Nat) (hk : k < 2) :
        rd (semXIR I (padInput l) s).M (lowBase+2*i+k) = 0 := by
      rw [show lowBase+2*i+k = lowBase+2*supplied l+(2*(i-supplied l)+k) by omega]
      exact he.written _ (by omega)
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [zero 1 (by decide),show rd (semXIR I (padInput l) s).M (lowBase+2*i) = 0
      from zero 0 (by decide)]
    rfl

end
end Packed674.Machine
