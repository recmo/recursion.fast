import PackedBEEPPoints
import PackedBEEPFastEval
import PackedBEEPSplit
import PackedExtHigh

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def highE (p : Array FE2) (i : Nat) := p[i]!.toE2

theorem polynomial_eq (l : Fin 3) (lo hi : Nat → E2) :
    polynomial l lo hi = Basis.message (supplied l) (messageInput l lo hi) :=
  Basis.message_pad (by fin_cases l <;> decide) _

theorem polynomial_last (lo : Nat → E2) (p : Array FE2) :
    polynomial 2 lo (highE p) = BEEP.terminalPoly p := by
  rw [polynomial_eq]
  have h : messageInput 2 lo (highE p) = highE p := by
    funext i
    simp [messageInput,lowCount]
  rw [h]
  rfl

theorem polynomial_early (l : Fin 3) (hn : l ≠ 2) (lo : Nat → E2) (p : Array FE2) (z : FE2) :
    (polynomial l lo (highE p)).eval z.toE2 =
      (Basis.message (2^Basis.bits l) lo).eval z.toE2 +
        (overflow (factors z) (Basis.bits l) p).toE2 := by
  rw [polynomial_eq,show supplied l = 2^Basis.bits l+4 by simp [supplied,highCount,lowCount,hn,Basis.dim]]
  refine BEEP.split_at _ _ _ _ (by fin_cases l <;> decide) (by fin_cases l <;> decide) _ ?_ ?_
  · intro i hi
    simp [messageInput,lowCount,hn,Basis.dim,hi]
  · intro i hi
    simp [messageInput,lowCount,hn,Basis.dim,highE]

theorem sampled_last {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : Position 2 → Word) (lo : Nat → E2)
    (consistent : ∀ j : Position 2, ∀ z, ((tree 2).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Wire.Evidence (tree 2) root L cs poly ps u rows out) (hp : poly.size = 132) :
    ∀ j : Position 2, j.val ∈ ps → ∃ row,
      (tree 2).Opened root L j.val row ∧ RowFold.result (x j) cs row =
        (polynomial 2 lo (highE poly)).eval (embed (x j)) := by
  rw [polynomial_last]
  exact sampled x _ consistent ev (fun h => False.elim (h rfl)) (fun _ z => BEEP.eval132_spec z poly hp)

theorem early_clear (k : Fin 3) (hk : k ≠ 2) (lo : Nat → E2) (p : Array FE2)
    (ss rows : Array Sample)
    (clear : ∀ s ∈ (ss ++ rows).toList, s.target.toE2 + (overflow (factors s.z) (Basis.bits k) p).toE2 =
      (Basis.message (2^Basis.bits k) lo).eval s.z.toE2) :
    Adaptive.passes ss.toList (m := 0) (fun _ => polynomial k lo (highE p)) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (polynomial k lo (highE p)).eval s.z.toE2 := by
  have hold (s : Sample) (hs : s ∈ (ss ++ rows).toList) :
      s.target.toE2 = (polynomial k lo (highE p)).eval s.z.toE2 := by
    rw [polynomial_early k hk,← clear s hs,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact ⟨fun s hs => (hold s (by simp [hs])).symm,fun s hs => hold s (by simp [hs])⟩

end
end Packed674.Machine
