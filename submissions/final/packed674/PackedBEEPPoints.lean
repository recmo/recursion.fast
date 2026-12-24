import PackedBEEPSampled
import PackedBEEPRestore

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

theorem sampled {k : Fin 3} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : Position k → Word) (P : E2[X])
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Wire.Evidence (tree k) root L cs poly ps u rows out)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (last : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)) := by
  intro j hj
  obtain ⟨z,row,c,c',pt,read,opened,mem⟩ := evidence_at ev _ hj
  refine ⟨row,opened,?_⟩
  have hz : (⟨z.toUInt64⟩ : FK) = RowFold.pointK (x j) := by
    rw [consistent j z pt]
    simp [RowFold.pointK,Nat.toUInt64]
  by_cases h : tree k = .last
  · rw [h] at read
    obtain ⟨wire,rest⟩ := read_last read
    rw [hz] at rest
    exact (BEEP.restore_eq rest).trans (last h _)
  · let ptK := RowFold.pointK (x j)
    let s := Sample.mk (FE2.ofK ptK) [] (foldRow ptK cs (Array.ofFn fun i : Fin 16 => readE row (16*i.val)))
    have eq := early h s (mem s (by simp [Wire.collect,h,hz,s,ptK]))
    change RowFold.result (x j) cs row = P.eval (FE2.ofK ptK).toE2 at eq
    rw [FE2.toE2_ofK] at eq
    exact eq

end
end Packed674.Machine
