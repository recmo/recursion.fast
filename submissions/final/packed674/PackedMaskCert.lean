import PackedMaskJoint

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open Lvm6.Balanced.PackedTable
open scoped NNReal Classical
set_option maxRecDepth 6000

theorem indexed_resources (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 309*t) :
    TerminalOk (indexed loadRows finish) ∧ sizeIR (indexed loadRows finish) ≤ 793000 := by
  refine pipeline_resources (indexedIngest loadRows) finish ?_ hf ?_ hout ?_ ?_
  · intro i
    unfold indexedIngest
    split
    · exact index_safe.seq (hi i)
    · exact hi i
  · intro i
    unfold indexedIngest
    split <;> simp only [hasOut,(index_static 0).2.1,ho,Bool.or_self]
  · have := (index_static 0).1
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (index_static t).2.2
    have h := hc t
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega
theorem probe_resources (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 261314572558788 + 309*t) :
    TerminalOk (indexed (ingest setup) finish) ∧ sizeIR (indexed (ingest setup) finish) ≤ 793000 := by
  have h (k : Fin 3) := ingest_static setup k (hs k) (ho k)
  refine indexed_resources _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    have c := (h 2).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    have c := (h 2).2.2.2 t
    specialize hc t
    norm_num [domainSize,Rows.quota,Recovery.quota,terms,Recovery.degree] at a b c
    omega

theorem certificate_of_masks (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 261314572558788 + 309*t)
    (off : Log → Prop)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (p : Digest → Plans) (sep : ∀ vk u i, Future.Separate (p vk u i))
    (recover : ∀ vk, MaskRecovery off (indexed (ingest setup) finish) (p vk) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) := by
  obtain ⟨ok,size⟩ := probe_resources setup finish hs ho hf hout hz hc
  exact certificate_of_ks _ ok size fun vk =>
    mask_ks (load_budget small) _ vk (Plans.law (p vk) (sep vk)) (recover vk).extract

end Packed674.Machine
