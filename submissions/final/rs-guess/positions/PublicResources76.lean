import Machine76
import PublicPipeline76
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped NNReal Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
theorem public_level_safe (i : Fin 3) {p : XIR} (h : SafeStage p) : SafeStage (public_level i p) := by
  have a : SafeStage (PublicScan.scan i.val) :=
    ⟨(PublicScan.scan_static _).1,fun c π L s hp _ ht hs _ => PublicScan.scan_bounds c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht _⟩
  obtain ⟨hw,hl,_⟩ := Decoder.columns_static i
  have b : SafeStage (Decoder.columns i) :=
    ⟨hw,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hl s⟩
  exact a.seq (h.seq b)

theorem public_level_outputs (i : Fin 3) (p : XIR) (t : Nat) (h : hasOut p = false) :
    outs (public_level i p) t = 0 := by
  apply no_outputs
  simp only [public_level,hasOut,h,(PublicScan.scan_static i.val).2.1,
    (Decoder.columns_static i).2.2.1,Bool.or_self]

theorem public_pipeline_resources (public_ingest : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (public_ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (public_ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (public_ingest 0) + sizeIR (public_ingest 1) + sizeIR (public_ingest 2) + sizeIR finish ≤ 754117)
    (hc : ∀ t, cost (public_ingest 0) t + cost (public_ingest 1) t + cost (public_ingest 2) t + cost finish t ≤
      272981392771528 + 9909*t) :
    PublicMachine.TerminalOk76 (public_pipeline public_ingest finish) ∧ sizeIR (public_pipeline public_ingest finish) ≤ 793000 := by
  have safe : SafeStage (public_pipeline public_ingest finish) :=
    (public_level_safe 2 (hi 2)).seq ((public_level_safe 1 (hi 1)).seq ((public_level_safe 0 (hi 0)).seq hf))
  refine ⟨⟨safe.wf,safe.bounds,?_,?_⟩,?_⟩
  · intro t
    have budget := (public_scan_and_decode_budget t).2
    have rem := hc t
    simp only [public_pipeline,public_level,cost,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
  · intro t
    simp only [public_pipeline,outs,public_level_outputs _ _ _ (ho _),Nat.zero_add]
    exact hout t
  · have budget := (public_scan_and_decode_budget 0).1
    simp only [public_pipeline,public_level,sizeIR,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
def public_indexed (loadRows : Fin 3 → XIR) (finish : XIR) : XIR :=
  public_pipeline (indexedIngest loadRows) finish

theorem public_indexed_resources (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 2309*t) :
    PublicMachine.TerminalOk76 (public_indexed loadRows finish) ∧ sizeIR (public_indexed loadRows finish) ≤ 793000 := by
  refine public_pipeline_resources (indexedIngest loadRows) finish ?_ hf ?_ hout ?_ ?_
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
theorem public_probe_resources (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 616408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 238000000000000 + 2309*t) :
    PublicMachine.TerminalOk76 (public_indexed (public_ingest setup) finish) ∧ sizeIR (public_indexed (public_ingest setup) finish) ≤ 793000 := by
  have h (k : Fin 3) := public_ingest_static setup k (hs k) (ho k)
  refine public_indexed_resources _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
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
    norm_num [Opening76Domain.domainSize,Rows.quota,Recovery.quota,terms,Recovery.degree] at a b c
    omega


end Packed674.Machine
