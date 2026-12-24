import PackedIntegration
import PackedCoefficients
import PackedMachine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced

-- Work backwards from the last polynomial. Each ingestion stage may
-- consume the preceding coefficients before the output buffer is reused.
def level (i : Fin 3) (ingest : XIR) : XIR :=
  .seq (DomainLog.scan i.val) (.seq ingest (Decoder.columns i))

def pipeline (ingest : Fin 3 → XIR) (finish : XIR) : XIR :=
  .seq (level 2 (ingest 2)) (.seq (level 1 (ingest 1)) (.seq (level 0 (ingest 0)) finish))

structure SafeStage (p : XIR) : Prop where
  wf : WF p
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length p s

theorem SafeStage.seq {p q : XIR} (hp : SafeStage p) (hq : SafeStage q) :
    SafeStage (.seq p q) := by
  refine ⟨⟨hp.wf,hq.wf⟩,?_⟩
  intro c π L s hπ hL ht hs hz
  rw [boundsOk_seq]
  exact ⟨hp.bounds c π L s hπ hL ht hs hz,
    hq.bounds c π L _ hπ hL ht (inv_sem _ hp.wf hs) (by rw [size_sem]; exact hz)⟩

theorem level_safe (i : Fin 3) {p : XIR} (h : SafeStage p) : SafeStage (level i p) := by
  have a : SafeStage (DomainLog.scan i.val) :=
    ⟨(DomainLog.scan_static _).1,fun c π L s hp _ ht hs _ => DomainLog.scan_bounds c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht _⟩
  obtain ⟨hw,hl,_⟩ := Decoder.columns_static i
  have b : SafeStage (Decoder.columns i) :=
    ⟨hw,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hl s⟩
  exact a.seq (h.seq b)

theorem no_outputs (p : XIR) (t : Nat) (h : hasOut p = false) : outs p t = 0 := by
  induction p <;> simp_all [hasOut,outs]

theorem level_outputs (i : Fin 3) (p : XIR) (t : Nat) (h : hasOut p = false) :
    outs (level i p) t = 0 := by
  apply no_outputs
  simp only [level,hasOut,h,(DomainLog.scan_static i.val).2.1,
    (Decoder.columns_static i).2.2.1,Bool.or_self]

theorem pipeline_resources (ingest : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (ingest 0) + sizeIR (ingest 1) + sizeIR (ingest 2) + sizeIR finish ≤ 754117)
    (hc : ∀ t, cost (ingest 0) t + cost (ingest 1) t + cost (ingest 2) t + cost finish t ≤
      272981392771528 + 7909*t) :
    TerminalOk (pipeline ingest finish) ∧ sizeIR (pipeline ingest finish) ≤ 793000 := by
  have safe : SafeStage (pipeline ingest finish) :=
    (level_safe 2 (hi 2)).seq ((level_safe 1 (hi 1)).seq ((level_safe 0 (hi 0)).seq hf))
  refine ⟨⟨safe.wf,safe.bounds,?_,?_⟩,?_⟩
  · intro t
    have budget := (Recovery.scan_and_decode_budget t).2
    have rem := hc t
    simp only [pipeline,level,cost,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
  · intro t
    simp only [pipeline,outs,level_outputs _ _ _ (ho _),Nat.zero_add]
    exact hout t
  · have budget := (Recovery.scan_and_decode_budget 0).1
    simp only [pipeline,level,sizeIR,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Lvm6.Balanced.DomainLog

-- A present query overwrites its whole group. Its result therefore
-- survives starting a later scan with nonzero scratch memory.
theorem scan_hit (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (l : Layer) (p x : Nat) (hj : p < l.count)
    (hit : (l.point p).runLog L = some x) :
    point (semXIR (extractorInput c π L).toArray (scan l.idx) s).M l.idx p = some x := by
  have hl : l.idx < 3 := by cases l <;> decide
  have hg : p/4 < groups l.idx := by
    cases l <;> simp [Layer.count,groups,Layer.idx] at hj ⊢ <;> omega
  rw [← Layer.extract_point c π L hq ht hp hd l p hj,point_spec c π L hq ht hp hd hl hg] at hit
  unfold point
  rw [scan_sem c π L hq ht hp s hs hz hl hg (by decide : 4 < 5),
    scan_sem c π L hq ht hp s hs hz hl hg (by omega : p%4 < 5),
    fold_lookup _ _ _ _ hd,fold_lookup _ _ _ _ hd]
  cases he : lookup L l.idx (p/4) <;> simp [he,show p%4 ≠ 4 by omega] at hit ⊢
  exact hit

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm.X Lvm6
open scoped NNReal

theorem certificate_of_pipeline (ingest : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (ingest 0) + sizeIR (ingest 1) + sizeIR (ingest 2) + sizeIR finish ≤ 754117)
    (hc : ∀ t, cost (ingest 0) t + cost (ingest 1) t + cost (ingest 2) t + cost finish t ≤
      272981392771528 + 7909*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, TerminalLaw (pot vk))
    (extract : ∀ vk, TerminalExtraction (pipeline ingest finish) (pot vk) vk) :
    CertificateR XB.declared6B (candidate (pipeline ingest finish)) := by
  obtain ⟨ok,size⟩ := pipeline_resources ingest finish hi hf ho hout hz hc
  exact certificate_of_terminal _ ok size pot law extract
end Packed674.Machine
