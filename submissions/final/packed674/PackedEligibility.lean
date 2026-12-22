import PackedJudge

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped NNReal
set_option maxRecDepth 5000
set_option maxHeartbeats 160000

-- Keep the logical coordinate until the path search no longer needs
-- its cutoff register. Reject a missing coordinate or missing path.
def flags : XIR := .blk [.op .eq 208 192 cOne,.op .and 208 208 crOk,.op .or 186 187 187]
def judge (k : Fin 3) : XIR := .seq (Rows.pull 32) (checkRow k)
def eligible (k : Fin 3) : XIR := .seq flags (.ite 208 (judge k) (.blk []))
def probe (k : Fin 3) : XIR := .seq (probePrefix k) (eligible k)

theorem pull_frame (n : Nat) (hn : n ≤ 32) (z : Nat) (hz : 184 ≤ z) :
    ¬ Writes (Rows.pull n) z := by
  induction n with
  | zero => simp [Rows.pull,Writes]
  | succ n ih =>
    simp [Rows.pull,Writes,Prim.dst,ih (by omega)]
    omega

theorem judge_static (k : Fin 3) (t : Nat) :
    WF (judge k) ∧ NoLoopT (judge k) ∧ hasOut (judge k) = false ∧
    sizeIR (judge k) ≤ 2400 ∧ cost (judge k) t ≤ 2400 + 44*terms k ∧
    ∀ z ∈ [cursor,196,209,187,crP], ¬ Writes (judge k) z := by
  obtain ⟨⟨w,_,n,o,_,p⟩,s,c⟩ := Rows.pull_static 32 (by decide)
  obtain ⟨⟨wf,nl,ho,_,_⟩,nw⟩ := check_static k
  obtain ⟨ts,tc⟩ := tree_cost k (rounds k) 0 16 t
  obtain ⟨_,es,ec,_⟩ := eval_static k
  have ht := ec t
  have hu := c t
  change sizeIR (RowFold.program k) + 137 = 2240 at ts
  change cost (RowFold.program k) t + 137 = 2240 at tc
  refine ⟨⟨w,wf⟩,⟨n,nl⟩,?_,?_,?_,?_⟩
  · simp [judge,hasOut,o,ho]
  · simp [judge,checkRow,compareBoth,sizeIR,blkSteps,es,s]; omega
  · simp [judge,checkRow,compareBoth,cost,blkSteps,ht,hu]; omega
  · intro z hz
    refine not_or.mpr ⟨?_,nw z ?_ ?_ ?_⟩
    · by_cases eq : z = crP
      · exact eq.symm ▸ p
      · apply pull_frame _ (by decide)
        simp [cursor] at hz
        omega
    all_goals simp [cursor,crP] at hz; omega

theorem eligible_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (eligible k) ∧ sizeIR (eligible k) ≤ 2420 ∧
    cost (eligible k) t ≤ 2420 + 44*terms k ∧
    ∀ z ∈ [209,187,crP], ¬ Writes (eligible k) z := by
  obtain ⟨w,n,o,s,c,f⟩ := judge_static k t
  have g (z : Nat) (hz : z ∈ [cursor,196,209,187,crP]) : ¬ Writes (eligible k) z := by
    simp [eligible,flags,Writes,Prim.dst,f z hz]
    simp [cursor,crP] at hz
    omega
  refine ⟨⟨?_,?_,?_,g _ (by simp),g _ (by simp)⟩,?_,?_,?_⟩
  · simp [eligible,flags,WF,Prim.dst,w]
  · simp [eligible,flags,NoLoopT,n]
  · simp [eligible,flags,hasOut,o]
  · simp [eligible,flags,sizeIR,blkSteps]; omega
  · simp [eligible,flags,cost,blkSteps]; omega
  · intro z hz; exact g z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))

theorem probe_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (probe k) ∧ sizeIR (probe k) ≤ 22951 ∧ cost (probe k) t ≤ 187451 + 44*terms k := by
  obtain ⟨⟨w,n,o,c,a⟩,_,_,sz,ct⟩ := prefix_static k t
  obtain ⟨⟨w',n',o',c',a'⟩,sz',ct',_⟩ := eligible_static k t
  exact ⟨⟨⟨w,w'⟩,⟨n,n'⟩,by simp [probe,hasOut,o,o'],not_or.mpr ⟨c,c'⟩,not_or.mpr ⟨a,a'⟩⟩,
    by simp only [probe,sizeIR]; omega,by simp only [probe,cost]; omega⟩

-- Preprocessing runs once per layer, after the domain scan and before
-- the position loop. It can read the previously recovered polynomial.
def ingest (setup : Fin 3 → XIR) (k : Fin 3) : XIR := .seq (setup k) (load probe restore k)

theorem ingest_static (setup : Fin 3 → XIR) (k : Fin 3)
    (hs : SafeStage (setup k)) (ho : hasOut (setup k) = false) :
    SafeStage (ingest setup k) ∧ hasOut (ingest setup k) = false ∧
    sizeIR (ingest setup k) ≤ sizeIR (setup k) + 43628 ∧
    ∀ t, cost (ingest setup k) t ≤ cost (setup k) t + (78 +
      domainSize k * (187503 + 44*terms k + 10*Rows.quota k) + Rows.quota k*185215) := by
  obtain ⟨sr,orr,szr,cr⟩ := restore_static k
  obtain ⟨hp,szp,_⟩ := probe_static k 0
  obtain ⟨hw,oh,sz,ct⟩ := load_static probe restore k hp sr orr
  refine ⟨hs.seq hw,by simp [ingest,hasOut,ho,oh],?_,?_⟩
  · simp only [ingest,sizeIR]; omega
  · intro t
    have hc := ct t
    unfold work at hc
    have ht := Nat.mul_le_mul_left (domainSize k) (probe_static k t).2.2
    have hr := cr t
    simp only [ingest,cost]
    rw [show 187503 + 44*terms k + 10*Rows.quota k =
      (187451 + 44*terms k) + (52 + 10*Rows.quota k) by omega,Nat.mul_add (domainSize k) (187451 + _)]
    omega

theorem certificate_of_probe (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 261314572558788 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, RemainingLaw PackedTable.risk (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed (ingest setup) finish)
      (withDomain PackedTable.risk (pot vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) := by
  have h (k : Fin 3) := ingest_static setup k (hs k) (ho k)
  refine certificate_with_domain _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_ pot law extract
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

end Packed674.Machine
