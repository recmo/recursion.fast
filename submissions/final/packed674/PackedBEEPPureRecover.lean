import PackedBEEPPureQuota

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {v : Wire.State}
    {x : Position k → Word} {P : E2[X]} {req : BEEP.Request} {W : BEEP.Weight}

theorem positions_bound {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2} {ps : List Nat}
    {u : Wire.Cursor} {rows out : Array Sample} (ev : Wire.Evidence (tree k) root L cs poly ps u rows out) :
    ∀ i ∈ ps, i < domainSize k := by
  induction ev with
  | done => simp
  | @step p ps _ _ _ _ row _ _ _ op _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · exact lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)
    · exact ih _ hm

theorem pure_candidate (settled : BEEP.Settled L k v b W P req)
    (deg : P.natDegree ≤ Recovery.degree k) (clean : ¬FullBad L)
    (hr : ¬ Repeats 16 x) (large : agreement k+21 ≤ (sites k pre v.1.1 x b.challenges P).card)
    {p : Future.Plan} (live : (Future.book p L).failed = false)
    (scheduled : BEEP.JointAssigned x (pureData k pre v.1.1) L p
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs ∅) b) :
    let T := BEEP.select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (Recovery.degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  let data := pureData k pre v.1.1
  let S := sites k pre v.1.1 x b.challenges P
  let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs ∅
  have enough := Charts.folded_agreement x hr ∅ S large data b.challenges rfl P (sites_pure (b := b))
  have hd : DegLE (Recovery.degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  have good := BEEP.good x A b settled.observed clean live (scheduled.assigned _ _)
    (initial_safe _ _ _ _ _ _ _ (by simp [Charts.choices])) _ hd settled.holds
    (settled.endpoint x A rfl rfl) enough
  let B := fun T => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs T
  have lift := four_lift (Charts.domain x) (Charts.rows x data ∅) (Recovery.degree k) B (BEEP.floor k) b.challenges
  obtain ⟨T,ht,_,hb⟩ := lift (fun _ => P) ∅ 0 hd (by simp) good
  have cand := not_not.mp hb
  have eq := BEEP.select_eq x data settled ht cand clean live
    (lanesWord (Charts.rows x data ∅)) scheduled.1
  subst T
  exact ⟨ht,cand⟩

theorem pure_recover_settled (settled : BEEP.Settled L k v b W P req)
    (deg : P.natDegree ≤ Recovery.degree k) (clean : ¬FullBad L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x)
    (extra : Finset Nat) (small : extra.card ≤ Future.slack (tree k))
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    (live : ∀ i, (Future.book (plan i) L).failed = false)
    (assigned : ∀ log a tail, L = (log ++ [(req.query,a)]) ++ tail →
      log ≠ [] ∧ (plan ix).issue log req.query = Future.test (tree k)
        ((sites k pre v.1.1 x b.challenges P).image Fin.val ∪ extra))
    (early : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
      {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
        (tree k).Opened v.1.1 L j.val row → (tree k).prefixRow pre v.1.1 j.val = some row)
    (each : ∀ R ∈ Charts.choices x, ∃ i : Fin m,
      BEEP.JointAssigned x (pureData k pre v.1.1) L (plan i)
        (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let T := BEEP.select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (Recovery.degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  obtain ⟨poly,ps,last,u,out,anchor,hd,len,ev,sampled⟩ := settled.draws
  obtain ⟨i,scheduled⟩ := each ∅ (by simp [Charts.choices])
  have large := pure_quota (b := b) clean (live ix) extra small hd assigned (sampled x consistent)
    (positions_bound ev) (early anchor hd len ev)
  exact pure_candidate settled deg clean hr large (live i) scheduled

end
end Packed674.Machine
