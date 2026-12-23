import TerminalBatch

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (valAtJoint valsGenJoint)
open private Lvm6.Inner4Ary.foldN_split_top from Lvm6Inner4Q
open private Lvm6.Inner4Ary.foldN_shift_base from Lvm6Inner4Q
open private Lvm6.Inner4Ary.Node.ev2_laneCN from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.vals4KStd_eq_foldN from Lvm6Inner4Node

private theorem prefix_fold (x : E2) (j : ℕ) (rs : List (Lvm6.Whir.Rnd E2)) (f g : ℕ → E2)
    (eq : ∀ i < 2 ^ j, f i = g i) : foldN x j rs f 0 = foldN x j rs g 0 := by
  induction j generalizing rs f g with
  | zero => exact eq 0 (by decide)
  | succ j ih =>
    rw [foldN,foldN]
    apply ih
    intro i hi
    rw [pow_succ] at eq
    rw [eq _ (by omega),eq _ (by omega)]

/-- The extra high variable is the eighth fold. The reversed row
    contains 96 tree limbs followed by 98 node limbs. -/
theorem joint_fold (x : E2) (rs : List (Lvm6.Whir.Rnd E2)) (row : List K) :
    foldN x 8 rs (Unified.lane row) 0 =
      (((rs.drop 7).headD default).β * x + ((rs.drop 7).headD default).α) *
        foldN x 7 rs (lane4KContig 98 (row.drop 96)) 0 +
      foldN x 7 rs (lane4KTree96 (row.take 96)) 0 := by
  have lo : foldN x 7 rs (Unified.lane row) 0 =
      foldN x 7 rs (lane4KContig 98 (row.drop 96)) 0 := by
    apply prefix_fold
    intro i hi
    exact ite_eq_left hi
  have hi : foldN x 7 rs (Unified.lane row) (1+0) =
      foldN x 7 rs (lane4KTree96 (row.take 96)) 0 := by
    rw [← Lvm6.Inner4Ary.foldN_shift_base x 7 rs (Unified.lane row) 1 0]
    apply prefix_fold
    intro i _
    simp [Unified.lane]
  rw [Lvm6.Inner4Ary.foldN_split_top x 7 rs (Unified.lane row) 0,hi,lo,add_comm]
  rw [add_comm ((rs.drop 7).headD default).α]

private theorem low_lane {M : Mem} {zk : Cell} (hzk : kv M zk = 0)
    (r : List (Option ℕ)) (n : ℕ) (hn : n < 98) :
    ev2 M (laneCN 194 zk r n) = lane4KContig 98 ((r.map (lw M)).drop 96) n := by
  rw [Lvm6.Inner4Ary.Node.ev2_laneCN hzk,lane4KContig,ite_eq_left hn,
    List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_drop,
    show 96 + (98-1-n) = 194-1-n by omega]

private theorem upper_lane {M : Mem} {zk : Cell} (hzk : kv M zk = 0)
    (r : List (Option ℕ)) (n : ℕ) :
    ev2 M (laneCN 96 zk r n) = algebraMap K E2 (((r.map (lw M)).take 96).getD (95 - n) 0) := by
  rw [Lvm6.Inner4Ary.Node.ev2_laneCN hzk,List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega)]
theorem hs_valAtJoint {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (κ : ℕ) (hk : ConstsOK M z (max (κ + 1) 8) k)
    {rc : List RndC} {rs : List (Lvm6.Whir.Rnd E2)} (hrep : RndsRep M rc rs)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Hs c M (valAtJoint z one k κ rc hi pc r) fun o =>
      (ev2 M o.1, o.2.map (ev2 M)) =
        (foldN (algebraMap K E2 (kv M pc)) 8 rs (Unified.lane (r.map (lw M))) 0 -
            (Lvm6.Whir.highF κ 8 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M pc)),
         (List.range (max (κ + 1) 8)).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) 8 - 1) ≤ max (κ + 1) 8 := by omega
  unfold valAtJoint
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi' => (hk i hi').1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws =>
    hs_bind (hs2_mapB _ (fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _
      fun i hi' => hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi')).2 (by
        have := List.mem_range.mp hi'; rw [hws i (by omega), zero_add])) fun nws hnws => ?_
  have hn : ∀ i < max (κ + 1) 8, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi' => by
    rw [ev2_getDz hnws hz, Lvm6.QC.getD_range_map _ _ hi']
  refine hs_bind (hs2_mapB _ (fun s => algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _
      fun s hs' => hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs') (le_max_right _ _)))
    fun novs hnovs => hs_bind (hs2_dot z _) fun d hd => hs_bind (hs2_mul _ d z) fun hv hhv =>
    hs_bind (hs_foldG98 hz _ rc rs hrep _ (lane4KContig 98 ((r.map (lw M)).drop 96))
      (fun n hn' => by rw [Lvm6.QC.getD_range_map _ _ hn',low_lane hzk _ _ hn'])
      (fun n hn' => by simp [lane4KContig,show ¬ n < 98 by omega])) fun lo hlo =>
    hs_bind (hs_foldGTree96 hz _ rc rs hrep _ (lane4KTree96 ((r.map (lw M)).take 96))
      (fun n hn' => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : n < 96), upper_lane hzk]
        simp [lane4KTree96, leaf4LaneIdx, hn'])
      (fun q hq t ht => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : 64 + 8 * q + t < 96), upper_lane hzk]
        have h1 : ¬ (64 + 16 * q + t < 64) := by omega
        have h2 : 64 + 16 * q + t < 128 := by omega
        have hdiv : (64 + 16 * q + t - 64) / 16 = q := by omega
        have hmod : (64 + 16 * q + t - 64) % 16 = t := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hdiv, hmod, ht])
      (fun q hq t ht => by
        have h1 : ¬ (64 + 16 * q + 8 + t < 64) := by omega
        have h2 : 64 + 16 * q + 8 + t < 128 := by omega
        have hmod : ¬ ((64 + 16 * q + 8 + t - 64) % 16 < 8) := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hmod]))
    fun upper hu => hs_bind (hs2_mul _ _ _) fun cc hcc =>
    hs_bind (hs2_mul cc lo upper) fun fv hfv => hs_bind (hs2_add fv hv) fun o ho => hs_pure ?_
  obtain ⟨ha,hb,_⟩ := rnds_head hz (rnds_drop hrep 7)
  have hL : ((List.range 8).map fun s => (hi.getD s z, novs.getD s z)).map
      (fun e => ev2 M e.1 * ev2 M e.2) = (List.range 8).map fun s =>
        (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    simp only [Function.comp_apply]
    rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, Lvm6.QC.getD_range_map _ _ (List.mem_range.mp hs')]
  refine Prod.ext ?_ hnws
  show ev2 M o = _
  rw [ho, hfv, hcc, ha, hb, hlo, hu, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL,
    Lvm6.QC.eval_highF, CharTwo.sub_eq_add,joint_fold]

theorem valsGenJoint_ok (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (vals4KStd Unified.lane 22 8 14 (by norm_num) rs) 15
      (valsGenJoint 22 14 rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre 14 8 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_bind (hs_mapB2 _
    (fun k => (foldN (algebraMap K E2 (kv M (ps.getD k gate))) 8 rs (Unified.lane ((rows.getD k []).map (lw M))) 0 -
        (Lvm6.Whir.highF 14 8 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))),
      (List.range 15).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o => (ev2 M o.1, o.2.map (ev2 M)))
    (fun k => hs_valAtJoint hz hone e.2.2 14 hk hrep hi _ _) _) fun prs hprs => hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k =>
        foldN (algebraMap K E2 (kv M (ps.getD k gate))) 8 rs (Unified.lane ((rows.getD k []).map (lw M))) 0 -
          (Lvm6.Whir.highF 14 8 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))) := by
      have := congrArg (List.map Prod.fst) hprs
      simp only [List.map_map] at this ⊢; exact this
    have hlen : ps.length = t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem (by simp [hlen])
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e' := congrArg (fun l => l[k]?) hp
      simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
      exact Option.some.inj e'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [Lvm6.Inner4Ary.Node.vals4KStd_eq_foldN, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 3
    show (rows.getD k []).map (lw M) = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this ⊢
    rw [← map_range_getD _ ps gate]; exact this

end Packed674.Unified.Terminal
