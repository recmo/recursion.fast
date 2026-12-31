import PublicScan76

namespace Lvm6.Balanced.PublicScan
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

theorem deposit_slot (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g : Nat} (hl : l < 3) (hg : g < groups l) {m : Nat} (hm : m < 5) :
    rd (semXIR I (deposit l) s).M (slot l g+m) =
      if rd s.M 218 = 0 ∧ rd s.M 212 = toWord g then rd s.M (source m)
      else rd s.M (slot l g+m) := by
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  have hg' := lt_of_lt_of_le hg (groups_le _)
  have he : rd s.M 212 = toWord g ↔ a = g := by
    constructor
    · intro h
      unfold a
      rw [h,toNat_toWord (by omega)]
    · intro h
      exact h ▸ ha
  have high := (slot_bounds hl hg').1
  unfold regs at high
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  simp only [he]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 (slot l g+m)
          (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      rw [hw]
      by_cases hag : a = g
      · subst g
        simp only [h,true_and,ite_true,Nat.add_sub_cancel_left]
        rw [ite_eq_left (by omega),hf _ (by unfold source cOne; split <;> omega)]
      · rw [ite_eq_right_iff.mpr (by intro h0; unfold slot at h0; omega),
          hf _ (by omega),ite_eq_right_iff.mpr (by intro h0; exact (hag h0.2).elim)]
    · have hag : a ≠ g := by omega
      simp only [h',h,hag,ite_false,ite_true,and_false]
      exact hf _ (by omega)
  · simp only [h,ite_false,false_and]; rfl

/-- The state transition at any legal group depends only on exact equality
of the log request. All other records leave its five words untouched. -/
theorem visit_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (visit l) s).M (slot l g+m)).toNat =
      if log[k].1 = request l g then
        if m = 4 then 1 else Wire.le (Wire.bytes log[k].2) (8*m) 8
      else (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  obtain ⟨_,hf,he,ha⟩ := readGroup_log c p log hk hq ht s hs.1 hp l
  rw [visit,semXIR_seq,deposit_slot I v hv hz' hl hg hm]
  by_cases h : log[k].1 = request l g
  · have e := (he g).mpr h
    rw [ite_eq_left e,ite_eq_left h]
    by_cases h4 : m = 4
    · rw [source,ite_eq_left h4,ite_eq_left h4,cOne,hv.2 0 (by decide)]
      rfl
    · simp only [source,h4,ite_false]
      exact ha e.1 m (by omega)
  · have e := mt (he g).mp h
    have low := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
    unfold regs at low
    rw [ite_eq_right e,ite_eq_right h]
    exact congrArg BitVec.toNat (hf (slot l g+m) (by omega))

theorem step_sem (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    let t := semXIR (extractorInput c p log).toArray (step l) s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log (k+1)) ∧
    (rd t.M (slot l g+m)).toNat = update l g m (rd s.M (slot l g+m)).toNat log[k] := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (visit l) s
  have hv : Inv v.M := inv_sem I (visit_static l).1 hs
  have hp' : rd v.M 209 = toWord (posL p.size + 1 + entryOff log k) :=
    (frame I _ s (visit_static l).1 hs 209 (by decide) (untouched l _ (by decide) (by decide))).trans hp
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have ho := entryOff_lt log hk le_rfl
  have hq' := (getD_toArray _ _).trans (tape_entry4 c p log (pL := posL p.size) rfl hk)
  have low := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  dsimp only [step,semXIR_seq]
  constructor
  · rw [skip_sem I v hv 5 hp' (by omega) hq' hq,entryOff_succ log hk,qWords]
    exact congrArg toWord (by clear * - hk; omega)
  · rw [hframe I _ v (skip_static 5).2.1 _ (by omega)]
    exact visit_log c p log hk hq ht s hs hz hp hl hg hm

/-- After k visits the cursor points exactly at entry k. Each group has
the last matching answer in the prefix, or its initial value if absent. -/
theorem prefix_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5)
    (k : Nat) (hk : k ≤ log.length) :
    let t := iterL (semXIR (extractorInput c p log).toArray (step l)) 207 k s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log k) ∧
    (rd t.M (slot l g+m)).toNat =
      (log.take k).foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  unfold regs at high
  induction k with
  | zero => simpa [iterL,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < log.length := hk
    obtain ⟨hc',hr'⟩ := step_sem c p log hlt (hq _ (List.getElem_mem hlt)) ht t hi hsize hc hl hg hm
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by omega),
      List.take_succ_eq_append_getElem hlt,List.foldl_append,List.foldl_cons,List.foldl_nil,← hr]
    exact ⟨hc',hr'⟩

theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl

theorem init_loop (I : Array Word) (s : St) (a : XIR) (ha : WF a) (lo : Lo a)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (j : Nat) (hj : regs ≤ j) :
    let w := enter (semXIR I a s)
    Inv w.M ∧ XB.mem6B ≤ w.M.size ∧ rd w.M 209 = rd (semXIR I a s).M 209 ∧
      rd w.M j = rd s.M j := by
  let v := semXIR I a s
  have hv := inv_sem I ha hs
  have hsize : XB.mem6B ≤ (entryT 207 206 v.M).size := by
    rw [size_entryT]; unfold v; rw [size_sem]; exact hz
  have hw : Inv (entryT 207 206 v.M) :=
    inv_of_frame hv (size_entryT ..) (fun i hi => entryT_frame _ (by omega))
  exact ⟨hw,hsize,entryT_frame _ (by decide),
    (entryT_frame _ (by unfold regs at hj; omega)).trans (hframe I a s lo _ hj)⟩

theorem scan_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (scan l) s).M (slot l g+m)).toNat =
      log.foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let w := enter (semXIR I start s)
  have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  obtain ⟨hw,hsize,hpos,hslot⟩ := init_loop I s start start_static.1 start_static.2.1 hs hz
    (slot l g+m) (by omega)
  have hc := hpos.trans (start_sem c p log s hs hp ht).1
  have e := (prefix_sem c p log hq ht w hw hsize hc hl hg hm log.length le_rfl).2
  rw [List.take_length] at e
  have n := (count_sem c p log s hs hp ht).1
  rw [scan,run_loop I s start (step l) log.length n]
  exact e.trans (congrArg (fun x : Word => log.foldl (update l g m) x.toNat) hslot)

open Lvm6.Balanced.Wire (preOutput)
open Lvm6.CombinedCert
theorem point_spec (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    {l j : Nat} (hl : l < 3) (hj : j/4 < groups l) :
    point (preOutput (scan l) (extractorInput c p log)).M l j =
      (lookup log l (j/4)).map (fun e => Wire.le (Wire.bytes e.2) (8*(j%4)) 8) := by
  let x := extractorInput c p log
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have high := (slot_bounds hl (lt_of_lt_of_le hj (groups_le _))).1
  have hw (m : Nat) (hm : m < 5) : (rd (preOutput (scan l) x).M (slot l (j/4)+m)).toNat =
      match lookup log l (j/4) with
      | none => 0
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
    have he := scan_sem c p log hq ht hp (initial x) hi hz hl hj hm
    rw [h0 _ (by omega),fold_lookup _ _ _ _ hd] at he
    exact he
  unfold point
  rw [hw 4 (by decide),hw (j%4) (by omega)]
  cases lookup log l (j/4) <;> simp [show j%4 ≠ 4 by omega]

end Lvm6.Balanced.PublicScan


namespace Packed674.Layer
open RecursionFast Lvm6.Balanced Lvm6.Balanced.PublicScan
open _root_.Trial.Entry.Opening (sites)

theorem public_groups (l : Layer) : 4 * groups l.idx = sites l := by cases l <;> decide

theorem extract_public_point (c : Digest) (π : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c π log).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    (l : Layer) (j : Nat) (hj : j < sites l) :
    JointScan.point (Wire.preOutput (scan l.idx) (extractorInput c π log)).M l.idx j =
      (l.point j).runLog log := by
  have hl : l.idx < 3 := by cases l <;> decide
  have hg : j/4 < groups l.idx := by
    have := public_groups l; omega
  rw [point_spec c π log hq ht hp hd hl hg,point,request_eq,OProg.runLog]
  unfold lookup
  change _ = (log.find? (fun e => decide (e.1 = request l.idx (j/4)))).bind _
  cases log.find? (fun e => decide (e.1 = request l.idx (j/4))) with
  | none => rfl
  | some e => simp only [Option.bind_some,Option.map_some,OProg.runLog,
      little_eq e.2 (8*(j%4)) (by omega)]
end Packed674.Layer
