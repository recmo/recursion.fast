import PackedEligibility

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning LeanVM.Parameters Polynomial
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000
set_option maxHeartbeats 300000

structure Tables (k : Fin 3) (cs : Array (FE2 × FE2)) (P : E2[X]) (M : Mem) : Prop where
  ch : Challenges k cs M
  tab : Table k P M

variable {k : Fin 3} {cs : Array (FE2 × FE2)} {P : E2[X]} {M N : Mem}

theorem Tables.keep (h : Tables k cs P M)
    (fr : ∀ i, Rows.positions+65554 ≤ i → rd N i = rd M i) : Tables k cs P N := by
  refine ⟨⟨h.ch.1,?_⟩,h.tab.1,?_⟩
  · intro j hj
    have ha := (challenge_bounds k (k := j) hj).2.2.1
    exact ⟨(rdE2_of_frame (fr _ ha) (fr _ (by omega))).trans (h.ch.2 j hj).1,
      (rdE2_of_frame (fr _ (by omega)) (fr _ (by omega))).trans (h.ch.2 j hj).2⟩
  · intro j hj
    have ha : Rows.positions+65554 ≤ coeffBase := by decide
    exact (rdE2_of_frame (fr _ (by omega)) (fr _ (by omega))).trans (h.tab.2 j hj)

theorem Tables.high (h : Tables k cs P M)
    (fr : ∀ i, regs ≤ i → rd N i = rd M i) : Tables k cs P N :=
  h.keep fun _ hi => fr _ (le_trans (by decide : regs ≤ Rows.positions+65554) hi)

variable {c : Digest} {π : Proof} {L : Log}

theorem judge_sem (r : Layer.Reader c π L) (s : St) (hs : X.Inv s.M) (tb : Tables k cs P s.M)
    (a : Nat) (ha : a < L.length) (hx : rd s.M crX = toWord (posE4 r.start L a))
    (row hdr : ByteArray) (he : L[a].1 = row ++ hdr) (sz : row.size = 256) :
    let t := semXIR (crTape c π L) (judge k) s
    (rd t.M 208 ≠ 0 ↔ RowFold.result (rd s.M 186) cs row = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I (Rows.pull 32) s
  obtain ⟨⟨w,lo,_⟩,_⟩ := Rows.pull_static 32 (by decide)
  have hu : X.Inv u.M := inv_sem I w hs
  have high := hframe I _ s lo
  have tbl : Tables k cs P u.M := tb.high high
  have payload (j : Nat) (hj : j < 32) : rd u.M (150+j) = raw row j := by
    have hm := Rows.pull_sem I s hs.1 32 (by decide) (150+j) (by omega)
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,hx] at hm
    have cp := cr_cpW_entry r.dom ha j
    rw [crCpW,ite_eq_left (by rw [he,ByteArray.size_append,sz]; omega),
      crLeafW,Option.getD_some,xQb,he,Layer.payload_word row hdr sz j hj] at cp
    exact hm.trans cp
  have hp : rd u.M 186 = rd s.M 186 :=
    frame I _ s w hs 186 (by decide) (pull_frame _ (by decide) _ (by decide))
  obtain ⟨eq,fr⟩ := check_sem k cs P I u hu row payload tbl.ch tbl.tab
  rw [judge,semXIR_seq]
  unfold Lvm.X.rdK at eq
  rw [hp] at eq
  exact ⟨eq,fun z hz => (fr z hz).trans (high z hz)⟩

theorem flags_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    let t := semXIR I flags s
    rd t.M 208 = (if rd s.M 192 = 1 then rd s.M crOk &&& 1 else 0) ∧
    rd t.M 186 = rd s.M 187 ∧ rd t.M crX = rd s.M crX := by
  have one : rd s.M cOne = 1 := hs.2 0 (by decide)
  dsimp only
  rw [flags,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,XOp.eval,crOk,crX,one]
  split <;> simp [BitVec.and_comm]

theorem flags_frame (I : Array Word) (s : St) :
    ∀ z, regs ≤ z → rd (semXIR I flags s).M z = rd s.M z :=
  hframe I flags s (by simp [flags,Lo,Prim.dst,regs])

theorem eligible_hit (r : Layer.Reader c π L) (s : St) (hs : X.Inv s.M) (tb : Tables k cs P s.M)
    (ok : rd s.M crOk = 1) (seen : rd s.M 192 = 1)
    (a : Nat) (ha : a < L.length) (hx : rd s.M crX = toWord (posE4 r.start L a))
    (row hdr : ByteArray) (he : L[a].1 = row ++ hdr) (sz : row.size = 256) :
    let t := semXIR (crTape c π L) (eligible k) s
    (rd t.M 208 ≠ 0 ↔ RowFold.result (rd s.M 187) cs row = P.eval (algebraMap K E2 (rdK s.M 187))) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I flags s
  obtain ⟨sel,pt,ptr⟩ := flags_sem I s hs
  rw [seen,ok,ite_eq_left rfl,BitVec.and_self] at sel
  have wu : WF flags := by simp [flags,WF,Prim.dst]
  obtain ⟨eq,fr⟩ := judge_sem r u (inv_sem I wu hs) (tb.high (flags_frame I s))
    a ha (ptr.trans hx) row hdr he sz
  change rd u.M 186 = _ at pt
  unfold Lvm.X.rdK at eq
  rw [pt] at eq
  rw [eligible,semXIR_seq,semXIR_ite,sel,ite_eq_right (by decide)]
  exact ⟨eq,fun z hz => (fr z hz).trans (flags_frame I s z hz)⟩

theorem eligible_miss (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (miss : rd s.M 192 ≠ 1 ∨ rd s.M crOk = 0) :
    let t := semXIR I (eligible k) s
    rd t.M 208 = 0 ∧ ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have sel : rd (semXIR I flags s).M 208 = 0 := by
    rw [(flags_sem I s hs).1]
    rcases miss with h|h
    · exact ite_eq_right h
    · simp [h]
  rw [eligible,semXIR_seq,semXIR_ite,sel,ite_eq_left rfl]
  exact ⟨sel,flags_frame I s⟩

noncomputable def accepts (visible : Position k → Bool) (x : Position k → Word) (data : Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (j : Position k) : Bool :=
  visible j && decide (RowFold.result (x j) cs (data j) = P.eval (algebraMap K E2 (wK (x j))))

structure Coverage (k : Fin 3) (r : Layer.Reader c π L) (root : Digest) (M : Mem)
    (visible : Position k → Bool) (x : Position k → Word) (data : Position k → ByteArray) : Prop where
  staged : Staged k r root M
  hit : ∀ j, visible j = true →
    DomainLog.point M k.val j.val = some (x j).toNat ∧
    (tree k).Reads r root j.val (data j)
  miss : ∀ j, visible j = false → DomainLog.point M k.val j.val = none ∨
    ∀ s : St, X.Inv s.M → Rows.Outside M s.M → rd s.M cursor = toWord j.val →
      rd (semXIR (crTape c π L) (locate k) s).M crOk = 0

theorem scan_point (out : Rows.Outside M N) (j : Position k) :
    DomainLog.point N k.val j.val = DomainLog.point M k.val j.val := by
  have hj : j.val < 2^23 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (DomainLog.slot k.val (j.val / 4)+i) = rd M (DomainLog.slot k.val (j.val / 4)+i) := by
    have := k.isLt
    apply out.2.2
    · unfold DomainLog.slot DomainLog.base regs; omega
    · left; unfold DomainLog.slot DomainLog.base Rows.countAddr; omega
  simp only [DomainLog.point,f 4 le_rfl,f (j.val%4) (by omega)]

theorem probe_ok {r : Layer.Reader c π L} {root : Digest}
    {visible : Position k → Bool} {x : Position k → Word} {data : Position k → ByteArray}
    (cov : Coverage k r root M visible x data) (tb : Tables k cs P M) :
    Rows.ProbeOk x (accepts visible x data cs P) (crTape c π L) M (probe k) := by
  intro j s hs out hj
  let I := crTape c π L
  let u := semXIR I (probePrefix k) s
  obtain ⟨hu,idx,point,reg,keep,high⟩ := prefix_sem k I s hs j hj
  rw [scan_point out j] at point
  obtain ⟨⟨wf,_⟩,_,_,nw⟩ := eligible_static k 0
  have fr (a : Nat) (ha : a ∈ [209,187,crP]) : rd (semXIR I (eligible k) u).M a = rd u.M a :=
    frame I _ u wf hu a ((by decide : ∀ i ∈ [209,187,crP], i < regs) a ha) (nw a ha)
  rw [probe,semXIR_seq]
  let t := semXIR I (eligible k) u
  have res : (∀ z, regs ≤ z → rd t.M z = rd s.M z) ∧
      (rd t.M 208 ≠ 0 ↔ accepts visible x data cs P j = true) ∧
      (accepts visible x data cs P j = true → rd t.M 187 = x j) := by
    cases hv : visible j with
    | false =>
      have miss : rd u.M 192 ≠ 1 ∨ rd u.M crOk = 0 := by
        rcases cov.miss j hv with absent|fail
        · left
          intro h
          rw [absent,show (rd u.M 192).toNat = 1 by rw [h]; rfl,ite_eq_left rfl] at point
          cases point
        · exact .inr ((reg _ (by simp)).trans (fail s hs out hj))
      obtain ⟨zero,f⟩ := eligible_miss k I u hu miss
      refine ⟨fun z hz => (f z hz).trans (high z hz),?_,?_⟩
      · change rd t.M 208 = 0 at zero
        rw [zero]; simp only [accepts,hv,Bool.false_and]; decide
      · simp only [accepts,hv,Bool.false_and,Bool.false_eq_true,false_implies]
    | true =>
      obtain ⟨vis,op⟩ := cov.hit j hv
      rw [vis] at point
      split at point
      next h =>
        have seen : rd u.M 192 = 1 := BitVec.eq_of_toNat_eq h
        have hx : rd u.M 187 = x j := BitVec.eq_of_toNat_eq (Option.some.inj point)
        obtain ⟨ok,a,ha,_,he,addr,_⟩ := locate_reads s hs (cov.staged.outside out) j.val hj _ op
        have tables : Tables k cs P u.M := (tb.keep (fun z hz =>
          out.2.2 z (le_trans (by decide : regs ≤ Rows.positions+65554) hz) (.inr hz))).high high
        obtain ⟨eq,f⟩ := eligible_hit r u hu tables ((reg _ (by simp)).trans ok) seen
          a ha ((reg _ (by simp)).trans addr) _ _ he op.size
        refine ⟨fun z hz => (f z hz).trans (high z hz),?_,fun _ => (fr 187 (by simp)).trans hx⟩
        simpa only [accepts,hv,Bool.true_and,decide_eq_true_eq,Lvm.X.rdK,hx] using eq
      next => cases point
  exact ⟨(fr 209 (by simp)).trans keep,res.1,res.2.1,res.2.2,(fr crP (by simp)).trans idx⟩

end Packed674.Machine
