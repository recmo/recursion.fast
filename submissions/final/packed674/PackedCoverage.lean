import PackedLayerRun

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}

def readable (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow (L.take r.cutoff) root j.val).isSome = true

def rawRow (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Position k) : ByteArray :=
  ((tree k).prefixRow (L.take r.cutoff) root j.val).getD .empty

def present (k : Fin 3) (r : Reader c π L) (root : Digest) (M : Mem) (j : Position k) :=
  (DomainLog.point M k.val j.val).isSome && decide (readable k r root j)

theorem raw_reads (j : Position k) (h : readable k r root j) :
    (tree k).Reads r root j.val (rawRow k r root j) := by
  have range : j.val < (tree k).count := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  rcases path_split (tree k) r j.val range root with ⟨dead,_⟩|⟨row,hit,op⟩
  · simp [readable,dead] at h
  · simpa only [rawRow,hit,Option.getD_some] using op

theorem coverage {M : Mem} {x : Position k → Word} (st : Staged k r root M)
    (point : ∀ j : Position k, ∀ z, DomainLog.point M k.val j.val = some z → z = (x j).toNat) :
    Coverage k r root M (present k r root M) x (rawRow k r root) := by
  constructor
  · exact st
  · intro j h
    obtain ⟨somePoint,read⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp somePoint
    exact ⟨hz.trans (congrArg some (point j z hz)),raw_reads j (of_decide_eq_true read)⟩
  · intro j h
    by_cases hp : (DomainLog.point M k.val j.val).isSome
    · right
      have range : j.val < (tree k).count := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
      rcases path_split (tree k) r j.val range root with ⟨_,fail⟩|⟨row,hit,op⟩
      · intro s hs out hj
        have stage := st.outside out
        let I := crTape c π L
        have prime := prime_sem I s hs stage j.val hj
        obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j.val _ prime range
        rw [locate,semXIR_seq,route_sem _ _ _ _ prime.inv j.val range prime.position,← stage.base,
          ← stage.slot,← leaf_depth _ _ range]
        exact fail _ ready digest
      · simp [present,hp,readable,hit] at h
    · exact .inl (Option.not_isSome_iff_eq_none.mp hp)

theorem raw_eq (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Position k) {row : ByteArray} (op : (tree k).Reads r root j.val row) :
    (tree k).prefixRow (L.take r.cutoff) root j.val = some row := by
  let I := crTape c π L
  let b := XIR.blk [.const cursor (toWord j.val)]
  let v := semXIR I b s
  have wf : WF b := by simp [b,WF,Prim.dst,cursor]
  have hv : X.Inv v.M := inv_sem I wf hs
  have outside : Rows.Outside s.M v.M := by
    refine ⟨size_sem ..,frame I b s wf hs 209 (by decide)
      (by simp [b,Writes,Prim.dst,cursor]),fun a ha _ => ?_⟩
    exact hframe I b s (by simp [b,Lo,Prim.dst,cursor,regs]) a ha
  have pos : rd v.M cursor = toWord j.val := by
    unfold v b
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd]
  rcases path_split (tree k) r j.val op.range root with ⟨_,fail⟩|⟨data,hit,read⟩
  · have prime := prime_sem I v hv (st.outside outside) j.val pos
    obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j.val _ prime op.range
    have e := (fail _ ready digest).symm.trans (op.run _ ready digest).1.ok
    exact False.elim ((by decide : (0 : Word) ≠ 1) e)
  rw [hit]
  apply congrArg some
  obtain ⟨_,i,hi,u,eqi,xi,_⟩ := locate_reads v hv (st.outside outside) j.val pos _ read
  obtain ⟨_,m,hm,w,eqm,xm,_⟩ := locate_reads v hv (st.outside outside) j.val pos _ op
  have addr := congrArg BitVec.toNat (xi.symm.trans xm)
  rw [toNat_toWord (posE_lt4 c π L r.dom.hs r.dom.ht hi),
      toNat_toWord (posE_lt4 c π L r.dom.hs r.dom.ht hm)] at addr
  have same : i = m := by
    unfold posE4 at addr
    rcases lt_trichotomy i m with lt|eq|gt
    · have := entryOff_lt L lt hm.le; omega
    · exact eq
    · have := entryOff_lt L gt hi.le; omega
  subst m
  have equal := congrArg (fun q : ByteArray => q.extract 0 256) (eqi.symm.trans eqm)
  rw [ByteArray.extract_append_left_exact _ _ _ _ read.size.ge,
    ByteArray.extract_append_left_exact _ _ _ _ op.size.ge] at equal
  have e (x : ByteArray) (h : x.size = 256) : x.extract 0 256 = x := by
    rw [← h,ByteArray.extract_self]
  rwa [e _ read.size,e _ op.size] at equal

theorem raw_authenticated (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Position k) {row : ByteArray} (op : (tree k).Opened root (L.take r.cutoff) j.val row)
    (clear : (tree k).Clear r root j.val) (point : (DomainLog.point s.M k.val j.val).isSome) :
    present k r root s.M j = true ∧ rawRow k r root j = row := by
  have read := reads_of_opened _ r _ _ _ op clear
  have hit := raw_eq s hs st j read
  simp [present,point,readable,hit,rawRow]

end
end Packed674.Machine
