import PackedExtExpand

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open RowFold (coeffBase terms Table)
open Samples (inc inc_sem)
open Decoder (retreat retreat_sem)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Traverse the input from the end, preserving the order of the two
base-field words within each coefficient. -/
def reverseStart (l : Fin 3) (src : Nat) : XIR := .blk [
  .const 62 (toWord (src+2*terms l)),.const 198 (toWord coeffBase),.const 199 (toWord (terms l))]
def reverseWord (r : Nat) : XIR := .seq (.load 65 r) (.seq (.store 198 65) (inc 198))
def reversePair : XIR := .seq retreat (.seq (.blk [.op .add 63 62 cOne])
  (.seq (reverseWord 62) (reverseWord 63)))
def reverseTarget (l : Fin 3) (src : Nat) : XIR :=
  .seq (reverseStart l src) (.loopK 200 199 (toWord (terms l)) reversePair)

theorem reverseTarget_static (l : Fin 3) (src : Nat) :
    WF (reverseTarget l src) ∧ NoLoopT (reverseTarget l src) ∧
    hasOut (reverseTarget l src) = false ∧ sizeIR (reverseTarget l src) = 42 ∧
    (∀ t, cost (reverseTarget l src) t = 14+26*terms l) ∧
    ∀ z, 200 < z → ¬ Writes (reverseTarget l src) z := by
  have hb : terms l < 2^64 := by have := (RowFold.terms_bound l).1; omega
  simp [reverseTarget,reverseStart,reversePair,retreat,reverseWord,inc,WF,Writes,Prim.dst,regs,cTmp,
    NoLoopT,hasOut,sizeIR,cost,blkSteps,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

theorem reverseWord_sem (I : Array Word) (s : St) (hs : Inv s.M) {r p q : Nat}
    (hp : rd s.M r = toWord p) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ q) (hb : q < 2^64) (hm : p < 2^64) (hz : q < s.M.size) :
    let t := semXIR I (reverseWord r) s
    Inv t.M ∧ rd t.M 198 = toWord (q+1) ∧ rd t.M q = rd s.M p ∧
    ∀ z, 12 ≤ z → z ≠ 65 → z ≠ 198 → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (.load 65 r) s
  let b := semXIR I (.store 198 65) a
  obtain ⟨ea,fa,ia⟩ := load_sem I s hs (d := 65) (by decide) (by decide) hp hm
  have size : q < a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 65) (by decide) (by decide)
    ((fa 198 (by decide)).trans hq) hl hb size
  unfold regs at hl
  obtain ⟨it,et,ft⟩ := inc_sem I b ib (by decide) (by decide)
    ((fb 198 (by omega) (by decide)).trans ((fa 198 (by decide)).trans hq))
  exact ⟨it,et,(ft q (by omega)).trans (eb.trans ea),fun z hz' h1 h2 h3 =>
    (ft z h2).trans ((fb z h3 (by unfold cTmp; omega)).trans (fa z h1))⟩

theorem reversePair_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ q) (hm : q+2 ≤ p) (hb : p+2 < 2^64) (hz : q+1 < s.M.size) :
    let t := semXIR I reversePair s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ rd t.M 198 = toWord (q+2) ∧
    rdE2 t.M q = rdE2 s.M p ∧
    ∀ z, regs ≤ z → z ≠ q → z ≠ q+1 → rd t.M z = rd s.M z := by
  let a := semXIR I retreat s
  let addr := XIR.blk [.op .add 63 62 cOne]
  let b := semXIR I addr a
  let c := semXIR I (reverseWord 62) b
  obtain ⟨ia,ea,fa⟩ := retreat_sem I s hs hp hb
  have ib : Inv b.M := inv_sem I (by simp [addr,WF,Prim.dst]) ia
  have hone : rd a.M cOne = toWord 1 := ia.2 0 (by decide)
  have eb : rd b.M 63 = toWord (p+1) ∧ ∀ z, z ≠ 63 → rd b.M z = rd a.M z := by
    unfold b addr
    rw [kc_blk_rd (by simp [Prim.dst]) I a ia.1]
    change rd a.M 62 = _ at ea
    simp [kcEval,kcStep,upd,ea,hone,add_toWord]
    intro z h; simp [h]
  have size : b.M.size = s.M.size := by unfold b a; rw [size_sem,size_sem]
  have eq62 : rd b.M 62 = toWord p := (eb.2 _ (by decide)).trans ea
  have eq198 : rd b.M 198 = toWord q := (eb.2 _ (by decide)).trans ((fa _ (by decide)).trans hq)
  obtain ⟨ic,ec,lc,fc⟩ := reverseWord_sem I b ib eq62 eq198 hl (by omega) (by omega) (by omega)
  have size' : c.M.size = b.M.size := size_sem ..
  have hl' : regs ≤ q+1 := by omega
  unfold regs at hl
  have eq63 : rd c.M 63 = toWord (p+1) :=
    (fc 63 (by decide) (by decide) (by decide) (by omega)).trans eb.1
  obtain ⟨it,et,lt,ft⟩ := reverseWord_sem I c ic eq63 ec hl' (by omega) (by omega) (by omega)
  have fb (z : Nat) (hr : regs ≤ z) : rd b.M z = rd s.M z := by
    unfold regs at hr
    exact (eb.2 z (by omega)).trans (fa z (by omega))
  refine ⟨it,?_,et,?_,?_⟩
  · exact (ft 62 (by decide) (by decide) (by decide) (by omega)).trans
      ((fc 62 (by decide) (by decide) (by decide) (by omega)).trans eq62)
  · apply QuadraticAlgebra.ext <;> apply congrArg wK
    · exact (ft q (by omega) (by omega) (by omega) (by omega)).trans
        (lc.trans (fb p (by unfold regs; omega)))
    · exact lt.trans ((fc (p+1) (by omega) (by omega) (by omega) (by omega)).trans
        (fb _ (by unfold regs; omega)))
  · intro z hr h1 h2
    have := fb z hr
    unfold regs at hr
    exact (ft z (by omega) (by omega) (by omega) h2).trans
      ((fc z (by omega) (by omega) (by omega) h1).trans this)

structure Reversing (l : Fin 3) (src : Nat) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  input : rd s.M 62 = toWord (src+2*(terms l-j))
  output : rd s.M 198 = toWord (coeffBase+2*j)
  copied : ∀ i < j, rdE2 s.M (coeffBase+2*i) = rdE2 M (src+2*(terms l-1-i))
  keep : ∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*j ≤ z) → rd s.M z = rd M z

theorem reverse_entry (l : Fin 3) (src : Nat) (M : Mem) (t : St)
    (ht : Inv t.M) (hz : t.M.size = M.size)
    (hp : rd t.M 62 = toWord (src+2*terms l)) (hq : rd t.M 198 = toWord coeffBase)
    (hf : ∀ z, regs ≤ z → rd t.M z = rd M z) :
    Reversing l src M 0 ⟨entryK 200 199 (toWord (terms l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hq
  · intro z hr _
    rw [entryK_frame _ (by unfold regs at hr; omega) (by unfold regs at hr; unfold cTmp; omega)]
    exact hf z hr

theorem reverse_start (l : Fin 3) (src : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (reverseStart l src) s
    Inv t.M ∧ rd t.M 199 = toWord (terms l) ∧
    Reversing l src s.M 0 ⟨entryK 200 199 (toWord (terms l)) t.M,t.o⟩ := by
  let t := semXIR I (reverseStart l src) s
  have ht : Inv t.M := inv_sem I (by simp [reverseStart,WF,Prim.dst]) hs
  have he : rd t.M 62 = toWord (src+2*terms l) ∧ rd t.M 198 = toWord coeffBase ∧
      rd t.M 199 = toWord (terms l) := by
    unfold t reverseStart
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  exact ⟨ht,he.2.2,reverse_entry l src s.M t ht (size_sem I (reverseStart l src) s) he.1 he.2.1
    (hframe I (reverseStart l src) s (by simp [reverseStart,Lo,Prim.dst,regs]))⟩

theorem reverse_step (l : Fin 3) (src : Nat) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (hl : coeffBase+2*terms l ≤ src) (hb : src+2*terms l ≤ XB.mem6B)
    (j : Nat) (s : St) (hj : j < terms l) (h : Reversing l src M j s) :
    Reversing l src M (j+1) (decS 200 (semXIR I reversePair s)) := by
  let p := src+2*(terms l-1-j)
  let q := coeffBase+2*j
  have hr : regs ≤ coeffBase := by decide
  have hq : regs ≤ q := Nat.le_add_right_of_le hr
  have hp : rd s.M 62 = toWord (p+2) := by
    rw [h.input,show src+2*(terms l-j) = p+2 by unfold p; omega]
  have hm : q+2 ≤ p := by unfold p q; omega
  have hh : XB.mem6B < 2^64 := by decide
  have ha : p+2 < 2^64 := by unfold p; omega
  have hs : q+1 < s.M.size := by rw [h.size]; unfold q; omega
  obtain ⟨ht,ep,eq,et,hf⟩ := reversePair_sem I s h.inv hp h.output hq hm ha hs
  have old : rdE2 s.M p = rdE2 M p :=
    rdE2_of_frame (h.keep p (by omega) (.inr (by unfold q at hm; omega)))
      (h.keep (p+1) (by omega) (.inr (by unfold q at hm; omega)))
  refine ⟨inv_decS ht (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),ep,show terms l-(j+1) = terms l-1-j by omega]
  · rw [rd_decS (by decide),eq,show coeffBase+2*(j+1) = coeffBase+2*j+2 by omega]
  · intro i hi
    have hu : regs ≤ coeffBase+2*i := Nat.le_add_right_of_le hr
    rw [rdE2_of_frame (rd_decS (by unfold regs at hu; omega : 200 ≠ coeffBase+2*i) _)
      (rd_decS (by unfold regs at hu; omega : 200 ≠ coeffBase+2*i+1) _)]
    by_cases same : i = j
    · subst i; exact et.trans old
    · exact (rdE2_of_frame (hf _ hu (by omega) (by omega))
        (hf _ (by omega) (by omega) (by omega))).trans (h.copied i (by omega))
  · intro z hr' ho
    exact (rd_decS (by unfold regs at hr'; omega) _).trans ((hf z hr' (by omega) (by omega)).trans
      (h.keep z hr' (by omega)))

theorem reverseTarget_sem (l : Fin 3) (src : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (hl : coeffBase+2*terms l ≤ src)
    (hb : src+2*terms l ≤ XB.mem6B) (a : Nat → E2)
    (h : ∀ i < terms l, rdE2 s.M (src+2*i) = expanded l a i) :
    let t := semXIR I (reverseTarget l src) s
    Inv t.M ∧ Table l (message (terms l) a) t.M ∧
    (∀ z, regs ≤ z → (z < coeffBase ∨ coeffBase+2*terms l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨ht,hn,h0⟩ := reverse_start l src I s hs
  have bound : terms l < 2^64 := by have := (RowFold.terms_bound l).1; omega
  have he := loopK_run I (c := 200) (n := 199) reversePair (Reversing l src s.M)
    _ ht (by decide) (by decide) (by decide) hn bound h0 (reverse_step l src I s.M hz hl hb)
  obtain ⟨hw,_,_,_,_,hf⟩ := reverseTarget_static l src
  exact ⟨he.inv,expanded_table l a _ (fun j hj => (he.copied j hj).trans (h _ (by omega))),
    he.keep,frame I _ s hw hs 209 (by decide) (hf 209 (by decide))⟩

end Lvm6.Balanced.Basis
