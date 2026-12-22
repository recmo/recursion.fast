import PackedBEEPGridFixed
import PackedBEEPGridSpell

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}

theorem Trace.evs_prefix (tr : Trace L raw s z ws) : ∃ tail, evs raw z = evs raw s ++ tail := by
  induction tr with
  | nil => exact ⟨[],by rw [List.append_nil]⟩
  | rd _ _ _ ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [eq,evs,pushRead,List.reverse_cons,List.map_append,List.append_assoc]
    exact ⟨_,rfl⟩
  | draw _ _ _ ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [eq,evs,pushDraw,List.reverse_cons,List.map_append,List.append_assoc]
    exact ⟨_,rfl⟩

theorem Trace.sum_read (tr : Trace L raw s z ws) (ok : ws.all (· != 0)) :
    z.buf.size = s.buf.size + ws.sum := by
  induction tr with
  | nil => simp
  | draw _ _ _ _ => simp at ok
  | rd _ size _ ih =>
    rw [ih (Bool.and_eq_true_iff.mp ok).2,pushRead,ByteArray.size_append,
      ByteArray.size_extract,List.sum_cons]
    omega

theorem protected_draw (clean : ¬FullBad L) (live : (book (Machine.schedule (demands f)) L).failed = false)
    (fixed : Fixed f (sampleTest S) L t ((rs,n)::gs) h s)
    (size : q.size ≠ 69 ∧ q.size ≠ 261)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) (hist : History L q t)
    {x : Draw (n+1)} (seen : Recorded L q x)
    (hr : P.Reach initial (h ++ reads rs (bl bs)))
    (low : S.V initial (h ++ reads rs (bl bs)) ≤ Params17BS.εIB_enn)
    (valid : P.after ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ none) :
    S.V initial ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ 1 := by
  have a := seen
  rw [Recorded] at a
  obtain ⟨beg,tail,split⟩ := List.append_of_mem a.1
  rw [show (q,x 0)::tail = [(q,x 0)] ++ tail from rfl,← List.append_assoc] at split
  obtain ⟨ne,issue⟩ := hist.issued clean f split size
  rw [fixed.now eq (split.trans (List.append_assoc ..)) (hist.prefix clean split)] at issue
  rw [split] at live clean seen
  have miss := vector_escape (window S (h ++ reads rs (bl bs)) n) ne clean live issue seen
  intro one
  rw [window,ite_eq_left (And.intro hr low)] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,valid,one⟩⟩)

theorem read_bound (init : P.Reach initial h) (safe : S.V initial h ≠ 1)
    (ne : rs ≠ []) (valid : P.after (h ++ reads rs (bl bs)) ≠ none) :
    P.Reach initial (h ++ reads rs (bl bs)) ∧ S.V initial (h ++ reads rs (bl bs)) ≤ Params17BS.εIB_enn := by
  obtain ⟨xs,he,len⟩ := reads_values rs (bl bs)
  rw [he] at valid ⊢
  exact phase_reads S h xs (fun hx => ne (List.length_eq_zero_iff.mp (len.symm.trans (by rw [hx];rfl))))
    init valid safe

end
end Packed674.BEEP.Grid
