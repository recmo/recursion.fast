import OpeningTrace76Chain

-- The scheduler may only examine the history in the log strictly
-- preceding the current request.
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open Packed674.Machine (prior_index parent_unique schedule Demand Dispatch Test selectTest chooseTest)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 650000

inductive History (R : Log) : ByteArray → Log → Prop
  | start {d : Digest} {hdr : ByteArray} (mem : (q0Q,d) ∈ R)
      (ver : hdr.data.getD 7 0 = 54) (cap : (digestBytes d ++ hdr).size ≤ queryCap) :
      History R (digestBytes d ++ hdr) [(q0Q,d)]
  | next {q : ByteArray} {d : Digest} {t : Log} {buf : ByteArray}
      (past : History R q t) (mem : (q,d) ∈ R) (cap : (digestBytes d ++ buf).size ≤ queryCap) :
      History R (digestBytes d ++ buf) ((q,d)::t)

variable {L R : Log} {q : ByteArray} {t : Log}

theorem History.chain (h : History R q t) : Chain R q := by
  induction h with
  | start mem ver =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .start hi ver
  | next _ mem _ ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .next ih hi _

theorem History.ne (h : History R q t) : R ≠ [] := by
  rintro rfl
  cases h <;> simp_all

theorem History.unique (clean : ¬FullBad R) {p : ByteArray} {u : Log}
    (h : History R q t) (g : History R p u) (e : q = p) : t = u := by
  induction h generalizing p u with
  | start mem ver =>
    cases g with
    | start hm => rw [parent_unique clean mem hm e]
    | next prev hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad.symm ▸ prev.chain.size))
  | next past mem _ ih =>
    cases g with
    | start hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad ▸ past.chain.size))
    | next prev hm =>
      have same := parent_unique clean mem hm e
      exact congrArg₂ List.cons same (ih prev (congrArg Prod.fst same))

def history (R : Log) (q : ByteArray) : Log :=
  if h : ∃ t, History R q t then h.choose else []

theorem History.canonical (clean : ¬FullBad R) (h : History R q t) : history R q = t := by
  have ex : ∃ t, History R q t := ⟨t,h⟩
  rw [history,dite_eq_left ex]
  exact History.unique clean ex.choose_spec h rfl

theorem History.earlier (clean : ¬FullBad L) (h : History L q t)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = q) (m : Nat) (hm : i ≤ m) :
    History (L.take m) q t := by
  induction h generalizing i with
  | start mem ver cap =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .start (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
      by rw [List.getElem_take,e]⟩) ver cap
  | next past mem cap ih =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .next (ih j (by omega) (congrArg Prod.fst e) (by omega))
      (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
        by rw [List.getElem_take,e]⟩) cap

variable {L t : Log} {q : ByteArray} {a : Digest}

theorem History.prefix (h : History L q t) (clean : ¬FullBad L)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail) : History pre q t := by
  subst L
  have hp := h.earlier clean pre.length (by simp)
    (by simp) pre.length le_rfl
  simpa only [List.append_assoc,List.take_left] using hp


def dispatch (f : Dispatch) : Demand := fun pre q test =>
  test = if Chain pre q then f pre q (history pre q) else Test.skip

theorem History.issued (h : History L q t) (clean : ¬FullBad L) (f : Dispatch)
    {pre tail : Log} (eq : L = (pre ++ [(q,a)]) ++ tail) :
    pre ≠ [] ∧ selectTest (dispatch f) pre q = f pre q t := by
  have hp := h.prefix clean eq
  subst L
  have ok := not_fullBad_of_append (not_fullBad_of_append clean)
  have ex : ∃ test, dispatch f pre q test := ⟨_,rfl⟩
  refine ⟨hp.ne,?_⟩
  rw [selectTest,ite_eq_left (And.intro (quiet_chain ok hp.chain) hp.chain.size),
    chooseTest,dite_eq_left ex]
  have e := ex.choose_spec
  rwa [dispatch,ite_eq_left hp.chain,hp.canonical ok] at e

end
end Trial.Entry.Opening.Trace.Route
