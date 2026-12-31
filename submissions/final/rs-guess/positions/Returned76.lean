import Sequence76

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth Trial.Entry.Opening.Trace.Route
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def ChartsLive (L : Log) (X : Coordinates) (l : Layer)
    (test : Plan → Finset (Fin (sites l)) → Prop) : Prop :=
  ∃ p : Finset (Fin (sites l)) → Plan,
    (∀ R ∈ Charts.choices (X l), (book (p R) L).failed = false) ∧
    ∀ R ∈ Charts.choices (X l), test (p R) R

def Returned (L : Log) (X : Coordinates) (l : Layer) (cut : Nat)
    (st : PartialOpening) (W : Weight) (a : Pairs) (P : E2[X]) :=
  let raw := Auth.data l (L.take cut) st.next.1
  let T := Route.message X l (L.take cut) st.next.1 st.next.2
  DegLE (Route.degree l) T ∧ Candidate (X l) raw (Draw.agreement l) W st.target.toE2
    st.next.2.toList T ∧ Matches (X l) raw (matchedSites l (L.take cut) st.next.1 (X l) a P) T ∧
    Draw.agreement l + 21 ≤ (matchedSites l (L.take cut) st.next.1 (X l) a P).card

variable {L : Log} {X : Coordinates} {s : Initial.Data} {target : FE2} {v : Pending}
  {a b : Pairs} {u : Sequence} {baseDispatch : Dispatch} {c : Cursor} {cut : Nat}

theorem Sequence.Observed.endpoint (h : u.Observed L s target v a b)
    {W : Weight} (eq : W (view a b v) = v.eq.required.toE2) :
    BEEP.projected u.last (lastWeight W u.first u.mid u.d u.e)
      (terminalPoly (tailPoly v.high)) = u.last.claim u.k.target.toE2 := by
  obtain ⟨y,hy,he⟩ := h.claim₂
  rw [hy]
  refine endpoint76 W u.first u.mid u.last u.d u.e (v := v) (j := u.j) (k := u.k)
    (initial := (s.cap,s.samples)) (answers := u.answers) (target := target) ?_ ?_ ?_ h.last.2.2.1 ?_
  · rw [h.first.2.2.1]; exact h.seen₀.1
  · rw [h.mid.2.2.1]; exact h.seen₁.1
  · rw [h.last.2.2.1]; exact he
  · rw [h.first.2.2.1,h.mid.2.2.1]; exact eq

theorem Sequence.Observed.terminal (h : u.Observed L s target v a b)
    {W : Weight} (eq : W (view a b v) = v.eq.required.toE2)
    (checks : ∀ x ∈ v.samples, terminalCheck x (tailPoly v.high) = true)
    {out : Nat × Array Packed674.Sample} {stop : Cursor}
    (auth : Openings L .last u.k.next.1 v.cs (tailPoly v.high) c out stop)
    (binding : Bound .last L u.k.next.1 v.cs (X .last) (terminalPoly (tailPoly v.high)) cut c)
    (hr : ¬ Repeats 16 (X .last))
    (events : ChartsLive L X .last (fun p R => Later.issued (X .last)
      (Auth.data .last (L.take cut) u.k.next.1)
      (lastWeight W u.first u.mid u.d u.e) u.k.target.toE2 .last L p u.last R)) :
    Returned L X .last cut u.k (lastWeight W u.first u.mid u.d u.e) v.cs
      (terminalPoly (tailPoly v.high)) := by
  obtain ⟨p,live,run⟩ := events
  have hd : (terminalPoly (tailPoly v.high)).natDegree ≤ Later.degree .last := by
    rw [tailPoly,Columns14.terminal_eq]
    exact Nat.le_sub_one_of_lt (Basis.message_lt (by decide) (by decide) _)
  have holds : passes u.last.last.out (m := 0) (fun _ => terminalPoly (tailPoly v.high)) := by
    rw [h.out₂]
    exact terminal_passes (by simp [tailPoly,Columns14.terminalPad])
      (Array.all_eq_true.mpr (fun _ hi => checks _ (Array.getElem_mem hi)))
  have res := Later.from_openings .last (X .last) _ _ u.last h.last auth binding
    (fun ne => (ne rfl).elim) (fun _ z => eval132_spec z _ (by simp [tailPoly,Columns14.terminalPad]))
    hr hd holds (h.endpoint eq) p live run
  rw [h.last.2.1] at res
  exact res

end
end Trial.Entry.Opening.Trace
