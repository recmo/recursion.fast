import OpeningTrace76Keyed

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Balanced Table Finset Opening76Bank
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (Future Quiet Test Dispatch schedule selectTest chooseTest)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit

abbrev Events := ∀ u : Assignment keys, Fin (maskLimit u) → Log → ByteArray → Log → Ordinary

variable (e : Events) (u : Assignment keys) (i : Fin (maskLimit u)) (L : Log) (q : ByteArray)

def base : Dispatch := fun pre q t =>
  if classify q = none then (e u i pre q t).val else Test.skip

def issue : Dispatch :=
  if i = primary u then Route.overlay (points u) (polynomials (points u)) (base e u i)
  else base e u i

def plans : Plans := fun u i => schedule (Route.dispatch (issue e u i))

theorem primary_plan :
    plans e u (primary u) = plan (points u) (polynomials (points u)) (base e u (primary u)) := by
  rw [plans,issue,ite_eq_left rfl]
  rfl

theorem selected (f : Dispatch) :
    selectTest (Route.dispatch f) L q = Test.skip ∨
      ∃ t, selectTest (Route.dispatch f) L q = f L q t := by
  unfold selectTest chooseTest
  split_ifs with h ex
  · have eq := ex.choose_spec
    change ex.choose = if Route.Chain L q then f L q (Route.history L q) else Test.skip at eq
    rw [eq]
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

theorem base_clean (t : Log) :
    (base e u i L q t).excess = 0 ∧ ∀ a, Away ((base e u i L q t).run a) := by
  rw [base]
  split
  · exact (e u i L q t).property
  · exact ⟨rfl,fun _ => True.intro⟩

theorem overlay_or_base (t : Log) :
    issue e u i L q t = base e u i L q t ∨
      i = primary u ∧ q.size ≤ 40 ∧
        ∃ l, issue e u i L q t = Route.drawTest (points u) (polynomials (points u)) l L t := by
  unfold issue
  split
  · simp only [Route.overlay]
    split
    · split
      · exact .inr ⟨by assumption,by assumption,.first,rfl⟩
      split
      · exact .inr ⟨by assumption,by assumption,.middle,rfl⟩
      split
      · exact .inr ⟨by assumption,by assumption,.last,rfl⟩
      · exact .inl rfl
    · exact .inl rfl

  · exact .inl rfl

theorem plans_separate : Separate (plans e u i) := by
  apply separate_of_away
  · intro pre r a
    change Away ((selectTest (Route.dispatch (issue e u i)) pre r).run a)
    rcases selected pre r (issue e u i) with eq|⟨t,eq⟩
    · rw [eq]; exact True.intro
    rw [eq]
    rcases overlay_or_base e u i pre r t with same|⟨_,_,_,same⟩
    · rw [same]; exact (base_clean e u i pre r t).2 a
    · rw [same]; exact draw_away ..
  intro pre r a key
  have short : ¬ (Quiet pre r ∧ 32 ≤ r.size) := by rw [key_length key]; omega
  simp only [plans,Machine.schedule,selectTest,ite_eq_right short,Test.skip]

theorem excess_le : ∑ j, (plans e u j).excess L q ≤ logExcess L := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (primary u))]
  have other : ∀ j ∈ (Finset.univ : Finset (Fin (maskLimit u))).erase (primary u),
      (plans e u j).excess L q = 0 := by
    intro j hj
    change (selectTest (Route.dispatch (issue e u j)) L q).excess = 0
    rcases selected L q (issue e u j) with eq|⟨t,eq⟩
    · rw [eq]; rfl
    rw [eq,issue,ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact (base_clean e u j L q t).1
  rw [Finset.sum_eq_zero other,add_zero]
  let k := primary u
  change (selectTest (Route.dispatch (issue e u k)) L q).excess ≤ _
  rcases selected L q (issue e u k) with eq|⟨t,eq⟩
  · rw [eq]; exact zero_le
  rw [eq]
  rcases overlay_or_base e u k L q t with same|⟨_,_,_,same⟩
  · rw [same,(base_clean e u k L q t).1]; exact zero_le
  · rw [same]; exact Auth.test_excess ..

theorem merkle_size {q : ByteArray} (h : classify q ≠ none) : Opening76Bank.IsMerkleSize q.size := by
  obtain ⟨⟨b,t,d,j,w⟩,eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (classify_bounds eq).2.2.2.2

theorem merkle_skip (h : classify q ≠ none) (a : Digest) :
    (plans e u i).issue L q a = .done false := by
  change (selectTest (Route.dispatch (issue e u i)) L q).run a = _
  rcases selected L q (issue e u i) with eq|⟨t,eq⟩
  · rw [eq]; rfl
  rw [eq]
  rcases overlay_or_base e u i L q t with same|⟨_,sm,_⟩
  · rw [same,base,ite_eq_right h]; rfl
  · exact (Nat.not_lt_of_ge sm (merkle_size h).gt_request).elim

end
end Packed674.Opening76Domain
