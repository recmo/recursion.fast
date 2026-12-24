private abbrev WidthSite := Position 0

private theorem filter_width {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∀ x ∈ s.filter p, p x := fun _ hx => (mem_filter.mp hx).2

private theorem count_width [Fintype Word] (hw : Fintype.card Word = 2^64) (W N e : Nat)
    (cover : Guess.Cover 8388608 (2^64) 32773 130000 N W
      (((e:ℝ)/1000000) * (32774 : ℕ)))
    (s : Finset (WidthSite → Word)) (wit : ∀ x ∈ s, WidthWitness embed x W N e) :
    s.card * 2^258 ≤ Fintype.card (WidthSite → Word) := by
  apply Guess.count_witnesses (I := Word) (J := WidthSite) embed _ s wit
  rw [hw,show Fintype.card WidthSite = 8388608 from Fintype.card_fin _]
  exact cover

private theorem combine_three {Ω : Type} [Fintype Ω] (s a b c : Finset Ω)
    (sub : s ⊆ a ∪ b ∪ c)
    (ha : a.card * 2^258 ≤ Fintype.card Ω)
    (hb : b.card * 2^258 ≤ Fintype.card Ω)
    (hc : c.card * 2^258 ≤ Fintype.card Ω) :
    s.card * 2^256 ≤ Fintype.card Ω := by
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le a b) c.card))
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 4)
  rw [Nat.mul_assoc,show 2^256 * 4 = (2:Nat)^258 by decide]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact (Nat.add_le_add (Nat.add_le_add ha hb) hc).trans (by omega)

/-- Three width regimes, each with at most 64 trials of the band union.
The single selected prefix determines which cover applies. -/
private theorem marked_width [Fintype Word] (hw : Fintype.card Word = 2^64) :
    (univ.filter (MarkedFamily (l := 0))).card * 2^256 ≤ Fintype.card (WidthSite → Word) := by
  suffices count : ∀ s : Finset (WidthSite → Word), (∀ x ∈ s, MarkedFamily (l := 0) x) →
      s.card * 2^256 ≤ Fintype.card (WidthSite → Word) from
    count _ (filter_width univ (MarkedFamily (l := 0)))
  intro s bad
  let event := fun W N e => s.filter fun x => WidthWitness embed x W N e
  have bound (W N e : Nat) (cover : Guess.Cover 8388608 (2^64) 32773 130000 N W
      (((e:ℝ)/1000000) * (32774 : ℕ))) :
      (event W N e).card * 2^258 ≤ Fintype.card (WidthSite → Word) :=
    count_width hw W N e cover _ (fun _ hx => (mem_filter.mp hx).2)
  refine combine_three s _ _ _ ?_ (bound 65548 7162 81951 Guess.W65548.certifiedCover)
    (bound 114709 229213 81951 Guess.W114709.certifiedCover)
    (bound 8388608 8131372 38773 Guess.W8388608.certifiedCover)
  intro x hx
  obtain ⟨D,raw,inj,sub,size,overlap,shared⟩ := (bad x hx).shared
  have cases' := width_witness_of_marks embed x D inj raw sub size (by
    intro i j h
    refine le_trans (card_le_card ?_) (overlap i j h)
    intro b hb
    simp only [mem_inter] at hb ⊢
    exact hb)
    (fun _ e => shared e) (Fintype.card_fin _) (Fintype.card_fin _)
  simp only [event,mem_union,mem_filter,hx,true_and]
  exact or_assoc.mpr cases'
