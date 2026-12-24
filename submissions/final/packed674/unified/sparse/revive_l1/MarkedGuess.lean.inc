/-- A single boosted cover counts the chosen marked sublist directly.
The prefix bound is the cardinality of the entire evaluation domain. -/
private theorem marked_guess [Fintype Word] (hw : Fintype.card Word = 2^64)
    (l : Fin 3) (N p r e : Nat)
    (cover : Guess.Cover (domainSize l) (2^64) (Packed674.Recovery.degree l)
      (agreement l) N (domainSize l)
      (((e : ℝ) / 1000000) * (Packed674.Recovery.degree l + 1 : Nat)))
    (hp : 0 < p) (pos : 0 < N) (ak : Packed674.Recovery.degree l + 1 ≤ agreement l)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p +
      1 / ((Packed674.Recovery.degree l + 1 : Nat) : ℝ) ≤ (e:ℝ) / 1000000)
    (suff : domainSize l * (Packed674.Recovery.degree l + 1) ≤ r * agreement l)
    (keep : N * r ^ (p+1) ≤ (2^listBits l+1) * (Packed674.Recovery.degree l+1) ^ (p+1)) :
    (univ.filter (fun x : Position l → Word => MarkedFamily x)).card * 2^256 ≤
      Fintype.card (Position l → Word) := by
  have sites : Fintype.card (Position l) = domainSize l := Fintype.card_fin _
  have labels : Fintype.card (Label l) = 2^listBits l+1 := Fintype.card_fin _
  rw [← sites] at suff
  rw [← labels] at keep
  refine le_trans (Nat.mul_le_mul_left _ (by decide : 2^256 ≤ (2:Nat)^258))
    (Guess.count_witnesses (I := Word) (J := Position l) (W := domainSize l)
      (d := Packed674.Recovery.degree l) (m := agreement l) (N := N)
      (ε := ((e:ℝ) / 1000000) * (Packed674.Recovery.degree l + 1 : Nat))
      embed (by rw [sites, hw]; exact cover) _ ?_)
  intro x hx
  obtain ⟨D,raw,inj,sub,size,overlap,shared⟩ := (mem_filter.mp hx).2.shared
  obtain ⟨P,q,w⟩ := witness_of_marks (d := Packed674.Recovery.degree l)
    (ε := (e:ℝ)/1000000) embed x D inj raw sub size (by
      intro i j h
      refine le_trans (card_le_card ?_) (overlap i j h)
      intro b hb
      simp only [mem_inter] at hb ⊢
      exact hb)
    (fun _ f => shared f) p r hp pos ak margin suff keep
  exact ⟨P,q,(card_le_univ P).trans sites.le,w⟩
