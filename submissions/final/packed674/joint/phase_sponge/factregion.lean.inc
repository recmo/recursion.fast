/-- Cache the low suffixes used by short aligned pieces and split the
    remaining coordinates into chunks of at most seven bits. -/
private structure RegionCache where
  low : Array (Array FE2)
  mid : Array FE2
  high : Array FE2

private def regionCache (p : List FE2) : RegionCache :=
  ⟨Array.ofFn (n := 8) fun l => eqKernelAFB ((p.take 7).drop l.1),
   eqKernelAFB ((p.drop 7).take 7), eqKernelAFB ((p.drop 14).take 7)⟩

private def regionRead (p : List FE2) (c : RegionCache) (l w : ℕ) : FE2 :=
  if l ≤ 7 ∧ 7 ≤ p.length ∧ p.length ≤ 21 then
    let width := 2 ^ (7 - l)
    let low := (c.low.getD l #[]).getD (w % width) 0
    if p.length = 7 then low
    else
      let v := w / width
      m2B low (m2B (c.mid.getD (v % 2 ^ (min 7 (p.length - 7))) 0)
                   (c.high.getD ((v / 128) % 2 ^ (p.length - 14)) 0))
  else eqAtFB (p.drop l) w

private theorem regionRead_eq (p : List FE2) :
    regionRead p (regionCache p) = fun l w => eqAtFB (p.drop l) w := by
  funext l w
  unfold regionRead
  split
  · rename_i h
    have lookup (a : List FE2) (w : ℕ) :
        (eqKernelAFB a).getD (w % 2 ^ a.length) 0 = eqAtF a w := by
      rw [eqKernelAFB_getD_lt0 _ _ (Nat.mod_lt _ (by positivity)), ← eqAtF_mod]
    have lowlen : ((p.take 7).drop l).length = 7 - l := by simp; omega
    have low : ((regionCache p).low.getD l #[]).getD (w % 2 ^ (7-l)) 0 =
        eqAtF ((p.take 7).drop l) w := by
      unfold regionCache
      dsimp only
      rw [getD_ofFn 8 _ #[] l (by omega), ← lowlen, lookup]
    dsimp only
    rw [low, eqAtFB_eq]
    split
    · rename_i hp
      rw [List.take_of_length_le (by omega : p.length ≤ 7)]
    · have join : p.drop l = (p.take 7).drop l ++ p.drop 7 := by
        conv_lhs => rw [← List.take_append_drop 7 p, List.drop_append_of_le_length (by simp; omega)]
      conv_rhs => rw [join, eqAtF_append, lowlen]
      rw [m2B_mul, m2B_mul]
      apply congrArg (eqAtF ((p.take 7).drop l) w * ·)
      generalize w / 2 ^ (7-l) = v
      have mid := lookup ((p.drop 7).take 7) v
      have high := lookup ((p.drop 14).take 7) (v / 128)
      simp only [List.length_take, List.length_drop, List.take_of_length_le
        (by simp; omega : (p.drop 14).length ≤ 7)] at mid high
      unfold regionCache
      dsimp only
      rw [mid, List.take_of_length_le (by simp; omega : (p.drop 14).length ≤ 7), high]
      conv_rhs => rw [← List.take_append_drop 7 (p.drop 7), eqAtF_append, List.drop_drop]
      by_cases hp : p.length ≤ 14
      · simp [List.drop_eq_nil_of_le hp]
      · rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        rfl
  · rfl
