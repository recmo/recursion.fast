/-- Continue the joint trace and the public key's multi-block leaf hash. -/
def contRowsB : List ℕ :=
  (List.range 2751).map (· + 1) ++ (List.range 31).map (3152 + ·)

theorem mem_contRowsB (i : ℕ) :
    i ∈ contRowsB ↔ (0 < i ∧ i < 2752) ∨ (3151 < i ∧ i < 3183) := by
  simp only [contRowsB, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h|h)
    · exact Or.inl ⟨i-1, by omega, by omega⟩
    · exact Or.inr ⟨i-3152, by omega, by omega⟩

theorem contRowsB_bounds29 : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 3712 := by
  intro i hi
  rw [mem_contRowsB] at hi
  omega

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 12 :=
  fun i hi ↦ ⟨(contRowsB_bounds29 i hi).1, (contRowsB_bounds29 i hi).2.trans (by norm_num)⟩

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB
  refine List.nodup_append.2 ⟨List.nodup_range.map (fun a b h ↦ by omega),
    List.nodup_range.map (fun a b h ↦ by omega), ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_range] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  omega

attribute [local irreducible] contRowsB

/-- Concatenation drops the second stream's first byte. The final padding
    words are the already constrained last two pad words of the first stream. -/
def streamWord (q : Stack) (i : ℕ) : K :=
  if i < 19758 then q (29 * 2^15 + i)
  else if i < 46782 then
    let j := 30 * 2^15 + (i - 19758)
    K.ofLane ((K.lane (q j) >>> 8) ^^^ (K.lane (q (j + 1)) <<< 56))
  else if i < 46784 then q (29 * 2^15 + (i - 27013))
  else 0

def msgB29 (q : Stack) (r l : ℕ) : K :=
  if r < 2752 then streamWord q (17*r+l)
  else if r < 3200 then xOfB q (60 + (r-2752)) l
  else if r < 3202 then xOfB q (1019 + (r-3200)) l
  else 0
