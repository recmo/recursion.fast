/-- Keep the physical length and log pointer on the machine tape. Only
    the fixed-size prefix is used in the chain's target function. -/
def sparseVirtual (π front : Proof) :=
  virtualPrefix (sparseRestore π) front ++ π.extract 18264 π.size

theorem sparse_min (π : Proof) (hp : 17248 ≤ π.size) : 17248 ≤ (sparseRestore π).size := by
  obtain ⟨ha,hb,hc⟩ := sparse_sizes π hp
  simp only [sparseRestore,ByteArray.size_append,ha,hb,hc]
  omega

theorem sparse_answers {π front : Proof} (hp : 17248 ≤ π.size) (hf : front.size = 7224)
    {L : Log} {M : Array Word} (h : Answers L (sparseVirtual π front) M) :
    Answers L (virtual (sparseRestore π) front) M := by
  have len := virtualPrefix_size (sparse_min π hp) hf
  have same : target (sparseVirtual π front) = target (virtual (sparseRestore π) front) := by
    funext p st
    have fit : (span p).1 + (span p).2 ≤
        (virtualPrefix (sparseRestore π) front).size := by
      rw [len]
      exact (span_valid p).2.2
    unfold target
    split
    · rfl
    · rw [piece,piece,sparseVirtual,virtual,
        ByteArray.extract_append_left_exact _ _ _ _ fit,ByteArray.extract_append_left_exact _ _ _ _ fit]
  unfold Answers at h ⊢
  rwa [← same]
