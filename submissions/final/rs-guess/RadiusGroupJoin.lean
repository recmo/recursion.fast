import RadiusGroupSigns

namespace RadiusCollect

theorem signs_join {x y : Entry} (a : Signs x) (b : Signs y) : Signs (join x y) := by
  refine ⟨add_nonneg a.1 b.1,?_,?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (a.2.1 z) (b.2.1 z)
  · intro z hz
    exact (List.mem_append.mp hz).elim (a.2.2 z) (b.2.2 z)

theorem signs_put {x : Entry} (a : Signs x) (xs : List Entry)
    (b : ∀ y ∈ xs, Signs y) : ∀ y ∈ put x xs, Signs y := by
  induction xs with
  | nil => simpa [put] using a
  | cons y ys ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp b
    rw [put]
    split
    · exact List.forall_mem_cons.mpr ⟨signs_join a h,t⟩
    · exact List.forall_mem_cons.mpr ⟨h,ih t⟩

theorem signs_merge (bs : List Block) (ok : ∀ b ∈ bs, Correct b) :
    ∀ x ∈ merge bs, Signs x := by
  induction bs with
  | nil => simp [merge]
  | cons b bs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    apply signs_put (x:=singleton b) _ (merge bs) (ih t)
    exact ⟨h.1,by simpa [singleton,Negative] using h.2.1,by simpa [singleton,Negative] using h.2.2⟩

theorem signs_plans (ps : List Plan) (ok : ∀ p ∈ ps, ∀ b ∈ p.rows, Correct b) :
    ∀ x ∈ merge (combine ps).rows, Signs x := by
  apply signs_merge
  induction ps with
  | nil => simp [combine]
  | cons p ps ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    intro b hb
    exact (List.mem_append.mp hb).elim (h b) (ih t b)

end RadiusCollect
#print axioms RadiusCollect.signs_plans
