import PackedVector

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6.Balanced
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

theorem section_mem {n : Nat} {A : Finset (Draw (n+1))} {x : Draw (n+1)} (hx : x ∈ A) :
    Fin.tail x ∈ sectionAt A (x 0) :=
  mem_filter.mpr ⟨mem_univ _,by rw [Fin.cons_self_tail]; exact hx⟩

theorem follow_run {n : Nat} {A : Finset (Draw n)} {x : Draw n} (hx : x ∈ A)
    {L tail : Log} {q : ByteArray} {a : Digest}
    (clean : ¬FullBad ((L ++ [(q,a)]) ++ tail))
    (seen : Recorded ((L ++ [(q,a)]) ++ tail) (digestBytes a) x) :
    run (follow A a) tail = .done true := by
  induction n generalizing L tail q a with
  | zero =>
    rw [follow,run_done,decide_eq_true (show A.Nonempty from ⟨x,hx⟩)]
  | succ n ih =>
    rw [Recorded] at seen
    have later := answer_later clean (b := x 0) (by rw [ByteArray.append_empty]; exact seen.1)
    rw [ByteArray.append_empty] at later
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem later
    have un : (((L ++ [(q,a)]) ++ (xs ++ (digestBytes a,x 0)::ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append,List.nodup_append] at un
    rw [follow,run_answer _ _ _ _ _ un.2.1]
    refine ih (section_mem hx) (L := L ++ [(q,a)] ++ xs) (q := digestBytes a) ?_ ?_
    · simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using clean
    · simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using seen.2

theorem vector_escape {n : Nat} (A : Finset (Draw (n+1))) {x : Draw (n+1)}
    {p : Plan} {L tail : Log} {q : ByteArray}
    (ne : L ≠ []) (clean : ¬FullBad ((L ++ [(q,x 0)]) ++ tail))
    (live : (book p ((L ++ [(q,x 0)]) ++ tail)).failed = false)
    (selected : p.issue L q = vector A)
    (seen : Recorded ((L ++ [(q,x 0)]) ++ tail) q x) : x ∉ A := by
  intro hx
  have h := safe ne live
  rw [Recorded] at seen
  rw [selected,vector,follow_run (section_mem hx) clean seen.2] at h
  exact Bool.noConfusion h

end
end Packed674.Machine.Future
