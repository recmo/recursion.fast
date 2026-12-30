import Matrix

namespace Trial
open RecursionFast

/-- Answers consumed in order, even when a signed trace repeats a query. -/
def expanded (x : Nat) (ds : List Digest) : List Nat :=
  x :: ds.map (fun d => number ⟨d.toArray⟩)

def links : Nat → List Digest → Trace
  | _, [] => []
  | x, d :: ds => (bytes 32 x, d) :: links (number ⟨d.toArray⟩) ds

theorem links_length (x : Nat) (ds : List Digest) : (links x ds).length = ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [links, List.length_cons, ih]

theorem chain_seq {α : Type} (x : Nat) (ds : List Digest) (tail : Trace)
    (k : List Nat → OProg α) :
    ((chain ds.length x).bind k).runSeq (links x ds ++ tail) =
      (k (expanded x ds)).runSeq tail := by
  induction ds generalizing x k with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons, chain, OProg.bind, links, List.cons_append,
      OProg.runSeq, ite_true]
    rw [OProg.bind_assoc]
    exact ih _ (fun ys => k (x :: ys))

theorem reveal_seq {α : Type} (wire : ByteArray) (size : wire.size = 59)
    (fit : number wire < 2^472) (a b : List Digest) (ha : a.length = 6)
    (hb : b.length = 3) (tail : Trace) (k : Option (Array Nat × Array Nat) → OProg α) :
    let p := unpack 20 20 (number wire)
    ((reveal 20 20 7 4 wire).bind k).runSeq (links p.1 a ++ links p.2 b ++ tail) =
      (k (some ((expanded p.1 a).toArray, (expanded p.2 b).toArray))).runSeq tail := by
  dsimp only
  unfold reveal
  simp only [size, show (512-20-20+7)/8 = 59 by decide,
    show 512-20-20 = 472 by decide, ge_iff_le,
    Nat.not_le.mpr fit, List.append_assoc]
  rw [ite_eq_right (by decide : ¬ ((59 != (59:Nat)) || decide False) = true)]
  rw [OProg.bind_assoc, show 7-1 = a.length by omega, chain_seq]
  rw [OProg.bind_assoc, show 4-1 = b.length by omega, chain_seq]
  rfl

theorem chain_accepted {α : Type} (x n : Nat) (k : List Nat → OProg α)
    (tr : Trace) (v : α) (h : ((chain n x).bind k).runSeq tr = some v) :
    ∃ ds tail, ds.length = n ∧ tr = links x ds ++ tail ∧
      (k (expanded x ds)).runSeq tail = some v := by
  induction n generalizing x k tr with
  | zero => exact ⟨[], tr, rfl, rfl, h⟩
  | succ n ih =>
    cases tr with
    | nil => simp [chain, OProg.bind, OProg.runSeq] at h
    | cons entry tr =>
      obtain ⟨q,d⟩ := entry
      simp only [chain, OProg.bind, OProg.runSeq] at h
      split at h
      next he =>
        subst q
        rw [OProg.bind_assoc] at h
        obtain ⟨ds, tail, hn, ht, hv⟩ := ih _ _ _ h
        exact ⟨d :: ds, tail, by simp [hn], by simp [links, ht], hv⟩
      next => contradiction

theorem reveal_iff {α : Type} (wire : ByteArray) (size : wire.size = 59)
    (fit : number wire < 2^472) (tr : Trace) (k : Option (Array Nat × Array Nat) → OProg α)
    (v : α) :
    let p := unpack 20 20 (number wire)
    ((reveal 20 20 7 4 wire).bind k).runSeq tr = some v ↔
      ∃ (a b : List Digest) (tail : Trace), a.length = 6 ∧ b.length = 3 ∧
        tr = links p.1 a ++ links p.2 b ++ tail ∧
        (k (some ((expanded p.1 a).toArray,(expanded p.2 b).toArray))).runSeq tail = some v := by
  dsimp only
  constructor
  · intro h
    unfold reveal at h
    simp only [size, show (512-20-20+7)/8 = 59 by decide,
      show 512-20-20 = 472 by decide, ge_iff_le, Nat.not_le.mpr fit] at h
    rw [ite_eq_right (by decide : ¬ ((59 != (59:Nat)) || decide False) = true),
      OProg.bind_assoc] at h
    obtain ⟨a, rest, ha, hr, hrest⟩ := chain_accepted _ _ _ _ _ h
    rw [OProg.bind_assoc] at hrest
    obtain ⟨b, tail, hb, ht, hv⟩ := chain_accepted _ _ _ _ _ hrest
    exact ⟨a,b,tail,ha,hb,by rw [hr,ht,List.append_assoc],hv⟩
  · rintro ⟨a,b,tail,ha,hb,rfl,h⟩
    rw [reveal_seq wire size fit a b ha hb tail k]
    exact h

/-- For a functional oracle, every public continuation equals the corresponding
    answer in any consistent signed trace. Arbitrary signed traces need not have
    this property, so this lemma is specific to the specialized branch. -/
theorem chain_consistent (H : ByteArray → Digest) (x : Nat) (ds : List Digest)
    (ok : ∀ e ∈ links x ds, H e.1 = e.2) :
    (chain ds.length x).run H = expanded x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    have hd : H (bytes 32 x) = d := ok _ (List.mem_cons_self ..)
    simp only [List.length_cons, chain, OProg.run, OProg.run_bind, hd]
    rw [ih _ (fun e h => ok e (List.mem_cons_of_mem _ h))]
    rfl

theorem chainQueries (H : ByteArray → Digest) (x n : Nat) :
    ((chain n x).queries H).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [chain,OProg.queries,OProg.queries_bind,List.append_nil,List.length_cons,ih]

theorem limit {α : Type} (H : ByteArray → Digest) (wire : ByteArray)
    (k : Option (Array Nat × Array Nat) → OProg α)
    (budget : ∀ v, ((k v).queries H).length ≤ 16375) :
    (((reveal 20 20 7 4 wire).bind k).queries H).length ≤ 16384 := by
  rw [OProg.queries_bind, List.length_append]
  have cost : ((reveal 20 20 7 4 wire).queries H).length ≤ 9 := by
    unfold reveal
    split
    · simp [OProg.queries]
    · simp only [OProg.queries_bind, OProg.queries, List.append_nil, List.length_append,
        chainQueries]
      decide
  exact Nat.add_le_add cost (budget _)

end Trial
