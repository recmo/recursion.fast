import PackedTree

namespace Packed674.Layer
open RecursionFast

-- Paths use the actual variable-width parent queries. This statement
-- deliberately makes no collision or uniqueness assumption.
inductive Linked (l : Layer) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked l root L 1 root
  | left {i a b h} : (l.pair i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i) a
  | right {i a b h} : (l.pair i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i+1) b

def Valid (l : Layer) (root : Digest) (L : Log) (xs : Live) :=
  ∀ x ∈ xs, Linked l root L x.1 x.2

variable {l : Layer} {root : Digest} {L : Log} {i : Nat} {d : Digest} {xs ys : Live}

theorem insert_valid (e : insert i d xs = some ys) (v : Valid l root L ys) :
    Linked l root L i d ∧ Valid l root L xs := by
  induction xs generalizing ys with
  | nil => simp [insert] at e; subst ys; exact ⟨v (i,d) (.head _), by simp [Valid]⟩
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    rw [insert] at e
    split at e
    · cases e; exact ⟨v _ (.head _),fun x hx => v x (.tail _ hx)⟩
    split at e
    · next eq =>
        split at e
        · next h => cases e; subst j; rw [beq_iff_eq.mp h]; exact ⟨v _ (.head _),v⟩
        · contradiction
    cases he : insert i d xs with
    | none => simp [he] at e
    | some zs =>
      simp [he] at e
      subst ys
      obtain ⟨hd,hxs⟩ := ih he (fun x hx => v x (.tail _ hx))
      refine ⟨hd, ?_⟩
      intro x hx
      cases hx with
      | head => exact v _ (.head _)
      | tail _ h => exact hxs _ h

theorem sibling_valid {w j k k' : Nat} {buf : ByteArray}
    (e : sibling w j xs buf k = some (d,ys,k'))
    (v : Valid l root L ys) (h : Linked l root L j d) : Valid l root L xs := by
  match xs with
  | [] => simp [Valid]
  | (u,a)::rest =>
    by_cases hj : u = j
    · subst u
      simp [sibling] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp [Valid,h] at v ⊢
      exact v
    · by_cases hb : k+w ≤ buf.size <;> simp [sibling,hj,hb] at e
      rw [e.2.1]; exact v

theorem query_inv {α : Type} {q : ByteArray} {f : Digest → OProg α} {z : α}
    (e : (OProg.query q f).runLog L = some z) :
    ∃ h, (q,h) ∈ L ∧ (f h).runLog L = some z := by
  rw [OProg.runLog] at e
  cases he : L.find? (fun x => decide (x.1 = q)) with
  | none => simp [he] at e
  | some x =>
    have h := List.find?_some he
    simp at h
    subst q
    exact ⟨x.2, List.mem_of_find?_eq_some he, by simpa [he] using e⟩

theorem ascend_valid {buf : ByteArray} {n k stop : Nat}
    (e : (l.ascend root buf n xs k).runLog L = some (some stop)) :
    Valid l root L xs := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [ascend,OProg.runLog] at e
  | succ n ih =>
    match xs with
    | [] => simp [Valid]
    | (i,d)::rest =>
      rw [ascend] at e
      split at e
      · next hi =>
        simp [OProg.runLog] at e
        obtain ⟨⟨rfl,rfl⟩,_⟩ := e
        subst i
        simp [Valid, Linked.top]
      dsimp only at e
      split at e
      · simp [OProg.runLog] at e
      next s tail k' hs =>
        obtain ⟨h,hh,hr⟩ := query_inv e
        split at hr
        · simp [OProg.runLog] at hr
        next zs hz =>
          obtain ⟨hp,ht⟩ := insert_valid hz (ih hr)
          have pair : Linked l root L i d ∧
              Linked l root L (if i % 2 == 0 then i+1 else i-1) s := by
            split at hh <;> rename_i hm
            · simp [hm]; simp at hm
              convert And.intro (Linked.left hh hp) (Linked.right hh hp) using 2 <;> omega
            · simp [hm]; simp at hm
              convert And.intro (Linked.right hh hp) (Linked.left hh hp) using 2 <;> omega
          have hv := sibling_valid hs ht pair.2
          simp [Valid,pair.1] at hv ⊢
          exact hv

def Opened (l : Layer) (root : Digest) (L : Log) (p : Nat) (row : ByteArray) :=
  p < l.count ∧ row.size = 256 ∧ ∃ d, (row ++ l.header (l.leaf p),d) ∈ L ∧
    Linked l root L (l.leaf p) d

theorem hashRows_valid {buf : ByteArray} {k stop : Nat} {rows : List (Nat × ByteArray)}
    (e : (l.hashRows root buf k rows xs).runLog L = some (some stop)) :
    Valid l root L xs ∧ ∀ x ∈ rows, Opened l root L x.1 x.2 := by
  induction rows generalizing xs with
  | nil => exact ⟨ascend_valid (by rw [hashRows] at e; exact e), by simp⟩
  | cons x rows ih =>
    obtain ⟨p,row⟩ := x
    rw [hashRows] at e
    split at e
    · next hp =>
      obtain ⟨d,hd,hr⟩ := query_inv e
      split at hr
      · next ys hy =>
        obtain ⟨vy,vr⟩ := ih hr
        obtain ⟨hl,vx⟩ := insert_valid hy vy
        refine ⟨vx,?_⟩
        intro x hx
        cases hx with
        | head => exact ⟨hp.1,hp.2,d,hd,hl⟩
        | tail _ h => exact vr _ h
      · simp [OProg.runLog] at hr
    · simp [OProg.runLog] at e

theorem check_valid {buf : ByteArray} {k stop : Nat} {rows : List (Nat × ByteArray)}
    (e : (l.check root rows buf k).runLog L = some (some stop)) :
    rows.length = l.draws ∧ ∀ x ∈ rows, Opened l root L x.1 x.2 := by
  unfold check at e
  split at e
  · next h => exact ⟨h.1,(hashRows_valid e).2⟩
  · simp [OProg.runLog] at e
end Packed674.Layer
