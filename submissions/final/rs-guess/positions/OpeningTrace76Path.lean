import OpeningTrace76Run

-- Adapt the release reader lemmas to the recovered public multipath.
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

-- Paths use the actual variable-width parent queries. This statement
-- deliberately makes no collision or uniqueness assumption.
inductive Linked (l : Layer) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked l root L 1 root
  | left {i a b h} : (pair l i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i) a
  | right {i a b h} : (pair l i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i+1) b

theorem Linked.positive {l : Layer} {L : Log} {root d : Digest} {i : Nat}
    (h : Linked l root L i d) : 0 < i := by
  induction h <;> omega


def Valid (l : Layer) (root : Digest) (L : Log) (xs : Live) :=
  ∀ x ∈ xs, Linked l root L x.1 x.2

variable {l : Layer} {root : Digest} {L : Log} {i : Nat} {d : Digest} {xs ys : Live}

theorem insert_valid (e : Layer.insert i d xs = some ys) (v : Valid l root L ys) :
    Linked l root L i d ∧ Valid l root L xs := by
  induction xs generalizing ys with
  | nil => simp [Layer.insert] at e; subst ys; exact ⟨v (i,d) (.head _), by simp [Valid]⟩
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    rw [Layer.insert] at e
    split at e
    · cases e; exact ⟨v _ (.head _),fun x hx => v x (.tail _ hx)⟩
    split at e
    · next eq =>
        split at e
        · next h => cases e; subst j; rw [beq_iff_eq.mp h]; exact ⟨v _ (.head _),v⟩
        · contradiction
    cases he : Layer.insert i d xs with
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
    · simp [sibling,hj,guard] at e
      split at e <;> simp_all

theorem ascend_valid {buf : ByteArray} {n k stop : Nat}
    (e : (ascend l root buf n xs k).runLog L = some (some stop)) :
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

end Trial.Entry.Opening.Trace.Auth
