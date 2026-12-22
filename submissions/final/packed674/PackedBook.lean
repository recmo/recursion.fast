import PackedCutoff

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

def blank : Ledger := ⟨false,[]⟩

-- A choice is made from the prefix and current request, before seeing
-- its answer. The first request is reserved for the domain charge.
structure Action (L : Log) (q : ByteArray) where
  response : Digest → Ledger
  price : Issued L q (fun a => (response a).value)

abbrev Policy := ∀ L q, Action L q

def Action.skip (L : Log) (q : ByteArray) : Action L q :=
  ⟨fun _ => blank,by simpa [blank,Ledger.value,reserve] using (Issued.none (L := L) (q := q))⟩

def Action.field {L q} (chain : Chain L q) (price : Nat) (bad : Finset E2)
    (bound : bad.card ≤ price) : Action L q :=
  ⟨fun a => ⟨decide (a ∈ Wire.charged price bad),[]⟩,by
    simpa [Ledger.value,reserve] using Issued.field chain price bad bound⟩

def Action.pair {L q} (chain : Chain L q) (price : Nat) (bad : Finset (E2 × E2))
    (bound : bad.card ≤ price*2^128) : Action L q :=
  ⟨fun a => ⟨false,[pairPending (digestBytes a ++ ByteArray.empty) (Wire.pairCharge price bad) a]⟩,
    by simpa [Ledger.value,reserve,pending_pair] using Issued.pair chain price bad bound⟩

def due (ps : List Pending) (q : ByteArray) (a : Digest) :=
  ∃ p ∈ ps, q = p.query ∧ 1 ≤ p.loss a

def unpaid (ps : List Pending) (q : ByteArray) :=
  ps.filter (fun p => decide (q ≠ p.query))

def post (b : Ledger) (q : ByteArray) (a : Digest) (new : Ledger) : Ledger :=
  ⟨b.failed || new.failed || decide (due b.pending q a),unpaid b.pending q ++ new.pending⟩

theorem due_cost {ps : List Pending} {q : ByteArray} {a : Digest}
    (h : due ps q a) : 1 ≤ settle ps q a := by
  obtain ⟨p,hp,rfl,hp'⟩ := h
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    rw [settle,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|hm
    · exact le_trans (by simpa [Pending.after] using hp') le_self_add
    · exact (ih hm).trans le_add_self

theorem unpaid_cost (ps : List Pending) (q : ByteArray) (a : Digest) :
    reserve (unpaid ps q) ≤ settle ps q a := by
  induction ps with
  | nil => simp [unpaid,reserve,settle]
  | cons p ps ih =>
    by_cases h : q = p.query
    · simpa [unpaid,reserve,settle,h] using (ih.trans (show settle ps q a ≤ p.after q a + settle ps q a from le_add_self))
    · simpa [unpaid,reserve,settle,h,Pending.after] using add_le_add_right ih p.mean

theorem post_bound (b : Ledger) (q : ByteArray) (a : Digest) (new : Ledger)
    (hb : b.failed = false) :
    (post b q a new).value ≤ settle b.pending q a + new.value := by
  by_cases hn : new.failed = true
  · simp [post,Ledger.value,hn]
  by_cases hd : due b.pending q a
  · simpa [post,Ledger.value,hd,hn,hb] using
      (due_cost hd).trans (show settle b.pending q a ≤ settle b.pending q a + reserve new.pending from le_self_add)
  · simpa [post,Ledger.value,hd,hn,hb,reserve] using
      add_le_add_left (unpaid_cost b.pending q a) (reserve new.pending)

def account (policy : Policy) (L : Log) : Ledger :=
  L.reverseRecOn blank fun prev e b =>
    if prev = [] then blank else post b e.1 e.2 ((policy prev e.1).response e.2)

theorem account_add (policy : Policy) (L : Log) (q : ByteArray) (a : Digest) :
    account policy (L ++ [(q,a)]) =
      if L = [] then blank else post (account policy L) q a ((policy L q).response a) := by
  simp [account,List.reverseRecOn]

attribute [local irreducible] Lvm6.Balanced.PackedTable.risk
set_option linter.constructorNameAsVariable false in
theorem accounted (policy : Policy) : Accounted (account policy) where
  initial := by simp [account,List.reverseRecOn,blank,Ledger.value,reserve]
  seed := by
    intro q a _
    simpa only [List.nil_append] using
      (show (account policy ([] ++ [(q,a)])).value = 0 by rw [account_add]; simp [blank,Ledger.value,reserve])
  transition := by
    intro L q ne _ _ h _
    refine ⟨_,(policy L q).price,fun a _ => ?_⟩
    rw [account_add,ite_eq_right ne]
    exact post_bound _ _ _ _ (Ledger.live (lt_of_le_of_lt le_self_add h)).1

end
end Packed674.Machine
