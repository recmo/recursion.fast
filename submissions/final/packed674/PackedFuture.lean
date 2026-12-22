import PackedOrdered

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

-- A finite adaptive test can span several subsequent oracle calls.
-- Different tests may be waiting for the same query.
inductive Future where
  | done (hit : Bool)
  | ask (query : ByteArray) (next : Digest → Future)

namespace Future

def risk : Future → ℝ≥0
  | .done b => if b then 1 else 0
  | .ask _ f => (∑ a, risk (f a)) / 2^256

def advance (q : ByteArray) (a : Digest) : Future → Future
  | .done b => .done b
  | .ask k f => if q = k then f a else .ask k f

def pending : Future → List Pending
  | .done _ => []
  | .ask k f => [⟨k,fun a => risk (f a)⟩]

def hit : Future → Bool
  | .done b => b
  | .ask _ _ => false

def ledger (xs : List Future) : Ledger :=
  ⟨xs.any hit,xs.flatMap pending⟩

theorem single (x : Future) : (ledger [x]).value = x.risk := by
  cases x <;> simp [ledger,Ledger.value,hit,pending,reserve,Pending.mean,risk]

theorem join (x : Future) (xs : List Future) :
    (ledger (x::xs)).value ≤ x.risk + (ledger xs).value := by
  cases x with
  | done b => cases b <;> simp [ledger,Ledger.value,hit,pending,reserve,risk]
  | ask k f =>
    by_cases h : xs.any hit = true
    · simp [ledger,Ledger.value,hit,h]
    · simp [ledger,Ledger.value,hit,h,pending,reserve,risk,Pending.mean]

theorem step (x : Future) (q : ByteArray) (a : Digest) (hx : x.hit = false) :
    (x.advance q a).risk = settle x.pending q a := by
  cases x with
  | done b => cases b <;> simp_all [hit,advance,risk,pending,settle]
  | ask k f =>
    by_cases h : q = k
    · simp [advance,h,pending,settle,Pending.after]
    · simp [advance,h,pending,settle,Pending.after,risk,Pending.mean]

theorem step_all (xs : List Future) (q : ByteArray) (a : Digest)
    (live : (ledger xs).failed = false) :
    (ledger (xs.map (advance q a))).value ≤ settle (ledger xs).pending q a := by
  induction xs with
  | nil => simp [ledger,Ledger.value,reserve,settle]
  | cons x xs ih =>
    change (x::xs).any hit = false at live
    rw [List.any_cons,Bool.or_eq_false_iff] at live
    rw [List.map_cons]
    apply (join _ _).trans
    rw [step x q a live.1]
    have eq : settle (ledger (x::xs)).pending q a =
        settle x.pending q a + settle (ledger xs).pending q a := by
      simp [settle,ledger]
    rw [eq]
    exact add_le_add le_rfl (ih live.2)

structure Plan where
  issue : Log → ByteArray → Digest → Future
  cost : ∀ L q, Issued L q (fun a => (issue L q a).risk)

def track (p : Plan) (L : Log) : List Future :=
  L.reverseRecOn [] fun pre e xs =>
    if pre = [] then [] else p.issue pre e.1 e.2 :: xs.map (advance e.1 e.2)

theorem track_add (p : Plan) (L : Log) (q : ByteArray) (a : Digest) :
    track p (L ++ [(q,a)]) =
      if L = [] then [] else p.issue L q a :: (track p L).map (advance q a) := by
  simp [track,List.reverseRecOn]

def book (p : Plan) (L : Log) := ledger (track p L)

attribute [local irreducible] Lvm6.Balanced.PackedTable.risk
set_option linter.constructorNameAsVariable false in
theorem accounted (p : Plan) : Accounted (book p) where
  initial := by simp [book,track,List.reverseRecOn,ledger,Ledger.value,reserve]
  seed := by
    intro q a _
    have nil : track p [(q,a)] = [] := by simpa using track_add p [] q a
    simp [book,nil,ledger,Ledger.value,reserve]
  transition := by
    intro L q ne _ _ h _
    refine ⟨_,p.cost L q,fun a _ => ?_⟩
    rw [book,track_add,ite_eq_right ne]
    apply (join _ _).trans
    rw [add_comm]
    exact add_le_add (step_all _ _ _ (Ledger.live (lt_of_le_of_lt le_self_add h)).1) le_rfl

end Future
end
end Packed674.Machine
