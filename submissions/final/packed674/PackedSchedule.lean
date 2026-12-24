import PackedMaskCert
import PackedFieldPrice
import PackedRecoverSites

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced PackedTable Table
open Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

-- The scheduler is evaluated on the past log and the request, never its response.
structure Test where
  run : Digest → Future
  cost : ∀ L q, Quiet L q → Issued L q (fun a => (run a).risk)
  away : ∀ a, Away (run a)

def Test.positions (l : Layer) (S : Finset Nat) : Test :=
  ⟨test l S,fun _ _ h => test_cost h l S,test_away l S⟩

def Test.fields {n : Nat} (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^(n+1)) : Test :=
  ⟨vector (fieldEvent price bad),fun _ _ quiet => vector_cost quiet price bad h,
    fun a => follow_away _ a⟩

def Test.skip : Test := ⟨fun _ => .done false,fun L q _ => by
  simpa only [Future.risk,Bool.false_eq_true,ite_false] using (Issued.none (L := L) (q := q)),
  fun _ => by rw [Away]; trivial⟩

abbrev Demand := Log → ByteArray → Test → Prop

def chooseTest (d : Demand) (pre : Log) (q : ByteArray) :=
  if h : ∃ t, d pre q t then h.choose else Test.skip

def selectTest (d : Demand) (pre : Log) (q : ByteArray) :=
  if Quiet pre q ∧ 32 ≤ q.size then chooseTest d pre q else Test.skip

def schedule (d : Demand) : Plan where
  issue L q := (selectTest d L q).run
  cost := by
    intro L q
    unfold selectTest
    split
    next h => exact (chooseTest d L q).cost L q h.1
    next => simpa only [Test.skip,Future.risk,Bool.false_eq_true,ite_false] using
      (Issued.none (L := L) (q := q))

theorem schedule_separate (d : Demand) : Separate (schedule d) := by
  apply separate_of_away
  · exact fun L q a => (selectTest d L q).away a
  intro L q a hq
  have short : ¬ (Quiet L q ∧ 32 ≤ q.size) := by rw [key_length hq]; omega
  simp only [schedule,selectTest,ite_eq_right short,Test.skip]

def Required (d : Demand) (pre : Log) (q : ByteArray) (t : Test) :=
  d pre q t ∧ ∀ t', d pre q t' → t'.run = t.run

theorem schedule_issues {d : Demand} {pre : Log} {q : ByteArray} {t : Test}
    (h : Required d pre q t) (chain : Chain pre q) (clean : ¬FullBad pre) :
    (schedule d).issue pre q = t.run := by
  have ex : ∃ t, d pre q t := ⟨t,h.1⟩
  change (selectTest d pre q).run = _
  rw [selectTest,ite_eq_left (And.intro (quiet_chain clean chain) chain.size),
    chooseTest,dite_eq_left ex]
  exact h.2 _ ex.choose_spec

abbrev Rules := ∀ u : Assignment keys, Fin (maskLimit u) → Demand

def plansOf (d : Rules) : Plans := fun u i => schedule (d u i)

theorem plans_separate (d : Rules) : ∀ u i, Separate (plansOf d u i) :=
  fun _ _ => schedule_separate _

theorem mask_slot {u : Assignment keys} (k : Fin 3)
    (hr : ¬ Repeats 16 (coordinates u k)) :
    Nonempty (↥(Charts.choices (coordinates u k)) ↪ Fin (maskLimit u)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe,Fintype.card_fin]
  exact choices_le k hr

end
end Packed674.Machine
