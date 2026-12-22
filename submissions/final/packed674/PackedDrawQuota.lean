import PackedEscape

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced Adaptive.DensePruning
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

def slack : Layer → Nat | .first => 658 | .middle => 49 | .last => 21

def smallSet (l : Layer) (S : Finset Nat) :=
  if S.card ≤ allowance l then S else ∅

def test (l : Layer) (S : Finset Nat) := draw l (inside (smallSet l S))

theorem test_cost {L : Log} {q : ByteArray} (quiet : Quiet L q) (l : Layer) (S : Finset Nat) :
    Issued L q (fun a => (test l S a).risk) := by
  apply draw_cost quiet
  unfold smallSet
  split
  · assumption
  · simp

theorem quota_bound (k : Fin 3) : Rows.quota k + 15 + slack (tree k) ≤ agreement k + 21 := by
  fin_cases k <;> decide

theorem draw_quota {p : Plan} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {k : Fin 3} {ps : List Nat} (S : Finset (Position k)) (exceptions : Finset Nat)
    (small : exceptions.card ≤ slack (tree k)) (ok : Position k → Bool)
    (miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ slack (tree k))
    (ne : pre ≠ []) (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (live : (book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false)
    (runDraw : ((tree k).draw state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
      = some (some (ps,last)))
    (selected : p.issue pre (digestBytes state ++ nonce) =
      test (tree k) (S.image Fin.val ∪ exceptions))
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ exceptions) :
    agreement k + 21 ≤ S.card ∧
    Rows.quota k + 15 + (S \ ((List.finRange _).filter ok).toFinset).card ≤ S.card := by
  have large : agreement k + 21 ≤ S.card := by
    by_contra! h
    have low : (S.image Fin.val ∪ exceptions).card ≤ allowance (tree k) := by
      have amount : allowance (tree k) = agreement k + slack (tree k) + 20 := by fin_cases k <;> decide
      have b := card_union_le (S.image Fin.val) exceptions
      have c : (S.image Fin.val).card ≤ S.card := card_image_le
      omega
    unfold test smallSet at selected
    rw [ite_eq_left low] at selected
    obtain ⟨j,hj,bad⟩ := escape _ ne clean live runDraw selected
    exact bad (covered j hj)
  exact ⟨large,(Nat.add_le_add_left miss _).trans ((quota_bound k).trans large)⟩

end
end Packed674.Machine.Future
