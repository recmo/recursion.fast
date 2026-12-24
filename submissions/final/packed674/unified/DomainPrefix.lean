import PackedBundle0323

/- Diagnostic for the proposed shared terminal evaluation domain.
   This file is outside the submission import closure. -/
namespace Packed674.DomainPrefix
open RecursionFast Lvm.X Lvm6.Balanced Lvm6.Balanced.LatePoint Lvm6.Balanced.PackedTable

def sharedKey (m : Missing []) : ByteArray :=
  let group := Sum.elim (fun g : HiddenGroup 0 [] => g.val.val)
    (Sum.elim (fun g : HiddenGroup 1 [] => g.val.val)
      (fun g : HiddenGroup 2 [] => g.val.val)) m
  DomainLog.request 0 group

def first : Missing [] := .inl ⟨⟨0, by decide⟩, rfl⟩
def middle : Missing [] := .inr (.inl ⟨⟨0, by decide⟩, rfl⟩)

theorem sharedKey_not_injective : ¬ Function.Injective sharedKey := by
  intro h
  have he : first = middle := h rfl
  cases he

/-- No exchange can refresh the first level while holding the middle
    level fixed for arbitrary assignments, even at the empty log. -/
theorem incompatible_exchange {α : Type} {a b : α} (ne : a ≠ b)
    (w : ByteArray → α) (refresh : w (sharedKey first) = a)
    (preserve : w (sharedKey middle) = b) : False :=
  ne (refresh.symm.trans preserve)

end Packed674.DomainPrefix
