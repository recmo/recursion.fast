import PackedBEEPGridDispatch

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 10000

def code (g : Group) : List Nat := g.1 ++ List.replicate (g.2+1) 0
def width (g : Group) : Nat := g.2+1

theorem grouped : Front.schedule.flatMap atoms = groups.flatMap code := by decide +kernel
theorem draws : (groups.map width).sum = 181 := by decide +kernel
theorem ok : groups.all (fun g => !g.1.isEmpty && g.1.all (· != 0)) := by decide +kernel

theorem aligned : groups.all (fun g => decide (g.1.sum % 8 = 0)) := by decide +kernel

theorem no_charge (j : Nat) (lo : 32 ≤ j) (hi : j < 213) :
    ¬ ∃ a : Charge, a.index = j := by
  rintro ⟨a,rfl⟩
  have bound : ∀ a : Charge, a.index < 32 ∨ 213 ≤ a.index := by
    intro b
    cases b <;> decide +revert
  exact (bound a).elim (Nat.not_lt_of_ge lo) (Nat.not_le_of_lt hi)

end Packed674.BEEP.Grid
