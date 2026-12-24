import UnifiedReads
import TerminalStorage

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters Lvm6 Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-- Only packed Boolean planes require the separate Frobenius claim.
    All other private typed cells read at most one physical word. -/
def address (y : Nat) : Option Nat :=
  if y < trY then moved y
  else if y < sigY then if y-trY < 34875 then some (streamBase+(y-trY)) else none
  else if y < pubY then if y-sigY < 597 then some (sigBase+(y-sigY)) else none
  else if y < xsY then none
  else if y < ysY then
    let z := y-xsY
    if 60 ≤ z%512 ∧ z%512 < 509 then some (xAddr (z%512-60) (z/512)) else none
  else if y < mdY then
    let z := y-ysY
    if 60 ≤ z%512 ∧ z%512 < 509 then some (yAddr (2052+(z%512-60)) (z/512)) else none
  else if y < oneY then some (yAddr 2051 (y-mdY))
  else none

def known (pub : Nat → K) (y : Nat) : K :=
  if y < trY then 0
  else if y < sigY then
    if y-trY < 34875 then 0
    else if y-trY < 34884 then K.ofLane (Lvm.QLink.padLane 279000 (y-trY)).toUInt64 else 0
  else if y < pubY then 0
  else if y < xsY then pub (y-pubY)
  else if y = oneY then 1 else 0

attribute [local irreducible] trY sigY pubY xsY ysY mdY oneY
theorem address_lt {y i : Nat} (h : address y = some i) : i < 2^20 := by
  unfold address at h
  dsimp only at h
  split at h
  · have := (moved_range h).2.1
    unfold streamBase at this
    omega
  · have limits : xsY = 1117184 ∧ ysY = 1125888 ∧ mdY = 1127936 ∧ oneY = 1127940 := by decide +kernel
    obtain ⟨hx,hy,hm,ho⟩ := limits
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold streamBase
        omega
      · cases h
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold sigBase streamBase
        omega
      · cases h
    split at h
    · cases h
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold xAddr xBase
        omega
      · cases h
    split at h
    · split at h
      · rw [← Option.some.inj h]
        unfold yAddr rows states
        omega
      · cases h
    split at h
    · rw [← Option.some.inj h]
      unfold yAddr rows states
      omega
    · cases h

theorem view_split (q : Stack) (pub : Nat → K) (y : Nat) :
    view q pub y = (address y).elim 0 (unpackStack32 q) + bits q y + known pub y := by
  by_cases small : y < trY
  · simp only [view, address, known, small, ↓reduceIte, committed, add_zero]
  have zero : bits q y = 0 := by
    have : ¬ isBit y := by unfold isBit page; unfold trY at small; omega
    simp [bits, this]
  rw [zero, add_zero]
  have hm (r l : Nat) (hr : r < 449) : msg q (2052+r) l = unpackStack32 q (xAddr r l) := by
    simp [msg, show ¬ 2052+r < 2052 by omega, show 2052+r < 2501 by omega]
  simp only [view, address, known, small, ↓reduceIte]
  by_cases ht : y < sigY
  · simp only [ht, ↓reduceIte, stream]
    split <;> simp [*]
  by_cases hs : y < pubY
  · simp only [ht, hs, ↓reduceIte, signature]
    split <;> simp
  by_cases hp : y < xsY
  · simp [ht, hs, hp]
  simp only [ht, hs, hp, ↓reduceIte]
  have h1 : ysY ≤ oneY := by decide +kernel
  have h2 : mdY ≤ oneY := by decide +kernel
  by_cases hx : y < ysY
  · simp only [hx, show y ≠ oneY by omega, ↓reduceIte, window, add_zero]
    split
    · exact hm _ _ (by omega)
    · rfl
  by_cases hy : y < mdY
  · simp only [hx, hy, show y ≠ oneY by omega, ↓reduceIte, window, add_zero]
    split <;> rfl
  simp only [hx, hy, ↓reduceIte]
  split
  · simp [show y ≠ oneY by omega]
  · simp

end Packed674.Unified.Terminal.Placement
