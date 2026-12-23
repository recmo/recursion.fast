import JointCircuitSig

namespace Packed674.JointInner.Circuit

open RecursionFast LeanVM.Parameters Lvm Lvm.QSig Lvm6 Lvm6.SPB Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Node Lvm6.NodeB
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Each typed verifier keeps its original 512-row signature window.
    The committed rows are shared up to the two statement checks. -/
def target (idx : Nat) := source (decide (512 ≤ idx)) (idx % 512 - 60)

def outputRow (x : Nat) : Nat :=
  if x = 1162 ∨ x = 3637 then 2751
  else 2752 + target (x / 2048 * 512 + x % 2048 - 1536)

/-- Exclude inactive padding cells from the typed region weights. The
    second digest occupies an otherwise unused slot of its Y window. -/
def yAddr (w : Nat) : Option Nat :=
  let x := w % 4096
  if x = 1162 ∨ x = 3637 ∨ (1596 ≤ x ∧ x < 2045) ∨ (3644 ≤ x ∧ x < 4093) then
    some (outputRow x + 2^12 * (125 + (w / 4096 - 96)))
  else none

def xAddr (w : Nat) : Option Nat :=
  if 60 ≤ w % 512 ∧ w % 512 < 509 then
    some (xIndex (target (w % 1024)) + 2^10 * (992 + (w / 1024 - 1536)))
  else none

def view (q32 : Stack) (w : Nat) : K :=
  let q := unpackStack32 q32
  if 190 * 2^11 ≤ w ∧ w < 190 * 2^11 + 1024 then
    q (479 * 2^11 + (w - 190 * 2^11))
  else if 96 * 2^12 ≤ w ∧ w < 121 * 2^12 then
    (yAddr w).elim 0 q
  else if 1536 * 2^10 ≤ w ∧ w < 1553 * 2^10 then
    (xAddr w).elim 0 q
  else viewB q32 w

theorem x_view (q32 : Stack) (copy r l : Nat) (hc : copy < 2) (hr : r < 449) (hl : l < 17) :
    xOf4 (view q32) (60 + r + 512 * copy) l =
      xOfB (unpackStack32 q32) (xIndex (source (decide (copy = 1)) r)) l := by
  unfold xOf4 view
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [xAddr, ite_eq_left (by omega), Option.elim_some]
  unfold xOfB
  simp only [target, show (60 + r + 512 * copy + 2 ^ 10 * (1536 + l)) % 1024 =
    60 + r + 512 * copy by omega, show 512 ≤ 60 + r + 512 * copy ↔ copy = 1 by omega,
    show (60 + r + 512 * copy) % 512 - 60 = r by omega,
    show (60 + r + 512 * copy + 2 ^ 10 * (1536 + l)) / 1024 - 1536 = l by omega]

theorem y_view (q32 : Stack) (copy r l : Nat) (hc : copy < 2) (hr : r < 449) (hl : l < 4) :
    yOf4 (view q32) l (2048 * copy + 1596 + r) =
      yOfB (unpackStack32 q32) l (2752 + source (decide (copy = 1)) r) := by
  unfold yOf4 view
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  let i := 2048 * copy + 1596 + r
  have hi : i < 4096 := by unfold i; omega
  have he : outputRow i = 2752 + source (decide (copy = 1)) r := by
    unfold outputRow target i
    rw [ite_eq_right (by omega), show (2048 * copy + 1596 + r) / 2048 * 512 +
      (2048 * copy + 1596 + r) % 2048 - 1536 = 60 + r + 512 * copy by omega]
    simp only [show 512 ≤ 60 + r + 512 * copy ↔ copy = 1 by omega,
      show (60 + r + 512 * copy) % 512 - 60 = r by omega]
  unfold yOfB yAddr
  dsimp only
  rw [ite_eq_left (by omega), Option.elim_some, show (i + 2^12 * (96+l)) / 4096 - 96 = l by omega,
      show (i + 2^12 * (96+l)) % 4096 = i by omega, he]

theorem md_view (q32 : Stack) (r l : Nat) (hr : r = 1162 ∨ r = 3637) (hl : l < 4) :
    yOf4 (view q32) l r = yOfB (unpackStack32 q32) l 2751 := by
  unfold yOf4 view yOfB yAddr
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Option.elim_some, show (r + 2^12 * (96+l)) / 4096 - 96 = l by omega,
      show (r + 2^12 * (96+l)) % 4096 = r by omega, outputRow, ite_eq_left hr]

open private Lvm6.NodeB.sigAt'_congr Lvm6.NodeB.decode6_congr_prefix from Lvm6NodeBCopy

theorem sigma_view (q32 : Stack) : sigOfQ4 0 (view q32) = sigB0 q32 := by
  rw [sigB0_eq_sigOfQ4]
  unfold sigOfQ4
  -- Signature decoding only reads offsets 0 through 596.
  apply Lvm6.NodeB.sigAt'_congr
  intro j hj
  simp only [↓reduceIte, Nat.add_sub_cancel_left, view]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem stream_viewA (q32 : Stack) (i : Nat) (hi : i < 19771) :
    view q32 (2^15 * (10+0) + i) = unpackStack32 q32 (29*2^15+i) := by
  unfold view viewB
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  exact congrArg (unpackStack32 q32) (by omega)

theorem stream_viewB (q32 : Stack) (i : Nat) (hi : i < 27072) :
    view q32 (2^15 * (10+1) + i) = unpackStack32 q32 (30*2^15+i) := by
  unfold view viewB
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  exact congrArg (unpackStack32 q32) (by omega)

theorem decodeA (q32 : Stack) :
    Q.decode6 planPure4_t7 (wsOfQ4 0 (view q32)) = streamA q32 := by
  apply Lvm6.NodeB.decode6_congr_prefix (n := 19771) (by rw [plans4_verified.2.2.2.2.2.2.1]; decide)
    (by simp [wsOfQ4]) (by simp [wsB0])
  apply List.ext_getElem (by simp [wsOfQ4, wsB0]) fun j hj1 hj2 => ?_
  have hj : j < 19771 := by simp [wsB0] at hj2; exact hj2
  simp only [List.getElem_take, wsB0, wsOfQ4, List.getElem_map, List.getElem_range,
    ite_eq_left hj, stream_viewA q32 j hj]

theorem decodeB (q32 : Stack) :
    Q.decode6 planLeaf4_t8 (wsOfQ4 1 (view q32)) = streamB q32 := by
  apply Lvm6.NodeB.decode6_congr_prefix (n := 27072) (by rw [plans4_verified.2.1]; decide)
    (by simp [wsOfQ4]) (by simp [wsB1])
  apply List.ext_getElem (by simp [wsOfQ4, wsB1]) fun j hj1 hj2 => ?_
  have hj : j < 27072 := by simp [wsB1] at hj2; exact hj2
  simp only [List.getElem_take, wsB1, wsOfQ4, List.getElem_map, List.getElem_range,
    ite_eq_left hj, stream_viewB q32 j hj]

end Packed674.JointInner.Circuit
