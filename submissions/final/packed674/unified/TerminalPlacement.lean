import TerminalMatrix
import Lvm6TowerBridge

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters Lvm6 Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- K words. The documented physical layout uses six states per padded
    permutation, leaving pages 24 through 45 for the typed matrix. -/
def page := 16384
def rows := 2560
def states := 6
def stateWords := rows * 25 * states
def streamBase := 29 * 32768
def sigBase := streamBase + 34875
def xBase := 992 * 1024
def bitBase := 127 * 8192

/-- Only move pages touched by non-bit entries. Unused virtual pages decode
    to zero. The low 14 address bits are preserved for both runs. -/
def moved (y : Nat) : Option Nat :=
  if y < 17*page then some (24*page + y)
  else if 48*page ≤ y ∧ y < 53*page then some (41*page + (y-48*page))
  else none

def isBit (y : Nat) : Prop := 32*page ≤ y ∧ y < 45*page
instance (y : Nat) : Decidable (isBit y) := by unfold isBit; infer_instance

/-- These use *unpacked* K-word addresses except for the low-subfield
    bit planes, which index the GF(2^32) stack directly. -/
def bits (q : Stack) (y : Nat) : K :=
  if isBit y then
    let j := y / page - 32
    let a := 2*bitBase + y % page
    if (Subfield32.decode (K.lane (q a)).toNat).testBit j then 1 else 0
  else 0

def committed (q : Stack) (y : Nat) : K :=
  (moved y).elim 0 (unpackStack32 q) + bits q y

/-- Keep the nine Keccak padding lanes separate from the signature.
    The digest input ends at a word boundary. -/
def stream (q : Stack) (i : Nat) : K :=
  if i < 34875 then unpackStack32 q (streamBase+i)
  else if i < 34884 then K.ofLane (Lvm.QLink.padLane 279000 i).toUInt64
  else 0

def signature (q : Stack) (i : Nat) : K :=
  if i < 597 then unpackStack32 q (sigBase+i) else 0

/-- X is lane-major, with 60 initial unused entries in each 512-row window.
    The final state in row 2051 contains the signed digest. -/
def xAddr (r l : Nat) := xBase + 512*l + 60 + r
def yAddr (r l : Nat) := (25*(states-1)+l)*rows + r
def msg (q : Stack) (r l : Nat) : K :=
  if r < 2052 then stream q (17*r+l)
  else if r < 2501 then unpackStack32 q (xAddr (r-2052) l)
  else 0

theorem boundaries :
    stateWords ≤ 24*page ∧ 46*page ≤ streamBase ∧
    streamBase + 34875 = sigBase ∧ sigBase + 597 ≤ xBase ∧
    xBase + 17*512 ≤ bitBase ∧ 2*bitBase + page = 2^21 ∧
    2052*17 = 34884 ∧ 2052+399+32+16+2 = 2501 ∧ 2501 ≤ rows := by decide

theorem moved_range {y i : Nat} (h : moved y = some i) :
    stateWords ≤ i ∧ i < streamBase ∧ i % page = y % page ∧ ¬ isBit y := by
  unfold moved page at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;>
    simp only [stateWords, states, rows, streamBase, isBit, page] <;> omega

theorem moved_injective {x y i : Nat} (hx : moved x = some i) (hy : moved y = some i) : x = y := by
  unfold moved page at hx hy
  split_ifs at hx hy <;> simp only [Option.some.injEq] at hx hy <;> omega

theorem bit_range {y : Nat} (h : isBit y) :
    y / page - 32 < 13 ∧ 2*bitBase + y % page < 2^21 := by
  simp only [isBit, page, bitBase] at *
  omega

theorem bit_injective {x y : Nat} (hx : isBit x) (hy : isBit y)
    (same : x % page = y % page) (plane : x / page - 32 = y / page - 32) : x = y := by
  simp only [isBit, page] at *
  omega

theorem signature_input {r l : Nat} (hr : r < 449) (hl : l < 17) :
    xBase ≤ xAddr r l ∧ xAddr r l < bitBase ∧
    ∀ q, msg q (2052+r) l = unpackStack32 q (xAddr r l) := by
  refine ⟨by unfold xAddr; omega, by unfold xAddr xBase bitBase; omega, ?_⟩
  intro q
  simp [msg, show ¬ 2052+r < 2052 by omega, show 2052+r < 2501 by omega]

theorem state_address {r l : Nat} (hr : r < 2501) (hl : l < 25) :
    yAddr r l < stateWords := by
  unfold yAddr stateWords states rows
  omega

def occupied := stateWords + 22*page + 34875 + 597 + 17*512 + page/2

theorem capacity : occupied = 796816 ∧ occupied ≤ 2^20 ∧
    3*25*rows + 22*page + 34875 + 597 + 17*512 + page/2 > 2^19 := by decide

end Packed674.Unified.Terminal.Placement
