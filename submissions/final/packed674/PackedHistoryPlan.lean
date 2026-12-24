import PackedHistoryClaim
import PackedBEEPAssign
import PackedBEEPSeedDispatch

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

def seedIndex : Fin 3 → Nat := ![2,231,284]
def blockIndex : Fin 3 → Nat := ![214,267,319]
def drawIndex : Fin 3 → Nat := ![262,315,337]
def mixIndex : Fin 3 → Nat := ![213,266,318]

inductive Charge where
  | seed (k : Fin 3)
  | mix (k : Fin 3)
  | fold (k : Fin 3) (j : Fin 4)
  | draw (k : Fin 3)
  deriving DecidableEq

def Charge.index : Charge → Nat
  | .seed k => seedIndex k
  | .mix k => mixIndex k
  | .fold k j => blockIndex k + BEEP.roundStart j
  | .draw k => drawIndex k

theorem Charge.injective : Function.Injective Charge.index := by
  intro a b eq
  cases a <;> cases b <;> revert eq <;> decide +revert

variable (u : Assignment keys)
structure Routing where
  feed : ∀ k, BEEP.Feed (coordinates u k) 4
  mix : Fin 3 → Dispatch
  draw : Fin 3 → Dispatch
  grid : Dispatch := fun _ _ _ => Test.skip

variable {u} (r : Routing u) (i : Fin (maskLimit u))
def Routing.atCharge : Charge → Dispatch
  | .seed _ => jointSeedPlan u i
  | .mix k => r.mix k
  | .fold k j => BEEP.foldTest (coordinates u k) (r.feed k) j
  | .draw k => r.draw k

def Routing.issue : Dispatch := fun pre q t =>
  if h : ∃ a : Charge, a.index = t.length then r.atCharge i h.choose pre q t else r.grid pre q t

theorem Routing.hit (a : Charge) (pre : Log) (q : ByteArray) (t : Log) (len : t.length = a.index) :
    r.issue i pre q t = r.atCharge i a pre q t := by
  have ex : ∃ b : Charge, b.index = t.length := ⟨a,len.symm⟩
  rw [Routing.issue,dite_eq_left ex,Charge.injective (ex.choose_spec.trans len)]

theorem Routing.posts (k : Fin 3) :
    BEEP.Posts (coordinates u k) (r.feed k) (r.issue i) (blockIndex k) :=
  fun j pre q t len => r.hit i (.fold k j) pre q t len

end
end Packed674.Machine
