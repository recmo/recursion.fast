import CorrectionProof

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.E2T Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local irreducible] liveCache liveLay program liveOk

def lookup (p : List FE2) : Nat → FE2 :=
  let v := eqKernelAFB p
  let n := 2^p.length
  fun i => v.getD (i%n) 0

def splitLookup : Nat → List FE2 → Nat → FE2
  | 0, p => if p.length ≤ 11 then lookup p else eqAtFB p
  | n+1, p =>
    let l := p.take 10
    let a := lookup l
    let b := splitLookup n (p.drop 10)
    let d := 2^l.length
    fun i => a i * b (i/d)

theorem lookup_ok (p : List FE2) (i : Nat) : lookup p i = eqAtF p i := by
  dsimp only [lookup]
  rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
    ← eqAtF_mod]

theorem split_ok (n : Nat) (p : List FE2) (i : Nat) : splitLookup n p i = eqAtF p i := by
  induction n generalizing p i with
  | zero => rw [splitLookup]; split <;> simp only [lookup_ok,eqAtFB_eq]
  | succ n ih =>
    simp only [splitLookup,lookup_ok,ih]
    rw [← eqAtF_append,List.take_append_drop]

def changeEval (es : List EntT) (g : FE2) (p : List FE2) :=
  let v := splitLookup 3 p
  es.foldr (fun e acc =>
    let w := if e.o = 0 then 1 else if e.o = 1 then g else g*g
    w * (e.c * v (e.x+2^xVars*e.y)) + acc) 0

theorem changeEval_eq (es : List EntT) (g : FE2) (p : List FE2) :
    changeEval es g p = Grid.Compact.coefficient es g p := by
  simp only [changeEval,Grid.Compact.coefficient,split_ok]

def checkedData : Bool × List EntT :=
  let a := Packed674.Compact.rows program liveLay
  (rowGuard a,changes a)

def checkedMatrix (g : FE2) (p : List FE2) :=
  Packed674.Compact.eval g p + changeEval checkedData.2 g p

def baseEntries := substitute Packed674.Compact.columns (entsE program liveLay)

theorem checkedMatrix_ok (h : liveOk = true) :
    Grid.Compact.CoefficientOk (augment baseEntries physical) checkedMatrix := by
  intro g x y
  rw [checkedMatrix,toE2_add',Packed674.Compact.eval_ok h,changeEval_eq,Grid.Compact.coefficient_ok]
  exact changes_eq program liveLay (live_sound h).1 _ _ _

theorem base_low (h : liveOk = true) (check : checkedData.1 = true) :
    ∀ e ∈ baseEntries, e.x < 524288 :=
  low_checked program liveLay (live_sound h).1 check

end Packed674.Columns14.Internal
