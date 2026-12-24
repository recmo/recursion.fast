import SparseClaim
import SparseCached
import SparseBank
import UnifiedDotDirect

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Replay
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

def Captured.sparseDot (x : Hdr) (a : Captured) : Dot7 :=
  dotFused x a.sp a.o a.μ a.ts a.ds (bank a.sp)

theorem Captured.sparse_agrees (x : Hdr) (a : Captured) (lo hi : List FE2) (vs : Array FE2)
    (hl : lo.length = 8) (hh : hi.length = 6) :
    a.sparseDot x lo hi vs.toList vs = dot7 (physical (a.claim x)).f lo hi vs.toList := by
  rw [sparseDot, dotFused_eq x a.sp a.o a.μ a.ts a.ds lo hi vs hl hh, bundleBank_eq]
  rfl

def Captured.sparseOut (x : Hdr) (a : Captured) : FE2 × Dot7 :=
  let data := materializeBank a.sp
  let cols := lookupBank data
  let fb := bundleBank a.sp a.o a.μ a.ts cols
  let cl := claimOfBHF fb [scalarOpt x a.o] (ringOutB1F a.ds)
  (cl.v, (Tables.cachedDot x a.sp a.o a.μ a.ts a.ds cols).read)

theorem Captured.sparseOut_eq (x : Hdr) (a : Captured) :
    a.sparseOut x = ((a.claim x).v, a.sparseDot x) := by
  simp only [sparseOut, lookupBank_eq, Tables.cachedDot_eq, dotBuilt_eq, dotTables_eq, bundleBank_eq, claim, sparseDot]

def sparseObserved (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (capture x) fun a => VF.pure (a.sparseOut x)

def sparseDirect (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (captureDirect x) fun a => VF.pure (a.sparseOut x)

theorem sparseDirect_eq (x : Hdr) : sparseDirect x = sparseObserved x := by
  by_cases h : liveOk = true
  · have hc : captureDirect x = capturePaired x := by
      simp only [captureDirect,capturePaired,wireDirect_eq h,wireLookup_eq]
    rw [sparseDirect,sparseObserved,hc,capturePaired_eq x h]
  · funext π tr
    simp [sparseDirect,sparseObserved,VF.guard,h]

def sparseRetained (x : Hdr) : VF (FClaim × Dot7) :=
  VF.guard liveOk <| VF.bind (capture x) fun a =>
    VF.pure (physical (a.claim x), a.sparseDot x)

theorem retained_original {x : Hdr} {raw : ByteArray} {tr : List NV} {cl : FClaim} {dot : Dot7}
    (checked : liveOk = true) (ok : sparseRetained x raw tr = some ((cl,dot),[])) :
    ∃ c : FClaim, cl = physical c ∧
      fastOpt liveCache.eval phiFastPure4 phiFastLeaf4 x raw tr = some (c,[]) := by
  unfold sparseRetained VF.guard at ok
  rw [ite_eq_left checked] at ok
  unfold VF.bind at ok
  cases e : capture x raw tr with
  | none => rw [e] at ok; cases ok
  | some z =>
    rw [e] at ok
    simp only [Option.bind_some,VF.pure,Option.some.injEq,Prod.mk.injEq] at ok
    refine ⟨z.1.claim x,ok.1.1.symm,?_⟩
    rw [← captured_eq,VF.bind,e]
    exact congrArg (fun r => some (z.1.claim x,r)) ok.2

end Packed674.Unified.Terminal.Grid
