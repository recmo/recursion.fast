import DynamicMatrix76Batch
import DynamicMatrix76Specialize
import DynamicMatrix76Links

namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

def beforeT : Asm (TreeOutC × PureOutE × SigOut) := do
  let (t,o) ← lift reduce
  links Replay.plan
  let so ← lift (header Replay.cfg sigI4)
  pure (t,o,so)

def codeT : Asm Unit := do
  let (t,o,_) ← beforeT
  finishT Replay.cfg geometry Replay.plan openings t o layLeaf4 layPure4 gateC

theorem before_ok (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    run (pins a b) beforeT = before a b := by
  simp only [beforeT,before,run_bind,run_lift,run_pure,links_ok _ a b ha hb]

theorem code_ok (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    Lvm.VF.toProgramF nK 0 (run (pins a b) codeT) = child a b := by
  unfold child
  apply congrArg (Lvm.VF.toProgramF nK 0)
  simp only [codeT,code,run_bind,before_ok a b ha hb]
  refine bindEq rfl ?_
  rintro ⟨t,o,_⟩
  exact finish_ok a b Replay.cfg rfl geometry Replay.plan openings t o layLeaf4 layPure4 ccbC gateC

open Lvm.E2T Lvm6.V Lvm6.Ty Lvm6.PhB Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic

def accepted (s : Inputs) (t : Template) (small : Bool) (ly : Lay) :=
  checkedChunks s t small nK 0 (assemble nK 0 codeT) ly

theorem verified (s : Inputs) (t : Template) (small : Bool) (ly : Lay)
    (ok : accepted s t small ly = true)
    (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    ly.Ok (child a b) ∧
    WiringRelE (child a b) ly (words (Sparse.lift (inverse (columns ly a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  specialize s t small nK 0 codeT ly ok a b ha hb (code_ok a b ha hb) z sat

end Trial.Entry.DynamicMatrix.Child.Shape
