import DynamicMatrix76Index
import Replay

namespace Trial.Entry.DynamicMatrix.Child
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- Pure version of the specialized branch in the trial's matrix generator.
-- Both digest arrays are explicit inputs. The program itself reads the
-- disclosed words from the signed trace through publicLinks.
def schedule := items Replay.cfg.shape
def geometry := mkGeo4 Replay.cfg.shape.levels Replay.plan schedule
def openings := opensOnly4 Replay.cfg.shape.levels schedule

def before (a b : Array Nat) : BM (TreeOutC × PureOutE × SigOut) := do
  let (t,o) ← reduce
  publicLinks Replay.plan Auth.first Auth.second a b
  let so ← header Replay.cfg sigI4
  pure (t,o,so)

def code (a b : Array Nat) : BM Unit := do
  let (t,o,_) ← before a b
  finish Replay.cfg geometry Replay.plan openings (positions Auth.first a)
    (positions Auth.second b) t o layLeaf4 layPure4 ccbC gateC

def child (a b : Array Nat) := Lvm.VF.toProgramF nK 0 (code a b)

def spec (a b : Array Nat) : LSpec :=
  let so := (before a b ⟨nK,0⟩).1.2.2
  let sp := sigSpecsW sigI4 so (fun _ => noPl) ++ [digestParts sigI4]
  let powers := powAnsOf Replay.plan
  { specification with
    auxWords := auxWordsOfInner4 powers sp, auxOf := auxOfInner4 powers sp,
    cst := [(zC,[0]),(qtC,qltData6F Replay.plan layout)] }

def checkedLayout (q : Program) (s : LSpec) : Option {ly : Lay // ly.Ok q} :=
  match Matrix.solve q s with
  | .error _ => none
  | .ok l =>
    if h : Gsp.okBX l.lay q = true then
      some ⟨l.lay,by rw [Gsp.okBX_eq,Bool.and_eq_true] at h; exact h.1⟩
    else none

def solve (a b : Array Nat) := checkedLayout (child a b) (spec a b)

end Trial.Entry.DynamicMatrix.Child
