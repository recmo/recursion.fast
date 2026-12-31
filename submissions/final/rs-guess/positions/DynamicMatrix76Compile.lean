import DynamicMatrix76Guard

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

open Lvm.E2T Lvm6.V Lvm6.Ty Lvm6.PhB Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic

-- The static plan omits raw matrix data. Only substitution hints and
-- the packed public template are provided by the caller.
def plans (release first second : Hint) : Option Inputs := do
  return ⟨[],← release.plan 868352 true,← first.plan 188718 false,← second.plan 163165 false⟩

abbrev LayoutFor (s : Inputs) (t : Template) (small : Bool) :=
  {ly : Lay // accepted s t small ly = true}

def compile (s : Inputs) (t : Template) (small : Bool) : Option (LayoutFor s t small) := do
  let bs := assemble nK 0 codeT
  let q := program blank nK 0 bs
  let .ok l := Packed674.Unified.Terminal.Matrix.solve q
    (Child.spec (Array.replicate 7 0) (Array.replicate 4 0)) | none
  let ly := l.lay
  if h : Cached.compare s t small nK 0 bs ly = true then
    some ⟨ly,Cached.compare_ok _ _ _ _ _ _ _ h⟩
  else none

attribute [local irreducible] accepted
structure Setup where
  s : Inputs
  t : Template
  small : Bool
  ly : LayoutFor s t small
  compiled : compile s t small = some ly

def buildSetup (s : Inputs) (t : Template) (small : Bool) : Option Setup :=
  match h : compile s t small with
  | none => none
  | some ly => some ⟨s,t,small,ly,h⟩

def setup (templateBytes : ByteArray) (release first second : Hint) (small : Bool) :
    Option Setup := do
  let t ← loadTemplate templateBytes
  let s ← plans release first second
  buildSetup s t small

theorem Setup.wiring (u : Setup) (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 u.t a b) z)) [] xVars) :
    u.ly.val.Ok (child a b) ∧
    WiringRelE (child a b) u.ly.val
      (words (Sparse.lift (inverse (columns u.ly.val a b (move u.small)))
        (restored u.s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  verified u.s u.t u.small u.ly.val u.ly.property a b ha hb z sat

end Trial.Entry.DynamicMatrix.Child.Shape
