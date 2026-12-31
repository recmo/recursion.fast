import Child76Ring

-- Specialization of the generic terminal phases in SparsePack014.
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)

open Lvm6.Leaf.Dep
open DynamicMatrix.Child (child geometry)

def afterRing (a b : Array Nat) (t : TreeOutC) (o : PureOutE) (z one : C2) (rp : RingPhC) :=
  Trial.batch Replay.cfg geometry plan DynamicMatrix.Child.openings
    (positions Auth.first a) (positions Auth.second b) t o layLeaf4 layPure4 ccbC gateC z one rp

def throughRing (a b : Array Nat) (t : TreeOutC) (o : PureOutE) : BM Unit := do
  let (z,one,tv) ← ccPreL t
  let rp ← ringPhaseGen 17 t.s o.sp.s (ringValues t o z tv) (geo.laneAt iring) gateC
  afterRing a b t o z one rp

set_option maxHeartbeats 2600000 in
theorem prefixGeometry :
    geometry.scalarsAt 2 = geo.scalarsAt 2 ∧ geometry.laneAt iring = geo.laneAt iring := by
  decide +kernel

attribute [local irreducible] geometry geo ringPhaseGen ccPreL Trial.batch
theorem throughRing_eq (a b : Array Nat) (t : TreeOutC) (o : PureOutE) :
    endCode a b t o = throughRing a b t o := by
  simp only [endCode,Trial.finish,throughRing,afterRing,ringValues,prefixGeometry.1,prefixGeometry.2]

def OpeningHigh (M : Mem) (a b : Array Nat) (ctx : Ctx) : Prop :=
  ∀ {vs} (seg : Segments M vs) {t o p} {r : Results} {z one rp cl},
    Ok ctx M (afterRing a b t o z one rp) p →
    ev2 M z = 0 → ev2 M one = 1 → ev2 M o.isB2 = 1 → Matches M t o r →
    RingPhRep (slices (r.high (treeHeader (head76 M))) r.low)
      (r.stackClaims M (treeHeader (head76 M))) M rp cl →
    afterV (openingHigh cl) seg.opening = some (.ret true)

attribute [local irreducible] afterRing openingHigh programHigh reduce Child76.packet
theorem arithmetic_of_opening {ly : Lay} {u : Nat → FK} {a b : Array Nat}
    (flag : (memOf ly u).k (pbC+1) = 1) (phi : Own (memOf ly u))
    (sat : Satisfied76 a b ly u) (gs : guardInner4All = true)
    (tail : OpeningHigh (memOf ly u) a b (ctxOf (child a b))) :
    Arithmetic76 (memOf ly u) (head76 (memOf ly u)) := by
  apply arithmetic gs
  intro vs events
  obtain ⟨seg⟩ := segments events
  obtain ⟨hr,_,_,p,op⟩ := Child76.circuit sat.main
  have red := reduced flag phi (inputs _) _ hr.1 hr.2
  obtain ⟨r,rep,run⟩ := phases (h := head76 (memOf ly u)) seg red
  apply run
  have g : gateC.val (memOf ly u) = 1 := by
    change FE.ofK ((memOf ly u).k (pbC+1)) = 1
    rw [flag]; rfl
  rw [throughRing_eq] at op
  unfold throughRing at op
  obtain ⟨pre,rest,_⟩ := Lvm.QSig.ok_bind' op
  obtain ⟨ring,hop,_⟩ := Lvm.QSig.ok_bind' rest
  obtain ⟨hz,hone,htv⟩ := hsA_of_hs (hs_ccPreL _) p pre.1 pre.2
  have hz2 := Lvm6.QC.ev2_of_zero hz
  obtain ⟨cl,hv,hring⟩ := batch_after rep g hz2 htv seg.ringMatch ring
  unfold tailHigh finishHigh
  refine (afterV_bind_append openingHigh hv seg.opening).trans ?_
  exact tail seg hop hz2 hone red.mode rep hring

end Trial.Entry.Child76.Refine
