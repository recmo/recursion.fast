import Child76Stack
import Child76Sound

namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.T Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
open Capture.Sponge
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192

attribute [local irreducible] packet stackPacket guardInner4All ksRegAffInner4B

theorem rel_stack_of_cells {a b : Array Nat} {ly : Lay} {u : Nat → FK} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ha : a.size = 7) (hb : b.size = 4) (guard : guarded a b ly = true)
    (one : u ly.one = 1) (wire : Ty.WiringRelE (DynamicMatrix.Child.child a b) ly u)
    (flag : (memOf ly u).k (pbC+1) = 1)
    (z : Idx → E2) (s : valid z) (ok : aliases ly = true)
    (read : readsScalar z u) (key : digAt (memOf ly u).k sigI4.vk = vk)
    (dig : ∀ l < 4, Capture.stack z (cell l 2487) = (digWordK c l).toBF64)
    (phi : Refine.Own (memOf ly u)) (patch : Refine.Patched (memOf ly u) a b) :
    Rel (accV (Public.program plan) vk) c (stackWitness (Bridge.unpack z)) := by
  have sat := guarded_sound guard one wire
  exact rel_stack plan S hv hq gs ks ha hb guard one wire flag z s ok read key dig
    (Refine.arithmetic_sound ha hb flag phi patch sat gs ks)

end Trial.Entry.Child76
