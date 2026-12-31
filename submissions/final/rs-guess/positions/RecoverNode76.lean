import Own76
import Child76End
import Sponge76Patched

namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.T Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
open Capture.Sponge DynamicMatrix.Child
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] packet stackPacket guardInner4All ksRegAffInner4B

theorem recover_node {a b : Array Nat} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ha : a.size = 7) (hb : b.size = 4)
    (t : Public.Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small a b)
    (guard : guarded a b ly.val.val = true) (ok : aliases ly.val.val = true)
    (slots_ok : Refine.SlotsOk ly.val.val)
    (q : Idx → E2) (f : ByteArray) (x : Lvm6.Hdr)
    (flagWord : (Layer.little f 8 8).toUInt64 = 1)
    (keyWords : ∀ i < 4, (⟨(Layer.little f (8*(11+i)) 8).toUInt64⟩ : FK) = digWordK vk i)
    (recov : Capture.recovered q f c x (DynamicMatrix.entries76 t.val a b)) :
    Rel (accV (Public.program plan) vk) c (stackWitness (Bridge.unpack q)) := by
  let w := Capture.view q f
  let u := memory s small a b ly.val.val w
  have wire : Ty.WiringRelE (child a b) ly.val.val u :=
    (ready_wiring s t.val small a b ly w recov.2.1).1
  have one : u ly.val.val.one = 1 := one_read s small a b _ q f ok
  have sat := guarded_sound guard one wire
  have flag := flag_read s small a b _ q f ok flagWord
  have key := key_read s small a b _ q f ok vk keyWords
  have own := own_read s small a b _ q f ok x recov.2.2.1
  have patch : Refine.Patched (memOf ly.val.val u) a b :=
    Refine.patched _ slots_ok a b (move small) (restored s (DynamicMatrix.values a b) w)
  have read := scalar_read s small a b _ q f ok
  have cells := cells_of q ok read
  obtain ⟨facts,node,signed⟩ := authenticate_of_cells q sat flag ha hb recov.1 cells.wire cells.trace
  have stmt := recov.2.2.2.trans node
  have arith := Refine.arithmetic_sound ha hb flag own patch sat gs ks
  have h := rel (M := memOf ly.val.val u) (vk := vk) (c := c) plan S hv hq gs ks
    (sat.trace flag ha hb) facts (facts.key.trans key) stmt signed arith
  rw [output_eq facts,packet_eq q cells] at h
  exact h

end Trial.Entry.Child76
