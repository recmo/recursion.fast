import Restore76

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open LeanVM.Parameters Packed674 Packed674.Shared
open Packed674.Unified Packed674.Unified.Terminal
open Packed674.Unified.Cost
open Symbolic Capture
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm.Q2 Lvm.QLink Lvm6.QC Lvm6.QD Lvm6.Inner4Ary.Link4 RecursionFast Lvm.QSig Lvm.KSponge Lvm6.QK Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Ty2
open Columns14.Internal Packed674.Shared.PrivateGrid
variable (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay)
    (q : Idx → E2) (f : ByteArray)
local notation "u" => memory s small a b ly (Capture.view q f)
local notation "M" => (memOf ly u)
local notation "z" => (stack q ∘ moved76)

theorem public_read (ok : aliases ly = true) (j : Nat) (hj : j < 105) :
    (M).k (pbC+j) = FK.ofBF64 (Capture.view q f (relocate (publicStart+j))) := by
  rw [Sponge.cell_of (pub_alias ok).1 _ (by omega : j < 1024)]
  exact top_read _ _ _ _ _ _ _ ok _ (by unfold publicStart; omega) (Or.inl (by omega))

theorem acc_read (ok : aliases ly = true) (j : Nat) (hj : j < 90) :
    (M).k (pbC+15+j) = FK.ofBF64 (z (accStart+j)) := by
  rw [Nat.add_assoc,public_read _ _ _ _ _ _ _ ok _ (by omega)]
  have addr : relocate (publicStart + (15+j)) = 152555+j := by
    unfold relocate publicStart
    split_ifs <;> omega
  rw [addr,Product.read _ _ _ (by omega)]
  simp only [Function.comp_apply,moved76,Nat.add_sub_cancel_left,LinkFold.inputWords,base76,Nat.add_assoc]

theorem own_read (ok : aliases ly = true) (x : Hdr)
    (h : phi x (acc z).1 = (acc z).2) : Child76.Refine.Own M := by
  have pair (j : Nat) (hj : j < 89) :
      ev2 M (ld2 (pbC+15+j)) = pairAt z (accStart+j) := by
    change FE2.toE2 ⟨(M).k (pbC+15+j),(M).k (pbC+15+j+1)⟩ = _
    rw [Nat.add_assoc (pbC+15),acc_read _ _ _ _ _ _ _ ok j (by omega),
      acc_read _ _ _ _ _ _ _ ok (j+1) (by omega)]
    have ep := pair_words z (accStart+j)
    simp only [e2WordsFK,List.cons.injEq,Nat.add_assoc] at ep
    rw [← ep.1,← ep.2.1]
    rfl
  have e : ownC44.map (ev2 M) = (acc z).1 := by
    simp only [ownC44,List.map_map,acc,Function.comp_def]
    apply List.map_congr_left
    intro i hi
    exact pair (2*i) (by have := List.mem_range.mp hi; omega)
  rw [Child76.Refine.Own,e,ownYC44,pair 88 (by decide)]
  exact h

theorem flag_read (ok : aliases ly = true)
    (h : (Layer.little f 8 8).toUInt64 = 1) : (M).k (pbC+1) = 1 := by
  rw [public_read _ _ _ _ _ _ _ ok 1 (by decide),
    show relocate (publicStart+1) = publicStart+1 by decide,
    view_public _ _ _ (by decide),ite_eq_left (by decide : 1 < 15),Nat.mul_one,h]
  rfl

theorem key_read (ok : aliases ly = true) (vk : Digest)
    (h : ∀ i < 4, (⟨(Layer.little f (8*(11+i)) 8).toUInt64⟩ : FK) = digWordK vk i) :
    digAt (M).k sigI4.vk = vk := by
  apply digAt_of_digWordK
  intro i hi
  change (M).k (pbC+11+i) = _
  have addr : relocate (publicStart+(11+i)) = publicStart+(11+i) := by
    unfold relocate publicStart
    split_ifs <;> omega
  rw [Nat.add_assoc,public_read _ _ _ _ _ _ _ ok _ (by omega),addr,
    view_public _ _ _ (by omega),ite_eq_left (show 11+i < 15 by omega)]
  exact h i hi

end
end Trial.Entry.DynamicMatrix.Child
