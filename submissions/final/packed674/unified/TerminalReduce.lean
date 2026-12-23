import TerminalInputs
import UnifiedGrid

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open private Lvm6.Inner4Ary.Node.typedItems2 from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.linkItems2 from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.Link2Rep from Lvm6Inner4Node
open Cost (geo itree isp ity)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000

abbrev linkItems := Lvm6.Inner4Ary.Node.linkItems2 12
abbrev typedItems := Lvm6.Inner4Ary.Node.typedItems2
abbrev linkRep := Lvm6.Inner4Ary.Node.Link2Rep

def tyRuns (M : Mem) (x : Hdr4) (a : Nat) (o : TyOut2C) : Prop :=
  Runs M (layItems typedItems a)
    (ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
      (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay true
      (virtFn4At layLeaf4 layPure4 true x) x.accIn.1 x.accIn.2)
    (fun out => o.rx.map (ev2 M) = out.rx ∧ o.ry.map (ev2 M) = out.ry ∧
      o.vPure.map (ev2 M) = out.vPure ∧ o.vLeaf.map (ev2 M) = out.vLeaf ∧
      o.rv.map (ev2 M) = out.rv)

variable {ctx : Ctx} {M : Mem} {q : Stack} {x : Lvm6.Hdr} {h : Hdr4}

attribute [local irreducible] layLeaf4 layPure4 geo typedAt treeG6 spG6MultiD8 ksLinkG6_2

theorem typed_runs (c : Cells M q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (hdr : Inputs M h) (a : Nat) :
    HsA ctx M (typed a gateC) (tyRuns M h a) := by
  have gate : gateC.val M = 1 := by
    change FE.ofK (M.k (pbC+1)) = 1
    rw [c.flag]; rfl
  rw [typed_eq]
  refine hsA_mono (typedAt_sound layLeaf4 layPure4 h accIn accValue ownC44 ownYC44
    (by decide) (by decide) a gateC gate hdr.right hdr.left hdr.key (acc_words hdr.point hdr.value))
    fun o ht => ?_
  have phi : phiBothE (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
      (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay
      (ownC44.map (ev2 M)) = ev2 M ownYC44 := by
    rw [own_point c n,own_value c]
    exact ok
  have ht := ht phi
  rw [hdr.point,hdr.value] at ht
  exact ht

structure Reduced (M : Mem) (h : Hdr4) (t : TreeOutC) (o : PureOutE) : Prop where
  tree : Runs M (layItems (Lvm6.QK.treeItems 18) (geo.laneAt itree)) (Lvm6.K.treeProg 18) (TreeRep M t)
  mode : ev2 M o.isB2 = 1
  sponge : Runs M (layItems (spItemsD8 12) (geo.laneAt isp)) (spCaller6D8 12) (Lvm6.QK.SpRep M o.sp)
  link : Runs M (layItems linkItems (layEnd (spItemsD8 12) (geo.laneAt isp)))
    (ksLinkProg2 true) (linkRep M o.link)
  typed : tyRuns M h (geo.laneAt ity) o.ty

theorem reduced (c : Cells M q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (hdr : Inputs M h) :
    HsA ctx M reduce (fun p => Reduced M h p.1 p.2) := by
  have gate : gateC.val M = 1 := by
    change FE.ofK (M.k (pbC+1)) = 1
    rw [c.flag]; rfl
  unfold reduce
  refine hsA_bind (Lvm6.QK.treeHar 18 (by decide) (geo.laneAt itree) gateC ctx M gate) fun t ht => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun b hb => ?_
  have eb : ev2 M b = 1 := by simp [ev2,hb]
  refine hsA_bind (spG6MultiD8_har 12 (geo.laneAt isp) gateC gate) fun sp hs => ?_
  refine hsA_bind (ksLinkG6_2_har true (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC gate eb)
    fun l hl => ?_
  refine hsA_bind (typed_runs c n ok hdr (geo.laneAt ity)) fun ty hy => ?_
  exact hsA_pure ⟨ht,eb,hs,hl,hy⟩

end Packed674.Unified.Terminal
