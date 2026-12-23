import TerminalSlices

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open private Lvm6.Inner4Ary.Node.afterV_treeProg18_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_spCaller6D8_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_ksLinkProg2_lens from Lvm6Inner4Node
open private Lvm6.Inner4Ary.Node.afterV_ty2Inner4Prog3_lens from Lvm6Inner4Node

structure Results where
  tree : Lvm6.K.TreeOut
  sponge : Lvm6.K.SpOut
  link : Link2Out
  typed : Ty2Out

structure Matches (M : Mem) (t : TreeOutC) (o : PureOutE) (r : Results) : Prop where
  tree : TreeRep M t r.tree
  treeShape : r.tree.ρ.length = 17 ∧ r.tree.en.pt.length = 22 ∧ r.tree.en.s.length = 64
  sponge : Lvm6.QK.SpRep M o.sp r.sponge
  spongeShape : SpongeShapeD8 12 r.sponge
  link : linkRep M o.link r.link
  linkShape : r.link.kchal.length = 17 ∧ r.link.shift.length = 12 ∧ r.link.vals.length = 6
  typed : o.ty.rx.map (ev2 M) = r.typed.rx ∧ o.ty.ry.map (ev2 M) = r.typed.ry ∧
    o.ty.vPure.map (ev2 M) = r.typed.vPure ∧ o.ty.vLeaf.map (ev2 M) = r.typed.vLeaf ∧
    o.ty.rv.map (ev2 M) = r.typed.rv
  typedShape : r.typed.ry.length = 22 ∧ r.typed.rv.length = 4

def commitClaims (M : Mem) : List StackClaim6 :=
  let a := geo.laneAt 1
  [(fun pt => eqPt ((draws M a 44).take 22) pt, ev2 M (ld2 (a + 9 * 44))),
   (fun pt => eqPt ((draws M a 44).drop 22) pt, ev2 M (ld2 (a + 9 * 44 + 2)))]

def Results.high (r : Results) (y : Hdr4) : Reduction :=
  (⟨r.tree.en.pt.take 21, fun z => r.tree.en.s.getD z 0⟩, treeCols4 y.h r.tree)

def Results.low (r : Results) : Reduction :=
  (⟨r.sponge.2.2.2.pt ++ [0,0], fun z => r.sponge.2.2.2.s.getD z 0⟩, spClaims4 r.sponge r.link)

def Results.stackClaims (r : Results) (M : Mem) (y : Hdr4) :=
  claims (commitClaims M) (r.high y) r.low (ty2Claims4At layLeaf4 layPure4 true r.typed)

noncomputable def Results.tail (r : Results) (M : Mem) (y : Hdr4) :=
  finish (slices (r.high y) r.low) (r.stackClaims M y)

attribute [local irreducible] layLeaf4 layPure4 geo shape schedule plan openings finish

theorem phases {M : Mem} {h : Header} {t : TreeOutC} {o : PureOutE}
    {vs : List V.Val} (seg : Segments M vs) (red : Reduced M (nodeHeader h) t o) :
    ∃ r : Results, Matches M t o r ∧
      (afterV (r.tail M (treeHeader h)) (seg.ring ++ seg.opening) = some (.ret true) →
        V.replay (Unified.program (nodeHeader h) (treeHeader h)) vs = true) := by
  have hc := commit_after 194 _ seg.cap.pow seg.cap.scalar seg.cap.events
  obtain ⟨tr,ht,rt⟩ := afterV_of_runs red.tree seg.treeMatch.pow seg.treeMatch.scalar seg.treeMatch.events
  obtain ⟨sp,hs,rs⟩ := afterV_of_runs red.sponge seg.spMatch.pow seg.spMatch.scalar seg.spMatch.events
  obtain ⟨lk,hl,rl⟩ := afterV_of_runs red.link seg.lkMatch.pow seg.lkMatch.scalar seg.lkMatch.events
  obtain ⟨ty,hy,ry⟩ := afterV_of_runs red.typed seg.tyMatch.pow seg.tyMatch.scalar seg.tyMatch.events
  let r : Results := ⟨tr,sp,lk,ty⟩
  refine ⟨r,⟨rt,Lvm6.Inner4Ary.Node.afterV_treeProg18_lens _ _ ht,
    rs,Lvm6.Inner4Ary.Node.afterV_spCaller6D8_lens _ _ hs,
    rl,Lvm6.Inner4Ary.Node.afterV_ksLinkProg2_lens true _ _ hl,
    ry,Lvm6.Inner4Ary.Node.afterV_ty2Inner4Prog3_lens _ _ _ _ _ _ _ _ _ _ hy⟩,?_⟩
  intro hend
  have tv : afterV (tree4Leaf (treeHeader h)) seg.tree = some (.ret (r.high (treeHeader h))) := by
    unfold tree4Leaf
    rw [← List.append_nil seg.tree,afterV_bind_append _ ht]; rfl
  have sv : afterV (sponge4Pure true (nodeHeader h)) (seg.sponge ++ seg.link) =
      some (.ret r.low) := by
    unfold sponge4Pure spongePhaseInner4
    rw [← List.append_nil seg.link,bind_assoc,afterV_bind_append _ hs,bind_assoc,afterV_bind_append _ hl]
    rfl
  have yv : afterV (typed4Pure true (nodeHeader h)) seg.typed =
      some (.ret (ty2Claims4At layLeaf4 layPure4 true ty)) := by
    have len : (nodeHeader h).accIn.1.length = phiVarsBoth := by simp [nodeHeader,phiVarsBoth]
    have req : afterV (VerifierProgram.require ((nodeHeader h).accIn.1.length = phiVarsBoth)) [] =
        some (.ret ()) := by unfold VerifierProgram.require; rw [ite_eq_left len]; rfl
    unfold typed4Pure typed4PureAt
    rw [show seg.typed = [] ++ (seg.typed ++ []) by simp,afterV_bind_append _ req,afterV_bind_append _ hy]
    rfl
  apply Lvm6.Node.replay_of_afterV
  rw [seg.eq,Unified.program,afterV_bind_append _ hc,Unified.reductions,afterV_bind_append _ tv,
    afterV_bind_append _ sv,afterV_bind_append _ yv]
  exact hend

attribute [local irreducible] reduce circuit Cost.opening Emit.packet program

/-- All arithmetic preceding the two-slice batch follows from the actual
    circuit and the public matrix check. The continuation consumes only
    the batch and opening constraints and the corresponding event suffix. -/
theorem arithmetic_of_tail {ly : Lay} {z : Nat → FK} {q : Stack} {x : Lvm6.Hdr}
    (c : Cells (memOf ly z) q (publicWords x)) (n : x.accIn.1.length = 44)
    (ok : Grid.matrix x) (sat : Satisfied ly z)
    (tail : let M := memOf ly z
            let h := localHeader M (Emit.packet q).π
            ∀ {vs} (seg : Segments M vs) {t o p} {r : Results},
            Ok (ctxOf program) M (Cost.opening t o layLeaf4 layPure4 ccbC gateC) p →
            ev2 M o.isB2 = 1 → Matches M t o r →
            afterV (r.tail M (treeHeader h)) (seg.ring ++ seg.opening) = some (.ret true)) :
    Arithmetic (memOf ly z) (localHeader (memOf ly z) (Emit.packet q).π) := by
  intro vs events
  obtain ⟨seg⟩ := segments events
  obtain ⟨hr,_,_,p,hp⟩ := circuit_parts sat.main
  have red := reduced c n ok (inputs c) _ hr.1 hr.2
  obtain ⟨r,rep,run⟩ := phases seg red
  exact run (tail seg hp red.mode rep)

end Packed674.Unified.Terminal
