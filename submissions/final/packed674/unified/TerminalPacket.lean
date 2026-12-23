import TerminalSigned
import UnifiedDigest

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm.X (lanesOf)
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Tower32 Placement
open Emit (plan)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 30000

variable {q : Stack} {M : Mem} {pub : Nat → K}

theorem Cells.lane_eq (c : Cells M q pub) (i : Nat) (hi : i < 34875) :
    (M.k (sbC+i)).val.toBitVec = Emit.lane q i := by
  rw [c.stream i (by omega), Placement.stream, ite_eq_left hi]
  rfl

theorem Cells.trace_eq (c : Cells M q pub) :
    decode6 plan (wsOf M) = (Emit.packet q).tr := by
  have f := plan4OutFacts_of_ok Emit.geometry.2.2.2
  have n : 6 + lanesOf (blkLens Emit.spec.trBlks) = 34875 := f.hTot
  unfold wsOf
  rw [decode6_readTrace4 _ f.hPlens (fun l hl => (f.hLens8 l hl).1) (by omega)]
  exact readTrace6_congr _ fun i hi => c.lane_eq i (by omega)

theorem Cells.sig_eq (c : Cells M q pub) :
    (Emit.packet q).σ = sigAt' M.k sigI4.sg := by
  unfold Emit.packet
  apply sigOf_eq_sigAt4
  intro i hi
  rw [c.sigma i hi]
  unfold words Placement.view
  rw [ite_eq_right (by unfold sigY; omega), ite_eq_right (by omega), ite_eq_left (by unfold pubY; omega),
    Nat.add_sub_cancel_left, signature, ite_eq_left hi]
  unfold Emit.lane stW sigBase streamBase
  rw [Nat.add_assoc]
  rfl

open Lvm.Typed Lvm.Loop.Build Lvm6.Inner4Ary.Asm

attribute [local irreducible] reduce Cost.directLinks Cost.opening signedHeader

private theorem parts {α β γ : Type} {c : Ctx} {p : Ptr}
    (r : BM (α × β)) (ln : BM Unit) (sg : BM γ) (op : α → β → BM Unit)
    (u : BM (α × β × γ)) (hu : u = (do
      let (t,o) ← r
      ln
      let so ← sg
      pure (t,o,so)))
    (h : Ok c M (do let (t,o,_) ← u; op t o) p) :
    Ok c M r p ∧ (∃ d, Ok c M ln d) ∧ (∃ a, Ok c M sg a ∧ (u p).1.2.2 = (sg a).1) ∧
    ∃ b, Ok c M (op (r p).1.1 (r p).1.2) b := by
  subst u
  obtain ⟨hb,ho,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨hr,hd,e₀⟩ := Lvm.QSig.ok_bind' hb
  generalize (r p).1 = z at hd e₀ ⊢
  cases z
  obtain ⟨hl,hh,e₁⟩ := Lvm.QSig.ok_bind' hd
  obtain ⟨hs,_,e₂⟩ := Lvm.QSig.ok_bind' hh
  have eq := e₀.trans (e₁.trans e₂)
  rw [pure_apply_eq] at eq
  rw [eq] at ho ⊢
  exact ⟨hr,⟨_,hl⟩,⟨_,hs,rfl⟩,⟨_,ho⟩⟩

theorem circuit_parts {c : Ctx} {p : Ptr} (h : Ok c M circuit p) :
    Ok c M reduce p ∧ (∃ d, Ok c M Cost.directLinks d) ∧
    (∃ u, Ok c M (signedHeader sigI4) u ∧
      (beforeOpening p).1.2.2 = (signedHeader sigI4 u).1) ∧
    ∃ r, Ok c M (Cost.opening (reduce p).1.1 (reduce p).1.2 layLeaf4 layPure4 ccbC gateC) r := by
  exact parts reduce Cost.directLinks (signedHeader sigI4)
    (fun t o => Cost.opening t o layLeaf4 layPure4 ccbC gateC) beforeOpening rfl h

attribute [local irreducible] Emit.packet Emit.plan beforeOpening sigSpecsW

/-- The arithmetic circuit authenticates the same trace and signature
    emitted twice by the outer extractor. -/
theorem Satisfied.authenticate {ly : Lay} {z : Nat → FK} (sat : Satisfied ly z)
    (s : Sponge q) (c : Cells (memOf ly z) q pub) (flag : (memOf ly z).k (pbC+1) = 1) :
    TraceFacts (wsOf (memOf ly z)) ∧ HeaderFacts (memOf ly z) sigI4 ∧
    SigOk (digAt (memOf ly z).k sigI4.vk) (traceDigest (Emit.packet q).tr) (Emit.packet q).σ = true := by
  obtain ⟨_,⟨_,hl⟩,⟨_,hs,eq⟩,_⟩ := circuit_parts sat.main
  have tr := trace_facts sat.aux flag sat.rows hl
  obtain ⟨ks,md⟩ := signature_inputs s c tr
  have bits := bitsOuts4 sat.aux.bits sat.rows
  have facts : HeaderFacts (memOf ly z) sigI4 := by
    refine signedHeader_sound hs flag ks rfl rfl (bits _ ?_) ?_
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    · intro S h
      rw [← eq] at h
      exact bits S (List.mem_append_left _ (List.mem_append_left _ h))
  refine ⟨tr,facts,?_⟩
  rw [c.sig_eq,← c.trace_eq,← md]
  exact facts.signed

end Packed674.Unified.Terminal
