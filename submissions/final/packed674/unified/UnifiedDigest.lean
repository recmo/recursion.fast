import UnifiedSignature
import TerminalCells

namespace Packed674.Unified.Terminal.Placement
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.KG
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Emit (plan)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

variable {q : Stack} {M : Mem} {pub : Nat → K}

theorem message_byte (c : Cells M q pub) {p : Nat} (hp : p < 279072) :
    msgBytes (msg q) (p/136) (p%136) = (wordsBytes (wsOf M)).getD p 0 := by
  have hb : p % 136 % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : p = 8 * (17 * (p / 136) + p % 136 / 8) + p % 136 % 8 := by omega
  have hc := (laneK_wsOf M (j := 17*(p/136)+p%136/8) (by omega)).trans (c.stream _ (by omega))
  have hl : lw (wsOf M) (17*(p/136)+p%136/8) = (stream q (17*(p/136)+p%136/8)).toBitVec.toNat := by
    rw [← laneK_val, hc]
    rfl
  conv_rhs => rw [e]
  rw [byte_of_lane _ _ _ hb, toUInt8_mod, hl]
  simp only [msgBytes, msg, ite_eq_left (show p/136 < 2052 by omega)]
  exact Lvm6.QK.W.byteW_lane6 _ hb

theorem trace_digest (s : Sponge q) (c : Cells M q pub) (facts : TraceFacts (wsOf M)) :
    Lvm.KSponge.stDigest (st q 2051) = traceDigest (decode6 plan (wsOf M)) := by
  have hin : ∀ i, 0 < i → i < Lvm.KSponge.nBlk 279000 → cont i = true := by
    intro i hi hu
    change i < 2052 at hu
    simp [cont, show 1 ≤ i by omega, hu]
  refine traceDigest_of_KS 12 (column q) _ _ _ (spongeRel s) 279000 (by decide) hin ?_ _ ?_
  · intro p h1 h2
    change p < 279072 at h2
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
        show p % RecursionFast.Keccak.rate = p % 136 from rfl, message_byte c h2]
    exact facts.pad p h1 h2
  · rw [← facts.encoded]
    have hsz : 279000 ≤ (wordsBytes (wsOf M)).length := by
      rw [wordsBytes_length, wsOf_length]
      decide
    refine List.ext_getElem (by rw [Lvm.KSponge.streamOf_length, List.length_take]; omega) fun p h1 h2 ↦ ?_
    have hp : p < 279000 := by rw [Lvm.KSponge.streamOf_length] at h1; exact h1
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl, message_byte c (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem signature_inputs (s : Sponge q) (c : Cells M q pub) (facts : TraceFacts (wsOf M)) :
    SigKSin sigI4 M.k ∧ digAt M.k sigI4.md = traceDigest (decode6 plan (wsOf M)) := by
  have h : SignatureCells q M.k := ⟨c.x,c.y,c.md⟩
  exact ⟨sig_inputs s h, (md_eq h).trans (trace_digest s c facts)⟩

end Packed674.Unified.Terminal.Placement
