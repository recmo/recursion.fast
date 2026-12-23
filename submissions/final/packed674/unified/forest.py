"""Specialize the pinned Fiat–Shamir forest to the shared argument."""
from pathlib import Path
import re
import sys
from front import section


def forest(src):
    pre = """import UnifiedRecovery
import UnifiedTranscript

namespace Packed674.FiatShamir
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Lvm6.Inner4Ary.Whir4Ext
"""
    pre += section(src, "open RecursionFast", "/-! ## 1.")
    pre += """abbrev Pair := Hdr4 × Hdr4

def seedPair (hdr : ByteArray) : Pair :=
  let h : Unified.Header := ⟨Unified.readDigestAt hdr 8, Unified.readDigestAt hdr 40,
    Unified.readDigestAt hdr 72, hdr⟩
  (Unified.nodeHeader h, Unified.treeHeader h)

noncomputable def argument (_b : ℕ) (x : Pair) := Unified.program x.1 x.2

noncomputable def argumentSpec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (b : ℕ) (x : Pair) :
    Spec (argument b x) (fun h => h = [])
      (fun ok h => ok = true → Unified.recovered x.1 x.2 h ∧ Unified.descentEvidence h) ε4 0 0 :=
  Unified.program_spec hSL hSP x.1 x.2

theorem no_grind (b : ℕ) (x : Pair) {h : List Ev}
    (hr : (argument b x).Reachable h) : grindBits h = 0 :=
  Lvm6.Whir.reach_noGrind_zero (Unified.program_noGrind x.1 x.2) [] h
    (VerifierProgram.reach_nil_iff.2 hr)

private theorem bl_len (b : ByteArray) : (Lvm.Replay.bl b).length = b.size := rfl

def rdWidths4 (_b : ℕ) : List ℕ := Unified.schedule.flatMap rdWidths4Item

"""
    s = section(src, "theorem rdWidths4_pos", "/-- Number of `.read`")
    s += section(src, "inductive Reads4 (b", "/-- Well-formed seed header")
    s += """def ValidSeedHdr4 (hdr : ByteArray) (b : ℕ) (x : Pair) : Prop :=
  hdr.data.getD 7 0 = 50 ∧ hdr.size = Unified.headerBytes ∧ b = 0 ∧ x = seedPair hdr

"""
    s += section(src, "inductive IsNode4 (L", "  unfold rdWidths4\n  split_ifs")
    s += """  cases hget : (rdWidths4 b)[k]? with
  | none => simp [List.getD_eq_getElem?_getD, hget]
  | some w =>
    simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    exact hAll Unified.schedule w (List.mem_of_getElem? hget)

"""
    s += section(src, "private theorem reads4_length_even", "        rcases hv1.2 with")
    s += """        rcases hv1 with ⟨_,_,rfl,rfl⟩
        rcases hv2 with ⟨_,_,rfl,rfl⟩
        rfl
"""
    start = src.index("        rcases hv1.2 with")
    s += section(src[start:], "      | capStart hI2", "/-- If a `.prog` node `j` on a sub-1")
    s += section(src, "theorem extInner4Rich_of_node_ret", "/-- If a `.prog` node `j` on a sub-1")
    s += section(src, "end Potential4", "/-! ### 5c.")
    s = s.replace("rcases hv.2 with ⟨_, hs, _, _⟩ | ⟨_, hs, _, _⟩ <;> rw [hs] <;> decide",
                  "rw [hv.2.1]; decide")
    s = s.replace("ExtInner4 b x h ∧ RGInner4 b h", "Unified.recovered x.1 x.2 h ∧ Unified.descentEvidence h")
    s = s.replace("progInner4 inner4Phases", "argument").replace("specInner4", "argumentSpec")
    s = s.replace("progInner4_grindBits", "no_grind").replace("extInner4Rich_of_node_ret", "of_return")
    s = re.sub(r"\bHdr4\b", "Pair", s)
    return pre+s.replace("μI_inner4", "jointPotential").replace("dif_pos", "dite_eq_left").replace("dif_neg", "dite_eq_right")+"end Packed674.FiatShamir\n"


if __name__ == "__main__":
    print(forest(Path(sys.argv[1]).read_text()), end="")
