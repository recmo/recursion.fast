"""Specialize the pinned word-copy proofs to the two projections of one stack."""
from pathlib import Path
import re
import sys
from front import section


def leaf(src):
    proof = """
theorem leaf_sem (I : Array Word) (s0 : St) (q : Stack) (om1 : Inv s0.M)
    (hO0 : s0.o = #[]) (hszL0 : 2 ^ 36 ≤ s0.M.size) (hCols : Stores s0 q) :
    decodeWit (semXIR I leaf s0).o.toList = some (.leaf (blocksOfAt 17 (region 21 true q))) := by
    rw [leaf, semXIR_seq]
"""
    proof += section(src, "    have hsrc : ∀ m < 64, regs ≤ colB4", "    have hpick : pick4 lane4KTree96")
    proof = proof.replace("colB4 0 + str4 0 * (2 * m)", "source (128 + m)").replace("regs, colB4, str4, ht4", "regs, source, columns")
    proof = proof.replace("(om3.symm ▸ hszL0)", "hszL0").replace("(om2.trans hO0)", "hO0")
    proof = proof.replace("(semXIR I (modeEqIR 0 rModeF) sl0)", "s0").replace("finLeaf4X", "(finIR4 (fun m => source (128 + m)) 64)")
    proof = proof.replace("(dec4 U0)", "(region 21 true q)")
    proof = proof.replace("om5 _ (by simp only [regs, source, columns]; omega), hCols m", "hCols (128 + m)")
    proof = proof.replace("m * stride4 + r = xw", "(128 + m) * stride4 + r = 2 ^ 21 + xw")
    return proof+"""    rw [lo1, hOfin, List.nil_append, hcols]
    exact decodeWit_witWords _ (by simp [Wit.Fits, length_blocksOfAt])

"""


def node(src):
    proof = """
theorem node_sem (I : Array Word) (c' h : Digest)
    (hCpTape : (List.range 4).map (fun j => I.getD (18 + j) 0) = packBytes c'.toList)
    (hHTape : (List.range 4).map (fun j => I.getD (22 + j) 0) = packBytes h.toList)
    (q : Stack) (s0 : St) (om1 : Inv s0.M) (hO0 : s0.o = #[])
    (hsz_s0 : 2 ^ 36 ≤ s0.M.size) (hCols : Stores s0 q) :
    let P0 := planPure4_t7
"""
    base = section(src, "private theorem pure4OutAllIR_sem", "private theorem sem_dec_ok")
    proof += section(base, "    let p0 :", "  obtain ⟨om1")
    proof += """  have hO_s0 : s0.o.toList = [] := by rw [hO0]
"""
    proof += section(base, "  simp only [pure4OutAllIR", "  obtain ⟨m5i")
    proof += section(base, "  have hrw0 :", "    cases isB2")
    proof += section(base, "      obtain ⟨e5, g5, i5⟩ := child4OutIR_sem I plan4OutOk_pure4", "    cases isB2\n    · exact child4_fits_plan")
    proof += "    exact child4_fits_plan planPure4_ok_fits.1 planPure4_ok_fits.2 _ _ _\n"
    proof += next(line for line in base.splitlines() if line.startswith("  exact decodeWit_witWords"))+"\n"
    proof = proof.replace("outBranch4", "node").replace("pure4OutAllIR", "node")
    proof = proof.replace("sl0", "s0").replace("((g1 y hy).trans (om5 y hy))", "(g1 y hy)")
    for a,b in ((12,18),(8,22)):
        proof = proof.replace(f"tcp6IR {a} 4", f"tcp6IR {b} 4").replace(f"(a := {a})", f"(a := {b})")
    proof = proof.replace("    rw [m5fr _ (by simp only [regs, tB6]; omega)]\n", "")
    proof = proof.replace("m5fr y hrg, ", "").replace("m5o, ", "").replace("m5z, ", "")
    proof = proof.replace("q5a", "q4").replace("m5i", "c4i")
    proof = proof.replace("(.ite rModeF (child4OutIR pure4OutSpec tB6 sBInner4_4) (child4OutIR leaf4OutSpec tB6 sBInner4_4))", "(child4OutIR pure4OutSpec tB6 sBInner4_4)")
    return proof.replace("(dec4 U0)", "q").replace("dec4 U0", "q")


def generate(src):
    out = """import UnifiedDecode

namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
"""
    out += section(src, "open RecursionFast", "open scoped ENNReal")+"open scoped ENNReal\n"
    out += leaf(src)
    out += section(src, "private theorem copy2Lanes4_sem", "private theorem readEntries_len_and_bound4")+node(src)
    out = out.replace("copy2Lanes4", "pair").replace("colB4 0", "columns").replace("colB4,", "columns,").replace("[colB4]", "[columns]").replace("regs, colB4]", "regs, columns]")
    out = out.replace("  intro s'\n  simp only [s', pair,", "  intro s'\n  simp only [s', pair, source,")
    out = out.replace("hCols : Stores s0 q) :\n    let P0", "hCols : ∀ m < 256, ∀ r < stride4, rd s0.M (columns + str4 0 * (2 * m) + r) = (q (m * stride4 + r)).toBitVec) :\n    let P0")
    out = out.replace("signedWords p0", "RecursionFast.signedWords p0")
    out = out.replace("rw [e5, htr, hsig0]; rfl", "rw [e5, htr, hsig0]")
    out = out.replace("str4 0 *", "2 ^ 22 *").replace(", str4, ht4", "")
    for m in (21, 23):
        old = "congr 2; simp only [stride4] at hj14 ⊢; omega"
        new = f"rw [show {m} * stride4 + (j - stride4) = 2 ^ 15 * {m//2} + j by simp only [stride4] at hj14 ⊢; omega]"
        out = out.replace(old,new,1)
    opens = ""
    for name in ("finIR4_sem", "child4_fits_plan", "planPure4_ok_fits", "planLeaf4_ok_fits"):
        full = "Lvm6.Inner4Ary.XDesc."+name
        opens += "open private "+full+" from Lvm6Inner4XDesc\n"
        out = re.sub(r"\b"+name+r"\b", full, out)
    return out.replace("theorem leaf_sem", opens+"\ntheorem leaf_sem")+"\nend Packed674.Unified.Machine\n"


if __name__ == "__main__":
    print(generate(Path(sys.argv[1]).read_text()), end="")
