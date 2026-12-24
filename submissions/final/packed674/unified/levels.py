"""Generate the shared-opening machine proof from the pinned two-level lemmas."""
from pathlib import Path
import re
import sys

from front import numbers, section


def layout(s):
    s = re.sub(r"(tb4 0|tS4 0) \+ 1([45])", lambda m: m[1] + " + 1" + str(int(m[2])+2), s)
    for i, names in enumerate((
        ("first", "buffer", "tables", "scratch", "columns", "16391", "8"),
        ("last", "buffer1", "tables1", "scratch1", "columns1", "516", "5"),
    )):
        level, buf, tab, tmp, col, degree, rounds = names
        mapping = {"Lv4 FDep4": level, "gs4": level+".gs", "bf4": buf,
                   "tb4": tab, "tS4": "("+tab+" + 16)", "colB4": col,
                   "B4": tmp, "d4": degree, "rnd4": rounds}
        for name, value in mapping.items():
            s = re.sub(r"\b"+name+" "+str(i)+r"\b", value, s)
    return s.replace("bDep4", "cutoff")


def groups(src, i):
    s = section(src, "private theorem grpsOK4", "/-! ### Structural")
    pre, a, b = s.split("  · simp only [gs4, GrpsOK]")
    pre = pre.split("\n  interval_cases i\n")[0]
    pre = pre.replace("grpsOK4 {i : ℕ} (hi : i < 2)", "groups"+str(i))
    pre = pre.replace("interval_cases i <;> simp only [rnd4] at hk <;> ", "")
    pre = re.sub(r"\bi\b", str(i), pre)
    level, group, body = ("last", "lastGroup", b) if i else ("first", "group", a)
    return layout(pre+"\n  · simp only ["+level+", GrpsOK]"+body.replace("grp4, rnd4", group).replace("grp4", group))+"\n"


def generate(src):
    out = """import UnifiedSegment
import UnifiedExpand

namespace Packed674.Unified.Machine
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Inner4Ary.XDesc
"""
    out += section(src, "open RecursionFast", "open scoped ENNReal")+"open scoped ENNReal\n\n"
    out += layout(section(src, "private theorem num4_1", "private theorem num4_0"))
    out += layout(numbers(section(src, "private theorem num4_0", "private theorem grpsOK4"),
                          {7: 8, 256: 512, 98: 194})).replace("wB4 0", "rows")
    out += groups(src, 0)+groups(src, 1)
    out += section(src, "private theorem bitsToNat_whir_eq", "private theorem holdsW_rows4_0_leaf")
    facts = section(src, "private theorem dec4_of_rep", "private noncomputable def mid4Of")
    facts = facts[:facts.index("  simp only [FDep4")] + "  interval_cases i <;> interval_cases k <;> decide +kernel\n\n" + section(facts, "private theorem fdep4_hi_bounds", "  simp only [FDep4") + "  interval_cases k <;> decide +kernel\n\n"
    out += layout(numbers(facts, {7: 8}))
    out += section(src, "private theorem fin4_par_facts", "private theorem mid4_par_facts")
    mid = section(src, "private theorem mid4_par_facts", "private theorem leaf4LaneIdx_lt")
    mid = mid[:mid.rindex("  · refine")].replace(" (isPure : Bool)", "").replace("  cases isPure\n", "")
    out += numbers(mid.replace("(mid4Of isPure)", "initial"), {7: 8, 8: 9, 264080: 265000})
    out += core(src)
    return re.sub(r"\b(dec4|MA_w₀4|w₀4)\b", r"Packed674.Unified.\1", out)+"\nend Packed674.Unified.Machine\n"


def core(src):
    proof = section(src, "private theorem descInner4_sem_core", "/-! ### Output Semantics")
    proof = proof[:proof.index("  have hW0_and_exp")] + """
  have read : ∀ p < 2 ^ 22, ∀ t < 194, rdK s0a.M (rows + 194 * p + t) =
      (word4Of L cap0 22 1552 p).getD t 0 := by
    intro p hp t ht
    have low : regs ≤ rows + 194 * p + t :=
      le_trans (by decide : regs ≤ rows) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have high : rows + 194 * p + t < cutoff := by
      clear * - hp ht
      change 700000000 + 194 * p + t < 1630000000
      omega
    unfold rdK
    rw [g2 _ low (Or.inl (lt_of_lt_of_le high (by decide : cutoff ≤ columns))), hF1 _ low high]
    exact hr0 p hp t ht
  have hW0_and_exp := expand_sem I s0a g3 hsz0a (word4Of L cap0 22 1552) read
    (20, 64, word4Of L cap1 20 512)
  rw [← hcm] at hW0_and_exp
""" + proof[proof.index("  obtain ⟨eb1, eb2, eb3, hW0b"):]
    proof = proof.replace("private theorem descInner4_sem_core", "theorem descent_sem")
    proof = proof.replace(" {isPure : Bool}", "").replace(" {N₀ : ℕ}", "")
    proof = re.sub(r"    \(hI6 : .*\n", "", proof)
    proof = proof.replace("(if isPure then lane4KContig 98 else lane4KTree96)", "Packed674.Unified.lane")
    proof = proof.replace("(if isPure then 784 else 768)", "1552")
    proof = proof.replace("if isPure then 98 else 96", "194")
    proof = proof.replace("(mid4Of isPure)", "initial").replace("mid4Of,", "initial,")
    proof = proof.replace("mid4_par_facts isPure", "mid4_par_facts").replace("cases isPure <;> decide", "decide")
    proof = proof.replace("descInner4", "descent").replace("expBranch4", "expand")
    proof = proof.replace("Multiaffine 21", "Multiaffine 22").replace("wB4 0", "rows")
    proof = proof.replace("dsimp only [Lv4]", "dsimp only [first]")
    proof = re.sub(r"grpsOK4 \(i := (\d)\) \(by decide\)", r"groups\1", proof)
    return layout(numbers(proof, {7: 8, 128: 256, 256: 512, 264080: 265000}))


if __name__ == "__main__":
    print(generate(Path(sys.argv[1]).read_text()))
