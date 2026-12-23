"""Specialize the pinned machine front proof to the combined commitment."""
from pathlib import Path
import re
import sys


def section(text, start, end):
    a = text.index(start)
    return text[a:text.index(end, a)]


def numbers(text, table):
    return re.sub(r"\b[0-9]+\b", lambda m: str(table.get(int(m[0]), m[0])), text)


def generate(tree):
    front = (tree / "Lvm6Inner4XFront.lean").read_text()
    spec = (tree / "Lvm6Inner4XSpec.lean").read_text()
    out = """import UnifiedReader
import UnifiedMachine

namespace Packed674.Unified.Machine
open Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 6000000

""" + section(front, "open RecursionFast", "/-! ## 1. Layout Constants")
    out += """
def proofSize := 166408
def chainSize := messages.length + 1
def sources := srcsAux4 shape.levels schedule headerBytes 1
def startEvent := 5676
def query (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (message p).1 ((message p).1 + (message p).2)

theorem chain_checked : messages.all (msgOk4 proofSize) = true ∧
    chainSize = 1182 ∧ proofSize < 2 ^ 32 := by decide +kernel

"""
    # The machine's scan theorem allows N < 2^11. The wrapper's old
    # 1024 bound was narrower than the 1182 entries in this schedule.
    chain = section(front, "theorem chain4_sem_gen", "/-- Challenge copy table")
    chain += section(front, "private theorem chain4_sem_exists", "/-- **Full front semantics")
    out += chain.replace("chain4_sem_gen", "chain_sem").replace("nCh ≤ 1024", "nCh < 2 ^ 11")
    copies = section(front, "def fillChTab4 ", "def fillIR4 ")
    copies += section(front, "theorem fillChTab4_facts", "theorem wf_frontIRLeaf4")
    out += numbers(copies, {1000: 1200, 48: 52}).replace("List.range 7", "List.range 8").replace("fillChTab4", "copies")
    out += section(spec, "private def capIdxOk4 ", "theorem n0_eq4_leaf")
    n0 = section(spec, "theorem n0_eq4_pure", "end Lvm6.Inner4Ary.XSpec")
    out += numbers(n0, {57: 65, 1600: 5741})
    events = section(front, "private def checkSlice4", "private theorem srcsLeaf4_whir_ok")
    events += section(front, "private theorem srcsPure4_whir_ok", "private theorem chain4_sem_exists")
    # Event offsets shift by seven fold events plus one high coefficient.
    out += numbers(events, {49: 56, 56: 64, 98: 106, 133: 141, 650: 658}).replace(
        "List.range 7", "List.range 8")
    main = section(front, "theorem frontIRPure4_sem", "end Lvm6.Inner4Ary.XFront")
    main = main.replace("N₀ + 98", "N₀ + 106").replace("k < 7", "k < 8")
    main = main.replace("wB4 0", "rows").replace("capW4Pure 0", "124").replace("capW4Pure 1", "8629")
    main = main.replace("(Or.inr (Or.inl rfl)) (by decide)", "(by decide) (by decide)")
    main = main.replace("read4IR_sem", "read_aligned", 1)
    main = main.replace("hfr3 y hy (Or.inl (by simp only [chEnd, wB4]", "hfr3 y hy (Or.inl (by simp only [chEnd, rows]")
    main = main.replace("simp only [wB4, bX4]", "simp only [rows, bX4]")
    main = main.replace("≥ 134217728 := by simp only [wB4]", "≥ 650000000 := by simp only [rows]")
    main = main.replace("< wB4 1 := by simp only [wB4]", "≥ wB4 1 + 64 * 2^20 := by simp only [wB4, rows]")
    main = main.replace("(Or.inl hlt5)", "(Or.inr hlt5)")
    main = main.replace(" {cl : StackClaim6}", "").replace("fillChTab4", "copies").replace("frontIRPure4", "front")
    main = main.replace("pLPure4_eq", "layout.1").replace("pLPure4", "logWord")
    main = main.replace("bX4", "logBase").replace("chainOKPure4", "chain_checked")
    main = main.replace("msgPure4", "message").replace("msgsPure4", "messages").replace("nChPure4", "chainSize")
    main = main.replace("pzPure4", "proofSize")
    main = numbers(main, {57:65, 49:56, 98:194, 840:952, 2888:3000, 784:1552,
                          19120:68992, 21168:71040, 2381:8613, 14:16, 7940:16766})
    # Explicit addresses keep the arithmetic solver independent of the
    # large symbolic states in the local context.
    block = section(main, "    rw [rdK, ts2 _", "    exact hr0 p hp t ht'")
    small = block.replace("_ (by simp only [regs]; omega)", "(rows + 194*p + t) (le_trans (by decide) haddr)")
    small = small.replace("(by simp only [FDep4]; omega)", "(le_trans (by decide) haddr)")
    small = small.replace("hnotIn _ (Or.inr (by omega))", "hnotIn _ (Or.inr (le_trans (by decide) haddr))")
    main = main.replace(block, small)
    out += main
    out = numbers(out, {405:1102, 459:1158, 19008:68864, 63480:134088})
    out = out.replace("n0_eq4_pure", "start_eq").replace("srcsPure4", "sources")
    out = out.replace("N0Pure4", "startEvent").replace("fsQPure4", "query")
    opens = ""
    for module, names in [
        ("XFront", ["tab4_length", "tab4_getD", "eOfBytes_rdE2", "chalOf_rdE2"]),
        ("XSpec", ["forall₂_getElem4"]),
    ]:
        for name in names:
            full = f"Lvm6.Inner4Ary.{module}.{name}"
            opens += f"open private {full} from Lvm6Inner4{module}\n"
            out = out.replace(name, full)
    return out.replace("def proofSize", opens + "\ndef proofSize") + "end Packed674.Unified.Machine\n"


if __name__ == "__main__":
    print(generate(Path(sys.argv[1])), end="")
