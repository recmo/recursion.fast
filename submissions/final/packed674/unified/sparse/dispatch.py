"""Specialize the recursive lifting proofs for the sparse terminal reader."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
BRANCHES = ("JointInner", "JointDispatch", "JointXBranch", "JointXDecode",
            "UnifiedDispatch", "UnifiedSecurity", "UnifiedLegacy", "UnifiedFallback")
RENAMES = {
    "succinct": "sparseV",
    "inner_unchanged": "sparse_unchanged",
    "accV_succinct_of_VInner4Acc": "accV_sparse_of_VInner4Acc",
    "sFits_accV_final": "sFits_accV_sparse",
    "inner4_branch_extract": "sparse_inner4_branch_extract",
}


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one {old!r}")
    return text.replace(old, new)


def specialize(text):
    return re.sub(r"\b(" + "|".join(RENAMES) + r")\b", lambda m: RENAMES[m[0]], text)


def inner(text):
    # Reuse the non-terminal extraction proof, including out-of-domain search,
    # against the actual sparse acceptance predicate. The original bundle
    # retains its own proof and definitions.
    text = specialize(text)
    text = text[:text.index("theorem inner_eq ")] + text[text.index("private theorem rel_of_inner4ModeWitness "):]
    return "import PackedInner\nimport SparseDispatch\n" + text


def rewrite(name, text):
    if name in BRANCHES:
        text = specialize(text)
        if name == "JointInner":
            text = once(text, "import PackedInner\n", "import SparseInner\n")
        if name == "UnifiedSecurity":
            i = text.index("  · have h := Packed674.queries")
            j = text.index("\n/-- Only witness-sending", i)
            text = text[:i] + "  · exact Packed674.sparse_queries H k d p\n" + text[j:]
        if name == "UnifiedFallback":
            text = once(text, """isS π = true → Cert.isB π = true → V.flagB = true → highGuard π = true →
    (Packed674.Front.verify vk c π).runLog""", """SparseInput π → isS (Chain.sparseRestore π) = true →
    Cert.isB (Chain.sparseRestore π) = true → V.flagB = true →
    highGuard (Chain.sparseRestore π) = true →
    (Packed674.Front.verify vk c (Chain.sparseRestore π)).runLog""")
            text = once(text, "rw [ite_eq_left hb] at hacc\n    split at hacc",
                        "rw [ite_eq_left hb] at hacc\n    dsimp only at hacc\n    simp only [Chain.sparseRestoreFast_eq] at hacc\n    split at hacc")
            text = once(text, "⟨flag,pos,key,guarded⟩", "⟨flag,pos,key,check,magic,mode,guarded⟩")
            text = once(text, "ht hs hb flag guarded", "ht (sparse_checked_fast π check) magic mode flag guarded")
    if name == "UnifiedOuter":
        text = once(text, "theorem recover (h : Packet.Paid a L π vk c u extra)",
                    "theorem recover (h : Packet.Paid a L (Chain.sparseRestore π) vk c u extra) (wire : SparseInput π)")
        text = once(text, "obtained h.valid dom.1", "obtained h.valid wire dom.1")
        text = once(text, "cap good clean budget signed term flag guard verify",
                    "cap good clean budget input signed term flag guard verify")
        text = once(text, "recover paid e paths visible dom ok", "recover paid input e paths visible dom ok")
    return text


if __name__ == "__main__":
    base, dest = map(Path, sys.argv[1:])
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "SparseDispatch.lean").write_text((HERE / "SparseDispatch.lean").read_text())
    (dest / "SparseInner.lean").write_text(inner((base / "PackedInner.lean").read_text()))
    for name in (*BRANCHES, "UnifiedOuter"):
        filename = name + ".lean"
        (dest / filename).write_text(rewrite(name, (base / filename).read_text()))
