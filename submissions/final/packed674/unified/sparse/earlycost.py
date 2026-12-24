"""Reorder extractor prerequisites after earlier.py, before bundle.py.

The tape, lift and resource proofs operate on XIR. Only the subsequent
statement-selection proof needs the accepting verifier and its dispatch.
The packet proof simplifies projections before comparing field expressions.
"""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "joint"))
from release import graph, check_sizes


def packet_proof(path):
    # Avoid unfolding the whole projection when checking the final field
    # of Valid. The packet constructor makes the equality definitional.
    text = path.read_text()
    theorem = "theorem LiveTranscript.packet "
    proof = "  exact ⟨⟨front,st,u,last,initial,cl,dot,eq,exec⟩"
    last = "    projected⟩"
    for old, new in [
        (theorem, "attribute [local irreducible] BEEP.projected BEEP.frontWeight BEEP.baseView\n" + theorem),
        (proof, proof.replace("exact", "refine")),
        (last, "    ?_⟩\n  dsimp only [Packet.weight]\n  exact projected"),
    ]:
        if text.count(old) != 1:
            raise ValueError(f"{path.name}: expected one occurrence of {old}")
        text = text.replace(old, new)
    path.write_text(text)


def earlycost(stage, out):
    out.mkdir(parents=True, exist_ok=True)
    if (out / "lean").exists() or (out / "claim.json").exists():
        raise ValueError("use a fresh directory or an entry containing only prover/")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp) / "lean"
        shutil.copytree(stage / "lean", dest)

        def replace(name, old, new):
            path = dest / (name + ".lean")
            text = path.read_text()
            before = f"import {old}\n"
            if text.count(before) != 1:
                raise ValueError(f"{name}: expected one import of {old}")
            path.write_text(text.replace(before, "".join(f"import {n}\n" for n in new)))

        replace("JointFront", "JointDispatch", ["Lvm6Inner4XFront"])
        replace("JointXLift", "JointXRead", ["Lvm6Inner4XDesc", "JointXRead"])
        replace("JointXSelectSem", "JointXSelector", ["JointDispatch", "JointXSelector"])
        # wellFormed_iff, fixed_iff and outs_zero in Subfield32.Static.
        replace("UnifiedBudget", "UnifiedMachine", ["PackedBundle0293", "UnifiedMachine"])
        replace("UnifiedCombined", "UnifiedGuard", ["PackedBundle0308", "UnifiedGuard"])

        # Start discovering the two independent kernel cost checks before
        # the long chain of packed BEEP modules leading to UnifiedOuter.
        replace("Solution", "UnifiedOuter", ["JointXBudget", "UnifiedGuard", "UnifiedOuter"])
        packet_proof(dest / "PackedBundle0354.lean")
        deps, order = graph(dest)
        late = set()
        for name in order:
            if name == "PackedBundle0353" or late.intersection(deps[name]):
                late.add(name)
        if late.intersection({"JointXBudget", "UnifiedBudget", "UnifiedCombined"}):
            raise ValueError("extractor costs still depend on the terminal dispatch")
        claim = Path(tmp) / "claim.json"
        shutil.copyfile(stage / "claim.json", claim)
        check_sizes(dest, claim, out)
        dest.rename(out / "lean")
        claim.rename(out / "claim.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    earlycost(**vars(parser.parse_args()))
