"""Trim unused old direct-dot refinement lemmas in the compact staging tree.

The CombinedWire dispatch mentions FBcBDPair even when its branch is unreachable
in the current submission. Retain every definition. The live sparse verifier
proves its own refinement against dot7, which is also retained.
"""

import argparse
import hashlib
from pathlib import Path
import re


MODULE = "Subfield32TwinVTwBFast"
PROOF = re.compile(r"^(private )?theorem ([\w']+).*?(?=^\S|\Z)", re.M | re.S)


def stage(root):
    path = root / "lean" / (MODULE + ".lean")
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != "12d72fe1150b02fabf28897f207e306869e4db07c3f2498f39aa14c982efd1ff":
        raise ValueError("review legacy direct-dot refinements before pruning")
    text = source.decode()
    proofs = PROOF.findall(text)
    if len(proofs) != 153:
        raise ValueError("unexpected legacy refinement count")
    result = PROOF.sub("", text)
    public = {name for private, name in proofs if not private}
    uses = re.compile(r"\b(?:" + "|".join(sorted(public)) + r")\b")
    for module in path.parent.glob("*.lean"):
        code = result if module == path else module.read_text()
        if f"from {MODULE}" in code or f"_private.{MODULE}." in code:
            raise ValueError(f"{module} imports a private direct-dot lemma")
        if match := uses.search(code):
            raise ValueError(f"{module} references {match.group(0)}")
    path.write_text(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    stage(parser.parse_args().stage)
