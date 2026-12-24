"""Trim obsolete experiment reports from the stage before broad bundling.

The selected profile, the leaf/node closure check, the active schedule
certificates and the security and machine theorems are all retained.
"""
import argparse
import hashlib
from pathlib import Path
import re


def resolve(body):
    # The outer chain is right-associative. Leave each rep4 argument alone.
    depth = 0
    for i, c in enumerate(body):
        if not depth and body.startswith("++", i):
            return ("(@HAppend.hAppend (List Item4) (List Item4) (List Item4) inferInstance "
                    f"({body[:i].strip()})\n    {resolve(body[i+2:])})")
        depth += int(c == "(") - int(c == ")")
        if depth < 0:
            raise ValueError(body)
    if depth:
        raise ValueError(body)
    return f"({body.strip()})"


def stage(root):
    path = root / "lean/PackedBundle0214Part1.lean"
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != "7d06b6f82abc062adc44944e831d5cbf076de1376b709434b444002bc030bfce":
        raise ValueError("review the changed profile declarations first")
    lines = source.decode().splitlines(keepends=True)
    # Three layout audits, six unused Mask92 and q1814 certificates, and
    # their historical summary. No protocol definitions are removed.
    removed = "".join(lines[540:595] + lines[1053:1180])
    kept = "".join(lines[:540] + lines[595:1053] + lines[1180:])
    names = re.findall(r"^theorem (\w+)", removed, re.M)
    if len(names) != 10:
        raise ValueError("unexpected historical theorem count")
    pattern = re.compile(r"\b(?:" + "|".join(names) + r")\b")
    for module in path.parent.glob("*.lean"):
        text = kept if module == path else module.read_text()
        # The B2 report cites the previous report in its doc comment.
        text = text.replace("bundling B1 (`inner4ary_b1_all_verified`)", "bundling B1")
        if match := pattern.search(text):
            raise ValueError(f"{module} references {match.group(0)}")
    # Resolve the original homogeneous append instance once for each
    # pair in the four Item4 chains, keeping right association explicit.
    source = kept
    names = ("spongePart", "spongePartD8", "typedPart", "typedPart2")
    for name in names:
        (head,) = re.finditer(rf"^def {name} [^\n]*: List Item4 :=\n", source, re.MULTILINE)
        end = source.index("\n\n", head.end())
        body = source[head.end():end]
        result = resolve(body)
        if result.count("@HAppend.hAppend") < 6:
            raise ValueError(f"review the new {name} layout")
        source = source[:head.end()] + "  " + result + source[end:]
    path.write_text(source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    stage(parser.parse_args().stage)
