"""Resolve the list append type before elaborating nested protocol schedules."""
import argparse
from pathlib import Path
import re


def typed(expr):
    """Preserve the exact grouping (including empty lists) of the source."""
    expr = expr.strip()
    depth = 0
    for i, ch in enumerate(expr):
        if depth == 0 and expr.startswith(" ++", i):
            return f"(@List.append Op {typed(expr[:i])}\n    {typed(expr[i+3:])})"
        depth += (ch == "(") - (ch == ")")
        if depth < 0:
            raise ValueError(f"unmatched close: {expr}")
    if depth:
        raise ValueError(f"unmatched open: {expr}")
    if "++" in expr:
        if not (expr.startswith("(") and expr.endswith(")")):
            raise ValueError(f"unparsed append: {expr}")
        return typed(expr[1:-1])
    return f"({expr})"


def rewrite(source, name):
    anchor = re.compile(rf"^def {name} [^\n]*: List Op :=\n", re.MULTILINE)
    (match,) = anchor.finditer(source)
    e = source.index("\n\n", match.end())
    body = source[match.end():e]
    result = typed(body)
    if body.count("++") != result.count("@List.append Op") or not result.count("@List.append Op"):
        raise ValueError(f"unexpected schedule shape in {name}")
    return source[:match.end()] + "  " + result + source[e:]


def stage(root):
    changes = {}
    for module, names in (("PackedBundle0200", ("tailOps", "opsD")),
                          ("PackedBundle0216", ("tailOps2", "opsDB")),
                          ("Lvm6XBFill", ("tailOps2B", "opsB"))):
        path = root / "lean" / f"{module}.lean"
        source = path.read_text()
        for name in names:
            source = rewrite(source, name)
        changes[path] = source
    for path, source in changes.items():
        path.write_text(source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    stage(parser.parse_args().stage)
