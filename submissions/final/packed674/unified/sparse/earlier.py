"""Move the terminal arithmetic off the extractor's critical path.

Run on assemble.py's unbundled output, before bundle.py. Only lean/ and
claim.json are staged. An existing prover/ in the output counts toward caps.
"""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "joint"))
from release import graph, check_sizes


def cut(text, marker):
    if text.count(marker) != 1:
        raise ValueError(f"expected exactly one {marker!r}")
    return text.split(marker)


def earlier(stage, out, *, early_imports=False):
    src = stage / "lean"
    out.mkdir(parents=True, exist_ok=True)
    if (out / "lean").exists() or (out / "claim.json").exists():
        raise ValueError("use a fresh directory or an entry containing only prover/")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp) / "lean"
        shutil.copytree(src, dest)
        unpack = dest / "UnifiedUnpack.lean"
        header = dest / "TerminalHeader.lean"
        view = dest / "TerminalView.lean"
        acceptance = dest / "TerminalAcceptance.lean"

        # Share the original packet definitions between the early circuit
        # proofs and the (late) proof that the extractor reconstructs them.
        emit = "namespace Packed674.Unified.Emit\n"
        unpack_imports, unpack_body = cut(unpack.read_text(), emit)
        doc = "/-- Two consecutive 32,768-word slots"
        context, data = cut(unpack_body, doc)
        packet, machine = cut(data, "def unpack : XIR")
        unpack.write_text("import TerminalHeader\n" + unpack_imports + emit +
                          context + "def unpack : XIR" + machine)
        packet_context, _ = cut(context, "open private ")
        terminal = "namespace Packed674.Unified.Terminal\n"
        _, body = cut(header.read_text(), terminal)
        header_context, rest = cut(body, "/-- Only links")
        links, binding = cut(rest, "theorem bind_final ")
        header.write_text(
            "import UnifiedEmit\nimport UnifiedFast\nimport Lvm6XBOut\n\n" +
            emit + packet_context + "set_option autoImplicit false\n\n" + doc + packet +
            "end Packed674.Unified.Emit\n\n" + terminal +
            "open RecursionFast Lvm6\nset_option autoImplicit false\n\n" +
            "/-- Only links" + links + "end Packed674.Unified.Terminal\n")

        # Retain both acceptance lemmas in their original namespaces. Only
        # acceptance needs the final Packed674.Machine.Packet and Emit.Checked.
        placement = "namespace Packed674.Unified.Terminal.Placement\n"
        start, rest = cut(view.read_text(), "attribute [local irreducible] decoded ")
        checked, tail = cut(rest, "theorem public_view ")
        view.write_text(start + "theorem public_view " + tail)
        # read_slice uses the getD_take' and getD_drop' byte lemmas formerly
        # supplied transitively by UnifiedOuter.
        parse = dest / "TerminalParse.lean"
        parse.write_text("import Lvm6XFront\n" + parse.read_text())
        _, view_context = cut(start, placement)
        view_context, _ = cut(view_context, "theorem stream_view ")
        imports, body = cut(acceptance.read_text(), terminal)
        acceptance.write_text(
            "import UnifiedOuter\n" + imports + terminal + header_context +
            "theorem bind_final " + binding + "\n" + placement + view_context +
            "attribute [local irreducible] decoded " + checked +
            "end Packed674.Unified.Terminal.Placement\n\n" + terminal + body)

        deps, order = graph(dest)
        late = set()
        for name in order:
            if name == "UnifiedOuter" or late.intersection(deps[name]):
                late.add(name)
        if "TerminalSuffix" in late or "TerminalAcceptance" not in late:
            raise ValueError("unexpected terminal dependency on UnifiedOuter")
        if early_imports:
            # Ask Lake to discover these expensive, independent branches
            # early. Never add anything outside the original import closure.
            solution = dest / "Solution.lean"
            roots = ("PackedBands", "BipartiteIndex")
            reachable = {"Solution"}
            for name in reversed(order):
                if name in reachable:
                    reachable.update(deps[name])
            if not set(roots) <= reachable or set(roots).intersection(deps["Solution"]):
                raise ValueError("expected indirect dependencies of Solution")
            contract = "import RecursionFast.Contract\n"
            pre, post = cut(solution.read_text(), contract)
            solution.write_text(pre + contract + "".join(f"import {m}\n" for m in roots) + post)
            graph(dest)
        claim = Path(tmp) / "claim.json"
        shutil.copyfile(stage / "claim.json", claim)
        check_sizes(dest, claim, out)
        dest.rename(out / "lean")
        claim.rename(out / "claim.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--early-imports", action="store_true",
                        help="also discover PackedBands and BipartiteIndex from Solution")
    earlier(**vars(parser.parse_args()))
