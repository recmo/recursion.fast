"""Stage the sparse Lean package without changing the certified baseline."""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "terminal"))
from package import check_sizes, graph, stage, IMPORT
import short_schedule
import dispatch
import slots


def assemble(run, output):
    import extraction

    output.mkdir(parents=True, exist_ok=True)
    if (output / "lean").exists() or (output / "claim.json").exists():
        raise ValueError("use a fresh directory or an entry containing only prover/")
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        lean, claim = stage(run, Path(tmp), ("TerminalWiring", "Packed674.Unified.Terminal.wiring"))
        (lean / "SparseInner.lean").write_text(dispatch.inner((lean / "PackedInner.lean").read_text()))
        for path in lean.glob("*.lean"):
            text = path.read_text()
            for transform in (short_schedule.rewrite, slots.rewrite, dispatch.rewrite, extraction.rewrite):
                text = transform(path.stem, text)
            path.write_text(text)
        # Interpolated fragments are not standalone modules.
        pending = list(lean.glob("*.lean"))
        while pending:
            for name in IMPORT.findall(pending.pop().read_text()):
                if name.startswith("Sparse") and name.isidentifier():
                    dest = lean / (name + ".lean")
                    if not dest.exists():
                        shutil.copyfile(HERE / dest.name, dest)
                        pending.append(dest)
        graph(lean)
        check_sizes(lean, claim, output)
        lean.rename(output / "lean")
        claim.rename(output / "claim.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("output", type=Path)
    assemble(**vars(parser.parse_args()))
