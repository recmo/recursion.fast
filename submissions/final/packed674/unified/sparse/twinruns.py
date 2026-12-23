"""Use the certified twin-interval evaluator in a staged, unbundled entry.

Run `python3 -B twinruns.py STAGE` before bundle.py. Only the deployed
accumulator evaluation in UnifiedDotDirect changes. Its equality proof
still targets the original paired evaluator on every input.
"""
import argparse
from pathlib import Path
import shutil


def twinruns(stage):
    lean = stage / "lean"
    module = lean / "SparsePhi.lean"
    direct = lean / "UnifiedDotDirect.lean"
    if module.exists():
        raise FileExistsError(module)
    text = direct.read_text()
    for old, new in (
        ("fAccProgBothPair phiFastInner4Pair", "fAccProgBothPair TwinRuns.paired"),
        ("captureLookup,wireDirect_eq h]", "captureLookup,TwinRuns.paired_eq,wireDirect_eq h]"),
    ):
        if text.count(old) != 1:
            raise ValueError(f"expected exactly one occurrence of {old!r}")
        text = text.replace(old, new)
    front = lean / "SparseFront.lean"
    source = front.read_text()
    old = "captureDirect,capturePaired,wireDirect_eq h,wireLookup_eq"
    if source.count(old) != 1:
        raise ValueError("expected exactly one sparse capture proof")
    front.write_text(source.replace(old, old + ",TwinRuns.paired_eq"))
    shutil.copyfile(Path(__file__).with_name(module.name), module)
    direct.write_text("import SparsePhi\n" + text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    twinruns(parser.parse_args().stage)
