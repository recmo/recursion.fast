"""Use the existing no-output lemma instead of reducing cap-load code.

Both reads have the same six-primitive block. The equality proved by
sem_o depends only on the block having no output instructions.
"""
import argparse
from pathlib import Path


def rewrite(source):
    old = "have hO1 : (semXIR I (.blk (cr4CapPs capW rem)) sp).o = sp.o := rfl"
    if source.count(old) != 1:
        raise ValueError("review the changed cap-load proof")
    source = source.replace(old, old[:-3] + "sem_o I _ sp (by simp [hasOut])")

    # Project the result without case splitting over its dependent context.
    split = "    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfinish\n"
    if source.count(split) != 1:
        raise ValueError("review the changed copy-loop proof")
    return source.replace(split, "".join(
        f"    have f{i} := hfinish" + ".2" * (i-1) + (".1" if i < 7 else "") + "\n"
        for i in range(1, 8)))


def stage(root):
    paths = [root / "lean" / f"{m}.lean" for m in ("Lvm6Inner4XFront", "UnifiedReader")]
    sources = [rewrite(path.read_text()) for path in paths]
    for path, source in zip(paths, sources):
        path.write_text(source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    stage(parser.parse_args().stage)
