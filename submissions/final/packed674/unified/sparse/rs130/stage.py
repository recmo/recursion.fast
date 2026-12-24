"""Stage the width-sensitive 130,000-agreement proof on the original 17/11/9 profile."""
import argparse
from pathlib import Path

ROOT = Path(__file__).parent
MODULES = ("RS130Guess", "RS130Occupancy", "RS130Dual", "RS130Width",
           "RS130WidthWitness", "PackedBandLayer0")


def once(text, anchor, repl):
    if text.count(anchor) != 1:
        raise ValueError(f"Expected exactly one occurrence of {anchor!r}")
    return text.replace(anchor, repl)


def marked(text):
    text = once(text, "import PackedBands\n", "import PackedBands\nimport RS130WidthWitness\n")
    text = once(text, "if l = 0 then 139937", "if l = 0 then 130000")
    text = once(text, "(h : MarkedFamily x) :\n    Witnessed l x",
                "(h : MarkedFamily x) (hl : l ≠ 0) :\n    Witnessed l x")
    text = once(text, "    fin_cases l <;> decide +kernel\n/-- Different bands",
                "    fin_cases l <;> first | exact (hl rfl).elim | decide +kernel\n/-- Different bands")
    start = text.index("/-- Assemble the three independent layer results.")
    end = text.index("theorem marked [Fintype Word]", start)
    text = text[:start] + """def packedCovers : ∀ l, l ≠ 0 → LayerCover l
  | ⟨0,_⟩, h => (h rfl).elim
  | ⟨1,_⟩, _ => layerCover 1 rows1 covered1 checked1
  | ⟨2,_⟩, _ => layerCover 2 rows2 covered2 checked2

""" + (ROOT / "MarkedWidth.lean.inc").read_text() + "\n" + text[end:]
    text = once(text, "  let C := packedCovers\n",
                "  by_cases hl : l = 0\n  · subst l\n    exact marked_width hw\n")
    text = once(text, "(mem_filter.mp hx).2.witnessed⟩", "(mem_filter.mp hx).2.witnessed hl⟩")
    return once(text, "    exact C l\n", "    exact packedCovers l hl\n")


def stage(lean):
    lean = Path(lean)
    layers = lean / "PackedBands.lean"
    source = lean / "PackedBundle0320.lean"
    updates = {
        source: marked(source.read_text()),
        layers: once(layers.read_text(), "theorem covered0 : bandsOK rows0 = true := by decide +kernel\n", ""),
    }
    for module in MODULES:
        updates[lean / (module + ".lean")] = (ROOT / (module + ".lean")).read_text()
    for path, text in updates.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    stage(parser.parse_args().lean)
