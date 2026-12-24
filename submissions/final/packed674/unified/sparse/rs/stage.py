"""Install the 132,000-agreement first layer after preparing the two other grids."""
import argparse
from pathlib import Path


def once(text, anchor, repl):
    if text.count(anchor) != 1:
        raise ValueError(f"Expected exactly one occurrence of {anchor!r}")
    return text.replace(anchor, repl)


def marked(text):
    text = once(text, "if l = 0 then 139937", "if l = 0 then 132000")
    text = once(text, "2^(if l = 0 then 17 else if l = 1 then 21 else 24 : Nat)",
                "if l = 0 then 138682 else 2^(if l = 1 then 21 else 24 : Nat)")
    text = once(text, "((if l = 0 then 50 else if l = 1 then 83 else 114 : Nat) : ℝ) / 1000",
                "if l = 0 then ((49118 : Nat) : ℝ) / 1000000 else\n"
                "    ((if l = 1 then 83 else 114 : Nat) : ℝ) / 1000")
    text = once(text, "if l = 0 then 50 else if l = 1 then 83 else 114⟩",
                "if l = 1 then 83 else 114⟩")
    text = once(text, "def layerCover (l : Fin 3) (bands",
                "def layerCover (l : Fin 3) (hl : l ≠ 0) (bands")
    text = once(text, "    exact RawBand.valid (bands.get i) (frozenLayer l)",
                "    rw [allowance,ite_eq_right hl]\n"
                "    exact RawBand.valid (bands.get i) (frozenLayer l)")
    start = text.index("/-- Assemble the three independent layer results.")
    end = text.index("theorem marked [Fintype Word]", start)
    text = text[:start] + """private theorem witnessed_filter [Fintype Word] (l : Fin 3) :
    ∀ x ∈ univ.filter (Witnessed l), Witnessed l x :=
  fun _ hx => (mem_filter.mp hx).2

def packedCovers : ∀ l, l ≠ 0 → LayerCover l
  | ⟨0,_⟩, h => (h rfl).elim
  | ⟨1,_⟩, h => layerCover 1 h rows1 covered1 checked1
  | ⟨2,_⟩, h => layerCover 2 h rows2 covered2 checked2

""" + text[end:]
    text = once(text, "  let C := packedCovers\n", "")
    text = once(text, "  have c : Cover (Fintype.card (Position l))", """  by_cases hl : l = 0
  · subst l
    have c : Guess.Cover (Fintype.card (Position 0)) (Fintype.card Word)
        (Packed674.Recovery.degree 0) (agreement 0) (retained 0)
        (allowance 0 * ((Packed674.Recovery.degree 0+1 : Nat) : ℝ)) := by
      rw [hw,show Fintype.card (Position 0) = domainSize 0 from Fintype.card_fin _]
      exact Guess.B65.certifiedCover
    refine Guess.count_witnesses (I := Word) (J := Position 0) embed c
      (univ.filter (Witnessed 0)) ?_
    exact witnessed_filter 0
  have c : Cover (Fintype.card (Position l))""")
    return once(text, "    exact C l\n", "    exact packedCovers l hl\n")


def stage(lean):
    lean = Path(lean)
    root = Path(__file__).parent
    layers = lean / "PackedBands.lean"
    source = lean / "PackedBundle0320.lean"
    updates = {
        source: marked(source.read_text()),
        layers: once(layers.read_text(), "theorem covered0 : bandsOK rows0 = true := by decide +kernel\n", ""),
    }
    for module in ("RSGuess", "RSOccupancy", "RSDual", "PackedBandLayer0"):
        updates[lean / (module + ".lean")] = (root / (module + ".lean")).read_text()
    for path, text in updates.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    stage(parser.parse_args().lean)
