"""Reuse exact extractor sizes before bundling a staged Lean submission.

Run `python3 -B exactsizes.py STAGE` on an unbundled staging directory.
The three edits preserve any independent changes to module imports. Lean
checks the component counts in the existing resource proofs and then
adds them using the four sequence/branch instructions in the decoder.
"""
import argparse
from pathlib import Path


MODULES = ("JointXCost", "JointXBudget", "UnifiedCombined")


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return text.replace(old, new)


def rewrite(name, text):
    if name == "JointXCost":
        text = replace_once(text, "sizeIR p ≤ 144000", "sizeIR p = 143282")
        return replace_once(text, "sizeIR decInner4 ≤ 138000", "sizeIR decInner4 = 137522")
    if name == "JointXBudget":
        return replace_once(text, """theorem decoder_size : sizeIR decoder ≤ 438000 := by
  have h := selector_facts.2.2.1
  have e := (resources true).2.2.2
  have f := (resources false).2.2.2
  have g : sizeIR checkLength ≤ 20 := by decide
  have i := inner_size
  simp only [decoder,projections,sizeIR]
  omega""", """theorem decoder_size_exact : sizeIR decoder = 434900 := by
  have h : sizeIR selector = 10803 := by decide +kernel
  have g : sizeIR checkLength = 7 := by decide
  change sizeIR checkLength + (sizeIR selector +
    (sizeIR (lift true decInner4) + sizeIR (lift false decInner4) + 1) + 1 +
    sizeIR decInner4 + 1) + 1 = 434900
  rw [g, h, (resources true).2.2.2, (resources false).2.2.2, inner_size]

theorem decoder_size : sizeIR decoder ≤ 438000 := by
  rw [decoder_size_exact]
  decide""")
    if name == "UnifiedCombined":
        return replace_once(text,
            "have old : sizeIR JointInner.View.decoder = 434900 := by decide +kernel",
            "have old := JointInner.View.decoder_size_exact")
    return text


def exactsizes(stage):
    paths = {name: stage / "lean" / f"{name}.lean" for name in MODULES}
    # Check every source anchor before changing any staged file.
    changes = {path: rewrite(name, path.read_text()) for name, path in paths.items()}
    for path, text in changes.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    exactsizes(parser.parse_args().stage)
