"""Check the two remaining grids one band at a time after the main RS pass."""
import argparse
from pathlib import Path
import re


def split_checks(text, layer):
    index = str(layer)
    proofs = []
    names = []
    for band in re.findall(r"^def (band" + index + r"_\d+) :", text, re.M):
        name = "checked_" + band
        proofs.append(f"private theorem {name} : {band}.check layer{index} = true := by decide +kernel")
        names.append(name)
    if not proofs:
        raise ValueError(f"No bands for layer {layer}")
    rows = "def rows" + index + " :="
    old = "  decide +kernel\n\ntheorem valid" + index
    if text.count(rows) != 1 or text.count(old) != 1:
        raise ValueError(f"Unexpected check structure for layer {layer}")
    text = text.replace(rows, "\n".join(proofs) + "\n\n" + rows)
    new = ("  simp only [rows" + index + ",List.all_cons,List.all_nil,Bool.and_self," +
           ",".join(names) + "]\n\ntheorem valid" + index)
    return text.replace(old, new)


def stage(lean):
    updates = {}
    for layer in (1, 2):
        path = Path(lean) / f"PackedBandLayer{layer}.lean"
        updates[path] = split_checks(path.read_text(), layer)
    for path, text in updates.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    stage(parser.parse_args().lean)
