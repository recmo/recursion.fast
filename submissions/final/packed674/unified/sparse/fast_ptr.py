"""Count segment writes in a tail loop while constructing typed programs."""
from pathlib import Path
import re
import sys


def stage(root):
    lean = Path(root) / "lean"
    source = lean / "PackedBundle0063Part2.lean"
    text = source.read_text()
    i = text.index("/-- The cells of memory `τ` the segments write.")
    j = text.index("/-- The pointer after", i)
    body = Path(__file__).with_suffix(".lean.inc").read_text()
    files = {source: text[:i] + body + "\n" + text[j:]}
    for path in lean.glob("*.lean"):
        if path == source:
            continue
        text = path.read_text()
        if "segsW" not in text:
            continue
        new = re.sub(r"\bsegsW(?=[,\]])", "segsW_eq_sum", text)
        if new != text:
            files[path] = new
    for path, text in files.items():
        path.write_text(text)


if __name__ == "__main__":
    stage(sys.argv[1])
