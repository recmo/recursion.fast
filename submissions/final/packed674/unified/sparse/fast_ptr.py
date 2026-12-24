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
    # The fast builder previously used definitional equality of singleton
    # widths. Rewrite through the checked sum identity for both segment kinds.
    builder = lean / "PackedBundle0181.lean"
    source = files.get(builder, builder.read_text())
    old = "pushAll_p (s.push x) xs, Ptr.adv_cons]\n    cases x <;> rfl"
    if source.count(old) != 1:
        raise ValueError("review the pushAll pointer proof")
    files[builder] = source.replace(old, """pushAll_p (s.push x) xs, Ptr.adv_cons]
    have h : (s.push x).p = s.p.adv [x] := by
      cases x <;> simp only [St.push, Ptr.adv, segsW_eq_sum, List.map_singleton, List.sum_singleton]
    rw [h]""")
    for path, text in files.items():
        path.write_text(text)


if __name__ == "__main__":
    stage(sys.argv[1])
