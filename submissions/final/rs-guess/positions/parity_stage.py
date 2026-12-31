"""Generate the experimental LoweredProjection overlay, leaving the control intact."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
src = (here.parent / "internal/LoweredProjection.lean").read_text()
start = src.index("open private Packed674.Columns14.LaneState")
end = src.index("private def renderLanes", start)
body = src[end:]
for old, new in (("LaneState", "State"), ("stagedRead_eq", "view_make"),
                 ("stagedRead", "view"), ("stagedLanes", "lanes"),
                 ("rows3", "bank"), ("stagedGather", "make")):
    before = "Packed674.Columns14." + old
    if before not in body:
        raise ValueError(before)
    body = body.replace(before, "Trial.Parity." + new)
out = Path(sys.argv[1])
out.mkdir(exist_ok=True, parents=True)
(out / "LoweredProjection.lean").write_text("import ParityLanes76\n" + src[:start] + body)
