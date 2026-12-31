"""Specialize the staged public 7/6 driver and reader using Draw14.lean."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from joint import paths

terminal = Path(sys.argv[1]) / "src/terminal"
schedule = [json.loads(line) for line in Path(sys.argv[2]).read_text().splitlines()]


def replace(file, old, new):
    path = terminal / file
    source = path.read_text()
    if source.count(old) != 1:
        raise ValueError(f"{path}: expected exactly one {old!r}")
    path.write_text(source.replace(old, new))


# Fail closed on changes to the staged release geometry or label widths.
domains = [row[4] for row in schedule]
bits = [row[5] for row in schedule]
if len(schedule) != 3 or f"const N: [usize; 3] = {domains};" not in (terminal / "profile.rs").read_text():
    raise ValueError("unexpected terminal domains")
grades = (terminal / "tree_shared.rs").read_text().split("const GRADES:", 1)[1]
actual = [json.loads(line.strip().removeprefix("&").removesuffix(","))
          for line in grades.splitlines()[1:4]]
if actual != [row[6:] for row in schedule]:
    raise ValueError("unexpected sibling label widths")

for i, (k, old_q, old_t) in enumerate([
    (15, 15, 4902385640642),
    (11, 12, 5553547296460),
    (7, 9, 4780808441939),
]):
    height, q, allowance, ticket, n, *_ = schedule[i]
    mass = allowance * (((1 << 40) + n - 1) // n)
    if ticket != (1895 << (64 + 40 * q)) // (mass ** q << 139):
        raise ValueError(f"unexpected draw price at L{i}")
    counts = paths(i, n, q, counts=True)
    mean = sum(c * w for c, w in zip(counts, actual[i], strict=True)) / 8
    print(f"L{i} first eligible projection: {2**64/ticket:.2f} expected trials, "
          f"{float(mean):.3f} sibling bytes before byte rounding")
    prefix = f"layer({i},{k},{height},"
    replace("profile.rs", f"{prefix}{old_q},{old_t},", f"{prefix}{q},{ticket},")

replace("profile.rs", "[28, 28, 29]", str(bits))
replace("placement.rs", "compact_wire::SAVE, 16552", "compact_wire::SAVE, 16106")
for offset, old, width in zip(["FRONT + 1208", "L1 + 1024", "L2 + 2440"], [28, 28, 29], bits):
    replace("compact_wire.rs", f"({offset}, {old})", f"({offset}, {width})")
# Bind the price schedule before deriving any terminal challenge.
replace("public.rs", "WHIR-P76-v1", "WHIR-P76-Q1")
