"""Emit the 14-column numerical grid for the maintained RS130Dual module."""

import generate as g, json, re, check as c
from fractions import Fraction as F
from math import ceil, comb
from column_trials import make

k = g.k = c.k = 24838
g.d = c.d = k - 1
m = 100068
r = ceil(F(c.n * k, m))
trials = make(k)
data = json.load(open("columns14.json"))
print(
    "import RS130Dual\nnamespace Lvm6.Balanced.Adaptive.DensePrefix.Guess\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 16384\nset_option exponentiation.threshold 32768\nnoncomputable section"
)
names = {}
for i, line in enumerate(l for l in open("grid.txt") if l.startswith("def test")):
    t, _, a, b, v, *_ = trials[i]
    names[t, a, b, v] = "newTrial" + str(i)
    z, x, u, y = (
        F(p, q + 1)
        for p, q in [
            tuple(map(int, s.split(","))) for s in re.findall(r"⟨([0-9,]+)⟩", line)
        ][:4]
    )
    val = 1 / (
        1
        + comb(t, 2) * z * (x + F(k - 1, 2**64))
        + u * ((1 + y) ** t - 1 - t * y - comb(t, 2) * y * y)
    )
    exp = val.numerator.bit_length() - val.denominator.bit_length()
    if val < F(2) ** exp:
        exp -= 1
    print(
        "def newTrial"
        + str(i)
        + " : RawTrial := "
        + line.split(":= ")[1].rsplit("⟨", 1)[0]
        + f"⟨{int(val * F(2) ** (100 - exp))},0,{-exp}⟩⟩"
    )
for (a, b, p), rows in zip(
    [
        (10, 14, 4),
        (14, 20, 4),
        (20, 26, 4),
        (26, 37, 4),
        (37, 60, 6),
        (60, 82, 6),
        (82, 225, 9),
        (225, 3400, 10),
    ],
    data,
    strict=True,
):
    l = a * k // 10
    W = min(c.n, b * k // 10)
    N = (
        (2**65 + 1)
        * l**5
        * max(3 * k, l) ** 2
        * max(7 * k, l) ** 3
        * max(20 * k, l)
        // r**11
    )
    e = ceil((F(p**p, (p + 1) ** (p + 1)) + F(1, k)) * 10**6)
    print(
        f"namespace R{a}\ndef layer : Layer := ⟨{c.n},{k - 1},{m},{N},{e}⟩\ndef widthCap : Nat := {W}"
    )
    for i, (H, B, J, lo, hi, terms) in enumerate(rows):
        tests = [(trials[j][0], w, *trials[j][2:]) for j, w in terms]
        g.emit_band(i, (H, B, J, lo, hi, tests), names, m, e, N, W)
    print("def rows := [" + ",".join("band" + str(i) for i in range(len(rows))) + "]")
    print("theorem covered : bandsOK rows = true := by decide +kernel")
    print(
        "theorem checked : rows.all (fun b => b.check layer widthCap) = true := by\n  simp only [rows,List.all_cons,List.all_nil,Bool.and_self,"
        + ",".join("ok" + str(i) for i in range(len(rows)))
        + "]"
    )
    print("def certifiedCover := layerCover layer widthCap rows covered checked")
    print(f"end R{a}")
print("end\nend Lvm6.Balanced.Adaptive.DensePrefix.Guess")
