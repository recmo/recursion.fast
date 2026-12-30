"""Profile one upper power at the main trial lengths using Lean's kernel."""

from pathlib import Path
import re
from statistics import median
import subprocess
import tempfile


SCALE = 10**13
GRID = 10**10
HEADER = """set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 30000
"""
LINEAR = """def miss (x n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 10000000000000
    (fun _ a => Nat.div (Nat.add (Nat.mul a x) 9999999999) 10000000000) n
"""
BINARY = """def up (x y : Nat) := Nat.div (Nat.add (Nat.mul x y) 9999999999999) 10000000000000
"""


def power(mode, n, x):
    if mode == "linear":
        a = SCALE
        for _ in range(n):
            a = (a*x + GRID-1) // GRID
        return f"miss {x} {n}", a
    if mode == "closed":
        den = GRID**n
        expr = (f"Nat.add 1 (Nat.div (Nat.sub (Nat.mul {SCALE} (Nat.pow {x} {n})) 1)"
                f" (Nat.pow {GRID} {n}))")
        return expr, (SCALE*x**n + den-1) // den
    # Unroll the public exponent bits. The operands and products reduce in Lean.
    assert mode == "binary"
    factor = x*(SCALE//GRID)
    a = factor
    expr = f"let x := {factor}; let y := x; "
    for bit in bin(n)[3:]:
        a = (a*a + SCALE-1) // SCALE
        expr += "let y := up y y; "
        if bit == "1":
            a = (a*factor + SCALE-1) // SCALE
            expr += "let y := up y x; "
    return expr + "y", a


def benchmark(n, mode, count=24):
    source = HEADER + {"linear": LINEAR, "closed": "", "binary": BINARY}[mode]
    for j in range(count):
        expr, answer = power(mode, n, GRID-(j+40)*100000)
        source += f"theorem step{j} : ({expr}) = {answer} := by decide +kernel\n"
    times = profile(source)
    print(n, mode, times, median(times)/count, "ms per power", flush=True)


def profile(source):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"Bench.lean"
        path.write_text(source)
        times = []
        for _ in range(3):
            result = subprocess.run(
                ["lean", "-j1", "--profile", str(path)], stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True,
            )
            if result.returncode:
                raise RuntimeError(result.stdout)
            value, unit = re.search(r"type checking ([0-9.]+)(ms|s)", result.stdout).groups()
            times.append(float(value)*(1000 if unit == "s" else 1))
        return times


if __name__ == "__main__":
    for length in (2200, 6250):
        for method in ("linear", "closed", "binary"):
            benchmark(length, method)
