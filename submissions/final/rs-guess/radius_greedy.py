"""Generate list proofs using contiguous integer intervals for each leaf."""

import gzip
import json
from pathlib import Path

from radius_kernel import HEADER
from radius_profile import profile

Y = 10**10


def batch_sizes(layer, wide, capacity=144, max_batch=6):
    """Bound the number of trial groups per decision when a leaf permits."""
    if capacity < 1 or max_batch < 1:
        raise ValueError("positive batch limits required")

    def walk(t):
        if len(t) == 2:
            groups = sum(len(trial[3]) for trial in t[1])
            yield max(1, min(max_batch, capacity // max(1, groups)))
        else:
            yield from walk(t[2])
            yield from walk(t[3])

    params = profile(wide)
    path = Path(__file__).with_name(f"radius_{params.name}{layer}.jsonl.gz")
    with gzip.open(path) as src:
        sizes = [size for _, _, t in map(json.loads, src) for size in walk(t)]
    if len(sizes) != params.leaves[layer]:
        raise ValueError("unexpected number of leaves")
    return sizes


def grids(wide, incidence):
    """Validate the untrusted generator output before writing Lean source."""
    layers = {}
    for path in incidence:
        layer, n, rows = json.loads(Path(path).read_text())
        if type(layer) is not int or layer not in (0, 1) or layer in layers:
            raise ValueError("expected one assignment file per layer")
        if type(n) is not int or n != profile(wide).leaves[layer]:
            raise ValueError("unexpected leaf count")
        points = [[0] for _ in range(n)]
        for l, h, i, _ in sorted(rows):
            if (not all(type(v) is int for v in (l, h, i)) or
                    not 0 <= i < n or not l < h <= Y or l != points[i][-1]):
                raise ValueError("invalid or noncontiguous interval")
            points[i].append(h)
        if any(p[-1] != Y for p in points):
            raise ValueError("incomplete cover")
        layers[layer] = points
    if len(layers) != 2:
        raise ValueError("missing layer")
    return layers


def _at(expr, layer, i):
    return expr(layer, i) if callable(expr) else f"{expr} {i}"


def chunk(layer, indices, points, sizes, *, checker="quick", sound="quick_sound",
          module="RadiusLeafCheck", prelude=None):
    """Callables specialize the checker and its theorem to (layer, leaf index)."""
    imports = [module] if isinstance(module, str) else module
    lines = ["import RadiusGreedy", *("import "+name for name in imports), HEADER,
             f"namespace RadiusWitness{layer}", "open RadiusCollect"]
    for i in indices:
        test = _at(checker, layer, i)
        proof = _at(sound, layer, i)
        lines.append(f"""
theorem selected{i} : tasks[{i}]? = some (toTask (pick {i}).1 (pick {i}).2) := by rfl
""")
        if prelude:
            lines.append(prelude(layer, i))
        # Specialize the soundness argument once, independently of cell endpoints.
        lines.append(f"""
theorem cell{i} (l h : ℕ) (pass : {test} l h = true) :
    ∀ q : RadiusCollect.Task, tasks[{i}]? = some q → q.localCell l h :=
  assignment l h {i} (endpoint_of_integer l h {i} ({proof} selected{i} l h pass))
""")
        batch = sizes[i]
        p = points[i]
        parts = []
        for j in range(0, len(p)-1, batch):
            xs = p[j:j+batch+1]
            name = f"block{i}_{j}"
            parts.append(name)
            lines.append(f"""
theorem {name} : Greedy.Checked tasks {i} {xs[0]} {xs[-1]} :=
  Greedy.scan_sound ({test}) cell{i}
    {xs[1:-1]} (by decide +kernel)
""")
        combined = parts.pop()
        for part in reversed(parts):
            combined = f"Greedy.glue {part} ({combined})"
        lines.append(f"""
theorem checked{i} : Greedy.Checked tasks {i} 0 {Y} :=
  {combined}
""")
    return "\n".join(lines + [f"end RadiusWitness{layer}", ""])


def tables(wide, imports):
    params = profile(wide)
    lines = ["import "+name for name in imports] + [HEADER, "open RadiusCollect RadiusHistory"]
    for layer, n in enumerate(params.leaves):
        cut = (2000000, 1800000)[layer]
        proof = "List.forall_mem_nil _"
        for i in reversed(range(n)):
            proof = f"List.forall_mem_cons.mpr ⟨checked{i},\n    {proof}⟩"
        lines.append(f"""
namespace RadiusWitness{layer}

theorem allCells : CellsCertified := by
  have checked : ∀ i ∈ List.range {n}, Greedy.Checked tasks i 0 {Y} := by
    change ∀ i ∈ {list(range(n))}, Greedy.Checked tasks i 0 {Y}
    exact {proof}
  intro b low cs dual ts hb path y hy cap
  let a : Leaf := ⟨⟨0,{cut},low⟩::cs,dual,ts⟩
  have mem : toTask b a ∈ tasks :=
    List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a,path.ordered_mem,rfl⟩⟩
  exact Greedy.covered {n} (tasks_len.trans leafCount_ok) checked _ mem y
    (by simpa [coord,TiltFloor.coord,TiltFloor.Y] using hy.le)
    (by norm_num [coord,TiltFloor.coord,TiltFloor.Y]; exact cap)

end RadiusWitness{layer}
#print axioms RadiusWitness{layer}.allCells
""")
    return "\n".join(lines)


def modules(wide, incidence, step=4, *, checker="quick", sound="quick_sound",
            module="RadiusLeafCheck", prelude=None, capacity=144, max_batch=6):
    if step <= 0:
        raise ValueError("positive chunk size required")
    layers = grids(wide, incidence)
    imports = []
    for layer, n in enumerate(profile(wide).leaves):
        sizes = batch_sizes(layer, wide, capacity, max_batch)
        for start in range(0, n, step):
            name = f"RadiusScalar{layer}Part{start}"
            imports.append(name)
            yield name, chunk(layer, range(start, min(n, start+step)), layers[layer], sizes,
                              checker=checker, sound=sound, module=module, prelude=prelude)
    yield "RadiusScalarTables", tables(wide, imports)


def _walk(node, cuts):
    if len(node) == 2:
        yield cuts, node
        return
    i, c, left, right = node
    yield from _walk(left, cuts + [(i, c, 1)])
    yield from _walk(right, cuts + [(i, c, -1)])


def generate(slots, params=None):
    """Use the directed interval kernel to select candidate leaf boundaries."""
    import ctypes
    from functools import lru_cache
    import subprocess
    import tempfile

    import numpy as np
    from radius_collect import collect
    from radius_shortening import cases_for

    layer = int(slots.middle)
    params = params or slots.main
    if not slots.coarse or slots.m != params.marks[layer]:
        raise ValueError("use --wide, --recovered, --refit or --coarse for the chosen layer")
    source = Path(__file__).with_suffix(".cpp")
    witness = source.with_name(f"radius_{params.name}{layer}.jsonl.gz")
    # Use the same shortening rows as the generated Lean proof.
    cases = cases_for(layer)
    slots.rows_for_chord = lambda: cases
    slots.log = lru_cache(None)(slots.log)
    slots.prices.cache_clear()
    rows = []
    i = 0
    with tempfile.TemporaryDirectory() as work, gzip.open(witness) as data:
        lib = Path(work)/"greedy.so"
        subprocess.run(["g++", "-std=c++17", "-O3", "-fPIC", "-shared",
                        "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                        f"-DMARKS={slots.m}", str(source), "-o", str(lib)], check=True)
        ends = ctypes.CDLL(str(lib)).greedy_ends
        ends.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.c_void_p, ctypes.c_int64]
        ends.restype = ctypes.c_int64
        out = np.empty(4096, dtype=np.int64)
        for lo, hi, root in map(json.loads, data):
            for cuts, (dual, trials) in _walk(root, []):
                if len(dual) != 4 + len(cuts) or len(cuts) > 78:
                    raise ValueError(f"invalid constraint vector for leaf {i}")
                prepared = [slots.prepare(t, len(cuts)+2, low=cuts[0][2] > 0) for t in trials]
                prices = collect(prepared, slots.k, slots.m, slots.middle)
                words = np.array([lo, hi, len(cuts), *sum(map(list, cuts), []),
                                  *dual, *prices], dtype=np.int64)
                count = ends(words.ctypes.data, len(words), out.ctypes.data, len(out))
                if count <= 0 or out[count-1] != Y:
                    raise ValueError(f"failed to cover leaf {i}")
                squares = sum(z[0] != 0 for t in trials for g in t[-1] for z in g[3:5])
                left = 0
                for right in out[:count].tolist():
                    rows.append((left, right, i, squares))
                    left = right
                i += 1
    if i != params.leaves[layer]:
        raise ValueError("wrong number of leaves")
    return [layer, i, rows]


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    layer = parser.add_mutually_exclusive_group(required=True)
    layer.add_argument("--core", action="store_true")
    layer.add_argument("--rungs", action="store_true")
    variant = parser.add_mutually_exclusive_group(required=True)
    variant.add_argument("--refit", action="store_true")
    variant.add_argument("--wide", action="store_true")
    variant.add_argument("--recovered", action="store_true")
    variant.add_argument("--coarse", action="store_true")
    parser.add_argument("--incidence", type=Path, required=True)
    args = parser.parse_args()
    if args.coarse:
        import sys
        sys.argv.append("--prune-cover")
    if args.refit:
        import sys
        sys.argv.append("--recovered")
    import radius_slots
    from radius_profile import REFIT
    data = generate(radius_slots, REFIT if args.refit else None)
    args.incidence.write_text(json.dumps(data))
    print(data[1], "leaves,", len(data[2]), "intervals,", sum(r[-1] for r in data[2]), "squares")
