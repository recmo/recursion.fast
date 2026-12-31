"""Generate both native 7/6 terminals from Recovered.lean's checked rows."""
import json
import math
import os
from pathlib import Path
import shutil
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import joint
import stopping
import nonce_cost
from bind_seed76 import bind_seed
from fold_trials import RECOVERED, probes, ticket, widths
from radius_tail import S, tail


def edit(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{path}: expected one occurrence of {old!r}")
    path.write_text(text.replace(old, new))


def selector(dest, layers, thresholds, grades):
    # Train against the new path lengths, retaining the release window budget.
    stopping.LAYERS = layers
    stopping.TS = thresholds
    price = float(os.getenv("NONCE_PRICE", str(nonce_cost.PRICE)))
    if not math.isfinite(price) or price < 0:
        raise ValueError("NONCE_PRICE must be finite and nonnegative")
    policy = nonce_cost.train(price, grades)
    print(layers[0].draws, "nonce price", price, "bytes per window", flush=True)
    path = dest / "tree.rs"
    source, marker, _ = path.read_text().partition("fn continue_search(")
    assert marker
    source += """fn continue_search(i:usize, work:u64, prefix:usize, best:usize)->bool {
    let windows = HORIZONusize.saturating_sub((work / WINDOW) as usize);
    match i {
""".replace("HORIZON", str(nonce_cost.HORIZON))
    for i, (base, values, flags) in enumerate(policy):
        w, p, v = flags.shape
        assert w == nonce_cost.HORIZON + 1 and not flags[0].any() and stopping.BIN == 16
        (dest / f"stop{i}.bin").write_bytes(np.packbits(flags, bitorder="little").tobytes())
        source += f"""        {i} => {{
            let p = ((prefix + 8)/16).saturating_sub({base}).min({p-1});
            let k = {values.tolist()}.partition_point(|&x| x < (best + 8)/16).min({v-1});
            let j = (windows * {p} + p) * {v} + k;
            include_bytes!("stop{i}.bin")[j/8] & (1 << (j%8)) != 0
        }},
"""
    path.write_text(source + "        _ => unreachable!(),\n    }\n}\n")
    return policy


def stage(q, bits, ts, rows):
    dest = shutil.copytree("end", Path(f"recovered{q}")) / "src/terminal"
    profile = dest / "profile.rs"
    edit(profile, "[15204352, 3801088, 2752512]", str([row[0] for row in rows]))
    edit(profile, "[28, 28, 29]", str([bits[i] for i in stopping.TICKETS]))
    source = profile.read_text().split("const fn thresholds(")[0]
    source += "pub(super) const LEVELS: [Level; 3] = [\n"
    layers, grades = [], []
    for i, (row, spec, live, seed_at, fold_at, draw_at) in enumerate(zip(
        rows, RECOVERED, [(7,8,9,9), (6,7,8,9), (6,7,8,9)],
        [0,6,13], [2,9,16], stopping.TICKETS, strict=True
    )):
        n, draws, allowance, t, *labels = row
        _, k, marks, b, blocks, count = spec
        assert n == blocks << 17 and allowance == marks + 20
        assert draws == (q if i == 0 else count)
        assert t == ts[draw_at] == ticket(n, marks, draws)
        assert labels == list(widths(n, marks, draws, t))
        _, seed, cuts = probes(k, b, live)
        assert ts[seed_at] == joint.UNIT // seed
        fold = ts[fold_at:fold_at+4]
        assert fold == [joint.UNIT // (c + 2 + (seed if j < 3 else 0))
                        for j, c in enumerate(cuts)]
        layers.append(joint.Layer(n, draws, marks, b, 0, seed, cuts))
        grades.append(labels)
        source += (f"    layer({i},{15-4*i},{(n-1).bit_length()},{draws},{t},"
                   f"&[Block {{ active: &{list(live)}, seed: {ts[seed_at]}, fold: &{fold} }}]),\n")
    profile.write_text(source + "];\n")
    assert [ts[j] for j in (1,8,15)] == [joint.UNIT // x for x in (4,9+q,20)]
    shared = dest / "tree_shared.rs"
    old = shared.read_text().split("const GRADES: [&[usize];3] = [\n")[1].split("];")[0]
    edit(shared, old, "".join(f"    &{row},\n" for row in grades))
    edit(dest / "public.rs", "WHIR-P76-v1", f"WHIR-P76-R{q}")
    bind_seed(dest)
    # One additional seed sample absorbs a field and draws five challenges.
    edit(dest / "mod.rs", "(96, wire::SEED, 32)", "(112, wire::SEED, 37)")
    edit(dest / "mod.rs", "146 + batch::QUERIES", "151 + batch::QUERIES")
    edit(dest / "wire.rs", "SEED: usize = 136", "SEED: usize = 152")
    edit(dest / "wire.rs", "FRONT + 1_216", "FRONT + 1_264")
    # Seed and two additional net advice fields precede the high coefficient.
    edit(dest / "packing.rs", "HIGH: usize = 4824", "HIGH: usize = 4872")
    wire = dest / "compact_wire.rs"
    old = wire.read_text().split("const NONCES: [(usize, usize); 21] = [\n")[1].split("];")[0]
    offsets = [f"FRONT + {x}" for x in (32,200,384,600,832,1048,1152,1256)]
    offsets += [line.strip().split(",")[0][1:] for line in old.splitlines()[8:]]
    edit(wire, old, "".join(f"    ({x}, {b}),\n" for x, b in zip(offsets, bits, strict=True)))
    edit(dest / "placement.rs", "compact_wire::SAVE, 16552",
         f"compact_wire::SAVE, {16552-256+48-(15-q)*192}")
    policy = selector(dest, layers, ts, grades)
    shutil.copyfile(Path(__file__).with_name("nonce_test.rs"), dest / "nonce_test.rs")
    with (dest / "tree.rs").open("a") as out:
        out.write('\n#[cfg(test)]\nmod nonce_test { include!("nonce_test.rs"); }\n')
    print(q, "mandatory mean trials", sum(joint.U/t for t in ts),
          "mandatory probability over 28.3M", tail(ts)/S, flush=True)
    # Independent holdout. Report only the paths since final front packing varies.
    batches = [stopping.evaluate(policy, 512, seed, grades=grades, fixed_saving=stopping.FIXED)
               for seed in range(571019, 571035)]
    first, selected, mandatory, total = map(np.concatenate, zip(*batches))
    assert (first >= selected).all() and (total >= mandatory).all()
    print(q, "simulated streams", len(total), "first/selected mean sibling bytes",
          first.mean(), selected.mean(), "selected SD", selected.std(),
          "mean trials", total.mean(), "p99 trials", np.quantile(total, .99), flush=True)


if __name__ == "__main__":
    data = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    assert len(data) == 9
    stage(14, data[0], data[1], data[2:5])
    stage(15, data[0], data[5], data[6:9])
