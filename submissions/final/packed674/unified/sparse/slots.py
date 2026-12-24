"""Generate the sparse-slot overlay on the logical 17/12/10 unary bundle."""
import ast
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from downstream import downstream

ROWS = (HERE / "holes.rs").read_text().split(" = [", 1)[1].split("];", 1)[0]
NONCES = ast.literal_eval("[" + ROWS + "]")
assert len(NONCES) == 21 and sum(n for _, n in NONCES) == 384
TABLE = 7616


def parts(lo, hi):
    bit = 8 * TABLE
    blocks = []
    for off, n in NONCES:
        blocks.append((off, 8, (bit, n, 1)))
        bit += n
    for i in range(17):
        blocks.append((TABLE + 256*i, 64, (0, 65, 8)))
    ret = []
    for off, size, op in sorted(blocks):
        if off < lo or hi <= off:
            continue
        if lo != off:
            ret.append((lo // 8, 64, (off - lo) // 8))
        ret.append(op)
        lo = off + size
    if lo != hi:
        ret.append((lo // 8, 64, (hi - lo) // 8))
    return ret


def spec():
    seed = parts(6208, 6344)
    disk = parts(6344, 17248)
    assert sum(c for _, _, c in seed) == 17 and sum(c for _, _, c in disk) == 1363
    return (HERE / "Pieces.lean").read_text().replace("SEED_PLAN", str(seed)).replace("BODY_PLAN", str(disk))


def rewrite(name, text):
    if name == "PackedBundle0338":
        before = "def slots := headerSlots ++ raw 776 17 ++ bodySlots bodySpec 103 0 ++ raw 793 1363"
        assert text.count(before) == 1
        text = text.replace(before, spec())
        before = "end Packed674.Machine.Chain\n\nend ScopePackedExtChainSlots"
        assert text.count(before) == 1
        text = text.replace(before, (HERE / "Restore.lean").read_text() + "\n" + before)
        i = text.index("theorem full_prefix (")
        j = text.index("end Packed674.Machine.Chain", i)
        segment = text[i:j].replace("virtualPrefix π front", "virtualPrefix (sparseRestore π) front")
        segment = segment.replace("raw_eq π 776 17 (by omega),raw_eq π 793 1363 (by omega),",
            "sparseSeed_eq π hp,sparseDisk_eq π hp,")
        segment = segment.replace("virtualPrefix,left,right]", "virtualPrefix,left,right, sparse_seed π hp, sparse_disk π hp]")
        text = text[:i] + segment + text[j:]
    if name == "PackedBundle0341":
        i = text.index("theorem recover_sem (")
        j = text.index("end Packed674.Machine.Chain", i)
        segment = text[i:j].replace("virtual p front", "sparseVirtual p front")
        segment = segment.replace("virtualPrefix p front", "virtualPrefix (sparseRestore p) front")
        segment = segment.replace("virtualPrefix_size hp' sz", "virtualPrefix_size (sparse_min p hp') sz")
        segment = segment.replace("List.toList_toArray,virtual,", "List.toList_toArray,sparseVirtual,")
        text = text[:i] + (HERE / "Replay.lean").read_text() + "\n" + segment + text[j:]
    if name == "PackedExtChain":
        text = text.replace("Chain.HistoryAt L (Chain.virtual π front) π e",
                            "Chain.HistoryAt L (Chain.virtual (Chain.sparseRestore π) front) (Chain.sparseRestore π) e")
        text = text.replace("Dense.virtualOf π u = Chain.virtual π front", "Dense.virtualOf π u = Chain.sparseVirtual π front")
        text = text.replace("Chain.copied I hv zv ans hist", "Chain.copied I hv zv (Chain.sparse_answers (by omega) (Front.expand_size expanded) ans) hist")
    return downstream(name, text)


if __name__ == "__main__":
    base, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True, exist_ok=True)
    for name in ("PackedBundle0338", "PackedBundle0341", "PackedExtChain",
                 "PackedBundle0343", "PackedBundle0344", "PackedBundle0345", "PackedBundle0352",
                 "PackedBundle0353", "PackedBundle0354", "PackedExtCascadeTerminal", "PackedBundle0362"):
        path = base / (name + ".lean")
        if not path.exists():
            continue
        (out / path.name).write_text(rewrite(name, path.read_text()))
