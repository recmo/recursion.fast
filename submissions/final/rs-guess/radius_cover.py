"""Generate and kernel-check the full cover identity for the common tree."""
from pathlib import Path
from radius_kernel import HEADER, profile


def incidence_table(kernel):
    import ctypes
    import numpy as np
    kernel.layout_data.restype = ctypes.POINTER(ctypes.c_int64)
    kernel.layout_size.restype = ctypes.c_int64
    return np.ctypeslib.as_array(kernel.layout_data(),shape=(kernel.layout_size(),)).reshape(-1,4)


def cover_term(incidence,n,grid):
    return cover_rows(incidence.tolist(),n,grid)


def cover_rows(rows,n,grid):
    masks = {}
    forks = set()
    for l,h,i,_ in rows:
        if not (0 <= i < n and 0 <= l < h <= grid):
            raise ValueError("invalid leaf or interval")
        key = (l,h)
        mask = masks.get(key,0)
        if mask & (1<<i):
            raise ValueError("duplicate leaf and interval")
        masks[key] = mask | (1<<i)
        if mask:
            continue
        lo,hi = 0,grid
        while (lo,hi)!=key:
            forks.add((lo,hi))
            mid = (lo+hi)//2
            if h<=mid:
                hi = mid
            elif l>=mid:
                lo = mid
            else:
                raise ValueError("interval is not a midpoint tree node")

    def build(l,h):
        mask = masks.get((l,h),0)
        if (l,h) not in forks:
            return f"(.stop {hex(mask)})",mask
        mid = (l+h)//2
        a,x = build(l,mid)
        b,y = build(mid,h)
        return f"(.fork {hex(mask)} {a} {b})",mask|(x&y)

    expr,bits = build(0,grid)
    if bits!=(1<<n)-1:
        raise ValueError("incomplete cover")
    return expr,2*len(forks)+1


def check_cover(incidence,n,grid):
    expr,nodes = cover_term(incidence,n,grid)
    definition = f"def coverTree : Tree := {expr}\n"
    proof = f"theorem allCovered : covered coverTree = 2^{n}-1 := by decide +kernel\n"
    source = (HEADER+Path(__file__).with_name("RadiusCover.lean").read_text()
              +"\nopen RadiusCover\n"+definition+proof)
    print(nodes,"cover nodes",len(definition.encode()),"definition bytes, ms",
          profile(source),flush=True)


def reuse_halves(packets, coverage, leaves):
    """Prune packet requests by refining the original dyadic covers.

    Return the required leaf/cell incidences for a fresh sign check.
    A successful subdivision says nothing about the rounded scores.
    """
    from collections import Counter

    where = {cell:k for k,(packet,_,_) in enumerate(packets) for cell in packet}
    if len(where) != sum(len(packet) for packet,_,_ in packets):
        raise ValueError("ambiguous packet assignment")

    def stops(cell, kept):
        if where.get(cell) in kept:
            return [cell]
        l,h = cell
        mid = (l+h)//2
        if mid==l or cell not in where:
            return None
        left = stops((l,mid),kept)
        if left is None:
            return None
        right = stops((mid,h),kept)
        return None if right is None else left+right

    used = [set() for _ in packets]
    rows = []
    for i,original in enumerate(coverage):
        count = Counter(where[c] for c in original)
        kept = set(count)
        for k in sorted(count,key=lambda j:(count[j],j)):
            trial = kept-{k}
            if all(stops(c,trial) is not None for c in original):
                kept = trial
        f,_ = leaves[i]
        for c in original:
            for l,h in stops(c,kept):
                used[where[l,h]].add(i)
                rows.append((l,h,i,len(f.squares)))

    result = []
    for (packet,_,_),ids in zip(packets,used,strict=True):
        ranges = set().union(*(leaves[i][0].ranges for i in ids))
        result.append((packet,ranges,ids))
    return result,rows


def lean_masks(paths, wide):
    """Attach the selected dyadic cells to the ordered Lean leaf lists."""
    import json
    from radius_profile import profile
    counts = profile(wide).leaves
    layers = {}
    for path in paths:
        layer,n,rows = json.loads(Path(path).read_text())
        if type(layer) is not int or layer not in (0,1) or layer in layers:
            raise ValueError("expected one assignment file per layer")
        if type(n) is not int or n != counts[layer]:
            raise ValueError("wrong leaf count for this witness")
        expr,_ = cover_rows(rows,n,10**10)
        layers[layer] = f"""
namespace RadiusWitness{layer}

def frequencyTree : Tree := {expr}

theorem mask_count : covered frequencyTree = 2^{n}-1 := by decide +kernel

theorem checked_cells (localOk : EndpointTests frequencyTree) : CellsCertified := by
  apply cells_of_masks frequencyTree _ (masks_of_endpoints _ localOk)
  rw [tasks_len,leafCount_ok]
  exact mask_count

end RadiusWitness{layer}
#print axioms RadiusWitness{layer}.checked_cells
"""
    if len(layers) != 2:
        raise ValueError("both layer assignments required")
    return "import RadiusLeafOrder\n" + HEADER + "open RadiusCover RadiusCollect\n" + layers[0] + layers[1]
