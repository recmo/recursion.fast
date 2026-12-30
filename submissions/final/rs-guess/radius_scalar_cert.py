"""Generate ordinary Lean kernel proofs of the complete endpoint tables."""

import gzip
import json
from collections import Counter
from pathlib import Path

from radius_kernel import HEADER
from radius_profile import profile


def bounds(wide):
    return profile(wide).leaves


def batch_sizes(layer,wide):
    """Bound the working set on the leaves carrying many groups."""
    def walk(t):
        if len(t)==2:
            groups = sum(len(trial[3]) for trial in t[1])
            yield max(1,min(32,640//max(1,groups)))
        else:
            yield from walk(t[2])
            yield from walk(t[3])

    variant = profile(wide).name
    with gzip.open(Path(__file__).with_name(f"radius_{variant}{layer}.jsonl.gz")) as src:
        sizes = [size for _,_,t in map(json.loads,src) for size in walk(t)]
    if len(sizes) != bounds(wide)[layer]:
        raise ValueError("unexpected number of leaves")
    return sizes


def chunk(layer,indices,counts,batch_size=4,*,sizes=None):
    lines = ["import RadiusMasksChecked","import RadiusLeafCheck","import RadiusGroupBatch",
             HEADER,f"namespace RadiusWitness{layer}","open RadiusCollect"]
    for i in indices:
        # Counts only guide splitting. Lean checks the entire remaining suffix.
        size = sizes[i] if sizes is not None else batch_size
        if size <= 0:
            raise ValueError("positive batch size required")
        last = max(0,(counts[i]-1)//size)*size
        for start in range(last,-1,-size):
            proof = "  decide +kernel"
            if start != last:
                proof = f"""  refine batch _ _ {size} ?_ ?_
  · decide +kernel
  · rw [List.drop_drop]
    exact suffix{i}_{start+size}"""
            lines.append(f"""
theorem suffix{i}_{start} :
    ((assignments {i} frequencyTree 0 (10^10)).drop {start}).all
      (Function.uncurry (quick {i})) = true := by
{proof}
""")
        lines.append(f"""
theorem selected{i} : tasks[{i}]? = some (toTask (pick {i}).1 (pick {i}).2) := by rfl
theorem verified{i} : Plain.inspect (quick {i}) {i} frequencyTree 0 (10^10) = true := by
  rw [← assigned]
  exact suffix{i}_0
theorem checked{i} : CheckedAt integerTest {i} frequencyTree 0 (10^10) :=
  checked_at _ _ _ _ verified{i} (quick_sound {i} selected{i})
""")
    return "\n".join(lines+[f"end RadiusWitness{layer}",""])


def modules(wide,incidence,step=4):
    if step<=0:
        raise ValueError("positive chunk size required")
    counts = {}
    for path in incidence:
        layer,n,rows = json.loads(Path(path).read_text())
        counts[layer] = Counter(i for _,_,i,_ in rows)
    imports = []
    for layer,n in enumerate(bounds(wide)):
        sizes = batch_sizes(layer,wide)
        for start in range(0,n,step):
            name = f"RadiusScalar{layer}Part{start}"
            imports.append("import "+name)
            yield name,chunk(layer,range(start,min(n,start+step)),counts[layer],sizes=sizes)
    lines = imports+[HEADER,"open RadiusCollect RadiusCover"]
    for layer,n in enumerate(bounds(wide)):
        proof = "List.forall_mem_nil _"
        for i in reversed(range(n)):
            proof = f"List.forall_mem_cons.mpr ⟨checked{i},\n    {proof}⟩"
        lines.append(f"""
namespace RadiusWitness{layer}
theorem allEndpoints : EndpointTests frequencyTree := by
  have individual : ∀ i ∈ List.range {n}, CheckedAt integerTest i frequencyTree 0 (10^10) := by
    change ∀ i ∈ {list(range(n))}, CheckedAt integerTest i frequencyTree 0 (10^10)
    exact {proof}
  exact strengthen integerTest endpointTest endpoint_of_integer frequencyTree _ _
    (combine_checked _ {n} _ _ _ (by decide +kernel) individual)
theorem allCells : CellsCertified := checked_cells allEndpoints
end RadiusWitness{layer}
#print axioms RadiusWitness{layer}.allCells
""")
    yield "RadiusScalarTables","\n".join(lines)
