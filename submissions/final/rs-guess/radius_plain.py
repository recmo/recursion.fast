"""Prove the assigned endpoint tests for each leaf without paid trials."""
import gzip
import json
from pathlib import Path


def plain_leaves(layer,wide):
    name = "wide" if wide else "coarse"
    path = Path(__file__).with_name(f"radius_{name}{layer}.jsonl.gz")

    def walk(t,depth=0,low=True):
        if len(t)==2:
            dual,trials = t
            yield (dual,low) if depth==1 and not trials and len(dual)==5 else None
        else:
            for branch,child in enumerate(t[2:]):
                yield from walk(child,depth+1,branch==0 if not depth else low)

    i = 0
    with gzip.open(path) as src:
        for lo,hi,t in map(json.loads,src):
            for leaf in walk(t):
                if leaf:
                    dual,low = leaf
                    yield i,[lo,hi,str(low).lower(),*dual]
                i += 1


def generate(wide):
    lines = ["import RadiusMasksChecked","import RadiusLeafInteger",
             "set_option maxHeartbeats 10000000","set_option maxRecDepth 8192"]
    for layer,(m,peak,step,cut,eta) in enumerate([
            (70000 if wide else 67200,389,27,2000000,"1/10"),
            (6100 if wide else 5880,278,30,1800000,"71/500")]):
        params = f"degree {m} sites ({peak}*10^7) {step} {cut}"
        lines.append(f"""
namespace RadiusWitness{layer}
open RadiusCollect
noncomputable section

def rootTask (p : Plain) :=
  toTask ⟨p.lo,p.hi,.leaf [] []⟩ ⟨[⟨0,{cut},p.low⟩],p.dual,[]⟩

theorem plain_test (p : Plain) (i : ℕ) (eq : tasks[i]? = some (rootTask p))
    (l h : ℕ) (test : p.ok {params} l h = true) : endpointTest l h i := by
  refine ⟨⟨p.lo,p.hi,.leaf [] []⟩,⟨[⟨0,{cut},p.low⟩],p.dual,[]⟩,
    Plain.dummy,Plain.blank,Plain.blank,eq,?_⟩
  exact p.proof {params} l h ({eta}) test
""")
        ids = []
        prev = "finish_remaining endpointTest frequencyTree"
        for i,leaf in plain_leaves(layer,wide):
            ids.insert(0,i)
            lines.extend([f"def plain{i} : Plain := ⟨{','.join(map(str,leaf))}⟩",
                          f"theorem at{i} : tasks[{i}]? = some (rootTask plain{i}) := by rfl",
                          f"theorem signs{i} : Plain.inspect (plain{i}.ok {params}) {i}",
                          "    frequencyTree 0 (10^10) = true := by decide +kernel",
                          f"theorem lift{i} (test : Remaining endpointTest frequencyTree {ids}) :",
                          "    EndpointTests frequencyTree :=",
                          f"  {prev} (restore _ _ _ {i} _ signs{i} (plain_test _ _ at{i}) test)"])
            prev = f"lift{i}"
        lines.extend([f"def PaidTests := Remaining integerTest frequencyTree {ids}",
                      "theorem paid_cells (test : PaidTests) : CellsCertified :=",
                      f"  checked_cells ({prev} (paid_of_integer _ _ test))",
                      "end",f"end RadiusWitness{layer}",f"#print axioms RadiusWitness{layer}.paid_cells"])
    return "\n".join(lines+[""])


if __name__=="__main__":
    print(generate(True))
