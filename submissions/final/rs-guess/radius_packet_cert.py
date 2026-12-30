"""Generate kernel checks for batches of eight intervals on a selected leaf."""

from radius_kernel import HEADER


def sample(layer, index, wide=True, start=0):
    if layer not in (0, 1) or index < 0 or start < 0:
        raise ValueError("invalid layer, index or start")
    marks = ((70000, 6100) if wide else (67200, 5880))[layer]
    peak, step, eta = ((389, 27, 100), (278, 30, 142))[layer]
    ns = f"RadiusWitness{layer}.Packet{index}At{start}"
    return f"""import RadiusGroupTile
import RadiusGroupBatch
import RadiusMasksChecked
import RadiusLeafCheck
{HEADER}
open RadiusCollect
namespace {ns}
noncomputable section

def leaf := pick {index}
def work := (toTask leaf.1 leaf.2).plan
def tile : Tile := ⟨work,leaf.2.dual,{eta},leaf.2.cuts,degree,{marks},sites,
  {peak}*10^7,{step},leaf.1.lo,leaf.1.hi⟩
def cells := (assignments {index} frequencyTree 0 (10^10)).drop {start}
def shift (_ : tile.form.Inputs) := 2^62

theorem full : (cells.take 8).length = 8 := by decide +kernel
theorem lim : tile.form.limitsOK shift = true := by decide +kernel
theorem bounds : tile.valid shift (Tile.fill cells) = true := by decide +kernel
theorem check : tile.signs shift (Tile.fill cells) = true := by decide +kernel
theorem rows : (cells.take 8).all tile.row = true := by decide +kernel
theorem certified : (cells.take 8).all (Function.uncurry (verify {index})) = true :=
  tile.test_batch shift (task_signs {index} (toTask leaf.1 leaf.2) (by rfl))
    lim cells bounds check rows

end
end {ns}
#print axioms {ns}.certified
"""
