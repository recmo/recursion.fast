import PrivateLayout
namespace Packed674.Columns14.Internal
def prior : Array Block := Id.run do
  let mut out := #[]
  let mut off := 0
  let mut next := accStart+90
  for width in widths do
    let mut addr := #[0]
    for mask in [1:2^width] do
      let bit := (mask &&& (mask ^^^ (mask-1))).log2
      if mask == 2^bit then
        addr := addr.push (accStart+2*(off+bit))
      else
        addr := addr.push next
        next := next+2
    out := out.push ⟨off,width,addr⟩
    off := off+width
  return out


def contents (bs : Array Block) := bs.toList.map (fun b => (b.offset,b.width,b.addr.toList))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem unchanged : contents blocks = contents prior := by decide +kernel
#print axioms unchanged
end Packed674.Columns14.Internal
