import DynamicMatrix76Fast

namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.Typed Packed674

-- For local differential tests. The evaluator itself receives a pure
-- Template value independent of the proof and random oracle.
def loadTemplate (data : ByteArray) : Option Template := do
  let u32 := fun i => Layer.little data i 4
  guard (data.size = 3460456 ∧ u32 0 = 253 ∧ u32 4 = 16741 ∧
    u32 8 = 34442 ∧ u32 12 = 32812)
  let coeff := Array.ofFn fun i : Fin 253 => readE data (16+16*i.val)
  let mut cursor := 16+16*253
  let mut patterns := #[]
  for _ in [:16741] do
    let size := u32 cursor
    guard (size ≤ 264)
    cursor := cursor+4
    let mut pat := #[]
    for _ in [:size] do
      let code := u32 cursor
      let c ← coeff[code/8192]?
      pat := pat.push (code%8192,c)
      cursor := cursor+4
    patterns := patterns.push pat
  guard (cursor + 8*34442 + 32*32812 = data.size)
  let mut groups : Array Group := #[]
  let mut total := 0
  for _ in [:34442] do
    let n := Layer.little data cursor 8
    let o := n%65536
    let x := n/65536%65536
    let y := n/2^32%65536
    let key := n/2^48
    guard (o < 4 ∧ x < 4096 ∧ y < 32768)
    let pat ← patterns[key]?
    total := total + pat.size
    groups := groups.push ⟨o,x,y,key⟩
    cursor := cursor+8
  guard (total+32812 = 1648897)
  let mut patches : Array Patch := #[]
  for _ in [:32812] do
    let n := Layer.little data cursor 8
    let e : EntT := ⟨n%4,n/4%2^20,n/2^22,readE data (cursor+8)⟩
    let field := u32 (cursor+24)
    let idx := u32 (cursor+28)
    guard (field < 3 ∧ idx < (if field = 0 then 1756 else 11137) ∧ e.x < 524288 ∧
      e.y+279 < 2^21)
    patches := patches.push ⟨e,field,idx⟩
    cursor := cursor+32
  return ⟨patterns,groups,patches,scanPlan patterns,rfl,patchBatches patches,rfl,
    splitGroups groups.toList #[] #[],rfl⟩

end Trial.Entry.DynamicMatrix
