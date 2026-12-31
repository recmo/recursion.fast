import DynamicMatrix76Raw
import DynamicMatrix76Fixture

namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.Typed Packed674
open Lvm.Loop.Build Lvm6 Lvm6.V
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- The byte arrays are static hints. They can be arbitrary. The symbolic
-- comparison checks all three inverse maps, including zero substitutions.
structure Hint where
  data : ByteArray
  edits : ByteArray

structure Edit where
  field : Nat
  idx : Nat
  base : Nat

def Hint.edit (h : Hint) (record cursor : Nat) : Option (Option Edit × Nat) := do
  if cursor = h.edits.size then return (none,cursor)
  guard (cursor + 16 ≤ h.edits.size)
  let word := Layer.little h.edits cursor 4
  guard (3*record ≤ word)
  if word ≥ 3*record + 3 then return (none,cursor)
  let idx := Layer.little h.edits (cursor+4) 4
  let base := Layer.little h.edits (cursor+8) 8
  return (some ⟨word%3,idx,base⟩,cursor+16)

def Hint.entry (h : Hint) (i : Nat) (edit : Option Edit) : Option Raw := do
  let key := Layer.little h.data (24*i) 8
  let c := readE h.data (24*i+8)
  let mk := fun k : Nat => (⟨k%4,k/4%1048576,k/4194304,c⟩ : EntT)
  match edit with
  | none => return .constant (mk key)
  | some e =>
    if e.field = 0 then
      guard (2147483648 ≤ e.idx)
      return .variableWord ⟨mk e.base,0,e.idx-2147483648⟩
    if e.field = 1 then
      return .variableWord ⟨{mk key with c := ⟨0,c.im⟩},1,e.idx⟩
    return .variableWord ⟨{mk key with c := ⟨c.re,0⟩},2,e.idx⟩

def Hint.input (h : Hint) : Option (List Raw) := do
  let terms := Layer.little h.data 8 8
  let start := Layer.little h.data 16 8 + 1
  guard (terms = 1896644 ∧ start = 3293 ∧ h.data.size = 24*(start + terms))
  let mut cursor := 0
  let mut out := #[]
  for i in [start:start+terms] do
    let (e,next) ← h.edit i cursor
    cursor := next
    out := out.push (← h.entry i e)
  guard (cursor = h.edits.size)
  return out.toList

def Hint.step (h : Hint) (i : Nat) (edit : Option Edit) : Option Step := do
  let y := Layer.little h.data (24*i+8) 8
  let c := kOf (Layer.little h.data (24*i+16) 8)
  match edit with
  | none => return (((y,none),[]),c)
  | some e =>
    if e.field = 1 then
      guard (2147483648 ≤ e.idx ∧ e.base ≥ 1048576)
      return (((e.base-1048576,some (e.idx-2147483648)),[]),c)
    guard (e.field = 2 ∧ e.idx < 11137)
    return (((y,none),[e.idx]),1)

def identity (y : Nat) : List Step := [(((y,none),[]),1)]

def Hint.plan (h : Hint) (n : Nat) (gap : Bool) : Option Plan := do
  guard (h.data.size % 24 = 0)
  let mut cursor := 0
  let mut image : Array (List Step) := Array.replicate n []
  for i in [:h.data.size/24] do
    let y := Layer.little h.data (24*i) 8
    guard (y < n)
    let (e,next) ← h.edit i cursor
    cursor := next
    let term ← h.step i e
    image := image.modify y (term :: ·)
  guard (cursor = h.edits.size)
  return fun y =>
    if y ≥ n ∨ (gap = true ∧ 278528 ≤ y ∧ y < 786432) then identity y
    else image.getD y []

structure Inputs where
  terms : List Raw
  release : Plan
  first : Plan
  second : Plan

def inputs (r a b c : Hint) : Option Inputs := do
  return ⟨← r.input,← a.plan 868352 true,← b.plan 188718 false,← c.plan 163165 false⟩

def Inputs.accepts (s : Inputs) (t : Template) :=
  checked t && s.terms.all Raw.good && compare t (raw s.terms) s.release s.first s.second

end Trial.Entry.DynamicMatrix.Symbolic
