import PackedTree

namespace Packed674.Layer
open RecursionFast

def threshold : Layer → Nat
  | .first => 1241277175149
  | .middle => 19231137994910
  | .last => 21333302637708

def extra : Layer → Nat | .first => 3 | .middle => 2 | .last => 1

def little (a : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [:n] do v := v + a[i+j]!.toNat * 256^j
  return v

def positions (l : Layer) (a : ByteArray) (n : Nat) : List Nat :=
  (List.range n).map fun j => (little a (5*j) 5 % 2^40) * l.count / 2^40

theorem positions_range (l : Layer) (a : ByteArray) (n p : Nat)
    (h : p ∈ l.positions a n) : p < l.count := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^40)).2
  rw [Nat.mul_comm l.count]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by cases l <;> decide)

def expand (l : Layer) : Nat → Digest → List Nat → OProg (List Nat × Digest)
  | 0, d, ps => .ret (ps.take l.draws,d)
  | n+1, d, ps => .query ⟨d.toArray⟩ fun h =>
    l.expand n h (ps ++ l.positions ⟨h.toArray⟩ 6)

def draw (l : Layer) (st : Digest) (nonce : ByteArray) : OProg (Option (List Nat × Digest)) :=
  if nonce.size = 8 then
    .query (ByteArray.mk st.toArray ++ nonce) fun d =>
      let a := ByteArray.mk d.toArray
      if little a 16 8 < l.threshold then
        let first := a.extract 0 16 ++ a.extract 24 32
        (l.expand l.extra d (l.positions first 4)).bind fun r => .ret (some r)
      else .ret none
  else .ret none

def domainQuery (l : Layer) (p : Nat) : ByteArray :=
  ("BEEPv1D".toUTF8.push l.idx.toUInt8) ++ ByteArray.mk (enc64 (p/4)).toArray

def point (l : Layer) (p : Nat) : OProg Nat :=
  .query (l.domainQuery p) fun d => .ret (little ⟨d.toArray⟩ (8*(p%4)) 8)

theorem expand_queries (l : Layer) (H : ByteArray → Digest)
    (n : Nat) (d : Digest) (ps : List Nat) :
    ((l.expand n d ps).queries H).length = n := by
  induction n generalizing d ps with
  | zero => rfl
  | succ n ih => simp [expand, OProg.queries, ih]
end Packed674.Layer
