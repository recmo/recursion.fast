import PackedBEEPClear
import PackedFieldPrice

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

structure Segment (n : Nat) where
  query : ByteArray
  draw : Draw n

namespace Segment
variable {n : Nat}

def fields (s : Segment n) : Fin n → E2 := fun i => Wire.fieldOf (s.draw i)

def Observed (s : Segment (n+1)) (L : Log) (price : Nat) : Prop :=
  Recorded L s.query s.draw ∧ Wire.ticket (s.draw 0) < Wire.fee price

def Assigned (s : Segment (n+1)) (L : Log) (p : Plan) (price : Nat)
    (bad : Finset (Fin (n+1) → E2)) : Prop :=
  ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
    pre ≠ [] ∧ p.issue pre s.query = vector (fieldEvent price bad)

theorem clear {s : Segment (n+1)} {p : Plan} {L : Log} {price : Nat}
    {bad : Finset (Fin (n+1) → E2)} (h : s.Observed L price)
    (clean : ¬FullBad L) (live : (book p L).failed = false) (e : s.Assigned L p price bad) :
    s.fields ∉ bad := by
  obtain ⟨recorded,paid⟩ := h
  have seen := recorded
  rw [Recorded] at seen
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem seen.1
  rw [show (s.query,s.draw 0)::tail = [(s.query,s.draw 0)] ++ tail from rfl,← List.append_assoc] at eq
  obtain ⟨ne,issue⟩ := e _ _ eq
  rw [eq] at clean live recorded
  exact fields_escape ne clean live issue recorded paid

end Segment

-- The recorded challenges are separated from the four coefficients and
-- the live check advice, which must be fixed before looking at a draw.
structure Round (n : Nat) where
  data : RoundData
  segment : Segment (n+2)
  a : FE2
  b : FE2
  pair : (a.toE2,b.toE2) = (segment.fields 0,segment.fields 1)

def Round.pairFE {n : Nat} (e : Round n) := (e.a,e.b)
def Round.out {n : Nat} (e : Round n) := advance e.data.cs e.a e.b e.data.advice

def Joined {m n : Nat} (e : Round (1*(m+2))) (e' : Round n) : Prop :=
  ∃ fresh, e'.data.cs = e.out ++ fresh ∧
    ∀ i, readIn fresh (packProbes m 1 (Fin.tail (Fin.tail e.segment.fields)) i)

structure Block where
  seed : Segment 30
  first : Round 4
  second : Round 3
  third : Round 2
  last : Round 0
  probes : ∀ i, readAt first.data (packProbes 3 6 seed.fields i)
  link₀ : Joined (m := 2) first second
  link₁ : Joined (m := 1) second third
  link₂ : Joined (m := 0) third last

def Block.challenges (b : Block) :=
  #[b.first.pairFE,b.second.pairFE,b.third.pairFE,b.last.pairFE]

def Block.Observed (b : Block) (L : Log) (k : Fin 3) : Prop :=
  b.seed.Observed L (Wire.seedPrice (tree k)) ∧
  b.first.segment.Observed L (Wire.priceAt (tree k) 0) ∧
  b.second.segment.Observed L (Wire.priceAt (tree k) 1) ∧
  b.third.segment.Observed L (Wire.priceAt (tree k) 2) ∧
  b.last.segment.Observed L (Wire.priceAt (tree k) 3)

def floor (k : Fin 3) (i : Nat) := agreement k + 3 + i

variable {k : Fin 3} (x : Position k → Word)
abbrev LayerState (m : Nat) := State (univ.image x).card m

def next {m n : Nat} (i : Nat) (s : LayerState x (m+1)) (r : Round n) : LayerState x m :=
  shift (Charts.domain x) (Recovery.degree k) (floor k i) s r.data r.a r.b

def tail₂ (k : Fin 3) : ProbePath 0 9 := .last (cuts k 3)
def tail₁ (k : Fin 3) : ProbePath 1 8 := .step 1 (cuts k 2) (Wire.seedPrice (tree k)) (tail₂ k)
def tail₀ (k : Fin 3) : ProbePath 2 7 := .step 1 (cuts k 1) (Wire.seedPrice (tree k)) (tail₁ k)

def event₀ (s : LayerState x 4) (r : RoundData) :=
  stepWindow (Charts.domain x) (Recovery.degree k) (floor k 0) (cuts k 0) (Wire.seedPrice (tree k))
    (k := 6) (tail₀ k) s r
def event₁ (s : LayerState x 3) (r : RoundData) :=
  stepWindow (Charts.domain x) (Recovery.degree k) (floor k 1) (cuts k 1) (Wire.seedPrice (tree k))
    (k := 7) (tail₁ k) s r
def event₂ (s : LayerState x 2) (r : RoundData) :=
  stepWindow (Charts.domain x) (Recovery.degree k) (floor k 2) (cuts k 2) (Wire.seedPrice (tree k))
    (k := 8) (tail₂ k) s r
def event₃ (s : LayerState x 1) (r : RoundData) :=
  finalWindow (Charts.domain x) (Recovery.degree k) (floor k 3) 9 (cuts k 3) s r

def Assigned (L : Log) (p : Plan) (s : LayerState x 4) (b : Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  (∃ events, seedWindow x s.word (floor k 0) ⊆ events ∧
    b.seed.Assigned L p (Wire.seedPrice (tree k)) events) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)

def endpoint (s : LayerState x 4) (b : Block) : LayerState x 0 :=
  next x 3 (next x 2 (next x 1 (next x 0 s b.first) b.second) b.third) b.last

end
end Packed674.BEEP
