import Recover76

namespace Trial.Entry.Initial
open RecursionFast Lvm
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

-- Offsets in the wire before reinserting the 96-byte header.
-- Neither of the two tail relocations intersects these three reads.
def frontEnd := 3864 - 96
def table := frontEnd + 1264 + 256 - 64
def root (w : Proof) := w.extract frontEnd (frontEnd+32)
def nonce (w : Proof) := number (w.extract table (table+3)) % 2^23
def targets (w : Proof) := w.extract (frontEnd+40) (frontEnd+152)
def question (w : Proof) (st : Digest) :=
  digestBytes st ++ root w ++ bytes 8 (nonce w)
def eligible (d : Digest) : Bool :=
  decide (Packed674.Layer.little (digestBytes d) 16 8 < Recovered.threshold 57318)

theorem layout :
    frontEnd = 3768 ∧ table = 5224 ∧ Recovered.threshold 57318 = 297788523460940 ∧
    (Recovered.nonces true).head? = some (Recovered.threshold 57318) ∧
    Recovered.widths.head? = some 23 ∧
    frontEnd + 152 ≤ 4872 ∧ 4872 + 16 ≤ table := by decide +kernel

structure Data where
  cap : Digest
  samples : Array Packed674.Sample
  pending : ByteArray
  state : Digest

def build (w : Proof) (ds : Array Digest) (last : Digest) : Data :=
  let ys := targets w
  let val := fun i => Packed674.readE (digestBytes ds[i]!) 0
  let samples := (Array.range 7).map fun i =>
    (⟨val (5*i), (List.range 4).map (fun j => val (5*i+1+j)),
      Packed674.readE ys (16*i)⟩ : Packed674.Sample)
  ⟨Vector.ofFn (fun i => (root w)[i.val]!), samples, ys, last⟩

abbrev Tail := Digest → Digest → Proof → Array Nat → Array Nat → Data → OProg Bool

-- The first challenge is the answer to the grinding query. Each
-- subsequent query consists solely of the preceding 32-byte answer.
def draws (w : Proof) : Nat → Array Digest → Digest → OProg Data
  | 0, acc, d => .ret (build w acc d)
  | n+1, acc, d => .query (digestBytes d) (fun x => draws w n (acc.push x) x)

def block (w : Proof) (st : Digest) : OProg (Option Data) :=
  if w.size < table+3 then .ret none else
    .query (question w st) fun d =>
      if eligible d then (draws w 34 #[d] d).bind (fun v => .ret (some v))
      else .ret none

def reader (k : Tail) : Reader := fun vk c w a b st =>
  (block w st).bind fun
    | none => .ret false
    | some s => k vk c w a b s

def recover (c : Digest) (pi : Proof) (L : Log) : Option (PrefixData × Data) := do
  let p ← recoverPrefix true c pi L
  let some d ← (block (pi.extract 0 (pi.size-59)) p.state).runLog L | none
  return (p,d)

-- Recovery only scans the existing log. No key or additional oracle is used.
theorem recover_complete {k : Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    ∃ p s, recover c pi L = some (p,s) ∧ p.left.size = 7 ∧ p.right.size = 4 ∧
      (k vk c (pi.extract 0 (pi.size-59)) p.left p.right s).runLog L = some true := by
  obtain ⟨p,hp,ha,hb,h⟩ := recoverPrefix_complete ok
  rw [reader,Lvm6.CompactB.OProg.runLog_bind] at h
  cases e : (block (pi.extract 0 (pi.size-59)) p.state).runLog L with
  | none => simp [e] at h
  | some v =>
    cases v with
    | none => simp [e,OProg.runLog] at h
    | some s =>
      exact ⟨p,s,by simp [recover,hp,e],ha,hb,by simpa [e] using h⟩

def sequence : Digest → List Digest → Trace
  | _, [] => []
  | d, x::xs => (digestBytes d,x) :: sequence x xs

def lastState : Digest → List Digest → Digest
  | d, [] => d
  | _, x::xs => lastState x xs

theorem draws_seq (w : Proof) (d : Digest) (xs : List Digest) (acc : Array Digest)
    (tail : Trace) (k : Data → OProg Bool) :
    ((draws w xs.length acc d).bind k).runSeq (sequence d xs ++ tail) =
      (k (build w (acc ++ xs.toArray) (lastState d xs))).runSeq tail := by
  induction xs generalizing d acc with
  | nil => simp [draws,sequence,lastState,OProg.bind]
  | cons x xs ih =>
    simp only [List.length_cons,draws,OProg.bind,sequence,List.cons_append,
      OProg.runSeq,ite_true,lastState]
    rw [List.toArray_cons,Array.append_singleton_assoc]
    exact ih x (acc.push x)

theorem reader_seq (k : Tail) (vk c : Digest) (w : Proof) (a b : Array Nat)
    (st d : Digest) (xs : List Digest) (tail : Trace) (size : table+3 ≤ w.size)
    (len : xs.length = 34) (valid : eligible d = true) :
    (reader k vk c w a b st).runSeq
      ((question w st,d) :: (sequence d xs ++ tail)) =
    (k vk c w a b (build w (#[d] ++ xs.toArray) (lastState d xs))).runSeq tail := by
  simp only [reader,block,ite_eq_right (Nat.not_lt.mpr size),OProg.bind,
    OProg.runSeq,ite_true,valid,OProg.bind_assoc]
  rw [← len]
  exact draws_seq w d xs #[d] tail (k vk c w a b)

end Trial.Entry.Initial
