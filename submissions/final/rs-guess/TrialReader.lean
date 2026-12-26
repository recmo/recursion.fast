import ColumnSubmission

/- Executable differential reader for the shortened 15/12/9 trial. The
scored entry keeps its original domain parameters. This reader consumes
the expanded proof after the tag lookup and sample checks. -/
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.Bip Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxRecDepth 8192

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def sites : Layer → Nat | .first => 15204352 | .middle => 3801088 | .last => 2752512
def depth : Layer → Nat | .first => 24 | _ => 22
def queries : Layer → Nat | .first => 15 | .middle => 12 | .last => 9
def ticket : Layer → Nat | .first => 4902385640642 | .middle => 5553547296460 | .last => 4780808441939

def deep (l : Layer) := 2 * (sites l) - 2 ^ (depth l)
def leaf (l : Layer) (p : Nat) :=
  if p < (deep l) then 2 ^ (depth l) + p else (sites l) + p - (deep l)

def width (l : Layer) (id : Nat) : Nat :=
  let d := id.log2
  let r := (depth l) - d
  if d = 0 then 32 else if l = .first ∧ r < 3 then 29
  else if r < (match l with | .first => 6 | .middle => 3 | .last => 2) then 30 else 31

def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ (sites l) then 224 else 240
  ⟨(hdr5Bytes (tag + (32 - width l id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

def pair (l : Layer) (id : Nat) (a b : Digest) : ByteArray :=
  let w := width l (2 * id)
  ByteArray.mk (trimMchg w a).toArray ++ ByteArray.mk (trimMchg w b).toArray ++ header l id

open Layer (Live sibling little)

def ascend (l : Layer) (root : Digest) (buf : ByteArray) :
    Nat → Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n+1, (i,d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then some k else none)
    else
      let even := i % 2 == 0
      match sibling (width l i) (if even then i+1 else i-1) xs buf k with
      | none => .ret none
      | some (s,rest,k') =>
        .query (if even then pair l (i/2) d s else pair l (i/2) s d) fun h =>
          match Layer.insert (i/2) h rest with
          | none => .ret none
          | some ys => ascend l root buf n ys k'

def positions (l : Layer) (a : ByteArray) (n : Nat) : List Nat :=
  (List.range n).map fun j => (little a (5*j) 5 % 2^40) * (sites l) / 2^40

def morePositions (l : Layer) : Nat → Digest → List Nat → OProg (List Nat × Digest)
  | 0, d, ps => .ret (ps.take (queries l),d)
  | n+1, d, ps => .query ⟨d.toArray⟩ fun h =>
    morePositions l n h (ps ++ positions l ⟨h.toArray⟩ 6)

def trialDraw (l : Layer) (st : Digest) (nonce : ByteArray) : OProg (Option (List Nat × Digest)) :=
  if nonce.size = 8 then
    .query (ByteArray.mk st.toArray ++ nonce) fun d =>
      let a := ByteArray.mk d.toArray
      if little a 16 8 < (ticket l) then
        let first := a.extract 0 16 ++ a.extract 24 32
        (morePositions l (if l == .last then 1 else 2) d (positions l first 4)).bind fun r => .ret (some r)
      else .ret none
  else .ret none

def seedPrice : Layer → Nat | .first => 47485 | .middle => 1144 | .last => 20

def trialSeed (l : Layer) : Read (Digest × Array Sample) := do
  let cap ← takeBytes 32
  let z ← group (seedPrice l)
  let mut ss := #[← sample z 4]
  for _ in [:5] do
    let d ← advance
    ss := ss.push (← sample (readE ⟨d.toArray⟩ 0) 4)
  for j in [:6] do
    let y ← field
    ss := ss.modify j fun s => {s with target := y}
  return (Vector.ofFn fun i => cap[i.val]!, ss)

def trialPrices : Layer → Array Nat
  | .first => #[125248,113614,103720,47820]
  | .middle => #[2334,2428,2530,1495]
  | .last => #[33,39,48,40]

def trialFolds (l : Layer) (samples : Array Sample) (target : FE2) :
    Read (Array (FE2 × FE2) × Array Sample × FE2) := do
  let mut cs := #[]
  let mut ss := samples
  let mut t := target
  for price in trialPrices l, j in [:4] do
    let v ← takeBytes ((10+j)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if j < 3 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
  return (cs,ss,t)

def trialOpenRows (l : Layer) (root : Digest) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (start : Nat) : List Nat → Layer.Live → Array Sample → Cursor →
      OProg (Option (Nat × Array Sample) × Cursor)
  | [], live, rows, c =>
    (ascend l root c.pi ((queries l)*(depth l)+1) live c.path).bind fun result =>
      match result with
      | none => .ret (none,c)
      | some stop => .ret (some (c.k-start,rows),{ c with path := stop })
  | p::ps, live, rows, c =>
    if p < (sites l) then
      (l.point p).bind fun x =>
        match (if l == .first then row14 c else readRow l cs poly x c) with
        | none => .ret (none,c)
        | some (row,c') =>
          .query (row.extract 0 (if l == .first then 224 else 256) ++ header l (leaf l p)) fun d =>
            match Layer.insert (leaf l p) d live with
            | none => .ret (none,c')
            | some xs => trialOpenRows l root cs poly start ps xs (collect l cs x row rows) c'
    else .ret (none,c)

def trialAuth (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Read (Nat × Array Sample) := do
  let _ ← advance
  let nonce ← takeBytes 8 false
  let some (ps,h) ← oracle (trialDraw l (← get).st nonce) | failure
  guard (ps.length = (queries l))
  modify fun c => { c with st := h }
  let start := (← get).k
  (show Read (Nat × Array Sample) from trialOpenRows l root cs poly start ps [] #[])

def trialEarly (l : Layer) (s : PartialOpening) : Read PartialOpening := do
  let (cs,ss,y) ← trialFolds l s.next.2 s.target
  let high ← takeBytes 64
  guard (highBlock high 0)
  let next ← trialSeed (if l == .first then .middle else .last)
  let (_,rows) ← trialAuth l s.next.1 cs #[]
  let r ← group (9+queries l)
  return advanceClaim l s cs ss y high next rows r

def trialLast (base : Nat) (lambda : FE2) (s : PartialOpening) : Read Equation := do
  let (cs,ss,y) ← trialFolds .last s.next.2 s.target
  let high ← takeBytes 1616
  guard (highBlock high 1552)
  let poly := tailPoly high
  guard (ss.all (fun sample => terminalCheck sample poly))
  let _ ← trialAuth .last s.next.1 cs poly
  let c ← get
  guard (c.k = base+13768 ∧ c.path = c.pi.size)
  return equation s lambda cs y poly

def trialOpening14 (base : Nat) (target : FE2) (initial : Digest × Array Sample) :
    Read Equation := do
  let answers ← takeBytes 48
  let lambda ← group 4
  let a ← trialEarly .first (start initial target answers lambda)
  let b ← trialEarly .middle a
  trialLast base lambda b

open Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
def trialAfterSeedWith (live : Bool) (capture : Hdr → VF Compact.Result) (front : ByteArray) (c : Packed674.Wire.Cursor)
    (initial : Digest × Array Sample) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  let ns : NS := ⟨840,c.pending,c.st,[],[],[],0⟩
  driveN front [] Front.schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    match (VF.guard live (capture x)) front last.acc.reverse with
    | some (r,[]) =>
      let target := (r.outputs x).1
      let cursor := { c with st := last.st, pending := last.buf }
      ((trialOpening14 Front.packedSize target initial).run.run cursor).bind fun result =>
        match result.1 with
        | some eq => .ret (check x r eq)
        | none => .ret false
    | _ => .ret false

def trialAfterSeed14 := trialAfterSeedWith Unified.Terminal.liveOk (Compact.capture Compact.eval)

def trialVerifyWith (vk stmt : Digest) (pi : ByteArray) (check : Hdr → Compact.Result → Equation → Bool) : OProg Bool :=
  if pi.size < shortFrontBytes + 16 then .ret false else
  match Front.expand pi with
  | some front =>
    let hdr := front.extract 0 840
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk stmt hdr then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr) fun st =>
      let cursor : Packed674.Wire.Cursor :=
        { pi := pi, st, k := Front.packedSize, path := Front.packedSize+13768 }
      ((trialSeed .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => trialAfterSeed14 front r.2 initial check
        | none => .ret false
    else .ret false
  | _ => .ret false

def verify (vk stmt : Digest) (logical : Proof) : OProg Bool :=
  limit qVlvm (trialVerifyWith vk stmt logical fastCheck)

end Packed674.Columns14.Trial
