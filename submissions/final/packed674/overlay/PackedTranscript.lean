import PackedEquations

namespace Packed674.Wire
open RecursionFast Lvm

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

-- Fixed front and algebraic messages, including all opened rows.
def pathStart : Nat := 21752

structure Cursor where
  pi : ByteArray
  k : Nat
  st : Digest
  pending : ByteArray := .empty
  path : Nat := pathStart

abbrev Read := OptionT (StateT Cursor OProg)

def oracle {α : Type} (p : OProg α) : Read α :=
  fun c => p.bind fun a => .ret (some a,c)

def ask (q : ByteArray) : Read Digest := oracle (.query q .ret)

def takeBytes (n : Nat) (absorb := true) : Read ByteArray := do
  let c ← get
  guard (c.k + n ≤ c.pi.size)
  let b := c.pi.extract c.k (c.k+n)
  set { c with k := c.k+n, pending := if absorb then c.pending ++ b else c.pending }
  return b

def advance : Read Digest := do
  let c ← get
  let d ← ask (ByteArray.mk c.st.toArray ++ c.pending)
  set { c with st := d, pending := .empty }
  return d

def fee (price : Nat) : Nat := 1895 * 2^53 / price

def group (price : Nat) : Read FE2 := do
  let _ ← takeBytes 8
  let d ← advance
  let a := ByteArray.mk d.toArray
  guard (Layer.little a 16 8 < fee price)
  return readE a 0

def field : Read FE2 := do return readE (← takeBytes 16) 0

def sample (z : FE2) (bits : Nat) : Read Sample := do
  let mut ws := #[]
  for _ in [:bits] do
    let d ← advance
    ws := ws.push (readE ⟨d.toArray⟩ 0)
  return ⟨z,ws.toList,0⟩

def seed (l : Layer) : Read (Digest × Array Sample) := do
  let cap ← takeBytes 32
  let z ← group (match l with | .first => 6889 | .middle => 128 | .last => 11)
  let mut ss := #[← sample z 4]
  for _ in [:5] do
    let d ← advance
    ss := ss.push (← sample (readE ⟨d.toArray⟩ 0) 4)
  for j in [:6] do
    let y ← field
    ss := ss.modify j fun s => {s with target := y}
  return (Vector.ofFn fun i => cap[i.val]!, ss)

def prices : Layer → Array Nat
  | .first => #[8286,9846,13152,13267]
  | .middle => #[139,156,211,259]
  | .last => #[15,17,23,30]

def folds (l : Layer) (samples : Array Sample) (target : FE2) :
    Read (Array (FE2 × FE2) × Array Sample × FE2) := do
  let mut cs := #[]
  let mut ss := samples
  let mut t := target
  for price in prices l, j in [:4] do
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

-- Keep point and leaf requests interleaved in proof order.
def readRow (l : Layer) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (x : Nat) (c : Cursor) : Option (ByteArray × Cursor) := do
  let n := if l == .last then 240 else 256
  guard (c.k + n ≤ c.pi.size)
  let wire := c.pi.extract c.k (c.k+n)
  let row ← if l == .last then restore ⟨x.toUInt64⟩ cs poly wire else some wire
  guard (row.size = 256)
  return (row,{ c with k := c.k+n, pending := if l != .last then c.pending ++ wire else c.pending })

def collect (l : Layer) (cs : Array (FE2 × FE2)) (x : Nat)
    (row : ByteArray) (rows : Array Sample) : Array Sample :=
  if l != .last then
    let point : FK := ⟨x.toUInt64⟩
    let values := Array.ofFn fun i : Fin 16 => readE row (16*i.val)
    rows.push (Sample.mk (FE2.ofK point) [] (foldRow point cs values))
  else rows

def openRows (l : Layer) (root : Digest) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (start : Nat) : List Nat → Layer.Live → Array Sample → Cursor →
      OProg (Option (Nat × Array Sample) × Cursor)
  | [], live, rows, c =>
    (l.ascend root c.pi (l.draws*l.height+1) live c.path).bind fun result =>
      match result with
      | none => .ret (none,c)
      | some stop => .ret (some (c.k-start,rows),{ c with path := stop })
  | p::ps, live, rows, c =>
    if p < l.count then
      (l.point p).bind fun x =>
        match readRow l cs poly x c with
        | none => .ret (none,c)
        | some (row,c') =>
          .query (row ++ l.header (l.leaf p)) fun d =>
            match Layer.insert (l.leaf p) d live with
            | none => .ret (none,c')
            | some xs => openRows l root cs poly start ps xs (collect l cs x row rows) c'
    else .ret (none,c)

def authenticate (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Read (Nat × Array Sample) := do
  let _ ← advance
  let nonce ← takeBytes 8 false
  let some (ps,h) ← oracle (l.draw (← get).st nonce) | failure
  guard (ps.length = l.draws)
  modify fun c => { c with st := h }
  let start := (← get).k
  (show Read (Nat × Array Sample) from openRows l root cs poly start ps [] #[])

-- The only remaining equality is the front's batched linear functional
-- evaluated on the folded low coefficients. No weight table is transmitted.
def opening (target : FE2) (initial : Digest × Array Sample) : Read (Array Nat × Equation) := do
  let mut next := initial
  let answers ← takeBytes 48
  let lambda ← group 4
  let mut t := initialTarget target (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) lambda
  let mut sizes := #[]
  let mut alphas := #[]
  let mut terms : Array Term := #[]
  let mut poly := #[]
  for l in [Layer.first,.middle,.last] do
    let (root,samples) := next
    let (cs,ss,y) ← folds l samples t
    t := y
    alphas := alphas ++ cs.map Prod.fst
    let high ← takeBytes (if l == .last then 2112 else 64)
    if l == .last then
      poly := Array.ofFn fun i : Fin 132 => readE high (16*i.val)
      guard (ss.all (fun s => terminalCheck s poly))
    else
      next ← seed (if l == .first then .middle else .last)
    let (bytes,rows) ← authenticate l root cs poly
    sizes := sizes.push bytes
    if l != .last then
      let r ← group (9+l.draws)
      let mut power := r
      let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
      for s in ss ++ rows do
        let bits := if l == .first then 15 else 11
        t := t + power * (s.target + overflow (factors s.z) bits tail)
        terms := terms.push ⟨s.z,power,bits-7⟩
        power := power * r
  let c ← get
  guard (c.k = pathStart ∧ c.path = c.pi.size)
  for term in terms do t := t + term.final alphas poly
  return (sizes, ⟨lambda,alphas,poly.extract 0 128,t⟩)

def parse (target : FE2) : Read (Array Nat × Equation) := do
  opening target (← seed .first)

def replay (pi hdr : ByteArray) (target : FE2) : OProg (Option (Array Nat × Equation)) :=
  .query ("lvm6/1".toUTF8.push 0) fun a =>
  .query (ByteArray.mk a.toArray ++ hdr) fun st =>
  ((parse target).run.run { pi := ByteArray.mk (Array.replicate 6224 0) ++ pi, st, k := 6224 }).bind fun r => .ret r.1
end Packed674.Wire
