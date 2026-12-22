import BipartiteMerkle

namespace Packed674
open RecursionFast Lvm.Bip

inductive Layer where | first | middle | last
  deriving DecidableEq

namespace Layer
def idx : Layer → Nat | .first => 0 | .middle => 1 | .last => 2
def count : Layer → Nat | .first => 5242880 | .middle => 3145728 | .last => 2359296
def height : Layer → Nat | .first => 23 | _ => 22
def draws : Layer → Nat | .first => 21 | .middle => 14 | .last => 10
def deep (l : Layer) := 2 * l.count - 2 ^ l.height
def leaf (l : Layer) (p : Nat) :=
  if p < l.deep then 2 ^ l.height + p else l.count + p - l.deep

theorem leaf_range (l : Layer) (p : Nat) (hp : p < l.count) :
    l.count ≤ l.leaf p ∧ l.leaf p < 2 * l.count := by
  unfold leaf; split <;> cases l <;> simp [deep, count, height] at * <;> omega

theorem leaf_inj (l : Layer) {p q : Nat} (hp : p < l.count) (hq : q < l.count)
    (h : l.leaf p = l.leaf q) : p = q := by
  unfold leaf at h; split at h <;> split at h <;> cases l <;> simp [deep, count, height] at * <;> omega

def width (l : Layer) (id : Nat) : Nat :=
  let d := id.log2
  let r := l.height - d
  if d = 0 then 32 else if l = .first ∧ r < 3 then 29
  else if r < (match l with | .first => 6 | .middle => 3 | .last => 2) then 30 else 31

def header (l : Layer) (id : Nat) : ByteArray :=
  let tag := if id ≥ l.count then 224 else 240
  ⟨(hdr5Bytes (tag + (32 - l.width id)).toUInt8 (l.idx * 2^29 + id)).toArray⟩

def pair (l : Layer) (id : Nat) (a b : Digest) : ByteArray :=
  let w := l.width (2 * id)
  ByteArray.mk (trimMchg w a).toArray ++ ByteArray.mk (trimMchg w b).toArray ++ l.header id

abbrev Live := List (Nat × Digest)

-- Keep larger heap indices first. Duplicate draws must agree.
def insert (i : Nat) (d : Digest) : Live → Option Live
  | [] => some [(i,d)]
  | (j,e) :: xs =>
    if i > j then some ((i,d) :: (j,e) :: xs)
    else if i = j then if d == e then some ((j,e) :: xs) else none
    else ((j,e) :: ·) <$> insert i d xs

def sibling (w j : Nat) (xs : Live) (buf : ByteArray) (k : Nat) :
    Option (Digest × Live × Nat) := do
  if let (u,h) :: rest := xs then
    if u = j then return (h,rest,k)
  guard (k + w ≤ buf.size)
  let d : Digest := Vector.ofFn fun i =>
    if i.val < 24 then buf[k+i.val]!
    else if i.val < 56-w then 0 else buf[k+i.val-(32-w)]!
  return (d,xs,k+w)

-- Return the cursor immediately after the final sibling.
def ascend (l : Layer) (root : Digest) (buf : ByteArray) :
    Nat → Live → Nat → OProg (Option Nat)
  | _, [], _ => .ret none
  | 0, _, _ => .ret none
  | n+1, (i,d) :: xs, k =>
    if i = 1 then .ret (if xs.isEmpty && d == root then some k else none)
    else
      let even := i % 2 == 0
      match sibling (l.width i) (if even then i+1 else i-1) xs buf k with
      | none => .ret none
      | some (s,rest,k') =>
        .query (if even then l.pair (i/2) d s else l.pair (i/2) s d) fun h =>
          match insert (i/2) h rest with
          | none => .ret none
          | some ys => ascend l root buf n ys k'

def hashRows (l : Layer) (root : Digest) (buf : ByteArray) (k : Nat) :
    List (Nat × ByteArray) → Live → OProg (Option Nat)
  | [], xs => l.ascend root buf (l.draws*l.height+1) xs k
  | (p,row) :: rows, xs =>
    if p < l.count ∧ row.size = 256 then
      .query (row ++ l.header (l.leaf p)) fun d =>
        match insert (l.leaf p) d xs with
        | some ys => hashRows l root buf k rows ys
        | none => .ret none
    else .ret none

def check (l : Layer) (root : Digest) (rows : List (Nat × ByteArray))
    (buf : ByteArray) (k : Nat) : OProg (Option Nat) :=
  if rows.length = l.draws ∧ k ≤ buf.size then l.hashRows root buf k rows [] else .ret none
end Layer
end Packed674

namespace Packed674.Layer
open RecursionFast

theorem ascend_bound (l : Layer) (root : Digest) (buf : ByteArray)
    (H : ByteArray → Digest) (n : Nat) (xs : Live) (k : Nat) :
    ((l.ascend root buf n xs k).queries H).length ≤ n := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [ascend, OProg.queries]
  | succ n ih =>
    match xs with
    | [] => simp [ascend, OProg.queries]
    | (i,d) :: rest =>
      rw [ascend]
      split
      · simp [OProg.queries]
      · dsimp only
        split
        · simp [OProg.queries]
        · rw [OProg.queries, List.length_cons]
          apply Nat.succ_le_succ
          split
          · simp [OProg.queries]
          · apply ih

theorem hashRows_bound (l : Layer) (root : Digest) (buf : ByteArray)
    (H : ByteArray → Digest) (k : Nat) (rows : List (Nat × ByteArray)) (xs : Live) :
    ((l.hashRows root buf k rows xs).queries H).length ≤ rows.length + (l.draws*l.height+1) := by
  induction rows generalizing xs with
  | nil => simpa [hashRows] using ascend_bound l root buf H (l.draws*l.height+1) xs k
  | cons row rest ih =>
    obtain ⟨p,row⟩ := row
    rw [hashRows, List.length_cons, Nat.succ_add]
    split
    · rw [OProg.queries, List.length_cons]
      apply Nat.succ_le_succ
      split
      · apply ih
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem check_bound (l : Layer) (root : Digest) (buf : ByteArray)
    (H : ByteArray → Digest) (k : Nat) (rows : List (Nat × ByteArray)) :
    ((l.check root rows buf k).queries H).length ≤ l.draws * (l.height+1) + 1 := by
  unfold check
  split
  · next h =>
      have hb := hashRows_bound l root buf H k rows []
      rw [h.1] at hb
      rw [Nat.mul_add, Nat.mul_one]
      omega
  · simp [OProg.queries]
end Packed674.Layer
