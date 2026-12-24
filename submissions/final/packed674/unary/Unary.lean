import PackedInner
import RecursionFast.Library.Trace

/- Reference relation for a single Pure4 merge at the *same* statement.
   The witness is private. A signature on a hidden trace cannot by itself
   justify changing from a two-child relation to a unary relation. -/
namespace Packed674.Unary
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
open Lvm6.Inner4Ary.Whir4Ext Packed674.Machine
set_option maxRecDepth 8000

/-- The proof, including four-ary Merkle siblings, follows from the stream. -/
def recover (tr : Trace) : Proof := reassemble4 planPure4_t7 tr

/-- Private columns are just the Pure4 proof and its oracle answers, in order.
    They occupy 31,038 u32 cells before circuit auxiliaries. -/
def encode (π : Proof) (answers : List Digest) : List Word :=
  packFast π.data.toList ++ answers.flatMap fun a => packFast a.toList

def decode (ws : List Word) : Option (Proof × List Digest) := do
  let (bytes, rest) ← (readBytes 95800).run ws
  let (answers, tail) ← (readList readDigest 886).run rest
  if tail.isEmpty then some (⟨bytes.toArray⟩, answers) else none

theorem roundtrip (π : Proof) (answers : List Digest)
    (size : π.size = 95800) (count : answers.length = 886) :
    decode (encode π answers) = some (π, answers) := by
  have n : π.data.toList.length = 95800 := by simpa using size
  have read := readBytes_packBytes π.data.toList
    (answers.flatMap fun a => packBytes a.toList)
  rw [n] at read
  have digs := readList_digests answers []
  rw [count, List.append_nil] at digs
  simp [decode, encode, packFast_eq, read, digs]

/-- Rebuild the private query wires from the preceding answers. Stop before
    the final continuation. A separate runSeq check enforces exact consumption
    and the full Pure4 verdict, including all static circuit guards. -/
def derive (next : Unit → OProg Bool) : List Digest → Option Trace
  | [] => some []
  | a :: rest => match next () with
    | .ret _ => none
    | .query q k => ((q,a) :: ·) <$> derive (fun _ => k a) rest

theorem derive_exact (next : Unit → OProg Bool) (tr : Trace)
    (ok : (next ()).runSeq tr = some true) :
    derive next (tr.map Prod.snd) = some tr := by
  induction tr generalizing next with
  | nil => rfl
  | cons e tr ih =>
    obtain ⟨q,a⟩ := e
    cases hn : next () with
    | ret _ => simp [hn, OProg.runSeq] at ok
    | query q' k =>
      simp only [hn, OProg.runSeq, Option.ite_none_right_eq_some] at ok
      obtain ⟨rfl, h⟩ := ok
      simp only [List.map_cons, derive, hn, ih (fun _ => k a) h]
      rfl

def inner (vk c : Digest) (π : Proof) :=
  VInner4Fast (guardGate4 FInner4Concrete) vk c π

def unpack (vk c : Digest) (ws : List Word) : Option (Proof × Trace) := do
  let (π, answers) ← decode ws
  let tr ← derive (fun _ => inner vk c π) answers
  return (π, tr)

theorem unpack_exact (vk c : Digest) (π : Proof) (tr : Trace)
    (size : π.size = 95800) (count : tr.length = 886)
    (ok : (inner vk c π).runSeq tr = some true) :
    unpack vk c (encode π (tr.map Prod.snd)) = some (π, tr) := by
  simp only [unpack, roundtrip π _ size (by simpa using count : (tr.map Prod.snd).length = 886),
    Option.bind_eq_bind, Option.bind_some, derive_exact (fun _ => inner vk c π) tr ok]
  rfl

def accepts (vk c : Digest) (π : Proof) (tr : Trace) : Bool :=
  if tr.length != 886 then false else
  isS π && !Lvm6.Cert.isB π && decide (π.size = 95800) &&
    decide (Lvm.u64At π 8 = 2) && decide ((inner vk c π).runSeq tr = some true)

/-- Executable reference for the oracle-consistency condition. The eventual
    succinct verifier must establish this without transmitting the stream. -/
def authenticate : Trace → OProg Bool
  | [] => .ret true
  | (q,a) :: rest => .query q fun b => if b = a then authenticate rest else .ret false

theorem authenticated {L : Log} (tr : Trace)
    (h : (authenticate tr).runLog L = some true) : ∀ e ∈ tr, e ∈ L := by
  induction tr with
  | nil => simp
  | cons e tr ih =>
    obtain ⟨q,a⟩ := e
    simp only [authenticate, OProg.runLog] at h
    cases he : L.find? (fun e => decide (e.1 = q)) with
    | none => simp [he] at h
    | some x =>
      have hx := List.mem_of_find?_eq_some he
      have hq : x.1 = q := by simpa using List.find?_some he
      by_cases ha : x.2 = a
      · simp only [he, Option.bind_some, ite_eq_left ha] at h
        exact List.cons_subset.mpr ⟨by simpa [← hq, ← ha] using hx, ih h⟩
      · simp [he, ha, OProg.runLog] at h

/-- Deterministic part of extraction, using the existing machine extractor
    for the original two children. Both layers must use the same oracle log. -/
theorem extract (terminal : XIR) {vk c : Digest} {L : Log} {π : Proof} {tr : Trace}
    (cap : L.length ≤ logCap) (good : ¬ FullBad L) (budget : μI_inner4 L < 1)
    (functional : L.Functional) (bound : (authenticate tr).runLog L = some true)
    (ok : accepts vk c π tr = true) :
    ∃ w, extractor terminal (accV succinct) c π L = some w ∧
      Rel (accV succinct vk) c w := by
  unfold accepts at ok
  split at ok
  · contradiction
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
  exact inner4_branch_extract terminal cap good budget ok.1.1.1.1 ok.1.1.1.2
    (OProg.runLog_of_runSeq functional (inner vk c π) tr ok.2 (authenticated tr bound))

/-- Reference computation on the private input, not a public proof format. -/
def check (vk c : Digest) (ws : List Word) : OProg Bool :=
  match unpack vk c ws with
  | none => .ret false
  | some (π,tr) => if accepts vk c π tr then authenticate tr else .ret false

theorem authenticate_self (tr : Trace) :
    (authenticate tr).runSeq tr = some true := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    obtain ⟨q,a⟩ := e
    simp [authenticate, OProg.runSeq, ih]

/-- Every accepting mode-2 execution gives a witness for this reference
    computation. The private tape never contains a second signed proof. -/
theorem check_complete {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : accepts vk c π tr = true) :
    (check vk c (encode π (tr.map Prod.snd))).runSeq tr = some true := by
  have details := ok
  unfold accepts at details
  split at details
  · contradiction
  next count =>
    have n : tr.length = 886 := by simpa using count
    simp only [Bool.and_eq_true, decide_eq_true_eq] at details
    rw [check, unpack_exact vk c π tr details.1.1.2 n details.2]
    simpa [ok] using authenticate_self tr

/-- Exact obligation for using the Pure4 log extractor. Log order and duplicate
    reads do not matter, provided answers are consistent. -/
theorem authenticate_iff {L : Log} (hf : L.Functional) (tr : Trace) :
    (authenticate tr).runLog L = some true ↔ ∀ e ∈ tr, e ∈ L :=
  ⟨authenticated tr, OProg.runLog_of_runSeq hf _ tr (authenticate_self tr)⟩

/-- Even with an accepted signed proof in hand, a separate functional log
    need not contain its first query. This is a statement about replay,
    not a claim that every possible wrapper is unsound. -/
theorem signed_replay_gap {S : Submission} {vk c : Digest} {p : Signed}
    (ok : S.acc vk c p = true) (nonempty : p.tr ≠ []) :
    SigOk vk (traceDigest p.tr) p.σ = true ∧
    (S.V vk c p.π).runSeq p.tr = some true ∧
    ∃ L : Log, L.Functional ∧ (authenticate p.tr).runLog L = none := by
  simp only [Submission.acc, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.2, ok.2, [], by simp [Log.Functional], ?_⟩
  cases h : p.tr with
  | nil => exact False.elim (nonempty h)
  | cons e _ => cases e; rfl

/-- The same signed proof can be used directly when the statement advances
    by one node. No lookup of either child's trace in the new log is needed. -/
theorem signed_next_node {S : Submission} {vk c d : Digest} {p q : Signed}
    (left : S.acc vk c p = true) (right : S.acc vk d q = true) :
    Rel (S.acc vk) (nodeStmt c d) (.node c d p q) :=
  ⟨rfl, left, right⟩

theorem authenticate_queries (H : ByteArray → Digest) (tr : Trace) :
    ((authenticate tr).queries H).length ≤ tr.length := by
  induction tr with
  | nil => simp [authenticate, OProg.queries]
  | cons e tr ih =>
    obtain ⟨q,a⟩ := e
    by_cases h : H q = a <;> simp [authenticate, OProg.queries, h, ih]

theorem check_queries (H : ByteArray → Digest) (vk c : Digest) (ws : List Word) :
    ((check vk c ws).queries H).length ≤ 886 := by
  unfold check
  split
  · simp [OProg.queries]
  next π tr _ =>
    split
    next valid =>
      have n : tr.length = 886 := by
        by_contra h
        simp [accepts,h] at valid
      exact (authenticate_queries H tr).trans n.le
    · simp [OProg.queries]

theorem check_extract (terminal : XIR) {vk c : Digest} {L : Log} {ws : List Word}
    (cap : L.length ≤ logCap) (good : ¬ FullBad L) (budget : μI_inner4 L < 1)
    (functional : L.Functional) (ok : (check vk c ws).runLog L = some true) :
    ∃ π tr w, unpack vk c ws = some (π,tr) ∧
      extractor terminal (accV succinct) c π L = some w ∧ Rel (accV succinct vk) c w := by
  unfold check at ok
  split at ok
  · simp [OProg.runLog] at ok
  next π tr eq =>
    split at ok
    next valid =>
      obtain ⟨w, hw⟩ := extract terminal cap good budget functional ok valid
      exact ⟨π,tr,w,eq,hw⟩
    · simp [OProg.runLog] at ok

end Packed674.Unary
