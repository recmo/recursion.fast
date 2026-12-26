import RecursionFast.Contract.Security

/-! Compact terminal leaf queries. The permutation exchanges the two encodings
only when the deleted suffix really is zero. It is defined on *all* oracle
inputs, including queries chosen by an arbitrary adversary. -/
namespace CompactL0
open RecursionFast
open scoped NNReal
set_option autoImplicit false

def zeros (n : Nat) : ByteArray := ⟨Array.replicate (256 - n) 0⟩

def expand (n : Nat) (q : ByteArray) :=
  q.extract 0 n ++ zeros n ++ q.extract n (n + 5)

def shorten (n : Nat) (q : ByteArray) :=
  q.extract 0 n ++ q.extract 256 261

-- A first-layer leaf has tag 0xe3 and a 24-bit heap index.
def eligible (n : Nat) (q : ByteArray) : Prop :=
  q.size = n + 5 ∧ q[n]? = some 0xe3 ∧ q[n+4]? = some 0

instance (n : Nat) (q : ByteArray) : Decidable (eligible n q) := by
  unfold eligible
  infer_instance

variable {n : Nat} {x h : ByteArray}

theorem expand_row (hx : x.size = n) (hh : h.size = 5) :
    expand n (x ++ h) = x ++ zeros n ++ h := by
  unfold expand
  rw [ByteArray.extract_append_eq_left hx.symm,
      ByteArray.extract_append_eq_right hx.symm (by omega)]

theorem full_size (hn : n < 256) (hx : x.size = n) : (x ++ zeros n).size = 256 := by
  simp [zeros, ByteArray.size, show x.data.size = n from hx]
  omega

theorem shorten_row (hn : n < 256) (hx : x.size = n) (hh : h.size = 5) :
    shorten n (x ++ zeros n ++ h) = x ++ h := by
  have hs := full_size hn hx
  unfold shorten
  rw [ByteArray.extract_append_eq_right hs.symm (by omega), ByteArray.append_assoc,
      ByteArray.extract_append_eq_left hx.symm]

theorem split_short (q : ByteArray) (hq : q.size = n + 5) :
    ∃ x h : ByteArray, x.size = n ∧ h.size = 5 ∧ q = x ++ h := by
  refine ⟨q.extract 0 n, q.extract n q.size, ?_, ?_, ?_⟩
  · rw [ByteArray.size_extract]; omega
  · rw [ByteArray.size_extract]; omega
  · rw [ByteArray.extract_append_extract, Nat.min_eq_left (by omega),
        Nat.max_eq_right (by omega), ByteArray.extract_zero_size]

def swap (n : Nat) (q : ByteArray) : ByteArray :=
  if eligible n q then expand n q
  else if eligible n (shorten n q) ∧ expand n (shorten n q) = q then shorten n q
  else q

theorem swap_expand (hn : n < 256) {q : ByteArray} (hq : eligible n q) :
    swap n (expand n q) = q := by
  obtain ⟨x,h,hx,hh,rfl⟩ := split_short q hq.1
  have big : ¬eligible n (x ++ zeros n ++ h) := by
    intro he
    have sz := he.1
    rw [ByteArray.size_append, full_size hn hx, hh] at sz
    omega
  rw [expand_row hx hh, swap, ite_eq_right big, shorten_row hn hx hh, ite_eq_left ⟨hq, expand_row hx hh⟩]

theorem involution (hn : n < 256) : Function.Involutive (swap n) := by
  intro q
  by_cases a : eligible n q
  · exact (congrArg (swap n) (ite_eq_left a : swap n q = expand n q)).trans (swap_expand hn a)
  by_cases b : eligible n (shorten n q) ∧ expand n (shorten n q) = q
  · have eq : swap n q = shorten n q := by rw [swap, ite_eq_right a, ite_eq_left b]
    rw [eq, swap, ite_eq_left b.1, b.2]
  · have fix : swap n q = q := by rw [swap, ite_eq_right a, ite_eq_right b]
    rw [fix, fix]

theorem expand_size (hn : n < 256) {q : ByteArray} (hq : eligible n q) :
    (expand n q).size = 261 := by
  obtain ⟨x,h,hx,hh,rfl⟩ := split_short q hq.1
  rw [expand_row hx hh, ByteArray.size_append, full_size hn hx, hh]

theorem unchanged (hn : n < 256) (q : ByteArray) (hs : q.size ≠ n + 5)
    (hl : q.size ≠ 261) : swap n q = q := by
  unfold swap
  split
  · next h => exact (hs h.1).elim
  split
  · next h => exact (hl (h.2 ▸ expand_size hn h.1)).elim
  rfl

theorem query_cap (hn : n < 256) (q : ByteArray) :
    (swap n q).size ≤ queryCap ↔ q.size ≤ queryCap := by
  unfold swap
  split
  · next h =>
      rw [expand_size hn h]
      have := h.1
      unfold queryCap
      omega
  split
  · next h =>
      have sz := expand_size hn h.1
      rw [h.2] at sz
      rw [h.1.1, sz]
      unfold queryCap
      omega
  rfl

theorem compact_query (hn : n < 256) (hx : x.size = n) (hh : h.size = 5)
    (tag : eligible n (x ++ h)) :
    swap n (x ++ zeros n ++ h) = x ++ h := by
  rw [← expand_row hx hh, swap_expand hn tag]

theorem permutations (keyBytes queryBytes : Nat) (hk : keyBytes = 32)
    (hq : queryBytes = 181 ∨ queryBytes = 197) :
    (keyBytes + queryBytes) / 136 + 1 = 2 ∧ (keyBytes + 261) / 136 + 1 = 3 := by
  omega

variable {α β : Type}

def program (n : Nat) : OProg α → OProg α
  | .ret a => .ret a
  | .query q k => .query (swap n q) fun d => program n (k d)

def entry (n : Nat) (e : ByteArray × Digest) := (swap n e.1, e.2)
def trace (n : Nat) (L : Log) : Log := L.map (entry n)

theorem twice (hn : n < 256) (p : OProg α) : program n (program n p) = p := by
  induction p with
  | ret => rfl
  | query q k ih => simp only [program, involution hn q, ih]

theorem bind (n : Nat) (p : OProg α) (k : α → OProg β) :
    program n (p.bind k) = (program n p).bind (fun a => program n (k a)) := by
  induction p with
  | ret => rfl
  | query q f ih => simp only [program, OProg.bind, ih]

theorem count (n : Nat) (p : OProg α) (H : ByteArray → Digest) :
    ((program n p).queries H).length = (p.queries (H ∘ swap n)).length := by
  induction p with
  | ret => rfl
  | query q k ih => simp only [program, OProg.queries, List.length_cons, Function.comp_apply, ih]

theorem replay (hn : n < 256) (p : OProg α) (tr : Trace) :
    (program n p).runSeq (trace n tr) = p.runSeq tr := by
  induction p generalizing tr with
  | ret a => cases tr <;> rfl
  | query q k ih =>
    cases tr with
    | nil => rfl
    | cons e tr =>
      rcases e with ⟨r,d⟩
      change (program n (.query q k)).runSeq ((swap n r,d) :: trace n tr) = _
      simp only [program, OProg.runSeq, (involution hn).injective.eq_iff, ih]

theorem lookup (hn : n < 256) (L : Log) (q : ByteArray) :
    ((trace n L).find? fun e => e.1 = swap n q) =
      (L.find? fun e => e.1 = q).map (entry n) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change ((entry n e :: trace n L).find? _) = _
    simp only [List.find?_cons, entry, (involution hn).injective.eq_iff]
    split <;> simp_all [entry]

theorem readLog (hn : n < 256) (p : OProg α) (L : Log) :
    (program n p).runLog (trace n L) = p.runLog L := by
  induction p with
  | ret => rfl
  | query q k ih =>
    rw [program, OProg.runLog, lookup hn, OProg.runLog]
    cases L.find? (fun e => e.1 = q) <;> simp [entry, ih]

theorem probability (hn : n < 256) (p : OProg α) (B : α → Log → Prop) (L : Log) :
    prob B (program n p) (trace n L) = prob (fun a l => B a (trace n l)) p L := by
  induction p generalizing L with
  | ret => simp only [program, prob]
  | query q k ih =>
    rw [program, prob, lookup hn, prob]
    cases L.find? (fun e => e.1 = q) with
    | some e => exact ih e.2 L
    | none =>
      simp only [Option.map_none]
      apply congrArg (fun x : ℝ≥0 => (2^256 : ℝ≥0)⁻¹ * x)
      apply congrArg (fun f : Digest → ℝ≥0 => ∑ a, f a)
      funext a
      have h := ih a (L ++ [(q,a)])
      simpa only [trace, List.map_append, List.map_cons, List.map_nil, entry] using h

theorem restore (hn : n < 256) (L : Log) : trace n (trace n L) = L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change entry n (entry n e) :: trace n (trace n L) = _
    rw [ih]
    simp only [entry, involution hn e.1]

variable {R : Digest → Wit → Prop} {V : Digest → Proof → OProg Bool}
  {E : Digest → Proof → Log → Option Wit} {P : Digest → Wit → OProg Proof}
  {ε δ : ℝ≥0} {qV : Nat}

theorem complete (hn : n < 256) (hc : CompleteWithError R P V δ) :
    CompleteWithError R (fun c w => program n (P c w)) (fun c π => program n (V c π)) δ := by
  intro c w h
  rw [← bind]
  exact (probability hn _ (fun b _ => b = false) []).le.trans (hc c w h)

-- This transports a verifier theorem for a fixed relation. A recursive
-- submission must additionally establish its own signed-child relation.
theorem secure (hn : n < 256) (hs : KS R V E ε qV) :
    KS R (fun c π => program n (V c π)) (fun c π L => E c π (trace n L)) ε qV := by
  constructor
  · intro H c π
    rw [count]
    exact hs.1 _ _ _
  intro A Q hA hQ
  have bound := hs.2 (program n A) Q (fun H => by rw [count]; exact hA _) hQ
  let B := fun (x : Digest × Proof) (L : Log) =>
    (program n (V x.1 x.2)).runLog L = some true ∧
      ¬ ∃ w, E x.1 x.2 (trace n L) = some w ∧ R x.1 w
  have eq := probability hn
    ((program n A).bind fun x => (V x.1 x.2).bind fun _ => .ret x) B []
  simp only [bind, twice hn, B, readLog hn, restore hn, program] at eq
  exact eq.le.trans bound

end CompactL0
