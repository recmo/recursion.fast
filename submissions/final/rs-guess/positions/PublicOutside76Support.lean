import PublicRoot76
import PublicStage76
import Seed76
section ScopePrivateOutsidePaths
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {L R : Log} {l : Layer} {root : Digest} {p s d : Nat} {f : ByteArray × Digest → Bool}

def keep (D : List Digest) (e : ByteArray × Digest) := decide (e.2 ∈ D ∧ e.1.size ≤ 2^20)

theorem filtered_find {g : ByteArray × Digest → Bool}
    (h : ∀ e, L.find? f = some e → g e = true) :
    (L.filter g).find? f = L.find? f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x = true
    · have gx := h x (by simp [hx])
      simp [gx,hx]
    · have eq := ih (fun e he => h e (by simpa [hx] using he))
      by_cases gx : g x = true <;> simp [hx,gx,eq]

def step (l : Layer) (L : Log) (p : Nat) (root : Digest) (s d : Nat) :=
  (l.public_prefixWalk L p root s d).bind fun t => l.public_firstKey L (_root_.Trial.Entry.Opening.leaf l p / 2^s) t

def path (l : Layer) (L : Log) (p : Nat) (root : Digest) :=
  (List.range 32).filterMap fun s => (step l L p root s ((_root_.Trial.Entry.Opening.leaf l p).log2 - s)).map Prod.snd

theorem walk_append {t : Digest} (h : l.public_prefixWalk L p root s d = some t) :
    l.public_prefixWalk (L ++ R) p root s d = some t := by
  induction d generalizing s t with
  | zero => exact h
  | succ d ih =>
    rw [public_prefixWalk] at h ⊢
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih ha]
    simp only [bind,pure,Option.bind,public_firstKey,List.find?_append] at he ⊢
    rw [he]
    exact h

theorem step_filter {D : List Digest} {t : Digest}
    (sub : path l (L ++ R) p root ⊆ D)
    (bound : s < 32) (dep : s + d = (_root_.Trial.Entry.Opening.leaf l p).log2)
    (h : l.public_prefixWalk L p root s d = some t) :
    l.public_firstKey (L.filter (keep D)) (_root_.Trial.Entry.Opening.leaf l p / 2^s) t =
    l.public_firstKey L (_root_.Trial.Entry.Opening.leaf l p / 2^s) t := by
  apply filtered_find
  intro e he
  refine decide_eq_true ⟨sub (List.mem_filterMap.mpr ⟨s,List.mem_range.mpr bound,?_⟩),?_⟩
  · have eq : (_root_.Trial.Entry.Opening.leaf l p).log2 - s = d := by omega
    simp [step,eq,walk_append (R := R) h,public_firstKey,List.find?_append,he]
  · have key := List.find?_some he
    simp only [public_keyMatch,decide_eq_true_eq] at key
    have sz := key.1
    rw [sz]
    split <;> cases l <;> decide

theorem walk_filter {D : List Digest} (sub : path l (L ++ R) p root ⊆ D)
    (bound : (_root_.Trial.Entry.Opening.leaf l p).log2 < 32) (dep : s + d = (_root_.Trial.Entry.Opening.leaf l p).log2) :
    l.public_prefixWalk (L.filter (keep D)) p root s d = l.public_prefixWalk L p root s d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [public_prefixWalk,public_prefixWalk,ih (s := s+1) (by omega)]
    cases h : l.public_prefixWalk L p root (s+1) d with
    | none => rfl
    | some t =>
      simp only [bind,Option.bind]
      rw [step_filter sub (by omega) (by omega) h]

theorem row_filter {D : List Digest} (sub : path l (L ++ R) p root ⊆ D)
    (bound : (_root_.Trial.Entry.Opening.leaf l p).log2 < 32) :
    l.public_prefixRow (L.filter (keep D)) root p = l.public_prefixRow L root p := by
  unfold public_prefixRow
  rw [walk_filter sub bound (Nat.zero_add _)]
  cases h : l.public_prefixWalk L p root 0 (_root_.Trial.Entry.Opening.leaf l p).log2 with
  | none => rfl
  | some t =>
    have eq := step_filter sub (by decide) (Nat.zero_add _) h
    simp only [pow_zero,Nat.div_one] at eq
    simp [eq]

end Packed674.Columns14.PublicOutside
end ScopePrivateOutsidePaths

section ScopePrivateOutsideSupport
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3}

def atBytes (pi : Proof) (p : Nat) : Digest :=
  Vector.ofFn fun i => (pi.extract p (p+32))[i.val]!

def one (L : Log) (l : Layer) (root : Digest) (p : Nat) :=
  path l L p root ++ ((L.find? fun e => e.1 = l.domainQuery p).map Prod.snd).toList

def layer (L : Log) (pi : Proof) (k : Fin 3) :=
  let r := atBytes pi (PublicInput.rootOffset k)
  r :: (List.range (Opening76Domain.domainSize k)).flatMap (one L (tree k) r)

open _root_.Trial.Entry Lvm6.Inner4Ary
def traceD (L : Log) : Nat → Nat → List Digest
  | 0, _ => []
  | n+1,x =>
    match firstAnswer L (_root_.Trial.bytes 32 x) with
    | none => []
    | some d => d :: traceD L n (_root_.Trial.number ⟨d.toArray⟩)

def traceInit (L : Log) (c : Digest) (pi : Proof) : List Digest :=
  let w := pi.extract (pi.size-59) pi.size
  let p := _root_.Trial.unpack 20 20 (_root_.Trial.number w)
  traceD L 6 p.1 ++ traceD L 3 p.2 ++
    (firstAnswer L ⟨q0Inner4.toArray⟩).toList ++
    ((recoverPrefix true c pi L).map PrefixData.state).toList

theorem trace_bound (L : Log) (c : Digest) (pi : Proof) : (traceInit L c pi).length ≤ 11 := by
  have tr (n x : Nat) : (traceD L n x).length ≤ n := by
    induction n generalizing x with
    | zero => exact le_rfl
    | succ n ih =>
      rw [traceD]
      split
      · simp
      · exact Nat.succ_le_succ (ih _)
  have one (o : Option Digest) : o.toList.length ≤ 1 := by cases o <;> simp
  unfold traceInit
  dsimp only
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (tr 6 _) (tr 3 _)) (one _)) (one _)

def replay (L : Log) (c : Digest) (pi : Proof) :=
  traceInit L c pi ++ (List.range 277).filterMap (fmAns (PublicChain.target (v)) zeroDL L)

def tailAnswer (L : Log) :=
  ((L.reverse.find? fun e => decide (e.1.size ≤ 2^20)).map Prod.snd).toList

def support (L : Log) (c : Digest) (pi : Proof) :=
  atBytes pi PublicPolyLog.tokenAt :: (tailAnswer L ++ replay v L c pi ++ (List.finRange 3).flatMap (layer L pi))

def short (L : Log) (c : Digest) (pi : Proof) := L.filter (keep (support v L c pi))

theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound a
    omega

theorem support_bound (L : Log) (c : Digest) (pi : Proof) :
    (support v L c pi).length ≤ 2^32 := by
  have one_bound (l : Layer) (r : Digest) (p : Nat) : (one L l r p).length ≤ 33 := by
    unfold one path
    rw [List.length_append]
    change _ ≤ 32 + 1
    apply Nat.add_le_add
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · cases Option.map _ _ <;> simp
  have layer_bound (k : Fin 3) : (layer L pi k).length ≤ 2^30 := by
    have cap : Opening76Domain.domainSize k ≤ 2^24 := by fin_cases k <;> decide
    unfold layer
    dsimp only [List.length_cons]
    have h := flat_bound (List.range (Opening76Domain.domainSize k)) _ 33
      (one_bound (tree k) (atBytes pi (PublicInput.rootOffset k)))
    rw [List.length_range] at h
    omega
  have h := flat_bound (List.finRange 3) _ _ layer_bound
  rw [List.length_finRange] at h
  have a : (tailAnswer L).length ≤ 1 := by unfold tailAnswer; cases Option.map _ _ <;> simp
  have b : (replay v L c pi).length ≤ 288 := by
    rw [replay,List.length_append]
    refine Nat.add_le_add (trace_bound L c pi) (show _ ≤ 277 from ?_)
    exact (List.length_filterMap_le _ _).trans (by simp)
  simp only [support,List.length_cons,List.length_append]
  omega

end Packed674.Columns14.PublicOutside
end ScopePrivateOutsideSupport
