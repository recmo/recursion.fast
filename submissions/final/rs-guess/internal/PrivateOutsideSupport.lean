import PrivateOutsidePaths
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3}

def atBytes (pi : Proof) (p : Nat) : Digest :=
  Vector.ofFn fun i => (pi.extract p (p+32))[i.val]!

def one (L : Log) (l : Layer) (root : Digest) (p : Nat) :=
  path l L p root ++ ((L.find? fun e => e.1 = l.domainQuery p).map Prod.snd).toList

def layer (L : Log) (pi : Proof) (k : Fin 3) :=
  let r := atBytes pi (JointInput.rootOffset k)
  r :: (List.range (JointPrice.points k)).flatMap (one L (tree k) r)

def replay (L : Log) (c : Digest) (pi : Proof) :=
  (List.range 274).filterMap (fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL L)

def tailAnswer (L : Log) :=
  ((L.reverse.find? fun e => decide (e.1.size ≤ 2^20)).map Prod.snd).toList

def support (L : Log) (c : Digest) (pi : Proof) :=
  atBytes pi PolyLog.tokenAt :: (tailAnswer L ++ replay L c pi ++ (List.finRange 3).flatMap (layer L pi))

def short (L : Log) (c : Digest) (pi : Proof) := L.filter (keep (support L c pi))

theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound a
    omega

theorem support_bound (L : Log) (c : Digest) (pi : Proof) :
    (support L c pi).length ≤ 2^32 := by
  have one_bound (l : Layer) (r : Digest) (p : Nat) : (one L l r p).length ≤ 33 := by
    unfold one path
    rw [List.length_append]
    change _ ≤ 32 + 1
    apply Nat.add_le_add
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · cases Option.map _ _ <;> simp
  have layer_bound (k : Fin 3) : (layer L pi k).length ≤ 2^30 := by
    have cap : JointPrice.points k ≤ 2^24 := by fin_cases k <;> decide
    unfold layer
    dsimp only [List.length_cons]
    have h := flat_bound (List.range (JointPrice.points k)) _ 33
      (one_bound (tree k) (atBytes pi (JointInput.rootOffset k)))
    rw [List.length_range] at h
    omega
  have h := flat_bound (List.finRange 3) _ _ layer_bound
  rw [List.length_finRange] at h
  have a : (tailAnswer L).length ≤ 1 := by unfold tailAnswer; cases Option.map _ _ <;> simp
  have b : (replay L c pi).length ≤ 274 := by
    unfold replay
    exact (List.length_filterMap_le _ _).trans (by simp)
  simp only [support,List.length_cons,List.length_append]
  omega

end Packed674.Columns14.Outside
