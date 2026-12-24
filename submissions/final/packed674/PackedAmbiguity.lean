import PackedPaths

namespace Packed674.Layer
open RecursionFast Lvm.Bip

-- Two competing paths need only agree up to the bits retained by
-- their parent. A collision witness records the exact node and queries.
def Clash (l : Layer) (L : Log) (i : Nat) : Prop :=
  ∃ q q' a b, (q,a) ∈ L ∧ (q',b) ∈ L ∧ q ≠ q' ∧
    trimMchg (l.width i) a = trimMchg (l.width i) b ∧
    ((∃ x y x' y', q = l.pair i x y ∧ q' = l.pair i x' y') ∨
     (∃ r r' : ByteArray, q = r ++ l.header i ∧ q' = r' ++ l.header i ∧
       r.size = 256 ∧ r'.size = 256))

theorem pair_inj (l : Layer) (i : Nat) (a b c d : Digest)
    (he : l.pair i a b = l.pair i c d) :
    trimMchg (l.width (2*i)) a = trimMchg (l.width (2*i)) c ∧
    trimMchg (l.width (2*i)) b = trimMchg (l.width (2*i)) d := by
  have eq := congrArg (fun q => q.data.toList) he
  simp only [pair,ByteArray.data_append,Array.toList_append,List.append_cancel_right_eq] at eq
  have aux (x y z w : Digest) (h : x.toArray.toList ++ y.toArray.toList =
      z.toArray.toList ++ w.toArray.toList) : x = z ∧ y = w := by
    have e := congrArg (List.take 32) h
    have hf (a b : Digest) : (a.toArray.toList ++ b.toArray.toList).take 32 = a.toArray.toList := by
      have ha : a.toArray.toList.length = 32 := by simp
      simpa only [ha] using List.take_left (l₁ := a.toArray.toList) (l₂ := b.toArray.toList)
    rw [hf,hf] at e
    rw [e,List.append_cancel_left_eq] at h
    exact ⟨by cases x; cases z; simp_all,by cases y; cases w; simp_all⟩
  exact aux _ _ _ _ eq

theorem sibling_width (l : Layer) {i : Nat} (hi : 0 < i) :
    l.width (2*i+1) = l.width (2*i) := by
  have same : Nat.log2 (2*i+1) = Nat.log2 (2*i) := by
    have hb := (Nat.log2_eq_iff (n := 2*i) (by omega)).mp rfl
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ] at hb ⊢
    constructor <;> omega
  simp only [width,same]

theorem Linked.positive {l : Layer} {L : Log} {root d : Digest} {i : Nat}
    (h : Linked l root L i d) : 0 < i := by
  induction h <;> omega

theorem linked_unique {l : Layer} {L : Log} {root d e : Digest} {i : Nat}
    (h : Linked l root L i d) (g : Linked l root L i e)
    (hc : ∀ j, 0 < j → j < i → ¬ Clash l L j) :
    trimMchg (l.width i) d = trimMchg (l.width i) e := by
  induction h generalizing e with
  | top =>
    generalize he : 1 = k at g
    cases g with
    | top => rfl
    | left _ _ => omega
    | right _ h => have := h.positive; omega
  | @left i a b d hd pp ih =>
    have hp := pp.positive
    generalize he : 2*i = k at g
    cases g with
    | top => omega
    | @left j c f parent he' gp =>
      have : j = i := by omega
      subst j
      have eq := ih gp (fun j hj hji => hc j hj (by omega))
      refine (pair_inj l i a b e f ?_).1
      by_contra hn
      exact hc i hp (by omega) ⟨_,_,_,_,hd,he',hn,eq,.inl ⟨_,_,_,_,rfl,rfl⟩⟩
    | right _ _ => omega
  | @right i a b d hd pp ih =>
    have hp := pp.positive
    generalize he : 2*i+1 = k at g
    cases g with
    | top => omega
    | left _ _ => omega
    | @right j c f parent he' gp =>
      have : j = i := by omega
      subst j
      have eq := ih gp (fun j hj hji => hc j hj (by omega))
      rw [sibling_width l hp]
      refine (pair_inj l i a b c e ?_).2
      by_contra hn
      exact hc i hp (by omega) ⟨_,_,_,_,hd,he',hn,eq,.inl ⟨_,_,_,_,rfl,rfl⟩⟩

theorem opening_unique {l : Layer} {L : Log} {root : Digest} {p : Nat} {r s : ByteArray}
    (a : Opened l root L p r) (b : Opened l root L p s)
    (hc : ∀ j, 0 < j → j ≤ l.leaf p → ¬ Clash l L j) : r = s := by
  obtain ⟨_,hr,d,hd,pa⟩ := a
  obtain ⟨_,hs,e,he,pb⟩ := b
  have eq := linked_unique pa pb (fun j hj h => hc j hj h.le)
  by_contra hn
  have hne : r ++ l.header (l.leaf p) ≠ s ++ l.header (l.leaf p) := by
    intro h
    apply hn
    have hh := congrArg ByteArray.data h
    have hh := congrArg Array.toList hh
    simp only [ByteArray.data_append,Array.toList_append,List.append_cancel_right_eq] at hh
    exact ByteArray.ext (Array.toList_inj.mp hh)
  exact hc _ pa.positive le_rfl ⟨_,_,_,_,hd,he,hne,eq,.inr ⟨r,s,rfl,rfl,hr,hs⟩⟩

end Packed674.Layer
