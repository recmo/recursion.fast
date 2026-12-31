import OpeningTrace76Ledger
import OpeningTrace76Prefix

-- Recovered ragged positions and short-label exceptions.
section ScopeRecoveredExceptions
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Finset
open Trial.Entry.Opening Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}
theorem leaf_depth (l : Layer) (p : Nat) (hp : p < (sites l)) :
    ((leaf l) p).log2 = if p < (deep l) then (depth l) else (depth l)-1 := by
  have hpos := (leaf_range l p hp).1
  apply (Nat.log2_eq_iff (by cases l <;> simp [sites,Recovered.domains,Layer.idx] at hpos <;> omega)).mpr
  unfold leaf
  split <;> cases l <;> simp [deep,sites,depth,Recovered.domains,Layer.idx] at * <;> omega

theorem label_eq (l : Layer) (i : Nat) : bytes l.idx i.log2 = width l i := by
  have limits (t : Layer) : ∀ r : Fin (depth t),
      let bits := ((Recovered.grades true)[t.idx]!)[r.val]!
      Grade.code t.idx r.val = if bits = 248 then 31 else bits - 225 := by
    cases t <;> decide +kernel
  rw [bytes,width,show height l.idx = depth l by cases l <;> rfl]
  split
  · rfl
  next h =>
    have hr : depth l - i.log2 < depth l := by
      have hd : 0 < depth l := by cases l <;> decide
      omega
    exact limits l ⟨_,hr⟩

theorem merkleSize (l : Layer) (i : Nat) :
    IsMerkleSize ((if i < sites l then 64 else payloadSize l) + 5) := by
  split <;> cases l <;> decide

theorem IsMerkleSize.gt_request {n : Nat} (h : IsMerkleSize n) : 40 < n := by
  rcases h with rfl | rfl | rfl <;> decide

theorem index_keys (l : Layer) (i : Nat) (hi : i < 2*(sites l)) (q : ByteArray) :
    mchgHdr5OfQuery (q ++ header l i) = hdr5Word (nodeTag l i) (l.idx * 2^29 + i) ∧
    mchgWidthOfQuery (q ++ header l i) = width l i := by
  delta mchgWidthOfQuery
  rw [mchgHdr5OfQuery,index_parts l i hi]
  refine ⟨rfl,?_⟩
  have hw := Trial.Entry.Opening.Trace.Late.width_ok l i
  dsimp only
  unfold nodeTag
  generalize width l i = w at hw ⊢
  rcases hw with ⟨lo,hi⟩ | rfl | rfl
  · interval_cases w <;> split <;> decide
  · split <;> decide
  · split <;> decide

def offset (i : Nat) := i - 2^i.log2

theorem node_level (l : Layer) (i : Nat) (pos : 0 < i) (hi : i < 2*(sites l)) :
    i.log2 ≤ height l.idx ∧ offset i < 2^i.log2 := by
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have bound : i < 2^(height l.idx+1) := by
    cases l <;> simp [sites,height,Layer.idx,Recovered.domains] at * <;> omega
  rw [pow_succ] at lt
  unfold offset
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt bound)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans le))),by omega⟩
def Hit (l : Layer) (L : Log) (i : Nat) :=
  offset i ∈ ragMchgHitNodes l.idx i.log2 L

def slot (l : Layer) (p : Nat) := if p < (deep l) then (leaf l) p else 2*(leaf l) p

theorem slot_inj (l : Layer) : Function.Injective (slot l) := by
  intro p q eq
  unfold slot leaf at eq
  split_ifs at eq <;> cases l <;> simp [deep,sites,depth,Recovered.domains,Layer.idx] at * <;> omega

theorem depth_div {n i s : Nat} (h : n / 2^s = i) (hi : 0 < i) :
    n.log2 = i.log2 + s := by
  have pos : 0 < 2^s := by positivity
  have hn : n ≠ 0 := by intro e; rw [e,Nat.zero_div] at h; omega
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hi)).mp rfl
  apply (Nat.log2_eq_iff hn).mpr
  rw [show i.log2+s+1 = i.log2+1+s by omega,pow_add,pow_add]
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (by rwa [h]),(Nat.div_lt_iff_lt_mul pos).mp (by rwa [h])⟩

theorem slot_div {s : Nat} (hp : p < (sites l)) (h : (leaf l) p / 2^s = i) (hi : 0 < i) :
    slot l p / 2^(height l.idx - i.log2) = i := by
  have dep := depth_div h hi
  rw [leaf_depth l p hp] at dep
  have lev : height l.idx = (depth l) := by cases l <;> rfl
  unfold slot
  split_ifs at dep ⊢
  · rw [show height l.idx - i.log2 = s by omega]; exact h
  · have large : 1 ≤ (depth l) := by cases l <;> decide
    rw [show height l.idx - i.log2 = 1+s by omega,pow_add,pow_one,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),h]

def expandedHits (l : Layer) (L : Log) : Finset Nat :=
  (range (height l.idx)).biUnion fun k =>
    (ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
      (range (2^(height l.idx-(k+1)))).image fun r =>
        (2^(k+1)+j)*2^(height l.idx-(k+1)) + r

def exceptions (l : Layer) (L : Log) : Finset Nat :=
  (range (sites l)).filter fun p => slot l p ∈ expandedHits l L

theorem except_hit {s : Nat} (hp : p < (sites l)) (h : (leaf l) p / 2^s = i)
    (hi : 1 < i) (hit : Hit l L i) : p ∈ exceptions l L := by
  have pos : 0 < i := by omega
  have bound : i < 2*(sites l) := by
    rw [← h]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (leaf_range l p hp).2
  have lev := (node_level l i pos bound).1
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have nonzero : i.log2 ≠ 0 := by intro e; rw [e] at lt; omega
  refine mem_filter.mpr ⟨mem_range.mpr hp,mem_biUnion.mpr
    ⟨i.log2-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i.log2)]
  let n := 2^(height l.idx-i.log2)
  refine mem_biUnion.mpr ⟨offset i,hit,mem_image.mpr
    ⟨slot l p % n,mem_range.mpr (Nat.mod_lt _ (by unfold n; positivity)),?_⟩⟩
  rw [show 2^i.log2 + offset i = i by unfold offset; omega]
  have eq := Nat.div_add_mod (slot l p) n
  rw [show slot l p / n = i from slot_div hp h pos,mul_comm n] at eq
  exact eq

theorem exceptions_le_truncHitWeight (l : Layer) (top : ¬ragBadTop28 L) :
    (exceptions l L).card ≤ truncHitWeight l.idx L := by
  have sub : (exceptions l L).image (slot l) ⊆ expandedHits l L := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  rw [← card_image_of_injective _ (slot_inj l)]
  refine (card_le_card sub).trans ?_
  have ht : l.idx < 3 := by cases l <;> decide
  have htop_zero : ∀ k ∈ range (height l.idx), ¬ bytes l.idx (k + 1) < 31 →
      ragMchgNodeHits l.idx (k + 1) L = 0 := by
    intro k hk hge
    have lt := mem_range.mp hk
    have h28eq : bytes l.idx (k + 1) = mchgTopBytes := by
      have hle : bytes l.idx (k + 1) ≤ mchgTopBytes := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (height t)).all (fun r => decide (bytes t (r + 1) ≤ mchgTopBytes))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck l.idx (List.mem_range.mpr ht)
        exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr lt))
      change ¬ bytes l.idx (k + 1) < 31 at hge
      have hm : mchgTopBytes = 31 := by decide
      omega
    have hempty : ragMchgHitNodes l.idx (k + 1) L = ∅ := by
      unfold ragMchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact top ⟨t, htl, l.idx, k + 1, by omega, h28eq, isInt, j, hmq, hmem⟩
    simp [ragMchgNodeHits, hempty]
  unfold expandedHits truncHitWeight
  have hz : ∑ k ∈ (range (height l.idx)).filter (fun k => ¬ bytes l.idx (k + 1) < 31),
      ((ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
        (range (2^(height l.idx-(k+1)))).image fun r =>
          (2^(k+1)+j)*2^(height l.idx-(k+1)) + r).card = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk_r, hk_nb⟩ := Finset.mem_filter.mp hk
    have h0 := htop_zero k hk_r hk_nb
    have hemp : ragMchgHitNodes l.idx (k + 1) L = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp]
  refine card_biUnion_le.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (range (height l.idx)) (fun k => bytes l.idx (k + 1) < 31)]
  rw [hz, add_zero]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (card_biUnion_le_card_mul _ _ (2^(height l.idx-(k+1))) fun _ _ => ?_).trans le_rfl
  exact card_image_le.trans (by rw [card_range])


end
end Packed674.Opening76Bank
end ScopeRecoveredExceptions
