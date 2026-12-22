import PackedWalk

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def path (l : Layer) (b slot depth : Nat) : XIR :=
  .seq (l.walk b slot 0 depth)
    (l.fetch 0 (l.nodeTag (max l.count (2^depth))) 2 b slot)

def readRow (l : Layer) (b slot depth : Nat) : XIR :=
  .seq (l.path b slot depth) (.ite crOk copyRow (.blk []))

theorem fetch_wa (l : Layer) (bit : Nat) (tag : UInt8) (st b slot : Nat) :
    ¬ Writes (l.fetch bit tag st b slot) crWA := by
  simp only [fetch,seek,Writes,not_or]
  exact ⟨⟨(address_static l bit tag 0).2.2.2.2.2 _ (by decide) (by decide),
    nw_lookMchgDyn _ _ _ (by decide) (by decide) (by decide)⟩,
    by simp +decide [crGet,Writes,Prim.dst]⟩

theorem walk_static (l : Layer) (b slot shift d t : Nat) :
    let a := l.walk b slot shift d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    sizeIR a ≤ 1 + d*434 ∧ cost a t ≤ 1 + d*7675 := by
  induction d generalizing shift with
  | zero => simp [walk,WF,LoK,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ d ih =>
    obtain ⟨w1,l1,n1,o1,f1,s1,c1⟩ := ih (shift+1)
    obtain ⟨w2,l2,n2,o2,s2,c2⟩ := fetch_static l (shift+1) (l.nodeTag (2^d)) 0 b slot t
    obtain ⟨w3,l3,n3,o3,s3,c3,f3⟩ := half_static shift t
    dsimp only
    rw [walk]
    refine ⟨⟨w1,w2,w3⟩,⟨l1,l2,l3⟩,⟨n1,n2,n3⟩,?_,?_,?_,?_⟩
    · simp only [hasOut,o1,o2,o3,Bool.or_self]
    · exact not_or.mpr ⟨f1,not_or.mpr ⟨fetch_wa _ _ _ _ _ _,f3 _ (by simp)⟩⟩
    · rw [sizeIR,sizeIR,s2,show lookMchgDynSize 0 = 370 by decide]
      omega
    · rw [cost,cost,c2,show lookMchgDynCost 0 = 7612 by decide]
      omega

theorem path_static (l : Layer) (b slot d t : Nat) :
    let a := l.path b slot d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    sizeIR a ≤ 402 + d*434 ∧ cost a t ≤ 7635 + d*7675 := by
  obtain ⟨w1,l1,n1,o1,f1,s1,c1⟩ := walk_static l b slot 0 d t
  obtain ⟨w2,l2,n2,o2,s2,c2⟩ := fetch_static l 0 (l.nodeTag (max l.count (2^d))) 2 b slot t
  refine ⟨⟨w1,w2⟩,⟨l1,l2⟩,⟨n1,n2⟩,?_,not_or.mpr ⟨f1,fetch_wa _ _ _ _ _ _⟩,?_,?_⟩
  · simp only [path,hasOut,o1,o2,Bool.or_self]
  · rw [path,sizeIR,s2,show lookMchgDynSize 2 = 378 by decide]; omega
  · rw [path,cost,c2,show lookMchgDynCost 2 = 7612 by decide]; omega

theorem row_static (l : Layer) (b slot d t : Nat) :
    let a := l.readRow b slot d
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 485 + d*434 ∧ cost a t ≤ 8661 + d*7675 := by
  obtain ⟨w1,_,n1,o1,_,s1,c1⟩ := path_static l b slot d t
  obtain ⟨w2,n2,o2,s2,c2⟩ := copy_static t
  refine ⟨⟨w1,w2,by simp [WF]⟩,⟨n1,n2,trivial⟩,?_,?_,?_⟩
  · simp [readRow,hasOut,o1,o2]
  · simp only [readRow,sizeIR,blkSteps,List.length_nil,ite_true]; omega
  · simp only [readRow,cost,blkSteps,List.length_nil,ite_true]; omega

theorem leaf_tag (l : Layer) (p : Nat) (hp : p < l.count) :
    l.nodeTag (max l.count (2^(l.leaf p).log2)) = l.nodeTag (l.leaf p) := by
  have hc : 0 < l.count := by cases l <;> decide
  have hl := (l.leaf_range p hp).1
  have h := (Nat.log2_eq_iff (lt_of_lt_of_le hc hl).ne').mp rfl
  have he : (max l.count (2^(l.leaf p).log2)).log2 = (l.leaf p).log2 :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨le_max_right ..,by omega⟩
  simp only [nodeTag,width,he,ite_eq_left (le_max_left ..),ite_eq_left hl]

variable {c : Digest} {π : Proof} {L : Log}
attribute [local irreducible] walk fetch copyRow

theorem path_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (hc : l.Clear r root p) (row : ByteArray) (op : l.Opened root (L.take r.cutoff) p row)
    (s : St) (h : Ready r (l.leaf p) s) (ht : target s = lanes root) :
    let u := semXIR (crTape c π L) (l.path r.base r.slot (l.leaf p).log2) s
    Ready r (l.leaf p) u ∧ ∃ k, ∃ hk : k < L.length,
      L[k].1 = row ++ l.header (l.leaf p) ∧
      rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  obtain ⟨hp,hs,d,he,link⟩ := op
  have hd : (l.leaf p).log2 < 64 := by
    rw [leaf_depth l p hp]; split <;> cases l <;> decide
  have ⟨hl,hu⟩ := l.leaf_range p hp
  have id : l.leaf p / 2^0 = l.leaf p := by simp
  obtain ⟨hh,hv⟩ := walk_sem l r p hp root hc s h ht link 0 id (by omega) hu
  obtain ⟨k,hk,hk'⟩ := frozen_entry (r := r) he
  have sz : row.size = if l.leaf p < l.count then 64 else 256 := by rw [ite_eq_right (not_lt.mpr hl),hs]
  obtain ⟨hu',hx,hn⟩ := fetch_exact l r _ p 0 (l.leaf p) hp (by decide) id hh
    _ (leaf_tag l p hp) 2 (by rw [ite_eq_right (not_lt.mpr hl)]) k hk row
    (congrArg Prod.fst hk') sz (by rw [hk']; exact hv)
    (by rw [hk']; exact hc _ _ id link.positive row d link k hk hk' sz)
  dsimp only
  rw [path,semXIR_seq]
  exact ⟨hu',k,lt_trans hk r.hc,congrArg Prod.fst hk',hx,hn⟩
end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
attribute [local irreducible] path copyRow

-- Static cost of trying every position. The two depth branches have
-- separate code but only one branch is charged at each position.
theorem reader_budget (b slot t : Nat) :
    let steps := fun l : Layer =>
      max (cost (l.readRow b slot l.height) t) (cost (l.readRow b slot (l.height-1)) t) + 1
    let code := fun l : Layer =>
      sizeIR (l.readRow b slot l.height) + sizeIR (l.readRow b slot (l.height-1)) + 1
    code .first + code .middle + code .last ≤ 61000 ∧
      count .first * steps .first + count .middle * steps .middle + count .last * steps .last ≤
        2000000000000 := by
  have bounds (l : Layer) := And.intro (row_static l b slot l.height t).2.2.2
    (row_static l b slot (l.height-1) t).2.2.2
  have h0 := bounds .first
  have h1 := bounds .middle
  have h2 := bounds .last
  dsimp only [count,height] at h0 h1 h2 ⊢
  omega

end Packed674.Layer
