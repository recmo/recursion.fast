import PackedChild
import PackedAmbiguity

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 120000

-- For each of the two leaf depths the walk is a fixed XIR program.
-- The register crP contains the full heap index, including its top bit.
def walk (l : Layer) (b slot : Nat) : Nat → Nat → XIR
  | _, 0 => .blk []
  | shift, d+1 => .seq (l.walk b slot (shift+1) d)
      (.seq (l.fetch (shift+1) (l.nodeTag (2^d)) 0 b slot) (half shift))

variable {c : Digest} {π : Proof} {L : Log}

-- Only queries on this particular root-to-leaf path need be unambiguous.
def Clear (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, l.leaf p / 2^shift = i → 0 < i →
    ∀ q a, l.Linked root (L.take r.cutoff) i a →
      ∀ k, ∀ hk : k < r.cutoff, L[k]'(lt_trans hk r.hc) = (q ++ l.header i,a) →
      q.size = (if i < l.count then 64 else 256) →
      ¬ l.Competing i (L.take k) (q ++ l.header i) a

theorem frozen_entry {r : Reader c π L} {q : ByteArray} {a : Digest}
    (h : (q,a) ∈ L.take r.cutoff) :
    ∃ k, ∃ hk : k < r.cutoff, (L[k]'(lt_trans hk r.hc)) = (q,a) := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
  have hn := hk
  rw [List.length_take] at hn
  rw [List.getElem_take] at he
  exact ⟨k,by omega,he⟩

theorem inner_tag (l : Layer) (i : Nat) (hi : 0 < i) (hl : i < l.count) :
    l.nodeTag (2^i.log2) = l.nodeTag i := by
  have h := (Nat.log2_eq_iff hi.ne').mp rfl
  have hlt : 2^i.log2 < l.count := lt_of_le_of_lt h.1 hl
  have he : (2^i.log2 : Nat).log2 = i.log2 := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    rw [pow_succ]; constructor <;> omega
  simp only [nodeTag,width,he,ite_eq_right (not_le.mpr hlt),ite_eq_right (not_le.mpr hl)]

theorem child_log (i bit : Nat) (hi : 0 < i) (hb : bit ≤ 1) :
    (2*i+bit).log2 = i.log2 + 1 := by
  have h := (Nat.log2_eq_iff hi.ne').mp rfl
  apply (Nat.log2_eq_iff (by omega)).mpr
  rw [pow_succ] at h
  rw [pow_succ _ (i.log2+1),pow_succ]
  constructor <;> omega

theorem parent_index {p shift i bit : Nat} (hb : bit ≤ 1)
    (he : p / 2^shift = 2*i+bit) : p / 2^(shift+1) = i := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,he]
  omega

attribute [local irreducible] fetch half

theorem node_raw (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hi : 0 < i) (hl : i < l.count) (hshift : shift+1 < 64)
    (hid : l.leaf p / 2^(shift+1) = i) {root : Digest} (hc : l.Clear r root p)
    (x y d : Digest) (he : (ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ l.header i,d) ∈ L.take r.cutoff)
    (link : l.Linked root (L.take r.cutoff) i d)
    (s : St) (h : Ready r (l.leaf p) s)
    (ht : target s = lanes (trimMchg (l.width i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (l.fetch (shift+1) (l.nodeTag (2^i.log2)) 0 r.base r.slot) (half shift)) s
    Ready r (l.leaf p) t ∧ target t =
      lanes (if l.leaf p / 2^shift % 2 = 0 then x else y) := by
  let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
  have hq : q.size = if i < l.count then 64 else 256 := by
    rw [ite_eq_left hl]; unfold q
    rw [ByteArray.size_append]
    change x.toArray.size + y.toArray.size = 64
    rw [x.size_toArray,y.size_toArray]
  have hp64 : l.leaf p < 2^64 := by
    have hc' : l.count ≤ 8388608 := by cases l <;> decide
    have hb := (l.leaf_range p hp).2
    clear * - hc' hb; omega
  obtain ⟨k,hk,hek⟩ := frozen_entry (r := r) he
  obtain ⟨hr,hx,_⟩ := fetch_exact l r s p (shift+1) i hp hshift hid h
    _ (inner_tag l i hi hl) 0 (by rw [ite_eq_left hl]) k hk q
    (congrArg Prod.fst hek) hq (by rw [hek]; exact ht)
    (by rw [hek]; exact hc _ i hid hi q d link k hk hek hq)
  dsimp only
  rw [semXIR_seq]
  refine ⟨hr.half_frame _ _,?_⟩
  rw [half_sem r _ _ _ k hr hp64 hshift (lt_trans hk r.hc) hx x y
    (l.header i) (congrArg Prod.fst hek)]

theorem node_step (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hi : 0 < i) (hl : i < l.count) (hshift : shift+1 < 64)
    (hid : l.leaf p / 2^(shift+1) = i) {root : Digest} (hc : l.Clear r root p)
    (a b d : Digest) (he : (l.pair i a b,d) ∈ L.take r.cutoff)
    (link : l.Linked root (L.take r.cutoff) i d)
    (s : St) (h : Ready r (l.leaf p) s)
    (ht : target s = lanes (trimMchg (l.width i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (l.fetch (shift+1) (l.nodeTag (2^i.log2)) 0 r.base r.slot) (half shift)) s
    Ready r (l.leaf p) t ∧ target t =
      lanes (trimMchg (l.width (2*i)) (if l.leaf p / 2^shift % 2 = 0 then a else b)) := by
  unfold pair at he
  dsimp only at he ⊢
  rw [apply_ite (trimMchg (l.width (2*i)))]
  exact node_raw l r p shift i hp hi hl hshift hid hc _ _ d he link s h ht
end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

theorem walk_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (hp : p < l.count) (root : Digest) (hc : l.Clear r root p)
    (s : St) (h : Ready r (l.leaf p) s) (ht : target s = lanes root)
    {i : Nat} {d : Digest} (link : l.Linked root (L.take r.cutoff) i d)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (hs : shift + i.log2 < 64)
    (hi : i < 2*l.count) :
    let t := semXIR (crTape c π L) (l.walk r.base r.slot shift i.log2) s
    Ready r (l.leaf p) t ∧ target t = lanes (trimMchg (l.width i) d) := by
  induction link generalizing shift with
  | top =>
    rw [show (1:Nat).log2 = 0 by decide,walk,show l.width 1 = 32 from rfl,trimMchg_32]
    exact ⟨h,ht⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    obtain ⟨hu,hv⟩ := ih (shift+1) eq (by omega) (by omega)
    dsimp only
    rw [walk,semXIR_seq]
    have step := node_step l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_left (show l.leaf p / 2^shift % 2 = 0 by omega)] at step
    exact step
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep := child_log i 1 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    obtain ⟨hu,hv⟩ := ih (shift+1) eq (by omega) (by omega)
    dsimp only
    rw [walk,semXIR_seq,sibling_width l pos]
    have step := node_step l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_right (show ¬ l.leaf p / 2^shift % 2 = 0 by omega)] at step
    exact step
end Packed674.Layer
