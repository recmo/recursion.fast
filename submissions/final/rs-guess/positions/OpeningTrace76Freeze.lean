import OpeningTrace76Rows

-- Adapt the release reader lemmas to the recovered public multipath.
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
open Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Layer (parent_index child_log halves)

theorem leaf_range (l : Layer) (p : Nat) (hp : p < (sites l)) :
    (sites l) ≤ (leaf l) p ∧ (leaf l) p < 2 * (sites l) := by
  unfold leaf
  split <;> cases l <;> simp [deep,sites,depth,Recovered.domains,Layer.idx] at * <;> omega

theorem sibling_width (l : Layer) {i : Nat} (hi : 0 < i) :
    (width l) (2*i+1) = (width l) (2*i) := by
  have same : Nat.log2 (2*i+1) = Nat.log2 (2*i) := by
    have hb := (Nat.log2_eq_iff (n := 2*i) (by omega)).mp rfl
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ] at hb ⊢
    constructor <;> omega
  simp only [width,same]

def NodeRequest (l : Layer) (i : Nat) (q : ByteArray) :=
  (∃ x y, q = (pair l) i x y) ∨ ∃ row : ByteArray, row.size = payloadSize l ∧ q = row ++ (header l) i

def LateEdge (l : Layer) (root : Digest) (L : Log) (cutoff child : Nat) :=
  ∃ i a b d q, NodeRequest l child q ∧ ((pair l) i a b,d) ∈ L.take cutoff ∧ Linked l root (L.take cutoff) i d ∧
    ((child = 2*i ∧ (q,a) ∈ L ∧ (q,a) ∉ L.take cutoff) ∨
     (child = 2*i+1 ∧ (q,b) ∈ L ∧ (q,b) ∉ L.take cutoff))

variable {l : Layer} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}

theorem freeze_link (link : Linked l root L i d)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (leaf l) p / 2^s = j → 0 < j → ¬LateEdge l root L cutoff j)
    (shift : Nat) (hid : (leaf l) p / 2^shift = i) :
    Linked l root (L.take cutoff) i d ∧ ∀ q, NodeRequest l i q → (q,d) ∈ L → (q,d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top,fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.left mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inl ⟨rfl,hq,late⟩⟩
  | @right i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.right mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inr ⟨rfl,hq,late⟩⟩

theorem Opened.freeze {row : ByteArray} (op : Opened l root L p row)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (leaf l) p / 2^s = j → 0 < j → ¬LateEdge l root L cutoff j) :
    Opened l root (L.take cutoff) p row := by
  obtain ⟨hp,hr,d,hm,hl⟩ := op
  obtain ⟨h,e⟩ := freeze_link hl early clean 0 (by simp)
  exact ⟨hp,hr,d,e _ (.inr ⟨_,payload_size l hr.1,rfl⟩) hm,h⟩

end Trial.Entry.Opening.Trace.Auth
