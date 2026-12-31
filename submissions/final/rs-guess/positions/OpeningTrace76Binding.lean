import OpeningTrace76Retro
import OpeningTrace76Bound

namespace Packed674.Opening76Bank
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace _root_.Trial.Entry.Opening.Trace.Auth
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {l : Layer} {L pre tail : Log} {q : ByteArray} {a root : Digest} {i : Nat}
    {c : Wire.Cursor} {roots : Roots}

theorem request_ne (node : NodeRequest l i q) (c : Wire.Cursor) : q ≠ request c := by
  have sm : (request c).size ≤ 40 := by
    rw [request,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,ByteArray.size_extract]
    omega
  have len : IsMerkleSize q.size := by
    rcases node with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
    · exact .inl (pair_length l i x y)
    · right
      rw [ByteArray.size_append,len,show (header l i).size = 5 by simp [header,ByteArray.size]]
      cases l <;> decide
  intro eq
  rw [eq] at len
  exact (Nat.not_lt_of_ge sm) len.gt_request

theorem charged (pos : 0 < i) (hi : i < 2*sites l) (node : NodeRequest l i q)
    (short : width l i < 31)
    (mem : trimMchg (width l i) a ∈ _root_.Trial.Entry.Opening.Trace.Late.pool l (target roots l) L i) : a ∈ charge roots L q := by
  have add : 2^i.log2 + offset i = i :=
    Nat.add_sub_of_le ((Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl).1
  have idx : l.idx < 3 := by cases l <;> decide
  have tree_eq : tree ⟨l.idx,idx⟩ = l := by cases l <;> rfl
  have band := _root_.Trial.Entry.Opening.Trace.Late.band_mem pos hi short
  unfold charge
  rw [classify_request pos hi node,node_width]
  simp only [dite_eq_left (show l.idx < 3 ∧ width l i < 31 from ⟨idx,short⟩),
    tree_eq,add,ite_eq_left band,mem_satisfying]
  exact mem

theorem admit_late {d : Digest} (safe : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad L) (cap : L.length ≤ logCap)
    (log : L = (pre ++ [(request c,d)]) ++ tail) (paid : Wire.ticket d < _root_.Trial.Entry.Opening.ticket l)
    (rootEq : roots l pre (request c) = root)
    (pos : 0 < i) (hi : i < 2*sites l) (node : NodeRequest l i q)
    (mem : (q,a) ∈ L) (absent : (q,a) ∉ pre) (short : width l i < 31)
    (key : canonical l (frozenPrefix pre root) root i = some (trimMchg (width l i) a)) :
    retro roots L := by
  rw [log] at mem
  have inside : (q,a) ∈ tail := (List.mem_append.mp mem).resolve_left fun h =>
    (List.mem_append.mp h).elim absent fun hh =>
      request_ne node c (Prod.mk.inj (List.mem_singleton.mp hh)).1
  obtain ⟨us,vs,ey⟩ := List.append_of_mem inside
  let before := (pre ++ [(request c,d)]) ++ us
  have eq : L = (before ++ [(q,a)]) ++ vs := by simp [log,ey,before]
  have present : (request c,d) ∈ before := by simp [before]
  refine retro_of_charge roots eq (List.ne_nil_of_mem present) (charged pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ss : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad before := fun bad => safe (eq.symm ▸ _root_.Trial.Entry.Opening.Trace.Late.bad_mono bad)
  have size : before.length ≤ logCap := by rw [eq,List.length_append] at cap; omega
  have hj : pre.length < before.length := by simp [before]
  have atIdx : before[pre.length] = (request c,d) := by simp [before]
  refine _root_.Trial.Entry.Opening.Trace.Late.posted ss size hj (by rw [atIdx]; exact paid) ?_
  have split : before.take pre.length = pre := by simp [before]
  rw [target,dite_eq_left hj]
  dsimp only
  rw [atIdx,split]
  simpa only [rootEq] using key

theorem freeze {cutoff : Nat} {d : Digest} (clean : ¬FullBad L) (safe : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad L)
    (cap : L.length ≤ logCap) (log : L = (pre ++ [(request c,d)]) ++ tail)
    (paid : Wire.ticket d < _root_.Trial.Entry.Opening.ticket l) (rootEq : roots l pre (request c) = root)
    (frozen : frozenPrefix pre root = L.take cutoff) (le : cutoff ≤ pre.length)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (top : ¬ragBadTop28 L) (no : ¬retro roots L) :
    Frozen l root L cutoff (exceptions l pre) := by
  have sub : List.IsPrefix pre L := ⟨[(request c,d)] ++ tail, by rw [log,List.append_assoc]⟩
  refine ⟨early,fun p miss => ⟨?_,unique_cut le sub clean p.isLt miss root⟩⟩
  intro s j eq pos late
  obtain ⟨q,a,node,mem,absent,short,key⟩ := late_request le sub clean top p.isLt miss eq pos late
  have hi : j < 2*sites l := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (leaf_range l p.val p.isLt).2
  rw [← frozen] at key
  exact no (admit_late safe cap log paid rootEq pos hi node mem absent short key)

end
end Packed674.Opening76Bank
