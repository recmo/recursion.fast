import PackedRaggedParentHit
import PackedRaggedParentHitCut

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p s cutoff : Nat} {L R : Log} {root : Digest}

attribute [local irreducible] Layer.pair classify trimMchg childMchg Layer.LateEdge canonical

theorem late_request (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬Lvm.FS.FullBad L)
    (top : ¬ragBadTop28 L) (hp : p < l.count) (miss : p ∉ exceptions l R)
    (eq : l.leaf p / 2^s = i) (pos : 0 < i) (late : l.LateEdge root L cutoff i) :
    ∃ q a, l.NodeRequest i q ∧ (q,a) ∈ L ∧ (q,a) ∉ R ∧ l.width i < 31 ∧
      canonical l (L.take cutoff) root i = some (trimMchg (l.width i) a) := by
  have clear := unique_cut le sub clean hp miss root
  have hi : i < 2*l.count := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have hit := hit_of_late pos hi late
  have same : R.take cutoff = L.take cutoff := by
    obtain ⟨suffix,rfl⟩ := sub
    rw [List.take_append_of_le_length le]
  unfold Layer.LateEdge at late
  obtain ⟨j,a,b,d,q,req,mem,link,branch⟩ := late
  have h : 1 < i := by
    have := link.positive
    rcases branch with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have narrow := narrow_hit top h hit
  have no : ¬l.LateEdge root R cutoff i := fun bad =>
    miss (except_hit hp eq h (hit_of_late pos hi bad))
  unfold Layer.LateEdge at no
  rw [same] at no
  rcases branch with ⟨hi',seen,ne⟩|⟨hi',seen,ne⟩
  · have use : l.Linked root (L.take cutoff) i a := hi'.symm ▸ link.left mem
    exact ⟨q,a,req,seen,fun old => no ⟨j,a,b,d,q,req,mem,link,.inl ⟨hi',old,ne⟩⟩,narrow,
      canonical_eq hp eq clear use⟩
  · have use : l.Linked root (L.take cutoff) i b := hi'.symm ▸ link.right mem
    exact ⟨q,b,req,seen,fun old => no ⟨j,a,b,d,q,req,mem,link,.inr ⟨hi',old,ne⟩⟩,narrow,
      canonical_eq hp eq clear use⟩

end
end Packed674.Binding
