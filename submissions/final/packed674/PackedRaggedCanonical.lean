import PackedRaggedCount

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


theorem unique_path (clean : ¬Lvm.FS.FullBad L) (hp : p < l.count)
    (miss : p ∉ exceptions l L) (root : Digest) : l.Unambiguous L root p := by
  intro shift i eq pos q a _ mem len clash
  by_cases one : i = 1
  · rw [one] at clash mem
    obtain ⟨z,b,other,ne,_,_,same⟩ := clash
    rw [show l.width 1 = 32 from rfl,trimMchg_32,trimMchg_32] at same
    have nd : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
    exact ne (congrArg Prod.fst (List.inj_on_of_nodup_map nd other mem same))
  have hi : i < 2*l.count := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  exact miss (except_hit hp eq (by omega) (hit_of_competing pos hi len mem clash))

def canonical (l : Layer) (pre : Log) (root : Digest) (i : Nat) : Option Digest :=
  if h : ∃ d, l.Linked root pre i d then some (trimMchg (l.width i) h.choose) else none

theorem canonical_eq {shift : Nat} (hp : p < l.count)
    (eq : l.leaf p / 2^shift = i) (clear : l.Unambiguous L root p)
    (link : l.Linked root L i a) :
    canonical l L root i = some (trimMchg (l.width i) a) := by
  have hi : i < 2*l.count := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have ex : ∃ d, l.Linked root L i d := ⟨a,link⟩
  rw [canonical,dite_eq_left ex,← clear.walk ex.choose_spec shift eq hi,clear.walk link shift eq hi]

end
end Packed674.Binding
