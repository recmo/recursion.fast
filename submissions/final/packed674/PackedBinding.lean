import PackedSites

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}

def Unambiguous (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, l.leaf p / 2^shift = i → 0 < i →
    ∀ q a, l.Linked root pre i a → (q ++ l.header i,a) ∈ pre →
      q.size = (if i < l.count then 64 else 256) →
      ¬ l.Competing i pre (q ++ l.header i) a

theorem Unambiguous.clear {c : Digest} {π : Proof} {L : Log} {r : Reader c π L}
    (h : l.Unambiguous (L.take r.cutoff) root p) : l.Clear r root p := by
  intro shift i hi hp q a link k hk eq len clash
  have he : (q ++ l.header i,a) ∈ L.take r.cutoff :=
    List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take]; have := r.hc; omega,by rw [List.getElem_take,eq]⟩
  apply h shift i hi hp q a link he len
  obtain ⟨q',b,mem,rest⟩ := clash
  exact ⟨q',b,List.mem_of_mem_take (by
    rw [List.take_take,min_eq_left hk.le]; exact mem : (q',b) ∈ (L.take r.cutoff).take k),rest⟩

theorem Unambiguous.key (h : l.Unambiguous pre root p)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (pos : 0 < i) (hi : i < 2*l.count)
    (q : ByteArray) (a : Digest) (link : l.Linked root pre i a)
    (mem : (q ++ l.header i,a) ∈ pre)
    (len : q.size = (if i < l.count then 64 else 256)) :
    ∃ b, l.firstKey pre i (trimMchg (l.width i) a) = some (q ++ l.header i,b) := by
  have hdr := (index_keys l i hi q).1
  have size : (q ++ l.header i).size = (if i < l.count then 69 else 261) := by
    rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [header,ByteArray.size]]
    split <;> decide
  unfold firstKey
  cases he : pre.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp he _ mem
    simp [keyMatch,size,hdr,lanes] at bad
  | some e =>
    obtain ⟨z,b⟩ := e
    have test := List.find?_some he
    simp only [keyMatch,decide_eq_true_eq] at test
    have eq : z = q ++ l.header i := by
      by_contra ne
      exact h shift i hid pos q a link mem len
        ⟨z,b,List.mem_of_find?_eq_some he,ne,test.1.trans size.symm,
          test.2.1.trans hdr.symm,packBytes_digest_inj test.2.2⟩
    exact ⟨b,by rw [eq]⟩
end Packed674.Layer

