import PackedAccepted

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 5000
set_option maxHeartbeats 350000
variable {L : Log} {c t : Cursor}

theorem take_ok {b : ByteArray} {n : Nat} (h : Success L (takeBytes n) c b t) :
    c.k + n ≤ c.pi.size ∧ b = c.pi.extract c.k (c.k+n) ∧ b.size = n ∧
      t = {c with k := c.k+n,pending := c.pending ++ b} := by
  unfold takeBytes at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨a,v,hg,h⟩ := success_bind h
  by_cases hn : c.k+n ≤ c.pi.size
  · simp only [guard,hn,ite_true] at hg
    change some (some PUnit.unit,c) = some (some a,v) at hg
    cases hg
    obtain ⟨_,w,hset,h⟩ := success_bind h
    change some (some PUnit.unit,{c with k := c.k+n,pending := c.pending ++ c.pi.extract c.k (c.k+n)}) =
      some (some _,w) at hset
    cases hset
    change some (some (c.pi.extract c.k (c.k+n)),_) = some (some b,t) at h
    cases h
    exact ⟨hn,rfl,by rw [ByteArray.size_extract]; omega,rfl⟩
  · simp only [guard,hn,ite_false] at hg
    change some (none,c) = some (some a,v) at hg
    cases hg

theorem advance_ok {d : Digest} (h : Success L advance c d t) :
    (digestBytes c.st ++ c.pending,d) ∈ L ∧ t = {c with st := d,pending := .empty} := by
  unfold advance at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨y,v,hask,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := success_oracle hask
  obtain ⟨a,ha,hr⟩ := Layer.query_inv he
  change some a = some y at hr
  have hy := Option.some.inj hr
  subst y
  obtain ⟨_,w,hset,h⟩ := success_bind h
  change some (some PUnit.unit,{c with st := a,pending := .empty}) = some (some _,w) at hset
  cases hset
  change some (some a,_) = some (some d,t) at h
  cases h
  exact ⟨ha,rfl⟩

theorem group_ok {price : Nat} {x : FE2} (h : Success L (group price) c x t) :
    c.k + 8 ≤ c.pi.size ∧
    (digestBytes c.st ++ (c.pending ++ c.pi.extract c.k (c.k+8)),t.st) ∈ L ∧
    ticket t.st < fee price ∧ fieldOf t.st = x.toE2 ∧
    t.pi = c.pi ∧ t.k = c.k+8 ∧ t.pending = .empty := by
  obtain ⟨b,u,d,hb,hd,pass,eq⟩ := group_success h
  obtain ⟨hn,rfl,_,rfl⟩ := take_ok hb
  obtain ⟨mem,rfl⟩ := advance_ok hd
  exact ⟨hn,mem,pass,eq,rfl,rfl,rfl⟩

def seedPrice : Layer → Nat | .first => 6889 | .middle => 128 | .last => 11

def seedQuery (c : Cursor) :=
  digestBytes c.st ++ ((c.pending ++ c.pi.extract c.k (c.k+32)) ++ c.pi.extract (c.k+32) (c.k+40))

theorem seed_logged {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) :
    c.k + 40 ≤ c.pi.size ∧ ∃ i : Nat, ∃ d, L[i]? = some (seedQuery c,d) ∧ ticket d < fee (seedPrice l) := by
  unfold seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,_⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,mem,pass,_⟩ := group_ok hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨by simpa only [Nat.add_assoc] using hn,i,v.st,?_,?_⟩
  · simpa only [seedQuery,Nat.add_assoc] using hi
  · cases l <;> exact pass

def seedRoot (c : Cursor) : Digest :=
  Vector.ofFn fun i => (c.pi.extract c.k (c.k+32))[i.val]!

theorem seed_root {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) : initial.1 = seedRoot c := by
  unfold seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨ss,v,_,h⟩ := success_bind h
  have eq := (take_ok hcap).2.1
  change some (some ((Vector.ofFn fun i : Fin 32 => cap[i.val]!),ss),v) = some (some initial,t) at h
  have e := Option.some.inj (congrArg Prod.fst (Option.some.inj h))
  exact (congrArg Prod.fst e).symm.trans (by rw [eq]; rfl)

theorem seed_cutoff {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) (ha : Anchored L c.st)
    (hu : (L.map Prod.fst).Nodup) :
    initial.1 = seedRoot c ∧ Chain L (seedQuery c) ∧ c.k + 40 ≤ c.pi.size ∧
    ∃ i : Fin L.length, L[i.val].1 = seedQuery c ∧ ticket L[i.val].2 < fee (seedPrice l) ∧
      ∀ j : Fin L.length, L[j.val].1 = seedQuery c → j = i := by
  obtain ⟨hn,i,d,hi,hp⟩ := seed_logged h
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨seed_root h,ha.extend _,hn,⟨i,lt⟩,congrArg Prod.fst e,?_,?_⟩
  · simpa only [e] using hp
  · intro j hj
    have eq : (L.map Prod.fst)[j.val]'(by simp) = (L.map Prod.fst)[i]'(by simpa using lt) := by
      simpa only [List.getElem_map,e] using hj
    exact Fin.ext (hu.getElem_inj_iff.mp eq)

end Packed674.Wire
