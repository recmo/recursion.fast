import OpeningTrace76FrontPlan

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

def firstSamples (xs : Array Digest) (buf : ByteArray) : Array Sample :=
  let val := fun i => Packed674.readE (digestBytes xs[i]!) 0
  (Array.range 7).map fun i =>
    (⟨val (5*i), (List.range 4).map (fun j => val (5*i+1+j)),
      Packed674.readE buf (16*i)⟩ : Packed674.Sample)

def gridMessage (X : Coordinates) (pre : Log) (q : ByteArray) (t : Log) : Tup E2 4 :=
  let head := ((t.reverse.drop 37).headD (q,default)).1
  let root := rootAt .first t
  message X .first (frozenPrefix pre root) root
    (firstSamples (List.ofFn (drawsAt t 2 35)).toArray (head.extract 32 144))

variable {L t pre tail : Log} {stmt : Digest} {pi : Proof} {p : PrefixData}
    {s : Initial.Data} {q : ByteArray} {j : Fin L.length}

theorem frozen_before {root : Digest} (clean : ¬FullBad L) (atRoot : L[j.val].2 = root)
    (log : L = pre ++ tail) (before : j.val < pre.length) :
    frozenPrefix pre root = L.take (j.val+1) := by
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have sub : pre = L.take pre.length := by rw [log,List.take_left]
  have same (i : Nat) (hi : i < pre.length) : pre[i] = L[i]'(by rw [log]; simp; omega) := by
    have e : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← e,List.getElem_take]
  have mem : root ∈ pre.map Prod.snd :=
    List.mem_map.mpr ⟨pre[j.val],List.getElem_mem before,by rw [same,atRoot]⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have hv : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  rw [same] at hv
  have e : (L.map Prod.snd)[i]'(by rw [log]; simp; omega) = (L.map Prod.snd)[j.val]'(by simp) := by
    simpa only [List.getElem_map,atRoot] using hv
  have he := nd.getElem_inj_iff.mp e
  change pre.take (i+1) = _
  rw [he,sub,List.take_take,min_eq_left before]

theorem SeedSlot.frozen {l : Layer} {root : Digest} (slot : SeedSlot l t root)
    (hist : History pre q t) (clean : ¬FullBad L) (log : L = pre ++ tail)
    (atRoot : L[j.val].2 = root) : frozenPrefix pre root = L.take (j.val+1) := by
  apply frozen_before clean atRoot log
  obtain ⟨r,a,here,_,win⟩ := slot.placed
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp (hist.sub _ here.mem)
  have ki : k < L.length := by rw [log]; simp; omega
  have kr : L[k] = (r,a) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem ki,log,List.getElem?_append_left hk,List.getElem?_eq_getElem hk,he]
  by_contra! late
  apply clean
  right; right
  refine ⟨k,j.val,by omega,j.isLt,?_⟩
  rwa [atRoot,kr]

theorem gridMessage_eq (X : Coordinates)
    (clean : ¬FullBad L) (hp : Initial.recover stmt pi L = some (p,s))
    (prior : Grid.Prior76 L s.state t) (atRoot : L[j.val].2 = s.cap)
    (more : Log) (log : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (head : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.state ++ (s.pending ++ b)) :
    gridMessage X pre q (more.reverse ++ t) = message X .first (L.take (j.val+1)) s.cap s.samples := by
  obtain ⟨u,len,start,size⟩ := recovered_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key,← eq] at window
  have h : History L seg.query u := by
    have cap := window.1
    rw [eq,Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  have bound : (digestBytes s.state ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes s.state).size = 32 from s.state.size_toArray]; decide
  have ht := (prior .empty bound).unique clean ((h.finish fin).atQuery bound) rfl
  subst t
  let seed := trail seg.query u seg.draw
  have n : seed.length = 37 := by unfold seed; rw [trail_length,len]
  have add : Adds seed (more.reverse ++ seed) more.length := by
    constructor
    · rw [List.length_append,List.length_reverse,Nat.add_comm]
    · rw [List.reverse_append]; exact List.prefix_append _ _
  have seen : SeedSlot .first seed s.cap := by
    refine ⟨seg.query,seg.draw 0,?_,?_,window⟩
    · rw [show seedIndex .first = u.length from len.symm]
      exact trail_slot
    · rw [eq,congrArg Initial.Data.cap out]
      exact first_suffix _ _ _ size
  have frozen := (seen.next add).frozen hist clean log atRoot
  have draws := trail_draws (x := seg.draw) (q := seg.query) (t := u) add
  rw [len] at draws
  have drop : (more.reverse ++ seed).reverse.drop 37 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show seed.reverse.length = 37 from List.length_reverse.trans n) ▸ List.drop_left
  obtain ⟨b,head⟩ := head
  have sz := (prior_grid hp).1
  have hd : (digestBytes s.state).size = 32 := s.state.size_toArray
  have read : (more.headD (q,default)).1.extract 32 144 = s.pending := by
    have endAt : (digestBytes s.state ++ s.pending).size = 144 := by rw [ByteArray.size_append,hd,sz]
    rw [head,← ByteArray.append_assoc,← endAt,ByteArray.extract_append_size_left,
      ByteArray.size_append,ByteArray.extract_append_eq_right hd.symm rfl]
  dsimp only [gridMessage]
  rw [drop,read,(seen.next add).rootAt_eq,frozen,draws,congrArg Initial.Data.pending out,
    congrArg Initial.Data.samples out]
  rfl

end
end Trial.Entry.Opening.Trace.Route
