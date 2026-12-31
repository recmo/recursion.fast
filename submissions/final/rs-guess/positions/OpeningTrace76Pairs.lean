import OpeningTrace76Prelude

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire BEEP
open Packed674.Machine.Chain (digestAt pairAt)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L t u : Log} {n i price j : Nat} {s z : RState} {c w : Cursor} {l : Layer}
    {e : Round n} {q : ByteArray} {d : Digest} {cs : Pairs}

theorem Slot.digest (h : Slot t i q d) : digestAt t i = d := by
  rw [Machine.Chain.digestAt,h,Option.getD_some]

def PairSlot (t : Log) (i : Nat) (ab : FE2 × FE2) :=
  ∀ {u n}, Adds t u n → pairAt u i = ab

theorem pair_slot (e : Round n) :
    PairSlot (trail e.segment.query t e.segment.draw) t.length e.pairFE := by
  intro u m h
  have a : Slot u t.length e.segment.query (e.segment.draw 0) := (trail_slot).next h
  rw [trail] at h
  have b := trail_slot.next h
  rw [pairAt,a.digest,show t.length+1 = ((e.segment.query,e.segment.draw 0)::t).length from rfl,b.digest]
  exact Prod.ext (FE2.toE2_injective (congrArg Prod.fst e.pair).symm)
    (FE2.toE2_injective (congrArg Prod.snd e.pair).symm)

theorem round_track (h : RoundAt e L l price j c w s z) (hj : j ≤ 3)
    (start : Track L t c.st) (small : c.pending.size ≤ 16) :
    History L e.segment.query t ∧
    ∃ u, Adds t u (n+2) ∧ Track L u w.st ∧ PairSlot u t.length e.pairFE := by
  obtain ⟨len,fin,v,nonce,hv,hn,eq,_⟩ := h.layout
  have hist : History L e.segment.query t := by
    rw [eq]
    apply start.atQuery
    have le : count l j ≤ 9 := by
      unfold count
      split <;> omega
    rw [ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,hv,hn,len]
    unfold queryCap
    omega
  exact ⟨hist,_,trail_adds,hist.finish fin,pair_slot e⟩

def rounds (l : Layer) := if l == .first then 15 else 17

def challenges (l : Layer) (t : Log) :=
  let i := blockIndex l
  #[pairAt t i,pairAt t (i+6),pairAt t (i+11),pairAt t (i+(if l == .first then 13 else 15))]

def PairsAt (l : Layer) (t : Log) (cs : Pairs) :=
  ∀ {u n}, Adds t u n → challenges l u = cs

theorem PairsAt.next (h : PairsAt l t cs) (g : Adds t u n) : PairsAt l u cs :=
  fun k => h (g.trans k)

end
end Trial.Entry.Opening.Trace.Route
