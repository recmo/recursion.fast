import OpeningTrace76Locations

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

def extendRound {n : Nat} (t : Log) (e : Round n) :=
  trail e.segment.query t e.segment.draw

structure RoundPlace {n : Nat} (L : Log) (l : Layer) (t : Log) (j : Nat) (e : Round n) : Prop where
  prior : History L e.segment.query t
  large : 40 < e.segment.query.size
  aligned : e.segment.query.size % 8 = 0
  restore : BEEP.restore (count l j-6) e.data.cs e.segment = e

structure Placed {m : Nat} (L : Log) (l : Layer) (t : Log) (root : Digest)
    (a : Round 4) (b : Round 3) (c : Round m) (d : Round 0) : Prop where
  len : t.length = blockIndex l
  slot : SeedSlot l t root
  p₀ : RoundPlace L l t 0 a
  p₁ : RoundPlace L l (extendRound t a) 1 b
  p₂ : RoundPlace L l (extendRound (extendRound t a) b) 2 c
  p₃ : RoundPlace L l (extendRound (extendRound (extendRound t a) b) c) 3 d
  link₀ : b.data.cs = a.out ++ [a.fresh (BEEP.pending (count l 1-6) b.segment.query)]
  link₁ : c.data.cs = b.out ++ [b.fresh (BEEP.pending (count l 2-6) c.segment.query)]

def First.placed (b : First) (L : Log) (root st : Digest) :=
  ∃ t, Track L t st ∧ Placed L .first t root b.first b.second b.third b.last

def laterPlaced (b : Block) (L : Log) (l : Layer) (root st : Digest) :=
  ∃ t, Track L t st ∧ Placed L l t root b.first b.second b.third b.last ∧
    b.last.data.cs = b.third.out ++ [b.third.fresh (BEEP.pending (count l 3-6) b.last.segment.query)]

variable {L t : Log} {c w : Cursor} {l : Layer} {j n price : Nat} {s z : RState} {e : Round n}

theorem RoundAt.location (h : RoundAt e L l price j c w s z) (hj : j ≤ 3)
    (start : Track L t c.st) (sz : c.pending.size = 0 ∨ c.pending.size = 16) :
    RoundPlace L l t j e ∧ Track L (extendRound t e) w.st ∧
    BEEP.pending (count l j - 6) e.segment.query = c.pending := by
  have hist := (round_track h hj start (by omega)).1
  obtain ⟨len,finish,v,r,hv,hr,he,hd⟩ := h.layout
  have a : val (e.segment.draw 0) = e.a := FE2.toE2_injective (congrArg Prod.fst e.pair).symm
  have b : val (e.segment.draw 1) = e.b := FE2.toE2_injective (congrArg Prod.snd e.pair).symm
  have cap : 6 ≤ count l j := by unfold count; split <;> omega
  obtain ⟨buf,pay⟩ := BEEP.slices (j := count l j-6) c.pending v r c.st (by omega) hr
  rw [← he] at buf pay
  have size : e.segment.query.size = 32 + (c.pending.size + (4+s.2.1.size)*16 + 8) := by
    rw [he,ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,hv,hr]
  refine ⟨⟨hist,by omega,by omega,?_⟩,hist.finish finish,buf⟩
  unfold BEEP.restore
  simp only [h.checks,a,b,pay,Array.toArray_toList,← hd]

end
end Trial.Entry.Opening.Trace
