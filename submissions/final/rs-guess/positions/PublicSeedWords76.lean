import PublicSeedWords76Ops

namespace Packed674.Columns14.PublicSeedWords
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PublicPrefix (tail59 tail_size number_le pack_at mix_limbs)
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

theorem combined (I : Array Word) (s : St) (hs : X.Inv s.M) (i : Nat) :
    let t := semXIR I (.blk (combine i)) s
    rd t.M 219 = toWord (denseBase+2024+i) ∧
    rd t.M 216 = (rd s.M 216 >>> (32:Nat)) + (rd s.M 217 <<< (32:Nat)) := by
  dsimp only
  rw [kc_blk_rd (by simp [combine,Prim.dst]) I s hs.1]
  simp [combine,kcEval,kcStep,upd,XOp.eval]

theorem write_sem (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (len : 19638 ≤ p.size)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32))
    (i : Nat) (hi : i < 9) :
    let t := semXIR (crTape c p L) (write i) s
    rd t.M (denseBase+2024+i) =
      (packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0 ∧
    ∀ z, regs ≤ z → z ≠ denseBase+2024+i → rd t.M z = rd s.M z := by
  let I := crTape c p L
  let u := semXIR I (fetch 216 i) s
  let v := semXIR I (fetch 217 (i+1)) u
  let w := semXIR I (.blk (combine i)) v
  obtain ⟨a,_,_,lo,_,_,_⟩ := fetch_static 216 i (.inl rfl)
  obtain ⟨b,_,_,lo',nw,_,_⟩ := fetch_static 217 (i+1) (.inr rfl)
  have wf : WF (.blk (combine i)) := by simp +decide [WF,combine,Prim.dst]
  have frameM : Lo (.blk (combine i)) := by simp +decide [Lo,combine,Prim.dst,regs]
  have hu : X.Inv u.M := inv_sem I a hs
  have hv : X.Inv v.M := inv_sem I b hu
  have hw : X.Inv w.M := inv_sem I wf hv
  obtain ⟨addr,sum⟩ := combined I v hv i
  have old := fetch_sem c p L s hs low 216 i (.inl rfl)
  have nxt := fetch_sem c p L u hu ((hframe I _ s lo _ (by decide : regs ≤ denseBase+2032)).trans low)
    217 (i+1) (.inr rfl)
  have kept : rd v.M 216 = rd u.M 216 := frame I _ u b hu _ (by decide) nw
  have hr : regs ≤ denseBase := by decide
  have big : denseBase+2024+i < XB.mem6B := by
    have := (by decide : denseBase+2033 ≤ XB.mem6B)
    omega
  obtain ⟨out,other,_⟩ := store_sem I w hw (by decide) (by decide : 216 ≠ cTmp) addr
    (by omega) (big.trans (by decide)) (by unfold w v u;rw [size_sem,size_sem,size_sem]; exact big.trans_le hz)
  dsimp only [write,semXIR_seq]
  refine ⟨out.trans ?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [sum,kept,mix,old,nxt]
    exact packed c p len i hi
  · intro z hz' ne
    exact (other z ne (by unfold regs at hz';unfold cTmp;omega)).trans
      ((hframe I _ v frameM z hz').trans ((hframe I _ u lo' z hz').trans (hframe I _ s lo z hz')))

/-- Write the words in increasing order so that the low wire limb
remains available until the ninth and final store. -/
def words : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (words n) (write n)

theorem words_static (n : Nat) :
    WF (words n) ∧ NoLoopT (words n) ∧ hasOut (words n) = false ∧
    sizeIR (words n) ≤ 33*n+1 ∧ ∀ t, cost (words n) t ≤ 33*n+1 := by
  induction n with
  | zero => simp [words,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨a,b,c,x,y⟩ := ih
    obtain ⟨d,e,f,u,v⟩ := write_static n
    refine ⟨⟨a,d⟩,⟨b,e⟩,?_,?_,?_⟩
    · simp [words,hasOut,c,f]
    · simp only [words,sizeIR]; omega
    · intro t
      specialize y t
      specialize v t
      simp only [words,cost]; omega

theorem words_run (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (len : 19638 ≤ p.size)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32))
    (n : Nat) (hn : n ≤ 9) :
    let t := semXIR (crTape c p L) (words n) s
    (∀ i < n, rd t.M (denseBase+2024+i) =
      (packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase+2024 ∨ denseBase+2024+n ≤ z) → rd t.M z = rd s.M z := by
  have hr : regs ≤ denseBase := by decide
  induction n with
  | zero => exact ⟨by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨prev,frame⟩ := ih (by omega)
    let u := semXIR (crTape c p L) (words n) s
    have hu : X.Inv u.M := inv_sem _ (words_static n).1 hs
    obtain ⟨out,keep⟩ := write_sem c p L u hu (by unfold u; rw [size_sem]; exact hz) len
      ((frame _ (by decide : regs ≤ denseBase+2032) (by omega)).trans low) n hn
    dsimp only [words,semXIR_seq]
    refine ⟨fun i hi => ?_,fun z hz' ho => (keep z hz' (by omega)).trans (frame z hz' (by omega))⟩
    by_cases h : i = n
    · subst i; exact out
    · exact (keep _ (by omega) (by omega)).trans (prev i (by omega))

def code : XIR := words 9

theorem static : WF code ∧ NoLoopT code ∧ hasOut code = false ∧
    sizeIR code ≤ 3500 ∧ ∀ t, cost code t ≤ 6000 := by
  obtain ⟨a,b,c,x,y⟩ := words_static 9
  exact ⟨a,b,c,x.trans (by decide),fun t => (y t).trans (by decide)⟩

theorem run (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (len : 19638 ≤ p.size)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32)) :
    let t := semXIR (crTape c p L) code s
    (∀ i < 9, rd t.M (denseBase+2024+i) =
      (packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase+2024 ∨ denseBase+2033 ≤ z) → rd t.M z = rd s.M z :=
  words_run c p L s hs hz len low 9 le_rfl

end Packed674.Columns14.PublicSeedWords
