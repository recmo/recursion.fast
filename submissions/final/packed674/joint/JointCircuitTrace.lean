import JointCircuitComponents

namespace Packed674.JointInner.Circuit

open RecursionFast LeanVM.Parameters Lvm Lvm.QSig Lvm.Bits Lvm.KSponge Lvm.QLink
open Lvm6 Lvm6.SPB Lvm6.Tower32 Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm6.NodeB
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

/-- Convert the little-endian word stream to the byte read by the sponge. -/
theorem physical_byte {ws : List Word} {q : Stack} {base bound : Nat}
    (h : ∀ i < bound, ws.getD i 0 = BF64.toBitVec (q (base + i))) (p : Nat) (hp : p < 8 * bound) :
    (wordsBytes ws).getD p 0 = byteW (K.lane (q (base+p/8))) (p%8) := by
  have hb : p%8 < 8 := Nat.mod_lt p (by decide)
  have he := byte_of_lane ws (p/8) (p%8) hb
  rw [Nat.div_add_mod] at he
  rw [he, lw, h _ (by omega)]
  apply UInt8.toNat_inj.mp
  rw [byteW, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hmod : (8 * (p%8)).toUInt64.toNat % 64 = 8 * (p%8) := by
    interval_cases (p%8) <;> decide
  rw [hmod, show (2 : Nat)^(8 * (p%8)) = 256^(p%8) by rw [show (256 : Nat) = 2^8 by decide, ← pow_mul]]
  simp [Nat.toUInt8, K.lane]

def readByte (q : Stack) (p : Nat) := Lvm.KG.msgBytes (msg q) (p/136) (p%136)

theorem read_stream {q : Stack} (p : Nat) (hp : p < 374272) :
    readByte q p = byteW (K.lane (streamWord q (p/8))) (p%8) := by
  unfold readByte Lvm.KG.msgBytes msg
  rw [ite_eq_left (by omega), show 17 * (p/136) + p%136/8 = p/8 by omega,
      show p%136%8 = p%8 by omega]
  rfl

theorem read_a {q : Stack} {ws : List Word}
    (h : ∀ i < 19771, ws.getD i 0 = BF64.toBitVec (q (29*2^15+i)))
    (p : Nat) (hp : p < 158064) :
    readByte q p = (wordsBytes ws).getD p 0 := by
  rw [read_stream p (by omega), streamWord, ite_eq_left (by omega), physical_byte h p (by omega)]

theorem read_b {q : Stack} {ws : List Word}
    (h : ∀ i < 27072, ws.getD i 0 = BF64.toBitVec (q (30*2^15+i)))
    (p : Nat) (hlo : 158064 ≤ p) (hp : p < 374256) :
    readByte q p = (wordsBytes ws).getD (p-158064+1) 0 := by
  rw [read_stream p (by omega), streamWord, ite_eq_right (by omega), ite_eq_left (by omega),
    physical_byte h _ (by omega)]
  dsimp only
  rw [Lvm.KG.lane_ofLane]
  have hs := Lvm.Wots.byte_shift (r := 7) (by decide) (by decide)
    (K.lane (q (30*2^15 + (p/8 - 19758)))) (K.lane (q (30*2^15 + (p/8 - 19758) + 1)))
    (t := p%8) (by omega)
  refine hs.trans ?_
  split
  · rw [show (p-158064+1)/8 = p/8-19758 by omega, show (p-158064+1)%8 = p%8+8-7 by omega]
  · rw [show 30*2^15 + (p-158064+1)/8 = 30*2^15+(p/8-19758)+1 by omega,
        show (p-158064+1)%8 = p%8-7 by omega]

theorem padding {q : Stack} {ws a : List Word}
    (ha : ∀ i < 19771, a.getD i 0 = BF64.toBitVec (q (29*2^15+i)))
    (pa : PadOkB (wordsBytes a) 158064)
    (h : ∀ i < 27072, ws.getD i 0 = BF64.toBitVec (q (30*2^15+i)))
    (hp : PadOkB (wordsBytes ws) 216192) :
    PadOk (Lvm.KG.msgBytes (msg q)) 374255 := by
  intro p hlo hhi
  change p < 374272 at hhi
  change readByte q p = _
  rcases eq_or_ne p 374255 with rfl | hn
  · rw [read_b h _ (by decide) (by decide), hp _ (by decide) (by decide)]
    decide
  rw [read_stream p hhi, streamWord, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h256 : 374256 ≤ p := by omega
  rw [ite_eq_left (by omega), ← show (p - 216104) / 8 = p / 8 - 27013 by omega,
    ← show (p - 216104) % 8 = p % 8 by omega, ← physical_byte ha _ (by omega),
    pa _ (by omega) (by change p - 216104 < 158168; omega)]
  interval_cases p <;> decide

private theorem stream_ext (f : Nat → Nat → UInt8) (n : Nat) (bs : List UInt8)
    (hlen : bs.length = n)
    (h : ∀ i < n, f (i/136) (i%136) = bs.getD i 0) : streamOf f n = bs := by
  apply List.ext_getElem (by rw [streamOf_length, hlen])
  intro i hi hj
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj]
  rw [streamOf_length] at hi
  rw [streamOf_getD _ _ hi]
  exact h i hi

private theorem join_generic (n m len : Nat) (hl : len = n + m - 1) (hm : 0 < m)
    (f : Nat → Nat → UInt8) {a b : List UInt8} {x y : Trace}
    (ha : ∀ i < n, f (i/136) (i%136) = a.getD i 0)
    (hb : ∀ i, n ≤ i → i < len → f (i/136) (i%136) = b.getD (i-n+1) 0)
    (ea : a.take n = tagTrace :: traceBytes x)
    (eb : b.take m = tagTrace :: traceBytes y)
    (la : n ≤ a.length) (lb : m ≤ b.length) :
    streamOf f len = tagTrace :: traceBytes (x ++ y) := by
  have xa : (tagTrace :: traceBytes x).length = n := by
    rw [← ea, List.length_take, Nat.min_eq_left la]
  have yb : (traceBytes y).length = m-1 := by
    have hh := congrArg List.length eb
    rw [List.length_take, Nat.min_eq_left lb, List.length_cons] at hh
    omega
  have app : tagTrace :: traceBytes (x ++ y) = (tagTrace :: traceBytes x) ++ traceBytes y := by
    simp [traceBytes]
  rw [app]
  apply stream_ext _ _ _ (by rw [List.length_append, xa, yb]; omega)
  intro i hi
  by_cases h : i < n
  · rw [ha i h, List.getD_append _ _ _ _ (by omega), ← ea]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h]
  · have he := congrArg (fun l : List UInt8 => l.getD (i-n+1) 0) eb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left (show i-n+1 < m by omega), List.getElem?_cons_succ] at he
    rw [hb i (by omega) (by omega), List.getD_append_right _ _ _ _ (by omega), xa]
    simpa only [List.getD_eq_getElem?_getD] using he

theorem joined_stream {q : Stack} {a b : List Word} {x y : Trace}
    (ha : ∀ i < 19771, a.getD i 0 = BF64.toBitVec (q (29*2^15+i)))
    (hb : ∀ i < 27072, b.getD i 0 = BF64.toBitVec (q (30*2^15+i)))
    (ea : (wordsBytes a).take 158064 = tagTrace :: traceBytes x)
    (eb : (wordsBytes b).take 216192 = tagTrace :: traceBytes y)
    (la : 158064 ≤ (wordsBytes a).length) (lb : 216192 ≤ (wordsBytes b).length) :
    streamOf (Lvm.KG.msgBytes (msg q)) 374255 = tagTrace :: traceBytes (x ++ y) := by
  exact join_generic 158064 216192 374255 rfl (by decide) _
    (read_a ha) (fun i h1 h2 => read_b hb i h1 (by omega)) ea eb la lb

end Packed674.JointInner.Circuit
