import Matrix
import Chain
import Replay

namespace Trial
open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm6 Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {c : Ctx} {M : Mem} {P : List PE6} {o : Open4Q} {ds : Array Nat} {pt : Ptr}

/-- The gate binds all 256 bits, including the two words unused for sampling. -/
theorem route_words (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {j l : Nat} (hj : j < ds.size) (hl : l < 4) :
    M.k (ansLane6 P (o.pd0+j) + l) = kOf (ds[j]! >>> (64*l)) := by
  unfold route at h
  obtain ⟨_,hd,_⟩ := ok_bind h
  obtain ⟨_,hw⟩ := ok_forN hd j hj
  obtain ⟨_,hw⟩ := ok_forN hw l hl
  exact assertEqK_spec' hw on

def StreamAt (M : Mem) (P : List PE6) (o : Open4Q) (n : Nat) (ws : List Word) :=
  ∀ j < n, ∀ l < 4,
    let a := ansLane6 P (o.pd0+j) + l
    M.k a = laneK ws a

theorem route_bits (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {ws : List Word} (read : StreamAt M P o ds.size ws)
    {j n : Nat} (hj : j < ds.size) (hn : n < 256) :
    ansBit6 P ws (o.pd0+j) n = ds[j]!.testBit n := by
  have hl : n / 64 < 4 := by omega
  have hw := route_words h on hj hl
  rw [read j hj _ hl] at hw
  have hv := congrArg (fun x : FK => x.val.toNat) hw
  change QLink.lw ws (ansLane6 P (o.pd0+j) + n / 64) =
    (ds[j]! >>> (64*(n/64))) % 2^64 at hv
  rw [ansBit6, hv, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
  simp [Nat.mod_lt n (by decide : 0 < 64)]

theorem position_at {j : Nat} (hj : j < o.t) :
    (positions o ds)[j]! = (ds[j/o.per]! >>> (j%o.per*o.h)) % 2^o.h := by
  unfold positions
  rw [getElem!_pos _ _ (by simpa using hj), Array.getElem_map, Array.getElem_range]

theorem route_digit (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {ws : List Word} (read : StreamAt M P o ds.size ws)
    {j : Nat} (hj : j < o.t) (hd : j/o.per < ds.size)
    (fit : j%o.per*o.h + o.h ≤ 128) (s k : Nat) (hk : s+k ≤ o.h) :
    ((positions o ds)[j]! >>> s) % 2^k =
    posL6 P ws (o.pd0+j/o.per) (j%o.per*o.h+s) k := by
  rw [position_at hj, posL6_eq P ws ds[j/o.per]! _ _ k
    (fun n _ hn => route_bits h on read hd (by omega))]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_assoc]
  by_cases hi : i < k
  · simp [hi, show s+i < o.h by omega]
  · simp [hi]

theorem route_sound (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {ws : List Word} (read : StreamAt M P o ds.size ws)
    {j : Nat} (hj : j < o.t) (hd : j/o.per < ds.size)
    (fit : j%o.per*o.h + o.h ≤ 128)
    (hp : 1 ≤ o.path4) (hh : o.h = 2 * o.path4 + 6) :
    M.k (eLane6 P o.i0 + posStride4 o * j) = kOf o.row ∧
    (∀ l < 4,
      M.k (eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j + nodeStride4 * (o.path4 - 1) + 17 + l) =
        M.k (eLane6 P o.ce + 5 +
          capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l)) ∧
    (∀ lvl < o.path4,
      let leafW := eLane6 P o.i0 + posStride4 o * j
      let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
      let prevW := if lvl = 0 then leafW + 1 + o.row / 8
                   else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
      let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
      M.k nodeW = kOf nodePayloadBytes4W ∧
      ∀ l < 4, M.k (prevW + l) = M.k (nodeW + 1 + 4 * slot + l)) := by
  have digit := route_digit h on read hj hd fit
  unfold route at h
  obtain ⟨_,_,hr⟩ := ok_bind h
  obtain ⟨_,hr,_⟩ := ok_bind hr
  obtain ⟨_,hr⟩ := ok_forN hr j hj
  obtain ⟨_,hl,hr⟩ := ok_bind hr
  obtain ⟨_,hn,hc⟩ := ok_bind hr
  have mul := Nat.mul_comm j (posStride4 o)
  refine ⟨?_,?_,?_⟩
  · rw [← mul]
    exact assertEqK_spec' hl on
  · intro l hlt
    obtain ⟨_,he⟩ := ok_forN hc l hlt
    have top := digit (2*o.path4) 6 (by omega)
    rw [Nat.mod_eq_of_lt] at top
    · rw [← top, ← mul]
      have eq := assertEqKK_spec he.1 he.2 on
      rw [show eLane6 P o.i0 + (5 + o.row / 8) + j * posStride4 o +
            nodeStride4 * (o.path4 - 1) + 17 + l =
          eLane6 P o.i0 + j * posStride4 o + 5 + o.row / 8 + 21*o.path4 - 4 + l by
            unfold nodeStride4; omega]
      exact eq
    · rw [position_at hj, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity),
        ← Nat.pow_add, Nat.add_comm 6, ← hh]
      exact Nat.mod_lt _ (by positivity)
  · intro lvl hlt
    obtain ⟨_,hn⟩ := ok_forN hn lvl hlt
    obtain ⟨_,hv,he⟩ := ok_bind hn
    dsimp only
    rw [← mul, ← digit (2*lvl) 2 (by omega)]
    have addr : eLane6 P o.i0 + j * posStride4 o + (5 + o.row/8) + nodeStride4 * lvl =
        eLane6 P o.i0 + j * posStride4 o + 5 + o.row/8 + lvl*21 := by
      unfold nodeStride4; omega
    rw [addr]
    refine ⟨assertEqK_spec' hv on, ?_⟩
    intro l hl
    obtain ⟨_,he⟩ := ok_forN he l hl
    have eq := assertEqKK_spec he.1 he.2 on
    generalize eLane6 P o.i0 + j * posStride4 o = x at *
    unfold nodeStride4
    split <;> convert eq using 3 <;> omega

end Trial
