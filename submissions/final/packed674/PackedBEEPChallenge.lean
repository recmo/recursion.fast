import PackedBEEPRootTrail

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {m p : Nat} {s : Digest} {v : Proof}

def digestAt (t : Log) (p : Nat) : Digest := (t.reverse[p]?.getD default).2

def pairAt (t : Log) (p : Nat) : FE2 × FE2 :=
  (val (digestAt t p),val (digestAt t (p+1)))

def challengesAt (t : Log) (p : Nat) :=
  Array.ofFn fun i : Fin 4 => pairAt t (p+delta i.val)

theorem Trail.digestAt (h : Trail L v t m s) (hi : p < m) {d : Digest}
    (a : fmAns (target v) zeroDL L p = some d) : Chain.digestAt t p = d := by
  obtain ⟨z,u,hz,hu⟩ := h.data p hi
  rw [Chain.digestAt,hz,Option.getD_some]
  exact Option.some.inj (hu.symm.trans a)

theorem Trail.pairAt (h : Trail L v t m s) (hi : p+1 < m) {ab : FE2 × FE2}
    (a : Queried L v p ab) : Chain.pairAt t p = ab := by
  obtain ⟨d,e,hd,he,ha,hb⟩ := a
  rw [Chain.pairAt,h.digestAt (by omega) hd,h.digestAt hi he]
  exact Prod.ext (FE2.toE2_injective ha) (FE2.toE2_injective hb)

theorem Trail.challengesAt (h : Trail L v t m s) (hi : p+17 ≤ m)
    {cs : Array (FE2 × FE2)} (a : Captured L v p cs) : Chain.challengesAt t p = cs := by
  apply Array.ext
  · rw [Chain.challengesAt,Array.size_ofFn,a.1]
  intro i _ hi'
  let j : Fin 4 := ⟨i,by rw [← a.1]; exact hi'⟩
  have small : delta j.val ≤ 15 := by generalize j = j'; fin_cases j' <;> decide
  have e := h.pairAt (p := p+delta j.val) (by omega) (a.2 j)
  simp only [Chain.challengesAt,Array.getElem_ofFn]
  exact e.trans (getElem!_pos cs i hi')

end
end Packed674.Machine.Chain
