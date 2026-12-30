import RadiusL2Hit

namespace RadiusL2.Numeric
open RadiusShorten RadiusCollect
noncomputable section

structure Mask where
  t : ℕ
  w : ℕ
  q : ℕ
  j : ℕ
  r : ℕ
  s : ℕ

namespace Mask
variable (M : Mask)

def H := high M.t M.r M.s
def beta : ℤ := 13186891
def F := log Q (101+M.w)
def L := log M.r M.s
def pair := M.F+log (M.q*S) (M.j*M.H)+2*M.L+(M.t:ℤ)*log M.s (M.s+M.r)-2*beta
def clip := M.F+M.L-beta
def base := (2752512:ℕ)*log M.j (M.j+M.q) + (101*(M.t-1):ℕ)*log M.w Q

def valid : Prop :=
  0 < M.t ∧ 0 < M.w ∧ M.w ≤ Q ∧ 0 < M.q ∧ 0 < M.j ∧ 0 < M.r ∧ 0 < M.s ∧ 0 < M.H ∧
  M.s ≤ M.r*Q ∧ M.s+M.r ≤ M.s*Q ∧ M.j+M.q ≤ M.j*Q ∧
  M.j*M.H ≤ M.q*S*Q ∧ 0 ≤ M.pair ∧ 0 ≤ M.clip ∧ M.pair+2*beta+M.clip ≤ 132*U

instance : Decidable M.valid := by unfold valid; infer_instance

def v : RadiusShorten.Terms := ⟨M.s,M.r,13186891,0⟩
def z := ((M.q*S:ℕ):ℝ)/(M.j*M.H:ℕ)
variable {M}

def rates (h : M.valid) : Rates :=
  ⟨⟨101,[],fun _ _ _ => false⟩,by decide,M.w,0,0,h.2.1,h.2.2.1⟩

theorem op (h : M.valid) : 0 < M.v.odds := by
  obtain ⟨_,_,_,_,_,hr,hs,_⟩ := h
  unfold v Terms.odds
  dsimp
  positivity

theorem zp (h : M.valid) : 0 < M.z := by
  obtain ⟨_,_,_,hq,hj,_,_,hp,_⟩ := h
  unfold z S
  positivity

theorem lower (h : M.valid) : val M.F ≤ bits (rates h).factor := by
  have hw := h.2.2.1
  have le : 101+M.w ≤ Q*Q := by unfold Q at *; omega
  have g := quote (by positivity) le
  rw [show (Q:ℝ) = 2^64 by rw [Q,Nat.cast_pow,Nat.cast_ofNat],Nat.cast_add,
    Nat.cast_ofNat] at g
  exact g

theorem rank (h : M.valid) : bits (rates h).rho ≤ -val (log M.w Q) := by
  have hw := h.2.1
  have hq : 0 < Q := by decide
  have e := quote hq (Nat.le_mul_of_pos_left Q hw)
  change bits ((2:ℝ)^64/M.w) ≤ _
  rw [← show (Q:ℝ) = 2^64 by rw [Q,Nat.cast_pow,Nat.cast_ofNat]]
  rw [bits_div (by positivity) (by positivity)]
  rw [bits_div (by positivity) (by positivity)] at e
  linarith only [e]

theorem pair_le (h : M.valid) :
    val M.pair+2*val beta ≤ val M.F + bits M.z + 2*bits M.v.odds -
      M.t*bits (1+M.v.odds) ∧ val M.clip+val beta ≤ val M.F+bits M.v.odds := by
  have hop := op h
  obtain ⟨_,_,_,_,hj,hr,hs,hp,ho,hm,_,hz,_⟩ := h
  have a : val M.L ≤ bits M.v.odds := quote hs ho
  have b : val (log (M.q*S) (M.j*M.H)) ≤ bits M.z := quote (by positivity) hz
  have e := quote (by positivity) hm
  rw [show (M.s:ℝ)/↑(M.s+M.r) = 1/(1+M.v.odds) by
        change _ = 1/(1+(M.r:ℝ)/M.s)
        rw [Nat.cast_add]; field_simp,
      bits_div (by norm_num) (by positivity),
      bits_one,zero_sub] at e
  rw [pair,clip,show 2*M.L = M.L+M.L by ring,show 2*beta = beta+beta by ring]
  simp only [val_sub,val_add,val_mul]
  constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) M.t)]

end Mask
end
end RadiusL2.Numeric
