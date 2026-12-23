import SparsePages
import UnifiedDotPrepared

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Keep each page's low coordinates and interpolate the page values at
    their new physical addresses. -/
def reindex (f : List FE2 → FE2) (p : List FE2) :=
  ∑ d ∈ range 256, eqAtFB (p.drop 13) (SparsePages.dst d) * f (p.take 13 ++ bitsF d 8)

theorem sparse_bits (i : Nat) : ∀ a b : Nat, (bitsF i (a+b) : List FE2) =
    bitsF i a ++ bitsF (i / 2^a) b := by
  intro a
  induction a generalizing i with
  | zero => intro; simp [bitsF]
  | succ a ih =>
    intro b
    rw [show a+1+b=a+b+1 by omega,bitsF,bitsF,ih (i/2) b,
      Nat.div_div_eq_div_mul,← pow_succ']
    rfl

theorem sparse_shift : ∀ m n a : Nat, (bitsF (n+2^m*a) m : List FE2) = bitsF n m
  | 0, _, _ => rfl
  | m+1,n,a => by
    have e : 2^(m+1)*a = 2*(2^m*a) := by ring
    rw [bitsF,bitsF,show (n+2^(m+1)*a)%2=n%2 by omega,
      show (n+2^(m+1)*a)/2=n/2+2^m*a by omega,sparse_shift m (n/2) a]

theorem reindex_cube (f : List FE2 → FE2) (i : Nat) (hi : i < 2^21) :
    reindex f (bitsF i 21) = f (bitsF (SparsePages.move SparsePages.src 8192 i) 21) := by
  let a := i/8192
  have ha : a < 256 := by unfold a; omega
  have hs : SparsePages.src a < 256 := (SparsePages.pages ⟨a,ha⟩).2.1
  have he : SparsePages.dst (SparsePages.src a) = a := (SparsePages.pages ⟨a,ha⟩).2.2.2.1
  have h (d : Nat) (hd : d < 256) :
      eqAtFB ((bitsF i 21).drop 13) (SparsePages.dst d) =
        if SparsePages.dst d = a then 1 else 0 := by
    rw [sparse_bits i 13 8,List.drop_left' (bitsF_length i 13),eqAtFB_eq]
    exact eqAtF_bitsF_lt (m:=8) ha (SparsePages.pages ⟨d,hd⟩).1
  rw [reindex,sum_eq_single (SparsePages.src a)]
  · rw [h _ hs,ite_eq_left he,one_mul,sparse_bits i 13 8,List.take_left' (bitsF_length i 13),
      sparse_bits (SparsePages.move _ _ i) 13 8]
    change f (bitsF i 13 ++ bitsF (SparsePages.src a) 8) =
      f (bitsF (SparsePages.src a * 8192+i%8192) 13 ++ bitsF ((SparsePages.src a * 8192+i%8192)/8192) 8)
    rw [show (SparsePages.src a * 8192+i%8192)/8192=SparsePages.src a by omega,
      show SparsePages.src a * 8192+i%8192=i%8192+2^13*SparsePages.src a by omega,
      sparse_shift,← sparse_shift 13 (i%8192) (i/8192),
      show i%8192+2^13*(i/8192)=i by omega]
  · intro d hd hn
    have hu : SparsePages.src (SparsePages.dst d) = d := (SparsePages.pages ⟨d,mem_range.mp hd⟩).2.2.1
    rw [h d (mem_range.mp hd),ite_eq_right (fun e => hn (hu.symm.trans (congrArg _ e))),zero_mul]
  · exact fun hn => absurd (mem_range.mpr hs) hn

end Packed674.Unified.Terminal.Grid
