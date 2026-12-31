import PublicTips76Copy
import PublicTips76Scan

namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

open Machine
open _root_.Trial.Entry (firstAnswer follow)
open _root_.Trial.Entry.ChainEnds (bytes_size bytes_exact)

open Machine.PolyLog (room pos)
open Lvm.FS

def next : XIR := .seq scan (copy 4)
def many : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq next (many n)

theorem next_static : SafeStage next ∧ hasOut next = false ∧ sizeIR next = 180 ∧
    ∀ t, cost next t = 85 + (t/5)*91 := by
  obtain ⟨_,ho,hz,hc⟩ := scan_static
  obtain ⟨wf,nl,_,out,sz,ct⟩ := copy_static 4
  have sc : SafeStage (copy 4) :=
    ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  refine ⟨safe.seq sc,?_⟩
  simp [next,hasOut,sizeIR,cost,ho,hz,hc,out,sz,ct]
  omega

theorem many_static (n : Nat) : SafeStage (many n) ∧ hasOut (many n) = false ∧
    sizeIR (many n) = 181*n+1 ∧ ∀ t, cost (many n) t = (86+(t/5)*91)*n+1 := by
  induction n with
  | zero =>
    refine ⟨⟨by simp [many,WF],fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (by simp [many,NoLoopT]) s⟩,?_⟩
    simp [many,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨w,o,z,h⟩ := next_static
    refine ⟨w.seq a,?_⟩
    simp [many,hasOut,sizeIR,cost,b,c,d,o,z,h,Nat.mul_succ]
    constructor <;> intros <;> omega

variable (c : Digest) (π : Proof) (L : Log)
  (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
  (ht : (extractorInput c π L).length ≤ 2 ^ 64) (clean : ¬ FullBad L)

include hp hq ht clean in
theorem next_sem (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {x : Nat} {d : Digest} (seen : firstAnswer L (Trial.bytes 32 x) = some d)
    (input : hasQuery s.M (Trial.bytes 32 x)) :
    let t := semXIR (crTape c π L) next s
    hasQuery t.M (Trial.bytes 32 (Trial.number ⟨d.toArray⟩)) ∧
    ∀ z, regs ≤ z → (z < ticketWord ∨ ticketWord+4 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨k, hk, eq⟩ := List.getElem_of_mem (Trial.Entry.Opening.Trace.Route.first_mem seen)
  have size : L[k].1.size = 32 := by rw [eq]; exact bytes_size _ _
  have unique : (L.map Prod.fst).Nodup := by
    by_contra hn
    exact clean (Or.inl hn)
  have hit := occurs_of_unique c π L ⟨k,hk⟩ hq ht (bytes_size 32 x) (congrArg Prod.fst eq) unique
  obtain ⟨hv,ptr,fr⟩ := scan_sem c π L hq ht (hp.trans_lt (by unfold outCap; decide)) s hs ⟨k,hk⟩ hit input
  have bd := room c π L hk ht
  rw [size] at bd
  obtain ⟨_,put,keep⟩ := copy_sem (crTape c π L) _ hv _ ptr 4
    (by rw [size_sem]; exact le_trans (by decide) hz) (by decide) bd
  dsimp only [next,semXIR_seq]
  refine ⟨?_,fun z hz' ho => (keep z hz' ho).trans (fr z hz')⟩
  rw [bytes_exact]
  intro i hi
  rw [put i hi,crTape,getD_toArray]
  have answer := tape_answer4 c π L (pL := posL π.size) rfl hk hi
  rw [size,eq] at answer
  exact answer

include hp hq ht clean in
theorem many_sem (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {n x : Nat} {xs : List Nat} (seen : follow L n x = some xs)
    (input : hasQuery s.M (Trial.bytes 32 x)) :
    let t := semXIR (crTape c π L) (many n) s
    hasQuery t.M (Trial.bytes 32 xs.toArray[n]!) ∧
    ∀ z, regs ≤ z → (z < ticketWord ∨ ticketWord+4 ≤ z) → rd t.M z = rd s.M z := by
  induction n generalizing s x xs with
  | zero =>
    simp [follow] at seen
    subst xs
    exact ⟨input,fun _ _ _ => rfl⟩
  | succ n ih =>
    simp only [follow,bind,Option.bind_eq_some_iff] at seen
    obtain ⟨d,hd,ys,hy,hx⟩ := seen
    change some (x::ys) = some xs at hx
    cases hx
    obtain ⟨mid,f⟩ := next_sem c π L hp hq ht clean s hs hz hd input
    have hu := inv_sem (crTape c π L) next_static.1.wf hs
    obtain ⟨tip,g⟩ := ih _ hu (by rw [size_sem]; exact hz) hy mid
    dsimp only [many,semXIR_seq]
    refine ⟨?_,fun z hz' ho => (g z hz' ho).trans (f z hz' ho)⟩
    simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
      List.getElem?_cons_succ] using tip

end Packed674.Columns14.PublicTips
