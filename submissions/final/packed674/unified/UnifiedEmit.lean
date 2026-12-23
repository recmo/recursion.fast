import UnifiedSchedule
import Lvm6Inner4Out
import PackedBundle0208
import RecursionFast.Library.Words

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def plan := planOnly4 shape.levels headerBytes schedule
def openings := opensOnly4 shape.levels schedule

/-- The first sponge block starts with T and the 7-byte seed query.
    All subsequent lengths are word aligned. -/
def spec : Plan4OutSpec where
  len0 := 984
  preBlks :=
    [(1, [(1,984),(4,544),(44,32),(1,104),(16,32),(1,168),(1,376),(4,32)]),
     (24, [(1,792),(14,72),(12,88)]),
     (1, [(8,72),(1,1064),(11,40),(1,440),(6,32),(1,88),(13,72),(12,88)]),
     (7, [(14,72),(12,88)]),
     (1, [(7,72),(1,88),(6,72),(1,1064),(16,40),(12,72),(1,136),(20,40),(21,72),
          (1,88),(22,72),(1,232),(2,40),(1,760),(1,32),(1,40),(32,32)]),
     (8, [(1,104),(1,32)]),
     (1, [(1,160),(4,544),(28,32),(1,72),(5,32),(1,40)])]
  midBlks := [(5, [(1,104),(1,32)]), (1, [(1,8304),(1,40),(3,32)])]
  postBlks := [(1, [(9,72)])]
  iOpen0 := 1158
  uOpen0 := 19305
  leafW0 := 194
  nLvls0 := 8
  pd0 := 1151
  a0Pd0 := 19246
  per0 := 5
  ht0 := 22
  nOpen0 := 27
  uMid := 29214
  iOpen1 := 1416
  uOpen1 := 30429
  leafW1 := 64
  nLvls1 := 7
  pd1 := 1412
  a0Pd1 := 30398
  per1 := 6
  ht1 := 20
  nOpen1 := 20
  uPost := 34749
  proofWords := 20801
  totalWords := 34875

theorem geometry : (plan.map Q.PE6.len == lengths) = true ∧ Q.hashedLen6 plan = 279000 ∧
    plan4OkB plan openings = true ∧ plan4OutOk plan spec = true := by decide +kernel

/-- One child can be reconstructed solely from the trace and signature
    region of the outer decoded stack. The underlying WHIR witness is absent. -/
def child (m : Mem) (tB sB : Nat) : Signed :=
  let tr := readTrace6 (blkLens spec.trBlks) (fun u => rd m (tB+u))
  ⟨reassemble4 plan tr, tr, sigOf (rd m) sB⟩

def twice (tB sB : Nat) : XIR :=
  .seq (child4OutIR spec tB sB) (child4OutIR spec tB sB)

theorem child_frame {m m' : Mem} {tB sB : Nat} (ht : regs ≤ tB) (hb : regs ≤ sB)
    (frame : ∀ x, regs ≤ x → rd m' x = rd m x) :
    child m' tB sB = child m tB sB := by
  have same : (fun u => rd m' (tB+u)) = (fun u => rd m (tB+u)) :=
    funext fun u => frame _ (by omega)
  unfold child
  rw [same]
  simp (disch := omega) only [sigOf,wsAt,frame]

private theorem duplicate (p : XIR) (v : Mem → Signed)
    (stable : ∀ {m m' : Mem}, (∀ x, regs ≤ x → rd m' x = rd m x) → v m' = v m)
    (run : ∀ (I : Array Word) (s : St), Inv s.M →
      (semXIR I p s).o.toList = s.o.toList ++ RecursionFast.signedWords (v s.M) ∧
      (∀ x, regs ≤ x → rd (semXIR I p s).M x = rd s.M x) ∧ Inv (semXIR I p s).M)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    (semXIR I (.seq p p) s).o.toList =
       s.o.toList ++ RecursionFast.signedWords (v s.M) ++ RecursionFast.signedWords (v s.M) := by
  obtain ⟨o,f,h⟩ := run I s hs
  rw [semXIR_seq,(run I _ h).1,o,stable f]

theorem twice_sem (I : Array Word) (s : St) (hs : Inv s.M) (tB sB : Nat)
    (ht : regs ≤ tB) (htw : tB + spec.totalWords < 2^40)
    (hb : regs ≤ sB) (hsw : sB + 597 < 2^64) :
    (semXIR I (twice tB sB) s).o.toList =
      s.o.toList ++ RecursionFast.signedWords (child s.M tB sB) ++ RecursionFast.signedWords (child s.M tB sB) := by
  unfold twice
  refine duplicate (child4OutIR spec tB sB) (fun m => child m tB sB) ?_ ?_ I s hs
  · intro m m' f
    exact child_frame ht hb f
  · intro i z hz
    unfold child
    exact child4OutIR_sem i geometry.2.2.2 z hz ht htw hb hsw

end Packed674.Unified.Emit
