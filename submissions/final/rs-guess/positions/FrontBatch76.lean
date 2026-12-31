import GridStart76
import OpeningTrace76Keyed
import OpeningTrace76Verified
import HeaderWords76

namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

inductive Recorded (raw : Proof) : NS → NS → List Nat → Log → Prop
  | nil {s} : Recorded raw s s [] []
  | rd {s z w ws xs} (nz : w ≠ 0) (bound : s.off+w ≤ raw.size)
      (next : Recorded raw (Grid.pushRead raw s w) z ws xs) : Recorded raw s z (w::ws) xs
  | draw {s z d ws xs} (next : Recorded raw (Grid.pushDraw s d) z ws xs) :
      Recorded raw s z (0::ws) ((Grid.query s,d)::xs)

def WireReady (pre : Log) (wire : ByteArray) (a b : Array Nat) : Prop :=
  let p := unpack 20 20 (number wire)
  ∃ x y, follow pre 6 p.1 = some x ∧ follow pre 3 p.2 = some y ∧
    a = x.toArray ∧ b = y.toArray

structure Claim where
  result : Capture.Result
  target : FE2
  root : Digest
  samples : Array Sample

def start (buf : ByteArray) (d : Digest) : NS := ⟨120,buf,d,[],[],[],0⟩

def Fits (vk : Digest) (t : DynamicMatrix.Template) (pre hist : Log) (cl : Claim) : Prop :=
  ∃ (wire : ByteArray) (stmt d e : Digest) (a b : Array Nat) (raw f : Proof) (z : NS)
      (seed : Log) (last : Digest) (xs : Log),
    Slot hist 1 (digestBytes d ++ Entry.boundSeed true stmt wire a b) e ∧
    WireReady pre wire a b ∧ Transcript.front vk stmt raw = some f ∧
    f.size = Columns14.Internal.logicalSize ∧
    (Initial.targets raw).size = 112 ∧
    seed.length = 37 ∧ hist = xs.reverse ++ seed ∧
    Slot hist 36 (Machine.Chain.queryAt hist 36) last ∧
    Recorded f (start (Initial.targets raw) last) z
      (Columns14.Internal.schedule.flatMap Grid.atoms) xs ∧
    Capture.shared (DynamicMatrix.evaluate t a b) f z.acc.reverse = some (cl.result,[]) ∧
    cl.target = Capture.target stmt f cl.result ∧
    cl.root = rootAt .first hist ∧
    cl.samples = (Initial.build raw (List.ofFn (drawsAt hist 2 35)).toArray last).samples

theorem price (T : Tup E2 4) (cl : Claim) (v : ByteArray) :
    (mixLoss T (Bridge.placed (Public.allTerms cl.result)) cl.target.toE2 v).card * 2^128 ≤
      4 * (2^128)^1 := by
  have := mixLoss_bound T (Bridge.placed (Public.allTerms cl.result)) cl.target.toE2 v
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (by omega)

def test (vk : Digest) (t : DynamicMatrix.Template) (X : Coordinates)
    (pre : Log) (q : ByteArray) (hist : Log) : Opening76Domain.Ordinary :=
  if h : ∃ cl, Fits vk t pre hist cl then
    let cl := h.choose
    let T := message X .first (frozenPrefix pre cl.root) cl.root cl.samples
    Opening76Domain.fields (n := 0) 4 _ (price T cl (q.extract 32 80))
  else Opening76Domain.skip

theorem batch_eq {n : Nat} {x : Fin n → Word} {raw : Fin n → ByteArray}
    {cs : List Sample} {T : Tup E2 4} {r : Capture.Result} {target lambda : FE2}
    {initial : Digest × Array Sample} {v : ByteArray}
    (cand : Domain.Candidate x raw 69000
      (frontWeight (Bridge.placed (Public.allTerms r)) lambda.toE2)
      (Columns14.Reader.start initial target v lambda).target.toE2 cs T) :
    firstBatch target.toE2 v lambda.toE2 =
      frontWeight (Bridge.placed (Public.allTerms r)) lambda.toE2 T :=
  (cand.1.trans (initialBatch target v lambda)).symm

end
end Trial.Entry.Opening.Trace.Route.FirstBatch
