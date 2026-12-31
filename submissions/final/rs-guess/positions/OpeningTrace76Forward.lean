import OpeningTrace76History
import OpeningTrace76Fixed
import RecoveredProbes

-- Public first-block analogue of the BEEP.forward invariant.
namespace Trial.Entry.Opening.Trace.First
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {n : Nat} (D : Fin n ↪ E2) (d A : Nat)
def tail2 : ProbePath 0 9 := .last 171977
def tail1 : ProbePath 1 9 := .step 0 1 57318 tail2
def tail0 : ProbePath 2 8 := .step 1 1 57318 tail1

def seedLoss (s : State n 4) :=
  window (packProbes 3 7) (bad D d RecoveredProbes.first s.word (A+1))
def loss0 (s : State n 4) (r : RoundData) :=
  stepWindow D d (A+1) (k := 7) 1 57318 tail0 s r
def loss1 (s : State n 3) (r : RoundData) :=
  stepWindow D d (A+2) (k := 8) 1 57318 tail1 s r
def loss2 (s : State n 2) (r : RoundData) :=
  fixedWindow D d (A+3) (k := 9) 1 57318 tail2 s r
def loss3 (s : State n 1) (r : RoundData) :=
  finalWindow D d (A+4) 9 171977 s r

theorem cards (s : State n 4) (t : State n 3) (u : State n 2) (v : State n 1) (r : RoundData) :
    (loss0 D d A s r).card * 2^128 ≤ priceAt .first 0 * (2^128)^6 ∧
    (loss1 D d A t r).card * 2^128 ≤ priceAt .first 1 * (2^128)^5 ∧
    (loss2 D d A u r).card * 2^128 ≤ priceAt .first 2 * (2^128)^2 ∧
    (loss3 D d A v r).card * 2^128 ≤ priceAt .first 3 * (2^128)^2 :=
  ⟨step_card D d (A+1) (k := 7) 1 57318 tail0 s r,
   step_card D d (A+2) (k := 8) 1 57318 tail1 t r,
   fixed_card D d (A+3) (k := 9) 1 57318 tail2 u r,
   final_card D d (A+4) 9 171977 v r⟩

def after {m k : Nat} (s : State n (m+1)) (r : Round k) :=
  shift D d A s r.data r.a r.b

def scheduled (L : Log) (p : Plan) (s : State n 4) (b : First) : Prop :=
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  (∃ events, seedLoss D d A s ⊆ events ∧
    b.seed.Assigned L p (Opening.seedPrice .first) events) ∧
  b.first.segment.Assigned L p (priceAt .first 0) (loss0 D d A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt .first 1) (loss1 D d A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt .first 2) (loss2 D d A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt .first 3) (loss3 D d A v b.last.data)

def finish (s : State n 4) (b : First) :=
  after D d (A+4) (after D d (A+3) (after D d (A+2) (after D d (A+1) s b.first)
    b.second) b.third) b.last

theorem forward (s : State n 4) (b : First) {L : Log} {p : Plan}
    {current : PartialOpening} {a : Pairs} (obs : b.logged L current a)
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : scheduled D d A L p s b)
    (start : safe D d A s b.first.data.cs) :
    safe D d (A+4) (finish D d A s b) b.last.out := by
  obtain ⟨seed,_,_,first,second,third,last,_⟩ := obs
  obtain ⟨⟨events,sub,seedAssigned⟩,test₀,test₁,test₂,test₃⟩ := assigned
  have clear : b.seed.fields ∉ seedLoss D d A s :=
    fun h => Segment.clear seed clean live seedAssigned (sub h)
  rw [seedLoss,mem_window] at clear
  have ready : prepared D d (A+1) s b.first.data RecoveredProbes.first := ⟨_,clear,b.probes⟩
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (A+1) (k := 7) 1 57318 tail0 s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (A+2) (k := 8) 1 57318 tail1 t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := fixed_clear D d (A+3) (k := 9) 1 57318 tail2 u
    b.third.data b.last.data _ _ _ b.third.pair [] (by rw [List.append_nil]; exact b.link₂)
    (fun i => Fin.elim0 i) i₂ h₂ (Segment.clear third clean live test₂)
  exact final_clear D d (A+4) 9 171977 v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)

end
end Trial.Entry.Opening.Trace.First
