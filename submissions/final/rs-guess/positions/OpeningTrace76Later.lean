import OpeningTrace76Forward

-- Middle and last block analogue of the BEEP.forward invariant.
namespace Trial.Entry.Opening.Trace.Later
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

inductive Stage | middle | last

def layer : Stage → Layer | .middle => .middle | .last => .last
def path : Stage → ProbePath 3 6
  | .middle => RecoveredProbes.middle
  | .last => RecoveredProbes.last

def c0 : Stage → Nat | .middle => 1188 | .last => 13
def c1 : Stage → Nat | .middle => 1280 | .last => 19
def c2 : Stage → Nat | .middle => 1380 | .last => 27
def c3 : Stage → Nat | .middle => 1486 | .last => 40

variable (l : Stage) {n : Nat} (D : Fin n ↪ E2) (d A : Nat)
def g := Opening.seedPrice (layer l)
def tail2 : ProbePath 0 9 := .last (c3 l)
def tail1 : ProbePath 1 8 := .step 1 (c2 l) (g l) (tail2 l)
def tail0 : ProbePath 2 7 := .step 1 (c1 l) (g l) (tail1 l)

theorem path_eq : path l = (.step 1 (c0 l) (g l) (tail0 l) : ProbePath 3 6) := by
  cases l <;> rfl

def seedLoss (s : State n 4) :=
  window (packProbes 3 6) (bad D d (path l) s.word (A+1))
def loss0 (s : State n 4) (r : RoundData) :=
  stepWindow D d (A+1) (k := 6) (c0 l) (g l) (tail0 l) s r
def loss1 (s : State n 3) (r : RoundData) :=
  stepWindow D d (A+2) (k := 7) (c1 l) (g l) (tail1 l) s r
def loss2 (s : State n 2) (r : RoundData) :=
  stepWindow D d (A+3) (k := 8) (c2 l) (g l) (tail2 l) s r
def loss3 (s : State n 1) (r : RoundData) :=
  finalWindow D d (A+4) 9 (c3 l) s r

theorem cards (s : State n 4) (t : State n 3) (u : State n 2) (v : State n 1) (r : RoundData) :
    (loss0 l D d A s r).card * 2^128 ≤ priceAt (layer l) 0 * (2^128)^6 ∧
    (loss1 l D d A t r).card * 2^128 ≤ priceAt (layer l) 1 * (2^128)^5 ∧
    (loss2 l D d A u r).card * 2^128 ≤ priceAt (layer l) 2 * (2^128)^4 ∧
    (loss3 l D d A v r).card * 2^128 ≤ priceAt (layer l) 3 * (2^128)^2 :=
by
  refine ⟨?_,?_,?_,?_⟩
  · have e : priceAt (layer l) 0 = c0 l + 2 + g l := by cases l <;> decide
    rw [e]; exact step_card D d (A+1) (k := 6) (c0 l) (g l) (tail0 l) s r
  · have e : priceAt (layer l) 1 = c1 l + 2 + g l := by cases l <;> decide
    rw [e]; exact step_card D d (A+2) (k := 7) (c1 l) (g l) (tail1 l) t r
  · have e : priceAt (layer l) 2 = c2 l + 2 + g l := by cases l <;> decide
    rw [e]; exact step_card D d (A+3) (k := 8) (c2 l) (g l) (tail2 l) u r
  · have e : priceAt (layer l) 3 = c3 l + 2 := by cases l <;> decide
    rw [e]; exact final_card D d (A+4) 9 (c3 l) v r

def after {m k : Nat} (s : State n (m+1)) (r : Round k) :=
  shift D d A s r.data r.a r.b

def scheduled (L : Log) (p : Plan) (s : State n 4) (b : Block) : Prop :=
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  (∃ events, seedLoss l D d A s ⊆ events ∧
    b.seed.Assigned L p (Opening.seedPrice (layer l)) events) ∧
  b.first.segment.Assigned L p (priceAt (layer l) 0) (loss0 l D d A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (layer l) 1) (loss1 l D d A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (layer l) 2) (loss2 l D d A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (layer l) 3) (loss3 l D d A v b.last.data)

def finish (s : State n 4) (b : Block) :=
  after D d (A+4) (after D d (A+3) (after D d (A+2) (after D d (A+1) s b.first)
    b.second) b.third) b.last

theorem forward (s : State n 4) (b : Block) {L : Log} {p : Plan}
    {current : PartialOpening} {a : Pairs} (obs : logged b L (layer l) current a)
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : scheduled l D d A L p s b)
    (start : safe D d A s b.first.data.cs) :
    safe D d (A+4) (finish D d A s b) b.last.out := by
  obtain ⟨seed,_,_,first,second,third,last,_⟩ := obs
  obtain ⟨⟨events,sub,seedAssigned⟩,test₀,test₁,test₂,test₃⟩ := assigned
  have clear : b.seed.fields ∉ seedLoss l D d A s :=
    fun h => Segment.clear seed clean live seedAssigned (sub h)
  rw [seedLoss,mem_window] at clear
  have ready : prepared D d (A+1) s b.first.data (path l) := ⟨_,clear,b.probes⟩
  rw [path_eq] at ready
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  obtain ⟨cs₃,add₃,new₃⟩ := b.link₂
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (A+1) (k := 6) (c0 l) (g l) (tail0 l) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (A+2) (k := 7) (c1 l) (g l) (tail1 l) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (A+3) (k := 8) (c2 l) (g l) (tail2 l) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂ (Segment.clear third clean live test₂)
  exact final_clear D d (A+4) 9 (c3 l) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)

end
end Trial.Entry.Opening.Trace.Later
