import RadiusL2EntrySound

namespace RadiusL2.Numeric
open RadiusShorten
noncomputable section

structure Sheet where
  N : ℕ
  l : ℕ
  h : ℕ
  dual : ℕ
  fee : ℕ
  terms : List Entry

namespace Sheet
variable (s : Sheet)

def adjustment (p : Bool) (y : ℕ) : ℤ :=
  (s.dual:ℤ)*S*U*(590*D-2752512*(y:ℤ))/(2752512*y:ℕ) +
  (s.fee:ℤ)*S*U*((if p then (590000:ℤ)*D else 0)-269468*(y:ℤ))/(590000*y:ℕ)

def total (p : Bool) (x y : ℕ) : ℤ :=
  (s.terms.map (Entry.value s.N s.l s.h p x y)).sum + s.adjustment p y

def valid : Bool := decide (0 < s.N ∧ s.l ≤ s.h ∧ s.h ≤ D) &&
  s.terms.all (fun e => (e.valid && decide e.extra) && match e with
    | .interp _ _ => decide (0 < s.l)
    | _ => true)

def bound (p : Bool) (x y : ℕ) : ℤ :=
  if p || x == 0 then s.total p x y
  else min (s.total false x x) (s.total false y y) - (s.terms.map (Entry.loss x y)).sum

def check (p : Bool) (limit : ℤ) : ℕ → List ℕ → Bool
  | _, [] => true
  | x, y::ys => decide (x < y ∧ limit ≤ s.bound p x y) && check p limit y ys

def stops : ℕ → List ℕ → ℕ
  | x, [] => x
  | _, y::ys => stops y ys

def Passed (p : Bool) (limit : ℤ) (x y : ℕ) (ys : List ℕ) : Prop :=
  s.check p limit x ys = true ∧ stops x ys = y

instance (p : Bool) (limit : ℤ) (x y : ℕ) (ys : List ℕ) :
    Decidable (s.Passed p limit x y ys) := by unfold Passed; infer_instance

end Sheet
end
end RadiusL2.Numeric
