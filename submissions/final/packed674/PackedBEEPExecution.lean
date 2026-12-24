import PackedBEEPFinal

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

structure Execution where
  answers : ByteArray
  u : Cursor
  v : Cursor
  i : Cursor
  j : Cursor
  k : Cursor
  first : Early
  middle : Early
  last : Block
  request : Request
  a : Wire.State
  b : Wire.State
  z : Wire.State

namespace Execution

def start (e : Execution) (target : FE2) (initial : Digest × Array Packed674.Sample) (eq : Equation) :
    Wire.State :=
  (initial,initialTarget target (Array.ofFn fun i : Fin 3 => readE e.answers (16*i.val)) eq.lambda,
    #[],#[],#[],#[])

def poly (e : Execution) := e.z.2.2.2.2.2

structure Run (e : Execution) (L : Log) (c : Cursor) (target : FE2) (initial : Digest × Array Packed674.Sample)
    (eq : Equation) : Prop where
  answers : Success L (takeBytes 48) c e.answers e.u
  mix : Success L (group 4) e.u eq.lambda e.v
  first : EarlyRun L 0 (e.start target initial eq) e.a e.v e.i e.first
  middle : EarlyRun L 1 e.a e.b e.i e.j e.middle
  last : FinalRun L e.b e.z e.j e.k e.last e.request
  middleSeed : e.first.Seeds L 0 1 (e.start target initial eq) e.a e.v e.middle.block.seed.query
  lastSeed : e.middle.Seeds L 1 2 e.a e.b e.i e.last.seed.query
  middleSamples : e.a.1.2 = seedSamples e.middle.block.seed.draw e.first.request.cursor.pending
  lastSamples : e.b.1.2 = seedSamples e.last.seed.draw e.middle.request.cursor.pending
  alphas : eq.alphas = e.z.2.2.2.1
  low : eq.poly = e.poly.extract 0 128
  required : eq.required.toE2 = e.z.2.1.toE2 + finalSum eq.alphas e.poly e.z.2.2.2.2.1

variable {L : Log} {c t : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {sizes : Array Nat}

theorem run {i₀ j₀ : Cursor} (seed : Seeded L 0 initial i₀ j₀) (anchor : Anchored L c.st)
    (h : Success L (opening target initial) c (sizes,eq) t) :
    ∃ e : Execution, e.Run L c target initial eq ∧ e.first.block.seed.query = Wire.seedQuery i₀ ∧
      initial.2 = seedSamples e.first.block.seed.draw j₀.pending := by
  obtain ⟨answers,u,v,a,b,z,i,j,k,read,g,first,middle,last,_,alphas,low,required⟩ :=
    stages_required h
  have au : Anchored L u.st := by rw [(take_ok read).2.2.2]; exact anchor
  have av : Anchored L v.st := ⟨_,au.extend _,(group_ok g).2.1⟩
  obtain ⟨e,he,pin₀,vals₀,u₁,v₁,fold₁,read₁,se,ai⟩ := early_run (k := 0) (l := 1) (by decide) rfl seed av first
  obtain ⟨f,hf,pin₁,vals₁,u₂,v₂,fold₂,read₂,sf,aj⟩ := early_run (k := 1) (l := 2) (by decide) rfl se ai middle
  obtain ⟨d,req,hd,pin₂,vals₂⟩ := final_run sf aj last
  refine ⟨⟨answers,u,v,i,j,k,e,f,d,req,a,b,z⟩,⟨read,g,he,hf,hd,
    ⟨u₁,v₁,fold₁,read₁,se,pin₁⟩,⟨u₂,v₂,fold₂,read₂,sf,pin₂⟩,vals₁,vals₂,alphas,low,?_⟩,pin₀,vals₀⟩
  rw [alphas]
  exact required

variable {e : Execution}

theorem Run.all_alphas (h : e.Run L c target initial eq) :
    eq.alphas.toList = e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas := by
  rw [h.alphas,h.last.alphas,h.middle.alphas,h.first.alphas]
  simp only [start,Array.toList_empty,List.nil_append]

theorem Run.all_terms (h : e.Run L c target initial eq) :
    e.z.2.2.2.2.1 =
      (e.middle.mixed 1 (e.first.mixed 0 #[]).2.1).2.1 := by
  rw [h.last.terms,h.middle.terms,h.first.terms]
  rfl

def finalWeight (e : Execution) (W : Weight) :=
  transmit 7 (transmit 11 W e.first.block e.first.r e.first.samples)
    e.middle.block e.middle.r e.middle.samples

theorem Run.endpoint (h : e.Run L c target initial eq) (W : Weight)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2) :
    projected e.last (e.finalWeight W) (terminalPoly e.poly) = e.z.2.1.toE2 := by
  have hp : 128 ≤ e.poly.size := by unfold poly; rw [h.last.size]; decide
  rw [finalWeight,terminal_projection W _ _ _ _ _ e.first.y e.middle.y e.first.tail e.middle.tail
    _ _ _ _ hp h.all_alphas,front,h.required,h.all_terms]
  rw [add_assoc]
  exact (congrArg (e.z.2.1.toE2 + ·) (CharTwo.add_self_eq_zero (finalSum eq.alphas e.poly
    (e.middle.mixed 1 (e.first.mixed 0 #[]).2.1).2.1))).trans (add_zero _)

end Execution
end
end Packed674.BEEP
