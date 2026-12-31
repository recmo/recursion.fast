import ExtractOpening76Layout
import DynamicMatrix76Fixture
import DynamicMatrix76Rows
import ReaderLog76

namespace Trial.Entry.Public
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Packed674
open DynamicMatrix Lvm6 Lvm6.Inner4Ary Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The generated entry supplies this data as a pure constant. Only templates
-- with valid selectors and reversible static redirects can enter the reader.
abbrev Checked := { t : Template // checked t = true }

def validate (data : ByteArray) : Option Checked := do
  let t ← loadTemplate data
  if h : checked t = true then some ⟨t,h⟩ else none

def select (plan : Option Checked) : Reader :=
  match plan with
  | none => fun _ _ _ _ _ _ => .ret false
  | some t => fun vk c w a b st =>
    if Columns14.PublicPrefix.layout vk c w then reader t.val vk c w a b st
    else .ret false

def program (plan : Option Checked) := dispatch true (select plan)

theorem bound (plan : Option Checked) (vk c : Digest) (pi : Proof) (H : ByteArray → Digest) :
    ((Vwith (program plan) vk c pi).queries H).length ≤ 16384 :=
  queries true (select plan) vk H c pi

theorem fallback_ok (plan : Option Checked) (S : Submission)
    (hv : S.V = Vwith (program plan)) (hq : S.qV = 16384)
    (hp : S.P = fun _ _ w => .ret (encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  fallback true (select plan) S hv hq hp vk



attribute [local irreducible] Columns14.PublicPrefix.layout reader

theorem selected_layout {plan : Option Checked} {vk c : Digest} {pi : Proof} {L : Log}
    (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ t : Checked, plan = some t ∧ Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true ∧
      (verify t.val vk c pi).runLog L = some true := by
  cases plan with
  | some t =>
    rw [V_S _ _ _ _ special,program,dispatch,ite_eq_left final] at ok
    obtain ⟨p,_,_,_,reach⟩ := recoverPrefix_complete ok
    cases gate : Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59))
    · simp [select,gate,OProg.runLog] at reach
    refine ⟨t,rfl,rfl,?_⟩
    rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final]
    simp only [terminal,select,gate,ite_true] at ok
    exact ok
  | none =>
    rw [V_S _ _ _ _ special,program,dispatch,ite_eq_left final] at ok
    obtain ⟨_,_,_,_,bad⟩ := recoverPrefix_complete ok
    simp [select,OProg.runLog] at bad

theorem selected {plan : Option Checked} {vk c : Digest} {pi : Proof} {L : Log}
    (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ t : Checked, plan = some t ∧ (verify t.val vk c pi).runLog L = some true := by
  obtain ⟨t,h,_,run⟩ := selected_layout special final ok
  exact ⟨t,h,run⟩

theorem fits (t : Checked) (a b : Array Nat) :
    Shared.Fits (entries76 t.val a b) :=
  DynamicMatrix.fits t.val (checked_ok _ t.property).1 a b

open Lvm.E2V Lvm.E2T Lvm.Loop Lvm.Typed LeanVM.Parameters Lvm6.PhB Lvm6.Ty Packed674.Columns14.Internal Packed674.Compact.Matrix in
theorem recover (t : Checked) (a b : Array Nat) (z : Sparse.Memory)
    (release first second : Sparse.Inverse) (raw : Sparse.Rows)
    (matchesPlan : Sparse.Matches (formRows (sourceRows t.val a b))
      (Sparse.pass second (Sparse.pass first (Sparse.pass release raw))))
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t.val a b) z)) [] xVars) :
    (∀ i, Sparse.row raw i
      (Sparse.lift release (Sparse.lift first (Sparse.lift second (z ∘ relocate)))) = 0) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  obtain ⟨valid,rev⟩ := checked_ok _ t.property
  exact lift_rows t.val valid rev a b z release first second raw matchesPlan sat

end Trial.Entry.Public
