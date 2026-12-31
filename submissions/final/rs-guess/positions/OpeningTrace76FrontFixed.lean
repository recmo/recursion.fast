import OpeningTrace76Head
import OpeningTrace76GridHeader
import FrontBatch76Clear

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Table BEEP
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open DynamicMatrix.Child
open Machine (Test stackPacked)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
attribute [local irreducible] keys maskLimit

variable (vk : Digest) (x : Lvm6.Hdr) (flag : Lvm6.V.flagB = true)
    (t : Public.Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)

def specOpt (v : GridHeader) (T : Tup E2 4) (es : List Ev) (n : Nat)
    (choice : Option (DynamicMatrix.Child.Ready s t.val small v.2.1 v.2.2)) : Ordinary :=
  match choice with
  | none => skip
  | some ly =>
    ⟨Grid.sampleTest (Capture.front76 (stackPacked T) (Transcript.head76 vk v.1)
      v.1 x flag t v.2.1 v.2.2 s small ly) es n, rfl, fun a => follow_away _ a⟩

def specAt (v : GridHeader) (T : Tup E2 4) (es : List Ev) (n : Nat) : Ordinary :=
  specOpt vk x flag t s small v T es n (DynamicMatrix.Child.ready s t.val small v.2.1 v.2.2)

def gridSource : GridSource := fun X pre q hist =>
  if h : ∃ v, HeaderAt pre hist v then
    specAt vk x flag t s small h.choose (gridMessage X pre q hist)
  else fun _ _ => skip

def events (rest : Events) : Events :=
  frontEvents vk t.val (gridSource vk x flag t s small) rest

variable {L hist : Log} {u : Assignment keys} {i : Fin (maskLimit u)}
    {stmt : Digest} {pi : Proof} {p : PrefixData} {initial : Initial.Data}
    {rest : Events} {j : Fin L.length}

theorem first_fixed :
    FirstBatch.Fixed vk t.val (points u) (base (events vk x flag t s small rest) u i) :=
  fun _ _ _ n hq => firstBatch_fixed (grid := gridSource vk x flag t s small) (rest := rest) n hq

attribute [local irreducible] Capture.front76 Grid.sampleTest DynamicMatrix.Child.ready
  Route.gridMessage Route.message FirstBatch.test gridSpan stackPacked Grid.privateGroups

theorem fixed (clean : ¬FullBad L) (hp : Initial.recover stmt pi L = some (p,initial))
    (atRoot : L[j.val].2 = initial.cap)
    (ly : DynamicMatrix.Child.Ready s t.val small p.left p.right)
    (ok : DynamicMatrix.Child.ready s t.val small p.left p.right = some ly)
    (len : hist.length = 37) (prior : Grid.Prior76 L initial.state hist) :
    Grid.Fixed76 (base (events vk x flag t s small rest) u i)
      (Grid.sampleTest (Capture.front76
        (stackPacked (message (points u) .first (L.take (j.val+1)) initial.cap initial.samples))
        (Transcript.head76 vk stmt) stmt x flag t p.left p.right s small ly))
      L hist Grid.privateGroups [] (Transcript.start initial) := by
  refine grid_fixed (grid := gridSource vk x flag t s small) (rest := rest) len (prior_grid hp).1 ?_
  intro more y pre tail eq past head _
  have here := gridHeader_at clean hp prior more eq past
  have found : ∃ v, HeaderAt pre (more.reverse ++ hist) v := ⟨_,here⟩
  have unique := found.choose_spec.unique here
  have read := gridMessage_eq (points u) clean hp prior atRoot more eq past head
  funext es n
  simp only [gridSource,dite_eq_left found,unique,read]
  exact congrArg (fun choice => (specOpt vk x flag t s small (stmt,p.left,p.right)
    (message (points u) .first (L.take (j.val+1)) initial.cap initial.samples) es n choice).val) ok

end
end Packed674.Opening76Domain
