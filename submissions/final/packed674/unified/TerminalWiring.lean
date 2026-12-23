import TerminalSound
import UnifiedInstance
import UnifiedOuter

namespace Packed674.Unified.Terminal
open RecursionFast Lvm6 Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

/-- The paid opening recovers the stack consumed by the machine extractor.
    Grid satisfaction authenticates one signed proof for both child statements. -/
theorem wiring (vk : Digest) : Emit.Wiring vk Binding.extra := by
  intro L π c a u flag accepted paid e paths
  have eligible := paid.eligible e (paid.holds e paths)
  obtain ⟨_,base,aliasesOK,_⟩ := live_sound accepted.live_ok
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨h,ok⟩ := grid_checked accepted paid.valid gs ks base aliasesOK eligible
  exact ⟨h,ok.key,ok.statement,ok.read,ok.signed,ok.replayed⟩

end Packed674.Unified.Terminal
