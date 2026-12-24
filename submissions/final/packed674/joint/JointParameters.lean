import Parameters

namespace Packed674.JointParameters

/-- Screened half-stack candidate. This theorem only covers the per-layer
    arithmetic and the layer-dependent short labels, not the full protocol. -/
def plan : List Row :=
  [⟨4194304,22,18,1134996289374,16389,69980,658,7,2^17,50,65,6,3⟩,
   ⟨2097152,21,13,17405812801712,1027,5885,49,4,2^23,83,66,3,0⟩,
   ⟨2097152,21,9,204501735875,67,679,21,3,2^22,121,70,2,0⟩]

theorem arithmetic : plan.all Row.ok = true := by decide +kernel

theorem loads :
    (plan.all fun r => (List.range r.short).all fun k => r.depthOK (r.height-k)) = true := by
  decide +kernel

/- Keep the certified release cutoffs and seed prices for this screen. -/
theorem seeds :
    seedBound 16389 65 6889 [1395,2955,6261,13265] = true ∧
    seedBound 1027 66 128 [9,26,81,257] = true ∧
    seedBound 67 70 11 [2,4,10,28] = true := by decide +kernel

end Packed674.JointParameters
