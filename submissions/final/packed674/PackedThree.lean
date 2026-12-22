import PackedTrace

namespace Packed674.Machine
open RecursionFast Lvm Packed674.Wire
set_option maxRecDepth 8000
set_option maxHeartbeats 440000

theorem LiveTranscript.three {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    ∃ (r₀ r₁ r₂ : Digest) (i₀ i₁ i₂ : Fin L.length) (cs₀ cs₁ cs₂ : Array (FE2 × FE2))
      (poly : Array FE2) (eq : Equation) (dot : Dot7),
      FrozenRoot .first L r₀ i₀ ∧ FrozenRoot .middle L r₁ i₁ ∧ FrozenRoot .last L r₂ i₂ ∧
      Checked L .first r₀ cs₀ #[] ∧ Checked L .middle r₁ cs₁ #[] ∧ Checked L .last r₂ cs₂ poly ∧
      poly.size = 132 ∧ eq.poly = poly.extract 0 128 ∧
      eq.alphas = (cs₀.map Prod.fst ++ cs₁.map Prod.fst) ++ cs₂.map Prod.fst ∧
      (projectWith dot eq == eq.required) = true := by
  obtain ⟨_,front,u,last,initial,i₀,target,dot,sizes,eq,t,_,anchor,f₀,_,_,_,_,op,test,_⟩ :=
    h.opening
  obtain ⟨answers,p,v,a,b,z,i,j,k,read,g,first,middle,final,_,alphas,poly,_⟩ := stages op
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  obtain ⟨_,mem,_⟩ := group_ok g
  have av : Anchored L v.st := ⟨_,anchor.extend _,mem⟩
  obtain ⟨ai,_,pa,⟨i₁,f₁⟩,cs₀,alpha₀,check₀⟩ := transition_run (by decide) first av h.clean
  obtain ⟨aj,_,_,⟨i₂,f₂⟩,cs₁,alpha₁,check₁⟩ := transition_run (by decide) middle ai h.clean
  obtain ⟨_,_,size,cs₂,alpha₂,check₂⟩ := terminal_run final aj
  rw [pa] at check₁
  refine ⟨_,_,_,i₀,i₁,i₂,cs₀,cs₁,cs₂,_,eq,dot,f₀,f₁,f₂,check₀,check₁,check₂,size,poly,?_,test⟩
  rw [alphas,alpha₂,alpha₁,alpha₀]
  simp only [Array.empty_append]

end Packed674.Machine
