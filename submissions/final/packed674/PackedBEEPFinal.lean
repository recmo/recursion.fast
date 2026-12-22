import PackedBEEPEarly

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

structure FinalRun (L : Log) (s z : Wire.State) (c t : Cursor) (b : Block) (r : Request) : Prop where
  fold : ∃ ss u, Folded L 2 s c u b ss z.2.1
  terminalLink : ∃ ss u high, Folded L 2 s c u b ss z.2.1 ∧ Success L (takeBytes 2112) u high r.cursor ∧
    z.2.2.2.2.2 = Array.ofFn fun i : Fin 132 => readE high (16*i.val)
  auth : ∃ rows, Auth L 2 s.1.1 b z.2.2.2.2.2 rows r
  size : z.2.2.2.2.2.size = 132
  holds : passes b.last.out (m := 0) (fun _ => terminalPoly z.2.2.2.2.2)
  terms : z.2.2.2.2.1 = s.2.2.2.2.1
  alphas : z.2.2.2.1.toList = s.2.2.2.1.toList ++ b.alphas
  authLink : ∃ n rows, Success L (authenticate (tree 2) s.1.1 b.challenges z.2.2.2.2.2)
    r.cursor (n,rows) t

variable {L : Log} {s z : Wire.State} {c t : Cursor}

theorem final_run {i j : Cursor} (seed : Seeded L 2 s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (stage .last s) c (.yield z) t) :
    ∃ b r, FinalRun L s z c t b r ∧ b.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples b.seed.draw j.pending := by
  obtain ⟨cs,ss,y,u,high,v,bytes,rows,fold,read,poly,checks,auth,eq⟩ := terminal h
  obtain ⟨block,cap,ch,pin,vals⟩ := folded_run seed anchor fold
  subst cs
  obtain ⟨au,_⟩ := folds_run fold anchor
  have av : Anchored L v.st := by rw [(take_ok read).2.2.2]; exact au
  have hp : z.2.2.2.2.2.size = 132 := by rw [poly,Array.size_ofFn]
  have st : z.2.1 = y := congrArg (fun z => z.2.1) eq
  obtain ⟨_,req,hreq,checked⟩ := auth_of_run (k:=2) auth av
  rw [← hreq] at read
  refine ⟨block,req,⟨⟨ss,u,st.symm ▸ cap⟩,⟨ss,u,high,st.symm ▸ cap,read,poly⟩,
    ⟨rows,checked⟩,hp,?_,?_,?_,⟨bytes,rows,by rw [hreq]; exact auth⟩⟩,pin,vals⟩
  · rw [cap.output]
    exact terminal_passes hp (Array.all_eq_true.mpr (fun i hi => checks _ (Array.getElem_mem hi)))
  · exact congrArg (fun z => z.2.2.2.2.1) eq
  · have e := congrArg (fun z => z.2.2.2.1) eq
    rw [e]
    simp only [Array.toList_append,Array.toList_map]
    rfl

end
end Packed674.BEEP
