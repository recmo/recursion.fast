import PackedBEEPDrawHistory
import PackedRaggedParentHitKey

namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}


theorem request_ne (l : Layer) (req : Request) (node : l.NodeRequest i q) : q ≠ req.query := by
  have sm : req.query.size ≤ 40 := by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    omega
  have len : q.size = 69 ∨ q.size = 261 := by
    rcases node with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
    · exact .inl (pair_length l i x y)
    · right
      rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [Layer.header,ByteArray.size]]
  intro eq
  rw [eq] at len
  omega

theorem paid_draw {ps : List Nat} {last : Digest}
    (draw : ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last))) :
    ∃ d, (req.query,d) ∈ L ∧ Wire.ticket d < (tree k).threshold := by
  unfold Layer.draw at draw
  split at draw
  next =>
    obtain ⟨d,mem,h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    next paid => exact ⟨d,mem,paid⟩
    next => cases h
  next => cases draw

theorem later {d : Digest} (clean : ¬FullBad L) (hist : History L req.query t)
    (mem : (req.query,d) ∈ L) (other : (q,a) ∈ L) (ne : q ≠ req.query)
    (absent : (q,a) ∉ drawPrefix L req) :
    ∃ pre tail, L = (pre ++ [(q,a)]) ++ tail ∧ (req.query,d) ∈ pre ∧ History pre req.query t := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem mem
  rw [← List.singleton_append,← List.append_assoc] at e
  rw [drawPrefix_eq clean e] at absent
  rw [e] at other
  have inside : (q,a) ∈ ys := (List.mem_append.mp other).resolve_left fun h =>
    (List.mem_append.mp h).elim absent fun hh => ne (Prod.mk.inj (List.mem_singleton.mp hh)).1
  obtain ⟨us,vs,ey⟩ := List.append_of_mem inside
  let pre := (xs ++ [(req.query,d)]) ++ us
  have eq : L = (pre ++ [(q,a)]) ++ vs := by simp [e,ey,pre]
  have present : (req.query,d) ∈ pre := by simp [pre]
  refine ⟨pre,vs,eq,present,?_⟩
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp present
  have hl : z < L.length := by rw [eq]; simp; omega
  have val : L[z].1 = req.query := by simp [eq,List.getElem_append_left hz,hget]
  have early := hist.earlier clean z hl val pre.length hz.le
  rwa [eq,List.append_assoc,List.take_left] at early

end
end Packed674.Binding
