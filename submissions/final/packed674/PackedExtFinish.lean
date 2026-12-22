import PackedExtChildren

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def normalization (k : Fin 3) : XIR := Basis.transform k 32
def finish : XIR := .seq (normalization 0) (.seq install nodeOutIRBC)

theorem normalization_static (k : Fin 3) (t : Nat) :
    WF (normalization k) ∧ NoLoopT (normalization k) ∧ hasOut (normalization k) = false ∧
    sizeIR (normalization k) = 69120 ∧ cost (normalization k) t = 57176+32*(Basis.conversionCost k+1) := by
  obtain ⟨wf,nl,no,sz,ct,_⟩ := Basis.transform_static k 32
  exact ⟨wf,nl,no,sz,ct t⟩

theorem finish_static (t : Nat) :
    SafeStage finish ∧ outs finish t ≤ outCap ∧ sizeIR finish ≤ 124908 ∧
    cost finish t ≤ 832000000000 := by
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := install_static t
  have fixed : NoLoopT finish := ⟨nl,b,noLoopT_nodeOutIRBC⟩
  refine ⟨⟨⟨wf,a,wf_nodeOutIRBC⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · rw [finish,outs,outs,no_outputs _ _ no,no_outputs _ _ c,zero_add,zero_add]
    exact (outs_nodeOutIRBC t).trans (by decide)
  · have := sizeIR_nodeOutIRBC
    rw [finish,sizeIR,sizeIR,sz]; omega
  · have := cost_nodeOutIRBC t
    have bd : 57176+32*(Basis.conversionCost 0+1) ≤ 831000000000 := by decide
    rw [finish,cost,cost,ct]; omega

structure OutputHeader (I : Array Word) (x : Hdr) : Prop where
  count : x.n.toNat = 131072
  child : (List.range 4).map (fun j => I.getD (10+j) 0) = packBytes x.c'.toList
  leaf : ∀ i < 4, I.getD (6+i) 0 = (packBytes x.h.toList).getD i 0

def gridValue (l : Fin 3) (P : Nat → K[X]) (k j : Nat) : K :=
  coeffsAt Lvm6.Subfield32.point 16 (Basis.bits l) 0
    (fun z => (P k).eval (Lvm6.Subfield32.point z)) j

def decoded (l : Fin 3) (T : Tup E2 4) := Recovery.component l (Layer.lanesPoly T)

def DecodedAt (l : Fin 3) (T : Tup E2 4) (M : Mem) : Prop :=
  ∀ a < 32, ∀ j ≤ Recovery.degree l, rdK M (Decoder.destination l a+j) =
    Samples.project l a ((Layer.lanesPoly T (Recovery.slot a)).coeff j)

theorem normalization_sem (l : Fin 3) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M) :
    let t := semXIR I (normalization l) s
    X.Inv t.M ∧ (∀ i < 32, ∀ j < Basis.dim l,
      rdK t.M (Basis.slot l i+j) = gridValue l (decoded l T) i j) ∧
    ∀ z, regs ≤ z → (z < Basis.tableBase ∨ Basis.slot l 32 ≤ z) → rd t.M z = rd s.M z := by
  have h : Decoder.Recovered l (decoded l T) s.M (Samples.width l) := by
    intro i hi _ j hj
    rw [atMem i hi j hj,decoded,Recovery.component,Solver.component_coeff]
  have deg : ∀ i < Samples.width l, (decoded l T i).natDegree ≤ Samples.degree l :=
    fun i _ => (Solver.component_deg _ _).trans (hd _)
  obtain ⟨a,_,b,_,fr⟩ := Basis.transform_sem l I s hs hz _ deg h 32 le_rfl
  exact ⟨a,fun i hi => b i hi hi,fr⟩

def Children (T : Tup E2 4) (q : Stack) :=
  ∀ i < 8, ∀ j < 8192, gridValue 0 (decoded 0 T) (20+i) (4*j+3) =
    unpackStack32 q (29*32768 + i/2*16384 + 2*j + i%2)

attribute [local irreducible] normalization install nodeOutIRBC decodeWit
theorem finish_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (x : Hdr) (header : OutputHeader I x) (q : Stack) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M) (children : Children T q) :
    decodeWit (semXIR I finish s).o.toList = some (witOfB x q) := by
  let a := semXIR I (normalization 0) s
  let b := semXIR I install a
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have child : ChildData q a.M := by
    intro i hi j hj
    exact (data _ (by omega : 20+i < 32) _ (by
      change 4*j+3 < 32768
      omega)).trans (children i hi j hj)
  obtain ⟨hb,heap⟩ := install_sem q I a ha size child
  have room : tB6 + XB.halfStrideB ≤ b.M.size := by
    unfold b; rw [size_sem]; exact le_trans (by decide) size
  have no : b.o.toList = [] := by
    unfold b a
    rw [sem_o _ _ _ (install_static 0).2.2.1,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  have eq := nodeOutIRBC_sem I b hb room x.c' x.h header.child header.leaf
  rw [no,List.nil_append,← header.count,XB.out_witOfB heap x,XB.witOfB,padded_wit] at eq
  unfold b a at eq
  rw [finish,semXIR_seq,semXIR_seq,eq]
  exact XB.decodeWit_witOfB x q

end
end Packed674.Machine
