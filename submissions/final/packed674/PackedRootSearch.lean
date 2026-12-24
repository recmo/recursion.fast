import PackedRootEntry

namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest} {j : Fin L.length}

theorem RootEntry.clear (e : RootEntry l L root j) (q : ByteArray) :
    ¬ l.Competing 1 (L.take j.val) q root := by
  rintro ⟨q',d,mem,_,_,_,eq⟩
  rw [show l.width 1 = 32 from rfl,trimMchg_32,trimMchg_32] at eq
  subst d
  obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hk
  rw [List.getElem_take] at h
  have same := congrArg Fin.val (e.unique ⟨k,by omega⟩ (congrArg Prod.snd h))
  dsimp at same
  omega

def rootSearch (l : Layer) (base slot : Nat) : XIR :=
  .seq (l.fetch l.height (l.nodeTag 1) 0 base slot)
    (.blk [.const crK (toWord 14),.op .add crSep crX crK])

theorem rootSearch_static (l : Layer) (base slot t : Nat) :
    let a := l.rootSearch base slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 30 + lookMchgDynSize 0 ∧ cost a t ≤ 30 + lookMchgDynCost 0 := by
  obtain ⟨wf,lo,n,o,sz,ct⟩ := fetch_static l l.height (l.nodeTag 1) 0 base slot t
  simp +decide [rootSearch,WF,LoK,NoLoopT,hasOut,wf,lo,n,o,crK,crSep,sizeIR,cost,sz,ct,blkSteps]

theorem add14 (I : Array Word) (v : St) (hv : Inv v.M) (n : Nat) (hx : rd v.M crX = toWord n) :
    rd (semXIR I (.blk [.const crK (toWord 14),.op .add crSep crX crK]) v).M crSep = toWord (n+14) := by
  rw [kc_blk_rd (by simp [Prim.dst,crK,crSep]) I v hv.1]
  simp [kcEval,kcStep,upd,XOp.eval,crK,crSep,crX] at hx ⊢
  rw [hx]
  simp [toWord,BitVec.ofNat_add]

set_option maxHeartbeats 200000 in
theorem RootEntry.search {c : Digest} {π : Proof} (e : RootEntry l L root j)
    (r : Reader c π L) (bound : j.val < r.cutoff) (s : St)
    (ready : Ready r (l.leaf 0) s) (ht : target s = lanes root) :
    let t := semXIR (crTape c π L) (l.rootSearch r.base r.slot) s
    Inv t.M ∧ rd t.M crSep = toWord (posE4 r.start L (j.val+1)) ∧
      ∀ a, regs ≤ a → rd t.M a = rd s.M a := by
  dsimp only
  obtain ⟨a,b,he⟩ := e.query
  let q := ByteArray.mk (trimMchg (l.width (2*1)) a).toArray ++ ByteArray.mk (trimMchg (l.width (2*1)) b).toArray
  have big : 1 < l.count := by cases l <;> decide
  have len : q.size = if 1 < l.count then 64 else 256 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [q,ByteArray.size_append,size,ite_eq_left big]
  have key : L[j.val].1 = q ++ l.header 1 := by rw [he]; rfl
  have digest : L[j.val].2 = root := congrArg Prod.snd he
  have rootTarget : target s = lanes (trimMchg (l.width 1) L[j.val].2) := by
    rw [digest,show l.width 1 = 32 from rfl,trimMchg_32]; exact ht
  have clear : ¬ l.Competing 1 (L.take j.val) (q ++ l.header 1) L[j.val].2 := by rw [digest]; exact e.clear _
  have fetch := fetch_exact l r s 0 l.height 1 (by omega) (by cases l <;> decide)
    (by cases l <;> decide) ready (l.nodeTag 1) rfl 0 (by rw [ite_eq_left big])
    j.val bound q key len rootTarget clear
  let I := crTape c π L
  let v := semXIR I (l.fetch l.height (l.nodeTag 1) 0 r.base r.slot) s
  have hv : Inv v.M := fetch.1.inv
  have hx : rd v.M crX = toWord (posE4 r.start L j.val) := fetch.2.1
  obtain ⟨wf,lo,_⟩ := rootSearch_static l r.base r.slot 0
  refine ⟨inv_sem I wf ready.inv,?_,hframeK I _ s lo⟩
  rw [rootSearch,semXIR_seq,e.position]
  exact add14 I v hv _ hx

end Packed674.Layer
