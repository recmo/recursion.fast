import PublicPath76
import PublicLoad76

namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest}
structure PublicRoot (l : Layer) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (Trial.Entry.Opening.pair l 1 a b,root)
  successor : j.val+1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j

variable {j : Fin L.length}

theorem PublicRoot.early (e : PublicRoot l L root j) (q : ByteArray) (mem : (q,root) ∈ L) :
    (q,root) ∈ L.take (j.val+1) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (congrArg Prod.snd eq))
  have lt : k < (L.take (j.val+1)).length := by simp; dsimp at same; omega
  exact List.mem_iff_getElem.mpr ⟨k,lt,by rwa [List.getElem_take]⟩

theorem PublicRoot.position (e : PublicRoot l L root j) (start : Nat) :
    posE4 start L (j.val+1) = posE4 start L j.val + 14 := by
  obtain ⟨a,b,he⟩ := e.query
  have len : (Trial.Entry.Opening.pair l 1 a b).size = 69 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (Trial.Entry.Opening.header l 1).size = 5 := rfl
    simp only [Trial.Entry.Opening.pair,ByteArray.size_append,size,hsz]
  rw [posE4,posE4,entryOff_succ L j.isLt,he,qWords]
  simp only [len]
  omega

end Packed674.Layer


namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest} {j : Fin L.length}

def publicRootSearch (l : Layer) (base slot : Nat) : XIR :=
  .seq (l.fetch (Trial.Entry.Opening.depth l) (l.publicTag 1) 0 base slot)
    (.blk [.const crK (toWord 14),.op .add crSep crX crK])

theorem publicRootSearch_static (l : Layer) (base slot t : Nat) :
    let a := l.publicRootSearch base slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 30 + lookMchgDynSize 0 ∧ cost a t ≤ 30 + lookMchgDynCost 0 := by
  obtain ⟨wf,lo,n,o,sz,ct⟩ := fetch_static l (Trial.Entry.Opening.depth l) (l.publicTag 1) 0 base slot t
  simp +decide [publicRootSearch,WF,LoK,NoLoopT,hasOut,wf,lo,n,o,crK,crSep,sizeIR,cost,sz,ct,blkSteps]

set_option maxHeartbeats 200000 in
theorem PublicRoot.search {c : Digest} {π : Proof} (e : PublicRoot l L root j)
    (r : Reader c π L) (bound : j.val < r.cutoff) (s : St)
    (ready : Ready r (Trial.Entry.Opening.leaf l 0) s) (ht : target s = lanes root) :
    let t := semXIR (crTape c π L) (l.publicRootSearch r.base r.slot) s
    Inv t.M ∧ rd t.M crSep = toWord (posE4 r.start L (j.val+1)) ∧
      ∀ a, regs ≤ a → rd t.M a = rd s.M a := by
  dsimp only
  obtain ⟨a,b,he⟩ := e.query
  let q := ByteArray.mk (trimMchg (Trial.Entry.Opening.width l (2*1)) a).toArray ++ ByteArray.mk (trimMchg (Trial.Entry.Opening.width l (2*1)) b).toArray
  have big : 1 < (Trial.Entry.Opening.sites l) := by cases l <;> decide
  have len : q.size = if 1 < (Trial.Entry.Opening.sites l) then 64 else l.payloadSize := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [q,ByteArray.size_append,size,ite_eq_left big]
  have key : L[j.val].1 = q ++ Trial.Entry.Opening.header l 1 := by rw [he]; rfl
  have digest : L[j.val].2 = root := congrArg Prod.snd he
  have matchKey : l.public_keyMatch 1 root L[j.val] = true := by
    rw [public_keyMatch,decide_eq_true_eq,key,digest]
    refine ⟨?_,?_,?_⟩
    · have hsz : (Trial.Entry.Opening.header l 1).size = 5 := rfl
      rw [ByteArray.size_append,hsz,ite_eq_left big]
      rw [ite_eq_left big] at len
      omega
    · rw [mchgHdr5OfQuery,Trial.Entry.Opening.Trace.Auth.index_parts l 1 (by omega)]
      rfl
    · rw [show Trial.Entry.Opening.width l 1 = 32 from rfl,trimMchg_32]
      rfl
  rcases public_fetch_split l r 0 (Trial.Entry.Opening.depth l) 1 (by omega) (by cases l <;> decide)
      (by cases l <;> decide) root (l.publicTag 1) rfl 0 (by rw [ite_eq_left big]) with miss | hit
  · have no := List.find?_eq_none.mp miss.1
    have mem : L[j.val] ∈ L.take r.cutoff :=
      List.mem_iff_getElem.mpr ⟨j.val,by simp [List.length_take,bound,j.isLt],List.getElem_take⟩
    exact False.elim (no _ mem matchKey)
  obtain ⟨k,hk,hfirst,_,fetch⟩ := hit
  have found := List.find?_some hfirst
  rw [public_keyMatch,decide_eq_true_eq] at found
  have hroot := found.2.2
  rw [show Trial.Entry.Opening.width l 1 = 32 from rfl,trimMchg_32] at hroot
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (packBytes_digest_inj hroot))
  change k = j.val at same
  subst k
  specialize fetch s ready ht
  let I := crTape c π L
  let v := semXIR I (l.fetch (Trial.Entry.Opening.depth l) (l.publicTag 1) 0 r.base r.slot) s
  have hv : Inv v.M := fetch.1.inv
  have hx : rd v.M crX = toWord (posE4 r.start L j.val) := fetch.2.1
  obtain ⟨wf,lo,_⟩ := publicRootSearch_static l r.base r.slot 0
  refine ⟨inv_sem I wf ready.inv,?_,hframeK I _ s lo⟩
  rw [publicRootSearch,semXIR_seq,e.position]
  exact add14 I v hv _ hx

end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 5000

def publicFindCut (k : Fin 3) : XIR :=
  .seq ((tree k).publicRootSearch XB.mem6B pLSlot) (saveCut k)

theorem publicFindCut_static (k : Fin 3) (t : Nat) :
    SafeStage (publicFindCut k) ∧ hasOut (publicFindCut k) = false ∧
    sizeIR (publicFindCut k) ≤ 40 + lookMchgDynSize 0 ∧ cost (publicFindCut k) t ≤ 40 + lookMchgDynCost 0 := by
  obtain ⟨wf,_,nl,o,sz,ct⟩ := publicRootSearch_static (tree k) XB.mem6B pLSlot t
  have hw : WF (publicFindCut k) ∧ NoLoopT (publicFindCut k) := by
    exact ⟨⟨wf,by simp +decide [saveCut,WF,Prim.dst]⟩,nl,by simp [saveCut,NoLoopT]⟩
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [publicFindCut,saveCut,hasOut,o,sizeIR,cost,blkSteps] at *
  omega

variable {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3} {j : Fin L.length}

theorem publicFindCut_sem (r : Reader c π L) (entry : PublicRoot (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r (Trial.Entry.Opening.leaf (tree k) 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root) :
    let t := semXIR (crTape c π L) (publicFindCut k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := entry.successor} root t.M ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let I := crTape c π L
  let v := semXIR I ((tree k).publicRootSearch r.base r.slot) s
  obtain ⟨hv,sep,fr⟩ := entry.search r bound s ready ht
  obtain ⟨inv,hdr,keep⟩ := saveCut_sem k I v hv (by simpa [v] using mem)
  have frame (a : Nat) (ha : regs ≤ a) (ne : a ≠ headerAddr k) :=
    (keep a ha ne).trans (fr a ha)
  dsimp only
  rw [publicFindCut,semXIR_seq,← base,← slot]
  refine ⟨inv,⟨by simpa only [size_sem] using mem,base,slot,?_,?_,hdr.trans sep,?_⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [slot]; fin_cases k <;> decide)).trans ready.ptr
  · intro a ha
    have low : headerAddr k < r.base := by rw [base]; fin_cases k <;> decide
    exact (frame (r.base+a) (r.hb.trans (Nat.le_add_right ..)) (by omega)).trans (ready.ix a ha)
  · have hb := (header_bounds k).2.2.2
    unfold storedRoot at stored ⊢
    rw [frame _ (by omega) (by omega),frame _ (by omega) (by omega),
      frame _ (by omega) (by omega),frame _ (by omega) (by omega)]
    exact stored

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def publicBeginRoot (k : Fin 3) : XIR :=
  .seq (.blk [.const cursor 0]) (.seq (prime k) (tree k).public_prepare)

theorem publicBeginRoot_static (k : Fin 3) (t : Nat) :
    WF (publicBeginRoot k) ∧ LoK (publicBeginRoot k) ∧ NoLoopT (publicBeginRoot k) ∧ hasOut (publicBeginRoot k) = false ∧
    sizeIR (publicBeginRoot k) ≤ 72 ∧ cost (publicBeginRoot k) t ≤ 72 := by
  obtain ⟨wf,lo,n,o,sz,ct,_⟩ := prime_static k t
  obtain ⟨a,b,c,d,e,f,_⟩ := public_prepare_static (tree k) t
  refine ⟨⟨by simp +decide [WF],wf,a⟩,⟨by simp +decide [LoK],lo,b⟩,
    ⟨trivial,n,c⟩,?_,?_,?_⟩
  · simp [publicBeginRoot,hasOut,o,d]
  · simp [publicBeginRoot,sizeIR,e,blkSteps]; omega
  · simp [publicBeginRoot,cost,f,blkSteps]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem publicBeginRoot_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) :
    let t := semXIR (crTape c pi L) (publicBeginRoot k) s
    Ready r (Trial.Entry.Opening.leaf (tree k) 0) t ∧ Layer.target t = Multiproof.TruncatedMerkle.lanes root ∧
      Staged k r root t.M := by
  let I := crTape c pi L
  let a := XIR.blk [.const cursor 0]
  let u := semXIR I a s
  obtain ⟨wf,lo,_⟩ := publicBeginRoot_static k 0
  have hu : X.Inv u.M := inv_sem I wf.1 hs
  have st' : Staged k r root u.M := st.keep (size_sem ..) (fun i hi _ => hframeK I a s lo.1 i hi)
  have hc : rd u.M cursor = toWord 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord]
  obtain ⟨ready,digest,_⟩ := public_prepared (tree k) r root 0 _ (prime_sem I u hu st' 0 hc)
    (by cases tree k <;> decide)
  refine ⟨?_,?_,st.keep (size_sem ..) (fun i hi _ => hframeK I _ s lo i hi)⟩
  · rw [publicBeginRoot,semXIR_seq,semXIR_seq]; exact ready
  · rw [publicBeginRoot,semXIR_seq,semXIR_seq]; exact digest

end Packed674.Machine
namespace Packed674.Columns14.PublicTagged
open Packed674.Columns14.PublicInput
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

def bitInputs (k : Fin 3) : XIR :=
  .seq (PublicInput.readRoot k) (.seq (publicBeginRoot k) (.seq (publicFindCut k) (PublicPolyLog.load k)))

theorem bitInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (bitInputs k) ∧ hasOut (bitInputs k) = false ∧
    sizeIR (bitInputs k) ≤ 6400 ∧ cost (bitInputs k) t ≤ 13650 + 19*t := by
  obtain ⟨a,b,c,d⟩ := PublicInput.readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := publicBeginRoot_static k t
  obtain ⟨j,l,m,n⟩ := publicFindCut_static k t
  obtain ⟨o,p,q,r⟩ := PublicPolyLog.load_static k t
  have init : SafeStage (publicBeginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [bitInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 368 by decide] at m
    simp only [bitInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7610 by decide] at n
    simp only [bitInputs,cost]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem bitInputs_sem {j : Fin L.length} {p : Array FE2} (h : PublicInput.RootBytes k pi root)
    (high : PublicPolyLog.Source k pi L p) (e : PublicRoot (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (bitInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < PublicInput.highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*PublicInput.highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (PublicInput.readRoot k) s
  let v := semXIR I (publicBeginRoot k) u
  let w := semXIR I (publicFindCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := publicBeginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := publicFindCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read r w iw sw.mem
  dsimp only [bitInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*PublicInput.highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (publicBeginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))
def bitPrepare (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (bitInputs k) else bitInputs k

end Packed674.Columns14.PublicTagged
