import PackedLoad

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer
set_option maxRecDepth 5000

def headerAddr (k : Fin 3) := 2^33 + 2^20 + 8*k.val

theorem header_bounds (k : Fin 3) :
    Rows.positions + 65554 ≤ headerAddr k ∧ headerAddr k + 5 ≤ RowFold.coeffBase ∧
    headerAddr k + 5 < 2^64 ∧ regs ≤ headerAddr k := by fin_cases k <;> decide

def reload (a d : Nat) : XIR := .seq (.blk [.const 210 (toWord a)]) (.load d 210)

def restore (k : Fin 3) : XIR :=
  .seq (reload (headerAddr k) crSep)
  (.seq (reload (headerAddr k+1) 212)
  (.seq (reload (headerAddr k+2) 213)
  (.seq (reload (headerAddr k+3) 214) (reload (headerAddr k+4) 215))))

theorem restore_static (k : Fin 3) :
    SafeStage (restore k) ∧ hasOut (restore k) = false ∧
    sizeIR (restore k) ≤ 40 ∧ ∀ t, cost (restore k) t ≤ 40 := by
  have hw : WF (restore k) ∧ NoLoopT (restore k) := by
    simp [restore,reload,WF,NoLoopT,Prim.dst,crSep]
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [restore,reload,hasOut,sizeIR,cost,blkSteps]

theorem reload_sem (I : Array Word) (s : St) (hs : Inv s.M)
    (a d : Nat) (ha : a < 2^64) (hb : regs ≤ a) (h1 : 4 ≤ d) (h2 : d < regs) :
    let t := semXIR I (reload a d) s
    Inv t.M ∧ ∀ z, z ≠ 210 → rd t.M z = if z = d then rd s.M a else rd s.M z := by
  let b := XIR.blk [.const 210 (toWord a)]
  let u := semXIR I b s
  have wf : WF b := by simp [b,WF,Prim.dst]
  have addr : rd u.M 210 = toWord a := by
    unfold u b
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  obtain ⟨he,hf,hv⟩ := load_sem I u (inv_sem I wf hs) h1 h2 addr ha
  have fr (z : Nat) (hz : z ≠ 210) : rd u.M z = rd s.M z := by
    unfold u b
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,hz]
  rw [reload,semXIR_seq]
  refine ⟨hv,?_⟩
  intro z hz
  split
  · subst z; exact he.trans (fr a (by unfold regs at hb; omega))
  · exact (hf z (by assumption)).trans (fr z hz)

def storedRoot (k : Fin 3) (M : Mem) :=
  [rd M (headerAddr k+1),rd M (headerAddr k+2),rd M (headerAddr k+3),rd M (headerAddr k+4)]

theorem restore_sem (k : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (restore k) s
    Inv t.M ∧ rd t.M crSep = rd s.M (headerAddr k) ∧ savedRoot t.M = storedRoot k s.M ∧
      ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  obtain ⟨_,_,ha,hb⟩ := header_bounds k
  let a := headerAddr k
  let u := semXIR I (reload a crSep) s
  let v := semXIR I (reload (a+1) 212) u
  let w := semXIR I (reload (a+2) 213) v
  let x := semXIR I (reload (a+3) 214) w
  have upper (j : Nat) : regs ≤ a+j := hb.trans (Nat.le_add_right ..)
  obtain ⟨hu,fu⟩ := reload_sem I s hs a crSep (by unfold a; omega) hb (by decide) (by decide)
  obtain ⟨hv,fv⟩ := reload_sem I u hu (a+1) 212 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hw,fw⟩ := reload_sem I v hv (a+2) 213 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hx,fx⟩ := reload_sem I w hw (a+3) 214 (by unfold a; omega) (upper _) (by decide) (by decide)
  obtain ⟨hy,fy⟩ := reload_sem I x hx (a+4) 215 (by unfold a; omega) (upper _) (by decide) (by decide)
  have mem (v : St) (d b : Nat) (hd : d < regs) (j : Nat) :
      rd (semXIR I (reload b d) v).M (a+j) = rd v.M (a+j) :=
    hframe I _ v (by simp [reload,Lo,Prim.dst,hd,show 210 < regs by decide]) _ (upper j)
  refine ⟨inv_sem I (restore_static k).1.wf hs,?_,?_,hframe I _ s
    (by simp [restore,reload,Lo,Prim.dst,crSep,regs])⟩
  · simp only [restore,semXIR_seq]
    rw [fy crSep (by decide),ite_eq_right (by decide),fx crSep (by decide),ite_eq_right (by decide),
      fw crSep (by decide),ite_eq_right (by decide),fv crSep (by decide),ite_eq_right (by decide),
      fu crSep (by decide),ite_eq_left rfl]
  · simp only [restore,semXIR_seq,savedRoot,storedRoot,List.cons.injEq,and_true]
    refine ⟨?_,?_,?_,?_⟩
    · rw [fy 212 (by decide),
        ite_eq_right (by decide),
        fx 212 (by decide),
        ite_eq_right (by decide),
        fw 212 (by decide),
        ite_eq_right (by decide),
        fv 212 (by decide),
        ite_eq_left rfl,
        mem s crSep _ (by decide) 1]
    · rw [fy 213 (by decide),
        ite_eq_right (by decide),
        fx 213 (by decide),
        ite_eq_right (by decide),
        fw 213 (by decide),
        ite_eq_left rfl,
        mem u 212 _ (by decide) 2,
        mem s crSep _ (by decide) 2]
    · rw [fy 214 (by decide),
        ite_eq_right (by decide),
        fx 214 (by decide),
        ite_eq_left rfl,
        mem v 213 _ (by decide) 3,
        mem u 212 _ (by decide) 3,
        mem s crSep _ (by decide) 3]
    · rw [fy 215 (by decide),
        ite_eq_left rfl,
        mem w 214 _ (by decide) 4,
        mem v 213 _ (by decide) 4,
        mem u 212 _ (by decide) 4,
        mem s crSep _ (by decide) 4]

open Adaptive.DensePruning Finset
open LeanVM.Parameters (K)
variable {c : Digest} {π : Proof} {L : Log}

structure Staged (k : Fin 3) (r : Reader c π L) (root : Digest) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  base : r.base = XB.mem6B
  slot : r.slot = pLSlot
  ptr : rd M r.slot = toWord r.start
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M (headerAddr k) = toWord (posE4 r.start L r.cutoff)
  rootWords : storedRoot k M = Multiproof.TruncatedMerkle.lanes root

theorem select_batch (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (stage : Staged k r root s.M)
    (x : Position k → Word) (ok : Position k → Bool) (data : Position k → ByteArray)
    (test : XIR) (safe : Rows.SafeProbe test) (good : Rows.ProbeOk x ok (crTape c π L) s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Position k)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ A.card)
    (opened : ∀ i, ok i = true →
      (tree k).Reads r root i.val (data i)) :
    let t := semXIR (crTape c π L) (.seq (Rows.collect k test) (restore k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ (pos : Fin (Rows.quota k) → Position k) (dom : Fin (Rows.quota k) ↪ K),
      (∀ j, ok (pos j) = true ∧ dom j = rdK t.M (Rows.coords + j.val) ∧ dom j = wK (x (pos j))) ∧
      (tree k).BatchInput k r root (fun j => (pos j).val) (fun j => data (pos j)) t.M := by
  let I := crTape c π L
  let u := semXIR I (Rows.collect k test) s
  let v := semXIR I (restore k) u
  obtain ⟨hu,out,_,pos,dom,hp⟩ := Rows.selected x ok I s hs stage.mem safe good hr A loss miss enough
  obtain ⟨hv,sep,dig,fr⟩ := restore_sem k I u hu
  obtain ⟨lo,_,_,hb⟩ := header_bounds k
  have he (j : Nat) : rd u.M (headerAddr k+j) = rd s.M (headerAddr k+j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  rw [semXIR_seq]
  refine ⟨hv,?_,pos,dom,?_,?_⟩
  · exact fun z hz => (fr z hz.1).trans (out.2.2 z hz.1 hz.2.1)
  · intro j
    obtain ⟨ho,_,hx,hd⟩ := hp j
    have hc : regs ≤ Rows.coords + j.val := le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    exact ⟨ho,hd.trans (congrArg wK (fr _ hc).symm),hd.trans (congrArg wK hx)⟩
  · constructor
    · exact stage.mem.trans_eq (Eq.trans (size_sem ..) out.1).symm
    · exact (fr _ r.hs).trans ((out.2.2 _ r.hs (.inl (by rw [stage.slot]; decide))).trans stage.ptr)
    · rw [stage.slot]; decide
    · exact stage.base.ge
    · intro a ha
      have hh := r.hb.trans (Nat.le_add_right r.base a)
      have hi : Rows.positions + 65554 ≤ r.base := by rw [stage.base]; decide
      exact (fr _ hh).trans ((out.2.2 _ hh (.inr (hi.trans (Nat.le_add_right ..)))).trans (stage.index a ha))
    · exact sep.trans ((he 0).trans stage.sep)
    · refine dig.trans (Eq.trans ?_ stage.rootWords)
      simp only [storedRoot,he]
    · intro j
      exact (fr _ (le_trans (by decide : regs ≤ Rows.positions) (Nat.le_add_right ..))).trans (hp j).2.1
    · exact fun j => opened _ (hp j).1

end Packed674.Machine
