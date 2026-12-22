import PackedBEEPLaterMix

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {k l : Fin 3} {st z : Wire.State} {c w : Cursor} {e : Early}
    {v π front : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

def PointsOK (u : Assignment keys) (L : Log) (k : Fin 3) : Prop :=
  ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (coordinates u k j).toNat

attribute [local irreducible] fourAt rowsAt highAt
theorem Trail.mix_input (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (view : View π front v) (lo : 6360 ≤ o) (hi : o+816 ≤ 18256)
    (fit : Fits (blockIndex k) (four (o+1032)))
    (a : CursorAt L v π (blockIndex k) o 0 c)
    (cap : Captured L v (blockIndex k) e.block.challenges)
    (run : EarlyRun L k st z c w e) {r : ByteArray} (seed : e.Seeds L k l st z c r)
    (early : (tree k == .last) = false) (consistent : PointsOK u L k)
    (late : blockIndex k+17 ≤ n) (afterDraw : drawIndex k+((tree k).extra+1) ≤ n)
    (endAt : At L v (drawIndex k+((tree k).extra+1)) e.groupStart.st)
    (afterSeed : seedIndex l+30 ≤ n) (before : At L v (seedIndex l+30) e.request.cursor.st)
    (samples : Chain.samplesAt t (seedIndex k) = st.1.2)
    {prior : Log → Weight × E2} {W : Weight} (value : prior t = (W,st.2.1.toE2)) :
    mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W := by
  obtain ⟨_,_,fold,_⟩ := run.fold
  have f := tr.fourAt hist clean ver late fold a view lo hi fit samples
  have high := tr.highAt clean afterSeed seed before (List.append_nil _).symm hist
  have rows := tr.rowsAt clean _ early consistent cap late afterDraw endAt run
  rw [mixInput,f,high,value,rows]
  have claim : (summary e.block).eval st.2.1.toE2 = e.y.toE2 := fold.claim
  have output : (summary e.block).d.out = e.ss.toList := fold.output
  rw [claim,output,exactInput,Early.samples,Array.toList_append]
  rfl

theorem Trail.mix_data (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : EarlyRun L k st z c w e)
    (hi : mixIndex l < n) (atEnd : At L v (mixIndex l+1) w.st) :
    queryAt t (mixIndex l) = (groupSeg e.groupStart w).query ∧
    Wire.fieldOf (Chain.digestAt t (mixIndex l)) = e.r.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data _ hi
  have eq : d = w.st := Option.some.inj (ans.symm.trans atEnd.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Wire.group_ok run.group
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Wire.fieldOf eq).trans field⟩

end
end Packed674.Machine.Chain
