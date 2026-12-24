import PackedSchedule
import Batteries.Tactic.OpenPrivate
open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.toQ_append_inj from Lvm6UnifiedPot
open private Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append from Lvm6Inner4Whir4Ext

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

-- #901's reversed history, with the packed header as the anchor.
inductive History (R : Log) : ByteArray → Log → Prop
  | start {d : Digest} {hdr : ByteArray} (mem : (q0Q,d) ∈ R)
      (ver : hdr.data.getD 7 0 = 3) (cap : (digestBytes d ++ hdr).size ≤ queryCap) :
      History R (digestBytes d ++ hdr) [(q0Q,d)]
  | next {q : ByteArray} {d : Digest} {t : Log} {buf : ByteArray}
      (past : History R q t) (mem : (q,d) ∈ R) (cap : (digestBytes d ++ buf).size ≤ queryCap) :
      History R (digestBytes d ++ buf) ((q,d)::t)

variable {L R : Log} {q : ByteArray} {t : Log}

theorem History.chain (h : History R q t) : Chain R q := by
  induction h with
  | start mem ver =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .start hi ver
  | next _ mem _ ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .next ih hi _

theorem History.ne (h : History R q t) : R ≠ [] := by
  rintro rfl
  cases h <;> simp_all

theorem previous_eq {a b : Digest} {x y : ByteArray}
    (h : digestBytes a ++ x = digestBytes b ++ y) : a = b ∧ x = y := by
  rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at h
  obtain ⟨e,f⟩ := Lvm6.UnifiedPot.toQ_append_inj h
  exact ⟨e,by cases x; cases y; simp_all⟩

theorem parent_unique {a b : Digest} {x y p r : ByteArray}
    (clean : ¬FullBad R) (hm : (p,a) ∈ R) (hn : (r,b) ∈ R)
    (e : digestBytes a ++ x = digestBytes b ++ y) : (p,a) = (r,b) :=
  List.inj_on_of_nodup_map (of_not_not fun h => clean (.inr (.inl h))) hm hn (previous_eq e).1

theorem History.unique (clean : ¬FullBad R) {p : ByteArray} {u : Log}
    (h : History R q t) (g : History R p u) (e : q = p) : t = u := by
  induction h generalizing p u with
  | start mem ver =>
    cases g with
    | start hm => rw [parent_unique clean mem hm e]
    | next prev hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad.symm ▸ prev.chain.size))
  | next past mem _ ih =>
    cases g with
    | start hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad ▸ past.chain.size))
    | next prev hm =>
      have same := parent_unique clean mem hm e
      exact congrArg₂ List.cons same (ih prev (congrArg Prod.fst same))

def history (R : Log) (q : ByteArray) : Log :=
  if h : ∃ t, History R q t then h.choose else []

theorem History.canonical (clean : ¬FullBad R) (h : History R q t) : history R q = t := by
  have ex : ∃ t, History R q t := ⟨t,h⟩
  rw [history,dite_eq_left ex]
  exact History.unique clean ex.choose_spec h rfl

theorem prior_index (clean : ¬FullBad L) (i : Nat) (hi : i < L.length)
    {d : Digest} {buf : ByteArray} (size : (digestBytes d ++ buf).size ≤ queryCap)
    (eq : L[i].1 = digestBytes d ++ buf) (mem : (q,d) ∈ L) :
    ∃ j, ∃ hj : j < i, L[j]'(lt_trans hj hi) = (q,d) := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp mem
  have earlier : j < i := by
    by_contra! late
    apply clean
    right; right
    refine ⟨i,j,late,hj,?_⟩
    rw [eq,h]
    exact ⟨size,0,mem_refOffsets_zero _,by
      rw [ByteArray.size_append,show (digestBytes d).size = 32 from d.size_toArray]; omega,
      (Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append _ _).symm⟩
  exact ⟨j,earlier,h⟩

theorem History.earlier (clean : ¬FullBad L) (h : History L q t)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = q) (m : Nat) (hm : i ≤ m) :
    History (L.take m) q t := by
  induction h generalizing i with
  | start mem ver cap =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .start (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
      by rw [List.getElem_take,e]⟩) ver cap
  | next past mem cap ih =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .next (ih j (by omega) (congrArg Prod.fst e) (by omega))
      (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
        by rw [List.getElem_take,e]⟩) cap

end
end Packed674.Machine
