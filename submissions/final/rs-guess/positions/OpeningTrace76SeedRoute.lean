import OpeningTrace76SeedTests
import OpeningTrace76GridData

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Future frozenPrefix)
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit gridSpan seedAt

def SeedFixed (e : Events) : Prop :=
  ∀ (u : Assignment keys) (i : Fin (maskLimit u)) (pre : Log) (q : ByteArray)
    (t : Log) (l : Layer), t.length = seedIndex l → q.size % 8 = 0 →
    issue e u i pre q t = (seedAt u i pre q l).val

theorem seed_fixed (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource) (rest : Events) :
    SeedFixed (frontEvents vk temp grid (seedEvents rest)) := by
  intro u i pre q t l n size
  have early : t.length < 37 ∨ 37+gridSpan < t.length := by
    rw [n]
    cases l <;> simp only [seedIndex] <;> omega
  have nd (k : Layer) : t.length ≠ drawIndex k := by
    rw [n]
    cases l <;> cases k <;> simp only [drawIndex,seedIndex,blockIndex] <;> omega
  have value : issue (frontEvents vk temp grid (seedEvents rest)) u i pre q t =
      base (frontEvents vk temp grid (seedEvents rest)) u i pre q t := by
    unfold issue
    split
    · simp only [Route.overlay,nd,↓reduceIte,ite_self]
    · rfl
  rw [value,base,ite_eq_left (aligned size),frontEvents,ite_eq_right (by omega),
    ite_eq_right (by omega),seedEvents,n]
  cases l <;> simp only [seedIndex] <;> split_ifs <;> first | rfl | omega

structure SeedPlace (L : Log) (l : Layer) (root : Digest) (q : ByteArray) : Prop where
  prior : ∃ t, History L q t ∧ t.length = seedIndex l
  aligned : q.size % 8 = 0
  winEq : win q (q.size-40) = root
  bound : InWins root q

variable {L pre tail : Log} {q : ByteArray} {j : Fin L.length} {a root : Digest} {l : Layer}

theorem SeedPlace.data (place : SeedPlace L l root q) (clean : ¬FullBad L)
    (log : L = (pre ++ [(q,a)]) ++ tail) (atRoot : L[j.val].2 = root) :
    seedData l pre q = Auth.data l (L.take (j.val+1)) root := by
  have early : j.val < pre.length := by
    by_contra! h
    have le : pre.length < L.length := by rw [log]; simp
    have here : L[pre.length] = (q,a) := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem le,log]
      simp
    apply clean
    right; right
    refine ⟨pre.length,j.val,h,j.isLt,?_⟩
    rw [atRoot,here]
    exact place.bound
  rw [List.append_assoc] at log
  dsimp only [seedData]
  rw [place.winEq,frozen_before clean atRoot log early]

end
end Packed674.Opening76Domain
