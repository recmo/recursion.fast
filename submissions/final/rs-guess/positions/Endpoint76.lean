import Backward76
import OpeningTrace76Covered

namespace Trial.Entry.Opening.Trace
open RecursionFast LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Basis BEEP Adaptive Machine.Future Columns14.Reader Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

structure Handoff where
  samples : Array Packed674.Sample
  claim : FE2
  high : ByteArray
  rows : Array Packed674.Sample
  scalar : FE2

def Handoff.all (d : Handoff) := (d.samples ++ d.rows).toList
def Handoff.step (d : Handoff) (l : Layer) (s : PartialOpening) (a : Pairs)
    (j : PartialOpening) :=
  j = advanceClaim l s a d.samples d.claim d.high j.next d.rows d.scalar

def midWeight (W : Weight) (f : First) (d : Handoff) :=
  f.send W d.scalar d.all

def lastWeight (W : Weight) (f : First) (m : Block) (d e : Handoff) :=
  Columns14.transmit 4 2 m (midWeight W f d) e.scalar e.all

attribute [local irreducible] BEEP.projected First.projected Columns14.mix Columns14.transmit terminalPoly Columns14.terminalPad BEEP.baseView BEEP.finalSum
theorem endpoint76 (W : Weight) (f : First) (m n : Block) (d e : Handoff)
    {j k : PartialOpening} {v : Pending} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {answers : ByteArray} {y : FE2}
    (h₀ : d.step .first (start initial target answers v.eq.lambda) f.challenges j)
    (h₁ : e.step .middle j m.challenges k)
    (h₂ : v.eq = equation k v.eq.lambda n.challenges y (tailPoly v.high))
    (finalCs : n.challenges = v.cs)
    (check : W (view f.challenges m.challenges v) = v.eq.required.toE2) :
    BEEP.projected n (lastWeight W f m d e) (terminalPoly (tailPoly v.high)) = y.toE2 := by
  unfold Handoff.step at h₀ h₁
  have ha := congrArg PartialOpening.alphas h₀
  have hb := congrArg PartialOpening.alphas h₁
  have ta := congrArg PartialOpening.terms h₀
  have tb := congrArg PartialOpening.terms h₁
  simp only [advanceClaim,start] at ha hb ta tb
  have ea : alphas f.challenges = f.ws := by simp only [alphas,Array.toList_map,First.challenges,List.map_cons,List.map_nil]; rfl
  have eb (b : Block) : alphas b.challenges = b.alphas := by simp only [alphas,Array.toList_map,Block.challenges,List.map_cons,List.map_nil]; rfl
  have ws : (k.alphas ++ n.challenges.map Prod.fst).toList = f.ws ++ m.alphas ++ n.alphas := by
    rw [hb,ha,Array.toList_append,Array.toList_append,Array.toList_append,Array.toList_empty,List.nil_append]
    exact congrArg₂ List.append (congrArg₂ List.append ea (eb m)) (eb n)
  have front : f.projected W (baseView m n (low v)) = v.eq.required.toE2 := by
    rw [First.projected_expand]
    unfold view at check
    rw [← finalCs] at check
    rw [eb,eb] at check
    unfold baseView
    exact check
  have req := congrArg (fun q : Equation => q.required.toE2) h₂
  dsimp only [equation] at req
  rw [Columns14.SharedChain.terms_fold,tb,ta] at req
  rw [lastWeight,midWeight,tailPoly,Columns14.terminal_eq,First.terminal_projection _ _ _ _ _ _
    d.claim e.claim (highFour d.high) (highFour e.high) _ _ _ _ ws]
  unfold low tailPoly at front
  rw [Columns14.SharedChain.pad_twice] at front
  rw [front,req]
  simp only [tailPoly,Columns14.SharedChain.pad_twice,Handoff.all,highFour,beq_self_eq_true,ite_true]
  rw [if_neg (by decide : ¬ (Layer.middle == Layer.first) = true),add_assoc,CharTwo.add_self_eq_zero,add_zero]

end
end Trial.Entry.Opening.Trace
