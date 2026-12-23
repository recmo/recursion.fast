import JointStack
import CompactBCert

namespace Packed674.JointInner.Emit
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
open Lvm6.Inner4Ary.Out.JointParts
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000

abbrev sourceA := tB6
abbrev sourceB := tB6 + XB.halfStrideB
def magic := toWord 3544460924304706131

def put (p : XIR) (v : Mem → List Word) : Prop :=
  ∀ (I : Array Word) (s : St), Inv s.M →
    (semXIR I p s).o.toList = s.o.toList ++ v s.M ∧
    (∀ x, regs ≤ x → rd (semXIR I p s).M x = rd s.M x) ∧
    Inv (semXIR I p s).M

def stable (v : Mem → List Word) : Prop :=
  ∀ a b : Mem, (∀ x, regs ≤ x → rd a x = rd b x) → v a = v b

structure Writer (p : XIR) (v : Mem → List Word) : Prop where
  run : put p v
  frame : stable v

theorem Writer.seq {p q : XIR} {v w : Mem → List Word} (a : Writer p v) (b : Writer q w) :
    Writer (.seq p q) (fun m => v m ++ w m) := by
  constructor
  · intro I s hs
    obtain ⟨av,af,ai⟩ := a.run I s hs
    obtain ⟨bv,bf,bi⟩ := b.run I _ ai
    simp only [semXIR_seq]
    refine ⟨?_,fun x h => (bf x h).trans (af x h),bi⟩
    rw [bv, av, b.frame _ _ af, List.append_assoc]
  · intro m n e
    dsimp only
    rw [a.frame m n e,b.frame m n e]

theorem literal (w : Word) : Writer (emit6IR w) (fun _ => [w]) := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro I s hs
  obtain ⟨v,f⟩ := emit6IR_sem I s hs w
  exact ⟨v,fun x h => f x (by simp only [regs,oW6] at *; omega),inv_sem I (wf_emit6IR w) hs⟩

def lanes (b : Nat) (m : Mem) := fun j => rd m (b + j)

theorem lanes_frame {b : Nat} (hb : regs ≤ b) (f : (Nat → Word) → List Word) :
    stable (fun m => f (lanes b m)) := by
  intro a c h
  exact congrArg f (funext fun j => h (b+j) (by omega))

theorem proof_writer {P : List Q.PE6} {sp : Plan4OutSpec} (ok : plan4OutOk P sp = true)
    {b : Nat} (hb : regs ≤ b) (ht : b + sp.totalWords < 2 ^ 40) :
    Writer (body sp b) (fun m => sp.proofWordsOf (lanes b m)) :=
  ⟨fun I s h => body_sem I ok s h hb ht, lanes_frame hb _⟩

theorem trace_writer {P : List Q.PE6} {sp : Plan4OutSpec} (ok : plan4OutOk P sp = true)
    {b : Nat} (hb : regs ≤ b) (ht : b + sp.totalWords < 2 ^ 40) :
    Writer (runSegIR b (entries sp)) (fun m => segOut (lanes b m) false 0 (entries sp)) :=
  ⟨fun I s h => entries_sem I ok s h hb ht, lanes_frame hb (fun w => segOut w false 0 (entries sp))⟩

theorem sig_writer : Writer (outCpIR XB.sBInner4 597) (fun m => wsAt (rd m) XB.sBInner4 597) := by
  constructor
  · exact fun I s h => outCpIR_sem I s h (by decide) (by decide)
  · intro a b h
    exact List.map_congr_left fun j _ => h _ (by simp only [regs,XB.sBInner4]; omega)

def emit : XIR :=
  .seq (emit6IR (toWord 225256))
  (.seq (emit6IR magic)
  (.seq (body pure4OutSpec sourceA)
  (.seq (body leaf4OutSpec sourceB)
  (.seq (emit6IR (toWord 2112))
  (.seq (runSegIR sourceA (entries pure4OutSpec))
  (.seq (runSegIR sourceB (entries leaf4OutSpec))
        (outCpIR XB.sBInner4 597)))))))

def signedAt (m : Mem) := fromTrace
  (readTrace6 (blkLens pure4OutSpec.trBlks) (lanes sourceA m))
  (readTrace6 (blkLens leaf4OutSpec.trBlks) (lanes sourceB m))
  (sigOf (rd m) XB.sBInner4)

theorem packet_writer : Writer emit (fun m => signedWords (signedAt m)) := by
  have a := proof_writer plan4OutOk_pure4 (b := sourceA) (by decide) (by decide)
  have b := proof_writer plan4OutOk_leaf4 (b := sourceB) (by decide) (by decide)
  have c := trace_writer plan4OutOk_pure4 (b := sourceA) (by decide) (by decide)
  have d := trace_writer plan4OutOk_leaf4 (b := sourceB) (by decide) (by decide)
  have prog := (literal (toWord 225256)).seq ((literal magic).seq
    (a.seq (b.seq ((literal (toWord 2112)).seq (c.seq (d.seq sig_writer))))))
  refine Eq.mp (congrArg (Writer emit) (funext ?_)) prog
  intro m
  obtain ⟨ea,na,ta,la⟩ := words plan4OutOk_pure4 (lanes sourceA m)
  obtain ⟨eb,nb,tb,lb⟩ := words plan4OutOk_leaf4 (lanes sourceB m)
  have tagEq : "SJoint01".toUTF8.data.toList = wordsBytes [magic] := by decide
  simp only [signedAt, signedWords, fromTrace, bytesWords, ByteArray.data_append,
    Array.toList_append, tagEq, ea, eb, ← wordsBytes_append, packBytes_wordsBytes,
    wordsBytes_length, List.length_append, List.length_singleton, na, nb, sigWords_sigOf]
  simp only [events,logWords,List.tail_cons] at ta tb
  simp only [logWords, List.length_append, la, lb, List.flatMap_append, ta, tb,
    List.cons_append, List.nil_append, List.append_assoc]
  rfl

end Packed674.JointInner.Emit
