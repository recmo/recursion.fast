-- Adapted from the maintained shared opening and replay proofs in SharedAcceptance and SharedHeader.
import PrivateChain
import PrivateOpened
import SingleDigest

namespace Packed674.Columns14.Internal
open RecursionFast
set_option autoImplicit false
theorem expand_size {pi front : ByteArray} (h : expand pi = some front) :
    front.size = logicalSize := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,v,_,_,guarded,he⟩ := h
  change some v.1 = some front at he
  cases he
  unfold guard at guarded
  split at guarded
  · split at guarded
    next _ ok => exact ok.2.2
    next => cases guarded
  · split at guarded <;> split at guarded
    next _ ok => exact ok.2.2
    next => cases guarded
    next _ ok => exact ok.2.2
    next => cases guarded

theorem simple_schedule : schedule.all Front.simple := by decide +kernel
end Packed674.Columns14.Internal

namespace Packed674.Columns14.Internal
open Packed674.Columns14.Trial
open RecursionFast Lvm Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
attribute [local irreducible] trialFolds trialRows trialSeed trialDraw trialOpenRows Recover9.fill9
def EarlyTrace (L : Log) (l : Layer) (s : PartialOpening) (c : Cursor)
    (z : PartialOpening) (t : Cursor) : Prop :=
  ∃ cs ss y u high v next w d e bytes rows a r,
    Success L (trialFolds l s.next.2 s.target) c (cs,ss,y) u ∧
    Success L (takeBytes 64) u high v ∧ highBlock high 0 = true ∧
    Success L (trialSeed (if l == .first then .middle else .last)) v next w ∧
    Success L advance w d e ∧
    Success L (trialRows l s.next.1 cs #[]) e (bytes,rows) a ∧
    Success L (group (9+queries l)) a r t ∧ z = advanceClaim l s cs ss y high next rows r

theorem early_trace {l : Layer} {s z : PartialOpening}
    (h : Success L (trialEarly l s) c z t) : EarlyTrace L l s c z t := by
  unfold trialEarly at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  obtain ⟨_,vg,test,h⟩ := success_bind h
  obtain ⟨nonzero,hvg⟩ := guard_ok test
  subst vg
  obtain ⟨next,w,seeded,h⟩ := success_bind h
  obtain ⟨d,e,adv,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨r,wr,grouped,h⟩ := success_bind h
  obtain ⟨out,ht⟩ := pure_ok h
  subst t
  exact ⟨cs,ss,y,u,high,v,next,w,d,e,bytes,rows,a,r,fold,read,nonzero,seeded,adv,auth,grouped,out⟩


def restoredHigh (raw : ByteArray) (r : Array FE2) :=
  raw.extract 0 1024 ++ (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty ++
    raw.extract 1168 1616

def LastTrace (token : ByteArray) (L : Log) (base : Nat) (lambda : FE2) (s : PartialOpening) (c : Cursor)
    (eq : Equation) (t : Cursor) : Prop :=
  ∃ cs ss y u raw v r tag out,
    let high := restoredHigh raw r
    let poly := tailPoly high
    Success L (trialFolds .last s.next.2 s.target) c (cs,ss,y) u ∧
    (u.k = omitted - 1024 ∧ u.pending.isEmpty = true ∧ ss.size = 9) ∧
    Success L (takeBytes 1616 false) u raw v ∧
    Recover9.fill9 ss (Array.ofFn fun i : Fin 101 => readE raw (16*i.val)) = some r ∧
    r.size = 101 ∧ highBlock high 1552 = true ∧
    (∀ a ∈ ss, terminalCheck a poly = true) ∧
    (taggedQuery (digestBytes u.st ++ high) token).runLog L = some (some tag) ∧
    Success L (trialRows .last s.next.1 cs poly) {v with st := tag, pending := .empty} out t ∧
    t.k = base+13768 ∧ t.path = t.pi.size ∧ eq = equation s lambda cs y poly

theorem last_trace {token : ByteArray} {base : Nat} {lambda : FE2} {s : PartialOpening} {eq : Equation}
    (h : Success L (trialLast token base lambda s) c eq t) : LastTrace token L base lambda s c eq t := by
  unfold trialLast at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨cur,w,got,h⟩ := success_bind h
  obtain ⟨hc,hw⟩ := cursor_ok got
  subst cur w
  obtain ⟨_,ug,test,h⟩ := success_bind h
  obtain ⟨ok,hug⟩ := guard_ok test
  subst ug
  obtain ⟨raw,v,read,h⟩ := success_bind h
  dsimp only at h
  split at h
  · rename_i r fill
    obtain ⟨_,vg,test,h⟩ := success_bind h
    obtain ⟨size,hvg⟩ := guard_ok test
    subst vg
    obtain ⟨_,w,test,h⟩ := success_bind h
    obtain ⟨nonzero,hw⟩ := guard_ok test
    subst w
    obtain ⟨_,w,test,h⟩ := success_bind h
    obtain ⟨checks,hw⟩ := guard_ok test
    subst w
    obtain ⟨d,w,ask,h⟩ := success_bind h
    obtain ⟨logged,hw⟩ := success_oracle ask
    subst w
    cases d with
    | none => cases h
    | some tag =>
      obtain ⟨_,w,upd,h⟩ := success_bind h
      change some (some (),{v with st := tag, pending := .empty}) = some (_,w) at upd
      cases upd
      obtain ⟨out,w,auth,h⟩ := success_bind h
      obtain ⟨cur,wg,got,h⟩ := success_bind h
      obtain ⟨hc,hw⟩ := cursor_ok got
      subst cur wg
      obtain ⟨_,we,endCheck,h⟩ := success_bind h
      obtain ⟨⟨k,path⟩,he⟩ := guard_ok endCheck
      subst we
      obtain ⟨result,ht⟩ := pure_ok h
      subst t
      refine ⟨cs,ss,y,u,raw,v,r,tag,out,fold,ok,read,fill,size,nonzero,?_,logged,auth,k,path,result⟩
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
      exact Array.all_eq_true.mp checks i hi
  · cases h

def OpeningTrace (token : ByteArray) (L : Log) (base : Nat) (target : FE2) (initial : Digest × Array Sample)
    (c : Cursor) (eq : Equation) (t : Cursor) : Prop :=
    ∃ answers u lambda v a w b z,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u lambda v ∧
      EarlyTrace L .first (start initial target answers lambda) v a w ∧
      EarlyTrace L .middle a w b z ∧ LastTrace token L base lambda b z eq t

theorem opening_trace {token : ByteArray} {base : Nat} {target : FE2} {initial : Digest × Array Sample}
    {eq : Equation} (h : Success L (trialOpening14 token base target initial) c eq t) :
    OpeningTrace token L base target initial c eq t := by
  unfold trialOpening14 at h
  obtain ⟨answers,u,read,h⟩ := success_bind h
  obtain ⟨lambda,v,grouped,h⟩ := success_bind h
  obtain ⟨a,w,first,h⟩ := success_bind h
  obtain ⟨b,z,middle,last⟩ := success_bind h
  exact ⟨answers,u,lambda,v,a,w,b,z,read,grouped,early_trace first,early_trace middle,last_trace last⟩

end Packed674.Columns14.Internal
