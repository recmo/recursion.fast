import PackedBEEPFrontSpec
import CombinedEnd

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Subfield32.Snd Lvm6.Tower32
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def hasWord (h : List Ev) : Prop := ∃ W, firstWord h = some W
def initial : List Ev := [.commit 0 0 (fun _ => [])]

theorem initial_word : hasWord initial := ⟨_,rfl⟩

def goodS (s : Stack) (sp : KClaim E2 × KClaim E2) :=
  KBB.SpongeClaimsB 12 25 (SPB.colOfB (unpackStack32 s)) (SPB.yOfB (unpackStack32 s)) sp

def goodT (i : ProgB.InstB) (s : Stack) :=
  PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc s

def sponge (i : ProgB.InstB) (s : Stack) :
    Spec SPB.spongeBodyB (fun h => hasWord h ∧ ¬ GoodPB i s)
      (fun sp h => (KBB.SpongeShapeB 12 sp ∧ ¬ (goodS s sp ∧ goodT i s)) ∧ hasWord h)
      Params17BS.εIB_enn 0 0 :=
  ((SPB.spongeDoomB (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) (fun _ => s) (fun _ => goodT i s)).frame hasWord
      (fun _ l _ ⟨_,hw⟩ => ⟨_,firstWord_append hw l⟩)).mono
    (fun _ hp => ⟨fun _ _ => hp.2,hp.1⟩)
    (fun _ _ hp => ⟨⟨hp.1.1,hp.1.2 () (Set.mem_univ _)⟩,hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def checkT (i : ProgB.InstB) (s : Stack) (o : PhB.OutB) :=
  ∀ c ∈ tyOf i o, c.Holds 21 s

def checkW (s : Stack) (o : PhB.OutB) :=
  PhB.wBitTrue s o.ry o.c0 o.c1 = o.wEval

def typed (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (s : Stack) (sp : KClaim E2 × KClaim E2) :
    Spec (PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc)
      (fun h => (KBB.SpongeShapeB 12 sp ∧ ¬ (goodS s sp ∧ goodT i s)) ∧ hasWord h)
      (fun o _ => (o.ry.length = Lvm.Typed.yVars ∧
        ¬ (checkW s o ∧ checkT i s o ∧ goodS s sp)) ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedDoomB i.Ti0 i.Ti1 i.pwA i.pwB i.acc hs (fun _ => {s})
    (fun _ => goodS s sp) hasWord (fun _ _ _ => rfl)
    (fun _ _ => Set.subsingleton_singleton) (fun _ h => h)).retInv
    (fun o => ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).mono
    (fun _ hp => ⟨hp.2,fun t ht ⟨hT,hS⟩ => hp.1.2 ⟨hS,(show t = s from ht) ▸ hT⟩⟩)
    (fun _ _ hp => ⟨⟨hp.1.1,hp.1.2 s (Set.mem_singleton _)⟩,hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

end
end Packed674.BEEP.Grid
