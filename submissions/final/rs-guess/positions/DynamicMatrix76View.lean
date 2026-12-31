import DynamicMatrix76Verified

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Shape
namespace Cached

structure View where
  wordK : Nat → Nat
  cst? : Nat → Option FK
  slot : Nat → Nat → Nat → Nat
  cellEnts : Ty → Nat → FE → List (Nat × FE)
  one : Nat

def base (ly : Lay) : View := ⟨ly.wordK,ly.cst?,ly.slot,ly.cellEnts,ly.one⟩

def rowSlot (f : K.FL) (b t jf : Nat) :=
  match (f.crA.getD b #[]).getD t none with
  | none => 0
  | some r => f.slotR b r jf

@[noinline] def cache (f : K.FL) : View :=
  ⟨f.wordK,f.cst,rowSlot f,f.cellEnts,f.lay.one⟩

theorem rowSlot_ok (q : Program) (ly : Lay) : rowSlot (K.FL.ofLay q ly) = ly.slot := by
  funext b t jf
  rw [rowSlot,K.fl_crA_getD,Lay.slot]
  cases hr : (ly.blocks.getD b default).cr.getD t none with
  | none => rfl
  | some r =>
    apply K.fl_slotR
    by_contra hb
    rw [K.fl_getD_ge ly.blocks b default (by omega)] at hr
    cases hr

theorem cache_ok (q : Program) (ly : Lay) (ok : ly.Ok q) :
    cache (flOfLayG q ly) = base ly := by
  rw [flOfLayG_eq,cache,base,rowSlot_ok,K.fl_cellEnts q ly ok]
  rw [funext (K.fl_wordK q ly ok),funext (K.fl_cst q ly)]
  rfl

def View.argEnts (ly : View) (i : Inst) (k : Nat) (w : FE) :=
  ly.cellEnts (i.row.args.getD k default).ty ((i.row.args.getD k default).at i.j) w
def View.resEnts (ly : View) (i : Inst) := ly.cellEnts i.row.ty (i.clock i.row.ty) 1

def instEnts (Q : Program) (lay : View) (i : Inst) : List Ent :=
  let x := lay.slot i.blk i.t i.jf
  match i.row.op with
  | .muladd => tagE 0 x (lay.argEnts i 0 1) ++ tagE 1 x (lay.argEnts i 1 1) ++ tagE 2 x (lay.argEnts i 2 1) ++
      tagE 3 x (lay.resEnts i)
  | .lin k k' => tagE 2 x (lay.argEnts i 0 1 ++ lay.argEnts i 1 (FE.ofK k) ++ [(lay.one, FE.ofK k')]) ++
      tagE 3 x (lay.resEnts i)
  | .assert0 => tagE 0 x (lay.argEnts i 1 1) ++ tagE 1 x (lay.argEnts i 0 1)
  | .fixmul => tagE 2 x (lay.argEnts i 0 (FE.ofK (Q.fixMat i.j)) ++ lay.argEnts i 1 1) ++ tagE 3 x (lay.resEnts i)
  | _ => []
def instEntsX (Q : Program) (lay : View) (i : Inst) : List Ent :=
  let x := lay.slot i.blk i.t i.jf
  let res1 : List (ℕ × FE) := lay.cellEnts .K (i.ck + 1) 1
  match i.row.op with
  | .e2 .mul false =>
      tagE 0 x (lay.argEnts i 0 1) ++ tagE 4 x (lay.argEnts i 1 1) ++
      tagE 1 x (lay.argEnts i 2 1) ++ tagE 5 x (lay.argEnts i 3 1) ++
      tagE 2 x (lay.argEnts i 4 1) ++ tagE 6 x (lay.argEnts i 5 1) ++
      tagE 3 x (lay.resEnts i) ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (lay.argEnts i 0 1 ++ lay.argEnts i 2 (FE.ofK k) ++ [(lay.one, FE.ofK k₀)]) ++
      tagE 6 x (lay.argEnts i 1 1 ++ lay.argEnts i 3 (FE.ofK k) ++ [(lay.one, FE.ofK k₁)]) ++
      tagE 3 x (lay.resEnts i) ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => instEnts Q lay i
def free (ly : View) (i : Step) (xs : List Addr) (k : Nat) : Bool :=
  (xs.getD k default).ty == .K && (ly.cst? (argument i xs k)).isNone

def supported (ly : View) (i : Step) : Bool :=
  let slot := decide (ly.slot i.blk i.t i.jf < 1048576)
  match i.tag with
  | .fixed r => decide (r.op ≠ .fixmul)
  | .digest .. => slot
  | .route _ y j => slot && j.choices.all fun d =>
      (ly.cst? (y+d)).isNone && ly.wordK (y+d) == ly.wordK y+d
  | .linear xs _ false => slot && free ly i xs 2 && free ly i xs 3
  | .linear _ _ true => true


-- Only coordinate zero survives this lowering. Select the destination
-- limb directly, with no extension-field multiplication at startup.
def direct (e : Ent) : EntT :=
  ⟨e.o%4,e.x,e.y,if e.o/4 = 0 then ⟨e.c.c₀,0⟩ else ⟨0,e.c.c₀⟩⟩

def constants (xs : List Ent) := xs.map (Mark.fixed ∘ direct)

theorem constants_eq : constants = Gate.fixed := by
  have hd : direct = dense := by
    funext e
    simp only [dense,direct,ofK_mul_xPowT]
  funext xs
  rw [constants,Gate.fixed,hd]

def chunk (ly : View) (i : Step) : List Mark :=
  let z := Step.inst blank i
  let x : Fin 1048576 := ⟨ly.slot i.blk i.t i.jf % 1048576,by omega⟩
  match i.tag with
  | .fixed _ => constants (instEntsX dummy ly z)
  | .digest _ c => Gate.digest x ly.one c
      (ly.argEnts z 0 1 ++ ly.argEnts z 1 (FE.ofK 0)) (ly.resEnts z)
  | .route _ y j => Gate.route x ly.one (ly.wordK y) j (ly.argEnts z 0 1) (ly.resEnts z)
  | .linear xs c false => Gate.extension x ly.one
      (ly.wordK (argument i xs 2)) (ly.wordK (argument i xs 3)) c
      (ly.argEnts z 0 1) (ly.argEnts z 1 1) (ly.resEnts z) (ly.cellEnts .K (i.ck+1) 1)
  | .linear _ _ true => []

theorem supported_ok (ly : Lay) : supported (base ly) = Shape.supported ly := rfl
theorem chunk_ok (ly : Lay) : chunk (base ly) = Shape.chunk ly := by
  funext i
  simp only [chunk,constants_eq]
  rfl

end Cached
end Shape
end Trial.Entry.DynamicMatrix.Child
