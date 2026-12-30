import Matrix
import UnifiedFast

namespace Trial.Replay
open RecursionFast Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm
open Lvm6.V
open Lvm (FE2)
open Lvm6.Inner4Ary.Whir4Ext (fTree4Leaf fSponge4Pure fTyped4Pure ofVF)
open Packed674.Unified
set_option autoImplicit false
set_option maxRecDepth 10000

def cfg : Config := ⟨20,31,20,20,20,true,22,6⟩
def plan := planOnly4 cfg.shape.levels headerBytes (items cfg.shape)
def lengths76 := 7 :: (32 + headerBytes) :: wireLengths cfg.shape.levels (items cfg.shape) 0

def lane76 (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    let read := fun j => FE2.ofK (rowWordF π r o j)
    if s < 49 then read (96-s)
    else if s < 64 then 0
    else if s < 96 then read (47-(s-64))
    else if s < 128 && s%8 < 4 then read (15-((s-96)/8*4+s%8))
    else 0

def glue76 (φ : List FE2 → FE2) (z1 z2 : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF 15 z1 y + lam * lam * eqLF 15 z2 y +
    lam * (psum lam (fun k => colLF 15 (nwF (kOfNat (pk k))) y) 31).1

def finRows76 (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin 20, foldRowF (FE2.ofK (kOfNat (posNF 20 6 qv k))) 6 rs
        (laneF false π r r.os[(k : ℕ)]?) 0 = fpolyEvalF 9 6 s (nwF (kOfNat (posNF 20 6 qv k))))

def fin76 (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 16 6) fun rs =>
  VF.bind (fE2Reads 518) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrp 20 3) fun qv =>
  VF.bind (fQuery 1 (posListF 20 6 20 qv)) fun r => fun π tr =>
    if finRows76 π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 6 rs ++ y)) (mleLF 9 s) 9 [] (foldsCF 6 rs σ) π tr
    else none

def open76 (cl : FClaim) : VF Bool :=
  let φ0 : List FE2 → FE2 := fun y => cl.f ((padF22 y).drop 7 ++ (padF22 y).take 7)
  VF.bind (fRounds 16 7) fun rs =>
  VF.bind (fE2Reads 7) fun hi =>
  VF.bind fSep fun _ =>
  VF.bind (fCommit 20 128) fun _ =>
  VF.bind (fDraws 30) fun zv =>
  VF.bind fReadF fun y =>
  VF.bind fReadF fun y' =>
  VF.bind (fGrp 20 6) fun qv =>
  VF.bind (fGrp 16 0) fun lv =>
  VF.bind (fQuery 0 (posListF 22 5 31 qv)) fun r => fun π tr =>
    let lam := lv.getD 0 0
    let cSum := lam * (psum lam (fun k => valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[k]?)) 31).1
    let σ1 := foldsCF 7 rs cl.v + lam * y + lam * lam * y' + cSum
    let φ1 := glue76 (fun z => φ0 (alphasF 7 rs ++ z)) (zv.take 15) (zv.drop 15) lam (posNF 22 5 qv)
    fin76 φ1 σ1 π tr

def commit76 : VF (List FClaim) :=
  VF.bind (fCommit 22 97) fun _ =>
  VF.bind (fDraws 44) fun zv =>
  VF.bind fReadF fun y1 =>
  VF.bind fReadF fun y2 =>
  VF.pure [pcF (zv.take 22, y1), pcF (zv.drop 22, y2)]

def program76 (x y : Hdr4) : VF Bool :=
  VF.bind commit76 fun c0 =>
  VF.bind (fTree4Leaf y) fun t =>
  VF.bind (fSponge4Pure true) fun s =>
  VF.bind (fTyped4Pure true x) fun ty =>
  VF.bind (batchFJoint [sliceF true t.1, sliceF false s.1]
    (c0 ++ t.2.map (extendF true) ++ (s.2 ++ ty).map (extendF false))) open76

def replay76 (h : Header) : OProg Bool :=
  let params : ByteArray := ⟨#[3,17,22,97,7,6,22,20,6,6,31,20,20,20,16,16,
      17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]⟩
  if h.wire.size = 161872 && h.wire.extract 920 952 == params &&
      h.A == nodeStmt (nodeHeader h).c' (nodeHeader h).h &&
      h.B == leafStmt (treeHeader h).h (2^17) then
    .query ⟨q0Inner4.toArray⟩ fun a =>
      .query (Lvm.digestBytes a ++ transcriptHeader h) fun st =>
        walk4 h.wire cfg.shape.levels (items cfg.shape) ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
          fun ns => .ret (decide (ns.off = h.wire.size) &&
            runVF4 (ofVF (program76 (nodeHeader h) (treeHeader h))) h.wire ns.acc &&
            guardInner4All && Lvm6.Inner4Ary.Node.ksRegAffInner4B)
  else .ret false

end Trial.Replay
