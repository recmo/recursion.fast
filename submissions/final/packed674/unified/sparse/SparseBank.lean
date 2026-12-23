import UnifiedDotBank

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Placement
open Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/- Keep the expensive work in functions that return data. In particular no
   partially applied function holds a claim, a conjugate or a lane table. -/
private def bankPowers : Nat → Array FE2 → List (Array FE2)
  | 0, _ => []
  | n+1, w => w :: bankPowers n (w.map FE2.sq)

private theorem bankSquare (a : Nat) (x : FE2) :
    FE2.sq (frobFE2 a x) = frobFE2 (a+1) x := by
  induction a generalizing x with
  | zero => rfl
  | succ a h => exact h (FE2.sq x)

private theorem bankPowers_eq (n : Nat) (w : Array FE2) (a i : Nat) (hi : i < n) :
    (bankPowers n (w.map (frobFE2 a))).getD i #[] = w.map (frobFE2 (a+i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (bankPowers n ((w.map (frobFE2 a)).map FE2.sq)).getD i #[] = _
      rw [Array.map_map,show FE2.sq ∘ frobFE2 a = frobFE2 (a+1) by exact funext (bankSquare a),
        ih _ _ (by omega),show a+1+i = a+(i+1) by omega]

private def bankLanes (w : Array FE2) (c : Nat) : Array FE2 :=
  Array.ofFn (n := 25) fun l =>
    sumRangeFE2 64 fun z => FE2.mulK (w.getD (64*l.val+z) 0) (sigma32FK c z)

private def bankExpand (seg lanes : Array FE2) : Array FE2 :=
  Array.ofFn (n := 150) fun o =>
    m2B (seg.getD (o.val/25) 0) (lanes.getD (o.val%25) 0)

abbrev BankRows := Array (Array FE2 × Array FE2)

private def bankRows (claim : KClaimF) : BankRows :=
  let powers := bankPowers 31 (claim.weights.map (frobFE2 97))
  Array.ofFn fun k : Fin 32 =>
    let w := if k.val = 0 then claim.weights else powers.getD (31-k.val) #[]
    let p := (claim.point.drop 12).map (invFrobFE2 k.val)
    let seg := Array.ofFn (n := 6) fun i => eqAtFB p i.val
    (bankExpand seg (bankLanes w 0), bankExpand seg (bankLanes w 1))

/-- Two endpoints, each with 32 conjugates and two columns of 150 entries. -/
def materializeBank (sp : KClaimF × KClaimF) : BankRows × BankRows :=
  (bankRows sp.1, bankRows sp.2)

private def bankRead (rows : BankRows) (k : Fin 32) (c o : Nat) : FE2 :=
  let row := rows.getD k.val (#[], #[])
  (if c = 0 then row.1 else row.2).getD o 0

def lookupBank (data : BankRows × BankRows) : Columns :=
  fun k => (bankRead data.1 k, bankRead data.2 k)

private theorem bankExpand_eq (p : List FE2) (lanes : Array FE2) (o : Nat) :
    (bankExpand (Array.ofFn (n := 6) fun i => eqAtFB p i.val) lanes).getD o 0 =
      if o < 150 then eqAtFB p (o/25) * lanes.getD (o%25) 0 else 0 := by
  rw [bankExpand,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  by_cases ho : o < 150
  · rw [dite_eq_left ho,Option.getD_some,ite_eq_left ho,m2B_mul,
      Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (by dsimp; omega),
      Option.getD_some]
  · rw [dite_eq_right ho,ite_eq_right ho]; rfl

private theorem bankRead_eq (claim : KClaimF) (k : Fin 32) :
    bankRead (bankRows claim) k = coeffCol claim k := by
  have hw : (if k.val = 0 then claim.weights else
      (bankPowers 31 (claim.weights.map (frobFE2 97))).getD (31-k.val) #[]) =
      claim.weights.map (invFrobFE2 k.val) := by
    by_cases hk : k.val = 0
    · have h : invFrobFE2 0 = id := by rfl
      simp only [hk,↓reduceIte,h,Array.map_id]
    · rw [ite_eq_right hk,bankPowers_eq _ _ _ _ (by omega)]
      unfold invFrobFE2
      rw [show 97+(31-k.val) = (128-k.val%128)%128 by omega]
  funext c o
  have read (f : Fin 32 → Array FE2 × Array FE2) :
      (Array.ofFn f).getD k.val (#[], #[]) = f k := by
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some]
  simp only [bankRead,bankRows,read,hw,List.map_drop,coeffCol]
  split <;> rw [bankExpand_eq] <;> rfl

theorem lookupBank_eq (sp : KClaimF × KClaimF) :
    lookupBank (materializeBank sp) = bank sp := by
  funext k
  rw [bank_eq]
  simp only [lookupBank,materializeBank,bankRead_eq]

end Packed674.Unified.Terminal.Grid
