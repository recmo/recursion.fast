import UnifiedDotBank
namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Placement
open Lvm6.KBB Lvm6.Ring32 Lvm6.Ring
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private def sliceW (x sh : UInt64) := ((x >>> sh) &&& 255) <<< sh
private theorem joinW (x : UInt64) :
    sliceW x 0 ^^^ sliceW x 8 ^^^ sliceW x 16 ^^^ sliceW x 24 ^^^
    sliceW x 32 ^^^ sliceW x 40 ^^^ sliceW x 48 ^^^ sliceW x 56 = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : ∀ i : Fin 64, (255#64).getLsbD i.val = decide (i.val < 8) := by decide
  have mask' (j : Nat) (hj : j < 64) : (255#64).getLsbD j = decide (j < 8) := mask ⟨j,hj⟩
  simp only [sliceW,UInt64.toBitVec_xor,UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_and,BitVec.getLsbD_xor]
  simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_and]
  simp (disch := omega) only [mask']
  by_cases a : i < 8
  · simp (disch := omega) [decide_eq_true]
  by_cases b : i < 16
  · simp (disch := omega) [decide_eq_true,decide_eq_false]
  by_cases c : i < 24
  · simp (disch := omega) [decide_eq_true,decide_eq_false]
  by_cases d : i < 32
  · simp (disch := omega) [decide_eq_true,decide_eq_false]
  by_cases e : i < 40
  · simp (disch := omega) [decide_eq_true,decide_eq_false]
  by_cases f : i < 48
  · simp (disch := omega) [decide_eq_true,decide_eq_false]
  by_cases g : i < 56 <;> simp (disch := omega) [decide_eq_true,decide_eq_false]

private structure ByteMap where
  a : Array FE2
  b : Array FE2
  c : Array FE2
  d : Array FE2
  e : Array FE2
  f : Array FE2
  g : Array FE2
  h : Array FE2

private def byteTab (f : UInt64 → FE2) (sh : UInt64) : Array FE2 :=
  Array.ofFn (n := 256) fun i => f (i.val.toUInt64 <<< sh)

private def tables (f : UInt64 → FE2) : ByteMap :=
  ⟨byteTab f 0, byteTab f 8, byteTab f 16, byteTab f 24, byteTab f 32, byteTab f 40,
    byteTab f 48, byteTab f 56⟩

@[inline] private def oneByte (t : Array FE2) (x sh : UInt64) :=
  t.getD (((x >>> sh) &&& 255).toNat) 0

private theorem oneByte_eq (f : UInt64 → FE2) (x sh : UInt64) :
    oneByte (byteTab f sh) x sh = f (sliceW x sh) := by
  have h : ((x >>> sh) &&& 255).toNat < 256 := by
    rw [UInt64.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [oneByte,byteTab,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h,
    Option.getD_some]
  exact congrArg (fun z => f (z <<< sh)) UInt64.ofNat_toNat

private def tabRun (m : ByteMap) (x : UInt64) : FE2 :=
  oneByte m.a x 0 + oneByte m.b x 8 + oneByte m.c x 16 + oneByte m.d x 24 +
  oneByte m.e x 32 + oneByte m.f x 40 + oneByte m.g x 48 + oneByte m.h x 56

private theorem tabRun_eq (f : UInt64 → FE2) (h : ∀ a b, f (a ^^^ b) = f a + f b)
    (x : UInt64) : tabRun (tables f) x = f x := by
  simp only [tabRun,tables,oneByte_eq,← h,joinW]

private def partR (x : UInt64) : FE2 := ⟨⟨x⟩,0⟩
private def partI (x : UInt64) : FE2 := ⟨0,⟨x⟩⟩
private def tableR := tables (fun x => frobFE2 97 (partR x))
private def tableI := tables (fun x => frobFE2 97 (partI x))
private def firstPower (x : FE2) := tabRun tableR x.re.val + tabRun tableI x.im.val

private theorem frobAdd (a b : FE2) : frobFE2 97 (a + b) = frobFE2 97 a + frobFE2 97 b := by
  apply FE2.toE2_injective
  rw [toE2_frobFE2,FE2.toE2_add,frobE2_add,FE2.toE2_add,toE2_frobFE2,toE2_frobFE2]

private theorem firstPower_eq : firstPower = frobFE2 97 := by
  have r (a b : UInt64) : partR (a ^^^ b) = partR a + partR b := by
    apply fe2_ext_val <;> simp [fe2_add_re_val,fe2_add_im_val,partR]
    rfl
  have i (a b : UInt64) : partI (a ^^^ b) = partI a + partI b := by
    apply fe2_ext_val <;> simp [fe2_add_re_val,fe2_add_im_val,partI]
    rfl
  funext x
  simp only [firstPower,tableR,tableI,tabRun_eq (fun z => frobFE2 97 (partR z)) (by intros; rw [r,frobAdd]),
    tabRun_eq (fun z => frobFE2 97 (partI z)) (by intros; rw [i,frobAdd]),← frobAdd]
  congr 1
  apply fe2_ext_val <;> simp [fe2_add_re_val,fe2_add_im_val,partR,partI,show (0 : FK).val = 0 by rfl]

@[inline] private def fastSquare (a : FE2) : FE2 :=
  let s := FK.sq a.im
  ⟨FK.sq a.re + s,⟨Lvm.Typed.KT.mulXw s.val⟩⟩

private theorem fastSquare_eq : fastSquare = FE2.sq := by
  funext x
  dsimp only [fastSquare, FE2.sq]
  congr 1
  apply Lvm.Typed.KT.kt_FK_eq
  rw [FK.Q_mul]
  exact Lvm.Typed.KT.mulXw_eq _

private theorem sum64 (f : Nat → U6) :
    sumU f 0 64 = sumRangeFE2 64 (fun z => (f z).fin) := by
  have help (g : Nat → FE2) : ∀ n, ((List.range n).map g).sum = ∑ z ∈ Finset.range n, g z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
        List.sum_singleton,ih,Finset.sum_range_succ]
  rw [sumU_eq,Nat.sub_zero,← List.range_eq_range',help,sumRangeFE2_eq]

/- Keep the expensive work in functions that return data. In particular no
   partially applied function holds a claim, a conjugate or a lane table. -/
private def bankPowers : Nat → Array FE2 → List (Array FE2)
  | 0, _ => []
  | n+1, w => w :: bankPowers n (w.map fastSquare)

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
      change (bankPowers n ((w.map (frobFE2 a)).map fastSquare)).getD i #[] = _
      rw [fastSquare_eq,Array.map_map,show FE2.sq ∘ frobFE2 a = frobFE2 (a+1) by exact funext (bankSquare a),
        ih _ _ (by omega),show a+1+i = a+(i+1) by omega]

/-- The complete set of inverse conjugates, indexed by the requested power. -/
def powerRows (w : Array FE2) : Array (Array FE2) :=
  let powers := bankPowers 31 (w.map firstPower)
  Array.ofFn fun k : Fin 32 =>
    if k.val = 0 then w else powers.getD (31-k.val) #[]

theorem powerRows_eq (w : Array FE2) (k : Fin 32) :
    (powerRows w).getD k.val #[] = w.map (invFrobFE2 k.val) := by
  simp only [powerRows,firstPower_eq,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left k.isLt,Option.getD_some]
  by_cases hk : k.val = 0
  · have h : invFrobFE2 0 = id := by rfl
    simp only [hk,↓reduceIte,h,Array.map_id]
  · rw [ite_eq_right hk,bankPowers_eq _ _ _ _ (by omega)]
    unfold invFrobFE2
    rw [show 97+(31-k.val) = (128-k.val%128)%128 by omega]

private def bankLanes (w : Array FE2) (c : Nat) : Array FE2 :=
  Array.ofFn (n := 25) fun l =>
    sumU (fun z => m2UK (sigma32FK c z).val (w.getD (64*l.val+z) 0)) 0 64

private theorem bankLanes_eq (w : Array FE2) (c : Nat) :
    bankLanes w c = Array.ofFn (n := 25) fun l =>
      sumRangeFE2 64 fun z => FE2.mulK (w.getD (64*l.val+z) 0) (sigma32FK c z) := by
  have eq (s : FK) (x : FE2) : (m2UK s.val x).fin = FE2.mulK x s := by
    rw [fin_m2UK_eq,fe2MulK_eq,mul_comm]
    rfl
  simp only [bankLanes,sum64,eq]

private def bankExpand (seg lanes : Array FE2) : Array FE2 :=
  Array.ofFn (n := 150) fun o =>
    m2B (seg.getD (o.val/25) 0) (lanes.getD (o.val%25) 0)

abbrev BankRows := Array (Array FE2 × Array FE2)

/- The two fixed sigma columns share one pass over the weights. Precompute
   the reversed high-word multipliers once for all lanes and conjugates. -/
private structure Masks where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
deriving Inhabited

private def makeMasks (j : Nat) : Masks :=
  let a := (sigma32FK 0 j).val
  let b := (sigma32FK 1 j).val
  ⟨a,b,rev64 a,rev64 b⟩

private def masks := Array.ofFn fun i : Fin 64 => makeMasks i.val

@[inline] private def mix (ar rar : UInt64) (b : FE2) : U6 :=
  let br := b.re.val; let bi := b.im.val
  let rbr := rev64 br; let rbi := rev64 bi
  ⟨bmul64 ar br, 0, bmul64 ar (br ^^^ bi), bmul64 rar rbr, 0, bmul64 rar (rbr ^^^ rbi)⟩

private def duoSum (w : Array FE2) (base : Nat) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → FE2 × FE2
  | 0, a,b,c,d,e,f,g,h => ((⟨a,0,b,c,0,d⟩ : U6).fin, (⟨e,0,f,g,0,h⟩ : U6).fin)
  | j+1, a,b,c,d,e,f,g,h =>
    let i := 64-(j+1)
    let x := w.getD (base+i) 0
    let m := masks.getD i default
    let l := mix m.a m.c x
    let r := mix m.b m.d x
    duoSum w base j (a ^^^ l.l0) (b ^^^ l.lm) (c ^^^ l.h0) (d ^^^ l.hm)
       (e ^^^ r.l0) (f ^^^ r.lm) (g ^^^ r.h0) (h ^^^ r.hm)

private def makeRow (w : Array FE2) (p : List FE2) :=
  let seg := Array.ofFn (n := 6) fun i => eqAtFB p i.val
  let a := Array.ofFn (n := 25) fun l => duoSum w (64*l.val) 64 0 0 0 0 0 0 0 0
  (bankExpand seg (a.map Prod.fst),bankExpand seg (a.map Prod.snd))

/- Emit the rows for k = 31 down to 1 in reverse order. No row retains
   the input array, so it can be reused for the next square. -/
private def stream (p : Array (Array FE2)) : Nat → Array FE2 → List (Array FE2 × Array FE2) → BankRows
  | 0, _, out => out.toArray
  | k+1, w, out =>
    let r := makeRow w (p.getD (k+1) #[]).toList
    stream p k (w.map fastSquare) (r::out)

private def bankRows (claim : KClaimF) : BankRows :=
  let pt := powerRows (claim.point.drop 12).toArray
  let row0 := makeRow claim.weights (claim.point.drop 12)
  let streamRows := stream pt 31 (claim.weights.map firstPower) []
  #[row0] ++ streamRows

private theorem duoSum_eq (w : Array FE2) (base n : Nat) (hn : n ≤ 64)
    (a b c d e f g h : UInt64) :
    duoSum w base n a b c d e f g h =
      ((goSumU (fun z => m2UK (sigma32FK 0 z).val (w.getD (base+z) 0))
        (64-n) 64 a 0 b c 0 d).fin,
       (goSumU (fun z => m2UK (sigma32FK 1 z).val (w.getD (base+z) 0))
        (64-n) 64 e 0 f g 0 h).fin) := by
  induction n generalizing a b c d e f g h with
  | zero =>
    rw [duoSum,goSumU,ite_eq_right (by omega),goSumU,ite_eq_right (by omega)]
  | succ n ih =>
    have hm : masks.getD (64-(n+1)) default = makeMasks (64-(n+1)) := by
      rw [masks,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (by omega)]
      rfl
    rw [duoSum,hm,ih (by omega),goSumU.eq_1 _ (64-(n+1)),ite_eq_left (by omega),
      goSumU.eq_1 _ (64-(n+1)),ite_eq_left (by omega),show 64-(n+1)+1 = 64-n by omega]
    simp only [makeMasks,mix,m2UK,UInt64.xor_zero]

private theorem makeRow_eq (w : Array FE2) (p : List FE2) :
    makeRow w p =
      let seg := Array.ofFn (n := 6) fun i => eqAtFB p i.val
      (bankExpand seg (bankLanes w 0), bankExpand seg (bankLanes w 1)) := by
  simp only [makeRow,duoSum_eq _ _ 64 (by decide),Array.map_ofFn,Function.comp_def]
  rfl

private theorem stream_eq (p : Array (Array FE2)) (w : Array FE2) (n : Nat) (hn : n ≤ 31)
    (out : List (Array FE2 × Array FE2)) :
    stream p n (w.map (frobFE2 (128-n))) out =
      (((List.range n).map fun i =>
        makeRow (w.map (invFrobFE2 (i+1))) (p.getD (i+1) #[]).toList) ++ out).toArray := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    rw [stream,fastSquare_eq,Array.map_map,
      show FE2.sq ∘ frobFE2 (128-(n+1)) = frobFE2 (128-n) by
        rw [show 128-n = 128-(n+1)+1 by omega]
        exact funext (bankSquare _),
      ih (by omega),List.range_succ,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,show invFrobFE2 (n+1) = frobFE2 (128-(n+1)) by
        unfold invFrobFE2
        rw [show (128 - (n+1)%128)%128 = 128-(n+1) by omega]]

private theorem row_eq (claim : KClaimF) (k : Fin 32) :
    (bankRows claim).getD k.val (#[],#[]) = makeRow (claim.weights.map (invFrobFE2 k.val))
      ((claim.point.drop 12).map (invFrobFE2 k.val)) := by
  unfold bankRows
  dsimp only
  rw [firstPower_eq,show 97 = 128-31 by rfl,stream_eq _ _ 31 (by decide),List.append_nil]
  rcases k with ⟨_|k,h⟩
  · have h : invFrobFE2 0 = id := by rfl
    simp only [h,Array.map_id,List.map_id]
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_left (by simp)]
    rfl
  · simp only
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_right (by simp),Array.size_singleton,
      Nat.add_sub_cancel,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega),
      Option.map_some,Option.getD_some,powerRows_eq _ ⟨k+1,h⟩]
    simp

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
  funext c o
  simp only [bankRead,row_eq,makeRow_eq,bankLanes_eq,List.map_drop,coeffCol]
  split <;> rw [bankExpand_eq] <;> rfl

theorem lookupBank_eq (sp : KClaimF × KClaimF) :
    lookupBank (materializeBank sp) = bank sp := by
  funext k
  rw [bank_eq]
  simp only [lookupBank,materializeBank,bankRead_eq]

end Packed674.Unified.Terminal.Grid
