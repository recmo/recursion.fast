import PrivatePayload

-- Recover the first combined opening claim from the history and fixed key.
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
set_option maxRecDepth 20000
variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

structure FrontData (vk : Digest) (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Packed674.Wire.Cursor) (last : NS) (r : Compact.Result × Internal.Extra) (stmt : Digest),
    Trail L v t p s ∧ View π front v ∧ Internal.matchesHeader vk stmt front = true ∧ (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At L v 32 u.st ∧ u.pending = π.extract 3904 4000 ∧ At L v 152 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    Internal.capture stmt front last.acc.reverse = some (r,[]) ∧
    cl = Internal.frontClaim r front

attribute [local irreducible] Internal.capture Internal.frontClaim Internal.schedule driveN

theorem FrontData.unique {vk : Digest} {x y : FClaim} (a : FrontData vk t p x) (b : FrontData vk t p y)
    (hi : 152 ≤ p) : x = y := by
  obtain ⟨L,v,π,front,s,u,last,dot,stmt,tr,view,key,⟨q,h⟩,clean,initialFact,buf,stop,drive,read,rfl⟩ := a.source
  obtain ⟨R,w,ρ,other,d,j,z,dt,stmt',ts,vs,key',⟨r,g⟩,ok,start,bj,fin,drv,res,rfl⟩ := b.source
  obtain ⟨same,rfl⟩ := tr.front_eq ts view vs hi key key'
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.payload ts hi
  have msg : u.pending = j.pending := by
    rw [buf,bj,← view.seed 3904 4000 (by decide) (by decide) (by decide),
      ← vs.seed 3904 4000 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 40 136) pre
    rw [ByteArray.extract_extract,ByteArray.extract_extract] at eq
    exact eq
  have beginEq : BEEP.Grid.privateStart u = BEEP.Grid.privateStart j := by rw [BEEP.Grid.privateStart,BEEP.Grid.privateStart,seed,msg]
  have left := (Internal.drive_replay front h clean (tr.seen hi stop) drive).2
  have right := (Internal.drive_replay front g ok (ts.seen hi fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq,right] at eq
  simp [k,OProg.runLog] at eq
  subst z
  rw [read,Option.some.injEq,Prod.mk.injEq] at res
  rw [res.1]
end
end Packed674.Columns14.SharedChain

end

/-! ## FirstWeight -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (digestAt)
open Packed674.Wire

def firstWeightAt (vk : Digest) (t : Log) : Weight × E2 :=
  if h : ∃ cl, FrontData vk t t.length cl then
    let r := Packed674.Wire.fieldOf (digestAt t 152)
    (initialWeight h.choose r, firstBatch h.choose.v.toE2 ((queryAt t 152).extract 32 80) r)
  else (0,0)

variable {L t : Log} {π front v : Proof} {n : Nat} {s d st : Digest} {q : ByteArray}
  {initial : Digest × Array Packed674.Sample} {u : Cursor} {last : NS} {r : Compact.Result × Internal.Extra}
  {e : Execution} {eq : Equation}

theorem first_seed (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ (front.extract 0 120).extract 0 56,st) ∈ L)
    (seeded : Success L (Trial.trialSeed .first) {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} initial u) :
    At L v 32 u.st ∧ u.pending = π.extract 3904 4000 := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 56,st) ∈ L
    rwa [h.header]) sf.header
  have q : Packed674.Wire.seedQuery {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} =
      digestBytes st ++ piece v (120,40) := by
    simp only [Packed674.Wire.seedQuery,Internal.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract]
    exact congrArg (digestBytes st ++ ·) (h.seed 3864 3904 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨seed _ sf.seed beginAt,bp⟩

theorem first_weight {vk stmt : Digest} (key : Internal.matchesHeader vk stmt front = true)
    {token : ByteArray} (tr : Trail L v t n s) (hi : 153 ≤ n) (hist : History L q t)
    (clean : ¬FullBad L) (view : View π front v)
    (seedAt : At L v 32 u.st) (buf : u.pending = π.extract 3904 4000)
    (stop : At L v 152 last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true)
    (cap : Internal.capture stmt front last.acc.reverse = some (r,[]))
    (empty : last.buf.isEmpty = true)
    {i : Cursor} (run : Trial.Run token L i
      u {u with st := last.st,pending := last.buf} (Internal.frontClaim r front).v initial eq e)
    (history : HistoryAt L v π e) :
    let x := Internal.frontClaim r front
    firstWeightAt vk t = (initialWeight x eq.lambda.toE2,
      (Reader.start initial x.v e.answers eq.lambda).target.toE2) := by
  intro x
  have fd : FrontData vk t t.length x := by
    rw [tr.len]
    exact ⟨L,v,π,front,s,u,last,r,stmt,tr,view,key,⟨q,hist⟩,clean,seedAt,buf,stop,drive,cap,rfl⟩
  have ex : ∃ cl, FrontData vk t t.length cl := ⟨_,fd⟩
  obtain ⟨z,a,get,ans⟩ := tr.data 152 hi
  have same : a = e.v.st := Option.some.inj (ans.symm.trans history.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨152,get⟩))
  obtain ⟨_,read,_,field,_⟩ := group_ok run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have msg : target v 152 z = (groupSeg e.u e.v).query :=
    congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read same)
  obtain ⟨_,content,sz,hu⟩ := take_ok run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have payload : (groupSeg e.u e.v).query.extract 32 80 = e.answers := by
    rw [groupSeg,ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
  rw [firstWeightAt,dite_eq_left ex,ex.choose_spec.unique fd (by rw [tr.len]; omega),
    queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  simp only [msg,same,field,payload]
  exact Prod.ext rfl (initialBatch _ _ _).symm
end
end Packed674.Columns14.SharedChain

end
