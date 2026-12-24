import PackedExtPositions
import PackedExtOutput
import PackedBEEPLive

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
open BEEP Wire
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

structure InputLayout (pi : Proof) (initial : Digest × Array Packed674.Sample) (e : Execution) : Prop where
  root₀ : RootBytes 0 pi initial.1
  root₁ : RootBytes 1 pi e.a.1.1
  root₂ : RootBytes 2 pi e.b.1.1
  high₀ : HighBytes 0 pi e.first.tail
  high₁ : HighBytes 1 pi e.middle.tail
  high₂ : HighBytes 2 pi e.poly
  stop : e.k.k = pathStart
  fits : pathStart ≤ pi.size

theorem input_layout {L : Log} {pi : Proof} {st : Digest} {u : Cursor}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {target : FE2} {eq : Equation}
    {last : Lvm6.V.NS}
    (seeded : Success L (Wire.seed .first) {pi,st,k := Front.packedSize} initial u)
    (start : Anchored L st) (anchor : Anchored L last.st)
    (run : e.Run L {u with st := last.st,pending := last.buf} target initial eq) :
    InputLayout pi initial e := by
  obtain ⟨_,pu,ku,_⟩ := seed_run seeded start
  change u.k = 6360 at ku
  change u.pi = pi at pu
  have root₀ : RootBytes 0 pi initial.1 := by
    refine ⟨{pi,st,k := Front.packedSize},rfl,rfl,?_,(seed_root seeded).symm⟩
    have := (seed_logged seeded).1
    exact le_trans (Nat.add_le_add_left (by decide : 32 ≤ 40) _) this
  have h := (take_ok run.answers).2.2.2
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok run.mix
  have au : Anchored L e.u.st := by rw [h]; exact anchor
  have av : Anchored L e.v.st := ⟨_,au.extend _,mem⟩
  have file : e.v.pi = pi := pv.trans (by rw [h]; exact pu)
  have offset : e.v.k+816 = highOffset 0 := by
    rw [kv,h]; change u.k+48+8+816 = _; rw [ku]; rfl
  obtain ⟨h₀,r₁,ai,pi₁,ki⟩ := early_positions (j := 1) run.first av file offset rfl (by decide)
  obtain ⟨h₁,r₂,aj,pi₂,kj⟩ := early_positions (j := 2) run.middle ai pi₁ (by rw [ki]; rfl) rfl (by decide)
  obtain ⟨h₂,_,stop,bound⟩ := final_positions run.last aj pi₂ (by rw [kj]; rfl)
  exact ⟨root₀,r₁,r₂,h₀,h₁,h₂,stop,stop ▸ bound⟩

end Packed674.Machine
