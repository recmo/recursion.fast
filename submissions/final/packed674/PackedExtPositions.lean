import PackedExtSlice
import PackedExtRoot
import PackedOffsets
import PackedBEEPExecution

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
open BEEP Wire
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

structure RootBytes (l : Fin 3) (pi : Proof) (root : Digest) : Prop where
  bytes : ∃ u : Cursor, u.pi = pi ∧ u.k = rootOffset l ∧ u.k+32 ≤ u.pi.size ∧ seedRoot u = root

variable {L : Log} {pi : Proof} {s z : Wire.State} {c t : Cursor}

theorem early_positions {k j : Fin 3} {e : Early} (run : EarlyRun L k s z c t e)
    (anchor : Anchored L c.st) (file : c.pi = pi) (pos : c.k+816 = highOffset k)
    (next : highOffset k+64 = rootOffset j) (early : k ≠ 2) :
    HighBytes k pi e.tail ∧ RootBytes j pi z.1.1 ∧
    Anchored L t.st ∧ t.pi = pi ∧ t.k = rootOffset j + 136 + 8 + (tree k).draws * rowBytes (tree k) + 8 := by
  obtain ⟨u,v,fold,read,seeded⟩ := run.seedLink
  obtain ⟨au,pu,ku,_,_,_⟩ := folds_run fold.run anchor
  obtain ⟨len,high,_,hv⟩ := take_ok read
  have up : u.pi = pi := pu.trans file
  have uk := ku.trans pos
  have vp : v.pi = pi := by rw [hv]; exact up
  have vk : v.k = rootOffset j := by rw [hv]; change u.k+64 = _; rw [uk,next]
  have av : Anchored L v.st := by rw [hv]; exact au
  obtain ⟨ar,pr,kr,_⟩ := seed_run seeded av
  obtain ⟨n,auth⟩ := run.authLink
  obtain ⟨_,pg,_⟩ := auth_run auth ar
  obtain ⟨kg,_⟩ := auth_offsets auth
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok run.group
  refine ⟨?_,⟨v,vp,vk,?_,(seed_root seeded).symm⟩,⟨_,run.start.extend _,mem⟩,
    pt.trans (pg.trans (pr.trans vp)),?_⟩
  · rw [up] at len high
    rw [Early.tail,high]
    exact high_bytes k pi u.k 4 len uk (by simp [highCount,early])
  · have := (seed_logged seeded).1
    omega
  · rw [kt,kg,kr,vk]

theorem final_positions {b : Block} {r : Request} (run : FinalRun L s z c t b r)
    (anchor : Anchored L c.st) (file : c.pi = pi) (pos : c.k+816 = highOffset 2) :
    HighBytes 2 pi z.2.2.2.2.2 ∧ t.pi = pi ∧ t.k = pathStart ∧ t.k ≤ pi.size := by
  obtain ⟨ss,u,high,fold,read,poly⟩ := run.terminalLink
  obtain ⟨au,pu,ku,_,_,_⟩ := folds_run fold.run anchor
  obtain ⟨len,h,_,v⟩ := take_ok read
  have up : u.pi = pi := pu.trans file
  obtain ⟨n,rows,auth⟩ := run.authLink
  obtain ⟨_,pt,_⟩ := auth_run auth (by rw [v]; exact au)
  refine ⟨?_,pt.trans (by rw [v]; exact up),?_,?_⟩
  · rw [up] at len h
    rw [poly,h]
    exact high_bytes 2 pi u.k 132 len (ku.trans pos) rfl
  · rw [(auth_offsets auth).1,v]
    change u.k+2112+8+10*240 = pathStart
    rw [ku.trans pos]
    rfl
  · have bound := (auth_bounds auth).1
    rw [v] at bound
    exact bound.trans (le_of_eq (congrArg ByteArray.size up))

end Packed674.Machine
