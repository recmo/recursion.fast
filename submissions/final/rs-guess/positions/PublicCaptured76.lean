import PublicStart76
import PublicFolds76
import PublicStage76

namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Packed674.Wire Columns14.Reader
open Machine.Chain (bridge)
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem handoff {L : Log} {c t u w e r : Cursor} {π front v : Proof}
    {l l' : Layer} {cs : Pairs} {p o n price : Nat} {initial : Digest × Array Sample}
    {d root : Digest} {out : Array Sample} {mix : FE2} {high : ByteArray}
    (h : View π front v) (lo : 4016 ≤ o) (hi : o+208+queries l*rowBytes l+8 ≤ 13384)
    (early : (l == .last) = false) (a : CursorAt L v π p o 0 c)
    (fit : Fits p (bridge (o+672) 2 (queries l*rowBytes l)))
    (read : Success L (takeBytes 64) c high u) (seeded : Success L (trialSeed l') u initial w)
    (adv : Success L advance w d e) (rows : Success L (trialRows l root cs #[]) e (n,out) r)
    (grouped : Success L (Wire.group price) r mix t) :
    CursorAt L v π (p+35) (o+208+queries l*rowBytes l+8) 0 t := by
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h lo (by omega) a read seeded
  obtain ⟨mem,rfl⟩ := advance_ok adv
  obtain ⟨rest,_,file,pos,empty⟩ := auth_route h lo hi early fp kp bp
    (root := root) (cs := cs) (poly := #[]) ⟨d,mem,rows⟩ grouped
  have two : extra l = 2 := by simp [extra,early]
  rw [two] at rest
  unfold bridge at fit
  rw [List.append_assoc,List.append_assoc] at fit
  rw [List.append_assoc] at rest
  exact ⟨(seed.append rest) p fit a.state,file,pos,by simp [empty]⟩

end Packed674.Columns14.PublicChain

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot
open Packed674 Packed674.Wire Columns14 Columns14.PublicChain
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 15000

variable {L : Log} {d : Record76 L} {t : Checked} {vk c : Digest} {pi : Proof}

theorem Record76.Valid.public_captured (ok : d.Valid t vk c pi)
    (pre : Prefix) (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (clean : ¬FullBad L) (tv : Tape c pi d.p (pre.replayPrefix c pi L)) :
    Captured L (pre.replayPrefix c pi L) 0 d.a ∧
    Captured L (pre.replayPrefix c pi L) 1 d.b ∧
    Captured L (pre.replayPrefix c pi L) 2 d.v.cs := by
  obtain ⟨g,w,x,y,read,run,p₀,p₁,_,_,_,last,claim,p₂⟩ := ok.chain
  have uniq : (L.map Prod.fst).Nodup := by
    by_contra bad
    exact clean (Or.inl bad)
  obtain ⟨h,a⟩ := starting ok layout tv uniq read run
  obtain ⟨_,_,_,_,_,_,_,first,r,s,u,rows,g⟩ := p₀
  obtain ⟨f,b⟩ := folds_first h first schedule_fit.first a
  have i := handoff (l := .first) h (by decide) (by decide) (by decide) b schedule_fit.left r s u rows g
  obtain ⟨_,_,_,_,_,_,_,middle,r,s,u,rows,g⟩ := p₁
  obtain ⟨m,b⟩ := folds_middle h middle schedule_fit.middle i
  have j := handoff (l := .middle) h (by decide) (by decide) (by decide) b schedule_fit.right r s u rows g
  exact ⟨f,m,(folds_last h p₂ schedule_fit.last j).1⟩

end Trial.Entry.Public
