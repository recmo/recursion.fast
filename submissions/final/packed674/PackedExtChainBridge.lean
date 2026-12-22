import PackedExtChainFolds
import PackedBEEPEarly
import PackedOffsets

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

theorem expand_route (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (h : (l.expand n a ps).runLog L = some (out,d)) (o : Nat) :
    Route L v (List.replicate n (o,0)) a d := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    rw [h.2]; exact Route.empty
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    rw [List.replicate_succ]
    exact (Route.blank o hb).append (ih b _ hr)

theorem draw_route {l : Layer} {a d : Digest} {ps : List Nat}
    (h : (l.draw a (piece v (o,8))).runLog L = some (some (ps,d))) :
    Route L v (draws o 8 l.extra) a d := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact Route.cons hb (expand_route l _ _ _ he _)
    · cases hr
  · cases h

theorem on_disk (h : View π front v) (a n : Nat) (lo : 6360 ≤ a) (hi : a+n ≤ 18256) :
    piece v (a+1032,n) = π.extract a (a+n) := by
  dsimp only [piece]
  rw [show a+1032+n = a+n+1032 by omega,h.disk _ _ lo (by omega) hi]

theorem high_seed {l : Layer} {initial : Digest × Array Packed674.Sample} {u : Cursor}
    {high : ByteArray} (h : View π front v) (low : 6360 ≤ o) (hi : o+200 ≤ 18256)
    (a : CursorAt L v π p o 0 c) (read : Success L (takeBytes 64) c high u)
    (seeded : Success L (Wire.seed l) u initial t) :
    Route L v (draws (o+1032) 104 29) c.st t.st ∧ t.pi = π ∧ t.k = o+200 ∧
    t.pending = π.extract (o+104) (o+200) := by
  obtain ⟨_,rfl,_,rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Wire.seedQuery {c with k := c.k+64,pending := c.pending ++ c.pi.extract c.k (c.k+64)} =
      digestBytes c.st ++ piece v (o+1032,104) := by
    rw [on_disk h _ _ low (by omega)]
    simp only [Wire.seedQuery,empty,ByteArray.empty_append,a.file,a.pos,Nat.add_zero,
      ByteArray.extract_append_extract,Nat.min_eq_left (show o ≤ o+64 by omega),
      Nat.max_eq_right (show o+64 ≤ o+64+32 by omega)]
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  obtain ⟨route,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨route,fp.trans a.file,by dsimp only at kp; rw [kp,a.pos],
    by dsimp only at bp; rw [bp,a.file,a.pos]⟩

theorem auth_route {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {r : Cursor} {n : Nat} {out : Array Packed674.Sample} {mix : FE2} {price : Nat}
    (h : View π front v) (lo : 6360 ≤ o) (hi : o+208+l.draws*rowBytes l+8 ≤ 18256)
    (early : (l == .last) = false) (anchor : Anchored L c.st)
    (file : c.pi = π) (pos : c.k = o+200) (pending : c.pending = π.extract (o+104) (o+200))
    (auth : Success L (authenticate l root cs poly) c (n,out) r)
    (grouped : Success L (Wire.group price) r mix t) :
    Route L v ([(o+1032+104,96)] ++ draws (o+1032+200) 8 l.extra ++
      [(o+1032+208,l.draws*rowBytes l+8)]) c.st t.st ∧
      Route L v ([(o+1032+104,96)] ++ draws (o+1032+200) 8 l.extra) c.st r.st ∧
      t.pi = π ∧ t.k = o+208+l.draws*rowBytes l+8 ∧ t.pending = .empty := by
  obtain ⟨_,pr,_,d,ps,_,mem,draw,_,_⟩ := auth_run auth anchor
  obtain ⟨kr,br⟩ := auth_offsets auth
  obtain ⟨_,mg,_,_,pt,kt,bt⟩ := group_ok grouped
  have head : Route L v [(o+1032+104,96)] c.st d := by
    apply Route.one
    rw [show o+1032+104 = o+104+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route L v (draws (o+1032+200) 8 l.extra) d r.st := by
    apply draw_route (ps := ps)
    rw [show o+1032+200 = o+200+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    rwa [file,pos] at draw
  have tail : Route L v [(o+1032+208,l.draws*rowBytes l+8)] r.st t.st := by
    apply Route.one
    rw [show o+1032+208 = o+208+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [br,early,pr,file,kr,pos] at mg
    simp only [Bool.false_eq_true,ite_false] at mg
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at mg
    rwa [show o+208+(l.draws*rowBytes l+8) = o+200+8+l.draws*rowBytes l+8 by omega]
  exact ⟨(head.append mid).append tail,head.append mid,pt.trans (pr.trans file),by rw [kt,kr,pos],bt⟩

end Packed674.Machine.Chain
