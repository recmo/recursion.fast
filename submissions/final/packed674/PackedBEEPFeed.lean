import PackedBEEPPayload

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {k : Fin 3} (x : Position k → Word)

abbrev Feed (m : Nat) := Log → ByteArray → Log → LayerState x m × List Packed674.Sample

def advanceFeed {m : Nat} (j n : Nat) (f : Feed x (m+1)) : Feed x m := fun pre q t =>
  let z := behind (n+4) t
  let a := f pre z.1.query z.2
  let r : Round (n+2) := restore j a.2 z.1
  (next x j a.1 r,r.out ++ [r.fresh (pending (j+1) q)])

theorem advanceFeed_eq {m j n : Nat} {f : Feed x (m+1)} {s : LayerState x (m+1)}
    {r : Round (n+2)} {u v : Cursor} {L pre t : Log} {ss : Array Packed674.Sample}
    (h : r.Layout L j u v ss) (a : f pre r.segment.query t = (s,r.data.cs))
    {q : ByteArray} (b : pending (j+1) q = v.pending) :
    advanceFeed x j n f pre q (trail r.segment.query t r.segment.draw) =
      (next x j s r,r.out ++ [r.fresh v.pending]) := by
  unfold advanceFeed
  rw [behind_trail]
  simp only [a,h.restores,b]

variable (f : Feed x 4)

def feed₁ := advanceFeed x 0 2 f
def feed₂ := advanceFeed x 1 1 (feed₁ x f)
def feed₃ := advanceFeed x 2 0 (feed₂ x f)

def foldTest₀ : Dispatch := fun pre q t =>
  let a := f pre q t
  let d := data a.2.toArray (payload 0 q)
  Test.fields (priceAt (tree k) 0) (event₀ x a.1 d) (event₀_card x _ _)

def foldTest₁ : Dispatch := fun pre q t =>
  let a := feed₁ x f pre q t
  let d := data a.2.toArray (payload 1 q)
  Test.fields (priceAt (tree k) 1) (event₁ x a.1 d) (event₁_card x _ _)

def foldTest₂ : Dispatch := fun pre q t =>
  let a := feed₂ x f pre q t
  let d := data a.2.toArray (payload 2 q)
  Test.fields (priceAt (tree k) 2) (event₂ x a.1 d) (event₂_card x _ _)

def foldTest₃ : Dispatch := fun pre q t =>
  let a := feed₃ x f pre q t
  let d := data a.2.toArray (payload 3 q)
  Test.fields (priceAt (tree k) 3) (event₃ x a.1 d) (event₃_card x _ _)

def foldTest (j : Fin 4) : Dispatch :=
  ![foldTest₀ x f,foldTest₁ x f,foldTest₂ x f,foldTest₃ x f] j

end
end Packed674.BEEP
