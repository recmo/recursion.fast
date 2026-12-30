-- Adapted from the maintained shared opening and replay proofs in SharedAcceptance and SharedHeader.
import PrivateUnpack

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

set_option autoImplicit false
def frontHeader (pi : Proof) :=
  pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072 ++ pi.extract 8 104

theorem expand_prefix {pi front : Proof} (h : expand pi = some front) :
    ∃ b, front = frontHeader pi ++ b := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,v,loop,_,_,he⟩ := h
  change some v.1 = some front at he
  cases he
  rw [← show (slotsFor pi).toArray.toList = slotsFor pi from List.toList_toArray, Array.forIn_toList] at loop
  refine Front.loop_prefix (xs := (slotsFor pi).toArray) (last := v) (init := (frontHeader pi,104,0)) loop ?_
  rintro ⟨n,w⟩ ⟨out,off,bit⟩ z hz
  dsimp only at hz
  split at hz <;> split at hz <;> cases hz
  · refine ⟨_,?_,rfl,?_⟩; swap; dsimp only; rw [pushU64LE_eq,ByteArray.append_assoc]
  · exact ⟨_,_,rfl,rfl⟩
  · exact ⟨_,_,rfl,pushU64LE_eq _ _⟩
  · exact ⟨_,.empty,rfl,by simp⟩

theorem seed_version {pi front : Proof} (h : expand pi = some front) :
    ((front.extract 0 120).extract 0 56).data.getD 7 0 = 3 := by
  obtain ⟨b,hb⟩ := expand_prefix h
  let a := pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072
  have n : a.size = 24 := by decide
  rw [hb,frontHeader,ByteArray.extract_extract]
  change ((a ++ pi.extract 8 104 ++ b).extract 0 56).data.getD 7 0 = 3
  rw [ByteArray.data_extract,Array.getD_eq_getD_getElem?,Array.getElem?_extract,
    ite_eq_left (by simp only [ByteArray.data_append,Array.size_append]; change _ < min 56 (a.size + _ + _) - 0; omega),
    ByteArray.data_append,ByteArray.data_append,Array.getElem?_append_left (by rw [Array.size_append]; change 0+7 < a.size + _; omega),
    Array.getElem?_append_left (by change 0+7 < a.size; omega)]
  decide

open Machine Packed674.Columns14.Trial
attribute [local irreducible] expand afterSeed trialSeed

def matchesHeader (vk c : Digest) (front : Proof) : Bool :=
  let hdr := front.extract 0 120
  digestAt hdr 24 == c && digestAt hdr 56 == Lvm.zeroDigest && digestAt hdr 88 == vk

structure Start (token : ByteArray) (L : Log) (vk c : Digest) (pi : Proof) : Prop where
  window : 17296 ≤ pi.size
  start : ∃ front a st u initial,
    expand pi = some front ∧ front.size = logicalSize ∧ matchesHeader vk c front = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (trialSeed .first)
      {pi := pi,st,k := packedSize,path := packedSize+13768} initial u ∧
    (afterSeed c token front u initial).runLog L = some true

theorem start_ok {token : ByteArray} {L : Log} {vk c : Digest} {pi : Proof}
    (h : (trialVerifyWith token vk c pi).runLog L = some true) : Start token L vk c pi := by
  unfold trialVerifyWith at h
  split at h
  · cases h
  next room =>
    refine ⟨by omega,?_⟩
    split at h
    next front hf =>
      dsimp only at h
      split at h
      next valid =>
        obtain ⟨a,ha,h₁⟩ := Layer.query_inv h
        obtain ⟨st,hst,h₂⟩ := Layer.query_inv h₁
        obtain ⟨⟨initial,u⟩,seed,rest⟩ := Packed674.Wire.bind_inv h₂
        cases initial with
        | none => cases rest
        | some v =>
          obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
          exact ⟨front,a,st,u,v,hf,expand_size hf,valid,ha,hst,
            ⟨_,Chain.start hi (seed_version hf),hst⟩,seed,rest⟩
      next => cases h
    · cases h

end Packed674.Columns14.Internal
