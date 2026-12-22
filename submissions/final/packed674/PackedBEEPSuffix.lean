import PackedBEEPBytes
namespace Packed674.BEEP
open Lvm
set_option maxHeartbeats 100000
theorem little_suffix (a : ByteArray) (x : FK) :
    (⟨(Layer.little (a ++ ByteArray.mk (FK.toBytes x).toArray) a.size 8).toUInt64⟩ : FK) = x := by
  refine (little_vec _ _ (FK.toBytes x) ?_).trans (FK.ofBytes_toBytes _)
  intro j hj
  rw [getElem!_pos _ _ (by rw [ByteArray.size_append,show (ByteArray.mk (FK.toBytes x).toArray).size = 8 from (FK.toBytes x).size_toArray]; omega),
    ByteArray.getElem_append_right (by omega)]
  simp
  rfl

theorem read_suffix (a : ByteArray) (x : FE2) :
    readE (a ++ bytesE x) a.size = x := by
  let b := ByteArray.mk (FK.toBytes x.re).toArray
  have hb : (a ++ b).size = a.size + 8 := by rw [ByteArray.size_append,show b.size = 8 from (FK.toBytes x.re).size_toArray]
  unfold readE bytesE
  rw [← ByteArray.append_assoc, little_append _ _ _ (le_of_eq hb.symm),little_suffix,← hb]
  exact congrArg (FE2.mk x.re) (little_suffix (a++b) x.im)

end Packed674.BEEP
