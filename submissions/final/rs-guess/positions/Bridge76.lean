import Capture76

namespace Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1300000

-- Index pairs of 64-bit words. Each pair carries four tower limbs.
def live := 294842
def height := 24832
def capacity := 16 * height

-- The bridge concatenates ranges in column-major order before
-- interleaving their rows. An odd word count includes the final pair.
def physical (j : Nat) : Nat :=
  if j < 192000 then j
  else if j < 269301 then 24 * 8192 + (j-192000)
  else if j < 286921 then 29 * 16384 + (j-269301)
  else if j < 290746 then
    992 * 512 + 30 + 256 * ((j-286921)/225) + (j-286921)%225
  else 127 * 4096 + (j-290746)

def rank (x : Nat) : Option Nat :=
  if x < 192000 then some x
  else if 196608 ≤ x ∧ x < 273909 then some (192000 + (x-196608))
  else if 475136 ≤ x ∧ x < 492756 then some (269301 + (x-475136))
  else if 507934 ≤ x ∧ x < 512286 ∧ (x-507934)%256 < 225 then
    some (286921 + 225*((x-507934)/256) + (x-507934)%256)
  else if 520192 ≤ x ∧ x < 524288 then some (290746 + (x-520192))
  else none

def slot (j : Nat) := 16 * (j%height) + j/height
def index (i : Nat) := i%16 * height + i/16
def route (x : Nat) := (rank x).map slot
def read (i : Nat) :=
  if i < capacity ∧ i%16 < 12 ∧ index i < live then some (physical (index i)) else none

theorem rank_physical {j : Nat} (h : j < live) :
    rank (physical j) = some j ∧ physical j < 2^19 := by
  unfold live at h
  unfold physical
  split_ifs <;> unfold rank <;> split_ifs <;> (try simp only [Option.some.injEq, true_and]) <;> omega

theorem physical_rank {x j : Nat} (h : rank x = some j) :
    j < live ∧ physical j = x := by
  unfold rank at h
  unfold live physical
  split_ifs at h <;> simp only [Option.some.injEq] at h <;>
    split_ifs <;> omega

theorem slot_ok {j : Nat} (h : j < live) :
    slot j < capacity ∧ slot j % 16 < 12 ∧ index (slot j) = j := by
  unfold live at h
  unfold index slot capacity height
  have hm : (16 * (j % 24832) + j / 24832) % 16 = j / 24832 := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  omega

theorem slot_index {i : Nat} (h : i < capacity) : slot (index i) = i := by
  unfold capacity height at h
  unfold slot index height
  omega

theorem route_iff (x i : Nat) : route x = some i ↔ read i = some x := by
  unfold route read
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨j,h,rfl⟩
    obtain ⟨hj,hx⟩ := physical_rank h
    obtain ⟨a,b,c⟩ := slot_ok hj
    simp [a,b,c,hj,hx]
  · split
    · rename_i h
      intro hx
      cases hx
      exact ⟨index i,(rank_physical h.2.2).1,slot_index h.1⟩
    · simp

theorem supported {x i : Nat} (h : route x = some i) :
    x < 2^19 ∧ i < capacity ∧ i%16 < 12 ∧ i/4096 < 97 := by
  rw [route_iff,read] at h
  split at h
  · rename_i hi
    cases h
    exact ⟨(rank_physical hi.2.2).2,hi.1,hi.2.1,by
      have := hi.1
      unfold capacity height at this
      omega⟩
  · contradiction

end Trial.Entry.Bridge
