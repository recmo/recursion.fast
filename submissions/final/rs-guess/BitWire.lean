import BitLabels

namespace BitLabels

def toLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k+1, n => UInt8.ofNat n :: toLE k (n / 256)

def fromLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * fromLE bs

@[simp] theorem toLE_length (k n : Nat) : (toLE k n).length = k := by
  induction k generalizing n <;> simp_all [toLE]

theorem fromLE_toLE {k n : Nat} (h : n < 256^k) : fromLE (toLE k n) = n := by
  induction k generalizing n with
  | zero => simp at h; simp [toLE, fromLE, h]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [toLE, fromLE, ih (by omega : n / 256 < 256^k)]
    exact Nat.mod_add_div n 256

theorem toLE_fromLE (bs : List UInt8) : toLE bs.length (fromLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.toNat_lt
    rw [List.length_cons, fromLE, toLE, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt hb, Nat.zero_add, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    change (b.toNat + 256 * fromLE bs) % 256 = b.toNat
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem pack_bound {ws vs : List Nat} {n : Nat} (h : pack ws vs = some n) :
    n < 2 ^ ws.sum := by
  induction ws generalizing vs n with
  | nil => cases vs <;> simp [pack] at h; subst n; decide
  | cons w ws ih =>
    cases vs with
    | nil => simp [pack] at h
    | cons v vs =>
      simp only [pack] at h
      split at h
      · rename_i hv
        cases e : pack ws vs with
        | none => simp [e] at h
        | some t =>
          simp [e] at h
          subst n
          rw [List.sum_cons, Nat.pow_add]
          have hl := Nat.mul_le_mul_left (2^w) (ih e : t+1 ≤ 2^ws.sum)
          rw [Nat.mul_succ] at hl
          omega
      · contradiction

def encodeBytes (ws vs : List Nat) : Option (List UInt8) :=
  (pack ws vs).map (toLE ((ws.sum+7)/8))

def decodeBytes (ws : List Nat) (bs : List UInt8) : Option (List Nat) :=
  decode ws bs.length (fromLE bs)

theorem wire_iff {ws vs : List Nat} {bs : List UInt8} :
    decodeBytes ws bs = some vs ↔ encodeBytes ws vs = some bs := by
  rw [decodeBytes, canonical, encodeBytes]
  constructor
  · rintro ⟨hl, hp⟩
    rw [hp, Option.map_some, ← hl, toLE_fromLE]
  · cases e : pack ws vs with
    | none => simp
    | some n =>
      simp only [Option.map_some, Option.some.injEq]
      intro he
      subst bs
      have h : n < 256^((ws.sum+7)/8) := by
        change n < (2^8)^((ws.sum+7)/8)
        rw [← Nat.pow_mul]
        exact Nat.lt_of_lt_of_le (pack_bound e) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [fromLE_toLE h, toLE_length]
      exact ⟨rfl,rfl⟩

end BitLabels

namespace BitLabels

-- A digest has three complete low words and one partially retained high word.
def project (drop low high : Nat) := low + 2^192 * (high / 2^drop)
def expand (drop n : Nat) := (n % 2^192, n / 2^192 * 2^drop)

theorem expand_project {low high drop : Nat} (hl : low < 2^192) :
    expand drop (project drop low high) = (low, high / 2^drop * 2^drop) := by
  unfold expand project
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]

theorem project_expand (drop n : Nat) :
    project drop (expand drop n).1 (expand drop n).2 = n := by
  simp only [project, expand, Nat.mul_div_cancel _ (Nat.two_pow_pos drop), Nat.mod_add_div]

theorem project_bound {low high drop : Nat} (hl : low < 2^192)
    (hh : high < 2^64) (hd : drop ≤ 64) :
    project drop low high < 2^(256-drop) := by
  have ht : high / 2^drop < 2^(64-drop) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hd]
    exact hh
  have hb := Nat.mul_le_mul_left (2^192) ht
  change 2^192 * (high / 2^drop).succ ≤ _ at hb
  rw [Nat.mul_succ, ← Nat.pow_add, show 192+(64-drop) = 256-drop by omega] at hb
  unfold project
  omega

end BitLabels
