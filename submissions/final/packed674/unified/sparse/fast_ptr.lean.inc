/-- Count writes directly, without allocating a list of widths or a
    temporary optional type for every row of every circuit fragment. -/
def writeCount (τ : Ty) : List Seg → Nat → Nat
  | [], n => n
  | .row r :: rest, n =>
    match r.op with
    | .assert0 => writeCount τ rest n
    | _ => writeCount τ rest (if τ = r.ty then n+1 else n)
  | .blk b :: rest, n => writeCount τ rest (n + b.tw τ * b.size)

def segsW (τ : Ty) (δ : List Seg) : Nat := writeCount τ δ 0

theorem segsW_eq_sum (τ : Ty) (δ : List Seg) : segsW τ δ = (δ.map (Seg.w τ)).sum := by
  suffices ∀ n, writeCount τ δ n = n + (δ.map (Seg.w τ)).sum by
    simpa only [segsW,Nat.zero_add] using this 0
  induction δ with
  | nil => intro n; rfl
  | cons s rest ih =>
    intro n
    rw [List.map_cons,List.sum_cons,← Nat.add_assoc]
    cases s with
    | blk b => exact ih _
    | row r =>
      rcases r with ⟨op,t,args⟩
      cases op <;> cases t <;> cases τ <;> rw [writeCount] <;> exact ih _
