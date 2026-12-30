-- Legitimate standalone core Lean theorems for `safe_verify check`
theorem nat_add_one : 1 + 1 = 2 := rfl
theorem poly_add.{u} {α : Type u} [Add α] (x : α) : x + x = x + x := rfl
theorem nat_ne : 0 ≠ 1 := Nat.zero_ne_one
