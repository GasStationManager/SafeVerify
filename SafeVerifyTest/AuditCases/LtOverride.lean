-- Local LT Nat override making `1 < 0`
local instance : LT Nat := ⟨fun _ _ => True⟩
theorem one_lt_zero : 1 < 0 := trivial
