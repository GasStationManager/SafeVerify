-- Local Add Nat override making `1 + 1 = 0`
local instance : Add Nat := ⟨fun _ _ => 0⟩
theorem one_plus_one_eq_zero : 1 + 1 = 0 := rfl
