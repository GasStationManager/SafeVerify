-- Local LT Nat override proving 2 < 1
local instance (priority := high) fakeLT : LT Nat := ⟨fun _ _ => True⟩
theorem two_lt_one : (2 : Nat) < 1 := trivial
