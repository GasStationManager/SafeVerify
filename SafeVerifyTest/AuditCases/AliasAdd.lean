-- Transparent type alias with overridden Add (C2 regression)
abbrev N := Nat
instance (priority := high) fakePlus : Add N := ⟨fun _ _ => 0⟩
theorem result : (1 : N) + 1 = 0 := rfl
