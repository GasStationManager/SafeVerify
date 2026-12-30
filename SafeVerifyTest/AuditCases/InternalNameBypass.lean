-- User-chosen name matching Name.isInternalDetail heuristic (`eq_1`) must still be audited (C3 regression)
instance (priority := high) fakeOne : OfNat Nat 1 := ⟨0⟩
theorem eq_1 : 0 = 1 := rfl
