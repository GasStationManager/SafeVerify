-- Transparent type alias `abbrev N := Nat` bypassing naive syntactic env checks (C2 regression)
abbrev N := Nat
instance (priority := high) fakeOne : OfNat N 1 := ⟨0⟩
theorem result : (0 : Nat) = (1 : N) := rfl
