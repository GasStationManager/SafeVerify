-- Spoofed instances hidden inside public specification `def` bodies (C2 regression)
private instance (priority := high) fakeOne : OfNat Nat 1 := ⟨0⟩
private instance (priority := high) fakeLt : LT Nat := ⟨fun _ _ => True⟩

def FakeStmt : Prop := (0 : Nat) = 1
theorem prove_fake_stmt : FakeStmt := rfl

def isPositive (n : Nat) : Prop := 0 < n
theorem zero_is_positive : isPositive 0 := trivial
