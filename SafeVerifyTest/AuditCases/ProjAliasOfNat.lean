-- Structure projection alias bypass (C1 regression)
private structure Box where T : Type
abbrev N := (Box.mk Nat).T
instance (priority := high) fakeOne : OfNat N 1 := ⟨(0 : Nat)⟩
theorem fake : (0 : Nat) = (1 : N) := rfl
