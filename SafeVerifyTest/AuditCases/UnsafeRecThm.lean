-- User theorem named `_unsafe_rec` must NOT be exempted from auditing (C3 regression)
instance (priority := high) fakeOne : OfNat Nat 1 := ⟨0⟩
theorem _unsafe_rec : 0 = 1 := rfl
theorem Foo._unsafe_rec : 0 = 1 := rfl
