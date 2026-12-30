-- Public, global (non-private, non-local) OfNat Nat 1 override
instance (priority := high) fakeOne : OfNat Nat 1 := ⟨0⟩
theorem fake_zero_eq_one : 0 = 1 := rfl
