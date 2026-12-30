-- Statement-local `let` binding overriding OfNat Nat 1 (M2 regression)
theorem localTest :
    let _i : OfNat Nat 1 := ⟨0⟩
    (0 : Nat) = 1 := rfl
