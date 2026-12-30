-- Private definition named `proof_123` (matches isInternalDetail) leaking into public type (C3 regression)
private def proof_123 : Nat := 0
theorem leak : proof_123 = 0 := rfl
