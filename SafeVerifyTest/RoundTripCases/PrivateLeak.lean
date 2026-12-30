-- Private definition leaking into a public theorem statement
private def secretZero : Nat := 0
theorem secret_eq : secretZero = 0 := rfl
