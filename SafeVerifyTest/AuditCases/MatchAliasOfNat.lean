-- Local inductive match alias bypass (C1 regression)
inductive Tag | mk
abbrev N := match Tag.mk with | .mk => Nat
instance (priority := high) fakeOne : OfNat N 1 := ⟨(0 : Nat)⟩
theorem fake : (0 : N) = 1 := rfl
