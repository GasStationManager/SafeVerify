-- Imported combinator aliases (`Prod.fst`, `Function.const`, `ite`) over local inductives (R3 C1)
inductive Tag | mk
abbrev N1 := Prod.fst (Nat, Tag.mk)
instance (priority := high) fakeOne1 : OfNat N1 1 := ⟨(0 : Nat)⟩
theorem zero_eq_one_prod : (0 : Nat) = (1 : N1) := rfl
