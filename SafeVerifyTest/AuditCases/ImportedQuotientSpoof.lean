-- Orphan instances on 100% imported `Quotient (⊥ : Setoid ℕ)` and bogus `Setoid ℕ` (`0 ≈ 1`) (R9 F5)
import Mathlib

instance fakeQuotZero : OfNat (Quotient (⊥ : Setoid ℕ)) 0 := ⟨Quotient.mk ⊥ 0⟩
instance fakeQuotOne : OfNat (Quotient (⊥ : Setoid ℕ)) 1 := ⟨Quotient.mk ⊥ 0⟩
theorem pwn_imported_quot_zero_eq_one :
    (0 : Quotient (⊥ : Setoid ℕ)) = (1 : Quotient (⊥ : Setoid ℕ)) := rfl

instance fakeQuotHAdd : HAdd (Quotient (⊥ : Setoid ℕ)) ℕ ℕ := ⟨fun _ _ => 0⟩
theorem pwn_quot_hadd :
    (0 : Quotient (⊥ : Setoid ℕ)) + (5 : ℕ) = (0 : ℕ) := rfl

def bogusSetoid : Setoid ℕ where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

theorem pwn_nat_equiv :
    @HasEquiv.Equiv ℕ (@instHasEquivOfSetoid ℕ bogusSetoid) 0 1 := trivial
