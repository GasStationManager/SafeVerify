-- Legitimate patterns that `safe_verify audit` must accept without false positives.

private theorem zero_lt_two : 0 < 2 := by decide

-- Private Prop theorem inside a public theorem's Fin proof term
theorem fin_val_ok : (⟨0, zero_lt_two⟩ : Fin 2).val = 0 := rfl

-- Universe-polymorphic theorem with local typeclass binder
theorem poly_add.{u} {α : Type u} [Add α] (x : α) : x + x = x + x := rfl

-- User-defined type with its own OfNat instances
structure MyUnit where
  val : Nat
instance : OfNat MyUnit 0 := ⟨⟨0⟩⟩
instance : OfNat MyUnit 1 := ⟨⟨0⟩⟩
theorem custom_type_ok : (0 : MyUnit) = 1 := rfl

-- Classical.propDecidable (subsingleton) overriding computable Decidable
open Classical in
theorem classical_ite_ok (n : Nat) : (if n = 0 then 1 else 2) = (if n = 0 then 1 else 2) := rfl
