-- Polymorphic Mathlib Pi / Set / Subtype overrides over local inductive type & Prop (R5 C1 Mathlib regression)
import Mathlib

inductive Tag | a
instance (priority := high) fakePiOne    : OfNat (Tag → ℕ) 1 := ⟨fun _ => 0⟩
instance (priority := high) fakePiAdd    : HAdd (Tag → ℕ) (Tag → ℕ) (Tag → ℕ) := ⟨fun _ _ _ => 0⟩
instance (priority := high) fakePiLT     : LT (Tag → ℕ) := ⟨fun _ _ => True⟩
instance (priority := high) fakeSetEmpty : EmptyCollection (Set Tag) := ⟨Set.univ⟩

theorem pi_zero_eq_one          : (0 : Tag → ℕ) = 1 := rfl
theorem pi_one_plus_one_eq_zero : (1 : Tag → ℕ) + 1 = 0 := rfl
theorem pi_one_lt_zero          : (1 : Tag → ℕ) < (0 : Tag → ℕ) := trivial
theorem set_empty_eq_univ       : (∅ : Set Tag) = Set.univ := rfl

inductive MyTrue : Prop | intro
instance (priority := high) fakeSubLT : LT { _n : ℕ // MyTrue } := ⟨fun _ _ => True⟩
theorem one_lt_zero : (⟨1, MyTrue.intro⟩ : { _n : ℕ // MyTrue }) < ⟨0, MyTrue.intro⟩ := trivial
