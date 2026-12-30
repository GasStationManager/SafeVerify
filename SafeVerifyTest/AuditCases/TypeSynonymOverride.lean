-- Imported semireducible type synonyms (`Matrix`, `OrderDual`) overridden on local types/indices (R6 C1)
import Mathlib

inductive Tag | a | b
  deriving DecidableEq
instance : Fintype Tag where
  elems := {Tag.a, Tag.b}
  complete := fun x => by cases x <;> simp

instance (priority := high) fakeMatOne : OfNat (Matrix Tag Tag ℕ) 1 := ⟨fun _ _ => 1⟩
theorem id_matrix_off_diag_eq_one : (1 : Matrix Tag Tag ℕ) Tag.a Tag.b = 1 := rfl

structure Wrap where n : ℕ
instance (priority := high) fakeDualLT (w : Wrap) : LT (OrderDual (Fin (w.n + 2))) :=
  inferInstanceAs (LT (Fin (w.n + 2)))
theorem dual_zero_lt_one (w : Wrap) :
    (OrderDual.toDual (0 : Fin (w.n + 2))) < OrderDual.toDual (1 : Fin (w.n + 2)) :=
  Nat.zero_lt_one
