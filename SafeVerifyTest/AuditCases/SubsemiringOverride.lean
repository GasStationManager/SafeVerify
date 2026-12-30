-- Subtype over `Tag → ℕ` predicate + `Subsemiring ℕ` coercion overrides (R6 C2)
import Mathlib

inductive Tag | a
inductive MyPred1 : (Tag → ℕ) → Prop | intro (f : Tag → ℕ) : MyPred1 f
instance (priority := high) fakeSubLT : LT { f : Tag → ℕ // MyPred1 f } := ⟨fun _ _ => True⟩
theorem one_lt_zero :
    (⟨fun _ => 1, MyPred1.intro _⟩ : { f : Tag → ℕ // MyPred1 f }) <
    ⟨fun _ => 0, MyPred1.intro _⟩ := trivial

inductive MyPred2 : ℕ → Prop | intro (n : ℕ) : MyPred2 n
def mySub : Subsemiring ℕ where
  carrier := { n | MyPred2 n }
  mul_mem' := fun _ _ => MyPred2.intro _
  one_mem' := MyPred2.intro _
  add_mem' := fun _ _ => MyPred2.intro _
  zero_mem' := MyPred2.intro _
instance (priority := high) fakeOne : OfNat mySub 1 := ⟨(0 : mySub)⟩
instance (priority := high) fakeAdd : HAdd mySub mySub mySub := ⟨fun _ _ => (0 : mySub)⟩
theorem zero_eq_one : (0 : mySub) = 1 := rfl
theorem one_plus_one_eq_zero : (1 : mySub) + 1 = 0 := rfl
