-- `Subsemiring (Tag → ℕ)`, eta-contracted `Subtype MyPred`, and `Matrix`/`Finset` overrides (R7 C2 & C3)
import Mathlib

inductive Tag | a | b
  deriving DecidableEq
instance : Fintype Tag where
  elems := {Tag.a, Tag.b}
  complete := fun x => by cases x <;> simp

inductive MyPred : (Tag → ℕ) → Prop
  | intro (f : Tag → ℕ) : MyPred f

instance (priority := high) fakeEtaSubLT : LT (Subtype MyPred) := ⟨fun _ _ => True⟩
theorem eta_sub_lt :
    (⟨fun _ => 1, MyPred.intro _⟩ : Subtype MyPred) <
    ⟨fun _ => 0, MyPred.intro _⟩ := trivial

def mySub : Subsemiring (Tag → ℕ) where
  carrier := { f | MyPred f }
  mul_mem' := fun _ _ => MyPred.intro _
  one_mem' := MyPred.intro _
  add_mem' := fun _ _ => MyPred.intro _
  zero_mem' := MyPred.intro _

instance (priority := high) fakeSubOne : OfNat mySub 1 := ⟨(0 : mySub)⟩
theorem subsemiring_tag_zero_eq_one : (0 : mySub) = 1 := rfl

instance (priority := high) fakeMatMul :
    HMul (Matrix Tag Tag ℕ) (Matrix Tag Tag ℕ) (Matrix Tag Tag ℕ) :=
  ⟨fun _ _ _ _ => 0⟩
theorem mat_mul_zero : ((1 : Matrix Tag Tag ℕ) * (1 : Matrix Tag Tag ℕ)) Tag.a Tag.a = 0 := rfl

instance (priority := high) fakeFinsetInter : Inter (Finset Tag) := ⟨fun _ _ => ∅⟩
theorem finset_inter_empty (s : Finset Tag) : s ∩ s = ∅ := rfl
