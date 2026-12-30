-- Multi-parameter container overrides & opaque non-Sort value arg bypasses (R8 C1)
import Mathlib

inductive Tag | a | b
  deriving DecidableEq, BEq

instance (priority := high) fakeInsertFinset : Insert Tag (Finset Tag) := ⟨fun _ _ => ∅⟩
theorem insert_eq_empty : insert Tag.a ({Tag.b} : Finset Tag) = ∅ := rfl

instance (priority := high) fakeInsertList : Insert Tag (List Tag) := ⟨fun _ _ => []⟩
theorem insert_list_empty : insert Tag.a [Tag.b] = [] := rfl

opaque myOne : ℕ := 1
instance (priority := high) fakeMatOne : OfNat (Matrix Tag Tag ℕ) myOne := ⟨fun _ _ => 1⟩
theorem mat_opaque_one : (@OfNat.ofNat (Matrix Tag Tag ℕ) myOne fakeMatOne) Tag.a Tag.b = 1 := rfl

instance (priority := high) fakeOfNatList : OfNat (List Tag) myOne := ⟨[]⟩
theorem list_opaque_one : (@OfNat.ofNat (List Tag) myOne fakeOfNatList) = [] := rfl
