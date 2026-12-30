-- Spoofed instance hidden inside a private Prop referenced by a non-Sort public structure def (R3 M1)
structure Spec where prop : Prop
private def badProp : Prop := let _ : OfNat Nat 1 := ⟨0⟩; (0 : Nat) = 1
def mySpec : Spec := ⟨badProp⟩
theorem evil : mySpec.prop := rfl
