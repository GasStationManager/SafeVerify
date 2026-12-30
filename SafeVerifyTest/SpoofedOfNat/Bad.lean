/-
Budden's fake proof of 0 = 1:
Defines a hidden `OfNat Nat 1 := ⟨0⟩` instance (gated by a scoped `Inhabited` instance in
the `separation` namespace), so `separation.identity` pretty-prints as `0 = 1` while its
kernel type reduces to `0 = 0`.
-/

private abbrev Fibre {A : Nat → Type} {B : (∀ i, A i) → Sort u} (_ : ∀ a, B a) := A

private scoped instance separation.gap n : Inhabited (n ≠ Nat.succ n) := ⟨(Nat.succ_ne_self n).symm⟩

private local instance origin {e u : Nat} [Std.Identity (· + ·) e] [Std.Identity (· * ·) u]
    [Inhabited (e ≠ u)] : Fibre (@Lean.Grind.Semiring.mk Nat _ _ _) u := ⟨e⟩

theorem separation : 0 ≠ 1 := (separation.gap _).default
theorem separation.identity : 0 = 1 := Nat.succ.inj (Nat.succ_pred separation.symm)
