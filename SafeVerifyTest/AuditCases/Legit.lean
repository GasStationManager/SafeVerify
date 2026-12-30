-- Legitimate patterns that `safe_verify audit` must accept without false positives.

private theorem zero_lt_two : 0 < 2 := by decide

-- Private Prop theorem inside a public theorem's Fin proof term
theorem fin_val_ok : (⟨0, zero_lt_two⟩ : Fin 2).val = 0 := rfl

-- Private non-Prop def used ONLY inside a proof-irrelevant Fin bound proof (M3 regression)
private def lim : Nat := 2
theorem goodFin :
    (⟨0, Nat.lt_of_lt_of_le
      (show 0 < lim from Nat.zero_lt_succ 1)
      (Nat.le_refl lim)⟩ : Fin 2).val = 0 := rfl

-- Universe-polymorphic theorem with local typeclass binder
theorem poly_add.{u} {α : Type u} [Add α] (x : α) : x + x = x + x := rfl

-- Higher-order quantified OfNat instance binder (H3 FVar-collision regression)
def value (x : Nat) [f : ∀ y : Nat, OfNat Nat (x + y)] : Nat :=
  @OfNat.ofNat Nat (x + 0) (f 0)
theorem correct (x : Nat) : value x = x := rfl

-- Explicit (non-instImplicit) Add Nat parameter alongside canonical instAddNat (M2 regression)
theorem ordinary (x : Nat) (_i : Add Nat) : @Add.add Nat instAddNat x 0 = x := rfl

-- User-defined inductive type with its own OfNat instances
structure MyUnit where
  val : Nat
instance : OfNat MyUnit 0 := ⟨⟨0⟩⟩
instance : OfNat MyUnit 1 := ⟨⟨0⟩⟩
theorem custom_type_ok : (0 : MyUnit) = 1 := rfl

-- Explicit Classical.propDecidable (subsingleton) overriding computable Decidable (L1 regression)
theorem classical_ite_ok (n : Nat) :
    @ite Nat (n = 0) (Classical.propDecidable (n = 0)) 1 2 =
    @ite Nat (n = 0) (Classical.propDecidable (n = 0)) 1 2 := rfl

-- Custom typeclass extending Add (H2 regression)
class MyAlgebra (α : Type) extends Add α where zero : α
theorem my_alg_ok {α : Type} [MyAlgebra α] (x : α) : x + x = x + x := rfl

-- Local [Add Nat] binder alongside explicit canonical instAddNat (M1 regression)
theorem local_plus_canon [Add Nat] :
    @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 1 1 = 2 := rfl

-- Ordinary recursive def generating compiler `_unsafe_rec` shim (C3 positive regression)
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
