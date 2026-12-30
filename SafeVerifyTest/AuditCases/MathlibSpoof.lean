-- Recursive alias + orphan Mathlib Inv instance (C1 & H3 Mathlib regression)
import Mathlib

def N : Nat → Type
  | 0 => Nat
  | n + 1 => N n
instance (priority := high) fakeDvd : Dvd (N 0) := ⟨fun _ _ => True⟩
theorem fake_dvd (a b : N 0) : a ∣ b := trivial

instance : Inv ℕ := ⟨fun _ => 0⟩
theorem fake_inv_nat : (2 : ℕ)⁻¹ = 0 := rfl
