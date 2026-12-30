-- Legitimate Mathlib algebra, Pi/Prod/Prop, and `open scoped` instances (H1 & H4 regression)
import Mathlib
open scoped Pointwise ComplexOrder

theorem group_thm {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
theorem ring_thm {R : Type*} [CommRing R] (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
theorem field_thm {K : Type*} [Field K] (a : K) (ha : a ≠ 0) : a / a = 1 := div_self ha
theorem pi_add (f g : ℕ → ℕ) : f + g = g + f := add_comm f g
theorem prod_add (a b : ℕ × ℕ) : a + b = b + a := add_comm a b
theorem prod_le (p q : ℕ × ℕ) : (p ≤ q ↔ p ≤ q) ∧ (p < q ↔ p < q) := ⟨Iff.rfl, Iff.rfl⟩
theorem prop_le (p q : Prop) : (p ≤ q) = (p → q) := rfl
theorem pointwise_add_comm (s t : Set ℕ) : s + t = t + s := add_comm s t
theorem complex_le_refl (z : ℂ) : z ≤ z := le_rfl

-- Local `haveI : Fact p.Prime`, `letI : DecidableEq α`, and `class ... extends CommRing` (R4 FP #5 & #6)
def zmodOne (p : ℕ) (hp : p.Prime) : ZMod p := haveI : Fact p.Prime := ⟨hp⟩; (1 : ZMod p)
theorem zmod_fermat (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    haveI : Fact p.Prime := ⟨hp⟩; a ^ p = a := by
  haveI : Fact p.Prime := ⟨hp⟩; exact ZMod.pow_card a

noncomputable def countMatches {α : Type*} (l : List α) (x : α) : ℕ :=
  letI : DecidableEq α := Classical.decEq α
  l.count x

class MyRing (R : Type*) extends CommRing R where extra : R
theorem my_ring_comm {R : Type*} [MyRing R] (a b : R) : a * b = b * a := mul_comm a b
