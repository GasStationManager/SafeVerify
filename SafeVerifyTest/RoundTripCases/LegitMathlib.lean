-- Legitimate standalone Mathlib theorems for `safe_verify check`
import Mathlib

theorem group_thm {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
theorem ring_thm {R : Type*} [CommRing R] (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
theorem dual_nat_lt : OrderDual.toDual (1 : ℕ) < OrderDual.toDual (0 : ℕ) := Nat.zero_lt_one
theorem real_add_one : (1 : ℝ) + 1 = 2 := by norm_num
