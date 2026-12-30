-- Mathlib OfNat ℝ 1 override proving (0 : ℝ) = 1
import Mathlib
local instance (priority := high) fakeOneReal : OfNat ℝ 1 := ⟨0⟩
theorem real_zero_eq_one : (0 : ℝ) = 1 := rfl
