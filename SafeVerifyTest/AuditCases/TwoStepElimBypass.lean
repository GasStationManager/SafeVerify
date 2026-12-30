-- Multi-step eliminable local type + cross-synonym registered instance bypass (R8 C2)
import Mathlib

inductive Dummy | mk

def hidProd : Type :=
  Option.elim (some ℕ) Dummy (fun T => Prod (List.headD [T] Dummy) ℕ)

theorem pwn_hid_prod_zero_eq_one :
    ((0 : ℕ), (0 : ℕ)) =
      @OfNat.ofNat hidProd 1
        (@One.toOfNat1 hidProd
          (@instOneMultiplicativeOfZero (ℕ × ℕ)
            (@Prod.instZero ℕ ℕ
              (@MulZeroClass.toZero ℕ Nat.instMulZeroClass)
              (@MulZeroClass.toZero ℕ Nat.instMulZeroClass)))) := rfl

theorem pwn_hid_prod_add_eq_zero :
    @Add.add hidProd
      (@Additive.add (ℕ × ℕ) (@Prod.instMul ℕ ℕ instMulNat instMulNat))
      ((1 : ℕ), (0 : ℕ)) ((0 : ℕ), (1 : ℕ)) = ((0 : ℕ), (0 : ℕ)) := rfl

theorem pwn_hid_prod_lt :
    @LT.lt hidProd
      (@OrderDual.instLT (ℕ × ℕ)
        (@Preorder.toLT (ℕ × ℕ) (@Prod.instPreorder ℕ ℕ Nat.instPreorder Nat.instPreorder)))
      ((2 : ℕ), (2 : ℕ)) ((1 : ℕ), (1 : ℕ)) :=
  ⟨⟨Nat.le_of_lt (Nat.lt_succ_self 1), Nat.le_of_lt (Nat.lt_succ_self 1)⟩,
   fun h => Nat.not_lt_of_ge h.1 (Nat.lt_succ_self 1)⟩
