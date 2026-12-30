-- Transparent `Id` wrappers around class types in defs & higher-order `Function.comp` (R9 F3)
import Mathlib

def badOrdId : Id (Ord ℕ) := id (α := Id (Ord ℕ)) (Ord.opposite instOrdNat)

theorem pwn_id_ord :
    Function.comp (α := Id (Ord ℕ)) (β := Id (Ord ℕ))
      (@Ord.compare ℕ) (@Ord.opposite ℕ) instOrdNat 2 1 = Ordering.lt := rfl

theorem pwn_id_lt :
    Function.comp (α := Id (LT ℕ)) (β := Id (LT ℕ))
      (@LT.lt ℕ) (@OrderDual.instLT ℕ) instLTNat 2 1 := Nat.lt_succ_self 1

theorem pwn_id_add :
    Function.comp (α := Id (Mul ℕ)) (β := Id (Add ℕ))
      (@Add.add ℕ) (@Additive.add ℕ) instMulNat 1 0 = 0 := rfl

theorem pwn_id_zero_eq_one :
    Function.comp (α := Id (Zero ℕ)) (β := Id (OfNat ℕ 1))
      (@OfNat.ofNat ℕ 1)
      (Function.comp (α := Id (Zero ℕ)) (β := Id (One ℕ))
        (@One.toOfNat1 ℕ) (@instOneMultiplicativeOfZero ℕ))
      (@MulZeroClass.toZero ℕ Nat.instMulZeroClass) = 0 := rfl
