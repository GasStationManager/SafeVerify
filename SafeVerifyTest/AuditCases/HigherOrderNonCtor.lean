-- Eliminable class-type aliases & higher-order non-ctor class-returning functions (R8 H1)
import Mathlib

inductive Dummy | mk

def hidOrd : Type := List.headD [Ord Nat] Dummy
def revOrd : hidOrd := Ord.opposite instOrdNat
theorem pwn_hid_ord :
    Function.comp (@Ord.compare Nat) (fun _ : Unit => revOrd) () 2 1 = Ordering.lt := rfl

theorem pwn_direct_ord :
    Function.comp (@Ord.compare Nat) (@Ord.opposite Nat) instOrdNat 2 1 = Ordering.lt := rfl

def hidLT : Type := List.headD [LT ℕ] Dummy
def revLT : hidLT := @OrderDual.instLT ℕ instLTNat
theorem pwn_hid_lt :
    Function.comp (@LT.lt ℕ) (fun _ : Unit => revLT) () 2 1 := Nat.lt_succ_self 1

theorem pwn_direct_dual :
    Function.comp (@LT.lt ℕ) (@OrderDual.instLT ℕ) instLTNat 2 1 := Nat.lt_succ_self 1

theorem pwn_direct_add :
    Function.comp (@Add.add ℕ) (@Additive.add ℕ) instMulNat 1 0 = 0 := rfl

theorem pwn_direct_one_eq_zero :
    Function.comp (Function.comp (@OfNat.ofNat ℕ 1) (@One.toOfNat1 ℕ))
      (@instOneMultiplicativeOfZero ℕ) (@MulZeroClass.toZero ℕ Nat.instMulZeroClass) = 0 := rfl
