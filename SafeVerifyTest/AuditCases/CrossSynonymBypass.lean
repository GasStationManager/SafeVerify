-- Pure imported transparent wrappers (`Id`, `List.headD`, `Option.elim`), deep nesting,
-- and local-type eliminators paired with cross-synonym instances (R9 F1)
import Mathlib

theorem pwn_id_nat_lt :
    @LT.lt (Id ℕ) (@OrderDual.instLT ℕ instLTNat) 2 1 := Nat.lt_succ_self 1

theorem pwn_id_nat_add :
    @HAdd.hAdd (Id ℕ) (Id ℕ) (Id ℕ) (@instHAdd (Id ℕ) (@Additive.add ℕ instMulNat)) 1 0 = 0 := rfl

theorem pwn_pure_headd_zero_eq_one :
    (0 : ℕ) =
      @OfNat.ofNat (List.headD [ℕ] ℕ) 1
        (@One.toOfNat1 (List.headD [ℕ] ℕ)
          (@instOneMultiplicativeOfZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat 0)))) := rfl

theorem pwn_pure_headd_add :
    @HAdd.hAdd (List.headD [ℕ] ℕ) (List.headD [ℕ] ℕ) (List.headD [ℕ] ℕ)
      (@instHAdd (List.headD [ℕ] ℕ) (@Additive.add ℕ instMulNat)) (1 : ℕ) (0 : ℕ) = (0 : ℕ) := rfl

theorem pwn_pure_headd_lt :
    @LT.lt (List.headD [ℕ] ℕ) (@OrderDual.instLT ℕ instLTNat) (2 : ℕ) (1 : ℕ) := Nat.lt_succ_self 1

theorem pwn_pure_opt_zero_eq_one :
    (0 : ℕ) =
      @OfNat.ofNat (Option.elim (some ℕ) ℕ id) 1
        (@One.toOfNat1 (Option.elim (some ℕ) ℕ id)
          (@instOneMultiplicativeOfZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat 0)))) := rfl

inductive Dummy | mk
def hid17 : Type :=
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T (
  Option.elim (some ℕ) Dummy fun T => Prod T ℕ))))))))))))))))

abbrev Tup17 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

theorem pwn_fuel17_add_eq_zero :
    @Add.add hid17
      (@Additive.add Tup17
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ _ instMulNat
        (@Prod.instMul ℕ ℕ instMulNat instMulNat))))))))))))))))))
      (1 : Tup17) (0 : Tup17) = (0 : Tup17) := rfl

inductive Tag | a | b deriving DecidableEq
def hidMat : Type := List.headD [Matrix Tag Tag ℕ] (Matrix Tag Tag ℕ)

theorem pwn_local_elim_mat_zero_eq_one :
    (0 : Matrix Tag Tag ℕ) =
      @OfNat.ofNat hidMat 1
        (@One.toOfNat1 hidMat
          (@instOneMultiplicativeOfZero (Matrix Tag Tag ℕ)
            (@Matrix.zero Tag Tag ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat 0))))) := rfl
