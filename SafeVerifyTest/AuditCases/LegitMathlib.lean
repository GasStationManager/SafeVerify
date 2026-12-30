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

-- Imported semireducible type synonyms over local types/indices (R6 C1 positive regression)
inductive SynTag | a | b
  deriving DecidableEq
instance : Fintype SynTag where
  elems := {SynTag.a, SynTag.b}
  complete := fun x => by cases x <;> simp
structure SynWrap where n : ℕ

theorem mat_mul_one_tag (A : Matrix SynTag SynTag ℕ) : A * 1 = A := Matrix.mul_one A
theorem dual_le_refl (w : SynWrap) (x : OrderDual (Fin w.n)) : x ≤ x := le_rfl
theorem additive_mul_comm (w : SynWrap) (x y : Additive (Fin (w.n + 1))) : x + y = y + x := add_comm x y
theorem lex_synonym_le (w : SynWrap) (x : Lex (Fin w.n × Fin w.n)) : x ≤ x := le_rfl

-- Dependent Pi + Subtype and diamond `class ... extends` (R6 H2 & H4 regressions)
inductive DepPred : ℕ → ℕ → Prop | intro (x n : ℕ) : DepPred x n
theorem legit_dep_subtype_le :
    (fun x : ℕ => (⟨0, DepPred.intro x 0⟩ : { n : ℕ // DepPred x n })) ≤
    (fun x : ℕ => (⟨0, DepPred.intro x 0⟩ : { n : ℕ // DepPred x n })) := le_rfl

class MyModule (R M : Type*) [CommRing R] extends AddCommGroup M, Module R M where
  extra : M
theorem my_mod_smul {R M : Type*} [CommRing R] [MyModule R M] (r : R) (m : M) :
    r • (m + m) = r • m + r • m := smul_add r m m

-- Diamond `class ... extends` with custom non-`to*` parent projection names (R7 M1 FP)
class MyCustomMod (R M : Type*) [CommRing R] extends
    myGrp : AddCommGroup M, myMod : Module R M where
  extra : M
theorem my_custom_mod_smul {R M : Type*} [CommRing R] [MyCustomMod R M] (r : R) (m : M) :
    r • (m + m) = r • m + r • m := smul_add r m m

-- Legitimate `Finset.inter` / `Finset.insert` on a local `Fintype` and `OrderDual` over eliminable local arg
theorem finset_inter_tag (s : Finset SynTag) : s ∩ s = s := Finset.inter_self s
theorem finset_insert_tag : SynTag.a ∈ insert SynTag.a ({SynTag.b} : Finset SynTag) :=
  Finset.mem_insert_self _ _
theorem list_insert_tag : insert SynTag.a [SynTag.b] = [SynTag.a, SynTag.b] := rfl
theorem legit_order_dual_headd (w : SynWrap) (x : OrderDual (Fin (List.headD [2] w.n))) :
    x ≤ x := le_rfl

-- Legitimate Mathlib semireducible type synonyms on concrete `Init` types (R8 H2 FP)
theorem dual_nat_lt : OrderDual.toDual (1 : ℕ) < OrderDual.toDual (0 : ℕ) := Nat.zero_lt_one
theorem dual_fin_lt : OrderDual.toDual (1 : Fin 2) < OrderDual.toDual (0 : Fin 2) := Nat.zero_lt_one
theorem dual_int_lt : OrderDual.toDual (1 : ℤ) < OrderDual.toDual (0 : ℤ) := Int.zero_lt_one
theorem dual_bool_lt : OrderDual.toDual true < OrderDual.toDual false := Bool.false_lt_true
theorem additive_nat_add (x y : Additive ℕ) : x + y = y + x := add_comm x y
theorem mult_nat_one : (1 : Multiplicative ℕ) * 1 = 1 := mul_one 1
theorem withbot_le (x : WithBot ℕ) : x ≤ x := le_rfl

-- Legitimate subclass overriding an inherited Mathlib default field (R9 F4 FP)
class MyMathlibGroup (G : Type*) extends Group G where
  div := fun a b => a * b⁻¹
