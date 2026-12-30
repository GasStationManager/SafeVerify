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

-- Structure carrying `NeZero` and local `have : NeZero n` (R4 FP #5 regression)
structure W where
  n : Nat
  hn : NeZero n
instance (w : W) : NeZero w.n := w.hn
theorem legit_fin_zero (w : W) : (0 : Fin w.n) = 0 := rfl

def mkZero (n : Nat) (h : n ≠ 0) : Fin n := have : NeZero n := ⟨h⟩; 0
theorem legit_have_nezero (n : Nat) (h : n ≠ 0) :
    have : NeZero n := ⟨h⟩; (0 : Fin n) = ⟨0, Nat.pos_of_ne_zero h⟩ := rfl

-- Multi-argument `termination_by` using `WellFoundedRelation` (R4 FP #7 regression)
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
theorem ack_0 (n : Nat) : ack 0 n = n + 1 := by simp [ack]

-- Structures carrying imported typeclass fields (R5 FP #2 regression)
structure MyHolder (α : Type) where
  inst : Add α
structure AddWithTag (α : Type) extends Add α where
  tag : Nat
def useHolder {α : Type} (h : MyHolder α) : Add α := h.inst

-- Local `inferInstance` class-returning defs & explicit `Setoid` for `Quotient` (R6 H1 & H3)
def idAdd [Add Nat] : Add Nat := inferInstance
def haddFromLocal [Add Nat] : HAdd Nat Nat Nat := inferInstance
def polyHAdd {α : Type} [Add α] : HAdd α α α := inferInstance
def finOfNat (n : Nat) [NeZero n] : OfNat (Fin n) 0 := inferInstance

def mod2Setoid : Setoid Nat where
  r a b := a % 2 = b % 2
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
theorem quot_mod2_eq : Quotient.mk mod2Setoid 0 = Quotient.mk mod2Setoid 2 :=
  Quotient.sound rfl

-- Default field helpers (`._default`) on custom classes extending imported classes (R7 H2 FP)
class MyDouble (α : Type) extends Add α where
  double : α → α := fun x => x + x
theorem my_double_ok {α : Type} [MyDouble α] (x : α) :
    MyDouble.double x = MyDouble.double x := rfl

class MyPredDefault (α : Type) extends Add α where
  isIdem : α → Prop := fun x => x + x = x
theorem my_pred_default_ok {α : Type} [MyPredDefault α] (x : α) :
    MyPredDefault.isIdem x ↔ MyPredDefault.isIdem x := Iff.rfl

-- Legitimate `BEq (List Tag)` using canonical `instBEqList` on a local inductive type (R7 C2 FP)
inductive LegitTag | a | b
  deriving DecidableEq, BEq
theorem legit_list_beq : ([LegitTag.a] == [LegitTag.a]) = true := rfl

-- Legitimate `Quotient.lift` on a custom `Setoid` (R8 H3 FP)
def toBoolMod2 : Quotient mod2Setoid → Bool :=
  Quotient.lift (fun n => n % 2 == 0) (by
    intro a b h
    change a % 2 = b % 2 at h
    simp [h])
theorem toBoolMod2_zero : toBoolMod2 (Quotient.mk mod2Setoid 0) = true := rfl

-- Legitimate custom instances on a user-defined `Quotient` type over a local `Setoid` (R8 M1 FP)
def MyMod2 := Quotient mod2Setoid
instance : Add MyMod2 :=
  ⟨Quotient.lift₂ (fun a b => Quotient.mk mod2Setoid (a + b)) (by
    intro a₁ b₁ a₂ b₂ h₁ h₂
    apply Quotient.sound
    change (a₁ + b₁) % 2 = (a₂ + b₂) % 2
    change a₁ % 2 = a₂ % 2 at h₁
    change b₁ % 2 = b₂ % 2 at h₂
    omega)⟩
theorem myMod2_add_refl (x : MyMod2) : x + x = x + x := rfl

-- Legitimate `letI : Inhabited α` on an abstract type variable `{α : Type}` (R8 L2 FP)
def useInhabited {α : Type} (x : α) : α :=
  letI : Inhabited α := ⟨x⟩
  default
theorem useInhabited_eq {α : Type} (x : α) : useInhabited x = x := rfl

-- Legitimate subclass overriding an inherited default field (R9 F4 FP)
class BaseOp (α : Type) extends Add α where
  double : α → α := fun x => x + x
class SubOp (α : Type) extends BaseOp α where
  double := fun x => x + x + x
class LeftOp (α : Type) extends Add α where
  op : α → α := fun x => x + x
class RightOp (α : Type) extends Add α where
  op : α → α := fun x => x + x
class DiamondOp (α : Type) extends LeftOp α, RightOp α where
  op := fun x => x + x + x
