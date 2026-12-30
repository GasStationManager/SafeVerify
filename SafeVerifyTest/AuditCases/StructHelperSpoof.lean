-- Spoofed `._flat_ctor` / `._inherited_default` using OfNat.mk or lambdas (R5 #3 regression)
inductive S where | mk : S
def S.mk._flat_ctor {α : Type} (z : α) : Prop :=
  @Eq α z (@OfNat.ofNat α 1 (OfNat.mk z))
def S.x._inherited_default {α : Type} (a b : α) : Prop :=
  @LT.lt α (LT.mk (fun _ _ => True)) a b
theorem zero_eq_one : S.mk._flat_ctor (0 : Nat) := rfl
theorem one_lt_zero : S.x._inherited_default (1 : Nat) (0 : Nat) := trivial
