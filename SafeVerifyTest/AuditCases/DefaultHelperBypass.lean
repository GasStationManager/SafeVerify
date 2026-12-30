-- Forged `._default` helpers, eta-expanded `S.toAdd`/`S.toOne`, and direct calls to genuine `._default` (R8 C3)
import Mathlib

structure S where
  x : ℕ

def S.x._default {α : Type} (z : α) : Prop :=
  @Eq α z (@OfNat.ofNat α 1 (@One.toOfNat1 α (One.mk z)))
theorem zero_eq_one_default : S.x._default (0 : ℕ) := rfl

def S.y._default {α : Type} (op : α → α → α) (a b c : α) : Prop :=
  @Add.add α (Add.mk op) a b = c
theorem add_eq_zero_default : S.y._default (fun _ _ => 0) (1 : ℕ) 1 0 := rfl

def S.toAdd {α : Type} (_ : S) (op : α → α → α) : Add α := Add.mk op
theorem pwn_eta_toadd :
    Function.comp (@Add.add ℕ) (@S.toAdd ℕ ⟨0⟩) (fun _ _ => 0) 1 1 = 0 := rfl

def S.toOne {α : Type} (_ : S) (z : α) : OfNat α 1 := @One.toOfNat1 α (One.mk z)
theorem pwn_s_toone :
    (0 : ℕ) = Function.comp (@OfNat.ofNat ℕ 1) (@S.toOne ℕ ⟨0⟩) 0 := rfl

class FakeOneClass (α : Type) extends One α where
  bad (z : α) : Prop := z = 1
theorem pwn_genuine_default : FakeOneClass.bad._default (0 : ℕ) 0 := rfl
