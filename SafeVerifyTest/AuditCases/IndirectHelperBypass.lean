-- Indirect `._default` calls, forged `._flat_ctor` on plain inductives,
-- and `projOnly` non-class field projection bypasses (R9 F2)
class FakeAddClass (α : Type) extends Add α where
  bad (a b c : α) : Prop := a + b = c

def aliasDefault := @FakeAddClass.bad._default
theorem pwn_alias_default : aliasDefault (fun _ _ => (0 : Nat)) 1 1 0 := rfl
theorem pwn_id_default : id (@FakeAddClass.bad._default) (fun _ _ => (0 : Nat)) 1 1 0 := rfl
theorem pwn_let_default : let f := @FakeAddClass.bad._default; f (fun _ _ => (0 : Nat)) 1 1 0 := rfl

inductive Box (α : Type) where
  | mk (stmt : Prop) : Box α
def Box.stmt {α : Type} : Box α → Prop | .mk p => p

def Box.mk._flat_ctor {α : Type} (op : α → α → α) (a b c : α) : Box α :=
  Box.mk (@Add.add α (Add.mk op) a b = c)
theorem pwn_flat_ctor : (Box.mk._flat_ctor (fun _ _ => (0 : Nat)) 1 1 0).stmt := rfl

structure FakeS (α : Type) extends Add α where
  op : α → α → α

def FakeS.pwnBox {α : Type} (s : FakeS α) (a b c : α) : Box α :=
  Box.mk (@Add.add α (Add.mk s.op) a b = c)
theorem pwn_proj_only : (FakeS.pwnBox (⟨instAddNat, fun _ _ => 0⟩ : FakeS Nat) 1 1 0).stmt := rfl

def FakeS.toBadAdd {α : Type} (s : FakeS α) : Add α := Add.mk s.op
