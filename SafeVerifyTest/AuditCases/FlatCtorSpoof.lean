-- Spoofed `._flat_ctor` on an inductive type must still be audited (R4 #3 regression)
inductive Box where | mk (stmt : Prop) : Box
inductive Wrap (P : Prop) where | mk : Wrap P
def Box.stmt : Box → Prop | .mk p => p
local instance (priority := high) fakeOne : OfNat Nat 1 := ⟨0⟩
def Box.mk._flat_ctor : Box := Box.mk ((0 : Nat) = 1)
def Wrap.mk._flat_ctor : Wrap ((0 : Nat) = 1) := Wrap.mk
theorem pwn : Box.mk._flat_ctor.stmt := rfl
