-- Partially applied class constructors disguised as local structure helpers (R7 H1)
structure S where
  x : Nat

def S.toMk {α : Type} : α → OfNat α 1 := @OfNat.mk α 1
theorem pwn_tomk :
    Function.comp (@OfNat.ofNat Nat 1) (@S.toMk Nat) 0 = (0 : Nat) := rfl

def S.toAdd {α : Type} (_ : S) : (α → α → α) → Add α := @Add.mk α
theorem pwn_toadd (s : S) :
    Function.comp (fun i : Add Nat => @Add.add Nat i 1 1) (@S.toAdd Nat s) (fun _ _ => 0) = 0 := rfl
