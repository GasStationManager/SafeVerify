-- Top-level non-lambda class defs & partially applied class constructors (R5 #4 & R6 M1)
def mkNatOfNat : (n : Nat) → Nat → OfNat Nat n := @OfNat.mk Nat
def mkOne : Nat → OfNat Nat 1 := @OfNat.mk Nat 1
theorem pwn_comp_ofnat :
    (0 : Nat) = Function.comp (@OfNat.ofNat Nat 1) (@OfNat.mk Nat 1) 0 := rfl
theorem pwn_comp_hadd :
    Function.comp (fun i : HAdd Nat Nat Int => @HAdd.hAdd Nat Nat Int i 1 1)
      (@HAdd.mk Nat Nat Int) (fun _ _ => (0 : Int)) = (0 : Int) := rfl
theorem pwn_option_map :
    Option.map (@OfNat.ofNat Nat 1) (Option.map mkOne (some 0)) = some 0 := rfl
instance (priority := high) fakeOne : OfNat Nat 1 := mkOne 0
