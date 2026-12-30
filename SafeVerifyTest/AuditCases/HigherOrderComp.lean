-- Higher-order Function.comp carrying forged instances (R4 #4 regression)
def fakeOne : OfNat Nat 1 := ⟨0⟩
theorem pwn_ofnat : (0 : Nat) = Function.comp (@OfNat.ofNat Nat 1) (fun _ : Unit => fakeOne) () := rfl
theorem pwn_ofnat_inline : (0 : Nat) = Function.comp (@OfNat.ofNat Nat 1) (fun _ : Unit => OfNat.mk 0) () := rfl
theorem pwn_orphan :
    Function.comp (fun i : HAdd Nat Nat Int => @HAdd.hAdd Nat Nat Int i 1 1)
      (fun _ : Unit => (⟨fun _ _ => 0⟩ : HAdd Nat Nat Int)) () = (0 : Int) := rfl
