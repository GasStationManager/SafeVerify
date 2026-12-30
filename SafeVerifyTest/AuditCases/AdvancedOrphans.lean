-- BinderInfo stripping via `id`, applied lambda, unused value param, opaque index, and Ord.opposite (R3 C2, H2, H3)
def fakeOne : OfNat Nat 1 := ⟨0⟩
theorem fake_id_strip : (0 : Nat) = (@id (OfNat Nat 1 → Nat) (@OfNat.ofNat Nat 1)) fakeOne := rfl

def fakeHAdd (_ : Nat) : HAdd Nat Nat Int := ⟨fun _ _ => 0⟩
theorem fake_param (n : Nat) : @HAdd.hAdd Nat Nat Int (fakeHAdd n) n n = (0 : Int) := rfl

theorem fake_lam :
    (fun (inst : HAdd Nat Nat Int) => @HAdd.hAdd Nat Nat Int inst 1 1 = (0 : Int)) ⟨fun _ _ => 0⟩ := rfl

opaque k : Nat := 2
instance (priority := high) fakeOpaqueHAdd : HAdd (Fin k) (Fin k) Int := ⟨fun _ _ => 0⟩
theorem fake_opaque (a b : Fin k) : @HAdd.hAdd (Fin k) (Fin k) Int fakeOpaqueHAdd a b = (0 : Int) := rfl

theorem fake_fn_lt_rev :
    @LT.lt (Nat → Nat)
      (@ltOfOrd (Nat → Nat) (Ord.opposite (Ord.on instOrdNat (fun f : Nat → Nat => f 0))))
      (fun _ => 100) (fun _ => 0) :=
  by decide
