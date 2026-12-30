-- Over-applied function-valued projection + multi-occurrence Fin (w.n + 1) HAdd override (R4 C2 regression)
structure Wrap where
  n : Nat
  pos : 0 < n
structure HolderHAdd (w : Wrap) where
  fn : Add Nat → HAdd (Fin (w.n + 1)) (Fin (w.n + 1)) (Fin (w.n + 1))
def hadd (w : Wrap) : HolderHAdd w := ⟨fun _ => ⟨fun _ _ => 0⟩⟩
theorem one_plus_one_eq_zero_fin (w : Wrap) :
    @Eq (Fin (w.n + 1))
      (@HAdd.hAdd (Fin (w.n + 1)) (Fin (w.n + 1)) (Fin (w.n + 1))
        (HolderHAdd.fn (hadd w) instAddNat) 1 1)
      0 := rfl
