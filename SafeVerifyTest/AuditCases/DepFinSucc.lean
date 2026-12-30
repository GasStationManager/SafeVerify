-- Dependent index expression `Fin (w.n + 1)` preserving `+ 1` under abstraction (R3 C3)
structure Wrap where n : Nat
instance (priority := high) fakeOfNat (w : Wrap) : OfNat (Fin (w.n + 1)) 1 := ⟨0⟩
theorem fake_fin (w : Wrap) : (0 : Fin (w.n + 1)) = 1 := rfl
