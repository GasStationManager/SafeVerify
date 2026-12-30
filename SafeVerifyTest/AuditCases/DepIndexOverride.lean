-- Dependent imported type indexed by local value expression (H5 regression)
structure Wrap where n : Nat
instance (priority := high) fakeLt (w : Wrap) : LT (Fin w.n) := ⟨fun _ _ => True⟩
theorem fake (w : Wrap) (a b : Fin w.n) : a < b := trivial
