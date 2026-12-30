-- Orphan instances on non-arithmetic core classes like Union / HasEquiv (H3 regression)
instance : Union (List Nat) := ⟨fun _ _ => []⟩
theorem fake_union : [1] ∪ [2] = ([] : List Nat) := rfl
instance : HasEquiv Nat := ⟨fun _ _ => True⟩
theorem fake_equiv : (0 : Nat) ≈ 1 := trivial
