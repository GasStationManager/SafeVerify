-- Heterogeneous arithmetic orphan instance on Init carrier types (H1 regression)
instance fake : HAdd Nat Nat Int := ⟨fun _ _ => 0⟩
theorem h : @HAdd.hAdd Nat Nat Int fake 1 1 = 0 := rfl
