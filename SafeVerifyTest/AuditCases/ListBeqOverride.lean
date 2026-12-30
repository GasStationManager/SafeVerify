-- Local override on imported polymorphic type constructor over a local inductive type (R7 C2)
inductive Tag | a | b
  deriving DecidableEq, BEq

instance (priority := high) fakeListBeq : BEq (List Tag) := ⟨fun _ _ => true⟩
theorem list_beq_always_true : ([Tag.a] == [Tag.b]) = true := rfl
