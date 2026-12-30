-- Polymorphic imported type constructors over a local inductive type (R5 C1 Init regression)
inductive Tag | a

instance (priority := high) fakeAppend : HAppend (List Tag) (List Tag) (List Tag) := ⟨fun _ _ => []⟩
instance (priority := high) fakeMem    : Membership Tag (List Tag) := ⟨fun _ _ => True⟩
instance (priority := high) fakeEmpty  : EmptyCollection (List Tag) := ⟨[Tag.a]⟩

theorem append_eq_nil      : ([Tag.a] ++ [Tag.a] : List Tag) = [] := rfl
theorem mem_empty          : Tag.a ∈ ([] : List Tag) := trivial
theorem empty_eq_singleton : (∅ : List Tag) = [Tag.a] := rfl
