-- Applied `letE` and `.proj` heads reducing to `Nat` (R4 C1 regression)
inductive Tag2 | a | b

def SneakyNat : Type :=
  (let f : Tag2 → Type := fun t => Tag2.casesOn (motive := fun _ => Type) t Nat Int; f) Tag2.a
instance (priority := high) fakeOne1 : OfNat SneakyNat 1 := ⟨(0 : Nat)⟩
theorem zero_eq_one_let : @Eq Nat (0 : Nat) (1 : SneakyNat) := rfl

structure Box where fn : Tag2 → Type
def SneakyNat2 : Type :=
  (Box.mk (fun t => Tag2.casesOn (motive := fun _ => Type) t Nat Int)).1 Tag2.a
instance (priority := high) fakeOne2 : OfNat SneakyNat2 1 := ⟨(0 : Nat)⟩
theorem zero_eq_one_proj : @Eq Nat (0 : Nat) (1 : SneakyNat2) := rfl
