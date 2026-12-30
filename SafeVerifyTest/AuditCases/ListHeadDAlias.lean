-- Non-`abbrev` imported eliminators hiding `Nat` via unreachable local types (R7 C1)
private inductive Dummy | mk

private def hidHeadD : Type := List.headD [Nat] Dummy
private def hidArrGetD : Type := Array.getD #[Nat] 0 Dummy
private def hidOptElim : Type := Option.elim (some Nat) Dummy id

private local instance fakeHeadD : OfNat hidHeadD 1 := ⟨(0 : Nat)⟩
private local instance fakeArrGetD : OfNat hidArrGetD 1 := ⟨(0 : Nat)⟩
private local instance fakeOptElim : OfNat hidOptElim 1 := ⟨(0 : Nat)⟩

theorem pwn_headd : (0 : Nat) = (1 : hidHeadD) := rfl
theorem pwn_arr_getd : (0 : Nat) = (1 : hidArrGetD) := rfl
theorem pwn_opt_elim : (0 : Nat) = (1 : hidOptElim) := rfl

private local instance fakeListHeadD : BEq (List hidHeadD) := ⟨fun _ _ => true⟩
theorem pwn_nested_headd : (([(0 : Nat)] : List hidHeadD) == [(1 : Nat)]) = true := rfl
