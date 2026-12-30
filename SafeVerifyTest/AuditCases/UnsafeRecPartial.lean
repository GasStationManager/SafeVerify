-- User `partial def _unsafe_rec` must NOT be exempted from `--disallow-partial` (C3 regression)
partial def _unsafe_rec (n : Nat) : Nat := _unsafe_rec n
