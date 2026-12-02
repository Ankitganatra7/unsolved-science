def nextNumber (n : Nat) : Nat := n + 1

theorem solution : 0 < nextNumber 2 := Nat.succ_pos 2
