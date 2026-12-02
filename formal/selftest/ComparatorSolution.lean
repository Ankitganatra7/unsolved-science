def nextNumber (n : Nat) : Nat := n + 1

theorem solution (n : Nat) : 0 < nextNumber n := Nat.succ_pos n
