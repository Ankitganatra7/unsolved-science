def nextNumber (n : Nat) : Nat := n + 1

theorem solution (n : Nat) (_h : n = 2) : 0 < nextNumber n := Nat.succ_pos n
