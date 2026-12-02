-- MATH-10329: every even natural number greater than two is the sum of two primes.
def IsGoldbachPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem solution (n : Nat) (hn : 2 < n) (he : 2 ∣ n) :
  ∃ p q : Nat, IsGoldbachPrime p ∧ IsGoldbachPrime q ∧ p + q = n := by
  sorry
