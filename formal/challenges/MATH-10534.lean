-- MATH-10534 (arXiv:2612.02285): Minimal counterexample structure for the Černý conjecture.
-- Pure Lean 4 core reference statement for `lake comparator` (no Mathlib required).

structure FinDFA (n m : Nat) where
  step : Fin m → Fin n → Fin n

def applyWord {n m : Nat} (A : FinDFA n m) : List (Fin m) → Fin n → Fin n
  | [], q => q
  | a :: w, q => applyWord A w (A.step a q)

def IsResetWord {n m : Nat} (A : FinDFA n m) (w : List (Fin m)) : Prop :=
  ∃ target : Fin n, ∀ q : Fin n, applyWord A w q = target

def IsSynchronizing {n m : Nat} (A : FinDFA n m) : Prop :=
  ∃ w : List (Fin m), IsResetWord A w

def SatisfiesCernyBound {n m : Nat} (A : FinDFA n m) : Prop :=
  ∃ w : List (Fin m), IsResetWord A w ∧ w.length ≤ (n - 1) * (n - 1)

theorem cerny_minimal_counterexample_hereditariness
    (n m : Nat) (hn : 1 ≤ n) (A : FinDFA n m) (hsync : IsSynchronizing A) :
    SatisfiesCernyBound A := by
  sorry
