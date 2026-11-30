import Mathlib

/-!
CS-10004.M1: bounded integer factoring in deterministic classical polynomial time.
This file specifies an open proposition, not a proof of that proposition.
The machine is fixed before the input is quantified. Each transition reads
and writes one symbol and moves at most one cell. Fuel counts transitions,
including the final halting action. Inputs are canonical binary, low bit first.
-/
namespace CS10004M1

inductive Symbol where
  | blank | zero | one | sep
  deriving DecidableEq, Repr

inductive Direction where
  | left | right | stay
  deriving DecidableEq, Repr

-- Both lists are nearest-cell first; absent cells are blank.
structure Tape where
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving Repr

def readSide : List Symbol → Symbol × List Symbol
  | [] => (.blank, [])
  | x :: xs => (x, xs)

def Tape.writeMove (t : Tape) (s : Symbol) (dir : Direction) : Tape :=
  match dir with
  | .stay => ⟨t.ls, s, t.rs⟩
  | .left =>
      let (h, l) := readSide t.ls
      ⟨l, h, s :: t.rs⟩
  | .right =>
      let (h, r) := readSide t.rs
      ⟨s :: t.ls, h, r⟩

-- A machine has q+1 states. The transition table has finite domain and
-- finite codomain; it cannot inspect the entire input or an arbitrary Nat.
inductive Action (q : Nat) where
  | halt (answer : Bool)
  | move (next : Fin (q + 1)) (write : Symbol) (dir : Direction)

structure Machine (q : Nat) where
  start : Fin (q + 1)
  transition : Fin (q + 1) → Symbol → Action q

structure Config (q : Nat) where
  state : Fin (q + 1)
  tape : Tape

def initial {q : Nat} (m : Machine q) (w : List Symbol) : Config q :=
  let (h, r) := readSide w
  ⟨m.start, ⟨[], h, r⟩⟩

def run {q : Nat} (m : Machine q) : Nat → Config q → Option Bool
  | 0, _ => none
  | fuel + 1, cfg =>
      match m.transition cfg.state cfg.tape.head with
      | .halt b => some b
      | .move next s dir =>
          run m fuel ⟨next, cfg.tape.writeMove s dir⟩

-- Canonical binary, least significant bit first; zero is a single zero.
def binary (n : Nat) : List Symbol :=
  (List.range (n.log2 + 1)).map fun i =>
    if n.testBit i then .one else .zero

def encode (n k : Nat) : List Symbol :=
  binary n ++ [.sep] ++ binary k

def HasFactor (n k : Nat) : Prop :=
  ∃ d : Nat, 1 < d ∧ d < n ∧ d ≤ k ∧ d ∣ n

-- The proposition to be resolved by future work, NOT asserted here.
-- Every input has a correct halting run within the same polynomial bound.
def ClassicalPolytimeFactoringDecision : Prop :=
  ∃ q : Nat, ∃ m : Machine q, ∃ c e : Nat,
    0 < c ∧ ∀ n k : Nat, ∃ b : Bool,
      run m (c * ((encode n k).length + 1) ^ e)
        (initial m (encode n k)) = some b ∧
      (b = true ↔ HasFactor n k)

-- Elementary consistency lemmas for the decision predicate.
theorem factor_mono {n k l : Nat} (hkl : k ≤ l) :
    HasFactor n k → HasFactor n l := by
  rintro ⟨d, h1, hn, hk, hd⟩
  exact ⟨d, h1, hn, le_trans hk hkl, hd⟩

theorem no_factor_small_bound {n k : Nat} (hk : k ≤ 1) :
    ¬ HasFactor n k := by
  rintro ⟨d, h1, _, hd, _⟩
  omega

theorem no_factor_small_input {n k : Nat} (hn : n ≤ 2) :
    ¬ HasFactor n k := by
  rintro ⟨d, h1, hd, _, _⟩
  omega

theorem factor_fifteen : HasFactor 15 3 := by
  exact ⟨3, by decide, by decide, by decide, by decide⟩

-- A known test machine, not a factoring algorithm.
def haltYes : Machine 0 where
  start := 0
  transition := fun _ _ => .halt true

example : run haltYes 0 (initial haltYes []) = none := rfl
example : run haltYes 1 (initial haltYes []) = some true := rfl

-- Check that the input length is the sum of the two binary lengths plus
-- the separator. No arithmetic on the encoded integers occurs in run.
theorem encode_length (n k : Nat) :
    (encode n k).length = (n.log2 + 1) + 1 + (k.log2 + 1) := by
  simp [encode, binary, Nat.add_assoc] <;> omega

end CS10004M1

#print axioms CS10004M1.ClassicalPolytimeFactoringDecision
#print axioms CS10004M1.factor_mono
#print axioms CS10004M1.no_factor_small_bound
#print axioms CS10004M1.no_factor_small_input
#print axioms CS10004M1.factor_fifteen
#print axioms CS10004M1.encode_length
