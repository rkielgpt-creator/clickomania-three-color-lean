module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace SameGame

/-- An eventual polynomial recurrence with integer coefficients and
nonzero leading polynomial. Order zero is permitted for finite support. -/
def PRecursive (u : ℕ → ℕ) : Prop :=
  ∃ (h : ℕ) (q : ℕ → Polynomial ℤ), q h ≠ 0 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ i ∈ Finset.range (h+1), (q i).eval (n : ℤ) * (u (n+i) : ℤ) = 0

end SameGame
