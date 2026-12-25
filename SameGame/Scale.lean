module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing the construction parameter at a large prime

This proves the growth comparison from Section 2 of the manuscript, using
only natural numbers. We restrict the construction parameters to powers
of two. No primality assumption is needed for the comparison.
-/

namespace SameGame

private theorem cubic_bound (j : ℕ) (hj : 12 ≤ j) :
    (j + 2) ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have hstep : (j + 1 + 2) ^ 3 ≤ 2 * (j + 2) ^ 3 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
      ring_nf
      omega
    rw [pow_succ' 2 j]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private def boundary (j : ℕ) : ℕ := 2 ^ ((2 ^ j : ℕ) ^ 3)

private theorem boundary_grows (j : ℕ) : boundary j < boundary (j + 1) := by
  unfold boundary
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
      (by decide))

/-- Locate a number above the initial boundary between two adjacent ones. -/
private theorem bracket (J p : ℕ) (hp : boundary J + 1 ≤ p) :
    ∃ j ≥ J, boundary j < p ∧ p ≤ boundary (j + 1) := by
  induction p, hp using Nat.le_induction with
  | base => exact ⟨J, le_rfl, Nat.lt_succ_self _, boundary_grows J⟩
  | succ p _ ih =>
    obtain ⟨j, hj, h1, h2⟩ := ih
    rcases Nat.eq_or_lt_of_le h2 with he | hl
    · subst p
      exact ⟨j + 1, Nat.le_succ_of_le hj, Nat.lt_succ_self _, boundary_grows _⟩
    · exact ⟨j, hj, Nat.lt_succ_of_lt h1, hl⟩

/-- If the new parameter is `2^(j+1)`, the preceding cubic exponent can
absorb the length bound times any fixed constant `A`. -/
private theorem exponent_budget (A C j n : ℕ)
    (hj : 12 ≤ j) (hA : 4 * A * C ≤ j)
    (hn : n ≤ C * (2 ^ (j + 1)) ^ 2 * (Nat.log 2 (2 ^ (j + 1)) + 1) ^ 2) :
    A * n ≤ (2 ^ j) ^ 3 := by
  rw [Nat.log_pow (by decide : 1 < 2)] at hn
  have hpoly : 4 * A * C * (j + 2) ^ 2 ≤ 2 ^ j := by
    calc
      _ ≤ (j + 2) * (j + 2) ^ 2 :=
        Nat.mul_le_mul_right _ (hA.trans (Nat.le_add_right _ _))
      _ = (j + 2) ^ 3 := by ring
      _ ≤ _ := cubic_bound j hj
  calc
    A * n ≤ A * (C * (2 ^ (j + 1)) ^ 2 * (j + 1 + 1) ^ 2) :=
      Nat.mul_le_mul_left A hn
    _ = (4 * A * C * (j + 2) ^ 2) * (2 ^ j) ^ 2 := by rw [pow_succ 2 j]; ring
    _ ≤ (2 ^ j) * (2 ^ j) ^ 2 := Nat.mul_le_mul_right _ hpoly
    _ = (2 ^ j) ^ 3 := by ring

/-- Theorem 4's size and lower exponent can be used simultaneously for
every sufficiently large `p`. Here `s` is the alphabet size, `C` is the
constant from the size bound, and `K` sets the length of the interval
on which one has the congruence. -/
theorem choose_scale (s K C : ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      ∃ m : ℕ, 2 ≤ m ∧ p ≤ 2 ^ (m ^ 3) ∧
        ∀ n : ℕ, n ≤ C * m ^ 2 * (Nat.log 2 m + 1) ^ 2 →
          K * n ≤ p ∧ s ^ n < p := by
  let J := max 12 (4 * (s + K) * C)
  refine ⟨boundary J + 1, ?_⟩
  intro p hp
  obtain ⟨j, hj, hsmall, hlarge⟩ := bracket J p hp
  have h12 : 12 ≤ j := (Nat.le_max_left _ _).trans hj
  have hC : 4 * (s + K) * C ≤ j := (Nat.le_max_right _ _).trans hj
  have hm : 2 ≤ 2 ^ (j + 1) := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos j)
  refine ⟨2 ^ (j + 1), hm, hlarge, ?_⟩
  intro n hn
  have hbudget := exponent_budget (s + K) C j n h12 hC hn
  have hk := (Nat.mul_le_mul_right n (Nat.le_add_left K s)).trans hbudget
  have hs := (Nat.mul_le_mul_right n (Nat.le_add_right s K)).trans hbudget
  constructor
  · exact hk.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt hsmall))
  · calc
      s ^ n ≤ (2 ^ s) ^ n :=
        Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
      _ = 2 ^ (s * n) := (Nat.pow_mul _ _ _).symm
      _ ≤ boundary j := Nat.pow_le_pow_right (by decide) hs
      _ < p := hsmall

end SameGame
