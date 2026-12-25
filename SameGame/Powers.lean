module

public import SameGame.Basic

@[expose] public section

/-!
# Winning powers are cofinite once one positive power wins

Lemma 2 of the paper. The only game-specific inputs here are the four
closure properties in `Laws`. The proof gives the explicit conductor bound
`(d - 1) * w.length * d` for a positive winning exponent `d`.
-/

namespace SameGame

variable {α : Type} {P : List α → Prop}

private theorem joinPowers (w : List α) (m n : Nat) :
    power w (m + n) = power w m ++ power w n := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [Nat.succ_add, power, power, ih, List.append_assoc]

/-- Changing the cut in a periodic word past a prefix. -/
private theorem shiftCut (x y : List α) (n : Nat) :
    power (x ++ y) n ++ x = x ++ power (y ++ x) n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, power, List.append_assoc, ih]
    simp only [List.append_assoc]

/-- Every cyclic rotation has the same winning exponents. -/
theorem Laws.rot_power (h : Laws P) (x y : List α) (n : Nat)
    (hxy : P (power (x ++ y) n)) : P (power (y ++ x) n) := by
  cases n with
  | zero => exact h.nil
  | succ n =>
    simp only [power, List.append_assoc] at hxy ⊢
    have hr := h.rot (x := x) (y := y ++ power (x ++ y) n) hxy
    rw [List.append_assoc, shiftCut] at hr
    exact hr

private theorem extraLetter (h : Laws P) (a : α) (x : List α)
    (d : Nat) (hd : 0 < d) (hwd : P (power (a :: x) d)) :
    P (power (a :: x) d ++ [a]) := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl 0 hd)
  | succ n =>
    rw [power, List.cons_append] at hwd ⊢
    exact h.rot (x := [a]) (y := a :: (x ++ power (a :: x) n)) (h.double hwd)

/-- Use one winning interval of length `w.length * d + 1` for each letter
of the prefix `x`, where `w = x ++ y`. Beyond the resulting full periods
this reads exactly `x` again. -/
private theorem prefixPowers (h : Laws P) (d : Nat) (hd : 0 < d)
    (x y : List α) (hwd : P (power (x ++ y) d)) :
    P (power (x ++ y) (x.length * d) ++ x) := by
  induction x generalizing y with
  | nil => simpa [power] using h.nil
  | cons a x ih =>
    have hr : P (power (x ++ (y ++ [a])) d) := by
      rw [← List.append_assoc]
      exact h.rot_power [a] (x ++ y) d hwd
    have hc := h.append (extraLetter h a (x ++ y) d hd hwd) (ih (y ++ [a]) hr)
    change P (power ([a] ++ (x ++ y)) (x.length.succ * d) ++ ([a] ++ x))
    rw [Nat.succ_mul, Nat.add_comm _ d, joinPowers, List.append_assoc,
        ← List.append_assoc (power _ _) [a] x, shiftCut]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc

/-- A second winning exponent congruent to one modulo the first. -/
theorem Laws.power_length_mul_add_one (h : Laws P) (w : List α)
    (d : Nat) (hd : 0 < d) (hwd : P (power w d)) :
    P (power w (w.length * d + 1)) := by
  have hp := prefixPowers h d hd w [] (by simpa using hwd)
  rw [joinPowers]
  simpa [power] using hp

private theorem winningMultiple (h : Laws P) (w : List α)
    (d : Nat) (hwd : P (power w d)) (m : Nat) :
    P (power w (m * d)) := by
  induction m with
  | zero => simpa [power] using h.nil
  | succ m ih =>
    rw [Nat.succ_mul, joinPowers]
    exact h.append ih hwd

/-- For a winning exponent `d > 0`, all exponents at or beyond the
conductor bound are winning. This also holds for the empty word. -/
theorem Laws.cofinite_from (h : Laws P) (w : List α)
    (d : Nat) (hd : 0 < d) (hwd : P (power w d)) :
    ∀ k ≥ (d - 1) * w.length * d, P (power w k) := by
  intro k hk
  let r := k % d
  let q := k / d
  have hr : r ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt k hd)
  have hm : r * w.length ≤ q :=
    (Nat.le_div_iff_mul_le hd).2
      (Nat.le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_right w.length hr)) hk)
  have repr : k = (q - r * w.length) * d + r * (w.length * d + 1) := by
    calc
      k = q * d + r := by
        rw [Nat.mul_comm q d]
        exact (Nat.div_add_mod k d).symm
      _ = ((q - r * w.length) + r * w.length) * d + r := by
        rw [Nat.sub_add_cancel hm]
      _ = _ := by
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  rw [repr, joinPowers]
  exact h.append (winningMultiple h w d hwd _)
    (winningMultiple h w _ (h.power_length_mul_add_one w d hd hwd) _)

/-- Lemma 2 for nonempty words, using a strictly positive threshold. -/
theorem Laws.cofinite (h : Laws P) (w : List α) (hw : 0 < w.length)
    (d : Nat) (hd : 0 < d) (hwd : P (power w d)) :
    ∃ N : Nat, ∀ k ≥ N, P (power w k) := by
  refine ⟨d * w.length * d, ?_⟩
  intro k hk
  have hlt : (d - 1) * w.length * d < d * w.length * d :=
    Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hd (by decide)) hw) hd
  exact h.cofinite_from w d hd hwd k (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hk))

end SameGame
