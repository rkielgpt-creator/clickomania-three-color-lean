module

public import SameGame.Scale

@[expose] public section

/-!
# Explicit sizes in the construction

This file treats the formulas in the paper's appendix as definitions.
It proves inequalities between these numbers, independent of the separate
question of realizing them by the combinatorial construction.
-/

namespace SameGame.Sizes

def M (m : ℕ) : ℕ := m * (m + 1) * (2 * m + 1)
def L (m : ℕ) : ℕ := 2 ^ (M m - 1)
def r (m : ℕ) : ℕ := 120 * m * (m + 1) + 38
def H (m : ℕ) : ℕ := Nat.clog 2 (r m)
def Q (m : ℕ) : ℕ := L m / (2 * r m)
def N (m : ℕ) : ℕ := 3638 * r m - 14442
def a (m : ℕ) : ℕ := 40720 * m ^ 2 + 47120 * m + 21422
def K (m : ℕ) : ℕ := 444716 + 3050 * H m
def t (m : ℕ) : ℕ := Nat.clog 2 (a m + 1)
def f (m : ℕ) : ℕ := 2 * (10 + 2 * t m)
def ell (m : ℕ) : ℕ := 2 * (9 * K m + 13) * f m + 1
def size (m : ℕ) : ℕ := N m * ell m

variable {m : ℕ}

theorem r_count (m : ℕ) :
    r m = 24 * (m * (m + 1) + m * (2 * m + 1) + (m + 1) * (2 * m + 1)) + 14 := by
  unfold r
  ring

theorem N_count (m : ℕ) :
    N m = 2 + 22 * (r m - 2) + 16 * r m +
      3 * (800 * 12 + 1200 * (r m - 12)) := by
  unfold N r
  omega

theorem a_count (m : ℕ) :
    a m = 400 * (100 * m * (m + 1) + 20 + (16 * m + 33)) + 6 * (r m - 1) := by
  unfold a r
  rw [Nat.add_sub_assoc (by decide : 1 ≤ 38)]
  ring

theorem K_count (m : ℕ) :
    K m = 2 * (1200 + 2) + 2 + 60 + (60 + 1) * (50 * (H m + 1) + 6 * 1200) := by
  unfold K
  ring

theorem r_pos (m : ℕ) : 0 < r m := by unfold r; omega

theorem r_bound (hm : 2 ≤ m) : r m ≤ 200 * m ^ 2 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold r
  ring_nf
  omega

theorem a_bound (hm : 2 ≤ m) : a m + 1 ≤ 2 ^ 17 * m ^ 2 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold a
  ring_nf
  omega

private theorem log_bound {b u j : ℕ} (hm : m ≤ 2 ^ j)
    (hu : u ≤ 2 ^ b * m ^ 2) : Nat.clog 2 u ≤ b + j * 2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [Nat.pow_add, Nat.pow_mul]
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))

private theorem r_pow (hm : 2 ≤ m) : r m ≤ 2 ^ 8 * m ^ 2 :=
  (r_bound hm).trans (Nat.mul_le_mul_right _ (by decide))

theorem height_bound (hm : 2 ≤ m) : H m ≤ 2 * m + 6 := by
  have hx : m ≤ 2 ^ (m - 1) := by
    have h : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
    omega
  unfold H
  exact (log_bound hx (r_pow hm)).trans (by omega)

theorem rank_bound (hm : 2 ≤ m) : m ^ 3 ≤ M m - 2 - H m := by
  have h : m ^ 3 + (2 * m + 6) + 2 ≤ M m := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
    unfold M
    ring_nf
    omega
  have := height_bound hm
  omega

/-- The floor in the definition of Q costs no extra power of two. -/
theorem cutoff_bound (hm : 2 ≤ m) : 2 ^ (M m - 2 - H m) ≤ Q m := by
  have hr : r m ≤ 2 ^ H m := Nat.le_pow_clog (by decide : 1 < 2) _
  have hH : H m + 2 ≤ M m := by
    have hx := rank_bound hm
    have hy : 0 < m ^ 3 := Nat.pow_pos (by omega)
    omega
  unfold Q L
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (r_pos m))).2
  calc
    _ ≤ 2 ^ (M m - 2 - H m) * (2 * 2 ^ H m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hr)
    _ = 2 ^ (M m - 2 - H m + (1 + H m)) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem power_bound (hm : 2 ≤ m) : 2 ^ (m ^ 3) ≤ Q m :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (rank_bound hm)).trans (cutoff_bound hm)

theorem menu_slack (hm : 2 ≤ m) : r m * (Q m + 1) < L m := by
  have htwo : 2 ≤ Q m := by
    have hx : 1 ≤ m ^ 3 := Nat.pow_pos (by omega)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans (power_bound hm)
  calc
    _ < r m * (2 * Q m) := Nat.mul_lt_mul_of_pos_left (by omega) (r_pos m)
    _ = 2 * r m * Q m := by ring
    _ ≤ L m := Nat.mul_div_le (L m) (2 * r m)

theorem cutoff_lt {d : ℕ} (hm : 2 ≤ m) (hd : L m ≤ r m * d) : Q m < d := by
  have h := Nat.lt_of_mul_lt_mul_left ((menu_slack hm).trans_le hd)
  omega

/-- Strict code-length inequality used in the ternary substitution lemma. -/
theorem code_length (m : ℕ) : (6 * K m + 8) * (3 * f m - 1) < ell m := by
  unfold ell
  calc
    _ ≤ (6 * K m + 8) * (3 * f m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < _ := by ring_nf; omega

theorem size_bound (hm : 2 ≤ m) :
    size m ≤ 10 ^ 15 * m ^ 2 * (Nat.log 2 m + 1) ^ 2 := by
  let B := Nat.log 2 m + 1
  have hb : 1 ≤ B := Nat.succ_pos _
  have hb2 : 1 ≤ B ^ 2 := Nat.pow_le_pow_left hb 2
  have hx : m ≤ 2 ^ B := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) m)
  have hH : H m ≤ 8 + B * 2 := log_bound hx (r_pow hm)
  have ht : t m ≤ 17 + B * 2 := log_bound hx (a_bound hm)
  have hK : K m ≤ 475216 * B := by unfold K; omega
  have hf : f m ≤ 96 * B := by unfold f; omega
  have hlen : ell m ≤ 10 ^ 9 * B ^ 2 := by
    unfold ell
    calc
      _ ≤ (8553914 * B) * (96 * B) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) hf) _
      _ ≤ _ := by ring_nf; omega
  have hN : N m ≤ 10 ^ 6 * m ^ 2 := by
    unfold N
    have := r_bound hm
    omega
  calc
    size m ≤ (10 ^ 6 * m ^ 2) * (10 ^ 9 * B ^ 2) := Nat.mul_le_mul hN hlen
    _ = _ := by unfold B; ring

theorem size_pos (m : ℕ) : 0 < size m := by
  have hN : 0 < N m := by unfold N r; omega
  have he : 0 < ell m := by unfold ell; omega
  exact Nat.mul_pos hN he

/-- Simultaneous choice with the explicit sizes in the appendix. -/
theorem choose_size (s B : ℕ) :
    ∃ cutoff : ℕ, ∀ p ≥ cutoff,
      ∃ m : ℕ, 2 ≤ m ∧ p ≤ Q m ∧ B * size m ≤ p ∧ s ^ size m < p := by
  obtain ⟨x, hx⟩ := choose_scale s B (10 ^ 15)
  refine ⟨x, ?_⟩
  intro p hp
  obtain ⟨m, hm, hpm, hn⟩ := hx p hp
  exact ⟨m, hm, hpm.trans (power_bound hm), hn (size m) (size_bound hm)⟩

end SameGame.Sizes
