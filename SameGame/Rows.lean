module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
# Specialization and propagation, Section 7.5

Rows and matrices are represented after clearing their numerical denominators.
This uses integer determinants to express the precise p-adic inequalities.
-/

namespace SameGame.Arithmetic

open Matrix

def Pointwise (a b : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p →
    a (p*n) ≡ b n [MOD p]

def Uniform (a b : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
    ∀ n : ℕ, 0 < n → K*n ≤ p → a (p*n) ≡ b n [MOD p]

/-- Numerical Cramer step. V/q is the specialized basis, u/d the target row.
All input coordinates VY/q are divisible by p. The last two hypotheses bound
the p-adic valuations of the coefficient determinants after specialization. -/
theorem cramer_step {p t e : ℕ} (hp : Nat.Prime p)
    (V : Matrix (Fin t) (Fin t) ℤ) (u Y E : Fin t → ℤ) (x q d : ℤ)
    (basis : V *ᵥ Y = q • E) (target : u ⬝ᵥ Y = d * x)
    (inputs : ∀ i, (p : ℤ) ∣ E i)
    (denom : ¬ (p : ℤ)^(e+1) ∣ d * V.det)
    (nums : ∀ i, (p : ℤ)^e ∣ q * (V.updateRow i u).det) :
    (p : ℤ) ∣ x := by
  have hx : d * V.det * x = q * ((u ᵥ* V.adjugate) ⬝ᵥ E) := by
    calc
      d * V.det * x = V.det * (u ⬝ᵥ Y) := by rw [target, mul_comm d, mul_assoc]
      _ = u ⬝ᵥ (V.adjugate *ᵥ (V *ᵥ Y)) := by
        rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
            dotProduct_smul, smul_eq_mul]
      _ = _ := by rw [basis, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec]
  by_contra hx'
  apply denom
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ hx'
  rw [hx, dotProduct, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  have hrow : (u ᵥ* V.adjugate) i = (V.updateRow i u).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
      mulVec_transpose]
  rw [hrow, ← mul_assoc, pow_succ]
  exact mul_dvd_mul (nums i) (inputs i)

/-- A numerical transition system. The row w is the fixed observation row.
D n clears denominators of the joint transition from the common index s to n.
The basis matrix V has a fixed denominator q and is assembled from the first
t iterates of w or p-multiples of integral rows.
The determinant tests are applied to the actual products, before contraction
with the initial state. -/
def RowSystem {t : ℕ} (Y : ℕ → Fin t → ℤ) (w : Fin t → ℤ) (p K L : ℕ) : Prop :=
  ∃ (s : ℕ) (V : Matrix (Fin t) (Fin t) ℤ) (q : ℤ)
    (T : ℕ → Matrix (Fin t) (Fin t) ℤ) (D : ℕ → ℤ),
  0 < s ∧ s+t ≤ L ∧ K*L ≤ p ∧ q ≠ 0 ∧
  (∀ n, s ≤ n → K*n ≤ p → D n ≠ 0 ∧ T n *ᵥ Y s = D n • Y n) ∧
  (∀ i, ∃ (j : ℕ) (u : Fin t → ℤ), s ≤ j ∧ j < s+t ∧
    (u = w ∨ ∀ k, (p : ℤ) ∣ u k) ∧ D j • V i = q • (u ᵥ* T j)) ∧
  (∀ n, s ≤ n → K*n ≤ p → ∃ e : ℕ,
    (¬ (p : ℤ)^(e+1) ∣ D n * V.det) ∧
    ∀ i, (p : ℤ)^e ∣ q * (V.updateRow i (w ᵥ* T n)).det)

/-- A single finite initial window of observations propagates throughout
the prime-dependent interval, without evaluating arbitrary rational
functions in the Gauss valuation ring. -/
theorem RowSystem.propagate {p K L t : ℕ} {Y : ℕ → Fin t → ℤ} {w : Fin t → ℤ}
    (sys : RowSystem Y w p K L) (hp : p.Prime)
    (initial : ∀ j, 0 < j → j ≤ L → (p : ℤ) ∣ w ⬝ᵥ Y j)
    (n : ℕ) (hn : 0 < n) (hKn : K*n ≤ p) : (p : ℤ) ∣ w ⬝ᵥ Y n := by
  obtain ⟨s, V, q, T, D, hs, hst, hL, _, step, rows, dets⟩ := sys
  by_cases hnL : n ≤ L
  · exact initial n hn hnL
  have hsn : s ≤ n := by omega
  choose j u hu using rows
  let E : Fin t → ℤ := fun i => u i ⬝ᵥ Y (j i)
  have hE : ∀ i, (p : ℤ) ∣ E i := by
    intro i
    obtain ⟨h₁, h₂, h₃, _⟩ := hu i
    rcases h₃ with hi|hi
    · simp only [E, hi]
      exact initial _ (by omega) (by omega)
    · exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hi k) _
  have hV : V *ᵥ Y s = q • E := by
    funext i
    obtain ⟨hj, hjt, _, hrow⟩ := hu i
    obtain ⟨hd, hstep⟩ := step (j i) hj
      (le_trans (Nat.mul_le_mul_left K (by omega : j i ≤ L)) hL)
    change V i ⬝ᵥ Y s = q * (u i ⬝ᵥ Y (j i))
    apply mul_left_cancel₀ hd
    calc
      D (j i) * (V i ⬝ᵥ Y s) = (D (j i) • V i) ⬝ᵥ Y s := by rw [smul_dotProduct, smul_eq_mul]
      _ = _ := by
        rw [hrow, smul_dotProduct, ← dotProduct_mulVec, hstep, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, mul_left_comm]
  obtain ⟨e, den, nums⟩ := dets n hsn hKn
  apply cramer_step hp V (w ᵥ* T n) (Y s) E _ q (D n) hV _ hE den nums
  rw [← dotProduct_mulVec, (step n hsn hKn).2, dotProduct_smul, smul_eq_mul]

/-- The joint state of the two recurrences. -/
def state (a b : ℕ → ℕ) (k p t n : ℕ) (i : Fin t) : ℤ :=
  if i.val < k then a (p*n + i.val) else b (n + (i.val-k))

/-- The comparison row, picking the first term of each block. -/
def compareRow {k t : ℕ} (hk : 0 < k) (ht : k < t) : Fin t → ℤ :=
  Pi.single ⟨k, ht⟩ 1 - Pi.single ⟨0, lt_trans hk ht⟩ 1

theorem compareRow_state {a b : ℕ → ℕ} {k t : ℕ} (hk : 0 < k) (ht : k < t)
    (p n : ℕ) :
    compareRow hk ht ⬝ᵥ state a b k p t n = (b n : ℤ) - (a (p*n) : ℤ) := by
  simp [compareRow, sub_dotProduct, single_dotProduct, state, hk]

def ObservationData (a b : ℕ → ℕ) (bad : ℕ → Prop) (K L : ℕ) : Prop :=
  ∃ (k t : ℕ) (hk : 0 < k) (ht : k < t),
    ∀ p : ℕ, p.Prime → ¬bad p →
      RowSystem (state a b k p t) (compareRow hk ht) p K L

theorem Pointwise.finite {a b : ℕ → ℕ} (h : Pointwise a b) (L : ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      ∀ n : ℕ, 0 < n → n ≤ L → a (p*n) ≡ b n [MOD p] := by
  induction L with
  | zero => exact ⟨0, fun _ _ _ n hn hn' => by omega⟩
  | succ L ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (L+1) (by omega)
    refine ⟨max N M, ?_⟩
    intro p hp hp' n hn hn'
    by_cases he : n = L+1
    · subst n
      exact hM p (by omega) hp'
    exact hN p (by omega) hp' n hn (by omega)

theorem propagate {a b : ℕ → ℕ} {bad : ℕ → Prop} {K L : ℕ}
    (point : Pointwise a b) (data : ObservationData a b bad K L) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → ¬bad p →
      ∀ n : ℕ, 0 < n → K*n ≤ p → a (p*n) ≡ b n [MOD p] := by
  obtain ⟨N, hN⟩ := point.finite L
  obtain ⟨k, t, hk, ht, obs⟩ := data
  refine ⟨N, ?_⟩
  intro p hp hp' good n hn hn'
  rw [Nat.modEq_iff_dvd, ← compareRow_state hk ht]
  apply (obs p hp' good).propagate hp' _ n hn hn'
  intro j hj hj'
  rw [compareRow_state, ← Nat.modEq_iff_dvd]
  exact hN p hp hp' j hj hj'

end SameGame.Arithmetic
