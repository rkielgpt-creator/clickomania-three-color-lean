module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exceptional primes, Section 7.4

The logarithmic estimate is proved here by comparing products of integer
powers of two. Instead of overlapping real intervals [X,X^(3/2)] we use
two consecutive integer intervals [Y²,Y³) and [Y³,Y⁴), then square Y.
-/

namespace SameGame.Arithmetic

open Finset
open scoped BigOperators

/-- The finite bounds on denominators and the loss witnessed at a bad prime.
A absorbs the fixed lower threshold for p and the constants in the
restrictions on N. The valuation e need only be a lower bound. -/
def DenominatorData (bad : ℕ → Prop) : Prop :=
  ∃ A B k d L : ℕ, 0 < A ∧ 0 < k ∧ 0 < L ∧
    ∀ N : ℕ, 0 < N → ∃ H : ℕ, 0 < H ∧ H ≤ 2^(B*N) ∧
      ∀ p : ℕ, p.Prime → bad p → A*N < p^2 → A*p ≤ N →
      ∃ s e : ℕ, N/(L*p) ≤ k*s ∧ s ≤ k*e+d ∧ p^e ∣ H

/-- The indicator of the exceptional primes, weighted by 1/p. -/
noncomputable def mass (bad : ℕ → Prop) : ℕ → ℝ :=
  {p : ℕ | p.Prime ∧ bad p}.indicator (fun p => (1 : ℝ) / p)

theorem mass_nonneg (bad : ℕ → Prop) (p : ℕ) : 0 ≤ mass bad p := by
  by_cases h : p.Prime ∧ bad p <;> simp [mass, h] <;> positivity

/-- Each nonstabilizing prime in the interior costs at least N/(2 L k² p)
in the exponent of its factor in H. -/
theorem denominator_cost {k d L N p s e : ℕ} (hLp : 0 < L*p)
    (hf : N / (L*p) ≤ k*s) (hs : s ≤ k*e+d)
    (hN : 2*L*(1+k*d)*p ≤ N) :
    N ≤ 2*L*k*k*p*e := by
  have h := (Nat.lt_mul_div_succ N hLp).trans_le
    (Nat.mul_le_mul_left (L*p) (Nat.succ_le_succ
      (hf.trans (Nat.mul_le_mul_left k hs))))
  nlinarith only [h, hN]

/-- Product comparison uses independent primes and a single common denominator. -/
theorem denominator_product {u B N H : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (hH : 0 < H) (hB : H ≤ 2^(B*N))
    (hp : ∀ p ∈ S, Nat.Prime p) (hu : ∀ p ∈ S, 2^u ≤ p)
    (he : ∀ p ∈ S, p ^ e p ∣ H) :
    u * (∑ p ∈ S, e p) ≤ B*N := by
  have hprod : (∏ p ∈ S, p ^ e p) ∣ H := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp' q hq' hne
      exact ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne).pow _ _
        |>.isCoprime
    · intro p hp'
      exact Int.natCast_dvd_natCast.mpr (he p hp')
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, ← prod_pow_eq_pow_sum]
  exact le_trans (prod_le_prod (fun p h => Nat.pow_le_pow_left (hu p h) (e p))) ((Nat.le_of_dvd hH hprod).trans hB)

/-- A weighted sum on one interval from the denominator bounds. -/
theorem denominator_sum {u C B N H : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (hu0 : 0 < u) (hN : 0 < N)
    (hH : 0 < H) (hB : H ≤ 2^(B*N))
    (hp : ∀ p ∈ S, Nat.Prime p) (hu : ∀ p ∈ S, 2^u ≤ p)
    (he : ∀ p ∈ S, p ^ e p ∣ H) (hc : ∀ p ∈ S, N ≤ C*p*e p) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ (C : ℝ) * B / u := by
  have hprod : (u : ℝ) * (∑ p ∈ S, (e p : ℝ)) ≤ (B : ℝ)*N := by
    exact_mod_cast denominator_product hH hB hp hu he
  have cost : (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) ≤
      (C : ℝ) * (∑ p ∈ S, (e p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro p h
    have hN' : (N : ℝ) ≤ (C : ℝ)*p*(e p : ℝ) := by exact_mod_cast hc p h
    rw [← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (by exact_mod_cast (hp p h).pos : (0 : ℝ) < p)]
    simpa [mul_right_comm] using hN'
  rw [le_div_iff₀ (by exact_mod_cast hu0 : (0 : ℝ) < u)]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hN : (0 : ℝ) < N)
  nlinarith only [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) C),
    mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) u)]

/-- A uniform constant for each interval whose endpoints allow a single N. -/
theorem DenominatorData.interval {bad : ℕ → Prop} (h : DenominatorData bad) :
    ∃ (A M : ℕ), 0 < A ∧ ∀ u x y : ℕ, 0 < u → 2^u ≤ x → A*y < x^2 → 0 < y →
    (∑ p ∈ Ico x y, mass bad p) ≤ (M : ℝ) / u := by
  classical
  obtain ⟨A, B, k, d, L, hA, hk, hL, data⟩ := h
  let R := A + 2*L*(1+k*d)
  let C := 2*L*k*k
  have hR : 0 < R := by unfold R; omega
  refine ⟨A*R, C*B, Nat.mul_pos hA hR, ?_⟩
  intro u x y hu hx hxy hy
  let S := (Ico x y).filter (fun p : ℕ => Nat.Prime p ∧ bad p)
  have hN : 0 < R*y := Nat.mul_pos hR hy
  obtain ⟨H, hH, hB, hdata⟩ := data (R*y) hN
  have den : ∀ p ∈ S, ∃ e : ℕ, p^e ∣ H ∧ R*y ≤ C*p*e := by
    intro p hp
    obtain ⟨hI, hprime, hbad⟩ := mem_filter.mp hp
    obtain ⟨hxp, hpy⟩ := mem_Ico.mp hI
    have hpn : A*(R*y) < p^2 := by
      rw [← mul_assoc]
      exact hxy.trans_le (Nat.pow_le_pow_left hxp 2)
    obtain ⟨s, e, hf, hs, he⟩ := hdata p hprime hbad hpn
      (Nat.mul_le_mul (by unfold R; omega : A ≤ R) hpy.le)
    refine ⟨e, he, denominator_cost (Nat.mul_pos hL hprime.pos) hf hs ?_⟩
    exact Nat.mul_le_mul (by unfold R; omega : 2*L*(1+k*d) ≤ R) hpy.le
  choose! e he hc using den
  have hm : (∑ p ∈ Ico x y, mass bad p) = (∑ p ∈ S, (1 : ℝ) / p) := by
    simp only [S, sum_filter, mass, Set.indicator, Set.mem_setOf_eq]
  rw [hm, Nat.cast_mul]
  exact denominator_sum hu hN hH hB (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ hp => hx.trans (mem_Ico.mp (mem_filter.mp hp).1).1) he hc

/-- All exceptional prime reciprocals are summable. The intervals used
in this proof are [Y²,Y³), [Y³,Y⁴) with Y = (A+2)^(2^n). -/
theorem summable_of_interval {bad : ℕ → Prop} {A M : ℕ}
    (step : ∀ u x y : ℕ, 0 < u → 2^u ≤ x → A*y < x^2 → 0 < y →
    (∑ p ∈ Ico x y, mass bad p) ≤ (M : ℝ) / u) : Summable (mass bad) := by
  let Y : ℕ → ℕ := fun n => (A+2)^(2^n : ℕ)
  let f : ℕ → ℝ := fun n => 2 * (M : ℝ) * ((1 : ℝ)/2)^n
  have hf : Summable f :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1 : ℝ)/2 < 1)).mul_left _
  have hY (n : ℕ) : Y (n+1) = (Y n)^2 := by
    simp only [Y, pow_succ 2 n, pow_mul]
  have hA (n : ℕ) : A < Y n := by
    exact lt_of_lt_of_le (by omega : A < A+2)
      (by simpa using Nat.pow_le_pow_right (n := A+2) (by omega) (Nat.one_le_pow n 2 (by decide)))
  have h2 (n : ℕ) : 2^(2^n : ℕ) ≤ Y n := Nat.pow_le_pow_left (by omega) _
  have step' (n : ℕ) : (∑ p ∈ Ico ((Y n)^2) ((Y (n+1))^2), mass bad p) ≤ f n := by
    let y := Y n
    have hy : 0 < y := lt_of_le_of_lt (Nat.zero_le _) (hA n)
    have hy' : A < y := hA n
    have h23 : y^2 ≤ y^3 := Nat.pow_le_pow_right hy (by decide)
    have h34 : y^3 ≤ y^4 := Nat.pow_le_pow_right hy (by decide)
    have hz : 2^(2^n : ℕ) ≤ y^2 :=
      (h2 n).trans (by simpa using Nat.pow_le_pow_right hy (by decide : 1 ≤ 2))
    have w₁ : A * y^3 < (y^2)^2 := by
      calc
        A * y^3 < y * y^3 := Nat.mul_lt_mul_of_pos_right hy' (by positivity)
        _ = _ := by ring
    have w₂ : A * y^4 < (y^3)^2 := by
      calc
        A * y^4 < y * y^4 := Nat.mul_lt_mul_of_pos_right hy' (by positivity)
        _ = y^5 := by ring
        _ ≤ y^6 := Nat.pow_le_pow_right hy (by decide)
        _ = _ := by ring
    rw [hY, ← pow_mul (Y n) 2 2]
    change (∑ p ∈ Ico (y^2) (y^4), mass bad p) ≤ _
    rw [← sum_Ico_consecutive _ h23 h34]
    refine (add_le_add (step _ _ _ (by positivity) hz w₁ (by positivity))
      (step _ _ _ (by positivity) (hz.trans h23) w₂ (by positivity))).trans ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat, f, div_pow, one_pow]
    exact le_of_eq (by ring)
  let P : ℕ → ℝ := fun n => ∑ p ∈ range n, mass bad p
  have partialBound (n : ℕ) : P ((Y n)^2) ≤ P ((Y 0)^2) + ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hmono : (Y n)^2 ≤ (Y (n+1))^2 := by
        rw [hY]
        apply Nat.pow_le_pow_left
        have hy : 0 < Y n := (Nat.zero_le _).trans_lt (hA n)
        simpa using Nat.pow_le_pow_right hy (by decide : 1 ≤ 2)
      rw [sum_range_succ, ← add_assoc]
      refine le_trans ?_ (add_le_add ih (step' n))
      exact le_of_eq (sum_range_add_sum_Ico (mass bad) hmono).symm
  apply summable_of_sum_range_le (mass_nonneg bad) (c := P ((Y 0)^2) + ∑' n, f n)
  intro n
  have hn : n ≤ (Y n)^2 := by
    have hn' : n ≤ Y n := (Nat.lt_two_pow_self (n := n)).le.trans
      ((Nat.lt_two_pow_self (n := (2:ℕ)^n)).le.trans (h2 n))
    have hy : 0 < Y n := (Nat.zero_le _).trans_lt (hA n)
    exact hn'.trans (by simpa using Nat.pow_le_pow_right hy (by decide : 1 ≤ 2))
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun p _ _ => mass_nonneg bad p)).trans ((partialBound n).trans
      (add_le_add (le_refl _) (hf.sum_le_tsum (range n) (by intros; unfold f; positivity))))

theorem DenominatorData.summable {bad : ℕ → Prop} (h : DenominatorData bad) :
    Summable (mass bad) := by
  obtain ⟨_, _, _, step⟩ := h.interval
  exact summable_of_interval step

/-- There are arbitrarily large primes outside any exception set of
summable reciprocal mass. -/
theorem exists_prime_outside {bad : ℕ → Prop} (h : Summable (mass bad)) (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ¬bad p := by
  by_contra h'
  apply not_summable_one_div_on_primes
  apply (summable_nat_add_iff N).mp
  apply ((summable_nat_add_iff N).mpr h).congr
  intro n
  by_cases hp : (n+N).Prime
  · have hb : bad (n+N) := by
      by_contra hbad
      exact h' ⟨n+N, by omega, hp, hbad⟩
    simp [mass, Set.indicator, hp, hb]
  · simp [mass, Set.indicator, hp]

end SameGame.Arithmetic
