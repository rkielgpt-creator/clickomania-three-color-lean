module

public import SameGame.Rows
public import SameGame.Recurrence
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Common denominators and descent for Section 7.1

Counting roots with multiplicity gives the stronger denominator valuation
bound h * deg(q). We derive the bound h * deg(q)^2 used in the paper.
-/
namespace SameGame
open Polynomial

private theorem shift_product_degree {p : ℕ} [Fact p.Prime]
    (q : Polynomial (ZMod p)) (hq : q ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, q.comp (X + C (i : ZMod p))).natTrailingDegree =
      ∑ i ∈ Finset.range n, q.roots.count (i : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ,
      natTrailingDegree_mul (Finset.prod_ne_zero_iff.mpr
        (fun _ _ => comp_X_add_C_ne_zero_iff.mpr hq)) (comp_X_add_C_ne_zero_iff.mpr hq),
      ih, count_roots, rootMultiplicity_eq_natTrailingDegree]

private theorem sum_periodic_counts {p : ℕ} [Fact p.Prime]
    (s : Multiset (ZMod p)) (h : ℕ) :
    (∑ i ∈ Finset.range (h*p), s.count (i : ZMod p)) = h*s.card := by
  have base : (∑ i ∈ Finset.range p, s.count (i : ZMod p)) = s.card := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : ZMod p, s.count i := by
        apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
        intro i
        have hi : (i.val : ZMod p) = (ZMod.finEquiv p) i := by
          apply ZMod.val_injective
          rw [ZMod.val_natCast_of_lt i.isLt]
          cases p with
          | zero => exact (Nat.not_prime_zero (Fact.out : Nat.Prime 0)).elim
          | succ p => rfl
        exact congrArg (fun x => s.count x) hi
      _ = s.card := Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul, ← base]
    simp

/-- A coefficient of the unscaled product survives modulo p at degree
at most h deg(q). This bounds the Gauss valuation of the scaled product. -/
theorem denominator_bound (q : Polynomial ℤ) (h p : ℕ) (hp : Nat.Prime p)
    (hq : ¬(p:ℤ) ∣ q.leadingCoeff) :
    ¬ C ((p:ℤ)^(h*q.natDegree^2+1)) ∣
      (∏ i ∈ Finset.range (h*p), q.comp (X + C (i : ℤ))).comp (C (p:ℤ) * X) := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let Q := ∏ i ∈ Finset.range (h*p), q.comp (X + C (i : ℤ))
  have hq' : q.map f ≠ 0 := by
    intro he
    apply hq
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (q.coeff q.natDegree) = 0
    rw [← coeff_map, he, coeff_zero]
  have hm : Q.map f = ∏ i ∈ Finset.range (h*p), (q.map f).comp (X + C (i : ZMod p)) := by
    simp [Q, Polynomial.map_prod, map_comp]
  have hQ : Q.map f ≠ 0 := by
    rw [hm]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => comp_X_add_C_ne_zero_iff.mpr hq'
  let r := (Q.map f).natTrailingDegree
  have hr : r ≤ h*q.natDegree^2 := by
    unfold r
    rw [hm, shift_product_degree _ hq', sum_periodic_counts]
    apply Nat.mul_le_mul_left
    exact (card_roots' _).trans (natDegree_map_le.trans (by nlinarith))
  have hc : ¬(p:ℤ) ∣ Q.coeff r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (Q.coeff r) ≠ 0
    rw [← coeff_map]
    exact trailingCoeff_nonzero_iff_nonzero.mpr hQ
  intro hdiv
  have d : (p : ℤ)^(r+1) ∣ (Q.comp (C (p:ℤ) * X)).coeff r :=
    (pow_dvd_pow (p : ℤ) (Nat.succ_le_succ hr)).trans
      ((C_dvd_iff_dvd_coeff _ _).mp hdiv r)
  rw [comp_C_mul_X_coeff, pow_succ', mul_dvd_mul_iff_right
    (pow_ne_zero r (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))] at d
  exact hc d

/-- From eventual dependence modulo primes to an integral linear relation.
The matrix may have infinitely many rows. Eliminating one column at a time
shows why it suffices for each fixed row to work at all large primes. -/
theorem column_descent {ι : Type*} (S : Finset ι) (A : ℕ → ι → ℤ)
    (x : ∀ p : ℕ, ι → ZMod p)
    (nonzero : ∃ M, ∀ p ≥ M, Nat.Prime p → ∃ j ∈ S, x p j ≠ 0)
    (orth : ∀ n : ℕ, 0 < n → ∃ N, ∀ p ≥ N, Nat.Prime p →
      ∑ j ∈ S, (A n j : ZMod p) * x p j = 0) :
    ∃ c : ι → ℤ, (∃ j ∈ S, c j ≠ 0) ∧ ∀ n : ℕ, 0 < n →
      ∑ j ∈ S, A n j * c j = 0 := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨M,hM⟩ := nonzero
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes M
    obtain ⟨j,hj,_⟩ := hM p hp hpr
    simp at hj
  | @insert i S hi ih =>
    by_cases pivot : ∃ m : ℕ, 0 < m ∧ A m i ≠ 0
    · obtain ⟨m,hm,hc⟩ := pivot
      obtain ⟨M,hM⟩ := nonzero
      obtain ⟨T,hT⟩ := orth m hm
      let B := fun n j => A m i * A n j - A n i * A m j
      have nz : ∃ N, ∀ p ≥ N, Nat.Prime p → ∃ j ∈ S, x p j ≠ 0 := by
        refine ⟨max (max M T) ((A m i).natAbs+1), ?_⟩
        intro p hp hpr
        letI : Fact p.Prime := ⟨hpr⟩
        have hu : (A m i : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
          intro hd
          have hd' : p ∣ (A m i).natAbs := by
            simpa using Int.natAbs_dvd_natAbs.mpr hd
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hd'
          omega
        apply Classical.byContradiction
        intro hz
        push_neg at hz
        obtain ⟨j, hj, hj'⟩ := hM p (by omega) hpr
        rcases Finset.mem_insert.mp hj with rfl|hjs
        · have hrow := hT p (by omega) hpr
          rw [Finset.sum_insert hi,
            Finset.sum_eq_zero (fun k hk => by rw [hz k hk, mul_zero]), add_zero] at hrow
          exact mul_ne_zero hu hj' hrow
        · exact hj' (hz _ hjs)
      have elim : ∀ n : ℕ, 0 < n → ∃ N, ∀ p ≥ N, Nat.Prime p →
          ∑ j ∈ S, (B n j : ZMod p) * x p j = 0 := by
        intro n hn
        obtain ⟨U,hU⟩ := orth n hn
        refine ⟨max T U, ?_⟩
        intro p hp hpr
        have h₁ := hT p (by omega) hpr
        have h₂ := hU p (by omega) hpr
        rw [Finset.sum_insert hi] at h₁ h₂
        simp only [B, Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h₂),
          eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h₁)]
        ring
      obtain ⟨c, ⟨j, hj, hcj⟩, hsum⟩ := ih B nz elim
      let c' := fun t => if t = i then -(∑ k ∈ S, A m k * c k) else A m i * c t
      have hrest (k) (hk : k ∈ S) : c' k = A m i * c k :=
        if_neg (show k ≠ i from fun he => hi (he ▸ hk))
      refine ⟨c', ⟨j, Finset.mem_insert_of_mem hj, by rw [hrest j hj]; exact mul_ne_zero hc hcj⟩, ?_⟩
      intro n hn
      rw [Finset.sum_insert hi, show c' i = _ from if_pos rfl]
      have h₀ := hsum n hn
      simp only [B, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h₀
      rw [Finset.sum_congr (s₂ := S) (f := fun k => A n k * c' k) (g := fun k => A m i * (A n k * c k))
        rfl (fun k hk => by rw [hrest k hk]; ring), ← Finset.mul_sum]
      rw [sub_eq_zero.mp h₀]; ring
    · push_neg at pivot
      refine ⟨fun j => if j = i then 1 else 0,
        ⟨i, Finset.mem_insert_self _ _, by simp⟩, ?_⟩
      intro n hn
      rw [Finset.sum_insert hi, pivot n hn, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun j hj => by
        simp [show j ≠ i from fun he => hi (he ▸ hj)]

/-- Fixed order and degree, even with coefficients depending on p,
suffice to transfer the modular recurrence to b. -/
theorem modular_descent {a b : ℕ → ℕ} (point : Arithmetic.Pointwise a b) (h D N : ℕ)
    (modular : ∀ p ≥ N, Nat.Prime p → ∃ Q : Fin (h+1) → Polynomial (ZMod p),
    (∃ j, Q j ≠ 0) ∧ (∀ j, (Q j).natDegree ≤ D) ∧
    ∀ n : ℕ, 0 < n → ∑ j : Fin (h+1), (Q j).eval (n : ZMod p) *
        (a (p*(n+j.val)) : ZMod p) = 0) : PRecursive b := by
  classical
  choose! Q hQ hD hZ using modular
  let x := fun (p : ℕ) (t : Fin (h+1) × Fin (D+1)) => (Q p t.1).coeff t.2.val
  let A := fun (n : ℕ) (t : Fin (h+1) × Fin (D+1)) =>
    (n:ℤ)^t.2.val * (b (n+t.1.val) : ℤ)
  have nz : ∃ M : ℕ, ∀ p ≥ M, Nat.Prime p → ∃ t ∈ Finset.univ, x p t ≠ 0 := by
    refine ⟨N, ?_⟩
    intro p hp hpr
    obtain ⟨j,hj⟩ := hQ p hp hpr
    refine ⟨(j,⟨(Q p j).natDegree, Nat.lt_succ_of_le (hD p hp hpr j)⟩),
      Finset.mem_univ _, ?_⟩
    exact leadingCoeff_ne_zero.mpr hj
  have orth : ∀ n : ℕ, 0 < n → ∃ M, ∀ p ≥ M, Nat.Prime p →
      ∑ t, (A n t : ZMod p) * x p t = 0 := by
    intro n hn
    obtain ⟨M,hM⟩ := point.finite (n+h)
    refine ⟨max N M, ?_⟩
    intro p hp hpr
    rw [Fintype.sum_prod_type, ← hZ p (by omega) hpr n hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (a (p*(n+j.val)) : ZMod p) = b (n+j.val) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (hM p (by omega) hpr (n+j.val) (by omega) (by omega))
    rw [hj, eval_eq_sum_range' (Nat.lt_succ_of_le (hD p (by omega) hpr j)),
      ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A,x,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
    ring
  obtain ⟨c, ⟨⟨j,i⟩, _, hc⟩, hker⟩ := column_descent Finset.univ A x nz orth
  let P := fun (k : Fin (h+1)) => ∑ r : Fin (D+1), C (c (k,r)) * X^r.val
  have hnz : P j ≠ 0 := by
    intro hz
    apply hc
    have he := congrArg (fun f : Polynomial ℤ => f.coeff i.val) hz
    simp only [P, finsetSum_coeff, coeff_zero, coeff_C_mul_X_pow] at he
    rw [Finset.sum_eq_single i] at he
    · simpa using he
    · intro r _ hri
      exact if_neg (fun eq => hri (Fin.ext eq.symm))
    · simp
  let q := fun k : ℕ => if hk : k < h+1 then P ⟨k,hk⟩ else 0
  have hrec (n : ℕ) (hn : 0 < n) :
      ∑ k ∈ Finset.range (h+1), (q k).eval (n : ℤ) * (b (n+k) : ℤ) = 0 := by
    specialize hker n hn
    rw [Fintype.sum_prod_type] at hker
    rw [← Fin.sum_univ_eq_sum_range, ← hker]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [q, dif_pos k.isLt, Fin.eta, P, eval_finsetSum, Finset.sum_mul, eval_mul,
      eval_C, eval_pow, eval_X, A]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  let U := (Finset.range (h+1)).filter (fun k => q k ≠ 0)
  have hu : U.Nonempty := ⟨j.val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr j.isLt, by simpa [q, show j.val ≤ h by omega] using hnz⟩⟩
  let r := U.max' hu
  obtain ⟨hr,hqr⟩ := Finset.mem_filter.mp (U.max'_mem hu)
  have hle : r < h+1 := Finset.mem_range.mp hr
  refine ⟨r, q, hqr, 1, ?_⟩
  intro n hn
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hle) ?_) (hrec n hn)
  intro k hk hkr
  have hz : q k = 0 := by
    by_contra hq
    have hkr' : k ≤ r := Finset.le_max' U k (Finset.mem_filter.mpr ⟨hk,hq⟩)
    exact hkr (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr'))
  simp [hz]

end SameGame
