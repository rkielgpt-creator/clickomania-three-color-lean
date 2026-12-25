module

public import SameGame.Recurrence
public import SameGame.Rows
public import SameGame.Modular
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section
open Polynomial

/-!
# Recurrence for a pointwise limit of prime sections

The degree bound in the row elimination is obtained by dimension counting.
If a section has order bound `h` and the common denominator loses at most
`D` powers of the prime, use the first `d+1` multiples by powers of `X` of
each row, where `d=h*D`. There are `(h+1)(d+1)` such rows, and only
`h(d+D+1)` scalar conditions to kill their coefficients through degree
`d+D`. Every higher coefficient is already a multiple of `p^(D+1)`.
-/

namespace SameGame

namespace Descent

variable {a : ℕ → ℕ}

/-- A recurrence can always be given positive order, even at finite support. -/
theorem positive_order (recA : PRecursive a) :
    ∃ (h : ℕ) (q : ℕ → Polynomial ℤ) (N : ℕ),
      0 < h ∧ q h ≠ 0 ∧ ∀ n ≥ N,
      ∑ i ∈ Finset.range (h+1), (q i).eval (n : ℤ) * (a (n+i) : ℤ) = 0 := by
  obtain ⟨k, f, hk, N, hf⟩ := recA
  let q (i : ℕ) := if i = 0 then (0 : Polynomial ℤ)
    else (f (i-1)).comp (X + C (1 : ℤ))
  refine ⟨k+1, q, N, Nat.succ_pos _, ?_, ?_⟩
  · have h : (f k).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hk
    simp only [q, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    intro eq
    have l := leadingCoeff_comp (p := f k) (q := X + C (1 : ℤ))
      (by rw [natDegree_X_add_C]; decide)
    rw [eq, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at l
    exact h l.symm
  · intro n hn
    rw [Finset.sum_range_succ', show q 0 = 0 by simp [q], eval_zero, zero_mul, add_zero]
    refine Eq.trans ?_ (hf (n+1) (by omega))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [q, eval_comp, show n + (i+1) = n + 1 + i by omega]

noncomputable def denominator (q : Polynomial ℤ) (L : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range L, q.comp (X + C (i : ℤ))

/-- Multiply through by the leading coefficients of the first `L`
transitions. This identity holds even at roots of a leading coefficient. -/
theorem rows (h N : ℕ) (q : ℕ → Polynomial ℤ)
    (recA : ∀ n ≥ N,
      ∑ i ∈ Finset.range (h+1), (q i).eval (n : ℤ) * (a (n+i) : ℤ) = 0)
    (L : ℕ) :
    ∀ j < L+h, ∃ M : Fin h → Polynomial ℤ, ∀ x ≥ N,
      (denominator (q h) L).eval (x : ℤ) * (a (x+j) : ℤ) =
      ∑ i : Fin h, (M i).eval (x : ℤ) * (a (x+i.val) : ℤ) := by
  induction L with
  | zero =>
    intro j hj
    let t : Fin h := ⟨j, by omega⟩
    refine ⟨fun i => if i = t then 1 else 0, ?_⟩
    intro x _
    rw [Finset.sum_eq_single t]
    · simp [denominator, t]
    · intro i _ hi
      simp [hi]
    · simp
  | succ L ih =>
    have hd : denominator (q h) (L+1) =
        denominator (q h) L * (q h).comp (X + C (L : ℤ)) := by
      rw [denominator, denominator, Finset.prod_range_succ]
    intro j hj
    rw [hd]
    by_cases hsmall : j < L+h
    · obtain ⟨M,hM⟩ := ih j hsmall
      refine ⟨fun i => (q h).comp (X + C (L : ℤ)) * M i, ?_⟩
      intro x hx
      rw [eval_mul, mul_assoc, mul_left_comm, hM x hx, Finset.mul_sum]
      simp only [eval_mul, mul_assoc]
    have hj' : j = L+h := by omega
    subst j
    have each (i : Fin h) := ih (L+i.val) (by omega)
    choose M hM using each
    let f (i : Fin h) := (q i.val).comp (X + C (L : ℤ))
    refine ⟨fun k => -(∑ i : Fin h, f i * M i k), ?_⟩
    intro x hx
    have H := recA (x+L) (by omega)
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at H
    have e := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans H)
    rw [eval_mul, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
      ← Nat.add_assoc, mul_assoc, e, mul_neg, Finset.mul_sum]
    simp only [eval_neg, eval_finsetSum, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul, eval_mul, f, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, Nat.add_assoc, hM i x hx, Finset.mul_sum]
    simp only [mul_assoc]

/-- A nontrivial integral relation can be chosen primitive at the prime.
Choose a relation with the smallest nonzero absolute entry. -/
theorem primitive_relation {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (hlt : Fintype.card κ < Fintype.card ι)
    (p : ℕ) (hp : Nat.Prime p) :
    ∃ g : ι → ℤ, (∀ k, ∑ i, g i * A i k = 0) ∧ ∃ i, ¬ (p:ℤ) ∣ g i := by
  classical
  have hn : ¬ LinearIndependent ℤ A := fun h =>
    (not_le_of_gt hlt) ((Pi.basisFun ℤ κ).card_le_card_of_linearIndependent h)
  obtain ⟨f,hf,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  have start : ∃ d : ℕ, ∃ g : ι → ℤ, (∀ k, ∑ i, g i * A i k = 0) ∧
      ∃ i, g i ≠ 0 ∧ (g i).natAbs = d := by
    refine ⟨_, f, ?_, j, hj, rfl⟩
    intro k
    simpa [Finset.sum_apply] using congrFun hf k
  obtain ⟨g,hg,i,hi,he⟩ := Nat.find_spec start
  refine ⟨g, hg, ?_⟩
  by_contra! hdiv
  choose w hw using hdiv
  have hwi : w i ≠ 0 := fun hz => hi (by rw [hw, hz, mul_zero])
  have zero : ∀ k, ∑ j, w j * A j k = 0 := by
    intro k
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [mul_zero, Finset.mul_sum]
    simpa only [← mul_assoc, ← hw] using hg k
  have hmin : Nat.find start ≤ (w i).natAbs :=
    Nat.find_min' start ⟨w,zero,i,hwi,rfl⟩
  rw [← he, hw, Int.natAbs_mul, Int.natAbs_natCast] at hmin
  have hgt := Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hwi)
  rw [one_mul] at hgt
  exact (not_le_of_gt hgt) hmin

theorem scale_coeff (r : Polynomial ℤ) (p k : ℕ) :
    (p : ℤ)^k ∣ (r.comp (C (p : ℤ)*X)).coeff k := by
  rw [comp_C_mul_X_coeff]
  exact dvd_mul_left _ _

/-- Remove the exact power of `p` from the scaled denominator. Its
remaining reduction is nonzero and has degree at most the removed exponent. -/
theorem normalize (Q : Polynomial ℤ) (p D : ℕ) (hp : Nat.Prime p)
    (hQ : ¬ C ((p:ℤ)^(D+1)) ∣ Q.comp (C (p:ℤ)*X)) :
    ∃ (k : ℕ) (R : Polynomial ℤ), k ≤ D ∧
      Q.comp (C (p:ℤ)*X) = C ((p:ℤ)^k) * R ∧
      R.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (R.map (Int.castRingHom (ZMod p))).natDegree ≤ D := by
  classical
  let F := Q.comp (C (p:ℤ)*X)
  have hv : ∃ n : ℕ, ¬ C ((p:ℤ)^n) ∣ F := ⟨D+1, hQ⟩
  have hfail := Nat.find_spec hv
  have hpos : Nat.find hv ≠ 0 := by
    intro h
    rw [h] at hfail
    simp at hfail
  let k := Nat.find hv - 1
  have hk : k ≤ D := Nat.sub_le_iff_le_add.mpr (Nat.find_min' hv hQ)
  have hd : C ((p:ℤ)^k) ∣ F := by
    exact not_not.mp (Nat.find_min hv (show k < Nat.find hv by unfold k; omega))
  obtain ⟨R, he⟩ := hd
  refine ⟨k,R,hk,he,?_,?_⟩
  · intro hz
    have hpr : C (p:ℤ) ∣ R := by
      apply (C_dvd_iff_dvd_coeff _ _).mpr
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change Int.castRingHom (ZMod p) (R.coeff i) = 0
      rw [← coeff_map, hz, coeff_zero]
    apply hfail
    rw [show Nat.find hv = k+1 by unfold k; omega, pow_succ, map_mul, he]
    exact mul_dvd_mul_left _ hpr
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hd' : (p:ℤ)^(k+1) ∣ F.coeff i :=
      (pow_dvd_pow (p:ℤ) (show k+1 ≤ i by omega)).trans (scale_coeff Q p i)
    rw [he, coeff_C_mul, pow_succ, mul_dvd_mul_iff_left
      (pow_ne_zero k (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))] at hd'
    exact hd'

noncomputable def make {d : ℕ} (g : Fin (d+1) → ℤ) : Polynomial ℤ :=
  ∑ i : Fin (d+1), C (g i) * X ^ i.val

theorem coeff_make {d : ℕ} (g : Fin (d+1) → ℤ) (i : Fin (d+1)) :
    (make g).coeff i.val = g i := by
  rw [make, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_C_mul_X_pow, if_neg (fun h => hji (Fin.ext h.symm))]
  · simp

theorem degree_make {d : ℕ} (g : Fin (d+1) → ℤ) :
    (make g).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [make, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

/-- Build a nonzero relation modulo a prescribed power of the prime using
only bounded-degree polynomial coefficients. -/
theorem eliminate {h : ℕ} (M : Fin (h+1) → Fin h → Polynomial ℤ)
    (p D : ℕ) (hp : Nat.Prime p) :
    ∃ B : Fin (h+1) → Polynomial ℤ,
      (∃ j, (B j).map (Int.castRingHom (ZMod p)) ≠ 0) ∧
      (∀ j, (B j).natDegree ≤ h*D) ∧
      ∀ r : Fin h, C ((p : ℤ)^(D+1)) ∣
        ∑ j : Fin (h+1), B j * (M j r).comp (C (p : ℤ) * X) := by
  let d := h*D
  let A (u : Fin (h+1) × Fin (d+1)) (v : Fin h × Fin (d+D+1)) :=
    (X ^ u.2.val * (M u.1 v.1).comp (C (p : ℤ) * X)).coeff v.2.val
  have hdim : Fintype.card (Fin h × Fin (d+D+1)) <
      Fintype.card (Fin (h+1) × Fin (d+1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have e : (h+1)*(d+1) = h*(d+D+1)+1 := by unfold d; ring
    omega
  obtain ⟨g,hg,⟨j₀,i₀⟩,hn⟩ := primitive_relation A hdim p hp
  let B (j : Fin (h+1)) := make fun i : Fin (d+1) => g (j,i)
  refine ⟨B, ⟨j₀,?_⟩, fun _ => degree_make _, ?_⟩
  · intro he
    apply hn
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (fun v => Polynomial.coeff v i₀.val) he
    simpa only [B, coeff_map, Int.coe_castRingHom, coeff_make, coeff_zero] using h
  · intro r
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro k
    simp only [B, make, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
    by_cases hk : k < d+D+1
    · have low := hg (r,⟨k,hk⟩)
      rw [Fintype.sum_prod_type] at low
      exact Eq.mpr (congrArg (fun z : ℤ => (p:ℤ)^(D+1) ∣ z) low) (dvd_zero _)
    · apply Finset.dvd_sum
      intro j _
      apply Finset.dvd_sum
      intro i _
      apply dvd_mul_of_dvd_right
      rw [coeff_X_pow_mul', if_pos (by omega)]
      exact (pow_dvd_pow (p:ℤ) (show D+1 ≤ k-i.val by omega)).trans
        (scale_coeff (M j r) p _)

/-- Use the polynomial identities for the section rows to obtain a
congruence before canceling the power of the prime in the denominator. -/
theorem evaluate_rows {p D h : ℕ} {Q : Polynomial ℤ}
    {M : Fin (h+1) → Fin h → Polynomial ℤ} {B : Fin (h+1) → Polynomial ℤ}
    (relations : ∀ r : Fin h, C ((p : ℤ)^(D+1)) ∣
      ∑ j : Fin (h+1), B j * (M j r).comp (C (p : ℤ) * X))
    (n : ℕ)
    (step : ∀ j : Fin (h+1),
      Q.eval ((p:ℤ)*n) * (a (p*(n+j.val)) : ℤ) =
      ∑ i : Fin h, (M j i).eval ((p:ℤ)*n) * (a (p*n+i.val) : ℤ)) :
    (p:ℤ)^(D+1) ∣ (Q.comp (C (p:ℤ) * X)).eval (n : ℤ) *
      ∑ j : Fin (h+1), (B j).eval (n : ℤ) * (a (p*(n+j.val)) : ℤ) := by
  rw [eval_comp, eval_mul, eval_C, eval_X, Finset.mul_sum]
  have H (j : Fin (h+1)) :
      Q.eval ((p:ℤ)*n) * ((B j).eval (n : ℤ) * (a (p*(n+j.val)) : ℤ)) =
      ∑ i : Fin h, (B j).eval (n : ℤ) * (M j i).eval ((p:ℤ)*n) *
        (a (p*n+i.val) : ℤ) := by
    rw [mul_left_comm, step, Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro i _
  rw [← Finset.sum_mul]
  apply dvd_mul_of_dvd_left
  obtain ⟨R,hR⟩ := relations i
  have he := congrArg (Polynomial.eval (n : ℤ)) hR
  simp only [eval_finsetSum, eval_mul, eval_comp, eval_C, eval_X] at he
  exact ⟨_,he⟩

theorem lift_mod {p D k h : ℕ} {R : Polynomial ℤ}
    {B : Fin (h+1) → Polynomial ℤ} (hp : Nat.Prime p)
    (hk : k ≤ D) (n : ℕ)
    (he : (p:ℤ)^(D+1) ∣ (C ((p:ℤ)^k) * R).eval (n : ℤ) *
      ∑ j : Fin (h+1), (B j).eval (n : ℤ) * (a (p*(n+j.val)) : ℤ)) :
    ∑ j : Fin (h+1),
      ((R * B j).map (Int.castRingHom (ZMod p))).eval (n : ZMod p) *
        (a (p*(n+j.val)) : ZMod p) = 0 := by
  have hd := (pow_dvd_pow (p : ℤ) (Nat.succ_le_succ hk)).trans he
  rw [eval_mul, eval_C, mul_assoc, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero k (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  have heval (f : Polynomial ℤ) :
      (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) =
        ((f.eval (n : ℤ) : ℤ) : ZMod p) := by
    rw [eval_map]
    simp
  simp_rw [heval, eval_mul]
  simpa only [Int.cast_mul, Int.cast_sum, Int.cast_natCast, Finset.mul_sum, mul_assoc]
    using hd

/-- A polynomial recurrence for prime sections modulo the prime, uniformly
bounded in both order and degree. -/
theorem sections (recA : PRecursive a) :
    ∃ h B N : ℕ, ∀ p ≥ N, Nat.Prime p →
      ∃ Q : Fin (h+1) → Polynomial (ZMod p),
        (∃ j, Q j ≠ 0) ∧ (∀ j, (Q j).natDegree ≤ B) ∧
        ∀ n : ℕ, 0 < n → ∑ j : Fin (h+1),
          (Q j).eval (n : ZMod p) * (a (p*(n+j.val)) : ZMod p) = 0 := by
  obtain ⟨h,q,N,hh,hq,hrec⟩ := positive_order recA
  let D := h * (q h).natDegree ^ 2
  refine ⟨h, D + h*D, max N ((q h).leadingCoeff.natAbs + 1), ?_⟩
  intro p hlarge hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hcoeff : ¬ (p : ℤ) ∣ (q h).leadingCoeff := by
    rw [Int.natCast_dvd]
    intro hd
    have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hq)) hd
    omega
  let Q := denominator (q h) (h*p)
  obtain ⟨k,R,hk,he,hne,hdeg⟩ := normalize Q p D hp (denominator_bound (q h) h p hp hcoeff)
  have rep (j : Fin (h+1)) := rows h N q hrec (h*p) (p*j.val) (by
    have he' : p*j.val ≤ h*p := by
      rw [Nat.mul_comm h]
      exact Nat.mul_le_mul_left _ (by omega)
    omega)
  choose M hM using rep
  obtain ⟨B,⟨j,hj⟩,hB,hrel⟩ := eliminate M p D hp
  refine ⟨fun i => (R * B i).map (Int.castRingHom (ZMod p)), ⟨j,?_⟩, ?_, ?_⟩
  · simp only [Polynomial.map_mul]
    exact mul_ne_zero hne hj
  · intro i
    simp only [Polynomial.map_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hdeg (natDegree_map_le.trans (hB i)))
  · intro n hn
    have hpn : N ≤ p*n :=
      (le_trans (le_max_left _ _) hlarge).trans (Nat.le_mul_of_pos_right p hn)
    apply lift_mod hp hk
    rw [← he]
    apply evaluate_rows hrel n
    intro i
    simpa only [Nat.mul_add, Nat.cast_mul, Q] using hM i (p*n) hpn

end Descent

/-- The first assertion of Theorem 3. No growth hypothesis is needed
for the passage of P-recursiveness to the pointwise limit. -/
theorem pRecursive_of_pointwise {a b : ℕ → ℕ}
    (recA : PRecursive a) (point : Arithmetic.Pointwise a b) : PRecursive b := by
  obtain ⟨h,D,N,relations⟩ := Descent.sections recA
  exact modular_descent point h D N relations

end SameGame
