module

public import SameGame.Recurrence
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# From a complex differential equation to an integral polynomial recurrence

`DFinite` uses the ordinary formal derivative and arbitrary complex polynomial
coefficients. We expand the operator into its monomials, extract coefficients,
project the finite set of scalars onto one rational basis coordinate and
clear denominators. Choosing the coordinate after identifying the largest
shift and its highest derivative ensures a nonzero leading polynomial.
-/

namespace SameGame

open Polynomial

noncomputable def series (u : ℕ → ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (u n : ℂ)

/-- A nonzero polynomial differential operator annihilates the formal series. -/
def DFinite (u : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (A : ℕ → Polynomial ℂ), A d ≠ 0 ∧
    ∑ r ∈ Finset.range (d+1), (A r : PowerSeries ℂ) *
      (PowerSeries.derivative (R := ℂ))^[r] (series u) = 0

namespace Differential

/-- A term indexed by `(j,r)` acts by multiplying the `r`-th derivative by
a scalar times the `j`-th power of the formal variable. -/
noncomputable def term (u : ℕ → ℕ) (t : ℕ × ℕ) (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (R := ℂ) c * (PowerSeries.X ^ t.1 *
    (PowerSeries.derivative (R := ℂ))^[t.2] (series u))

private theorem expansion (a : Polynomial ℂ) :
    (a : PowerSeries ℂ) = ∑ j ∈ a.support,
      PowerSeries.C (R := ℂ) (a.coeff j) * PowerSeries.X ^ j := by
  apply PowerSeries.ext
  intro k
  rw [Polynomial.coeff_coe, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_support_iff]
  split
  · rfl
  · exact not_ne_iff.mp (by assumption)

theorem collect {u : ℕ → ℕ} (h : DFinite u) :
    ∃ (T : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
      T.Nonempty ∧ (∀ t ∈ T, c t ≠ 0) ∧ ∑ t ∈ T, term u t (c t) = 0 := by
  obtain ⟨d, A, hd, eqn⟩ := h
  let rows := Finset.range (d+1)
  let ts (r : ℕ) := (A r).support.image fun j => (j,r)
  let T := rows.biUnion ts
  let c (t : ℕ × ℕ) := (A t.2).coeff t.1
  have disj : (↑rows : Set ℕ).PairwiseDisjoint ts := by
    intro r _ s _ hrs
    apply Finset.disjoint_left.mpr
    intro t ht hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hs
    exact hrs (congrArg Prod.snd he.symm)
  refine ⟨T, c, ?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := support_nonempty.mpr hd
    exact ⟨(i,d), Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self _),
      Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
  · intro t ht
    obtain ⟨r, _, hrt⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hrt
    exact mem_support_iff.mp hj
  · unfold T
    rw [Finset.sum_biUnion disj]
    refine Eq.trans ?_ eqn
    apply Finset.sum_congr rfl
    intro r _
    unfold ts
    rw [Finset.sum_image (fun i _ j _ hij => congrArg Prod.fst hij),
      expansion (A r), Finset.sum_mul]
    simp only [term, c, mul_assoc]

/-- Project all integer relations among finitely many scalars at once.
The chosen scalar at `s` stays nonzero. -/
theorem descend {ι : Type} (T : Finset ι) (c : ι → ℂ)
    (s : ι) (hs : s ∈ T) (hcs : c s ≠ 0) :
    ∃ a : ι → ℤ, a s ≠ 0 ∧ ∀ x : ι → ℤ,
      ∑ t ∈ T, c t * (x t : ℂ) = 0 → ∑ t ∈ T, a t * x t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hb : b.repr (c s) ≠ 0 := b.repr.map_ne_zero_iff.mpr hcs
  obtain ⟨i, hi⟩ : ∃ i, b.repr (c s) i ≠ 0 := by
    by_contra! h
    exact hb (Finsupp.ext h)
  let f := b.coord i
  have hf : f (c s) ≠ 0 := hi
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors ℤ) T (fun t => f (c t))
  have hd0 : (d.val : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hc (t : ι) (ht : t ∈ T) : ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * f (c t) := by
    obtain ⟨z, hz⟩ := hd t ht
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose! a ha using hc
  refine ⟨a, ?_, ?_⟩
  · intro h0
    have hne := mul_ne_zero hd0 hf
    rw [← ha s hs, h0, Int.cast_zero] at hne
    exact hne rfl
  · intro x hx
    have hy := congrArg f hx
    rw [map_sum, map_zero] at hy
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero]
    calc
      _ = (d.val : ℚ) * ∑ t ∈ T, f (c t * (x t : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Int.cast_mul, ha t ht, mul_comm (c t), ← zsmul_eq_mul (c t) (x t), map_zsmul,
          zsmul_eq_mul, mul_assoc, mul_comm (f (c t))]
      _ = 0 := by rw [hy, mul_zero]

/-- The weight of an `r`-th derivative at position `n+d` is the value at
`n` of the monic polynomial (X+d+1) ... (X+d+r). -/
noncomputable def weight (d : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | r+1 => weight d r * (X + C ((d : ℤ) + r + 1))

theorem weight_monic (d r : ℕ) : (weight d r).Monic := by
  induction r with
  | zero => exact monic_one
  | succ r ih => exact ih.mul (monic_X_add_C _)

theorem weight_degree (d r : ℕ) : (weight d r).natDegree = r := by
  induction r with
  | zero => simp [weight]
  | succ r ih =>
    rw [weight, (weight_monic d r).natDegree_mul (monic_X_add_C _), ih, natDegree_X_add_C]

theorem coeff_iter (v : PowerSeries ℂ) (n d r : ℕ) :
    PowerSeries.coeff (R := ℂ) (n+d) ((PowerSeries.derivative (R := ℂ))^[r] v) =
    (((weight d r).eval (n : ℤ) : ℤ) : ℂ) * PowerSeries.coeff (R := ℂ) (n + (d+r)) v := by
  induction r generalizing v with
  | zero => simp [weight]
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, PowerSeries.coeff_derivative,
      weight, eval_mul, eval_add, eval_X, eval_C,
      show n + (d + r) + 1 = n + (d + (r + 1)) by omega]
    push_cast
    ring

def shift (M : ℕ) (t : ℕ × ℕ) := M - t.1 + t.2

theorem extract (u : ℕ → ℕ) (n M : ℕ) (t : ℕ × ℕ) (c : ℂ) (ht : t.1 ≤ M) :
    PowerSeries.coeff (R := ℂ) (n+M) (term u t c) =
      c * ((((weight (M-t.1) t.2).eval (n : ℤ)) * (u (n + shift M t) : ℤ) : ℤ) : ℂ) := by
  rw [term, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    show n + M - t.1 = n + (M-t.1) by omega, coeff_iter, series, PowerSeries.coeff_mk,
    Int.cast_mul, Int.cast_natCast]
  rfl

/-- Group terms with equal shifts into the polynomial multiplying one
member of the recurrence. -/
noncomputable def row (T : Finset (ℕ × ℕ)) (M : ℕ) (a : ℕ × ℕ → ℤ) (i : ℕ) :
    Polynomial ℤ :=
  ∑ t ∈ T.filter (fun t => shift M t = i), C (a t) * weight (M-t.1) t.2

/-- At a fixed shift, different monomials have different derivative orders.
Thus the monomial of highest order has no competitor in its top degree. -/
theorem row_ne_zero (T : Finset (ℕ × ℕ)) (M : ℕ) (a : ℕ × ℕ → ℤ)
    (hM : ∀ t ∈ T, t.1 ≤ M) (h : ℕ) (s : ℕ × ℕ)
    (hs : s ∈ T.filter (fun t => shift M t = h)) (hne : a s ≠ 0)
    (hmax : ∀ t ∈ T.filter (fun t => shift M t = h), t.2 ≤ s.2) :
    row T M a h ≠ 0 := by
  have hc : (row T M a h).coeff s.2 = a s := by
    rw [row, finsetSum_coeff, Finset.sum_eq_single_of_mem s hs]
    · have top := (weight_monic (M-s.1) s.2).coeff_natDegree
      rw [weight_degree] at top
      rw [coeff_C_mul, top, mul_one]
    · intro t ht hts
      have hle := hmax t ht
      obtain ⟨htT, htshift⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsT, hsshift⟩ := Finset.mem_filter.mp hs
      have hlt : t.2 < s.2 := by
        have e := hM t htT
        have e' := hM s hsT
        unfold shift at htshift hsshift
        by_contra! hge
        exact hts (Prod.ext (by omega) (by omega))
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [weight_degree]; exact hlt),
        mul_zero]
  intro hz
  exact hne (by rw [← hc, hz, coeff_zero])

theorem row_sum (T : Finset (ℕ × ℕ)) (M h : ℕ) (a : ℕ × ℕ → ℤ)
    (hshift : ∀ t ∈ T, shift M t ≤ h) (u : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (h+1), (row T M a i).eval (n : ℤ) * (u (n+i) : ℤ) =
    ∑ t ∈ T, a t * ((weight (M-t.1) t.2).eval (n : ℤ) * (u (n+shift M t) : ℤ)) := by
  have hm : ∀ t ∈ T, shift M t ∈ Finset.range (h+1) :=
    fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (hshift t ht))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [eval_mul, eval_C, mul_assoc, (Finset.mem_filter.mp ht).2]

end Differential

open Differential

/-- Coefficient extraction gives an integer polynomial recurrence from
any complex polynomial differential equation for the count series. -/
theorem dfinite_pRecursive {u : ℕ → ℕ} (h : DFinite u) : PRecursive u := by
  obtain ⟨T, c, hT, hc, eqn⟩ := collect h
  obtain ⟨big, _, hM⟩ := Finset.exists_max_image T Prod.fst hT
  let M := big.1
  obtain ⟨lead, hlead, hshift⟩ := Finset.exists_max_image T (shift M) hT
  let k := shift M lead
  let U := T.filter (fun t => shift M t = k)
  have hU : U.Nonempty := ⟨lead, Finset.mem_filter.mpr ⟨hlead, rfl⟩⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image U Prod.snd hU
  have hst : s ∈ T := (Finset.mem_filter.mp hs).1
  obtain ⟨a, hne, hdesc⟩ := descend T c s hst (hc s hst)
  refine ⟨k, row T M a, row_ne_zero T M a hM k s hs hne hmax, 0, ?_⟩
  intro n _
  rw [row_sum T M k a hshift]
  apply hdesc
  have H := congrArg (PowerSeries.coeff (R := ℂ) (n+M)) eqn
  rw [map_sum, map_zero] at H
  exact (Finset.sum_congr rfl fun t ht => (extract u n M t (c t) (hM t ht)).symm).trans H

end SameGame
