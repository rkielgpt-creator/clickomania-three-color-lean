module

public import SameGame.Differential
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Algebraic formal series satisfy polynomial differential equations

Take a nonzero relation of least degree in the series. In characteristic
zero its derivative in that variable cannot vanish at the series. Implicit
differentiation therefore expresses the derivative as a quotient of two
polynomial expressions. All further derivatives have the same property.
The simple algebraic extension of the rational function field has finite
dimension, giving a dependence which descends to polynomial coefficients.
-/

namespace SameGame
namespace Algebraic

open Polynomial
noncomputable section

private abbrev R := Polynomial ℂ
private abbrev S := PowerSeries ℂ
private abbrev D := PowerSeries.derivative (R := ℂ)

private theorem incl (p : R) : algebraMap R S p = (p : S) := by
  rw [PowerSeries.algebraMap_apply']
  change PowerSeries.map (RingHom.id ℂ) (p : S) = _
  rw [PowerSeries.map_id]
  rfl

private theorem incl_injective : Function.Injective (algebraMap R S) := by
  intro p q he
  rw [incl,incl] at he
  exact (Polynomial.coe_injective ℂ) he

/-- Differentiate the coefficients separately from the polynomial variable. -/
private theorem chain (s : S) (p : R[X]) :
    ∃ q : R[X], D (aeval s p) = aeval s q + aeval s (derivative p) * D s := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨C (derivative a), ?_⟩
    rw [aeval_C,aeval_C,incl,incl,derivative_C,map_zero,zero_mul,add_zero]
    exact PowerSeries.derivative_coe a
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩
    rw [map_add,map_add,hu,hv,derivative_add,map_add,map_add]
    ring
  | monomial n a ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*X,?_⟩
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,map_mul (aeval s) _ X,
      map_mul (aeval s) q X,map_mul (aeval s) (derivative _) X,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hq]
    ring

private theorem implicit_relation {s : S} (h : IsAlgebraic R s) :
    ∃ p : R[X], aeval s p = 0 ∧ aeval s (derivative p) ≠ 0 := by
  obtain ⟨p,hp,eq⟩ := h
  generalize len : p.natDegree = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have hn : p.natDegree ≠ 0 := by
      intro hzero
      have hc := eq_C_of_natDegree_eq_zero hzero
      rw [hc,aeval_C] at eq
      have hz := incl_injective (eq.trans (map_zero _).symm)
      exact hp (by rw [hc,hz,map_zero])
    by_cases bad : aeval s (derivative p) = 0
    · have nd : derivative p ≠ 0 :=
        fun h => hn (natDegree_eq_zero_of_derivative_eq_zero h)
      exact ih _ ((natDegree_derivative_lt hn).trans_eq len) _ nd bad rfl
    · exact ⟨p,eq,bad⟩

private def Fraction (s y : S) : Prop :=
  ∃ a b : R[X], aeval s b ≠ 0 ∧ aeval s b * y = aeval s a

private theorem first {s : S} (h : IsAlgebraic R s) : Fraction s (D s) := by
  obtain ⟨p,eq,hp⟩ := implicit_relation h
  obtain ⟨r,hr⟩ := chain s p
  refine ⟨-r, derivative p, hp,?_⟩
  rw [eq,map_zero] at hr
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_right hr.symm

private theorem Fraction.step {s y : S} (h : Fraction s y) (hs : Fraction s (D s)) :
    Fraction s (D y) := by
  obtain ⟨a,b,hb,eq⟩ := h
  obtain ⟨f,g,hg,ef⟩ := hs
  obtain ⟨p,hp⟩ := chain s a
  obtain ⟨q,hq⟩ := chain s b
  refine ⟨b * (p*g + derivative a*f) - a * (q*g + derivative b*f), g*b^2, ?_, ?_⟩
  · rw [map_mul,map_pow]
    exact mul_ne_zero hg (pow_ne_zero _ hb)
  · have ed := congrArg D eq
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,hq] at ed
    simp only [map_mul,map_add,map_sub,map_pow]
    rw [← ef,← eq]
    linear_combination aeval s g * aeval s b * ed

private theorem iterate {s : S} (h : IsAlgebraic R s) (n : ℕ) :
    Fraction s (D^[n] s) := by
  induction n with
  | zero => exact ⟨X,1, by simp,by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step (first h)

/-- A family of fractions in one algebraic element is linearly dependent
over the polynomial base ring. We use an ambient field for the divisions. -/
private theorem dependent (K E : Type) [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K E]
    [Algebra R E] [IsScalarTower R K E]
    (i : S →ₐ[R] E) (hi : Function.Injective i)
    {s : S} (h : IsAlgebraic R s) (v : ℕ → S) (hv : ∀ n, Fraction s (v n)) :
    ¬LinearIndependent R v := by
  let F := IntermediateField.adjoin K ({i s} : Set E)
  have hs : IsAlgebraic K (i s) := (h.algHom i).extendScalars (IsFractionRing.injective R K)
  haveI hf : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  have base (p : R[X]) : i (aeval s p) ∈ F := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,i.commutes,IsScalarTower.algebraMap_apply R K E]
      exact F.algebraMap_mem _
    | add p q a b =>
      rw [map_add,map_add]
      exact F.add_mem a b
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,map_mul i,aeval_X]
      exact F.mul_mem ih (IntermediateField.mem_adjoin_simple_self K _)
  have mem (n : ℕ) : i (v n) ∈ F := by
    obtain ⟨a,b,hb,eq⟩ := hv n
    have e : i (v n) = i (aeval s a) / i (aeval s b) := by
      rw [eq_div_iff (show i (aeval s b) ≠ 0 from fun h0 => hb (hi (h0.trans (map_zero i).symm))),
        ← map_mul,mul_comm,eq]
    rw [e]
    exact F.div_mem (base a) (base b)
  intro hli
  let z (n : ℕ) : F := ⟨i (v n),mem n⟩
  have h₁ : LinearIndependent R (i.toLinearMap ∘ v) :=
    hli.map' _ (LinearMap.ker_eq_bot.mpr hi)
  have h₂ : LinearIndependent K (i.toLinearMap ∘ v) :=
    (LinearIndependent.iff_fractionRing R K).mp h₁
  have h₃ : LinearIndependent K z := LinearIndependent.of_comp F.val.toLinearMap h₂
  letI : Finite ℕ := h₃.finite
  exact _root_.not_finite ℕ

private theorem dependent_iterates {s : S} (h : IsAlgebraic R s) :
    ¬LinearIndependent R (fun n : ℕ => D^[n] s) := by
  let K := FractionRing R
  let E := FractionRing S
  let i := IsScalarTower.toAlgHom R S E
  have hi : Function.Injective i := IsFractionRing.injective S E
  have hr : Function.Injective (algebraMap R E) := by
    intro p q he
    rw [IsScalarTower.algebraMap_apply R S E,IsScalarTower.algebraMap_apply R S E] at he
    exact incl_injective (hi he)
  letI : Algebra K E := (IsFractionRing.lift (K := K) hr).toAlgebra
  letI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap hr x).symm)
  exact dependent K E i hi h _ (iterate h)

/-- Normalize a finite dependence by trimming all the zero coefficients
above its greatest nonzero index. -/
private theorem normalize (v : ℕ → S) (h : ¬LinearIndependent R v) :
    ∃ (d : ℕ) (A : ℕ → R), A d ≠ 0 ∧
      ∑ r ∈ Finset.range (d+1), (A r : S) * v r = 0 := by
  classical
  obtain ⟨s,g,he,i,hi,hg⟩ := not_linearIndependent_iff.mp h
  let T := s.filter (fun r => g r ≠ 0)
  have nonempty : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hg⟩⟩
  let d := T.max' nonempty
  have hd : d ∈ T := Finset.max'_mem _ _
  have sub : T ⊆ Finset.range (d+1) :=
    fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (T.le_max' r hr))
  let A (r : ℕ) := if r ∈ T then g r else 0
  refine ⟨d,A,by simpa only [A,if_pos hd] using (Finset.mem_filter.mp hd).2,?_⟩
  calc
    _ = ∑ r ∈ T, (A r : S) * v r :=
      (Finset.sum_subset sub (fun r _ hn => by simp [A,hn])).symm
    _ = ∑ r ∈ T, g r • v r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Algebra.smul_def,incl,show A r = g r from if_pos hr]
    _ = ∑ r ∈ s, g r • v r := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hn
      have gz : g r = 0 := by
        by_contra hne
        exact hn (Finset.mem_filter.mpr ⟨hr,hne⟩)
      rw [gz,zero_smul]
    _ = 0 := he

end

/-- The algebraicity hypothesis is a nonzero polynomial relation in the
series, with complex polynomial coefficients in the formal variable. -/
theorem dfinite {u : ℕ → ℕ} (h : IsAlgebraic (Polynomial ℂ) (series u)) : DFinite u :=
  normalize _ (dependent_iterates h)

end Algebraic

theorem algebraic_pRecursive {u : ℕ → ℕ} (h : IsAlgebraic (Polynomial ℂ) (series u)) :
    PRecursive u :=
  dfinite_pRecursive (Algebraic.dfinite h)

end SameGame
