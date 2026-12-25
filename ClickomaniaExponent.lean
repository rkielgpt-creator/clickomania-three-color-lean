module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic
@[expose] public section

namespace ClickomaniaExponent

open Real

/-- Explicit comparison between the integer code-width logarithm and the
real logarithm. -/
theorem clog_cast_le_log (n : ℕ) (hn : 2≤n) :
    (Nat.clog 2 n : ℝ)≤Real.log n/Real.log 2+1 := by
  have hp : 0<Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hpow : 2^(Nat.clog 2 n-1)<n :=
    Nat.pow_lt_of_lt_clog (by omega)
  have hpowR : (2:ℝ)^(Nat.clog 2 n-1)<(n:ℝ) := by exact_mod_cast hpow
  have hl:=Real.log_lt_log (by positivity : 0<(2:ℝ)^(Nat.clog 2 n-1)) hpowR
  rw [Real.log_pow,Nat.cast_sub (by omega : 1≤Nat.clog 2 n),Nat.cast_one] at hl
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h := (lt_div_iff₀ hlog).mpr hl
  linarith

def envelope (n : ℕ) : ℝ := (n+1 : ℝ)*((Nat.clog 2 (n+2):ℝ)+1)

/-- The quasi-linear output factor can be absorbed in any strictly
positive exponent loss, for any polynomial decision time exponent. -/
theorem quasilinear_power_bound (c eta : ℝ) (hc : 1≤c) (he : 0<eta) :
    ∃ C>0,∀ n : ℕ,2≤n → envelope n ^ c ≤ C*(n:ℝ)^(c+eta) := by
  let delta:=eta/c
  have hd : 0<delta := div_pos he (by linarith)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  let D:ℝ := (2:ℝ)^delta/(delta*Real.log 2)+2
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨(2*D)^c,by positivity,?_⟩
  intro n hn
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hpositive : 0<(n:ℝ)+2 := by linarith
  have hl:=clog_cast_le_log (n+2) (by omega)
  push_cast at hl
  have logBound := Real.log_le_rpow_div (x:=(n:ℝ)+2) (by positivity) hd
  have hmono : ((n:ℝ)+2)^delta≤(2*(n:ℝ))^delta :=
    Real.rpow_le_rpow (by positivity) (by linarith) (le_of_lt hd)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (le_of_lt hn0)] at hmono
  have hr1 : 1≤(n:ℝ)^delta := by
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) (by linarith : (1:ℝ)≤n) (le_of_lt hd)
  have hlogD : ((Nat.clog 2 (n+2):ℕ):ℝ)+1≤D*(n:ℝ)^delta := by
    calc
      _ ≤ Real.log ((n:ℝ)+2)/Real.log 2+2 := by linarith
      _ ≤ (((n:ℝ)+2)^delta/delta)/Real.log 2+2 := by gcongr
      _ ≤ (((2:ℝ)^delta*(n:ℝ)^delta)/delta)/Real.log 2+2 := by gcongr
      _ ≤ D*(n:ℝ)^delta := by
        dsimp [D]
        rw [add_mul]
        have hr : (((2:ℝ)^delta*(n:ℝ)^delta)/delta)/Real.log 2=
            ((2:ℝ)^delta/(delta*Real.log 2))*(n:ℝ)^delta := by
          field_simp
        rw [hr]
        linarith
  have henv : envelope n≤(2*D)*(n:ℝ)^(1+delta) := by
    unfold envelope
    rw [Real.rpow_add hn0,Real.rpow_one]
    calc
      _ ≤ (2*(n:ℝ))*(D*(n:ℝ)^delta) :=
        mul_le_mul (by linarith) hlogD (by positivity) (by positivity)
      _ = _ := by ring
  have hnonneg : 0≤envelope n := by unfold envelope; positivity
  have hh := Real.rpow_le_rpow hnonneg henv (by linarith : 0≤c)
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul (le_of_lt hn0)] at hh
  have e : (1+delta)*c=c+eta := by dsimp [delta]; field_simp
  rw [e] at hh
  exact hh

end ClickomaniaExponent
