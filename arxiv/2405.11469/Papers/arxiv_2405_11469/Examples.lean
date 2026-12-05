module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionisio F. Yáñez, "Numerical integration
   rules based on B-spline bases", arXiv:2405.11469, https://arxiv.org/abs/2405.11469. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2405_11469.EulerMaclaurin

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Numerical Experiments for Composite B-Spline Quadrature Rules

Formalizes Subsections 3.1 and 3.2 of Dionisio F. Yáñez, *"Numerical integration rules based on
B-spline bases"* (`arXiv:2405.11469`), under standard Lean axioms:

1. **Subsection 3.1 (`f₁(x) = exp(x²)` on `[0, 1]`)**: certified reference integral enclosure
   `abs_integral_exampleFun1_sub_approx`, exact integer-coefficient polynomial derivative formula
   `iteratedDeriv_exampleFun1`, odd-order vanishing at `0`, uniform derivative envelope
   `abs_iteratedDeriv_exampleFun1_le`, rigorous `0.5%` relative error bands around the asymptotic
   leading error terms for `p = 1, ..., 7` (`exampleFun1_bSpline_error_band`) and Simpson
   (`exampleFun1_simpson_error_band`), monotonicity `e^{2k}_N < e^{2k+1}_N`, Simpson comparison
   `e^S_N < e^2_N < e^3_N`, and empirical numerical-order bounds `|o_N - (2 ⌊p / 2⌋ + 2)| < 0.05`.
2. **Subsection 3.2 (Runge `f₂(x) = (1 + 25 x²)^{-1}` on `[-1, 1]`)**: closed-form integral
   `integral_exampleFun2 = (2 / 5) * arctan 5`, certified series enclosure for `arctan (1 / 5)` and
   `∫_{-1}^1 f₂(x) dx`, exact rational evaluator certification across `M = 15, 25, 45, 85`
   (`exampleFun2_table_evals`), comparison at `M = 85` (`exampleFun2_simpson_lt_bSpline_at_85`), and
   Erratum 2 witnesses for the `p = 1` column (`erratum2_M15`, `erratum2_M25`, `erratum2_M45`,
   `erratum2_M85`).

## Main declarations

* `exampleFun1`, `abs_integral_exampleFun1_sub_approx`, `hermiteExpCoeff`,
  `iteratedDeriv_exampleFun1`, `iteratedDeriv_exampleFun1_odd_zero`,
  `abs_iteratedDeriv_exampleFun1_le`, `exampleFun1_bSpline_error_band`,
  `exampleFun1_simpson_error_band`, `exampleFun1_even_lt_odd`, `exampleFun1_simpson_lt_p2_lt_p3`,
  `exampleFun1_numOrder_bounds`
* `exampleFun2`, `integral_exampleFun2`, `abs_arctan_fifth_sub_approx`,
  `abs_integral_exampleFun2_sub_approx`, `exampleFun2_table_evals`,
  `exampleFun2_simpson_lt_bSpline_at_85`, `erratum2_M15`, `erratum2_M25`, `erratum2_M45`,
  `erratum2_M85`

## Source correspondence

`main.tex` (Subsections 3.1–3.2):
* Subsection 3.1 (`main.tex` lines 332–359, Table `\ref{tablaerrores}`): `exampleFun1`,
  `abs_integral_exampleFun1_sub_approx`, `exampleFun1_bSpline_error_band`,
  `exampleFun1_simpson_error_band`, `exampleFun1_even_lt_odd`, `exampleFun1_simpson_lt_p2_lt_p3`,
  `exampleFun1_numOrder_bounds`.
* Subsection 3.2 (`main.tex` lines 361–379, Table `\ref{tablaerrores2}`): `exampleFun2`,
  `integral_exampleFun2`, `abs_integral_exampleFun2_sub_approx`, `exampleFun2_table_evals`,
  `exampleFun2_simpson_lt_bSpline_at_85`, `erratum2_M15`, `erratum2_M25`, `erratum2_M45`,
  `erratum2_M85`.

## Formalization Notes

2. `main.tex` lines 363 and 370–373 (Subsection 3.2 and Table `\ref{tablaerrores2}`):
   * At `M = 15, 25, 45, 85`, `evalCount 1 N = M` requires `N = 14, 24, 44, 84`, whereas the
     `e¹_M` column (`1.8614e-03, 1.1867e-04, 3.0805e-05, 7.7038e-06`) actually lists the errors for
     `N = 10, 20, 40, 80` (`M = 11, 21, 41, 81` evaluations) instead of `N = 14, 24, 44, 84`
     (`6.0562e-05, 8.5147e-05, 2.5461e-05, 6.9876e-06`; see `erratum2_M15`–`erratum2_M85`).
   * At `M = 85`, Simpson (`2.8097e-09` at `N = 84`) has strictly smaller error than the
     `p = 1, 2, 3` B-spline rules (`6.9876e-06`, `1.2627e-08`, `1.7991e-08`; see
     `exampleFun2_simpson_lt_bSpline_at_85`), whereas the text at line 363 states that in Table
     `\ref{tablaerrores2}` the B-spline formula achieves the same order with lower error.
-/

@[expose] public section

namespace Papers.arxiv_2405_11469

open Filter Finset
open scoped BigOperators Nat Interval

/-! ### 1. Subsection 3.1: `f₁(x) = exp(x²)` on `[0, 1]` -/

/-- Test integrand `f₁(x) = exp(x^2)` on `[0, 1]`. -/
noncomputable def exampleFun1 (x : ℝ) : ℝ := Real.exp (x ^ 2)

/-- Definitional unfolding of `exampleFun1`. -/
theorem exampleFun1_def (x : ℝ) : exampleFun1 x = Real.exp (x ^ 2) := rfl

/-- Pointwise evaluation of `exampleFun1`. -/
@[simp, grind =] theorem exampleFun1_apply (x : ℝ) : exampleFun1 x = Real.exp (x ^ 2) := rfl

private def seriesExp1 : ℕ → ℚ
  | 0 => 0
  | k + 1 => seriesExp1 k + 1 / ((k ! : ℚ) * (2 * k + 1 : ℚ))

private lemma seriesExp1_eq_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℚ) / ((k ! : ℚ) * (2 * k + 1 : ℚ)) = seriesExp1 n := by
  induction n with
  | zero => simp [seriesExp1]
  | succ k ih => rw [Finset.sum_range_succ, ih, seriesExp1]

/-- High-precision enclosure `|∫_0^1 exp(x^2) dx - 1.4626517459071815| < 2e-16`. -/
theorem abs_integral_exampleFun1_sub_approx :
    |(∫ x in (0 : ℝ)..1, exampleFun1 x) - (1.4626517459071815 : ℝ)| < (2e-16 : ℝ) := by
  let n : ℕ := 19
  let P : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range n, x ^ (2 * k) / (k ! : ℝ)
  have hc1 : Continuous exampleFun1 := by rw [funext exampleFun1_def]; fun_prop
  have hc2 : Continuous P := by dsimp [P]; fun_prop
  have hP_int : ∫ x in (0 : ℝ)..1, P x = (seriesExp1 n : ℝ) := by
    have hint : ∀ k ∈ Finset.range n,
        IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * k) / (k ! : ℝ)) MeasureTheory.volume 0 1 :=
      fun k _ ↦
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ (2 * k) / (k ! : ℝ)).intervalIntegrable _ _
    simp only [P]
    rw [intervalIntegral.integral_finsetSum hint, ← seriesExp1_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_div, integral_pow, one_pow, zero_pow (by omega), sub_zero]
    push_cast; field_simp
  have hP_diff : |∫ x in (0 : ℝ)..1, (exampleFun1 x - P x)| ≤ (20 : ℝ) / ((19 ! : ℝ) * 19) := by
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |exampleFun1 x - P x| ≤ (20 : ℝ) / ((19 ! : ℝ) * 19) := fun x hx ↦ by
      have hx2 : |x ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
      have heb := Real.exp_bound hx2 (by norm_num : 0 < n)
      have hPeq : ∑ m ∈ Finset.range n, (x ^ 2) ^ m / (m ! : ℝ) = P x :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul, mul_comm 2 m]
      rw [hPeq] at heb
      refine heb.trans ?_
      have hpow : |x ^ 2| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hx2
      calc |x ^ 2| ^ n * ((n.succ : ℝ) / ((n ! : ℝ) * (n : ℝ)))
          ≤ 1 * ((n.succ : ℝ) / ((n ! : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (20 : ℝ) / ((19 ! : ℝ) * 19) := by simp only [n]; norm_num
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one ((hc1.sub hc2).abs.intervalIntegrable 0 1)
        intervalIntegrable_const hbd).trans_eq (by simp))
  have hsum_q : |seriesExp1 19 - (14626517459071815 / 10000000000000000 : ℚ)| <
      (3 / (2 * 10 ^ 16) : ℚ) := by norm_num [seriesExp1, Nat.factorial]
  have hsum_r : |(∫ x in (0 : ℝ)..1, P x) - (1.4626517459071815 : ℝ)| < (1.5e-16 : ℝ) := by
    rw [hP_int, show (1.4626517459071815 : ℝ) = ((14626517459071815 / 10000000000000000 : ℚ) : ℝ)
        by norm_num, show (1.5e-16 : ℝ) = ((3 / (2 * 10 ^ 16) : ℚ) : ℝ) by norm_num]
    exact_mod_cast hsum_q
  have htail : (20 : ℝ) / ((19 ! : ℝ) * 19) < (0.5e-16 : ℝ) := by norm_num [Nat.factorial]
  rw [show (∫ x in (0 : ℝ)..1, exampleFun1 x) - (1.4626517459071815 : ℝ) =
      (∫ x in (0 : ℝ)..1, (exampleFun1 x - P x)) +
        ((∫ x in (0 : ℝ)..1, P x) - (1.4626517459071815 : ℝ)) by
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    ring]
  linarith [(abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt (hP_diff.trans htail.le) hsum_r)]

/-- Integer coefficients of the polynomial factor of `(d/dx)^m exp(x^2)`. -/
def hermiteExpCoeff : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, 0 => hermiteExpCoeff m 1
  | m + 1, k + 1 => 2 * hermiteExpCoeff m k + ((k + 2 : ℕ) : ℤ) * hermiteExpCoeff m (k + 2)

private lemma hermiteExpCoeff_nonneg : ∀ m k : ℕ, 0 ≤ hermiteExpCoeff m k
  | 0, 0 => by simp [hermiteExpCoeff]
  | 0, _ + 1 => by simp [hermiteExpCoeff]
  | m + 1, 0 => hermiteExpCoeff_nonneg m 1
  | m + 1, k + 1 => by
    have h1 := hermiteExpCoeff_nonneg m k
    have h2 := Int.mul_nonneg (Int.natCast_nonneg (k + 2)) (hermiteExpCoeff_nonneg m (k + 2))
    simp only [hermiteExpCoeff]; linarith

private lemma hermiteExpCoeff_eq_zero_of_lt : ∀ {m k : ℕ}, m < k → hermiteExpCoeff m k = 0
  | 0, k, hk => by simp [hermiteExpCoeff, show k ≠ 0 by omega]
  | m + 1, 0, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k + 1, hk => by
    simp only [hermiteExpCoeff, hermiteExpCoeff_eq_zero_of_lt (by omega : m < k),
      hermiteExpCoeff_eq_zero_of_lt (by omega : m < k + 2), mul_zero, add_zero]

private lemma hermiteExpCoeff_parity_zero :
    ∀ m k : ℕ, (m + k) % 2 = 1 → hermiteExpCoeff m k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => by simp [hermiteExpCoeff]
  | m + 1, 0, h => hermiteExpCoeff_parity_zero m 1 (by omega)
  | m + 1, k + 1, h => by
    simp only [hermiteExpCoeff,
      hermiteExpCoeff_parity_zero m k (by omega),
      hermiteExpCoeff_parity_zero m (k + 2) (by omega), mul_zero, add_zero]

/-- Exact derivative formula `(d/dx)^m exp(x^2) = (∑_{k=0}^m c_{m,k} x^k) exp(x^2)`. -/
theorem iteratedDeriv_exampleFun1 (m : ℕ) (x : ℝ) :
    iteratedDeriv m exampleFun1 x =
      (∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * x ^ k) * Real.exp (x ^ 2) := by
  induction m generalizing x with
  | zero => simp [iteratedDeriv_zero, hermiteExpCoeff]
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m exampleFun1 = fun y ↦
        (∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * y ^ k) * Real.exp (y ^ 2)
      from funext ih]
    let Q : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * y ^ k
    let Q' : ℝ := ∑ k ∈ Finset.range (m + 1),
      (hermiteExpCoeff m k : ℝ) * ((k : ℝ) * x ^ (k - 1))
    have hQ : HasDerivAt Q Q' x := by
      convert HasDerivAt.sum fun k _ ↦
        (hasDerivAt_pow k x).const_mul (hermiteExpCoeff m k : ℝ) using 1
      ext y; simp [Q]
    have hE : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).congr_deriv (by ring)).exp
    have hQE := hQ.mul hE
    rw [show (fun y ↦ (∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * y ^ k) *
        Real.exp (y ^ 2)) = Q * (fun y ↦ Real.exp (y ^ 2)) from rfl, hQE.deriv]
    have hQ'_eq : Q' = ∑ k ∈ Finset.range (m + 1),
        ((k + 2 : ℕ) : ℝ) * (hermiteExpCoeff m (k + 2) : ℝ) * x ^ (k + 1) +
        (hermiteExpCoeff m 1 : ℝ) := by
      have hs1 : Q' = ∑ k ∈ Finset.range m,
          (hermiteExpCoeff m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * x ^ k := by
        simp only [Q', Finset.sum_range_succ']; simp [mul_assoc]
      have hs2 : ∑ k ∈ Finset.range m,
          (hermiteExpCoeff m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * x ^ k =
          ∑ k ∈ Finset.range (m + 2),
            (hermiteExpCoeff m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * x ^ k := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          hermiteExpCoeff_eq_zero_of_lt (by omega : m < m + 1),
          hermiteExpCoeff_eq_zero_of_lt (by omega : m < m + 2)]
        simp
      rw [hs1, hs2, Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, mul_one, pow_zero]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have h2xQ : 2 * x * Q x =
        ∑ k ∈ Finset.range (m + 1), 2 * (hermiteExpCoeff m k : ℝ) * x ^ (k + 1) := by
      simp only [Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    have hsum_eq : ∑ k ∈ Finset.range (m + 2), (hermiteExpCoeff (m + 1) k : ℝ) * x ^ k =
        Q' + 2 * x * Q x := by
      rw [Finset.sum_range_succ', hQ'_eq, h2xQ]
      have hadd : (∑ k ∈ Finset.range (m + 1), ((k + 2 : ℕ) : ℝ) *
            (hermiteExpCoeff m (k + 2) : ℝ) * x ^ (k + 1)) + (hermiteExpCoeff m 1 : ℝ) +
          ∑ k ∈ Finset.range (m + 1), 2 * (hermiteExpCoeff m k : ℝ) * x ^ (k + 1) =
        (∑ k ∈ Finset.range (m + 1), ((2 * hermiteExpCoeff m k +
            ((k + 2 : ℕ) : ℤ) * hermiteExpCoeff m (k + 2) : ℤ) : ℝ) * x ^ (k + 1)) +
          (hermiteExpCoeff m 1 : ℝ) := by
        rw [add_assoc, add_comm (hermiteExpCoeff m 1 : ℝ), ← add_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [hadd]; simp only [hermiteExpCoeff, pow_zero, mul_one]
    rw [hsum_eq]; ring

/-- Vanishing of odd-order derivatives of `exampleFun1` at `x = 0`. -/
theorem iteratedDeriv_exampleFun1_odd_zero {m : ℕ} (hm : Odd m) :
    iteratedDeriv m exampleFun1 0 = 0 := by
  rw [iteratedDeriv_exampleFun1, Finset.sum_range_succ',
    hermiteExpCoeff_parity_zero m 0 (by obtain ⟨k, rfl⟩ := hm; omega)]
  simp [zero_pow]

/-- Uniform derivative envelope bound for `exampleFun1` on `[-R₀, R₀]` (`0 ≤ R₀`). -/
theorem abs_iteratedDeriv_exampleFun1_le {m : ℕ} {R₀ x : ℝ} (hR₀ : 0 ≤ R₀) (hx : |x| ≤ R₀) :
    |iteratedDeriv m exampleFun1 x| ≤
      (∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * R₀ ^ k) * Real.exp (R₀ ^ 2) := by
  rw [iteratedDeriv_exampleFun1, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpoly : |∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * x ^ k| ≤
      ∑ k ∈ Finset.range (m + 1), (hermiteExpCoeff m k : ℝ) * R₀ ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hnn : (0 : ℝ) ≤ (hermiteExpCoeff m k : ℝ) := by exact_mod_cast hermiteExpCoeff_nonneg m k
    rw [abs_mul, abs_of_nonneg hnn, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) hnn
  have hexp : Real.exp (x ^ 2) ≤ Real.exp (R₀ ^ 2) :=
    Real.exp_le_exp.mpr (by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  exact mul_le_mul hpoly hexp (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (by exact_mod_cast hermiteExpCoeff_nonneg m k) (pow_nonneg hR₀ k))

private def hermiteSum1 (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => hermiteSum1 m n + hermiteExpCoeff m n

private lemma hermiteSum1_eq_sum (m n : ℕ) :
    ∑ k ∈ Finset.range n, hermiteExpCoeff m k = hermiteSum1 m n := by
  induction n with
  | zero => simp [hermiteSum1]
  | succ k ih => rw [Finset.sum_range_succ, ih, hermiteSum1]

private def hermiteSumEnv (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => hermiteSumEnv m n + (hermiteExpCoeff m n : ℚ) * (11 / 10 : ℚ) ^ n

private lemma hermiteSumEnv_eq_sum (m n : ℕ) :
    ∑ k ∈ Finset.range n, (hermiteExpCoeff m k : ℝ) * (11 / 10 : ℝ) ^ k =
      (hermiteSumEnv m n : ℝ) := by
  induction n with
  | zero => simp [hermiteSumEnv]
  | succ k ih => rw [Finset.sum_range_succ, ih, hermiteSumEnv]; push_cast; ring

private lemma exampleFun1_end_diff (m : ℕ) (hm : Odd m) :
    iteratedDeriv m exampleFun1 1 - iteratedDeriv m exampleFun1 0 =
      (hermiteSum1 m (m + 1) : ℝ) * Real.exp 1 := by
  rw [iteratedDeriv_exampleFun1_odd_zero hm, sub_zero, iteratedDeriv_exampleFun1,
    ← hermiteSum1_eq_sum]; push_cast; simp [one_pow]

private lemma exp_eleven_tenths_sq_le :
    Real.exp ((11 / 10 : ℝ) ^ 2) ≤ (3 / 2 : ℝ) * Real.exp 1 := by
  have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 21 / 100) (by norm_num : (21 / 100 : ℝ) ≤ 1)
    (by norm_num : 0 < 2)
  have hle1 : Real.exp (21 / 100 : ℝ) ≤ 3 / 2 := hb.trans (by norm_num [Nat.factorial])
  rw [show (11 / 10 : ℝ) ^ 2 = 1 + 21 / 100 by norm_num, Real.exp_add, mul_comm (3 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hle1 (Real.exp_pos 1).le

private lemma exampleFun1_bSpline_band_aux {p k₀ : ℕ} {cpQ C_emQ C_corrQ : ℚ}
    (hp : p ≤ 7) (hk0 : k₀ = p / 2 + 1)
    (hzero : ∀ j ∈ Finset.Icc 1 (k₀ - 1), bSplineEMCoeff p j = 0)
    (hcp : |bSplineEMCoeff p k₀| = (cpQ : ℝ))
    (hC_em : 2 * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
      |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * k₀ + 1) / ((2 * k₀ + 1)! : ℝ) ≤ (C_emQ : ℝ))
    (hC_corr : ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
      |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * (k₀ + 1)) ≤ (C_corrQ : ℝ))
    (hrat : (1 / (12 * (6 : ℚ) ^ (2 * k₀)) + C_emQ) *
        (hermiteSum1 (2 * k₀ + 1) (2 * k₀ + 2) : ℚ) / 6400 +
      (1 / (12 * (6 : ℚ) ^ (2 * k₀))) * (hermiteSum1 (2 * k₀ + 2) (2 * k₀ + 3) : ℚ) / 6400 +
      (4 / (((2 * (k₀ + 1))! : ℚ)) * (hermiteSumEnv (2 * k₀ + 2) (2 * k₀ + 3) * (3 / 2 : ℚ)) *
        C_corrQ) / 512000 ≤
      (1 / 200 : ℚ) * (cpQ * (hermiteSum1 (2 * k₀ - 1) (2 * k₀) : ℚ)))
    {N : ℕ} (hN : 80 ≤ N) :
    abs (quadError p exampleFun1 0 1 N -
        |bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
          |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
            iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) ≤
      (1 / 200 : ℝ) * (|bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
        |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
          iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) := by
  have hN_pos : 0 < N := by omega
  have hNR : (80 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let R : ℕ := k₀ + 1; have hR : 1 ≤ R := by omega
  let D_lead : ℝ := (hermiteSum1 (2 * k₀ - 1) (2 * k₀) : ℝ)
  let D_next : ℝ := (hermiteSum1 (2 * k₀ + 1) (2 * k₀ + 2) : ℝ)
  let D_b0 : ℝ := (hermiteSum1 (2 * k₀ + 2) (2 * k₀ + 3) : ℝ)
  let D_env : ℝ := (hermiteSumEnv (2 * k₀ + 2) (2 * k₀ + 3) : ℝ)
  have hf : ContDiff ℝ (2 * R) exampleFun1 := by unfold exampleFun1; fun_prop
  have hB0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (2 * R) exampleFun1 x| ≤
      D_b0 * Real.exp 1 := fun x hx ↦ by
    have hbd := abs_iteratedDeriv_exampleFun1_le (m := 2 * R) (R₀ := 1) (x := x) zero_le_one
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    simp only [one_pow, mul_one] at hbd
    refine hbd.trans_eq ?_
    dsimp [D_b0]
    rw [← hermiteSum1_eq_sum]; push_cast; rw [show 2 * R = 2 * k₀ + 2 by omega]
  have hB_env : ∀ y ∈ Set.Icc (0 - 2 * ((p / 2 : ℕ) : ℝ) * gridStep 0 1 N)
      (1 + 2 * ((p / 2 : ℕ) : ℝ) * gridStep 0 1 N),
      |iteratedDeriv (2 * R) exampleFun1 y| ≤ D_env * ((3 / 2 : ℝ) * Real.exp 1) := fun y hy ↦ by
    have hstep : 2 * ((p / 2 : ℕ) : ℝ) * gridStep 0 1 N ≤ 1 / 10 := by
      rw [gridStep_apply, sub_zero]
      have hp2 : ((p / 2 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : p / 2 ≤ 3)
      calc 2 * ((p / 2 : ℕ) : ℝ) * (1 / (N : ℝ)) ≤ 2 * 3 * (1 / 80) := by gcongr
        _ ≤ 1 / 10 := by norm_num
    have hyabs : |y| ≤ 11 / 10 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hbd := abs_iteratedDeriv_exampleFun1_le (m := 2 * R) (R₀ := 11 / 10) (by norm_num) hyabs
    refine hbd.trans ?_
    dsimp [D_env]
    rw [← hermiteSumEnv_eq_sum, show 2 * R + 1 = 2 * k₀ + 3 by omega]
    exact mul_le_mul_of_nonneg_left exp_eleven_tenths_sq_le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by exact_mod_cast hermiteExpCoeff_nonneg _ j) (by positivity))
  have hem := abs_compositeBSplineRule_eulerMaclaurin_sub_le (p := p) (R := R)
    zero_le_one hN_pos hR hf hB0 hB_env
  have hsum_two : ∑ k ∈ Finset.Icc 1 R, bSplineEMCoeff p k * (gridStep 0 1 N) ^ (2 * k) *
      (iteratedDeriv (2 * k - 1) exampleFun1 1 - iteratedDeriv (2 * k - 1) exampleFun1 0) =
      bSplineEMCoeff p k₀ * (gridStep 0 1 N) ^ (2 * k₀) *
        (iteratedDeriv (2 * k₀ - 1) exampleFun1 1 - iteratedDeriv (2 * k₀ - 1) exampleFun1 0) +
      bSplineEMCoeff p R * (gridStep 0 1 N) ^ (2 * R) *
        (iteratedDeriv (2 * R - 1) exampleFun1 1 - iteratedDeriv (2 * R - 1) exampleFun1 0) := by
    rw [show R = k₀ + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ k₀ + 1),
      show k₀ = (k₀ - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ k₀ - 1 + 1)]
    have hlt : ∑ j ∈ Finset.Icc 1 (k₀ - 1), bSplineEMCoeff p j * (gridStep 0 1 N) ^ (2 * j) *
        (iteratedDeriv (2 * j - 1) exampleFun1 1 -
          iteratedDeriv (2 * j - 1) exampleFun1 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, zero_mul, zero_mul]
    rw [hlt, zero_add, show k₀ - 1 + 1 = k₀ by omega]
  have hlead_eq : |bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
      |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 - iteratedDeriv (2 * k₀ - 1) exampleFun1 0| =
      |bSplineEMCoeff p k₀ * (gridStep 0 1 N) ^ (2 * k₀) *
        (iteratedDeriv (2 * k₀ - 1) exampleFun1 1 - iteratedDeriv (2 * k₀ - 1) exampleFun1 0)| := by
    rw [abs_mul, abs_mul, gridStep_apply, sub_zero, abs_of_nonneg (by positivity :
        0 ≤ (1 / (N : ℝ)) ^ (2 * k₀)),
      show -(2 * k₀ : ℤ) = -((2 * k₀ : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div, inv_pow]
  have hc_next : |bSplineEMCoeff p R| ≤ 1 / (12 * (6 : ℝ) ^ (2 * k₀)) + (C_emQ : ℝ) := by
    rw [bSplineEMCoeff_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hb := Quadrature.abs_bernoulli_even_div_factorial_le_pi hR
      rw [show 2 * R - 2 = 2 * k₀ by omega] at hb
      have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact hb.trans (by gcongr)
    · rw [abs_mul, abs_of_pos zero_lt_two]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two).trans
        ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) zero_le_two).trans hC_em)
      rw [Finset.mem_Icc] at hi
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ i)
      have hfac_abs : |((2 * R - 1)! : ℝ)| = ((2 * R - 1)! : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hi_nn, hfac_abs,
        show 2 * R - 1 = 2 * k₀ + 1 by omega]
  have hpi6 : 1 / (12 * (2 * Real.pi) ^ (2 * R - 2)) ≤ 1 / (12 * (6 : ℝ) ^ (2 * k₀)) := by
    have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [show 2 * R - 2 = 2 * k₀ by omega]; gcongr
  have hrem_bd : |(compositeBSplineRule p exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
      bSplineEMCoeff p k₀ * (gridStep 0 1 N) ^ (2 * k₀) *
        (iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
          iteratedDeriv (2 * k₀ - 1) exampleFun1 0)| ≤
      |bSplineEMCoeff p R * (gridStep 0 1 N) ^ (2 * R) *
        (iteratedDeriv (2 * R - 1) exampleFun1 1 - iteratedDeriv (2 * R - 1) exampleFun1 0)| +
      ((1 / (12 * (2 * Real.pi) ^ (2 * R - 2))) * (D_b0 * Real.exp 1) * (1 - 0) *
          (gridStep 0 1 N) ^ (2 * R) +
        (4 * (gridStep 0 1 N) ^ (2 * R + 1) / ((2 * R)! : ℝ)) *
          (D_env * ((3 / 2 : ℝ) * Real.exp 1)) *
          ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)), |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R)) := by
    rw [show (compositeBSplineRule p exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
        bSplineEMCoeff p k₀ * (gridStep 0 1 N) ^ (2 * k₀) *
          (iteratedDeriv (2 * k₀ - 1) exampleFun1 1 - iteratedDeriv (2 * k₀ - 1) exampleFun1 0) =
        ((compositeBSplineRule p exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
          (bSplineEMCoeff p k₀ * (gridStep 0 1 N) ^ (2 * k₀) *
            (iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
              iteratedDeriv (2 * k₀ - 1) exampleFun1 0) +
           bSplineEMCoeff p R * (gridStep 0 1 N) ^ (2 * R) *
            (iteratedDeriv (2 * R - 1) exampleFun1 1 -
              iteratedDeriv (2 * R - 1) exampleFun1 0))) +
          bSplineEMCoeff p R * (gridStep 0 1 N) ^ (2 * R) *
            (iteratedDeriv (2 * R - 1) exampleFun1 1 -
              iteratedDeriv (2 * R - 1) exampleFun1 0) by ring,
      ← hsum_two]
    exact (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add_right hem _))
  have hrev : abs (quadError p exampleFun1 0 1 N -
      |bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
        |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
          iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) ≤
      |(compositeBSplineRule p exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
        bSplineEMCoeff p k₀ * (gridStep 0 1 N) ^ (2 * k₀) *
          (iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
            iteratedDeriv (2 * k₀ - 1) exampleFun1 0)| := by
    have hq : quadError p exampleFun1 0 1 N =
        |compositeBSplineRule p exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x| := by
      rw [quadError_apply, abs_sub_comm]
    rw [hq, hlead_eq]; exact abs_abs_sub_abs_le_abs_sub _ _
  have hdiff_lead : |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
      iteratedDeriv (2 * k₀ - 1) exampleFun1 0| = D_lead * Real.exp 1 := by
    rw [exampleFun1_end_diff _ ⟨k₀ - 1, by omega⟩, show 2 * k₀ - 1 + 1 = 2 * k₀ by omega]
    dsimp [D_lead]
    rw [abs_mul, abs_of_pos (Real.exp_pos 1), abs_of_nonneg (by
      rw [← hermiteSum1_eq_sum]; exact_mod_cast Finset.sum_nonneg fun j _ ↦
        hermiteExpCoeff_nonneg _ j)]
  have hdiff_next : |iteratedDeriv (2 * R - 1) exampleFun1 1 -
      iteratedDeriv (2 * R - 1) exampleFun1 0| = D_next * Real.exp 1 := by
    rw [show 2 * R - 1 = 2 * k₀ + 1 by omega, exampleFun1_end_diff _ ⟨k₀, by omega⟩]
    dsimp [D_next]
    rw [abs_mul, abs_of_pos (Real.exp_pos 1), abs_of_nonneg (by
      rw [← hermiteSum1_eq_sum]; exact_mod_cast Finset.sum_nonneg fun j _ ↦
        hermiteExpCoeff_nonneg _ j)]
  have hN2 : (N : ℝ)⁻¹ ^ 2 ≤ 1 / 6400 := by
    rw [inv_pow, ← one_div ((N : ℝ) ^ 2)]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hN3 : (N : ℝ)⁻¹ ^ 3 ≤ 1 / 512000 := by
    rw [inv_pow, ← one_div ((N : ℝ) ^ 3), show (512000 : ℝ) = (80 : ℝ) ^ 3 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hNR 3)
  have hpow2R : (1 / (N : ℝ)) ^ (2 * R) = (1 / (N : ℝ)) ^ (2 * k₀) * (1 / (N : ℝ)) ^ 2 := by
    rw [show 2 * R = 2 * k₀ + 2 by omega, pow_add]
  have hpow2R1 : (1 / (N : ℝ)) ^ (2 * R + 1) = (1 / (N : ℝ)) ^ (2 * k₀) * (1 / (N : ℝ)) ^ 3 := by
    rw [show 2 * R + 1 = 2 * k₀ + 3 by omega, pow_add]
  refine hrev.trans (hrem_bd.trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (gridStep_nonneg zero_le_one N) _),
    hdiff_next, gridStep_apply, sub_zero, hpow2R, hpow2R1, hdiff_lead, hcp,
    show -(2 * k₀ : ℤ) = -((2 * k₀ : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, one_div, ← inv_pow]
  simp only [mul_one]
  have hDn_nn : 0 ≤ D_next := by
    dsimp [D_next]; rw [← hermiteSum1_eq_sum]
    exact_mod_cast Finset.sum_nonneg fun j _ ↦ hermiteExpCoeff_nonneg _ j
  have hDb_nn : 0 ≤ D_b0 := by
    dsimp [D_b0]; rw [← hermiteSum1_eq_sum]
    exact_mod_cast Finset.sum_nonneg fun j _ ↦ hermiteExpCoeff_nonneg _ j
  have hDe_nn : 0 ≤ D_env := by
    dsimp [D_env]; rw [← hermiteSumEnv_eq_sum]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by exact_mod_cast hermiteExpCoeff_nonneg _ j) (by positivity)
  have hCem_nn : 0 ≤ (C_emQ : ℝ) := le_trans (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun i hi ↦ div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg
      (by exact_mod_cast (by rw [Finset.mem_Icc] at hi; omega : (0 : ℤ) ≤ i)) _))
      (Nat.cast_nonneg _))) hC_em
  have ht1 : |bSplineEMCoeff p R| * ((N : ℝ)⁻¹ ^ (2 * k₀) * (N : ℝ)⁻¹ ^ 2) * (D_next * Real.exp 1) ≤
      ((1 / (12 * (6 : ℝ) ^ (2 * k₀)) + (C_emQ : ℝ)) * D_next / 6400) *
        ((N : ℝ)⁻¹ ^ (2 * k₀) * Real.exp 1) := by
    calc _ ≤ (1 / (12 * (6 : ℝ) ^ (2 * k₀)) + (C_emQ : ℝ)) *
            ((N : ℝ)⁻¹ ^ (2 * k₀) * (1 / 6400)) * (D_next * Real.exp 1) := by gcongr
      _ = _ := by ring
  have ht2 : 1 / (12 * (2 * Real.pi) ^ (2 * R - 2)) * (D_b0 * Real.exp 1) *
      ((N : ℝ)⁻¹ ^ (2 * k₀) * (N : ℝ)⁻¹ ^ 2) ≤
      ((1 / (12 * (6 : ℝ) ^ (2 * k₀))) * D_b0 / 6400) * ((N : ℝ)⁻¹ ^ (2 * k₀) * Real.exp 1) := by
    calc _ ≤ (1 / (12 * (6 : ℝ) ^ (2 * k₀))) * (D_b0 * Real.exp 1) *
            ((N : ℝ)⁻¹ ^ (2 * k₀) * (1 / 6400)) := by gcongr
      _ = _ := by ring
  have ht3 : 4 * ((N : ℝ)⁻¹ ^ (2 * k₀) * (N : ℝ)⁻¹ ^ 3) / ((2 * R)! : ℝ) *
      (D_env * (3 / 2 * Real.exp 1)) *
      ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)), |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R) ≤
      ((4 / (((2 * (k₀ + 1))! : ℝ)) * (D_env * (3 / 2 : ℝ)) * (C_corrQ : ℝ)) / 512000) *
        ((N : ℝ)⁻¹ ^ (2 * k₀) * Real.exp 1) := by
    have hsum_le : ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
        |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R) ≤ (C_corrQ : ℝ) := by simpa [R] using hC_corr
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
        |bIntCumSum p (-i)| * (i : ℝ) ^ (2 * R) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _)
        (pow_nonneg (by exact_mod_cast (by rw [Finset.mem_Icc] at hi; omega : (0 : ℤ) ≤ i)) _)
    have hpre : 4 * ((N : ℝ)⁻¹ ^ (2 * k₀) * (N : ℝ)⁻¹ ^ 3) / ((2 * R)! : ℝ) *
        (D_env * (3 / 2 * Real.exp 1)) ≤
        4 * ((N : ℝ)⁻¹ ^ (2 * k₀) * (1 / 512000)) / ((2 * (k₀ + 1))! : ℝ) *
          (D_env * (3 / 2 * Real.exp 1)) := by
      rw [show R = k₀ + 1 from rfl]; have := hN3; gcongr
    exact (mul_le_mul hpre hsum_le hsum_nn (by positivity)).trans_eq (by ring)
  have hrat_r : (1 / (12 * (6 : ℝ) ^ (2 * k₀)) + (C_emQ : ℝ)) * D_next / 6400 +
      (1 / (12 * (6 : ℝ) ^ (2 * k₀))) * D_b0 / 6400 +
      (4 / (((2 * (k₀ + 1))! : ℝ)) * (D_env * (3 / 2 : ℝ)) * (C_corrQ : ℝ)) / 512000 ≤
      (1 / 200 : ℝ) * ((cpQ : ℝ) * D_lead) := by
    have hq : (((1 / (12 * 6 ^ (2 * k₀)) + C_emQ) * (hermiteSum1 (2 * k₀ + 1) (2 * k₀ + 2) : ℚ) /
          6400 + 1 / (12 * 6 ^ (2 * k₀)) * (hermiteSum1 (2 * k₀ + 2) (2 * k₀ + 3) : ℚ) / 6400 +
          4 / (((2 * (k₀ + 1))! : ℕ) : ℚ) *
            (hermiteSumEnv (2 * k₀ + 2) (2 * k₀ + 3) * (3 / 2)) * C_corrQ / 512000 : ℚ) : ℝ) ≤
        (((1 / 200 : ℚ) * (cpQ * (hermiteSum1 (2 * k₀ - 1) (2 * k₀) : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hrat
    push_cast at hq; exact hq
  refine (add_le_add ht1 (add_le_add ht2 ht3)).trans ?_
  rw [← add_mul, ← add_mul, ← add_assoc]
  calc _ ≤ (1 / 200 : ℝ) * ((cpQ : ℝ) * D_lead) * ((N : ℝ)⁻¹ ^ (2 * k₀) * Real.exp 1) :=
        mul_le_mul_of_nonneg_right hrat_r (by positivity)
    _ = (1 / 200 : ℝ) * ((cpQ : ℝ) * (N : ℝ)⁻¹ ^ (2 * k₀) * (D_lead * Real.exp 1)) := by ring

/-- Certified `0.5%` relative error band around the asymptotic leading term
`|c^{EM}_{p, k₀}| N^{-2k₀} |f₁^{(2k₀-1)}(1) - f₁^{(2k₀-1)}(0)|` for `p = 1, ..., 7` and
`N ≥ 80`. -/
theorem exampleFun1_bSpline_error_band {p N : ℕ} (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (hN : 80 ≤ N) :
    let k₀ : ℕ := p / 2 + 1
    abs (quadError p exampleFun1 0 1 N -
        |bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
          |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
            iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) ≤
      (1 / 200 : ℝ) * (|bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
        |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
          iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) := by
  have htab := bSplineEMCoeff_table
  rcases bIntCumSum_table_deg1_to_3 with ⟨_, h21, h22, h31, h32⟩
  rcases bIntCumSum_table_deg4 with ⟨_, h41, h42, h43, h44⟩
  rcases bIntCumSum_table_deg5 with ⟨_, h51, h52, h53, h54⟩
  rcases bIntCumSum_table_deg6 with ⟨_, h61, h62, h63, h64, h65, h66⟩
  rcases bIntCumSum_table_deg7 with ⟨_, h71, h72, h73, h74, h75, h76⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine exampleFun1_bSpline_band_aux (p := 1) (k₀ := 1) (cpQ := 1 / 12) (C_emQ := 0)
      (C_corrQ := 0) (by omega) rfl (fun j hj ↦ by simp at hj) (by rw [htab.1]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((1 / 2 : ℕ) : ℤ)) = ∅ by decide]; simp)
      (by rw [show Finset.Icc 1 (2 * ((1 / 2 : ℕ) : ℤ)) = ∅ by decide]; simp)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN
  · refine exampleFun1_bSpline_band_aux (p := 2) (k₀ := 2) (cpQ := 59 / 2880) (C_emQ := 1 / 128)
      (C_corrQ := 1 / 4) (by omega) rfl
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j = 1 by omega, htab.2.1.1])
      (by rw [htab.2.1.2]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((2 / 2 : ℕ) : ℤ)) = {1, 2} by decide, Finset.sum_pair
          (by decide)]; simp only [Int.reduceNeg, h21, h22]; norm_num [Nat.factorial])
      (by rw [show Finset.Icc 1 (2 * ((2 / 2 : ℕ) : ℤ)) = {1, 2} by decide, Finset.sum_pair
          (by decide)]; simp only [Int.reduceNeg, h21, h22]; norm_num)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN
  · refine exampleFun1_bSpline_band_aux (p := 3) (k₀ := 2) (cpQ := 7 / 240) (C_emQ := 1 / 80)
      (C_corrQ := 1 / 2) (by omega) rfl
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j = 1 by omega, htab.2.2.1.1])
      (by rw [htab.2.2.1.2]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((3 / 2 : ℕ) : ℤ)) = {1, 2} by decide, Finset.sum_pair
          (by decide)]; simp only [Int.reduceNeg, h31, h32]; norm_num [Nat.factorial])
      (by rw [show Finset.Icc 1 (2 * ((3 / 2 : ℕ) : ℤ)) = {1, 2} by decide, Finset.sum_pair
          (by decide)]; simp only [Int.reduceNeg, h31, h32]; norm_num)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN
  · refine exampleFun1_bSpline_band_aux (p := 4) (k₀ := 3) (cpQ := 3943 / 483840)
      (C_emQ := 1 / 300) (C_corrQ := 25) (by omega) rfl
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact htab.2.2.2.1.1
        · exact htab.2.2.2.1.2.1)
      (by rw [htab.2.2.2.1.2.2]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((4 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h41, h42, h43, h44]; norm_num [Nat.factorial])
      (by rw [show Finset.Icc 1 (2 * ((4 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h41, h42, h43, h44]; norm_num)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN
  · refine exampleFun1_bSpline_band_aux (p := 5) (k₀ := 3) (cpQ := 139 / 12096) (C_emQ := 1 / 100)
      (C_corrQ := 70) (by omega) rfl
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact htab.2.2.2.2.1.1
        · exact htab.2.2.2.2.1.2.1)
      (by rw [htab.2.2.2.2.1.2.2]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((5 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h51, h52, h53, h54]; norm_num [Nat.factorial])
      (by rw [show Finset.Icc 1 (2 * ((5 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h51, h52, h53, h54]; norm_num)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN
  · refine exampleFun1_bSpline_band_aux (p := 6) (k₀ := 4) (cpQ := 806741 / 232243200)
      (C_emQ := 1 / 300) (C_corrQ := 2000) (by omega) rfl
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
        · exact htab.2.2.2.2.2.1.1
        · exact htab.2.2.2.2.2.1.2.1
        · exact htab.2.2.2.2.2.1.2.2.1)
      (by rw [htab.2.2.2.2.2.1.2.2.2]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((6 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4, 5, 6} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert
          (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h61, h62, h63, h64, h65, h66]; norm_num [Nat.factorial])
      (by rw [show Finset.Icc 1 (2 * ((6 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4, 5, 6} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert
          (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h61, h62, h63, h64, h65, h66]; norm_num)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN
  · refine exampleFun1_bSpline_band_aux (p := 7) (k₀ := 4) (cpQ := 2473 / 518400)
      (C_emQ := 1 / 200) (C_corrQ := 3000) (by omega) rfl
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
        · exact htab.2.2.2.2.2.2.1
        · exact htab.2.2.2.2.2.2.2.1
        · exact htab.2.2.2.2.2.2.2.2.1)
      (by rw [htab.2.2.2.2.2.2.2.2.2]; norm_num)
      (by rw [show Finset.Icc 1 (2 * ((7 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4, 5, 6} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert
          (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h71, h72, h73, h74, h75, h76]; norm_num [Nat.factorial])
      (by rw [show Finset.Icc 1 (2 * ((7 / 2 : ℕ) : ℤ)) = {1, 2, 3, 4, 5, 6} by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert
          (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [Int.reduceNeg, h71, h72, h73, h74, h75, h76]; norm_num)
      (by norm_num [hermiteSum1, hermiteSumEnv, hermiteExpCoeff, Nat.factorial]) hN

/-- Certified `0.5%` relative error band around `(1 / 180) N^{-4} |f₁'''(1) - f₁'''(0)|` for
composite Simpson's rule (`80 ≤ N`, `Even N`). -/
theorem exampleFun1_simpson_error_band {N : ℕ} (hN : 80 ≤ N) (hNeven : Even N) :
    abs (simpsonError exampleFun1 0 1 N -
        (1 / 180 : ℝ) * (N : ℝ) ^ (-4 : ℤ) *
          |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0|) ≤
      (1 / 200 : ℝ) * ((1 / 180 : ℝ) * (N : ℝ) ^ (-4 : ℤ) *
        |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0|) := by
  have hN_pos : 0 < N := by omega
  have hNR : (80 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hf : ContDiff ℝ (2 * 3) exampleFun1 := by unfold exampleFun1; fun_prop
  have hB0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 6 exampleFun1 x| ≤
      (hermiteSum1 6 7 : ℝ) * Real.exp 1 := fun x hx ↦ by
    have hbd := abs_iteratedDeriv_exampleFun1_le (m := 6) (R₀ := 1) (x := x) zero_le_one
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    simp only [one_pow, mul_one] at hbd
    refine hbd.trans_eq ?_
    rw [← hermiteSum1_eq_sum]; push_cast; rfl
  have hem := abs_simpsonRule_eulerMaclaurin_sub_le (R := 3) zero_le_one hN_pos hNeven
    (by omega) hf hB0
  have hb4 : _root_.bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  have hsum23 : ∑ k ∈ Finset.Icc 2 3, ((4 - (2 : ℝ) ^ (2 * k)) / 3) *
      ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * (gridStep 0 1 N) ^ (2 * k) *
      (iteratedDeriv (2 * k - 1) exampleFun1 1 - iteratedDeriv (2 * k - 1) exampleFun1 0) =
      (1 / 180 : ℝ) * (gridStep 0 1 N) ^ 4 *
        (iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0) +
      ((4 - (2 : ℝ) ^ 6) / 3) * ((_root_.bernoulli 6 : ℝ) / ((6 ! : ℝ))) * (gridStep 0 1 N) ^ 6 *
        (iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0) := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide), hb4]
    norm_num [Nat.factorial]
  have hd3 : |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0| =
      (hermiteSum1 3 4 : ℝ) * Real.exp 1 := by
    rw [exampleFun1_end_diff 3 (by decide), abs_mul, abs_of_pos (Real.exp_pos 1),
      abs_of_nonneg (by norm_num [hermiteSum1, hermiteExpCoeff])]
  have hd3_nn : 0 ≤ iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0 := by
    rw [exampleFun1_end_diff 3 (by decide)]
    have : (0 : ℝ) ≤ (hermiteSum1 3 4 : ℝ) := by norm_num [hermiteSum1, hermiteExpCoeff]
    exact mul_nonneg this (Real.exp_pos 1).le
  have hrev : abs (simpsonError exampleFun1 0 1 N -
      (1 / 180 : ℝ) * (N : ℝ) ^ (-4 : ℤ) *
        |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0|) ≤
      |(simpsonRule exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
        (1 / 180 : ℝ) * (gridStep 0 1 N) ^ 4 *
          (iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0)| := by
    have hl : (1 / 180 : ℝ) * (N : ℝ) ^ (-4 : ℤ) *
        |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0| =
        |(1 / 180 : ℝ) * (gridStep 0 1 N) ^ 4 *
          (iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0)| := by
      have hc1 : |(1 / 180 : ℝ)| = 1 / 180 := abs_of_pos (by norm_num)
      have hc2 : |(gridStep 0 1 N) ^ 4| = (gridStep 0 1 N) ^ 4 :=
        abs_of_nonneg (pow_nonneg (gridStep_nonneg zero_le_one N) 4)
      have hc3 : |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0| =
          iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0 := abs_of_nonneg hd3_nn
      rw [abs_mul, abs_mul, hc1, hc2, hc3, gridStep_apply, sub_zero,
        show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have hsim : simpsonError exampleFun1 0 1 N =
        |simpsonRule exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x| := by
      rw [simpsonError_apply, abs_sub_comm]
    rw [hsim, hl]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hrem_bd : |(simpsonRule exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
      (1 / 180 : ℝ) * (gridStep 0 1 N) ^ 4 *
        (iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0)| ≤
      |((4 - (2 : ℝ) ^ 6) / 3) * ((_root_.bernoulli 6 : ℝ) / ((6 ! : ℝ))) * (gridStep 0 1 N) ^ 6 *
        (iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0)| +
      ((4 + (2 : ℝ) ^ 6) / 3) * (1 / (12 * (2 * Real.pi) ^ 4)) *
        ((hermiteSum1 6 7 : ℝ) * Real.exp 1) * (1 - 0) ^ 7 / (N : ℝ) ^ 6 := by
    rw [show (simpsonRule exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
        (1 / 180 : ℝ) * (gridStep 0 1 N) ^ 4 *
          (iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0) =
        ((simpsonRule exampleFun1 0 1 N - ∫ x in (0 : ℝ)..1, exampleFun1 x) -
          ((1 / 180 : ℝ) * (gridStep 0 1 N) ^ 4 *
            (iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0) +
           ((4 - (2 : ℝ) ^ 6) / 3) * ((_root_.bernoulli 6 : ℝ) / ((6 ! : ℝ))) *
            (gridStep 0 1 N) ^ 6 *
            (iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0))) +
          ((4 - (2 : ℝ) ^ 6) / 3) * ((_root_.bernoulli 6 : ℝ) / ((6 ! : ℝ))) *
            (gridStep 0 1 N) ^ 6 *
            (iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0) by ring,
      ← hsum23]
    exact (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add_right hem _))
  have hb6 : |_root_.bernoulli 6 / (6 ! : ℝ)| ≤ 1 / (12 * (6 : ℝ) ^ 4) := by
    have hb := Quadrature.abs_bernoulli_even_div_factorial_le_pi (by norm_num : 1 ≤ 3)
    have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [show 2 * 3 - 2 = 4 by rfl] at hb
    refine hb.trans ?_
    have hpow : (6 : ℝ) ^ 4 ≤ (2 * Real.pi) ^ 4 := pow_le_pow_left₀ (by norm_num) h6 4
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12 * 6 ^ 4) (by linarith)
  have hd5 : |iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0| =
      (hermiteSum1 5 6 : ℝ) * Real.exp 1 := by
    rw [exampleFun1_end_diff 5 (by decide), abs_mul, abs_of_pos (Real.exp_pos 1),
      abs_of_nonneg (by norm_num [hermiteSum1, hermiteExpCoeff])]
  have hN2 : (N : ℝ)⁻¹ ^ 2 ≤ 1 / 6400 := by
    rw [inv_pow, ← one_div ((N : ℝ) ^ 2)]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hpi6 : 1 / (12 * (2 * Real.pi) ^ 4) ≤ 1 / (12 * (6 : ℝ) ^ 4) := by
    have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow : (6 : ℝ) ^ 4 ≤ (2 * Real.pi) ^ 4 := pow_le_pow_left₀ (by norm_num) h6 4
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12 * 6 ^ 4) (by linarith)
  have hval3 : (hermiteSum1 3 4 : ℝ) = 20 := by
    rw [show hermiteSum1 3 4 = 20 by decide]; norm_cast
  have hval5 : (hermiteSum1 5 6 : ℝ) = 312 := by
    rw [show hermiteSum1 5 6 = 312 by decide]; norm_cast
  have hval6 : (hermiteSum1 6 7 : ℝ) = 1384 := by
    rw [show hermiteSum1 6 7 = 1384 by decide]; norm_cast
  refine hrev.trans (hrem_bd.trans ?_)
  rw [gridStep_apply]
  simp only [sub_zero, one_div, one_pow, mul_one]
  rw [show ((4 - (2 : ℝ) ^ 6) / 3) * ((_root_.bernoulli 6 : ℝ) / (6 ! : ℝ)) * (N : ℝ)⁻¹ ^ 6 *
        (iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0) =
      (((4 - (2 : ℝ) ^ 6) / 3) * (_root_.bernoulli 6 / (6 ! : ℝ))) *
        ((N : ℝ)⁻¹ ^ 4 * (N : ℝ)⁻¹ ^ 2) *
        (iteratedDeriv 5 exampleFun1 1 - iteratedDeriv 5 exampleFun1 0) by ring,
    abs_mul, abs_mul, abs_mul, hd5, hd3, hval3, hval5, hval6,
    show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹ ^ 4 * (N : ℝ)⁻¹ ^ 2),
    abs_of_neg (by norm_num : (4 - (2 : ℝ) ^ 6) / 3 < 0)]
  have hprod : 20 * (1 / (12 * (6 : ℝ) ^ 4)) * ((N : ℝ)⁻¹ ^ 4 * (N : ℝ)⁻¹ ^ 2) *
      ((312 : ℝ) * Real.exp 1) +
      ((4 + (2 : ℝ) ^ 6) / 3) * (1 / (12 * (2 * Real.pi) ^ 4)) * ((1384 : ℝ) * Real.exp 1) /
        (N : ℝ) ^ 6 ≤
      (1 / 200 : ℝ) * ((1 / 180 : ℝ) * (N : ℝ)⁻¹ ^ 4 * ((20 : ℝ) * Real.exp 1)) := by
    rw [show ∀ a : ℝ, a / (N : ℝ) ^ 6 = a * ((N : ℝ)⁻¹ ^ 4 * (N : ℝ)⁻¹ ^ 2) by intro a; ring]
    calc _ ≤ 20 * (1 / (12 * (6 : ℝ) ^ 4)) * ((N : ℝ)⁻¹ ^ 4 * (1 / 6400)) *
            ((312 : ℝ) * Real.exp 1) +
          ((4 + (2 : ℝ) ^ 6) / 3) * (1 / (12 * (6 : ℝ) ^ 4)) * ((1384 : ℝ) * Real.exp 1) *
            ((N : ℝ)⁻¹ ^ 4 * (1 / 6400)) := by gcongr
      _ ≤ (1 / 200 : ℝ) * ((1 / 180 : ℝ) * (N : ℝ)⁻¹ ^ 4 * ((20 : ℝ) * Real.exp 1)) := by
          have hexp : 0 < Real.exp 1 := Real.exp_pos 1
          nlinarith [mul_pos hexp (pow_pos (inv_pos.mpr (by linarith : (0 : ℝ) < N)) 4)]
  simp only [one_div] at hprod
  have h20_neg : -((4 - (2 : ℝ) ^ 6) / 3) = 20 := by norm_num
  rw [h20_neg]
  calc _ ≤ 20 * (12 * (6 : ℝ) ^ 4)⁻¹ * ((N : ℝ)⁻¹ ^ 4 * (N : ℝ)⁻¹ ^ 2) *
          ((312 : ℝ) * Real.exp 1) + _ := by
        have hb6' := hb6; rw [one_div] at hb6'
        gcongr
    _ ≤ _ := hprod

private lemma exampleFun1_cmp_aux {p q N : ℕ} (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (hq : q ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) (hk : p / 2 + 1 = q / 2 + 1) (hN : 80 ≤ N)
    (hc : (201 / 200 : ℝ) * |bSplineEMCoeff p (p / 2 + 1)| <
      (199 / 200 : ℝ) * |bSplineEMCoeff q (q / 2 + 1)|) :
    quadError p exampleFun1 0 1 N < quadError q exampleFun1 0 1 N := by
  let k₀ : ℕ := p / 2 + 1
  have hp_lt : p ≤ 7 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
  have hb1 := abs_le.mp (exampleFun1_bSpline_error_band hp hN)
  have hb2 := abs_le.mp (exampleFun1_bSpline_error_band hq hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpos_d : 0 < |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 -
      iteratedDeriv (2 * k₀ - 1) exampleFun1 0| := by
    rw [exampleFun1_end_diff _ ⟨p / 2, by omega⟩, abs_mul, abs_of_pos (Real.exp_pos 1)]
    refine mul_pos ?_ (Real.exp_pos 1)
    have hge_z : (1 : ℤ) ≤ hermiteSum1 (2 * k₀ - 1) (2 * k₀ - 1 + 1) := by
      rcases (by omega : p / 2 = 0 ∨ p / 2 = 1 ∨ p / 2 = 2 ∨ p / 2 = 3) with
        h | h | h | h <;> rw [show k₀ = p / 2 + 1 from rfl, h] <;> decide
    have hge_r : (1 : ℝ) ≤ (hermiteSum1 (2 * k₀ - 1)
        (2 * k₀ - 1 + 1) : ℝ) := by exact_mod_cast hge_z
    exact lt_of_lt_of_le (by norm_num) (le_trans hge_r (le_abs_self _))
  have hpow_pos : 0 < (N : ℝ) ^ (-(2 * k₀ : ℤ)) := zpow_pos hNpos _
  change _ ≤ _ ∧ _ at hb1 hb2
  rw [← hk] at hb2 hc
  have hstrict : (201 / 200 : ℝ) * (|bSplineEMCoeff p k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
      |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 - iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) <
      (199 / 200 : ℝ) * (|bSplineEMCoeff q k₀| * (N : ℝ) ^ (-(2 * k₀ : ℤ)) *
        |iteratedDeriv (2 * k₀ - 1) exampleFun1 1 - iteratedDeriv (2 * k₀ - 1) exampleFun1 0|) :=
    by nlinarith [mul_pos hpow_pos hpos_d]
  linarith [hb1.2, hb2.1]

/-- Even-degree error beats odd-degree error at the same order for `p ∈ {2, 4, 6}` and
`N ≥ 80`: `e^{2k}_N < e^{2k+1}_N`. -/
theorem exampleFun1_even_lt_odd {p N : ℕ} (hp : p ∈ ({2, 4, 6} : Finset ℕ)) (hN : 80 ≤ N) :
    quadError p exampleFun1 0 1 N < quadError (p + 1) exampleFun1 0 1 N := by
  have htab := bSplineEMCoeff_table
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · refine exampleFun1_cmp_aux (by decide) (by decide) rfl hN ?_
    rw [show 2 / 2 + 1 = 2 by rfl, htab.2.1.2, htab.2.2.1.2]; norm_num
  · refine exampleFun1_cmp_aux (by decide) (by decide) rfl hN ?_
    rw [show 4 / 2 + 1 = 3 by rfl, htab.2.2.2.1.2.2, htab.2.2.2.2.1.2.2]; norm_num
  · refine exampleFun1_cmp_aux (by decide) (by decide) rfl hN ?_
    rw [show 6 / 2 + 1 = 4 by rfl, htab.2.2.2.2.2.1.2.2.2, htab.2.2.2.2.2.2.2.2.2]; norm_num

/-- Comparison with Simpson's rule on `exp(x^2)` for even `N ≥ 80`:
`e^S_N < e^2_N < e^3_N`. -/
theorem exampleFun1_simpson_lt_p2_lt_p3 {N : ℕ} (hN : 80 ≤ N) (hNeven : Even N) :
    simpsonError exampleFun1 0 1 N < quadError 2 exampleFun1 0 1 N ∧
      quadError 2 exampleFun1 0 1 N < quadError 3 exampleFun1 0 1 N := by
  refine ⟨?_, exampleFun1_even_lt_odd (by decide) hN⟩
  have htab := bSplineEMCoeff_table
  have hbS := abs_le.mp (exampleFun1_simpson_error_band hN hNeven)
  have hb2 := abs_le.mp (exampleFun1_bSpline_error_band (p := 2) (by decide) hN)
  have hd3 : 0 < |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0| := by
    rw [exampleFun1_end_diff 3 (by decide), abs_mul, abs_of_pos (Real.exp_pos 1)]
    have : (hermiteSum1 3 4 : ℝ) = 20 := by exact_mod_cast (by decide : hermiteSum1 3 4 = 20)
    rw [this]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp4 : 0 < (N : ℝ) ^ (-4 : ℤ) := zpow_pos hNpos _
  rw [show (2 / 2 + 1 : ℕ) = 2 by rfl, show 2 * 2 - 1 = 3 by rfl,
    show -(2 * ((2 : ℕ) : ℤ)) = -4 by rfl, htab.2.1.2] at hb2
  have hstrict : (201 / 200 : ℝ) * ((1 / 180 : ℝ) * (N : ℝ) ^ (-4 : ℤ) *
      |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0|) <
      (199 / 200 : ℝ) * (|-59 / 2880| * (N : ℝ) ^ (-4 : ℤ) *
        |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0|) := by
    have hnum : (201 / 200 : ℝ) * (1 / 180) < (199 / 200 : ℝ) * |-59 / 2880| := by norm_num
    nlinarith [mul_pos hp4 hd3]
  linarith [hbS.2, hb2.1]

private lemma numOrder_band_aux {e : ℕ → ℝ} {C : ℝ} {d : ℕ} {N : ℕ}
    (hC : 0 < C) (hN : 0 < N)
    (he1 : |e N - C * (N : ℝ) ^ (-(d : ℤ))| ≤ (1 / 200 : ℝ) * (C * (N : ℝ) ^ (-(d : ℤ))))
    (he2 : |e (2 * N) - C * ((2 * N : ℕ) : ℝ) ^ (-(d : ℤ))| ≤
      (1 / 200 : ℝ) * (C * ((2 * N : ℕ) : ℝ) ^ (-(d : ℤ)))) :
    |numOrder e N - (d : ℝ)| < (1 / 20 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 := abs_le.mp he1; have h2 := abs_le.mp he2
  have hp1 : 0 < C * (N : ℝ) ^ (-(d : ℤ)) := mul_pos hC (zpow_pos hNpos _)
  have hpow_rel : (N : ℝ) ^ (-(d : ℤ)) / ((2 * N : ℕ) : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ d := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    field_simp [hNpos.ne']
  have he2_pos : 0 < e (2 * N) := by
    have : 0 < C * ((2 * N : ℕ) : ℝ) ^ (-(d : ℤ)) := mul_pos hC (zpow_pos (by positivity) _)
    linarith [h2.1]
  have h2N_ne : (((2 * N : ℕ) : ℝ) ^ (-(d : ℤ))) ≠ 0 := (zpow_pos (by positivity) _).ne'
  have hratio_lo : (199 / 201 : ℝ) * (2 : ℝ) ^ d ≤ e N / e (2 * N) := by
    rw [le_div_iff₀ he2_pos]
    calc (199 / 201 : ℝ) * (2 : ℝ) ^ d * e (2 * N)
        ≤ (199 / 201 : ℝ) * (2 : ℝ) ^ d *
            ((201 / 200 : ℝ) * (C * ((2 * N : ℕ) : ℝ) ^ (-(d : ℤ)))) := by gcongr; linarith [h2.2]
      _ = (199 / 200 : ℝ) * (C * (N : ℝ) ^ (-(d : ℤ))) := by rw [← hpow_rel]; field_simp [h2N_ne]
      _ ≤ e N := by linarith [h1.1]
  have hratio_hi : e N / e (2 * N) ≤ (201 / 199 : ℝ) * (2 : ℝ) ^ d := by
    rw [div_le_iff₀ he2_pos]
    calc e N ≤ (201 / 200 : ℝ) * (C * (N : ℝ) ^ (-(d : ℤ))) := by linarith [h1.2]
      _ = (201 / 199 : ℝ) * (2 : ℝ) ^ d *
            ((199 / 200 : ℝ) * (C * ((2 * N : ℕ) : ℝ) ^ (-(d : ℤ)))) := by
          rw [← hpow_rel]; field_simp [h2N_ne]
      _ ≤ (201 / 199 : ℝ) * (2 : ℝ) ^ d * e (2 * N) := by gcongr; linarith [h2.1]
  have hlog_lo : Real.logb 2 ((199 / 201 : ℝ) * (2 : ℝ) ^ d) ≤ numOrder e N := by
    rw [numOrder_apply]; exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio_lo
  have hlog_hi : numOrder e N ≤ Real.logb 2 ((201 / 199 : ℝ) * (2 : ℝ) ^ d) := by
    rw [numOrder_apply]
    exact Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le (by positivity) hratio_lo) hratio_hi
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lo hlog_hi
  have h20_lo : (-1 : ℝ) / 20 < Real.logb 2 (199 / 201 : ℝ) := by
    have hl := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < (199 / 201 : ℝ) ^ (20 : ℕ))
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, Real.logb_rpow (by norm_num)
      (by norm_num), Real.logb_pow] at hl
    linarith
  have h20_hi : Real.logb 2 (201 / 199 : ℝ) < (1 / 20 : ℝ) := by
    have hl := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity)
      (by norm_num : (201 / 199 : ℝ) ^ (20 : ℕ) < (2 : ℝ))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl; linarith
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Empirical numerical-order convergence bounds on `exp(x^2)` for `N ≥ 80`:
`o_N^p` stays within `0.05` of `2 ⌊p/2⌋ + 2` (`p = 1..7`) and `o_N^S` stays within `0.05`
of `4` (for even `N`). -/
theorem exampleFun1_numOrder_bounds :
    (∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ N : ℕ, 80 ≤ N →
      |numOrder (quadError p exampleFun1 0 1) N - (2 * (p / 2 + 1) : ℕ)| < (1 / 20 : ℝ)) ∧
    (∀ N : ℕ, 80 ≤ N → Even N →
      |numOrder (simpsonError exampleFun1 0 1) N - 4| < (1 / 20 : ℝ)) := by
  have htab := bSplineEMCoeff_table
  constructor
  · intro p hp N hN
    have hb1 := exampleFun1_bSpline_error_band hp hN
    have hb2 := exampleFun1_bSpline_error_band hp (by omega : 80 ≤ 2 * N)
    dsimp only at hb1 hb2
    have hCpos : 0 < |bSplineEMCoeff p (p / 2 + 1)| *
        |iteratedDeriv (2 * (p / 2 + 1) - 1) exampleFun1 1 -
          iteratedDeriv (2 * (p / 2 + 1) - 1) exampleFun1 0| := by
      refine mul_pos ?_ ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show 1 / 2 + 1 = 1 by rfl, htab.1]; norm_num
        · rw [show 2 / 2 + 1 = 2 by rfl, htab.2.1.2]; norm_num
        · rw [show 3 / 2 + 1 = 2 by rfl, htab.2.2.1.2]; norm_num
        · rw [show 4 / 2 + 1 = 3 by rfl, htab.2.2.2.1.2.2]; norm_num
        · rw [show 5 / 2 + 1 = 3 by rfl, htab.2.2.2.2.1.2.2]; norm_num
        · rw [show 6 / 2 + 1 = 4 by rfl, htab.2.2.2.2.2.1.2.2.2]; norm_num
        · rw [show 7 / 2 + 1 = 4 by rfl, htab.2.2.2.2.2.2.2.2.2]; norm_num
      · rw [exampleFun1_end_diff _ ⟨p / 2, by omega⟩, abs_mul, abs_of_pos (Real.exp_pos 1)]
        refine mul_pos ?_ (Real.exp_pos 1)
        have hge_z : (1 : ℤ) ≤ hermiteSum1 (2 * (p / 2 + 1) - 1) (2 * (p / 2 + 1) - 1 + 1) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact lt_of_lt_of_le (by norm_num) (le_trans (by exact_mod_cast hge_z : (1 : ℝ) ≤ _)
          (le_abs_self _))
    have hre1 : ∀ M : ℕ, |bSplineEMCoeff p (p / 2 + 1)| * (M : ℝ) ^ (-(2 * ((p / 2 + 1 : ℕ) : ℤ))) *
        |iteratedDeriv (2 * (p / 2 + 1) - 1) exampleFun1 1 -
          iteratedDeriv (2 * (p / 2 + 1) - 1) exampleFun1 0| =
        (|bSplineEMCoeff p (p / 2 + 1)| * |iteratedDeriv (2 * (p / 2 + 1) - 1) exampleFun1 1 -
            iteratedDeriv (2 * (p / 2 + 1) - 1) exampleFun1 0|) *
          (M : ℝ) ^ (-((2 * (p / 2 + 1) : ℕ) : ℤ)) := fun M ↦ by
      rw [show -(2 * ((p / 2 + 1 : ℕ) : ℤ)) = -((2 * (p / 2 + 1) : ℕ) : ℤ) by push_cast; ring]
      ring
    rw [hre1 N] at hb1; rw [hre1 (2 * N)] at hb2; exact numOrder_band_aux hCpos (by omega) hb1 hb2
  · intro N hN hNeven
    have hb1 := exampleFun1_simpson_error_band hN hNeven
    have hb2 := exampleFun1_simpson_error_band (by omega : 80 ≤ 2 * N) ⟨N, by ring⟩
    have hCpos : 0 < (1 / 180 : ℝ) *
        |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0| := by
      rw [exampleFun1_end_diff 3 (by decide), abs_mul, abs_of_pos (Real.exp_pos 1)]
      have : (hermiteSum1 3 4 : ℝ) = 20 := by exact_mod_cast (by decide : hermiteSum1 3 4 = 20)
      rw [this]; positivity
    have hre1 : ∀ M : ℕ, (1 / 180 : ℝ) * (M : ℝ) ^ (-4 : ℤ) *
        |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0| =
        ((1 / 180 : ℝ) * |iteratedDeriv 3 exampleFun1 1 - iteratedDeriv 3 exampleFun1 0|) *
          (M : ℝ) ^ (-((4 : ℕ) : ℤ)) := fun M ↦ by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl]; ring1
    rw [hre1 N] at hb1; rw [hre1 (2 * N)] at hb2
    exact_mod_cast numOrder_band_aux hCpos (by omega) hb1 hb2

/-! ### 2. Subsection 3.2: Runge Function on `[-1, 1]` and Erratum 2 -/

/-- Test Runge integrand `f₂(x) = (1 + 25 x^2)^{-1}` on `[-1, 1]`. -/
noncomputable def exampleFun2 (x : ℝ) : ℝ := 1 / (1 + 25 * x ^ 2)

/-- Definitional unfolding of `exampleFun2`. -/
theorem exampleFun2_def (x : ℝ) : exampleFun2 x = 1 / (1 + 25 * x ^ 2) := rfl

/-- Pointwise evaluation of `exampleFun2`. -/
@[simp, grind =] theorem exampleFun2_apply (x : ℝ) :
    exampleFun2 x = 1 / (1 + 25 * x ^ 2) := rfl

/-- Exact closed-form integral `∫_{-1}^1 (1 + 25 x^2)^{-1} dx = (2 / 5) arctan 5`. -/
theorem integral_exampleFun2 :
    ∫ x in (-1 : ℝ)..1, exampleFun2 x = (2 / 5 : ℝ) * Real.arctan 5 := by
  have heq : exampleFun2 = fun x : ℝ ↦ (1 + (5 * x) ^ 2)⁻¹ := by
    ext x; rw [exampleFun2_apply, one_div]; congr 1; ring
  rw [heq]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
    (a := -1) (b := 1) (by norm_num : (5 : ℝ) ≠ 0)
  simp only [smul_eq_mul] at hcomp
  rw [show (5 : ℝ) * -1 = -5 by norm_num, show (5 : ℝ) * 1 = 5 by norm_num] at hcomp
  have hinv := integral_inv_one_add_sq (a := (-5 : ℝ)) (b := 5)
  rw [hinv, Real.arctan_neg] at hcomp
  rw [hcomp]; ring

private def seriesArctanFifth : ℕ → ℚ
  | 0 => 0
  | k + 1 => seriesArctanFifth k + ((-1 : ℚ) ^ k) * ((1 / 5 : ℚ) ^ (2 * k + 1)) / (2 * k + 1 : ℚ)

private lemma seriesArctanFifth_eq_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k) * ((1 / 5 : ℝ) ^ (2 * k + 1)) / (2 * k + 1 : ℝ) =
      (seriesArctanFifth n : ℝ) := by
  induction n with
  | zero => simp [seriesArctanFifth]
  | succ k ih => rw [Finset.sum_range_succ, ih, seriesArctanFifth]; push_cast; ring

/-- Certified enclosure `|arctan (1 / 5) - 0.19739555984988076| < 1e-13`. -/
theorem abs_arctan_fifth_sub_approx :
    |Real.arctan (1 / 5) - (0.19739555984988076 : ℝ)| < (1e-13 : ℝ) := by
  let n : ℕ := 9
  let P : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k)
  have hc1 : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun t ↦ by positivity)
  have hc2 : Continuous P := by dsimp [P]; fun_prop
  have harc : Real.arctan (1 / 5) = ∫ t in (0 : ℝ)..(1 / 5), (1 + t ^ 2)⁻¹ := by
    have h := integral_inv_one_add_sq (a := (0 : ℝ)) (b := 1 / 5)
    simp only [Real.arctan_zero, sub_zero] at h
    exact h.symm
  have hP_int : ∫ t in (0 : ℝ)..(1 / 5), P t = (seriesArctanFifth n : ℝ) := by
    have hint : ∀ k ∈ Finset.range n,
        IntervalIntegrable (fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ (2 * k))
          MeasureTheory.volume 0 (1 / 5) := fun k _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ (2 * k)).intervalIntegrable _ _
    simp only [P]
    rw [intervalIntegral.integral_finsetSum hint, ← seriesArctanFifth_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    push_cast; field_simp
  have hrem_id : ∀ t : ℝ, (1 + t ^ 2)⁻¹ - P t = (-1 : ℝ) ^ n * t ^ (2 * n) / (1 + t ^ 2) := by
    intro t
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hpos]
    have hgeom : (1 + t ^ 2) * P t = 1 - (-t ^ 2) ^ n := by
      have hg := mul_geom_sum (-t ^ 2) n
      have heq : P t = ∑ k ∈ Finset.range n, (-t ^ 2) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show (-t ^ 2) ^ k = ((-1 : ℝ) * t ^ 2) ^ k by ring, mul_pow, pow_mul]
      rw [heq]; linarith
    have hsub : ((1 + t ^ 2)⁻¹ - P t) * (1 + t ^ 2) = (-t ^ 2) ^ n := by
      rw [sub_mul, inv_mul_cancel₀ hpos, mul_comm (P t), hgeom]; ring
    rw [hsub, neg_pow, pow_mul]
  have hrem_bd : |∫ t in (0 : ℝ)..(1 / 5), ((1 + t ^ 2)⁻¹ - P t)| ≤
      (1 / 5 : ℝ) ^ 19 / 19 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    have hmono : ∫ t in (0 : ℝ)..(1 / 5), |(1 + t ^ 2)⁻¹ - P t| ≤
        ∫ t in (0 : ℝ)..(1 / 5), t ^ 18 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hc1.sub hc2).abs.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 18).intervalIntegrable _ _) fun t ht ↦ ?_
      rw [hrem_id, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : 0 < 1 + t ^ 2), abs_pow,
        abs_of_nonneg ht.1, show 2 * n = 18 by rfl]
      exact div_le_self (by positivity) (by linarith [sq_nonneg t])
    refine hmono.trans_eq ?_
    rw [integral_pow, zero_pow (by norm_num), sub_zero]
    norm_num
  have hq : |seriesArctanFifth 9 - (19739555984988076 / 100000000000000000 : ℚ)| <
      (1 / 10 ^ 13 : ℚ) / 2 := by norm_num [seriesArctanFifth]
  have hr : |(∫ t in (0 : ℝ)..(1 / 5), P t) - (0.19739555984988076 : ℝ)| <
      (1e-13 : ℝ) / 2 := by
    rw [hP_int, show (0.19739555984988076 : ℝ) =
        ((19739555984988076 / 100000000000000000 : ℚ) : ℝ) by norm_num,
      show (1e-13 : ℝ) / 2 = ((1 / 10 ^ 13 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq
  have htail : (1 / 5 : ℝ) ^ 19 / 19 < (1e-13 : ℝ) / 2 := by norm_num
  rw [harc, show (∫ t in (0 : ℝ)..(1 / 5), (1 + t ^ 2)⁻¹) - (0.19739555984988076 : ℝ) =
      (∫ t in (0 : ℝ)..(1 / 5), ((1 + t ^ 2)⁻¹ - P t)) +
        ((∫ t in (0 : ℝ)..(1 / 5), P t) - (0.19739555984988076 : ℝ)) by
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    ring]
  linarith [(abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt (hrem_bd.trans htail.le) hr)]

/-- Certified enclosure `|∫_{-1}^1 (1 + 25 x^2)^{-1} dx - 0.5493603067780064| < 1e-12`. -/
theorem abs_integral_exampleFun2_sub_approx :
    |(∫ x in (-1 : ℝ)..1, exampleFun2 x) - (0.5493603067780064 : ℝ)| < (1e-12 : ℝ) := by
  have h5 : Real.arctan 5 = Real.pi / 2 - Real.arctan (1 / 5) := by
    have h := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 5)
    simpa [one_div] using h
  rw [integral_exampleFun2, h5]
  have ha := abs_lt.mp abs_arctan_fifth_sub_approx
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  rw [abs_sub_lt_iff]; constructor <;> linarith

private def sumIcoN (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 1 => sumIcoN g k + g k

private lemma sumIcoN_eq_sum (g : ℕ → ℕ) (N : ℕ) :
    ∑ i ∈ Finset.Ico 1 N, (g i : ℝ) = (sumIcoN g N : ℝ) := by
  induction N with
  | zero => simp [sumIcoN]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [sumIcoN]
    · have hstep : sumIcoN g (k + 1) = sumIcoN g k + g k := by
        rcases k with _ | k
        · omega
        · rfl
      rw [Finset.sum_Ico_succ_top hk, ih, hstep]
      push_cast; ring

private def natScale : ℕ := 10 ^ 14

private def natFun2 (N : ℕ) (i : ℤ) : ℕ :=
  (natScale * N ^ 2) / (N ^ 2 + 25 * Int.natAbs (2 * i - N) ^ 2)

private def natFun2N (N i : ℕ) : ℕ :=
  (natScale * N ^ 2) / (N ^ 2 + 25 * (if 2 * i ≤ N then N - 2 * i else 2 * i - N) ^ 2)

private lemma natFun2_eq_natFun2N (N i : ℕ) : natFun2 N (i : ℤ) = natFun2N N i := by
  simp only [natFun2, natFun2N]
  congr 2; split_ifs <;> congr 2 <;> omega

private lemma natFun2_approx {N : ℕ} (hN : 0 < N) (i : ℤ) :
    0 ≤ exampleFun2 (gridNode (-1) 1 N i) - (natFun2 N i : ℝ) / natScale ∧
      exampleFun2 (gridNode (-1) 1 N i) - (natFun2 N i : ℝ) / natScale < 1 / natScale := by
  let D : ℕ := N ^ 2 + 25 * Int.natAbs (2 * i - N) ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hK_pos : (0 : ℝ) < (natScale : ℝ) := by norm_num [natScale]
  have hex : exampleFun2 (gridNode (-1) 1 N i) = (N ^ 2 : ℝ) / (D : ℝ) := by
    rw [exampleFun2_apply, gridNode_apply, gridStep_apply]
    have hsq : ((Int.natAbs (2 * i - N) : ℝ) ^ 2) = (2 * (i : ℝ) - N) ^ 2 := by
      rw [← Int.cast_natCast (Int.natAbs (2 * i - N)), ← Int.cast_pow, Int.natAbs_sq]
      push_cast; ring
    have hD_eq : (D : ℝ) = (N : ℝ) ^ 2 + 25 * (2 * (i : ℝ) - (N : ℝ)) ^ 2 := by
      dsimp [D]; push_cast; rw [hsq]
    rw [hD_eq]
    have hD0 : (N : ℝ) ^ 2 + 25 * (2 * (i : ℝ) - (N : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp [hN0, hD0]; ring
  have hdiv := Nat.div_add_mod (natScale * N ^ 2) D
  have hmod : natScale * N ^ 2 % D < D := Nat.mod_lt _ hD_pos
  have hex2 : exampleFun2 (gridNode (-1) 1 N i) - (natFun2 N i : ℝ) / natScale =
      ((natScale * N ^ 2 % D : ℕ) : ℝ) / ((D : ℝ) * natScale) := by
    rw [hex]
    have hdiv_r : (D : ℝ) * (natFun2 N i : ℝ) + ((natScale * N ^ 2 % D : ℕ) : ℝ) =
        (natScale : ℝ) * (N : ℝ) ^ 2 := by
      change (D : ℝ) * ((natScale * N ^ 2 / D : ℕ) : ℝ) + _ = _
      exact_mod_cast hdiv
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hK_ne : (natScale : ℝ) ≠ 0 := hK_pos.ne'
    field_simp [hD_ne, hK_ne]; linarith
  rw [hex2]
  refine ⟨by positivity, ?_⟩
  have hmod_r : ((natScale * N ^ 2 % D : ℕ) : ℝ) < (D : ℝ) := by exact_mod_cast hmod
  rw [div_lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr hD_pos) hK_pos) hK_pos]
  nlinarith

private def natTrapSumN (N : ℕ) : ℕ :=
  natFun2N N 0 + natFun2N N N + 2 * sumIcoN (fun i ↦ natFun2N N i) N

private def natSimpSumN (N : ℕ) : ℕ :=
  natFun2N N 0 + natFun2N N N +
    2 * sumIcoN (fun i ↦ natFun2N N (2 * i)) (N / 2) +
    4 * sumIcoN (fun i ↦ natFun2N N (2 * i - 1)) (N / 2 + 1)

private def qFun2Node (N : ℕ) (i : ℤ) : ℚ :=
  (N : ℚ) ^ 2 / ((N : ℚ) ^ 2 + 25 * (2 * (i : ℚ) - (N : ℚ)) ^ 2)

private def qCumSum : ℕ → ℤ → ℚ
  | 2, -1 => -7 / 192
  | 2, -2 => -1 / 384
  | 3, -1 => -1 / 36
  | 3, -2 => -1 / 144
  | _, _ => 0

private def qCorr2 (p N : ℕ) : ℚ :=
  if p = 1 then 0
  else (2 / N) *
    (qCumSum p (-1) * (qFun2Node N (-1) - qFun2Node N 1 +
      qFun2Node N (N + 1) - qFun2Node N (N - 1)) +
     qCumSum p (-2) * (qFun2Node N (-2) - qFun2Node N 2 +
      qFun2Node N (N + 2) - qFun2Node N (N - 2)))

private lemma qFun2Node_cast {N : ℕ} (hN : 0 < N) (i : ℤ) :
    (qFun2Node N i : ℝ) = exampleFun2 (gridNode (-1) 1 N i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [qFun2Node, exampleFun2_apply, gridNode_apply, gridStep_apply]
  push_cast
  have hd : (N : ℝ) ^ 2 + 25 * (2 * (i : ℝ) - (N : ℝ)) ^ 2 ≠ 0 := by positivity
  field_simp [hN0, hd]; ring

private lemma trapezoidRule_approx {N : ℕ} (hN : 0 < N) :
    |trapezoidRule exampleFun2 (-1) 1 N -
        ((natTrapSumN N : ℚ) / ((N : ℚ) * natScale) : ℚ)| ≤
      2 / (natScale : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hK0 : (natScale : ℝ) ≠ 0 := by norm_num [natScale]
  have hsum : (sumIcoN (fun i ↦ natFun2N N i) N : ℝ) =
      ∑ i ∈ Finset.Ico 1 N, (natFun2 N (i : ℤ) : ℝ) := by
    rw [← sumIcoN_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [natFun2_eq_natFun2N]
  have hdiff : trapezoidRule exampleFun2 (-1) 1 N -
        ((natTrapSumN N : ℚ) / ((N : ℚ) * natScale) : ℚ) =
      (1 / (N : ℝ)) * ((exampleFun2 (gridNode (-1) 1 N 0) - (natFun2 N 0 : ℝ) / natScale) +
        (exampleFun2 (gridNode (-1) 1 N N) - (natFun2 N N : ℝ) / natScale) +
        2 * ∑ i ∈ Finset.Ico 1 N, (exampleFun2 (gridNode (-1) 1 N i) -
          (natFun2 N i : ℝ) / natScale)) := by
    have hsplit : ∑ i ∈ Finset.Ico 1 N, (exampleFun2 (gridNode (-1) 1 N i) -
          (natFun2 N i : ℝ) / natScale) =
        (∑ i ∈ Finset.Ico 1 N, exampleFun2 (gridNode (-1) 1 N i)) -
          (∑ i ∈ Finset.Ico 1 N, (natFun2 N i : ℝ)) / natScale := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [trapezoidRule_eq_formula _ _ _ hN, gridStep_apply, natTrapSumN]
    push_cast; rw [hsum, hsplit]
    simp only [← natFun2_eq_natFun2N, Nat.cast_zero]; field_simp [hN0, hK0]; ring1
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ))]
  have hbd : ∀ j : ℤ, |exampleFun2 (gridNode (-1) 1 N j) - (natFun2 N j : ℝ) / natScale| ≤
      1 / (natScale : ℝ) := fun j ↦ by
    have hj := natFun2_approx hN j; rw [abs_of_nonneg hj.1]; exact hj.2.le
  have hsum_bd : |∑ i ∈ Finset.Ico 1 N, (exampleFun2 (gridNode (-1) 1 N i) -
      (natFun2 N i : ℝ) / natScale)| ≤ ((N - 1 : ℕ) : ℝ) * (1 / (natScale : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hbd _).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have htri : |(exampleFun2 (gridNode (-1) 1 N 0) - (natFun2 N 0 : ℝ) / natScale) +
      (exampleFun2 (gridNode (-1) 1 N N) - (natFun2 N N : ℝ) / natScale) +
      2 * ∑ i ∈ Finset.Ico 1 N, (exampleFun2 (gridNode (-1) 1 N i) -
        (natFun2 N i : ℝ) / natScale)| ≤
      1 / (natScale : ℝ) + 1 / (natScale : ℝ) + 2 * (((N - 1 : ℕ) : ℝ) * (1 / (natScale : ℝ))) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hbd 0) (hbd N))) ?_)
    rw [abs_mul, abs_of_pos zero_lt_two]; exact mul_le_mul_of_nonneg_left hsum_bd zero_le_two
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; field_simp [hN0, hK0]; ring

private lemma compositeBSplineRule_approx {p N : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 3) (hN : 0 < N) :
    |compositeBSplineRule p exampleFun2 (-1) 1 N -
        (((natTrapSumN N : ℚ) / ((N : ℚ) * natScale) + qCorr2 p N : ℚ) : ℝ)| ≤
      2 / (natScale : ℝ) := by
  have hcorr_eq : compositeBSplineRule p exampleFun2 (-1) 1 N -
      trapezoidRule exampleFun2 (-1) 1 N = (qCorr2 p N : ℝ) := by
    rcases hp with rfl | rfl | rfl
    · rw [compositeBSplineRule_p1_eq_trapezoidRule, qCorr2]; simp
    · rw [compositeBSplineRule_p2_eq, qCorr2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      push_cast; simp only [qCumSum, qFun2Node_cast hN, gridStep_apply]; ring
    · rw [compositeBSplineRule_p3_eq, qCorr2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      push_cast; simp only [qCumSum, qFun2Node_cast hN, gridStep_apply]; ring
  rw [Rat.cast_add, show compositeBSplineRule p exampleFun2 (-1) 1 N -
      (((natTrapSumN N : ℚ) / ((N : ℚ) * natScale) : ℚ) + (qCorr2 p N : ℝ)) =
      (trapezoidRule exampleFun2 (-1) 1 N -
        ((natTrapSumN N : ℚ) / ((N : ℚ) * natScale) : ℚ)) +
        ((compositeBSplineRule p exampleFun2 (-1) 1 N - trapezoidRule exampleFun2 (-1) 1 N) -
          (qCorr2 p N : ℝ)) by ring, hcorr_eq, sub_self, add_zero]
  exact trapezoidRule_approx hN

private lemma simpsonRule_approx {N : ℕ} (hN : 0 < N) (hNeven : Even N) :
    |simpsonRule exampleFun2 (-1) 1 N -
        (((2 * (natSimpSumN N : ℚ)) / (3 * (N : ℚ) * natScale) : ℚ) : ℝ)| ≤
      2 / (natScale : ℝ) := by
  rcases hNeven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK0 : (natScale : ℝ) ≠ 0 := by norm_num [natScale]
  have h1 : (sumIcoN (fun i ↦ natFun2N (m + m) (2 * i)) m : ℝ) =
      ∑ i ∈ Finset.Icc 1 (m - 1), (natFun2 (m + m) (2 * (i : ℤ)) : ℝ) := by
    rw [← sumIcoN_eq_sum, show Finset.Ico 1 m = Finset.Icc 1 (m - 1) by ext k; simp; omega]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← natFun2_eq_natFun2N]; congr 2
  have h2 : (sumIcoN (fun i ↦ natFun2N (m + m) (2 * i - 1)) (m + 1) : ℝ) =
      ∑ i ∈ Finset.Icc 1 m, (natFun2 (m + m) (2 * (i : ℤ) - 1) : ℝ) := by
    rw [← sumIcoN_eq_sum, show Finset.Ico 1 (m + 1) = Finset.Icc 1 m by ext k; simp]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; rw [← natFun2_eq_natFun2N]; congr 2; omega
  have hi_eq : ∑ i ∈ Finset.Icc 1 m, exampleFun2 (gridNode (-1) 1 (m + m) ((2 * i - 1 : ℕ) : ℤ)) =
      ∑ i ∈ Finset.Icc 1 m, exampleFun2 (gridNode (-1) 1 (m + m) (2 * (i : ℤ) - 1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi; congr 2; omega
  have hsub : simpsonRule exampleFun2 (-1) 1 (m + m) -
        (((2 * (natSimpSumN (m + m) : ℚ)) / (3 * ((m + m : ℕ) : ℚ) * natScale) : ℚ) : ℝ) =
      (2 / (3 * ((m : ℝ) + m))) *
        ((exampleFun2 (gridNode (-1) 1 (m + m) 0) - (natFun2 (m + m) 0 : ℝ) / natScale) +
          (exampleFun2 (gridNode (-1) 1 (m + m) (m + m : ℕ)) -
            (natFun2 (m + m) (m + m : ℕ) : ℝ) / natScale) +
          2 * ∑ i ∈ Finset.Icc 1 (m - 1), (exampleFun2 (gridNode (-1) 1 (m + m) (2 * (i : ℤ))) -
            (natFun2 (m + m) (2 * (i : ℤ)) : ℝ) / natScale) +
          4 * ∑ i ∈ Finset.Icc 1 m, (exampleFun2 (gridNode (-1) 1 (m + m) (2 * (i : ℤ) - 1)) -
            (natFun2 (m + m) (2 * (i : ℤ) - 1) : ℝ) / natScale)) := by
    have hsplit : ∀ (S : Finset ℕ) (g : ℕ → ℤ),
        ∑ i ∈ S, (exampleFun2 (gridNode (-1) 1 (m + m) (g i)) -
            (natFun2 (m + m) (g i) : ℝ) / natScale) =
          (∑ i ∈ S, exampleFun2 (gridNode (-1) 1 (m + m) (g i))) -
            (∑ i ∈ S, (natFun2 (m + m) (g i) : ℝ)) / natScale := fun S g ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [simpsonRule_apply, natSimpSumN, hdiv, gridStep_apply]
    push_cast; rw [h1, h2, hi_eq, hsplit, hsplit]
    simp only [← natFun2_eq_natFun2N, Nat.cast_zero, Nat.cast_add]; field_simp [hm0, hK0]; ring1
  rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 / (3 * ((m : ℝ) + m)))]
  have hbd : ∀ j : ℤ,
      |exampleFun2 (gridNode (-1) 1 (m + m) j) - (natFun2 (m + m) j : ℝ) / natScale| ≤
      1 / (natScale : ℝ) := fun j ↦ by
    have hj := natFun2_approx hN j; rw [abs_of_nonneg hj.1]; exact hj.2.le
  have hsum_bd : ∀ (S : Finset ℕ) (g : ℕ → ℤ),
      |∑ i ∈ S, (exampleFun2 (gridNode (-1) 1 (m + m) (g i)) -
        (natFun2 (m + m) (g i) : ℝ) / natScale)| ≤ (S.card : ℝ) * (1 / (natScale : ℝ)) :=
    fun S g ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ hbd _).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hs1 := hsum_bd (Finset.Icc 1 (m - 1)) (fun i ↦ 2 * (i : ℤ))
  have hs2 := hsum_bd (Finset.Icc 1 m) (fun i ↦ 2 * (i : ℤ) - 1)
  have hc1 : ((Finset.Icc 1 (m - 1)).card : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; congr 2; omega
  have hc2 : ((Finset.Icc 1 m).card : ℝ) = (m : ℝ) := by rw [Nat.card_Icc]; congr 2
  rw [hc1] at hs1; rw [hc2] at hs2
  have htri : |(exampleFun2 (gridNode (-1) 1 (m + m) 0) - (natFun2 (m + m) 0 : ℝ) / natScale) +
      (exampleFun2 (gridNode (-1) 1 (m + m) (m + m : ℕ)) -
        (natFun2 (m + m) (m + m : ℕ) : ℝ) / natScale) +
      2 * ∑ i ∈ Finset.Icc 1 (m - 1), (exampleFun2 (gridNode (-1) 1 (m + m) (2 * (i : ℤ))) -
        (natFun2 (m + m) (2 * (i : ℤ)) : ℝ) / natScale) +
      4 * ∑ i ∈ Finset.Icc 1 m, (exampleFun2 (gridNode (-1) 1 (m + m) (2 * (i : ℤ) - 1)) -
        (natFun2 (m + m) (2 * (i : ℤ) - 1) : ℝ) / natScale)| ≤
      1 / (natScale : ℝ) + 1 / (natScale : ℝ) +
        2 * (((m - 1 : ℕ) : ℝ) * (1 / (natScale : ℝ))) + 4 * ((m : ℝ) * (1 / (natScale : ℝ))) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hbd 0) (hbd _))) ?_)) ?_)
    · rw [abs_mul, abs_of_pos zero_lt_two]; exact mul_le_mul_of_nonneg_left hs1 zero_le_two
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hs2 (by norm_num)
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
  rw [Nat.cast_sub hm, Nat.cast_one]; field_simp [hm0, hK0]; ring

private lemma exampleFun2_qband {q target tol : ℚ} {Q : ℝ}
    (hQ : |Q - (q : ℝ)| ≤ 2 / (natScale : ℝ))
    (hcheck : abs (|5493603067780064 / 10000000000000000 - q| - target) + 2 / 10 ^ 12 < tol) :
    abs (|(∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q| - (target : ℝ)) < (tol : ℝ) := by
  let refQ : ℚ := 5493603067780064 / 10000000000000000
  have href : (0.5493603067780064 : ℝ) = (refQ : ℝ) := by norm_num [refQ]
  have hI : |(∫ x in (-1 : ℝ)..1, exampleFun2 x) - (refQ : ℝ)| < (1e-12 : ℝ) := by
    have h0 := abs_integral_exampleFun2_sub_approx; rw [href] at h0; exact h0
  have hdiff : |((∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q) - ((refQ : ℝ) - (q : ℝ))| <
      (2e-12 : ℝ) := by
    rw [show ((∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q) - ((refQ : ℝ) - (q : ℝ)) =
        ((∫ x in (-1 : ℝ)..1, exampleFun2 x) - (refQ : ℝ)) - (Q - (q : ℝ)) by ring]
    have hK : (2 / (natScale : ℝ)) = (2e-14 : ℝ) := by norm_num [natScale]
    rw [hK] at hQ; exact (abs_sub _ _).trans_lt (by linarith)
  have h1 : abs (|(∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q| - |(refQ : ℝ) - (q : ℝ)|) <
      (2e-12 : ℝ) := (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hdiff
  have h2 : abs (|(refQ : ℝ) - (q : ℝ)| - (target : ℝ)) < (tol : ℝ) - 2e-12 := by
    have hq : ((abs (|refQ - q| - target) + 2 / 10 ^ 12 : ℚ) : ℝ) < (tol : ℝ) := by
      exact_mod_cast hcheck
    push_cast [Rat.cast_abs] at hq
    have h2c : ((2 : ℝ) / 10 ^ 12) = (2e-12 : ℝ) := by norm_num
    linarith
  calc abs (|(∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q| - (target : ℝ))
      = abs ((|(∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q| - |(refQ : ℝ) - (q : ℝ)|) +
          (|(refQ : ℝ) - (q : ℝ)| - (target : ℝ))) := by ring_nf
    _ ≤ abs (|(∫ x in (-1 : ℝ)..1, exampleFun2 x) - Q| - |(refQ : ℝ) - (q : ℝ)|) +
          abs (|(refQ : ℝ) - (q : ℝ)| - (target : ℝ)) := abs_add_le _ _
    _ < 2e-12 + ((tol : ℝ) - 2e-12) := add_lt_add h1 h2
    _ = (tol : ℝ) := by ring

private lemma exampleFun2_bs_band {p N trapVal : ℕ} {target tol : ℚ} {targetR tolR : ℝ}
    (hp : p = 1 ∨ p = 2 ∨ p = 3) (hN : 0 < N) (htrap : natTrapSumN N = trapVal)
    (htgt : (target : ℝ) = targetR := by norm_num)
    (htol : (tol : ℝ) = tolR := by norm_num)
    (hchk : abs (|5493603067780064 / 10000000000000000 -
        ((trapVal : ℚ) / ((N : ℚ) * natScale) + qCorr2 p N)| - target) + 2 / 10 ^ 12 < tol) :
    |quadError p exampleFun2 (-1) 1 N - targetR| < tolR := by
  rw [← htgt, ← htol]
  have hQ := compositeBSplineRule_approx hp hN; rw [htrap] at hQ; exact exampleFun2_qband hQ hchk

private lemma exampleFun2_simp_band {N simpVal : ℕ} {target tol : ℚ} {targetR tolR : ℝ}
    (hN : 0 < N) (hNeven : Even N) (hsimp : natSimpSumN N = simpVal)
    (htgt : (target : ℝ) = targetR := by norm_num)
    (htol : (tol : ℝ) = tolR := by norm_num)
    (hchk : abs (|5493603067780064 / 10000000000000000 -
        (2 * (simpVal : ℚ)) / (3 * (N : ℚ) * natScale)| - target) + 2 / 10 ^ 12 < tol) :
    |simpsonError exampleFun2 (-1) 1 N - targetR| < tolR := by
  rw [← htgt, ← htol]
  have hQ := simpsonRule_approx hN hNeven; rw [hsimp] at hQ; exact exampleFun2_qband hQ hchk

/-- Evaluation counts and certified error enclosures on the Runge function `exampleFun2` across
`M = 15, 25, 45, 85` for `p = 1, 2, 3` and Simpson's rule. -/
theorem exampleFun2_table_evals :
    (evalCount 1 14 = 15 ∧ evalCount 2 10 = 15 ∧ evalCount 3 10 = 15 ∧
     evalCount 1 24 = 25 ∧ evalCount 2 20 = 25 ∧ evalCount 3 20 = 25 ∧
     evalCount 1 44 = 45 ∧ evalCount 2 40 = 45 ∧ evalCount 3 40 = 45 ∧
     evalCount 1 84 = 85 ∧ evalCount 2 80 = 85 ∧ evalCount 3 80 = 85) ∧
    (|quadError 2 exampleFun2 (-1) 1 10 - 2.408445e-3| < 1e-8 ∧
     |quadError 3 exampleFun2 (-1) 1 10 - 2.436929e-3| < 1e-8 ∧
     |simpsonError exampleFun2 (-1) 1 14 - 5.339287e-3| < 1e-8 ∧
     |quadError 2 exampleFun2 (-1) 1 20 - 7.690314e-6| < 1e-10 ∧
     |quadError 3 exampleFun2 (-1) 1 20 - 9.147654e-6| < 1e-10 ∧
     |simpsonError exampleFun2 (-1) 1 24 - 2.226896e-4| < 1e-8 ∧
     |quadError 2 exampleFun2 (-1) 1 40 - 2.029717e-7| < 1e-11 ∧
     |quadError 3 exampleFun2 (-1) 1 40 - 2.898071e-7| < 1e-11 ∧
     |simpsonError exampleFun2 (-1) 1 44 - 4.528867e-7| < 1e-11 ∧
     |quadError 2 exampleFun2 (-1) 1 80 - 1.262735e-8| < 1e-11 ∧
     |quadError 3 exampleFun2 (-1) 1 80 - 1.799087e-8| < 1e-11 ∧
     |simpsonError exampleFun2 (-1) 1 84 - 2.809698e-9| < 1e-11) := by
  refine ⟨by norm_num [evalCount_apply], ?_⟩
  have ht10 : natTrapSumN 10 = 551221719457010 := by decide
  have ht20 : natTrapSumN 20 = 1098483264984074 := by decide
  have ht40 : natTrapSumN 40 = 2197318007637386 := by decide
  have ht80 : natTrapSumN 80 = 4394820823978986 := by decide
  have hs14 : natSimpSumN 14 = 1164869147350346 := by decide
  have hs24 : natSimpSumN 24 = 1976895421917950 := by decide
  have hs44 : natSimpSumN 44 = 3625775035682782 := by decide
  have hs84 : natSimpSumN 84 = 6921939830000546 := by decide
  exact ⟨
    exampleFun2_bs_band (Or.inr (Or.inl rfl)) (by norm_num) ht10 (target := 2408445 / 10 ^ 9)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_bs_band (Or.inr (Or.inr rfl)) (by norm_num) ht10 (target := 2436929 / 10 ^ 9)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_simp_band (by norm_num) ⟨7, rfl⟩ hs14 (target := 5339287 / 10 ^ 9)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [natScale]),
    exampleFun2_bs_band (Or.inr (Or.inl rfl)) (by norm_num) ht20 (target := 7690314 / 10 ^ 12)
      (tol := 1 / 10 ^ 10) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_bs_band (Or.inr (Or.inr rfl)) (by norm_num) ht20 (target := 9147654 / 10 ^ 12)
      (tol := 1 / 10 ^ 10) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_simp_band (by norm_num) ⟨12, rfl⟩ hs24 (target := 2226896 / 10 ^ 10)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [natScale]),
    exampleFun2_bs_band (Or.inr (Or.inl rfl)) (by norm_num) ht40 (target := 2029717 / 10 ^ 13)
      (tol := 1 / 10 ^ 11) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_bs_band (Or.inr (Or.inr rfl)) (by norm_num) ht40 (target := 2898071 / 10 ^ 13)
      (tol := 1 / 10 ^ 11) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_simp_band (by norm_num) ⟨22, rfl⟩ hs44 (target := 4528867 / 10 ^ 13)
      (tol := 1 / 10 ^ 11) (hchk := by norm_num [natScale]),
    exampleFun2_bs_band (Or.inr (Or.inl rfl)) (by norm_num) ht80 (target := 1262735 / 10 ^ 14)
      (tol := 1 / 10 ^ 11) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_bs_band (Or.inr (Or.inr rfl)) (by norm_num) ht80 (target := 1799087 / 10 ^ 14)
      (tol := 1 / 10 ^ 11) (hchk := by norm_num [qCorr2, qFun2Node, qCumSum, natScale]),
    exampleFun2_simp_band (by norm_num) ⟨42, rfl⟩ hs84 (target := 2809698 / 10 ^ 15)
      (tol := 1 / 10 ^ 11) (hchk := by norm_num [natScale])⟩

/-- Comparison at `M = 85` evaluations on the Runge function `exampleFun2`:
Simpson (`N = 84`) achieves strictly lower error than `p = 2` (`N = 80`), `p = 3` (`N = 80`),
and `p = 1` (`N = 84`). -/
theorem exampleFun2_simpson_lt_bSpline_at_85 :
    simpsonError exampleFun2 (-1) 1 84 < quadError 2 exampleFun2 (-1) 1 80 ∧
      quadError 2 exampleFun2 (-1) 1 80 < quadError 3 exampleFun2 (-1) 1 80 ∧
      quadError 3 exampleFun2 (-1) 1 80 < quadError 1 exampleFun2 (-1) 1 84 := by
  have ht84 : natTrapSumN 84 = 4614567880858682 := by decide
  have h1 := exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht84 (target := 6987628 / 10 ^ 12)
    (tol := 1 / 10 ^ 10) (targetR := ((6987628 / 10 ^ 12 : ℚ) : ℝ))
    (tolR := ((1 / 10 ^ 10 : ℚ) : ℝ)) (hchk := by norm_num [qCorr2, natScale])
  have ht := exampleFun2_table_evals.2
  have hS := abs_lt.mp ht.2.2.2.2.2.2.2.2.2.2.2
  have h2 := abs_lt.mp ht.2.2.2.2.2.2.2.2.2.1
  have h3 := abs_lt.mp ht.2.2.2.2.2.2.2.2.2.2.1
  have h1' := abs_lt.mp h1
  have hc1 : (2.809698e-9 : ℝ) + 1e-11 < 1.262735e-8 - 1e-11 := by norm_num
  have hc2 : (1.262735e-8 : ℝ) + 1e-11 < 1.799087e-8 - 1e-11 := by norm_num
  have hc3 : (1.799087e-8 : ℝ) + 1e-11 <
      ((6987628 / 10 ^ 12 : ℚ) : ℝ) - ((1 / 10 ^ 10 : ℚ) : ℝ) := by norm_num
  exact ⟨by linarith [hS.2, h2.1], by linarith [h2.2, h3.1], by linarith [h3.2, h1'.1]⟩

/-- Erratum 2 witness at `M = 15` (`evalCount 1 14 = 15`): the true error `e^1_{14}` is
approximately `6.0562e-05` (`< 1e-4`), whereas the reported value `1.8614e-03` equals `e^1_{10}`
(`evalCount 1 10 = 11`). -/
theorem erratum2_M15 :
    evalCount 1 14 = 15 ∧
      quadError 1 exampleFun2 (-1) 1 14 < 1e-4 ∧
      |quadError 1 exampleFun2 (-1) 1 10 - 1.8614e-3| < 1e-7 := by
  have ht14 : natTrapSumN 14 = 769019642658602 := by decide
  have ht10 : natTrapSumN 10 = 551221719457010 := by decide
  have h14 := (abs_lt.mp (exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht14
    (target := 6056202 / 10 ^ 11) (tol := 1 / 10 ^ 9) (targetR := ((6056202 / 10 ^ 11 : ℚ) : ℝ))
    (tolR := ((1 / 10 ^ 9 : ℚ) : ℝ)) (hchk := by norm_num [qCorr2, natScale]))).2
  have h10 := exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht10 (target := 18614 / 10 ^ 7)
    (tol := 1 / 10 ^ 7) (targetR := (1.8614e-3 : ℝ)) (tolR := (1e-7 : ℝ))
    (hchk := by norm_num [qCorr2, natScale])
  have hbd : ((6056202 / 10 ^ 11 : ℚ) : ℝ) + ((1 / 10 ^ 9 : ℚ) : ℝ) < (1e-4 : ℝ) := by norm_num
  exact ⟨by norm_num [evalCount_apply], by linarith, h10⟩

/-- Erratum 2 witness at `M = 25` (`evalCount 1 24 = 25`): the true error `e^1_{24}` is
approximately `8.5147e-05`, whereas the reported value `1.1867e-04` equals `e^1_{20}`
(`evalCount 1 20 = 21`). -/
theorem erratum2_M25 :
    evalCount 1 24 = 25 ∧ |quadError 1 exampleFun2 (-1) 1 24 - 8.5147e-5| < 1e-8 ∧
      |quadError 1 exampleFun2 (-1) 1 20 - 1.1867e-4| < 1e-7 := by
  have ht24 : natTrapSumN 24 = 1318260383514806 := by decide
  have ht20 : natTrapSumN 20 = 1098483264984074 := by decide
  exact ⟨by norm_num [evalCount_apply],
    exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht24 (target := 85147 / 10 ^ 9)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [qCorr2, natScale]),
    exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht20 (target := 11867 / 10 ^ 8)
      (tol := 1 / 10 ^ 7) (hchk := by norm_num [qCorr2, natScale])⟩

/-- Erratum 2 witness at `M = 45` (`evalCount 1 44 = 45`): the true error `e^1_{44}` is
approximately `2.5461e-05`, whereas the reported value `3.0805e-05` equals `e^1_{40}`
(`evalCount 1 40 = 41`). -/
theorem erratum2_M45 :
    evalCount 1 44 = 45 ∧ |quadError 1 exampleFun2 (-1) 1 44 - 2.5461e-5| < 1e-8 ∧
      |quadError 1 exampleFun2 (-1) 1 40 - 3.0805e-5| < 1e-8 := by
  have ht44 : natTrapSumN 44 = 2417073323460794 := by decide
  have ht40 : natTrapSumN 40 = 2197318007637386 := by decide
  exact ⟨by norm_num [evalCount_apply],
    exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht44 (target := 25461 / 10 ^ 9)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [qCorr2, natScale]),
    exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht40 (target := 30805 / 10 ^ 9)
      (tol := 1 / 10 ^ 8) (hchk := by norm_num [qCorr2, natScale])⟩

/-- Erratum 2 witness at `M = 85` (`evalCount 1 84 = 85`): the true error `e^1_{84}` is
approximately `6.9876e-06`, whereas the reported value `7.7038e-06` equals `e^1_{80}`
(`evalCount 1 80 = 81`). -/
theorem erratum2_M85 :
    evalCount 1 84 = 85 ∧ |quadError 1 exampleFun2 (-1) 1 84 - 6.9876e-6| < 1e-9 ∧
      |quadError 1 exampleFun2 (-1) 1 80 - 7.7038e-6| < 1e-9 := by
  have ht84 : natTrapSumN 84 = 4614567880858682 := by decide
  have ht80 : natTrapSumN 80 = 4394820823978986 := by decide
  exact ⟨by norm_num [evalCount_apply],
    exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht84 (target := 69876 / 10 ^ 10)
      (tol := 1 / 10 ^ 9) (hchk := by norm_num [qCorr2, natScale]),
    exampleFun2_bs_band (Or.inl rfl) (by norm_num) ht80 (target := 77038 / 10 ^ 10)
      (tol := 1 / 10 ^ 9) (hchk := by norm_num [qCorr2, natScale])⟩

end Papers.arxiv_2405_11469
