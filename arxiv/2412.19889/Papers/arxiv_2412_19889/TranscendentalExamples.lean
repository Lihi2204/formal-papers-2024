module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Diaz, Esmeralda Mainar, "Cauchy-type
   identities through collocation matrices", arXiv:2412.19889v1, https://arxiv.org/abs/2412.19889.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_19889.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Transcendental Collocation Cauchy-Type Identities

This module formalizes the transcendental specializations of the collocation Cauchy-type
identity: the exponential function `exp` and hyperbolic sine `sinh`, the sine function `sin`
(with the repaired sign exponent), and the logarithm `log (1 - x)` (with the repaired row-count
support condition, sign factor, and shifted beta-number denominator).

## Main declarations

* `hasFPowerSeriesOnBall_exp`, `collocationCoeff_exp`, `example6_exp_identity`:
  Maclaurin series, collocation coefficients, and Cauchy-type identity for `Real.exp` (with
  versions for `NormedSpace.exp` and `Complex.exp`).
* `hasFPowerSeriesOnBall_sinh`, `collocationCoeff_sinh`, `example6_sinh_identity`:
  Maclaurin series, `oddPartitions` coefficients, and Cauchy-type identity for `Real.sinh`.
* `hasFPowerSeriesOnBall_sin`, `collocationCoeff_sin`, `example7_sin_identity`:
  Maclaurin series, repaired `oddPartitions` sign formula, and Cauchy-type identity for
  `Real.sin`.
* `hasFPowerSeriesOnBall_log_one_sub`, `collocationCoeff_log_one_sub_of_colLen_lt`,
  `collocationCoeff_log_one_sub_of_colLen_eq`, `example8_log_identity`:
  Maclaurin series on the open unit ball, vanishing below `n` rows, repaired `n`-row coefficient
  formula, and Cauchy-type identity for `fun t ↦ Real.log (1 - t)`.

## Source correspondence

* Example 6 (`g(x) = e^x` and `g(x) = \sinh x`):
  `main.tex`, lines 289–315.
* Example 7 (`g(x) = \sin x`):
  `main.tex`, lines 317–332.
* Example 8 (`g(x) = \ln(1 - x)`):
  `main.tex`, lines 335–347.

## Formalization notes

* Example 7 (lines 325, 329): the paper prints the sign exponent `(2|\lambda| + n(n + 1)) / 4`;
  the correct exponent is `(2|\lambda| + n(n - 3)) / 4`, since `sin^{(2m+1)}(0) = (-1)^m`.
* Example 8 (lines 342–343): the paper omits the restriction `l(\lambda) = n` (when
  `l(\lambda) < n`, `\lambda_{n-1} = 0`, so `\beta_{n-1} = 0` and `g(0) = \ln 1 = 0` kills
  `G_\lambda`), omits the sign `(-1)^n`, and writes `\prod_{i=1}^{l(\lambda)} \lambda_i` in
  place of the beta-number product `\prod_{l=0}^{n-1} (\lambda_l + n - 1 - l)`.
-/

public section

namespace Papers.arxiv_2412_19889

open scoped BigOperators Nat

section Helpers

private theorem hasSum_odd_of_hasSum {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    (a : ℕ → 𝕜) {y s : 𝕜} (hsum : HasSum (fun m : ℕ ↦ a m * y ^ (2 * m + 1)) s) :
    HasSum (fun k : ℕ ↦ (if Odd k then a ((k - 1) / 2) else 0) * y ^ k) s := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
    intro m₁ m₂ h
    dsimp only at h
    omega
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro k hk
    have hnot : ¬Odd k := by
      rintro ⟨m, rfl⟩
      exact hk ⟨m, rfl⟩
    simp [hnot]
  · refine hsum.congr_fun fun m ↦ ?_
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp [hodd]

end Helpers

section Example6Exp

/-- The exponential map on a complete characteristic-zero normed field with continuous `ℚ`-scaling
equals its Maclaurin series everywhere. -/
theorem hasFPowerSeriesOnBall_normedSpace_exp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] [ContinuousSMul ℚ 𝕜] [CompleteSpace 𝕜] :
    HasFPowerSeriesOnBall (NormedSpace.exp : 𝕜 → 𝕜)
      (FormalMultilinearSeries.ofScalars 𝕜 fun k ↦ (k ! : 𝕜)⁻¹) 0 ⊤ := by
  simpa only [NormedSpace.expSeries_eq_ofScalars] using
    (NormedSpace.exp_hasFPowerSeriesOnBall :
      HasFPowerSeriesOnBall (NormedSpace.exp : 𝕜 → 𝕜) (NormedSpace.expSeries 𝕜 𝕜) 0 ⊤)

/-- Every collocation coefficient of `NormedSpace.exp` equals `1`. -/
theorem collocationCoeff_normedSpace_exp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] [ContinuousSMul ℚ 𝕜] [CompleteSpace 𝕜] (n : ℕ) (μ : YoungDiagram) :
    collocationCoeff n (NormedSpace.exp : 𝕜 → 𝕜) μ = 1 := by
  rw [collocationCoeff_def]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_normedSpace_exp]
  have hne : ((μ.betaNumber n l)! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  exact mul_inv_cancel₀ hne

/-- Collocation Cauchy-type identity for `NormedSpace.exp` over a complete characteristic-zero
normed field with continuous `ℚ`-scaling. -/
theorem example6_normedSpace_exp_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] [ContinuousSMul ℚ 𝕜] [CompleteSpace 𝕜] {n : ℕ} {a x : Fin n → 𝕜}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    HasSum
      (fun μ : YoungDiagram ↦
        (hookFactorial n μ : 𝕜)⁻¹ *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n 𝕜 μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n 𝕜 μ))
      ((collocationMatrix (NormedSpace.exp : 𝕜 → 𝕜) a x).det /
        (vandermondeDet x * vandermondeDet a)) := by
  have h := cauchyTypeIdentity_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_normedSpace_exp
    ha hx (fun i j ↦ Metric.mem_eball.mpr (edist_lt_top _ _))
  refine h.congr_fun fun μ ↦ ?_
  rw [collocationCoeff_normedSpace_exp, one_div]

/-- `Real.exp` equals its Maclaurin power series on the entire real line. -/
theorem hasFPowerSeriesOnBall_exp :
    HasFPowerSeriesOnBall Real.exp
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (k ! : ℝ)⁻¹) 0 ⊤ := by
  rw [Real.exp_eq_exp_ℝ]
  exact hasFPowerSeriesOnBall_normedSpace_exp

/-- Every collocation coefficient of `Real.exp` equals `1`. -/
theorem collocationCoeff_exp (n : ℕ) (μ : YoungDiagram) :
    collocationCoeff n Real.exp μ = 1 := by
  rw [Real.exp_eq_exp_ℝ]
  exact collocationCoeff_normedSpace_exp n μ

/-- Collocation Cauchy-type identity for `Real.exp`. -/
theorem example6_exp_identity {n : ℕ} {a x : Fin n → ℝ}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    HasSum
      (fun μ : YoungDiagram ↦
        (hookFactorial n μ : ℝ)⁻¹ *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ))
      ((collocationMatrix Real.exp a x).det / (vandermondeDet x * vandermondeDet a)) := by
  have h := cauchyTypeIdentity_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_exp
    ha hx (fun i j ↦ Metric.mem_eball.mpr (edist_lt_top _ _))
  refine h.congr_fun fun μ ↦ ?_
  rw [collocationCoeff_exp, one_div]

/-- `Complex.exp` equals its Maclaurin power series on the entire complex plane. -/
theorem hasFPowerSeriesOnBall_complex_exp :
    HasFPowerSeriesOnBall Complex.exp
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (k ! : ℂ)⁻¹) 0 ⊤ := by
  rw [Complex.exp_eq_exp_ℂ]
  exact hasFPowerSeriesOnBall_normedSpace_exp

/-- Every collocation coefficient of `Complex.exp` equals `1`. -/
theorem collocationCoeff_complex_exp (n : ℕ) (μ : YoungDiagram) :
    collocationCoeff n Complex.exp μ = 1 := by
  rw [Complex.exp_eq_exp_ℂ]
  exact collocationCoeff_normedSpace_exp n μ

/-- Collocation Cauchy-type identity for `Complex.exp`. -/
theorem example6_complex_exp_identity {n : ℕ} {a x : Fin n → ℂ}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    HasSum
      (fun μ : YoungDiagram ↦
        (hookFactorial n μ : ℂ)⁻¹ *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℂ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℂ μ))
      ((collocationMatrix Complex.exp a x).det / (vandermondeDet x * vandermondeDet a)) := by
  have h := cauchyTypeIdentity_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_complex_exp
    ha hx (fun i j ↦ Metric.mem_eball.mpr (edist_lt_top _ _))
  refine h.congr_fun fun μ ↦ ?_
  rw [collocationCoeff_complex_exp, one_div]

end Example6Exp

section Example6Sinh

/-- `Real.sinh` equals its odd-degree Maclaurin power series everywhere on `ℝ`. -/
theorem hasFPowerSeriesOnBall_sinh :
    HasFPowerSeriesOnBall Real.sinh
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ if Odd k then (k ! : ℝ)⁻¹ else 0) 0 ⊤ := by
  refine hasFPowerSeriesOnBall_ofScalars WithTop.top_pos ?_ ?_
  · intro y _
    have h := hasSum_odd_of_hasSum (fun m : ℕ ↦ ((2 * m + 1)! : ℝ)⁻¹)
      (by simpa [div_eq_mul_inv, mul_comm] using Real.hasSum_sinh y)
    refine h.congr_fun fun k ↦ ?_
    by_cases hk : Odd k
    · obtain ⟨m, rfl⟩ := hk
      simp [Odd]
    · simp [hk]
  · intro r' _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (r' : ℝ))
    by_cases hk : Odd k
    · simp [hk, abs_of_nonneg]
    · simp only [hk, ↓reduceIte, norm_zero, zero_mul, smul_eq_mul]
      positivity

/-- For `μ ∈ oddPartitions n`, the collocation coefficient of `Real.sinh` equals `1`. -/
theorem collocationCoeff_sinh_of_mem {n : ℕ} {μ : YoungDiagram} (hμ : μ ∈ oddPartitions n) :
    collocationCoeff n Real.sinh μ = 1 := by
  rw [collocationCoeff_def]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  have hl : Odd (μ.betaNumber n l) := (mem_oddPartitions_iff.mp hμ) l
  rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_sinh,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hl hnot]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

/-- Outside `oddPartitions n`, the collocation coefficient of `Real.sinh` vanishes. -/
theorem collocationCoeff_sinh_of_not_mem {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∉ oddPartitions n) :
    collocationCoeff n Real.sinh μ = 0 :=
  collocationCoeff_eq_zero_of_odd Real.sinh_neg hμ

/-- The collocation coefficient of `Real.sinh` is `1` on `oddPartitions n` and `0` outside. -/
theorem collocationCoeff_sinh (n : ℕ) (μ : YoungDiagram)
    [Decidable (μ ∈ oddPartitions n)] :
    collocationCoeff n Real.sinh μ = if μ ∈ oddPartitions n then 1 else 0 := by
  split_ifs with hμ
  · exact collocationCoeff_sinh_of_mem hμ
  · exact collocationCoeff_sinh_of_not_mem hμ

/-- Collocation Cauchy-type identity for `Real.sinh`, restricted to `oddPartitions n`. -/
theorem example6_sinh_identity {n : ℕ} {a x : Fin n → ℝ}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    HasSum
      (fun μ : oddPartitions n ↦
        (hookFactorial n μ.1 : ℝ)⁻¹ *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ.1))
      ((collocationMatrix Real.sinh a x).det / (vandermondeDet x * vandermondeDet a)) := by
  have h := cauchyTypeIdentity_of_odd hasFPowerSeriesOnBall_sinh Real.sinh_neg ha hx
    (fun i j ↦ Metric.mem_eball.mpr (edist_lt_top _ _))
  refine h.congr_fun fun μ ↦ ?_
  rw [collocationCoeff_sinh_of_mem μ.2, one_div]

end Example6Sinh

section Example7Sin

/-- `Real.sin` equals its alternating odd-degree Maclaurin power series everywhere on `ℝ`. -/
theorem hasFPowerSeriesOnBall_sin :
    HasFPowerSeriesOnBall Real.sin
      (FormalMultilinearSeries.ofScalars ℝ
        fun k ↦ if Odd k then (-1 : ℝ) ^ ((k - 1) / 2) * (k ! : ℝ)⁻¹ else 0)
      0 ⊤ := by
  refine hasFPowerSeriesOnBall_ofScalars WithTop.top_pos ?_ ?_
  · intro y _
    have h := hasSum_odd_of_hasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * ((2 * m + 1)! : ℝ)⁻¹)
      (by
        refine (Real.hasSum_sin y).congr_fun fun m ↦ ?_
        ring)
    refine h.congr_fun fun k ↦ ?_
    by_cases hk : Odd k
    · obtain ⟨m, rfl⟩ := hk
      simp [Odd]
    · simp [hk]
  · intro r' _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (r' : ℝ))
    by_cases hk : Odd k
    · simp [hk, norm_mul, abs_of_nonneg]
    · simp only [hk, ↓reduceIte, norm_zero, zero_mul, smul_eq_mul]
      positivity

/-- For `μ ∈ oddPartitions n` with `μ.colLen 0 ≤ n`, the collocation coefficient of `Real.sin`
equals `(-1) ^ ((2 * μ.card + n * (n - 3)) / 4)`. -/
theorem collocationCoeff_sin_of_mem {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hodd : μ ∈ oddPartitions n) :
    collocationCoeff n Real.sin μ =
      (-1 : ℝ) ^ ((2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3)) / 4) := by
  rw [collocationCoeff_def]
  calc (∏ l : Fin n, iteratedDeriv (μ.betaNumber n l) Real.sin 0)
      = ∏ l : Fin n, (-1 : ℝ) ^ ((μ.betaNumber n l - 1) / 2) := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hl : Odd (μ.betaNumber n l) := (mem_oddPartitions_iff.mp hodd) l
        rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_sin,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hl hnot]
        have hne : ((μ.betaNumber n l)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
        calc ((μ.betaNumber n l)! : ℝ) *
              ((-1 : ℝ) ^ ((μ.betaNumber n l - 1) / 2) * ((μ.betaNumber n l)! : ℝ)⁻¹)
            = (-1 : ℝ) ^ ((μ.betaNumber n l - 1) / 2) *
                (((μ.betaNumber n l)! : ℝ) * ((μ.betaNumber n l)! : ℝ)⁻¹) := by ring
          _ = (-1 : ℝ) ^ ((μ.betaNumber n l - 1) / 2) := by rw [mul_inv_cancel₀ hne, mul_one]
    _ = (-1 : ℝ) ^ ((2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3)) / 4) :=
        neg_one_pow_oddPartitions hμ hodd

/-- Outside `oddPartitions n`, the collocation coefficient of `Real.sin` vanishes. -/
theorem collocationCoeff_sin_of_not_mem {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∉ oddPartitions n) :
    collocationCoeff n Real.sin μ = 0 :=
  collocationCoeff_eq_zero_of_odd Real.sin_neg hμ

/-- Piecewise formula for the collocation coefficient of `Real.sin` when `μ.colLen 0 ≤ n`. -/
theorem collocationCoeff_sin {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    [Decidable (μ ∈ oddPartitions n)] :
    collocationCoeff n Real.sin μ =
      if μ ∈ oddPartitions n then
        (-1 : ℝ) ^ ((2 * (μ.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3)) / 4)
      else 0 := by
  split_ifs with hodd
  · exact collocationCoeff_sin_of_mem hμ hodd
  · exact collocationCoeff_sin_of_not_mem hodd

/-- Repaired collocation Cauchy-type identity for `Real.sin`, summed over `oddPartitions n`. -/
theorem example7_sin_identity {n : ℕ} {a x : Fin n → ℝ}
    (ha : Function.Injective a) (hx : Function.Injective x) :
    HasSum
      (fun μ : oddPartitions n ↦
        ((-1 : ℝ) ^ ((2 * (μ.1.card : ℤ) + (n : ℤ) * ((n : ℤ) - 3)) / 4) /
          (hookFactorial n μ.1 : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ.1))
      ((collocationMatrix Real.sin a x).det / (vandermondeDet x * vandermondeDet a)) := by
  have h := cauchyTypeIdentity_of_odd hasFPowerSeriesOnBall_sin Real.sin_neg ha hx
    (fun i j ↦ Metric.mem_eball.mpr (edist_lt_top _ _))
  refine h.congr_fun fun μ ↦ ?_
  by_cases hμ : μ.1.colLen 0 ≤ n
  · rw [collocationCoeff_sin_of_mem hμ μ.2]
  · have hgt : n < μ.1.colLen 0 := Nat.lt_of_not_le hμ
    rw [diagramSchurPoly_eq_zero_of_colLen_gt hgt]
    simp

end Example7Sin

section Example8Log

/-- `fun x ↦ Real.log (1 - x)` equals its Maclaurin series `-∑ x^k / k` on the unit open ball. -/
theorem hasFPowerSeriesOnBall_log_one_sub :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ Real.log (1 - x))
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ if k = 0 then 0 else -(k : ℝ)⁻¹)
      0 1 := by
  refine hasFPowerSeriesOnBall_ofScalars one_pos ?_ ?_
  · intro y hy
    have hy_lt : |y| < 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
      exact hy
    have hlog : HasSum (fun m : ℕ ↦ -(y ^ (m + 1) / ((m : ℝ) + 1))) (Real.log (1 - y)) := by
      simpa using (Real.hasSum_pow_div_log_of_abs_lt_one hy_lt).neg
    refine (Nat.succ_injective.hasSum_iff ?_).mp ?_
    · intro k hk
      cases k with
      | zero => simp
      | succ m => exact absurd ⟨m, rfl⟩ hk
    · refine hlog.congr_fun fun m ↦ ?_
      rw [Function.comp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
        Nat.succ_eq_add_one]
      push_cast
      ring
  · intro r' hr'
    have hr'_lt : (r' : ℝ) < 1 := by
      have : ENNReal.ofReal (r' : ℝ) < ENNReal.ofReal 1 := by simpa using hr'
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp this
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one r'.coe_nonneg hr'_lt)
    cases k with
    | zero => simp
    | succ m =>
      have hle : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        norm_cast
        omega
      have hnonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
      calc ‖if m + 1 = 0 then (0 : ℝ) else -((m + 1 : ℕ) : ℝ)⁻¹‖ * (r' : ℝ) ^ (m + 1)
          = ((m + 1 : ℕ) : ℝ)⁻¹ * (r' : ℝ) ^ (m + 1) := by
            rw [ite_eq_right_iff.mpr (by simp), norm_neg, Real.norm_of_nonneg hnonneg]
        _ ≤ 1 * (r' : ℝ) ^ (m + 1) := by gcongr
        _ = (r' : ℝ) ^ (m + 1) := one_mul _

/-- If `n ≤ μ.colLen 0`, then every beta-number `μ.betaNumber n l` (`l : Fin n`) is positive. -/
theorem betaNumber_pos_of_le_colLen {n : ℕ} {μ : YoungDiagram} (hμ : n ≤ μ.colLen 0)
    (l : Fin n) : 0 < μ.betaNumber n l := by
  have hl_col : (l : ℕ) < μ.colLen 0 := lt_of_lt_of_le l.isLt hμ
  have hmem : ((l : ℕ), 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hl_col
  have hrow : 0 < μ.rowLen l := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  rw [YoungDiagram.betaNumber_def]
  omega

/-- If `μ.colLen 0 < n`, then the `(n - 1)`-st beta-number vanishes and the collocation
coefficient of `fun x ↦ Real.log (1 - x)` is `0`. -/
theorem collocationCoeff_log_one_sub_of_colLen_lt {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 < n) :
    collocationCoeff n (fun x ↦ Real.log (1 - x)) μ = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hμ
  let l₀ : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have hnot : ¬((n - 1, 0) ∈ μ) := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  have hrow0 : μ.rowLen (n - 1) = 0 := by
    by_contra hne
    exact hnot (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
  have hbeta0 : μ.betaNumber n l₀ = 0 := by
    rw [YoungDiagram.betaNumber_def]
    simp [l₀, hrow0]
  rw [collocationCoeff_def]
  refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
  rw [hbeta0, iteratedDeriv_zero, sub_zero, Real.log_one]

/-- If `μ.colLen 0 = n`, the collocation coefficient of `fun x ↦ Real.log (1 - x)` equals
`(-1) ^ n * hookFactorial n μ / ∏ l, μ.betaNumber n l`. -/
theorem collocationCoeff_log_one_sub_of_colLen_eq {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 = n) :
    collocationCoeff n (fun x ↦ Real.log (1 - x)) μ =
      (-1 : ℝ) ^ n * (hookFactorial n μ : ℝ) / (∏ l : Fin n, (μ.betaNumber n l : ℝ)) := by
  rw [collocationCoeff_def]
  have hterm : ∀ l : Fin n,
      iteratedDeriv (μ.betaNumber n l) (fun x ↦ Real.log (1 - x)) 0 =
        (-1 : ℝ) * (((μ.betaNumber n l)! : ℝ) / (μ.betaNumber n l : ℝ)) := by
    intro l
    have hpos : 0 < μ.betaNumber n l := betaNumber_pos_of_le_colLen hμ.ge l
    rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_log_one_sub,
      ite_eq_right_iff.mpr fun hzero ↦ absurd hzero hpos.ne']
    ring
  calc (∏ l : Fin n, iteratedDeriv (μ.betaNumber n l) (fun x ↦ Real.log (1 - x)) 0)
      = ∏ l : Fin n, (-1 : ℝ) * (((μ.betaNumber n l)! : ℝ) / (μ.betaNumber n l : ℝ)) :=
        Finset.prod_congr rfl fun l _ ↦ hterm l
    _ = (∏ _ : Fin n, (-1 : ℝ)) *
          (∏ l : Fin n, ((μ.betaNumber n l)! : ℝ) / (μ.betaNumber n l : ℝ)) :=
        Finset.prod_mul_distrib
    _ = (-1 : ℝ) ^ n * (hookFactorial n μ : ℝ) / (∏ l : Fin n, (μ.betaNumber n l : ℝ)) := by
        rw [Finset.prod_const, Finset.card_fin, Finset.prod_div_distrib, hookFactorial_def,
          Nat.cast_prod, mul_div_assoc]

/-- Repaired collocation Cauchy-type identity for `fun t ↦ Real.log (1 - t)`, summed over
Young diagrams with exactly `n` nonzero rows. -/
theorem example8_log_identity {n : ℕ} {a x : Fin n → ℝ}
    (ha : Function.Injective a) (hx : Function.Injective x)
    (hax : ∀ i j : Fin n, ‖a j * x i‖ < 1) :
    HasSum
      (fun μ : {μ : YoungDiagram // μ.colLen 0 = n} ↦
        ((-1 : ℝ) ^ n / (∏ l : Fin n, (μ.1.betaNumber n l : ℝ))) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ.1))
      ((collocationMatrix (fun t ↦ Real.log (1 - t)) a x).det /
        (vandermondeDet x * vandermondeDet a)) := by
  have hball : ∀ i j : Fin n, a j * x i ∈ Metric.eball (0 : ℝ) 1 := by
    intro i j
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [Real.norm_eq_abs] using hax i j
  let F : YoungDiagram → ℝ := fun μ ↦
    (collocationCoeff n (fun t ↦ Real.log (1 - t)) μ / (hookFactorial n μ : ℝ)) *
      MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ) *
      MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ)
  have hfull : HasSum F ((collocationMatrix (fun t ↦ Real.log (1 - t)) a x).det /
      (vandermondeDet x * vandermondeDet a)) :=
    cauchyTypeIdentity_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_log_one_sub ha hx hball
  have hsupp : Function.support F ⊆ {μ : YoungDiagram | μ.colLen 0 = n} := by
    intro μ hμ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hμ (by simp [F, collocationCoeff_log_one_sub_of_colLen_lt hlt])
    · exact hμ (by simp [F, diagramSchurPoly_eq_zero_of_colLen_gt hgt])
  have hsub := (hasSum_subtype_iff_of_support_subset (f := F) hsupp).mpr hfull
  refine hsub.congr_fun fun μ ↦ ?_
  dsimp only [F, Function.comp_apply]
  rw [collocationCoeff_log_one_sub_of_colLen_eq μ.2, div_div, mul_comm (∏ _, _), ← div_div,
    mul_div_cancel_right₀ _ (hookFactorial_ne_zero n μ.1)]

/-- Real-interval specialization of the repaired collocation Cauchy-type identity for
`fun t ↦ Real.log (1 - t)` when `|a j| ≤ aMax` and each `x i ∈ (-1 / aMax, 1 / aMax)`. -/
theorem example8_log_identity_of_real_interval {n : ℕ} {a x : Fin n → ℝ} {aMax : ℝ}
    (haMax : 0 < aMax) (ha_le : ∀ j : Fin n, |a j| ≤ aMax)
    (ha : Function.Injective a) (hx : Function.Injective x)
    (hx_mem : ∀ i : Fin n, x i ∈ Set.Ioo (-(1 / aMax)) (1 / aMax)) :
    HasSum
      (fun μ : {μ : YoungDiagram // μ.colLen 0 = n} ↦
        ((-1 : ℝ) ^ n / (∏ l : Fin n, (μ.1.betaNumber n l : ℝ))) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly n ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ.1))
      ((collocationMatrix (fun t ↦ Real.log (1 - t)) a x).det /
        (vandermondeDet x * vandermondeDet a)) := by
  refine example8_log_identity ha hx fun i j ↦ ?_
  have hball := mem_eball_of_real_interval haMax ha_le hx_mem i j
  rw [ENNReal.ofReal_one, Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hball
  simpa [Real.norm_eq_abs] using hball

end Example8Log

end Papers.arxiv_2412_19889
