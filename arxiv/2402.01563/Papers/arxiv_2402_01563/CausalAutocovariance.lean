module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Existence
public import Papers.arxiv_2402_01563.ParameterSymmetry

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2402_01563.AppendixIntegration
import Papers.arxiv_2402_01563.Autocovariance
import Papers.arxiv_2402_01563.Stability
import Papers.arxiv_2402_01563.Uniqueness

/-!
# Autocovariance Function and Yule–Walker Equations Under the Causality Condition

Closed-form cross-autocovariances, Yule–Walker equations, and multiplicative anti-diagonal
autocovariances for wide-sense stationary solutions of
$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$ on $\mathbb{Z}^2$ under
the causality condition $f_1, f_2, f_3, f_4 > 0$, proved under standard Lean axioms:
1. Future-innovation orthogonality $\mathrm{Cov}_P(X_{i,j}, \epsilon_{k,l}) = 0$ ($k > i$ or
   $l > j$), same-site covariance $\mathrm{Cov}_P(X_{i,j}, \epsilon_{i,j}) = \sigma^2$, the
   zero-lag Yule–Walker equation, and the homogeneous Yule–Walker equation for $\max(h_1, h_2) > 0$.
2. Joint wide-sense stationarity of $(X, \epsilon)$ and the causal binomial cross-autocovariance
   formula for $\mathrm{Cov}_P(X_{i+h_1, j+h_2}, \epsilon_{i,j})$.
3. Positivity of $1 + a^2 - b^2 - c^2$ and $1 - a^2 + b^2 - c^2$, the recurrence identity
   $\alpha - a - c \beta = b \alpha \beta$, the signed multiplicative anti-diagonal formula
   $\gamma_X(h_1, h_2) = \alpha^{|h_1|} \beta^{|h_2|} \sigma^2 / \sqrt{D}$ for $h_1 h_2 \le 0$,
   and $\gamma_X(1, -1) \gamma_X(0, 0) = \gamma_X(1, 0) \gamma_X(0, 1)$.

## Main declarations

- `cov_sol_whiteNoise_eq_zero_of_gt`, `cov_sol_whiteNoise_self`, `planarAutocov_yuleWalker_zero`,
  `planarAutocov_yuleWalker_of_max_pos`, `yuleWalker_of_planarFactors_pos`,
  `yuleWalker_of_isPlanarCausalCoeffs`.
- `cov_add_whiteNoise_eq_zero_of_neg`, `cov_add_whiteNoise_eq_planarCausalCoeff`,
  `cov_add_natCast_whiteNoise_eq_planarCausalCoeff`,
  `jointlyStationary_and_crossCov_of_planarFactors_pos`,
  `jointlyStationary_and_crossCov_of_isPlanarCausalCoeffs`.
- `one_add_sq_sub_sq_sub_sq_pos_of_planarFactors_pos`,
  `one_sub_sq_add_sq_sub_sq_pos_of_planarFactors_pos`, `planarAlpha_eq_of_planarFactors_pos`,
  `planarBeta_eq_of_planarFactors_pos`, `planarAlpha_sub_sub_mul_planarBeta_eq`.
- `planarAutocov_eq_mul_pow_of_mul_nonpos`, `planarAutocov_mul_zero_zero_eq_of_mul_nonpos`,
  `planarAutocov_one_neg_one_mul_zero_zero`, `planarAutocov_unsigned_erratum_counterexample`.

## Source correspondence

- `\label{prop:YW-nscond}`, `\label{eq:YW-0}`: `cov_sol_whiteNoise_eq_zero_of_gt`,
  `cov_sol_whiteNoise_self`, `planarAutocov_yuleWalker_zero`,
  `planarAutocov_yuleWalker_of_max_pos`, `yuleWalker_of_planarFactors_pos`,
  `yuleWalker_of_isPlanarCausalCoeffs`.
- `\label{prop:covXe-cc}`: `cov_add_whiteNoise_eq_zero_of_neg`,
  `cov_add_whiteNoise_eq_planarCausalCoeff`,
  `jointlyStationary_and_crossCov_of_planarFactors_pos`,
  `jointlyStationary_and_crossCov_of_isPlanarCausalCoeffs`.
- `\label{prop:gh1h2_ads}`, `\label{eq:acovf-X-multiplicative}`:
  `one_add_sq_sub_sq_sub_sq_eq_planarFactors_first`,
  `one_sub_sq_add_sq_sub_sq_eq_planarFactors_second`,
  `one_add_sq_sub_sq_sub_sq_pos_of_planarFactors_pos`,
  `one_sub_sq_add_sq_sub_sq_pos_of_planarFactors_pos`, `planarAlpha_eq_of_planarFactors_pos`,
  `planarBeta_eq_of_planarFactors_pos`, `planarAlpha_sub_sub_mul_planarBeta_eq`,
  `planarAutocov_eq_mul_pow_of_mul_nonpos`,
  `planarAutocov_eq_mul_pow_of_mul_nonpos_of_isPlanarCausalCoeffs`,
  `planarAutocov_unsigned_erratum_counterexample`.
- `\label{eq:g1-1}`: `planarAutocov_mul_zero_zero_eq_of_mul_nonpos`,
  `planarAutocov_one_neg_one_mul_zero_zero`,
  `planarAutocov_one_neg_one_mul_zero_zero_of_isPlanarCausalCoeffs`.

## Formalization Notes

- In `arXiv:2402.01563v1`, Section 4.2, Proposition 7 (`\label{prop:gh1h2_ads}`, lines
  1163–1165), the displayed formula writes
  $\gamma_X(h_1, h_2) = |\alpha|^{|h_1|} |\beta|^{|h_2|} \sigma_\epsilon^2 / \sqrt{D}$ with
  absolute value bars around $\alpha$ and $\beta$. Both the axial autocovariance formulas
  $\gamma_X(h_1, 0) = \alpha^{|h_1|} \sigma_\epsilon^2 / \sqrt{D}$ and
  $\gamma_X(0, h_2) = \beta^{|h_2|} \sigma_\epsilon^2 / \sqrt{D}$ used as the $h_1 h_2 = 0$ base
  cases, the induction calculation in the proof of Proposition 7 (lines 1201–1208), and the
  immediate consequence $\gamma_X(1, -1) \gamma_X(0, 0) = \gamma_X(1, 0) \gamma_X(0, 1)$
  (`\label{eq:g1-1}`, line 1261) require the signed powers
  $\alpha^{|h_1|} \beta^{|h_2|} \sigma_\epsilon^2 / \sqrt{D}$. At the causal parameter point
  $(a, b, c, \sigma_\epsilon^2) = (-1/2, 1/4, 0, 1)$ and lag $(h_1, h_2) = (1, -1)$, one has
  $\alpha < 0 < \beta$, so $\gamma_X(1, -1) < 0$ while the unsigned expression is strictly
  positive; see `planarAutocov_unsigned_erratum_counterexample` and
  `planarAutocov_eq_mul_pow_of_mul_nonpos`.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ProbabilityTheory Real Topology

private lemma cov_congr_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) : cov[X₁, Y; P] = cov[X₂, Y; P] := by
  simp only [covariance, integral_congr_ae hX]
  refine integral_congr_ae ?_; filter_upwards [hX] with ω hω; rw [hω]

private lemma cov_congr_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y₁ Y₂ : Ω → ℝ} (hY : Y₁ =ᵐ[P] Y₂) : cov[X, Y₁; P] = cov[X, Y₂; P] := by
  rw [covariance_comm, cov_congr_left hY, covariance_comm]

/-! ### Yule–Walker equations under the causality condition -/

section YuleWalker

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- Under $f_1, f_2, f_3, f_4 > 0$, a wide-sense stationary planar AR(1) solution $X$ is
uncorrelated with future innovations $\epsilon_{k,l}$ whenever $k > i$ or $l > j$. -/
theorem cov_sol_whiteNoise_eq_zero_of_gt
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {i j k l : ℤ} (hgt : i < k ∨ j < l) :
    cov[X (i, j), ε (k, l); P] = 0 := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hidx : (k, l) = (i - (i - k), j - (j - l)) := Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [hidx, cov_sol_whiteNoise_eq hD hε hX hsol i j (i - k) (j - l)]
  rcases hgt with hik | hjl
  · rw [planarTransferCoeff_eq_zero_of_lt_zero_left hf₁ hf₂ hf₃ hf₄ (by omega) (j - l), mul_zero]
  · rw [planarTransferCoeff_eq_zero_of_lt_zero_right hf₁ hf₂ hf₃ hf₄ (i - k) (by omega), mul_zero]

/-- Under $f_1, f_2, f_3, f_4 > 0$, the same-site cross-covariance $\mathrm{Cov}_P(X_{i,j},
\epsilon_{i,j})$ equals $\sigma^2$. -/
theorem cov_sol_whiteNoise_self
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) (i j : ℤ) :
    cov[X (i, j), ε (i, j); P] = σSq := by
  have hm1 := (hX.memLp (i - 1, j)).const_mul a
  have hm2 := (hX.memLp (i, j - 1)).const_mul b
  have hm3 := (hX.memLp (i - 1, j - 1)).const_mul c
  have hmε := hε.memLp (i, j)
  rw [cov_congr_left (hsol i j),
    show (fun ω ↦ a * X (i - 1, j) ω + b * X (i, j - 1) ω +
          c * X (i - 1, j - 1) ω + ε (i, j) ω) =
        (((fun ω ↦ a * X (i - 1, j) ω) + fun ω ↦ b * X (i, j - 1) ω) +
          fun ω ↦ c * X (i - 1, j - 1) ω) + ε (i, j) by rfl,
    covariance_add_left ((hm1.add hm2).add hm3) hmε hmε,
    covariance_add_left (hm1.add hm2) hm3 hmε, covariance_add_left hm1 hm2 hmε,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left,
    cov_sol_whiteNoise_eq_zero_of_gt hf₁ hf₂ hf₃ hf₄ hX hε hsol (Or.inl (by omega)),
    cov_sol_whiteNoise_eq_zero_of_gt hf₁ hf₂ hf₃ hf₄ hX hε hsol (Or.inr (by omega)),
    cov_sol_whiteNoise_eq_zero_of_gt hf₁ hf₂ hf₃ hf₄ hX hε hsol (Or.inl (by omega)),
    covariance_self hmε.aemeasurable, hε.variance_eq (i, j)]; ring

/-- Zero-lag Yule–Walker equation $\gamma_X(0, 0) = a \gamma_X(1, 0) + b \gamma_X(0, 1) +
c \gamma_X(1, 1) + \sigma^2$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem planarAutocov_yuleWalker_zero
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P (0, 0) =
      a * planarAutocov X P (1, 0) + b * planarAutocov X P (0, 1) +
        c * planarAutocov X P (1, 1) + σSq := by
  have hm0 := hX.memLp (0, 0)
  have hm1 := (hX.memLp ((0 : ℤ) - 1, 0)).const_mul a
  have hm2 := (hX.memLp (0, (0 : ℤ) - 1)).const_mul b
  have hm3 := (hX.memLp ((0 : ℤ) - 1, (0 : ℤ) - 1)).const_mul c
  have hmε := hε.memLp (0, 0)
  rw [planarAutocov_apply, cov_congr_right (hsol 0 0),
    show (fun ω ↦ a * X ((0 : ℤ) - 1, 0) ω + b * X (0, (0 : ℤ) - 1) ω +
          c * X ((0 : ℤ) - 1, (0 : ℤ) - 1) ω + ε (0, 0) ω) =
        (((fun ω ↦ a * X ((0 : ℤ) - 1, 0) ω) + fun ω ↦ b * X (0, (0 : ℤ) - 1) ω) +
          fun ω ↦ c * X ((0 : ℤ) - 1, (0 : ℤ) - 1) ω) + ε (0, 0) by rfl,
    covariance_add_right hm0 ((hm1.add hm2).add hm3) hmε,
    covariance_add_right hm0 (hm1.add hm2) hm3, covariance_add_right hm0 hm1 hm2,
    covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_right,
    hX.cov_eq_planarAutocov, hX.cov_eq_planarAutocov, hX.cov_eq_planarAutocov,
    cov_sol_whiteNoise_self hf₁ hf₂ hf₃ hf₄ hX hε hsol 0 0,
    show ((0, 0) : ℤ × ℤ) - ((0 : ℤ) - 1, 0) = (1, 0) by ext <;> simp,
    show ((0, 0) : ℤ × ℤ) - (0, (0 : ℤ) - 1) = (0, 1) by ext <;> simp,
    show ((0, 0) : ℤ × ℤ) - ((0 : ℤ) - 1, (0 : ℤ) - 1) = (1, 1) by ext <;> simp]

/-- Homogeneous Yule–Walker equation $\gamma_X(h_1, h_2) = a \gamma_X(h_1 - 1, h_2) +
b \gamma_X(h_1, h_2 - 1) + c \gamma_X(h_1 - 1, h_2 - 1)$ for $\max(h_1, h_2) > 0$ under
$f_1, f_2, f_3, f_4 > 0$. -/
theorem planarAutocov_yuleWalker_of_max_pos
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {h₁ h₂ : ℤ} (hmax : 0 < max h₁ h₂) :
    planarAutocov X P (h₁, h₂) =
      a * planarAutocov X P (h₁ - 1, h₂) + b * planarAutocov X P (h₁, h₂ - 1) +
        c * planarAutocov X P (h₁ - 1, h₂ - 1) := by
  rcases lt_max_iff.mp hmax with hh₁ | hh₂
  · exact planarAutocov_yuleWalker_step hX hε hsol
      (Or.inl ⟨by omega, mul_pos hf₁ hf₃, mul_pos hf₂ hf₄⟩)
  · exact planarAutocov_yuleWalker_step hX hε hsol
      (Or.inr (Or.inr (Or.inl ⟨by omega, mul_pos hf₁ hf₂, mul_pos hf₃ hf₄⟩)))

/-- **Yule–Walker equations and future-innovation orthogonality under causality.** When
$f_1, f_2, f_3, f_4 > 0$, any wide-sense stationary planar AR(1) solution $X$ driven by planar
white noise $\epsilon$ satisfies $\mathrm{Cov}_P(X_{i,j}, \epsilon_{k,l}) = 0$ for $k > i$ or
$l > j$, together with both the zero-lag and positive-lag Yule–Walker equations. -/
theorem yuleWalker_of_planarFactors_pos
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) :
    (∀ i j k l : ℤ, i < k ∨ j < l → cov[X (i, j), ε (k, l); P] = 0) ∧
      planarAutocov X P (0, 0) =
        a * planarAutocov X P (1, 0) + b * planarAutocov X P (0, 1) +
          c * planarAutocov X P (1, 1) + σSq ∧
      (∀ h₁ h₂ : ℤ, 0 < max h₁ h₂ →
        planarAutocov X P (h₁, h₂) =
          a * planarAutocov X P (h₁ - 1, h₂) + b * planarAutocov X P (h₁, h₂ - 1) +
            c * planarAutocov X P (h₁ - 1, h₂ - 1)) :=
  ⟨fun _ _ _ _ hgt ↦ cov_sol_whiteNoise_eq_zero_of_gt hf₁ hf₂ hf₃ hf₄ hX hε hsol hgt,
    planarAutocov_yuleWalker_zero hf₁ hf₂ hf₃ hf₄ hX hε hsol,
    fun _ _ hmax ↦ planarAutocov_yuleWalker_of_max_pos hf₁ hf₂ hf₃ hf₄ hX hε hsol hmax⟩

/-- Bundled Yule–Walker theorem formulated directly under `IsPlanarCausalCoeffs a b c`. -/
theorem yuleWalker_of_isPlanarCausalCoeffs
    (hc : IsPlanarCausalCoeffs a b c) (hX : IsPlanarStationary X P)
    (hε : IsPlanarWhiteNoise ε σSq P) (hsol : IsPlanarARSol a b c ε X P) :
    (∀ i j k l : ℤ, i < k ∨ j < l → cov[X (i, j), ε (k, l); P] = 0) ∧
      planarAutocov X P (0, 0) =
        a * planarAutocov X P (1, 0) + b * planarAutocov X P (0, 1) +
          c * planarAutocov X P (1, 1) + σSq ∧
      (∀ h₁ h₂ : ℤ, 0 < max h₁ h₂ →
        planarAutocov X P (h₁, h₂) =
          a * planarAutocov X P (h₁ - 1, h₂) + b * planarAutocov X P (h₁, h₂ - 1) +
            c * planarAutocov X P (h₁ - 1, h₂ - 1)) := by
  rw [isPlanarCausalCoeffs_iff] at hc
  exact yuleWalker_of_planarFactors_pos hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hX hε hsol

end YuleWalker

/-! ### Joint stationarity and causal cross-autocovariance function -/

section CrossAutocovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

private lemma cov_add_whiteNoise_eq_planarCausalCoeffInt
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) (i j h₁ h₂ : ℤ) :
    cov[X (i + h₁, j + h₂), ε (i, j); P] = planarCausalCoeffInt a b c h₁ h₂ * σSq := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hidx : ((i, j) : ℤ × ℤ) = (i + h₁ - h₁, j + h₂ - h₂) :=
    Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [hidx, cov_sol_whiteNoise_eq hD hε hX hsol (i + h₁) (j + h₂) h₁ h₂,
    planarTransferCoeff_eq_planarCausalCoeffInt hf₁ hf₂ hf₃ hf₄ h₁ h₂, mul_comm]

/-- Vanishing of the cross-autocovariance $\mathrm{Cov}_P(X_{i+h_1, j+h_2}, \epsilon_{i,j}) = 0$
whenever $h_1 < 0$ or $h_2 < 0$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem cov_add_whiteNoise_eq_zero_of_neg
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {i j h₁ h₂ : ℤ} (hneg : h₁ < 0 ∨ h₂ < 0) :
    cov[X (i + h₁, j + h₂), ε (i, j); P] = 0 := by
  rw [cov_add_whiteNoise_eq_planarCausalCoeffInt hf₁ hf₂ hf₃ hf₄ hX hε hsol i j h₁ h₂]
  rcases hneg with hh₁ | hh₂
  · rw [planarCausalCoeffInt_of_lt_zero_left a b c hh₁ h₂, zero_mul]
  · rw [planarCausalCoeffInt_of_lt_zero_right a b c h₁ hh₂, zero_mul]

/-- Explicit causal cross-autocovariance formula
$\mathrm{Cov}_P(X_{i+h_1, j+h_2}, \epsilon_{i,j}) = \psi_{h_1, h_2} \sigma^2$ for nonnegative
integer lags $h_1 \ge 0$ and $h_2 \ge 0$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem cov_add_whiteNoise_eq_planarCausalCoeff
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) (i j : ℤ) {h₁ h₂ : ℤ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    cov[X (i + h₁, j + h₂), ε (i, j); P] =
      planarCausalCoeff a b c h₁.toNat h₂.toNat * σSq := by
  rw [cov_add_whiteNoise_eq_planarCausalCoeffInt hf₁ hf₂ hf₃ hf₄ hX hε hsol i j h₁ h₂,
    planarCausalCoeffInt_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hh₁, hh₂⟩).elim]

/-- Natural-number lag specialization of `cov_add_whiteNoise_eq_planarCausalCoeff`. -/
theorem cov_add_natCast_whiteNoise_eq_planarCausalCoeff
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) (i j : ℤ) (h₁ h₂ : ℕ) :
    cov[X (i + h₁, j + h₂), ε (i, j); P] = planarCausalCoeff a b c h₁ h₂ * σSq := by
  simpa using cov_add_whiteNoise_eq_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ hX hε hsol i j
    (Int.natCast_nonneg h₁) (Int.natCast_nonneg h₂)

/-- **Joint wide-sense stationarity and cross-autocovariance under causality.** When
$f_1, f_2, f_3, f_4 > 0$, any wide-sense stationary planar AR(1) solution $X$ driven by planar
white noise $\epsilon$ is jointly wide-sense stationary with $\epsilon$, with cross-autocovariance
vanishing outside the first quadrant and given by `planarCausalCoeff` on $\mathbb{N}^2$. -/
theorem jointlyStationary_and_crossCov_of_planarFactors_pos
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) :
    IsJointlyPlanarStationary X ε P ∧
      (∀ i j h₁ h₂ : ℤ, h₁ < 0 ∨ h₂ < 0 → cov[X (i + h₁, j + h₂), ε (i, j); P] = 0) ∧
      (∀ i j h₁ h₂ : ℤ, 0 ≤ h₁ → 0 ≤ h₂ →
        cov[X (i + h₁, j + h₂), ε (i, j); P] =
          planarCausalCoeff a b c h₁.toNat h₂.toNat * σSq) :=
  ⟨isJointlyPlanarStationary_of_isPlanarARSol hX hsol,
    fun _ _ _ _ hneg ↦ cov_add_whiteNoise_eq_zero_of_neg hf₁ hf₂ hf₃ hf₄ hX hε hsol hneg,
    fun i j _ _ hh₁ hh₂ ↦ cov_add_whiteNoise_eq_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ hX hε hsol
      i j hh₁ hh₂⟩

/-- Convenience wrapper for `jointlyStationary_and_crossCov_of_planarFactors_pos` taking
`IsPlanarCausalCoeffs a b c`. -/
theorem jointlyStationary_and_crossCov_of_isPlanarCausalCoeffs
    (hc : IsPlanarCausalCoeffs a b c) (hX : IsPlanarStationary X P)
    (hε : IsPlanarWhiteNoise ε σSq P) (hsol : IsPlanarARSol a b c ε X P) :
    IsJointlyPlanarStationary X ε P ∧
      (∀ i j h₁ h₂ : ℤ, h₁ < 0 ∨ h₂ < 0 → cov[X (i + h₁, j + h₂), ε (i, j); P] = 0) ∧
      (∀ i j h₁ h₂ : ℤ, 0 ≤ h₁ → 0 ≤ h₂ →
        cov[X (i + h₁, j + h₂), ε (i, j); P] =
          planarCausalCoeff a b c h₁.toNat h₂.toNat * σSq) := by
  rw [isPlanarCausalCoeffs_iff] at hc
  exact jointlyStationary_and_crossCov_of_planarFactors_pos hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    hX hε hsol

end CrossAutocovariance

/-! ### Quadratic positivity and axial-ratio recurrence under causality -/

/-- Algebraic decomposition $1 + a^2 - b^2 - c^2 = (f_1 f_2 + f_3 f_4) / 2$. -/
theorem one_add_sq_sub_sq_sub_sq_eq_planarFactors_first (a b c : ℝ) :
    1 + a ^ 2 - b ^ 2 - c ^ 2 =
      (planarFactor1 a b c * planarFactor2 a b c +
        planarFactor3 a b c * planarFactor4 a b c) / 2 := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

/-- Algebraic decomposition $1 - a^2 + b^2 - c^2 = (f_1 f_3 + f_2 f_4) / 2$. -/
theorem one_sub_sq_add_sq_sub_sq_eq_planarFactors_second (a b c : ℝ) :
    1 - a ^ 2 + b ^ 2 - c ^ 2 =
      (planarFactor1 a b c * planarFactor3 a b c +
        planarFactor2 a b c * planarFactor4 a b c) / 2 := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

/-- Strict positivity $1 + a^2 - b^2 - c^2 > 0$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem one_add_sq_sub_sq_sub_sq_pos_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    0 < 1 + a ^ 2 - b ^ 2 - c ^ 2 := by
  rw [one_add_sq_sub_sq_sub_sq_eq_planarFactors_first]; positivity

/-- Strict positivity $1 - a^2 + b^2 - c^2 > 0$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem one_sub_sq_add_sq_sub_sq_pos_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    0 < 1 - a ^ 2 + b ^ 2 - c ^ 2 := by
  rw [one_sub_sq_add_sq_sub_sq_eq_planarFactors_second]; positivity

/-- Simplified expression $\alpha = 2(a + b c) / (1 + a^2 - b^2 - c^2 + \sqrt{D})$ for
`planarAlpha` under $f_1, f_2, f_3, f_4 > 0$. -/
theorem planarAlpha_eq_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    planarAlpha a b c =
      2 * (a + b * c) /
        (1 + a ^ 2 - b ^ 2 - c ^ 2 + Real.sqrt (planarDiscriminant a b c)) := by
  rw [planarAlpha_apply,
    Real.sign_of_pos (one_add_sq_sub_sq_sub_sq_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄), one_mul]

/-- Simplified expression $\beta = 2(a c + b) / (1 - a^2 + b^2 - c^2 + \sqrt{D})$ for
`planarBeta` under $f_1, f_2, f_3, f_4 > 0$. -/
theorem planarBeta_eq_of_planarFactors_pos {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    planarBeta a b c =
      2 * (a * c + b) /
        (1 - a ^ 2 + b ^ 2 - c ^ 2 + Real.sqrt (planarDiscriminant a b c)) := by
  rw [planarBeta_apply,
    Real.sign_of_pos (one_sub_sq_add_sq_sub_sq_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄), one_mul]

/-- Bilinear recurrence identity $\alpha - a - c \beta = b \alpha \beta$ relating the axial decay
ratios $\alpha$ and $\beta$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem planarAlpha_sub_sub_mul_planarBeta_eq {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    planarAlpha a b c - a - c * planarBeta a b c =
      b * planarAlpha a b c * planarBeta a b c := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hU := one_add_sq_sub_sq_sub_sq_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hV := one_sub_sq_add_sq_sub_sq_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  set S := Real.sqrt (planarDiscriminant a b c)
  have hS : 0 < S := Real.sqrt_pos.mpr hD
  have hS2 : S ^ 2 = (1 - a - b - c) * (1 - a + b + c) * (1 + a - b + c) * (1 + a + b - c) := by
    rw [← planarDiscriminant_apply]; exact Real.sq_sqrt hD.le
  have hUS_ne : 1 + a ^ 2 - b ^ 2 - c ^ 2 + S ≠ 0 := (add_pos hU hS).ne'
  have hVS_ne : 1 - a ^ 2 + b ^ 2 - c ^ 2 + S ≠ 0 := (add_pos hV hS).ne'
  rw [planarAlpha_eq_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄,
    planarBeta_eq_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄]
  field_simp [hUS_ne, hVS_ne]
  linear_combination -a * hS2

/-! ### Multiplicative anti-diagonal autocovariance for $h_1 h_2 \le 0$ and unsigned erratum -/

private lemma nonpos_mul_quadrants {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    (0 ≤ h₁ ∧ h₂ ≤ 0) ∨ (h₁ ≤ 0 ∧ 0 ≤ h₂) := by
  rcases le_or_gt 0 h₁ with hh₁ | hh₁
  · rcases eq_or_lt_of_le hh₁ with rfl | hh₁_pos
    · exact (le_total h₂ 0).imp (fun h ↦ ⟨le_rfl, h⟩) (fun h ↦ ⟨le_rfl, h⟩)
    · exact Or.inl ⟨hh₁, nonpos_of_mul_nonpos_right hh hh₁_pos⟩
  · exact Or.inr ⟨hh₁.le, nonneg_of_mul_nonpos_right hh hh₁⟩

private lemma intervalIntegral_swap_symm (f : ℝ × ℝ → ℂ) (hf : Continuous f) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2), f (x, y)) =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), ∫ x in (-1 / 2 : ℝ)..(1 / 2), f (x, y) :=
  intervalIntegral_intervalIntegral_swap ((hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma isPlanarStationary_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ × ℤ → Ω → ℝ} (hX : IsPlanarStationary X P) :
    IsPlanarStationary (fun p ↦ X (p.2, p.1)) P := by
  refine ⟨fun p ↦ hX.memLp (p.2, p.1), fun p ↦ hX.integral_eq (p.2, p.1), fun p h ↦ ?_⟩
  exact hX.cov_sub_eq (p.2, p.1) (h.2, h.1)

private lemma isPlanarWhiteNoise_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σSq : ℝ} {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε σSq P) :
    IsPlanarWhiteNoise (fun p ↦ ε (p.2, p.1)) σSq P :=
  ⟨fun p ↦ hε.memLp (p.2, p.1), fun p ↦ hε.integral_eq_zero (p.2, p.1),
    fun p ↦ hε.variance_eq (p.2, p.1),
    fun _ _ hpq ↦ hε.cov_eq_zero fun h ↦ hpq (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)⟩

private lemma isPlanarARSol_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarARSol b a c (fun p ↦ ε (p.2, p.1)) (fun p ↦ X (p.2, p.1)) P := by
  rw [isPlanarARSol_iff]; intro i j; filter_upwards [hsol j i] with ω hω; linarith

section AntiDiagonalAutocovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

private lemma planarAutocov_nat_neg_nat_of_ne_zero_snd
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (hb : b ≠ 0)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) (n₁ n₂ : ℕ) :
    planarAutocov X P ((n₁ : ℤ), -(n₂ : ℤ)) =
      (planarAlpha a b c) ^ n₁ * (planarBeta a b c) ^ n₂ * σSq /
        Real.sqrt (planarDiscriminant a b c) := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hrel := planarAlpha_sub_sub_mul_planarBeta_eq hf₁ hf₂ hf₃ hf₄
  induction n₁ generalizing n₂ with
  | zero =>
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using
      planarAutocov_zero_fst_of_planarDiscriminant_pos hD hε hX hsol (-(n₂ : ℤ))
  | succ n₁ ih₁ =>
    induction n₂ with
    | zero =>
      have h0 := planarAutocov_zero_snd_of_planarDiscriminant_pos hD hε hX hsol (((n₁ + 1 : ℕ) : ℤ))
      simpa only [Nat.cast_zero, neg_zero, Int.natAbs_natCast, pow_zero, mul_one] using h0
    | succ n₂ ih₂ =>
      have hyw := planarAutocov_yuleWalker_step hX hε hsol
        (h₁ := ((n₁ + 1 : ℕ) : ℤ)) (h₂ := -(n₂ : ℤ))
        (Or.inl ⟨by omega, mul_pos hf₁ hf₃, mul_pos hf₂ hf₄⟩)
      rw [show (((n₁ + 1 : ℕ) : ℤ) - 1) = (n₁ : ℤ) by omega,
        show (-(n₂ : ℤ) - 1) = -(((n₂ + 1 : ℕ) : ℤ)) by omega,
        ih₂, ih₁ n₂, ih₁ (n₂ + 1)] at hyw
      apply mul_left_cancel₀ hb
      have hlin : b * planarAutocov X P (((n₁ + 1 : ℕ) : ℤ), -(((n₂ + 1 : ℕ) : ℤ))) =
          (planarAlpha a b c) ^ n₁ * (planarBeta a b c) ^ n₂ * σSq /
            Real.sqrt (planarDiscriminant a b c) *
            (planarAlpha a b c - a - c * planarBeta a b c) := by
        rw [pow_succ (planarAlpha a b c) n₁, pow_succ (planarBeta a b c) n₂] at hyw
        linear_combination -hyw
      rw [hlin, hrel, pow_succ, pow_succ]; ring

private lemma planarAutocov_eq_mul_pow_case1
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (hb : b ≠ 0)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) =
      (planarAlpha a b c) ^ h₁.natAbs * (planarBeta a b c) ^ h₂.natAbs * σSq /
        Real.sqrt (planarDiscriminant a b c) := by
  rcases nonpos_mul_quadrants hh with ⟨hh₁, hh₂⟩ | ⟨hh₁, hh₂⟩
  · obtain ⟨n₁, rfl⟩ : ∃ n₁ : ℕ, h₁ = (n₁ : ℤ) := ⟨h₁.toNat, by omega⟩
    obtain ⟨n₂, rfl⟩ : ∃ n₂ : ℕ, h₂ = -(n₂ : ℤ) := ⟨(-h₂).toNat, by omega⟩
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using
      planarAutocov_nat_neg_nat_of_ne_zero_snd hf₁ hf₂ hf₃ hf₄ hb hX hε hsol n₁ n₂
  · obtain ⟨n₁, rfl⟩ : ∃ n₁ : ℕ, h₁ = -(n₁ : ℤ) := ⟨(-h₁).toNat, by omega⟩
    obtain ⟨n₂, rfl⟩ : ∃ n₂ : ℕ, h₂ = (n₂ : ℤ) := ⟨h₂.toNat, by omega⟩
    have hneg : ((-(n₁ : ℤ), (n₂ : ℤ)) : ℤ × ℤ) = -(((n₁ : ℤ), -(n₂ : ℤ)) : ℤ × ℤ) := by
      ext <;> simp
    rw [hneg, hX.planarAutocov_neg]
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using
      planarAutocov_nat_neg_nat_of_ne_zero_snd hf₁ hf₂ hf₃ hf₄ hb hX hε hsol n₁ n₂

private lemma planarAutocov_eq_mul_pow_case2
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (ha : a ≠ 0)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) =
      (planarAlpha a b c) ^ h₁.natAbs * (planarBeta a b c) ^ h₂.natAbs * σSq /
        Real.sqrt (planarDiscriminant a b c) := by
  have hf₁' : 0 < planarFactor1 b a c := by simp only [planarFactor1_apply] at hf₁ ⊢; linarith
  have hf₂' : 0 < planarFactor2 b a c := by
    simp only [planarFactor2_apply, planarFactor3_apply] at hf₃ ⊢; linarith
  have hf₃' : 0 < planarFactor3 b a c := by
    simp only [planarFactor3_apply, planarFactor2_apply] at hf₂ ⊢; linarith
  have hf₄' : 0 < planarFactor4 b a c := by simp only [planarFactor4_apply] at hf₄ ⊢; linarith
  have hswap := planarAutocov_eq_mul_pow_case1 hf₁' hf₂' hf₃' hf₄' ha
    (isPlanarStationary_swap hX) (isPlanarWhiteNoise_swap hε) (isPlanarARSol_swap hsol)
    (h₁ := h₂) (h₂ := h₁) (by rwa [mul_comm])
  have hD_swap : planarDiscriminant b a c = planarDiscriminant a b c := by
    simp only [planarDiscriminant_apply]; ring
  have hα_swap : planarAlpha b a c = planarBeta a b c := by
    simp only [planarAlpha_apply, planarBeta_apply, hD_swap]
    rw [show 1 + b ^ 2 - a ^ 2 - c ^ 2 = 1 - a ^ 2 + b ^ 2 - c ^ 2 by ring,
      show 2 * (b + a * c) = 2 * (a * c + b) by ring]
  have hβ_swap : planarBeta b a c = planarAlpha a b c := by
    simp only [planarBeta_apply, planarAlpha_apply, hD_swap]
    rw [show 1 - b ^ 2 + a ^ 2 - c ^ 2 = 1 + a ^ 2 - b ^ 2 - c ^ 2 by ring,
      show 2 * (b * c + a) = 2 * (a + b * c) by ring]
  change planarAutocov X P (h₁, h₂) = _ at hswap
  rw [hswap, hα_swap, hβ_swap, hD_swap]; ring

private lemma planarAutocov_eq_zero_of_zero_zero_of_mul_neg
    {c : ℝ} (hD : 0 < planarDiscriminant 0 0 c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol 0 0 c ε X P) {h₁ h₂ : ℤ} (hh : h₁ * h₂ < 0) :
    planarAutocov X P (h₁, h₂) = 0 := by
  have hne : h₂ - h₁ ≠ 0 := fun h0 ↦
    not_le_of_gt hh (sub_eq_zero.mp h0 ▸ mul_self_nonneg h₁)
  apply Complex.ofReal_inj.mp
  rw [planarAutocov_eq_spectral_intervalIntegral_of_planarDiscriminant_pos hD hε hX hsol h₁ h₂,
    Complex.ofReal_zero]
  have hF_cont : Continuous (fun q : ℝ × ℝ ↦
      (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (h₁ * q.1 + h₂ * q.2)) /
        (planarDenom 0 0 c q : ℂ)) :=
    Continuous.div (by fun_prop) (Complex.continuous_ofReal.comp (continuous_planarDenom 0 0 c))
      fun q ↦ Complex.ofReal_ne_zero.mpr (planarDenom_pos_of_planarDiscriminant_pos hD q).ne'
  rw [intervalIntegral_swap_symm _ hF_cont]
  let g₃ : ℝ → ℂ := fun ν₃ ↦
    Complex.exp (2 * Real.pi * Complex.I * h₁ * ν₃) / (planarDenom 0 0 c (ν₃, 0) : ℂ)
  have hg₃_per : Function.Periodic g₃ 1 := fun ν₃ ↦ by
    dsimp only [g₃]
    have hsplit : 2 * Real.pi * Complex.I * h₁ * (((ν₃ + 1 : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * h₁ * (ν₃ : ℂ) + h₁ * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      planarDenom_add_one_fst 0 0 c (ν₃, 0)]
  have hden_sum (ν₁ ν₂ : ℝ) : planarDenom 0 0 c (ν₁, ν₂) = planarDenom 0 0 c (ν₁ + ν₂, 0) := by
    simp only [planarDenom_apply, planarCharPoly_apply, Complex.ofReal_zero, zero_mul, sub_zero,
      add_zero, Complex.ofReal_add]
  let J₃ : ℂ := ∫ ν₃ in (-1 / 2 : ℝ)..(1 / 2), g₃ ν₃
  have hinner (ν₂ : ℝ) :
      (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2),
        (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) /
          (planarDenom 0 0 c (ν₁, ν₂) : ℂ)) =
      (σSq : ℂ) * J₃ * Complex.exp (2 * Real.pi * Complex.I * ((h₂ - h₁ : ℤ) : ℂ) * ν₂) := by
    have hpt (ν₁ : ℝ) :
        (σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) /
            (planarDenom 0 0 c (ν₁, ν₂) : ℂ) =
          ((σSq : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((h₂ - h₁ : ℤ) : ℂ) * ν₂)) *
            g₃ (ν₁ + ν₂) := by
      dsimp only [g₃]
      rw [hden_sum ν₁ ν₂, mul_div_assoc', mul_assoc (σSq : ℂ), ← Complex.exp_add]
      congr 3; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right g₃ ν₂]
    have hper := hg₃_per.intervalIntegral_add_eq (-1 / 2 + ν₂) (-1 / 2)
    rw [show (-1 / 2 + ν₂) + 1 = 1 / 2 + ν₂ by ring,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hper
    rw [hper]; dsimp only [J₃]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have hint_zero :
      (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((h₂ - h₁ : ℤ) : ℂ) * ν₂)) = 0 := by
    have h0 := integral_exp_div_sub_mul_exp (A := 1) (B := 0) (by simp) (h₂ - h₁)
    simp only [zero_mul, sub_zero, div_one, norm_zero, norm_one, zero_lt_one, ↓reduceIte,
      one_zpow, one_mul] at h0
    rw [h0]
    split_ifs with hle
    · exact zero_zpow _ (neg_ne_zero.mpr hne)
    · rfl
  rw [hint_zero, mul_zero]

private lemma planarAutocov_eq_mul_pow_case3
    {c : ℝ} (hD : 0 < planarDiscriminant 0 0 c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol 0 0 c ε X P) {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) =
      (planarAlpha 0 0 c) ^ h₁.natAbs * (planarBeta 0 0 c) ^ h₂.natAbs * σSq /
        Real.sqrt (planarDiscriminant 0 0 c) := by
  rcases eq_or_lt_of_le hh with hzero | hneg
  · rcases mul_eq_zero.mp hzero with rfl | rfl
    · simpa using planarAutocov_zero_fst_of_planarDiscriminant_pos hD hε hX hsol h₂
    · simpa using planarAutocov_zero_snd_of_planarDiscriminant_pos hD hε hX hsol h₁
  · have hh₁_ne : h₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h0 ↦ by simp [h0] at hneg
    have hα0 : planarAlpha 0 0 c = 0 := by simp [planarAlpha_apply]
    rw [planarAutocov_eq_zero_of_zero_zero_of_mul_neg hD hX hε hsol hneg, hα0,
      zero_pow hh₁_ne, zero_mul, zero_mul, zero_div]

/-- **Multiplicative anti-diagonal autocovariance under causality.** Under
$f_1, f_2, f_3, f_4 > 0$, any wide-sense stationary planar AR(1) solution $X$ driven by planar
white noise $\epsilon$ with variance $\sigma^2$ satisfies
$\gamma_X(h_1, h_2) = \alpha^{|h_1|} \beta^{|h_2|} \sigma^2 / \sqrt{D}$
for all integer lags $(h_1, h_2) \in \mathbb{Z}^2$ with $h_1 h_2 \le 0$. -/
theorem planarAutocov_eq_mul_pow_of_mul_nonpos
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) =
      (planarAlpha a b c) ^ h₁.natAbs * (planarBeta a b c) ^ h₂.natAbs * σSq /
        Real.sqrt (planarDiscriminant a b c) := by
  by_cases hb : b ≠ 0
  · exact planarAutocov_eq_mul_pow_case1 hf₁ hf₂ hf₃ hf₄ hb hX hε hsol hh
  · push Not at hb
    by_cases ha : a ≠ 0
    · exact planarAutocov_eq_mul_pow_case2 hf₁ hf₂ hf₃ hf₄ ha hX hε hsol hh
    · push Not at ha; subst ha hb
      exact planarAutocov_eq_mul_pow_case3
        (planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄) hX hε hsol hh

/-- Convenience wrapper for `planarAutocov_eq_mul_pow_of_mul_nonpos` taking
`IsPlanarCausalCoeffs a b c`. -/
theorem planarAutocov_eq_mul_pow_of_mul_nonpos_of_isPlanarCausalCoeffs
    (hc : IsPlanarCausalCoeffs a b c) (hX : IsPlanarStationary X P)
    (hε : IsPlanarWhiteNoise ε σSq P) (hsol : IsPlanarARSol a b c ε X P)
    {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) =
      (planarAlpha a b c) ^ h₁.natAbs * (planarBeta a b c) ^ h₂.natAbs * σSq /
        Real.sqrt (planarDiscriminant a b c) := by
  rw [isPlanarCausalCoeffs_iff] at hc
  exact planarAutocov_eq_mul_pow_of_mul_nonpos hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hX hε hsol hh

/-- Anti-diagonal autocovariance factorization
$\gamma_X(h_1, h_2) \gamma_X(0, 0) = \gamma_X(h_1, 0) \gamma_X(0, h_2)$
for all $h_1, h_2 \in \mathbb{Z}$ with $h_1 h_2 \le 0$ under $f_1, f_2, f_3, f_4 > 0$. -/
theorem planarAutocov_mul_zero_zero_eq_of_mul_nonpos
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) {h₁ h₂ : ℤ} (hh : h₁ * h₂ ≤ 0) :
    planarAutocov X P (h₁, h₂) * planarAutocov X P (0, 0) =
      planarAutocov X P (h₁, 0) * planarAutocov X P (0, h₂) := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  rw [planarAutocov_eq_mul_pow_of_mul_nonpos hf₁ hf₂ hf₃ hf₄ hX hε hsol hh,
    planarAutocov_zero_zero_of_planarDiscriminant_pos hD hε hX hsol,
    planarAutocov_zero_snd_of_planarDiscriminant_pos hD hε hX hsol h₁,
    planarAutocov_zero_fst_of_planarDiscriminant_pos hD hε hX hsol h₂]; ring

/-- Unit anti-diagonal autocovariance factorization
$\gamma_X(1, -1) \gamma_X(0, 0) = \gamma_X(1, 0) \gamma_X(0, 1)$
under $f_1, f_2, f_3, f_4 > 0$. -/
theorem planarAutocov_one_neg_one_mul_zero_zero
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    (hX : IsPlanarStationary X P) (hε : IsPlanarWhiteNoise ε σSq P)
    (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P (1, -1) * planarAutocov X P (0, 0) =
      planarAutocov X P (1, 0) * planarAutocov X P (0, 1) := by
  have hprod := planarAutocov_mul_zero_zero_eq_of_mul_nonpos hf₁ hf₂ hf₃ hf₄ hX hε hsol
    (h₁ := 1) (h₂ := -1) (by omega)
  have heven : planarAutocov X P (0, -1) = planarAutocov X P (0, 1) := by
    simpa using hX.planarAutocov_neg (0, 1)
  rwa [heven] at hprod

/-- Convenience wrapper for `planarAutocov_one_neg_one_mul_zero_zero` taking
`IsPlanarCausalCoeffs a b c`. -/
theorem planarAutocov_one_neg_one_mul_zero_zero_of_isPlanarCausalCoeffs
    (hc : IsPlanarCausalCoeffs a b c) (hX : IsPlanarStationary X P)
    (hε : IsPlanarWhiteNoise ε σSq P) (hsol : IsPlanarARSol a b c ε X P) :
    planarAutocov X P (1, -1) * planarAutocov X P (0, 0) =
      planarAutocov X P (1, 0) * planarAutocov X P (0, 1) := by
  rw [isPlanarCausalCoeffs_iff] at hc
  exact planarAutocov_one_neg_one_mul_zero_zero hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hX hε hsol

end AntiDiagonalAutocovariance

/-- Genuine Gaussian stationary counterexample at $(a, b, c, \sigma^2) = (-1/2, 1/4, 0, 1)$ and
$(h_1, h_2) = (1, -1)$ showing that the unsigned expression
$|\alpha|^{|h_1|} |\beta|^{|h_2|} \sigma^2 / \sqrt{D}$ strictly disagrees with
$\gamma_X(h_1, h_2)$ when $\alpha$ and $\beta$ have opposite signs. -/
theorem planarAutocov_unsigned_erratum_counterexample :
    0 < planarFactor1 (-1 / 2) (1 / 4) 0 ∧
      0 < planarFactor2 (-1 / 2) (1 / 4) 0 ∧
      0 < planarFactor3 (-1 / 2) (1 / 4) 0 ∧
      0 < planarFactor4 (-1 / 2) (1 / 4) 0 ∧
      0 < (1 : ℝ) ∧
      (1 : ℤ) * (-1 : ℤ) ≤ 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ε X : ℤ × ℤ → Ω → ℝ),
        IsGaussianProcess X P ∧
          IsPlanarWhiteNoise ε 1 P ∧
          IsPlanarStationary X P ∧
          IsPlanarARSol (-1 / 2) (1 / 4) 0 ε X P ∧
          planarAutocov X P (1, -1) ≠
            |planarAlpha (-1 / 2) (1 / 4) 0| ^ (1 : ℤ).natAbs *
              |planarBeta (-1 / 2) (1 / 4) 0| ^ (-1 : ℤ).natAbs * 1 /
              Real.sqrt (planarDiscriminant (-1 / 2) (1 / 4) 0) := by
  have hf₁ : 0 < planarFactor1 (-1 / 2) (1 / 4) 0 := by rw [planarFactor1_apply]; norm_num
  have hf₂ : 0 < planarFactor2 (-1 / 2) (1 / 4) 0 := by rw [planarFactor2_apply]; norm_num
  have hf₃ : 0 < planarFactor3 (-1 / 2) (1 / 4) 0 := by rw [planarFactor3_apply]; norm_num
  have hf₄ : 0 < planarFactor4 (-1 / 2) (1 / 4) 0 := by rw [planarFactor4_apply]; norm_num
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  refine ⟨hf₁, hf₂, hf₃, hf₄, one_pos, by omega, ?_⟩
  obtain ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol, _, _, hgp_sum, _⟩ :=
    exists_jointly_gaussian_stationary_planarARSol
      (a := -1 / 2) (b := 1 / 4) (c := 0) (σSq := 1) one_pos hD
  have hgp_X : IsGaussianProcess X P := hgp_sum.of_isGaussianProcess fun p ↦
    ⟨{Sum.inl p}, ContinuousLinearMap.proj (R := ℝ) ⟨Sum.inl p, Finset.mem_singleton_self _⟩,
      fun _ ↦ rfl⟩
  refine ⟨Ω, mΩ, P, hP, ε, X, hgp_X, hε, hX, hsol, ?_⟩
  rw [planarAutocov_eq_mul_pow_of_mul_nonpos hf₁ hf₂ hf₃ hf₄ hX hε hsol
    (h₁ := 1) (h₂ := -1) (by omega)]
  have hsqrt_pos : 0 < Real.sqrt (planarDiscriminant (-1 / 2) (1 / 4) 0) := Real.sqrt_pos.mpr hD
  have hα_neg : planarAlpha (-1 / 2) (1 / 4) 0 < 0 := by
    rw [planarAlpha_eq_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄]
    exact div_neg_of_neg_of_pos (by norm_num)
      (add_pos (one_add_sq_sub_sq_sub_sq_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄) hsqrt_pos)
  have hβ_pos : 0 < planarBeta (-1 / 2) (1 / 4) 0 := by
    rw [planarBeta_eq_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄]
    exact div_pos (by norm_num)
      (add_pos (one_sub_sq_add_sq_sub_sq_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄) hsqrt_pos)
  simp only [Int.natAbs_neg, Int.natAbs_one, pow_one, mul_one]
  have hlhs_neg : planarAlpha (-1 / 2) (1 / 4) 0 * planarBeta (-1 / 2) (1 / 4) 0 /
      Real.sqrt (planarDiscriminant (-1 / 2) (1 / 4) 0) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hα_neg hβ_pos) hsqrt_pos
  have hrhs_pos : 0 < |planarAlpha (-1 / 2) (1 / 4) 0| * |planarBeta (-1 / 2) (1 / 4) 0| /
      Real.sqrt (planarDiscriminant (-1 / 2) (1 / 4) 0) :=
    div_pos (mul_pos (abs_pos.mpr hα_neg.ne) (abs_pos.mpr hβ_pos.ne')) hsqrt_pos
  linarith

end Papers.arxiv_2402_01563
