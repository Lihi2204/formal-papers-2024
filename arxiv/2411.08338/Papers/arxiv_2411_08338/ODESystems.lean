module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Quantile

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Probability.Distributions.FoldedNormal.Moments

/-!
# ODE Benchmark Systems and Posterior Predictive Quantification (`arXiv:2411.08338v1`, Section 3)

Formalization of the posterior predictive error quantification formulas and the two ordinary
differential equation benchmark systems studied in Section 3 of Yuto Miyatake, Kaoru Irie, and
Takeru Matsuda, *Quantifying uncertainty in the numerical integration of evolution equations based
on Bayesian isotonic regression* (`arXiv:2411.08338v1`).

1. **Posterior Predictive Quantification for Residuals and Discretization Errors**:
   - Noise-removed discretization error variance $\sigma_i^2 - \gamma^2$ and standard deviation
     $\sqrt{\sigma_i^2 - \gamma^2}$, variance decomposition $\gamma^2 + (\sqrt{\sigma_i^2 -
     \gamma^2})^2 = \sigma_i^2$, and preservation of monotonicity across time indices.
   - Exact central folded-normal (half-normal) laws `foldedNormalMeasure 0 s` for the absolute
     residual $|r_i|$ with $r_i \sim \mathrm{N}(0, \sigma_i^2)$ and the absolute discretization
     error $|\xi_i|$ with $\xi_i \sim \mathrm{N}(0, \sigma_i^2 - \gamma^2)$, closed-form means
     $s \sqrt{2 / \pi}$, exact $(1 - \alpha)$ one-sided and equal-tailed credible interval coverage
     for $\alpha \in (0, 1)$ (specialized to $95\%$ and $90\%$), and the degenerate Dirac limit at
     the boundary $\sigma_i^2 = \gamma^2$.
2. **Section 3.1 — FitzHugh–Nagumo System and Explicit Euler Integration**:
   - Smooth planar FitzHugh–Nagumo vector field on `EuclideanSpace ℝ (Fin 2)`, initial state
     $(1, -1)$, benchmark parameters $(a, b, c) = (1/5, 1/5, 3)$, continuous linear coordinate
     observation operators $\mathcal{O}([V, R]) = V$ and $\mathcal{O}([V, R]) = R$, explicit Euler
     step and rollout, and exact step alignment of the $226$ observation times $t_i = 5 + i / 5$.
3. **Section 3.2 — Planar Kepler Equation, Conservation Laws, and Symplectic Euler Integration**:
   - Planar Kepler force, vector field, Hamiltonian energy, and angular momentum on
     `EuclideanSpace ℝ (Fin 2)`, with exact conservation along collision-free differentiable
     trajectories.
   - Pericenter initial conditions parameterized by eccentricity $e \in [0, 1)$, matching
     $(2/5, 0, 0, 2)$ at $e = 3/5$, energy $-1/2$, angular momentum $\sqrt{1 - e^2}$, and exact
     agreement with `TauCeti.keplerPeriapsisRadius` ($1 - e$) and `TauCeti.keplerApoapsisRadius`
     ($1 + e$).
   - Symplectic Euler time stepping via `SeparableSplitting`, symmetric Fréchet derivative of the
     Kepler force away from collision, exact Fréchet symplecticity, nonlinear speed observation
     operator $\mathcal{O}(q, p) = \sqrt{p_1^2 + p_2^2} = \|p\|$, and observation grid alignment.

## Main declarations

- **Posterior Predictive Quantification**:
  - `discretizationErrorVar`, `discretizationErrorStd`,
    `discretizationErrorVar_nonneg`, `discretizationErrorVar_pos`,
    `discretizationErrorStd_nonneg`, `discretizationErrorStd_pos`,
    `discretizationErrorStd_of_le`, `sq_discretizationErrorStd`,
    `add_sq_discretizationErrorStd`, `monotone_sqrt_comp`,
    `monotone_discretizationErrorVar`, `monotone_discretizationErrorStd`.
  - `hasLaw_abs_residual`, `integral_abs_residual`,
    `quantile_abs_residual_eq_gaussianReal`, `measureReal_abs_residual_le_quantile`,
    `measureReal_abs_residual_mem_Icc_quantile`,
    `measureReal_abs_residual_le_quantile_ninetyFive`,
    `measureReal_abs_residual_mem_Icc_quantile_ninetyFive`,
    `measureReal_abs_residual_le_quantile_ninety`,
    `measureReal_abs_residual_mem_Icc_quantile_ninety`.
  - `hasLaw_abs_discretizationError`, `integral_abs_discretizationError`,
    `quantile_abs_discretizationError_eq_gaussianReal`,
    `measureReal_abs_discretizationError_le_quantile`,
    `measureReal_abs_discretizationError_mem_Icc_quantile`,
    `measureReal_abs_discretizationError_le_quantile_ninetyFive`,
    `measureReal_abs_discretizationError_mem_Icc_quantile_ninetyFive`,
    `measureReal_abs_discretizationError_le_quantile_ninety`,
    `measureReal_abs_discretizationError_mem_Icc_quantile_ninety`,
    `discretizationErrorVar_toNNReal_of_eq`, `gaussianReal_zero_zero_map_abs`,
    `gaussianReal_discretizationError_map_abs_of_eq`,
    `hasLaw_abs_discretizationError_of_eq`.
- **Section 3.1 — FitzHugh–Nagumo System**:
  - `fitzHughNagumoField`, `fitzHughNagumoInit`,
    `fnParamA`, `fnParamB`, `fnParamC`,
    `contDiff_fitzHughNagumoField`, `fnObserveV`,
    `fnObserveR`, `explicitEulerStep`,
    `explicitEulerRollout`, `fnNoiseVar`,
    `fnStepSize`, `fnObsTime`,
    `strictMono_fnObsTime`, `fnObsTime_eq_eulerGrid`.
- **Section 3.2 — Planar Kepler System**:
  - `sq_zero_add_sq_one_eq_norm_sq`, `rpow_three_halves_sq_zero_add_sq_one`,
    `keplerForce`, `keplerField`, `keplerHamiltonian`, `keplerAngularMomentum`,
    `hasDerivAt_keplerHamiltonian`, `hasDerivAt_keplerAngularMomentum`,
    `hasDerivAt_keplerHamiltonian_and_angularMomentum`.
  - `keplerPericenterInit`, `keplerHamiltonian_pericenterInit`,
    `keplerAngularMomentum_pericenterInit`, `keplerPeriapsisRadius_pericenterInit`,
    `keplerApoapsisRadius_pericenterInit`.
  - `keplerStepSize`, `keplerSymplecticEulerPQ`,
    `keplerSymplecticEulerKickDriftPQ`, `isConsistentWeights_keplerSymplecticEuler`,
    `hasFDerivAt_keplerForce`, `differentiableAt_keplerForce`,
    `fderiv_keplerForce_symm`, `isSymplecticFDerivAt_keplerSymplecticEulerPQ`,
    `isSymplecticFDerivAt_keplerSymplecticEulerPQ_pericenterInit`,
    `isSymplecticFDerivAt_keplerSymplecticEulerKickDriftPQ`,
    `not_isSymplecticFDerivAt_keplerSymplecticEulerPQ_of_collision`,
    `keplerVelocityObs`, `not_exists_linearMap_keplerVelocityObs`,
    `keplerObsTime`, `strictMono_keplerObsTime`,
    `keplerObsTime_eq_symplecticEulerGrid`.

## Source correspondence

- Section 3, predictive standard deviations and folded-normal credible intervals
  (`Bayes_v1.tex`, lines 676–692, 811–815, 881–885, 944–952, 1013–1021, 1122–1126, 1184–1192):
  `discretizationErrorVar`, `discretizationErrorStd`, `hasLaw_abs_residual`,
  `hasLaw_abs_discretizationError`, `measureReal_abs_residual_le_quantile`,
  `measureReal_abs_residual_mem_Icc_quantile`,
  `measureReal_abs_discretizationError_le_quantile`,
  `measureReal_abs_discretizationError_mem_Icc_quantile`.
- Section 3.1, FitzHugh–Nagumo benchmark (`Bayes_v1.tex`, lines 638–668):
  `fitzHughNagumoField`, `fitzHughNagumoInit`, `fnObserveV`, `fnObserveR`,
  `explicitEulerStep`, `explicitEulerRollout`, `fnObsTime`.
- Section 3.2, Kepler benchmark (`Bayes_v1.tex`, lines 1024–1059):
  `keplerForce`, `keplerField`, `keplerHamiltonian`, `keplerAngularMomentum`,
  `keplerPericenterInit`, `keplerSymplecticEulerPQ`, `keplerVelocityObs`, `keplerObsTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08338

/-! ### 1. Posterior Predictive Quantification for Residuals and Discretization Errors -/

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped InnerProductSpace NNReal RealInnerProductSpace

/-- Noise-removed univariate discretization error variance $\sigma_i^2 - \gamma^2$ recovering the
variance of the true error $\xi_i = \mathcal{O}(x(t_i)) - \mathcal{O}(x_i)$ from the residual
variance $\sigma_i^2$ and observation noise variance $\gamma^2$. -/
def discretizationErrorVar (γSq σSq : ℝ) : ℝ := σSq - γSq

lemma discretizationErrorVar_def (γSq σSq : ℝ) :
    discretizationErrorVar γSq σSq = σSq - γSq := by rfl

@[simp, grind =]
theorem discretizationErrorVar_self (γSq : ℝ) :
    discretizationErrorVar γSq γSq = 0 := sub_self γSq

/-- When the residual variance dominates the observation noise variance ($\gamma^2 \le \sigma^2$),
the discretization error variance $\sigma^2 - \gamma^2$ is nonnegative. -/
theorem discretizationErrorVar_nonneg {γSq σSq : ℝ} (h : γSq ≤ σSq) :
    0 ≤ discretizationErrorVar γSq σSq := sub_nonneg.mpr h

/-- When $\gamma^2 < \sigma^2$, the discretization error variance is strictly positive. -/
theorem discretizationErrorVar_pos {γSq σSq : ℝ} (h : γSq < σSq) :
    0 < discretizationErrorVar γSq σSq := sub_pos.mpr h

/-- Noise-removed univariate discretization error standard deviation $\sqrt{\sigma_i^2 - \gamma^2}$
quantifying the scale of the discretization error after removing observation noise. -/
noncomputable def discretizationErrorStd (γSq σSq : ℝ) : ℝ := Real.sqrt (σSq - γSq)

lemma discretizationErrorStd_def (γSq σSq : ℝ) :
    discretizationErrorStd γSq σSq = Real.sqrt (σSq - γSq) := by rfl

/-- The discretization error standard deviation is the square root of `discretizationErrorVar`. -/
theorem discretizationErrorStd_eq_sqrt_var (γSq σSq : ℝ) :
    discretizationErrorStd γSq σSq = Real.sqrt (discretizationErrorVar γSq σSq) := by
  rw [discretizationErrorStd_def, discretizationErrorVar_def]

@[simp, grind =]
theorem discretizationErrorStd_self (γSq : ℝ) :
    discretizationErrorStd γSq γSq = 0 := by
  rw [discretizationErrorStd_def, sub_self, Real.sqrt_zero]

/-- Below or at the noise floor $\sigma^2 \le \gamma^2$, `discretizationErrorStd` vanishes. -/
theorem discretizationErrorStd_of_le {γSq σSq : ℝ} (h : σSq ≤ γSq) :
    discretizationErrorStd γSq σSq = 0 := by
  rw [discretizationErrorStd_def, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]

/-- The discretization error standard deviation is everywhere nonnegative. -/
theorem discretizationErrorStd_nonneg (γSq σSq : ℝ) :
    0 ≤ discretizationErrorStd γSq σSq := Real.sqrt_nonneg _

/-- When $\gamma^2 < \sigma^2$, the discretization error standard deviation is strictly positive. -/
theorem discretizationErrorStd_pos {γSq σSq : ℝ} (h : γSq < σSq) :
    0 < discretizationErrorStd γSq σSq :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

/-- Squaring `discretizationErrorStd` on the valid domain $\gamma^2 \le \sigma^2$ recovers
`discretizationErrorVar`. -/
theorem sq_discretizationErrorStd {γSq σSq : ℝ} (h : γSq ≤ σSq) :
    (discretizationErrorStd γSq σSq) ^ 2 = discretizationErrorVar γSq σSq :=
  Real.sq_sqrt (sub_nonneg.mpr h)

/-- Additive variance decomposition $\gamma^2 + (\sqrt{\sigma^2 - \gamma^2})^2 = \sigma^2$ on the
isotonic support $\gamma^2 \le \sigma^2$. -/
theorem add_sq_discretizationErrorStd {γSq σSq : ℝ} (h : γSq ≤ σSq) :
    γSq + (discretizationErrorStd γSq σSq) ^ 2 = σSq := by
  rw [sq_discretizationErrorStd h, discretizationErrorVar_def, add_sub_cancel]

section Monotonicity

variable {ι : Type*} [Preorder ι]

/-- Monotonicity of residual variances $\sigma_i^2$ implies monotonicity of residual standard
deviations $\sigma_i = \sqrt{\sigma_i^2}$. -/
theorem monotone_sqrt_comp {σSq : ι → ℝ} (hσ : Monotone σSq) :
    Monotone (fun i ↦ Real.sqrt (σSq i)) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (hσ hij)

/-- Monotonicity of residual variances $\sigma_i^2$ implies monotonicity of noise-removed
discretization error variances $\sigma_i^2 - \gamma^2$. -/
theorem monotone_discretizationErrorVar {σSq : ι → ℝ} (γSq : ℝ) (hσ : Monotone σSq) :
    Monotone (fun i ↦ discretizationErrorVar γSq (σSq i)) :=
  fun _ _ hij ↦ sub_le_sub_right (hσ hij) γSq

/-- Monotonicity of residual variances $\sigma_i^2$ implies monotonicity of noise-removed
discretization error standard deviations $\sqrt{\sigma_i^2 - \gamma^2}$. -/
theorem monotone_discretizationErrorStd {σSq : ι → ℝ} (γSq : ℝ) (hσ : Monotone σSq) :
    Monotone (fun i ↦ discretizationErrorStd γSq (σSq i)) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (sub_le_sub_right (hσ hij) γSq)

end Monotonicity

section FoldedNormalPredictive

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Private helper: exact one-sided $(1 - \alpha)$ half-normal coverage for any random variable `Y`
with law `foldedNormalMeasure 0 s` at positive scale `0 < s`. -/
private lemma measureReal_le_quantile_foldedNormal_zero {Y : Ω → ℝ} {s α : ℝ}
    (hY : HasLaw Y (foldedNormalMeasure 0 s) P) (hs : 0 < s) (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | Y ω ≤ (foldedNormalMeasure 0 s).quantile (1 - α)} = 1 - α := by
  let _ : IsProbabilityMeasure (foldedNormalMeasure 0 s) :=
    isProbabilityMeasure_foldedNormalMeasure 0 hs
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [hY.measureReal_eq (p := fun y : ℝ ↦ y ≤ (foldedNormalMeasure 0 s).quantile (1 - α))
      measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real, cdf_quantile_foldedNormalMeasure hs h1α]

/-- Private helper: exact equal-tailed $(1 - \alpha)$ half-normal coverage for any random variable
`Y` with law `foldedNormalMeasure 0 s` at positive scale `0 < s`. -/
private lemma measureReal_mem_Icc_quantile_foldedNormal_zero {Y : Ω → ℝ} {s α : ℝ}
    (hY : HasLaw Y (foldedNormalMeasure 0 s) P) (hs : 0 < s) (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | Y ω ∈ Icc ((foldedNormalMeasure 0 s).quantile (α / 2))
        ((foldedNormalMeasure 0 s).quantile (1 - α / 2))} = 1 - α := by
  let μ := foldedNormalMeasure 0 s
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_foldedNormalMeasure 0 hs
  have hlo : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hhi : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hlt : α / 2 < 1 - α / 2 := by linarith [hα.2]
  have hq_le : μ.quantile (α / 2) ≤ μ.quantile (1 - α / 2) :=
    (strictMonoOn_quantile_foldedNormalMeasure hs hlo hhi hlt).le
  rw [hY.measureReal_eq
      (p := fun y : ℝ ↦ y ∈ Icc (μ.quantile (α / 2)) (μ.quantile (1 - α / 2))) measurableSet_Icc,
    show {x : ℝ | x ∈ Icc (μ.quantile (α / 2)) (μ.quantile (1 - α / 2))} =
      Icc (μ.quantile (α / 2)) (μ.quantile (1 - α / 2)) from rfl,
    ← measureReal_congr Ioc_ae_eq_Icc, Measure.measureReal_Ioc_eq_cdf_sub μ hq_le,
    cdf_quantile_foldedNormalMeasure hs hhi, cdf_quantile_foldedNormalMeasure hs hlo]
  ring

/-- For a centered Gaussian residual $R \sim \mathrm{N}(0, \sigma^2)$ with $0 < \sigma^2$, the
absolute residual $|R|$ follows the central folded-normal (half-normal) law with scale
$\sqrt{\sigma^2}$. -/
theorem hasLaw_abs_residual {R : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) :
    HasLaw (fun ω ↦ |R ω|) (foldedNormalMeasure 0 (Real.sqrt σSq)) P := by
  have hv : σSq.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ).ne'
  simpa only [Real.coe_toNNReal σSq hσ.le] using hR.abs_gaussianReal_foldedNormalMeasure hv

/-- Exact predictive mean $\mathbb{E}[|R|] = \sqrt{\sigma^2} \sqrt{2 / \pi}$ for a centered
Gaussian residual $R \sim \mathrm{N}(0, \sigma^2)$ with $0 < \sigma^2$. -/
theorem integral_abs_residual {R : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) :
    ∫ ω, |R ω| ∂P = Real.sqrt σSq * Real.sqrt (2 / Real.pi) := by
  have hs : 0 < Real.sqrt σSq := Real.sqrt_pos.mpr hσ
  rw [(hasLaw_abs_residual hσ hR).integral_foldedNormalMeasure hs]
  simp

/-- Closed-form expression for the $(1 - \alpha)$ half-normal quantile of $|R|$ in terms of the
standard Gaussian $(1 - \alpha / 2)$ quantile. -/
theorem quantile_abs_residual_eq_gaussianReal {σSq α : ℝ} (hσ : 0 < σSq)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    (foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (1 - α) =
      Real.sqrt σSq * (gaussianReal 0 1).quantile (1 - α / 2) := by
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [quantile_foldedNormalMeasure_zero_loc (Real.sqrt_pos.mpr hσ) h1α]
  congr 2
  ring

/-- Exact $(1 - \alpha)$ one-sided half-normal credible interval coverage for $|R|$ when
$R \sim \mathrm{N}(0, \sigma^2)$ with $0 < \sigma^2$ and $\alpha \in (0, 1)$. -/
theorem measureReal_abs_residual_le_quantile {R : Ω → ℝ} {σSq α : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | |R ω| ≤ (foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (1 - α)} = 1 - α :=
  measureReal_le_quantile_foldedNormal_zero (hasLaw_abs_residual hσ hR)
    (Real.sqrt_pos.mpr hσ) hα

/-- Exact $(1 - \alpha)$ equal-tailed credible interval coverage for $|R|$ when
$R \sim \mathrm{N}(0, \sigma^2)$ with $0 < \sigma^2$ and $\alpha \in (0, 1)$. -/
theorem measureReal_abs_residual_mem_Icc_quantile {R : Ω → ℝ} {σSq α : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | |R ω| ∈ Icc ((foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (α / 2))
        ((foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (1 - α / 2))} = 1 - α :=
  measureReal_mem_Icc_quantile_foldedNormal_zero (hasLaw_abs_residual hσ hR)
    (Real.sqrt_pos.mpr hσ) hα

/-- Exact $95\%$ ($\alpha = 1 / 20$) one-sided half-normal credible interval coverage for $|R|$. -/
theorem measureReal_abs_residual_le_quantile_ninetyFive {R : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) :
    P.real {ω | |R ω| ≤ (foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (19 / 20)} = 19 / 20 := by
  have h := measureReal_abs_residual_le_quantile hσ hR (α := 1 / 20) ⟨by norm_num, by norm_num⟩
  rwa [show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num] at h

/-- Exact $95\%$ ($\alpha = 1 / 20$) equal-tailed credible interval coverage for $|R|$. -/
theorem measureReal_abs_residual_mem_Icc_quantile_ninetyFive {R : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) :
    P.real {ω | |R ω| ∈ Icc ((foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (1 / 40))
        ((foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (39 / 40))} = 19 / 20 := by
  have h := measureReal_abs_residual_mem_Icc_quantile hσ hR (α := 1 / 20) ⟨by norm_num, by norm_num⟩
  rwa [show (1 : ℝ) - (1 / 20 : ℝ) / 2 = 39 / 40 by norm_num,
    show (1 / 20 : ℝ) / 2 = 1 / 40 by norm_num,
    show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num] at h

/-- Exact $90\%$ ($\alpha = 1 / 10$) one-sided half-normal credible interval coverage for $|R|$. -/
theorem measureReal_abs_residual_le_quantile_ninety {R : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) :
    P.real {ω | |R ω| ≤ (foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (9 / 10)} = 9 / 10 := by
  have h := measureReal_abs_residual_le_quantile hσ hR (α := 1 / 10) ⟨by norm_num, by norm_num⟩
  rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h

/-- Exact $90\%$ ($\alpha = 1 / 10$) equal-tailed credible interval coverage for $|R|$. -/
theorem measureReal_abs_residual_mem_Icc_quantile_ninety {R : Ω → ℝ} {σSq : ℝ} (hσ : 0 < σSq)
    (hR : HasLaw R (gaussianReal 0 σSq.toNNReal) P) :
    P.real {ω | |R ω| ∈ Icc ((foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (1 / 20))
        ((foldedNormalMeasure 0 (Real.sqrt σSq)).quantile (19 / 20))} = 9 / 10 := by
  have h := measureReal_abs_residual_mem_Icc_quantile hσ hR (α := 1 / 10) ⟨by norm_num, by norm_num⟩
  rwa [show (1 : ℝ) - (1 / 10 : ℝ) / 2 = 19 / 20 by norm_num,
    show (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num,
    show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h

/-- For a centered Gaussian discretization error $\xi \sim \mathrm{N}(0, \sigma^2 - \gamma^2)$ with
$\gamma^2 < \sigma^2$, the absolute error $|\xi|$ follows `foldedNormalMeasure 0` with scale
`discretizationErrorStd γSq σSq`. -/
theorem hasLaw_abs_discretizationError {ξ : Ω → ℝ} {γSq σSq : ℝ} (h : γSq < σSq)
    (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    HasLaw (fun ω ↦ |ξ ω|) (foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)) P := by
  rw [discretizationErrorStd_def]
  exact hasLaw_abs_residual (sub_pos.mpr h) hξ

/-- Exact predictive mean $\mathbb{E}[|\xi|] = \sqrt{\sigma^2 - \gamma^2} \sqrt{2 / \pi}$ for a
centered Gaussian discretization error $\xi \sim \mathrm{N}(0, \sigma^2 - \gamma^2)$ with
$\gamma^2 < \sigma^2$. -/
theorem integral_abs_discretizationError {ξ : Ω → ℝ} {γSq σSq : ℝ} (h : γSq < σSq)
    (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    ∫ ω, |ξ ω| ∂P = discretizationErrorStd γSq σSq * Real.sqrt (2 / Real.pi) := by
  rw [discretizationErrorStd_def]
  exact integral_abs_residual (sub_pos.mpr h) hξ

/-- Closed-form expression for the $(1 - \alpha)$ half-normal quantile of $|\xi|$ in terms of
`discretizationErrorStd γSq σSq` and the standard Gaussian $(1 - \alpha / 2)$ quantile. -/
theorem quantile_abs_discretizationError_eq_gaussianReal {γSq σSq α : ℝ} (h : γSq < σSq)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    (foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (1 - α) =
      discretizationErrorStd γSq σSq * (gaussianReal 0 1).quantile (1 - α / 2) := by
  rw [discretizationErrorStd_def]
  exact quantile_abs_residual_eq_gaussianReal (sub_pos.mpr h) hα

/-- Exact $(1 - \alpha)$ one-sided half-normal credible interval coverage for $|\xi|$ when
$\xi \sim \mathrm{N}(0, \sigma^2 - \gamma^2)$ with $\gamma^2 < \sigma^2$ and $\alpha \in (0, 1)$. -/
theorem measureReal_abs_discretizationError_le_quantile {ξ : Ω → ℝ} {γSq σSq α : ℝ}
    (h : γSq < σSq) (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | |ξ ω| ≤
      (foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (1 - α)} = 1 - α :=
  measureReal_le_quantile_foldedNormal_zero (hasLaw_abs_discretizationError h hξ)
    (discretizationErrorStd_pos h) hα

/-- Exact $(1 - \alpha)$ equal-tailed credible interval coverage for $|\xi|$ when
$\xi \sim \mathrm{N}(0, \sigma^2 - \gamma^2)$ with $\gamma^2 < \sigma^2$ and $\alpha \in (0, 1)$. -/
theorem measureReal_abs_discretizationError_mem_Icc_quantile {ξ : Ω → ℝ} {γSq σSq α : ℝ}
    (h : γSq < σSq) (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | |ξ ω| ∈
      Icc ((foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (α / 2))
        ((foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (1 - α / 2))} =
      1 - α :=
  measureReal_mem_Icc_quantile_foldedNormal_zero (hasLaw_abs_discretizationError h hξ)
    (discretizationErrorStd_pos h) hα

/-- Exact $95\%$ ($\alpha = 1 / 20$) one-sided half-normal credible interval coverage for
$|\xi|$. -/
theorem measureReal_abs_discretizationError_le_quantile_ninetyFive {ξ : Ω → ℝ} {γSq σSq : ℝ}
    (h : γSq < σSq) (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    P.real {ω | |ξ ω| ≤
      (foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (19 / 20)} = 19 / 20 := by
  rw [discretizationErrorStd_def]
  exact measureReal_abs_residual_le_quantile_ninetyFive (sub_pos.mpr h) hξ

/-- Exact $95\%$ ($\alpha = 1 / 20$) equal-tailed credible interval coverage for $|\xi|$. -/
theorem measureReal_abs_discretizationError_mem_Icc_quantile_ninetyFive {ξ : Ω → ℝ} {γSq σSq : ℝ}
    (h : γSq < σSq) (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    P.real {ω | |ξ ω| ∈
      Icc ((foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (1 / 40))
        ((foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (39 / 40))} =
      19 / 20 := by
  rw [discretizationErrorStd_def]
  exact measureReal_abs_residual_mem_Icc_quantile_ninetyFive (sub_pos.mpr h) hξ

/-- Exact $90\%$ ($\alpha = 1 / 10$) one-sided half-normal credible interval coverage for
$|\xi|$. -/
theorem measureReal_abs_discretizationError_le_quantile_ninety {ξ : Ω → ℝ} {γSq σSq : ℝ}
    (h : γSq < σSq) (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    P.real {ω | |ξ ω| ≤
      (foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (9 / 10)} = 9 / 10 := by
  rw [discretizationErrorStd_def]
  exact measureReal_abs_residual_le_quantile_ninety (sub_pos.mpr h) hξ

/-- Exact $90\%$ ($\alpha = 1 / 10$) equal-tailed credible interval coverage for $|\xi|$. -/
theorem measureReal_abs_discretizationError_mem_Icc_quantile_ninety {ξ : Ω → ℝ} {γSq σSq : ℝ}
    (h : γSq < σSq) (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    P.real {ω | |ξ ω| ∈
      Icc ((foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (1 / 20))
        ((foldedNormalMeasure 0 (discretizationErrorStd γSq σSq)).quantile (19 / 20))} =
      9 / 10 := by
  rw [discretizationErrorStd_def]
  exact measureReal_abs_residual_mem_Icc_quantile_ninety (sub_pos.mpr h) hξ

/-- At the boundary $\sigma^2 = \gamma^2$, the nonnegative-real error variance parameter
$(\sigma^2 - \gamma^2)_+$ vanishes. -/
theorem discretizationErrorVar_toNNReal_of_eq {γSq σSq : ℝ} (h : σSq = γSq) :
    (σSq - γSq).toNNReal = 0 := by
  simp [h]

/-- Folding the zero-variance centered Gaussian `gaussianReal 0 0` by absolute value yields the
point mass `Measure.dirac 0`. -/
theorem gaussianReal_zero_zero_map_abs :
    (gaussianReal 0 0).map (|·|) = Measure.dirac 0 := by
  rw [gaussianReal_zero_var, Measure.map_dirac' continuous_abs.measurable, abs_zero]

/-- At the boundary $\sigma^2 = \gamma^2$, the folded discretization error distribution collapses
to `Measure.dirac 0`. -/
theorem gaussianReal_discretizationError_map_abs_of_eq {γSq σSq : ℝ} (h : σSq = γSq) :
    (gaussianReal 0 (σSq - γSq).toNNReal).map (|·|) = Measure.dirac 0 := by
  rw [discretizationErrorVar_toNNReal_of_eq h, gaussianReal_zero_zero_map_abs]

/-- At the boundary $\sigma^2 = \gamma^2$, if $\xi \sim \mathrm{N}(0, (\sigma^2 - \gamma^2)_+)$,
then $|\xi|$ has law `Measure.dirac 0`. -/
theorem hasLaw_abs_discretizationError_of_eq {ξ : Ω → ℝ} {γSq σSq : ℝ} (h : σSq = γSq)
    (hξ : HasLaw ξ (gaussianReal 0 (σSq - γSq).toNNReal) P) :
    HasLaw (fun ω ↦ |ξ ω|) (Measure.dirac 0) P :=
  (HasLaw.mk continuous_abs.measurable.aemeasurable
    (gaussianReal_discretizationError_map_abs_of_eq h)).fun_comp hξ

end FoldedNormalPredictive

/-! ### 2. Section 3.1: FitzHugh–Nagumo System and Explicit Euler Integration -/

/-- Planar FitzHugh–Nagumo vector field
$(V, R) \mapsto (c (V - V^3 / 3 + R), -(1 / c) (V - a + b R))$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fitzHughNagumoField (a b c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c * (x 0 - (x 0) ^ 3 / 3 + x 1), -(1 / c) * (x 0 - a + b * x 1)]

lemma fitzHughNagumoField_def (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzHughNagumoField a b c x =
      !₂[c * (x 0 - (x 0) ^ 3 / 3 + x 1), -(1 / c) * (x 0 - a + b * x 1)] := by rfl

@[simp, grind =]
theorem fitzHughNagumoField_zero (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzHughNagumoField a b c x 0 = c * (x 0 - (x 0) ^ 3 / 3 + x 1) := by rfl

@[simp, grind =]
theorem fitzHughNagumoField_one (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzHughNagumoField a b c x 1 = -(1 / c) * (x 0 - a + b * x 1) := by rfl

/-- Initial state $(V(0), R(0)) = (1, -1)$ for the FitzHugh–Nagumo numerical experiment. -/
noncomputable def fitzHughNagumoInit : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]

lemma fitzHughNagumoInit_def : fitzHughNagumoInit = !₂[1, -1] := by rfl

@[simp, grind =]
theorem fitzHughNagumoInit_zero : fitzHughNagumoInit 0 = 1 := by rfl

@[simp, grind =]
theorem fitzHughNagumoInit_one : fitzHughNagumoInit 1 = -1 := by rfl

/-- Parameter $a = 1 / 5$ ($0.2$) in the FitzHugh–Nagumo benchmark. -/
noncomputable def fnParamA : ℝ := 1 / 5

lemma fnParamA_def : fnParamA = 1 / 5 := by rfl

/-- Parameter $b = 1 / 5$ ($0.2$) in the FitzHugh–Nagumo benchmark. -/
noncomputable def fnParamB : ℝ := 1 / 5

lemma fnParamB_def : fnParamB = 1 / 5 := by rfl

/-- Parameter $c = 3$ in the FitzHugh–Nagumo benchmark. -/
noncomputable def fnParamC : ℝ := 3

lemma fnParamC_def : fnParamC = 3 := by rfl

/-- The FitzHugh–Nagumo vector field is $C^\infty$ smooth (`ContDiff ℝ ⊤`) on
`EuclideanSpace ℝ (Fin 2)` for all real parameters $(a, b, c)$. -/
theorem contDiff_fitzHughNagumoField (a b c : ℝ) :
    ContDiff ℝ ⊤ (fitzHughNagumoField a b c) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa only [Fin.zero_eta, fitzHughNagumoField_zero] using
      (by fun_prop : ContDiff ℝ ⊤
        (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ c * (x 0 - (x 0) ^ 3 / 3 + x 1)))
  · simpa only [Fin.mk_one, fitzHughNagumoField_one] using
      (by fun_prop : ContDiff ℝ ⊤
        (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ -(1 / c) * (x 0 - a + b * x 1)))

/-- Continuous linear observation operator $\mathcal{O}([V, R]) = [V]$ projecting onto the first
state variable. -/
noncomputable def fnObserveV : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ EuclideanSpace.proj (0 : Fin 2))

lemma fnObserveV_def :
    fnObserveV =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ EuclideanSpace.proj (0 : Fin 2)) := by rfl

@[simp, grind =]
theorem fnObserveV_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fnObserveV x 0 = x 0 := by rfl

/-- Continuous linear observation operator $\mathcal{O}([V, R]) = [R]$ projecting onto the second
state variable. -/
noncomputable def fnObserveR : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ EuclideanSpace.proj (1 : Fin 2))

lemma fnObserveR_def :
    fnObserveR =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ EuclideanSpace.proj (1 : Fin 2)) := by rfl

@[simp, grind =]
theorem fnObserveR_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fnObserveR x 0 = x 1 := by rfl

/-- Single forward (explicit) Euler step $x \mapsto x + h \cdot f(x)$ with step size $h$. -/
def explicitEulerStep {E : Type*} [Add E] [SMul ℝ E] (f : E → E) (h : ℝ) (x : E) : E :=
  x + h • f x

lemma explicitEulerStep_def {E : Type*} [Add E] [SMul ℝ E] (f : E → E) (h : ℝ) (x : E) :
    explicitEulerStep f h x = x + h • f x := by rfl

@[simp, grind =]
theorem explicitEulerStep_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → E) (x : E) :
    explicitEulerStep f 0 x = x := by
  simp [explicitEulerStep_def]

/-- Multi-step forward Euler rollout iterating `explicitEulerStep f h` $m$ times from $x_0$. -/
def explicitEulerRollout {E : Type*} [Add E] [SMul ℝ E]
    (f : E → E) (h : ℝ) (m : ℕ) (x₀ : E) : E :=
  (explicitEulerStep f h)^[m] x₀

lemma explicitEulerRollout_def {E : Type*} [Add E] [SMul ℝ E]
    (f : E → E) (h : ℝ) (m : ℕ) (x₀ : E) :
    explicitEulerRollout f h m x₀ = (explicitEulerStep f h)^[m] x₀ := by rfl

@[simp, grind =]
theorem explicitEulerRollout_zero {E : Type*} [Add E] [SMul ℝ E]
    (f : E → E) (h : ℝ) (x₀ : E) :
    explicitEulerRollout f h 0 x₀ = x₀ := by rfl

@[simp, grind =]
theorem explicitEulerRollout_one {E : Type*} [Add E] [SMul ℝ E]
    (f : E → E) (h : ℝ) (x₀ : E) :
    explicitEulerRollout f h 1 x₀ = explicitEulerStep f h x₀ := by rfl

/-- Successor recurrence for `explicitEulerRollout`. -/
theorem explicitEulerRollout_succ {E : Type*} [Add E] [SMul ℝ E]
    (f : E → E) (h : ℝ) (m : ℕ) (x₀ : E) :
    explicitEulerRollout f h (m + 1) x₀ =
      explicitEulerStep f h (explicitEulerRollout f h m x₀) :=
  Function.iterate_succ_apply' (explicitEulerStep f h) m x₀

/-- Additivity of step counts for `explicitEulerRollout`. -/
theorem explicitEulerRollout_add {E : Type*} [Add E] [SMul ℝ E]
    (f : E → E) (h : ℝ) (m₁ m₂ : ℕ) (x₀ : E) :
    explicitEulerRollout f h (m₁ + m₂) x₀ =
      explicitEulerRollout f h m₁ (explicitEulerRollout f h m₂ x₀) :=
  Function.iterate_add_apply (explicitEulerStep f h) m₁ m₂ x₀

/-- Observation noise variance $\gamma^2 = (1 / 20)^2 = 0.05^2$ used in both benchmark ODE
experiments. -/
noncomputable def fnNoiseVar : ℝ := (1 / 20) ^ 2

lemma fnNoiseVar_def : fnNoiseVar = (1 / 20) ^ 2 := by rfl

/-- The observation noise variance $\gamma^2 = (1 / 20)^2$ is strictly positive. -/
theorem fnNoiseVar_pos : 0 < fnNoiseVar := by
  rw [fnNoiseVar_def]; positivity

/-- Explicit Euler step size $h = 1 / 10$ ($0.1$) for the FitzHugh–Nagumo experiment. -/
noncomputable def fnStepSize : ℝ := 1 / 10

lemma fnStepSize_def : fnStepSize = 1 / 10 := by rfl

/-- The FitzHugh–Nagumo Euler step size $h = 1 / 10$ is strictly positive. -/
theorem fnStepSize_pos : 0 < fnStepSize := by
  rw [fnStepSize_def]; positivity

/-- Observation times $t_i = 5 + (1 / 5) i$ ($i \in \{0, \dots, 225\}$) from $t = 5$ to $t = 50$
with interval $\Delta t = 0.2$ in the FitzHugh–Nagumo experiment. -/
noncomputable def fnObsTime (i : Fin 226) : ℝ := 5 + (1 / 5 : ℝ) * (i : ℝ)

lemma fnObsTime_def (i : Fin 226) : fnObsTime i = 5 + (1 / 5 : ℝ) * (i : ℝ) := by rfl

@[simp, grind =]
theorem fnObsTime_zero : fnObsTime 0 = 5 := by
  simp [fnObsTime_def]

@[simp, grind =]
theorem fnObsTime_last : fnObsTime ⟨225, by omega⟩ = 50 := by
  rw [fnObsTime_def]; norm_num

/-- The FitzHugh–Nagumo observation times are strictly increasing. -/
theorem strictMono_fnObsTime : StrictMono fnObsTime := by
  intro i j hij
  rw [fnObsTime_def, fnObsTime_def]
  have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Exact alignment between the $i$-th FitzHugh–Nagumo observation time $t_i$ and $50 + 2 i$
explicit Euler steps of size `fnStepSize = 1 / 10`. -/
theorem fnObsTime_eq_eulerGrid (i : Fin 226) :
    fnObsTime i = 50 * fnStepSize + (2 * (i : ℕ) : ℝ) * fnStepSize := by
  rw [fnObsTime_def, fnStepSize_def]
  ring

/-! ### 3. Section 3.2: Planar Kepler Equation, Conservation Laws, and Symplectic Euler -/

/-- On `EuclideanSpace ℝ (Fin 2)`, the sum of squared coordinates equals the squared Euclidean
norm. -/
theorem sq_zero_add_sq_one_eq_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- On `EuclideanSpace ℝ (Fin 2)`, $(v_0^2 + v_1^2)^{3 / 2} = \|v\|^3$. -/
theorem rpow_three_halves_sq_zero_add_sq_one (v : EuclideanSpace ℝ (Fin 2)) :
    (v 0 ^ 2 + v 1 ^ 2) ^ (3 / 2 : ℝ) = ‖v‖ ^ (3 : ℝ) := by
  rw [sq_zero_add_sq_one_eq_norm_sq, ← Real.rpow_natCast ‖v‖ 2,
    ← Real.rpow_mul (norm_nonneg v)]
  norm_num

/-- Planar Kepler gravitational force $q \mapsto -(q_0^2 + q_1^2)^{-3 / 2} q$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def keplerForce (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -((q 0 ^ 2 + q 1 ^ 2) ^ (3 / 2 : ℝ))⁻¹ • q

lemma keplerForce_def (q : EuclideanSpace ℝ (Fin 2)) :
    keplerForce q = -((q 0 ^ 2 + q 1 ^ 2) ^ (3 / 2 : ℝ))⁻¹ • q := by rfl

@[simp, grind =]
theorem keplerForce_zero_coord (q : EuclideanSpace ℝ (Fin 2)) :
    keplerForce q 0 = -(((q 0 ^ 2 + q 1 ^ 2) ^ (3 / 2 : ℝ))⁻¹ * q 0) := by
  rw [keplerForce_def, PiLp.smul_apply, smul_eq_mul, neg_mul]

@[simp, grind =]
theorem keplerForce_one_coord (q : EuclideanSpace ℝ (Fin 2)) :
    keplerForce q 1 = -(((q 0 ^ 2 + q 1 ^ 2) ^ (3 / 2 : ℝ))⁻¹ * q 1) := by
  rw [keplerForce_def, PiLp.smul_apply, smul_eq_mul, neg_mul]

/-- Equivalent norm-cubed representation `keplerForce q = -(‖q‖ ^ 3)⁻¹ • q`. -/
theorem keplerForce_eq_neg_inv_norm_pow_three_smul (q : EuclideanSpace ℝ (Fin 2)) :
    keplerForce q = -(‖q‖ ^ 3)⁻¹ • q := by
  rw [keplerForce_def, rpow_three_halves_sq_zero_add_sq_one,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- First-order planar Kepler vector field $(q, p) \mapsto (p, \mathrm{keplerForce}(q))$ on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def keplerField
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (qp.2, keplerForce qp.1)

lemma keplerField_def (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    keplerField qp = (qp.2, keplerForce qp.1) := by rfl

@[simp, grind =]
theorem keplerField_fst (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (keplerField qp).1 = qp.2 := by rfl

@[simp, grind =]
theorem keplerField_snd (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (keplerField qp).2 = keplerForce qp.1 := by rfl

/-- Planar Kepler Hamiltonian energy $H(q, p) = \|p\|^2 / 2 - \|q\|^{-1}$. -/
noncomputable def keplerHamiltonian (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p‖ ^ 2 / 2 - ‖q‖⁻¹

lemma keplerHamiltonian_def (q p : EuclideanSpace ℝ (Fin 2)) :
    keplerHamiltonian q p = ‖p‖ ^ 2 / 2 - ‖q‖⁻¹ := by rfl

/-- Planar Kepler scalar angular momentum $\ell(q, p) = q_0 p_1 - q_1 p_0$. -/
def keplerAngularMomentum (q p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q 0 * p 1 - q 1 * p 0

lemma keplerAngularMomentum_def (q p : EuclideanSpace ℝ (Fin 2)) :
    keplerAngularMomentum q p = q 0 * p 1 - q 1 * p 0 := by rfl

/-- Private helper: Fréchet derivative of the Euclidean norm at a nonzero vector `q ≠ 0`. -/
private lemma hasFDerivAt_norm_of_ne_zero {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (‖q‖⁻¹ • innerSL ℝ q) q := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hsq_ne : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  have hcomp := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt q
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  have heq : ((fun x : ℝ ↦ Real.sqrt x) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
      fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  rw [Real.sqrt_sq hnorm_pos.le]
  ext u
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
  field_simp [hnorm_pos.ne']
  norm_num

/-- Exact conservation of the Kepler Hamiltonian along any collision-free differentiable solution:
if $q(t) \ne 0$, $\dot{q}(t) = p(t)$, and $\dot{p}(t) = \mathrm{keplerForce}(q(t))$, then
$\frac{\mathrm{d}}{\mathrm{d}s} H(q(s), p(s)) \big|_{s = t} = 0$. -/
theorem hasDerivAt_keplerHamiltonian {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq_ne : q t ≠ 0) (hq : HasDerivAt q (p t) t)
    (hp : HasDerivAt p (keplerForce (q t)) t) :
    HasDerivAt (fun s ↦ keplerHamiltonian (q s) (p s)) 0 t := by
  have hnorm_ne : ‖q t‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
  have hkin : HasDerivAt (fun s ↦ ‖p s‖ ^ 2 / 2)
      ((2 * ⟪p t, keplerForce (q t)⟫_ℝ) / 2) t := hp.norm_sq.div_const 2
  have hnorm_q : HasDerivAt (fun s ↦ ‖q s‖)
      ((2 * ⟪q t, p t⟫_ℝ) / (2 * ‖q t‖)) t := by
    have hsqrt := hq.norm_sq.sqrt (pow_ne_zero 2 hnorm_ne)
    have heq : (fun s : ℝ ↦ Real.sqrt (‖q s‖ ^ 2)) = fun s ↦ ‖q s‖ :=
      funext fun s ↦ Real.sqrt_sq (norm_nonneg (q s))
    rwa [heq, Real.sqrt_sq (norm_nonneg (q t))] at hsqrt
  have hpot : HasDerivAt (fun s ↦ (‖q s‖)⁻¹)
      (-((2 * ⟪q t, p t⟫_ℝ) / (2 * ‖q t‖)) / ‖q t‖ ^ 2) t := hnorm_q.inv hnorm_ne
  simp_rw [keplerHamiltonian_def]
  convert hkin.fun_sub hpot using 1
  rw [keplerForce_eq_neg_inv_norm_pow_three_smul, real_inner_smul_right, real_inner_comm (q t)]
  field_simp [hnorm_ne]
  ring

/-- Exact conservation of scalar angular momentum along any differentiable Kepler trajectory:
if $\dot{q}(t) = p(t)$ and $\dot{p}(t) = \mathrm{keplerForce}(q(t))$, then
$\frac{\mathrm{d}}{\mathrm{d}s} \ell(q(s), p(s)) \big|_{s = t} = 0$. -/
theorem hasDerivAt_keplerAngularMomentum {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (keplerForce (q t)) t) :
    HasDerivAt (fun s ↦ keplerAngularMomentum (q s) (p s)) 0 t := by
  have hq0 : HasDerivAt (fun s ↦ q s 0) (p t 0) t :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hq
  have hq1 : HasDerivAt (fun s ↦ q s 1) (p t 1) t :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hq
  have hp0 : HasDerivAt (fun s ↦ p s 0) (keplerForce (q t) 0) t :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hp
  have hp1 : HasDerivAt (fun s ↦ p s 1) (keplerForce (q t) 1) t :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hp
  simp_rw [keplerAngularMomentum_def]
  convert (hq0.fun_mul hp1).fun_sub (hq1.fun_mul hp0) using 1
  rw [keplerForce_zero_coord, keplerForce_one_coord]
  ring

/-- Joint conservation of both Hamiltonian energy and scalar angular momentum along any
collision-free differentiable Kepler trajectory. -/
theorem hasDerivAt_keplerHamiltonian_and_angularMomentum
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hq_ne : q t ≠ 0) (hq : HasDerivAt q (p t) t)
    (hp : HasDerivAt p (keplerForce (q t)) t) :
    HasDerivAt (fun s ↦ keplerHamiltonian (q s) (p s)) 0 t ∧
      HasDerivAt (fun s ↦ keplerAngularMomentum (q s) (p s)) 0 t :=
  ⟨hasDerivAt_keplerHamiltonian hq_ne hq hp, hasDerivAt_keplerAngularMomentum hq hp⟩

/-- Pericenter initial state $(q(0), p(0)) = ((1 - e, 0), (0, \sqrt{(1 + e) / (1 - e)}))$ for an
elliptic Kepler orbit of eccentricity $e$. -/
noncomputable def keplerPericenterInit (e : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (!₂[1 - e, 0], !₂[0, Real.sqrt ((1 + e) / (1 - e))])

lemma keplerPericenterInit_def (e : ℝ) :
    keplerPericenterInit e = (!₂[1 - e, 0], !₂[0, Real.sqrt ((1 + e) / (1 - e))]) := by rfl

@[simp, grind =]
theorem keplerPericenterInit_fst_zero (e : ℝ) :
    (keplerPericenterInit e).1 0 = 1 - e := by rfl

@[simp, grind =]
theorem keplerPericenterInit_fst_one (e : ℝ) :
    (keplerPericenterInit e).1 1 = 0 := by rfl

@[simp, grind =]
theorem keplerPericenterInit_snd_zero (e : ℝ) :
    (keplerPericenterInit e).2 0 = 0 := by rfl

@[simp, grind =]
theorem keplerPericenterInit_snd_one (e : ℝ) :
    (keplerPericenterInit e).2 1 = Real.sqrt ((1 + e) / (1 - e)) := by rfl

/-- At benchmark eccentricity $e = 3 / 5$ ($0.6$), the initial position $x$-coordinate is
$2 / 5$ ($0.4$). -/
theorem keplerPericenterInit_three_fifths_q0 :
    (keplerPericenterInit (3 / 5)).1 0 = 2 / 5 := by
  rw [keplerPericenterInit_fst_zero]; norm_num

/-- At benchmark eccentricity $e = 3 / 5$ ($0.6$), the initial position $y$-coordinate is $0$. -/
theorem keplerPericenterInit_three_fifths_q1 :
    (keplerPericenterInit (3 / 5)).1 1 = 0 := by rfl

/-- At benchmark eccentricity $e = 3 / 5$ ($0.6$), the initial momentum $x$-coordinate is $0$. -/
theorem keplerPericenterInit_three_fifths_p0 :
    (keplerPericenterInit (3 / 5)).2 0 = 0 := by rfl

/-- At benchmark eccentricity $e = 3 / 5$ ($0.6$), the initial momentum $y$-coordinate is $2$. -/
theorem keplerPericenterInit_three_fifths_p1 :
    (keplerPericenterInit (3 / 5)).2 1 = 2 := by
  rw [keplerPericenterInit_snd_one, show ((1 : ℝ) + 3 / 5) / (1 - 3 / 5) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- For every elliptic eccentricity $e \in [0, 1)$, the Kepler Hamiltonian at
`keplerPericenterInit e` equals $-1 / 2$ (unit semi-major axis). -/
theorem keplerHamiltonian_pericenterInit {e : ℝ} (he : e ∈ Set.Ico (0 : ℝ) 1) :
    keplerHamiltonian (keplerPericenterInit e).1 (keplerPericenterInit e).2 = -1 / 2 := by
  have h1e : 0 < 1 - e := sub_pos.mpr he.2
  have hdiv : 0 ≤ (1 + e) / (1 - e) := div_nonneg (by linarith [he.1]) h1e.le
  have hnorm_q : ‖(keplerPericenterInit e).1‖ = 1 - e := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [keplerPericenterInit_fst_zero, keplerPericenterInit_fst_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq h1e.le]
  have hnorm_p_sq : ‖(keplerPericenterInit e).2‖ ^ 2 = (1 + e) / (1 - e) := by
    rw [← sq_zero_add_sq_one_eq_norm_sq]
    simp only [keplerPericenterInit_snd_zero, keplerPericenterInit_snd_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sq_sqrt hdiv]
  rw [keplerHamiltonian_def, hnorm_q, hnorm_p_sq]
  field_simp [h1e.ne']
  ring

/-- For every elliptic eccentricity $e \in [0, 1)$, the scalar angular momentum at
`keplerPericenterInit e` equals $\sqrt{1 - e^2}$. -/
theorem keplerAngularMomentum_pericenterInit {e : ℝ} (he : e ∈ Set.Ico (0 : ℝ) 1) :
    keplerAngularMomentum (keplerPericenterInit e).1 (keplerPericenterInit e).2 =
      Real.sqrt (1 - e ^ 2) := by
  have h1e : 0 < 1 - e := sub_pos.mpr he.2
  have hlhs : (1 - e) * Real.sqrt ((1 + e) / (1 - e)) =
      Real.sqrt ((1 - e) ^ 2 * ((1 + e) / (1 - e))) := by
    rw [Real.sqrt_mul (sq_nonneg (1 - e)), Real.sqrt_sq h1e.le]
  rw [keplerAngularMomentum_def, keplerPericenterInit_fst_zero, keplerPericenterInit_fst_one,
    keplerPericenterInit_snd_zero, keplerPericenterInit_snd_one, zero_mul, sub_zero, hlhs]
  congr 1
  field_simp [h1e.ne']
  ring

/-- For every $e \in [0, 1)$, `TauCeti.keplerPeriapsisRadius` at unit mass and coupling, angular
momentum $\sqrt{1 - e^2}$, and energy $-1 / 2$ recovers the pericenter radius $1 - e$. -/
theorem keplerPeriapsisRadius_pericenterInit {e : ℝ} (he : e ∈ Set.Ico (0 : ℝ) 1) :
    TauCeti.keplerPeriapsisRadius 1 1 (Real.sqrt (1 - e ^ 2)) (-1 / 2) = 1 - e := by
  have h1e2 : 0 ≤ 1 - e ^ 2 := by nlinarith [he.1, he.2]
  rw [TauCeti.keplerPeriapsisRadius_def, Real.sq_sqrt h1e2,
    show (1 : ℝ) ^ 2 + 2 * (-1 / 2) * (1 - e ^ 2) / 1 = e ^ 2 by ring,
    Real.sqrt_sq he.1]
  ring

/-- For every $e \in [0, 1)$, `TauCeti.keplerApoapsisRadius` at unit mass and coupling, angular
momentum $\sqrt{1 - e^2}$, and energy $-1 / 2$ recovers the apocenter radius $1 + e$. -/
theorem keplerApoapsisRadius_pericenterInit {e : ℝ} (he : e ∈ Set.Ico (0 : ℝ) 1) :
    TauCeti.keplerApoapsisRadius 1 1 (Real.sqrt (1 - e ^ 2)) (-1 / 2) = 1 + e := by
  have h1e2 : 0 ≤ 1 - e ^ 2 := by nlinarith [he.1, he.2]
  rw [TauCeti.keplerApoapsisRadius_def, Real.sq_sqrt h1e2,
    show (1 : ℝ) ^ 2 + 2 * (-1 / 2) * (1 - e ^ 2) / 1 = e ^ 2 by ring,
    Real.sqrt_sq he.1]
  ring

/-- Symplectic Euler step size $h = 1 / 50$ ($0.02$) for the Kepler numerical experiment. -/
noncomputable def keplerStepSize : ℝ := 1 / 50

lemma keplerStepSize_def : keplerStepSize = 1 / 50 := by rfl

/-- The Kepler symplectic Euler step size $h = 1 / 50$ is strictly positive. -/
theorem keplerStepSize_pos : 0 < keplerStepSize := by
  rw [keplerStepSize_def]; positivity

/-- Drift-then-kick symplectic Euler step on $(p, q) \in E \times E$ defined via
`SeparableSplitting.splittingStep` with stage list `[Sum.inl 1, Sum.inr 1]`. -/
noncomputable def keplerSymplecticEulerPQ (h : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  SeparableSplitting.splittingStep (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) keplerForce
    [Sum.inl 1, Sum.inr 1] h

lemma keplerSymplecticEulerPQ_def (h : ℝ) :
    keplerSymplecticEulerPQ h =
      SeparableSplitting.splittingStep (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) keplerForce
        [Sum.inl 1, Sum.inr 1] h := by rfl

@[simp, grind =]
theorem keplerSymplecticEulerPQ_apply (h : ℝ)
    (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    keplerSymplecticEulerPQ h pq =
      (pq.1 + h • keplerForce (pq.2 + h • pq.1), pq.2 + h • pq.1) := by
  rw [keplerSymplecticEulerPQ_def, SeparableSplitting.splittingStep_cons,
    SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inl, SeparableSplitting.elemStage_inr,
    SeparableSplitting.driftStep_def, SeparableSplitting.kickStep_def, one_mul]

/-- Kick-then-drift symplectic Euler step on $(p, q) \in E \times E$ defined via
`SeparableSplitting.splittingStep` with stage list `[Sum.inr 1, Sum.inl 1]`. -/
noncomputable def keplerSymplecticEulerKickDriftPQ (h : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  SeparableSplitting.splittingStep (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) keplerForce
    [Sum.inr 1, Sum.inl 1] h

lemma keplerSymplecticEulerKickDriftPQ_def (h : ℝ) :
    keplerSymplecticEulerKickDriftPQ h =
      SeparableSplitting.splittingStep (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) keplerForce
        [Sum.inr 1, Sum.inl 1] h := by rfl

@[simp, grind =]
theorem keplerSymplecticEulerKickDriftPQ_apply (h : ℝ)
    (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    keplerSymplecticEulerKickDriftPQ h pq =
      (pq.1 + h • keplerForce pq.2, pq.2 + h • (pq.1 + h • keplerForce pq.2)) := by
  rw [keplerSymplecticEulerKickDriftPQ_def, SeparableSplitting.splittingStep_cons,
    SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
    SeparableSplitting.elemStage_inr, SeparableSplitting.elemStage_inl,
    SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def, one_mul]

/-- The symplectic Euler stage weights `[Sum.inl (1 : ℝ), Sum.inr 1]` are first-order consistent. -/
theorem isConsistentWeights_keplerSymplecticEuler :
    SeparableSplitting.IsConsistentWeights [Sum.inl (1 : ℝ), Sum.inr 1] :=
  SeparableSplitting.isConsistentWeights_lieTrotter

/-- Explicit Fréchet derivative of `keplerForce` at every collision-free position $q \ne 0$:
$D(\mathrm{keplerForce})(q)(u) = -\|q\|^{-3} u + 3 \|q\|^{-5} \langle q, u \rangle q$. -/
theorem hasFDerivAt_keplerForce {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    HasFDerivAt keplerForce
      (-(‖q‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        ((3 * (‖q‖ ^ 5)⁻¹) • innerSL ℝ q).smulRight q) q := by
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hr3 : ‖q‖ ^ 3 ≠ 0 := pow_ne_zero 3 hr
  have hscalar_deriv : HasDerivAt (fun r : ℝ ↦ -(r ^ 3)⁻¹) (3 * (‖q‖ ^ 4)⁻¹) ‖q‖ := by
    convert ((hasDerivAt_pow 3 ‖q‖).inv hr3).neg using 1
    field_simp [hr]
    ring
  have hcoeff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(‖y‖ ^ 3)⁻¹)
      ((3 * (‖q‖ ^ 5)⁻¹) • innerSL ℝ q) q := by
    refine (hscalar_deriv.comp_hasFDerivAt q (hasFDerivAt_norm_of_ne_zero hq)).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    field_simp [hr]
  have hprod := hcoeff.smul (hasFDerivAt_id q)
  have heq : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ -(‖y‖ ^ 3)⁻¹) •
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) = keplerForce :=
    funext fun y ↦ (keplerForce_eq_neg_inv_norm_pow_three_smul y).symm
  rwa [heq] at hprod

/-- At every collision-free position $q \ne 0$, `keplerForce` is Fréchet differentiable. -/
theorem differentiableAt_keplerForce {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    DifferentiableAt ℝ keplerForce q :=
  (hasFDerivAt_keplerForce hq).differentiableAt

/-- At every collision-free position $q \ne 0$, the Fréchet derivative of `keplerForce` is
self-adjoint with respect to the Euclidean inner product (confirming `keplerForce` is a gradient
force field). -/
theorem fderiv_keplerForce_symm {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(fderiv ℝ keplerForce q) u, v⟫_ℝ = ⟪u, (fderiv ℝ keplerForce q) v⟫_ℝ := by
  rw [(hasFDerivAt_keplerForce hq).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u q]
  ring

/-- Exact Fréchet symplecticity of `keplerSymplecticEulerPQ h` at every state $(p, q)$ whose
post-drift configuration $q + h p$ avoids collision ($q + h p \ne 0$). -/
theorem isSymplecticFDerivAt_keplerSymplecticEulerPQ
    {p q : EuclideanSpace ℝ (Fin 2)} {h : ℝ} (hq : q + h • p ≠ 0) :
    SeparableSplitting.IsSymplecticFDerivAt (keplerSymplecticEulerPQ h) (p, q) := by
  have hcomp : keplerSymplecticEulerPQ h =
      SeparableSplitting.kickStep keplerForce h ∘
        SeparableSplitting.driftStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) h := by
    funext z
    rw [keplerSymplecticEulerPQ_apply, Function.comp_apply, SeparableSplitting.driftStep_def,
      SeparableSplitting.kickStep_def]
  rw [hcomp]
  have hdr : SeparableSplitting.IsSymplecticFDerivAt
      (SeparableSplitting.driftStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) h) (p, q) :=
    SeparableSplitting.isSymplecticFDerivAt_driftStep (hasFDerivAt_id p) (fun _ _ ↦ rfl) h
  have hq' : (SeparableSplitting.driftStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) h (p, q)).2 ≠
      0 := by
    simpa only [SeparableSplitting.driftStep_snd] using hq
  have hkk : SeparableSplitting.IsSymplecticFDerivAt
      (SeparableSplitting.kickStep keplerForce h)
      (SeparableSplitting.driftStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) h (p, q)) :=
    SeparableSplitting.isSymplecticFDerivAt_kickStep (hasFDerivAt_keplerForce hq')
      (fun u v ↦ by
        rw [← (hasFDerivAt_keplerForce hq').fderiv]
        exact fderiv_keplerForce_symm hq' u v) h
  exact hkk.comp hdr

/-- For every elliptic eccentricity $e \in [0, 1)$ and every step size $h \in \mathbb{R}$,
`keplerSymplecticEulerPQ h` is Fréchet symplectic at the pericenter initial state
`((keplerPericenterInit e).2, (keplerPericenterInit e).1)`. -/
theorem isSymplecticFDerivAt_keplerSymplecticEulerPQ_pericenterInit
    {e : ℝ} (he : e ∈ Set.Ico (0 : ℝ) 1) (h : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (keplerSymplecticEulerPQ h)
      ((keplerPericenterInit e).2, (keplerPericenterInit e).1) := by
  apply isSymplecticFDerivAt_keplerSymplecticEulerPQ
  intro hzero
  have h0 : ((keplerPericenterInit e).1 + h • (keplerPericenterInit e).2) 0 = 0 := by
    rw [hzero]; rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, keplerPericenterInit_fst_zero,
    keplerPericenterInit_snd_zero, mul_zero, add_zero] at h0
  linarith [he.2]

/-- Exact Fréchet symplecticity of the kick-then-drift symplectic Euler step
`keplerSymplecticEulerKickDriftPQ h` at every collision-free state $q \ne 0$ and step size $h$. -/
theorem isSymplecticFDerivAt_keplerSymplecticEulerKickDriftPQ
    {p q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) (h : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (keplerSymplecticEulerKickDriftPQ h) (p, q) := by
  have hcomp : keplerSymplecticEulerKickDriftPQ h =
      SeparableSplitting.driftStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) h ∘
        SeparableSplitting.kickStep keplerForce h := by
    funext z
    rw [keplerSymplecticEulerKickDriftPQ_apply, Function.comp_apply,
      SeparableSplitting.kickStep_def, SeparableSplitting.driftStep_def]
  rw [hcomp]
  have hkk : SeparableSplitting.IsSymplecticFDerivAt
      (SeparableSplitting.kickStep keplerForce h) (p, q) :=
    SeparableSplitting.isSymplecticFDerivAt_kickStep (hasFDerivAt_keplerForce hq)
      (fun u v ↦ by
        rw [← (hasFDerivAt_keplerForce hq).fderiv]
        exact fderiv_keplerForce_symm hq u v) h
  have hdr : SeparableSplitting.IsSymplecticFDerivAt
      (SeparableSplitting.driftStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) h)
      (SeparableSplitting.kickStep keplerForce h (p, q)) :=
    SeparableSplitting.isSymplecticFDerivAt_driftStep
      (hasFDerivAt_id (SeparableSplitting.kickStep keplerForce h (p, q)).1) (fun _ _ ↦ rfl) h
  exact hdr.comp hkk

/-- Sharpness of the post-drift collision-avoidance hypothesis: if $h \ne 0$ and $q + h p = 0$
(even when $q \ne 0$), `keplerSymplecticEulerPQ h` is not Fréchet differentiable (and hence not
Fréchet symplectic) at $(p, q)$. -/
theorem not_isSymplecticFDerivAt_keplerSymplecticEulerPQ_of_collision
    {p q : EuclideanSpace ℝ (Fin 2)} {h : ℝ} (hh : h ≠ 0) (hcol : q + h • p = 0) :
    ¬ SeparableSplitting.IsSymplecticFDerivAt (keplerSymplecticEulerPQ h) (p, q) := by
  rw [SeparableSplitting.isSymplecticFDerivAt_iff]
  rintro ⟨L, hL, _⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun δ ↦ (p, q + δ • e₀)
  have hγ_cont : Continuous γ := by fun_prop
  have hcomp : ContinuousAt (fun δ : ℝ ↦ keplerSymplecticEulerPQ h (γ δ)) 0 := by
    have hγ0 : γ 0 = (p, q) := by simp [γ]
    exact ContinuousAt.comp (g := keplerSymplecticEulerPQ h) (f := γ)
      (by simpa [hγ0] using hL.continuousAt) hγ_cont.continuousAt
  have hp0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      z.1 0 - p 0) := by fun_prop
  have hcont : ContinuousAt (fun δ : ℝ ↦ (keplerSymplecticEulerPQ h (γ δ)).1 0 - p 0) 0 :=
    ContinuousAt.comp (g := fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      z.1 0 - p 0) hp0.continuousAt hcomp
  have hval0 : (keplerSymplecticEulerPQ h (γ 0)).1 0 - p 0 = 0 := by
    simp [γ, keplerSymplecticEulerPQ_apply, hcol, keplerForce_def]
  rw [ContinuousAt, hval0] at hcont
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      |((keplerSymplecticEulerPQ h (γ ((n : ℝ) + 1)⁻¹)).1 0 - p 0)| < |h| :=
    (Metric.tendsto_nhds.mp (hcont.comp htend) |h| (abs_pos.mpr hh)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  obtain ⟨n, hn⟩ := hev.exists
  set δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hshift : q + δ • e₀ + h • p = δ • e₀ := by
    calc q + δ • e₀ + h • p = (q + h • p) + δ • e₀ := by abel
      _ = δ • e₀ := by rw [hcol, zero_add]
  have heval : (keplerSymplecticEulerPQ h (γ δ)).1 0 - p 0 = -h / δ ^ 2 := by
    have hnorm_e₀ : ‖δ • e₀‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      simp [e₀]
    have he₀_0 : (δ • e₀) 0 = δ := by simp [e₀]
    simp only [γ]
    rw [keplerSymplecticEulerPQ_apply, hshift, keplerForce_eq_neg_inv_norm_pow_three_smul,
      hnorm_e₀]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, add_sub_cancel_left]
    field_simp [hδ_pos.ne']
  rw [heval, abs_div, abs_neg, abs_pow, abs_of_pos hδ_pos] at hn
  have hge : |h| ≤ |h| / δ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hδ_pos 2)]
    have hsq_le : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_pos.mpr hh]
  linarith

/-- Nonlinear velocity-magnitude observation operator
$\mathcal{O}(q, p) = [\sqrt{p_0^2 + p_1^2}]$ on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def keplerVelocityObs
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  !₂[Real.sqrt (qp.2 0 ^ 2 + qp.2 1 ^ 2)]

lemma keplerVelocityObs_def
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    keplerVelocityObs qp = !₂[Real.sqrt (qp.2 0 ^ 2 + qp.2 1 ^ 2)] := by rfl

@[simp, grind =]
theorem keplerVelocityObs_apply_zero
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    keplerVelocityObs qp 0 = Real.sqrt (qp.2 0 ^ 2 + qp.2 1 ^ 2) := by rfl

/-- The velocity observation coordinate equals the Euclidean norm $\|p\|$ of the momentum. -/
theorem keplerVelocityObs_zero_eq_norm
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    keplerVelocityObs qp 0 = ‖qp.2‖ := by
  rw [keplerVelocityObs_apply_zero, sq_zero_add_sq_one_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Nonlinearity of `keplerVelocityObs`: no $\mathbb{R}$-linear map agrees with
`keplerVelocityObs` across phase space. -/
theorem not_exists_linearMap_keplerVelocityObs :
    ¬ ∃ L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
      ∀ z, keplerVelocityObs z = L z := by
  rintro ⟨L, hL⟩
  let z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, !₂[1, 0])
  have hz : keplerVelocityObs z 0 = 1 := by
    simp [z, keplerVelocityObs_apply_zero]
  have hnz : keplerVelocityObs (-z) 0 = 1 := by
    simp [z, keplerVelocityObs_apply_zero]
  have hlin : keplerVelocityObs (-z) 0 = -(keplerVelocityObs z 0) := by
    rw [hL (-z), map_neg, ← hL z, PiLp.neg_apply]
  linarith

/-- Observation times $t_i = 10 + (1 / 5) i$ ($i \in \{0, \dots, 150\}$) from $t = 10$ to
$t = 40$ with interval $\Delta t = 0.2$ in the Kepler numerical experiment. -/
noncomputable def keplerObsTime (i : Fin 151) : ℝ := 10 + (1 / 5 : ℝ) * (i : ℝ)

lemma keplerObsTime_def (i : Fin 151) : keplerObsTime i = 10 + (1 / 5 : ℝ) * (i : ℝ) := by rfl

@[simp, grind =]
theorem keplerObsTime_zero : keplerObsTime 0 = 10 := by
  simp [keplerObsTime_def]

@[simp, grind =]
theorem keplerObsTime_last : keplerObsTime ⟨150, by omega⟩ = 40 := by
  rw [keplerObsTime_def]; norm_num

/-- The Kepler observation times are strictly increasing. -/
theorem strictMono_keplerObsTime : StrictMono keplerObsTime := by
  intro i j hij
  rw [keplerObsTime_def, keplerObsTime_def]
  have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Exact alignment between the $i$-th Kepler observation time $t_i$ and $500 + 10 i$ symplectic
Euler steps of size `keplerStepSize = 1 / 50`. -/
theorem keplerObsTime_eq_symplecticEulerGrid (i : Fin 151) :
    keplerObsTime i = 500 * keplerStepSize + (10 * (i : ℕ) : ℝ) * keplerStepSize := by
  rw [keplerObsTime_def, keplerStepSize_def]
  ring

end Papers.arxiv_2411_08338

end
