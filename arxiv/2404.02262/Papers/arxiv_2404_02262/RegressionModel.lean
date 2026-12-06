module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_02262.Defs

import Papers.arxiv_2404_02262.Concentration
import TauCeti.Probability.Density
import TauCeti.Probability.Moments.Basic

/-!
# Inhomogeneous Regression Model and $k$-Nearest Neighbour Estimator (`arXiv:2404.02262v1`)

This module formalizes the inhomogeneous nonparametric regression model, orthogonal bias-noise
mean-squared error decomposition, tie-broken $k$-nearest neighbour ($k$-NN) universal regressor,
and closed-ball count and observation-sum estimators from Section 2 of Ghurumuruhan Ganesan,
*Classification and Regression Error Bounds for Inhomogenous Data With Applications to Wireless
Networks* (`arXiv:2404.02262v1`).

## Main declarations

- `UniversalRegressor`, `IsBoundedZeroMeanNoise`, `regCovariateMeasure`, `regObsPair`,
  `regStepLaw`, `regTrainMeasure`: universal regressor type, bounded zero-mean noise predicate,
  and product law of inhomogeneous training observations `(X_j, h(X_j) + N_j)`.
- `regPointwiseMSE`, `regStepMSE`, `regAvgMSE`, `IsConsistentRegressor`,
  `regStepMSE_eq_integral_add_sigmaSq`, `sigmaSq_le_regStepMSE`, `sigmaSq_le_regAvgMSE`,
  `IndepFun.integral_sq_add_noise_sub_eq`: pointwise, step, and Cesàro average MSE, consistency,
  and bias-noise orthogonal decomposition.
- `knnRank`, `knnIndexSet`, `ballIndexSet`,
  `ballIndexSet_subset_knnIndexSet_or_knnIndexSet_subset_ballIndexSet`, `knnBallCount`,
  `knnBallObsSum`, `knnUniversalRegressor`,
  `abs_knnUniversalRegressor_sub_inv_mul_knnBallObsSum_le`: tie-broken $k$-NN index set, closed
  ball index set, symmetric-difference comparability, and the $k$-NN vs. ball-sum sandwich bound.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`):
  - Section 2, regression setup and Eq. (2.1): `UniversalRegressor`,
    `IsBoundedZeroMeanNoise`, `regStepLaw`, `regTrainMeasure`, `regPointwiseMSE`, `regStepMSE`,
    `regAvgMSE`, `IsConsistentRegressor`, `regStepMSE_eq_integral_add_sigmaSq`,
    `sigmaSq_le_regStepMSE`, `sigmaSq_le_regAvgMSE`, `IndepFun.integral_sq_add_noise_sub_eq`.
  - Section 2, Eq. (2.9) and ball-estimator sandwich bound: `knnRank`, `knnIndexSet`,
    `ballIndexSet`, `knnBallCount`, `knnBallObsSum`, `knnUniversalRegressor`,
    `abs_knnUniversalRegressor_sub_inv_mul_knnBallObsSum_le`.

## Formalization notes

See `README.md#formalization-notes` for step-index conventions and boundedness of `h` in
Section 2 (`arXiv:2404.02262v1`).
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Inhomogeneous regression setup and bias-noise MSE decomposition -/

section RegressionSetup

/-- A universal regression rule in dimension `d` maps `n` training pairs in `Euc d × ℝ` and a
query covariate in `Euc d` to a real-valued prediction. -/
@[nolint defsWithUnderscore]
abbrev UniversalRegressor (d : ℕ) : Type := ∀ n : ℕ, (Fin n → Euc d × ℝ) → Euc d → ℝ

/-- Definitional expansion of `UniversalRegressor`. -/
theorem universalRegressor_def (d : ℕ) :
    UniversalRegressor d = (∀ n : ℕ, (Fin n → Euc d × ℝ) → Euc d → ℝ) := by rfl

/-- A probability measure `ν` on `ℝ` models bounded zero-mean noise with amplitude bound `C` and
variance `σSq` when `|u| ≤ C` a.e., `∫ u, u ∂ν = 0`, and `∫ u, u ^ 2 ∂ν = σSq`. -/
@[nolint defsWithUnderscore]
def IsBoundedZeroMeanNoise (ν : Measure ℝ) (C σSq : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, |u| ≤ C) ∧ (∫ u, u ∂ν = 0) ∧ (∫ u, u ^ 2 ∂ν = σSq)

/-- Definitional expansion of `IsBoundedZeroMeanNoise`. -/
theorem isBoundedZeroMeanNoise_def (ν : Measure ℝ) (C σSq : ℝ) :
    IsBoundedZeroMeanNoise ν C σSq = (IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, |u| ≤ C) ∧
      (∫ u, u ∂ν = 0) ∧ (∫ u, u ^ 2 ∂ν = σSq)) := by rfl

/-- Logical equivalence unfolding `IsBoundedZeroMeanNoise`. -/
theorem isBoundedZeroMeanNoise_iff {ν : Measure ℝ} {C σSq : ℝ} :
    IsBoundedZeroMeanNoise ν C σSq ↔ IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, |u| ≤ C) ∧
      (∫ u, u ∂ν = 0) ∧ (∫ u, u ^ 2 ∂ν = σSq) := Iff.rfl

/-- Probability-measure projection from `IsBoundedZeroMeanNoise`. -/
theorem IsBoundedZeroMeanNoise.isProbabilityMeasure {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : IsProbabilityMeasure ν := hν.1

/-- Almost-everywhere amplitude bound projection from `IsBoundedZeroMeanNoise`. -/
theorem IsBoundedZeroMeanNoise.ae_abs_le {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : ∀ᵐ u ∂ν, |u| ≤ C := hν.2.1

/-- Zero-mean projection from `IsBoundedZeroMeanNoise`. -/
theorem IsBoundedZeroMeanNoise.integral_eq_zero {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : ∫ u, u ∂ν = 0 := hν.2.2.1

/-- Second-moment projection from `IsBoundedZeroMeanNoise`. -/
theorem IsBoundedZeroMeanNoise.integral_sq_eq {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : ∫ u, u ^ 2 ∂ν = σSq := hν.2.2.2

/-- The amplitude bound `C` of a bounded zero-mean noise distribution is nonnegative. -/
theorem IsBoundedZeroMeanNoise.bound_nonneg {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : 0 ≤ C := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨u, hu⟩ := hν.ae_abs_le.exists; exact (abs_nonneg u).trans hu

/-- A bounded zero-mean noise variable is integrable. -/
theorem IsBoundedZeroMeanNoise.integrable_id {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : Integrable (fun u : ℝ ↦ u) ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine Integrable.of_bound aestronglyMeasurable_id C ?_
  filter_upwards [hν.ae_abs_le] with u hu; rwa [Real.norm_eq_abs]

/-- The square of a bounded zero-mean noise variable is integrable. -/
theorem IsBoundedZeroMeanNoise.integrable_sq {ν : Measure ℝ} {C σSq : ℝ}
    (hν : IsBoundedZeroMeanNoise ν C σSq) : Integrable (fun u : ℝ ↦ u ^ 2) ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (C ^ 2) ?_
  filter_upwards [hν.ae_abs_le] with u hu
  rw [Real.norm_eq_abs, abs_sq, ← sq_abs u]
  exact pow_le_pow_left₀ (abs_nonneg u) hu 2

/-- The covariate measure on `Euc d` associated with a real density function `f`. -/
@[nolint defsWithUnderscore]
noncomputable def regCovariateMeasure {d : ℕ} (f : Euc d → ℝ) : Measure (Euc d) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Function-level definitional expansion of `regCovariateMeasure`. -/
theorem regCovariateMeasure_def {d : ℕ} (f : Euc d → ℝ) :
    regCovariateMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- Pointwise evaluation of `regCovariateMeasure f`. -/
@[simp, grind =] theorem regCovariateMeasure_apply {d : ℕ} (f : Euc d → ℝ) :
    regCovariateMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- When `f` is a probability density on `Euc d`, `regCovariateMeasure f` is a probability
measure. -/
theorem isProbabilityMeasure_regCovariateMeasure {d : ℕ} {f : Euc d → ℝ}
    (hf : IsProbDensityOn volume f) : IsProbabilityMeasure (regCovariateMeasure f) := by
  rw [regCovariateMeasure_def]; exact hf.isProbabilityMeasure_withDensity

/-- Integration with respect to `regCovariateMeasure f` reduces to Lebesgue integration against
`f`. -/
theorem integral_regCovariateMeasure {d : ℕ} {f : Euc d → ℝ} (hf : IsProbDensityOn volume f)
    (φ : Euc d → ℝ) : ∫ x, φ x ∂(regCovariateMeasure f) = ∫ x, φ x * f x := by
  rw [regCovariateMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    hf.measurable.aemeasurable (ae_of_all _ hf.nonneg)]
  simp_rw [smul_eq_mul, mul_comm (f _)]

/-- The observation map sending a covariate-noise pair `(x, u)` to `(x, h x + u)`. -/
@[nolint defsWithUnderscore]
def regObsPair {d : ℕ} (h : Euc d → ℝ) (p : Euc d × ℝ) : Euc d × ℝ := (p.1, h p.1 + p.2)

/-- Function-level definitional expansion of `regObsPair`. -/
theorem regObsPair_def {d : ℕ} (h : Euc d → ℝ) :
    regObsPair h = fun p : Euc d × ℝ ↦ (p.1, h p.1 + p.2) := by rfl

/-- Pointwise evaluation of `regObsPair h p`. -/
@[simp, grind =] theorem regObsPair_apply {d : ℕ} (h : Euc d → ℝ) (p : Euc d × ℝ) :
    regObsPair h p = (p.1, h p.1 + p.2) := by rfl

/-- Measurability of `regObsPair h` when `h` is measurable. -/
theorem measurable_regObsPair {d : ℕ} {h : Euc d → ℝ} (hh : Measurable h) :
    Measurable (regObsPair h) :=
  measurable_fst.prodMk ((hh.comp measurable_fst).add measurable_snd)

/-- The single-step joint law of `(X_j, Y_j) = (X_j, h(X_j) + N_j)` on `Euc d × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def regStepLaw {d : ℕ} (f h : Euc d → ℝ) (ν : Measure ℝ) : Measure (Euc d × ℝ) :=
  ((regCovariateMeasure f).prod ν).map (regObsPair h)

/-- Definitional expansion of `regStepLaw`. -/
theorem regStepLaw_def {d : ℕ} (f h : Euc d → ℝ) (ν : Measure ℝ) :
    regStepLaw f h ν = ((regCovariateMeasure f).prod ν).map (regObsPair h) := by rfl

/-- Pointwise evaluation of `regStepLaw f h ν`. -/
@[simp, grind =] theorem regStepLaw_apply {d : ℕ} (f h : Euc d → ℝ) (ν : Measure ℝ) :
    regStepLaw f h ν = ((regCovariateMeasure f).prod ν).map (regObsPair h) := by rfl

/-- When `f` is a probability density, `h` is measurable, and `ν` is a probability measure,
`regStepLaw f h ν` is a probability measure on `Euc d × ℝ`. -/
theorem isProbabilityMeasure_regStepLaw {d : ℕ} {f h : Euc d → ℝ} {ν : Measure ℝ}
    (hf : IsProbDensityOn volume f) (hh : Measurable h) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (regStepLaw f h ν) := by
  have : IsProbabilityMeasure (regCovariateMeasure f) :=
    isProbabilityMeasure_regCovariateMeasure hf
  rw [regStepLaw_def]; refine ⟨?_⟩
  rw [Measure.map_apply (measurable_regObsPair hh) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- The joint distribution of the first `n` independent inhomogeneous training observations
`(X_j, Y_j)` (`j : Fin n`). -/
@[nolint defsWithUnderscore]
noncomputable def regTrainMeasure {d : ℕ} (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ)
    (ν : ℕ → Measure ℝ) (n : ℕ) : Measure (Fin n → Euc d × ℝ) :=
  Measure.pi (fun j : Fin n ↦ regStepLaw (f j) h (ν j))

/-- Definitional expansion of `regTrainMeasure`. -/
theorem regTrainMeasure_def {d : ℕ} (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ)
    (ν : ℕ → Measure ℝ) (n : ℕ) :
    regTrainMeasure f h ν n = Measure.pi (fun j : Fin n ↦ regStepLaw (f j) h (ν j)) := by rfl

/-- Pointwise evaluation of `regTrainMeasure f h ν n`. -/
@[simp, grind =] theorem regTrainMeasure_apply {d : ℕ} (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ)
    (ν : ℕ → Measure ℝ) (n : ℕ) :
    regTrainMeasure f h ν n = Measure.pi (fun j : Fin n ↦ regStepLaw (f j) h (ν j)) := by rfl

/-- When each `f i` is a probability density, `h` is measurable, and each `ν i` is a probability
measure, `regTrainMeasure f h ν n` is a probability measure. -/
theorem isProbabilityMeasure_regTrainMeasure {d : ℕ} {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ}
    {ν : ℕ → Measure ℝ} (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (n : ℕ) :
    IsProbabilityMeasure (regTrainMeasure f h ν n) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (regStepLaw (f j) h (ν j)) := fun j ↦ by
    have : IsProbabilityMeasure (ν j) := hν j
    exact isProbabilityMeasure_regStepLaw (hf j) hh
  rw [regTrainMeasure_def]; infer_instance

/-- The expected squared estimation error `𝔼[(g n smp x - h x)^2]` at query point `x`. -/
@[nolint defsWithUnderscore]
noncomputable def regPointwiseMSE {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) (x : Euc d) : ℝ :=
  ∫ smp, (g n smp x - h x) ^ 2 ∂(regTrainMeasure f h ν n)

/-- Function-level definitional expansion of `regPointwiseMSE`. -/
theorem regPointwiseMSE_def {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) :
    regPointwiseMSE g f h ν n =
      fun x ↦ ∫ smp, (g n smp x - h x) ^ 2 ∂(regTrainMeasure f h ν n) := by rfl

/-- Pointwise evaluation of `regPointwiseMSE g f h ν n x`. -/
@[simp, grind =] theorem regPointwiseMSE_apply {d : ℕ} (g : UniversalRegressor d)
    (f : ℕ → Euc d → ℝ) (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) (x : Euc d) :
    regPointwiseMSE g f h ν n x = ∫ smp, (g n smp x - h x) ^ 2 ∂(regTrainMeasure f h ν n) := by
  rfl

/-- Nonnegativity of `regPointwiseMSE g f h ν n x`. -/
theorem regPointwiseMSE_nonneg {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) (x : Euc d) :
    0 ≤ regPointwiseMSE g f h ν n x := by
  rw [regPointwiseMSE_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The step mean-squared prediction error `𝔼[(Y_{n+1} - Z_{n+1})^2]` at step `n`. -/
@[nolint defsWithUnderscore]
noncomputable def regStepMSE {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x, (∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
    ∂(regTrainMeasure f h ν n)) ∂(regCovariateMeasure (f n))

/-- Function-level definitional expansion of `regStepMSE`. -/
theorem regStepMSE_def {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) :
    regStepMSE g f h ν = fun n : ℕ ↦
      ∫ x, (∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        ∂(regTrainMeasure f h ν n)) ∂(regCovariateMeasure (f n)) := by rfl

/-- Pointwise evaluation of `regStepMSE g f h ν n`. -/
@[simp, grind =] theorem regStepMSE_apply {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) :
    regStepMSE g f h ν n =
      ∫ x, (∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        ∂(regTrainMeasure f h ν n)) ∂(regCovariateMeasure (f n)) := by rfl

/-- The Cesàro average mean-squared prediction error `n⁻¹ ∑_{i < n} regStepMSE g f h ν i`. -/
@[nolint defsWithUnderscore]
noncomputable def regAvgMSE {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) : ℝ :=
  inhomCesaroMean (regStepMSE g f h ν) n

/-- Function-level definitional expansion of `regAvgMSE`. -/
theorem regAvgMSE_def {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) :
    regAvgMSE g f h ν = inhomCesaroMean (regStepMSE g f h ν) := by rfl

/-- Pointwise evaluation of `regAvgMSE g f h ν n`. -/
@[simp, grind =] theorem regAvgMSE_apply {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (n : ℕ) :
    regAvgMSE g f h ν n = inhomCesaroMean (regStepMSE g f h ν) n := by rfl

/-- A universal regressor `g` is consistent for `(f, h, ν)` with noise variance `σSq` if each
`g n` is jointly measurable, all nested Bochner integrals defining `regStepMSE g f h ν n` are
integrable, and `regAvgMSE g f h ν n → σSq` as `n → ∞`. -/
@[nolint defsWithUnderscore]
def IsConsistentRegressor {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (σSq : ℝ) : Prop :=
  (∀ n, Measurable (Function.uncurry (g n))) ∧
  (∀ n x smp, Integrable (fun u ↦ (h x + u - g n smp x) ^ 2) (ν n)) ∧
  (∀ n x, Integrable (fun smp ↦ ∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
    (regTrainMeasure f h ν n)) ∧
  (∀ n, Integrable (fun x ↦ ∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
    ∂(regTrainMeasure f h ν n)) (regCovariateMeasure (f n))) ∧
  Tendsto (regAvgMSE g f h ν) atTop (𝓝 σSq)

/-- Definitional expansion of `IsConsistentRegressor`. -/
theorem isConsistentRegressor_def {d : ℕ} (g : UniversalRegressor d) (f : ℕ → Euc d → ℝ)
    (h : Euc d → ℝ) (ν : ℕ → Measure ℝ) (σSq : ℝ) :
    IsConsistentRegressor g f h ν σSq =
      ((∀ n, Measurable (Function.uncurry (g n))) ∧
      (∀ n x smp, Integrable (fun u ↦ (h x + u - g n smp x) ^ 2) (ν n)) ∧
      (∀ n x, Integrable (fun smp ↦ ∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        (regTrainMeasure f h ν n)) ∧
      (∀ n, Integrable (fun x ↦ ∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        ∂(regTrainMeasure f h ν n)) (regCovariateMeasure (f n))) ∧
      Tendsto (regAvgMSE g f h ν) atTop (𝓝 σSq)) := by rfl

/-- Logical equivalence unfolding `IsConsistentRegressor`. -/
theorem isConsistentRegressor_iff {d : ℕ} {g : UniversalRegressor d}
    {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {σSq : ℝ} :
    IsConsistentRegressor g f h ν σSq ↔
      (∀ n, Measurable (Function.uncurry (g n))) ∧
      (∀ n x smp, Integrable (fun u ↦ (h x + u - g n smp x) ^ 2) (ν n)) ∧
      (∀ n x, Integrable (fun smp ↦ ∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        (regTrainMeasure f h ν n)) ∧
      (∀ n, Integrable (fun x ↦ ∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        ∂(regTrainMeasure f h ν n)) (regCovariateMeasure (f n))) ∧
      Tendsto (regAvgMSE g f h ν) atTop (𝓝 σSq) := Iff.rfl

/-- Constructor for `IsConsistentRegressor` from joint measurability, sample-wise `L^2`
integrability, covariate-weighted pointwise MSE integrability, and Cesàro MSE convergence. -/
theorem isConsistentRegressor_of_integrable {d : ℕ} {g : UniversalRegressor d}
    {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {C σSq : ℝ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (hg_meas : ∀ n, Measurable (Function.uncurry (g n)))
    (hg_sample : ∀ n x, Integrable (fun smp ↦ (g n smp x - h x) ^ 2) (regTrainMeasure f h ν n))
    (hg_x : ∀ n, Integrable (fun x ↦ regPointwiseMSE g f h ν n x * f n x) volume)
    (htend : Tendsto (regAvgMSE g f h ν) atTop (𝓝 σSq)) :
    IsConsistentRegressor g f h ν σSq := by
  have hinner : ∀ n x smp, ∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n) = (g n smp x - h x) ^ 2 + σSq :=
      fun n x smp ↦ by
    have : IsProbabilityMeasure (ν n) := (hν n).isProbabilityMeasure
    let a := g n smp x - h x
    have hint1 : Integrable (fun _ : ℝ ↦ a ^ 2) (ν n) := integrable_const (a ^ 2)
    have hint2 : Integrable (fun u : ℝ ↦ (-2 * a) * u) (ν n) :=
      (hν n).integrable_id.const_mul (-2 * a)
    have hint12 : Integrable (fun u : ℝ ↦ a ^ 2 + (-2 * a) * u) (ν n) := hint1.add hint2
    have hid : (fun u : ℝ ↦ (h x + u - g n smp x) ^ 2) =
        fun u ↦ (a ^ 2 + (-2 * a) * u) + u ^ 2 := by ext u; dsimp [a]; ring
    rw [hid, integral_add hint12 (hν n).integrable_sq, integral_add hint1 hint2,
      integral_const, probReal_univ, one_smul, integral_const_mul, (hν n).integral_eq_zero,
      (hν n).integral_sq_eq]; ring
  refine ⟨hg_meas, ?_, ?_, ?_, htend⟩
  · intro n x smp
    have : IsProbabilityMeasure (ν n) := (hν n).isProbabilityMeasure
    let a := g n smp x - h x
    have hid : (fun u : ℝ ↦ (h x + u - g n smp x) ^ 2) =
        fun u ↦ (a ^ 2 + (-2 * a) * u) + u ^ 2 := by ext u; dsimp [a]; ring
    rw [hid]
    exact ((integrable_const (a ^ 2)).add
      ((hν n).integrable_id.const_mul (-2 * a))).add (hν n).integrable_sq
  · intro n x
    simp_rw [hinner n x]
    have : IsProbabilityMeasure (regTrainMeasure f h ν n) :=
      isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
    exact (hg_sample n x).add (integrable_const σSq)
  · intro n
    have : IsProbabilityMeasure (regTrainMeasure f h ν n) :=
      isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
    have hmid : ∀ x, ∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
        ∂(regTrainMeasure f h ν n) = regPointwiseMSE g f h ν n x + σSq := fun x ↦ by
      simp_rw [hinner n x]
      rw [integral_add (hg_sample n x) (integrable_const σSq), integral_const, probReal_univ,
        one_smul, regPointwiseMSE_apply]
    simp_rw [hmid]
    have : IsProbabilityMeasure (regCovariateMeasure (f n)) :=
      isProbabilityMeasure_regCovariateMeasure (hf n)
    have hint_mse : Integrable (regPointwiseMSE g f h ν n) (regCovariateMeasure (f n)) := by
      rw [regCovariateMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (hf n).measurable.aemeasurable (ae_of_all _ (hf n).nonneg)]
      simpa [smul_eq_mul, mul_comm (f n _)] using hg_x n
    exact hint_mse.add (integrable_const σSq)

/-- **Bias-noise orthogonal decomposition for `regStepMSE`**: when each `f i` is a probability
density, `h` is measurable, and each `ν i` is bounded zero-mean noise of variance `σSq`,
`regStepMSE g f h ν n = (∫ x, regPointwiseMSE g f h ν n x * f n x) + σSq`. -/
theorem regStepMSE_eq_integral_add_sigmaSq {d : ℕ} (g : UniversalRegressor d)
    {f : ℕ → Euc d → ℝ} {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {C σSq : ℝ} {n : ℕ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (hg_sample : ∀ x, Integrable (fun smp ↦ (g n smp x - h x) ^ 2) (regTrainMeasure f h ν n))
    (hg_x : Integrable (fun x ↦ regPointwiseMSE g f h ν n x * f n x) volume) :
    regStepMSE g f h ν n = (∫ x, regPointwiseMSE g f h ν n x * f n x) + σSq := by
  have : IsProbabilityMeasure (regTrainMeasure f h ν n) :=
    isProbabilityMeasure_regTrainMeasure hf hh (fun i ↦ (hν i).isProbabilityMeasure) n
  have : IsProbabilityMeasure (regCovariateMeasure (f n)) :=
    isProbabilityMeasure_regCovariateMeasure (hf n)
  have hinner : ∀ x smp, ∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n) = (g n smp x - h x) ^ 2 + σSq :=
      fun x smp ↦ by
    have : IsProbabilityMeasure (ν n) := (hν n).isProbabilityMeasure
    let a := g n smp x - h x
    have hint1 : Integrable (fun _ : ℝ ↦ a ^ 2) (ν n) := integrable_const (a ^ 2)
    have hint2 : Integrable (fun u : ℝ ↦ (-2 * a) * u) (ν n) :=
      (hν n).integrable_id.const_mul (-2 * a)
    have hint12 : Integrable (fun u : ℝ ↦ a ^ 2 + (-2 * a) * u) (ν n) := hint1.add hint2
    have hid : (fun u : ℝ ↦ (h x + u - g n smp x) ^ 2) = fun u ↦ (a ^ 2 + (-2 * a) * u) + u ^ 2 :=
      by ext u; dsimp [a]; ring
    rw [hid, integral_add hint12 (hν n).integrable_sq, integral_add hint1 hint2, integral_const,
      probReal_univ, one_smul, integral_const_mul, (hν n).integral_eq_zero,
      (hν n).integral_sq_eq]; ring
  have hmid : ∀ x, ∫ smp, (∫ u, (h x + u - g n smp x) ^ 2 ∂(ν n))
      ∂(regTrainMeasure f h ν n) = regPointwiseMSE g f h ν n x + σSq := fun x ↦ by
    simp_rw [hinner x]
    rw [integral_add (hg_sample x) (integrable_const σSq), integral_const, probReal_univ,
      one_smul, regPointwiseMSE_apply]
  rw [regStepMSE_apply]; simp_rw [hmid]
  have hint_mse : Integrable (regPointwiseMSE g f h ν n) (regCovariateMeasure (f n)) := by
    rw [regCovariateMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (hf n).measurable.aemeasurable (ae_of_all _ (hf n).nonneg)]
    simpa [smul_eq_mul, mul_comm (f n _)] using hg_x
  rw [integral_add hint_mse (integrable_const σSq), integral_const, probReal_univ, one_smul,
    integral_regCovariateMeasure (hf n)]

/-- **Universal noise-floor lower bound for `regStepMSE`**: under the hypotheses of
`regStepMSE_eq_integral_add_sigmaSq`, `σSq ≤ regStepMSE g f h ν n`. -/
theorem sigmaSq_le_regStepMSE {d : ℕ} (g : UniversalRegressor d) {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {C σSq : ℝ} {n : ℕ}
    (hf : ∀ i, IsProbDensityOn volume (f i)) (hh : Measurable h)
    (hν : ∀ i, IsBoundedZeroMeanNoise (ν i) C σSq)
    (hg_sample : ∀ x, Integrable (fun smp ↦ (g n smp x - h x) ^ 2) (regTrainMeasure f h ν n))
    (hg_x : Integrable (fun x ↦ regPointwiseMSE g f h ν n x * f n x) volume) :
    σSq ≤ regStepMSE g f h ν n := by
  rw [regStepMSE_eq_integral_add_sigmaSq g hf hh hν hg_sample hg_x]
  have hnn : 0 ≤ ∫ x, regPointwiseMSE g f h ν n x * f n x :=
    integral_nonneg fun x ↦ mul_nonneg (regPointwiseMSE_nonneg g f h ν n x) ((hf n).nonneg x)
  linarith

/-- **Universal noise-floor lower bound for `regAvgMSE`**: for `n ≠ 0`, if
`σSq ≤ regStepMSE g f h ν i` holds for every `i < n`, then `σSq ≤ regAvgMSE g f h ν n`. -/
theorem sigmaSq_le_regAvgMSE {d : ℕ} (g : UniversalRegressor d) {f : ℕ → Euc d → ℝ}
    {h : Euc d → ℝ} {ν : ℕ → Measure ℝ} {σSq : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hstep : ∀ i < n, σSq ≤ regStepMSE g f h ν i) :
    σSq ≤ regAvgMSE g f h ν n := by
  rw [regAvgMSE_apply, ← inhomCesaroMean_const (c := σSq) hn]
  exact inhomCesaroMean_le_of_forall_le hstep

/-- **Random-variable bias-noise orthogonal decomposition**: if `Z - h ∘ X` is independent of
zero-mean noise `N` with variance `σSq`, then `𝔼[(h(X) + N - Z)^2] = 𝔼[(Z - h(X))^2] + σSq`. -/
theorem IndepFun.integral_sq_add_noise_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → Euc d} {h : Euc d → ℝ} {N Z : Ω → ℝ} {σSq : ℝ}
    (h_indep : IndepFun (fun ω ↦ Z ω - h (X ω)) N P)
    (hD_lp : MemLp (fun ω ↦ Z ω - h (X ω)) 2 P) (hN_lp : MemLp N 2 P)
    (hN_mean : ∫ ω, N ω ∂P = 0) (hN_var : ∫ ω, (N ω) ^ 2 ∂P = σSq) :
    ∫ ω, (h (X ω) + N ω - Z ω) ^ 2 ∂P = (∫ ω, (Z ω - h (X ω)) ^ 2 ∂P) + σSq := by
  let D : Ω → ℝ := fun ω ↦ h (X ω) - Z ω
  have hD_mem : MemLp D 2 P := (show D = -(fun ω ↦ Z ω - h (X ω)) by ext ω; dsimp [D]; ring) ▸
    hD_lp.neg
  have hDN_indep : IndepFun D N P := by
    simpa [Function.comp_def, D, neg_sub] using h_indep.comp measurable_neg measurable_id
  have hvar_add : Var[D + N; P] = Var[D; P] + Var[N; P] := hDN_indep.variance_add hD_mem hN_lp
  have hDN_mean : ∫ ω, (D + N) ω ∂P = ∫ ω, D ω ∂P := by
    change ∫ ω, (D ω + N ω) ∂P = ∫ ω, D ω ∂P
    rw [integral_add (hD_mem.integrable one_le_two) (hN_lp.integrable one_le_two),
      hN_mean, add_zero]
  have hvar_DN : Var[D + N; P] = (∫ ω, (D ω + N ω) ^ 2 ∂P) - (∫ ω, D ω ∂P) ^ 2 := by
    rw [variance_eq_sub (hD_mem.add hN_lp), hDN_mean]; rfl
  have hvar_D : Var[D; P] = (∫ ω, (D ω) ^ 2 ∂P) - (∫ ω, D ω ∂P) ^ 2 := variance_eq_sub hD_mem
  have hvar_N : Var[N; P] = σSq := by
    rw [variance_eq_sub hN_lp, hN_mean]; change (∫ ω, (N ω) ^ 2 ∂P) - 0 ^ 2 = σSq
    rw [hN_var]; ring
  have hrew1 : (fun ω ↦ (h (X ω) + N ω - Z ω) ^ 2) = fun ω ↦ (D ω + N ω) ^ 2 := by
    ext ω; dsimp [D]; ring
  have hrew2 : (fun ω ↦ (Z ω - h (X ω)) ^ 2) = fun ω ↦ (D ω) ^ 2 := by ext ω; dsimp [D]; ring
  rw [hrew1, hrew2]; linarith [hvar_add, hvar_DN, hvar_D, hvar_N]

end RegressionSetup

/-! ### 2. Tie-broken $k$-NN index set, ball estimators, and universal $k$-NN regressor -/

section KnnAndBallEstimators

/-- The tie-broken distance rank of training index `i : Fin n` relative to query point `x`. -/
@[nolint defsWithUnderscore]
noncomputable def knnRank {d n : ℕ} (X : Fin n → Euc d) (x : Euc d) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦
    dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i))).card

/-- Function-level definitional expansion of `knnRank`. -/
theorem knnRank_def {d n : ℕ} (X : Fin n → Euc d) (x : Euc d) :
    knnRank X x = fun i : Fin n ↦ (Finset.univ.filter (fun j : Fin n ↦
      dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i))).card := by rfl

/-- Pointwise evaluation of `knnRank X x i`. -/
@[simp, grind =] theorem knnRank_apply {d n : ℕ} (X : Fin n → Euc d) (x : Euc d) (i : Fin n) :
    knnRank X x i = (Finset.univ.filter (fun j : Fin n ↦
      dist (X j) x < dist (X i) x ∨ (dist (X j) x = dist (X i) x ∧ j < i))).card := by rfl

attribute [irreducible] knnRank

/-- Strict monotonicity of `knnRank X x` with respect to the tie-broken distance order. -/
theorem knnRank_lt_of_dist_lt_or_eq {d n : ℕ} (X : Fin n → Euc d) (x : Euc d) {i j : Fin n}
    (hij : dist (X i) x < dist (X j) x ∨ (dist (X i) x = dist (X j) x ∧ i < j)) :
    knnRank X x i < knnRank X x j := by
  rw [knnRank_apply, knnRank_apply]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun hEq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ha_lt | ⟨ha_eq, ha_idx⟩
    · exact Or.inl (hij.elim (ha_lt.trans ·) fun h ↦ ha_lt.trans_eq h.1)
    · exact hij.elim (fun h ↦ Or.inl (ha_eq.trans_lt h))
        fun h ↦ Or.inr ⟨ha_eq.trans h.1, ha_idx.trans h.2⟩
  · have hi_in : i ∈ Finset.univ.filter (fun a : Fin n ↦
        dist (X a) x < dist (X j) x ∨ (dist (X a) x = dist (X j) x ∧ a < j)) := by simp [hij]
    rw [← hEq] at hi_in
    simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false, or_self] at hi_in

/-- For any `X` and `x`, the tie-broken rank map `knnRank X x : Fin n → ℕ` is injective. -/
theorem knnRank_injective {d n : ℕ} (X : Fin n → Euc d) (x : Euc d) :
    Function.Injective (knnRank X x) := by
  intro i j hij
  rcases lt_trichotomy (dist (X i) x) (dist (X j) x) with hlt | heq | hgt
  · exact absurd hij (knnRank_lt_of_dist_lt_or_eq X x (Or.inl hlt)).ne
  · rcases lt_trichotomy i j with hij_lt | rfl | hij_gt
    · exact absurd hij (knnRank_lt_of_dist_lt_or_eq X x (Or.inr ⟨heq, hij_lt⟩)).ne
    · rfl
    · exact absurd hij.symm (knnRank_lt_of_dist_lt_or_eq X x (Or.inr ⟨heq.symm, hij_gt⟩)).ne
  · exact absurd hij.symm (knnRank_lt_of_dist_lt_or_eq X x (Or.inl hgt)).ne

/-- The $k$-nearest neighbour index set `𝒩_k(x) ⊆ Fin n` of query point `x` in `X`. -/
@[nolint defsWithUnderscore]
noncomputable def knnIndexSet {d n : ℕ} (k : ℕ) (X : Fin n → Euc d) (x : Euc d) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ knnRank X x i < k)

/-- Definitional expansion of `knnIndexSet`. -/
theorem knnIndexSet_def {d n : ℕ} (k : ℕ) (X : Fin n → Euc d) (x : Euc d) :
    knnIndexSet k X x = Finset.univ.filter (fun i : Fin n ↦ knnRank X x i < k) := by rfl

/-- Pointwise evaluation of `knnIndexSet k X x`. -/
theorem knnIndexSet_apply {d n : ℕ} (k : ℕ) (X : Fin n → Euc d) (x : Euc d) :
    knnIndexSet k X x = Finset.univ.filter (fun i : Fin n ↦ knnRank X x i < k) := by rfl

/-- Membership characterization for `knnIndexSet k X x`. -/
@[simp, grind =] theorem mem_knnIndexSet_iff {d n : ℕ} {k : ℕ} {X : Fin n → Euc d} {x : Euc d}
    {i : Fin n} : i ∈ knnIndexSet k X x ↔ knnRank X x i < k := by
  rw [knnIndexSet_def, Finset.mem_filter]; simp

/-- The cardinality of `knnIndexSet k X x` is always `min k n`. -/
@[simp] theorem card_knnIndexSet {d n : ℕ} (k : ℕ) (X : Fin n → Euc d) (x : Euc d) :
    (knnIndexSet k X x).card = min k n := by
  have hlt : ∀ i : Fin n, knnRank X x i < n := fun i ↦ by
    rw [knnRank_apply]
    refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩)).trans_eq (by simp)
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    rw [← hEq] at hi; simp at hi
  have huniv : Finset.univ.image (knnRank X x) = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_range.mpr (hlt i)
    · rw [Finset.card_range, Finset.card_image_of_injective _ (knnRank_injective X x),
        Finset.card_univ, Fintype.card_fin]
  have himg : (knnIndexSet k X x).image (knnRank X x) = Finset.range (min k n) := by
    ext m
    simp only [Finset.mem_image, mem_knnIndexSet_iff, Finset.mem_range, lt_min_iff]
    refine ⟨fun ⟨i, hi_lt, hEq⟩ ↦ ⟨hEq ▸ hi_lt, hEq ▸ hlt i⟩, fun ⟨hm_k, hm_n⟩ ↦ ?_⟩
    have hm_in : m ∈ Finset.univ.image (knnRank X x) := by
      rw [huniv]; exact Finset.mem_range.mpr hm_n
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm_in; exact ⟨i, hm_k, rfl⟩
  rw [← Finset.card_image_of_injective _ (knnRank_injective X x), himg, Finset.card_range]

/-- **Nearest-neighbour distance separation property**: every point `i ∈ knnIndexSet k X x` lies
at distance at most `dist (X j) x` from `x` for every `j ∉ knnIndexSet k X x`. -/
theorem dist_le_of_mem_knnIndexSet {d n : ℕ} {k : ℕ} {X : Fin n → Euc d} {x : Euc d}
    {i j : Fin n} (hi : i ∈ knnIndexSet k X x) (hj : j ∉ knnIndexSet k X x) :
    dist (X i) x ≤ dist (X j) x := by
  rw [mem_knnIndexSet_iff] at hi hj
  have hrank_lt : knnRank X x i < knnRank X x j := lt_of_lt_of_le hi (Nat.le_of_not_lt hj)
  by_contra hgt
  exact absurd (knnRank_lt_of_dist_lt_or_eq X x (Or.inl (lt_of_not_ge hgt))) hrank_lt.not_gt

/-- The set of training indices `i : Fin n` whose covariate `X i` lies in `closedBall x r`. -/
@[nolint defsWithUnderscore]
noncomputable def ballIndexSet {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ dist (X i) x ≤ r)

/-- Definitional expansion of `ballIndexSet`. -/
theorem ballIndexSet_def {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    ballIndexSet r X x = Finset.univ.filter (fun i : Fin n ↦ dist (X i) x ≤ r) := by rfl

/-- Pointwise evaluation of `ballIndexSet r X x`. -/
theorem ballIndexSet_apply {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    ballIndexSet r X x = Finset.univ.filter (fun i : Fin n ↦ dist (X i) x ≤ r) := by rfl

/-- Membership characterization for `ballIndexSet r X x`. -/
@[simp, grind =] theorem mem_ballIndexSet_iff {d n : ℕ} {r : ℝ} {X : Fin n → Euc d} {x : Euc d}
    {i : Fin n} : i ∈ ballIndexSet r X x ↔ dist (X i) x ≤ r := by
  rw [ballIndexSet_def, Finset.mem_filter]; simp

/-- The cardinality of `ballIndexSet r X x` is at most `n`. -/
theorem card_ballIndexSet_le {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    (ballIndexSet r X x).card ≤ n := by
  rw [ballIndexSet_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- **Ball vs. $k$-NN comparability lemma**: for any radius `r : ℝ`, either every training point
in `closedBall x r` belongs to `knnIndexSet k X x`, or `knnIndexSet k X x` is contained in
`ballIndexSet r X x`. -/
theorem ballIndexSet_subset_knnIndexSet_or_knnIndexSet_subset_ballIndexSet {d n : ℕ}
    (k : ℕ) (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    ballIndexSet r X x ⊆ knnIndexSet k X x ∨ knnIndexSet k X x ⊆ ballIndexSet r X x := by
  by_cases hsub : ballIndexSet r X x ⊆ knnIndexSet k X x
  · exact Or.inl hsub
  · refine Or.inr fun i hi ↦ ?_
    obtain ⟨j, hj_ball, hj_not_knn⟩ := Finset.not_subset.mp hsub
    rw [mem_ballIndexSet_iff] at hj_ball ⊢
    exact (dist_le_of_mem_knnIndexSet hi hj_not_knn).trans hj_ball

/-- The number of covariate sample points `N_X(x) = ∑_{i < n} 1(X_i ∈ B_r(x))` in
`closedBall x r`. -/
@[nolint defsWithUnderscore]
noncomputable def knnBallCount {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) : ℕ :=
  (ballIndexSet r X x).card

/-- Definitional expansion of `knnBallCount`. -/
theorem knnBallCount_def {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    knnBallCount r X x = (ballIndexSet r X x).card := by rfl

/-- Pointwise evaluation of `knnBallCount r X x`. -/
@[simp, grind =] theorem knnBallCount_apply {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    knnBallCount r X x = (ballIndexSet r X x).card := by rfl

/-- Upper bound `knnBallCount r X x ≤ n`. -/
theorem knnBallCount_le {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    knnBallCount r X x ≤ n := by
  rw [knnBallCount_def]; exact card_ballIndexSet_le r X x

/-- The real cast of `knnBallCount r X x` equals the sum of closed-ball indicators over
`Fin n`. -/
theorem knnBallCount_cast_eq_sum_indicator {d n : ℕ} (r : ℝ) (X : Fin n → Euc d) (x : Euc d) :
    (knnBallCount r X x : ℝ) =
      ∑ i : Fin n, (closedBall x r).indicator (fun _ ↦ (1 : ℝ)) (X i) := by
  rw [knnBallCount_def, ballIndexSet_def, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : dist (X i) x ≤ r <;> simp [mem_closedBall, hi]

/-- The local ball observation sum `Z_{est}(x) = ∑_{i < n} Y_i 1(X_i ∈ B_r(x))`. -/
@[nolint defsWithUnderscore]
noncomputable def knnBallObsSum {d n : ℕ} (r : ℝ) (smp : Fin n → Euc d × ℝ) (x : Euc d) : ℝ :=
  ∑ i ∈ ballIndexSet r (fun j ↦ (smp j).1) x, (smp i).2

/-- Definitional expansion of `knnBallObsSum`. -/
theorem knnBallObsSum_def {d n : ℕ} (r : ℝ) (smp : Fin n → Euc d × ℝ) (x : Euc d) :
    knnBallObsSum r smp x = ∑ i ∈ ballIndexSet r (fun j ↦ (smp j).1) x, (smp i).2 := by rfl

/-- Pointwise evaluation of `knnBallObsSum r smp x`. -/
@[simp, grind =] theorem knnBallObsSum_apply {d n : ℕ} (r : ℝ) (smp : Fin n → Euc d × ℝ)
    (x : Euc d) :
    knnBallObsSum r smp x = ∑ i ∈ ballIndexSet r (fun j ↦ (smp j).1) x, (smp i).2 := by rfl

/-- Representation of `knnBallObsSum r smp x` as a sum of closed-ball indicators. -/
theorem knnBallObsSum_eq_sum_indicator {d n : ℕ} (r : ℝ) (smp : Fin n → Euc d × ℝ) (x : Euc d) :
    knnBallObsSum r smp x =
      ∑ i : Fin n, (closedBall x r).indicator (fun _ ↦ (smp i).2) (smp i).1 := by
  rw [knnBallObsSum_def, ballIndexSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : dist (smp i).1 x ≤ r <;> simp [mem_closedBall, hi]

private lemma abs_sum_sub_sum_le_of_subset {ι : Type*} {s t : Finset ι} {Y : ι → ℝ} {B : ℝ}
    (hst : s ⊆ t) (hY : ∀ i ∈ t, |Y i| ≤ B) :
    |(∑ i ∈ t, Y i) - (∑ i ∈ s, Y i)| ≤ B * ((t.card : ℝ) - (s.card : ℝ)) := by
  classical
  have hsplit : (∑ i ∈ t, Y i) - (∑ i ∈ s, Y i) = ∑ i ∈ t \ s, Y i := by
    linarith [Finset.sum_sdiff hst (f := Y)]
  rw [hsplit]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi ↦ hY i (Finset.mem_sdiff.mp hi).1)).trans_eq ?_
  simp [Finset.card_sdiff, Finset.inter_eq_left.mpr hst,
    Nat.cast_sub (Finset.card_le_card hst), mul_comm]

/-- **Observation sum comparison between `knnIndexSet` and `ballIndexSet`**: if `|Y i| ≤ B` for
all `i : Fin n`, then the difference between the $k$-NN sum and the radius-`r` ball sum is at
most `B * |(knnBallCount r X x : ℝ) - min k n|`. -/
theorem abs_sum_knnIndexSet_sub_sum_ballIndexSet_le {d n : ℕ} (k : ℕ) (r : ℝ)
    (X : Fin n → Euc d) (Y : Fin n → ℝ) (x : Euc d) {B : ℝ} (hY : ∀ i : Fin n, |Y i| ≤ B) :
    |(∑ i ∈ knnIndexSet k X x, Y i) - (∑ i ∈ ballIndexSet r X x, Y i)| ≤
      B * |(knnBallCount r X x : ℝ) - ((min k n : ℕ) : ℝ)| := by
  rcases ballIndexSet_subset_knnIndexSet_or_knnIndexSet_subset_ballIndexSet k r X x with h1 | h2
  · have hle := abs_sum_sub_sum_le_of_subset h1 (fun i _ ↦ hY i)
    have hcast : ((ballIndexSet r X x).card : ℝ) ≤ ((knnIndexSet k X x).card : ℝ) := by
      exact_mod_cast Finset.card_le_card h1
    have hdiff : ((knnIndexSet k X x).card : ℝ) - ((ballIndexSet r X x).card : ℝ) =
        |(knnBallCount r X x : ℝ) - ((min k n : ℕ) : ℝ)| := by
      rw [knnBallCount_def, ← card_knnIndexSet k X x, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hcast)]
    rwa [hdiff] at hle
  · have hle := abs_sum_sub_sum_le_of_subset h2 (fun i _ ↦ hY i)
    have hcast : ((knnIndexSet k X x).card : ℝ) ≤ ((ballIndexSet r X x).card : ℝ) := by
      exact_mod_cast Finset.card_le_card h2
    have hdiff : ((ballIndexSet r X x).card : ℝ) - ((knnIndexSet k X x).card : ℝ) =
        |(knnBallCount r X x : ℝ) - ((min k n : ℕ) : ℝ)| := by
      rw [knnBallCount_def, ← card_knnIndexSet k X x, abs_of_nonneg (sub_nonneg.mpr hcast)]
    rwa [abs_sub_comm, hdiff] at hle

/-- The universal $k$-nearest neighbour ($k$-NN) regression rule in dimension `d` associated with
schedule `k : ℕ → ℕ`, averaging responses over `knnIndexSet (k n)` (and `0` if `k n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def knnUniversalRegressor (d : ℕ) (k : ℕ → ℕ) : UniversalRegressor d :=
  fun n smp x ↦ if k n = 0 then 0
    else (k n : ℝ)⁻¹ * ∑ i ∈ knnIndexSet (k n) (fun j ↦ (smp j).1) x, (smp i).2

/-- Function-level definitional expansion of `knnUniversalRegressor`. -/
theorem knnUniversalRegressor_def (d : ℕ) (k : ℕ → ℕ) :
    knnUniversalRegressor d k = fun n smp x ↦ if k n = 0 then 0
      else (k n : ℝ)⁻¹ * ∑ i ∈ knnIndexSet (k n) (fun j ↦ (smp j).1) x, (smp i).2 := by rfl

/-- Pointwise evaluation of `knnUniversalRegressor d k n smp x`. -/
@[simp, grind =] theorem knnUniversalRegressor_apply (d : ℕ) (k : ℕ → ℕ) (n : ℕ)
    (smp : Fin n → Euc d × ℝ) (x : Euc d) :
    knnUniversalRegressor d k n smp x = if k n = 0 then 0
      else (k n : ℝ)⁻¹ * ∑ i ∈ knnIndexSet (k n) (fun j ↦ (smp j).1) x, (smp i).2 := by rfl

/-- When every training response satisfies `|(smp i).2| ≤ B` with `0 ≤ B`, the $k$-NN regressor
output satisfies `|knnUniversalRegressor d k n smp x| ≤ B`. -/
theorem abs_knnUniversalRegressor_le {d : ℕ} (k : ℕ → ℕ) {n : ℕ} (smp : Fin n → Euc d × ℝ)
    (x : Euc d) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ i : Fin n, |(smp i).2| ≤ B) :
    |knnUniversalRegressor d k n smp x| ≤ B := by
  rw [knnUniversalRegressor_apply]; split_ifs with hk0
  · simpa using hB
  · have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    have h1 : |∑ i ∈ knnIndexSet (k n) (fun j ↦ (smp j).1) x, (smp i).2| ≤
        ((min (k n) n : ℕ) : ℝ) * B :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hY i)).trans_eq
        (by rw [Finset.sum_const, card_knnIndexSet, nsmul_eq_mul])
    have h2 := h1.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.min_le_left (k n) n)) hB)
    exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hk_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hk_pos.ne' B)

/-- **Key $k$-NN vs. ball-estimator sandwich bound**: when `0 < k n ≤ n` and `|(smp i).2| ≤ B`
for all `i`, `|knnUniversalRegressor d k n smp x - (k n)⁻¹ * knnBallObsSum r smp x|` is bounded
above by `B * (k n)⁻¹ * |knnBallCount r (fun j ↦ (smp j).1) x - k n|`. -/
theorem abs_knnUniversalRegressor_sub_inv_mul_knnBallObsSum_le {d : ℕ} (k : ℕ → ℕ) {n : ℕ}
    (r : ℝ) (smp : Fin n → Euc d × ℝ) (x : Euc d) {B : ℝ}
    (hk_pos : 0 < k n) (hkn : k n ≤ n) (hY : ∀ i : Fin n, |(smp i).2| ≤ B) :
    |knnUniversalRegressor d k n smp x - (k n : ℝ)⁻¹ * knnBallObsSum r smp x| ≤
      B * (k n : ℝ)⁻¹ * |(knnBallCount r (fun j ↦ (smp j).1) x : ℝ) - (k n : ℝ)| := by
  have hk_real : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_pos
  simp only [knnUniversalRegressor_apply, hk_pos.ne', ↓reduceIte, knnBallObsSum_def, ← mul_sub]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_real.le)]
  have hsum := abs_sum_knnIndexSet_sub_sum_ballIndexSet_le (k n) r
    (fun j ↦ (smp j).1) (fun j ↦ (smp j).2) x hY
  rw [Nat.min_eq_left hkn] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_real.le)).trans_eq (by ring)

/-- Joint measurability of `(smp, x) ↦ knnUniversalRegressor d k n smp x`. -/
theorem measurable_knnUniversalRegressor_uncurry {d : ℕ} (k : ℕ → ℕ) (n : ℕ) :
    Measurable (fun p : (Fin n → Euc d × ℝ) × Euc d ↦
      knnUniversalRegressor d k n p.1 p.2) := by
  by_cases hk0 : k n = 0
  · simp [knnUniversalRegressor_apply, hk0, measurable_const]
  · have hrew : (fun p : (Fin n → Euc d × ℝ) × Euc d ↦
        knnUniversalRegressor d k n p.1 p.2) = fun p ↦ (k n : ℝ)⁻¹ * ∑ i : Fin n,
          if knnRank (fun j ↦ (p.1 j).1) p.2 i < k n then (p.1 i).2 else 0 := by
      ext p; simp [knnUniversalRegressor_apply, hk0, knnIndexSet_apply, Finset.sum_filter]
    rw [hrew]; refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    have hrank : Measurable (fun p : (Fin n → Euc d × ℝ) × Euc d ↦
        knnRank (fun j ↦ (p.1 j).1) p.2 i) := by
      have hcast : (fun p : (Fin n → Euc d × ℝ) × Euc d ↦
          knnRank (fun j ↦ (p.1 j).1) p.2 i) = fun p ↦ ∑ j : Fin n,
            if dist (p.1 j).1 p.2 < dist (p.1 i).1 p.2 ∨
              (dist (p.1 j).1 p.2 = dist (p.1 i).1 p.2 ∧ j < i) then 1 else 0 := by
        ext p; rw [knnRank_apply, Finset.card_filter]
      rw [hcast]; refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hdj : Measurable (fun p : (Fin n → Euc d × ℝ) × Euc d ↦ dist (p.1 j).1 p.2) :=
        (((measurable_pi_apply j).comp measurable_fst).fst).dist measurable_snd
      have hdi : Measurable (fun p : (Fin n → Euc d × ℝ) × Euc d ↦ dist (p.1 i).1 p.2) :=
        (((measurable_pi_apply i).comp measurable_fst).fst).dist measurable_snd
      exact Measurable.ite ((measurableSet_lt hdj hdi).union
        ((measurableSet_eq_fun hdj hdi).inter (MeasurableSet.const (j < i))))
        measurable_const measurable_const
    exact Measurable.ite (measurableSet_lt hrank measurable_const)
      (((measurable_pi_apply i).comp measurable_fst).snd) measurable_const

end KnnAndBallEstimators

end Papers.arxiv_2404_02262
