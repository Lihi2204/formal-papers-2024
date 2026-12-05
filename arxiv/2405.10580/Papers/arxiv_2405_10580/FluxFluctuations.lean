module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_10580.Specificity

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Fluctuations of the Fluxes in the Constant-Rate KPR Model

This module formalizes the binomial response-count law, product-flux distribution, and Gaussian
fluctuation limits for the constant-rate Hopfield-Ninio kinetic proofreading (KPR) model from
Franco and Velázquez (`arXiv:2405.10580`, DOI `10.1137/24m1664861`):

1. Canonical Binomial law `responseCountMeasure` and mass function `responseCountMass` for `X_M`
   responses in `M` trials, with real-cast mean/variance and product-flux law `productFluxMeasure`.
2. Sharp Binomial central limit theorem under `M_N * p(τ_N) * (1 - p(τ_N)) → ∞`, its fixed-`τ` and
   `p(τ_N) → 0` specializations, standardized product-flux Gaussian limits, and a varying-`τ_N`
   counterexample (`M_N = N`, `τ_N = N^3`).

## Main declarations

* `Papers.arxiv_2405_10580.singleTrialUnitProb`,
  `Papers.arxiv_2405_10580.responseCountMeasure`,
  `Papers.arxiv_2405_10580.responseCountProbMeasure`,
  `Papers.arxiv_2405_10580.responseCountMass`,
  `Papers.arxiv_2405_10580.productFluxMeasure`,
  `Papers.arxiv_2405_10580.hasLaw_productFlux_of_hasLaw_responseCount`.
* `Papers.arxiv_2405_10580.tendsto_responseCount_gaussian_of_variance_atTop`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_responseCount_gaussian_of_variance_atTop`,
  `Papers.arxiv_2405_10580.tendsto_responseCount_gaussian_const`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_responseCount_gaussian_const`,
  `Papers.arxiv_2405_10580.tendsto_productFlux_gaussian_of_singleTrialProb_zero`,
  `Papers.arxiv_2405_10580.tendsto_productFlux_gaussian_const`,
  `Papers.arxiv_2405_10580.responseCount_gaussian_varying_time_counterexample`.

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{binomial}`: `singleTrialUnitProb`, `responseCountMeasure`, `responseCountProbMeasure`,
  `responseCountMass`, `responseCountMeasure_real_singleton`, `sum_responseCountMass_eq_one`,
  `one_sub_responseCountMass_zero`, `integral_map_cast_responseCountMeasure`,
  `variance_id_map_cast_responseCountMeasure`.
* Product flux `J(τ) = X_M / M`: `productFluxMeasure`, `hasLaw_productFlux_of_hasLaw_responseCount`,
  `integral_id_productFluxMeasure`, `variance_id_productFluxMeasure`,
  `tendsto_productFlux_gaussian_of_singleTrialProb_zero`,
  `tendstoInDistribution_productFlux_gaussian_of_singleTrialProb_zero`,
  `tendsto_productFlux_gaussian_const`, `tendstoInDistribution_productFlux_gaussian_const`.
* `\label{thm: asympt normal}`, `\label{eq:binom with normal general}`:
  `tendsto_responseCount_gaussian_of_variance_atTop`,
  `tendstoInDistribution_responseCount_gaussian_of_variance_atTop`,
  `tendsto_responseCount_gaussian_const`, `tendstoInDistribution_responseCount_gaussian_const`,
  `responseCount_gaussian_varying_time_counterexample`.

## Formalization Notes

* In `\label{thm: asympt normal}`, fixed `τ > 0` yields `p(τ) → 0` and Gaussian convergence under
  `M_N → ∞` and `M_N * p(τ) → ∞` (`tendsto_responseCount_gaussian_const`), whereas for varying
  `τ_N = N^3` and `M_N = N`, `M_N * p(τ_N) → ∞` holds yet `M_N * p(τ_N) * (1 - p(τ_N)) → 0` and the
  standardized law converges to `Measure.dirac 0`
  (`responseCount_gaussian_varying_time_counterexample`); the sharp condition is
  `M_N * p(τ_N) * (1 - p(τ_N)) → ∞` (`tendsto_responseCount_gaussian_of_variance_atTop`).
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal unitInterval

/-! ### Section 1: Response Count and Product Flux Laws -/

/-- Single-trial response probability clamped to `[0, 1]` via `max τ 0`. -/
noncomputable def singleTrialUnitProb (τ : ℝ) (N : ℕ) : unitInterval :=
  ⟨singleTrialProb (max τ 0) N,
    ⟨singleTrialProb_nonneg (le_max_right τ 0) N, singleTrialProb_le_one (le_max_right τ 0) N⟩⟩

/-- Definitional unfolding of `singleTrialUnitProb`. -/
theorem singleTrialUnitProb_def (τ : ℝ) (N : ℕ) :
    singleTrialUnitProb τ N =
      ⟨singleTrialProb (max τ 0) N,
        ⟨singleTrialProb_nonneg (le_max_right τ 0) N,
          singleTrialProb_le_one (le_max_right τ 0) N⟩⟩ := rfl

@[simp, grind =]
theorem coe_singleTrialUnitProb {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) :
    (singleTrialUnitProb τ N : ℝ) = singleTrialProb τ N := by
  simp [singleTrialUnitProb_def, max_eq_left hτ]

/-- Canonical Binomial distribution on `ℕ` for the number of responses `X_M` in `M` trials. -/
noncomputable def responseCountMeasure (τ : ℝ) (N M : ℕ) : Measure ℕ :=
  ProbabilityTheory.binomial M (singleTrialUnitProb τ N)

/-- Definitional unfolding of `responseCountMeasure`. -/
theorem responseCountMeasure_def (τ : ℝ) (N M : ℕ) :
    responseCountMeasure τ N M = ProbabilityTheory.binomial M (singleTrialUnitProb τ N) := rfl

/-- The response-count distribution is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_responseCountMeasure (τ : ℝ) (N M : ℕ) :
    IsProbabilityMeasure (responseCountMeasure τ N M) := by
  rw [responseCountMeasure_def]; infer_instance

/-- Bundled `ProbabilityMeasure ℕ` for the number of responses in `M` trials. -/
noncomputable def responseCountProbMeasure (τ : ℝ) (N M : ℕ) : ProbabilityMeasure ℕ :=
  ⟨responseCountMeasure τ N M, inferInstance⟩

/-- Definitional unfolding of `responseCountProbMeasure`. -/
theorem responseCountProbMeasure_def (τ : ℝ) (N M : ℕ) :
    responseCountProbMeasure τ N M = ⟨responseCountMeasure τ N M, inferInstance⟩ := rfl

@[simp, grind =]
theorem coe_responseCountProbMeasure (τ : ℝ) (N M : ℕ) :
    (responseCountProbMeasure τ N M : Measure ℕ) = responseCountMeasure τ N M := rfl

/-- Binomial probability mass `q_k(τ) = (M.choose k) * (1 - p(τ))^(M - k) * p(τ)^k`. -/
noncomputable def responseCountMass (τ : ℝ) (N M k : ℕ) : ℝ :=
  (M.choose k : ℝ) * (1 - singleTrialProb τ N) ^ (M - k) * (singleTrialProb τ N) ^ k

/-- Definitional unfolding of `responseCountMass`. -/
theorem responseCountMass_def (τ : ℝ) (N M k : ℕ) :
    responseCountMass τ N M k =
      (M.choose k : ℝ) * (1 - singleTrialProb τ N) ^ (M - k) * (singleTrialProb τ N) ^ k := rfl

/-- Nonnegativity of `responseCountMass τ N M k` for `0 ≤ τ`. -/
theorem responseCountMass_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N M k : ℕ) :
    0 ≤ responseCountMass τ N M k := by
  rw [responseCountMass_def]
  have hp0 : 0 ≤ singleTrialProb τ N := singleTrialProb_nonneg hτ N
  have hp1 : 0 ≤ 1 - singleTrialProb τ N := sub_nonneg.mpr (singleTrialProb_le_one hτ N)
  positivity

@[simp, grind =]
theorem responseCountMass_of_gt {τ : ℝ} {N M k : ℕ} (hk : M < k) :
    responseCountMass τ N M k = 0 := by
  simp [responseCountMass_def, Nat.choose_eq_zero_of_lt hk]

/-- Singleton mass `(responseCountMeasure τ N M).real {k} = responseCountMass τ N M k` (`0 ≤ τ`). -/
theorem responseCountMeasure_real_singleton {τ : ℝ} (hτ : 0 ≤ τ) (N M k : ℕ) :
    (responseCountMeasure τ N M).real {k} = responseCountMass τ N M k := by
  rw [responseCountMeasure_def, ProbabilityTheory.binomial_real_singleton,
    coe_singleTrialUnitProb hτ, responseCountMass_def]; ring

/-- Normalization `∑_{k=0}^M responseCountMass τ N M k = 1`. -/
theorem sum_responseCountMass_eq_one (τ : ℝ) (N M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), responseCountMass τ N M k = 1 := by
  calc ∑ k ∈ Finset.range (M + 1), responseCountMass τ N M k
      = ∑ k ∈ Finset.range (M + 1),
          (singleTrialProb τ N) ^ k * (1 - singleTrialProb τ N) ^ (M - k) * (M.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [responseCountMass_def]; ring
    _ = (singleTrialProb τ N + (1 - singleTrialProb τ N)) ^ M := (add_pow _ _ _).symm
    _ = 1 := by ring

/-- Complement identity `1 - q_0(τ) = p_M(τ)`. -/
theorem one_sub_responseCountMass_zero (τ : ℝ) (N M : ℕ) :
    1 - responseCountMass τ N M 0 = multiTrialProb τ N M := by
  rw [responseCountMass_def, multiTrialProb_def]; simp

/-- Mean `M * p(τ)` of the real-cast response-count distribution for `0 ≤ τ`. -/
theorem integral_map_cast_responseCountMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) :
    ∫ x : ℝ, x ∂((responseCountMeasure τ N M).map (Nat.cast : ℕ → ℝ)) =
      (M : ℝ) * singleTrialProb τ N := by
  rw [responseCountMeasure_def]
  simpa [coe_singleTrialUnitProb hτ, mul_comm] using ProbabilityTheory.integral_of_hasLaw_binomial
    (HasLaw.id (μ := (ProbabilityTheory.binomial M (singleTrialUnitProb τ N)).map
      (Nat.cast : ℕ → ℝ)))

/-- Variance `M * p(τ) * (1 - p(τ))` of the real-cast response-count distribution for `0 ≤ τ`. -/
theorem variance_id_map_cast_responseCountMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) :
    Var[id; (responseCountMeasure τ N M).map (Nat.cast : ℕ → ℝ)] =
      (M : ℝ) * singleTrialProb τ N * (1 - singleTrialProb τ N) := by
  rw [responseCountMeasure_def, TauCeti.Probability.variance_id_map_cast_binomial,
    coe_singleTrialUnitProb hτ]; ring

/-- Probability distribution on `ℝ` of the product flux `J(τ) = X_M / M`. -/
noncomputable def productFluxMeasure (τ : ℝ) (N M : ℕ) : Measure ℝ :=
  ((responseCountMeasure τ N M).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x / M)

/-- Definitional unfolding of `productFluxMeasure`. -/
theorem productFluxMeasure_def (τ : ℝ) (N M : ℕ) :
    productFluxMeasure τ N M =
      ((responseCountMeasure τ N M).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x / M) := rfl

/-- The product-flux distribution `productFluxMeasure τ N M` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_productFluxMeasure (τ : ℝ) (N M : ℕ) :
    IsProbabilityMeasure (productFluxMeasure τ N M) := by
  rw [productFluxMeasure_def]; infer_instance

/-- If `X` has response-count law `responseCountMeasure τ N M`, then `(X : ℝ) / M` has
product-flux law `productFluxMeasure τ N M`. -/
theorem hasLaw_productFlux_of_hasLaw_responseCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {τ : ℝ} {N M : ℕ}
    (hX : ProbabilityTheory.HasLaw X (responseCountMeasure τ N M) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (X ω : ℝ) / M) (productFluxMeasure τ N M) P where
  aemeasurable := (by fun_prop : Measurable (fun k : ℕ ↦ (k : ℝ) / M)).comp_aemeasurable
    hX.aemeasurable
  map_eq := by
    have hmap : productFluxMeasure τ N M =
        Measure.map (fun k : ℕ ↦ (k : ℝ) / M) (responseCountMeasure τ N M) := by
      rw [productFluxMeasure_def, Measure.map_map (by fun_prop) Measurable.of_discrete]
      rfl
    rw [hmap, ← hX.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
    rfl

/-- Mean `p(τ)` of `productFluxMeasure τ N M` for `1 ≤ M` and `0 ≤ τ`. -/
theorem integral_id_productFluxMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∫ x : ℝ, x ∂(productFluxMeasure τ N M) = singleTrialProb τ N := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [productFluxMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_div, integral_map_cast_responseCountMeasure hτ]; field_simp [hM0]

/-- Variance `p(τ) * (1 - p(τ)) / M` of `productFluxMeasure τ N M` for `0 ≤ τ`. -/
theorem variance_id_productFluxMeasure {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) :
    Var[id; productFluxMeasure τ N M] =
      singleTrialProb τ N * (1 - singleTrialProb τ N) / M := by
  rw [productFluxMeasure_def, variance_map aemeasurable_id (by fun_prop),
    show (id ∘ fun x : ℝ ↦ x / (M : ℝ)) = fun x : ℝ ↦ (M : ℝ)⁻¹ * x by ext x; simp [div_eq_inv_mul],
    variance_const_mul, show (fun ω : ℝ ↦ ω) = id from rfl,
    variance_id_map_cast_responseCountMeasure hτ]
  by_cases hM : M = 0
  · simp [hM]
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM; field_simp [hM0]

/-! ### Section 2: Gaussian Asymptotics of Response Counts and Fluxes -/

private lemma abs_cos_sub_taylor_le (θ : ℝ) :
    |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ |θ| ^ 3 / 6 := by
  have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hcos_eq : Real.cos θ = 1 - 2 * Real.sin (|θ| / 2) ^ 2 := by
    have h1 := Real.cos_two_mul_eq_one_sub (x := |θ| / 2)
    have h2 : 2 * (|θ| / 2) = |θ| := by ring
    rwa [h2, Real.cos_abs] at h1
  rw [abs_of_nonneg (by linarith)]
  by_cases hbig : 3 ≤ |θ|
  · have hsin_nn : 0 ≤ 2 * Real.sin (|θ| / 2) ^ 2 := by positivity
    have h1 : Real.cos θ - (1 - θ ^ 2 / 2) ≤ θ ^ 2 / 2 := by linarith
    have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
    have hmul : 3 * |θ| ^ 2 ≤ |θ| ^ 3 := by
      calc (3 : ℝ) * |θ| ^ 2 ≤ |θ| * |θ| ^ 2 := by gcongr
        _ = |θ| ^ 3 := by ring
    linarith
  · push Not at hbig
    have hhalf_nn : 0 ≤ |θ| / 2 := by positivity
    have hcube := Real.sin_ge_sub_cube hhalf_nn
    have hlow_nn : 0 ≤ |θ| / 2 - (|θ| / 2) ^ 3 / 6 := by
      have hle : (|θ| / 2) ^ 2 ≤ 6 := by nlinarith [abs_nonneg θ]
      have hrew : |θ| / 2 - (|θ| / 2) ^ 3 / 6 = (|θ| / 2) * (1 - (|θ| / 2) ^ 2 / 6) := by ring
      exact hrew ▸ mul_nonneg hhalf_nn (by linarith)
    have hsin_sq := pow_le_pow_left₀ hlow_nn hcube 2
    have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
    have h4 : |θ| ^ 4 ≤ 3 * |θ| ^ 3 := by
      calc |θ| ^ 4 = |θ| * |θ| ^ 3 := by ring
        _ ≤ 3 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hbig.le (by positivity)
    nlinarith [pow_nonneg (abs_nonneg θ) 6]

private lemma norm_exp_mul_I_sub_taylor_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) -
        (1 + (θ : ℂ) * Complex.I - (θ ^ 2 / 2 : ℝ))‖ ≤ |θ| ^ 3 / 3 := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hdiff : Complex.exp ((θ : ℂ) * Complex.I) -
        (1 + (θ : ℂ) * Complex.I - (θ ^ 2 / 2 : ℝ)) =
      ((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ) +
        ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I := by
    rw [hexp]; push_cast; ring
  rw [hdiff]
  have hsin : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact Real.abs_sub_sin_le θ
  calc
    ‖((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ) + ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ)‖ +
            ‖((Real.sin θ - θ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos θ - (1 - θ ^ 2 / 2)| + |Real.sin θ - θ| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |θ| ^ 3 / 6 + |θ| ^ 3 / 6 := add_le_add (abs_cos_sub_taylor_le θ) hsin
    _ = |θ| ^ 3 / 3 := by ring

private lemma norm_binomial_factor_sub_quad_le {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) *
        (1 - (p : ℂ) + (p : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
      (1 - ((p * (1 - p) * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      p * (1 - p) * |u| ^ 3 / 3 := by
  let R₁ : ℂ := Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) -
    (1 + ((-(u * p) : ℝ) : ℂ) * Complex.I - ((-(u * p)) ^ 2 / 2 : ℝ))
  let R₂ : ℂ := Complex.exp (((u * (1 - p) : ℝ) : ℂ) * Complex.I) -
    (1 + ((u * (1 - p) : ℝ) : ℂ) * Complex.I - ((u * (1 - p)) ^ 2 / 2 : ℝ))
  have hexp : Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((u : ℂ) * Complex.I) =
      Complex.exp (((u * (1 - p) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) *
        (1 - (p : ℂ) + (p : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
      (1 - ((p * (1 - p) * u ^ 2 / 2 : ℝ) : ℂ)) =
      ((1 - p : ℝ) : ℂ) * R₁ + (p : ℂ) * R₂ := by
    calc Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) *
          (1 - (p : ℂ) + (p : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
          (1 - ((p * (1 - p) * u ^ 2 / 2 : ℝ) : ℂ))
        = (1 - (p : ℂ)) * Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) +
            (p : ℂ) * (Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((u : ℂ) * Complex.I)) -
            (1 - ((p * (1 - p) * u ^ 2 / 2 : ℝ) : ℂ)) := by ring
      _ = (1 - (p : ℂ)) * Complex.exp (((-(u * p) : ℝ) : ℂ) * Complex.I) +
            (p : ℂ) * Complex.exp (((u * (1 - p) : ℝ) : ℂ) * Complex.I) -
            (1 - ((p * (1 - p) * u ^ 2 / 2 : ℝ) : ℂ)) := by rw [hexp]
      _ = ((1 - p : ℝ) : ℂ) * R₁ + (p : ℂ) * R₂ := by dsimp only [R₁, R₂]; push_cast; ring
  rw [hfac]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hR₁ : ‖R₁‖ ≤ p ^ 3 * |u| ^ 3 / 3 := by
    have h := norm_exp_mul_I_sub_taylor_le (-(u * p))
    have habs : |-(u * p)| ^ 3 = p ^ 3 * |u| ^ 3 := by
      rw [abs_neg, abs_mul, abs_of_nonneg hp0]; ring
    rwa [habs] at h
  have hR₂ : ‖R₂‖ ≤ (1 - p) ^ 3 * |u| ^ 3 / 3 := by
    have h := norm_exp_mul_I_sub_taylor_le (u * (1 - p))
    have habs : |u * (1 - p)| ^ 3 = (1 - p) ^ 3 * |u| ^ 3 := by
      rw [abs_mul, abs_of_nonneg h1p]; ring
    rwa [habs] at h
  have hpoly : (1 - p) * p ^ 3 + p * (1 - p) ^ 3 ≤ p * (1 - p) := by
    have hsum : p ^ 2 + (1 - p) ^ 2 ≤ 1 := by nlinarith
    calc (1 - p) * p ^ 3 + p * (1 - p) ^ 3
        = p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) := by ring
      _ ≤ p * (1 - p) * 1 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hp0 h1p)
      _ = p * (1 - p) := mul_one _
  calc
    ‖((1 - p : ℝ) : ℂ) * R₁ + (p : ℂ) * R₂‖
        ≤ ‖((1 - p : ℝ) : ℂ) * R₁‖ + ‖(p : ℂ) * R₂‖ := norm_add_le _ _
    _ = (1 - p) * ‖R₁‖ + p * ‖R₂‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg h1p, Complex.norm_of_nonneg hp0]
    _ ≤ (1 - p) * (p ^ 3 * |u| ^ 3 / 3) + p * ((1 - p) ^ 3 * |u| ^ 3 / 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hR₁ h1p) (mul_le_mul_of_nonneg_left hR₂ hp0)
    _ = ((1 - p) * p ^ 3 + p * (1 - p) ^ 3) * (|u| ^ 3 / 3) := by ring
    _ ≤ p * (1 - p) * (|u| ^ 3 / 3) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = p * (1 - p) * |u| ^ 3 / 3 := by ring

private lemma tendsto_one_add_complex_pow_exp {M : ℕ → ℕ} {w : ℕ → ℂ} {z : ℂ}
    (hw0 : Tendsto w atTop (𝓝 0))
    (hMw : Tendsto (fun N : ℕ ↦ (M N : ℂ) * w N) atTop (𝓝 z)) :
    Tendsto (fun N : ℕ ↦ (1 + w N) ^ (M N)) atTop (𝓝 (Complex.exp z)) := by
  have hnorm0 : Tendsto (fun N : ℕ ↦ ‖w N‖) atTop (𝓝 0) := by
    simpa using hw0.norm
  have hlog_diff : Tendsto (fun N : ℕ ↦ (M N : ℂ) * (Complex.log (1 + w N) - w N))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun N : ℕ ↦ ‖(M N : ℂ) * w N‖ * ‖w N‖) atTop (𝓝 0) := by
      simpa using hMw.norm.mul hnorm0
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [hnorm0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
    have hinv : (1 - ‖w N‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hlog2 : ‖Complex.log (1 + w N) - w N‖ ≤ ‖w N‖ ^ 2 := by
      calc ‖Complex.log (1 + w N) - w N‖
          ≤ ‖w N‖ ^ 2 * (1 - ‖w N‖)⁻¹ / 2 := Complex.norm_log_one_add_sub_self_le (by linarith)
        _ ≤ ‖w N‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖w N‖ ^ 2 := by ring
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    calc ‖(M N : ℂ)‖ * ‖Complex.log (1 + w N) - w N‖
        ≤ ‖(M N : ℂ)‖ * ‖w N‖ ^ 2 := mul_le_mul_of_nonneg_left hlog2 (norm_nonneg _)
      _ = (‖(M N : ℂ)‖ * ‖w N‖) * ‖w N‖ := by ring
      _ = ‖(M N : ℂ) * w N‖ * ‖w N‖ := by rw [norm_mul]
  have hlog : Tendsto (fun N : ℕ ↦ (M N : ℂ) * Complex.log (1 + w N)) atTop (𝓝 z) := by
    have h := hMw.add hlog_diff; rw [add_zero] at h; exact h.congr fun N ↦ by ring
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hnorm0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
  have hne : 1 + w N ≠ 0 := by
    intro h0; have hw_eq : w N = -1 := eq_neg_of_add_eq_zero_right h0; simp [hw_eq] at hN; linarith
  change Complex.exp ((M N : ℂ) * Complex.log (1 + w N)) = (1 + w N) ^ (M N)
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

private lemma tendsto_charFun_standardized_binomial_aux {M : ℕ → ℕ} {τ c : ℕ → ℝ}
    (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hvar : Tendsto (fun N : ℕ ↦
      (M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N)) atTop atTop)
    (hc : Tendsto c atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun N : ℕ ↦
      charFun ((responseCountMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        c N * (((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
          √((M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N))))) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  let p : ℕ → ℝ := fun N ↦ singleTrialProb (τ N) N
  let V : ℕ → ℝ := fun N ↦ (M N : ℝ) * p N * (1 - p N)
  let s : ℕ → ℝ := fun N ↦ c N * t
  let u : ℕ → ℝ := fun N ↦ s N / √(V N)
  let w : ℕ → ℂ := fun N ↦
    Complex.exp (((-(u N * p N) : ℝ) : ℂ) * Complex.I) *
      (1 - (p N : ℂ) + (p N : ℂ) * Complex.exp ((u N : ℂ) * Complex.I)) - 1
  have hsqrt : Tendsto (fun N : ℕ ↦ √(V N)) atTop atTop := Real.tendsto_sqrt_atTop.comp hvar
  have hs : Tendsto s atTop (𝓝 t) := by simpa [s] using hc.mul_const t
  have hrem_ub : Tendsto (fun N : ℕ ↦ |s N| ^ 3 / (3 * √(V N))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (((hs.abs).pow 3).div_const 3).mul (tendsto_inv_atTop_zero.comp hsqrt)
  have hMrem : Tendsto (fun N : ℕ ↦
      (M N : ℂ) * (w N - (-((p N * (1 - p N) * (u N) ^ 2 / 2 : ℝ) : ℂ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hrem_ub
    filter_upwards [hτ, hvar.eventually_gt_atTop 0] with N hτN hVN
    have hp0 : 0 ≤ p N := singleTrialProb_nonneg hτN N
    have hp1 : p N ≤ 1 := singleTrialProb_le_one hτN N
    have hsqrt_pos : 0 < √(V N) := Real.sqrt_pos.mpr hVN
    have hsq : √(V N) ^ 2 = V N := Real.sq_sqrt hVN.le
    have hrew : w N - (-((p N * (1 - p N) * (u N) ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.exp (((-(u N * p N) : ℝ) : ℂ) * Complex.I) *
          (1 - (p N : ℂ) + (p N : ℂ) * Complex.exp ((u N : ℂ) * Complex.I)) -
          (1 - ((p N * (1 - p N) * (u N) ^ 2 / 2 : ℝ) : ℂ)) := by dsimp only [w]; ring
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast, hrew]
    calc
      (M N : ℝ) * ‖Complex.exp (((-(u N * p N) : ℝ) : ℂ) * Complex.I) *
          (1 - (p N : ℂ) + (p N : ℂ) * Complex.exp ((u N : ℂ) * Complex.I)) -
          (1 - ((p N * (1 - p N) * (u N) ^ 2 / 2 : ℝ) : ℂ))‖
          ≤ (M N : ℝ) * (p N * (1 - p N) * |u N| ^ 3 / 3) :=
            mul_le_mul_of_nonneg_left (norm_binomial_factor_sub_quad_le hp0 hp1)
              (Nat.cast_nonneg _)
      _ = V N * (|s N| / √(V N)) ^ 3 / 3 := by
            dsimp only [V, u]; rw [abs_div, abs_of_pos hsqrt_pos]; ring
      _ = |s N| ^ 3 / (3 * √(V N)) := by
            have hVN' : V N ≠ 0 := hVN.ne'
            have hcube : √(V N) ^ 3 = V N * √(V N) := by rw [pow_succ', hsq]; ring
            rw [div_pow, hcube]; field_simp [hVN', hsqrt_pos.ne']
  have hMquad : Tendsto (fun N : ℕ ↦
      (M N : ℂ) * (-((p N * (1 - p N) * (u N) ^ 2 / 2 : ℝ) : ℂ)))
      atTop (𝓝 (-((t ^ 2 / 2 : ℝ) : ℂ))) := by
    have hcplx : Tendsto (fun N : ℕ ↦ ((-((s N) ^ 2 / 2) : ℝ) : ℂ)) atTop
        (𝓝 (-((t ^ 2 / 2 : ℝ) : ℂ))) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (((hs.pow 2).div_const 2).neg)
    refine hcplx.congr' ?_
    filter_upwards [hvar.eventually_gt_atTop 0] with N hVN
    have hVN' : V N ≠ 0 := hVN.ne'
    have hsq : √(V N) ^ 2 = V N := Real.sq_sqrt hVN.le
    have hid : (M N : ℝ) * (p N * (1 - p N) * (u N) ^ 2 / 2) = (s N) ^ 2 / 2 := by
      change (M N : ℝ) * (p N * (1 - p N) * (s N / √(V N)) ^ 2 / 2) = (s N) ^ 2 / 2
      have hVdef : (M N : ℝ) * p N * (1 - p N) = V N := rfl
      rw [div_pow, hsq]; field_simp [hVN']; rw [← hVdef]; ring
    exact_mod_cast (show ((M N : ℝ) * (-(p N * (1 - p N) * (u N) ^ 2 / 2)) : ℝ) =
      -((s N) ^ 2 / 2) by linarith).symm
  have hMw : Tendsto (fun N : ℕ ↦ (M N : ℂ) * w N) atTop (𝓝 (-((t ^ 2 / 2 : ℝ) : ℂ))) := by
    have h := hMquad.add hMrem; rw [add_zero] at h; exact h.congr fun N ↦ by ring
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have hM_atTop : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hvar
      filter_upwards [hτ] with N hτN
      have hp0 : 0 ≤ p N := singleTrialProb_nonneg hτN N
      have hp1 : p N ≤ 1 := singleTrialProb_le_one hτN N
      calc V N = (M N : ℝ) * (p N * (1 - p N)) := by dsimp only [V]; ring
        _ ≤ (M N : ℝ) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
        _ = (M N : ℝ) := mul_one _
    have hMinv : Tendsto (fun N : ℕ ↦ ((M N : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hM_atTop)
    have hmul := hMinv.mul hMw; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hvar.eventually_gt_atTop 0] with N hVN
    have hM0 : (M N : ℂ) ≠ 0 := by
      intro h0; have hMR : (M N : ℝ) = 0 := by exact_mod_cast h0
      simp [hMR] at hVN
    change ((M N : ℂ))⁻¹ * ((M N : ℂ) * w N) = w N; field_simp [hM0]
  rw [show charFun (gaussianReal 0 1) t = Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) by
    rw [charFun_gaussianReal]; simp]
  refine (tendsto_one_add_complex_pow_exp hw0 hMw).congr' ?_
  filter_upwards [hτ, hvar.eventually_gt_atTop 0] with N hτN _
  have hmap : (responseCountMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        c N * (((k : ℝ) - (M N : ℝ) * p N) / √(V N))) =
      (((responseCountMeasure (τ N) N (M N)).map (Nat.cast : ℕ → ℝ)).map
        (fun x : ℝ ↦ (c N / √(V N)) * x)).map
        (fun y : ℝ ↦ y + (-(c N * (M N : ℝ) * p N / √(V N)))) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) Measurable.of_discrete]
    exact Measure.map_congr (Filter.Eventually.of_forall fun k ↦ by
      dsimp only [Function.comp_apply]; ring)
  rw [hmap, charFun_map_add_const, charFun_map_mul, responseCountMeasure_def,
    TauCeti.Probability.charFun_map_cast_binomial, coe_singleTrialUnitProb hτN,
    show (c N / √(V N)) * t = u N by dsimp only [u, s]; ring,
    show inner ℝ (-(c N * (M N : ℝ) * p N / √(V N))) t = (M N : ℝ) * (-(u N * p N)) by
      simp only [Real.inner_apply]; dsimp only [u, s]; ring,
    show Complex.exp ((((M N : ℝ) * (-(u N * p N)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(u N * p N) : ℝ) : ℂ) * Complex.I) ^ (M N) by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    show 1 + w N = Complex.exp (((-(u N * p N) : ℝ) : ℂ) * Complex.I) *
      (1 - (p N : ℂ) + (p N : ℂ) * Complex.exp ((u N : ℂ) * Complex.I)) by dsimp only [w]; ring,
    mul_pow, mul_comm (Complex.I : ℂ) (u N : ℂ), mul_comm]

/-- General Binomial central limit theorem for the response count `X_{M_N}` in `ProbabilityMeasure`
form under `M_N * p(τ_N) * (1 - p(τ_N)) → ∞`. -/
theorem tendsto_responseCount_gaussian_of_variance_atTop {M : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hvar : Tendsto (fun N : ℕ ↦
      (M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N)) atTop atTop) :
    Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
      ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
        √((M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N))))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  exact fun t ↦ (tendsto_charFun_standardized_binomial_aux hτ hvar
    (c := fun _ ↦ 1) tendsto_const_nhds t).congr fun N ↦ by
    simp [ProbabilityMeasure.toMeasure_map, coe_responseCountProbMeasure]

/-- Helper converting `ProbabilityMeasure` Gaussian convergence of
`(responseCountProbMeasure _).map g` into `TendstoInDistribution` for arbitrary random
variables `X N` with `HasLaw (X N) (responseCountMeasure _)`. -/
lemma tendstoInDistribution_of_responseCount_map
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → ℕ} {Z : Ω' → ℝ} {M : ℕ → ℕ} {τ : ℕ → ℝ}
    {g : ℕ → ℕ → ℝ} (hX : ∀ N, HasLaw (X N) (responseCountMeasure (τ N) N (M N)) (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hlim : Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (g N))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure)) :
    TendstoInDistribution (fun N ω ↦ g N (X N ω)) atTop Z P P' := by
  refine ⟨fun N ↦ (Measurable.of_discrete (f := g N)).comp_aemeasurable (hX N).aemeasurable,
    hZ.aemeasurable, ?_⟩
  have hcongr : Tendsto (fun N : ℕ ↦ ((P N).map (fun ω ↦ g N (X N ω))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
    hlim.congr fun N ↦ ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.toMeasure_map, coe_responseCountProbMeasure,
        Measure.coe_toProbabilityMeasure]
      have hmap : (P N).map (fun ω ↦ g N (X N ω)) = ((P N).map (X N)).map (g N) :=
        (AEMeasurable.map_map_of_aemeasurable
          (Measurable.of_discrete (f := g N)).aemeasurable (hX N).aemeasurable).symm
      rw [hmap, (hX N).map_eq]
  have hZeq : (P'.map Z).toProbabilityMeasure = (gaussianReal 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hZ.map_eq
  rwa [← hZeq] at hcongr

/-- General Binomial central limit theorem for random variables `X_N` with law
`responseCountMeasure (τ N) N (M N)` under `M_N * p(τ_N) * (1 - p(τ_N)) → ∞`. -/
theorem tendstoInDistribution_responseCount_gaussian_of_variance_atTop
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → ℕ} {Z : Ω' → ℝ} {M : ℕ → ℕ} {τ : ℕ → ℝ}
    (hX : ∀ N, HasLaw (X N) (responseCountMeasure (τ N) N (M N)) (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hvar : Tendsto (fun N : ℕ ↦
      (M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N)) atTop atTop) :
    TendstoInDistribution
      (fun N ω ↦ ((X N ω : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
        √((M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N)))
      atTop Z P P' :=
  tendstoInDistribution_of_responseCount_map hX hZ
    (tendsto_responseCount_gaussian_of_variance_atTop hτ hvar)

private lemma tendsto_singleTrialProb_zero_const {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun N : ℕ ↦ singleTrialProb τ N) atTop (𝓝 0) := by
  have hlt : τ / (1 + τ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  simpa [singleTrialProb_def] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt

/-- Asymptotic normality of the response count `X_{M_N}` for fixed `τ > 0` in `ProbabilityMeasure`
form: if `M_N → ∞` and `M_N * p(τ) → ∞`, then `(X_{M_N} - M_N * p(τ)) / √(M_N * p(τ) * (1 - p(τ)))`
converges weakly to `gaussianReal 0 1`. -/
theorem tendsto_responseCount_gaussian_const {M : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb τ N) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      (responseCountProbMeasure τ N (M N)).map (fun k : ℕ ↦
        ((k : ℝ) - (M N : ℝ) * singleTrialProb τ N) /
          √((M N : ℝ) * singleTrialProb τ N * (1 - singleTrialProb τ N))))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have h1p : Tendsto (fun N : ℕ ↦ 1 - singleTrialProb τ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_singleTrialProb_zero_const hτ.le)
  have h1p_sub : Tendsto (fun N : ℕ ↦ 1 - singleTrialProb τ N - ((M N : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h1p.sub (tendsto_inv_atTop_zero.comp hM)
  refine tendsto_responseCount_gaussian_of_variance_atTop (Eventually.of_forall fun _ ↦ hτ.le) ?_
  refine tendsto_atTop_mono' atTop ?_ (hMp.atTop_mul_pos zero_lt_one h1p_sub)
  filter_upwards [hM.eventually_gt_atTop 0] with N hMN
  have hMp_nn : 0 ≤ (M N : ℝ) * singleTrialProb τ N :=
    mul_nonneg hMN.le (singleTrialProb_nonneg hτ.le N)
  have hinv_nn : 0 ≤ ((M N : ℝ))⁻¹ := inv_nonneg.mpr hMN.le
  change ((M N : ℝ) * singleTrialProb τ N) * (1 - singleTrialProb τ N - ((M N : ℝ))⁻¹) ≤
    (M N : ℝ) * singleTrialProb τ N * (1 - singleTrialProb τ N)
  nlinarith

/-- Asymptotic normality of `X_N` for fixed `τ > 0` in `TendstoInDistribution` form. -/
theorem tendstoInDistribution_responseCount_gaussian_const
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → ℕ} {Z : Ω' → ℝ} {M : ℕ → ℕ} {τ : ℝ}
    (hX : ∀ N, HasLaw (X N) (responseCountMeasure τ N (M N)) (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hτ : 0 < τ)
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb τ N) atTop atTop) :
    TendstoInDistribution
      (fun N ω ↦ ((X N ω : ℝ) - (M N : ℝ) * singleTrialProb τ N) /
        √((M N : ℝ) * singleTrialProb τ N * (1 - singleTrialProb τ N)))
      atTop Z P P' :=
  tendstoInDistribution_of_responseCount_map hX hZ
    (tendsto_responseCount_gaussian_const hτ hM hMp)

/-- Gaussian limit for the Binomial response count normalized by `√(M_N * p(τ_N))` whenever
`0 ≤ τ_N` eventually, `M_N * p(τ_N) → ∞`, and `p(τ_N) → 0`. -/
theorem tendsto_responseCount_gaussian_of_singleTrialProb_zero {M : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop atTop)
    (hp0 : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
          √((M N : ℝ) * singleTrialProb (τ N) N)))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have h1p : Tendsto (fun N : ℕ ↦ 1 - singleTrialProb (τ N) N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hp0
  have hc : Tendsto (fun N : ℕ ↦ √(1 - singleTrialProb (τ N) N)) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp h1p
    rwa [Real.sqrt_one] at h
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  refine (tendsto_charFun_standardized_binomial_aux hτ
    (hMp.atTop_mul_pos zero_lt_one h1p) hc t).congr' ?_
  filter_upwards [hMp.eventually_gt_atTop 0,
    h1p.eventually (Ioi_mem_nhds zero_lt_one)] with N hMpN h1pN
  simp only [ProbabilityMeasure.toMeasure_map, coe_responseCountProbMeasure]
  congr 2; ext k
  rw [Real.sqrt_mul hMpN.le]
  field_simp [(Real.sqrt_pos.mpr h1pN).ne', (Real.sqrt_pos.mpr hMpN).ne']

/-- Gaussian limit for the standardized product flux `(J(τ_N) - p(τ_N)) / √(p(τ_N) / M_N)` when
`0 ≤ τ_N` eventually, `M_N * p(τ_N) → ∞`, and `p(τ_N) → 0`. -/
theorem tendsto_productFlux_gaussian_of_singleTrialProb_zero {M : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop atTop)
    (hp0 : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      ((productFluxMeasure (τ N) N (M N)).toProbabilityMeasure).map
        (fun j : ℝ ↦ (j - singleTrialProb (τ N) N) / √(singleTrialProb (τ N) N / (M N : ℝ))))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  refine (tendsto_responseCount_gaussian_of_singleTrialProb_zero hτ hMp hp0).congr' ?_
  filter_upwards [hτ, hMp.eventually_gt_atTop 0] with N hτN hMpN
  have hp_nn : 0 ≤ singleTrialProb (τ N) N := singleTrialProb_nonneg hτN N
  have hMpos : (0 : ℝ) < M N := pos_of_mul_pos_left hMpN hp_nn
  have hp_pos : 0 < singleTrialProb (τ N) N := pos_of_mul_pos_right hMpN hMpos.le
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    coe_responseCountProbMeasure, productFluxMeasure_def]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) Measurable.of_discrete]
  congr 2; ext k; dsimp only [Function.comp_apply]
  rw [Real.sqrt_div hp_nn, Real.sqrt_mul hMpos.le]
  field_simp [hMpos.ne', (Real.sqrt_pos.mpr hMpos).ne', (Real.sqrt_pos.mpr hp_pos).ne']
  rw [Real.sq_sqrt hMpos.le]; ring

/-- `TendstoInDistribution` Gaussian limit for `(J_N - p(τ_N)) / √(p(τ_N) / M_N)` when
`0 ≤ τ_N` eventually, `M_N * p(τ_N) → ∞`, and `p(τ_N) → 0`. -/
theorem tendstoInDistribution_productFlux_gaussian_of_singleTrialProb_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {J : ∀ N, Ω N → ℝ} {Z : Ω' → ℝ} {M : ℕ → ℕ} {τ : ℕ → ℝ}
    (hJ : ∀ N, HasLaw (J N) (productFluxMeasure (τ N) N (M N)) (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop atTop)
    (hp0 : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun N ω ↦ (J N ω - singleTrialProb (τ N) N) / √(singleTrialProb (τ N) N / (M N : ℝ)))
      atTop Z P P' := by
  let g : ℕ → ℝ → ℝ := fun N j ↦
    (j - singleTrialProb (τ N) N) / √(singleTrialProb (τ N) N / (M N : ℝ))
  have hg_meas : ∀ N, Measurable (g N) := fun N ↦ by dsimp only [g]; fun_prop
  refine ⟨fun N ↦ (hg_meas N).comp_aemeasurable (hJ N).aemeasurable, hZ.aemeasurable, ?_⟩
  have hcongr : Tendsto (fun N : ℕ ↦ ((P N).map (fun ω ↦ g N (J N ω))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
    (tendsto_productFlux_gaussian_of_singleTrialProb_zero hτ hMp hp0).congr fun N ↦
      ProbabilityMeasure.toMeasure_injective <| by
        simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
        have hmap : (P N).map (fun ω ↦ g N (J N ω)) = ((P N).map (J N)).map (g N) :=
          (AEMeasurable.map_map_of_aemeasurable (hg_meas N).aemeasurable (hJ N).aemeasurable).symm
        rw [hmap, (hJ N).map_eq]
  have hZeq : (P'.map Z).toProbabilityMeasure = (gaussianReal 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hZ.map_eq
  rwa [← hZeq] at hcongr

/-- Gaussian limit for `(J(τ) - p(τ)) / √(p(τ) / M_N)` at constant `τ > 0` when `M_N * p(τ) → ∞`. -/
theorem tendsto_productFlux_gaussian_const {M : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb τ N) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      ((productFluxMeasure τ N (M N)).toProbabilityMeasure).map
        (fun j : ℝ ↦ (j - singleTrialProb τ N) / √(singleTrialProb τ N / (M N : ℝ))))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  tendsto_productFlux_gaussian_of_singleTrialProb_zero
    (Eventually.of_forall fun _ ↦ hτ.le) hMp (tendsto_singleTrialProb_zero_const hτ.le)

/-- `TendstoInDistribution` Gaussian limit for `(J_N - p(τ)) / √(p(τ) / M_N)` at fixed `τ > 0`. -/
theorem tendstoInDistribution_productFlux_gaussian_const
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {J : ∀ N, Ω N → ℝ} {Z : Ω' → ℝ} {M : ℕ → ℕ} {τ : ℝ}
    (hJ : ∀ N, HasLaw (J N) (productFluxMeasure τ N (M N)) (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hτ : 0 < τ)
    (hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb τ N) atTop atTop) :
    TendstoInDistribution
      (fun N ω ↦ (J N ω - singleTrialProb τ N) / √(singleTrialProb τ N / (M N : ℝ)))
      atTop Z P P' :=
  tendstoInDistribution_productFlux_gaussian_of_singleTrialProb_zero hJ hZ
    (Eventually.of_forall fun _ ↦ hτ.le) hMp (tendsto_singleTrialProb_zero_const hτ.le)

/-- `Measure.dirac 0` and standard normal `gaussianReal 0 1` are distinct probability measures. -/
lemma dirac_zero_ne_gaussianReal_std :
    (Measure.dirac (0 : ℝ)).toProbabilityMeasure ≠ (gaussianReal 0 1).toProbabilityMeasure := by
  intro h
  have hmeas : (Measure.dirac (0 : ℝ) : Measure ℝ) = gaussianReal 0 1 :=
    congrArg ProbabilityMeasure.toMeasure h
  have hchar := congrFun (congrArg charFun hmeas) (2 : ℝ)
  rw [charFun_dirac, charFun_gaussianReal] at hchar
  have hnorm := congrArg norm hchar
  have hleft : ‖Complex.exp ((inner ℝ (0 : ℝ) (2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by simp
  have hright : ‖Complex.exp (((2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
      ((1 : ℝ≥0) : ℂ) * ((2 : ℝ) : ℂ) ^ 2 / 2)‖ = Real.exp (-2) := by
    have harg : ((2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        ((1 : ℝ≥0) : ℂ) * ((2 : ℝ) : ℂ) ^ 2 / 2 = ((-2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [harg, Complex.norm_exp_ofReal]
  rw [hleft, hright] at hnorm
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]

/-- When `p(τ_N)^{M_N} → 1` and `g N (M N) → 0`, the pushforward of `responseCountProbMeasure` by
`g N` converges weakly to `Measure.dirac 0`. -/
lemma tendsto_standardized_dirac_zero_of_self_mass_one {M : ℕ → ℕ} {τ : ℕ → ℝ}
    {g : ℕ → ℕ → ℝ}
    (hτ : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N)
    (hpM : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N ^ (M N)) atTop (𝓝 1))
    (hgM : Tendsto (fun N : ℕ ↦ g N (M N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (g N))
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map,
    coe_responseCountProbMeasure, integral_dirac f 0]
  have hmain : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N ^ (M N) * f (g N (M N)))
      atTop (𝓝 (f 0)) := by simpa using hpM.mul ((f.continuous.tendsto 0).comp hgM)
  have hdiff : Tendsto (fun N : ℕ ↦
      ∫ x : ℝ, f x ∂((responseCountMeasure (τ N) N (M N)).map (g N)) -
        singleTrialProb (τ N) N ^ (M N) * f (g N (M N))) atTop (𝓝 0) := by
    have hub : Tendsto (fun N : ℕ ↦ ‖f‖ * (1 - singleTrialProb (τ N) N ^ (M N)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 - singleTrialProb (τ N) N ^ (M N)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpM
      simpa using h1.const_mul ‖f‖
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [hτ] with N hτN
    let pN : unitInterval := singleTrialUnitProb (τ N) N
    rw [Real.norm_eq_abs, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      responseCountMeasure_def, ProbabilityTheory.integral_binomial]
    have hmem : M N ∈ Finset.Iic (M N) := Finset.mem_Iic.mpr le_rfl
    have hsplit : ∑ k ∈ Finset.Iic (M N),
          ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) • f (g N k) -
          singleTrialProb (τ N) N ^ (M N) * f (g N (M N)) =
        ∑ k ∈ (Finset.Iic (M N)).erase (M N),
          ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) * f (g N k) := by
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one,
        smul_eq_mul, pN, coe_singleTrialUnitProb hτN]; ring
    have hsum_erase : ∑ k ∈ (Finset.Iic (M N)).erase (M N),
          ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) =
        1 - singleTrialProb (τ N) N ^ (M N) := by
      have htot : ∑ k ∈ Finset.Iic (M N),
          ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) = 1 := by
        have h := sum_responseCountMass_eq_one (τ N) N (M N)
        have hconv : ∑ k ∈ Finset.Iic (M N),
              ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) =
            ∑ k ∈ Finset.range (M N + 1), responseCountMass (τ N) N (M N) k := by
          rw [← (M N).range_succ_eq_Iic]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [responseCountMass_def]
          simp only [pN, coe_singleTrialUnitProb hτN]; ring
        exact hconv.trans h
      have hadd := Finset.add_sum_erase (Finset.Iic (M N))
        (fun k ↦ (M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) hmem
      have hhead : ((M N).choose (M N) : ℝ) * (pN : ℝ) ^ (M N) *
          (1 - (pN : ℝ)) ^ (M N - M N) = singleTrialProb (τ N) N ^ (M N) := by
        simp [pN, coe_singleTrialUnitProb hτN]
      rw [htot, hhead] at hadd; linarith
    rw [hsplit]
    calc
      |∑ k ∈ (Finset.Iic (M N)).erase (M N),
          ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) * f (g N k)|
          ≤ ∑ k ∈ (Finset.Iic (M N)).erase (M N),
              ((M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k)) * ‖f‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
              have hw_nn : 0 ≤ (M N).choose k * (pN : ℝ) ^ k * (1 - (pN : ℝ)) ^ (M N - k) :=
                ProbabilityTheory.binomial_nonneg
              rw [abs_mul, abs_of_nonneg hw_nn]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (g N k)) hw_nn
      _ = ‖f‖ * (1 - singleTrialProb (τ N) N ^ (M N)) := by
            rw [← Finset.sum_mul, hsum_erase, mul_comm]
  have h := hmain.add hdiff; rw [add_zero] at h; exact h.congr fun N ↦ by ring

/-- When `N * M_N / τ_N → 0`, `p(τ_N)^{M_N} → 1`, `p(τ_N) → 1`, and `M_N * (1 - p(τ_N)) → 0`. -/
lemma tendsto_self_mass_and_deficit_zero {M : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ᶠ N : ℕ in atTop, 0 < τ N)
    (hM_pos : ∀ᶠ N : ℕ in atTop, 0 < M N)
    (hNM_inv : Tendsto (fun N : ℕ ↦ ((N * M N : ℕ) : ℝ) * (τ N)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N ^ (M N)) atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 1) ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ) * (1 - singleTrialProb (τ N) N)) atTop (𝓝 0) := by
  have hpM_one : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N ^ (M N)) atTop (𝓝 1) := by
    have hlog : Tendsto (fun N : ℕ ↦ ((N * M N : ℕ) : ℝ) * Real.log (1 + (τ N)⁻¹))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hNM_inv
      filter_upwards [hτ] with N hτN
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by linarith [inv_pos.mpr hτN])))]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (τ N)⁻¹)])
        (Nat.cast_nonneg _)
    have hexp : Tendsto (fun N : ℕ ↦
        Real.exp (((N * M N : ℕ) : ℝ) * Real.log (1 + (τ N)⁻¹))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hlog
    have hinv_pow : Tendsto (fun N : ℕ ↦ (1 + (τ N)⁻¹) ^ (N * M N)) atTop (𝓝 1) := by
      refine hexp.congr' ?_
      filter_upwards [hτ] with N hτN
      rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith [inv_pos.mpr hτN]) _)]
    have hinv := hinv_pow.inv₀ one_ne_zero; rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hτ] with N hτN
    have h1 : 1 + τ N ≠ 0 := by linarith
    have hbase : (1 + (τ N)⁻¹)⁻¹ = τ N / (1 + τ N) := by
      rw [inv_eq_iff_eq_inv, inv_div]; field_simp [hτN.ne', h1]; ring
    rw [singleTrialProb_def, ← pow_mul, ← inv_pow, hbase]
  have hp1 : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hpM_one tendsto_const_nhds
      (by filter_upwards [hτ, hM_pos] with N hτN hMN
          exact pow_le_of_le_one (singleTrialProb_nonneg hτN.le N)
            (singleTrialProb_le_one hτN.le N) hMN.ne')
      (hτ.mono fun N hτN ↦ singleTrialProb_le_one hτN.le N)
  have hdef : Tendsto (fun N : ℕ ↦ (M N : ℝ) * (1 - singleTrialProb (τ N) N))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hNM_inv
    filter_upwards [hτ] with N hτN
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (singleTrialProb_le_one hτN.le N)))]
    have hbern := one_add_mul_le_pow
      (by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 1 + τ N)] :
        (-2 : ℝ) ≤ -((1 + τ N)⁻¹)) N
    have hpow_eq : (1 + -((1 + τ N)⁻¹)) ^ N = singleTrialProb (τ N) N := by
      have h1 : 1 + τ N ≠ 0 := by linarith
      rw [singleTrialProb_def]; congr 1; field_simp [h1]; ring
    rw [hpow_eq] at hbern
    have hinv_le : (1 + τ N)⁻¹ ≤ (τ N)⁻¹ := inv_anti₀ hτN (by linarith)
    calc (M N : ℝ) * (1 - singleTrialProb (τ N) N)
        ≤ (M N : ℝ) * ((N : ℝ) * (1 + τ N)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ (M N : ℝ) * ((N : ℝ) * (τ N)⁻¹) := by gcongr
      _ = ((N * M N : ℕ) : ℝ) * (τ N)⁻¹ := by push_cast; ring
  exact ⟨hpM_one, hp1, hdef⟩

/-- Counterexample showing that for varying `τ_N`, the literal conditions `M_N → ∞` and
`M_N * p(τ_N) → ∞` do not imply Gaussian convergence: for `M_N = N` and `τ_N = N^3` (`0 < τ_N`
for all `N ≥ 1`), `M_N → ∞` and `M_N * p(τ_N) → ∞`, yet `M_N * p(τ_N) * (1 - p(τ_N)) → 0` and
the standardized distribution of `(X_{M_N} - M_N * p(τ_N)) / √(M_N * p(τ_N) * (1 - p(τ_N)))`
converges weakly to `Measure.dirac 0` rather than `gaussianReal 0 1`. -/
theorem responseCount_gaussian_varying_time_counterexample :
    let M : ℕ → ℕ := fun N ↦ N
    let τ : ℕ → ℝ := fun N ↦ (N : ℝ) ^ 3
    (∀ N : ℕ, 1 ≤ N → 0 < τ N) ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop atTop ∧
      Tendsto (fun N : ℕ ↦
        (M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
          ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
            √((M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N))))
        atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) ∧
      ¬ Tendsto (fun N : ℕ ↦
        (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
          ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
            √((M N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N))))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  dsimp only
  let τ : ℕ → ℝ := fun N ↦ (N : ℝ) ^ 3
  have hτ_pos : ∀ N : ℕ, 1 ≤ N → 0 < τ N := fun N hN ↦ pow_pos (Nat.cast_pos.mpr hN) 3
  have hM : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNM_inv : Tendsto (fun N : ℕ ↦ ((N * N : ℕ) : ℝ) * (τ N)⁻¹) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Function.comp_apply, τ, Nat.cast_mul]; field_simp [hN']
  obtain ⟨hp_pow, hp1, hN_one_sub⟩ := tendsto_self_mass_and_deficit_zero
    (M := fun N ↦ N) ((eventually_gt_atTop 0).mono hτ_pos) (eventually_gt_atTop 0) hNM_inv
  have hvar0 : Tendsto (fun N : ℕ ↦
      (N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N)) atTop (𝓝 0) := by
    have h := hp1.mul hN_one_sub; rw [mul_zero] at h; exact h.congr fun N ↦ by ring
  let g : ℕ → ℕ → ℝ := fun N k ↦
    ((k : ℝ) - (N : ℝ) * singleTrialProb (τ N) N) /
      √((N : ℝ) * singleTrialProb (τ N) N * (1 - singleTrialProb (τ N) N))
  have hgM : Tendsto (fun N : ℕ ↦ g N N) atTop (𝓝 0) := by
    have hrad : Tendsto (fun N : ℕ ↦
        ((N : ℝ) * (1 - singleTrialProb (τ N) N)) / singleTrialProb (τ N) N) atTop (𝓝 0) := by
      have h := hN_one_sub.div hp1 one_ne_zero; rwa [zero_div] at h
    have hsqrt0 : Tendsto (fun N : ℕ ↦
        √(((N : ℝ) * (1 - singleTrialProb (τ N) N)) / singleTrialProb (τ N) N))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    refine hsqrt0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hτN : 0 < τ N := hτ_pos N hN
    have hp_pos : 0 < singleTrialProb (τ N) N := singleTrialProb_pos hτN N
    have h1p_pos : 0 < 1 - singleTrialProb (τ N) N :=
      sub_pos.mpr (singleTrialProb_lt_one hτN.le hN)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [g]
    rw [show (N : ℝ) - (N : ℝ) * singleTrialProb (τ N) N =
          (N : ℝ) * (1 - singleTrialProb (τ N) N) by ring,
      mul_right_comm ((N : ℝ)), Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hN_pos h1p_pos)).ne', (Real.sqrt_pos.mpr hp_pos).ne']
    exact Real.sq_sqrt (by positivity)
  have hdirac := tendsto_standardized_dirac_zero_of_self_mass_one
    (M := fun N ↦ N) (g := g) ((eventually_gt_atTop 0).mono fun N hN ↦ (hτ_pos N hN).le) hp_pow hgM
  exact ⟨hτ_pos, hM, hM.atTop_mul_pos zero_lt_one hp1, hvar0, hdirac,
    fun hgauss ↦ dirac_zero_ne_gaussianReal_std (tendsto_nhds_unique hdirac hgauss)⟩


end Papers.arxiv_2405_10580
