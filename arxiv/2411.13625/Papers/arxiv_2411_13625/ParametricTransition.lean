module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v1), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13625.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parametric Transition from Prior to Posterior

Formalization of the first half of Section 2 (`partition_info_new.tex`, lines 192–236,
Eqs. (8)–(15)) of `arXiv:2411.13625v1`, modeling a continuous Bayesian update (`λ : 0 → 1`) via the
tempered partition function `Z_λ[T]`, its tempered entropy `S_λ(T)`, entropy difference
`ΔS_{π → λ}(T)`, Gaussian precision scaling, and `λ`-derivative of entropy at `T = 1`.

## Main declarations

* `lambdaPartition`, `lambdaPotentialPartition`, `temperedPosterior`: tempered Bayes partition
  function `Z_λ[T]` in likelihood-prior and potential forms, tempered posterior `p_λ(θ)`, and
  specializations at `λ = 0` and `λ = 1`.
* `lambdaEntropy`, `entropyDifference`: tempered information entropy `S_λ(T)` and entropy
  difference `ΔS_{π → λ}(T) = S_0(T) - S_λ(T)` proved directly from dominated convergence.
* `expQuadraticLikelihood_lambda_scaling`, `expQuadraticLikelihood_lambda_scaling_sum`: Gaussian
  precision `λ`-scaling interpreting `λ` as effective inverse variance.
* `lambdaExpectation`, `lambdaVariance`, `lambdaCovariance`, `lambdaPotentialEntropy`,
  `hasDerivAt_lambdaPotentialEntropy`, `deriv_lambdaPotentialEntropy_eq`,
  `deriv_lambdaPotentialEntropy_nonpos_of_const_phi`: potential-form ensemble moments and
  `∂_λ S_λ(1) = -(λ / 4) Var_λ(χ²) - (1 / 2) Cov_λ(χ², φ)`.

## Source correspondence

* Section 2 (`partition_info_new.tex`, lines 192–236, Eqs. (8)–(15)): tempered Bayes partition
  function `Z_λ[T]`, entropy `S_λ(T)`, entropy difference `ΔS_{π → λ}(T)`, precision scaling, and
  `λ`-derivative of information entropy at `T = 1` (see `README.md ## Formalization Notes` for
  Eq. (15)).
-/

open MeasureTheory Set Filter Topology

open scoped BigOperators

namespace Papers.arxiv_2411_13625

public section

/-! ### Tempered Partition Functions and Posterior -/

/-- Tempered Bayes partition function `Z_λ[T] = ∫ (L(θ)^λ π(θ))^(1 / T) dμ(θ)` (Eq. (8)). -/
noncomputable def lambdaPartition {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) : ℝ :=
  ∫ θ, (L θ ^ lam * π θ) ^ (1 / T) ∂μ

theorem lambdaPartition_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) :
    lambdaPartition μ L π lam T = ∫ θ, (L θ ^ lam * π θ) ^ (1 / T) ∂μ := by rfl

/-- At `λ = 0`, the tempered partition function reduces to `∫ π(θ)^(1 / T) dμ(θ)`. -/
theorem lambdaPartition_zero {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) :
    lambdaPartition μ L π 0 T = ∫ θ, (π θ) ^ (1 / T) ∂μ := by
  rw [lambdaPartition_def]; congr 1 with θ; simp

/-- At `λ = 0` and `T = 1`, the tempered partition function equals the prior integral. -/
theorem lambdaPartition_zero_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) :
    lambdaPartition μ L π 0 1 = ∫ θ, π θ ∂μ := by
  rw [lambdaPartition_zero]; congr 1 with θ; simp

/-- At `λ = 1`, `Z_1[T] = ∫ (L(θ) π(θ))^(1 / T) dμ(θ)`. -/
theorem lambdaPartition_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (T : ℝ) :
    lambdaPartition μ L π 1 T = ∫ θ, (L θ * π θ) ^ (1 / T) ∂μ := by
  rw [lambdaPartition_def]; congr 1 with θ; rw [Real.rpow_one]

/-- At `λ = 1` and `T = 1`, the tempered partition function recovers the Bayesian evidence. -/
theorem lambdaPartition_one_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) :
    lambdaPartition μ L π 1 1 = bayesEvidence μ L π := by
  rw [lambdaPartition_one, bayesEvidence_def]; congr 1 with θ; simp

/-- On `Fin n → ℝ`, `lambdaPartition` at `λ = 1` agrees with `bayesPartition` at `J = 0`. -/
theorem lambdaPartition_eq_bayesPartition_one {n : ℕ} (μ : Measure (Fin n → ℝ))
    (L π : (Fin n → ℝ) → ℝ) (T : ℝ) :
    lambdaPartition μ L π 1 T = bayesPartition μ L π T 0 := by
  rw [lambdaPartition_one, bayesPartition_def]; congr 1 with θ; simp

/-- Potential form `Z_λ[T] = ∫ exp(-(λ (χ²(θ)/2) + φ(θ)) / T) dμ(θ)` (Eq. (14)). -/
noncomputable def lambdaPotentialPartition {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (chiSq phi : Θ → ℝ) (lam T : ℝ) : ℝ :=
  ∫ θ, Real.exp (-(lam * (chiSq θ / 2) + phi θ) / T) ∂μ

theorem lambdaPotentialPartition_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam T : ℝ) :
    lambdaPotentialPartition μ chiSq phi lam T =
      ∫ θ, Real.exp (-(lam * (chiSq θ / 2) + phi θ) / T) ∂μ := by rfl

/-- Likelihood-prior and potential forms of `Z_λ[T]` coincide when `L = exp(-χ²/2)` and
`π = exp(-φ)`. -/
theorem lambdaPartition_eq_lambdaPotentialPartition {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π chiSq phi : Θ → ℝ)
    (hL : ∀ θ, L θ = Real.exp (-(chiSq θ / 2)))
    (hπ : ∀ θ, π θ = Real.exp (-phi θ)) (lam T : ℝ) :
    lambdaPartition μ L π lam T = lambdaPotentialPartition μ chiSq phi lam T := by
  rw [lambdaPartition_def, lambdaPotentialPartition_def]
  congr 1 with θ; rw [hL θ, hπ θ, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_mul]; congr 1; ring

/-- On `Fin n → ℝ`, `lambdaPotentialPartition` equals `potentialPartition` at `J = 0`. -/
theorem lambdaPotentialPartition_eq_potentialPartition {n : ℕ} (μ : Measure (Fin n → ℝ))
    (chiSq phi : (Fin n → ℝ) → ℝ) (lam T : ℝ) :
    lambdaPotentialPartition μ chiSq phi lam T =
      potentialPartition μ (fun θ ↦ lam * (chiSq θ / 2) + phi θ) T 0 := by
  rw [lambdaPotentialPartition_def, potentialPartition_def]
  congr 1 with θ; simp [shiftedPotential_apply]

/-- Tempered intermediate posterior density `p_λ(θ) = L(θ)^λ π(θ) / Z_λ[1]`. -/
noncomputable def temperedPosterior {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) (θ : Θ) : ℝ :=
  L θ ^ lam * π θ / lambdaPartition μ L π lam 1

theorem temperedPosterior_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) (θ : Θ) :
    temperedPosterior μ L π lam θ = L θ ^ lam * π θ / lambdaPartition μ L π lam 1 := by rfl

@[simp]
theorem temperedPosterior_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) (θ : Θ) :
    temperedPosterior μ L π lam θ = L θ ^ lam * π θ / lambdaPartition μ L π lam 1 := by rfl

/-- At `λ = 0`, for a normalized prior `∫ π dμ = 1`, the tempered posterior equals `π`. -/
theorem temperedPosterior_zero {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hπ : ∫ θ, π θ ∂μ = 1) (θ : Θ) :
    temperedPosterior μ L π 0 θ = π θ := by
  rw [temperedPosterior_apply, lambdaPartition_zero_one, hπ]; simp

/-- At `λ = 1`, `p_1(θ)` equals the Bayesian posterior `p(θ | y)`. -/
theorem temperedPosterior_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (θ : Θ) :
    temperedPosterior μ L π 1 θ = bayesPosterior μ L π θ := by
  rw [temperedPosterior_apply, lambdaPartition_one_one, bayesPosterior_apply, Real.rpow_one]

/-- Whenever `Z_λ[1] ≠ 0`, the tempered posterior integrates to `1`. -/
theorem integral_temperedPosterior_eq_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) (hZ : lambdaPartition μ L π lam 1 ≠ 0) :
    ∫ θ, temperedPosterior μ L π lam θ ∂μ = 1 := by
  simp_rw [temperedPosterior_apply, div_eq_mul_inv]; rw [integral_mul_const]
  have hZ1 : (∫ θ, L θ ^ lam * π θ ∂μ) = lambdaPartition μ L π lam 1 := by
    rw [lambdaPartition_def]; congr 1 with θ; simp
  rw [hZ1, mul_inv_cancel₀ hZ]

/-! ### Tempered Information Entropy and Entropy Difference -/

/-- Tempered information entropy `S_λ(T) = ∂_T (T ln Z_λ[T])` (Eq. (9)). -/
noncomputable def lambdaEntropy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) : ℝ :=
  thermoEntropy (fun t ↦ lambdaPartition μ L π lam t) T

theorem lambdaEntropy_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) :
    lambdaEntropy μ L π lam T = thermoEntropy (fun t ↦ lambdaPartition μ L π lam t) T := by rfl

/-- Differentiation under the integral sign for `t ↦ Z_λ[t]` at `T ≠ 0`. -/
theorem hasDerivAt_lambdaPartition_temp {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) (hT : T ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ᵐ θ ∂μ, 0 < L θ ^ lam * π θ)
    (hmeas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / t)) μ)
    (hint : Integrable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / T)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ -(T ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ))) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖-(t ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / t) * Real.log (L θ ^ lam * π θ))‖ ≤ bound θ) :
    HasDerivAt (fun t ↦ lambdaPartition μ L π lam t)
      (-(T ^ 2)⁻¹ * ∫ θ, (L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ) ∂μ) T := by
  have hsub : Metric.ball T r ∩ {0}ᶜ ∈ 𝓝 T :=
    Filter.inter_mem (Metric.ball_mem_nhds T hr) (isOpen_ne.mem_nhds hT)
  have hdiff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r ∩ {0}ᶜ,
      HasDerivAt (fun s ↦ (L θ ^ lam * π θ) ^ (1 / s))
        (-(t ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / t) * Real.log (L θ ^ lam * π θ))) t := by
    refine hpos.mono fun θ hθ t ht ↦ ?_
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa only [one_div] using hasDerivAt_inv ht.2
    have hexp := (hinv.const_mul (Real.log (L θ ^ lam * π θ))).exp
    have hcongr : (fun s : ℝ ↦ Real.exp (Real.log (L θ ^ lam * π θ) * (1 / s))) =
        (fun s : ℝ ↦ (L θ ^ lam * π θ) ^ (1 / s)) := by ext s; rw [← Real.rpow_def_of_pos hθ]
    rw [hcongr, ← Real.rpow_def_of_pos hθ] at hexp
    convert hexp using 1; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsub hmeas hint hmeas'
    (hbound.mono fun θ hθ t ht ↦ hθ t ht.1) hbound_int hdiff).2
  simpa only [lambdaPartition_def, integral_const_mul] using hres

/-- Integral representation
`S_λ(T) = ln Z_λ[T] - (T Z_λ[T])⁻¹ ∫ (L^λ π)^(1 / T) ln(L^λ π) dμ` (Eq. (9)) under dominated
convergence at `T ≠ 0`. -/
theorem lambdaEntropy_eq_log_sub_integral {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) (hT : T ≠ 0) {r : ℝ} (hr : 0 < r)
    (hZpos : lambdaPartition μ L π lam T ≠ 0)
    (hpos : ∀ᵐ θ ∂μ, 0 < L θ ^ lam * π θ)
    (hmeas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / t)) μ)
    (hint : Integrable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / T)) μ)
    (hmeas' : AEStronglyMeasurable
      (fun θ ↦ -(T ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ))) μ)
    {bound : Θ → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖-(t ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / t) * Real.log (L θ ^ lam * π θ))‖ ≤ bound θ) :
    lambdaEntropy μ L π lam T =
      Real.log (lambdaPartition μ L π lam T) -
        (T * lambdaPartition μ L π lam T)⁻¹ *
          ∫ θ, (L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ) ∂μ := by
  have hd := hasDerivAt_lambdaPartition_temp μ L π lam T hT hr hpos hmeas hint hmeas'
    hbound_int hbound
  rw [lambdaEntropy_def, thermoEntropy_eq_log_add_mul_deriv hd.differentiableAt hZpos, hd.deriv]
  set Z := lambdaPartition μ L π lam T
  set I := ∫ θ, (L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ) ∂μ
  have hT_sq : T * (-(T ^ 2)⁻¹ * I / Z) = -((T * Z)⁻¹ * I) := by field_simp
  rw [hT_sq, sub_eq_add_neg]

/-- Total entropy difference `ΔS_{π → λ}(T) = S_0(T) - S_λ(T)` (Eqs. (10)–(11)). -/
noncomputable def entropyDifference {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) : ℝ :=
  lambdaEntropy μ L π 0 T - lambdaEntropy μ L π lam T

theorem entropyDifference_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) :
    entropyDifference μ L π lam T = lambdaEntropy μ L π 0 T - lambdaEntropy μ L π lam T := by rfl

/-- Expanded integral formula for the entropy difference `ΔS_{π → λ}(T)` (Eq. (11)) under
dominated convergence at `0` and `λ`. -/
theorem entropyDifference_eq_expanded {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) (hT : T ≠ 0) {r : ℝ} (hr : 0 < r)
    (hZ0_pos : 0 < lambdaPartition μ L π 0 T) (hZlam_pos : 0 < lambdaPartition μ L π lam T)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_pos : ∀ᵐ θ ∂μ, 0 < π θ)
    (hmeas0 : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (fun θ ↦ (π θ) ^ (1 / t)) μ)
    (hint0 : Integrable (fun θ ↦ (π θ) ^ (1 / T)) μ)
    (hmeas0' : AEStronglyMeasurable
      (fun θ ↦ -(T ^ 2)⁻¹ * ((π θ) ^ (1 / T) * Real.log (π θ))) μ)
    {b0 : Θ → ℝ} (hb0_int : Integrable b0 μ)
    (hb0 : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖-(t ^ 2)⁻¹ * ((π θ) ^ (1 / t) * Real.log (π θ))‖ ≤ b0 θ)
    (hmeas_lam : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / t)) μ)
    (hint_lam : Integrable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / T)) μ)
    (hmeas_lam' : AEStronglyMeasurable
      (fun θ ↦ -(T ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ))) μ)
    {blam : Θ → ℝ} (hblam_int : Integrable blam μ)
    (hblam : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖-(t ^ 2)⁻¹ * ((L θ ^ lam * π θ) ^ (1 / t) * Real.log (L θ ^ lam * π θ))‖ ≤ blam θ) :
    entropyDifference μ L π lam T =
      Real.log (∫ θ, (π θ) ^ (1 / T) / lambdaPartition μ L π lam T ∂μ) +
        (T * lambdaPartition μ L π lam T)⁻¹ *
          ∫ θ, (L θ ^ lam * π θ) ^ (1 / T) * Real.log (L θ ^ lam * π θ) ∂μ -
        (T * ∫ θ, (π θ) ^ (1 / T) ∂μ)⁻¹ *
          ∫ θ, (π θ) ^ (1 / T) * Real.log (π θ) ∂μ := by
  have hpos0 : ∀ᵐ θ ∂μ, 0 < L θ ^ (0 : ℝ) * π θ := hπ_pos.mono fun θ h ↦ by simpa using h
  have hpos_lam : ∀ᵐ θ ∂μ, 0 < L θ ^ lam * π θ :=
    (hL_pos.and hπ_pos).mono fun θ ⟨hLθ, hπθ⟩ ↦ mul_pos (Real.rpow_pos_of_pos hLθ lam) hπθ
  have hmeas0_pow : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (fun θ ↦ (L θ ^ (0 : ℝ) * π θ) ^ (1 / t)) μ :=
    hmeas0.mono fun t ht ↦ by simpa only [Real.rpow_zero, one_mul] using ht
  have hint0_pow : Integrable (fun θ ↦ (L θ ^ (0 : ℝ) * π θ) ^ (1 / T)) μ := by
    simpa only [Real.rpow_zero, one_mul] using hint0
  have hmeas0'_pow : AEStronglyMeasurable
      (fun θ ↦ -(T ^ 2)⁻¹ *
        ((L θ ^ (0 : ℝ) * π θ) ^ (1 / T) * Real.log (L θ ^ (0 : ℝ) * π θ))) μ := by
    simpa only [Real.rpow_zero, one_mul] using hmeas0'
  have hb0_pow : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball T r,
      ‖-(t ^ 2)⁻¹ * ((L θ ^ (0 : ℝ) * π θ) ^ (1 / t) * Real.log (L θ ^ (0 : ℝ) * π θ))‖ ≤
        b0 θ := by
    simpa only [Real.rpow_zero, one_mul] using hb0
  have hS0 := lambdaEntropy_eq_log_sub_integral μ L π 0 T hT hr hZ0_pos.ne' hpos0
    hmeas0_pow hint0_pow hmeas0'_pow hb0_int hb0_pow
  have hSlam := lambdaEntropy_eq_log_sub_integral μ L π lam T hT hr hZlam_pos.ne' hpos_lam
    hmeas_lam hint_lam hmeas_lam' hblam_int hblam
  rw [entropyDifference_def, hS0, hSlam]
  have h0_int :
      (∫ θ, (L θ ^ (0 : ℝ) * π θ) ^ (1 / T) * Real.log (L θ ^ (0 : ℝ) * π θ) ∂μ) =
        ∫ θ, (π θ) ^ (1 / T) * Real.log (π θ) ∂μ := by congr 1 with θ; simp
  have hdiv_int : (∫ θ, (π θ) ^ (1 / T) / lambdaPartition μ L π lam T ∂μ) =
      (∫ θ, (π θ) ^ (1 / T) ∂μ) / lambdaPartition μ L π lam T := by
    simp_rw [div_eq_mul_inv, integral_mul_const]
  rw [h0_int, hdiv_int, lambdaPartition_zero, ← lambdaPartition_zero,
    Real.log_div hZ0_pos.ne' hZlam_pos.ne', lambdaPartition_zero]
  ring

/-! ### Exponential Likelihood Scaling and Entropy Derivative at `T = 1` -/

/-- Precision scaling `exp(-1/2 (y - y_model)ᵀ (λ C) (y - y_model)) = L^λ` (Eq. (12)). -/
theorem expQuadraticLikelihood_lambda_scaling {m : ℕ} (y yModel : Fin m → ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) :
    Real.exp (-(1 / 2) * dotProduct (y - yModel) ((lam • C).mulVec (y - yModel))) =
      (Real.exp (-(1 / 2) * dotProduct (y - yModel) (C.mulVec (y - yModel)))) ^ lam := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Real.exp_mul]; congr 1; ring

/-- Index-sum form of precision matrix `λ`-scaling for quadratic log-likelihoods. -/
theorem expQuadraticLikelihood_lambda_scaling_sum {m : ℕ} (y yModel : Fin m → ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) :
    Real.exp (-(1 / 2) * ∑ i : Fin m, ∑ j : Fin m,
        (y i - yModel i) * (lam * C i j) * (y j - yModel j)) =
      (Real.exp (-(1 / 2) * ∑ i : Fin m, ∑ j : Fin m,
        (y i - yModel i) * C i j * (y j - yModel j))) ^ lam := by
  rw [← Real.exp_mul]; congr 1
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, (y i - yModel i) * (lam * C i j) * (y j - yModel j)) =
        lam * ∑ i : Fin m, ∑ j : Fin m, (y i - yModel i) * C i j * (y j - yModel j) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]; ring

/-- Ensemble expectation `⟨X⟩_λ` at `T = 1` under potential `λ (χ²(θ)/2) + φ(θ)`. -/
noncomputable def lambdaExpectation {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X : Θ → ℝ) : ℝ :=
  (lambdaPotentialPartition μ chiSq phi lam 1)⁻¹ *
    ∫ θ, X θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ

theorem lambdaExpectation_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X : Θ → ℝ) :
    lambdaExpectation μ chiSq phi lam X =
      (lambdaPotentialPartition μ chiSq phi lam 1)⁻¹ *
        ∫ θ, X θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ := by rfl

/-- Ensemble variance `Var_λ(X) = ⟨(X - ⟨X⟩_λ)²⟩_λ` at `T = 1`. -/
noncomputable def lambdaVariance {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X : Θ → ℝ) : ℝ :=
  lambdaExpectation μ chiSq phi lam (fun θ ↦ (X θ - lambdaExpectation μ chiSq phi lam X) ^ 2)

theorem lambdaVariance_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X : Θ → ℝ) :
    lambdaVariance μ chiSq phi lam X =
      lambdaExpectation μ chiSq phi lam
        (fun θ ↦ (X θ - lambdaExpectation μ chiSq phi lam X) ^ 2) := by rfl

/-- The tempered ensemble variance is non-negative whenever `Z_λ[1] ≥ 0`. -/
theorem lambdaVariance_nonneg {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X : Θ → ℝ)
    (hZ : 0 ≤ lambdaPotentialPartition μ chiSq phi lam 1) :
    0 ≤ lambdaVariance μ chiSq phi lam X := by
  rw [lambdaVariance_def, lambdaExpectation_def]
  exact mul_nonneg (inv_nonneg.mpr hZ)
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Ensemble covariance `Cov_λ(X, Y) = ⟨(X - ⟨X⟩_λ)(Y - ⟨Y⟩_λ)⟩_λ` at `T = 1`. -/
noncomputable def lambdaCovariance {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X Y : Θ → ℝ) : ℝ :=
  lambdaExpectation μ chiSq phi lam
    (fun θ ↦ (X θ - lambdaExpectation μ chiSq phi lam X) *
      (Y θ - lambdaExpectation μ chiSq phi lam Y))

theorem lambdaCovariance_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X Y : Θ → ℝ) :
    lambdaCovariance μ chiSq phi lam X Y =
      lambdaExpectation μ chiSq phi lam
        (fun θ ↦ (X θ - lambdaExpectation μ chiSq phi lam X) *
          (Y θ - lambdaExpectation μ chiSq phi lam Y)) := by rfl

private lemma integral_boltzmann_eq_partition {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) :
    (∫ θ, Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ) =
      lambdaPotentialPartition μ chiSq phi lam 1 := by
  rw [lambdaPotentialPartition_def]; congr 1 with θ; rw [div_one]

private lemma lambdaExpectation_const {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam c : ℝ) (hZ : lambdaPotentialPartition μ chiSq phi lam 1 ≠ 0) :
    lambdaExpectation μ chiSq phi lam (fun _ ↦ c) = c := by
  rw [lambdaExpectation_def, integral_const_mul, integral_boltzmann_eq_partition,
    ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hZ, mul_one]

/-- Covariance with a constant observable vanishes when `Z_λ[1] ≠ 0`. -/
theorem lambdaCovariance_const_right {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X : Θ → ℝ) (c : ℝ)
    (hZ : lambdaPotentialPartition μ chiSq phi lam 1 ≠ 0) :
    lambdaCovariance μ chiSq phi lam X (fun _ ↦ c) = 0 := by
  rw [lambdaCovariance_def, lambdaExpectation_const μ chiSq phi lam c hZ, lambdaExpectation_def]
  simp

/-- Potential-form tempered information entropy `S_λ(1) = ∂_T (T ln Z_λ[T]) |_{T = 1}`. -/
noncomputable def lambdaPotentialEntropy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) : ℝ :=
  thermoEntropy (fun t ↦ lambdaPotentialPartition μ chiSq phi lam t) 1

theorem lambdaPotentialEntropy_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) :
    lambdaPotentialEntropy μ chiSq phi lam =
      thermoEntropy (fun t ↦ lambdaPotentialPartition μ chiSq phi lam t) 1 := by rfl

/-- When `L(θ) = exp(-χ²(θ) / 2)` and `π(θ) = exp(-φ(θ))`, `S_λ(1)` coincides with
`lambdaPotentialEntropy`. -/
theorem lambdaEntropy_one_eq_lambdaPotentialEntropy {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π chiSq phi : Θ → ℝ)
    (hL : ∀ θ, L θ = Real.exp (-(chiSq θ / 2)))
    (hπ : ∀ θ, π θ = Real.exp (-phi θ)) (lam : ℝ) :
    lambdaEntropy μ L π lam 1 = lambdaPotentialEntropy μ chiSq phi lam := by
  rw [lambdaEntropy_def, lambdaPotentialEntropy_def]
  have hfun : (fun t ↦ lambdaPartition μ L π lam t) =
      (fun t ↦ lambdaPotentialPartition μ chiSq phi lam t) := by
    ext t; exact lambdaPartition_eq_lambdaPotentialPartition μ L π chiSq phi hL hπ lam t
  rw [hfun]

private lemma hasDerivAt_lambdaPotentialPartition_temp_one {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (chiSq phi : Θ → ℝ) (l : ℝ) {rT : ℝ} (hrT : 0 < rT)
    (hT_meas : ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / t)) μ)
    (hT_int : Integrable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    (hT'_meas : AEStronglyMeasurable
      (fun θ ↦ (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    {bT : Θ → ℝ} (hbT_int : Integrable bT μ)
    (hbT : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) rT,
      ‖t⁻¹ ^ 2 * ((l * (chiSq θ / 2) + phi θ) *
        Real.exp (-(l * (chiSq θ / 2) + phi θ) / t))‖ ≤ bT θ) :
    HasDerivAt (fun t ↦ lambdaPotentialPartition μ chiSq phi l t)
      (∫ θ, (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ)) ∂μ) 1 := by
  have hsub : Metric.ball (1 : ℝ) rT ∩ {0}ᶜ ∈ 𝓝 (1 : ℝ) :=
    Filter.inter_mem (Metric.ball_mem_nhds 1 hrT) (isOpen_ne.mem_nhds one_ne_zero)
  have hint1 : Integrable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / 1)) μ := by
    simpa only [div_one] using hT_int
  have hmeas'1 : AEStronglyMeasurable
      (fun θ ↦ (1 : ℝ)⁻¹ ^ 2 * ((l * (chiSq θ / 2) + phi θ) *
        Real.exp (-(l * (chiSq θ / 2) + phi θ) / 1))) μ := by
    simpa only [inv_one, one_pow, one_mul, div_one] using hT'_meas
  have hdiff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) rT ∩ {0}ᶜ,
      HasDerivAt (fun s ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / s))
        (t⁻¹ ^ 2 * ((l * (chiSq θ / 2) + phi θ) *
          Real.exp (-(l * (chiSq θ / 2) + phi θ) / t))) t := by
    refine ae_of_all _ fun θ t ht ↦ ?_
    have hinv : HasDerivAt (fun s : ℝ ↦ -(l * (chiSq θ / 2) + phi θ) * s⁻¹)
        (-(l * (chiSq θ / 2) + phi θ) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht.2).const_mul (-(l * (chiSq θ / 2) + phi θ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / s))
        (Real.exp (-(l * (chiSq θ / 2) + phi θ) * t⁻¹) *
          (-(l * (chiSq θ / 2) + phi θ) * -(t ^ 2)⁻¹)) t := by
      simpa only [← div_eq_mul_inv] using hinv.exp
    convert hexp using 1
    simp only [div_eq_mul_inv, inv_pow, neg_mul, mul_neg, neg_neg, mul_comm (Real.exp _)]
    simp only [mul_assoc, mul_left_comm]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsub hT_meas hint1 hmeas'1
    (hbT.mono fun θ hθ t ht ↦ hθ t ht.1) hbT_int hdiff).2
  simpa only [lambdaPotentialPartition_def, inv_one, one_pow, one_mul, div_one] using hres

/-- Integral representation of the potential-form entropy `S_λ(1)` under dominated convergence in
temperature around `T = 1`. -/
theorem lambdaPotentialEntropy_eq {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (l : ℝ) {rT : ℝ} (hrT : 0 < rT)
    (hZpos : lambdaPotentialPartition μ chiSq phi l 1 ≠ 0)
    (hT_meas : ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / t)) μ)
    (hT_int : Integrable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    (hT'_meas : AEStronglyMeasurable
      (fun θ ↦ (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    {bT : Θ → ℝ} (hbT_int : Integrable bT μ)
    (hbT : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) rT,
      ‖t⁻¹ ^ 2 * ((l * (chiSq θ / 2) + phi θ) *
        Real.exp (-(l * (chiSq θ / 2) + phi θ) / t))‖ ≤ bT θ) :
    lambdaPotentialEntropy μ chiSq phi l =
      Real.log (lambdaPotentialPartition μ chiSq phi l 1) +
        (lambdaPotentialPartition μ chiSq phi l 1)⁻¹ *
          ∫ θ, (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ)) ∂μ := by
  have hd := hasDerivAt_lambdaPotentialPartition_temp_one μ chiSq phi l hrT hT_meas hT_int
    hT'_meas hbT_int hbT
  rw [lambdaPotentialEntropy_def, thermoEntropy_eq_log_add_mul_deriv hd.differentiableAt hZpos,
    hd.deriv, one_mul, div_eq_inv_mul]

private lemma lambdaCovariance_eq_sub {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) (X Y : Θ → ℝ)
    (hZ : lambdaPotentialPartition μ chiSq phi lam 1 ≠ 0)
    (hX : Integrable (fun θ ↦ X θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ)
    (hY : Integrable (fun θ ↦ Y θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ)
    (hXY : Integrable (fun θ ↦ X θ * Y θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ)
    (h1 : Integrable (fun θ ↦ Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ) :
    lambdaCovariance μ chiSq phi lam X Y =
      lambdaExpectation μ chiSq phi lam (fun θ ↦ X θ * Y θ) -
        lambdaExpectation μ chiSq phi lam X * lambdaExpectation μ chiSq phi lam Y := by
  set mx := lambdaExpectation μ chiSq phi lam X
  set my := lambdaExpectation μ chiSq phi lam Y
  let f1 : Θ → ℝ := fun θ ↦ X θ * Y θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))
  let f2 : Θ → ℝ := fun θ ↦ my * (X θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))
  let f3 : Θ → ℝ := fun θ ↦ mx * (Y θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))
  let f4 : Θ → ℝ := fun θ ↦ (mx * my) * Real.exp (-(lam * (chiSq θ / 2) + phi θ))
  have hf12 : Integrable (fun θ ↦ f1 θ - f2 θ) μ := hXY.sub (hX.const_mul my)
  have hf123 : Integrable (fun θ ↦ f1 θ - f2 θ - f3 θ) μ := hf12.sub (hY.const_mul mx)
  have heq : (fun θ ↦ (X θ - mx) * (Y θ - my) * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) =
      fun θ ↦ f1 θ - f2 θ - f3 θ + f4 θ := by ext θ; dsimp only [f1, f2, f3, f4]; ring
  rw [lambdaCovariance_def, lambdaExpectation_def, heq,
    integral_add hf123 (h1.const_mul (mx * my)), integral_sub hf12 (hY.const_mul mx),
    integral_sub hXY (hX.const_mul my), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_boltzmann_eq_partition]
  have hZinv : (lambdaPotentialPartition μ chiSq phi lam 1)⁻¹ *
      lambdaPotentialPartition μ chiSq phi lam 1 = 1 := inv_mul_cancel₀ hZ
  have hmx_def : (lambdaPotentialPartition μ chiSq phi lam 1)⁻¹ *
      ∫ θ, X θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ = mx := rfl
  have hmy_def : (lambdaPotentialPartition μ chiSq phi lam 1)⁻¹ *
      ∫ θ, Y θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ = my := rfl
  rw [mul_add, mul_sub, mul_sub, mul_left_comm _ my, hmx_def,
    mul_left_comm _ mx, hmy_def, mul_left_comm _ (mx * my), hZinv, lambdaExpectation_def]
  ring

/-- Rate of change of information entropy with respect to `λ` at `T = 1` (sharp Eq. (15)):
`∂_λ S_λ(1) = -(λ / 4) Var_λ(χ²) - (1 / 2) Cov_λ(χ², φ)`. -/
theorem hasDerivAt_lambdaPotentialEntropy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) {r rT : ℝ} (hr : 0 < r) (hrT : 0 < rT)
    (hZ_pos : lambdaPotentialPartition μ chiSq phi lam 1 ≠ 0)
    (hT_meas : ∀ l ∈ Metric.ball lam r, ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / t)) μ)
    (hT_int : ∀ l ∈ Metric.ball lam r,
      Integrable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    (hT'_meas : ∀ l ∈ Metric.ball lam r,
      AEStronglyMeasurable
        (fun θ ↦ (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    {bT : Θ → ℝ} (hbT_int : Integrable bT μ)
    (hbT : ∀ l ∈ Metric.ball lam r, ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) rT,
      ‖t⁻¹ ^ 2 * ((l * (chiSq θ / 2) + phi θ) *
        Real.exp (-(l * (chiSq θ / 2) + phi θ) / t))‖ ≤ bT θ)
    (hZ'_meas : AEStronglyMeasurable
      (fun θ ↦ -(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ))‖ ≤ bZ θ)
    (hN'_meas : AEStronglyMeasurable
      (fun θ ↦ (chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) +
        (lam * (chiSq θ / 2) + phi θ) *
          (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))) μ)
    {bN : Θ → ℝ} (hbN_int : Integrable bN μ)
    (hbN : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ)) +
        (l * (chiSq θ / 2) + phi θ) *
          (-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ)))‖ ≤ bN θ)
    (hchi2_sq : Integrable (fun θ ↦ chiSq θ ^ 2 *
      Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ) :
    HasDerivAt (fun l ↦ lambdaPotentialEntropy μ chiSq phi l)
      (-(lam / 4) * lambdaVariance μ chiSq phi lam chiSq -
        (1 / 2) * lambdaCovariance μ chiSq phi lam chiSq phi) lam := by
  have hμ_ne : μ ≠ 0 := by
    intro hμ0
    apply hZ_pos
    simp [lambdaPotentialPartition_def, hμ0]
  have : NeZero μ := ⟨hμ_ne⟩
  have hS_ev : ∀ᶠ l in 𝓝 lam, lambdaPotentialEntropy μ chiSq phi l =
      Real.log (lambdaPotentialPartition μ chiSq phi l 1) +
        (lambdaPotentialPartition μ chiSq phi l 1)⁻¹ *
          ∫ θ, (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ)) ∂μ := by
    filter_upwards [Metric.ball_mem_nhds lam hr] with l hl
    have hl_pos : lambdaPotentialPartition μ chiSq phi l 1 ≠ 0 := by
      rw [lambdaPotentialPartition_def]
      simpa only [div_one] using (integral_exp_pos (hT_int l hl)).ne'
    exact lambdaPotentialEntropy_eq μ chiSq phi l hrT hl_pos (hT_meas l hl) (hT_int l hl)
      (hT'_meas l hl) hbT_int (hbT l hl)
  have hZ_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable
      (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ := by
    filter_upwards [Metric.ball_mem_nhds lam hr] with l hl
    exact (hT_int l hl).aestronglyMeasurable
  have hZ_int : Integrable (fun θ ↦ Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ :=
    hT_int lam (Metric.mem_ball_self hr)
  have hN_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable
      (fun θ ↦ (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ := by
    filter_upwards [Metric.ball_mem_nhds lam hr] with l hl
    exact hT'_meas l hl
  have hN_int : Integrable (fun θ ↦ (lam * (chiSq θ / 2) + phi θ) *
      Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ := by
    refine hbT_int.mono' (hT'_meas lam (Metric.mem_ball_self hr)) ?_
    refine (hbT lam (Metric.mem_ball_self hr)).mono fun θ hθ ↦ ?_
    simpa only [inv_one, one_pow, one_mul, div_one] using hθ 1 (Metric.mem_ball_self hrT)
  have hball : Metric.ball lam r ∈ 𝓝 lam := Metric.ball_mem_nhds lam hr
  have hdiffZ : ∀ θ, ∀ l ∈ Metric.ball lam r,
      HasDerivAt (fun s ↦ Real.exp (-(s * (chiSq θ / 2) + phi θ)))
        (-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ))) l := by
    intro θ l _
    have hlin : HasDerivAt (fun s ↦ -(s * (chiSq θ / 2) + phi θ)) (-(chiSq θ / 2)) l := by
      simpa [Pi.neg_def] using
        (((hasDerivAt_id l).mul_const (chiSq θ / 2)).add_const (phi θ)).neg
    simpa [mul_comm] using hlin.exp
  have hdiffN : ∀ θ, ∀ l ∈ Metric.ball lam r,
      HasDerivAt (fun s ↦ (s * (chiSq θ / 2) + phi θ) *
          Real.exp (-(s * (chiSq θ / 2) + phi θ)))
        ((chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ)) +
          (l * (chiSq θ / 2) + phi θ) *
            (-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ)))) l := by
    intro θ l hl
    have hlin : HasDerivAt (fun s ↦ s * (chiSq θ / 2) + phi θ) (chiSq θ / 2) l := by
      simpa using ((hasDerivAt_id l).mul_const (chiSq θ / 2)).add_const (phi θ)
    exact hlin.mul (hdiffZ θ l hl)
  obtain ⟨hZ'_int, hZ_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hZ_meas hZ_int hZ'_meas hbZ hbZ_int (ae_of_all _ hdiffZ)
  obtain ⟨hN'_int, hN_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hN_meas hN_int hN'_meas hbN hbN_int (ae_of_all _ hdiffN)
  have hZ_congr : (fun l ↦ ∫ θ, Real.exp (-(l * (chiSq θ / 2) + phi θ)) ∂μ) =
      (fun l ↦ lambdaPotentialPartition μ chiSq phi l 1) := by
    ext l; exact integral_boltzmann_eq_partition μ chiSq phi l
  rw [hZ_congr] at hZ_deriv
  set Z := fun l ↦ lambdaPotentialPartition μ chiSq phi l 1
  set N := fun l ↦ ∫ θ, (l * (chiSq θ / 2) + phi θ) *
    Real.exp (-(l * (chiSq θ / 2) + phi θ)) ∂μ
  have hsum :=
    ((hZ_deriv.log hZ_pos).add ((hZ_deriv.inv hZ_pos).mul hN_deriv)).congr_of_eventuallyEq hS_ev
  have hchi2_int : Integrable
      (fun θ ↦ chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ := by
    have hfn : (fun θ ↦ chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) =
        fun θ ↦ (-2) * (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) := by
      ext θ; ring
    rw [hfn]; exact hZ'_int.const_mul (-2)
  have hphi_int : Integrable
      (fun θ ↦ phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ := by
    have hfn : (fun θ ↦ phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) =
        fun θ ↦ (lam * (chiSq θ / 2) + phi θ) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) -
          (lam / 2) * (chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) := by ext θ; ring
    rw [hfn]; exact hN_int.sub (hchi2_int.const_mul (lam / 2))
  have hchi2phi_int : Integrable
      (fun θ ↦ chiSq θ * phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ := by
    have hfn : (fun θ ↦ chiSq θ * phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) =
        fun θ ↦ (-2) * (((chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) +
            (lam * (chiSq θ / 2) + phi θ) *
              (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))) -
          (1 / 2) * (chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) +
          (lam / 4) * (chiSq θ ^ 2 * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))) := by ext θ; ring
    rw [hfn]
    exact ((hN'_int.sub (hchi2_int.const_mul (1 / 2))).add
      (hchi2_sq.const_mul (lam / 4))).const_mul (-2)
  have hvar : lambdaVariance μ chiSq phi lam chiSq =
      lambdaExpectation μ chiSq phi lam (fun θ ↦ chiSq θ ^ 2) -
        lambdaExpectation μ chiSq phi lam chiSq ^ 2 := by
    have heq := lambdaCovariance_eq_sub μ chiSq phi lam chiSq chiSq hZ_pos
      hchi2_int hchi2_int (by simpa only [sq] using hchi2_sq) hZ_int
    rw [lambdaCovariance_def] at heq; rw [lambdaVariance_def]; simp_rw [sq] at heq ⊢; exact heq
  have hcov : lambdaCovariance μ chiSq phi lam chiSq phi =
      lambdaExpectation μ chiSq phi lam (fun θ ↦ chiSq θ * phi θ) -
        lambdaExpectation μ chiSq phi lam chiSq * lambdaExpectation μ chiSq phi lam phi :=
    lambdaCovariance_eq_sub μ chiSq phi lam chiSq phi hZ_pos
      hchi2_int hphi_int hchi2phi_int hZ_int
  have hZ'_eval : (∫ θ, -(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ) =
      -(1 / 2) * ∫ θ, chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ := by
    rw [← integral_const_mul]; congr 1 with θ; ring
  have hN_eval : N lam =
      (lam / 2) * (∫ θ, chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ) +
        ∫ θ, phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ := by
    let g1 : Θ → ℝ := fun θ ↦ (lam / 2) * (chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))
    have hsplit : (fun θ ↦ (lam * (chiSq θ / 2) + phi θ) *
        Real.exp (-(lam * (chiSq θ / 2) + phi θ))) =
        fun θ ↦ g1 θ + phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) := by
      ext θ; dsimp only [g1]; ring
    dsimp only [N]; rw [hsplit, integral_add (hchi2_int.const_mul (lam / 2)) hphi_int,
      integral_const_mul]
  have hN'_eval :
      (∫ θ, ((chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) +
        (lam * (chiSq θ / 2) + phi θ) *
          (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))) ∂μ) =
      (1 / 2) * (∫ θ, chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ) -
        (lam / 4) * (∫ θ, chiSq θ ^ 2 * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ) -
        (1 / 2) * (∫ θ, chiSq θ * phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) ∂μ) := by
    let g1 : Θ → ℝ := fun θ ↦ (1 / 2) * (chiSq θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))
    let g2 : Θ → ℝ := fun θ ↦ (lam / 4) * (chiSq θ ^ 2 * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))
    let g3 : Θ → ℝ := fun θ ↦
      (1 / 2) * (chiSq θ * phi θ * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))
    have hg1 : Integrable g1 μ := hchi2_int.const_mul (1 / 2)
    have hg12 : Integrable (fun θ ↦ g1 θ - g2 θ) μ := hg1.sub (hchi2_sq.const_mul (lam / 4))
    have hsplit : (fun θ ↦ (chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) +
          (lam * (chiSq θ / 2) + phi θ) *
            (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))) =
        fun θ ↦ g1 θ - g2 θ - g3 θ := by ext θ; dsimp only [g1, g2, g3]; ring
    rw [hsplit, integral_sub hg12 (hchi2phi_int.const_mul (1 / 2)),
      integral_sub hg1 (hchi2_sq.const_mul (lam / 4)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  convert hsum using 1
  rw [hZ'_eval, hN_eval, hN'_eval, hvar, hcov]
  simp only [lambdaExpectation_def, Z, Pi.inv_apply]; field_simp; ring

/-- Derivative identity `∂_λ S_λ(1) = -(λ / 4) Var_λ(χ²) - (1 / 2) Cov_λ(χ², φ)` (sharp
Eq. (15)). -/
theorem deriv_lambdaPotentialEntropy_eq {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (chiSq phi : Θ → ℝ) (lam : ℝ) {r rT : ℝ} (hr : 0 < r) (hrT : 0 < rT)
    (hZ_pos : lambdaPotentialPartition μ chiSq phi lam 1 ≠ 0)
    (hT_meas : ∀ l ∈ Metric.ball lam r, ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ) / t)) μ)
    (hT_int : ∀ l ∈ Metric.ball lam r,
      Integrable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    (hT'_meas : ∀ l ∈ Metric.ball lam r,
      AEStronglyMeasurable
        (fun θ ↦ (l * (chiSq θ / 2) + phi θ) * Real.exp (-(l * (chiSq θ / 2) + phi θ))) μ)
    {bT : Θ → ℝ} (hbT_int : Integrable bT μ)
    (hbT : ∀ l ∈ Metric.ball lam r, ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) rT,
      ‖t⁻¹ ^ 2 * ((l * (chiSq θ / 2) + phi θ) *
        Real.exp (-(l * (chiSq θ / 2) + phi θ) / t))‖ ≤ bT θ)
    (hZ'_meas : AEStronglyMeasurable
      (fun θ ↦ -(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ))‖ ≤ bZ θ)
    (hN'_meas : AEStronglyMeasurable
      (fun θ ↦ (chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)) +
        (lam * (chiSq θ / 2) + phi θ) *
          (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + phi θ)))) μ)
    {bN : Θ → ℝ} (hbN_int : Integrable bN μ)
    (hbN : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ)) +
        (l * (chiSq θ / 2) + phi θ) *
          (-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + phi θ)))‖ ≤ bN θ)
    (hchi2_sq : Integrable (fun θ ↦ chiSq θ ^ 2 *
      Real.exp (-(lam * (chiSq θ / 2) + phi θ))) μ) :
    deriv (fun l ↦ lambdaPotentialEntropy μ chiSq phi l) lam =
      -(lam / 4) * lambdaVariance μ chiSq phi lam chiSq -
        (1 / 2) * lambdaCovariance μ chiSq phi lam chiSq phi :=
  (hasDerivAt_lambdaPotentialEntropy μ chiSq phi lam hr hrT hZ_pos hT_meas hT_int hT'_meas
    hbT_int hbT hZ'_meas hbZ_int hbZ hN'_meas hbN_int hbN hchi2_sq).deriv

/-- When `φ` is constant (uninformative prior) and `0 ≤ λ`, `∂_λ S_λ(1) ≤ 0`. -/
theorem deriv_lambdaPotentialEntropy_nonpos_of_const_phi {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (chiSq : Θ → ℝ) (c lam : ℝ) (hlam : 0 ≤ lam)
    {r rT : ℝ} (hr : 0 < r) (hrT : 0 < rT)
    (hZ_pos : 0 < lambdaPotentialPartition μ chiSq (fun _ ↦ c) lam 1)
    (hT_meas : ∀ l ∈ Metric.ball lam r, ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + c) / t)) μ)
    (hT_int : ∀ l ∈ Metric.ball lam r,
      Integrable (fun θ ↦ Real.exp (-(l * (chiSq θ / 2) + c))) μ)
    (hT'_meas : ∀ l ∈ Metric.ball lam r,
      AEStronglyMeasurable
        (fun θ ↦ (l * (chiSq θ / 2) + c) * Real.exp (-(l * (chiSq θ / 2) + c))) μ)
    {bT : Θ → ℝ} (hbT_int : Integrable bT μ)
    (hbT : ∀ l ∈ Metric.ball lam r, ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (1 : ℝ) rT,
      ‖t⁻¹ ^ 2 * ((l * (chiSq θ / 2) + c) *
        Real.exp (-(l * (chiSq θ / 2) + c) / t))‖ ≤ bT θ)
    (hZ'_meas : AEStronglyMeasurable
      (fun θ ↦ -(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + c))) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + c))‖ ≤ bZ θ)
    (hN'_meas : AEStronglyMeasurable
      (fun θ ↦ (chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + c)) +
        (lam * (chiSq θ / 2) + c) *
          (-(chiSq θ / 2) * Real.exp (-(lam * (chiSq θ / 2) + c)))) μ)
    {bN : Θ → ℝ} (hbN_int : Integrable bN μ)
    (hbN : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + c)) +
        (l * (chiSq θ / 2) + c) *
          (-(chiSq θ / 2) * Real.exp (-(l * (chiSq θ / 2) + c)))‖ ≤ bN θ)
    (hchi2_sq : Integrable (fun θ ↦ chiSq θ ^ 2 *
      Real.exp (-(lam * (chiSq θ / 2) + c))) μ) :
    deriv (fun l ↦ lambdaPotentialEntropy μ chiSq (fun _ ↦ c) l) lam ≤ 0 := by
  rw [deriv_lambdaPotentialEntropy_eq μ chiSq (fun _ ↦ c) lam hr hrT hZ_pos.ne' hT_meas hT_int
      hT'_meas hbT_int hbT hZ'_meas hbZ_int hbZ hN'_meas hbN_int hbN hchi2_sq,
    lambdaCovariance_const_right μ chiSq (fun _ ↦ c) lam chiSq c hZ_pos.ne']
  have hvar := lambdaVariance_nonneg μ chiSq (fun _ ↦ c) lam chiSq hZ_pos.le
  nlinarith

end

end Papers.arxiv_2411_13625
