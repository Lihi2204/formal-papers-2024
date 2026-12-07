module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v2), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2411_13625.ParametricTransition

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Tempered Relative Entropy and Jarzynski Work Equality

Formalization of the second half of Section 2 (`partition_info_new.tex`, lines 237–256,
Eqs. (16)–(19)) and Subsection 2.1 (`partition_info_new.tex`, lines 258–286, Eqs. (20)–(25)) of
`arXiv:2411.13625v2`, covering the tempered Kullback–Leibler divergence `D_KL[p_λ, π]`, its limits
as `λ → 0` and `λ → 1`, its `λ`-derivative `dD_KL/dλ = λ Var_{p_λ}(ln L) ≥ 0`, and the
information-theoretic Jarzynski work equality `⟨exp(-W / T)⟩_0 = exp(-ΔG / T)`.

## Main declarations

* `temperedKL`, `temperedKL_zero`, `temperedKL_one`, `temperedKL_eq_toReal_klDiv`:
  Kullback–Leibler divergence `D_KL[p_λ, π]` between the tempered intermediate posterior `p_λ`
  and the prior `π`, its boundary values at `λ = 0` and `λ = 1`, and identification with
  `InformationTheory.klDiv`.
* `tendsto_temperedKL`, `tendsto_temperedKL_zero`, `tendsto_temperedKL_one`: continuity and
  limits `D_KL[p_λ, π] → 0` (`λ → 0`) and `D_KL[p_λ, π] → D_KL[p, π]` (`λ → 1`).
* `hasDerivAt_temperedKL`, `deriv_temperedKL_eq`, `deriv_temperedKL_nonneg`: rate of
  information increase `dD_KL/dλ = λ Var_{p_λ}(ln L)` and nonnegativity for `λ ≥ 0`.
* `lambdaGibbsFreeEnergy`, `jarzynskiFreeEnergyDiff`, `jarzynskiFreeEnergyDiff_eq_log_div`,
  `jarzynski_exp_work_eq_exp_neg_freeEnergyDiff`, `jarzynski_localized_work_eq_of_ae`,
  `jarzynski_work_ae_eq_of_forall_setIntegral_eq`, `jarzynski_work_eq_chiSq_half`: Jarzynski
  free energy difference `ΔG(T, λ)`, localized work equality on measurable domains `K`, a.e.
  converse identification `W = -λ ln L`, and quadratic log-likelihood form `W = λ χ² / 2`.

## Source correspondence

* Section 2 (`partition_info_new.tex`, lines 237–256, Eqs. (16)–(19)): relative entropy
  `D_KL[p_λ, π]`, limits as `λ → 0, 1`, and rate `dD_KL/dλ` (see `README.md ## Formalization Notes`
  for the `temperedKL` normalization repair in Eq. (17)).
* Subsection 2.1 (`partition_info_new.tex`, lines 258–286, Eqs. (20)–(25)): Jarzynski equality,
  free energy difference `ΔG(T, λ)`, localized domain equality on `K`, and work identification.
-/

open MeasureTheory Set Filter Topology

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2411_13625

public section

/-! ### Tempered Relative Entropy, Limits, and `λ`-Derivative -/

/-- Kullback-Leibler divergence `D_KL[p_λ, π] = Z_λ[1]⁻¹ ∫ L^λ π ln(L^λ) dμ - ln Z_λ[1]`
(sharp Eq. (17)). -/
noncomputable def temperedKL {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) : ℝ :=
  (lambdaPartition μ L π lam 1)⁻¹ * ∫ θ, L θ ^ lam * π θ * Real.log (L θ ^ lam) ∂μ -
    Real.log (lambdaPartition μ L π lam 1)

theorem temperedKL_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) :
    temperedKL μ L π lam =
      (lambdaPartition μ L π lam 1)⁻¹ * ∫ θ, L θ ^ lam * π θ * Real.log (L θ ^ lam) ∂μ -
        Real.log (lambdaPartition μ L π lam 1) := by rfl

/-- At `λ = 0`, for a normalized prior `∫ π dμ = 1`, `D_KL[p_0, π] = 0` (Eq. (17)). -/
theorem temperedKL_zero {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hπ : ∫ θ, π θ ∂μ = 1) :
    temperedKL μ L π 0 = 0 := by
  rw [temperedKL_def, lambdaPartition_zero_one, hπ]; simp

/-- At `λ = 1`, `temperedKL` equals the surprise statistic `∫ p(θ | y) ln(p(θ | y) / π(θ)) dμ`
(Eq. (18)). -/
theorem temperedKL_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_pos : ∀ᵐ θ ∂μ, 0 < π θ)
    (hev_pos : 0 < bayesEvidence μ L π)
    (hev_int : Integrable (fun θ ↦ L θ * π θ) μ)
    (hlog_int : Integrable (fun θ ↦ L θ * π θ * Real.log (L θ)) μ) :
    temperedKL μ L π 1 =
      ∫ θ, bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ) ∂μ := by
  rw [temperedKL_def, lambdaPartition_one_one]
  set Z := bayesEvidence μ L π
  have h1 : (∫ θ, L θ ^ (1 : ℝ) * π θ * Real.log (L θ ^ (1 : ℝ)) ∂μ) =
      ∫ θ, L θ * π θ * Real.log (L θ) ∂μ := by congr 1 with θ; rw [Real.rpow_one]
  rw [h1]
  have hae : (fun θ ↦ bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ)) =ᵐ[μ]
      fun θ ↦ Z⁻¹ * (L θ * π θ * Real.log (L θ)) - Real.log Z * bayesPosterior μ L π θ := by
    refine (hL_pos.and hπ_pos).mono fun θ ⟨hLθ, hπθ⟩ ↦ ?_
    dsimp only; rw [bayesPosterior_apply]
    have hdiv : (L θ * π θ / Z) / π θ = L θ / Z := by field_simp [hπθ.ne', hev_pos.ne']
    rw [hdiv, Real.log_div hLθ.ne' hev_pos.ne']; ring
  have hp_int : Integrable (bayesPosterior μ L π) μ := by
    convert hev_int.div_const Z using 1; ext θ; rw [bayesPosterior_apply]
  rw [integral_congr_ae hae, integral_sub (hlog_int.const_mul Z⁻¹) (hp_int.const_mul (Real.log Z)),
    integral_const_mul, integral_const_mul,
    integral_bayesPosterior_eq_one μ L π hev_pos.ne', mul_one]

private lemma isFiniteMeasure_withDensity_ofReal {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {f : Θ → ℝ} (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) :
    IsFiniteMeasure (μ.withDensity (fun θ ↦ ENNReal.ofReal (f θ))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  exact ENNReal.ofReal_lt_top⟩

private lemma withDensity_ofReal_univ {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {f : Θ → ℝ} (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) :
    μ.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) univ = ENNReal.ofReal (∫ θ, f θ ∂μ) := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]

/-- Identification of `temperedKL` with `InformationTheory.klDiv` (Eqs. (16)–(17)). -/
theorem temperedKL_eq_toReal_klDiv {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [SigmaFinite μ] {L π : Θ → ℝ} {lam : ℝ}
    (hL_meas : Measurable L) (hπ_meas : Measurable π)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_pos : ∀ᵐ θ ∂μ, 0 < π θ)
    (hπ_int : ∫ θ, π θ ∂μ = 1) (hπ_integrable : Integrable π μ)
    (hZ_pos : 0 < lambdaPartition μ L π lam 1)
    (hZ_int : Integrable (fun θ ↦ L θ ^ lam * π θ) μ)
    (hlog_int : Integrable (fun θ ↦ L θ ^ lam * π θ * Real.log (L θ ^ lam)) μ) :
    temperedKL μ L π lam =
      (InformationTheory.klDiv
        (μ.withDensity (fun θ ↦ ENNReal.ofReal (temperedPosterior μ L π lam θ)))
        (μ.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))).toReal := by
  set Z := lambdaPartition μ L π lam 1
  set p := temperedPosterior μ L π lam
  set P := μ.withDensity (fun θ ↦ ENNReal.ofReal (p θ))
  set Q := μ.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  have hp_eq : p = fun θ ↦ L θ ^ lam * π θ / Z := by
    ext θ; dsimp only [p]; rw [temperedPosterior_apply]
  have hp_meas : Measurable p := by
    rw [hp_eq]
    exact ((hL_meas.pow_const lam).mul hπ_meas).div_const Z
  have hp_nonneg : ∀ᵐ θ ∂μ, 0 ≤ p θ := (hL_pos.and hπ_pos).mono fun θ ⟨hLθ, hπθ⟩ ↦ by
    dsimp only [p]; rw [temperedPosterior_apply]
    exact div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hLθ lam).le hπθ.le) hZ_pos.le
  have hπ_nonneg : 0 ≤ᵐ[μ] π := hπ_pos.mono fun _ h ↦ h.le
  have hp_int : Integrable p μ := by
    rw [hp_eq]
    exact hZ_int.div_const Z
  have hP_fin : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal μ hp_int hp_nonneg
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal μ hπ_integrable hπ_nonneg
  have hPQ : P ≪ Q := (withDensity_absolutelyContinuous μ _).trans
    (withDensity_absolutelyContinuous' hπ_meas.ennreal_ofReal.aemeasurable
      (hπ_pos.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h).ne'))
  have hPQ_univ : P univ = Q univ := by
    rw [withDensity_ofReal_univ μ hp_int hp_nonneg,
      withDensity_ofReal_univ μ hπ_integrable hπ_nonneg,
      integral_temperedPosterior_eq_one μ L π lam hZ_pos.ne', hπ_int]
  have hrn_right : P.rnDeriv Q =ᵐ[μ] fun θ ↦ (ENNReal.ofReal (π θ))⁻¹ * P.rnDeriv μ θ :=
    Measure.rnDeriv_withDensity_right P μ hπ_meas.ennreal_ofReal.aemeasurable
      (hπ_pos.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hllr_ae : MeasureTheory.llr P Q =ᵐ[μ] fun θ ↦ Real.log (L θ ^ lam) - Real.log Z := by
    refine (hrn_right.and ((Measure.rnDeriv_withDensity μ hp_meas.ennreal_ofReal).and
      (hL_pos.and hπ_pos))).mono fun θ ⟨hR, hLrn, hLθ, hπθ⟩ ↦ ?_
    rw [MeasureTheory.llr_def]; dsimp only at hR hLrn ⊢
    rw [hR, hLrn, mul_comm, ← div_eq_mul_inv]
    have hpθ_nn : 0 ≤ p θ := by
      dsimp only [p]; rw [temperedPosterior_apply]
      exact div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hLθ lam).le hπθ.le) hZ_pos.le
    have hdiv : (ENNReal.ofReal (p θ) / ENNReal.ofReal (π θ)).toReal = p θ / π θ := by
      rw [← ENNReal.ofReal_div_of_pos hπθ]
      exact ENNReal.toReal_ofReal (div_nonneg hpθ_nn hπθ.le)
    have hpdiv : p θ / π θ = L θ ^ lam / Z := by
      dsimp only [p, Z]; rw [temperedPosterior_apply]; field_simp [hπθ.ne', hZ_pos.ne']
    rw [hdiv, hpdiv, Real.log_div (Real.rpow_pos_of_pos hLθ lam).ne' hZ_pos.ne']
  rw [InformationTheory.toReal_klDiv_of_measure_eq hPQ hPQ_univ,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_congr : (fun θ ↦ (ENNReal.ofReal (p θ)).toReal • MeasureTheory.llr P Q θ) =ᵐ[μ]
      fun θ ↦ Z⁻¹ * (L θ ^ lam * π θ * Real.log (L θ ^ lam)) - Real.log Z * p θ := by
    refine (hllr_ae.and hp_nonneg).mono fun θ ⟨hllrθ, hpθ⟩ ↦ ?_
    dsimp only at hllrθ ⊢; rw [ENNReal.toReal_ofReal hpθ, smul_eq_mul, hllrθ]
    dsimp only [p]; rw [temperedPosterior_apply]; ring
  rw [integral_congr_ae hint_congr,
    integral_sub (hlog_int.const_mul Z⁻¹) (hp_int.const_mul (Real.log Z)),
    integral_const_mul, integral_const_mul,
    integral_temperedPosterior_eq_one μ L π lam hZ_pos.ne', mul_one, temperedKL_def]

/-- Continuity of `temperedKL` at `lam₀` under dominated convergence. -/
theorem tendsto_temperedKL {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam₀ : ℝ) (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ)
    (hZ_pos : lambdaPartition μ L π lam₀ 1 ≠ 0)
    (hZ_meas : ∀ᶠ l in 𝓝 lam₀, AEStronglyMeasurable (fun θ ↦ L θ ^ l * π θ) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᶠ l in 𝓝 lam₀, ∀ᵐ θ ∂μ, ‖L θ ^ l * π θ‖ ≤ bZ θ)
    (hlog_meas : ∀ᶠ l in 𝓝 lam₀, AEStronglyMeasurable
      (fun θ ↦ L θ ^ l * π θ * Real.log (L θ ^ l)) μ)
    {blog : Θ → ℝ} (hblog_int : Integrable blog μ)
    (hblog : ∀ᶠ l in 𝓝 lam₀, ∀ᵐ θ ∂μ, ‖L θ ^ l * π θ * Real.log (L θ ^ l)‖ ≤ blog θ) :
    Tendsto (temperedKL μ L π) (𝓝 lam₀) (𝓝 (temperedKL μ L π lam₀)) := by
  have hZ_cont : Tendsto (fun l ↦ lambdaPartition μ L π l 1) (𝓝 lam₀)
      (𝓝 (lambdaPartition μ L π lam₀ 1)) := by
    have hlim : Tendsto (fun l ↦ ∫ θ, L θ ^ l * π θ ∂μ) (𝓝 lam₀)
        (𝓝 (∫ θ, L θ ^ lam₀ * π θ ∂μ)) :=
      tendsto_integral_filter_of_dominated_convergence bZ hZ_meas hbZ hbZ_int
        (hL_pos.mono fun _ h ↦ (Real.continuousAt_const_rpow h.ne').mul continuousAt_const)
    have heq : (fun l ↦ lambdaPartition μ L π l 1) = (fun l ↦ ∫ θ, L θ ^ l * π θ ∂μ) := by
      ext l; rw [lambdaPartition_def]; congr 1 with θ; simp
    rw [heq, congrFun heq lam₀]; exact hlim
  have hlog_cont : Tendsto (fun l ↦ ∫ θ, L θ ^ l * π θ * Real.log (L θ ^ l) ∂μ) (𝓝 lam₀)
      (𝓝 (∫ θ, L θ ^ lam₀ * π θ * Real.log (L θ ^ lam₀) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence blog hlog_meas hblog hblog_int ?_
    refine hL_pos.mono fun θ hLθ ↦ ?_
    have hrpow : ContinuousAt (fun l : ℝ ↦ L θ ^ l) lam₀ := Real.continuousAt_const_rpow hLθ.ne'
    exact (hrpow.mul continuousAt_const).mul
      ((Real.continuousAt_log (Real.rpow_pos_of_pos hLθ lam₀).ne').comp hrpow)
  exact ((hZ_cont.inv₀ hZ_pos).mul hlog_cont).sub
    ((Real.continuousAt_log hZ_pos).tendsto.comp hZ_cont)

/-- Limit as `λ → 0`: `D_KL[p_λ, π] → 0` when `∫ π dμ = 1` (Eq. (17)). -/
theorem tendsto_temperedKL_zero {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hπ : ∫ θ, π θ ∂μ = 1) (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ)
    (hZ_meas : ∀ᶠ l in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun θ ↦ L θ ^ l * π θ) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ᵐ θ ∂μ, ‖L θ ^ l * π θ‖ ≤ bZ θ)
    (hlog_meas : ∀ᶠ l in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun θ ↦ L θ ^ l * π θ * Real.log (L θ ^ l)) μ)
    {blog : Θ → ℝ} (hblog_int : Integrable blog μ)
    (hblog : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ᵐ θ ∂μ, ‖L θ ^ l * π θ * Real.log (L θ ^ l)‖ ≤ blog θ) :
    Tendsto (temperedKL μ L π) (𝓝 0) (𝓝 0) := by
  have hZ0 : lambdaPartition μ L π 0 1 ≠ 0 := by
    rw [lambdaPartition_zero_one, hπ]; exact one_ne_zero
  have hlim := tendsto_temperedKL μ L π 0 hL_pos hZ0 hZ_meas hbZ_int hbZ hlog_meas hblog_int hblog
  rwa [temperedKL_zero μ L π hπ] at hlim

/-- Limit as `λ → 1`: `D_KL[p_λ, π] → ∫ p(θ | y) ln(p(θ | y) / π(θ)) dμ` (Eq. (18)). -/
theorem tendsto_temperedKL_one {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_pos : ∀ᵐ θ ∂μ, 0 < π θ)
    (hev_pos : 0 < bayesEvidence μ L π)
    (hev_int : Integrable (fun θ ↦ L θ * π θ) μ)
    (hlog_int : Integrable (fun θ ↦ L θ * π θ * Real.log (L θ)) μ)
    (hZ_meas : ∀ᶠ l in 𝓝 (1 : ℝ), AEStronglyMeasurable (fun θ ↦ L θ ^ l * π θ) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᶠ l in 𝓝 (1 : ℝ), ∀ᵐ θ ∂μ, ‖L θ ^ l * π θ‖ ≤ bZ θ)
    (hlog_meas : ∀ᶠ l in 𝓝 (1 : ℝ), AEStronglyMeasurable
      (fun θ ↦ L θ ^ l * π θ * Real.log (L θ ^ l)) μ)
    {blog : Θ → ℝ} (hblog_int : Integrable blog μ)
    (hblog : ∀ᶠ l in 𝓝 (1 : ℝ), ∀ᵐ θ ∂μ, ‖L θ ^ l * π θ * Real.log (L θ ^ l)‖ ≤ blog θ) :
    Tendsto (temperedKL μ L π) (𝓝 1)
      (𝓝 (∫ θ, bayesPosterior μ L π θ * Real.log (bayesPosterior μ L π θ / π θ) ∂μ)) := by
  have hZ1 : lambdaPartition μ L π 1 1 ≠ 0 := by rw [lambdaPartition_one_one]; exact hev_pos.ne'
  have hlim := tendsto_temperedKL μ L π 1 hL_pos hZ1 hZ_meas hbZ_int hbZ hlog_meas hblog_int hblog
  rwa [temperedKL_one μ L π hL_pos hπ_pos hev_pos hev_int hlog_int] at hlim

/-- Variance of `ln L` under the unnormalized tempered measure `L^λ π dμ`:
`Z_λ[1]⁻¹ ∫ (ln L - Z_λ[1]⁻¹ ∫ ln L * L^λ π dμ)^2 L^λ π dμ`. -/
noncomputable def temperedLogLikelihoodVar {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) : ℝ :=
  let Z := lambdaPartition μ L π lam 1
  let meanLogL := Z⁻¹ * ∫ θ, Real.log (L θ) * (L θ ^ lam * π θ) ∂μ
  Z⁻¹ * ∫ θ, (Real.log (L θ) - meanLogL) ^ 2 * (L θ ^ lam * π θ) ∂μ

theorem temperedLogLikelihoodVar_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) :
    temperedLogLikelihoodVar μ L π lam =
      let Z := lambdaPartition μ L π lam 1
      let meanLogL := Z⁻¹ * ∫ θ, Real.log (L θ) * (L θ ^ lam * π θ) ∂μ
      Z⁻¹ * ∫ θ, (Real.log (L θ) - meanLogL) ^ 2 * (L θ ^ lam * π θ) ∂μ := by rfl

/-- Nonnegativity of `temperedLogLikelihoodVar` whenever `0 ≤ Z_λ[1]`, `0 ≤ᵐ[μ] π`, and
`0 <ᵐ[μ] L`. -/
theorem temperedLogLikelihoodVar_nonneg {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) (hZ : 0 ≤ lambdaPartition μ L π lam 1)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_nn : ∀ᵐ θ ∂μ, 0 ≤ π θ) :
    0 ≤ temperedLogLikelihoodVar μ L π lam := by
  rw [temperedLogLikelihoodVar_def]
  refine mul_nonneg (inv_nonneg.mpr hZ) (integral_nonneg_of_ae ?_)
  refine (hL_pos.and hπ_nn).mono fun θ ⟨hLθ, hπθ⟩ ↦ ?_
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos hLθ lam).le hπθ)

/-- Derivative `dD_KL[p_λ, π] / dλ = λ Var_{p_λ}(ln L)` (line 255) under dominated convergence. -/
theorem hasDerivAt_temperedKL {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ)
    (hZ_pos : lambdaPartition μ L π lam 1 ≠ 0)
    (hZ_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (fun θ ↦ L θ ^ l * π θ) μ)
    (hZ_int : Integrable (fun θ ↦ L θ ^ lam * π θ) μ)
    (hZ'_meas : AEStronglyMeasurable (fun θ ↦ Real.log (L θ) * (L θ ^ lam * π θ)) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r, ‖Real.log (L θ) * (L θ ^ l * π θ)‖ ≤ bZ θ)
    (hM_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (fun θ ↦ Real.log (L θ) * (L θ ^ l * π θ)) μ)
    (hM_int : Integrable (fun θ ↦ Real.log (L θ) * (L θ ^ lam * π θ)) μ)
    (hM'_meas : AEStronglyMeasurable (fun θ ↦ Real.log (L θ) ^ 2 * (L θ ^ lam * π θ)) μ)
    {bM : Θ → ℝ} (hbM_int : Integrable bM μ)
    (hbM : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖Real.log (L θ) ^ 2 * (L θ ^ l * π θ)‖ ≤ bM θ) :
    HasDerivAt (temperedKL μ L π) (lam * temperedLogLikelihoodVar μ L π lam) lam := by
  have hball : Metric.ball lam r ∈ 𝓝 lam := Metric.ball_mem_nhds lam hr
  have hdiffZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      HasDerivAt (fun s ↦ L θ ^ s * π θ) (Real.log (L θ) * (L θ ^ l * π θ)) l := by
    refine hL_pos.mono fun θ hLθ l _ ↦ ?_
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.log (L θ) * s))
        (Real.exp (Real.log (L θ) * l) * Real.log (L θ)) l := by
      simpa using ((hasDerivAt_id l).const_mul (Real.log (L θ))).exp
    have hfun : (fun s : ℝ ↦ Real.exp (Real.log (L θ) * s)) = fun s : ℝ ↦ L θ ^ s := by
      ext s; rw [Real.rpow_def_of_pos hLθ]
    rw [hfun, ← Real.rpow_def_of_pos hLθ] at hexp
    convert hexp.mul_const (π θ) using 1; ring
  have hdiffM : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      HasDerivAt (fun s ↦ Real.log (L θ) * (L θ ^ s * π θ))
        (Real.log (L θ) ^ 2 * (L θ ^ l * π θ)) l := by
    refine hL_pos.mono fun θ hLθ l _ ↦ ?_
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.log (L θ) * s))
        (Real.exp (Real.log (L θ) * l) * Real.log (L θ)) l := by
      simpa using ((hasDerivAt_id l).const_mul (Real.log (L θ))).exp
    have hfun : (fun s : ℝ ↦ Real.exp (Real.log (L θ) * s)) = fun s : ℝ ↦ L θ ^ s := by
      ext s; rw [Real.rpow_def_of_pos hLθ]
    rw [hfun, ← Real.rpow_def_of_pos hLθ] at hexp
    convert (hexp.mul_const (π θ)).const_mul (Real.log (L θ)) using 1; ring
  obtain ⟨_, hZ_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hZ_meas hZ_int hZ'_meas hbZ hbZ_int hdiffZ
  obtain ⟨hM'_int, hM_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hM_meas hM_int hM'_meas hbM hbM_int hdiffM
  have hZ_congr : (fun l : ℝ ↦ ∫ θ, L θ ^ l * π θ ∂μ) =
      (fun l : ℝ ↦ lambdaPartition μ L π l 1) := by
    ext l; rw [lambdaPartition_def]; congr 1 with θ; simp
  rw [hZ_congr] at hZ_deriv
  set Z : ℝ → ℝ := fun l ↦ lambdaPartition μ L π l 1
  set M : ℝ → ℝ := fun l ↦ ∫ θ, Real.log (L θ) * (L θ ^ l * π θ) ∂μ
  have hKL_ev : temperedKL μ L π =ᶠ[𝓝 lam] fun l : ℝ ↦ (Z l)⁻¹ * (l * M l) - Real.log (Z l) := by
    refine Filter.Eventually.of_forall fun l ↦ ?_
    rw [temperedKL_def]
    congr 1
    have hlog : (∫ θ, L θ ^ l * π θ * Real.log (L θ ^ l) ∂μ) = l * M l := by
      have hae : (fun θ ↦ L θ ^ l * π θ * Real.log (L θ ^ l)) =ᵐ[μ]
          fun θ ↦ l * (Real.log (L θ) * (L θ ^ l * π θ)) := by
        refine hL_pos.mono fun θ hLθ ↦ ?_
        dsimp only; rw [Real.log_rpow hLθ]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hlog]
  have hprod := (((hZ_deriv.inv hZ_pos).mul ((hasDerivAt_id lam).mul hM_deriv)).sub
    (hZ_deriv.log hZ_pos)).congr_of_eventuallyEq hKL_ev
  have hvar_eq : temperedLogLikelihoodVar μ L π lam =
      (Z lam)⁻¹ * (∫ θ, Real.log (L θ) ^ 2 * (L θ ^ lam * π θ) ∂μ) -
        ((Z lam)⁻¹ * M lam) ^ 2 := by
    set m := (Z lam)⁻¹ * M lam
    have hsplit : (fun θ ↦ (Real.log (L θ) - m) ^ 2 * (L θ ^ lam * π θ)) =
        fun θ ↦ (Real.log (L θ) ^ 2 * (L θ ^ lam * π θ) -
            2 * m * (Real.log (L θ) * (L θ ^ lam * π θ))) +
          m ^ 2 * (L θ ^ lam * π θ) := by ext θ; ring
    have h12 : Integrable (fun θ ↦ Real.log (L θ) ^ 2 * (L θ ^ lam * π θ) -
        2 * m * (Real.log (L θ) * (L θ ^ lam * π θ))) μ :=
      hM'_int.sub (hM_int.const_mul (2 * m))
    have hZ_eq : (∫ θ, L θ ^ lam * π θ ∂μ) = Z lam := by
      dsimp only [Z]; rw [lambdaPartition_def]; congr 1 with θ; simp
    rw [temperedLogLikelihoodVar_def]
    dsimp only
    change (Z lam)⁻¹ * ∫ θ, (Real.log (L θ) - m) ^ 2 * (L θ ^ lam * π θ) ∂μ =
      (Z lam)⁻¹ * ∫ θ, Real.log (L θ) ^ 2 * (L θ ^ lam * π θ) ∂μ - m ^ 2
    rw [hsplit, integral_add h12 (hZ_int.const_mul (m ^ 2)),
      integral_sub hM'_int (hM_int.const_mul (2 * m)), integral_const_mul, integral_const_mul,
      hZ_eq]
    have hM_def : (∫ θ, Real.log (L θ) * (L θ ^ lam * π θ) ∂μ) = Z lam * m := by
      dsimp only [m, M]
      rw [← mul_assoc, mul_inv_cancel₀ hZ_pos, one_mul]
    rw [hM_def]
    set I2 := ∫ θ, Real.log (L θ) ^ 2 * (L θ ^ lam * π θ) ∂μ
    have hinner :
        I2 - 2 * m * (Z lam * m) + m ^ 2 * Z lam = I2 - Z lam * m ^ 2 := by ring
    rw [hinner, mul_sub, mul_left_comm (Z lam)⁻¹ (Z lam) (m ^ 2), ← mul_assoc,
      mul_inv_cancel₀ hZ_pos, one_mul]
  convert hprod using 1
  rw [hvar_eq]
  simp only [Pi.inv_apply, Pi.mul_apply, id_eq, M]
  field_simp [hZ_pos]
  ring

/-- `deriv`-form statement `dD_KL[p_λ, π] / dλ = λ Var_{p_λ}(ln L)`. -/
theorem deriv_temperedKL_eq {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ)
    (hZ_pos : lambdaPartition μ L π lam 1 ≠ 0)
    (hZ_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (fun θ ↦ L θ ^ l * π θ) μ)
    (hZ_int : Integrable (fun θ ↦ L θ ^ lam * π θ) μ)
    (hZ'_meas : AEStronglyMeasurable (fun θ ↦ Real.log (L θ) * (L θ ^ lam * π θ)) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r, ‖Real.log (L θ) * (L θ ^ l * π θ)‖ ≤ bZ θ)
    (hM_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (fun θ ↦ Real.log (L θ) * (L θ ^ l * π θ)) μ)
    (hM_int : Integrable (fun θ ↦ Real.log (L θ) * (L θ ^ lam * π θ)) μ)
    (hM'_meas : AEStronglyMeasurable (fun θ ↦ Real.log (L θ) ^ 2 * (L θ ^ lam * π θ)) μ)
    {bM : Θ → ℝ} (hbM_int : Integrable bM μ)
    (hbM : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖Real.log (L θ) ^ 2 * (L θ ^ l * π θ)‖ ≤ bM θ) :
    deriv (temperedKL μ L π) lam = lam * temperedLogLikelihoodVar μ L π lam :=
  (hasDerivAt_temperedKL μ L π lam hr hL_pos hZ_pos hZ_meas hZ_int hZ'_meas hbZ_int hbZ
    hM_meas hM_int hM'_meas hbM_int hbM).deriv

/-- For `0 ≤ λ` and nonnegative `π`, the relative entropy rate `dD_KL[p_λ, π] / dλ` is
nonnegative (line 255). -/
theorem deriv_temperedKL_nonneg {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) {r : ℝ} (hr : 0 < r)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_nn : ∀ᵐ θ ∂μ, 0 ≤ π θ)
    (hZ_pos : 0 < lambdaPartition μ L π lam 1)
    (hZ_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (fun θ ↦ L θ ^ l * π θ) μ)
    (hZ_int : Integrable (fun θ ↦ L θ ^ lam * π θ) μ)
    (hZ'_meas : AEStronglyMeasurable (fun θ ↦ Real.log (L θ) * (L θ ^ lam * π θ)) μ)
    {bZ : Θ → ℝ} (hbZ_int : Integrable bZ μ)
    (hbZ : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r, ‖Real.log (L θ) * (L θ ^ l * π θ)‖ ≤ bZ θ)
    (hM_meas : ∀ᶠ l in 𝓝 lam, AEStronglyMeasurable (fun θ ↦ Real.log (L θ) * (L θ ^ l * π θ)) μ)
    (hM_int : Integrable (fun θ ↦ Real.log (L θ) * (L θ ^ lam * π θ)) μ)
    (hM'_meas : AEStronglyMeasurable (fun θ ↦ Real.log (L θ) ^ 2 * (L θ ^ lam * π θ)) μ)
    {bM : Θ → ℝ} (hbM_int : Integrable bM μ)
    (hbM : ∀ᵐ θ ∂μ, ∀ l ∈ Metric.ball lam r,
      ‖Real.log (L θ) ^ 2 * (L θ ^ l * π θ)‖ ≤ bM θ) :
    0 ≤ deriv (temperedKL μ L π) lam := by
  rw [deriv_temperedKL_eq μ L π lam hr hL_pos hZ_pos.ne' hZ_meas hZ_int hZ'_meas hbZ_int hbZ
    hM_meas hM_int hM'_meas hbM_int hbM]
  exact mul_nonneg hlam
    (temperedLogLikelihoodVar_nonneg μ L π lam hZ_pos.le hL_pos hπ_nn)

/-! ### Jarzynski Free Energy Difference and Equilibrium Work Identity -/

/-- Tempered Gibbs free energy `G(T, λ) = -T ln Z_λ[T]`. -/
noncomputable def lambdaGibbsFreeEnergy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) : ℝ :=
  gibbsFreeEnergy (fun t ↦ lambdaPartition μ L π lam t) T

theorem lambdaGibbsFreeEnergy_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) :
    lambdaGibbsFreeEnergy μ L π lam T =
      gibbsFreeEnergy (fun t ↦ lambdaPartition μ L π lam t) T := by rfl

/-- Jarzynski free energy difference `ΔG(T, λ) = G(T, λ) - G(T, 0)` (Eq. (20)). -/
noncomputable def jarzynskiFreeEnergyDiff {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π : Θ → ℝ) (lam T : ℝ) : ℝ :=
  lambdaGibbsFreeEnergy μ L π lam T - lambdaGibbsFreeEnergy μ L π 0 T

theorem jarzynskiFreeEnergyDiff_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ) :
    jarzynskiFreeEnergyDiff μ L π lam T =
      lambdaGibbsFreeEnergy μ L π lam T - lambdaGibbsFreeEnergy μ L π 0 T := by rfl

/-- Logarithmic ratio form `ΔG(T, λ) = T ln ((∫ π^(1 / T) dμ) / (∫ (L^λ π)^(1 / T) dμ))`
(Eq. (20)). -/
theorem jarzynskiFreeEnergyDiff_eq_log_div {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π : Θ → ℝ) (lam T : ℝ)
    (hZ0 : 0 < lambdaPartition μ L π 0 T) (hZlam : 0 < lambdaPartition μ L π lam T) :
    jarzynskiFreeEnergyDiff μ L π lam T =
      T * Real.log ((∫ θ, (π θ) ^ (1 / T) ∂μ) /
        (∫ θ, (L θ ^ lam * π θ) ^ (1 / T) ∂μ)) := by
  rw [jarzynskiFreeEnergyDiff_def, lambdaGibbsFreeEnergy_def, lambdaGibbsFreeEnergy_def,
    gibbsFreeEnergy_apply, gibbsFreeEnergy_apply,
    ← lambdaPartition_zero μ L π T, ← lambdaPartition_def,
    Real.log_div hZ0.ne' hZlam.ne']; ring

/-- Global Jarzynski equality `⟨exp(-W / T)⟩_0 = exp(-ΔG(T, λ) / T)` when `W = -λ ln L`
(Eq. (19)). -/
theorem jarzynski_exp_work_eq_exp_neg_freeEnergyDiff {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π W : Θ → ℝ) (lam T : ℝ) (hT : T ≠ 0)
    (hZ0 : 0 < lambdaPartition μ L π 0 T) (hZlam : 0 < lambdaPartition μ L π lam T)
    (hW : ∀ᵐ θ ∂μ, W θ = -lam * Real.log (L θ)) (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) :
    (lambdaPartition μ L π 0 T)⁻¹ * ∫ θ, (π θ * Real.exp (-W θ)) ^ (1 / T) ∂μ =
      Real.exp (-jarzynskiFreeEnergyDiff μ L π lam T / T) := by
  have hae : (fun θ ↦ (π θ * Real.exp (-W θ)) ^ (1 / T)) =ᵐ[μ]
      fun θ ↦ (L θ ^ lam * π θ) ^ (1 / T) := by
    refine (hW.and hL_pos).mono fun θ ⟨hWθ, hLθ⟩ ↦ ?_
    dsimp only; rw [hWθ, neg_mul, neg_neg, mul_comm lam, Real.exp_mul, Real.exp_log hLθ, mul_comm]
  rw [integral_congr_ae hae, ← lambdaPartition_def,
    jarzynskiFreeEnergyDiff_eq_log_div μ L π lam T hZ0 hZlam,
    ← lambdaPartition_zero μ L π T, ← lambdaPartition_def]
  have harg : -(T * Real.log (lambdaPartition μ L π 0 T / lambdaPartition μ L π lam T)) / T =
      Real.log (lambdaPartition μ L π lam T / lambdaPartition μ L π 0 T) := by
    have hdiv : -(T * Real.log (lambdaPartition μ L π 0 T / lambdaPartition μ L π lam T)) / T =
        -Real.log (lambdaPartition μ L π 0 T / lambdaPartition μ L π lam T) := by field_simp
    rw [hdiv, ← Real.log_inv, inv_div]
  rw [harg, Real.exp_log (div_pos hZlam hZ0), div_eq_inv_mul]

/-- Forward localized Jarzynski work equality on every measurable domain `K` (Eq. (21)). -/
theorem jarzynski_localized_work_eq_of_ae {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L π W : Θ → ℝ) (lam T : ℝ)
    (hW : ∀ᵐ θ ∂μ, Real.exp (-W θ) = L θ ^ lam) {K : Set Θ} (hK : MeasurableSet K) :
    (∫ θ in K, (π θ * Real.exp (-W θ)) ^ (1 / T) ∂μ) / (∫ θ in K, (π θ) ^ (1 / T) ∂μ) =
      (∫ θ in K, (L θ ^ lam * π θ) ^ (1 / T) ∂μ) / (∫ θ in K, (π θ) ^ (1 / T) ∂μ) := by
  congr 1; exact setIntegral_congr_ae hK (hW.mono fun θ hWθ _ ↦ by rw [hWθ, mul_comm])

/-- Converse a.e. identification `exp(-W) = L^λ` and `W = -λ ln L` from localized equality
(Eqs. (21)–(22)). -/
theorem jarzynski_work_ae_eq_of_forall_setIntegral_eq {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (L π W : Θ → ℝ) (lam T : ℝ) (hT : T ≠ 0)
    (hL_pos : ∀ᵐ θ ∂μ, 0 < L θ) (hπ_pos : ∀ᵐ θ ∂μ, 0 < π θ)
    (hπT_int : Integrable (fun θ ↦ (π θ) ^ (1 / T)) μ)
    (hf_int : Integrable (fun θ ↦ (π θ * Real.exp (-W θ)) ^ (1 / T)) μ)
    (hg_int : Integrable (fun θ ↦ (L θ ^ lam * π θ) ^ (1 / T)) μ)
    (hloc : ∀ K : Set Θ, MeasurableSet K → μ K < ∞ →
      ∫ θ in K, (π θ) ^ (1 / T) ∂μ ≠ 0 →
      (∫ θ in K, (π θ * Real.exp (-W θ)) ^ (1 / T) ∂μ) / (∫ θ in K, (π θ) ^ (1 / T) ∂μ) =
        (∫ θ in K, (L θ ^ lam * π θ) ^ (1 / T) ∂μ) / (∫ θ in K, (π θ) ^ (1 / T) ∂μ)) :
    (∀ᵐ θ ∂μ, Real.exp (-W θ) = L θ ^ lam) ∧
      (∀ᵐ θ ∂μ, W θ = -lam * Real.log (L θ)) := by
  have hset_eq : ∀ K : Set Θ, MeasurableSet K → μ K < ∞ →
      ∫ θ in K, (π θ * Real.exp (-W θ)) ^ (1 / T) ∂μ =
        ∫ θ in K, (L θ ^ lam * π θ) ^ (1 / T) ∂μ := by
    intro K hK hKfin
    by_cases hdenom : ∫ θ in K, (π θ) ^ (1 / T) ∂μ = 0
    · have hμK : μ K = 0 := by
        have hpos_ae : ∀ᵐ θ ∂μ.restrict K, 0 < (π θ) ^ (1 / T) :=
          ae_restrict_of_ae (hπ_pos.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
        rw [integral_eq_zero_iff_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le)
          hπT_int.integrableOn] at hdenom
        have hzero : μ.restrict K {θ | ¬False} = 0 :=
          ae_iff.mp ((hpos_ae.and hdenom).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2)
        simpa [Measure.restrict_apply MeasurableSet.univ] using hzero
      simp [Measure.restrict_eq_zero.mpr hμK]
    · exact div_left_inj₀ hdenom |>.mp (hloc K hK hKfin hdenom)
  have hae_pow := Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf_int hg_int hset_eq
  have hexp_eq : ∀ᵐ θ ∂μ, Real.exp (-W θ) = L θ ^ lam := by
    refine (hae_pow.and (hL_pos.and hπ_pos)).mono fun θ ⟨hpow, hLθ, hπθ⟩ ↦ ?_
    dsimp only at hpow
    have hTpow : ((π θ * Real.exp (-W θ)) ^ (1 / T)) ^ T = ((L θ ^ lam * π θ) ^ (1 / T)) ^ T :=
      congrArg (fun x : ℝ ↦ x ^ T) hpow
    rw [← Real.rpow_mul (mul_pos hπθ (Real.exp_pos _)).le,
      ← Real.rpow_mul (mul_pos (Real.rpow_pos_of_pos hLθ lam) hπθ).le,
      one_div_mul_cancel hT, Real.rpow_one, Real.rpow_one] at hTpow
    exact mul_left_cancel₀ hπθ.ne' (by linarith)
  have hW_eq : ∀ᵐ θ ∂μ, W θ = -lam * Real.log (L θ) := by
    refine (hexp_eq.and hL_pos).mono fun θ ⟨hexpθ, hLθ⟩ ↦ ?_
    have hlog := congrArg Real.log hexpθ
    rw [Real.log_exp, Real.log_rpow hLθ] at hlog; linarith
  exact ⟨hexp_eq, hW_eq⟩

/-- When the likelihood has the exponential form `L(θ) = exp(-χ²(θ) / 2)`, the Jarzynski work
satisfies `W(θ) = λ χ²(θ) / 2` almost everywhere (Eq. (22)). -/
theorem jarzynski_work_eq_chiSq_half {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (L chiSq W : Θ → ℝ) (lam : ℝ)
    (hL : ∀ θ, L θ = Real.exp (-(chiSq θ / 2)))
    (hW : ∀ᵐ θ ∂μ, W θ = -lam * Real.log (L θ)) :
    ∀ᵐ θ ∂μ, W θ = lam * (chiSq θ / 2) := by
  refine hW.mono fun θ hWθ ↦ ?_
  rw [hWθ, hL θ, Real.log_exp]
  ring

end

end Papers.arxiv_2411_13625
