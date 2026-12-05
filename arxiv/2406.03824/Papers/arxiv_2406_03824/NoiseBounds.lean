module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hsueh Fang, Chia-Yen Lee,
   "Predictability Analysis of Regression Problems via Conditional Entropy Estimations",
   arXiv:2406.03824 (v1), https://arxiv.org/abs/2406.03824v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03824.Defs
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Noise Distribution Entropy, MSE/MAE Bounds, and Synthetic Task Invariance

Formalizes Section 2.1 (`table:relationship`, `CondEntropy.tex:110-130`) and Section 4.2
(`table:simfunc`, `table:relationship_parameters`, `CondEntropy.tex:399-441`) of Fang and Lee
(2024) on top of canonical upstream distributions (`TauCeti.Probability.uniformMeasure`,
`TauCeti.Probability.laplaceMeasure`, and `ProbabilityTheory.gaussianReal`), under standard Lean
axioms.

## Main definitions

- `Papers.arxiv_2406_03824.simTaskLinear`,
  `Papers.arxiv_2406_03824.simTaskNonlinear`,
  `Papers.arxiv_2406_03824.simTaskInteraction`,
  `Papers.arxiv_2406_03824.simTaskMultivariate`: the four synthetic regression functions in
  Table 2 (`CondEntropy.tex:406-409`).

## Main results

- **Uniform $\mathcal{U}(w, \Delta)$ (`TauCeti.Probability.uniformMeasure`)**:
  `mse_uniformMeasure` ($\Delta^2 / 12$), `mad_uniformMeasure` ($\Delta / 4$),
  `diffEntropy_uniformMeasure` ($\log \Delta$), `uniform_mse_eq_exp_entropy`, and
  `uniform_mae_eq_exp_entropy` (with repaired exponent $e^H$).
- **Laplacian $\mathcal{L}(w, \lambda)$ (`TauCeti.Probability.laplaceMeasure w lam`)**:
  `mad_laplaceMeasure` ($\lambda$), `mse_laplaceMeasure` ($2\lambda^2$),
  `diffEntropy_laplaceMeasure` ($\log(2e\lambda)$), `laplace_mse_eq_exp_entropy`, and
  `laplace_mae_eq_exp_entropy`.
- **Gaussian $\mathcal{N}(w, \sigma)$ (`ProbabilityTheory.gaussianReal w ⟨σ ^ 2, _⟩`)**:
  `mad_gaussianReal` ($\sigma\sqrt{2/\pi}$), `mse_gaussianReal` ($\sigma^2$),
  `diffEntropy_gaussianReal_std` ($\frac{1}{2}\log(2\pi e\sigma^2)$),
  `gaussian_mse_eq_exp_entropy`, `gaussian_mae_eq_exp_entropy`, and the universal
  Gaussian-extremality MSE lower bound `popMSE_ge_gaussian_entropy_bound`.
- **Ordering of the noise constants (`CondEntropy.tex:129`)**:
  `gaussian_mse_const_lt_laplace`, `laplace_mse_const_lt_uniform`,
  `laplace_mae_const_lt_gaussian`, `gaussian_mae_const_lt_uniform`.
- **Additive noise conditional entropy invariance (`CondEntropy.tex:110, 406-409`)**:
  `diffEntropy_additive_noise_eq`, `popMSE_additive_noise_eq`, `popMAE_additive_noise_eq`, and
  `diffEntropy_simTasks_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_03824

/-! ### Definitions: Table 2 Synthetic Regression Tasks -/

/-- Linear synthetic regression task $f(x) = x_1$ (`CondEntropy.tex:406`, Table 2). -/
noncomputable def simTaskLinear (x : Fin 4 → ℝ) : ℝ := x 0

/-- Definitional unfolding of `simTaskLinear`. -/
@[simp] theorem simTaskLinear_def (x : Fin 4 → ℝ) : simTaskLinear x = x 0 := rfl

/-- Nonlinear synthetic regression task $f(x) = 50 \sin(\pi x_1 / 50)$
(`CondEntropy.tex:407`, Table 2). -/
noncomputable def simTaskNonlinear (x : Fin 4 → ℝ) : ℝ :=
  50 * Real.sin (Real.pi * x 0 / 50)

/-- Definitional unfolding of `simTaskNonlinear`. -/
@[simp] theorem simTaskNonlinear_def (x : Fin 4 → ℝ) :
    simTaskNonlinear x = 50 * Real.sin (Real.pi * x 0 / 50) := rfl

/-- Interaction synthetic regression task $f(x) = x_1 \sin(\pi x_2 / 50)$
(`CondEntropy.tex:408`, Table 2). -/
noncomputable def simTaskInteraction (x : Fin 4 → ℝ) : ℝ :=
  x 0 * Real.sin (Real.pi * x 1 / 50)

/-- Definitional unfolding of `simTaskInteraction`. -/
@[simp] theorem simTaskInteraction_def (x : Fin 4 → ℝ) :
    simTaskInteraction x = x 0 * Real.sin (Real.pi * x 1 / 50) := rfl

/-- Multivariate synthetic regression task $f(x) = x_1 \sin(\pi x_2 / 50) + x_3$
(`CondEntropy.tex:409`, Table 2). -/
noncomputable def simTaskMultivariate (x : Fin 4 → ℝ) : ℝ :=
  x 0 * Real.sin (Real.pi * x 1 / 50) + x 2

/-- Definitional unfolding of `simTaskMultivariate`. -/
@[simp] theorem simTaskMultivariate_def (x : Fin 4 → ℝ) :
    simTaskMultivariate x = x 0 * Real.sin (Real.pi * x 1 / 50) + x 2 := rfl

end Papers.arxiv_2406_03824

end

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_03824

/-! ### Section 2.1 & 4.2: Uniform Distribution $\mathcal{U}(w, \Delta)$ via `TauCeti` -/

/-- The mean squared deviation $\mathbb{E}[(X - w)^2]$ of centered Uniform noise
`TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2)` is $\Delta^2 / 12$
(`CondEntropy.tex:119`). -/
theorem mse_uniformMeasure {w Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x, (x - w) ^ 2 ∂TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2) =
      Δ ^ 2 / 12 := by
  have hab : w - Δ / 2 < w + Δ / 2 := by linarith
  have hdiff : w + Δ / 2 - (w - Δ / 2) = Δ := by ring
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul, hdiff,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) w]
  have ha : w - Δ / 2 - w = -Δ / 2 := by ring
  have hb : w + Δ / 2 - w = Δ / 2 := by ring
  rw [ha, hb, integral_pow]
  have hval : ((Δ / 2) ^ (2 + 1) - (-Δ / 2) ^ (2 + 1)) / ((2 : ℕ) + 1) = Δ ^ 3 / 12 := by
    norm_num
    ring
  rw [hval]
  field_simp [hΔ.ne']

/-- The mean absolute deviation $\mathbb{E}[|X - w|]$ of centered Uniform noise
`TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2)` is $\Delta / 4$
(`CondEntropy.tex:119`). -/
theorem mad_uniformMeasure {w Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x, |x - w| ∂TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2) = Δ / 4 := by
  have hab : w - Δ / 2 < w + Δ / 2 := by linarith
  have hdiff : w + Δ / 2 - (w - Δ / 2) = Δ := by ring
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul, hdiff,
    intervalIntegral.integral_comp_sub_right (fun u ↦ |u|) w]
  have ha : w - Δ / 2 - w = -Δ / 2 := by ring
  have hb : w + Δ / 2 - w = Δ / 2 := by ring
  rw [ha, hb, ← intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable continuous_abs _ _)
    (Continuous.intervalIntegrable continuous_abs _ _)]
  · have hleft : ∫ u in (-Δ / 2)..(0 : ℝ), |u| = Δ ^ 2 / 8 := by
      have hcongr : ∫ u in (-Δ / 2)..(0 : ℝ), |u| = ∫ u in (-Δ / 2)..(0 : ℝ), -u := by
        refine intervalIntegral.integral_congr_ae (ae_of_all volume fun u hu ↦ ?_)
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact abs_of_nonpos hu.2
      rw [hcongr, intervalIntegral.integral_neg, integral_id]
      ring
    have hright : ∫ u in (0 : ℝ)..(Δ / 2), |u| = Δ ^ 2 / 8 := by
      have hcongr : ∫ u in (0 : ℝ)..(Δ / 2), |u| = ∫ u in (0 : ℝ)..(Δ / 2), u := by
        refine intervalIntegral.integral_congr_ae (ae_of_all volume fun u hu ↦ ?_)
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact abs_of_nonneg hu.1.le
      rw [hcongr, integral_id]
      ring
    rw [hleft, hright]
    field_simp [hΔ.ne']
    norm_num

/-- The differential entropy of `TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2)` is
$H = \log \Delta$ for $\Delta > 0$ (repaired from Table 3's $\ln(12\Delta)$ formula,
`CondEntropy.tex:433`). -/
theorem diffEntropy_uniformMeasure {w Δ : ℝ} (hΔ : 0 < Δ) :
    InformationTheory.diffEntropy
        (TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2)) =
      (Real.log Δ : EReal) := by
  let p := TauCeti.Probability.uniformPDFReal (w - Δ / 2) (w + Δ / 2)
  have hdiff : w + Δ / 2 - (w - Δ / 2) = Δ := by ring
  have h_eq : (fun x ↦ p x * Real.log (p x)) =
      Set.indicator (Set.Ioc (w - Δ / 2) (w + Δ / 2)) fun _ ↦ -(Δ⁻¹ * Real.log Δ) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (w - Δ / 2) (w + Δ / 2)
    · have hpx : p x = Δ⁻¹ := by
        simpa [p, hdiff] using TauCeti.Probability.uniformPDFReal_of_mem hx
      simp [hpx, hx, Real.log_inv]
    · have hpx : p x = 0 := TauCeti.Probability.uniformPDFReal_of_notMem hx
      simp [hpx, hx]
  have hp_nonneg : 0 ≤ᵐ[volume] p := ae_of_all volume fun x ↦ by
    dsimp only [Pi.zero_apply]
    by_cases hx : x ∈ Set.Ioc (w - Δ / 2) (w + Δ / 2)
    · have hpx : p x = Δ⁻¹ := by
        simpa [p, hdiff] using TauCeti.Probability.uniformPDFReal_of_mem hx
      rw [hpx]
      exact inv_nonneg.mpr hΔ.le
    · have hpx : p x = 0 := TauCeti.Probability.uniformPDFReal_of_notMem hx
      rw [hpx]
  have hint : Integrable (fun x ↦ p x * Real.log (p x)) := by
    rw [h_eq, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hwd : TauCeti.Probability.uniformMeasure (w - Δ / 2) (w + Δ / 2) =
      InformationTheory.weightedMeasure volume p := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity, InformationTheory.weightedMeasure_def]
    refine withDensity_congr_ae (ae_of_all volume fun x ↦ ?_)
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  rw [InformationTheory.diffEntropy_def, hwd,
    InformationTheory.relDiffEntropy_withDensity_eq_densityDiffEntropy
      (TauCeti.Probability.measurable_uniformPDFReal (a := w - Δ / 2) (b := w + Δ / 2)).aemeasurable
      hp_nonneg hint,
    InformationTheory.densityDiffEntropy_def, h_eq, integral_indicator measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), hdiff]
  congr 1
  calc -(Δ * -(Δ⁻¹ * Real.log Δ)) = (Δ * Δ⁻¹) * Real.log Δ := by ring
    _ = Real.log Δ := by rw [mul_inv_cancel₀ hΔ.ne', one_mul]

/-- Uniform MSE identity $\Delta^2 / 12 = \frac{1}{12} e^{2H}$ for $H = \log \Delta$
(`CondEntropy.tex:119`). -/
theorem uniform_mse_eq_exp_entropy {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ ^ 2 / 12 = (1 / 12 : ℝ) * Real.exp (2 * Real.log Δ) := by
  have htwo : 2 * Real.log Δ = (2 : ℕ) * Real.log Δ := by norm_num
  rw [htwo, Real.exp_nat_mul, Real.exp_log hΔ]
  ring

/-- Uniform MAE identity $\Delta / 4 = \frac{1}{4} e^{H}$ for $H = \log \Delta$ (with repaired
exponent $e^H$ vs Table 1's $e^{2H}$, `CondEntropy.tex:119`). -/
theorem uniform_mae_eq_exp_entropy {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ / 4 = (1 / 4 : ℝ) * Real.exp (Real.log Δ) := by
  rw [Real.exp_log hΔ]
  ring

/-! ### Section 2.1 & 4.2: Laplacian Distribution $\mathcal{L}(w, \lambda)$ -/

/-- The mean absolute deviation $\mathbb{E}[|X - w|]$ of $\mathcal{L}(w, \lambda)$ is $\lambda$
(`CondEntropy.tex:121`). -/
theorem mad_laplaceMeasure {w lam : ℝ} (hlam : 0 < lam) :
    ∫ x, |x - w| ∂TauCeti.Probability.laplaceMeasure w lam = lam := by
  simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hlam w 1

/-- The mean squared deviation $\mathbb{E}[(X - w)^2]$ of $\mathcal{L}(w, \lambda)$ is
$2\lambda^2$ (`CondEntropy.tex:121`). -/
theorem mse_laplaceMeasure {w lam : ℝ} (hlam : 0 < lam) :
    ∫ x, (x - w) ^ 2 ∂TauCeti.Probability.laplaceMeasure w lam = 2 * lam ^ 2 := by
  have hsq : (fun x : ℝ ↦ (x - w) ^ 2) = fun x ↦ |x - w| ^ (2 : ℕ) := by
    ext x
    exact (sq_abs (x - w)).symm
  rw [hsq]
  simpa [Nat.factorial_two] using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hlam w 2

/-- The differential entropy of $\mathcal{L}(w, \lambda)$ is $H = \log(2e\lambda)$ for
$\lambda > 0$ (`CondEntropy.tex:435`, Table 3). -/
theorem diffEntropy_laplaceMeasure {w lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.diffEntropy (TauCeti.Probability.laplaceMeasure w lam) =
      (Real.log (2 * Real.exp 1 * lam) : EReal) := by
  have h_ac : TauCeti.Probability.laplaceMeasure w lam ≪ volume := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have h_log : ∀ x : ℝ, Real.log (TauCeti.Probability.laplacePDFReal w lam x) =
      -(Real.log (2 * lam) + |x - w| / lam) := by
    intro x
    rw [TauCeti.Probability.laplacePDFReal_of_pos hlam,
      Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp]
    ring
  have h_pointwise : ∀ x : ℝ,
      TauCeti.Probability.laplacePDFReal w lam x *
          Real.log (TauCeti.Probability.laplacePDFReal w lam x) =
        -(Real.log (2 * lam) * TauCeti.Probability.laplacePDFReal w lam x +
          lam⁻¹ * (TauCeti.Probability.laplacePDFReal w lam x * |x - w|)) := by
    intro x
    rw [h_log x]
    ring
  have hint1 :
      Integrable (fun x ↦ Real.log (2 * lam) * TauCeti.Probability.laplacePDFReal w lam x) :=
    (TauCeti.Probability.integrable_laplacePDFReal w).const_mul _
  have hint_abs_vol :
      Integrable (fun x ↦ TauCeti.Probability.laplacePDFReal w lam x * |x - w|) := by
    have h1 := (TauCeti.Probability.integrable_laplaceMeasure_iff w lam).mp
      (TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure w 1)
    simpa [smul_eq_mul, pow_one] using h1
  have hint2 : Integrable
      (fun x ↦ lam⁻¹ * (TauCeti.Probability.laplacePDFReal w lam x * |x - w|)) :=
    hint_abs_vol.const_mul _
  have hint_prod : Integrable (fun x ↦
      TauCeti.Probability.laplacePDFReal w lam x *
        Real.log (TauCeti.Probability.laplacePDFReal w lam x)) := by
    have heq : (fun x ↦ TauCeti.Probability.laplacePDFReal w lam x *
        Real.log (TauCeti.Probability.laplacePDFReal w lam x)) =
        fun x ↦ -(Real.log (2 * lam) * TauCeti.Probability.laplacePDFReal w lam x +
          lam⁻¹ * (TauCeti.Probability.laplacePDFReal w lam x * |x - w|)) :=
      funext h_pointwise
    rw [heq]
    exact (hint1.add hint2).neg
  have hae : (fun x ↦ ((TauCeti.Probability.laplaceMeasure w lam).rnDeriv volume x).toReal *
      Real.log ((TauCeti.Probability.laplaceMeasure w lam).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x ↦ TauCeti.Probability.laplacePDFReal w lam x *
        Real.log (TauCeti.Probability.laplacePDFReal w lam x) :=
    (TauCeti.Probability.rnDeriv_laplaceMeasure w lam).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, TauCeti.Probability.toReal_laplacePDF]
  rw [InformationTheory.diffEntropy_def,
    InformationTheory.relDiffEntropy_of_integrable h_ac (hint_prod.congr hae.symm),
    integral_congr_ae hae]
  have hint_eq : ∫ x, TauCeti.Probability.laplacePDFReal w lam x *
      Real.log (TauCeti.Probability.laplacePDFReal w lam x) =
      -(Real.log (2 * lam) + 1) := by
    have heq : (fun x ↦ TauCeti.Probability.laplacePDFReal w lam x *
        Real.log (TauCeti.Probability.laplacePDFReal w lam x)) =
        fun x ↦ -(Real.log (2 * lam) * TauCeti.Probability.laplacePDFReal w lam x +
          lam⁻¹ * (TauCeti.Probability.laplacePDFReal w lam x * |x - w|)) :=
      funext h_pointwise
    have hmad_vol : ∫ x, TauCeti.Probability.laplacePDFReal w lam x * |x - w| = lam := by
      have h := TauCeti.Probability.integral_laplaceMeasure_eq w lam (fun x ↦ |x - w|)
      simp only [smul_eq_mul] at h
      rw [← h, mad_laplaceMeasure hlam]
    rw [heq, integral_neg, integral_add hint1 hint2, integral_const_mul,
      TauCeti.Probability.integral_laplacePDFReal hlam w, integral_const_mul, hmad_vol,
      mul_one, inv_mul_cancel₀ hlam.ne']
  rw [hint_eq]
  congr 1
  have hlog_prod : Real.log (2 * Real.exp 1 * lam) = Real.log (2 * lam) + 1 := by
    have hrew : 2 * Real.exp 1 * lam = (2 * lam) * Real.exp 1 := by ring
    rw [hrew, Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
  linarith

/-- Laplacian MSE identity $2\lambda^2 = \frac{1}{2e^2} e^{2H}$ for $H = \log(2e\lambda)$
(`CondEntropy.tex:121`). -/
theorem laplace_mse_eq_exp_entropy {lam : ℝ} (hlam : 0 < lam) :
    2 * lam ^ 2 = (1 / (2 * Real.exp 1 ^ 2)) * Real.exp (2 * Real.log (2 * Real.exp 1 * lam)) := by
  have htwo : 2 * Real.log (2 * Real.exp 1 * lam) = (2 : ℕ) * Real.log (2 * Real.exp 1 * lam) := by
    norm_num
  rw [htwo, Real.exp_nat_mul, Real.exp_log (by positivity)]
  field_simp [Real.exp_ne_zero 1]

/-- Laplacian MAE identity $\lambda = \frac{1}{2e} e^{H}$ for $H = \log(2e\lambda)$ (with repaired
exponent $e^H$ vs Table 1's $e^{2H}$, `CondEntropy.tex:121`). -/
theorem laplace_mae_eq_exp_entropy {lam : ℝ} (hlam : 0 < lam) :
    lam = (1 / (2 * Real.exp 1)) * Real.exp (Real.log (2 * Real.exp 1 * lam)) := by
  rw [Real.exp_log (by positivity)]
  field_simp [Real.exp_ne_zero 1]

/-! ### Section 2.1 & 4.2: Gaussian Distribution $\mathcal{N}(w, \sigma)$ and Extremality -/

/-- The mean absolute deviation $\mathbb{E}[|X - w|]$ of $\mathcal{N}(w, \sigma)$ is
$\sigma\sqrt{2/\pi}$ for $\sigma > 0$ (`CondEntropy.tex:123`). -/
theorem mad_gaussianReal {w σ : ℝ} (hσ : 0 < σ) :
    ∫ x, |x - w| ∂ProbabilityTheory.gaussianReal w ⟨σ ^ 2, sq_nonneg σ⟩ =
      σ * Real.sqrt (2 / Real.pi) := by
  have h := TauCeti.Probability.integral_abs_sub_pow_gaussianReal w ⟨σ ^ 2, sq_nonneg σ⟩ 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h]
  have hgam : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [hgam, Real.Gamma_one, mul_one, ← Real.sqrt_eq_rpow]
  change Real.sqrt (2 * σ ^ 2) / Real.sqrt Real.pi = σ * Real.sqrt (2 / Real.pi)
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le, Real.sqrt_div zero_le_two]
  ring

/-- The mean squared deviation $\mathbb{E}[(X - w)^2]$ of $\mathcal{N}(w, \sigma)$ is $\sigma^2$
(`CondEntropy.tex:123`). -/
theorem mse_gaussianReal (w σ : ℝ) :
    ∫ x, (x - w) ^ 2 ∂ProbabilityTheory.gaussianReal w ⟨σ ^ 2, sq_nonneg σ⟩ = σ ^ 2 := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal w ⟨σ ^ 2, sq_nonneg σ⟩ 1
  simp only [mul_one, pow_one, Nat.reduceSub, Nat.doubleFactorial, Nat.cast_one] at h
  exact h

/-- The differential entropy of $\mathcal{N}(w, \sigma)$ is
$H = \frac{1}{2} \log(2\pi e\sigma^2)$ for $\sigma > 0$ (`CondEntropy.tex:437`, Table 3). -/
theorem diffEntropy_gaussianReal_std {w σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal w ⟨σ ^ 2, sq_nonneg σ⟩) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) : ℝ) : EReal) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  exact InformationTheory.diffEntropy_gaussianReal w hv

/-- Gaussian MSE identity $\sigma^2 = \frac{1}{2\pi e} e^{2H}$ for
$H = \frac{1}{2}\log(2\pi e\sigma^2)$ (`CondEntropy.tex:123`). -/
theorem gaussian_mse_eq_exp_entropy {σ : ℝ} (hσ : 0 < σ) :
    σ ^ 2 = (1 / (2 * Real.pi * Real.exp 1)) *
      Real.exp (2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2))) := by
  have htwo : 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)) =
      Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by ring
  rw [htwo, Real.exp_log (by positivity)]
  field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1]

/-- Gaussian MAE identity $\sigma\sqrt{2/\pi} = \frac{1}{\pi\sqrt{e}} e^{H}$ for
$H = \frac{1}{2}\log(2\pi e\sigma^2)$ (with repaired exponent $e^H$ vs Table 1's $e^{2H}$,
`CondEntropy.tex:123`). -/
theorem gaussian_mae_eq_exp_entropy {σ : ℝ} (hσ : 0 < σ) :
    σ * Real.sqrt (2 / Real.pi) = (1 / (Real.pi * Real.sqrt (Real.exp 1))) *
      Real.exp (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by
  have hpos_lhs : 0 ≤ σ * Real.sqrt (2 / Real.pi) := by positivity
  have hpos_rhs : 0 ≤ (1 / (Real.pi * Real.sqrt (Real.exp 1))) *
      Real.exp (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)) := by positivity
  refine (sq_eq_sq₀ hpos_lhs hpos_rhs).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (Real.exp_pos 1).le, ← Real.exp_nat_mul]
  have htwo : (2 : ℕ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)) =
      Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
    push_cast
    ring
  rw [htwo, Real.exp_log (by positivity)]
  field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1]

/-- Universal Gaussian-extremality lower bound on population MSE: for any zero-mean
square-integrable noise distribution $P_\epsilon$ with finite differential entropy and any
predictor offset $c \in \mathbb{R}$,
$\frac{1}{2\pi e} e^{2 H(P_\epsilon)} \le \mathbb{E}[(\epsilon - c)^2]$
(`CondEntropy.tex:123,129`). -/
theorem popMSE_ge_gaussian_entropy_bound {P_eps : Measure ℝ} [IsProbabilityMeasure P_eps]
    (h2 : MemLp id 2 P_eps) (hmean : ∫ x, x ∂P_eps = 0)
    (hbot : InformationTheory.diffEntropy P_eps ≠ ⊥) (c : ℝ) :
    Real.exp (2 * (InformationTheory.diffEntropy P_eps).toReal) / (2 * Real.pi * Real.exp 1) ≤
      ∫ x, (x - c) ^ 2 ∂P_eps := by
  have hvar_pos : 0 < ProbabilityTheory.variance id P_eps := by
    rcases (ProbabilityTheory.variance_nonneg id P_eps).eq_or_lt with h0 | hpos
    · exfalso
      exact hbot (InformationTheory.diffEntropy_of_variance_id_eq_zero h2 h0.symm)
    · exact hpos
  have hent_le : InformationTheory.diffEntropy P_eps ≤
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ProbabilityTheory.variance id P_eps) : ℝ) :
        EReal) :=
    InformationTheory.diffEntropy_le_of_variance_le h2 hvar_pos le_rfl
  have hreal_le : (InformationTheory.diffEntropy P_eps).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ProbabilityTheory.variance id P_eps) := by
    have h := EReal.toReal_le_toReal hent_le hbot (EReal.coe_ne_top _)
    simpa only [EReal.toReal_coe] using h
  have hexp_le : Real.exp (2 * (InformationTheory.diffEntropy P_eps).toReal) ≤
      2 * Real.pi * Real.exp 1 * ProbabilityTheory.variance id P_eps := by
    calc Real.exp (2 * (InformationTheory.diffEntropy P_eps).toReal)
        ≤ Real.exp (Real.log (2 * Real.pi * Real.exp 1 * ProbabilityTheory.variance id P_eps)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 * Real.pi * Real.exp 1 * ProbabilityTheory.variance id P_eps :=
          Real.exp_log (by positivity)
  have hdiv_le : Real.exp (2 * (InformationTheory.diffEntropy P_eps).toReal) /
      (2 * Real.pi * Real.exp 1) ≤ ProbabilityTheory.variance id P_eps :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hvar_eq : ProbabilityTheory.variance id P_eps = ∫ x, x ^ 2 ∂P_eps := by
    rw [ProbabilityTheory.variance_eq_integral h2.aemeasurable]
    simp only [id_eq]
    rw [hmean]
    simp
  have hint_id : Integrable (fun x : ℝ ↦ x) P_eps := h2.integrable one_le_two
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) P_eps := h2.integrable_sq
  have hint_sub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * c * x) P_eps :=
    hint_sq.sub (hint_id.const_mul (2 * c))
  have hshift : ∫ x, (x - c) ^ 2 ∂P_eps = ProbabilityTheory.variance id P_eps + c ^ 2 := by
    have heq : (fun x : ℝ ↦ (x - c) ^ 2) = fun x ↦ (x ^ 2 - 2 * c * x) + c ^ 2 := by
      ext x
      ring
    rw [heq, integral_add hint_sub (integrable_const (c ^ 2)),
      integral_sub hint_sq (hint_id.const_mul (2 * c)), integral_const_mul, hmean,
      integral_const, probReal_univ, one_smul, hvar_eq]
    ring
  linarith [sq_nonneg c]

/-! ### Section 2.1: Ordering of the Three Noise Constants (`CondEntropy.tex:129`) -/

/-- Gaussian MSE prefactor $\frac{1}{2\pi e}$ is strictly smaller than Laplacian $\frac{1}{2e^2}$
(`CondEntropy.tex:129`). -/
theorem gaussian_mse_const_lt_laplace :
    1 / (2 * Real.pi * Real.exp 1) < 1 / (2 * Real.exp 1 ^ 2) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_lt_pi : Real.exp 1 < Real.pi := lt_trans Real.exp_one_lt_three Real.pi_gt_three
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  nlinarith

/-- Laplacian MSE prefactor $\frac{1}{2e^2}$ is strictly smaller than Uniform $\frac{1}{12}$
(`CondEntropy.tex:129`). -/
theorem laplace_mse_const_lt_uniform :
    1 / (2 * Real.exp 1 ^ 2) < 1 / 12 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  refine one_div_lt_one_div_of_lt (by norm_num) ?_
  nlinarith

/-- Laplacian MAE prefactor $\frac{1}{2e}$ is strictly smaller than Gaussian
$\frac{1}{\pi\sqrt{e}}$ (`CondEntropy.tex:129`). -/
theorem laplace_mae_const_lt_gaussian :
    1 / (2 * Real.exp 1) < 1 / (Real.pi * Real.sqrt (Real.exp 1)) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsqrt_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr he_pos
  have hpi_sq : Real.pi ^ 2 < 4 * Real.exp 1 := by nlinarith
  have hsq_lt : (Real.pi * Real.sqrt (Real.exp 1)) ^ 2 < (2 * Real.exp 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt he_pos.le]
    nlinarith
  have hlt : Real.pi * Real.sqrt (Real.exp 1) < 2 * Real.exp 1 := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hlt

/-- Gaussian MAE prefactor $\frac{1}{\pi\sqrt{e}}$ is strictly smaller than Uniform $\frac{1}{4}$
(`CondEntropy.tex:129`). -/
theorem gaussian_mae_const_lt_uniform :
    1 / (Real.pi * Real.sqrt (Real.exp 1)) < 1 / 4 := by
  have he_gt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpos : 0 < Real.pi * Real.sqrt (Real.exp 1) := by positivity
  have hsq_gt : (4 : ℝ) ^ 2 < (Real.pi * Real.sqrt (Real.exp 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos 1).le]
    nlinarith
  have hgt : (4 : ℝ) < Real.pi * Real.sqrt (Real.exp 1) := by nlinarith
  exact one_div_lt_one_div_of_lt (by norm_num) hgt

/-! ### Section 2.1 & 4.2: Additive Noise Invariance Across Synthetic Regression Tasks -/

/-- Under additive noise $Y = f(x) + \epsilon$, the conditional differential entropy
$H(Y \mid X = x)$ equals the differential entropy $H(\epsilon)$ of the noise distribution for any
regression function $f$ (`CondEntropy.tex:110`). -/
theorem diffEntropy_additive_noise_eq {α : Type*} (P_eps : Measure ℝ)
    [IsProbabilityMeasure P_eps] (f : α → ℝ) (x : α) :
    InformationTheory.diffEntropy (P_eps.map (· + f x)) = InformationTheory.diffEntropy P_eps :=
  InformationTheory.diffEntropy_map_add_const (f x)

/-- For an additive noise model $Y = f(X) + \epsilon$, the population MSE of the true regression
function $f$ equals $\mathbb{E}[\epsilon^2]$ (`CondEntropy.tex:110`). -/
theorem popMSE_additive_noise_eq {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → α) (eps : Ω → ℝ) (f : α → ℝ) :
    popMSE P X (fun ω ↦ f (X ω) + eps ω) f = ∫ ω, (eps ω) ^ 2 ∂P := by
  rw [popMSE_def]
  congr 1 with ω
  ring

/-- For an additive noise model $Y = f(X) + \epsilon$, the population MAE of the true regression
function $f$ equals $\mathbb{E}[|\epsilon|]$ (`CondEntropy.tex:110`). -/
theorem popMAE_additive_noise_eq {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → α) (eps : Ω → ℝ) (f : α → ℝ) :
    popMAE P X (fun ω ↦ f (X ω) + eps ω) f = ∫ ω, |eps ω| ∂P := by
  rw [popMAE_def]
  congr 1 with ω
  rw [sub_add_cancel_left, abs_neg]

/-- All four synthetic regression tasks in Table 2 (`simTaskLinear`, `simTaskNonlinear`,
`simTaskInteraction`, `simTaskMultivariate`) have conditional differential entropy
$H(f(x) + \epsilon) = H(\epsilon)$ invariant across all input vectors $x \in \mathbb{R}^4$
(`CondEntropy.tex:110, 406-409`). -/
theorem diffEntropy_simTasks_eq (P_eps : Measure ℝ) [IsProbabilityMeasure P_eps]
    (x : Fin 4 → ℝ) :
    InformationTheory.diffEntropy (P_eps.map (· + simTaskLinear x)) =
        InformationTheory.diffEntropy P_eps ∧
      InformationTheory.diffEntropy (P_eps.map (· + simTaskNonlinear x)) =
        InformationTheory.diffEntropy P_eps ∧
      InformationTheory.diffEntropy (P_eps.map (· + simTaskInteraction x)) =
        InformationTheory.diffEntropy P_eps ∧
      InformationTheory.diffEntropy (P_eps.map (· + simTaskMultivariate x)) =
        InformationTheory.diffEntropy P_eps :=
  ⟨diffEntropy_additive_noise_eq P_eps simTaskLinear x,
   diffEntropy_additive_noise_eq P_eps simTaskNonlinear x,
   diffEntropy_additive_noise_eq P_eps simTaskInteraction x,
   diffEntropy_additive_noise_eq P_eps simTaskMultivariate x⟩

end Papers.arxiv_2406_03824

end
