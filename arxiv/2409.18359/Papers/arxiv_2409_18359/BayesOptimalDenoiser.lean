module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Papers.arxiv_2409_18359.OptimalDenoiser
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bayes–Tonelli $L^2$-Optimality of the Gaussian Posterior Denoiser (`lem:Dformula`)

Formalization of Lemma 2.10 (`\label{lem:Dformula}`, `06SL.tex` lines 1425–1515) in both
unconditional and conditional regular-disintegration forms under standard Lean axioms, without
callback orthogonality hypotheses.

## Main declarations

* `Papers.arxiv_2409_18359.gaussianNoiseMeasure`,
  `Papers.arxiv_2409_18359.gaussianNoiseMeasure_real_eq`: isotropic Gaussian noise measure
  $\mathcal{N}(0, \sigma^2 I)$ on a finite-dimensional real inner product space $E$ (and 1D
  identification with `ProbabilityTheory.gaussianReal 0 σ²`).
* `Papers.arxiv_2409_18359.uncondDenoisingLoss`: unconditional denoising loss objective
  $\mathcal{J}_{\mathrm{uncond}}(D) = \mathbb{E}_{u \sim \nu}\mathbb{E}_{\eta \sim \gamma}
  [\|D(u + \eta) - u\|^2]$.
* `Papers.arxiv_2409_18359.lem_Dformula_cond`: conditional Bayes–Tonelli $L^2$-optimality of
  `condOptimalDenoiser P σ` where $P = (\mu.\mathrm{map}\ \mathrm{swap}).\mathrm{condKernel}$.
* `Papers.arxiv_2409_18359.lem_Dformula`: unconditional Bayes–Tonelli $L^2$-optimality of
  `optimalDenoiser ν σ`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-- Isotropic Gaussian noise measure $\mathcal{N}(0, \sigma^2 I)$ on a finite-dimensional real
inner product space $E$, defined by scaling `ProbabilityTheory.stdGaussian E` by $\sigma$. -/
def gaussianNoiseMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (σ : ℝ) : Measure E :=
  (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ σ • z)

theorem gaussianNoiseMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (σ : ℝ) :
    gaussianNoiseMeasure E σ = (ProbabilityTheory.stdGaussian E).map (fun z : E ↦ σ • z) :=
  rfl

instance isProbabilityMeasure_gaussianNoiseMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure E σ) := by
  rw [gaussianNoiseMeasure_def]; infer_instance

/-- On $\mathbb{R}$, `gaussianNoiseMeasure ℝ σ` equals `ProbabilityTheory.gaussianReal 0 σ²`. -/
theorem gaussianNoiseMeasure_real_eq (σ : ℝ) :
    gaussianNoiseMeasure ℝ σ =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  have hstd : ProbabilityTheory.stdGaussian ℝ = ProbabilityTheory.gaussianReal 0 1 := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [ProbabilityTheory.charFun_stdGaussian, ProbabilityTheory.charFun_gaussianReal]
    simp only [Real.norm_eq_abs, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
      Complex.ofReal_one, one_mul, zero_sub, ← Complex.ofReal_pow, sq_abs, neg_div]
  rw [gaussianNoiseMeasure_def, hstd,
    show (fun z : ℝ ↦ σ • z) = fun z ↦ σ * z from funext fun z ↦ smul_eq_mul σ z,
    ProbabilityTheory.gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one]
  rfl

/-- Unconditional denoising loss functional
$$\mathcal{J}_{\mathrm{uncond}}(D) = \mathbb{E}_{u \sim \nu}\mathbb{E}_{\eta \sim \gamma}
  [\|D(u + \eta) - u\|^2].$$ -/
def uncondDenoisingLoss {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν γ : Measure E) (D : E → E) : ℝ :=
  ∫ u, ∫ η, ‖D (u + η) - u‖ ^ 2 ∂γ ∂ν

theorem uncondDenoisingLoss_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν γ : Measure E) (D : E → E) :
    uncondDenoisingLoss ν γ D = ∫ u, ∫ η, ‖D (u + η) - u‖ ^ 2 ∂γ ∂ν :=
  rfl

theorem uncondDenoisingLoss_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (ν γ : Measure E) (D : E → E) :
    0 ≤ uncondDenoisingLoss ν γ D :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma continuous_gaussianWeight_prod {E : Type*} [NormedAddCommGroup E] (σ : ℝ) :
    Continuous (fun p : E × E ↦ gaussianWeight σ p.1 p.2) := by
  simp_rw [gaussianWeight_def]; fun_prop

/-- Lebesgue normalization constant $(2\pi)^{-d/2} |\sigma|^{-d}$ for the isotropic Gaussian
kernel $\mathcal{N}(0, \sigma^2 I)$ on a $d$-dimensional real inner product space $E$. -/
def gaussianNormConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * |(σ ^ Module.finrank ℝ E)⁻¹|

theorem gaussianNormConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) :
    gaussianNormConst E σ =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * |(σ ^ Module.finrank ℝ E)⁻¹| :=
  rfl

theorem gaussianNormConst_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : σ ≠ 0) : 0 < gaussianNormConst E σ := by
  unfold gaussianNormConst
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hσ)))

/-- Pushforward of `gaussianNoiseMeasure E σ` under translation $\eta \mapsto u + \eta$ has
Lebesgue density $w \mapsto \mathrm{gaussianNormConst}\ E\ \sigma \cdot
\mathrm{gaussianWeight}\ \sigma\ u\ w$. -/
theorem gaussianNoiseMeasure_map_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : E) {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianNoiseMeasure E σ).map (fun η ↦ u + η) =
      volume.withDensity (fun w ↦
        ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w)) := by
  let h1 : E ≃ₜ E := Homeomorph.smulOfNeZero σ hσ
  let h2 : E ≃ₜ E := Homeomorph.addLeft u
  let he : E ≃ₜ E := h1.trans h2
  let e : E ≃ᵐ E := he.toMeasurableEquiv
  have he_map : (gaussianNoiseMeasure E σ).map (fun η ↦ u + η) =
      (ProbabilityTheory.stdGaussian E).map e := by
    rw [gaussianNoiseMeasure_def,
      Measure.map_map (measurable_const_add u) (measurable_const_smul σ)]
    rfl
  rw [he_map, TauCeti.Probability.stdGaussian_eq_withDensity_norm, MeasurableEquiv.map_withDensity]
  have hvol_map : Measure.map (⇑e) (volume : Measure E) =
      ENNReal.ofReal |(σ ^ Module.finrank ℝ E)⁻¹| • (volume : Measure E) := by
    have hcomp : (⇑e : E → E) = (fun x ↦ u + x) ∘ (fun z ↦ σ • z) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add u) (measurable_const_smul σ),
      Measure.map_addHaar_smul volume hσ, Measure.map_smul _ (measurable_const_add u).aemeasurable,
      map_add_left_eq_self]
  rw [hvol_map, withDensity_smul_measure]
  ext s hs
  have hm_dens : Measurable (fun w : E ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖e.symm w‖ ^ 2 / 2))) :=
    ENNReal.measurable_ofReal.comp ((continuous_const.mul (Real.continuous_exp.comp
      ((he.symm.continuous.norm.pow 2).neg.div_const 2))).measurable)
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul _ hm_dens]
  refine setLIntegral_congr_fun hs fun w _ ↦ ?_
  have hsymm : e.symm w = σ⁻¹ • (w - u) := by
    apply e.injective
    simp [e, he, h1, h2, smul_smul, mul_inv_cancel₀ hσ]
  have hnorm : ‖e.symm w‖ ^ 2 = ‖u - w‖ ^ 2 / σ ^ 2 := by
    rw [hsymm, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs,
      norm_sub_rev w u, div_eq_inv_mul]
  rw [show -‖e.symm w‖ ^ 2 / 2 = -‖u - w‖ ^ 2 / (2 * σ ^ 2) by rw [hnorm]; ring,
    ← ENNReal.ofReal_mul (abs_nonneg _), gaussianNormConst, gaussianWeight_def]
  congr 1; ring

private lemma norm_integral_sq_le_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {u : E → E} (hu : Integrable u ρ)
    (hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) ρ) :
    ‖∫ x, u x ∂ρ‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 ∂ρ := by
  let m : E := ∫ x, u x ∂ρ
  have h0 : 0 ≤ ∫ x, ‖u x - m‖ ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ x, ‖u x - m‖ ^ 2 = (‖u x‖ ^ 2 - 2 * ⟪m, u x⟫) + ‖m‖ ^ 2 := fun x ↦ by
    rw [norm_sub_sq_real, real_inner_comm (u x) m]
  have hi : Integrable (fun x ↦ ⟪m, u x⟫) ρ := (innerSL ℝ m).integrable_comp hu
  have him : ∫ x, ⟪m, u x⟫ ∂ρ = ‖m‖ ^ 2 := by
    change ∫ x, (innerSL ℝ m) (u x) ∂ρ = ‖m‖ ^ 2
    rw [(innerSL ℝ m).integral_comp_comm hu]; exact real_inner_self_eq_norm_sq m
  have hi1 : Integrable (fun x ↦ ‖u x‖ ^ 2 - 2 * ⟪m, u x⟫) ρ := hu2.sub (hi.const_mul 2)
  have heq : (∫ x, ‖u x - m‖ ^ 2 ∂ρ) =
      (∫ x, (‖u x‖ ^ 2 - 2 * ⟪m, u x⟫) ∂ρ) + ∫ _, ‖m‖ ^ 2 ∂ρ := by
    simp_rw [hpt]
    exact integral_add hi1 (integrable_const _)
  rw [heq, integral_sub hu2 (hi.const_mul 2), integral_const_mul, integral_const,
    probReal_univ, one_smul, him] at h0
  linarith

private lemma integrable_of_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ρ : Measure E} [IsFiniteMeasure ρ] {f : E → E}
    (hf : AEStronglyMeasurable f ρ) (hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) ρ) :
    Integrable f ρ :=
  ((integrable_const (1 : ℝ)).add hf2).mono' hf (ae_of_all _ fun x ↦ by
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)])

private lemma measurable_optimalDenoiser {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [SFinite ρ] (σ : ℝ) :
    Measurable (optimalDenoiser ρ σ) := by
  let κ := ProbabilityTheory.Kernel.const E ρ
  have hm1 : StronglyMeasurable (fun w ↦ ∫ u, gaussianWeight σ u w • u ∂κ w) :=
    StronglyMeasurable.integral_kernel_prod_right
      (((continuous_gaussianWeight_prod σ).comp
        (continuous_snd.prodMk continuous_fst)).stronglyMeasurable.smul
        continuous_snd.stronglyMeasurable)
  have hm2 : StronglyMeasurable (fun w ↦ ∫ u, gaussianWeight σ u w ∂κ w) :=
    StronglyMeasurable.integral_kernel_prod_right
      ((continuous_gaussianWeight_prod σ).comp
        (continuous_snd.prodMk continuous_fst)).stronglyMeasurable
  have heq : optimalDenoiser ρ σ = fun w ↦ (partitionFun ρ σ w)⁻¹ •
      ∫ u, gaussianWeight σ u w • u ∂ρ := funext (optimalDenoiser_eq_inv_partitionFun_smul ρ σ)
  rw [heq]
  exact hm2.measurable.inv.smul hm1.measurable

private lemma integrable_id_posteriorMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρ1 : Integrable (fun u : E ↦ u) ρ) (σ : ℝ) (w : E) :
    Integrable (fun u : E ↦ u) (posteriorMeasure ρ σ w) := by
  have hZ : 0 < partitionFun ρ σ w := partitionFun_pos ρ σ w
  have hint : Integrable (fun u ↦ gaussianWeight σ u w • u) ρ :=
    hρ1.norm.mono'
      ((continuous_gaussianWeight_left σ w).aestronglyMeasurable.smul
        aemeasurable_id.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_nonneg σ u w)]
        exact mul_le_of_le_one_left (norm_nonneg _) (gaussianWeight_le_one σ u w))
  rw [posteriorMeasure_def,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ)).ne' ENNReal.ofReal_ne_top]
  exact (integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp (continuous_gaussianWeight_left σ w).measurable).aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    (by simpa [ENNReal.toReal_ofReal (gaussianWeight_nonneg σ _ w)] using hint)

private lemma lintegral_optimalDenoiser_add_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρ2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) ρ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫⁻ u, ∫⁻ η, ENNReal.ofReal (‖optimalDenoiser ρ σ (u + η)‖ ^ 2)
        ∂gaussianNoiseMeasure E σ ∂ρ ≤
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂ρ := by
  have hρ1 : Integrable (fun u : E ↦ u) ρ :=
    integrable_of_integrable_norm_sq aemeasurable_id.aestronglyMeasurable hρ2
  have hopt_meas : Measurable (optimalDenoiser ρ σ) := measurable_optimalDenoiser ρ σ
  have hpt_w : ∀ w : E, ENNReal.ofReal (partitionFun ρ σ w) *
      ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2) ≤
      ∫⁻ u, ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2) ∂ρ := by
    intro w
    have hZ : 0 < partitionFun ρ σ w := partitionFun_pos ρ σ w
    have hpost1 : Integrable (fun u : E ↦ u) (posteriorMeasure ρ σ w) :=
      integrable_id_posteriorMeasure hρ1 σ w
    have hint_w2 : Integrable (fun u ↦ gaussianWeight σ u w * ‖u‖ ^ 2) ρ :=
      hρ2.mono'
        ((continuous_gaussianWeight_left σ w).aestronglyMeasurable.mul
          (continuous_id.norm.pow 2).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (gaussianWeight_nonneg σ u w) (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (gaussianWeight_le_one σ u w))
    have hpost2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) (posteriorMeasure ρ σ w) := by
      rw [posteriorMeasure_def,
        integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ)).ne'
          ENNReal.ofReal_ne_top]
      exact (integrable_withDensity_iff_integrable_smul₀'
        (ENNReal.measurable_ofReal.comp
          (continuous_gaussianWeight_left σ w).measurable).aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
        (by simpa [smul_eq_mul, ENNReal.toReal_ofReal (gaussianWeight_nonneg σ _ w)] using hint_w2)
    have hj : partitionFun ρ σ w * ‖optimalDenoiser ρ σ w‖ ^ 2 ≤
        ∫ u, gaussianWeight σ u w * ‖u‖ ^ 2 ∂ρ := by
      have h1 := norm_integral_sq_le_integral_norm_sq hpost1 hpost2
      rw [← optimalDenoiser_def, integral_posteriorMeasure, smul_eq_mul] at h1
      exact (le_inv_mul_iff₀ hZ).mp h1
    rw [← ENNReal.ofReal_mul (partitionFun_pos ρ σ w).le]
    refine (ENNReal.ofReal_le_ofReal hj).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_w2 (ae_of_all _ fun u ↦
      mul_nonneg (gaussianWeight_nonneg σ u w) (sq_nonneg _))]
    congr 1; funext u
    exact ENNReal.ofReal_mul (gaussianWeight_nonneg σ u w)
  have hm_gw_prod : Measurable (fun p : E × E ↦ ENNReal.ofReal (gaussianWeight σ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianWeight_prod σ).measurable
  have hm_dens_prod : Measurable (fun p : E × E ↦
      ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul (continuous_gaussianWeight_prod σ)).measurable)
  have hm_opt_enn : Measurable (fun w : E ↦ ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hopt_meas.norm.pow_const 2)
  have hswap1 : AEMeasurable (Function.uncurry fun u w : E ↦
      ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w) *
        ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2)) (ρ.prod volume) :=
    (hm_dens_prod.mul (hm_opt_enn.comp measurable_snd)).aemeasurable
  have hswap2 : AEMeasurable (Function.uncurry fun w u : E ↦
      ENNReal.ofReal (gaussianNormConst E σ) *
        (ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2))) (volume.prod ρ) :=
    (measurable_const.mul ((hm_gw_prod.comp measurable_swap).mul
      (ENNReal.measurable_ofReal.comp (continuous_snd.norm.pow 2).measurable))).aemeasurable
  calc
    ∫⁻ u, ∫⁻ η, ENNReal.ofReal (‖optimalDenoiser ρ σ (u + η)‖ ^ 2)
        ∂gaussianNoiseMeasure E σ ∂ρ
        = ∫⁻ u, ∫⁻ w, ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w) *
            ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2) ∂volume ∂ρ := by
          refine lintegral_congr fun u ↦ ?_
          have hlmap := (lintegral_map (μ := gaussianNoiseMeasure E σ)
            hm_opt_enn (measurable_const_add u)).symm
          have hm_du : Measurable (fun w : E ↦
              ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w)) :=
            ENNReal.measurable_ofReal.comp
              (continuous_const.mul (continuous_gaussianWeight_right σ u)).measurable
          rw [hlmap, gaussianNoiseMeasure_map_add u hσ,
            lintegral_withDensity_eq_lintegral_mul _ hm_du]
          · exact lintegral_congr fun w ↦ by rw [Pi.mul_apply, mul_comm]
          · exact hm_opt_enn
    _ = ∫⁻ w, ENNReal.ofReal (gaussianNormConst E σ) *
          (ENNReal.ofReal (partitionFun ρ σ w) *
            ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2)) ∂volume := by
          rw [lintegral_lintegral_swap hswap1]
          refine lintegral_congr fun w ↦ ?_
          have hp : Integrable (fun u ↦ gaussianWeight σ u w) ρ :=
            integrable_gaussianWeight ρ σ w
          have hZ : ENNReal.ofReal (partitionFun ρ σ w) =
              ∫⁻ u, ENNReal.ofReal (gaussianWeight σ u w) ∂ρ :=
            ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ (gaussianWeight_nonneg σ · w))
          have hm_gw : Measurable (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w)) :=
            ENNReal.measurable_ofReal.comp (continuous_gaussianWeight_left σ w).measurable
          have hcon : (fun u ↦
              ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w) *
                ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2)) =
              fun u ↦ (ENNReal.ofReal (gaussianNormConst E σ) *
                ENNReal.ofReal (‖optimalDenoiser ρ σ w‖ ^ 2)) *
                ENNReal.ofReal (gaussianWeight σ u w) := by
            funext u
            rw [ENNReal.ofReal_mul (gaussianNormConst_pos E hσ).le]
            ring
          rw [hcon, lintegral_const_mul _ hm_gw, ← hZ]
          ring
    _ ≤ ∫⁻ w, ENNReal.ofReal (gaussianNormConst E σ) *
          ∫⁻ u, ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2) ∂ρ ∂volume :=
        lintegral_mono fun w ↦ by gcongr; exact hpt_w w
    _ = ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) *
          ∫⁻ w, ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w) ∂volume ∂ρ := by
          have hs : (fun w ↦ ENNReal.ofReal (gaussianNormConst E σ) *
              ∫⁻ u, ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2) ∂ρ) =
              fun w ↦ ∫⁻ u, ENNReal.ofReal (gaussianNormConst E σ) *
                (ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2)) ∂ρ := by
            funext w
            have hm_u : Measurable (fun u ↦
                ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2)) :=
              (ENNReal.measurable_ofReal.comp (continuous_gaussianWeight_left σ w).measurable).mul
                (ENNReal.measurable_ofReal.comp (continuous_id.norm.pow 2).measurable)
            exact (lintegral_const_mul _ hm_u).symm
          rw [hs, lintegral_lintegral_swap hswap2]
          refine lintegral_congr fun u ↦ ?_
          have hm_w : Measurable (fun w ↦
              ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w)) :=
            ENNReal.measurable_ofReal.comp
              (continuous_const.mul (continuous_gaussianWeight_right σ u)).measurable
          have hcon2 : (fun w ↦ ENNReal.ofReal (gaussianNormConst E σ) *
              (ENNReal.ofReal (gaussianWeight σ u w) * ENNReal.ofReal (‖u‖ ^ 2))) =
              fun w ↦ ENNReal.ofReal (‖u‖ ^ 2) *
                ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w) := by
            funext w
            rw [ENNReal.ofReal_mul (gaussianNormConst_pos E hσ).le]
            ring
          rw [hcon2, lintegral_const_mul _ hm_w]
    _ = ∫⁻ u, ENNReal.ofReal (‖u‖ ^ 2) ∂ρ := by
          refine lintegral_congr fun u ↦ ?_
          have hprob : ∫⁻ w, ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w)
              ∂volume = 1 := by
            rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
              ← gaussianNoiseMeasure_map_add u hσ, Measure.map_apply (measurable_const_add u)
              MeasurableSet.univ, Set.preimage_univ, measure_univ]
          rw [hprob, mul_one]

/-- Bayes–Fubini change-of-variables swap for additive isotropic Gaussian noise $\eta \sim
\mathcal{N}(0, \sigma^2 I)$ ($\sigma \ne 0$). -/
theorem integral_gaussianNoiseMeasure_add_swap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {σ : ℝ} (hσ : σ ≠ 0)
    {f : E → E → ℝ} (hf_meas : Measurable (fun q : E × E ↦ f q.1 q.2))
    (hf_int : Integrable (fun q : E × E ↦ f q.1 (q.1 + q.2)) (ρ.prod (gaussianNoiseMeasure E σ))) :
    (∫ u, ∫ η, f u (u + η) ∂gaussianNoiseMeasure E σ ∂ρ) =
      ∫ w, ∫ u, (gaussianNormConst E σ * gaussianWeight σ u w) * f u w ∂ρ ∂volume := by
  have hm_dens_prod : Measurable (fun q : E × E ↦
      gaussianNormConst E σ * gaussianWeight σ q.1 q.2) :=
    (continuous_const.mul (continuous_gaussianWeight_prod σ)).measurable
  have hm_prod_f : Measurable (fun q : E × E ↦
      (gaussianNormConst E σ * gaussianWeight σ q.1 q.2) * f q.1 q.2) :=
    hm_dens_prod.mul hf_meas
  have hm_shift_f : Measurable (fun q : E × E ↦ f q.1 (q.1 + q.2)) :=
    hf_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hswap_int : Integrable
      (fun q : E × E ↦ (gaussianNormConst E σ * gaussianWeight σ q.1 q.2) * f q.1 q.2)
      (ρ.prod volume) := by
    refine ⟨hm_prod_f.aestronglyMeasurable, ?_⟩
    have hlin : ∫⁻ q : E × E,
        ‖(gaussianNormConst E σ * gaussianWeight σ q.1 q.2) * f q.1 q.2‖ₑ ∂(ρ.prod volume) =
        ∫⁻ q : E × E, ‖f q.1 (q.1 + q.2)‖ₑ ∂(ρ.prod (gaussianNoiseMeasure E σ)) := by
      rw [lintegral_prod _ hm_prod_f.eNorm.aemeasurable,
        lintegral_prod _ hm_shift_f.eNorm.aemeasurable]
      refine lintegral_congr fun u ↦ ?_
      have hm_fu : Measurable (fun w ↦ ‖f u w‖ₑ) :=
        (hf_meas.comp (measurable_const.prodMk measurable_id)).eNorm
      have hlmap := (lintegral_map (μ := gaussianNoiseMeasure E σ)
        hm_fu (measurable_const_add u)).symm
      have hm_du : Measurable (fun w : E ↦
          ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w)) :=
        ENNReal.measurable_ofReal.comp
          (continuous_const.mul (continuous_gaussianWeight_right σ u)).measurable
      rw [hlmap, gaussianNoiseMeasure_map_add u hσ,
        lintegral_withDensity_eq_lintegral_mul _ hm_du]
      · refine lintegral_congr fun w ↦ ?_
        rw [Pi.mul_apply, eNorm_mul,
          Real.eNorm_of_nonneg (mul_nonneg (gaussianNormConst_pos E hσ).le
            (gaussianWeight_nonneg σ u w))]
      · exact hm_fu
    rw [HasFiniteIntegral, hlin]
    exact hf_int.hasFiniteIntegral
  have hinner_eq : ∀ u : E, (∫ η, f u (u + η) ∂gaussianNoiseMeasure E σ) =
      ∫ w, (gaussianNormConst E σ * gaussianWeight σ u w) * f u w ∂volume := fun u ↦ by
    have hmeas_u : AEStronglyMeasurable (fun w ↦ f u w)
        ((gaussianNoiseMeasure E σ).map (fun η ↦ u + η)) :=
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hm_du : Measurable (fun w : E ↦
        ENNReal.ofReal (gaussianNormConst E σ * gaussianWeight σ u w)) :=
      ENNReal.measurable_ofReal.comp
        (continuous_const.mul (continuous_gaussianWeight_right σ u)).measurable
    rw [← integral_map (measurable_const_add u).aemeasurable hmeas_u,
      gaussianNoiseMeasure_map_add u hσ, integral_withDensity_eq_integral_toReal_smul
        hm_du (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (gaussianNormConst_pos E hσ).le
      (gaussianWeight_nonneg σ u w))]
  simp_rw [hinner_eq]
  exact integral_integral_swap hswap_int

private lemma integral_inner_optimalDenoiser_add_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ]
    (hρ2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) ρ) {σ : ℝ} (hσ : σ ≠ 0)
    {D : E → E} (hD_meas : Measurable D)
    (hcross : Integrable (fun q : E × E ↦
        ⟪optimalDenoiser ρ σ (q.1 + q.2) - q.1,
          D (q.1 + q.2) - optimalDenoiser ρ σ (q.1 + q.2)⟫)
      (ρ.prod (gaussianNoiseMeasure E σ))) :
    ∫ u, ∫ η, ⟪optimalDenoiser ρ σ (u + η) - u,
        D (u + η) - optimalDenoiser ρ σ (u + η)⟫ ∂gaussianNoiseMeasure E σ ∂ρ = 0 := by
  have hρ1 : Integrable (fun u : E ↦ u) ρ :=
    integrable_of_integrable_norm_sq aemeasurable_id.aestronglyMeasurable hρ2
  have hopt_meas : Measurable (optimalDenoiser ρ σ) := measurable_optimalDenoiser ρ σ
  have hf_meas : Measurable (fun q : E × E ↦
      ⟪optimalDenoiser ρ σ q.2 - q.1, D q.2 - optimalDenoiser ρ σ q.2⟫) :=
    continuous_inner.measurable.comp
      (((hopt_meas.comp measurable_snd).sub measurable_fst).prodMk
        ((hD_meas.comp measurable_snd).sub (hopt_meas.comp measurable_snd)))
  have hswap := integral_gaussianNoiseMeasure_add_swap hσ
    (f := fun u w ↦ ⟪optimalDenoiser ρ σ w - u, D w - optimalDenoiser ρ σ w⟫) hf_meas hcross
  rw [hswap]
  refine integral_eq_zero_of_ae (ae_of_all _ fun w ↦ ?_)
  have hZ : 0 < partitionFun ρ σ w := partitionFun_pos ρ σ w
  have h0 := integral_inner_optimalDenoiser_sub_eq_zero hZ
    (integrable_id_posteriorMeasure hρ1 σ w) (D w - optimalDenoiser ρ σ w)
  rw [integral_posteriorMeasure] at h0
  have h0' : ∫ u, gaussianWeight σ u w *
      ⟪optimalDenoiser ρ σ w - u, D w - optimalDenoiser ρ σ w⟫ ∂ρ = 0 := by
    change ∫ u, gaussianWeight σ u w •
        ⟪optimalDenoiser ρ σ w - u, D w - optimalDenoiser ρ σ w⟫ ∂ρ = 0
    have hz : (partitionFun ρ σ w) • ((partitionFun ρ σ w)⁻¹ •
        ∫ u, gaussianWeight σ u w •
          ⟪optimalDenoiser ρ σ w - u, D w - optimalDenoiser ρ σ w⟫ ∂ρ) = 0 := by
      rw [h0, smul_zero]
    rwa [smul_smul, mul_inv_cancel₀ hZ.ne', one_smul] at hz
  simp_rw [mul_assoc, integral_const_mul, h0', mul_zero, Pi.zero_apply]

private lemma denoisingLoss_sub_eq_norm_sub_sq_prod {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure (E × X)} [SFinite μ] {γ : Measure E} [SFinite γ] {D D_opt : E × X → E}
    (hD_int : Integrable (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod γ))
    (hopt_int : Integrable (fun q : (E × X) × E ↦ ‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod γ))
    (hdiff_int : Integrable
      (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2)
      (μ.prod γ))
    (hcross_int : Integrable (fun q : (E × X) × E ↦
      ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
        D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) (μ.prod γ))
    (horth : (∫ p, ∫ η,
      ⟪D_opt (p.1 + η, p.2) - p.1, D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)⟫ ∂γ ∂μ) = 0) :
    denoisingLoss μ γ D - denoisingLoss μ γ D_opt =
      ∫ p, ∫ η, ‖D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ := by
  rw [denoisingLoss_def, denoisingLoss_def, ← integral_prod _ hD_int, ← integral_prod _ hopt_int,
    ← integral_prod _ hdiff_int]
  rw [← integral_prod _ hcross_int] at horth
  have hpt : ∀ q : (E × X) × E, ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2 =
      (‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2 +
        2 * ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
          D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) +
        ‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2 := fun q ↦ by
    have : D (q.1.1 + q.2, q.1.2) - q.1.1 =
        (D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)) +
          (D_opt (q.1.1 + q.2, q.1.2) - q.1.1) := by abel
    rw [this, norm_add_sq_real, real_inner_comm (D _ - D_opt _) (D_opt _ - _)]
  have h12 : Integrable (fun q : (E × X) × E ↦
      ‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2 +
        2 * ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
          D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) (μ.prod γ) :=
    hdiff_int.add (hcross_int.const_mul 2)
  have hsplit : (∫ q : (E × X) × E, ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2 ∂(μ.prod γ)) =
      (∫ q : (E × X) × E,
        (‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2 +
          2 * ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
            D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) ∂(μ.prod γ)) +
        ∫ q : (E × X) × E, ‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2 ∂(μ.prod γ) := by
    simp_rw [hpt]
    exact integral_add h12 hopt_int
  have hsplit1 : (∫ q : (E × X) × E,
      (‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2 +
        2 * ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
          D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) ∂(μ.prod γ)) =
      (∫ q : (E × X) × E, ‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2 ∂(μ.prod γ)) +
        2 * ∫ q : (E × X) × E, ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
          D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫ ∂(μ.prod γ) := by
    rw [integral_add hdiff_int (hcross_int.const_mul 2), integral_const_mul]
  rw [hsplit, hsplit1, horth, mul_zero, add_zero, add_sub_cancel_right]

/-- **Conditional optimal denoiser characterization (`lem:Dformula`, conditional form)**: for any
joint probability measure $\mu$ on $E \times X$ with finite second moment $\mathbb{E}_\mu[\|u\|^2]
< \infty$ and any $\sigma \ne 0$, let $P = (\mu.\mathrm{map}\ \mathrm{swap}).\mathrm{condKernel}$
be the regular conditional distribution of $u$ given $\bar{u}$. Then
$D_{\mathrm{opt}}(w, \bar{u}) = \mathrm{condOptimalDenoiser}\ P\ \sigma\ w\ \bar{u}$ belongs to
$L^2(\mu \otimes \mathcal{N}(0, \sigma^2 I))$ and minimizes the conditional denoising loss
$\mathcal{J}_\mu$ over all measurable $L^2$ denoisers $D$, satisfying
$$\mathcal{J}_\mu(D) - \mathcal{J}_\mu(D_{\mathrm{opt}}) =
  \mathbb{E}_{(u, \bar{u}) \sim \mu}\mathbb{E}_{\eta \sim \mathcal{N}(0, \sigma^2 I)}
  [\|D(u + \eta, \bar{u}) - D_{\mathrm{opt}}(u + \eta, \bar{u})\|^2] \ge 0.$$ -/
theorem lem_Dformula_cond {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (E × X)} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun p : E × X ↦ ‖p.1‖ ^ 2) μ) {σ : ℝ} (hσ : σ ≠ 0)
    {D : E × X → E} (hD_meas : Measurable D)
    (hD_int : Integrable (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod (gaussianNoiseMeasure E σ))) :
    let P := (μ.map Prod.swap).condKernel
    let D_opt : E × X → E := fun q ↦ condOptimalDenoiser P σ q.1 q.2
    denoisingLoss μ (gaussianNoiseMeasure E σ) D -
        denoisingLoss μ (gaussianNoiseMeasure E σ) D_opt =
      ∫ p, ∫ η, ‖D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2
        ∂gaussianNoiseMeasure E σ ∂μ ∧
      denoisingLoss μ (gaussianNoiseMeasure E σ) D_opt ≤
        denoisingLoss μ (gaussianNoiseMeasure E σ) D := by
  intro P D_opt
  let γ := gaussianNoiseMeasure E σ
  have hD_opt_meas : Measurable D_opt := by
    let κ : ProbabilityTheory.Kernel (E × X) E := P.comap Prod.snd measurable_snd
    have hm_gw : StronglyMeasurable (fun q : (E × X) × E ↦ gaussianWeight σ q.2 q.1.1) :=
      ((continuous_gaussianWeight_prod σ).measurable.comp
        (measurable_snd.prodMk measurable_fst.fst)).stronglyMeasurable
    have hm_id2 : StronglyMeasurable (fun q : (E × X) × E ↦ q.2) :=
      measurable_snd.stronglyMeasurable
    have hm1 : StronglyMeasurable (fun q : E × X ↦ ∫ u, gaussianWeight σ u q.1 • u ∂κ q) :=
      StronglyMeasurable.integral_kernel_prod_right (hm_gw.smul hm_id2)
    have hm2 : StronglyMeasurable (fun q : E × X ↦ ∫ u, gaussianWeight σ u q.1 ∂κ q) :=
      StronglyMeasurable.integral_kernel_prod_right hm_gw
    have heq : D_opt = fun q : E × X ↦
        (∫ u, gaussianWeight σ u q.1 ∂κ q)⁻¹ • ∫ u, gaussianWeight σ u q.1 • u ∂κ q :=
      funext fun q ↦ optimalDenoiser_eq_inv_partitionFun_smul (P q.2) σ q.1
    rw [heq]
    exact hm2.measurable.inv.smul hm1.measurable
  have hm_shift_opt : Measurable (fun q : (E × X) × E ↦ D_opt (q.1.1 + q.2, q.1.2)) :=
    hD_opt_meas.comp ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd)
  have hm_shift_D : Measurable (fun q : (E × X) × E ↦ D (q.1.1 + q.2, q.1.2)) :=
    hD_meas.comp ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd)
  have hμ_swap_2 : Integrable (fun r : X × E ↦ ‖r.2‖ ^ 2) (μ.map Prod.swap) :=
    (integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
      measurable_swap.aemeasurable).mpr hμ2
  have hP2_ae : ∀ᵐ x ∂(μ.map Prod.swap).fst, Integrable (fun u : E ↦ ‖u‖ ^ 2) (P x) :=
    hμ_swap_2.condKernel_ae
  have hopt_sq_int : Integrable
      (fun q : (E × X) × E ↦ ‖D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2) (μ.prod γ) := by
    refine ⟨(hm_shift_opt.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    have hm_enorm : Measurable (fun q : (E × X) × E ↦ ‖‖D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2‖ₑ) :=
      (hm_shift_opt.norm.pow_const 2).eNorm
    have hm_enn_F0 : Measurable (Function.uncurry fun (r : X × E) (η : E) ↦
        ENNReal.ofReal (‖D_opt (r.2 + η, r.1)‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((hD_opt_meas.comp ((measurable_fst.snd.add measurable_snd).prodMk
          measurable_fst.fst)).norm.pow_const 2)
    have hm_G0 : Measurable (fun r : X × E ↦
        ∫⁻ η : E, ENNReal.ofReal (‖D_opt (r.2 + η, r.1)‖ ^ 2) ∂γ) :=
      hm_enn_F0.lintegral_kernel_prod_right (κ := ProbabilityTheory.Kernel.const (X × E) γ)
    have hlin1 : ∫⁻ q : (E × X) × E, ‖‖D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2‖ₑ ∂(μ.prod γ) =
        ∫⁻ x : X, ∫⁻ u : E, ∫⁻ η : E,
          ENNReal.ofReal (‖condOptimalDenoiser P σ (u + η) x‖ ^ 2) ∂γ ∂(P x)
          ∂(μ.map Prod.swap).fst := by
      calc ∫⁻ q : (E × X) × E, ‖‖D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2‖ₑ ∂(μ.prod γ)
          = ∫⁻ p : E × X, ∫⁻ η : E, ENNReal.ofReal (‖D_opt (p.1 + η, p.2)‖ ^ 2) ∂γ ∂μ := by
            rw [lintegral_prod _ hm_enorm.aemeasurable]
            refine lintegral_congr fun p ↦ lintegral_congr fun η ↦
              Real.eNorm_of_nonneg (sq_nonneg _)
        _ = ∫⁻ r : X × E,
              ∫⁻ η : E, ENNReal.ofReal (‖D_opt (r.2 + η, r.1)‖ ^ 2) ∂γ ∂(μ.map Prod.swap) :=
            (lintegral_map hm_G0 measurable_swap).symm
        _ = ∫⁻ x : X, ∫⁻ u : E,
              ∫⁻ η : E, ENNReal.ofReal (‖condOptimalDenoiser P σ (u + η) x‖ ^ 2) ∂γ ∂(P x)
              ∂(μ.map Prod.swap).fst :=
            (Measure.lintegral_condKernel (ρ := μ.map Prod.swap) hm_G0).symm
    have hle : ∫⁻ x : X, ∫⁻ u : E, ∫⁻ η : E,
          ENNReal.ofReal (‖condOptimalDenoiser P σ (u + η) x‖ ^ 2) ∂γ ∂(P x)
          ∂(μ.map Prod.swap).fst ≤
        ∫⁻ x : X, ∫⁻ u : E, ENNReal.ofReal (‖u‖ ^ 2) ∂(P x) ∂(μ.map Prod.swap).fst :=
      lintegral_mono_ae (hP2_ae.mono fun x hx ↦ lintegral_optimalDenoiser_add_le hx hσ)
    have hrhs : ∫⁻ x : X, ∫⁻ u : E, ENNReal.ofReal (‖u‖ ^ 2) ∂(P x) ∂(μ.map Prod.swap).fst =
        ∫⁻ p : E × X, ‖‖p.1‖ ^ 2‖ₑ ∂μ := by
      have hm_u : Measurable (fun r : X × E ↦ ENNReal.ofReal (‖r.2‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_snd.norm.pow_const 2)
      calc ∫⁻ x : X, ∫⁻ u : E, ENNReal.ofReal (‖u‖ ^ 2) ∂(P x) ∂(μ.map Prod.swap).fst
          = ∫⁻ r : X × E, ENNReal.ofReal (‖r.2‖ ^ 2) ∂(μ.map Prod.swap) :=
            Measure.lintegral_condKernel (ρ := μ.map Prod.swap) hm_u
        _ = ∫⁻ p : E × X, ENNReal.ofReal (‖p.1‖ ^ 2) ∂μ := by
            rw [lintegral_map hm_u measurable_swap]; rfl
        _ = ∫⁻ p : E × X, ‖‖p.1‖ ^ 2‖ₑ ∂μ := by
            refine lintegral_congr fun p ↦ (Real.eNorm_of_nonneg (sq_nonneg _)).symm
    rw [HasFiniteIntegral, hlin1]
    exact hle.trans_lt (hrhs ▸ hμ2.hasFiniteIntegral)
  have hμ2_prod : Integrable (fun q : (E × X) × E ↦ ‖q.1.1‖ ^ 2) (μ.prod γ) := hμ2.comp_fst γ
  have hopt_int : Integrable (fun q : (E × X) × E ↦ ‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod γ) :=
    ((hopt_sq_int.const_mul 2).add (hμ2_prod.const_mul 2)).mono'
      ((hm_shift_opt.sub measurable_fst.fst).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_sub_le (D_opt (q.1.1 + q.2, q.1.2)) q.1.1,
          sq_nonneg (‖D_opt (q.1.1 + q.2, q.1.2)‖ - ‖q.1.1‖),
          norm_nonneg (D_opt (q.1.1 + q.2, q.1.2) - q.1.1)])
  have hdiff_int : Integrable
      (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ^ 2)
      (μ.prod γ) :=
    ((hD_int.const_mul 2).add (hopt_int.const_mul 2)).mono'
      ((hm_shift_D.sub hm_shift_opt).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖ ≤
            ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ + ‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖ := by
          simpa [sub_sub_sub_cancel_right] using
            norm_sub_le (D (q.1.1 + q.2, q.1.2) - q.1.1) (D_opt (q.1.1 + q.2, q.1.2) - q.1.1)
        nlinarith [norm_nonneg (D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)),
          sq_nonneg (‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ - ‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖)])
  have hm_cross : Measurable (fun q : (E × X) × E ↦
      ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1, D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) :=
    continuous_inner.measurable.comp
      ((hm_shift_opt.sub measurable_fst.fst).prodMk (hm_shift_D.sub hm_shift_opt))
  have hcross_int : Integrable (fun q : (E × X) × E ↦
      ⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
        D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫) (μ.prod γ) :=
    (hopt_int.add hdiff_int).mono' hm_cross.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by
        nlinarith [sq_nonneg (‖D_opt (q.1.1 + q.2, q.1.2) - q.1.1‖ -
          ‖D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)‖)]))
  have horth : (∫ p, ∫ η,
      ⟪D_opt (p.1 + η, p.2) - p.1, D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)⟫ ∂γ ∂μ) = 0 := by
    let g : X × E → ℝ := fun r ↦ ∫ η,
      ⟪D_opt (r.2 + η, r.1) - r.2, D (r.2 + η, r.1) - D_opt (r.2 + η, r.1)⟫ ∂γ
    have hm_cross_sw : StronglyMeasurable (fun q : (X × E) × E ↦
        ⟪D_opt (q.1.2 + q.2, q.1.1) - q.1.2,
          D (q.1.2 + q.2, q.1.1) - D_opt (q.1.2 + q.2, q.1.1)⟫) :=
      (hm_cross.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd)
        ).stronglyMeasurable
    have hm_g : StronglyMeasurable g := hm_cross_sw.integral_prod_right
    have hg_int : Integrable g (μ.map Prod.swap) :=
      (integrable_map_measure hm_g.aestronglyMeasurable measurable_swap.aemeasurable).mpr
        hcross_int.integral_prod_left
    let G_slice : X → E × E → ℝ≥0∞ := fun x q ↦
      ‖⟪condOptimalDenoiser P σ (q.1 + q.2) x - q.1,
        D (q.1 + q.2, x) - condOptimalDenoiser P σ (q.1 + q.2) x⟫‖ₑ
    have hm_Gx : ∀ x : X, Measurable (G_slice x) := fun x ↦
      (continuous_inner.measurable.comp
        ((((measurable_optimalDenoiser (P x) σ).comp
          (measurable_fst.add measurable_snd)).sub measurable_fst).prodMk
          (((hD_meas.comp ((measurable_fst.add measurable_snd).prodMk measurable_const))).sub
            ((measurable_optimalDenoiser (P x) σ).comp
              (measurable_fst.add measurable_snd))))).eNorm
    have hm_Gtot : Measurable (Function.uncurry fun (r : X × E) (η : E) ↦
        ‖⟪D_opt (r.2 + η, r.1) - r.2,
          D (r.2 + η, r.1) - D_opt (r.2 + η, r.1)⟫‖ₑ) :=
      (hm_cross.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd)).eNorm
    have hm_Ginner : Measurable (Function.uncurry fun (x : X) (u : E) ↦ ∫⁻ η : E,
        ‖⟪D_opt (u + η, x) - u,
          D (u + η, x) - D_opt (u + η, x)⟫‖ₑ ∂γ) :=
      hm_Gtot.lintegral_kernel_prod_right (κ := ProbabilityTheory.Kernel.const (X × E) γ)
    have hm_outer : Measurable (fun x : X ↦ ∫⁻ q : E × E, G_slice x q ∂((P x).prod γ)) := by
      have heq : (fun x : X ↦ ∫⁻ q : E × E, G_slice x q ∂((P x).prod γ)) =
          fun x : X ↦ ∫⁻ u : E, ∫⁻ η : E,
            ‖⟪condOptimalDenoiser P σ (u + η) x - u,
              D (u + η, x) - condOptimalDenoiser P σ (u + η) x⟫‖ₑ ∂γ ∂(P x) :=
        funext fun x ↦ lintegral_prod _ (hm_Gx x).aemeasurable
      rw [heq]
      exact hm_Ginner.lintegral_kernel_prod_right
    have hfin_ae : ∀ᵐ x ∂(μ.map Prod.swap).fst,
        (∫⁻ q : E × E, G_slice x q ∂((P x).prod γ)) < ⊤ := by
      refine ae_lt_top hm_outer ?_
      have htot : (∫⁻ x : X, ∫⁻ q : E × E, G_slice x q ∂((P x).prod γ)
            ∂(μ.map Prod.swap).fst) =
          ∫⁻ q : (E × X) × E,
            ‖⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
              D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫‖ₑ ∂(μ.prod γ) := by
        calc (∫⁻ x : X, ∫⁻ q : E × E, G_slice x q ∂((P x).prod γ) ∂(μ.map Prod.swap).fst)
            = ∫⁻ x : X, ∫⁻ u : E, ∫⁻ η : E,
                ‖⟪D_opt (u + η, x) - u, D (u + η, x) - D_opt (u + η, x)⟫‖ₑ ∂γ ∂(P x)
                ∂(μ.map Prod.swap).fst := by
              refine lintegral_congr fun x ↦ lintegral_prod _ (hm_Gx x).aemeasurable
          _ = ∫⁻ r : X × E, ∫⁻ η : E,
                ‖⟪D_opt (r.2 + η, r.1) - r.2,
                  D (r.2 + η, r.1) - D_opt (r.2 + η, r.1)⟫‖ₑ ∂γ ∂(μ.map Prod.swap) :=
              Measure.lintegral_condKernel (ρ := μ.map Prod.swap) hm_Ginner
          _ = ∫⁻ p : E × X, ∫⁻ η : E,
                ‖⟪D_opt (p.1 + η, p.2) - p.1,
                  D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)⟫‖ₑ ∂γ ∂μ := by
              have hm_Ginner' : Measurable (fun r : X × E ↦ ∫⁻ η : E,
                  ‖⟪D_opt (r.2 + η, r.1) - r.2,
                    D (r.2 + η, r.1) - D_opt (r.2 + η, r.1)⟫‖ₑ ∂γ) := hm_Ginner
              rw [lintegral_map hm_Ginner' measurable_swap]; rfl
          _ = ∫⁻ q : (E × X) × E,
                ‖⟪D_opt (q.1.1 + q.2, q.1.2) - q.1.1,
                  D (q.1.1 + q.2, q.1.2) - D_opt (q.1.1 + q.2, q.1.2)⟫‖ₑ ∂(μ.prod γ) :=
              (lintegral_prod _ hm_cross.eNorm.aemeasurable).symm
      rw [htot]
      exact hcross_int.hasFiniteIntegral.ne
    have hinner_zero : ∀ᵐ x ∂(μ.map Prod.swap).fst, ∫ u : E, g (x, u) ∂(P x) = 0 := by
      filter_upwards [hP2_ae, hfin_ae] with x hx hxfin
      have hm_sub : Measurable (fun q : E × E ↦
          ⟪optimalDenoiser (P x) σ (q.1 + q.2) - q.1,
            D (q.1 + q.2, x) - optimalDenoiser (P x) σ (q.1 + q.2)⟫) :=
        continuous_inner.measurable.comp
          ((((measurable_optimalDenoiser (P x) σ).comp
            (measurable_fst.add measurable_snd)).sub measurable_fst).prodMk
            (((hD_meas.comp ((measurable_fst.add measurable_snd).prodMk measurable_const))).sub
              ((measurable_optimalDenoiser (P x) σ).comp
                (measurable_fst.add measurable_snd))))
      have hcross_x : Integrable (fun q : E × E ↦
          ⟪optimalDenoiser (P x) σ (q.1 + q.2) - q.1,
            D (q.1 + q.2, x) - optimalDenoiser (P x) σ (q.1 + q.2)⟫) ((P x).prod γ) :=
        ⟨hm_sub.aestronglyMeasurable, hxfin⟩
      exact integral_inner_optimalDenoiser_add_eq_zero hx hσ
        (hD_meas.comp (measurable_id.prodMk measurable_const)) hcross_x
    calc (∫ p, ∫ η,
          ⟪D_opt (p.1 + η, p.2) - p.1, D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)⟫ ∂γ ∂μ)
        = ∫ r : X × E, g r ∂(μ.map Prod.swap) :=
          (integral_map measurable_swap.aemeasurable hm_g.aestronglyMeasurable).symm
      _ = ∫ x : X, ∫ u : E, g (x, u) ∂(P x) ∂(μ.map Prod.swap).fst :=
          (Measure.integral_condKernel (ρ := μ.map Prod.swap) hg_int).symm
      _ = 0 := integral_eq_zero_of_ae hinner_zero
  have hexcess := denoisingLoss_sub_eq_norm_sub_sq_prod hD_int hopt_int hdiff_int hcross_int horth
  exact ⟨hexcess, by
    have hnn : 0 ≤ ∫ p, ∫ η, ‖D (p.1 + η, p.2) - D_opt (p.1 + η, p.2)‖ ^ 2 ∂γ ∂μ :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith⟩

/-- **Unconditional optimal denoiser characterization (`lem:Dformula`)**: for any probability
measure $\nu$ on $E$ with finite second moment $\mathbb{E}_\nu[\|u\|^2] < \infty$ and any
$\sigma \ne 0$, the posterior expectation $D_{\mathrm{opt}}(w) = \mathrm{optimalDenoiser}\ \nu\
\sigma\ w$ belongs to $L^2(\nu \otimes \mathcal{N}(0, \sigma^2 I))$ and minimizes the
unconditional denoising loss $\mathcal{J}_{\mathrm{uncond}}$ over all measurable $L^2$ denoisers
$D : E \to E$, satisfying
$$\mathcal{J}_{\mathrm{uncond}}(D) - \mathcal{J}_{\mathrm{uncond}}(D_{\mathrm{opt}}) =
  \mathbb{E}_{u \sim \nu}\mathbb{E}_{\eta \sim \mathcal{N}(0, \sigma^2 I)}
  [\|D(u + \eta) - D_{\mathrm{opt}}(u + \eta)\|^2] \ge 0.$$ -/
theorem lem_Dformula {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) ν)
    {σ : ℝ} (hσ : σ ≠ 0) {D : E → E} (hD_meas : Measurable D)
    (hD_int : Integrable (fun q : E × E ↦ ‖D (q.1 + q.2) - q.1‖ ^ 2)
      (ν.prod (gaussianNoiseMeasure E σ))) :
    let D_opt : E → E := optimalDenoiser ν σ
    uncondDenoisingLoss ν (gaussianNoiseMeasure E σ) D -
        uncondDenoisingLoss ν (gaussianNoiseMeasure E σ) D_opt =
      ∫ u, ∫ η, ‖D (u + η) - D_opt (u + η)‖ ^ 2 ∂gaussianNoiseMeasure E σ ∂ν ∧
      uncondDenoisingLoss ν (gaussianNoiseMeasure E σ) D_opt ≤
        uncondDenoisingLoss ν (gaussianNoiseMeasure E σ) D := by
  intro D_opt
  let γ := gaussianNoiseMeasure E σ
  have hD_opt_meas : Measurable D_opt := measurable_optimalDenoiser ν σ
  have hm_shift_opt : Measurable (fun q : E × E ↦ D_opt (q.1 + q.2)) :=
    hD_opt_meas.comp (measurable_fst.add measurable_snd)
  have hm_shift_D : Measurable (fun q : E × E ↦ D (q.1 + q.2)) :=
    hD_meas.comp (measurable_fst.add measurable_snd)
  have hopt_sq_int : Integrable (fun q : E × E ↦ ‖D_opt (q.1 + q.2)‖ ^ 2) (ν.prod γ) := by
    refine ⟨(hm_shift_opt.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (hm_shift_opt.norm.pow_const 2).eNorm.aemeasurable]
    have hlin : ∫⁻ u : E, ∫⁻ η : E, ‖‖D_opt (u + η)‖ ^ 2‖ₑ ∂γ ∂ν =
        ∫⁻ u : E, ∫⁻ η : E, ENNReal.ofReal (‖D_opt (u + η)‖ ^ 2) ∂γ ∂ν := by
      refine lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ Real.eNorm_of_nonneg (sq_nonneg _)
    rw [hlin]
    have hrhs : ∫⁻ u : E, ENNReal.ofReal (‖u‖ ^ 2) ∂ν = ∫⁻ u : E, ‖‖u‖ ^ 2‖ₑ ∂ν :=
      lintegral_congr fun _ ↦ (Real.eNorm_of_nonneg (sq_nonneg _)).symm
    exact (lintegral_optimalDenoiser_add_le hν2 hσ).trans_lt (hrhs ▸ hν2.hasFiniteIntegral)
  have hν2_prod : Integrable (fun q : E × E ↦ ‖q.1‖ ^ 2) (ν.prod γ) := hν2.comp_fst γ
  have hopt_int : Integrable (fun q : E × E ↦ ‖D_opt (q.1 + q.2) - q.1‖ ^ 2) (ν.prod γ) :=
    ((hopt_sq_int.const_mul 2).add (hν2_prod.const_mul 2)).mono'
      ((hm_shift_opt.sub measurable_fst).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_sub_le (D_opt (q.1 + q.2)) q.1,
          sq_nonneg (‖D_opt (q.1 + q.2)‖ - ‖q.1‖), norm_nonneg (D_opt (q.1 + q.2) - q.1)])
  have hdiff_int : Integrable (fun q : E × E ↦ ‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ^ 2)
      (ν.prod γ) :=
    ((hD_int.const_mul 2).add (hopt_int.const_mul 2)).mono'
      ((hm_shift_D.sub hm_shift_opt).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ≤
            ‖D (q.1 + q.2) - q.1‖ + ‖D_opt (q.1 + q.2) - q.1‖ := by
          simpa [sub_sub_sub_cancel_right] using
            norm_sub_le (D (q.1 + q.2) - q.1) (D_opt (q.1 + q.2) - q.1)
        nlinarith [norm_nonneg (D (q.1 + q.2) - D_opt (q.1 + q.2)),
          sq_nonneg (‖D (q.1 + q.2) - q.1‖ - ‖D_opt (q.1 + q.2) - q.1‖)])
  have hm_cross : Measurable (fun q : E × E ↦
      ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫) :=
    continuous_inner.measurable.comp
      ((hm_shift_opt.sub measurable_fst).prodMk (hm_shift_D.sub hm_shift_opt))
  have hcross_int : Integrable
      (fun q : E × E ↦ ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫)
      (ν.prod γ) :=
    (hopt_int.add hdiff_int).mono' hm_cross.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by
        nlinarith [sq_nonneg (‖D_opt (q.1 + q.2) - q.1‖ - ‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖)]))
  have horth := integral_inner_optimalDenoiser_add_eq_zero hν2 hσ hD_meas hcross_int
  have hexcess : uncondDenoisingLoss ν γ D - uncondDenoisingLoss ν γ D_opt =
      ∫ u, ∫ η, ‖D (u + η) - D_opt (u + η)‖ ^ 2 ∂γ ∂ν := by
    rw [uncondDenoisingLoss_def, uncondDenoisingLoss_def, ← integral_prod _ hD_int,
      ← integral_prod _ hopt_int, ← integral_prod _ hdiff_int]
    rw [← integral_prod _ hcross_int] at horth
    have hpt : ∀ q : E × E, ‖D (q.1 + q.2) - q.1‖ ^ 2 =
        (‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ^ 2 +
          2 * ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫) +
          ‖D_opt (q.1 + q.2) - q.1‖ ^ 2 := fun q ↦ by
      have : D (q.1 + q.2) - q.1 =
          (D (q.1 + q.2) - D_opt (q.1 + q.2)) + (D_opt (q.1 + q.2) - q.1) := by abel
      rw [this, norm_add_sq_real, real_inner_comm (D _ - D_opt _) (D_opt _ - _)]
    have h12 : Integrable (fun q : E × E ↦
        ‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ^ 2 +
          2 * ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫) (ν.prod γ) :=
      hdiff_int.add (hcross_int.const_mul 2)
    have hsplit : (∫ q : E × E, ‖D (q.1 + q.2) - q.1‖ ^ 2 ∂(ν.prod γ)) =
        (∫ q : E × E,
          (‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ^ 2 +
            2 * ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫) ∂(ν.prod γ)) +
          ∫ q : E × E, ‖D_opt (q.1 + q.2) - q.1‖ ^ 2 ∂(ν.prod γ) := by
      simp_rw [hpt]
      exact integral_add h12 hopt_int
    have hsplit1 : (∫ q : E × E,
        (‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ^ 2 +
          2 * ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫) ∂(ν.prod γ)) =
        (∫ q : E × E, ‖D (q.1 + q.2) - D_opt (q.1 + q.2)‖ ^ 2 ∂(ν.prod γ)) +
          2 * ∫ q : E × E, ⟪D_opt (q.1 + q.2) - q.1, D (q.1 + q.2) - D_opt (q.1 + q.2)⟫
            ∂(ν.prod γ) := by
      rw [integral_add hdiff_int (hcross_int.const_mul 2), integral_const_mul]
    rw [hsplit, hsplit1, horth, mul_zero, add_zero, add_sub_cancel_right]
  exact ⟨hexcess, by
    have hnn : 0 ≤ ∫ u, ∫ η, ‖D (u + η) - D_opt (u + η)‖ ^ 2 ∂γ ∂ν :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith⟩

end Papers.arxiv_2409_18359
