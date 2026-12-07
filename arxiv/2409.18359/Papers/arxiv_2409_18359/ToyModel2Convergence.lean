module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v2), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.Kirszbraun
public import Papers.arxiv_2409_18359.ToyModel2CircleMass
public import Papers.arxiv_2409_18359.BayesOptimalDenoiser

/-!
# Toy Model 2: Kirszbraun Denoiser Extension and Non-Collapse Convergence

This module continues `Papers/arxiv_2409_18359/ToyModel2CircleMass.lean` to formalize the
probabilistic non-collapse theorem (SI Proposition 2.8, and its Kirszbraun
extension step from `Arxiv2/06SL.tex`, SI §2.3.3 and §2.4.5) of
`arXiv:2409.18359v2` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2409_18359.toy2PosteriorWeight`,
  `Papers.arxiv_2409_18359.toy2LimitPointwiseLoss`,
  `Papers.arxiv_2409_18359.toy2EmpiricalPointwiseLoss`,
  `Papers.arxiv_2409_18359.toy2LimitDenoisingLoss`,
  `Papers.arxiv_2409_18359.toy2EmpiricalDenoisingLoss`: normalized posterior weights and
  pointwise/integrated conditional denoising objectives under $\mu$ and $\mu^{(k)}$.
* `Papers.arxiv_2409_18359.IsToy2AdmissibleDenoiser`,
  `Papers.arxiv_2409_18359.IsToy2ConstrainedDenoiser`: $L^\ast$-Lipschitz, unit-ball-valued
  admissible denoisers and empirical constrained minimizers $D^{(k)}$.
* `Papers.arxiv_2409_18359.toy2LimitPointwiseLoss_sub_opt`: pointwise $L^2$-orthogonality
  (SI Lemma 2.11).
* `Papers.arxiv_2409_18359.abs_integral_toy2EmpiricalPointwiseLoss_sub_limit_le`,
  `Papers.arxiv_2409_18359.exists_toy2_kirszbraun_extension`: period-decomposition loss gap and
  Kirszbraun extension of $D_{\mathrm{opt}}|_{A_\delta}$ to an admissible denoiser.
* `Papers.arxiv_2409_18359.toy2_constrainedDenoiser_sub_limitOpt_l2_le`,
  `Papers.arxiv_2409_18359.prop_toy2_prob`: finite-$k$ $L^2$ error bound against
  $D_{\mathrm{opt}}$ and $\tilde{D}^{(k)}$ and uniform asymptotic non-collapse (SI Proposition 2.8).
* `Papers.arxiv_2409_18359.toy2Convergence_nonvacuity`: joint intended-domain non-vacuity
  witnesses for `IsToy2ConstrainedDetMinimizer` and `IsToy2ConstrainedDenoiser`.

## Source correspondence

* SI Lemma 2.11: `toy2LimitPointwiseLoss_sub_opt`.
* SI Corollary 2.25 (`\label{cor:g-Lip}`, Kirszbraun step): `exists_toy2_kirszbraun_extension`.
* SI Proposition 2.8: `toy2_constrainedDenoiser_sub_limitOpt_l2_le`,
  `prop_toy2_prob`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Real Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 9. SI Proposition 2.8 (`prop:toy2-prob`): Kirszbraun & Non-Collapse -/

/-- Normalized posterior weight `p_{\mathrm{post}}(u \mid w, \sigma)` of `u \in \mathbb{S}^1`
given noisy observation `w \in ℝ²`. -/
def toy2PosteriorWeight (σ : ℝ) (w u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)⁻¹ *
    Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))

theorem toy2PosteriorWeight_nonneg (σ : ℝ) (w u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ toy2PosteriorWeight σ w u :=
  mul_nonneg (inv_nonneg.mpr (toy2_posterior_denom_pos_circle w σ).le) (Real.exp_pos _).le

theorem integral_toy2PosteriorWeight (σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ u, toy2PosteriorWeight σ w u ∂toy2CircleMeasure = 1 := by
  unfold toy2PosteriorWeight
  rw [integral_const_mul, inv_mul_cancel₀ (toy2_posterior_denom_pos_circle w σ).ne']

theorem integral_toy2PosteriorWeight_smul (σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    ∫ u, toy2PosteriorWeight σ w u • u ∂toy2CircleMeasure = toy2LimitOptDenoiser w h σ := by
  rw [toy2LimitOptDenoiser_def]; unfold toy2PosteriorWeight; simp_rw [mul_smul]; rw [integral_smul]

/-- Pointwise conditional denoising loss at noisy state `w \in ℝ²` under the limit law `\mu`. -/
def toy2LimitPointwiseLoss (σ : ℝ) (d w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ u, toy2PosteriorWeight σ w u * ‖d - u‖ ^ 2 ∂toy2CircleMeasure

/-- Pointwise conditional denoising loss at noisy state `w \in ℝ²` and shift `h \in [0, 1]`
under the empirical law `\mu^{(k)}`. -/
def toy2EmpiricalPointwiseLoss (k : ℕ) (σ : ℝ) (d w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ :=
  toy2PosteriorWeight σ w (circleOscillatoryS k h) * ‖d - circleOscillatoryS k h‖ ^ 2

/-- Limiting conditional denoising loss `\mathcal{J}(D, \sigma)` under
`(w, h) ~ \mu_\sigma \otimes \mathcal{U}([0, 1])`. -/
def toy2LimitDenoisingLoss (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ w, (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w)
    ∂(toy2GaussianConvolution toy2CircleMeasure σ)

/-- Empirical conditional denoising loss `\mathcal{J}^{(k)}(D, \sigma)` at wavenumber `k`. -/
def toy2EmpiricalDenoisingLoss (k : ℕ) (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ w, (∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h)
    ∂(toy2GaussianConvolution toy2CircleMeasure σ)

/-- Admissible `L*`-Lipschitz conditional denoiser bounded in norm by `1` on the unit-circle
support (Hypothesis 2.2). -/
def IsToy2AdmissibleDenoiser (L_star : ℝ≥0)
    (D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ w₁ w₂ h₁ h₂, ‖D w₁ h₁ - D w₂ h₂‖ ≤ (L_star : ℝ) * (‖w₁ - w₂‖ + |h₁ - h₂|)) ∧
    (∀ w h, ‖D w h‖ ≤ 1)

/-- Constrained `L*`-Lipschitz empirical denoiser `D^{(k)}` minimizing
`toy2EmpiricalDenoisingLoss k σ` over `IsToy2AdmissibleDenoiser L_star`. -/
def IsToy2ConstrainedDenoiser (k : ℕ) (L_star : ℝ≥0) (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsToy2AdmissibleDenoiser L_star D ∧
    ∀ D' : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2),
      IsToy2AdmissibleDenoiser L_star D' →
        toy2EmpiricalDenoisingLoss k σ D ≤ toy2EmpiricalDenoisingLoss k σ D'

/-- Joint continuity of any admissible `L*`-Lipschitz denoiser `D`. -/
theorem IsToy2AdmissibleDenoiser.continuous {L_star : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ D p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (2 * ((L_star : ℝ) + 1)), div_pos hε (by positivity), fun p hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hw : ‖p.1 - p₀.1‖ < ε / (2 * ((L_star : ℝ) + 1)) := by
    simpa [dist_eq_norm] using (le_max_left _ _).trans_lt hp
  have hh : |p.2 - p₀.2| < ε / (2 * ((L_star : ℝ) + 1)) := by
    simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hp
  rw [dist_eq_norm]
  calc ‖D p.1 p.2 - D p₀.1 p₀.2‖
      ≤ (L_star : ℝ) * (‖p.1 - p₀.1‖ + |p.2 - p₀.2|) := hD.1 p.1 p₀.1 p.2 p₀.2
    _ ≤ ((L_star : ℝ) + 1) * (‖p.1 - p₀.1‖ + |p.2 - p₀.2|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < ((L_star : ℝ) + 1) *
          (ε / (2 * ((L_star : ℝ) + 1)) + ε / (2 * ((L_star : ℝ) + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add hw hh) (by positivity)
    _ = ε := by field_simp; ring

private lemma toy2GaussianConvolution_circle_eq_withDensity {σ : ℝ} (hσ : σ ≠ 0) :
    toy2GaussianConvolution toy2CircleMeasure σ =
      volume.withDensity (fun w ↦ ENNReal.ofReal
        (gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ *
          ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)) := by
  set c := gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ
  have hc_pos : 0 < c := gaussianNormConst_pos (EuclideanSpace ℝ (Fin 2)) hσ
  have hadd_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 + p.2) := measurable_fst.add measurable_snd
  ext s hs
  rw [toy2GaussianConvolution_def, Measure.map_apply hadd_m hs,
    Measure.prod_apply (hadd_m hs), withDensity_apply _ hs]
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 2),
      toy2GaussianMeasure σ (Prod.mk u ⁻¹' ((fun p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ⁻¹' s)) =
      ∫⁻ w in s, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) ∂volume := by
    intro u
    have hmap : ((gaussianNoiseMeasure (EuclideanSpace ℝ (Fin 2)) σ).map (fun η ↦ u + η)) s =
        toy2GaussianMeasure σ (Prod.mk u ⁻¹' ((fun p : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ⁻¹' s)) := by
      rw [Measure.map_apply (measurable_const_add u) hs]; rfl
    rw [← hmap, gaussianNoiseMeasure_map_add u hσ, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun w _ ↦ ?_
    rw [gaussianWeight_def, norm_sub_rev]
  simp_rw [hinner]
  have hmeas : AEMeasurable (Function.uncurry fun (u w : EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))))
      (toy2CircleMeasure.prod (volume.restrict s)) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_snd.sub continuous_fst).norm.pow 2).neg.div_const _)))).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  refine setLIntegral_congr_fun hs fun w _ ↦ ?_
  have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) toy2CircleMeasure :=
    (Integrable.of_mem_Icc 0 1 (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))).aemeasurable
      (ae_of_all _ fun u ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))⟩)).const_mul c
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_u
    (ae_of_all _ fun u ↦ mul_nonneg hc_pos.le (Real.exp_pos _).le)]

private lemma lintegral_toy2GaussianMeasure_add {σ : ℝ} (hσ : σ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : Continuous g) :
    ∫⁻ η, ENNReal.ofReal (g (u + η)) ∂(toy2GaussianMeasure σ) =
      ∫⁻ w, ENNReal.ofReal (gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ *
        Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * g w) ∂volume := by
  set c := gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ
  have hc_pos : 0 < c := gaussianNormConst_pos (EuclideanSpace ℝ (Fin 2)) hσ
  have hg : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (g w)) :=
    (ENNReal.continuous_ofReal.comp hg_cont).measurable
  have hgw_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (c * gaussianWeight σ u w)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_gaussianWeight_right σ u))).measurable
  change ∫⁻ η, ENNReal.ofReal (g (u + η))
      ∂(gaussianNoiseMeasure (EuclideanSpace ℝ (Fin 2)) σ) = _
  rw [← lintegral_map hg (measurable_const_add u), gaussianNoiseMeasure_map_add u hσ,
    lintegral_withDensity_eq_lintegral_mul _ hgw_m hg]
  refine lintegral_congr fun w ↦ ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (gaussianWeight_pos _ _ _).le),
    gaussianWeight_def, norm_sub_rev]

/-- Exact denoising expectation identity for `toy2EmpiricalDenoisingLoss` (`\mathcal{J}^{(k)}`):
for every `\sigma \ne 0` and admissible `D`,
`\mathcal{J}^{(k)}(D, \sigma) =
  \mathbb{E}_{h \sim \mathcal{U}([0,1]),\, \eta \sim \mathcal{N}(0, \sigma^2 I_2)}
    [\|D(S^{(k)}(h) + \eta, h) - S^{(k)}(h)\|^2]`. -/
theorem toy2EmpiricalDenoisingLoss_eq_expectation {L_star : ℝ≥0} (k : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    toy2EmpiricalDenoisingLoss k σ D =
      ∫ h in (0 : ℝ)..1, ∫ η,
        ‖D (circleOscillatoryS k h + η) h - circleOscillatoryS k h‖ ^ 2
        ∂(toy2GaussianMeasure σ) := by
  set c := gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ
  have hc_pos : 0 < c := gaussianNormConst_pos (EuclideanSpace ℝ (Fin 2)) hσ
  have hcont_D : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ D p.1 p.2) := hD.continuous
  have hden_cont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) =
        fun w ↦ ∫ t in (0 : ℝ)..1, Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)) :=
      funext fun w ↦ integral_toy2CircleMeasure (by fun_prop)
    rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w t ↦ Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)))
      (by fun_prop) 0 1
  have hcont_emp : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      toy2EmpiricalPointwiseLoss k σ (D p.1 p.2) p.1 p.2) := by
    unfold toy2EmpiricalPointwiseLoss toy2PosteriorWeight
    exact (((hden_cont.comp continuous_fst).inv₀ fun p ↦
        (toy2_posterior_denom_pos_circle p.1 σ).ne').mul
      (Real.continuous_exp.comp (((continuous_fst.sub
        ((continuous_circleOscillatoryS k).comp continuous_snd)).norm.pow 2).neg.div_const _))).mul
      ((hcont_D.sub ((continuous_circleOscillatoryS k).comp continuous_snd)).norm.pow 2)
  have hcont_F : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_emp 0 1
  have hF_nn : ∀ w, 0 ≤ ∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h := fun w ↦
    intervalIntegral.integral_nonneg zero_le_one fun h _ ↦
      mul_nonneg (toy2PosteriorWeight_nonneg σ w _) (sq_nonneg _)
  have hcont_rhs_in : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ‖D (circleOscillatoryS k p.1 + p.2) p.1 - circleOscillatoryS k p.1‖ ^ 2) :=
    ((hcont_D.comp (((continuous_circleOscillatoryS k).comp continuous_fst).add continuous_snd
      |>.prodMk continuous_fst)).sub
      ((continuous_circleOscillatoryS k).comp continuous_fst)).norm.pow 2
  have hL :
      (∫⁻ w, ENNReal.ofReal (∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ)) =
      ∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ η,
        ENNReal.ofReal (‖D (circleOscillatoryS k h + η) h - circleOscillatoryS k h‖ ^ 2)
        ∂(toy2GaussianMeasure σ) ∂volume := by
    have hdens_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal
        (c * ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul hden_cont)).measurable
    have hF_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal
        (∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h)) :=
      (ENNReal.continuous_ofReal.comp hcont_F).measurable
    have hconv : toy2GaussianConvolution toy2CircleMeasure σ = volume.withDensity (fun w ↦
        ENNReal.ofReal (c * ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)) :=
      toy2GaussianConvolution_circle_eq_withDensity hσ
    rw [hconv, lintegral_withDensity_eq_lintegral_mul _ hdens_m hF_m]
    have hstep1 : ∀ w : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (c * ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) *
          ENNReal.ofReal (∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h) =
        ∫⁻ h in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal
          (c * Real.exp (-‖w - circleOscillatoryS k h‖ ^ 2 / (2 * σ ^ 2)) *
            ‖D w h - circleOscillatoryS k h‖ ^ 2) ∂volume := fun w ↦ by
      have hint_h : IntegrableOn (fun h ↦ toy2EmpiricalPointwiseLoss k σ (D w h) w h)
          (Set.Ioc 0 1) volume :=
        (hcont_emp.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
      have hm_emp : Measurable (fun h : ℝ ↦
          ENNReal.ofReal (toy2EmpiricalPointwiseLoss k σ (D w h) w h)) :=
        (ENNReal.continuous_ofReal.comp
          (hcont_emp.comp (continuous_const.prodMk continuous_id))).measurable
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun h ↦
          mul_nonneg (toy2PosteriorWeight_nonneg σ w _) (sq_nonneg _)),
        ← lintegral_const_mul _ hm_emp]
      refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
      have hZ := toy2_posterior_denom_pos_circle w σ
      rw [← ENNReal.ofReal_mul (mul_nonneg hc_pos.le hZ.le)]
      congr 1; unfold toy2EmpiricalPointwiseLoss toy2PosteriorWeight
      set Z := ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure
      calc c * Z * (Z⁻¹ * Real.exp (-‖w - circleOscillatoryS k h‖ ^ 2 / (2 * σ ^ 2)) *
              ‖D w h - circleOscillatoryS k h‖ ^ 2)
          = c * (Z * Z⁻¹) * Real.exp (-‖w - circleOscillatoryS k h‖ ^ 2 / (2 * σ ^ 2)) *
              ‖D w h - circleOscillatoryS k h‖ ^ 2 := by ring
        _ = c * Real.exp (-‖w - circleOscillatoryS k h‖ ^ 2 / (2 * σ ^ 2)) *
              ‖D w h - circleOscillatoryS k h‖ ^ 2 := by rw [mul_inv_cancel₀ hZ.ne', mul_one]
    simp only [Pi.mul_apply]; simp_rw [hstep1]
    have hswap_meas : AEMeasurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) ↦
        ENNReal.ofReal (c * Real.exp (-‖w - circleOscillatoryS k h‖ ^ 2 / (2 * σ ^ 2)) *
          ‖D w h - circleOscillatoryS k h‖ ^ 2))
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Set.Ioc 0 1))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.mul (Real.continuous_exp.comp
        (((continuous_fst.sub ((continuous_circleOscillatoryS k).comp continuous_snd)).norm.pow 2
          ).neg.div_const _))).mul
        ((hcont_D.sub ((continuous_circleOscillatoryS k).comp continuous_snd)).norm.pow 2)
        )).aemeasurable
    rw [lintegral_lintegral_swap hswap_meas]
    refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦
      (lintegral_toy2GaussianMeasure_add hσ (circleOscillatoryS k h)
        (((hcont_D.comp (continuous_id.prodMk continuous_const)).sub
          continuous_const).norm.pow 2)).symm
  have hRHS_eq : (∫ h in (0 : ℝ)..1, ∫ η,
        ‖D (circleOscillatoryS k h + η) h - circleOscillatoryS k h‖ ^ 2 ∂(toy2GaussianMeasure σ)) =
      (∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ η,
        ENNReal.ofReal (‖D (circleOscillatoryS k h + η) h - circleOscillatoryS k h‖ ^ 2)
        ∂(toy2GaussianMeasure σ) ∂volume).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        hcont_rhs_in.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
    have hint_η : Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦
        ‖D (circleOscillatoryS k h + η) h - circleOscillatoryS k h‖ ^ 2)
        (toy2GaussianMeasure σ) :=
      Integrable.of_mem_Icc 0 4
        (hcont_rhs_in.comp (continuous_const.prodMk continuous_id)).aemeasurable
        (ae_of_all _ fun η ↦ ⟨sq_nonneg _, by
          have h1 := hD.2 (circleOscillatoryS k h + η) h
          have h2 := norm_circleOscillatoryS k h
          have htri : ‖D (circleOscillatoryS k h + η) h - circleOscillatoryS k h‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith)
          nlinarith [norm_nonneg (D (circleOscillatoryS k h + η) h - circleOscillatoryS k h)]⟩)
    simpa using ofReal_integral_eq_lintegral_ofReal hint_η (ae_of_all _ fun _ ↦ sq_nonneg _)
  rw [toy2EmpiricalDenoisingLoss, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF_nn)
    hcont_F.aestronglyMeasurable, hL, hRHS_eq]

/-- Exact denoising expectation identity for `toy2LimitDenoisingLoss` (`\mathcal{J}`):
for every `\sigma \ne 0` and admissible `D`,
`\mathcal{J}(D, \sigma) =
  \mathbb{E}_{u \sim \mathcal{U}(\mathbb{S}^1),\, h \sim \mathcal{U}([0,1]),\,
    \eta \sim \mathcal{N}(0, \sigma^2 I_2)}[\|D(u + \eta, h) - u\|^2]`. -/
theorem toy2LimitDenoisingLoss_eq_expectation {L_star : ℝ≥0} {σ : ℝ} (hσ : σ ≠ 0)
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    toy2LimitDenoisingLoss σ D =
      ∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
        ‖D (u + η) h - u‖ ^ 2 ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure := by
  set c := gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ
  have hc_pos : 0 < c := gaussianNormConst_pos (EuclideanSpace ℝ (Fin 2)) hσ
  have hcont_D : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ D p.1 p.2) := hD.continuous
  have hden_cont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) =
        fun w ↦ ∫ t in (0 : ℝ)..1, Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)) :=
      funext fun w ↦ integral_toy2CircleMeasure (by fun_prop)
    rw [heq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w t ↦ Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)))
      (by fun_prop) 0 1
  have hcont_w : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      toy2PosteriorWeight σ p.1 p.2) := by
    unfold toy2PosteriorWeight
    exact ((hden_cont.comp continuous_fst).inv₀ fun p ↦
        (toy2_posterior_denom_pos_circle p.1 σ).ne').mul
      (Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _))
  have hcont_lim : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      toy2LimitPointwiseLoss σ (D p.1 p.2) p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        toy2LimitPointwiseLoss σ (D p.1 p.2) p.1) =
        fun p ↦ ∫ t in (0 : ℝ)..1,
          toy2PosteriorWeight σ p.1 (circleOscillatoryS 1 t) *
            ‖D p.1 p.2 - circleOscillatoryS 1 t‖ ^ 2 := funext fun p ↦
      integral_toy2CircleMeasure (by unfold toy2PosteriorWeight; fun_prop)
    rw [heq]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact (hcont_w.comp (continuous_fst.fst.prodMk
      ((continuous_circleOscillatoryS 1).comp continuous_snd))).mul
      (((hcont_D.comp continuous_fst).sub
        ((continuous_circleOscillatoryS 1).comp continuous_snd)).norm.pow 2)
  have hcont_F : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_lim 0 1
  have hF_nn : ∀ w, 0 ≤ ∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w := fun w ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (toy2PosteriorWeight_nonneg σ w _) (sq_nonneg _)
  have hL :
      (∫⁻ w, ENNReal.ofReal (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ)) =
      ∫⁻ u, (∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ η,
        ENNReal.ofReal (‖D (u + η) h - u‖ ^ 2) ∂(toy2GaussianMeasure σ) ∂volume)
        ∂toy2CircleMeasure := by
    have hdens_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal
        (c * ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul hden_cont)).measurable
    have hF_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal
        (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w)) :=
      (ENNReal.continuous_ofReal.comp hcont_F).measurable
    have hconv : toy2GaussianConvolution toy2CircleMeasure σ = volume.withDensity (fun w ↦
        ENNReal.ofReal (c * ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)) :=
      toy2GaussianConvolution_circle_eq_withDensity hσ
    rw [hconv, lintegral_withDensity_eq_lintegral_mul _ hdens_m hF_m]
    have hstep1 : ∀ w : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (c * ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) *
          ENNReal.ofReal (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w) =
        ∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ u, ENNReal.ofReal
          (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2)
          ∂toy2CircleMeasure ∂volume := fun w ↦ by
      have hint_h : IntegrableOn (fun h ↦ toy2LimitPointwiseLoss σ (D w h) w)
          (Set.Ioc 0 1) volume :=
        (hcont_lim.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
      have hm_lim : Measurable (fun h : ℝ ↦
          ENNReal.ofReal (toy2LimitPointwiseLoss σ (D w h) w)) :=
        (ENNReal.continuous_ofReal.comp
          (hcont_lim.comp (continuous_const.prodMk continuous_id))).measurable
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (toy2PosteriorWeight_nonneg σ w _) (sq_nonneg _)),
        ← lintegral_const_mul _ hm_lim]
      refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
      have hZ := toy2_posterior_denom_pos_circle w σ
      have hcont_u : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
          toy2PosteriorWeight σ w u * ‖D w h - u‖ ^ 2) := by
        unfold toy2PosteriorWeight; fun_prop
      have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
          toy2PosteriorWeight σ w u * ‖D w h - u‖ ^ 2) toy2CircleMeasure := by
        refine Integrable.of_bound hcont_u.aestronglyMeasurable
          ((∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)⁻¹ * 4) ?_
        have hae : ∀ᵐ u ∂toy2CircleMeasure, ‖u‖ = 1 :=
          ae_mem_sphere_toy2CircleMeasure.mono fun u hu ↦ by simpa using hu
        filter_upwards [hae] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (toy2PosteriorWeight_nonneg σ w u) (sq_nonneg _))]
        have htri : ‖D w h - u‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hD.2 w h, hu])
        have hw_le : toy2PosteriorWeight σ w u ≤
            (∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)⁻¹ := by
          unfold toy2PosteriorWeight
          exact mul_le_of_le_one_right (inv_nonneg.mpr hZ.le) (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        have hsq : ‖D w h - u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (D w h - u)]
        nlinarith [toy2PosteriorWeight_nonneg σ w u, inv_nonneg.mpr hZ.le]
      have hm_u : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (toy2PosteriorWeight σ w u * ‖D w h - u‖ ^ 2)) :=
        (ENNReal.continuous_ofReal.comp hcont_u).measurable
      rw [toy2LimitPointwiseLoss, ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_of_all _ fun u ↦ mul_nonneg (toy2PosteriorWeight_nonneg σ w u) (sq_nonneg _)),
        ← lintegral_const_mul _ hm_u]
      refine lintegral_congr fun u ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hc_pos.le hZ.le)]
      congr 1; unfold toy2PosteriorWeight
      set Z := ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure
      calc c * Z * (Z⁻¹ * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2)
          = c * (Z * Z⁻¹) * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2 := by ring
        _ = c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2 := by
            rw [mul_inv_cancel₀ hZ.ne', mul_one]
    simp only [Pi.mul_apply]; simp_rw [hstep1]
    have hmeas_wh : AEMeasurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) ↦
        ∫⁻ u, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2)
          ∂toy2CircleMeasure)
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Set.Ioc 0 1))) :=
      Measurable.aemeasurable (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_fst.fst.sub continuous_snd).norm.pow 2).neg.div_const _))).mul
          (((hcont_D.comp continuous_fst).sub continuous_snd).norm.pow 2))).measurable)
    rw [lintegral_lintegral_swap hmeas_wh]
    have hmeas_hu : AEMeasurable (Function.uncurry fun (h : ℝ) (u : EuclideanSpace ℝ (Fin 2)) ↦
        ∫⁻ w, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2)
          ∂volume)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod toy2CircleMeasure) :=
      Measurable.aemeasurable (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_snd.sub continuous_fst.snd).norm.pow 2).neg.div_const _))).mul
          (((hcont_D.comp (continuous_snd.prodMk continuous_fst.fst)).sub
            continuous_fst.snd).norm.pow 2))).measurable)
    have hswap_wu : ∀ h : ℝ,
        (∫⁻ w, ∫⁻ u, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2)
          ∂toy2CircleMeasure ∂volume) =
        ∫⁻ u, ∫⁻ w, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * ‖D w h - u‖ ^ 2)
          ∂volume ∂toy2CircleMeasure := fun h ↦
      lintegral_lintegral_swap ((ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _))).mul
          (((hcont_D.comp (continuous_fst.prodMk continuous_const)).sub
            continuous_snd).norm.pow 2))).aemeasurable)
    simp_rw [hswap_wu]
    rw [lintegral_lintegral_swap hmeas_hu]
    refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦
      (lintegral_toy2GaussianMeasure_add hσ u
        (((hcont_D.comp (continuous_id.prodMk continuous_const)).sub
          continuous_const).norm.pow 2)).symm
  have hcont_rhs_in : Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      EuclideanSpace ℝ (Fin 2) ↦ ‖D (q.1.1 + q.2) q.1.2 - q.1.1‖ ^ 2) :=
    (((hcont_D.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)).sub
      continuous_fst.fst).norm.pow 2)
  have hsm_h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ∫ η, ‖D (p.1 + η) p.2 - p.1‖ ^ 2 ∂(toy2GaussianMeasure σ)) :=
    hcont_rhs_in.stronglyMeasurable.integral_prod_right'
  have hsm_u : StronglyMeasurable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∫ h in (0 : ℝ)..1, ∫ η, ‖D (u + η) h - u‖ ^ 2 ∂(toy2GaussianMeasure σ)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hsm_h.integral_prod_right'
  have hae_circle : ∀ᵐ u ∂toy2CircleMeasure, ‖u‖ = 1 :=
    ae_mem_sphere_toy2CircleMeasure.mono fun u hu ↦ by simpa using hu
  have hRHS_eq : (∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
        ‖D (u + η) h - u‖ ^ 2 ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) =
      (∫⁻ u, (∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ η,
        ENNReal.ofReal (‖D (u + η) h - u‖ ^ 2) ∂(toy2GaussianMeasure σ) ∂volume)
        ∂toy2CircleMeasure).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hsm_u.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (hae_circle.mono fun u hu ↦ ?_)
    have hint_η_all : ∀ h : ℝ,
        Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦ ‖D (u + η) h - u‖ ^ 2)
          (toy2GaussianMeasure σ) := fun h ↦ by
      have hcont_η : Continuous (fun η : EuclideanSpace ℝ (Fin 2) ↦ ‖D (u + η) h - u‖ ^ 2) :=
        ((hcont_D.comp ((continuous_const.add continuous_id).prodMk continuous_const)).sub
          continuous_const).norm.pow 2
      exact Integrable.of_bound hcont_η.aestronglyMeasurable 4 (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖D (u + η) h - u‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hD.2 (u + η) h, hu])
        nlinarith [norm_nonneg (D (u + η) h - u)])
    have hint_h : IntegrableOn (fun h : ℝ ↦
        ∫ η, ‖D (u + η) h - u‖ ^ 2 ∂(toy2GaussianMeasure σ)) (Set.Ioc 0 1) volume := by
      refine Integrable.of_bound
        (hsm_h.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable 4
        (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine (integral_mono (hint_η_all h) (integrable_const (4 : ℝ)) fun η ↦ ?_).trans_eq
        (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
      have htri : ‖D (u + η) h - u‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hD.2 (u + η) h, hu])
      nlinarith [norm_nonneg (D (u + η) h - u)]
    dsimp only
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal (hint_η_all h) (ae_of_all _ fun _ ↦ sq_nonneg _)
  rw [toy2LimitDenoisingLoss, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF_nn)
    hcont_F.aestronglyMeasurable, hL, hRHS_eq]

/-- Pointwise posterior `L²`-orthogonality (SI Lemma 2.11 `lem:convex-min`):
`\ell_\mu(d; w, \sigma) - \ell_\mu(D_{\mathrm{opt}}(w; h, \sigma); w, \sigma) =
  ‖d - D_{\mathrm{opt}}(w; h, \sigma)‖^2`. -/
theorem toy2LimitPointwiseLoss_sub_opt (σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ)
    (d : EuclideanSpace ℝ (Fin 2)) :
    toy2LimitPointwiseLoss σ d w -
      toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w =
    ‖d - toy2LimitOptDenoiser w h σ‖ ^ 2 := by
  set d_opt : EuclideanSpace ℝ (Fin 2) := toy2LimitOptDenoiser w h σ; unfold toy2LimitPointwiseLoss
  have hcont₁ : Continuous (fun u ↦ toy2PosteriorWeight σ w u * ‖d - u‖ ^ 2) := by
    unfold toy2PosteriorWeight; fun_prop
  have hcont₂ : Continuous (fun u ↦ toy2PosteriorWeight σ w u * ‖d_opt - u‖ ^ 2) := by
    unfold toy2PosteriorWeight; fun_prop
  have hcont_w : Continuous (fun u ↦ toy2PosteriorWeight σ w u) := by
    unfold toy2PosteriorWeight; fun_prop
  have hcont_wu : Continuous (fun u ↦ toy2PosteriorWeight σ w u • u) := by
    unfold toy2PosteriorWeight; fun_prop
  have hcont_cross : Continuous (fun u ↦
      2 * ⟪d - d_opt, toy2PosteriorWeight σ w u • d_opt -
        toy2PosteriorWeight σ w u • u⟫) := by unfold toy2PosteriorWeight; fun_prop
  have hi₁ : IntervalIntegrable (fun t ↦
      toy2PosteriorWeight σ w (circleOscillatoryS 1 t) * ‖d - circleOscillatoryS 1 t‖ ^ 2)
      volume 0 1 := (hcont₁.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun t ↦
      toy2PosteriorWeight σ w (circleOscillatoryS 1 t) * ‖d_opt - circleOscillatoryS 1 t‖ ^ 2)
      volume 0 1 := (hcont₂.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1
  rw [integral_toy2CircleMeasure hcont₁, integral_toy2CircleMeasure hcont₂,
    ← intervalIntegral.integral_sub hi₁ hi₂]
  have hpt : ∀ t : ℝ,
      toy2PosteriorWeight σ w (circleOscillatoryS 1 t) * ‖d - circleOscillatoryS 1 t‖ ^ 2 -
        toy2PosteriorWeight σ w (circleOscillatoryS 1 t) *
          ‖d_opt - circleOscillatoryS 1 t‖ ^ 2 =
      ‖d - d_opt‖ ^ 2 * toy2PosteriorWeight σ w (circleOscillatoryS 1 t) + 2 * ⟪d - d_opt,
        toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • d_opt -
          toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • circleOscillatoryS 1 t⟫ := fun t ↦ by
    rw [show d - circleOscillatoryS 1 t = (d - d_opt) + (d_opt - circleOscillatoryS 1 t) by abel,
      norm_add_sq_real, ← smul_sub, real_inner_smul_right]; ring
  simp_rw [hpt]
  have hint_sq : IntervalIntegrable
      (fun t ↦ ‖d - d_opt‖ ^ 2 * toy2PosteriorWeight σ w (circleOscillatoryS 1 t)) volume 0 1 :=
    ((hcont_w.comp (continuous_circleOscillatoryS 1)).const_mul _).intervalIntegrable 0 1
  have hint_cr : IntervalIntegrable (fun t ↦ 2 * ⟪d - d_opt,
      toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • d_opt -
        toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • circleOscillatoryS 1 t⟫)
      volume 0 1 := (hcont_cross.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint_sq hint_cr, intervalIntegral.integral_const_mul,
    ← integral_toy2CircleMeasure hcont_w, integral_toy2PosteriorWeight, mul_one]
  suffices hcross : (∫ t in (0 : ℝ)..1, 2 * ⟪d - d_opt,
      toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • d_opt -
        toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • circleOscillatoryS 1 t⟫) = 0 by
    rw [hcross, add_zero]
  rw [intervalIntegral.integral_const_mul]
  let L_v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (d - d_opt)
  change 2 * (∫ t in (0 : ℝ)..1, L_v
      (toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • d_opt -
        toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • circleOscillatoryS 1 t)) = 0
  have hint_vec₁ : IntervalIntegrable
      (fun t ↦ toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • d_opt) volume 0 1 :=
    ((hcont_w.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1).smul_continuousOn
      continuousOn_const
  have hint_vec₂ : IntervalIntegrable
      (fun t ↦ toy2PosteriorWeight σ w (circleOscillatoryS 1 t) • circleOscillatoryS 1 t)
      volume 0 1 := (hcont_wu.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1
  rw [L_v.intervalIntegral_comp_comm (hint_vec₁.sub hint_vec₂),
    intervalIntegral.integral_sub hint_vec₁ hint_vec₂, intervalIntegral.integral_smul_const,
    ← integral_toy2CircleMeasure hcont_w, integral_toy2PosteriorWeight, one_smul,
    ← integral_toy2CircleMeasure hcont_wu, integral_toy2PosteriorWeight_smul σ w h,
    sub_self, map_zero, mul_zero]

/-- For an `h`-independent prediction `d : ℝ²`, the empirical slice loss over `h \in [0, 1]` equals
the limit pointwise loss `\ell_\mu(d; w, \sigma)`. -/
theorem integral_toy2EmpiricalPointwiseLoss_const {k : ℕ} (hk : 0 < k) (σ : ℝ)
    (d w : EuclideanSpace ℝ (Fin 2)) :
    (∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ d w h) =
      toy2LimitPointwiseLoss σ d w := by
  have hcont : Continuous (fun u ↦ toy2PosteriorWeight σ w u * ‖d - u‖ ^ 2) := by
    unfold toy2PosteriorWeight; fun_prop
  exact integral_circleOscillatoryS_eq_toy2CircleMeasure hk hcont

/-- Pointwise period-decomposition bound between empirical and limit slice losses for any
admissible `L*`-Lipschitz denoiser `D` bounded by `1`: for every `w \in ℝ²` and `k > 0`,
`|\int_0^1 \ell_{\mu^{(k)}}(D(w, h); w, h, \sigma) dh - \int_0^1 \ell_\mu(D(w, h); w, \sigma) dh|
  \le 4 L* / k`. -/
theorem abs_integral_toy2EmpiricalPointwiseLoss_sub_limit_le {k : ℕ} (hk : 0 < k) {L_star : ℝ≥0}
    (σ : ℝ) {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) (w : EuclideanSpace ℝ (Fin 2)) :
    |(∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h) -
        (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w)| ≤
      4 * (L_star : ℝ) / k := by
  have hDh_cont : Continuous (fun h : ℝ ↦ D w h) :=
    hD.continuous.comp ((continuous_const (y := w)).prodMk continuous_id)
  have hW_cont : Continuous (fun u ↦ toy2PosteriorWeight σ w u) := by
    unfold toy2PosteriorWeight; fun_prop
  have hF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      toy2PosteriorWeight σ w p.1 * ‖D w p.2 - p.1‖ ^ 2) :=
    (hW_cont.comp continuous_fst).mul (((hDh_cont.comp continuous_snd).sub
      continuous_fst).norm.pow 2)
  refine abs_integral_circleOscillatoryS_sub_limit_le hk (by positivity)
    (F := fun u h ↦ toy2PosteriorWeight σ w u * ‖D w h - u‖ ^ 2) hF_cont
    (W := fun u ↦ toy2PosteriorWeight σ w u) hW_cont (toy2PosteriorWeight_nonneg σ w)
    (integral_toy2PosteriorWeight σ w) fun h₁ h₂ u hu ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (toy2PosteriorWeight_nonneg σ w u), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (toy2PosteriorWeight_nonneg σ w u)
  have h1 : ‖D w h₁ - u‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hD.2 w h₁) hu.le).trans_eq (by ring))
  have h2 : ‖D w h₂ - u‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hD.2 w h₂) hu.le).trans_eq (by ring))
  have hdiff : |‖D w h₁ - u‖ - ‖D w h₂ - u‖| ≤ (L_star : ℝ) * |h₁ - h₂| := calc
    |‖D w h₁ - u‖ - ‖D w h₂ - u‖| ≤ ‖(D w h₁ - u) - (D w h₂ - u)‖ := abs_norm_sub_norm_le _ _
    _ = ‖D w h₁ - D w h₂‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ (L_star : ℝ) * |h₁ - h₂| := by simpa using hD.1 w w h₁ h₂
  rw [show ‖D w h₁ - u‖ ^ 2 - ‖D w h₂ - u‖ ^ 2 =
      (‖D w h₁ - u‖ + ‖D w h₂ - u‖) * (‖D w h₁ - u‖ - ‖D w h₂ - u‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc (‖D w h₁ - u‖ + ‖D w h₂ - u‖) * |‖D w h₁ - u‖ - ‖D w h₂ - u‖|
      ≤ 4 * ((L_star : ℝ) * |h₁ - h₂|) :=
        mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
    _ = 4 * (L_star : ℝ) * |h₁ - h₂| := by ring

/-- Kirszbraun range-preserving extension of `D_{\mathrm{opt}}(\cdot; 0, \sigma)|_{A_\delta}` to
an admissible `L*`-Lipschitz denoiser on `ℝ²` whenever
`16 \min(1 / \delta, 1 / \sigma^2) \le L*`. -/
theorem exists_toy2_kirszbraun_extension {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ ≠ 0) {L_star : ℝ≥0}
    (hL : 16 * min (1 / δ) (1 / σ ^ 2) ≤ L_star) :
    ∃ D_hat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      LipschitzWith L_star D_hat ∧ (∀ w, ‖D_hat w‖ ≤ 1) ∧
        IsToy2AdmissibleDenoiser L_star (fun w _h ↦ D_hat w) ∧
        EqOn D_hat (fun w ↦ toy2LimitOptDenoiser w 0 σ) (toy2ExteriorDomain δ) := by
  have hA_ne : (toy2ExteriorDomain δ).Nonempty := by
    refine ⟨toy2Vec δ 0, ?_⟩; rw [mem_toy2ExteriorDomain_iff]
    have : ‖toy2Vec δ 0‖ ^ 2 = δ ^ 2 := by rw [norm_toy2Vec_sq]; ring
    nlinarith [norm_nonneg (toy2Vec δ 0)]
  have hlip_on : LipschitzOnWith L_star (fun w ↦ toy2LimitOptDenoiser w 0 σ)
      (toy2ExteriorDomain δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    simp only [dist_eq_norm]
    exact (cor_g_Lip hδ hσ 0 hu hv).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  obtain ⟨D_hat, hD_hat_lip, hD_hat_eq, hD_hat_range⟩ :=
    hlip_on.exists_kirszbraun_extension_range_subset hA_ne
  have hsub_ball : closure (convexHull ℝ ((fun w ↦ toy2LimitOptDenoiser w 0 σ) ''
      toy2ExteriorDomain δ)) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    refine closure_minimal
      (convexHull_min ?_ (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      Metric.isClosed_closedBall
    rintro _ ⟨w, -, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using norm_toy2LimitOptDenoiser_le_one w 0 σ
  have hD_hat_bound : ∀ w, ‖D_hat w‖ ≤ 1 := fun w ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_ball (hD_hat_range ⟨w, rfl⟩)
  refine ⟨D_hat, hD_hat_lip, hD_hat_bound, ⟨fun w₁ w₂ h₁ h₂ ↦ ?_, fun w _ ↦ hD_hat_bound w⟩,
    hD_hat_eq⟩
  calc ‖D_hat w₁ - D_hat w₂‖
      ≤ (L_star : ℝ) * ‖w₁ - w₂‖ := by simpa [dist_eq_norm] using hD_hat_lip.dist_le_mul w₁ w₂
    _ ≤ (L_star : ℝ) * (‖w₁ - w₂‖ + |h₁ - h₂|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) L_star.coe_nonneg

private theorem continuous_toy2PosteriorDenom (σ : ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.exp (-‖p.1 - circleOscillatoryS 1 p.2‖ ^ 2 / (2 * σ ^ 2))) := by fun_prop
  rw [show (fun w ↦ ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) =
      fun w ↦ ∫ t in (0 : ℝ)..1, Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)) from
    funext fun w ↦ integral_toy2CircleMeasure (by fun_prop)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1

private theorem continuous_toy2PosteriorWeight (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      toy2PosteriorWeight σ p.1 p.2) := by
  unfold toy2PosteriorWeight
  exact (((continuous_toy2PosteriorDenom σ).comp continuous_fst).inv₀
    fun p ↦ (toy2_posterior_denom_pos_circle p.1 σ).ne').mul (by fun_prop)

private theorem continuous_toy2LimitPointwiseLoss_slice {L_star : ℝ≥0} (σ : ℝ)
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      toy2LimitPointwiseLoss σ (D p.1 p.2) p.1) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ toy2LimitPointwiseLoss σ (D p.1 p.2) p.1) =
      fun p ↦ ∫ t in (0 : ℝ)..1, toy2PosteriorWeight σ p.1 (circleOscillatoryS 1 t) *
        ‖D p.1 p.2 - circleOscillatoryS 1 t‖ ^ 2 from
    funext fun p ↦ integral_toy2CircleMeasure (by unfold toy2PosteriorWeight; fun_prop)]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((continuous_toy2PosteriorWeight σ).comp (continuous_fst.fst.prodMk
    ((continuous_circleOscillatoryS 1).comp continuous_snd))).mul
    (((hD.continuous.comp continuous_fst).sub
      ((continuous_circleOscillatoryS 1).comp continuous_snd)).norm.pow 2)

private theorem integrable_intervalIntegral_of_le_four (σ : ℝ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    (h0 : ∀ w h, 0 ≤ g w h) (h4 : ∀ w, ∫ h in (0 : ℝ)..1, g w h ≤ 4) :
    Integrable (fun w ↦ ∫ h in (0 : ℝ)..1, g w h)
      (toy2GaussianConvolution toy2CircleMeasure σ) :=
  Integrable.of_bound
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg
      0 1).aestronglyMeasurable
    4 (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun h _ ↦ h0 w h)]
      exact h4 w)

private theorem integrable_toy2LimitPointwiseLoss_slice (σ : ℝ) {L_star : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    Integrable (fun w ↦ ∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D w h) w)
      (toy2GaussianConvolution toy2CircleMeasure σ) := by
  have hcont := continuous_toy2LimitPointwiseLoss_slice σ hD
  refine integrable_intervalIntegral_of_le_four σ hcont
    (fun w h ↦ integral_nonneg fun u ↦ mul_nonneg (toy2PosteriorWeight_nonneg σ w u) (sq_nonneg _))
    fun w ↦ ?_
  have hpt_le : ∀ h : ℝ, toy2LimitPointwiseLoss σ (D w h) w ≤ 4 := fun h ↦ by
    unfold toy2LimitPointwiseLoss
    have hc : Continuous (fun u ↦ toy2PosteriorWeight σ w u * ‖D w h - u‖ ^ 2) := by
      unfold toy2PosteriorWeight; fun_prop
    have hcw : Continuous (fun u ↦ toy2PosteriorWeight σ w u) := by
      unfold toy2PosteriorWeight; fun_prop
    rw [integral_toy2CircleMeasure hc]
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((hc.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1)
      (((hcw.comp (continuous_circleOscillatoryS 1)).mul_const 4).intervalIntegrable 0 1)
      fun t _ ↦ ?_).trans_eq ?_
    · refine mul_le_mul_of_nonneg_left ?_ (toy2PosteriorWeight_nonneg σ w _)
      have h1 : ‖D w h - circleOscillatoryS 1 t‖ ≤ 2 := (norm_sub_le _ _).trans
        ((add_le_add (hD.2 w h) (norm_circleOscillatoryS 1 t).le).trans_eq (by ring))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
    · simp only [Function.comp_apply]
      rw [intervalIntegral.integral_mul_const, ← integral_toy2CircleMeasure hcw,
        integral_toy2PosteriorWeight, one_mul]
  exact (intervalIntegral.integral_mono_on zero_le_one
    ((hcont.comp ((continuous_const (y := w)).prodMk continuous_id)).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (4 : ℝ))) fun h _ ↦ hpt_le h).trans_eq (by simp)

private theorem integrable_toy2EmpiricalPointwiseLoss_slice {k : ℕ} (hk : 0 < k) (σ : ℝ)
    {L_star : ℝ≥0} {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    Integrable (fun w ↦ ∫ h in (0 : ℝ)..1, toy2EmpiricalPointwiseLoss k σ (D w h) w h)
      (toy2GaussianConvolution toy2CircleMeasure σ) := by
  have hemp_pt_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      toy2EmpiricalPointwiseLoss k σ (D p.1 p.2) p.1 p.2) := by
    unfold toy2EmpiricalPointwiseLoss
    exact ((continuous_toy2PosteriorWeight σ).comp (continuous_fst.prodMk
      ((continuous_circleOscillatoryS k).comp continuous_snd))).mul
      ((hD.continuous.sub ((continuous_circleOscillatoryS k).comp continuous_snd)).norm.pow 2)
  refine integrable_intervalIntegral_of_le_four σ hemp_pt_cont
    (fun w _ ↦ mul_nonneg (toy2PosteriorWeight_nonneg σ w _) (sq_nonneg _)) fun w ↦ ?_
  have hcw : Continuous (fun u ↦ toy2PosteriorWeight σ w u) := by
    unfold toy2PosteriorWeight; fun_prop
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((hemp_pt_cont.comp ((continuous_const (y := w)).prodMk continuous_id)).intervalIntegrable
      0 1)
    (((hcw.comp (continuous_circleOscillatoryS k)).mul_const 4).intervalIntegrable 0 1)
    fun h _ ↦ ?_).trans_eq ?_
  · refine mul_le_mul_of_nonneg_left ?_ (toy2PosteriorWeight_nonneg σ w _)
    have h1 : ‖D w h - circleOscillatoryS k h‖ ≤ 2 := (norm_sub_le _ _).trans
      ((add_le_add (hD.2 w h) (norm_circleOscillatoryS k h).le).trans_eq (by ring))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
  · simp only [Function.comp_apply]
    rw [intervalIntegral.integral_mul_const,
      integral_circleOscillatoryS_eq_toy2CircleMeasure hk hcw,
      integral_toy2PosteriorWeight, one_mul]

private theorem integrable_toy2DenoiserErr_slice (σ : ℝ) {L_star : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    Integrable (fun w ↦ ∫ h in (0 : ℝ)..1, ‖D w h - toy2LimitOptDenoiser w h σ‖ ^ 2)
      (toy2GaussianConvolution toy2CircleMeasure σ) := by
  have herr_pt_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ‖D p.1 p.2 - toy2LimitOptDenoiser p.1 p.2 σ‖ ^ 2) :=
    (hD.continuous.sub (continuous_toy2LimitOptDenoiser σ)).norm.pow 2
  refine integrable_intervalIntegral_of_le_four σ herr_pt_cont (fun _ _ ↦ sq_nonneg _) fun w ↦ ?_
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((herr_pt_cont.comp ((continuous_const (y := w)).prodMk continuous_id)).intervalIntegrable
      0 1)
    (intervalIntegrable_const (c := (4 : ℝ))) fun h _ ↦ ?_).trans_eq (by simp)
  have h1 : ‖D w h - toy2LimitOptDenoiser w h σ‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (hD.2 w h) (norm_toy2LimitOptDenoiser_le_one w h σ)).trans_eq (by ring))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)

/-- Finite-`k` `L²` bound between any `L*`-Lipschitz constrained empirical denoiser `D^{(k)}`
(`L* \ge 64`) and the limiting optimal denoiser `D_{\mathrm{opt}}`:
`\mathbb{E}_{w \sim \mu_\sigma} \int_0^1 ‖D^{(k)}(w, h) - D_{\mathrm{opt}}(w; h, \sigma)‖^2 dh \le
  4 L* / k + \exp(-L* / (8 \cdot 16))`. -/
theorem toy2_constrainedDenoiser_sub_limitOpt_l2_le {k : ℕ} (hk : 0 < k) {L_star : ℝ≥0}
    (hL_star : (64 : ℝ) ≤ L_star) {σ : ℝ} (hσ : σ ≠ 0)
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2ConstrainedDenoiser k L_star σ D) :
    ∫ w, (∫ h in (0 : ℝ)..1, ‖D w h - toy2LimitOptDenoiser w h σ‖ ^ 2)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ) ≤
      4 * (L_star : ℝ) / k + Real.exp (-(L_star : ℝ) / (8 * 16)) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; have hL_pos : (0 : ℝ) < L_star := by linarith
  set δ : ℝ := 16 / (L_star : ℝ)
  have hδ_pos : 0 < δ := div_pos (by norm_num) hL_pos
  have hδ_quarter : δ ≤ 1 / 4 := by dsimp only [δ]; rw [div_le_iff₀ hL_pos]; linarith
  have hmin_le : 16 * min (1 / δ) (1 / σ ^ 2) ≤ (L_star : ℝ) := calc
    16 * min (1 / δ) (1 / σ ^ 2) ≤ 16 * (1 / δ) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    _ = (L_star : ℝ) := by dsimp only [δ]; field_simp
  obtain ⟨D_hat, _hD_hat_lip, hD_hat_bound, hD_hat_adm, hD_hat_eq⟩ :=
    exists_toy2_kirszbraun_extension hδ_pos hσ hmin_le
  have hint_D_lim := integrable_toy2LimitPointwiseLoss_slice σ hD.1
  have hint_D_emp := integrable_toy2EmpiricalPointwiseLoss_slice hk σ hD.1
  have hint_hat_lim := integrable_toy2LimitPointwiseLoss_slice σ hD_hat_adm
  have hopt_adm : IsToy2AdmissibleDenoiser ⟨3 / σ ^ 2, by positivity⟩
      (fun w h ↦ toy2LimitOptDenoiser w h σ) := by
    refine ⟨fun w₁ w₂ h₁ h₂ ↦ ?_, fun w h ↦ norm_toy2LimitOptDenoiser_le_one w h σ⟩; dsimp only
    rw [show toy2LimitOptDenoiser w₂ h₂ σ = toy2LimitOptDenoiser w₂ h₁ σ by
      simp [toy2LimitOptDenoiser_def]]
    exact (toy2LimitOptDenoiser_lipschitz_global h₁ hσ w₁ w₂).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
  have hint_opt_lim := integrable_toy2LimitPointwiseLoss_slice σ hopt_adm
  have hpyth : (∫ w, (∫ h in (0 : ℝ)..1, ‖D w h - toy2LimitOptDenoiser w h σ‖ ^ 2)
      ∂(toy2GaussianConvolution toy2CircleMeasure σ)) =
      toy2LimitDenoisingLoss σ D -
        toy2LimitDenoisingLoss σ (fun w h ↦ toy2LimitOptDenoiser w h σ) := by
    unfold toy2LimitDenoisingLoss; rw [← integral_sub hint_D_lim hint_opt_lim]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
    have hpair : Continuous (fun h : ℝ ↦ (w, h)) :=
      (continuous_const (y := w)).prodMk continuous_id
    have hcont_D : Continuous (fun h : ℝ ↦ toy2LimitPointwiseLoss σ (D w h) w) :=
      (continuous_toy2LimitPointwiseLoss_slice σ hD.1).comp (f := fun h : ℝ ↦ (w, h)) hpair
    have hcont_opt : Continuous
        (fun h : ℝ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w) := by
      rw [show (fun h : ℝ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w) =
          fun _ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w 0 σ) w from
        funext fun h ↦ by simp [toy2LimitOptDenoiser_def]]
      exact continuous_const
    rw [← intervalIntegral.integral_sub (hcont_D.intervalIntegrable 0 1)
      (hcont_opt.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun h _ ↦
      (toy2LimitPointwiseLoss_sub_opt σ w h (D w h)).symm
  have hD_emp_lim : toy2LimitDenoisingLoss σ D - toy2EmpiricalDenoisingLoss k σ D ≤
      4 * (L_star : ℝ) / k := by
    unfold toy2LimitDenoisingLoss toy2EmpiricalDenoisingLoss
    rw [← integral_sub hint_D_lim hint_D_emp]
    refine (integral_mono (hint_D_lim.sub hint_D_emp) (integrable_const (4 * (L_star : ℝ) / k))
      fun w ↦ ?_).trans_eq (by simp)
    have habs := abs_integral_toy2EmpiricalPointwiseLoss_sub_limit_le hk σ hD.1 w
    rw [abs_sub_comm] at habs; exact (le_abs_self _).trans habs
  by_cases hcase : 16 / σ ^ 2 ≤ (L_star : ℝ)
  · have hopt_Lstar : IsToy2AdmissibleDenoiser L_star (fun w h ↦ toy2LimitOptDenoiser w h σ) := by
      refine ⟨fun w₁ w₂ h₁ h₂ ↦ ?_, fun w h ↦ norm_toy2LimitOptDenoiser_le_one w h σ⟩; dsimp only
      rw [show toy2LimitOptDenoiser w₂ h₂ σ = toy2LimitOptDenoiser w₂ h₁ σ by
        simp [toy2LimitOptDenoiser_def]]
      calc ‖toy2LimitOptDenoiser w₁ h₁ σ - toy2LimitOptDenoiser w₂ h₁ σ‖
          ≤ (3 / σ ^ 2) * ‖w₁ - w₂‖ := toy2LimitOptDenoiser_lipschitz_global h₁ hσ w₁ w₂
        _ ≤ (16 / σ ^ 2) * ‖w₁ - w₂‖ := by gcongr; norm_num
        _ ≤ (L_star : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hcase (norm_nonneg _)
        _ ≤ (L_star : ℝ) * (‖w₁ - w₂‖ + |h₁ - h₂|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) L_star.coe_nonneg
    have hD_min_opt : toy2EmpiricalDenoisingLoss k σ D ≤
        toy2EmpiricalDenoisingLoss k σ (fun w h ↦ toy2LimitOptDenoiser w h σ) :=
      hD.2 (fun w h ↦ toy2LimitOptDenoiser w h σ) hopt_Lstar
    have hopt_emp_eq_lim : toy2EmpiricalDenoisingLoss k σ (fun w h ↦ toy2LimitOptDenoiser w h σ) =
        toy2LimitDenoisingLoss σ (fun w h ↦ toy2LimitOptDenoiser w h σ) := by
      unfold toy2EmpiricalDenoisingLoss toy2LimitDenoisingLoss
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      rw [show (fun h : ℝ ↦ toy2EmpiricalPointwiseLoss k σ (toy2LimitOptDenoiser w h σ) w h) =
          fun h ↦ toy2EmpiricalPointwiseLoss k σ (toy2LimitOptDenoiser w 0 σ) w h from
        funext fun h ↦ by simp [toy2LimitOptDenoiser_def],
        show (fun h : ℝ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w) =
          fun _ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w 0 σ) w from
        funext fun h ↦ by simp [toy2LimitOptDenoiser_def],
        integral_toy2EmpiricalPointwiseLoss_const hk σ (toy2LimitOptDenoiser w 0 σ) w,
        intervalIntegral.integral_const, sub_zero, one_smul]
    linarith [Real.exp_pos (-(L_star : ℝ) / (8 * 16))]
  · push Not at hcase
    have hD_min : toy2EmpiricalDenoisingLoss k σ D ≤
        toy2EmpiricalDenoisingLoss k σ (fun w _h ↦ D_hat w) :=
      hD.2 (fun w _h ↦ D_hat w) hD_hat_adm
    have hhat_emp_eq_lim : toy2EmpiricalDenoisingLoss k σ (fun w _h ↦ D_hat w) =
        toy2LimitDenoisingLoss σ (fun w _h ↦ D_hat w) := by
      unfold toy2EmpiricalDenoisingLoss toy2LimitDenoisingLoss
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      rw [integral_toy2EmpiricalPointwiseLoss_const hk σ (D_hat w) w,
        intervalIntegral.integral_const, sub_zero, one_smul]
    have hhat_sub_opt : toy2LimitDenoisingLoss σ (fun w _h ↦ D_hat w) -
        toy2LimitDenoisingLoss σ (fun w h ↦ toy2LimitOptDenoiser w h σ) ≤
        4 * ((toy2GaussianConvolution toy2CircleMeasure σ)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal := by
      unfold toy2LimitDenoisingLoss; rw [← integral_sub hint_hat_lim hint_opt_lim]
      have hpt_ind : ∀ w : EuclideanSpace ℝ (Fin 2),
          (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D_hat w) w) -
            (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w) ≤
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ).indicator (fun _ ↦ (4 : ℝ)) w := by
        intro w
        have h1 : (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (D_hat w) w) =
            toy2LimitPointwiseLoss σ (D_hat w) w := by simp
        have h2 : (∫ h in (0 : ℝ)..1, toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w) =
            toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w 0 σ) w := by
          rw [show (fun h : ℝ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w h σ) w) =
              fun _ ↦ toy2LimitPointwiseLoss σ (toy2LimitOptDenoiser w 0 σ) w from
            funext fun h ↦ by simp [toy2LimitOptDenoiser_def]]; simp
        rw [h1, h2, toy2LimitPointwiseLoss_sub_opt σ w 0 (D_hat w)]
        by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ
        · rw [Set.indicator_of_mem hw]
          have hle2 : ‖D_hat w - toy2LimitOptDenoiser w 0 σ‖ ≤ 2 := (norm_sub_le _ _).trans
            ((add_le_add (hD_hat_bound w) (norm_toy2LimitOptDenoiser_le_one w 0 σ)).trans_eq
              (by ring))
          exact (pow_le_pow_left₀ (norm_nonneg _) hle2 2).trans_eq (by norm_num)
        · rw [Set.indicator_of_notMem hw]
          have hw_ext : w ∈ toy2ExteriorDomain δ := by
            simp only [Metric.mem_ball, dist_zero_right, not_lt] at hw
            rw [mem_toy2ExteriorDomain_iff]; exact hw
          rw [hD_hat_eq hw_ext, sub_self, norm_zero, sq, mul_zero]
      refine (integral_mono (hint_hat_lim.sub hint_opt_lim)
        ((integrable_const (4 : ℝ)).indicator measurableSet_ball) hpt_ind).trans_eq ?_
      rw [integral_indicator measurableSet_ball, MeasureTheory.integral_const,
        Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    have htail_exp : 4 * ((toy2GaussianConvolution toy2CircleMeasure σ)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal ≤
        Real.exp (-(L_star : ℝ) / (8 * 16)) := by
      have hdense := lem_circle_dense_sharp toy2CircleMeasure ae_mem_sphere_toy2CircleMeasure
        hδ_pos (hδ_quarter.trans (by norm_num)) hσ
      have h1_sub_δ : (1 / 2 : ℝ) ≤ (1 - δ) ^ 2 := by
        calc (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
          _ ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hexp_split : -(1 - δ) ^ 2 / (2 * σ ^ 2) ≤
          -(1 / (8 * σ ^ 2)) + -(1 / (8 * σ ^ 2)) :=
        (div_le_div_of_nonneg_right (neg_le_neg h1_sub_δ) (by positivity)).trans_eq (by ring)
      have hx_exp : (1 / (8 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2))) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hexp_L : Real.exp (-(1 / (8 * σ ^ 2))) ≤ Real.exp (-(L_star : ℝ) / (8 * 16)) := by
        apply Real.exp_le_exp.mpr
        have h2 : (L_star : ℝ) / (8 * 16) ≤ 1 / (8 * σ ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity : 0 < 8 * σ ^ 2)]
          linarith [((lt_div_iff₀ hσ2_pos).mp hcase).le]
        linarith
      have h4δ2 : 4 * (4 * δ ^ 2) ≤ 1 := by
        linarith [pow_le_pow_left₀ hδ_pos.le hδ_quarter 2]
      calc 4 * ((toy2GaussianConvolution toy2CircleMeasure σ)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal
          ≤ 4 * ((δ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(1 - δ) ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_left hdense (by norm_num)
        _ ≤ 4 * ((δ ^ 2 / (2 * σ ^ 2)) *
              Real.exp (-(1 / (8 * σ ^ 2)) + -(1 / (8 * σ ^ 2)))) := by gcongr
        _ = (4 * (4 * δ ^ 2)) * ((1 / (8 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)))) *
              Real.exp (-(1 / (8 * σ ^ 2))) := by rw [Real.exp_add]; ring
        _ ≤ 1 * 1 * Real.exp (-(L_star : ℝ) / (8 * 16)) :=
            mul_le_mul (mul_le_mul h4δ2 hx_exp (by positivity) zero_le_one)
              hexp_L (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (-(L_star : ℝ) / (8 * 16)) := by ring
    linarith

/-- **SI Proposition 2.8 (`prop:toy2-prob`)**: For any Lipschitz threshold `L* \ge 64`,
perturbation scale `\tilde{\epsilon} > 0`, and noise level `\sigma \ne 0`, if `D^{(k)}` is a
sequence of `L*`-Lipschitz constrained empirical denoisers for `\mathcal{J}^{(k)}`, then for every
`k > 0`:
`\mathbb{E}_{w \sim \mu_\sigma} \int_0^1 ‖D^{(k)}(w, h) - \tilde{D}^{(k)}(w; h, \sigma)‖^2 dh \le
  2 e^{-L* / (8 C)} + 8 L* / k + 2 / (\tilde{\epsilon} k)^2` (`C = 16`),
and in particular `\limsup_{k \to \infty} \le 2 e^{-L* / (8 C)}` uniformly in `\sigma \ne 0`. -/
theorem prop_toy2_prob {L_star : ℝ≥0} (hL_star : (64 : ℝ) ≤ L_star)
    {ε_tilde : ℝ} (hε : 0 < ε_tilde) {σ : ℝ} (hσ : σ ≠ 0)
    (D : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (hD : ∀ k : ℕ, 0 < k → IsToy2ConstrainedDenoiser k L_star σ (D k)) :
    (∀ k : ℕ, 0 < k →
      ∫ w, (∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ) ≤
        2 * Real.exp (-(L_star : ℝ) / (8 * 16)) +
          8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∫ w, (∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ) ≤
        2 * Real.exp (-(L_star : ℝ) / (8 * 16)) + ε) := by
  have hfinite : ∀ k : ℕ, 0 < k →
      ∫ w, (∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ) ≤
        2 * Real.exp (-(L_star : ℝ) / (8 * 16)) +
          8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2 := by
    intro k hk; have hint_err_D := integrable_toy2DenoiserErr_slice σ (hD k hk).1
    have hf_pert : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ‖D k p.1 p.2 - toy2PerturbedOptDenoiser k ε_tilde p.1 p.2 σ‖ ^ 2) :=
      ((hD k hk).1.continuous.sub (continuous_toy2PerturbedOptDenoiser k hε σ)).norm.pow 2
    have hpt_w : ∀ w : EuclideanSpace ℝ (Fin 2),
        (∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2) ≤
        2 * (∫ h in (0 : ℝ)..1, ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2) +
          2 * (1 / (ε_tilde * k)) ^ 2 := by
      intro w
      have hint_h : IntervalIntegrable
          (fun h ↦ ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2) volume 0 1 :=
        (hf_pert.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      have hint_err : IntervalIntegrable
          (fun h ↦ ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2) volume 0 1 := by
        have h1 : Continuous (fun h : ℝ ↦ D k w h) :=
          (hD k hk).1.continuous.comp ((continuous_const (y := w)).prodMk continuous_id)
        have h2 : Continuous (fun h : ℝ ↦ toy2LimitOptDenoiser w h σ) := by
          rw [show (fun h : ℝ ↦ toy2LimitOptDenoiser w h σ) =
              fun _ ↦ toy2LimitOptDenoiser w 0 σ from
            funext fun h ↦ by simp [toy2LimitOptDenoiser_def]]; exact continuous_const
        exact ((h1.sub h2).norm.pow 2).intervalIntegrable 0 1
      refine (intervalIntegral.integral_mono_on zero_le_one hint_h
        ((hint_err.const_mul 2).add
          (intervalIntegrable_const (c := 2 * (1 / (ε_tilde * (k : ℝ))) ^ 2)))
        fun h _ ↦ ?_).trans_eq ?_
      · have htri : ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ≤
            ‖D k w h - toy2LimitOptDenoiser w h σ‖ +
              ‖toy2PerturbedOptDenoiser k ε_tilde w h σ - toy2LimitOptDenoiser w h σ‖ := by
          simpa [norm_sub_rev (toy2LimitOptDenoiser w h σ)] using
            norm_sub_le_norm_sub_add_norm_sub (D k w h) (toy2LimitOptDenoiser w h σ)
              (toy2PerturbedOptDenoiser k ε_tilde w h σ)
        have hsq1 : ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2 ≤
            2 * ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2 +
              2 * ‖toy2PerturbedOptDenoiser k ε_tilde w h σ -
                toy2LimitOptDenoiser w h σ‖ ^ 2 := by
          nlinarith [sq_nonneg (‖D k w h - toy2LimitOptDenoiser w h σ‖ -
            ‖toy2PerturbedOptDenoiser k ε_tilde w h σ - toy2LimitOptDenoiser w h σ‖),
            norm_nonneg (D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ)]
        have hsq2 : ‖toy2PerturbedOptDenoiser k ε_tilde w h σ -
            toy2LimitOptDenoiser w h σ‖ ^ 2 ≤ (1 / (ε_tilde * k)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (lem_tm2_pointwise hk hε w h σ) 2
        linarith
      · rw [intervalIntegral.integral_add (hint_err.const_mul 2) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, one_smul]
    have hcont_w : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_pert 0 1
    have hint_rhs : Integrable (fun w ↦ 2 * (∫ h in (0 : ℝ)..1,
          ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2) + 2 * (1 / (ε_tilde * (k : ℝ))) ^ 2)
        (toy2GaussianConvolution toy2CircleMeasure σ) :=
      (hint_err_D.const_mul 2).add (integrable_const (2 * (1 / (ε_tilde * (k : ℝ))) ^ 2))
    have hint_w : Integrable
        (fun w ↦ ∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2)
        (toy2GaussianConvolution toy2CircleMeasure σ) :=
      hint_rhs.mono' hcont_w.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg
          (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
        exact hpt_w w)
    have hle_w := integral_mono hint_w hint_rhs hpt_w
    have hrhs_eq : ∫ w, ((2 : ℝ) * (∫ h in (0 : ℝ)..1,
          ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2) + 2 * (1 / (ε_tilde * (k : ℝ))) ^ 2)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ) =
        2 * (∫ w, (∫ h in (0 : ℝ)..1, ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2)
          ∂(toy2GaussianConvolution toy2CircleMeasure σ)) +
          2 * (1 / (ε_tilde * (k : ℝ))) ^ 2 := by
      rw [integral_add (hint_err_D.const_mul 2) (integrable_const _),
        integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    have hmain := toy2_constrainedDenoiser_sub_limitOpt_l2_le hk hL_star hσ (hD k hk)
    calc ∫ w, (∫ h in (0 : ℝ)..1, ‖D k w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2)
          ∂(toy2GaussianConvolution toy2CircleMeasure σ)
        ≤ 2 * (∫ w, (∫ h in (0 : ℝ)..1, ‖D k w h - toy2LimitOptDenoiser w h σ‖ ^ 2)
            ∂(toy2GaussianConvolution toy2CircleMeasure σ)) +
          2 * (1 / (ε_tilde * (k : ℝ))) ^ 2 := hle_w.trans_eq hrhs_eq
      _ ≤ 2 * (4 * (L_star : ℝ) / k + Real.exp (-(L_star : ℝ) / (8 * 16))) +
            2 * (1 / (ε_tilde * (k : ℝ))) ^ 2 := by gcongr
      _ = 2 * Real.exp (-(L_star : ℝ) / (8 * 16)) +
            8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2 := by ring
  refine ⟨hfinite, fun ε hε_pos ↦ ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ 8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 8 * (L_star : ℝ) / k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 8 * (L_star : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ 1 / (ε_tilde * (k : ℝ))) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ 1 / (ε_tilde * (k : ℝ))) = fun k : ℕ ↦ (1 / ε_tilde) / k from
        funext fun k ↦ by ring]
      simpa using (tendsto_const_nhds (x := 1 / ε_tilde)).div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h2.pow 2))
  filter_upwards [hlim.eventually (gt_mem_nhds hε_pos), eventually_gt_atTop 0] with k hk_lt hk_pos
  linarith [hfinite k hk_pos]

/-- Linkage between the general `optimalDenoiser` and Toy Model 2's limiting optimal denoiser
`toy2LimitOptDenoiser`. -/
theorem optimalDenoiser_toy2CircleMeasure_eq (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    optimalDenoiser toy2CircleMeasure σ w = toy2LimitOptDenoiser w h σ := by
  rw [optimalDenoiser_eq_inv_partitionFun_smul, partitionFun_def, toy2LimitOptDenoiser_def]
  simp_rw [gaussianWeight_def, norm_sub_rev _ w]

/-- Linkage between the general conditional `condOptimalDenoiser` and Toy Model 2's limiting
optimal denoiser `toy2LimitOptDenoiser`. -/
theorem condOptimalDenoiser_toy2CircleMeasure_eq (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    condOptimalDenoiser (fun _ : ℝ ↦ toy2CircleMeasure) σ w h =
      toy2LimitOptDenoiser w h σ := by
  rw [condOptimalDenoiser_def, optimalDenoiser_toy2CircleMeasure_eq]

/-- Linkage between the general conditional `condOptimalDenoiser` on `toy2PerturbedCondLaw` and
Toy Model 2's perturbed optimal denoiser `toy2PerturbedOptDenoiser`. -/
theorem condOptimalDenoiser_toy2PerturbedCondLaw_eq (k : ℕ) (ε_tilde : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    condOptimalDenoiser (fun x : ℝ ↦ toy2PerturbedCondLaw k ε_tilde x) σ w h =
      toy2PerturbedOptDenoiser k ε_tilde w h σ := by
  rw [condOptimalDenoiser_def, optimalDenoiser_eq_inv_partitionFun_smul, partitionFun_def,
    toy2PerturbedOptDenoiser_def]
  simp_rw [gaussianWeight_def, norm_sub_rev _ w]

private theorem integral_convolution_circle_eq_expectation {σ : ℝ} (hσ : σ ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F p.1 p.2))
    (hF_nn : ∀ w h, 0 ≤ F w h) {M : ℝ} (hF_le : ∀ w h, F w h ≤ M) :
    (∫ w, (∫ h in (0 : ℝ)..1, F w h) ∂(toy2GaussianConvolution toy2CircleMeasure σ)) =
      ∫ u, (∫ h in (0 : ℝ)..1, ∫ η, F (u + η) h ∂(toy2GaussianMeasure σ))
        ∂toy2CircleMeasure := by
  set c := gaussianNormConst (EuclideanSpace ℝ (Fin 2)) σ
  have hc_pos : 0 < c := gaussianNormConst_pos (EuclideanSpace ℝ (Fin 2)) hσ
  have hM_nn : 0 ≤ M := (hF_nn 0 0).trans (hF_le 0 0)
  have hden_cont := continuous_toy2PosteriorDenom σ
  have hcont_w : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ∫ h in (0 : ℝ)..1, F w h) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1
  have hw_nn : ∀ w, 0 ≤ ∫ h in (0 : ℝ)..1, F w h := fun w ↦
    intervalIntegral.integral_nonneg zero_le_one fun h _ ↦ hF_nn w h
  have hconv := toy2GaussianConvolution_circle_eq_withDensity hσ
  have hL : (∫⁻ w, ENNReal.ofReal (∫ h in (0 : ℝ)..1, F w h)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ)) =
      ∫⁻ u, (∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ η,
        ENNReal.ofReal (F (u + η) h) ∂(toy2GaussianMeasure σ) ∂volume)
        ∂toy2CircleMeasure := by
    have hdens_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal
        (c * ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul hden_cont)).measurable
    have hF_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (∫ h in (0 : ℝ)..1, F w h)) :=
      (ENNReal.continuous_ofReal.comp hcont_w).measurable
    rw [hconv, lintegral_withDensity_eq_lintegral_mul _ hdens_m hF_m]
    have hstep1 : ∀ w : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (c * ∫ v, Real.exp (-‖w - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) *
          ENNReal.ofReal (∫ h in (0 : ℝ)..1, F w h) =
        ∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ u, ENNReal.ofReal
          (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * F w h)
          ∂toy2CircleMeasure ∂volume := fun w ↦ by
      have hint_h : IntegrableOn (fun h ↦ F w h) (Set.Ioc 0 1) volume :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
      have hm_h : Measurable (fun h : ℝ ↦ ENNReal.ofReal (F w h)) :=
        (ENNReal.continuous_ofReal.comp
          (hF_cont.comp (continuous_const.prodMk continuous_id))).measurable
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun h ↦ hF_nn w h),
        ← lintegral_const_mul _ hm_h]
      refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
      have hZ := toy2_posterior_denom_pos_circle w σ
      have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) toy2CircleMeasure :=
        Integrable.of_bound (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
            Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))).aestronglyMeasurable 1
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have hm_u : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)))) :=
        (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
      rw [ENNReal.ofReal_mul hc_pos.le,
        ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        mul_assoc, mul_comm (∫⁻ u, _ ∂toy2CircleMeasure), ← mul_assoc,
        ← lintegral_const_mul _ hm_u]
      refine lintegral_congr fun u ↦ ?_
      rw [← ENNReal.ofReal_mul hc_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (hF_nn w h))]
      congr 1; ring
    simp only [Pi.mul_apply]; simp_rw [hstep1]
    have hmeas_wh : AEMeasurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ) ↦
        ∫⁻ u, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * F w h)
          ∂toy2CircleMeasure)
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Set.Ioc 0 1))) :=
      Measurable.aemeasurable (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_fst.fst.sub continuous_snd).norm.pow 2).neg.div_const _))).mul
          (hF_cont.comp continuous_fst))).measurable)
    rw [lintegral_lintegral_swap hmeas_wh]
    have hmeas_hu : AEMeasurable (Function.uncurry fun (h : ℝ) (u : EuclideanSpace ℝ (Fin 2)) ↦
        ∫⁻ w, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * F w h) ∂volume)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod toy2CircleMeasure) :=
      Measurable.aemeasurable (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_snd.sub continuous_fst.snd).norm.pow 2).neg.div_const _))).mul
          (hF_cont.comp (continuous_snd.prodMk continuous_fst.fst)))).measurable)
    have hswap_wu : ∀ h : ℝ,
        (∫⁻ w, ∫⁻ u, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * F w h)
          ∂toy2CircleMeasure ∂volume) =
        ∫⁻ u, ∫⁻ w, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * F w h)
          ∂volume ∂toy2CircleMeasure := fun h ↦
      lintegral_lintegral_swap ((ENNReal.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _))).mul
          (hF_cont.comp (continuous_fst.prodMk continuous_const)))).aemeasurable)
    simp_rw [hswap_wu]
    rw [lintegral_lintegral_swap hmeas_hu]
    refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
    have hmap := gaussianNoiseMeasure_map_add u hσ
    have hg : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (F w h)) :=
      (ENNReal.continuous_ofReal.comp
        (hF_cont.comp (continuous_id.prodMk continuous_const))).measurable
    have hpush : ∫⁻ η, ENNReal.ofReal (F (u + η) h) ∂(toy2GaussianMeasure σ) =
        ∫⁻ w, ENNReal.ofReal (c * Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) * F w h) ∂volume := by
      change ∫⁻ η, ENNReal.ofReal (F (u + η) h)
          ∂(gaussianNoiseMeasure (EuclideanSpace ℝ (Fin 2)) σ) = _
      have hgw_m : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (c * gaussianWeight σ u w)) :=
        (ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_gaussianWeight_right σ u))).measurable
      rw [← lintegral_map hg (measurable_const_add u), hmap,
        lintegral_withDensity_eq_lintegral_mul _ hgw_m hg]
      refine lintegral_congr fun w ↦ ?_
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (gaussianWeight_pos _ _ _).le),
        gaussianWeight_def, norm_sub_rev]
    exact hpush.symm
  have hcont_in : Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      EuclideanSpace ℝ (Fin 2) ↦ F (q.1.1 + q.2) q.1.2) :=
    hF_cont.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)
  have hsm_h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ∫ η, F (p.1 + η) p.2 ∂(toy2GaussianMeasure σ)) :=
    hcont_in.stronglyMeasurable.integral_prod_right'
  have hsm_u : StronglyMeasurable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∫ h in (0 : ℝ)..1, ∫ η, F (u + η) h ∂(toy2GaussianMeasure σ)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hsm_h.integral_prod_right'
  have hRHS_eq : (∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
        F (u + η) h ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) =
      (∫⁻ u, (∫⁻ h in Set.Ioc (0 : ℝ) 1, ∫⁻ η,
        ENNReal.ofReal (F (u + η) h) ∂(toy2GaussianMeasure σ) ∂volume)
        ∂toy2CircleMeasure).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ integral_nonneg fun _ ↦ hF_nn _ _)
      hsm_u.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun u ↦ ?_
    have hint_η : ∀ h : ℝ,
        Integrable (fun η : EuclideanSpace ℝ (Fin 2) ↦ F (u + η) h)
          (toy2GaussianMeasure σ) := fun h ↦
      Integrable.of_mem_Icc 0 M
        (hF_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).aemeasurable
        (ae_of_all _ fun η ↦ ⟨hF_nn _ _, hF_le _ _⟩)
    have hint_h : IntegrableOn (fun h : ℝ ↦
        ∫ η, F (u + η) h ∂(toy2GaussianMeasure σ)) (Set.Ioc 0 1) volume := by
      refine Integrable.of_bound
        (hsm_h.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hF_nn _ _)]
      exact (integral_mono (hint_η h) (integrable_const M) fun η ↦ hF_le _ _).trans_eq
        (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun _ ↦
        integral_nonneg fun _ ↦ hF_nn _ _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal (hint_η h) (ae_of_all _ fun _ ↦ hF_nn _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hw_nn) hcont_w.aestronglyMeasurable,
    hL, hRHS_eq]

/-- Expectation identity relating the convolved `\mu_\sigma` slice integral to the direct
`(u, h) ~ \mu`, `\eta ~ \mathcal{N}(0, \sigma^2 I_2)` expectation for
`‖D(u + \eta; h, \sigma) - \tilde{D}^{(k)}(u + \eta; h, \sigma)‖^2`. -/
theorem toy2_err_integral_eq_expectation {k : ℕ} {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    {σ : ℝ} (hσ : σ ≠ 0) {L_star : ℝ≥0}
    {D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsToy2AdmissibleDenoiser L_star D) :
    (∫ w, (∫ h in (0 : ℝ)..1, ‖D w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ^ 2)
        ∂(toy2GaussianConvolution toy2CircleMeasure σ)) =
      ∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
        ‖D (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
        ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure := by
  refine integral_convolution_circle_eq_expectation hσ (M := 4)
    (((hD.continuous.sub (continuous_toy2PerturbedOptDenoiser k hε σ)).norm.pow 2))
    (fun _ _ ↦ sq_nonneg _) fun w h ↦ ?_
  have htri : ‖D w h - toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ≤ 2 :=
    (norm_sub_le _ _).trans
      ((add_le_add (hD.2 w h) (norm_toy2PerturbedOptDenoiser_le_one k hε w h σ)).trans_eq
        (by ring))
  nlinarith [norm_nonneg (D w h - toy2PerturbedOptDenoiser k ε_tilde w h σ)]

/-- **SI Proposition 2.8 (`prop:toy2-prob`, `(u, h) ~ \mu, \eta ~ \mathcal{N}(0, \sigma^2)` form)**:
For any Lipschitz threshold `L* \ge 64`, perturbation scale `\tilde{\epsilon} > 0`, and noise
level `\sigma \ne 0`, if `D^{(k)}` is a sequence of `L*`-Lipschitz constrained empirical denoisers,
then the expected squared error under `(u, h) ~ \mu`, `\eta ~ \mathcal{N}(0, \sigma^2 I_2)`
satisfies the finite-`k` bound
`2 e^{-L* / (8 C)} + 8 L* / k + 2 / (\tilde{\epsilon} k)^2` (`C = 16`)
and the `Filter.limsup` bound `\le 2 e^{-L* / (8 C)}`. -/
theorem prop_toy2_prob_expectation {L_star : ℝ≥0} (hL_star : (64 : ℝ) ≤ L_star)
    {ε_tilde : ℝ} (hε : 0 < ε_tilde) {σ : ℝ} (hσ : σ ≠ 0)
    (D : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (hD : ∀ k : ℕ, 0 < k → IsToy2ConstrainedDenoiser k L_star σ (D k)) :
    (∀ k : ℕ, 0 < k →
      (∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
          ‖D k (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
          ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) ≤
        2 * Real.exp (-(L_star : ℝ) / (8 * 16)) +
          8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2) ∧
    Filter.limsup (fun k : ℕ ↦
      ∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
          ‖D k (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
          ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) atTop ≤
      2 * Real.exp (-(L_star : ℝ) / (8 * 16)) := by
  have hprob := prop_toy2_prob hL_star hε hσ D hD
  have hfinite : ∀ k : ℕ, 0 < k →
      (∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
          ‖D k (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
          ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) ≤
        2 * Real.exp (-(L_star : ℝ) / (8 * 16)) +
          8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2 := fun k hk ↦ by
    rw [← toy2_err_integral_eq_expectation hε hσ (hD k hk).1]
    exact hprob.1 k hk
  refine ⟨hfinite, le_of_forall_pos_le_add fun ε hε_pos ↦ ?_⟩
  have hcob : Filter.IsCoboundedUnder (fun x1 x2 ↦ x1 ≤ x2) atTop (fun k : ℕ ↦
      ∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
          ‖D k (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
          ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [hprob.2 ε hε_pos, eventually_gt_atTop 0] with k hk_ev hk_pos
  rw [← toy2_err_integral_eq_expectation hε hσ (hD k hk_pos).1]
  exact hk_ev

/-- **SI Proposition 2.8 (`prop:toy2-prob`, uniform-in-`\sigma` form)**: For any `L* \ge 64` and
`\tilde{\epsilon} > 0`, there exists a threshold `k₀ : ℕ` independent of `\sigma \ne 0` such that
for all `k \ge k₀` and all `\sigma \ne 0`,
`\mathbb{E}_{(u, h) \sim \mu} \mathbb{E}_{\eta \sim \mathcal{N}(0, \sigma^2 I_2)}
  [‖D_\sigma^{(k)}(u + \eta; h, \sigma) - \tilde{D}^{(k)}(u + \eta; h, \sigma)‖^2]
  \le 3 e^{-L* / (8 \cdot 16)}`. -/
theorem prop_toy2_prob_uniform {L_star : ℝ≥0} (hL_star : (64 : ℝ) ≤ L_star)
    {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (D : ℝ → ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (hD : ∀ σ : ℝ, σ ≠ 0 → ∀ k : ℕ, 0 < k → IsToy2ConstrainedDenoiser k L_star σ (D σ k)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ σ : ℝ, σ ≠ 0 →
      (∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
          ‖D σ k (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
          ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) ≤
        3 * Real.exp (-(L_star : ℝ) / (8 * 16)) := by
  have hlim : Tendsto (fun k : ℕ ↦ 8 * (L_star : ℝ) / k + 2 * (1 / (ε_tilde * k)) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 8 * (L_star : ℝ) / k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 8 * (L_star : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ 1 / (ε_tilde * (k : ℝ))) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ 1 / (ε_tilde * (k : ℝ))) = fun k : ℕ ↦ (1 / ε_tilde) / k from
        funext fun k ↦ by ring]
      simpa using (tendsto_const_nhds (x := 1 / ε_tilde)).div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h2.pow 2))
  obtain ⟨k₁, hk₁⟩ :=
    eventually_atTop.mp (hlim.eventually (gt_mem_nhds (Real.exp_pos (-(L_star : ℝ) / (8 * 16)))))
  refine ⟨max 1 k₁, fun k hk σ hσ ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 k₁).trans hk)
  have hbound := (prop_toy2_prob_expectation hL_star hε hσ (D σ) (hD σ hσ)).1 k hk_pos
  have hk_tail := hk₁ k ((le_max_right 1 k₁).trans hk)
  linarith

/-- **SI Proposition 2.8 (`prop:toy2-prob`, existential universal-constant form)**: There exists a
universal constant `C > 0` (`C = 16`), independent of `L* \ge 64`, `\tilde{\epsilon} > 0`, and
`\sigma \ne 0`, giving the uniform-in-`\sigma` asymptotic upper bound `C e^{-L* / (8 C)}`. -/
theorem prop_toy2_prob_uniform_exists_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {L_star : ℝ≥0}, (64 : ℝ) ≤ L_star →
      ∀ {ε_tilde : ℝ}, 0 < ε_tilde →
      ∀ (D : ℝ → ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ σ : ℝ, σ ≠ 0 → ∀ k : ℕ, 0 < k → IsToy2ConstrainedDenoiser k L_star σ (D σ k)) →
        ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ σ : ℝ, σ ≠ 0 →
          (∫ u, (∫ h in (0 : ℝ)..1, ∫ η,
              ‖D σ k (u + η) h - toy2PerturbedOptDenoiser k ε_tilde (u + η) h σ‖ ^ 2
              ∂(toy2GaussianMeasure σ)) ∂toy2CircleMeasure) ≤
            C * Real.exp (-(L_star : ℝ) / (8 * C)) :=
  ⟨16, by norm_num, fun {_} hL {_} hε D hD ↦ by
    obtain ⟨k₀, hk₀⟩ := prop_toy2_prob_uniform hL hε D hD
    exact ⟨k₀, fun k hk σ hσ ↦ (hk₀ k hk σ hσ).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _))⟩⟩

private lemma pi_lt_seven_halves : Real.pi < 7 / 2 := by
  have hsin_gt : (5269 / 6000 : ℝ) < Real.sin (11 / 10) := by
    simpa [show (11 / 10 : ℝ) - (11 / 10) ^ 3 / 6 = 5269 / 6000 by norm_num] using
      Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 11 / 10)
  have hsin_lt : Real.sin (Real.pi / 3) < Real.sin (11 / 10) := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < (5269 / 6000 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt_sq : Real.sqrt 3 / 2 < 5269 / 6000 := by nlinarith [Real.sqrt_nonneg 3]
    rw [Real.sin_pi_div_three]; exact hlt_sq.trans hsin_gt
  have hpi_lt : Real.pi / 3 < 11 / 10 := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hsin_mono := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := 11 / 10) (y := Real.pi / 3)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hlt
      linarith
    · rw [heq] at hsin_lt; exact lt_irrefl _ hsin_lt
  linarith

private lemma lipschitzWith_circleOscillatoryS_one : LipschitzWith 7 (circleOscillatoryS 1) := by
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat]; let x : ℝ := Real.pi * (h₁ - h₂)
  have hcos_2x : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq x]
  have hnorm_sq : ‖circleOscillatoryS 1 h₁ - circleOscillatoryS 1 h₂‖ ^ 2 =
      4 * Real.sin x ^ 2 := by
    rw [circleOscillatoryS_def, circleOscillatoryS_def, ← toy2Vec_sub, norm_toy2Vec_sq]
    have hsub : Real.cos (2 * Real.pi * (1 : ℕ) * h₁) * Real.cos (2 * Real.pi * (1 : ℕ) * h₂) +
        Real.sin (2 * Real.pi * (1 : ℕ) * h₁) * Real.sin (2 * Real.pi * (1 : ℕ) * h₂) =
        Real.cos (2 * x) := by
      rw [← Real.cos_sub]; congr 1; dsimp only [x]; push_cast; ring
    linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * (1 : ℕ) * h₁) +
      Real.cos_sq_add_sin_sq (2 * Real.pi * (1 : ℕ) * h₂) - 2 * hsub - 2 * hcos_2x
  have hsin_le : 4 * Real.sin x ^ 2 ≤ (7 * |h₁ - h₂|) ^ 2 := by
    have h2 : Real.sin x ^ 2 ≤ x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x)) 2
    have h3 : (2 * |x|) ^ 2 ≤ (7 * |h₁ - h₂|) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [show 2 * |x| = (2 * Real.pi) * |h₁ - h₂| by
        dsimp only [x]; rw [abs_mul, abs_of_pos Real.pi_pos]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_seven_halves]) (abs_nonneg _)
    nlinarith [sq_abs x]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hnorm_sq.symm ▸ hsin_le)

/-- **Joint intended-domain non-vacuity witness**: at `k = 1`, `L* = 7` (deterministic) and
`L* = 64, σ = 1` (probabilistic), the map `S^{(1)}` witnesses `IsToy2ConstrainedDetMinimizer`,
`IsToy2ConstrainedDenoiser`, the `optimalDenoiser` linkage, and directly verifies the conclusions of
`toy2_constrainedDetMinimizer_l2_le` and `toy2_constrainedDenoiser_sub_limitOpt_l2_le`. -/
theorem toy2Convergence_nonvacuity :
    ∃ (Ψ : ℝ → EuclideanSpace ℝ (Fin 2))
      (D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsToy2ConstrainedDetMinimizer 1 7 Ψ ∧
      IsToy2ConstrainedDenoiser 1 64 1 D ∧
      (∀ w h, optimalDenoiser toy2CircleMeasure 1 w = toy2LimitOptDenoiser w h 1) ∧
      (∫ h in (0 : ℝ)..1, ‖Ψ h‖ ^ 2 ≤ 2 * ((7 : ℝ≥0) : ℝ) / (1 : ℕ)) ∧
      (∫ w, (∫ h in (0 : ℝ)..1, ‖D w h - toy2LimitOptDenoiser w h 1‖ ^ 2)
          ∂(toy2GaussianConvolution toy2CircleMeasure 1) ≤
        4 * ((64 : ℝ≥0) : ℝ) / (1 : ℕ) + Real.exp (-((64 : ℝ≥0) : ℝ) / (8 * 16))) := by
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) := circleOscillatoryS 1
  let D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ h ↦ circleOscillatoryS 1 h
  have hΨ_min : IsToy2ConstrainedDetMinimizer 1 7 Ψ := by
    rw [isToy2ConstrainedDetMinimizer_iff]
    refine ⟨lipschitzWith_circleOscillatoryS_one, fun Φ _ ↦ ?_⟩
    rw [show Ψ = toy2UnconstrainedDetOpt 1 from
      funext fun h ↦ (toy2UnconstrainedDetOpt_apply 1 h).symm,
      toy2DetLoss_unconstrainedDetOpt]
    exact toy2DetLoss_nonneg 1 Φ
  have hD_min : IsToy2ConstrainedDenoiser 1 64 1 D := by
    refine ⟨⟨fun w₁ w₂ h₁ h₂ ↦ ?_, fun _ h ↦ (norm_circleOscillatoryS 1 h).le⟩, fun D' _ ↦ ?_⟩
    · calc ‖circleOscillatoryS 1 h₁ - circleOscillatoryS 1 h₂‖
          ≤ ((7 : ℝ≥0) : ℝ) * |h₁ - h₂| := by
            simpa [dist_eq_norm, Real.dist_eq] using
              lipschitzWith_circleOscillatoryS_one.dist_le_mul h₁ h₂
        _ ≤ ((64 : ℝ≥0) : ℝ) * (‖w₁ - w₂‖ + |h₁ - h₂|) := by
            have hle : ((7 : ℝ≥0) : ℝ) * |h₁ - h₂| ≤ ((64 : ℝ≥0) : ℝ) * |h₁ - h₂| := by
              push_cast; gcongr; norm_num
            have hnn : (0 : ℝ) ≤ ((64 : ℝ≥0) : ℝ) * ‖w₁ - w₂‖ := by positivity
            linarith [mul_add ((64 : ℝ≥0) : ℝ) ‖w₁ - w₂‖ |h₁ - h₂|]
    · rw [show toy2EmpiricalDenoisingLoss 1 1 D = 0 by
        simp [toy2EmpiricalDenoisingLoss, toy2EmpiricalPointwiseLoss, D]]
      exact integral_nonneg fun w ↦ intervalIntegral.integral_nonneg zero_le_one fun h _ ↦
        mul_nonneg (toy2PosteriorWeight_nonneg 1 w _) (sq_nonneg _)
  exact ⟨Ψ, D, hΨ_min, hD_min, fun w h ↦ optimalDenoiser_toy2CircleMeasure_eq w h 1,
    toy2_constrainedDetMinimizer_l2_le one_pos hΨ_min,
    toy2_constrainedDenoiser_sub_limitOpt_l2_le one_pos (by norm_num) one_ne_zero hD_min⟩

end Papers.arxiv_2409_18359
