module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.PosteriorComparison
public import Papers.arxiv_2410_23285.TvCrude

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2410_23285.CondDensityBounds
import Papers.arxiv_2410_23285.RandomPerturbation
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Score-Estimation Error Bounds (`lem:estimation`)

Formalizes the density-ratio change-of-measure lemma (`integral_indicator_le_mul_of_density_le`),
the first score-estimation bound `eq:score-error-1` (`lemma_estimation_part1`), the auxiliary
high-probability event `setC` (`proof-lemma.tex:555`), and the second score-estimation bound
`eq:score-error-2` (`lemma_estimation_part2`) via a finite exponent `k = max 2 ⌈log T⌉₊` in
`arXiv:2410.23285v3` under standard Lean axioms.

## Main declarations

* `integrable_indicator_of_density_le`, `integral_indicator_le_mul_of_density_le`
* `integrable_estimation_part1`, `lemma_estimation_part1`
* `setC`, `setC_def`, `mem_setC_iff`, `measurableSet_setC`
* `stdGaussian_norm_gt_sqrt_add_le`, `prob_not_mem_setC_le`
* `lemma_estimation_part2_on_setC`, `lemma_estimation_part2_on_compl_setC`,
  `integrable_estimation_part2`, `lemma_estimation_part2`

## Formalization notes

See `Papers/arxiv-2410.23285/README.md` (`## Formalization Notes`) regarding
`proof-lemma.tex:591-604`: taking `k → ∞` diverges because of the `(4 k)` factor in the
`2 k`-th score moment bound, so the formalization uses the finite exponent `k = max 2 ⌈log T⌉₊`
to establish `eq:score-error-2`.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Reusable density-ratio change-of-measure lemmas -/

section DensityRatioChangeOfMeasure

/-- If `μ` and `ν` have nonnegative measurable densities `p` and `q` with respect to `ρ` and
`0 ≤ c`, any measurable `ν`-integrable `f` is `μ`-integrable on `{y | p y ≤ c * q y}`. -/
theorem integrable_indicator_of_density_le {E : Type*} [MeasurableSpace E] {ρ μ ν : Measure E}
    {p q : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hμ : μ = ρ.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (hν : ν = ρ.withDensity (fun y ↦ ENNReal.ofReal (q y)))
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν) :
    Integrable ({y | p y ≤ c * q y}.indicator f) μ := by
  set S : Set E := {y | p y ≤ c * q y}
  have hS : MeasurableSet S := measurableSet_le hp (hq.const_mul c)
  rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hp.aemeasurable
    (ae_of_all _ hp_nn)]
  rw [hν, TauCeti.Probability.integrable_withDensity_ofReal_iff hq.aemeasurable
    (ae_of_all _ hq_nn)] at hf_int
  refine (hf_int.norm.const_mul c).mono'
    (hp.smul (hf_meas.indicator hS)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hp_nn y),
    Real.norm_of_nonneg (hq_nn y)]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
    exact (mul_le_mul_of_nonneg_right hy (norm_nonneg (f y))).trans_eq (mul_assoc _ _ _)
  · rw [Set.indicator_of_notMem hy, norm_zero, mul_zero]
    exact mul_nonneg hc (mul_nonneg (hq_nn y) (norm_nonneg (f y)))

/-- If `μ` and `ν` have nonnegative measurable densities `p` and `q` with respect to `ρ`,
`0 ≤ c`, and `f ≥ 0` is measurable and `ν`-integrable, then
`∫ y, {y | p y ≤ c * q y}.indicator f y ∂μ ≤ c * ∫ y, f y ∂ν`. -/
theorem integral_indicator_le_mul_of_density_le {E : Type*} [MeasurableSpace E]
    {ρ μ ν : Measure E} {p q : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : Measurable p)
    (hq : Measurable q) (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hμ : μ = ρ.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (hν : ν = ρ.withDensity (fun y ↦ ENNReal.ofReal (q y)))
    {f : E → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f ν) :
    ∫ y, {y | p y ≤ c * q y}.indicator f y ∂μ ≤ c * ∫ y, f y ∂ν := by
  set S : Set E := {y | p y ≤ c * q y}
  have hS : MeasurableSet S := measurableSet_le hp (hq.const_mul c)
  have hint_lhs : Integrable (fun y ↦ p y • S.indicator f y) ρ := by
    have h1 := integrable_indicator_of_density_le hc hp hq hp_nn hq_nn hμ hν hf_meas hf_int
    rwa [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hp.aemeasurable
      (ae_of_all _ hp_nn)] at h1
  have hint_rhs : Integrable (fun y ↦ c * (q y • f y)) ρ := by
    rw [hν, TauCeti.Probability.integrable_withDensity_ofReal_iff hq.aemeasurable
      (ae_of_all _ hq_nn)] at hf_int
    exact hf_int.const_mul c
  rw [hμ, hν, TauCeti.Probability.integral_withDensity_ofReal hp.aemeasurable
      (ae_of_all _ hp_nn),
    TauCeti.Probability.integral_withDensity_ofReal hq.aemeasurable (ae_of_all _ hq_nn),
    ← integral_const_mul]
  refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
    exact (mul_le_mul_of_nonneg_right hy (hf_nn y)).trans_eq (mul_assoc _ _ _)
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact mul_nonneg hc (mul_nonneg (hq_nn y) (hf_nn y))

end DensityRatioChangeOfMeasure

/-! ### 2. Pushforward helpers on `eventBt` and Part 1 of `lem:estimation` -/

section Part1

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  nlinarith only [htri, sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v), norm_nonneg u, norm_nonneg v]

private lemma integrable_comp_yMid {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₂ : t ≤ T)
    (hs : Measurable (s t)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f (tildeLaw P₀ (tauMid T C₀ C₁ t))) :
    let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let T₁ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      samplerMid T C₀ C₁ s t p.1 p.2
    let S₁ := {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) y}
    Integrable (fun p ↦ S₁.indicator f (T₁ p)) P ∧
      ∫ p, S₁.indicator f (T₁ p) ∂P ≤ 4 * ∫ y, f y ∂(tildeLaw P₀ (tauMid T C₀ C₁ t)) := by
  intro P T₁ S₁
  have hσ : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hτMid : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep (t - 1), tau_lt_one hT hC₀ hC₁ hStep (t - 1)⟩
  have : IsProbabilityMeasure
      ((forwardLaw P₀ (alpha T C₀ C₁) t).map (samplerMidDet T C₀ C₁ s t)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_samplerMidDet T C₀ C₁ hs).aemeasurable).mpr inferInstance
  have hm_d : Measurable (yMidDensity P₀ T C₀ C₁ s t) := by
    rw [show yMidDensity P₀ T C₀ C₁ s t = _ from funext (yMidDensity_def P₀ T C₀ C₁ s t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_t : Measurable (tildeDensity P₀ (tauMid T C₀ C₁ t)) :=
    (contDiff_tildeDensity P₀ hτMid).continuous.measurable
  have hnn_d : ∀ y, 0 ≤ yMidDensity P₀ T C₀ C₁ s t y := fun y ↦ by
    rw [yMidDensity_def]; exact gaussConvDensity_nonneg _ hσ y
  have hnn_t : ∀ y, 0 ≤ tildeDensity P₀ (tauMid T C₀ C₁ t) y := fun y ↦
    (tildeDensity_pos P₀ hτMid y).le
  have hS₁ : MeasurableSet S₁ := measurableSet_le hm_d (hm_t.const_mul 4)
  have hm_T₁ : Measurable T₁ := measurable_samplerMid_uncurry T C₀ C₁ hs
  have hint_law : Integrable (S₁.indicator f) (yMidLaw P₀ T C₀ C₁ s t) :=
    integrable_indicator_of_density_le (c := 4) (by norm_num) hm_d hm_t hnn_d hnn_t
      (yMidLaw_eq_withDensity P₀ hs hσ) (tildeLaw_eq_withDensity P₀ hτMid) hf_meas hf_int
  have hbd := integral_indicator_le_mul_of_density_le (c := 4) (by norm_num) hm_d hm_t hnn_d hnn_t
    (yMidLaw_eq_withDensity P₀ hs hσ) (tildeLaw_eq_withDensity P₀ hτMid) hf_meas hf_nn hf_int
  rw [yMidLaw_eq_map_prod P₀ T C₀ C₁ hs] at hint_law hbd
  refine ⟨(integrable_map_measure (hf_meas.indicator hS₁).aestronglyMeasurable
    hm_T₁.aemeasurable).mp hint_law, ?_⟩
  rwa [integral_map hm_T₁.aemeasurable (hf_meas.indicator hS₁).aestronglyMeasurable] at hbd

private lemma integrable_comp_xShift {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₂ : t ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f (tildeLaw P₀ (tau T C₀ C₁ t))) :
    let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let T₂ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + (1 - alpha T C₀ C₁ t) • p.2
    let S₂ := {y | xShiftDensity P₀ T C₀ C₁ t y ≤ 2 * tildeDensity P₀ (tau T C₀ C₁ t) y}
    Integrable (fun p ↦ S₂.indicator f (T₂ p)) P ∧
      ∫ p, S₂.indicator f (T₂ p) ∂P ≤ 2 * ∫ y, f y ∂(tildeLaw P₀ (tau T C₀ C₁ t)) := by
  intro P T₂ S₂
  have hσ : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hm_d : Measurable (xShiftDensity P₀ T C₀ C₁ t) := by
    rw [show xShiftDensity P₀ T C₀ C₁ t = _ from funext (xShiftDensity_def P₀ T C₀ C₁ t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_t : Measurable (tildeDensity P₀ (tau T C₀ C₁ t)) :=
    (contDiff_tildeDensity P₀ hτ).continuous.measurable
  have hnn_d : ∀ y, 0 ≤ xShiftDensity P₀ T C₀ C₁ t y := fun y ↦ by
    rw [xShiftDensity_def]; exact gaussConvDensity_nonneg _ hσ y
  have hnn_t : ∀ y, 0 ≤ tildeDensity P₀ (tau T C₀ C₁ t) y := fun y ↦
    (tildeDensity_pos P₀ hτ y).le
  have hS₂ : MeasurableSet S₂ := measurableSet_le hm_d (hm_t.const_mul 2)
  have hm_T₂ : Measurable T₂ := by dsimp [T₂]; fun_prop
  have hint_law : Integrable (S₂.indicator f) (xShiftLaw P₀ T C₀ C₁ t) :=
    integrable_indicator_of_density_le (c := 2) (by norm_num) hm_d hm_t hnn_d hnn_t
      (xShiftLaw_eq_withDensity P₀ hσ) (tildeLaw_eq_withDensity P₀ hτ) hf_meas hf_int
  have hbd := integral_indicator_le_mul_of_density_le (c := 2) (by norm_num) hm_d hm_t hnn_d hnn_t
    (xShiftLaw_eq_withDensity P₀ hσ) (tildeLaw_eq_withDensity P₀ hτ) hf_meas hf_nn hf_int
  rw [xShiftLaw_def, gaussConvLaw_def] at hint_law hbd
  refine ⟨(integrable_map_measure (hf_meas.indicator hS₂).aestronglyMeasurable
    hm_T₂.aemeasurable).mp hint_law, ?_⟩
  rwa [integral_map hm_T₂.aemeasurable (hf_meas.indicator hS₂).aestronglyMeasurable] at hbd

private lemma integrable_comp_yStarMidShift {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₂ : t ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f (tildeLaw P₀ (tauMid T C₀ C₁ t))) :
    let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let T₃ := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2
    let S₃ := {y | yStarMidShiftDensity P₀ T C₀ C₁ t y ≤
      2 * tildeDensity P₀ (tauMid T C₀ C₁ t) y}
    Integrable (fun p ↦ S₃.indicator f (T₃ p)) P ∧
      ∫ p, S₃.indicator f (T₃ p) ∂P ≤ 2 * ∫ y, f y ∂(tildeLaw P₀ (tauMid T C₀ C₁ t)) := by
  intro P T₃ S₃
  have hσ : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτMid : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep (t - 1), tau_lt_one hT hC₀ hC₁ hStep (t - 1)⟩
  have : IsProbabilityMeasure
      ((forwardLaw P₀ (alpha T C₀ C₁) t).map (yStarMid P₀ T C₀ C₁ t)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_yStarMid P₀ hτ).measurable.aemeasurable).mpr inferInstance
  have hm_d : Measurable (yStarMidShiftDensity P₀ T C₀ C₁ t) := by
    rw [show yStarMidShiftDensity P₀ T C₀ C₁ t = _ from
      funext (yStarMidShiftDensity_def P₀ T C₀ C₁ t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_t : Measurable (tildeDensity P₀ (tauMid T C₀ C₁ t)) :=
    (contDiff_tildeDensity P₀ hτMid).continuous.measurable
  have hnn_d : ∀ y, 0 ≤ yStarMidShiftDensity P₀ T C₀ C₁ t y := fun y ↦ by
    rw [yStarMidShiftDensity_def]; exact gaussConvDensity_nonneg _ hσ y
  have hnn_t : ∀ y, 0 ≤ tildeDensity P₀ (tauMid T C₀ C₁ t) y := fun y ↦
    (tildeDensity_pos P₀ hτMid y).le
  have hS₃ : MeasurableSet S₃ := measurableSet_le hm_d (hm_t.const_mul 2)
  have hm_ystar : Measurable (yStarMid P₀ T C₀ C₁ t) := (continuous_yStarMid P₀ hτ).measurable
  have hm_T₃ : Measurable T₃ := by dsimp [T₃]; fun_prop
  have hint_law : Integrable (S₃.indicator f) (yStarMidShiftLaw P₀ T C₀ C₁ t) :=
    integrable_indicator_of_density_le (c := 2) (by norm_num) hm_d hm_t hnn_d hnn_t
      (yStarMidShiftLaw_eq_withDensity P₀ hτ hσ) (tildeLaw_eq_withDensity P₀ hτMid) hf_meas hf_int
  have hbd := integral_indicator_le_mul_of_density_le (c := 2) (by norm_num) hm_d hm_t hnn_d hnn_t
    (yStarMidShiftLaw_eq_withDensity P₀ hτ hσ) (tildeLaw_eq_withDensity P₀ hτMid)
    hf_meas hf_nn hf_int
  rw [yStarMidShiftLaw_eq_map_prod P₀ hτ] at hint_law hbd
  refine ⟨(integrable_map_measure (hf_meas.indicator hS₃).aestronglyMeasurable
    hm_T₃.aemeasurable).mp hint_law, ?_⟩
  rwa [integral_map hm_T₃.aemeasurable (hf_meas.indicator hS₃).aestronglyMeasurable] at hbd

private lemma part1_core {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ C₂ C₃ c_R : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    let F := ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
      (fun p ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
          (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
        (s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) -
          tildeScore P₀ (tau T C₀ C₁ t) (p.1 + (1 - alpha T C₀ C₁ t) • p.2))‖ ^ 2)
    Integrable F P ∧ ∫ p, F p ∂P ≤ 8 * (ε (t - 1)) ^ 2 + 8 * (ε t) ^ 2 := by
  intro P F
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨hs_prev_m, hs_prev_int, hs_prev_eq⟩ := hsc.1 (t - 1) (by omega) (by omega)
  obtain ⟨hs_t_m, hs_t_int, hs_t_eq⟩ := hsc.1 t (by omega) ht₂
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep2 t, tau_lt_one hT hC₀ hC₁ hStep2 t⟩
  have hτMid : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def, ← tau_def]
    exact ⟨tau_pos hT hC₀ hC₁ hStep2 (t - 1), tau_lt_one hT hC₀ hC₁ hStep2 (t - 1)⟩
  have hlaw_prev : forwardLaw P₀ (alpha T C₀ C₁) (t - 1) = tildeLaw P₀ (tauMid T C₀ C₁ t) := by
    rw [tauMid_def, ← tau_def]
    exact forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep2 (by omega) (by omega)
  have hlaw_t : forwardLaw P₀ (alpha T C₀ C₁) t = tildeLaw P₀ (tau T C₀ C₁ t) :=
    forwardLaw_eq_tildeLaw P₀ hT hC₀ hC₁ hStep2 (by omega) ht₂
  rw [hlaw_prev, show tau T C₀ C₁ (t - 1) = tauMid T C₀ C₁ t by rw [tau_def, tauMid_def]]
    at hs_prev_int hs_prev_eq
  rw [hlaw_t] at hs_t_int hs_t_eq
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ‖s (t - 1) y - tildeScore P₀ (tauMid T C₀ C₁ t) y‖ ^ 2
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ‖s t y - tildeScore P₀ (tau T C₀ C₁ t) y‖ ^ 2
  have hf₁_m : Measurable f₁ :=
    ((hs_prev_m.sub (contDiff_tildeScore P₀ hτMid).continuous.measurable).norm).pow_const 2
  have hf₂_m : Measurable f₂ :=
    ((hs_t_m.sub (contDiff_tildeScore P₀ hτ).continuous.measurable).norm).pow_const 2
  have h1 := integrable_comp_yMid P₀ hT hC₀ hC₁ hStep2 ht₂ hs_t_m hf₁_m
    (fun _ ↦ sq_nonneg _) hs_prev_int
  have h2 := integrable_comp_xShift P₀ hT hC₀ hC₁ hStep2 ht₂ hf₂_m
    (fun _ ↦ sq_nonneg _) hs_t_int
  have hE_meas : MeasurableSet
      ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t) :=
    ((measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).preimage measurable_fst).inter
      (measurableSet_eventBt P₀ hT hC₀ hC₁ hStep2 ht₂ hs_t_m)
  have hm_T₁ := measurable_samplerMid_uncurry T C₀ C₁ hs_t_m
  have hm_F : Measurable F := by
    refine Measurable.indicator ?_ hE_meas
    refine ((Measurable.sub ?_ ?_).norm).pow_const 2
    · exact ((hs_prev_m.comp hm_T₁).sub
        ((contDiff_tildeScore P₀ hτMid).continuous.measurable.comp hm_T₁)).const_smul
        ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2))
    · have hm_T₂ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1 + (1 - alpha T C₀ C₁ t) • p.2) := by fun_prop
      exact (hs_t_m.comp hm_T₂).sub ((contDiff_tildeScore P₀ hτ).continuous.measurable.comp hm_T₂)
  have hα_pos : 0 < alpha T C₀ C₁ t := by linarith [alpha_gt_half hT hC₀ hC₁ hStep2 t]
  have hα_lt : alpha T C₀ C₁ t < 1 := alpha_lt_one hT hC₀ hC₁ hStep2 ht₂
  have hα3_le : ((alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 1 := by
    have h1 : (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hα_pos.le hα_lt.le (by positivity)
    exact pow_le_one₀ (by positivity) h1
  set S₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 4 * tildeDensity P₀ (tauMid T C₀ C₁ t) y}
  set S₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | xShiftDensity P₀ T C₀ C₁ t y ≤ 2 * tildeDensity P₀ (tau T C₀ C₁ t) y}
  have hdom (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      F p ≤ 2 * S₁.indicator f₁ (samplerMid T C₀ C₁ s t p.1 p.2) +
        2 * S₂.indicator f₂ (p.1 + (1 - alpha T C₀ C₁ t) • p.2) := by
    by_cases hp : p ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t
    · have hBt := (mem_eventBt_iff P₀ T C₀ C₁ s t p).mp hp.2
      dsimp only [F]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hBt.1, Set.indicator_of_mem hBt.2.1]
      set u := (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
        (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2))
      set v := s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) -
        tildeScore P₀ (tau T C₀ C₁ t) (p.1 + (1 - alpha T C₀ C₁ t) • p.2)
      have huv := norm_sub_sq_le_two_mul u v
      have hu_sq : ‖u‖ ^ 2 ≤ f₁ (samplerMid T C₀ C₁ s t p.1 p.2) := by
        dsimp only [u, f₁]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hα3_le
      linarith
    · dsimp only [F]; rw [Set.indicator_of_notMem hp]
      exact add_nonneg
        (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
        (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hdom_int := (h1.1.const_mul 2).add (h2.1.const_mul 2)
  have hF_int : Integrable F P := hdom_int.mono' hm_F.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hF_nn p)]; exact hdom p)
  refine ⟨hF_int, ?_⟩
  calc ∫ p, F p ∂P
      ≤ ∫ p, (2 * S₁.indicator f₁ (samplerMid T C₀ C₁ s t p.1 p.2) +
          2 * S₂.indicator f₂ (p.1 + (1 - alpha T C₀ C₁ t) • p.2)) ∂P :=
        integral_mono hF_int hdom_int hdom
    _ = 2 * ∫ p, S₁.indicator f₁ (samplerMid T C₀ C₁ s t p.1 p.2) ∂P +
        2 * ∫ p, S₂.indicator f₂ (p.1 + (1 - alpha T C₀ C₁ t) • p.2) ∂P := by
        rw [integral_add (h1.1.const_mul 2) (h2.1.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (4 * (ε (t - 1)) ^ 2) + 2 * (2 * (ε t) ^ 2) := by
        have hb1 := h1.2; rw [hs_prev_eq] at hb1
        have hb2 := h2.2; rw [hs_t_eq] at hb2
        linarith
    _ ≤ 8 * (ε (t - 1)) ^ 2 + 8 * (ε t) ^ 2 := by linarith [sq_nonneg (ε t)]

/-- Integrability of the score-estimation difference on `A_t ∩ B_t` in `eq:score-error-1`. -/
theorem integrable_estimation_part1
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    Integrable
      (({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
        (fun p ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
              tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
          (s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) -
            tildeScore P₀ (tau T C₀ C₁ t) (p.1 + (1 - alpha T C₀ C₁ t) • p.2))‖ ^ 2))
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
  (part1_core P₀ hT hC₀ hC₁ hStep ht₁ ht₂ hScore).1

/-- **Lemma `lem:estimation`, Part 1** (`eq:score-error-1`, `analysis.tex:300–303`):
on `A_t ∩ B_t`, the squared estimation error of the two-step score difference is bounded by
`8 ε_{t-1}² + 8 ε_t²`. -/
theorem lemma_estimation_part1
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 4) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ({p | p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
        (fun p ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
            (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
              tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
          (s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) -
            tildeScore P₀ (tau T C₀ C₁ t) (p.1 + (1 - alpha T C₀ C₁ t) • p.2))‖ ^ 2) p
      ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
    8 * (ε (t - 1)) ^ 2 + 8 * (ε t) ^ 2 :=
  (part1_core P₀ hT hC₀ hC₁ hStep ht₁ ht₂ hScore).2

end Part1

/-! ### 3. Event `setC` and Part 2 of `lem:estimation` -/

section Part2

/-- Auxiliary good event `\mathcal{C}_t` (`proof-lemma.tex:555`) bounding both the single-step
score estimation error `‖s_t(X_t) - s⋆_t(X_t)‖` and the Gaussian perturbation norm `‖Z_t^mid‖`. -/
def setC {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ C₅ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | ‖s t p.1 - tildeScore P₀ (tau T C₀ C₁ t) p.1‖ ≤
      C₅ / (1 - alpha T C₀ C₁ t) * √(tau T C₀ C₁ t * (d : ℝ) * Real.log T) ∧
    ‖p.2‖ ≤ √(d : ℝ) + C₅ * √(Real.log T)}

/-- Unfolding formula for `setC`. -/
theorem setC_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ C₅ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    setC P₀ T C₀ C₁ C₅ s t =
      {p | ‖s t p.1 - tildeScore P₀ (tau T C₀ C₁ t) p.1‖ ≤
          C₅ / (1 - alpha T C₀ C₁ t) * √(tau T C₀ C₁ t * (d : ℝ) * Real.log T) ∧
        ‖p.2‖ ≤ √(d : ℝ) + C₅ * √(Real.log T)} := by
  rw [setC]

/-- Membership characterization for `setC`. -/
@[simp] theorem mem_setC_iff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ C₅ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    p ∈ setC P₀ T C₀ C₁ C₅ s t ↔
      ‖s t p.1 - tildeScore P₀ (tau T C₀ C₁ t) p.1‖ ≤
        C₅ / (1 - alpha T C₀ C₁ t) * √(tau T C₀ C₁ t * (d : ℝ) * Real.log T) ∧
      ‖p.2‖ ≤ √(d : ℝ) + C₅ * √(Real.log T) := by
  rw [setC_def, Set.mem_ofPred_eq]

/-- Measurability of `setC` when `tau T C₀ C₁ t ∈ (0, 1)` and `s t` is measurable. -/
theorem measurableSet_setC {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] (T : ℕ) (C₀ C₁ C₅ : ℝ)
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) (hs : Measurable (s t)) :
    MeasurableSet (setC P₀ T C₀ C₁ C₅ s t) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖s t p.1 - tildeScore P₀ (tau T C₀ C₁ t) p.1‖) :=
    ((hs.comp measurable_fst).sub
      ((contDiff_tildeScore P₀ hτ).continuous.measurable.comp measurable_fst)).norm
  rw [setC_def]
  exact (measurableSet_le hm measurable_const).inter
    (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)

/-- Laurent–Massart Gaussian concentration tail bound:
`P(‖Z‖ > √d + C₅ √(log T)) ≤ T^{-20}` for `Z ~ N(0, I_d)`, `d ≥ 1`, `T ≥ 2`, `C₅ ≥ 10`. -/
theorem stdGaussian_norm_gt_sqrt_add_le {d T : ℕ} {C₅ : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₅ : 10 ≤ C₅) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | √(d : ℝ) + C₅ * √(Real.log T) < ‖z‖} ≤
      (T : ℝ) ^ (-(20 : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlogT_pos : 0 < Real.log T := by linarith [log_ge_half hT]
  set r : ℝ := √(d : ℝ) + C₅ * √(Real.log T)
  have hr_gt : √(d : ℝ) < r := by
    dsimp only [r]; linarith [mul_pos (by linarith : (0 : ℝ) < C₅) (Real.sqrt_pos.mpr hlogT_pos)]
  have hr_pos : 0 < r := hsd_pos.trans hr_gt
  set t₀ : ℝ := (1 - √(d : ℝ) / r) / 2
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; have hq := (div_lt_one hr_pos).mpr hr_gt; linarith
  have ht₀_lt : t₀ < 1 / 2 := by dsimp only [t₀]; have hq := div_pos hsd_pos hr_pos; linarith
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by
    simp [TauCeti.Probability.stdGaussian_map_norm_sq]
  have hint_exp : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (t₀ * ‖z‖ ^ 2)) (stdGaussian _) := by
    have hmem : t₀ ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure d) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hd_pos]; exact ht₀_lt
    change Integrable (fun x : ℝ ↦ Real.exp (t₀ * x))
      (TauCeti.Probability.chiSquaredMeasure d) at hmem
    rw [← hmap] at hmem
    exact (integrable_map_measure
      (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t₀ * x)))
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ 2).aemeasurable).mp hmem
  have hmgf : mgf (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussian _) t₀ =
      (r / √(d : ℝ)) ^ ((d : ℝ) / 2) := by
    have hmgf_map : mgf (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussian _) t₀ =
        mgf id (TauCeti.Probability.chiSquaredMeasure d) t₀ := by
      rw [← hmap, mgf, mgf, integral_map (by fun_prop) (by fun_prop)]; rfl
    have ht₀_lt' : t₀ < (2 : ℝ)⁻¹ := by rwa [← one_div]
    rw [hmgf_map, TauCeti.Probability.mgf_id_chiSquaredMeasure hd_pos.le ht₀_lt']
    have h1_2t : 1 - 2 * t₀ = √(d : ℝ) / r := by dsimp only [t₀]; ring
    rw [h1_2t, Real.rpow_neg (div_nonneg hsd_pos.le hr_pos.le),
      ← Real.inv_rpow (div_nonneg hsd_pos.le hr_pos.le), inv_div]
  have hsub : {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} ⊆ {z | r ^ 2 ≤ ‖z‖ ^ 2} :=
    fun z hz ↦ pow_le_pow_left₀ hr_pos.le (by exact (hz : r < ‖z‖).le) 2
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (X := fun z ↦ ‖z‖ ^ 2) (r ^ 2) (t := t₀) ht₀_pos.le hint_exp
  rw [hmgf, Real.rpow_def_of_pos (div_pos hr_pos hsd_pos), ← Real.exp_add] at hchernoff
  have harg : -t₀ * r ^ 2 + Real.log (r / √(d : ℝ)) * ((d : ℝ) / 2) ≤
      -(20 : ℝ) * Real.log T := by
    have ht0_r2 : -t₀ * r ^ 2 = -r ^ 2 / 2 + r * √(d : ℝ) / 2 := by
      dsimp only [t₀]; field_simp [hr_pos.ne']; ring
    have hd_div : (d : ℝ) / √(d : ℝ) = √(d : ℝ) := by
      rw [div_eq_iff hsd_pos.ne', Real.mul_self_sqrt hd_pos.le]
    have hlog_mul : Real.log (r / √(d : ℝ)) * ((d : ℝ) / 2) ≤
        r * √(d : ℝ) / 2 - (d : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (div_pos hr_pos hsd_pos)) (by positivity : 0 ≤ (d : ℝ) / 2)
      calc Real.log (r / √(d : ℝ)) * ((d : ℝ) / 2)
          ≤ (r / √(d : ℝ) - 1) * ((d : ℝ) / 2) := h1
        _ = r * ((d : ℝ) / √(d : ℝ)) / 2 - (d : ℝ) / 2 := by ring
        _ = r * √(d : ℝ) / 2 - (d : ℝ) / 2 := by rw [hd_div]
    have hdiff_sq : -r ^ 2 / 2 + r * √(d : ℝ) - (d : ℝ) / 2 =
        -(C₅ ^ 2 / 2) * Real.log T := by
      have hsq : (r - √(d : ℝ)) ^ 2 = C₅ ^ 2 * Real.log T := by
        dsimp only [r]; rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hlogT_pos.le]
      have hd_sq : (d : ℝ) = (√(d : ℝ)) ^ 2 := (Real.sq_sqrt hd_pos.le).symm
      linarith
    have hC5_sq : (20 : ℝ) ≤ C₅ ^ 2 / 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hC5_sq) hlogT_pos.le]
  refine (measureReal_mono hsub).trans (hchernoff.trans ?_)
  exact (Real.exp_le_exp.mpr harg).trans_eq (by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < T), mul_comm])

/-- Tail probability bound for `(setC P₀ T C₀ C₁ C₅ s t)ᶜ` under
`forwardLaw t ⊗ stdGaussian`. -/
theorem prob_not_mem_setC_le {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {C₀ C₁ C₅ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC₅ : 10 ≤ C₅)
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
        (setC P₀ T C₀ C₁ C₅ s t)ᶜ ≤
      (1 - alpha T C₀ C₁ t) ^ 2 / (C₅ ^ 2 * tau T C₀ C₁ t * (d : ℝ) * Real.log T) *
          (ε t) ^ 2 +
        (T : ℝ) ^ (-(20 : ℝ)) := by
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨_, hs_int, hs_eq⟩ := hsc.1 t ht₁ ht₂
  set μ := forwardLaw P₀ (alpha T C₀ C₁) t
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hτ_pos : 0 < tau T C₀ C₁ t := tau_pos hT hC₀ hC₁ hStep t
  have h1α_pos : 0 < 1 - alpha T C₀ C₁ t := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogT_pos : 0 < Real.log T := by linarith [log_ge_half hT]
  set R₁ : ℝ := C₅ / (1 - alpha T C₀ C₁ t) * √(tau T C₀ C₁ t * (d : ℝ) * Real.log T)
  have hR₁_pos : 0 < R₁ := by positivity
  set S₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | R₁ < ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖}
  set S₂ : Set (EuclideanSpace ℝ (Fin d)) := {z | √(d : ℝ) + C₅ * √(Real.log T) < ‖z‖}
  have hsub : (setC P₀ T C₀ C₁ C₅ s t)ᶜ ⊆ (S₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ S₂) := by
    intro p hp
    simp only [Set.mem_compl_iff, mem_setC_iff, not_and_or, not_le] at hp
    exact hp.elim (fun h1 ↦ Or.inl ⟨h1, Set.mem_univ _⟩) (fun h2 ↦ Or.inr ⟨Set.mem_univ _, h2⟩)
  have hunion : (μ.prod γ).real (setC P₀ T C₀ C₁ C₅ s t)ᶜ ≤ μ.real S₁ + γ.real S₂ := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul, le_refl]
  have hS₁_sub : S₁ ⊆ {x | R₁ ^ 2 ≤ ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2} :=
    fun x hx ↦ pow_le_pow_left₀ hR₁_pos.le (by exact (hx : R₁ < _).le) 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hs_int
    (R₁ ^ 2)
  rw [hs_eq] at hmarkov
  have hR₁_sq : R₁ ^ 2 = C₅ ^ 2 * tau T C₀ C₁ t * (d : ℝ) * Real.log T /
      (1 - alpha T C₀ C₁ t) ^ 2 := by
    dsimp only [R₁]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hR₁_sq_pos : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁_pos
  have hS₁_le : μ.real S₁ ≤
      (1 - alpha T C₀ C₁ t) ^ 2 / (C₅ ^ 2 * tau T C₀ C₁ t * (d : ℝ) * Real.log T) *
        (ε t) ^ 2 := by
    refine (measureReal_mono hS₁_sub).trans ?_
    have h1 : μ.real {x | R₁ ^ 2 ≤ ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2} ≤
        (ε t) ^ 2 / R₁ ^ 2 :=
      (le_div_iff₀' hR₁_sq_pos).mpr hmarkov
    refine h1.trans_eq ?_
    rw [hR₁_sq]
    field_simp [h1α_pos.ne', hτ_pos.ne', hd_pos.ne', hlogT_pos.ne']
  have hS₂_le := stdGaussian_norm_gt_sqrt_add_le hd hT hC₅
  linarith

private lemma samplerMid_sub_yStarMid_shift {d T : ℕ}
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (C₀ C₁ : ℝ) (t : ℕ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    samplerMid T C₀ C₁ s t x z - (yStarMid P₀ T C₀ C₁ t x + (1 - alpha T C₀ C₁ t) • z) =
      ((√(alpha T C₀ C₁ t))⁻¹ * ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t))) •
        (s t x - tildeScore P₀ (tau T C₀ C₁ t) x) := by
  rw [samplerMid_def, samplerMidDet_def, yStarMid_def]
  rw [add_sub_add_right_eq_sub, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul]

private lemma inv_sqrt_alpha_mul_div_le {T : ℕ} {C₀ C₁ : ℝ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (t : ℕ) :
    (√(alpha T C₀ C₁ t))⁻¹ * ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) ≤
      1 - alpha T C₀ C₁ t := by
  set a := alpha T C₀ C₁ t
  have ha_23 : 2 / 3 ≤ a := alpha_two_thirds_le hT hC₀ hC₁ hStep t
  have ha_pos : 0 < a := by linarith
  have ha_sq : 4 / 9 ≤ a ^ 2 := by nlinarith
  have h4a3 : 1 ≤ 4 * a ^ 3 := by nlinarith
  have hprod : 1 ≤ 2 * a * √a := by
    have hsq : (1 : ℝ) ≤ (2 * a * √a) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le]; linarith
    rw [← Real.sqrt_one]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hinv : (√a)⁻¹ * (2 * a)⁻¹ ≤ 1 := by
    rw [← mul_inv, mul_comm (√a) (2 * a)]
    exact inv_le_one_of_one_le₀ hprod
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr (alpha_le_one hT hC₀ hC₁ hStep t)
  calc (√a)⁻¹ * ((1 - a) / (2 * a)) = ((√a)⁻¹ * (2 * a)⁻¹) * (1 - a) := by ring
    _ ≤ 1 * (1 - a) := mul_le_mul_of_nonneg_right hinv h1a_nn
    _ = 1 - a := one_mul _

private lemma score_measurable_at {d T : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    Measurable (s t) :=
  (((scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore).1 t ht₁ ht₂).1

private lemma tau_mem_Ioo {T : ℕ} {C₀ C₁ : ℝ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (t : ℕ) :
    tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
  ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩

private lemma tauMid_mem_Ioo {T : ℕ} {C₀ C₁ : ℝ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (t : ℕ) :
    tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
  rw [tauMid_def, ← tau_def]
  exact tau_mem_Ioo hT hC₀ hC₁ hStep (t - 1)

/-- Part 2 of Lemma `lem:estimation` restricted to `A_t ∩ B_t ∩ C_t` (`eq:exp-tau-ub`). -/
theorem lemma_estimation_part2_on_setC
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R C₅ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hC₅ : 0 ≤ C₅) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hSmall : C₁ * (d : ℝ) * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    let c_τ := 2 * C₁ + 2
    let θ' := (c_τ + 6) * (2 * C₂) + (2 + 3 * C₅) ^ 2
    let C_on := (2 * (2 * c_τ + 32) * θ') ^ 2
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ({p | p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t ∩
          setC P₀ T C₀ C₁ C₅ s t).indicator
        (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ (tauMid T C₀ C₁ t)
            (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2) p
      ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
    C_on * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 * (ε t) ^ 2 := by
  intro c_τ θ' C_on
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have hC₁_nn : 0 ≤ C₁ := by linarith only [hC₀, hC₁]
  have hC₂_nn : 0 ≤ C₂ := by linarith only [hC₂]
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 :=
    step_le_of_small hd hT hC₁_nn hC₂_nn (by norm_num) hSmall
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨hs_m, hs_int, hs_eq⟩ := hsc.1 t (by omega) ht₂
  set τ := tau T C₀ C₁ t
  set τm := tauMid T C₀ C₁ t
  set α := alpha T C₀ C₁ t
  have hα_pos : 0 < α := by linarith only [alpha_gt_half hT hC₀_pos hC₁ hStep t]
  have hα_lt : α < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep ht₂
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀_pos hC₁ hStep t
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨hτ_pos, hτ_lt⟩
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁
  have hτm_lt : τm < τ := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_pos : 0 < τm := by linarith only [hτ_pos, hτm_ge]
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτm_pos, hτm_lt.trans hτ_lt⟩
  have hτm_lb : (T : ℝ) ^ (-c_τ) ≤ τm := by
    dsimp only [c_τ]; exact tauMid_rpow_lb hT hC₀ hC₁ hStep ht₁
  have hcτ_ge2 : 2 ≤ c_τ := by dsimp only [c_τ]; linarith only [hC₁_nn]
  have hcτ_nn : 0 ≤ c_τ := by linarith only [hcτ_ge2]
  have hθ'_ge : 1 ≤ θ' := by
    dsimp only [θ']; nlinarith only [sq_nonneg (2 + 3 * C₅), hcτ_ge2, hC₂]
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hlog_pos : 0 < Real.log T := by linarith only [hlog_ge]
  have hdlog_pos : 0 < (d : ℝ) * Real.log T := by positivity
  have hτmdlog_pos : 0 < τm * (d : ℝ) * Real.log T := by positivity
  have h1α_le_τ : 1 - α ≤ (1 / 2) * τ := by
    have hq := one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
    rw [← tau_def, div_le_iff₀ hτ_pos] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right hStep hτ_pos.le)
  have h1α_le_sqrt_τm : 1 - α ≤ √τm := by
    have h1 : 1 - α ≤ τm := by linarith only [h1α_le_τ, hτm_ge]
    have hsqrt_le : √τm ≤ 1 := Real.sqrt_le_one.mpr (hτm_lt.trans hτ_lt).le
    nlinarith only [h1, Real.sq_sqrt hτm_pos.le, Real.sqrt_nonneg τm, hsqrt_le]
  set P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
  set E := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
    p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩
    eventBt P₀ T C₀ C₁ s t ∩ setC P₀ T C₀ C₁ C₅ s t
  have hE_meas : MeasurableSet E :=
    (((measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).preimage measurable_fst).inter
      (measurableSet_eventBt P₀ hT hC₀_pos hC₁ hStep ht₂ hs_m)).inter
      (measurableSet_setC P₀ T C₀ C₁ C₅ hτ hs_m)
  set B_J : ℝ := 2 * (2 * c_τ + 32) * θ' * ((d : ℝ) * Real.log T / τ)
  have hBJ_nn : 0 ≤ B_J := by dsimp only [B_J]; positivity
  have hpt : ∀ p ∈ E,
      ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2)‖ ^ 2 ≤
      C_on * ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 *
        ‖s t p.1 - tildeScore P₀ τ p.1‖ ^ 2 := fun p hp ↦ by
    rcases hp with ⟨⟨hpA, _⟩, hpC⟩
    have hx_dens : -Real.log (tildeDensity P₀ τ p.1) ≤ C₂ * (d : ℝ) * Real.log T :=
      ((mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t p.1).mp hpA).1
    have hy_dens : -Real.log (tildeDensity P₀ τm (yStarMid P₀ T C₀ C₁ t p.1)) ≤
        (2 * C₂) * (d : ℝ) * Real.log T :=
      neg_log_tildeDensity_yStarMid_le P₀ hd hT hC₀ hC₁ hC₂ hSmall ht₁ ht₂ hx_dens
    have hpC' := (mem_setC_iff P₀ T C₀ C₁ C₅ s t p).mp hpC
    set y₁ := samplerMid T C₀ C₁ s t p.1 p.2
    set y₀ := yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2
    have hdiff : y₁ - y₀ =
        ((√α)⁻¹ * ((1 - α) / (2 * α))) • (s t p.1 - tildeScore P₀ τ p.1) :=
      samplerMid_sub_yStarMid_shift s P₀ C₀ C₁ t p.1 p.2
    have hy10_norm : ‖y₁ - y₀‖ ≤ (1 - α) * ‖s t p.1 - tildeScore P₀ τ p.1‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (inv_sqrt_alpha_mul_div_le hT hC₀_pos hC₁ hStep t)
        (norm_nonneg _)
    have hz_bd : (1 - α) * ‖p.2‖ ≤ (2 + C₅) * √(τm * (d : ℝ) * Real.log T) := by
      have hsd : √(d : ℝ) ≤ 2 * √((d : ℝ) * Real.log T) := by
        have h1 : (d : ℝ) ≤ 4 * ((d : ℝ) * Real.log T) := by nlinarith only [hlog_ge, hd_ge1]
        exact (Real.sqrt_le_sqrt h1).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)])
      have hlog_bd : √(Real.log T) ≤ √((d : ℝ) * Real.log T) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left hlog_pos.le hd_ge1)
      calc (1 - α) * ‖p.2‖
          ≤ √τm * (√(d : ℝ) + C₅ * √(Real.log T)) :=
            mul_le_mul h1α_le_sqrt_τm hpC'.2 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ √τm * (2 * √((d : ℝ) * Real.log T) + C₅ * √((d : ℝ) * Real.log T)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hsd (mul_le_mul_of_nonneg_left hlog_bd hC₅)) (Real.sqrt_nonneg _)
        _ = (2 + C₅) * √(τm * (d : ℝ) * Real.log T) := by
            rw [mul_assoc τm, Real.sqrt_mul hτm_pos.le]; ring
    have hy_step_bd : ‖y₁ - y₀‖ ≤ 2 * C₅ * √(τm * (d : ℝ) * Real.log T) := by
      have h1 : (1 - α) * ‖s t p.1 - tildeScore P₀ τ p.1‖ ≤
          C₅ * √(τ * (d : ℝ) * Real.log T) := by
        refine (mul_le_mul_of_nonneg_left hpC'.1 h1α_pos.le).trans_eq ?_
        dsimp only [α, τ]; rw [← mul_assoc, mul_comm (1 - _), div_mul_cancel₀ _ h1α_pos.ne']
      have hτ_le_2τm : τ ≤ 2 * τm := by linarith only [hτm_ge]
      have hmul : τ * (d : ℝ) * Real.log T ≤ 4 * (τm * (d : ℝ) * Real.log T) := by
        nlinarith only [hτ_le_2τm, hτm_pos, hdlog_pos]
      have hsqrt_τ : √(τ * (d : ℝ) * Real.log T) ≤ 2 * √(τm * (d : ℝ) * Real.log T) :=
        (Real.sqrt_le_sqrt hmul).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)])
      have h2 := mul_le_mul_of_nonneg_left hsqrt_τ hC₅
      linarith only [hy10_norm, h1, h2]
    have hjac_bd : ∀ w ∈ Metric.closedBall y₀ ‖y₁ - y₀‖,
        ‖fderiv ℝ (tildeScore P₀ τm) w‖ ≤ B_J := fun w hw ↦ by
      rw [← tildeJacobian_def]
      have hw_dist : ‖w - y₀‖ ≤ ‖y₁ - y₀‖ := by
        rwa [Metric.mem_closedBall, dist_eq_norm] at hw
      have hw_shift : ‖w - yStarMid P₀ T C₀ C₁ t p.1‖ ≤
          (2 + 3 * C₅) * √(τm * (d : ℝ) * Real.log T) := by
        have htri := norm_sub_le_norm_sub_add_norm_sub w y₀ (yStarMid P₀ T C₀ C₁ t p.1)
        have hy0_shift : ‖y₀ - yStarMid P₀ T C₀ C₁ t p.1‖ = (1 - α) * ‖p.2‖ := by
          dsimp only [y₀]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1α_pos.le]
        linarith only [htri, hw_dist, hy0_shift, hy_step_bd, hz_bd]
      have hw_dens : -Real.log (tildeDensity P₀ τm w) ≤ θ' * (d : ℝ) * Real.log T := by
        have hshift := neg_log_tildeDensity_shift_le P₀ (c := c_τ) (θ := 2 * C₂) (τ := τm)
          hd hT hcτ_nn (by linarith only [hC₂]) hτm hτm_lb hy_dens w
        have hsq : ‖w - yStarMid P₀ T C₀ C₁ t p.1‖ ^ 2 / (τm * (d : ℝ) * Real.log T) ≤
            (2 + 3 * C₅) ^ 2 := (div_le_iff₀ hτmdlog_pos).mpr <|
          (pow_le_pow_left₀ (norm_nonneg _) hw_shift 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt hτmdlog_pos.le])
        have hθ_eq : ((c_τ + 6) * (2 * C₂) + (2 + 3 * C₅) ^ 2) * (d : ℝ) * Real.log T =
            θ' * (d : ℝ) * Real.log T := rfl
        have hstep1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add (le_refl ((c_τ + 6) * (2 * C₂))) hsq)
            (Nat.cast_nonneg d)) hlog_pos.le
        exact hshift.trans (hstep1.trans_eq hθ_eq)
      have hop := opNorm_tildeJacobian_le_of_neg_log_density P₀ hd hT hcτ_nn hθ'_ge hτm hτm_lb
        hw_dens
      have hτm_inv : (2 * c_τ + 32) * (θ' * (d : ℝ) * Real.log T) / τm ≤ B_J := by
        have hinv : τm⁻¹ ≤ 2 * τ⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hτm_pos]
          have h1 : τ⁻¹ * ((1 / 2) * τ) ≤ τ⁻¹ * τm :=
            mul_le_mul_of_nonneg_left hτm_ge (inv_nonneg.mpr hτ_pos.le)
          have h2 : τ⁻¹ * ((1 / 2) * τ) = 1 / 2 := by field_simp [hτ_pos.ne']
          rw [show (2 * τ⁻¹) * τm = 2 * (τ⁻¹ * τm) by ring]; linarith only [h1, h2]
        calc (2 * c_τ + 32) * (θ' * (d : ℝ) * Real.log T) / τm
            = (2 * c_τ + 32) * (θ' * (d : ℝ) * Real.log T) * τm⁻¹ := div_eq_mul_inv _ _
          _ ≤ (2 * c_τ + 32) * (θ' * (d : ℝ) * Real.log T) * (2 * τ⁻¹) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = B_J := by dsimp only [B_J]; ring
      exact hop.trans hτm_inv
    have hmvt := (convex_closedBall y₀ ‖y₁ - y₀‖).norm_image_sub_le_of_norm_fderiv_le
      (f := tildeScore P₀ τm)
      (fun w _ ↦ (contDiff_tildeScore P₀ hτm).differentiable (by simp) w)
      hjac_bd (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm])
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (hmvt.trans (mul_le_mul_of_nonneg_left hy10_norm hBJ_nn)) 2).trans_eq ?_
    dsimp only [C_on, B_J]; ring
  set F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    E.indicator (fun p ↦ ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
      tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2)‖ ^ 2)
  set D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ C_on * ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 *
      ‖s t p.1 - tildeScore P₀ τ p.1‖ ^ 2
  have hm_T₁ := measurable_samplerMid_uncurry T C₀ C₁ hs_m
  have hm_ystar : Measurable (yStarMid P₀ T C₀ C₁ t) := (continuous_yStarMid P₀ hτ).measurable
  have hm_y₀ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2) := by fun_prop
  have hm_score : Measurable (tildeScore P₀ τm) :=
    (contDiff_tildeScore P₀ hτm).continuous.measurable
  have hm_F : Measurable F :=
    (((hm_score.comp hm_T₁).sub (hm_score.comp hm_y₀)).norm.pow_const 2).indicator hE_meas
  have hD_int : Integrable D P := (hs_int.comp_fst (stdGaussian _)).const_mul _
  have hdom : ∀ p, F p ≤ D p := fun p ↦ by
    by_cases hp : p ∈ E
    · dsimp only [F, D]; rw [Set.indicator_of_mem hp]; exact hpt p hp
    · dsimp only [F, D]; rw [Set.indicator_of_notMem hp]; positivity
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hF_int : Integrable F P := hD_int.mono' hm_F.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hF_nn p)]; exact hdom p)
  have hfst : ∫ p, ‖s t p.1 - tildeScore P₀ τ p.1‖ ^ 2 ∂P = (ε t) ^ 2 := by
    dsimp only [P]
    rw [integral_fun_fst (f := fun x ↦ ‖s t x - tildeScore P₀ τ x‖ ^ 2),
      probReal_univ, one_smul, hs_eq]
  exact (integral_mono hF_int hD_int hdom).trans_eq (by rw [integral_const_mul, hfst])

private lemma integral_inter_compl_setC_norm_tildeScore_sq_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₅ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC₅ : 10 ≤ C₅) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score)
    {T_map : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hm_T : Measurable T_map) (hS_meas : MeasurableSet S)
    (hB_sub : eventBt P₀ T C₀ C₁ s t ⊆ T_map ⁻¹' S)
    (h_mom : ∀ n : ℕ, 1 ≤ n →
      let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
      Integrable (fun p ↦ S.indicator (fun y ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) y‖ ^ n)
        (T_map p)) P ∧
      ∫ p, S.indicator (fun y ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) y‖ ^ n) (T_map p) ∂P ≤
        4 * ∫ y, ‖tildeScore P₀ (tauMid T C₀ C₁ t) y‖ ^ n ∂(tildeLaw P₀ (tauMid T C₀ C₁ t))) :
    let P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    ∫ p, (eventBt P₀ T C₀ C₁ s t ∩ (setC P₀ T C₀ C₁ C₅ s t)ᶜ).indicator
        (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (T_map p)‖ ^ 2) p ∂P ≤
      (512 * Real.exp 20 / C₅ ^ 2) *
          ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 * (ε t) ^ 2 +
        128 * Real.exp 20 * ((d : ℝ) / (tau T C₀ C₁ t * (T : ℝ) ^ 10)) := by
  intro P
  have hs_m := score_measurable_at (by omega) ht₂ hScore
  set τ := tau T C₀ C₁ t
  set τm := tauMid T C₀ C₁ t
  set α := alpha T C₀ C₁ t
  have hτ_pos : 0 < τ := tau_pos hT hC₀ hC₁ hStep t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀ hC₁ hStep t
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨hτ_pos, hτ_lt⟩
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁
  have hτm_lt : τm < τ := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have hτm_pos : 0 < τm := by linarith only [hτ_pos, hτm_ge]
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτm_pos, hτm_lt.trans hτ_lt⟩
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hlog_pos : 0 < Real.log T := by linarith only [hlog_ge]
  have hC5_pos : 0 < C₅ := by linarith only [hC₅]
  have hC_meas : MeasurableSet (setC P₀ T C₀ C₁ C₅ s t) :=
    measurableSet_setC P₀ T C₀ C₁ C₅ hτ hs_m
  have hB_meas : MeasurableSet (eventBt P₀ T C₀ C₁ s t) :=
    measurableSet_eventBt P₀ hT hC₀ hC₁ hStep ht₂ hs_m
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ S.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ 2) (T_map p)
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    (setC P₀ T C₀ C₁ C₅ s t)ᶜ.indicator (fun _ ↦ 1)
  let h_lhs : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    (eventBt P₀ T C₀ C₁ s t ∩ (setC P₀ T C₀ C₁ C₅ s t)ᶜ).indicator
      (fun p ↦ ‖tildeScore P₀ τm (T_map p)‖ ^ 2)
  have hm_score : Measurable (tildeScore P₀ τm) :=
    (contDiff_tildeScore P₀ hτm).continuous.measurable
  have hf_eq : f = (T_map ⁻¹' S).indicator (fun p ↦ ‖tildeScore P₀ τm (T_map p)‖ ^ 2) :=
    funext fun p ↦ by by_cases hp : T_map p ∈ S <;> simp [f, hp]
  have hm_f : Measurable f := by
    rw [hf_eq]
    exact ((hm_score.comp hm_T).norm.pow_const 2).indicator (hS_meas.preimage hm_T)
  have hm_g : Measurable g := measurable_const.indicator hC_meas.compl
  have hm_lhs : Measurable h_lhs :=
    ((hm_score.comp hm_T).norm.pow_const 2).indicator (hB_meas.inter hC_meas.compl)
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hlhs_nn : ∀ p, 0 ≤ h_lhs p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have h_le_fg : ∀ p, h_lhs p ≤ f p * g p := fun p ↦ by
    by_cases hpB : p ∈ eventBt P₀ T C₀ C₁ s t
    · by_cases hpC : p ∈ (setC P₀ T C₀ C₁ C₅ s t)ᶜ
      · have hpS : T_map p ∈ S := hB_sub hpB
        simp [h_lhs, f, g, hpB, hpC, hpS]
      · simp [h_lhs, g, hpC]
    · simp only [h_lhs, Set.mem_inter_iff, hpB, false_and, not_false_eq_true,
        Set.indicator_of_notMem]
      exact mul_nonneg (hf_nn p) (hg_nn p)
  have hfg_le_f : ∀ p, f p * g p ≤ f p := fun p ↦ by
    have hg1 : g p ≤ 1 := by
      by_cases hp : p ∈ (setC P₀ T C₀ C₁ C₅ s t)ᶜ <;> simp [g, hp]
    exact mul_le_of_le_one_right (hf_nn p) hg1
  have hf_int1 : Integrable f P := (h_mom 2 (by norm_num)).1
  have hfg_int : Integrable (fun p ↦ f p * g p) P :=
    hf_int1.mono' (hm_f.mul hm_g).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn p) (hg_nn p))]; exact hfg_le_f p)
  have hlhs_int : Integrable h_lhs P :=
    hfg_int.mono' hm_lhs.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hlhs_nn p)]; exact h_le_fg p)
  have hmono : ∫ p, h_lhs p ∂P ≤ ∫ p, f p * g p ∂P := integral_mono hlhs_int hfg_int h_le_fg
  let k : ℕ := max 2 ⌈Real.log T⌉₊
  have hk2 : 2 ≤ k := le_max_left _ _
  have hlog_le_k : Real.log T ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.log T⌉₊)
  have hk_le_4log : (k : ℝ) ≤ 4 * Real.log T := by
    dsimp only [k]; rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith only [hlog_ge])
      ((Nat.ceil_lt_add_one hlog_pos.le).le.trans (by linarith only [hlog_ge]))
  set pk : ℝ := (k : ℝ)
  set qk : ℝ := pk / (pk - 1)
  have hpk_gt1 : 1 < pk := by dsimp only [pk]; exact_mod_cast (by omega : 1 < k)
  have hpk_pos : 0 < pk := by linarith only [hpk_gt1]
  have hqk_pos : 0 < qk := div_pos hpk_pos (by linarith only [hpk_gt1])
  have hpq : pk.HolderConjugate qk :=
    (Real.holderConjugate_iff_eq_conjExponent hpk_gt1).mpr rfl
  have hf_pow_eq : ∀ p, f p ^ pk = S.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ (2 * k))
      (T_map p) := fun p ↦ by
    rw [Real.rpow_natCast]
    by_cases hp : T_map p ∈ S
    · simp [f, hp, ← pow_mul]
    · simp [f, hp, zero_pow (by omega : k ≠ 0)]
  have hf_memLp : MemLp f (ENNReal.ofReal pk) P := by
    have hm1 : MemLp (fun p ↦ ‖f p‖ ^ (ENNReal.ofReal pk).toReal)
        ((ENNReal.ofReal pk) / (ENNReal.ofReal pk)) P := by
      rw [ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr hpk_pos) ENNReal.ofReal_ne_top,
        memLp_one_iff_integrable]
      refine (h_mom (2 * k) (by omega)).1.congr (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal hpk_pos.le, Real.norm_of_nonneg (hf_nn p), hf_pow_eq p]
    exact (memLp_norm_rpow_iff hm_f.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hpk_pos) ENNReal.ofReal_ne_top).mp hm1
  have hg_memLp : MemLp g (ENNReal.ofReal qk) P :=
    MemLp.of_bound hm_g.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hg_nn p)]
      by_cases hp : p ∈ (setC P₀ T C₀ C₁ C₅ s t)ᶜ <;> simp [g, hp])
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hf_nn)
    (ae_of_all _ hg_nn) hf_memLp hg_memLp
  have hf_lp_bd : (∫ p, f p ^ pk ∂P) ^ (1 / pk) ≤ 64 * ((d : ℝ) * Real.log T / τ) := by
    have hmom_bd := (h_mom (2 * k) (by omega)).2
    have hscore_mom := moment_tildeScore_le P₀ hτm (k := 2 * k) (by omega)
    have hexp_cast : (((2 * k : ℕ) : ℝ) / 2) = pk := by push_cast; ring
    have hbase_cast : (2 * ((2 * k : ℕ) : ℝ)) = 4 * pk := by push_cast; ring
    have hint_le : ∫ p, f p ^ pk ∂P ≤ 4 * (4 * pk * ((d : ℝ) / τm)) ^ pk := by
      rw [show (fun p ↦ f p ^ pk) = fun p ↦
          S.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ (2 * k)) (T_map p) from funext hf_pow_eq]
      refine hmom_bd.trans ((mul_le_mul_of_nonneg_left hscore_mom (by norm_num)).trans_eq ?_)
      rw [hexp_cast, hbase_cast, ← Real.mul_rpow (by positivity) (by positivity)]
    have hrpow_le : (∫ p, f p ^ pk ∂P) ^ (1 / pk) ≤
        (4 * (4 * pk * ((d : ℝ) / τm)) ^ pk) ^ (1 / pk) :=
      Real.rpow_le_rpow (integral_nonneg fun p ↦ Real.rpow_nonneg (hf_nn p) pk) hint_le
        (by positivity)
    have h4_rpow : (4 : ℝ) ^ (1 / pk) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < 2) (by dsimp only [pk]; exact_mod_cast hk2))).trans_eq
        (by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hrhs_le : (4 * (4 * pk * ((d : ℝ) / τm)) ^ pk) ^ (1 / pk) ≤
        8 * pk * ((d : ℝ) / τm) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hpk_pos.ne', Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right h4_rpow (by positivity)).trans_eq (by ring)
    have hτm_inv : (d : ℝ) / τm ≤ 2 * ((d : ℝ) / τ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
      rw [inv_le_iff_one_le_mul₀ hτm_pos]
      have h1 : τ⁻¹ * ((1 / 2) * τ) ≤ τ⁻¹ * τm :=
        mul_le_mul_of_nonneg_left hτm_ge (inv_nonneg.mpr hτ_pos.le)
      have h2 : τ⁻¹ * ((1 / 2) * τ) = 1 / 2 := by field_simp [hτ_pos.ne']
      linarith only [h1, h2, show τ⁻¹ * 2 * τm = 2 * (τ⁻¹ * τm) by ring]
    calc (∫ p, f p ^ pk ∂P) ^ (1 / pk)
        ≤ 8 * pk * ((d : ℝ) / τm) := hrpow_le.trans hrhs_le
      _ ≤ 8 * (4 * Real.log T) * (2 * ((d : ℝ) / τ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_le_4log (by norm_num)) hτm_inv
            (div_nonneg (Nat.cast_nonneg d) hτm_pos.le) (by positivity)
      _ = 64 * ((d : ℝ) * Real.log T / τ) := by ring
  set p_C : ℝ := P.real (setC P₀ T C₀ C₁ C₅ s t)ᶜ
  have hg_pow_eq : ∀ p, g p ^ qk = g p := fun p ↦ by
    by_cases hp : p ∈ (setC P₀ T C₀ C₁ C₅ s t)ᶜ
    · simp [g, hp]
    · simp [g, hp, Real.zero_rpow hqk_pos.ne']
  have hg_int_eq : ∫ p, g p ^ qk ∂P = p_C := by
    simp_rw [hg_pow_eq]; exact integral_indicator_one hC_meas.compl
  have h1qk_eq : 1 / qk = 1 - 1 / pk := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div] at *; linarith only [this]
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hT_rpow_le : (T : ℝ) ^ (20 / pk) ≤ Real.exp 20 := by
    rw [Real.rpow_def_of_pos hT_pos, Real.exp_le_exp]
    have hlog_div : Real.log T / pk ≤ 1 := (div_le_one hpk_pos).mpr hlog_le_k
    rw [show Real.log T * (20 / pk) = 20 * (Real.log T / pk) by ring]
    linarith only [hlog_div]
  have hp_C_bd := prob_not_mem_setC_le P₀ hd hT hC₀ hC₁ hStep hC₅ (by omega) ht₂ hScore
  set p₁ : ℝ := (1 - α) ^ 2 / (C₅ ^ 2 * τ * (d : ℝ) * Real.log T) * (ε t) ^ 2
  change p_C ≤ p₁ + (T : ℝ) ^ (-(20 : ℝ)) at hp_C_bd
  have h1pk_nn : 0 ≤ 1 - 1 / pk :=
    sub_nonneg.mpr ((div_le_one hpk_pos).mpr (by linarith only [hpk_gt1]))
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hterm1_nn : 0 ≤ (512 * Real.exp 20 / C₅ ^ 2) *
      ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 * (ε t) ^ 2 := by positivity
  have hterm2_nn : 0 ≤ 128 * Real.exp 20 * ((d : ℝ) / (τ * (T : ℝ) ^ 10)) := by positivity
  have h_prod_bd : (64 * ((d : ℝ) * Real.log T / τ)) * p_C ^ (1 - 1 / pk) ≤
      (512 * Real.exp 20 / C₅ ^ 2) * ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 * (ε t) ^ 2 +
        128 * Real.exp 20 * ((d : ℝ) / (τ * (T : ℝ) ^ 10)) := by
    by_cases hp_tail : p_C ≤ 2 * (T : ℝ) ^ (-(20 : ℝ))
    · have hp_rpow : p_C ^ (1 - 1 / pk) ≤ (2 * (T : ℝ) ^ (-(20 : ℝ))) ^ (1 - 1 / pk) :=
        Real.rpow_le_rpow measureReal_nonneg hp_tail h1pk_nn
      have h2_pow : (2 : ℝ) ^ (1 - 1 / pk) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (sub_le_self 1 (by positivity))).trans_eq (Real.rpow_one 2)
      have hT_pow : ((T : ℝ) ^ (-(20 : ℝ))) ^ (1 - 1 / pk) ≤
          (T : ℝ) ^ (-(20 : ℝ)) * Real.exp 20 := by
        rw [← Real.rpow_mul hT_pos.le,
          show (-(20 : ℝ)) * (1 - 1 / pk) = -(20 : ℝ) + 20 / pk by ring,
          Real.rpow_add hT_pos]
        exact mul_le_mul_of_nonneg_left hT_rpow_le (by positivity)
      have hp_le : p_C ^ (1 - 1 / pk) ≤ 2 * Real.exp 20 * (T : ℝ) ^ (-(20 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hp_rpow
        exact hp_rpow.trans ((mul_le_mul h2_pow hT_pow (by positivity) (by norm_num)).trans_eq
          (by ring))
      have hlogT_le_T10 : Real.log T ≤ (T : ℝ) ^ 10 :=
        ((Real.log_le_sub_one_of_pos hT_pos).trans (by linarith only [])).trans
          (le_self_pow₀ hT_ge1 (by norm_num))
      have hT20_eq : (T : ℝ) ^ (-(20 : ℝ)) = ((T : ℝ) ^ 10)⁻¹ * ((T : ℝ) ^ 10)⁻¹ := by
        rw [show (-(20 : ℝ)) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
          Real.rpow_natCast, show (T : ℝ) ^ 20 = (T : ℝ) ^ 10 * (T : ℝ) ^ 10 by ring, mul_inv]
      have hlog_T20 : Real.log T * (T : ℝ) ^ (-(20 : ℝ)) ≤ ((T : ℝ) ^ 10)⁻¹ := by
        rw [hT20_eq, ← mul_assoc]
        calc Real.log T * ((T : ℝ) ^ 10)⁻¹ * ((T : ℝ) ^ 10)⁻¹
            ≤ ((T : ℝ) ^ 10 * ((T : ℝ) ^ 10)⁻¹) * ((T : ℝ) ^ 10)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hlogT_le_T10 (by positivity)) (by positivity)
          _ = ((T : ℝ) ^ 10)⁻¹ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
      have hprod_le : (64 * ((d : ℝ) * Real.log T / τ)) * p_C ^ (1 - 1 / pk) ≤
          128 * Real.exp 20 * ((d : ℝ) / (τ * (T : ℝ) ^ 10)) := by
        calc (64 * ((d : ℝ) * Real.log T / τ)) * p_C ^ (1 - 1 / pk)
            ≤ (64 * ((d : ℝ) * Real.log T / τ)) * (2 * Real.exp 20 * (T : ℝ) ^ (-(20 : ℝ))) :=
              mul_le_mul_of_nonneg_left hp_le (by positivity)
          _ = 128 * Real.exp 20 * ((d : ℝ) / τ) * (Real.log T * (T : ℝ) ^ (-(20 : ℝ))) := by ring
          _ ≤ 128 * Real.exp 20 * ((d : ℝ) / τ) * ((T : ℝ) ^ 10)⁻¹ :=
              mul_le_mul_of_nonneg_left hlog_T20 (by positivity)
          _ = 128 * Real.exp 20 * ((d : ℝ) / (τ * (T : ℝ) ^ 10)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      exact le_add_of_nonneg_of_le hterm1_nn hprod_le
    · push Not at hp_tail
      have hp_pos : 0 < p_C := lt_trans (by positivity) hp_tail
      have hp_le_2p1 : p_C ≤ 2 * p₁ := by linarith only [hp_C_bd, hp_tail]
      have hp_rpow_neg : p_C ^ (-1 / pk) ≤ ((T : ℝ) ^ (-(20 : ℝ))) ^ (-1 / pk) := by
        have h0 : (0 : ℝ) ≤ (T : ℝ) ^ (-(20 : ℝ)) := by positivity
        refine Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hp_tail, h0]) ?_
        rw [neg_div, neg_nonpos]; positivity
      have hp_rpow_bd : p_C ^ (-1 / pk) ≤ Real.exp 20 := by
        refine hp_rpow_neg.trans ?_
        rw [← Real.rpow_mul hT_pos.le, show (-(20 : ℝ)) * (-1 / pk) = 20 / pk by ring]
        exact hT_rpow_le
      have hp_split : p_C ^ (1 - 1 / pk) = p_C * p_C ^ (-1 / pk) := by
        rw [show 1 - 1 / pk = 1 + (-1 / pk) by ring, Real.rpow_add hp_pos, Real.rpow_one]
      have hp_le : p_C ^ (1 - 1 / pk) ≤ 2 * p₁ * Real.exp 20 := by
        rw [hp_split]
        exact mul_le_mul hp_le_2p1 hp_rpow_bd (by positivity) (by positivity)
      have h1_le_sq : 1 ≤ 4 * ((d : ℝ) * Real.log T) ^ 2 := by
        have h1' : 1 ≤ (d : ℝ) * (2 * Real.log T) :=
          one_le_mul_of_one_le_of_one_le hd_ge1 (by linarith only [hlog_ge])
        have h1 : 1 ≤ 2 * ((d : ℝ) * Real.log T) := by linarith only [h1']
        nlinarith only [h1]
      have hprod_eq : (64 * ((d : ℝ) * Real.log T / τ)) * (2 * p₁ * Real.exp 20) =
          (128 * Real.exp 20 / C₅ ^ 2) * ((1 - α) / τ) ^ 2 * (ε t) ^ 2 := by
        dsimp only [p₁]
        have hdlog_pos : 0 < (d : ℝ) * Real.log T := by positivity
        field_simp [hτ_pos.ne', hdlog_pos.ne', hC5_pos.ne']; ring
      have hprod_le : (64 * ((d : ℝ) * Real.log T / τ)) * p_C ^ (1 - 1 / pk) ≤
          (512 * Real.exp 20 / C₅ ^ 2) * ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 *
            (ε t) ^ 2 := by
        calc (64 * ((d : ℝ) * Real.log T / τ)) * p_C ^ (1 - 1 / pk)
            ≤ (64 * ((d : ℝ) * Real.log T / τ)) * (2 * p₁ * Real.exp 20) :=
              mul_le_mul_of_nonneg_left hp_le (by positivity)
          _ = (128 * Real.exp 20 / C₅ ^ 2) * ((1 - α) / τ) ^ 2 * (ε t) ^ 2 * 1 := by
              rw [hprod_eq, mul_one]
          _ ≤ (128 * Real.exp 20 / C₅ ^ 2) * ((1 - α) / τ) ^ 2 * (ε t) ^ 2 *
                (4 * ((d : ℝ) * Real.log T) ^ 2) :=
              mul_le_mul_of_nonneg_left h1_le_sq (by positivity)
          _ = (512 * Real.exp 20 / C₅ ^ 2) * ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 *
                (ε t) ^ 2 := by ring
      exact le_add_of_le_of_nonneg hprod_le hterm2_nn
  refine hmono.trans (hholder.trans ?_)
  rw [hg_int_eq, h1qk_eq]
  exact (mul_le_mul hf_lp_bd le_rfl (by positivity) (by positivity)).trans h_prod_bd

/-- Part 2 of Lemma `lem:estimation` restricted to `B_t ∩ C_tᶜ` (`eq:exp-tau-c-ub`) using the
finite exponent `k = max 2 ⌈log T⌉₊`. -/
theorem lemma_estimation_part2_on_compl_setC
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₅ : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC₅ : 10 ≤ C₅) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (eventBt P₀ T C₀ C₁ s t ∩ (setC P₀ T C₀ C₁ C₅ s t)ᶜ).indicator
        (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ (tauMid T C₀ C₁ t)
            (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2) p
      ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
    (4 * (512 * Real.exp 20 / C₅ ^ 2)) *
        ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 * (ε t) ^ 2 +
      (4 * (128 * Real.exp 20)) * ((d : ℝ) / (tau T C₀ C₁ t * (T : ℝ) ^ 10)) := by
  have hs_m := score_measurable_at (by omega) ht₂ hScore
  set τ := tau T C₀ C₁ t
  set τm := tauMid T C₀ C₁ t
  set α := alpha T C₀ C₁ t
  set P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hτ : τ ∈ Set.Ioo 0 1 := tau_mem_Ioo hT hC₀ hC₁ hStep t
  have hτm : τm ∈ Set.Ioo 0 1 := tauMid_mem_Ioo hT hC₀ hC₁ hStep t
  have hm_T₁ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      samplerMid T C₀ C₁ s t p.1 p.2) := measurable_samplerMid_uncurry T C₀ C₁ hs_m
  have hm_ystar : Measurable (yStarMid P₀ T C₀ C₁ t) := (continuous_yStarMid P₀ hτ).measurable
  have hm_T₃ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2) := by fun_prop
  have hm_d₁ : Measurable (yMidDensity P₀ T C₀ C₁ s t) := by
    have hσ : 0 < 1 - α := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
    rw [show yMidDensity P₀ T C₀ C₁ s t = _ from funext (yMidDensity_def P₀ T C₀ C₁ s t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_d₃ : Measurable (yStarMidShiftDensity P₀ T C₀ C₁ t) := by
    have hσ : 0 < 1 - α := sub_pos.mpr (alpha_lt_one hT hC₀ hC₁ hStep ht₂)
    have : IsProbabilityMeasure
        ((forwardLaw P₀ (alpha T C₀ C₁) t).map (yStarMid P₀ T C₀ C₁ t)) :=
      (Measure.isProbabilityMeasure_map_iff hm_ystar.aemeasurable).mpr inferInstance
    rw [show yStarMidShiftDensity P₀ T C₀ C₁ t = _ from
      funext (yStarMidShiftDensity_def P₀ T C₀ C₁ t)]
    exact measurable_gaussConvDensity _ hσ
  have hm_tm : Measurable (tildeDensity P₀ τm) :=
    (contDiff_tildeDensity P₀ hτm).continuous.measurable
  set S₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 4 * tildeDensity P₀ τm y}
  set S₃ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | yStarMidShiftDensity P₀ T C₀ C₁ t y ≤ 2 * tildeDensity P₀ τm y}
  have hS₁ : MeasurableSet S₁ := measurableSet_le hm_d₁ (hm_tm.const_mul 4)
  have hS₃ : MeasurableSet S₃ := measurableSet_le hm_d₃ (hm_tm.const_mul 2)
  have hB_S₁ : eventBt P₀ T C₀ C₁ s t ⊆
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        samplerMid T C₀ C₁ s t p.1 p.2) ⁻¹' S₁ := fun p hp ↦
    ((mem_eventBt_iff P₀ T C₀ C₁ s t p).mp hp).1
  have hB_S₃ : eventBt P₀ T C₀ C₁ s t ⊆
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2) ⁻¹' S₃ := fun p hp ↦
    ((mem_eventBt_iff P₀ T C₀ C₁ s t p).mp hp).2.2
  have h_mom₁ : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun p ↦ S₁.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ n)
        (samplerMid T C₀ C₁ s t p.1 p.2)) P ∧
      ∫ p, S₁.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ n) (samplerMid T C₀ C₁ s t p.1 p.2) ∂P ≤
        4 * ∫ y, ‖tildeScore P₀ τm y‖ ^ n ∂(tildeLaw P₀ τm) := fun n _ ↦
    integrable_comp_yMid P₀ hT hC₀ hC₁ hStep ht₂ hs_m
      ((contDiff_tildeScore P₀ hτm).continuous.measurable.norm.pow_const n)
      (fun _ ↦ by positivity) (integrable_tildeScore_pow P₀ hτm n)
  have h_mom₃ : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun p ↦ S₃.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ n)
        (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2)) P ∧
      ∫ p, S₃.indicator (fun y ↦ ‖tildeScore P₀ τm y‖ ^ n)
          (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2) ∂P ≤
        4 * ∫ y, ‖tildeScore P₀ τm y‖ ^ n ∂(tildeLaw P₀ τm) := fun n _ ↦
    let h := integrable_comp_yStarMidShift P₀ hT hC₀ hC₁ hStep ht₂
      ((contDiff_tildeScore P₀ hτm).continuous.measurable.norm.pow_const n)
      (fun _ ↦ by positivity) (integrable_tildeScore_pow P₀ hτm n)
    ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (integral_nonneg fun _ ↦ by positivity))⟩
  have hbd₁ := integral_inter_compl_setC_norm_tildeScore_sq_le P₀ hd hT hC₀ hC₁ hStep hC₅
    ht₁ ht₂ hScore hm_T₁ hS₁ hB_S₁ h_mom₁
  have hbd₃ := integral_inter_compl_setC_norm_tildeScore_sq_le P₀ hd hT hC₀ hC₁ hStep hC₅
    ht₁ ht₂ hScore hm_T₃ hS₃ hB_S₃ h_mom₃
  have hC_meas := measurableSet_setC P₀ T C₀ C₁ C₅ hτ hs_m
  have hB_meas := measurableSet_eventBt P₀ hT hC₀ hC₁ hStep ht₂ hs_m
  have hm_score : Measurable (tildeScore P₀ τm) :=
    (contDiff_tildeScore P₀ hτm).continuous.measurable
  set E := eventBt P₀ T C₀ C₁ s t ∩ (setC P₀ T C₀ C₁ C₅ s t)ᶜ
  have hE_meas : MeasurableSet E := hB_meas.inter hC_meas.compl
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    E.indicator (fun p ↦ ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
      tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2)‖ ^ 2)
  let G₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    E.indicator (fun p ↦ ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)‖ ^ 2)
  let G₃ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    E.indicator (fun p ↦ ‖tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2)‖ ^ 2)
  have hG₁_int : Integrable G₁ P := by
    refine (h_mom₁ 2 (by norm_num)).1.mono'
      (((hm_score.comp hm_T₁).norm.pow_const 2).indicator hE_meas).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)]
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_preimage.mp (hB_S₁ hp.1))]
    · rw [Set.indicator_of_notMem hp]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hG₃_int : Integrable G₃ P := by
    refine (h_mom₃ 2 (by norm_num)).1.mono'
      (((hm_score.comp hm_T₃).norm.pow_const 2).indicator hE_meas).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)]
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_preimage.mp (hB_S₃ hp.1))]
    · rw [Set.indicator_of_notMem hp]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hdom : ∀ p, F p ≤ 2 * G₁ p + 2 * G₃ p := fun p ↦ by
    by_cases hp : p ∈ E
    · dsimp only [F, G₁, G₃]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      exact norm_sub_sq_le_two_mul _ _
    · dsimp only [F, G₁, G₃]
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
      norm_num
  have hm_F : Measurable F :=
    (((hm_score.comp hm_T₁).sub (hm_score.comp hm_T₃)).norm.pow_const 2).indicator hE_meas
  have hF_int : Integrable F P :=
    ((hG₁_int.const_mul 2).add (hG₃_int.const_mul 2)).mono' hm_F.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)]; exact hdom p)
  have hint_le : ∫ p, F p ∂P ≤ 2 * ∫ p, G₁ p ∂P + 2 * ∫ p, G₃ p ∂P :=
    (integral_mono hF_int ((hG₁_int.const_mul 2).add (hG₃_int.const_mul 2)) hdom).trans_eq
      (by
        simp only [Pi.add_apply]
        rw [integral_add (hG₁_int.const_mul 2) (hG₃_int.const_mul 2),
          integral_const_mul, integral_const_mul])
  exact (hint_le.trans (add_le_add (mul_le_mul_of_nonneg_left hbd₁ (by norm_num))
    (mul_le_mul_of_nonneg_left hbd₃ (by norm_num)))).trans_eq (by ring)

private lemma integrable_indicator_score_diff {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score)
    {E : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ eventBt P₀ T C₀ C₁ s t) :
    Integrable
      (E.indicator (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
        tildeScore P₀ (tauMid T C₀ C₁ t)
          (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2))
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hs_m := score_measurable_at (by omega) ht₂ hScore
  set τm := tauMid T C₀ C₁ t
  set α := alpha T C₀ C₁ t
  have hτm := tauMid_mem_Ioo hT hC₀ hC₁ hStep t
  have hm_T₁ := measurable_samplerMid_uncurry T C₀ C₁ hs_m
  have hm_T₃ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2) :=
    ((continuous_yStarMid P₀ (tau_mem_Ioo hT hC₀ hC₁ hStep t)).measurable.comp
      measurable_fst).add (measurable_snd.const_smul (1 - α))
  have hm_score := (contDiff_tildeScore P₀ hτm).continuous.measurable
  have h1 := (integrable_comp_yMid P₀ hT hC₀ hC₁ hStep ht₂ hs_m
    (hm_score.norm.pow_const 2) (fun _ ↦ sq_nonneg _) (integrable_tildeScore_pow P₀ hτm 2)).1
  have h3 := (integrable_comp_yStarMidShift P₀ hT hC₀ hC₁ hStep ht₂
    (hm_score.norm.pow_const 2) (fun _ ↦ sq_nonneg _) (integrable_tildeScore_pow P₀ hτm 2)).1
  refine ((h1.const_mul 2).add (h3.const_mul 2)).mono'
    ((((hm_score.comp hm_T₁).sub (hm_score.comp hm_T₃)).norm.pow_const 2).indicator
      hE_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)]
  dsimp only [Pi.add_apply]
  by_cases hp : p ∈ E
  · have hBt := (mem_eventBt_iff P₀ T C₀ C₁ s t p).mp (hE_sub hp)
    have h1 : samplerMid T C₀ C₁ s t p.1 p.2 ∈
        {y | yMidDensity P₀ T C₀ C₁ s t y ≤ 4 * tildeDensity P₀ τm y} := hBt.1
    have h3 : yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2 ∈
        {y | yStarMidShiftDensity P₀ T C₀ C₁ t y ≤ 2 * tildeDensity P₀ τm y} := hBt.2.2
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem h1, Set.indicator_of_mem h3]
    exact norm_sub_sq_le_two_mul _ _
  · rw [Set.indicator_of_notMem hp]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
      (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))

/-- Integrability of the score-evaluation difference on `A_t ∩ B_t` in `eq:score-error-2`. -/
theorem integrable_estimation_part2
    {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    Integrable
      (({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
        (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ (tauMid T C₀ C₁ t)
            (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2))
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hs_m := score_measurable_at (by omega) ht₂ hScore
  have hE_meas : MeasurableSet
      ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t) :=
    ((measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).preimage measurable_fst).inter
      (measurableSet_eventBt P₀ hT hC₀ hC₁ hStep ht₂ hs_m)
  exact integrable_indicator_score_diff P₀ hT hC₀ hC₁ hStep ht₁ ht₂ hScore hE_meas
    (fun _ hp ↦ hp.2)

/-- **Lemma `lem:estimation`, Part 2** (`eq:score-error-2`, `analysis.tex:307–310`):
on `A_t ∩ B_t`, the squared score evaluation discrepancy between `samplerMid` and
`yStarMid + (1 - α_t) Z_t^{mid}` is bounded by
`C * (((1 - α_t) d log T / (1 - ᾱ_t))² ε_t² + d / ((1 - ᾱ_t) T¹⁰))`. -/
theorem lemma_estimation_part2
    {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀]
      {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ({p | p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
          (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ (tauMid T C₀ C₁ t)
              (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2) p
        ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
      C * (((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 *
            (ε t) ^ 2 +
          (d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10)) := by
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have hC₁_nn : 0 ≤ C₁ := by linarith only [hC₀, hC₁]
  have hC₂_nn : 0 ≤ C₂ := by linarith only [hC₂]
  have hcc_pos : 0 < compConst C₁ C₂ := compConst_pos hC₁_nn hC₂_nn
  set c_τ : ℝ := 2 * C₁ + 2
  set θ' : ℝ := (c_τ + 6) * (2 * C₂) + (2 + 3 * 10) ^ 2
  set C_on : ℝ := (2 * (2 * c_τ + 32) * θ') ^ 2
  set C_off1 : ℝ := 4 * (512 * Real.exp 20 / (10 : ℝ) ^ 2)
  set C_off2 : ℝ := 4 * (128 * Real.exp 20)
  set C : ℝ := max (C_on + C_off1) C_off2
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_off2]; positivity) (le_max_right _ _)
  set c_small : ℝ := (32 * compConst C₁ C₂)⁻¹
  have hc_small_pos : 0 < c_small := by dsimp only [c_small]; positivity
  refine ⟨C, hC_pos, c_small, hc_small_pos,
    fun d T P₀ _ s ε ε_score t hT ht₁ ht₂ hStep hSmall_ratio hScore ↦ ?_⟩
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith only [hStep]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : (fun p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) ↦
        ({p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) |
            p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
          (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ (tauMid T C₀ C₁ t)
              (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2) p) = 0 := by
      ext p
      by_cases hp : p ∈ {p : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) |
          p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t
      · rw [Set.indicator_of_mem hp]
        have heq : samplerMid T C₀ C₁ s t p.1 p.2 =
            yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2 := Subsingleton.elim _ _
        simp [heq]
      · rw [Set.indicator_of_notMem hp]; rfl
    simp only [hzero, Pi.zero_apply, integral_zero]
    have h1bar : 0 < 1 - alphaBar T C₀ C₁ t :=
      sub_pos.mpr (alphaBar_lt_one hT hC₀_pos hC₁ hStep2 t)
    positivity
  · set τ := tau T C₀ C₁ t
    set τm := tauMid T C₀ C₁ t
    set α := alpha T C₀ C₁ t
    have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep2 t
    have hτ_lt : τ < 1 := tau_lt_one hT hC₀_pos hC₁ hStep2 t
    have hSmall : C₁ * (d : ℝ) * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹ := by
      set c_lr := C₁ * Real.log T / T
      have hbar_pos : 0 < alphaBar T C₀ C₁ t := alphaBar_pos hT hC₀_pos hC₁ hStep2 t
      have hstep_eq : alphaBar T C₀ C₁ (t - 1) = alphaBar T C₀ C₁ t * (1 + c_lr * τ) := by
        rw [alphaBar_step C₀ C₁ (by omega : 1 ≤ t) ht₂]; dsimp only [c_lr, τ]
        rw [tau_def]; ring
      have hc_nn : 0 ≤ c_lr := by dsimp only [c_lr]; positivity
      have hden_pos : 0 < 1 + c_lr * τ := by nlinarith only [hc_nn, hτ_pos]
      have hdiv : (1 - α) / τ = c_lr / (1 + c_lr * τ) := by
        dsimp only [α]
        rw [alpha_of_two_le T C₀ C₁ ht₁, hstep_eq, div_mul_eq_div_div, div_self hbar_pos.ne',
          one_div, div_eq_div_iff hτ_pos.ne' hden_pos.ne', sub_mul, one_mul,
          inv_mul_cancel₀ hden_pos.ne']; ring
      have hden_le : 1 + c_lr * τ ≤ 2 := by nlinarith only [hStep, hτ_pos, hτ_lt]
      have hclr_le : c_lr ≤ 2 * ((1 - α) / τ) := by
        rw [hdiv]
        exact (mul_one c_lr).symm.trans_le
          ((mul_le_mul_of_nonneg_left ((one_le_div hden_pos).mpr hden_le) hc_nn).trans_eq
            (by ring))
      have hlog_nn : 0 ≤ Real.log T := (log_ge_half hT).trans' (by norm_num)
      have hdlog_nn : 0 ≤ (d : ℝ) * Real.log T := mul_nonneg (Nat.cast_nonneg d) hlog_nn
      calc C₁ * (d : ℝ) * Real.log T ^ 2 / T
          = c_lr * ((d : ℝ) * Real.log T) := by dsimp only [c_lr]; ring
        _ ≤ 2 * ((1 - α) / τ) * ((d : ℝ) * Real.log T) :=
            mul_le_mul_of_nonneg_right hclr_le hdlog_nn
        _ = 2 * ((1 - α) * (d : ℝ) * Real.log T / τ) := by ring
        _ ≤ 2 * c_small := mul_le_mul_of_nonneg_left hSmall_ratio (by norm_num)
        _ = (16 * compConst C₁ C₂)⁻¹ := by
            dsimp only [c_small]; field_simp [hcc_pos.ne']; ring
    have h_on := lemma_estimation_part2_on_setC P₀ hd hT hC₀ hC₁ hC₂ (C₃ := C₃) (c_R := c_R)
      (C₅ := 10) (by norm_num) ht₁ ht₂ hSmall hScore
    have h_off := lemma_estimation_part2_on_compl_setC P₀ hd hT hC₀_pos hC₁ hStep2 (C₅ := 10)
      (by norm_num) ht₁ ht₂ hScore
    have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
    obtain ⟨hs_m, _, _⟩ := hsc.1 t (by omega) ht₂
    set P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
    set A := {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t}
    set B := eventBt P₀ T C₀ C₁ s t
    set C_set := setC P₀ T C₀ C₁ 10 s t
    have hτ : τ ∈ Set.Ioo 0 1 := ⟨hτ_pos, hτ_lt⟩
    have hC_meas : MeasurableSet C_set := measurableSet_setC P₀ T C₀ C₁ 10 hτ hs_m
    have hB_meas : MeasurableSet B := measurableSet_eventBt P₀ hT hC₀_pos hC₁ hStep2 ht₂ hs_m
    have hA_meas : MeasurableSet A :=
      (measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).preimage measurable_fst
    let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - α) • p.2)‖ ^ 2
    have hint_on : Integrable ((A ∩ B ∩ C_set).indicator g) P :=
      integrable_indicator_score_diff P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore
        ((hA_meas.inter hB_meas).inter hC_meas) (fun _ hp ↦ hp.1.2)
    have hint_AB_compl : Integrable ((A ∩ B ∩ C_setᶜ).indicator g) P :=
      integrable_indicator_score_diff P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore
        ((hA_meas.inter hB_meas).inter hC_meas.compl) (fun _ hp ↦ hp.1.2)
    have hint_B_compl : Integrable ((B ∩ C_setᶜ).indicator g) P :=
      integrable_indicator_score_diff P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore
        (hB_meas.inter hC_meas.compl) (fun _ hp ↦ hp.1)
    have hsplit : ∀ p, (A ∩ B).indicator g p =
        (A ∩ B ∩ C_set).indicator g p + (A ∩ B ∩ C_setᶜ).indicator g p := fun p ↦ by
      by_cases hp : p ∈ A ∩ B <;> by_cases hpC : p ∈ C_set <;> simp [hp, hpC]
    have hsub_compl :
        ∀ p, (A ∩ B ∩ C_setᶜ).indicator g p ≤ (B ∩ C_setᶜ).indicator g p := fun p ↦ by
      by_cases hp : p ∈ A ∩ B ∩ C_setᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (s := B ∩ C_setᶜ) ⟨hp.1.2, hp.2⟩]
      · rw [Set.indicator_of_notMem hp]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hsplit_int : ∫ p, (A ∩ B).indicator g p ∂P ≤
        ∫ p, (A ∩ B ∩ C_set).indicator g p ∂P + ∫ p, (B ∩ C_setᶜ).indicator g p ∂P := by
      rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hint_on hint_AB_compl]
      exact add_le_add le_rfl (integral_mono hint_AB_compl hint_B_compl hsub_compl)
    set X : ℝ := ((1 - α) * (d : ℝ) * Real.log T / τ) ^ 2 * (ε t) ^ 2
    set Y : ℝ := (d : ℝ) / (τ * (T : ℝ) ^ 10)
    have hX_nn : 0 ≤ X := by positivity
    have hY_nn : 0 ≤ Y := by positivity
    have h_on_bd : ∫ p, (A ∩ B ∩ C_set).indicator g p ∂P ≤ C_on * X := by
      dsimp only at h_on
      exact h_on.trans_eq (by dsimp only [X, C_on, θ', c_τ]; ring)
    have h_off_bd : ∫ p, (B ∩ C_setᶜ).indicator g p ∂P ≤ C_off1 * X + C_off2 * Y :=
      h_off.trans_eq (by dsimp only [X, Y, C_off1, C_off2]; ring)
    have hsum_bd : ∫ p, (A ∩ B).indicator g p ∂P ≤ (C_on + C_off1) * X + C_off2 * Y :=
      (hsplit_int.trans (add_le_add h_on_bd h_off_bd)).trans_eq (by ring)
    have hrhs : (C_on + C_off1) * X + C_off2 * Y ≤ C * (X + Y) :=
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hX_nn)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hY_nn)).trans_eq (by ring)
    have hfinal := hsum_bd.trans hrhs
    dsimp only [X, Y, τ] at hfinal
    rwa [tau_def] at hfinal

end Part2

end

end Papers.arxiv_2410_23285
