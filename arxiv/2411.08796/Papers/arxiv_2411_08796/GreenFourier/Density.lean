module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.LevyOUSDE.CharFun

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance

/-!
# Green Kernel Lebesgue Density and Fourier Transform

Lebesgue transition density `levyOUTransitionDensity`, discounted Green kernel density
`levyOUGreenDensity` (`G_α(x, dy) = G_α(x, y) dy`), and Fourier transform `levyOUGreenFourier`
(`lines 821–826`, `848`, `865–869` of `arXiv:2411.08796v1`).

## Main declarations

* `Papers.«arxiv-2411.08796».levyOUGreenFourier`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_def`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_apply`,
  `Papers.«arxiv-2411.08796».integrableOn_exp_neg_mul_levyOUCharFun`,
  `Papers.«arxiv-2411.08796».norm_levyOUGreenFourier_le`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_zero_freq`,
  `Papers.«arxiv-2411.08796».continuous_levyOUGreenFourier`.
* `Papers.«arxiv-2411.08796».levyOUTransitionDensity`,
  `Papers.«arxiv-2411.08796».levyOUTransitionDensity_def`,
  `Papers.«arxiv-2411.08796».levyOUGreenDensity`,
  `Papers.«arxiv-2411.08796».levyOUGreenDensity_def`,
  `Papers.«arxiv-2411.08796».levyOUGreenDensity_apply`,
  `Papers.«arxiv-2411.08796».levyOUGreenDensity_nonneg`,
  `Papers.«arxiv-2411.08796».levyOUGreenDensity_pos`,
  `Papers.«arxiv-2411.08796».measurable_levyOUGreenDensity`,
  `Papers.«arxiv-2411.08796».integrable_levyOUGreenDensity`,
  `Papers.«arxiv-2411.08796».integral_levyOUGreenDensity`,
  `Papers.«arxiv-2411.08796».withDensity_levyOUGreenDensity_apply`,
  `Papers.«arxiv-2411.08796».levyOUGreenFourier_eq_integral_levyOUGreenDensity`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 4,
  `lines 821–826`, `848`, `865–869`).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2411_08796

/-! ### Fourier transform of the discounted Green kernel -/

section GreenFourierBasic

/-- Fourier transform `∫_{0}^{∞} e^{-α t} 𝔼_x[e^{i z X_t}] dt` of the `α`-discounted Green kernel
of the Lévy-driven Ornstein–Uhlenbeck process `levyOUProcess γ σ lam β x`. -/
noncomputable def levyOUGreenFourier (α γ σ lam β x z : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z

/-- Definitional unfolding of `ProbabilityTheory.levyOUGreenFourier`. -/
theorem levyOUGreenFourier_def (α γ σ lam β x : ℝ) :
    levyOUGreenFourier α γ σ lam β x = fun z ↦
      ∫ t in Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z := by
  funext z; rw [levyOUGreenFourier]

/-- Pointwise evaluation of `ProbabilityTheory.levyOUGreenFourier`. -/
@[simp, grind =]
theorem levyOUGreenFourier_apply (α γ σ lam β x z : ℝ) :
    levyOUGreenFourier α γ σ lam β x z =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z := by
  rw [levyOUGreenFourier]

private lemma measurable_levyOUProcess_eval (γ σ lam β x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω : LevyOUNoiseSpace ↦ levyOUProcess γ σ lam β x t ω) := by
  have hm := (measurable_levyOUProcess_uncurry γ σ lam β x).comp
    (measurable_id.prodMk (measurable_const (a := t)))
  dsimp only [Function.comp_def] at hm; rwa [max_eq_left ht] at hm

private lemma aestronglyMeasurable_levyOUCharFun_Ioi (γ σ lam β x z : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ levyOUCharFun γ σ lam β x t z)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable (fun q : LevyOUNoiseSpace × ℝ ↦
      Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x (max q.2 0) q.1 : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_levyOUProcess_uncurry γ σ lam β x)))
  refine (hm.stronglyMeasurable.integral_prod_left'
    (μ := levyOUNoiseMeasure lam β)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp [levyOUCharFun_def, max_eq_left ht.le]

private lemma norm_exp_I_mul_real_eq_one (z y : ℝ) :
    ‖Complex.exp (Complex.I * (z : ℂ) * (y : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (z : ℂ) * (y : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero]

private lemma norm_levyOUCharFun_le_one (γ σ lam β x t z : ℝ) :
    ‖levyOUCharFun γ σ lam β x t z‖ ≤ 1 := by
  rw [levyOUCharFun_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ norm_exp_I_mul_real_eq_one z _)]
  simp

private lemma integral_exp_neg_mul_Ioi_zero {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) = 1 / α := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]; simp [one_div]

/-- For `0 < α` and all real parameters `γ σ lam β x z : ℝ`, the discounted characteristic
function `t ↦ e^{-α t} h(x, t, z)` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_levyOUCharFun {α : ℝ} (hα : 0 < α) (γ σ lam β x z : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-α * t) : ℂ) * levyOUCharFun γ σ lam β x t z)
      (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t))).aestronglyMeasurable).mul
      (aestronglyMeasurable_levyOUCharFun_Ioi γ σ lam β x z)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (norm_levyOUCharFun_le_one γ σ lam β x t z)

/-- Uniform bound `‖levyOUGreenFourier α γ σ lam β x z‖ ≤ 1 / α` for `0 < α` and all real
parameters `γ σ lam β x z : ℝ`. -/
theorem norm_levyOUGreenFourier_le {α : ℝ} (hα : 0 < α) (γ σ lam β x z : ℝ) :
    ‖levyOUGreenFourier α γ σ lam β x z‖ ≤ 1 / α := by
  rw [levyOUGreenFourier_apply, ← integral_exp_neg_mul_Ioi_zero hα]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z).norm
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (norm_levyOUCharFun_le_one γ σ lam β x t z)

/-- Zero-frequency evaluation `levyOUGreenFourier α γ σ lam β x 0 = 1 / α` for `0 < α` and all
real parameters `γ σ lam β x : ℝ`. -/
theorem levyOUGreenFourier_zero_freq {α : ℝ} (hα : 0 < α) (γ σ lam β x : ℝ) :
    levyOUGreenFourier α γ σ lam β x 0 = 1 / (α : ℂ) := by
  rw [levyOUGreenFourier_apply]
  simp_rw [levyOUCharFun_zero_freq, mul_one]
  rw [integral_complex_ofReal, integral_exp_neg_mul_Ioi_zero hα]; push_cast; rfl

/-- Continuity of the Green kernel Fourier transform `z ↦ levyOUGreenFourier α γ σ lam β x z` on
`ℝ` for `0 < α` and all real parameters `γ σ lam β x : ℝ`. -/
theorem continuous_levyOUGreenFourier {α : ℝ} (hα : 0 < α) (γ σ lam β x : ℝ) :
    Continuous (levyOUGreenFourier α γ σ lam β x) := by
  have hcont_cf : ∀ t : ℝ, 0 ≤ t → Continuous (levyOUCharFun γ σ lam β x t) := fun t ht ↦ by
    have hm := measurable_levyOUProcess_eval γ σ lam β x ht
    rw [funext (levyOUCharFun_def γ σ lam β x t)]
    exact MeasureTheory.continuous_of_dominated
      (fun z ↦ (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.comp_aemeasurable
        hm.aemeasurable)
      (fun z ↦ ae_of_all _ fun ω ↦ (norm_exp_I_mul_real_eq_one z _).le)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω ↦ by fun_prop)
  rw [levyOUGreenFourier_def]
  refine MeasureTheory.continuous_of_dominated
    (fun z ↦ (integrableOn_exp_neg_mul_levyOUCharFun hα γ σ lam β x z).aestronglyMeasurable)
    (fun z ↦ ?_) (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (norm_levyOUCharFun_le_one γ σ lam β x t z)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact continuous_const.mul (hcont_cf t ht.le)

end GreenFourierBasic

/-! ### Green kernel Lebesgue density for non-degenerate volatility `σ ≠ 0` -/

section GreenDensity

/-- Transition Lebesgue density at time `t > 0` of `levyOUProcess γ σ lam β x t` for
non-degenerate volatility `σ ≠ 0`, defined as the convolution of the Gaussian Ornstein–Uhlenbeck
density with the independent pure-jump Ornstein–Uhlenbeck law (and `0` for `t ≤ 0`). -/
noncomputable def levyOUTransitionDensity (γ σ lam β x t y : ℝ) : ℝ :=
  if 0 < t then
    ∫ ν, gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
        (ornsteinUhlenbeckVar γ σ t.toNNReal) y
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.levyOUTransitionDensity`. -/
theorem levyOUTransitionDensity_def (γ σ lam β x t y : ℝ) :
    levyOUTransitionDensity γ σ lam β x t y =
      if 0 < t then
        ∫ ν, gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
            (ornsteinUhlenbeckVar γ σ t.toNNReal) y
          ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw)
      else 0 := by
  rw [levyOUTransitionDensity]

/-- At nonpositive times `t ≤ 0`, `ProbabilityTheory.levyOUTransitionDensity` vanishes. -/
@[simp, grind =]
theorem levyOUTransitionDensity_of_nonpos (γ σ lam β x : ℝ) {t : ℝ} (ht : t ≤ 0) (y : ℝ) :
    levyOUTransitionDensity γ σ lam β x t y = 0 := by
  rw [levyOUTransitionDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

/-- Evaluation of `ProbabilityTheory.levyOUTransitionDensity` at strictly positive times `0 < t`. -/
theorem levyOUTransitionDensity_of_pos (γ σ lam β x : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    levyOUTransitionDensity γ σ lam β x t y =
      ∫ ν, gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
          (ornsteinUhlenbeckVar γ σ t.toNNReal) y
        ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) := by
  rw [levyOUTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Lebesgue density `G_α(x, y) = ∫_{0}^{∞} e^{-α t} p_t(x, y) dt` of the `α`-discounted Green
kernel of `levyOUProcess γ σ lam β x` when `σ ≠ 0`. -/
noncomputable def levyOUGreenDensity (α γ σ lam β x y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * levyOUTransitionDensity γ σ lam β x t y

/-- Definitional unfolding of `ProbabilityTheory.levyOUGreenDensity`. -/
theorem levyOUGreenDensity_def (α γ σ lam β x : ℝ) :
    levyOUGreenDensity α γ σ lam β x = fun y ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * levyOUTransitionDensity γ σ lam β x t y := by
  funext y; rw [levyOUGreenDensity]

/-- Pointwise evaluation of `ProbabilityTheory.levyOUGreenDensity`. -/
@[simp, grind =]
theorem levyOUGreenDensity_apply (α γ σ lam β x y : ℝ) :
    levyOUGreenDensity α γ σ lam β x y =
      ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * levyOUTransitionDensity γ σ lam β x t y := by
  rw [levyOUGreenDensity]

private lemma measurable_jumpDrivenOU_uncurry (γ lam β : ℝ) :
    Measurable (fun q : Measure (ℝ × ℝ) × ℝ ↦ jumpDrivenOU γ lam β (max q.2 0) q.1) := by
  have heq : (fun q : Measure (ℝ × ℝ) × ℝ ↦ jumpDrivenOU γ lam β (max q.2 0) q.1) =
      fun q ↦ levyOUProcess γ 0 lam β 0 (max q.2 0) ((0 : C(ℝ≥0, ℝ)), q.1) := by
    ext ⟨ν, t⟩
    rw [levyOUProcess_eq_wiener_add_jump γ 0 lam β 0 (le_max_right t 0) (0, ν),
      ornsteinUhlenbeckPathwise_apply]; simp
  rw [heq]
  exact (measurable_levyOUProcess_uncurry γ 0 lam β 0).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private lemma measurable_jumpDrivenOU_eval (γ lam β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ν : Measure (ℝ × ℝ) ↦ jumpDrivenOU γ lam β t ν) := by
  have hm := (measurable_jumpDrivenOU_uncurry γ lam β).comp
    (measurable_id.prodMk (measurable_const (a := t)))
  dsimp only [Function.comp_def] at hm; rwa [max_eq_left ht] at hm

private lemma measurable_ornsteinUhlenbeckVar_toNNReal (γ σ : ℝ) :
    Measurable (fun t : ℝ ↦ ornsteinUhlenbeckVar γ σ t.toNNReal) := by
  simp_rw [ornsteinUhlenbeckVar_apply]; fun_prop

private lemma measurable_gaussianPDFReal_jumpOU {α : Type*} [MeasurableSpace α]
    (γ σ lam β x : ℝ) {fν : α → Measure (ℝ × ℝ)} {ft fy : α → ℝ}
    (hν : Measurable fν) (ht : Measurable ft) (hy : Measurable fy) :
    Measurable (fun a : α ↦
      gaussianPDFReal (x * Real.exp (-γ * ft a) + jumpDrivenOU γ lam β (max (ft a) 0) (fν a))
        (ornsteinUhlenbeckVar γ σ (ft a).toNNReal) (fy a)) := by
  have hm_exp : Measurable (fun a : α ↦ x * Real.exp (-γ * ft a)) :=
    (Continuous.measurable (by fun_prop : Continuous fun r : ℝ ↦ x * Real.exp (-γ * r))).comp ht
  have hm_mean := hm_exp.add ((measurable_jumpDrivenOU_uncurry γ lam β).comp (hν.prodMk ht))
  have hm_var := (measurable_ornsteinUhlenbeckVar_toNNReal γ σ).comp ht
  exact measurable_uncurry_gaussianPDFReal.comp (hm_mean.prodMk (hm_var.prodMk hy))

private lemma measurable_levyOUTransitionDensity_uncurry (γ σ lam β x : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ levyOUTransitionDensity γ σ lam β x p.1 p.2) := by
  let P_J := ((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw
  let K : Measure (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    if 0 < q.2.1 then
      gaussianPDFReal (x * Real.exp (-γ * q.2.1) + jumpDrivenOU γ lam β (max q.2.1 0) q.1)
        (ornsteinUhlenbeckVar γ σ q.2.1.toNNReal) q.2.2
    else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
      (measurable_gaussianPDFReal_jumpOU γ σ lam β x measurable_fst measurable_snd.fst
        measurable_snd.snd) measurable_const
  have heq : (fun p : ℝ × ℝ ↦ levyOUTransitionDensity γ σ lam β x p.1 p.2) =
      fun p ↦ ∫ ν, K (ν, p) ∂P_J := by
    ext ⟨t, y⟩
    by_cases ht : 0 < t
    · rw [levyOUTransitionDensity_of_pos γ σ lam β x ht y]
      exact integral_congr_ae (ae_of_all _ fun ν ↦ by simp [K, ht, max_eq_left ht.le])
    · rw [levyOUTransitionDensity_of_nonpos γ σ lam β x (not_lt.mp ht) y]; simp [K, ht]
  rw [heq]; exact hK_meas.stronglyMeasurable.integral_prod_left'.measurable

/-- Measurability of the Green kernel density `y ↦ levyOUGreenDensity α γ σ lam β x y` for all
real parameters `α γ σ lam β x : ℝ`. -/
@[fun_prop]
theorem measurable_levyOUGreenDensity (α γ σ lam β x : ℝ) :
    Measurable (levyOUGreenDensity α γ σ lam β x) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      Real.exp (-α * p.1) * levyOUTransitionDensity γ σ lam β x p.1 p.2) :=
    (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-α * p.1))).mul
      (measurable_levyOUTransitionDensity_uncurry γ σ lam β x)
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ)))).measurable

private lemma levyOUTransitionDensity_nonneg (γ σ lam β x t y : ℝ) :
    0 ≤ levyOUTransitionDensity γ σ lam β x t y := by
  rw [levyOUTransitionDensity_def]
  split_ifs
  · exact integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _
  · exact le_rfl

/-- Nonnegativity of `levyOUGreenDensity α γ σ lam β x y` for all real parameters
`α γ σ lam β x y : ℝ`. -/
theorem levyOUGreenDensity_nonneg (α γ σ lam β x y : ℝ) :
    0 ≤ levyOUGreenDensity α γ σ lam β x y := by
  rw [levyOUGreenDensity_apply]
  exact integral_nonneg fun t ↦
    mul_nonneg (Real.exp_nonneg _) (levyOUTransitionDensity_nonneg γ σ lam β x t y)

private lemma ornsteinUhlenbeckVar_pos_of_pos {γ σ t : ℝ} (hγ : 0 < γ) (hσ : σ ≠ 0)
    (ht : 0 < t) : 0 < (ornsteinUhlenbeckVar γ σ t.toNNReal : ℝ) := by
  rw [coe_ornsteinUhlenbeckVar hγ (NNReal.coe_nonneg _) σ, Real.coe_toNNReal t ht.le]
  have hexp : Real.exp (-2 * γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact mul_pos (div_pos (sq_pos_of_ne_zero hσ) (by positivity)) (by linarith)

private lemma ornsteinUhlenbeckVar_ne_zero_of_pos {γ σ t : ℝ} (hγ : 0 < γ) (hσ : σ ≠ 0)
    (ht : 0 < t) : ornsteinUhlenbeckVar γ σ t.toNNReal ≠ 0 :=
  NNReal.coe_ne_zero.mp (ornsteinUhlenbeckVar_pos_of_pos hγ hσ ht).ne'

private lemma gaussianPDFReal_le_inv_sqrt (μ : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDFReal μ v y ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma integrable_transition_slice {γ lam β : ℝ} (σ x : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun ν : Measure (ℝ × ℝ) ↦
        gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
          (ornsteinUhlenbeckVar γ σ t.toNNReal) y)
      (((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) := by
  let v := ornsteinUhlenbeckVar γ σ t.toNNReal
  have hm : Measurable (fun ν : Measure (ℝ × ℝ) ↦
      gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν) v y) :=
    measurable_uncurry_gaussianPDFReal.comp
      ((measurable_const.add (measurable_jumpDrivenOU_eval γ lam β ht.le)).prodMk
        (measurable_const.prodMk measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ?_
  exact ae_of_all _ fun ν ↦ by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact gaussianPDFReal_le_inv_sqrt _ v y

private lemma integrableOn_inv_sqrt_ornsteinUhlenbeckVar {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hσ : σ ≠ 0) :
    IntegrableOn (fun t : ℝ ↦
        Real.exp (-α * t) * (Real.sqrt (2 * Real.pi * (ornsteinUhlenbeckVar γ σ t.toNNReal : ℝ)))⁻¹)
      (Ioi (0 : ℝ)) volume := by
  have hm_fn : Measurable (fun t : ℝ ↦ Real.exp (-α * t) *
      (Real.sqrt (2 * Real.pi * (ornsteinUhlenbeckVar γ σ t.toNNReal : ℝ)))⁻¹) :=
    (Continuous.measurable (by fun_prop)).mul
      (((measurable_ornsteinUhlenbeckVar_toNNReal γ σ).coe_nnreal_real.const_mul
        (2 * Real.pi)).sqrt.inv)
  rw [(Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · let c : ℝ := 2 * Real.pi * (σ ^ 2 / (1 + 2 * γ))
    have hc_pos : 0 < c := by dsimp [c]; positivity
    refine (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1).const_mul (Real.sqrt c)⁻¹).mono'
      hm_fn.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hv_pos := ornsteinUhlenbeckVar_pos_of_pos hγ hσ ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hv_ge : c * t ≤ 2 * Real.pi * (ornsteinUhlenbeckVar γ σ t.toNNReal : ℝ) := by
      rw [coe_ornsteinUhlenbeckVar hγ (NNReal.coe_nonneg _) σ, Real.coe_toNNReal t ht.1.le]
      have hu_pos : 0 < 1 + 2 * γ * t := by nlinarith [ht.1]
      have hexp_bd : Real.exp (-2 * γ * t) ≤ 1 / (1 + 2 * γ * t) := by
        rw [show -2 * γ * t = -(2 * γ * t) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp (2 * γ * t)])
      have h1m : 2 * γ * t / (1 + 2 * γ) ≤ 1 - Real.exp (-2 * γ * t) := by
        have hident : 1 - 1 / (1 + 2 * γ * t) = 2 * γ * t / (1 + 2 * γ * t) := by
          field_simp; ring
        exact (div_le_div_of_nonneg_left (by nlinarith [ht.1]) hu_pos
          (by nlinarith [ht.2])).trans (by linarith)
      calc c * t = 2 * Real.pi * ((σ ^ 2 / (2 * γ)) * (2 * γ * t / (1 + 2 * γ))) := by
            dsimp [c]; field_simp
        _ ≤ 2 * Real.pi * ((σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t))) := by gcongr
    refine (mul_le_of_le_one_left (by positivity) hexp1).trans ?_
    refine (inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_pos ht.1))
      (Real.sqrt_le_sqrt hv_ge)).trans_eq ?_
    rw [Real.sqrt_mul hc_pos.le, mul_inv, Real.sqrt_eq_rpow t, ← Real.rpow_neg ht.1.le]
  · let v₁ : ℝ := (ornsteinUhlenbeckVar γ σ (1 : ℝ).toNNReal : ℝ)
    have hv₁_pos : 0 < v₁ := ornsteinUhlenbeckVar_pos_of_pos hγ hσ zero_lt_one
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 1).const_mul
      (Real.sqrt (2 * Real.pi * v₁))⁻¹).mono' hm_fn.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp (-α * t))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    have hv_le : v₁ ≤ (ornsteinUhlenbeckVar γ σ t.toNNReal : ℝ) := by
      dsimp only [v₁]
      rw [Real.coe_toNNReal 1 zero_le_one, Real.coe_toNNReal t ht0.le,
        coe_ornsteinUhlenbeckVar hγ zero_le_one σ, coe_ornsteinUhlenbeckVar hγ ht0.le σ]
      have hexp_le : Real.exp (-2 * γ * t) ≤ Real.exp (-2 * γ * 1) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left hv_le (by positivity)

private lemma integrableOn_exp_neg_mul_levyOUTransitionDensity {α γ σ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) (hσ : σ ≠ 0) (lam β x y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * levyOUTransitionDensity γ σ lam β x t y)
      (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_inv_sqrt_ornsteinUhlenbeckVar hα hγ hσ).mono' ?_ ?_
  · exact ((Continuous.measurable (by fun_prop)).mul
      ((measurable_levyOUTransitionDensity_uncurry γ σ lam β x).comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (levyOUTransitionDensity_nonneg γ σ lam β x t y))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [levyOUTransitionDensity_of_pos γ σ lam β x ht y]
    exact (integral_mono (integrable_transition_slice σ x ht y) (integrable_const _)
      fun _ ↦ gaussianPDFReal_le_inv_sqrt _ _ y).trans_eq (by simp)

/-- Strict positivity `0 < levyOUGreenDensity α γ σ lam β x y` everywhere on `ℝ × ℝ` when
`0 < α`, `0 < γ`, and `σ ≠ 0`. -/
theorem levyOUGreenDensity_pos {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hσ : σ ≠ 0)
    (lam β x y : ℝ) : 0 < levyOUGreenDensity α γ σ lam β x y := by
  rw [levyOUGreenDensity_apply, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_nonneg _)
      (levyOUTransitionDensity_nonneg γ σ lam β x t y))
    (integrableOn_exp_neg_mul_levyOUTransitionDensity hα hγ hσ lam β x y)]
  have hsub : Ioi (0 : ℝ) ⊆
      Function.support (fun t : ℝ ↦ Real.exp (-α * t) * levyOUTransitionDensity γ σ lam β x t y) ∩
        Ioi (0 : ℝ) := fun t (ht : 0 < t) ↦ by
    refine ⟨ne_of_gt (mul_pos (Real.exp_pos _) ?_), ht⟩
    rw [levyOUTransitionDensity_of_pos γ σ lam β x ht y,
      integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
        (integrable_transition_slice σ x ht y)]
    have hsupp : Function.support (fun ν : Measure (ℝ × ℝ) ↦
        gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
          (ornsteinUhlenbeckVar γ σ t.toNNReal) y) = univ :=
      eq_univ_of_forall fun _ ↦
        (gaussianPDFReal_pos _ _ y (ornsteinUhlenbeckVar_ne_zero_of_pos hγ hσ ht)).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  exact (show (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) by simp).trans_le (measure_mono hsub)

private lemma wienerOU_measurable_and_hasLaw {γ : ℝ} (hγ : 0 < γ) (σ x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Measurable (fun w : C(ℝ≥0, ℝ) ↦
        ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w) ∧
      HasLaw (fun w : C(ℝ≥0, ℝ) ↦
          ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w)
        (gaussianReal (x * Real.exp (-γ * t)) (ornsteinUhlenbeckVar γ σ t.toNNReal))
        canonicalWienerMeasure := by
  refine ⟨?_, ?_⟩
  · have heq : (fun w : C(ℝ≥0, ℝ) ↦
        ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w) =
        fun w ↦ levyOUProcess γ σ 0 0 x t (w, 0) := by
      ext w
      rw [levyOUProcess_eq_wiener_add_jump γ σ 0 0 x ht (w, 0)]
      dsimp only
      have hz : (fun s : ℝ ↦ prmSubordinator (expJumpLevyMeasure 0 0) s (0 : Measure (ℝ × ℝ))) =
          fun _ ↦ 0 := by
        ext s; classical rw [prmSubordinator_def]; split_ifs <;> simp
      rw [jumpDrivenOU_def, hz, ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero γ 0 rfl ht]
      simp
    rw [heq]
    exact (measurable_levyOUProcess_eval γ σ 0 0 x ht).comp (measurable_id.prodMk measurable_const)
  · have hl := isBrownianReal_eval_canonicalWienerMeasure.hasLaw_ornsteinUhlenbeckPathwise
      hγ 0 σ x t.toNNReal
    have hm : ornsteinUhlenbeckMean γ 0 t.toNNReal x = x * Real.exp (-γ * t) := by
      rw [ornsteinUhlenbeckMean_apply, Real.coe_toNNReal t ht]; ring
    rwa [hm] at hl

/-- Measure disintegration of the `α`-discounted Green kernel with density `levyOUGreenDensity`:
for `0 < α`, `0 < γ`, `σ ≠ 0`, `lam β x : ℝ`, and any measurable set `H ⊆ ℝ`,
`(volume.withDensity (ENNReal.ofReal ∘ levyOUGreenDensity α γ σ lam β x)) H` equals
`∫⁻ t in Ioi 0, ENNReal.ofReal (e^{-α t}) * ℙ_x(X_t ∈ H)`. -/
theorem withDensity_levyOUGreenDensity_apply {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hσ : σ ≠ 0)
    (lam β x : ℝ) {H : Set ℝ} (hH : MeasurableSet H) :
    (volume.withDensity (fun y ↦ ENNReal.ofReal (levyOUGreenDensity α γ σ lam β x y))) H =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t)) *
        (levyOUNoiseMeasure lam β) (levyOUProcess γ σ lam β x t ⁻¹' H) := by
  let P_J := ((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw
  let μ_t := volume.restrict (Ioi (0 : ℝ))
  let μ_y := volume.restrict H
  rw [withDensity_apply _ hH]
  let f_yt : ℝ → ℝ → ℝ≥0∞ := fun y t ↦
    ENNReal.ofReal (Real.exp (-α * t)) *
      ∫⁻ ν, gaussianPDF (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β (max t 0) ν)
        (ornsteinUhlenbeckVar γ σ t.toNNReal) y ∂P_J
  have hofReal_G (y : ℝ) :
      ENNReal.ofReal (levyOUGreenDensity α γ σ lam β x y) = ∫⁻ t, f_yt y t ∂μ_t := by
    rw [levyOUGreenDensity_apply,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_mul_levyOUTransitionDensity hα hγ hσ lam β x y)
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_nonneg _)
          (levyOUTransitionDensity_nonneg γ σ lam β x t y))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [f_yt]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), levyOUTransitionDensity_of_pos γ σ lam β x ht y,
      ofReal_integral_eq_lintegral_ofReal (integrable_transition_slice σ x ht y)
        (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
    congr 1; refine lintegral_congr fun ν ↦ by rw [max_eq_left ht.le, gaussianPDF_def]
  simp_rw [hofReal_G]
  have hm_inner : Measurable (Function.uncurry f_yt) := by
    have hm3 : Measurable (fun q : Measure (ℝ × ℝ) × (ℝ × ℝ) ↦
        gaussianPDF (x * Real.exp (-γ * q.2.2) + jumpDrivenOU γ lam β (max q.2.2 0) q.1)
          (ornsteinUhlenbeckVar γ σ q.2.2.toNNReal) q.2.1) :=
      ENNReal.measurable_ofReal.comp
        (measurable_gaussianPDFReal_jumpOU γ σ lam β x measurable_fst measurable_snd.snd
          measurable_snd.fst)
    exact (ENNReal.measurable_ofReal.comp
      ((Continuous.measurable (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-α * r))).comp
        measurable_snd)).mul hm3.lintegral_prod_left'
  change (∫⁻ y, ∫⁻ t, f_yt y t ∂μ_t ∂μ_y) = _
  rw [lintegral_lintegral_swap hm_inner.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  dsimp only [f_yt]
  have hm_pdf : Measurable (fun y : ℝ ↦
      ∫⁻ ν, gaussianPDF (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β (max t 0) ν)
        (ornsteinUhlenbeckVar γ σ t.toNNReal) y ∂P_J) :=
    (show Measurable (fun q : Measure (ℝ × ℝ) × ℝ ↦
        gaussianPDF (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β (max t 0) q.1)
          (ornsteinUhlenbeckVar γ σ t.toNNReal) q.2) from
      ENNReal.measurable_ofReal.comp
        (measurable_gaussianPDFReal_jumpOU γ σ lam β x measurable_fst measurable_const
          measurable_snd)).lintegral_prod_left'
  rw [lintegral_const_mul _ hm_pdf]
  congr 1
  let g_yν : ℝ → Measure (ℝ × ℝ) → ℝ≥0∞ := fun y ν ↦
    gaussianPDF (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
      (ornsteinUhlenbeckVar γ σ t.toNNReal) y
  have hm2 : Measurable (Function.uncurry g_yν) := by
    have h1 := ENNReal.measurable_ofReal.comp
      (measurable_gaussianPDFReal_jumpOU γ σ lam β x measurable_snd
        (measurable_const (a := t)) measurable_fst)
    convert h1 using 1; ext ⟨y, ν⟩; simp [g_yν, gaussianPDF_def, max_eq_left ht.le]
  simp_rw [max_eq_left ht.le]
  change (∫⁻ y, ∫⁻ ν, g_yν y ν ∂P_J ∂μ_y) = _
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  obtain ⟨hW_meas, hlaw_w⟩ := wienerOU_measurable_and_hasLaw hγ σ x ht.le
  have hv_ne := ornsteinUhlenbeckVar_ne_zero_of_pos hγ hσ ht
  have hslice (ν : Measure (ℝ × ℝ)) :
      ∫⁻ y, g_yν y ν ∂μ_y =
        canonicalWienerMeasure ((fun w ↦ (w, ν)) ⁻¹' (levyOUProcess γ σ lam β x t ⁻¹' H)) := by
    change ∫⁻ y in H, gaussianPDF _ _ y = _
    rw [← gaussianReal_apply _ hv_ne H,
      ← (gaussianReal_add_const hlaw_w (jumpDrivenOU γ lam β t ν)).map_eq,
      Measure.map_apply (hW_meas.add_const _) hH]
    congr 1; ext w
    simp only [mem_preimage, levyOUProcess_eq_wiener_add_jump γ σ lam β x ht.le (w, ν)]
  simp_rw [hslice]
  rw [levyOUNoiseMeasure_def, Measure.prod_apply_symm
    ((measurable_levyOUProcess_eval γ σ lam β x ht.le) hH)]

private lemma lintegral_levyOUGreenDensity_eq {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hσ : σ ≠ 0) (lam β x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (levyOUGreenDensity α γ σ lam β x y) = ENNReal.ofReal (1 / α) := by
  have hwd := withDensity_levyOUGreenDensity_apply hα hγ hσ lam β x .univ
  rw [withDensity_apply _ .univ, setLIntegral_univ] at hwd
  rw [hwd]; simp only [preimage_univ, measure_univ, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _), integral_exp_neg_mul_Ioi_zero hα]

/-- Lebesgue integrability of `levyOUGreenDensity α γ σ lam β x` on `ℝ` for `0 < α`, `0 < γ`,
and `σ ≠ 0`. -/
theorem integrable_levyOUGreenDensity {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hσ : σ ≠ 0)
    (lam β x : ℝ) : Integrable (levyOUGreenDensity α γ σ lam β x) volume := by
  refine ⟨(measurable_levyOUGreenDensity α γ σ lam β x).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun y ↦
    Real.eNorm_eq_ofReal (levyOUGreenDensity_nonneg α γ σ lam β x y),
    lintegral_levyOUGreenDensity_eq hα hγ hσ lam β x]
  exact ENNReal.ofReal_lt_top

/-- Total mass identity `∫ y, levyOUGreenDensity α γ σ lam β x y = 1 / α` for `0 < α`, `0 < γ`,
and `σ ≠ 0`. -/
theorem integral_levyOUGreenDensity {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hσ : σ ≠ 0)
    (lam β x : ℝ) : ∫ y, levyOUGreenDensity α γ σ lam β x y = 1 / α := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (levyOUGreenDensity_nonneg α γ σ lam β x))
    (measurable_levyOUGreenDensity α γ σ lam β x).aestronglyMeasurable,
    lintegral_levyOUGreenDensity_eq hα hγ hσ lam β x, ENNReal.toReal_ofReal (by positivity)]

/-- Representation of `levyOUGreenFourier` as the classical Lebesgue Fourier transform of
`levyOUGreenDensity` when `0 < α`, `0 < γ`, and `σ ≠ 0`. -/
theorem levyOUGreenFourier_eq_integral_levyOUGreenDensity {α γ σ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hσ : σ ≠ 0) (lam β x z : ℝ) :
    levyOUGreenFourier α γ σ lam β x z =
      ∫ y : ℝ, Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) *
        (levyOUGreenDensity α γ σ lam β x y : ℂ) := by
  let μ_t := volume.restrict (Ioi (0 : ℝ))
  let P_J := ((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw
  let F : ℝ → ℝ → ℂ := fun t y ↦
    Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) *
      ((Real.exp (-α * t) * levyOUTransitionDensity γ σ lam β x t y : ℝ) : ℂ)
  have hF_meas : Measurable (Function.uncurry F) :=
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).mul
      (Complex.continuous_ofReal.measurable.comp ((Continuous.measurable (by fun_prop)).mul
        (measurable_levyOUTransitionDensity_uncurry γ σ lam β x)))
  have hF_int : Integrable (Function.uncurry F) (μ_t.prod volume) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm.aemeasurable]
    have hnorm_eq (y : ℝ) :
        ∫⁻ t, ‖F t y‖ₑ ∂μ_t = ENNReal.ofReal (levyOUGreenDensity α γ σ lam β x y) := by
      rw [levyOUGreenDensity_apply, ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_mul_levyOUTransitionDensity hα hγ hσ lam β x y)
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_nonneg _)
          (levyOUTransitionDensity_nonneg γ σ lam β x t y))]
      refine lintegral_congr fun t ↦ ?_
      rw [← ofReal_norm]; dsimp only [F]
      rw [norm_mul, norm_exp_I_mul_real_eq_one z y, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
          (levyOUTransitionDensity_nonneg γ σ lam β x t y))]
    dsimp only [Function.uncurry]; simp_rw [hnorm_eq]
    rw [lintegral_levyOUGreenDensity_eq hα hγ hσ lam β x]; exact ENNReal.ofReal_lt_top
  have hrhs : (∫ y, ∫ t, F t y ∂μ_t) =
      ∫ y : ℝ, Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) *
        (levyOUGreenDensity α γ σ lam β x y : ℂ) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [F]; rw [integral_const_mul, integral_complex_ofReal, ← levyOUGreenDensity_apply])
  rw [← hrhs, ← integral_integral_swap hF_int, levyOUGreenFourier_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  obtain ⟨_, hlaw_w⟩ := wienerOU_measurable_and_hasLaw hγ σ x ht.le
  have hv_ne := ornsteinUhlenbeckVar_ne_zero_of_pos hγ hσ ht
  let G_t : Measure (ℝ × ℝ) → ℝ → ℂ := fun ν y ↦
    Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) *
      (gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
        (ornsteinUhlenbeckVar γ σ t.toNNReal) y : ℂ)
  have hGt_meas : Measurable (Function.uncurry G_t) := by
    have hp : Measurable (fun q : Measure (ℝ × ℝ) × ℝ ↦
        gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t q.1)
          (ornsteinUhlenbeckVar γ σ t.toNNReal) q.2) := by
      simpa [max_eq_left ht.le] using
        measurable_gaussianPDFReal_jumpOU γ σ lam β x measurable_fst (measurable_const (a := t))
          measurable_snd
    exact (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).mul
      (Complex.continuous_ofReal.measurable.comp hp)
  have hGt_int : Integrable (Function.uncurry G_t) (P_J.prod volume) := by
    rw [integrable_prod_iff hGt_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ν ↦ ?_, ?_⟩
    · refine (integrable_gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
          (ornsteinUhlenbeckVar γ σ t.toNNReal)).mono'
        (hGt_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      dsimp only [Function.uncurry, G_t]
      rw [norm_mul, norm_exp_I_mul_real_eq_one z y, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    · refine Integrable.of_bound
        hGt_meas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable 1
        (ae_of_all _ fun ν ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      dsimp only [Function.uncurry]
      have heq_n : (∫ y, ‖G_t ν y‖) =
          ∫ y, gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
            (ornsteinUhlenbeckVar γ σ t.toNNReal) y :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [G_t]
          rw [norm_mul, norm_exp_I_mul_real_eq_one z y, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)])
      rw [heq_n, integral_gaussianPDFReal_eq_one _ hv_ne]
  have hFt_eq : (∫ y, F t y) = (Real.exp (-α * t) : ℂ) * ∫ y, ∫ ν, G_t ν y ∂P_J := by
    have h1 : ∀ y : ℝ, F t y = (Real.exp (-α * t) : ℂ) * ∫ ν, G_t ν y ∂P_J := fun y ↦ by
      dsimp only [F, G_t]
      rw [levyOUTransitionDensity_of_pos γ σ lam β x ht y, Complex.ofReal_mul,
        integral_const_mul, integral_complex_ofReal]; ring
    simp_rw [h1, integral_const_mul]
  rw [hFt_eq, ← integral_integral_swap hGt_int]
  congr 1
  have hν_eq (ν : Measure (ℝ × ℝ)) :
      (∫ y, G_t ν y) =
        ∫ w, Complex.exp (Complex.I * (z : ℂ) *
          ((ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w +
            jumpDrivenOU γ lam β t ν : ℝ) : ℂ)) ∂canonicalWienerMeasure := by
    have hsmul : ∀ y : ℝ, G_t ν y =
        gaussianPDFReal (x * Real.exp (-γ * t) + jumpDrivenOU γ lam β t ν)
          (ornsteinUhlenbeckVar γ σ t.toNNReal) y •
          Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) := fun y ↦ by
      dsimp only [G_t]; rw [Complex.real_smul]; ring
    simp_rw [hsmul]
    rw [← integral_gaussianReal_eq_integral_smul hv_ne,
      ← (gaussianReal_add_const hlaw_w (jumpDrivenOU γ lam β t ν)).map_eq,
      integral_map (hlaw_w.aemeasurable.add_const _) (by fun_prop)]
  simp_rw [hν_eq]
  rw [levyOUCharFun_def, levyOUNoiseMeasure_def]
  have hprod_int : Integrable (fun ω : LevyOUNoiseSpace ↦
      Complex.exp (Complex.I * (z : ℂ) * (levyOUProcess γ σ lam β x t ω : ℂ)))
      (canonicalWienerMeasure.prod P_J) := by
    rw [← levyOUNoiseMeasure_def]
    exact Integrable.of_bound
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
        (measurable_levyOUProcess_eval γ σ lam β x ht.le)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ (norm_exp_I_mul_real_eq_one z _).le)
  rw [integral_prod_symm _ hprod_int]
  refine integral_congr_ae (ae_of_all _ fun ν ↦ integral_congr_ae (ae_of_all _ fun w ↦ ?_))
  dsimp only; rw [levyOUProcess_eq_wiener_add_jump γ σ lam β x ht.le (w, ν)]

end GreenDensity

end Papers.arxiv_2411_08796
