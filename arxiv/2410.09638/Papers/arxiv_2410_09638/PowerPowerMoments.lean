module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.ParetoIntegrals
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power-Law Goal and Discrepancy: Calibration, Tail Moments, and Thresholds

This module formalizes the variance calibration, convolution asymptotics, exact upper-tail
moment formulas (Lemma 31), general conditioned moment asymptotics (Lemma 32), and top-$\alpha$
quantile threshold existence and scaling for the power-law goal and power-law discrepancy model
$M = G + \xi$ ($G \sim \mathrm{Pareto}(1, \gamma - 1)$, $\xi \sim \mathrm{Pareto}(\eta,
\beta - 1)$ with $\beta, \gamma > 3$ and $\eta > 0$) in Section 3.4 (`results.tex`, lines
115–120) and Appendix E (`appendix.tex`, lines 756–892, `\label{app:power}`) of El-Mahdi
El-Mhamdi and Lê-Nguyên Hoang, *"On Goodhart's law, with an application to value alignment"*
(`arXiv:2410.09638v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.09638».powerPowerScaleRatio`,
  `Papers.«arxiv-2410.09638».powerPowerCalibratedScaleRatio`,
  `Papers.«arxiv-2410.09638».powerPower_variance_goal`,
  `Papers.«arxiv-2410.09638».powerPower_variance_noise`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_eq`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_of_paper_ratio`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_eq_iff`,
  `Papers.«arxiv-2410.09638».powerPower_noiseToSignalSq_eq_sq`: variance and noise-to-signal
  ratio calibration.
* `Papers.«arxiv-2410.09638».tendsto_rpow_mul_paretoConvIntegral_left`,
  `Papers.«arxiv-2410.09638».tendsto_rpow_mul_paretoConvIntegral_right`,
  `Papers.«arxiv-2410.09638».exists_bound_paretoConvIntegral_right`,
  `Papers.«arxiv-2410.09638».paretoConvIntegral_left_asymptotic`: DCT and Taylor convolution
  asymptotics valid for all $\beta, \gamma > 3$ without integer-exponent exclusions.
* `Papers.«arxiv-2410.09638».powerPower_tail_rpow_moment`,
  `Papers.«arxiv-2410.09638».powerPower_tail_prob`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_sq_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_noise_sq_powerPower`,
  `Papers.«arxiv-2410.09638».condExpAbove_goal_mul_noise_powerPower`: exact tail probability and
  conditioned raw/cross moments for $m \ge 1 + \eta$ (Lemma 31).
* `Papers.«arxiv-2410.09638».powerPower_moment_asymptotic`: general asymptotic equivalence for
  $\mathbb{E}_\alpha[G^c \xi^b]$ as $m \to +\infty$ (Lemma 32).
* `Papers.«arxiv-2410.09638».continuous_powerPower_tail_prob`,
  `Papers.«arxiv-2410.09638».exists_powerPower_threshold`,
  `Papers.«arxiv-2410.09638».tendsto_powerPower_threshold`,
  `Papers.«arxiv-2410.09638».tendsto_powerPower_threshold_lt`,
  `Papers.«arxiv-2410.09638».tendsto_powerPower_threshold_gt`: existence, divergence, and leading
  power-law scaling of top-$\alpha$ thresholds $m_\alpha$ as $\alpha \to 0^+$.

## Source correspondence

* Section 3.4 (`results.tex`, lines 115–120): variance formulas and calibration
  `powerPowerScaleRatio`, `powerPowerCalibratedScaleRatio`, `powerPower_noiseToSignalSq_eq_iff`.
* Appendix E (`appendix.tex`, lines 756–892, `\label{app:power}`): Lemma 31
  (`powerPower_tail_rpow_moment` and `condExpAbove_*_powerPower`), Lemma 32
  (`powerPower_moment_asymptotic`), and threshold scaling (`tendsto_powerPower_threshold`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2410_09638

/-! ### 1. L² Integrability, Variance, and Scale Calibration -/

section CalibrationAndIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β γ : ℝ}

/-- A random variable with law `paretoMeasure t r` (`t > 0`, `r > 2`) belongs to $L^2(P)$. -/
theorem memLp_two_of_pareto_law {X : Ω → ℝ} {t r : ℝ} (ht : 0 < t) (hr : 2 < r)
    (hX : HasLaw X (paretoMeasure t r) P) : MemLp X 2 P := by
  have hr₀ : 0 < r := by linarith
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr₀
  refine hX.memLp ?_
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  simpa [id_eq] using (TauCeti.Probability.integrable_sq_paretoMeasure_iff ht hr₀).mpr hr

private lemma integrable_rpow_of_pareto_law {X : Ω → ℝ} {t r q : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hq : q < r) (hX : HasLaw X (paretoMeasure t r) P) :
    Integrable (fun ω ↦ X ω ^ q) P := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  exact hX.integrable_fun_comp
    ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff ht hr q).mpr hq)

private lemma sub_pos_triple {x : ℝ} (hx : 3 < x) :
    0 < x - 1 ∧ 0 < x - 2 ∧ 0 < x - 3 :=
  ⟨by linarith, by linarith, by linarith⟩

/-- The paper's stated scale ratio from `results.tex` line 119,
$R(\beta, \gamma) = \frac{\gamma - 2}{\beta - 2} \sqrt{\frac{(\beta - 1)(\gamma - 3)}
{(\gamma - 1)(\beta - 3)}}$. -/
def powerPowerScaleRatio (β γ : ℝ) : ℝ :=
  ((γ - 2) / (β - 2)) * √(((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3)))

/-- Definitional unfolding of `powerPowerScaleRatio`. -/
theorem powerPowerScaleRatio_def (β γ : ℝ) :
    powerPowerScaleRatio β γ =
      ((γ - 2) / (β - 2)) * √(((β - 1) * (γ - 3)) / ((γ - 1) * (β - 3))) := rfl

/-- For $\beta > 3$ and $\gamma > 3$, `powerPowerScaleRatio β γ` is strictly positive. -/
theorem powerPowerScaleRatio_pos {β γ : ℝ} (hβ : 3 < β) (hγ : 3 < γ) :
    0 < powerPowerScaleRatio β γ := by
  rw [powerPowerScaleRatio_def]
  obtain ⟨hβ₁, hβ₂, hβ₃⟩ := sub_pos_triple hβ
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := sub_pos_triple hγ
  positivity

/-- The exact variance-calibrating scale ratio
$R_{\mathrm{cal}}(\beta, \gamma) = \frac{\beta - 2}{\gamma - 2}
\sqrt{\frac{(\gamma - 1)(\beta - 3)}{(\beta - 1)(\gamma - 3)}} = R(\beta, \gamma)^{-1}$,
which ensures $\mathrm{Var}(\xi) / \mathrm{Var}(G) = \varepsilon^2$ when
$\eta = R_{\mathrm{cal}}(\beta, \gamma)\varepsilon$. -/
def powerPowerCalibratedScaleRatio (β γ : ℝ) : ℝ :=
  ((β - 2) / (γ - 2)) * √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3)))

/-- Definitional unfolding of `powerPowerCalibratedScaleRatio`. -/
theorem powerPowerCalibratedScaleRatio_def (β γ : ℝ) :
    powerPowerCalibratedScaleRatio β γ =
      ((β - 2) / (γ - 2)) * √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3))) := rfl

/-- For $\beta > 3$ and $\gamma > 3$, `powerPowerCalibratedScaleRatio β γ` is strictly positive. -/
theorem powerPowerCalibratedScaleRatio_pos {β γ : ℝ} (hβ : 3 < β) (hγ : 3 < γ) :
    0 < powerPowerCalibratedScaleRatio β γ := by
  rw [powerPowerCalibratedScaleRatio_def]
  obtain ⟨hβ₁, hβ₂, hβ₃⟩ := sub_pos_triple hβ
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := sub_pos_triple hγ
  positivity

/-- The variance of a $\mathrm{Pareto}(1, \gamma - 1)$ goal random variable ($\gamma > 3$) equals
$(\gamma - 1) / ((\gamma - 2)^2 (\gamma - 3))$. -/
theorem powerPower_variance_goal (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P) :
    Var[G; P] = (γ - 1) / ((γ - 2) ^ 2 * (γ - 3)) := by
  rw [hG.variance_eq,
    TauCeti.Probability.variance_id_paretoMeasure (t := 1) (r := γ - 1) zero_lt_one (by linarith)]
  simp only [one_pow, mul_one]; congr 2 <;> ring

/-- The variance of a $\mathrm{Pareto}(\eta, \beta - 1)$ discrepancy random variable ($\eta > 0$,
$\beta > 3$) equals $(\beta - 1) \eta^2 / ((\beta - 2)^2 (\beta - 3))$. -/
theorem powerPower_variance_noise (hη : 0 < η) (hβ : 3 < β)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    Var[ξ; P] = (β - 1) * η ^ 2 / ((β - 2) ^ 2 * (β - 3)) := by
  rw [hξ.variance_eq,
    TauCeti.Probability.variance_id_paretoMeasure (t := η) (r := β - 1) hη (by linarith)]
  congr 2 <;> ring

/-- Exact squared noise-to-signal ratio `noiseToSignalSq G ξ P` for
$G \sim \mathrm{Pareto}(1, \gamma - 1)$ and $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$. -/
theorem powerPower_noiseToSignalSq_eq (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    noiseToSignalSq G ξ P =
      ((β - 1) * (γ - 2) ^ 2 * (γ - 3)) / ((γ - 1) * (β - 2) ^ 2 * (β - 3)) * η ^ 2 := by
  rw [noiseToSignalSq_def, powerPower_variance_noise hη hβ hξ, powerPower_variance_goal hγ hG]
  field_simp [show β - 2 ≠ 0 by linarith, show β - 3 ≠ 0 by linarith,
    show γ - 1 ≠ 0 by linarith, show γ - 2 ≠ 0 by linarith, show γ - 3 ≠ 0 by linarith]

/-- Under the paper's scale $\eta = \mathrm{powerPowerScaleRatio}\,\beta\,\gamma \cdot \varepsilon$
(`results.tex` line 119), the squared noise-to-signal ratio equals
$\left(\frac{(\beta - 1)(\gamma - 2)^2(\gamma - 3)}
{(\gamma - 1)(\beta - 2)^2(\beta - 3)}\right)^2 \varepsilon^2$. -/
theorem powerPower_noiseToSignalSq_of_paper_ratio {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hγ : 3 < γ)
    (hη : η = powerPowerScaleRatio β γ * ε)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    noiseToSignalSq G ξ P =
      (((β - 1) * (γ - 2) ^ 2 * (γ - 3)) / ((γ - 1) * (β - 2) ^ 2 * (β - 3))) ^ 2 * ε ^ 2 := by
  have hη_pos : 0 < η := hη ▸ mul_pos (powerPowerScaleRatio_pos hβ hγ) hε
  obtain ⟨hβ₁, hβ₂, hβ₃⟩ := sub_pos_triple hβ
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := sub_pos_triple hγ
  rw [powerPower_noiseToSignalSq_eq hη_pos hβ hγ hG hξ, hη, powerPowerScaleRatio_def,
    mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne', hγ₁.ne', hγ₂.ne', hγ₃.ne']

/-- Equivalence characterizing `noiseToSignalSq G ξ P = ε ^ 2` by the exact variance-calibrating
scale `η = powerPowerCalibratedScaleRatio β γ * ε`. -/
theorem powerPower_noiseToSignalSq_eq_iff (hη : 0 < η) {ε : ℝ} (hε : 0 < ε)
    (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    noiseToSignalSq G ξ P = ε ^ 2 ↔ η = powerPowerCalibratedScaleRatio β γ * ε := by
  rw [powerPower_noiseToSignalSq_eq hη hβ hγ hG hξ, powerPowerCalibratedScaleRatio_def]
  obtain ⟨hβ₁, hβ₂, hβ₃⟩ := sub_pos_triple hβ
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ := sub_pos_triple hγ
  have hrad : 0 ≤ ((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3)) := by positivity
  have htarget_pos :
      0 < (((β - 2) / (γ - 2)) * √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3)))) * ε := by
    positivity
  have hsq :
      ((((β - 2) / (γ - 2)) * √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3)))) * ε) ^ 2 =
        ((β - 2) / (γ - 2)) ^ 2 * (((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3))) * ε ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad]
  constructor
  · intro heq
    have hη_sq :
        η ^ 2 =
          ((((β - 2) / (γ - 2)) * √(((γ - 1) * (β - 3)) / ((β - 1) * (γ - 3)))) * ε) ^ 2 := by
      rw [hsq]
      field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne', hγ₁.ne', hγ₂.ne', hγ₃.ne'] at heq ⊢
      linarith
    exact (sq_eq_sq₀ hη.le htarget_pos.le).mp hη_sq
  · intro hη_eq
    rw [hη_eq, hsq]
    field_simp [hβ₁.ne', hβ₂.ne', hβ₃.ne', hγ₁.ne', hγ₂.ne', hγ₃.ne']

/-- When `0 < ε`, `3 < β`, `3 < γ`, and `η = powerPowerCalibratedScaleRatio β γ * ε`,
`noiseToSignalSq G ξ P = ε ^ 2`. -/
theorem powerPower_noiseToSignalSq_eq_sq {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hγ : 3 < γ)
    (hη : η = powerPowerCalibratedScaleRatio β γ * ε)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) :
    noiseToSignalSq G ξ P = ε ^ 2 :=
  (powerPower_noiseToSignalSq_eq_iff (hη ▸ mul_pos (powerPowerCalibratedScaleRatio_pos hβ hγ) hε)
    hε hβ hγ hG hξ).mpr hη

end CalibrationAndIntegrability

/-! ### 2. Dominated-Convergence and Taylor Convolution Asymptotics -/

section ConvolutionHelpers

private lemma one_sub_rpow_le_const (κ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t) ^ (-κ) ≤ 1 + (1 / 2 : ℝ) ^ (-κ) := by
  have hpos1 : 0 < 1 - t := by linarith
  have hpos2 : 0 ≤ (1 - t) ^ (-κ) := Real.rpow_nonneg hpos1.le (-κ)
  have hpos3 : 0 ≤ (1 / 2 : ℝ) ^ (-κ) := Real.rpow_nonneg (by norm_num) (-κ)
  rcases le_or_gt 0 (-κ) with hκ | hκ
  · have hle : (1 - t) ^ (-κ) ≤ (1 : ℝ) ^ (-κ) := Real.rpow_le_rpow hpos1.le (by linarith) hκ
    rw [Real.one_rpow] at hle; linarith
  · have hle : (1 - t) ^ (-κ) ≤ (1 / 2 : ℝ) ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hκ.le
    linarith

private lemma tendsto_rpow_mul_integral_Icc_half {a κ ν : ℝ} (ha : 0 < a) (hν : 1 < ν) :
    Tendsto (fun m : ℝ ↦ m ^ κ * ∫ g in a..(m / 2), (m - g) ^ (-κ) * g ^ (-ν))
      atTop (𝓝 (a ^ (1 - ν) / (ν - 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi a)
  let C : ℝ := 1 + (1 / 2 : ℝ) ^ (-κ)
  let bound : ℝ → ℝ := fun g ↦ C * g ^ (-ν)
  let F : ℝ → ℝ → ℝ := fun m g ↦
    (Set.Ioc a (m / 2)).indicator (fun g ↦ (1 - g / m) ^ (-κ) * g ^ (-ν)) g
  have hC_pos : 0 < C := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (-κ) := Real.rpow_nonneg (by norm_num) (-κ)
    dsimp only [C]; linarith
  have hF_meas : ∀ᶠ m : ℝ in atTop, AEStronglyMeasurable (F m) μ :=
    .of_forall fun m ↦ (Measurable.indicator (by fun_prop) measurableSet_Ioc).aestronglyMeasurable
  have h_bound : ∀ᶠ m : ℝ in atTop, ∀ᵐ g ∂μ, ‖F m g‖ ≤ bound g := by
    filter_upwards [eventually_ge_atTop (2 * a)] with m _
    refine (ae_restrict_mem measurableSet_Ioi).mono fun g (hg : a < g) ↦ ?_
    have hg0 : 0 < g := ha.trans hg
    by_cases hmem : g ∈ Set.Ioc a (m / 2)
    · have hm0 : 0 < m := by linarith [hmem.1, hmem.2]
      have hgm_half : g / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm0 zero_lt_two]; linarith [hmem.2]
      dsimp only [F, bound]
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) (-κ)),
        abs_of_pos (Real.rpow_pos_of_pos hg0 (-ν))]
      exact mul_le_mul_of_nonneg_right
        (one_sub_rpow_le_const κ (div_nonneg hg0.le hm0.le) hgm_half)
        (Real.rpow_nonneg hg0.le (-ν))
    · dsimp only [F, bound]
      rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg hg0.le (-ν))
  have h_lim : ∀ᵐ g ∂μ, Tendsto (fun m : ℝ ↦ F m g) atTop (𝓝 (g ^ (-ν))) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun g (hg : a < g) ↦ ?_
    have h1 : Tendsto (fun m : ℝ ↦ (1 - g / m) ^ (-κ) * g ^ (-ν)) atTop (𝓝 (g ^ (-ν))) := by
      have hsub : Tendsto (fun m : ℝ ↦ 1 - g / m) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at hsub
      have hrpow := (Real.continuousAt_rpow_const 1 (-κ) (Or.inl one_ne_zero)).tendsto.comp hsub
      rw [Real.one_rpow] at hrpow
      simpa only [Function.comp_apply, one_mul] using hrpow.mul_const (g ^ (-ν))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * g)] with m hm
    dsimp only [F]
    rw [Set.indicator_of_mem (show g ∈ Set.Ioc a (m / 2) from ⟨hg, by linarith⟩)]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound ((integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul C) h_lim
  have hint_eq : ∫ g, g ^ (-ν) ∂μ = a ^ (1 - ν) / (ν - 1) := by
    dsimp only [μ]
    rw [integral_Ioi_rpow_of_lt (by linarith) ha, show -ν + 1 = 1 - ν by ring]
    field_simp [show 1 - ν ≠ 0 by linarith]; ring
  rw [hint_eq] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * a)] with m hm
  have hm0 : 0 < m := by linarith
  have ham : a ≤ m / 2 := by linarith
  dsimp only [μ, F]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioi, max_eq_left le_rfl, ← intervalIntegral.integral_of_le ham,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun g hg ↦ ?_
  rw [Set.uIcc_of_le ham] at hg
  have hsub_pos : 0 < 1 - g / m := by
    have : g / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm0 zero_lt_two]; linarith [hg.2]
    linarith
  have hmg : m - g = m * (1 - g / m) := by field_simp [hm0.ne']
  rw [hmg, Real.mul_rpow hm0.le hsub_pos.le]
  have hcancel : m ^ κ * m ^ (-κ) = 1 := by
    rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero]
  calc
    (1 - g / m) ^ (-κ) * g ^ (-ν)
        = (m ^ κ * m ^ (-κ)) * ((1 - g / m) ^ (-κ) * g ^ (-ν)) := by rw [hcancel, one_mul]
    _ = m ^ κ * (m ^ (-κ) * (1 - g / m) ^ (-κ) * g ^ (-ν)) := by ring

/-- **Left leading limit of the Pareto convolution integral**: for any $\kappa \in \mathbb{R}$
and $\nu > 1$, $m^\kappa \int_1^{m/2} (m - g)^{-\kappa} g^{-\nu} \, dg \to \frac{1}{\nu - 1}$
as $m \to +\infty$. -/
theorem tendsto_rpow_mul_paretoConvIntegral_left {κ ν : ℝ} (hν : 1 < ν) :
    Tendsto (fun m : ℝ ↦ m ^ κ * ∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-ν))
      atTop (𝓝 (1 / (ν - 1))) := by
  simpa using tendsto_rpow_mul_integral_Icc_half (a := 1) (κ := κ) zero_lt_one hν

private lemma integral_right_half_eq_refl (η m κ ν : ℝ) :
    (∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)) =
      ∫ u in η..(m / 2), (m - u) ^ (-ν) * u ^ (-κ) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (a := η) (b := m / 2) (fun u : ℝ ↦ (m - u) ^ (-κ) * u ^ (-ν)) m
  rw [show m - m / 2 = m / 2 by ring] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel, mul_comm]

/-- **Right leading limit of the Pareto convolution integral**: for any $\eta > 0$, $\kappa > 1$,
and $\nu \in \mathbb{R}$, $m^\nu \int_{m/2}^{m - \eta} (m - g)^{-\kappa} g^{-\nu} \, dg \to
\frac{\eta^{1 - \kappa}}{\kappa - 1}$ as $m \to +\infty$. -/
theorem tendsto_rpow_mul_paretoConvIntegral_right {η κ ν : ℝ} (hη : 0 < η) (hκ : 1 < κ) :
    Tendsto (fun m : ℝ ↦ m ^ ν * ∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-ν))
      atTop (𝓝 (η ^ (1 - κ) / (κ - 1))) := by
  refine (tendsto_rpow_mul_integral_Icc_half (a := η) (κ := ν) (ν := κ) hη hκ).congr fun m ↦ ?_
  rw [integral_right_half_eq_refl]

/-- **Elementary upper bound on the right half-integral**: for $\eta > 0$, $\kappa > 0$, and
$\nu \in \mathbb{R}$, there exists $C \ge 0$ such that for all $m \ge 2\eta$,
$\left|\int_{m/2}^{m - \eta} (m - g)^{-\kappa} g^{-\nu} \, dg\right| \le C m^{-\nu}
\left(1 + \log\frac{m}{2\eta} + \left(\frac{m}{2}\right)^{1 - \kappa}\right)$. -/
theorem exists_bound_paretoConvIntegral_right {η κ ν : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃ C ≥ 0, ∀ m : ℝ, 2 * η ≤ m →
      |∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)| ≤
        C * m ^ (-ν) * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ)) := by
  let C₀ : ℝ := 1 + (1 / 2 : ℝ) ^ (-ν)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (-ν) := Real.rpow_nonneg (by norm_num) (-ν)
    dsimp only [C₀]; linarith
  have hinner_bound : ∃ C₁ ≥ 0, ∀ m : ℝ, 2 * η ≤ m →
      ∫ u in η..(m / 2), u ^ (-κ) ≤ C₁ * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ)) := by
    rcases lt_trichotomy κ 1 with hκ1 | rfl | hκ1
    · refine ⟨1 / (1 - κ), by positivity, fun m hm ↦ ?_⟩
      have hm0 : 0 < m := by linarith
      have hzero : (0 : ℝ) ∉ Set.uIcc η (m / 2) := Set.notMem_uIcc_of_lt hη (by linarith)
      have hint_eval : ∫ u in η..(m / 2), u ^ (-κ) =
          (1 / (1 - κ)) * ((m / 2) ^ (1 - κ) - η ^ (1 - κ)) := by
        rw [integral_rpow (Or.inr ⟨by intro h; linarith, hzero⟩), show -κ + 1 = 1 - κ by ring]; ring
      rw [hint_eval]
      have hlog : 0 ≤ Real.log (m / (2 * η)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr hm)
      have hη_nonneg : 0 ≤ η ^ (1 - κ) := Real.rpow_nonneg hη.le (1 - κ)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine ⟨1, zero_le_one, fun m hm ↦ ?_⟩
      have hm0 : 0 < m := by linarith
      have hint_eval : ∫ u in η..(m / 2), u ^ (-(1 : ℝ)) = Real.log (m / (2 * η)) := by
        have hc : (∫ u in η..(m / 2), u ^ (-(1 : ℝ))) = ∫ u in η..(m / 2), u⁻¹ :=
          intervalIntegral.integral_congr fun u _ ↦ Real.rpow_neg_one u
        rw [hc, integral_inv_of_pos hη (by linarith)]; congr 1; field_simp [hη.ne']
      rw [hint_eval, one_mul, sub_self, Real.rpow_zero]; linarith
    · refine ⟨η ^ (1 - κ) / (κ - 1),
        div_nonneg (Real.rpow_nonneg hη.le _) (by linarith), fun m hm ↦ ?_⟩
      have hm0 : 0 < m := by linarith
      have hzero : (0 : ℝ) ∉ Set.uIcc η (m / 2) := Set.notMem_uIcc_of_lt hη (by linarith)
      have hint_eval : ∫ u in η..(m / 2), u ^ (-κ) =
          (η ^ (1 - κ) - (m / 2) ^ (1 - κ)) / (κ - 1) := by
        rw [integral_rpow (Or.inr ⟨by intro h; linarith, hzero⟩), show -κ + 1 = 1 - κ by ring]
        field_simp [show 1 - κ ≠ 0 by linarith]; ring
      have hlog : 0 ≤ Real.log (m / (2 * η)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr hm)
      have hrp : 0 ≤ (m / 2) ^ (1 - κ) := Real.rpow_nonneg (by positivity) _
      have h1 : ∫ u in η..(m / 2), u ^ (-κ) ≤ η ^ (1 - κ) / (κ - 1) := by
        rw [hint_eval]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : 0 ≤ η ^ (1 - κ) / (κ - 1) := div_nonneg (Real.rpow_nonneg hη.le _) (by linarith)
      nlinarith
  obtain ⟨C₁, hC₁, hinner⟩ := hinner_bound
  refine ⟨C₀ * C₁, mul_nonneg hC₀_pos.le hC₁, fun m hm ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have hηm : η ≤ m / 2 := by linarith
  rw [integral_right_half_eq_refl, ← Real.norm_eq_abs]
  have hint : IntervalIntegrable (fun u : ℝ ↦ C₀ * m ^ (-ν) * u ^ (-κ)) volume η (m / 2) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
      (by rw [Set.uIcc_of_le hηm] at hu; exact (lt_of_lt_of_le hη hu.1).ne'))).intervalIntegrable
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hηm
    (f := fun u : ℝ ↦ (m - u) ^ (-ν) * u ^ (-κ))
    (g := fun u : ℝ ↦ C₀ * m ^ (-ν) * u ^ (-κ)) ?_ hint
  · rw [intervalIntegral.integral_const_mul] at hnorm
    calc
      ‖∫ u in η..(m / 2), (m - u) ^ (-ν) * u ^ (-κ)‖
          ≤ C₀ * m ^ (-ν) * ∫ u in η..(m / 2), u ^ (-κ) := hnorm
      _ ≤ C₀ * m ^ (-ν) * (C₁ * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ))) :=
            mul_le_mul_of_nonneg_left (hinner m hm)
              (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hm0.le (-ν)))
      _ = C₀ * C₁ * m ^ (-ν) * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ)) := by ring
  · filter_upwards with u hu
    have hu0 : 0 < u := lt_of_lt_of_le hη hu.1.le
    have hmu_pos : 0 < m - u := by linarith [hu.2]
    have hum_half : u / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm0 zero_lt_two]; linarith [hu.2]
    have hmu : m - u = m * (1 - u / m) := by field_simp [hm0.ne']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hmu_pos (-ν)),
      abs_of_pos (Real.rpow_pos_of_pos hu0 (-κ)), hmu,
      Real.mul_rpow hm0.le (by linarith)]
    calc
      m ^ (-ν) * (1 - u / m) ^ (-ν) * u ^ (-κ)
          = m ^ (-ν) * ((1 - u / m) ^ (-ν) * u ^ (-κ)) := by ring
      _ ≤ m ^ (-ν) * (C₀ * u ^ (-κ)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (one_sub_rpow_le_const ν (div_nonneg hu0.le hm0.le) hum_half)
              (Real.rpow_nonneg hu0.le (-κ)))
            (Real.rpow_nonneg hm0.le (-ν))
      _ = C₀ * m ^ (-ν) * u ^ (-κ) := by ring

private lemma one_sub_rpow_order1_taylor_bound (κ : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |(1 - t) ^ (-κ) - (1 + κ * t)| ≤ C * t ^ 2 := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
  have hcont : ContDiffOn ℝ 2 (fun u : ℝ ↦ (1 - u) ^ (-κ)) (Set.Icc (0 : ℝ) (1 / 2)) :=
    ContDiffOn.rpow_const_of_ne (contDiffOn_const.sub contDiffOn_id) fun t ht ↦ by linarith [ht.2]
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound hcont
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have h1 := hC t ht
  have hd0 :
      iteratedDerivWithin 0 (fun u : ℝ ↦ (1 - u) ^ (-κ)) (Set.Icc (0 : ℝ) (1 / 2)) 0 = 1 := by
    simp
  have hd1 :
      iteratedDerivWithin 1 (fun u : ℝ ↦ (1 - u) ^ (-κ)) (Set.Icc (0 : ℝ) (1 / 2)) 0 = κ := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    have hderiv : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-κ)) κ 0 := by
      have hsub : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      convert hsub.rpow_const (p := -κ) (Or.inl (by norm_num)) using 1; simp
    exact hderiv.hasDerivWithinAt.derivWithin (hs 0 (by simp))
  have htaylor :
      taylorWithinEval (fun u : ℝ ↦ (1 - u) ^ (-κ)) 1 (Set.Icc (0 : ℝ) (1 / 2)) 0 t =
        1 + κ * t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_zero, one_mul,
      smul_eq_mul, mul_one, Nat.factorial_one, pow_one]; ring
  rw [htaylor, Real.norm_eq_abs, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg t))

private lemma integral_one_to_half_rpow {m p : ℝ} (hm : 2 ≤ m) (hp : p < -1) :
    ∫ g in (1 : ℝ)..(m / 2), g ^ p =
      1 / (-p - 1) - (2 ^ (-p - 1) / (-p - 1)) * m ^ (p + 1) := by
  have hm0 : 0 < m := by linarith
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (m / 2) := Set.notMem_uIcc_of_lt zero_lt_one (by linarith)
  rw [integral_rpow (Or.inr ⟨by intro h; linarith, hzero⟩), Real.one_rpow,
    Real.div_rpow hm0.le zero_le_two, show p + 1 = -(-p - 1) by ring, Real.rpow_neg zero_le_two]
  field_simp [show -(-p - 1) ≠ 0 by linarith]; ring

/-- **Two-term Taylor asymptotic expansion of the left half-integral**: for any
$\kappa \in \mathbb{R}$ and $\nu > 3$,
$\int_1^{m/2} (m - g)^{-\kappa} g^{-\nu} \, dg - \left(\frac{m^{-\kappa}}{\nu - 1} +
\frac{\kappa m^{-\kappa - 1}}{\nu - 2}\right) = O(m^{-\kappa - 2})$ as $m \to +\infty$. -/
theorem paretoConvIntegral_left_asymptotic (κ : ℝ) {ν : ℝ} (hν : 3 < ν) :
    (fun m : ℝ ↦ (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-ν)) -
      (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2)))
      =O[atTop] (fun m : ℝ ↦ m ^ (-κ - 2)) := by
  obtain ⟨C, hC0, hC⟩ := one_sub_rpow_order1_taylor_bound κ
  have hν₁ : 0 < ν - 1 := by linarith
  have hν₂ : 0 < ν - 2 := by linarith
  have hν₃ : 0 < ν - 3 := by linarith
  let K : ℝ := 2 ^ (ν - 1) / (ν - 1) + |κ| * 2 ^ (ν - 2) / (ν - 2) + C / (ν - 3)
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with m hm
  have hm0 : 0 < m := by linarith
  have hm_half : 1 ≤ m / 2 := by linarith
  have hpos_on : ∀ g ∈ Set.uIcc (1 : ℝ) (m / 2), 0 < g := by
    intro g hg; rw [Set.uIcc_of_le hm_half] at hg; linarith [hg.1]
  have hsub_pos_on : ∀ g ∈ Set.uIcc (1 : ℝ) (m / 2), 0 < 1 - g / m := by
    intro g hg; rw [Set.uIcc_of_le hm_half] at hg
    have : g / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm0 zero_lt_two]; linarith [hg.2]
    linarith
  let R : ℝ → ℝ := fun g ↦ (1 - g / m) ^ (-κ) - (1 + κ * (g / m))
  have hint1 : IntervalIntegrable (fun g : ℝ ↦ m ^ (-κ) * g ^ (-ν)) volume 1 (m / 2) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun g hg ↦ Or.inl (hpos_on g hg).ne')).intervalIntegrable
  have hint2 : IntervalIntegrable (fun g : ℝ ↦ κ * m ^ (-κ - 1) * g ^ (1 - ν)) volume 1 (m / 2) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun g hg ↦ Or.inl (hpos_on g hg).ne')).intervalIntegrable
  have hintR : IntervalIntegrable (fun g : ℝ ↦ m ^ (-κ) * R g * g ^ (-ν)) volume 1 (m / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hRcont : ContinuousOn R (Set.uIcc (1 : ℝ) (m / 2)) :=
      (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id.div_const m))
        fun g hg ↦ Or.inl (hsub_pos_on g hg).ne').sub
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.div_const m)))
    exact (continuousOn_const.mul hRcont).mul
      (ContinuousOn.rpow_const continuousOn_id fun g hg ↦ Or.inl (hpos_on g hg).ne')
  have heq :
      (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-ν)) =
        (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * g ^ (-ν)) +
          (∫ g in (1 : ℝ)..(m / 2), κ * m ^ (-κ - 1) * g ^ (1 - ν)) +
          (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν)) := by
    rw [← intervalIntegral.integral_add hint1 hint2,
      ← intervalIntegral.integral_add (hint1.add hint2) hintR]
    refine intervalIntegral.integral_congr fun g hg ↦ ?_
    have hg0 : 0 < g := hpos_on g hg
    have hmg : m - g = m * (1 - g / m) := by field_simp [hm0.ne']
    have hpow_m : m ^ (-κ) * (g / m) = m ^ (-κ - 1) * g := by
      rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_neg_one, div_eq_mul_inv]; ring
    have hpow_g : g * g ^ (-ν) = g ^ (1 - ν) := by
      nth_rw 1 [← Real.rpow_one g]; rw [← Real.rpow_add hg0, sub_eq_add_neg]
    dsimp only [R]; rw [hmg, Real.mul_rpow hm0.le (hsub_pos_on g hg).le]
    calc
      m ^ (-κ) * (1 - g / m) ^ (-κ) * g ^ (-ν)
          = m ^ (-κ) * g ^ (-ν) + κ * (m ^ (-κ) * (g / m)) * g ^ (-ν) +
              m ^ (-κ) * ((1 - g / m) ^ (-κ) - (1 + κ * (g / m))) * g ^ (-ν) := by ring
      _ = m ^ (-κ) * g ^ (-ν) + κ * m ^ (-κ - 1) * g ^ (1 - ν) +
              m ^ (-κ) * ((1 - g / m) ^ (-κ) - (1 + κ * (g / m))) * g ^ (-ν) := by
            rw [hpow_m, mul_assoc κ, mul_assoc (m ^ (-κ - 1)), hpow_g]; ring
  have hi1 : (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * g ^ (-ν)) =
      m ^ (-κ) / (ν - 1) - (2 ^ (ν - 1) / (ν - 1)) * m ^ (1 - κ - ν) := by
    rw [intervalIntegral.integral_const_mul, integral_one_to_half_rpow hm (by linarith),
      show -(-ν) - 1 = ν - 1 by ring, mul_sub, ← mul_assoc,
      mul_comm (m ^ (-κ)) (2 ^ (ν - 1) / (ν - 1)), mul_assoc, ← Real.rpow_add hm0,
      show -κ + (-ν + 1) = 1 - κ - ν by ring, div_eq_mul_inv]; ring
  have hi2 : (∫ g in (1 : ℝ)..(m / 2), κ * m ^ (-κ - 1) * g ^ (1 - ν)) =
      κ * m ^ (-κ - 1) / (ν - 2) - (κ * 2 ^ (ν - 2) / (ν - 2)) * m ^ (1 - κ - ν) := by
    have hpow : m ^ (-κ - 1) * m ^ (1 - ν + 1) = m ^ (1 - κ - ν) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    rw [intervalIntegral.integral_const_mul, integral_one_to_half_rpow hm (by linarith),
      show -(1 - ν) - 1 = ν - 2 by ring]
    linear_combination -(κ * 2 ^ (ν - 2) / (ν - 2)) * hpow
  have hint_ub : IntervalIntegrable (fun g : ℝ ↦ (C * m ^ (-κ - 2)) * g ^ (2 - ν))
      volume 1 (m / 2) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun g hg ↦ Or.inl (hpos_on g hg).ne')).intervalIntegrable
  have hrem_le : |∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν)| ≤
      (C / (ν - 3)) * m ^ (-κ - 2) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hm_half
      (f := fun g : ℝ ↦ m ^ (-κ) * R g * g ^ (-ν))
      (g := fun g : ℝ ↦ (C * m ^ (-κ - 2)) * g ^ (2 - ν)) ?_ hint_ub
    · rw [intervalIntegral.integral_const_mul, integral_one_to_half_rpow hm (by linarith),
        show -(2 - ν) - 1 = ν - 3 by ring, Real.norm_eq_abs] at hnorm
      have hpos_m : 0 ≤ C * m ^ (-κ - 2) := mul_nonneg hC0 (Real.rpow_nonneg hm0.le _)
      have hsub_le : 1 / (ν - 3) - (2 ^ (ν - 3) / (ν - 3)) * m ^ (2 - ν + 1) ≤ 1 / (ν - 3) := by
        have : 0 ≤ (2 ^ (ν - 3) / (ν - 3)) * m ^ (2 - ν + 1) := by positivity
        linarith
      calc
        |∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν)|
            ≤ (C * m ^ (-κ - 2)) *
                (1 / (ν - 3) - (2 ^ (ν - 3) / (ν - 3)) * m ^ (2 - ν + 1)) := hnorm
        _ ≤ (C * m ^ (-κ - 2)) * (1 / (ν - 3)) := mul_le_mul_of_nonneg_left hsub_le hpos_m
        _ = (C / (ν - 3)) * m ^ (-κ - 2) := by ring
    · filter_upwards with g hg
      have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg.1.le
      have hgm_mem : g / m ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨div_nonneg hg0.le hm0.le, (div_le_div_iff₀ hm0 zero_lt_two).mpr (by linarith [hg.2])⟩
      have hpow_m : m ^ (-κ) * (g / m) ^ 2 = m ^ (-κ - 2) * g ^ (2 : ℝ) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_neg_one (m ^ 2), ← Real.rpow_natCast m,
          ← Real.rpow_mul hm0.le, ← Real.rpow_natCast g, ← mul_assoc,
          mul_right_comm (m ^ (-κ)), ← Real.rpow_add hm0]
        congr 2; ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hm0 (-κ)), abs_of_pos (Real.rpow_pos_of_pos hg0 (-ν))]
      calc
        m ^ (-κ) * |R g| * g ^ (-ν)
            ≤ m ^ (-κ) * (C * (g / m) ^ 2) * g ^ (-ν) := by gcongr; exact hC (g / m) hgm_mem
        _ = C * (m ^ (-κ) * (g / m) ^ 2) * g ^ (-ν) := by ring
        _ = C * m ^ (-κ - 2) * (g ^ (2 : ℝ) * g ^ (-ν)) := by rw [hpow_m]; ring
        _ = (C * m ^ (-κ - 2)) * g ^ (2 - ν) := by rw [← Real.rpow_add hg0, ← sub_eq_add_neg]
  have hm_cross : m ^ (1 - κ - ν) ≤ m ^ (-κ - 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hm0 (-κ - 2)), heq, hi1, hi2]
  have hsplit :
      m ^ (-κ) / (ν - 1) - (2 ^ (ν - 1) / (ν - 1)) * m ^ (1 - κ - ν) +
          (κ * m ^ (-κ - 1) / (ν - 2) - (κ * 2 ^ (ν - 2) / (ν - 2)) * m ^ (1 - κ - ν)) +
          (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν)) -
          (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2)) =
        -((2 ^ (ν - 1) / (ν - 1) + κ * 2 ^ (ν - 2) / (ν - 2)) * m ^ (1 - κ - ν)) +
          (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν)) := by ring
  rw [hsplit]
  have habs_coeff :
      |2 ^ (ν - 1) / (ν - 1) + κ * 2 ^ (ν - 2) / (ν - 2)| ≤
        2 ^ (ν - 1) / (ν - 1) + |κ| * 2 ^ (ν - 2) / (ν - 2) := by
    calc
      |2 ^ (ν - 1) / (ν - 1) + κ * 2 ^ (ν - 2) / (ν - 2)|
          ≤ |2 ^ (ν - 1) / (ν - 1)| + |κ * 2 ^ (ν - 2) / (ν - 2)| := abs_add_le _ _
      _ = 2 ^ (ν - 1) / (ν - 1) + |κ| * 2 ^ (ν - 2) / (ν - 2) := by
            rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) hν₁),
              abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _), abs_of_pos hν₂]
  calc
    |-((2 ^ (ν - 1) / (ν - 1) + κ * 2 ^ (ν - 2) / (ν - 2)) * m ^ (1 - κ - ν)) +
        (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν))|
        ≤ |2 ^ (ν - 1) / (ν - 1) + κ * 2 ^ (ν - 2) / (ν - 2)| * m ^ (1 - κ - ν) +
            |∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν)| := by
          simpa [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm0 _)] using
            abs_add_le (-((2 ^ (ν - 1) / (ν - 1) + κ * 2 ^ (ν - 2) / (ν - 2)) * m ^ (1 - κ - ν)))
              (∫ g in (1 : ℝ)..(m / 2), m ^ (-κ) * R g * g ^ (-ν))
    _ ≤ (2 ^ (ν - 1) / (ν - 1) + |κ| * 2 ^ (ν - 2) / (ν - 2)) * m ^ (-κ - 2) +
            (C / (ν - 3)) * m ^ (-κ - 2) := by
          have h1 : 0 ≤ 2 ^ (ν - 1) / (ν - 1) + |κ| * 2 ^ (ν - 2) / (ν - 2) := by positivity
          have h2 : 0 ≤ m ^ (1 - κ - ν) := Real.rpow_nonneg hm0.le _
          nlinarith
    _ = K * m ^ (-κ - 2) := by dsimp only [K]; ring

/-- Splitting `paretoConvIntegral η m κ ν` at the midpoint $m / 2$ for $m \ge \max(2, 2\eta)$. -/
theorem paretoConvIntegral_split_half {η m κ ν : ℝ} (hη : 0 < η) (hm₁ : 2 ≤ m) (hm₂ : 2 * η ≤ m) :
    paretoConvIntegral η m κ ν =
      (∫ g in (1 : ℝ)..(m / 2), (m - g) ^ (-κ) * g ^ (-ν)) +
        (∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)) := by
  have h1 : 1 ≤ m / 2 := by linarith
  have h2 : m / 2 ≤ m - η := by linarith
  have hcont : ContinuousOn (fun g : ℝ ↦ (m - g) ^ (-κ) * g ^ (-ν)) (Set.Icc 1 (m - η)) := by
    refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun g hg ↦ Or.inl ?_).mul
      (ContinuousOn.rpow_const continuousOn_id fun g hg ↦ Or.inl ?_)
    · simp only [Pi.sub_apply, id_eq]; linarith [hg.2, hη]
    · linarith [hg.1]
  rw [paretoConvIntegral_def, intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Set.Icc_subset_Icc_right h2)).intervalIntegrable_of_Icc h1)
    ((hcont.mono (Set.Icc_subset_Icc_left h1)).intervalIntegrable_of_Icc h2)]

private lemma tendsto_rpow_mul_of_tendsto_rpow_mul {f : ℝ → ℝ} {p q L : ℝ} (hpq : p < q)
    (hf : Tendsto (fun m : ℝ ↦ m ^ q * f m) atTop (𝓝 L)) :
    Tendsto (fun m : ℝ ↦ m ^ p * f m) atTop (𝓝 0) := by
  have hmul := (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul hf
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [← mul_assoc, ← Real.rpow_add hm, neg_sub, sub_add_cancel]

private lemma tendsto_rpow_sub_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun m : ℝ ↦ m ^ (a - b)) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m _
  rw [neg_sub]

/-- Leading asymptotic $m^\kappa I(m, \kappa, \nu) \to \frac{1}{\nu - 1}$ when $0 < \kappa < \nu$
and $\nu > 1$. -/
theorem tendsto_rpow_mul_paretoConvIntegral_of_lt {η κ ν : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (hν : 1 < ν) (hκν : κ < ν) :
    Tendsto (fun m : ℝ ↦ m ^ κ * paretoConvIntegral η m κ ν) atTop (𝓝 (1 / (ν - 1))) := by
  have hL := tendsto_rpow_mul_paretoConvIntegral_left (κ := κ) hν
  obtain ⟨C, _, hC⟩ := exists_bound_paretoConvIntegral_right (η := η) (κ := κ) (ν := ν) hη hκ
  have hR_bound : ∀ᶠ m : ℝ in atTop,
      ‖m ^ κ * ∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)‖ ≤
        C * (m ^ (κ - ν) + m ^ (κ - ν) * Real.log (m / (2 * η)) +
          2 ^ (κ - 1) * m ^ (1 - ν)) := by
    filter_upwards [eventually_ge_atTop (max 2 (2 * η))] with m hm
    have hm₂ : 2 * η ≤ m := (le_max_right _ _).trans hm
    have hm0 : 0 < m := by linarith [(le_max_left 2 (2 * η)).trans hm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm0 κ)]
    have hpow1 : m ^ κ * m ^ (-ν) = m ^ (κ - ν) := by rw [← Real.rpow_add hm0, sub_eq_add_neg]
    have hpow2 : m ^ (κ - ν) * (m / 2) ^ (1 - κ) = 2 ^ (κ - 1) * m ^ (1 - ν) := by
      have h2 : (2 : ℝ) ^ (1 - κ) = (2 ^ (κ - 1))⁻¹ := by
        rw [← Real.rpow_neg zero_le_two, neg_sub]
      rw [Real.div_rpow hm0.le zero_le_two, h2, div_inv_eq_mul, ← mul_assoc,
        ← Real.rpow_add hm0, show κ - ν + (1 - κ) = 1 - ν by ring, mul_comm]
    have hrhs : m ^ κ * (C * m ^ (-ν) * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ))) =
        C * (m ^ (κ - ν) + m ^ (κ - ν) * Real.log (m / (2 * η)) + 2 ^ (κ - 1) * m ^ (1 - ν)) := by
      calc
        m ^ κ * (C * m ^ (-ν) * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ)))
            = C * (m ^ κ * m ^ (-ν)) * (1 + Real.log (m / (2 * η)) + (m / 2) ^ (1 - κ)) := by ring
        _ = C * (m ^ (κ - ν) + m ^ (κ - ν) * Real.log (m / (2 * η)) +
              m ^ (κ - ν) * (m / 2) ^ (1 - κ)) := by rw [hpow1]; ring
        _ = _ := by rw [hpow2]
    exact (mul_le_mul_of_nonneg_left (hC m hm₂) (Real.rpow_nonneg hm0.le κ)).trans_eq hrhs
  have ht1 : Tendsto (fun m : ℝ ↦ m ^ (κ - ν)) atTop (𝓝 0) := tendsto_rpow_sub_zero hκν
  have ht2 : Tendsto (fun m : ℝ ↦ m ^ (κ - ν) * Real.log (m / (2 * η))) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun m : ℝ ↦ m ^ (κ - ν) * Real.log m) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_atTop (sub_pos.mpr hκν)).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      rw [div_eq_mul_inv, ← Real.rpow_neg hm.le, neg_sub, mul_comm]
    have hsub_lim : Tendsto (fun m : ℝ ↦ m ^ (κ - ν) * Real.log m - m ^ (κ - ν) * Real.log (2 * η))
        atTop (𝓝 (0 - 0)) :=
      hlog_div.sub (by simpa using ht1.mul_const (Real.log (2 * η)))
    rw [sub_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [Real.log_div hm.ne' (by positivity), mul_sub]
  have ht3 : Tendsto (fun m : ℝ ↦ 2 ^ (κ - 1) * m ^ (1 - ν)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_sub_zero hν).const_mul (2 ^ (κ - 1))
  have hR_zero : Tendsto (fun m : ℝ ↦ m ^ κ * ∫ g in (m / 2)..(m - η), (m - g) ^ (-κ) * g ^ (-ν))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hR_bound ?_
    simpa using ((ht1.add ht2).add ht3).const_mul C
  have hsum := hL.add hR_zero; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * η))] with m hm
  rw [paretoConvIntegral_split_half hη ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm),
    mul_add]

/-- Leading asymptotic $m^\nu I(m, \kappa, \nu) \to \frac{\eta^{1 - \kappa}}{\kappa - 1}$ when
$1 < \nu < \kappa$. -/
theorem tendsto_rpow_mul_paretoConvIntegral_of_gt {η κ ν : ℝ}
    (hη : 0 < η) (hκ : 1 < κ) (hν : 1 < ν) (hνκ : ν < κ) :
    Tendsto (fun m : ℝ ↦ m ^ ν * paretoConvIntegral η m κ ν)
      atTop (𝓝 (η ^ (1 - κ) / (κ - 1))) := by
  have hL := tendsto_rpow_mul_of_tendsto_rpow_mul hνκ
    (tendsto_rpow_mul_paretoConvIntegral_left (κ := κ) hν)
  have hsum := hL.add (tendsto_rpow_mul_paretoConvIntegral_right (η := η) (κ := κ) (ν := ν) hη hκ)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * η))] with m hm
  rw [paretoConvIntegral_split_half hη ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm),
    mul_add]

/-- Vanishing limit $m^p I(m, \kappa, \nu) \to 0$ when $0 < \kappa$, $1 < \nu$, $p < \kappa$,
and $p < \nu$. -/
theorem tendsto_rpow_mul_paretoConvIntegral_zero {η κ ν p : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (hν : 1 < ν) (hpκ : p < κ) (hpν : p < ν) :
    Tendsto (fun m : ℝ ↦ m ^ p * paretoConvIntegral η m κ ν) atTop (𝓝 0) := by
  rcases lt_trichotomy κ ν with hlt | rfl | hgt
  · exact tendsto_rpow_mul_of_tendsto_rpow_mul hpκ
      (tendsto_rpow_mul_paretoConvIntegral_of_lt hη hκ hν hlt)
  · refine tendsto_rpow_mul_of_tendsto_rpow_mul hpκ
      (L := 1 / (κ - 1) + η ^ (1 - κ) / (κ - 1)) ?_
    refine ((tendsto_rpow_mul_paretoConvIntegral_left (κ := κ) hν).add
      (tendsto_rpow_mul_paretoConvIntegral_right (η := η) (κ := κ) (ν := κ) hη hν)).congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 * η))] with m hm
    rw [paretoConvIntegral_split_half hη ((le_max_left _ _).trans hm)
      ((le_max_right _ _).trans hm), mul_add]
  · exact tendsto_rpow_mul_of_tendsto_rpow_mul hpν
      (tendsto_rpow_mul_paretoConvIntegral_of_gt hη (by linarith) hν hgt)

end ConvolutionHelpers

/-! ### 3. Exact Tail Moments (Lemma 31) and General Moment Asymptotics (Lemma 32) -/

section MomentsAndAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β γ : ℝ}

/-- **Upper-tail power-product moment formula**: for $G \sim \mathrm{Pareto}(1, \gamma - 1)$
and independent $\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ with $\eta > 0$, $\beta > 3$,
$\gamma > 3$, $m \ge 1 + \eta$, $b < \beta - 1$, and $c < \gamma - 1$,
$$\int_{G + \xi \ge m} G^c \xi^b \, d\mathbb{P} =
(\gamma - 1)\frac{\beta - 1}{\beta - 1 - b}\eta^{\beta - 1} I(m, \beta - 1 - b, \gamma - c) +
\frac{\gamma - 1}{\gamma - 1 - c}\frac{\beta - 1}{\beta - 1 - b}\eta^b
(m - \eta)^{1 + c - \gamma}.$$ -/
theorem powerPower_tail_rpow_moment {m b c : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hb : b < β - 1) (hc : c < γ - 1)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    ∫ ω in {ω | m ≤ G ω + ξ ω}, G ω ^ c * ξ ω ^ b ∂P =
      (γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) *
          paretoConvIntegral η m (β - 1 - b) (γ - c) +
        ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) *
          η ^ b * (m - η) ^ (1 + c - γ) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hIndep_pow : IndepFun ((fun x : ℝ ↦ x ^ c) ∘ G) ((fun x : ℝ ↦ x ^ b) ∘ ξ) P :=
    ProbabilityTheory.IndepFun.comp hIndep (measurable_id.pow_const c)
      (measurable_id.pow_const b)
  have hprod_int : Integrable (fun ω ↦ G ω ^ c * ξ ω ^ b) P :=
    ProbabilityTheory.IndepFun.integrable_mul hIndep_pow
      (integrable_rpow_of_pareto_law zero_lt_one (by linarith) hc hG)
      (integrable_rpow_of_pareto_law hη (by linarith) hb hξ)
  rw [setIntegral_topQuantile_prod (f := fun z : ℝ × ℝ ↦ z.1 ^ c * z.2 ^ b)
    hIndep hG hξ (measurable_paretoPDFReal 1 (γ - 1)) (measurable_paretoPDFReal η (β - 1))
    (paretoPDFReal_nonneg zero_le_one (by linarith)) (paretoPDFReal_nonneg hη.le (by linarith))
    ((measurable_fst.pow_const c).mul (measurable_snd.pow_const b)).aestronglyMeasurable hprod_int]
  let F : ℝ → ℝ := fun g ↦
    (∫ x in Set.Ici (m - g), (g ^ c * x ^ b) * paretoPDFReal η (β - 1) x) *
      paretoPDFReal 1 (γ - 1) g
  let F₁ : ℝ → ℝ := fun g ↦
    (γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) *
      ((m - g) ^ (-(β - 1 - b)) * g ^ (-(γ - c)))
  let F₂ : ℝ → ℝ := fun g ↦ ((γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ b) * g ^ (c - γ)
  have h1_le : 1 ≤ m - η := by linarith
  have hmη_pos : 0 < m - η := by linarith
  have hF_on_Icc : ∀ g ∈ Set.Icc (1 : ℝ) (m - η), F g = F₁ g := by
    intro g hg
    have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg.1
    have hinner : (∫ x in Set.Ici (m - g), (g ^ c * x ^ b) * paretoPDFReal η (β - 1) x) =
        g ^ c * (((β - 1) / (β - 1 - b)) * η ^ (β - 1) * (m - g) ^ (b + 1 - β)) := by
      have hmul : (fun x : ℝ ↦ (g ^ c * x ^ b) * paretoPDFReal η (β - 1) x) =
          fun x : ℝ ↦ g ^ c * (x ^ b * paretoPDFReal η (β - 1) x) := by ext x; ring
      rw [hmul, integral_const_mul,
        pareto_tail_rpow_integral hη (by linarith) hb (by linarith [hg.2])]
    have hpdf : paretoPDFReal 1 (γ - 1) g = (γ - 1) * g ^ (-γ) := by
      rw [paretoPDFReal, ite_eq_left hg.1, Real.one_rpow, mul_one, show -(γ - 1 + 1) = -γ by ring]
    dsimp only [F, F₁]
    rw [hinner, hpdf, show (m - g) ^ (b + 1 - β) = (m - g) ^ (-(β - 1 - b)) by congr 1; ring]
    calc
      g ^ c * (((β - 1) / (β - 1 - b)) * η ^ (β - 1) * (m - g) ^ (-(β - 1 - b))) *
          ((γ - 1) * g ^ (-γ))
          = (γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) *
              ((m - g) ^ (-(β - 1 - b)) * (g ^ c * g ^ (-γ))) := by ring
      _ = _ := by rw [← Real.rpow_add hg0]; congr 3; ring
  have hF_on_Ioi : ∀ g ∈ Set.Ioi (m - η), F g = F₂ g := by
    intro g hg
    have hg_gt : m - η < g := hg
    have hg1 : 1 ≤ g := h1_le.trans hg_gt.le
    have hg0 : 0 < g := lt_of_lt_of_le zero_lt_one hg1
    have hrestrict : (∫ x in Set.Ici (m - g), x ^ b * paretoPDFReal η (β - 1) x) =
        ∫ x in Set.Ici η, x ^ b * paretoPDFReal η (β - 1) x := by
      have hfun : (Set.Ici (m - g)).indicator (fun x : ℝ ↦ x ^ b * paretoPDFReal η (β - 1) x) =
          (Set.Ici η).indicator (fun x : ℝ ↦ x ^ b * paretoPDFReal η (β - 1) x) := by
        ext x; by_cases hxη : η ≤ x
        · have hmg : x ∈ Set.Ici (m - g) := by
            change m - g ≤ x; linarith
          rw [Set.indicator_of_mem (show x ∈ Set.Ici η from hxη), Set.indicator_of_mem hmg]
        · have hpdf0 : paretoPDFReal η (β - 1) x = 0 := by rw [paretoPDFReal, ite_eq_right hxη]
          rw [Set.indicator_of_notMem (show x ∉ Set.Ici η from hxη),
            Set.indicator_apply_eq_zero]; intro _; simp [hpdf0]
      rw [← integral_indicator measurableSet_Ici, hfun, integral_indicator measurableSet_Ici]
    have hinner : (∫ x in Set.Ici (m - g), (g ^ c * x ^ b) * paretoPDFReal η (β - 1) x) =
        g ^ c * (((β - 1) / (β - 1 - b)) * η ^ b) := by
      have hmul : (fun x : ℝ ↦ (g ^ c * x ^ b) * paretoPDFReal η (β - 1) x) =
          fun x : ℝ ↦ g ^ c * (x ^ b * paretoPDFReal η (β - 1) x) := by ext x; ring
      rw [hmul, integral_const_mul, hrestrict, pareto_tail_rpow_integral hη (by linarith) hb le_rfl]
      have hpow_η : η ^ (β - 1) * η ^ (b + 1 - β) = η ^ b := by
        rw [← Real.rpow_add hη]; congr 1; ring
      calc
        g ^ c * (((β - 1) / (β - 1 - b)) * η ^ (β - 1) * η ^ (b + 1 - β))
            = g ^ c * (((β - 1) / (β - 1 - b)) * (η ^ (β - 1) * η ^ (b + 1 - β))) := by ring
        _ = _ := by rw [hpow_η]
    have hpdf : paretoPDFReal 1 (γ - 1) g = (γ - 1) * g ^ (-γ) := by
      rw [paretoPDFReal, ite_eq_left hg1, Real.one_rpow, mul_one, show -(γ - 1 + 1) = -γ by ring]
    dsimp only [F, F₂]; rw [hinner, hpdf]
    calc
      g ^ c * (((β - 1) / (β - 1 - b)) * η ^ b) * ((γ - 1) * g ^ (-γ))
          = ((γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ b) * (g ^ c * g ^ (-γ)) := by ring
      _ = _ := by rw [← Real.rpow_add hg0, ← sub_eq_add_neg]
  have hint_F₁_Icc : IntegrableOn F₁ (Set.Icc (1 : ℝ) (m - η)) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_const.mul ((ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id)
      fun g hg ↦ Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hg.2])).mul
      (ContinuousOn.rpow_const continuousOn_id
      fun g hg ↦ Or.inl (by linarith [hg.1])))))
  have hint_F_Ioc : IntegrableOn F (Set.Ioc (1 : ℝ) (m - η)) :=
    (hint_F₁_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun g hg ↦ (hF_on_Icc g (Set.Ioc_subset_Icc_self hg)).symm) measurableSet_Ioc
  have hint_rpow_Ioi : IntegrableOn (fun g : ℝ ↦ g ^ (c - γ)) (Set.Ioi (m - η)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hmη_pos
  have hint_F₂_Ioi : IntegrableOn F₂ (Set.Ioi (m - η)) :=
    hint_rpow_Ioi.const_mul _
  have hint_F_Ioi : IntegrableOn F (Set.Ioi (m - η)) :=
    hint_F₂_Ioi.congr_fun (fun g hg ↦ (hF_on_Ioi g hg).symm) measurableSet_Ioi
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 (m - η) ∪ Set.Ioi (m - η) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    rcases le_or_gt x (m - η) with hle | hgt
    · exact ⟨fun h ↦ Or.inl ⟨h, hle⟩, fun h ↦ h.elim And.left fun h' ↦ lt_of_le_of_lt h1_le h'⟩
    · exact ⟨fun _ ↦ Or.inr hgt, fun _ ↦ lt_of_le_of_lt h1_le hgt⟩
  have h_eq_Ioi : (∫ g, F g) = ∫ g in Set.Ioi (1 : ℝ), F g := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    by_cases hg : g ∈ Set.Ici (1 : ℝ)
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg]; dsimp only [F]
      rw [paretoPDFReal, ite_eq_right (not_le.mpr (not_le.mp hg)), mul_zero]
  have h_part1 : (∫ g in Set.Ioc (1 : ℝ) (m - η), F g) =
      (γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1) *
        paretoConvIntegral η m (β - 1 - b) (γ - c) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
          (fun g hg ↦ hF_on_Icc g (Set.Ioc_subset_Icc_self hg)),
      ← intervalIntegral.integral_of_le h1_le, intervalIntegral.integral_const_mul,
      paretoConvIntegral_def]
  have h_part2 : (∫ g in Set.Ioi (m - η), F g) =
      ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) * η ^ b * (m - η) ^ (1 + c - γ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hF_on_Ioi]
    dsimp only [F₂]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hmη_pos,
      show c - γ + 1 = 1 + c - γ by ring]
    field_simp [show 1 + c - γ ≠ 0 by linarith]; ring
  change (∫ g, F g) = _
  rw [h_eq_Ioi, hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    hint_F_Ioc hint_F_Ioi, h_part1, h_part2]

/-- **Upper-tail probability in the regime $m \ge 1 + \eta$**:
$\mathbb{P}[G + \xi \ge m] = (\gamma - 1)\eta^{\beta - 1} I(m, \beta - 1, \gamma) +
(m - \eta)^{1 - \gamma}$. -/
theorem powerPower_tail_prob {m : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hm : 1 + η ≤ m)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    P.real {ω | m ≤ G ω + ξ ω} =
      (γ - 1) * η ^ (β - 1) * paretoConvIntegral η m (β - 1) γ + (m - η) ^ (1 - γ) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have h := powerPower_tail_rpow_moment (b := 0) (c := 0) hη hβ hγ hm
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_zero, mul_one, sub_zero, add_zero] at h
  rw [div_self (by linarith : β - 1 ≠ 0), div_self (by linarith : γ - 1 ≠ 0),
    mul_one, one_mul, one_mul, setIntegral_const, Measure.real, smul_eq_mul, mul_one] at h
  exact h

private lemma condExpAbove_eq_inv_mul_of_threshold {X M : Ω → ℝ} {α m v : ℝ}
    (hα_pos : 0 < α) (hα : IsTopQuantileThreshold M P α m)
    (hint : (∫ ω in {ω | m ≤ M ω}, X ω ∂P) = v) :
    condExpAbove X M P m = (1 / α) * v := by
  have hP : P.real {ω | m ≤ M ω} = α := hα
  rw [condExpAbove_eq_div, hP, hint]; field_simp [hα_pos.ne']

/-- Conditioned expectation $\mathbb{E}_\alpha[G]$ in the regime $m \ge 1 + \eta$. -/
theorem condExpAbove_goal_powerPower {α m : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((γ - 1) * η ^ (β - 1) * paretoConvIntegral η m (β - 1) (γ - 1) +
        ((γ - 1) / (γ - 2)) * (m - η) ^ (2 - γ)) := by
  refine condExpAbove_eq_inv_mul_of_threshold hα_pos hα ?_
  have h := powerPower_tail_rpow_moment (b := 0) (c := 1) hη hβ hγ hm
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_one, Real.rpow_zero, mul_one, sub_zero] at h
  rwa [div_self (by linarith : β - 1 ≠ 0), mul_one, show γ - 1 - 1 = γ - 2 by ring,
    mul_one, show 1 + 1 - γ = 2 - γ by ring] at h

/-- Conditioned expectation $\mathbb{E}_\alpha[\xi]$ in the regime $m \ge 1 + \eta$. -/
theorem condExpAbove_noise_powerPower {α m : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    condExpAbove ξ (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((γ - 1) * ((β - 1) / (β - 2)) * η ^ (β - 1) *
          paretoConvIntegral η m (β - 2) γ +
        ((β - 1) / (β - 2)) * η * (m - η) ^ (1 - γ)) := by
  refine condExpAbove_eq_inv_mul_of_threshold hα_pos hα ?_
  have h := powerPower_tail_rpow_moment (b := 1) (c := 0) hη hβ hγ hm
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_zero, Real.rpow_one, one_mul, sub_zero, add_zero] at h
  rwa [show β - 1 - 1 = β - 2 by ring, div_self (by linarith : γ - 1 ≠ 0), one_mul] at h

/-- Conditioned expectation $\mathbb{E}_\alpha[G^2]$ in the regime $m \ge 1 + \eta$. -/
theorem condExpAbove_goal_sq_powerPower {α m : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((γ - 1) * η ^ (β - 1) * paretoConvIntegral η m (β - 1) (γ - 2) +
        ((γ - 1) / (γ - 3)) * (m - η) ^ (3 - γ)) := by
  refine condExpAbove_eq_inv_mul_of_threshold hα_pos hα ?_
  have h := powerPower_tail_rpow_moment (b := 0) (c := 2) hη hβ hγ hm
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_two, Real.rpow_zero, mul_one, sub_zero] at h
  rwa [div_self (by linarith : β - 1 ≠ 0), mul_one, show γ - 1 - 2 = γ - 3 by ring,
    mul_one, show 1 + 2 - γ = 3 - γ by ring] at h

/-- Conditioned expectation $\mathbb{E}_\alpha[\xi^2]$ in the regime $m \ge 1 + \eta$. -/
theorem condExpAbove_noise_sq_powerPower {α m : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((γ - 1) * ((β - 1) / (β - 3)) * η ^ (β - 1) *
          paretoConvIntegral η m (β - 3) γ +
        ((β - 1) / (β - 3)) * η ^ 2 * (m - η) ^ (1 - γ)) := by
  refine condExpAbove_eq_inv_mul_of_threshold hα_pos hα ?_
  have h := powerPower_tail_rpow_moment (b := 2) (c := 0) hη hβ hγ hm
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_zero, Real.rpow_two, one_mul, sub_zero, add_zero] at h
  rwa [show β - 1 - 2 = β - 3 by ring, div_self (by linarith : γ - 1 ≠ 0), one_mul] at h

/-- Conditioned expectation $\mathbb{E}_\alpha[G \xi]$ in the regime $m \ge 1 + \eta$. -/
theorem condExpAbove_goal_mul_noise_powerPower {α m : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hm : 1 + η ≤ m) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ((γ - 1) * ((β - 1) / (β - 2)) * η ^ (β - 1) *
          paretoConvIntegral η m (β - 2) (γ - 1) +
        ((γ - 1) / (γ - 2)) * ((β - 1) / (β - 2)) * η * (m - η) ^ (2 - γ)) := by
  refine condExpAbove_eq_inv_mul_of_threshold hα_pos hα ?_
  have h := powerPower_tail_rpow_moment (b := 1) (c := 1) hη hβ hγ hm
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_one] at h
  rwa [show β - 1 - 1 = β - 2 by ring, show γ - 1 - 1 = γ - 2 by ring,
    show 1 + 1 - γ = 2 - γ by ring] at h

private lemma rpow_isLittleO_of_lt_left {a b : ℝ} (hab : a < b) :
    (fun m : ℝ ↦ m ^ a) =o[atTop] (fun m : ℝ ↦ m ^ b) := by
  rw [isLittleO_iff_tendsto' ?_]
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [neg_sub, ← Real.rpow_sub hm]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hz
    exact absurd hz (Real.rpow_pos_of_pos hm _).ne'

private lemma rpow_isBigO_sum_left {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (fun m : ℝ ↦ m ^ a) =O[atTop] (fun m : ℝ ↦ c₁ * m ^ a + c₂ * m ^ b) := by
  refine IsBigO.of_bound c₁⁻¹ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have ha : 0 < m ^ a := Real.rpow_pos_of_pos hm a
  have hb : 0 < m ^ b := Real.rpow_pos_of_pos hm b
  have hrew : m ^ a = c₁⁻¹ * (c₁ * m ^ a) := by field_simp [hc₁.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (by positivity)]
  nth_rw 1 [hrew]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_pos hc₂ hb]) (inv_nonneg.mpr hc₁.le)

private lemma rpow_isBigO_sum_right {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (fun m : ℝ ↦ m ^ b) =O[atTop] (fun m : ℝ ↦ c₁ * m ^ a + c₂ * m ^ b) := by
  simpa only [add_comm] using rpow_isBigO_sum_left (a := b) (b := a) hc₂ hc₁

private lemma sub_rpow_isEquivalent_rpow (η p : ℝ) :
    (fun m : ℝ ↦ (m - η) ^ p) ~[atTop] (fun m : ℝ ↦ m ^ p) := by
  rw [isEquivalent_iff_tendsto_one ?_]
  · have hdiv : Tendsto (fun m : ℝ ↦ 1 - η / m) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hdiv
    have hrpow := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hdiv
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (2 * η))] with m hm
    have hm0 : 0 < m := lt_of_le_of_lt (le_max_left _ _) hm
    have hηm : η / m < 1 / 2 := by
      rw [div_lt_div_iff₀ hm0 zero_lt_two]; linarith [lt_of_le_of_lt (le_max_right _ _) hm]
    have hmη : m - η = m * (1 - η / m) := by field_simp [hm0.ne']
    dsimp only [Function.comp_apply, Pi.div_apply]
    rw [hmη, Real.mul_rpow hm0.le (by linarith),
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hm0 p).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact (Real.rpow_pos_of_pos hm p).ne'

private lemma tail_rpow_moment_isEquivalent {b c : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hb : b < β - 1) (hc : c < γ - 1)
    (hκ : β - 1 - b ∉ ({1, 2} : Set ℝ)) (hν : γ - c ∉ ({1, 2} : Set ℝ))
    (hmax : 2 < β - 1 - b ∨ 2 < γ - c)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    (fun m : ℝ ↦ ∫ ω in {ω | m ≤ G ω + ξ ω}, G ω ^ c * ξ ω ^ b ∂P) ~[atTop]
      (fun m : ℝ ↦
        ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) *
          (η ^ b * m ^ (1 + c - γ) + η ^ (β - 1) * m ^ (1 + b - β))) := by
  let κ : ℝ := β - 1 - b
  let ν : ℝ := γ - c
  have hκ₁ : κ - 1 ≠ 0 := fun h ↦ hκ (by rw [show β - 1 - b = 1 by linarith]; simp)
  have hκ₂ : κ - 2 ≠ 0 := fun h ↦ hκ (by rw [show β - 1 - b = 2 by linarith]; simp)
  have hν₁ : ν - 1 ≠ 0 := fun h ↦ hν (by rw [show γ - c = 1 by linarith]; simp)
  have hν₂ : ν - 2 ≠ 0 := fun h ↦ hν (by rw [show γ - c = 2 by linarith]; simp)
  let K : ℝ := ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b))
  have hK_pos : 0 < K := mul_pos (div_pos (by linarith) (sub_pos.mpr hc))
    (div_pos (by linarith) (sub_pos.mpr hb))
  let c₁ : ℝ := K * η ^ b
  let c₂ : ℝ := K * η ^ (β - 1)
  have hc₁_pos : 0 < c₁ := mul_pos hK_pos (Real.rpow_pos_of_pos hη b)
  have hc₂_pos : 0 < c₂ := mul_pos hK_pos (Real.rpow_pos_of_pos hη (β - 1))
  let target : ℝ → ℝ := fun m ↦ c₁ * m ^ (1 + c - γ) + c₂ * m ^ (1 + b - β)
  have h_target_eq :
      (fun m : ℝ ↦ ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) *
        (η ^ b * m ^ (1 + c - γ) + η ^ (β - 1) * m ^ (1 + b - β))) = target := by
    ext m; dsimp only [target, c₁, c₂, K]; ring
  rw [h_target_eq]
  let A : ℝ := (γ - 1) * ((β - 1) / (β - 1 - b)) * η ^ (β - 1)
  have h_left_big : (fun m : ℝ ↦ m ^ (-κ - 1)) =o[atTop] target :=
    (rpow_isLittleO_of_lt_left (a := -κ - 1) (b := 1 + b - β)
      (by dsimp only [κ]; linarith)).trans_isBigO (rpow_isBigO_sum_right hc₁_pos hc₂_pos)
  have h_right_big : (fun m : ℝ ↦ m ^ (-ν - 1)) =o[atTop] target :=
    (rpow_isLittleO_of_lt_left (a := -ν - 1) (b := 1 + c - γ)
      (by dsimp only [ν]; linarith)).trans_isBigO (rpow_isBigO_sum_left hc₁_pos hc₂_pos)
  have h_rem_conv := ((paretoConvIntegral_asymptotic_littleO hη hκ hν hmax).const_mul_left A).trans
    (h_left_big.add h_right_big)
  have h_t2 : (fun m : ℝ ↦ A * (κ * m ^ (-κ - 1) / (ν - 2))) =o[atTop] target := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      h_left_big.const_mul_left (A * κ / (ν - 2))
  have h_t3 : (fun m : ℝ ↦ A * (η ^ (1 - κ) * m ^ (-ν) / (κ - 1))) =o[atTop] target := by
    have h0 : (fun m : ℝ ↦ m ^ (-ν)) =o[atTop] target :=
      (rpow_isLittleO_of_lt_left (a := -ν) (b := 1 + c - γ)
        (by dsimp only [ν]; linarith)).trans_isBigO (rpow_isBigO_sum_left hc₁_pos hc₂_pos)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      h0.const_mul_left (A * η ^ (1 - κ) / (κ - 1))
  have h_t4 : (fun m : ℝ ↦ A * (ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2))) =o[atTop] target := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      h_right_big.const_mul_left (A * ν * η ^ (2 - κ) / (κ - 2))
  have h_term2_err :
      (fun m : ℝ ↦ c₁ * ((m - η) ^ (1 + c - γ) - m ^ (1 + c - γ))) =o[atTop] target := by
    refine (((sub_rpow_isEquivalent_rpow η (1 + c - γ)).isLittleO.const_mul_left c₁).trans_isBigO
      (rpow_isBigO_sum_left hc₁_pos hc₂_pos)).congr' ?_ EventuallyEq.rfl
    filter_upwards with m; simp [mul_sub]
  have h_lead1 : ∀ m : ℝ, A * (m ^ (-κ) / (ν - 1)) = c₂ * m ^ (1 + b - β) := by
    intro m; dsimp only [A, c₂, K, κ, ν]
    rw [show -(β - 1 - b) = 1 + b - β by ring, show γ - c - 1 = γ - 1 - c by ring]; ring
  have h_total_o :
      ((fun m : ℝ ↦ ∫ ω in {ω | m ≤ G ω + ξ ω}, G ω ^ c * ξ ω ^ b ∂P) - target)
        =o[atTop] target := by
    refine ((((h_rem_conv.add h_t2).add h_t3).add h_t4).add h_term2_err).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 + η)] with m hm
    dsimp only [Pi.sub_apply]
    rw [powerPower_tail_rpow_moment hη hβ hγ hm hb hc hG hξ hIndep]
    have h_t1 := h_lead1 m
    have hc1_eq : ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) * η ^ b = c₁ := rfl
    dsimp only [target]; rw [hc1_eq]; linear_combination -h_t1
  exact h_total_o.isEquivalent

/-- **Asymptotic approximation of general conditioned moments**: for $b < \beta - 1$ and
$c < \gamma - 1$ with $\beta - 1 - b \notin \{1, 2\}$, $\gamma - c \notin \{1, 2\}$, and
$\max(\beta - 1 - b, \gamma - c) > 2$,
$$\mathbb{E}_\alpha[G^c \xi^b] \sim \frac{\gamma - 1}{\gamma - 1 - c}
\frac{\beta - 1}{\beta - 1 - b} \frac{\eta^b m^{1 + c - \gamma} + \eta^{\beta - 1}
m^{1 + b - \beta}}{m^{1 - \gamma} + \eta^{\beta - 1} m^{1 - \beta}}$$
as $m \to +\infty$. -/
theorem powerPower_moment_asymptotic {b c : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hb : b < β - 1) (hc : c < γ - 1)
    (hκ : β - 1 - b ∉ ({1, 2} : Set ℝ)) (hν : γ - c ∉ ({1, 2} : Set ℝ))
    (hmax : 2 < β - 1 - b ∨ 2 < γ - c)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    (fun m : ℝ ↦ condExpAbove (fun ω ↦ G ω ^ c * ξ ω ^ b) (fun ω ↦ G ω + ξ ω) P m) ~[atTop]
      (fun m : ℝ ↦
        ((γ - 1) / (γ - 1 - c)) * ((β - 1) / (β - 1 - b)) *
          ((η ^ b * m ^ (1 + c - γ) + η ^ (β - 1) * m ^ (1 + b - β)) /
            (m ^ (1 - γ) + η ^ (β - 1) * m ^ (1 - β)))) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hnum := tail_rpow_moment_isEquivalent hη hβ hγ hb hc hκ hν hmax hG hξ hIndep
  have hnot12 : ∀ x : ℝ, 2 < x → x ∉ ({1, 2} : Set ℝ) := fun x hx h ↦ by
    rcases h with rfl | rfl <;> linarith
  have hden0 := tail_rpow_moment_isEquivalent (b := 0) (c := 0) hη hβ hγ
    (by linarith) (by linarith)
    (by rw [sub_zero]; exact hnot12 (β - 1) (by linarith))
    (by rw [sub_zero]; exact hnot12 γ (by linarith))
    (Or.inl (by linarith)) hG hξ hIndep
  have hden : (fun m : ℝ ↦ P.real {ω | m ≤ G ω + ξ ω}) ~[atTop]
      (fun m : ℝ ↦ m ^ (1 - γ) + η ^ (β - 1) * m ^ (1 - β)) := by
    refine (hden0.congr_left (.of_forall fun m ↦ ?_)).congr_right (.of_forall fun m ↦ ?_)
    · simp only [Real.rpow_zero, mul_one, setIntegral_const, smul_eq_mul]
    · simp only [sub_zero, add_zero, Real.rpow_zero, one_mul]
      rw [div_self (by linarith : β - 1 ≠ 0), div_self (by linarith : γ - 1 ≠ 0)]; ring
  refine ((hnum.div hden).congr_left (.of_forall fun m ↦ ?_)).congr_right (.of_forall fun m ↦ ?_)
  · exact (condExpAbove_eq_div (fun ω ↦ G ω ^ c * ξ ω ^ b) (fun ω ↦ G ω + ξ ω) P m).symm
  · exact mul_div_assoc _ _ _

end MomentsAndAsymptotics

/-! ### 4. Quantile Threshold Continuity, Existence, and Divergence -/

section Thresholds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β γ : ℝ}

private lemma setIntegral_Ici_pareto_eq_piecewise (t r x : ℝ) (ht : 0 < t) (hr : 1 < r) :
    ∫ y in Set.Ici x, paretoPDFReal t r y = if x ≤ t then 1 else t ^ r * x ^ (-r) := by
  by_cases hx : x ≤ t
  · rw [ite_eq_left hx]
    have hfun : (Set.Ici x).indicator (paretoPDFReal t r) =
        (Set.Ici t).indicator (paretoPDFReal t r) := by
      ext y; by_cases hy : t ≤ y
      · simp [Set.indicator_of_mem, hy, hx.trans hy]
      · simp [Set.indicator, hy, paretoPDFReal]
    rw [← integral_indicator measurableSet_Ici, hfun, integral_indicator measurableSet_Ici]
    simpa [add_sub_cancel_right, ← Real.rpow_add ht] using
      pareto_tail_integral (η := t) (β := r + 1) (a := t) ht (by linarith) le_rfl
  · rw [ite_eq_right hx]
    simpa [add_sub_cancel_right] using
      pareto_tail_integral (η := t) (β := r + 1) (a := x) ht (by linarith) (le_of_not_ge hx)

/-- The upper-tail probability function $m \mapsto \mathbb{P}[G + \xi \ge m]$ is continuous on
$\mathbb{R}$. -/
theorem continuous_powerPower_tail_prob (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Continuous (fun m : ℝ ↦ P.real {ω | m ≤ G ω + ξ ω}) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let S : ℝ → ℝ := fun x ↦ ∫ y in Set.Ici x, paretoPDFReal η (β - 1) y
  have hS_cont : Continuous S := by
    have heq : S = fun x : ℝ ↦ if x ≤ η then 1 else η ^ (β - 1) * x ^ (-(β - 1)) :=
      funext fun x ↦ setIntegral_Ici_pareto_eq_piecewise η (β - 1) x hη (by linarith)
    rw [heq]
    refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_)
      exact (lt_of_lt_of_le hη hx).ne'
    · intro x hx; rw [hx, ← Real.rpow_add hη, add_neg_cancel, Real.rpow_zero]
  have hS_bound : ∀ x : ℝ, |S x| ≤ 1 := by
    intro x; dsimp only [S]
    rw [setIntegral_Ici_pareto_eq_piecewise η (β - 1) x hη (by linarith)]
    split_ifs with hx
    · simp
    · have hx' : η ≤ x := le_of_not_ge hx
      have hx0 : 0 < x := hη.trans_le hx'
      rw [abs_of_pos (by positivity)]
      calc
        η ^ (β - 1) * x ^ (-(β - 1))
            ≤ η ^ (β - 1) * η ^ (-(β - 1)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hη hx' (by linarith)) (Real.rpow_nonneg hη.le _)
        _ = 1 := by rw [← Real.rpow_add hη, add_neg_cancel, Real.rpow_zero]
  have hpdf_int : Integrable (paretoPDFReal 1 (γ - 1)) volume := by
    simpa using (TauCeti.Probability.integrable_paretoMeasure_iff zero_le_one (by linarith)).mp
      (integrable_const (1 : ℝ))
  have heq : (fun m : ℝ ↦ P.real {ω | m ≤ G ω + ξ ω}) =
      fun m : ℝ ↦ ∫ g : ℝ, S (m - g) * paretoPDFReal 1 (γ - 1) g := by
    ext m
    exact isTopQuantileThreshold_eq_integral_tail hIndep hG hξ
      (measurable_paretoPDFReal 1 (γ - 1)) (measurable_paretoPDFReal η (β - 1))
      (paretoPDFReal_nonneg zero_le_one (by linarith)) (paretoPDFReal_nonneg hη.le (by linarith)) m
  rw [heq]
  refine continuous_of_dominated (bound := paretoPDFReal 1 (γ - 1))
    (fun m ↦ ((hS_cont.comp (continuous_const.sub continuous_id)).measurable.mul
      (measurable_paretoPDFReal 1 (γ - 1))).aestronglyMeasurable) ?_ hpdf_int
    (.of_forall fun g ↦ (hS_cont.comp (continuous_id.sub continuous_const)).mul continuous_const)
  intro m
  refine .of_forall fun g ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (paretoPDFReal_nonneg zero_le_one (by linarith) g)]
  simpa using mul_le_mul_of_nonneg_right (hS_bound (m - g))
    (paretoPDFReal_nonneg zero_le_one (by linarith) g)

/-- At the threshold $m = 1 + \eta$, the upper-tail probability $\mathbb{P}[G + \xi \ge 1 + \eta]$
equals $1$. -/
theorem powerPower_tail_prob_at_one_add (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    P.real {ω | 1 + η ≤ G ω + ξ ω} = 1 := by
  rw [powerPower_tail_prob hη hβ hγ le_rfl hG hξ hIndep, paretoConvIntegral_def,
    show 1 + η - η = 1 by ring, intervalIntegral.integral_same, mul_zero, zero_add, Real.one_rpow]

private lemma eventually_sub_eq_mul_one_sub_div (η : ℝ) :
    ∀ᶠ m : ℝ in atTop, 0 < m ∧ 0 < 1 - η / m ∧ m - η = m * (1 - η / m) := by
  filter_upwards [eventually_gt_atTop (max 0 (2 * η))] with m hm
  have hm0 : 0 < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hsub0 : 0 < 1 - η / m := by
    have : η / m < 1 / 2 := by
      rw [div_lt_div_iff₀ hm0 zero_lt_two]; linarith [lt_of_le_of_lt (le_max_right _ _) hm]
    linarith
  exact ⟨hm0, hsub0, by field_simp [hm0.ne']⟩

private lemma tendsto_rpow_mul_tail_prob_of_le (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    {p : ℝ} (hpβ : p ≤ β - 1) (hpγ : p ≤ γ - 1)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦ m ^ p * P.real {ω | m ≤ G ω + ξ ω}) atTop
      (𝓝 ((if p = β - 1 then η ^ (β - 1) else 0) + (if p = γ - 1 then 1 else 0))) := by
  have h1 : Tendsto (fun m : ℝ ↦ m ^ p * paretoConvIntegral η m (β - 1) γ) atTop
      (𝓝 (if p = β - 1 then 1 / (γ - 1) else 0)) := by
    rcases eq_or_lt_of_le hpβ with rfl | hlt
    · rw [ite_eq_left rfl]
      exact tendsto_rpow_mul_paretoConvIntegral_of_lt hη (by linarith) (by linarith) (by linarith)
    · rw [ite_eq_right hlt.ne]
      exact tendsto_rpow_mul_paretoConvIntegral_zero hη (by linarith) (by linarith) hlt
        (lt_of_le_of_lt hpγ (by linarith))
  have h2 : Tendsto (fun m : ℝ ↦ m ^ p * (m - η) ^ (1 - γ)) atTop
      (𝓝 (if p = γ - 1 then 1 else 0)) := by
    have hdiv : Tendsto (fun m : ℝ ↦ (1 - η / m) ^ (1 - γ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℝ ↦ 1 - η / m) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h0
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (1 - γ) (Or.inl one_ne_zero)).tendsto.comp h0
    rcases eq_or_lt_of_le hpγ with rfl | hlt
    · rw [ite_eq_left rfl]
      refine hdiv.congr' ?_
      filter_upwards [eventually_sub_eq_mul_one_sub_div η] with m ⟨hm0, hsub0, hmη⟩
      rw [hmη, Real.mul_rpow hm0.le hsub0.le, ← mul_assoc, ← Real.rpow_add hm0,
        show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero, one_mul]
    · rw [ite_eq_right hlt.ne]
      have h0 : Tendsto (fun m : ℝ ↦ m ^ (p + 1 - γ)) atTop (𝓝 0) := by
        have hexp : ∀ x : ℝ, x ^ (-(γ - 1 - p)) = x ^ (p + 1 - γ) := fun x ↦ by
          rw [show -(γ - 1 - p) = p + 1 - γ by ring]
        simpa [Real.rpow_neg] using
          (tendsto_rpow_neg_atTop (by linarith : 0 < γ - 1 - p)).congr'
            (Eventually.of_forall hexp)
      have hmul := h0.mul hdiv; rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_sub_eq_mul_one_sub_div η] with m ⟨hm0, hsub0, hmη⟩
      rw [hmη, Real.mul_rpow hm0.le hsub0.le, ← mul_assoc, ← Real.rpow_add hm0]
      congr 2; ring
  have hsum := (h1.const_mul ((γ - 1) * η ^ (β - 1))).add h2
  have hlim : (γ - 1) * η ^ (β - 1) * (if p = β - 1 then 1 / (γ - 1) else 0) +
      (if p = γ - 1 then 1 else 0) =
      (if p = β - 1 then η ^ (β - 1) else 0) + (if p = γ - 1 then 1 else 0) := by
    have hγ₁ : γ - 1 ≠ 0 := by linarith
    split_ifs <;> field_simp [hγ₁] <;> ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 + η)] with m hm
  rw [powerPower_tail_prob hη hβ hγ hm hG hξ hIndep]; ring

/-- As $m \to +\infty$, the upper-tail probability $\mathbb{P}[G + \xi \ge m]$ converges to $0$. -/
theorem tendsto_powerPower_tail_prob_atTop (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦ P.real {ω | m ≤ G ω + ξ ω}) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_tail_prob_of_le (p := 0) hη hβ hγ
    (by linarith) (by linarith) hG hξ hIndep
  simp only [Real.rpow_zero, one_mul, show (0 : ℝ) ≠ β - 1 by linarith,
    show (0 : ℝ) ≠ γ - 1 by linarith, ↓reduceIte, add_zero] at h
  exact h

/-- **Existence of top-$\alpha$ quantile thresholds**: for every $\alpha \in (0, 1)$, there exists
$m \ge 1 + \eta$ such that $\mathbb{P}[G + \xi \ge m] = \alpha$. -/
theorem exists_powerPower_threshold {α : ℝ} (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    ∃ m : ℝ, 1 + η ≤ m ∧ IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m := by
  let T : ℝ → ℝ := fun m ↦ P.real {ω | m ≤ G ω + ξ ω}
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_powerPower_tail_prob_atTop hη hβ hγ hG hξ hIndep).eventually (Iio_mem_nhds hα_pos))
  have h1M : 1 + η ≤ max (1 + η) M₀ := le_max_left _ _
  have hT1 : P.real {ω | 1 + η ≤ G ω + ξ ω} = 1 :=
    powerPower_tail_prob_at_one_add hη hβ hγ hG hξ hIndep
  have hmem : α ∈ Set.Icc (T (max (1 + η) M₀)) (T (1 + η)) := by
    refine ⟨(hM₀ _ (le_max_right _ _)).le, ?_⟩
    change α ≤ P.real {ω | 1 + η ≤ G ω + ξ ω}; rw [hT1]; exact hα_lt.le
  obtain ⟨m, hm_mem, hm_eq⟩ := intermediate_value_Icc' h1M
    (continuous_powerPower_tail_prob hη hβ hγ hG hξ hIndep).continuousOn hmem
  exact ⟨m, hm_mem.1, hm_eq⟩

/-- Rescaled upper-tail probability limit $m^{\gamma - 1} \mathbb{P}[G + \xi \ge m] \to 1$ as
$m \to +\infty$ when $\gamma < \beta$. -/
theorem tendsto_tail_prob_mul_rpow_lt (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hγβ : γ < β)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦ m ^ (γ - 1) * P.real {ω | m ≤ G ω + ξ ω}) atTop (𝓝 1) := by
  have h := tendsto_rpow_mul_tail_prob_of_le (p := γ - 1) hη hβ hγ
    (by linarith) le_rfl hG hξ hIndep
  simp only [show γ - 1 ≠ β - 1 by linarith, ↓reduceIte, zero_add] at h
  exact h

/-- Rescaled upper-tail probability limit
$m^{\beta - 1} \mathbb{P}[G + \xi \ge m] \to \eta^{\beta - 1}$ as $m \to +\infty$ when
$\beta < \gamma$. -/
theorem tendsto_tail_prob_mul_rpow_gt (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hβγ : β < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) :
    Tendsto (fun m : ℝ ↦ m ^ (β - 1) * P.real {ω | m ≤ G ω + ξ ω}) atTop (𝓝 (η ^ (β - 1))) := by
  have h := tendsto_rpow_mul_tail_prob_of_le (p := β - 1) hη hβ hγ
    le_rfl (by linarith) hG hξ hIndep
  simp only [↓reduceIte, show β - 1 ≠ γ - 1 by linarith, add_zero] at h
  exact h

private lemma hasLaw_pareto_measureReal_Ici {X : Ω → ℝ} {t r u : ℝ}
    (ht : 0 < t) (hr : 1 < r) (hu : t ≤ u)
    (hX : HasLaw X (paretoMeasure t r) P) :
    P.real (X ⁻¹' Set.Ici u) = t ^ r * u ^ (-r) := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) :=
    isProbabilityMeasure_paretoMeasure ht (by linarith)
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have heq := hX.measureReal_eq (p := fun x : ℝ ↦ u ≤ x) measurableSet_Ici
  change P.real (X ⁻¹' Set.Ici u) = (paretoMeasure t r).real (Set.Ici u) at heq
  rw [heq, ← integral_indicator_one measurableSet_Ici,
    TauCeti.Probability.integral_paretoMeasure_eq ht.le (by linarith)]
  have hfun : (fun x : ℝ ↦ paretoPDFReal t r x • (Set.Ici u).indicator (1 : ℝ → ℝ) x) =
      (Set.Ici u).indicator (paretoPDFReal t r) := by
    ext x; by_cases hx : u ≤ x <;> simp [hx]
  rw [hfun, integral_indicator measurableSet_Ici]
  simpa [add_sub_cancel_right] using
    pareto_tail_integral (η := t) (β := r + 1) (a := u) ht (by linarith) hu

/-- **Threshold divergence and leading power-law scaling**: for any top-$\alpha$ quantile
threshold family $m_\alpha$ near $\alpha = 0^+$, $m_\alpha \to +\infty$, with
$m_\alpha / \alpha^{-1/(\gamma - 1)} \to 1$ when $\gamma < \beta$ and
$m_\alpha / (\eta \alpha^{-1/(\beta - 1)}) \to 1$ when $\beta < \gamma$. -/
theorem tendsto_powerPower_threshold (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto m (𝓝[>] 0) atTop ∧
      (γ < β → Tendsto (fun α : ℝ ↦ m α / α ^ (-(1 / (γ - 1)))) (𝓝[>] 0) (𝓝 1)) ∧
      (β < γ → Tendsto (fun α : ℝ ↦ m α / (η * α ^ (-(1 / (β - 1))))) (𝓝[>] 0) (𝓝 1)) := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 (γ - 1)) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  have _ : IsProbabilityMeasure (paretoMeasure η (β - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hm_top : Tendsto m (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro B
    let u : ℝ := max 1 B
    let v : ℝ := max η 1
    have hu1 : 1 ≤ u := le_max_left _ _
    have hvη : η ≤ v := le_max_left _ _
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hv0 : 0 < v := lt_of_lt_of_le hη hvη
    have hδ : 0 < u ^ (1 - γ) * (η ^ (β - 1) * v ^ (1 - β)) := by positivity
    filter_upwards [hm, Ioo_mem_nhdsGT hδ] with α hα hα_ioo
    by_contra! hmB
    have hsub : G ⁻¹' Set.Ici u ∩ ξ ⁻¹' Set.Ici v ⊆ {ω | m α ≤ G ω + ξ ω} := by
      intro ω ⟨hωG, hωξ⟩
      change u ≤ G ω at hωG; change v ≤ ξ ω at hωξ; change m α ≤ G ω + ξ ω
      linarith [le_max_right (1 : ℝ) B, le_max_right η 1]
    have hind : P (G ⁻¹' Set.Ici u ∩ ξ ⁻¹' Set.Ici v) =
        P (G ⁻¹' Set.Ici u) * P (ξ ⁻¹' Set.Ici v) :=
      hIndep.measure_inter_preimage_eq_mul (Set.Ici u) (Set.Ici v)
        measurableSet_Ici measurableSet_Ici
    have hind_real : P.real (G ⁻¹' Set.Ici u ∩ ξ ⁻¹' Set.Ici v) =
        P.real (G ⁻¹' Set.Ici u) * P.real (ξ ⁻¹' Set.Ici v) := by
      simp only [Measure.real, hind, ENNReal.toReal_mul]
    have hPG : P.real (G ⁻¹' Set.Ici u) = u ^ (1 - γ) := by
      simpa using hasLaw_pareto_measureReal_Ici zero_lt_one (by linarith) hu1 hG
    have hPξ : P.real (ξ ⁻¹' Set.Ici v) = η ^ (β - 1) * v ^ (1 - β) := by
      simpa [neg_sub] using hasLaw_pareto_measureReal_Ici hη (by linarith) hvη hξ
    have hmono := measureReal_mono (μ := P) hsub
    have hα_eq : P.real {ω | m α ≤ G ω + ξ ω} = α := hα
    rw [hind_real, hPG, hPξ, hα_eq] at hmono
    linarith [hα_ioo.2]
  have h_inv_lim : ∀ {r c : ℝ}, 0 < r → 0 < c →
      Tendsto (fun m : ℝ ↦ m ^ r * P.real {ω | m ≤ G ω + ξ ω}) atTop (𝓝 (c ^ r)) →
      Tendsto (fun α : ℝ ↦ m α / (c * α ^ (-(1 / r)))) (𝓝[>] 0) (𝓝 1) := by
    intro r c hr hc hlim
    have hprod : Tendsto (fun α : ℝ ↦ m α ^ r * α) (𝓝[>] 0) (𝓝 (c ^ r)) := by
      refine (hlim.comp hm_top).congr' ?_
      filter_upwards [hm] with α hα
      have hα_eq : P.real {ω | m α ≤ G ω + ξ ω} = α := hα
      dsimp only [Function.comp_apply]; rw [hα_eq]
    have hrpow := (Real.continuousAt_rpow_const (c ^ r) (1 / r)
      (Or.inl (Real.rpow_pos_of_pos hc r).ne')).tendsto.comp hprod
    rw [← Real.rpow_mul hc.le, mul_one_div_cancel hr.ne', Real.rpow_one] at hrpow
    have hdiv := hrpow.div_const c
    rw [div_self hc.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hm_top.eventually_gt_atTop 0] with α (hα : 0 < α) hm0
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow (Real.rpow_nonneg hm0.le _) hα.le,
      ← Real.rpow_mul hm0.le, mul_one_div_cancel hr.ne', Real.rpow_one,
      Real.rpow_neg hα.le, div_mul_eq_div_div, div_inv_eq_mul]; ring
  refine ⟨hm_top, ?_, ?_⟩
  · intro hγβ
    simpa using h_inv_lim (r := γ - 1) (c := 1) (by linarith) zero_lt_one
      (by simpa using tendsto_tail_prob_mul_rpow_lt hη hβ hγ hγβ hG hξ hIndep)
  · intro hβγ
    exact h_inv_lim (r := β - 1) (c := η) (by linarith) hη
      (tendsto_tail_prob_mul_rpow_gt hη hβ hγ hβγ hG hξ hIndep)

/-- Leading threshold scaling $m_\alpha / \alpha^{-1/(\gamma - 1)} \to 1$ as $\alpha \to 0^+$
when $\gamma < \beta$. -/
theorem tendsto_powerPower_threshold_lt (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hγβ : γ < β)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto (fun α : ℝ ↦ m α / α ^ (-(1 / (γ - 1)))) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_powerPower_threshold hη hβ hγ hG hξ hIndep hm).2.1 hγβ

/-- Leading threshold scaling $m_\alpha / (\eta \alpha^{-1/(\beta - 1)}) \to 1$ as $\alpha \to 0^+$
when $\beta < \gamma$. -/
theorem tendsto_powerPower_threshold_gt (hη : 0 < η) (hβ : 3 < β) (hγ : 3 < γ) (hβγ : β < γ)
    (hG : HasLaw G (paretoMeasure 1 (γ - 1)) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P)
    (hIndep : IndepFun G ξ P) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto (fun α : ℝ ↦ m α / (η * α ^ (-(1 / (β - 1))))) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_powerPower_threshold hη hβ hγ hG hξ hIndep hm).2.2 hβγ

end Thresholds

end Papers.arxiv_2410_09638
