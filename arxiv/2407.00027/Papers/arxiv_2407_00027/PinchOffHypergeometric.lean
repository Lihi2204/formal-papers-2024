module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Elizabeth Teodorescu, "A mathematical
   model for droplet separation by surface tension using contact cantilevers -- applications to
   {\it{in situ}} diagnosis and treatment", arXiv:2407.00027 (v1),
   https://arxiv.org/abs/2407.00027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2407_00027.MeniscusODE

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Pinch-Off Integral, `₃F₂` Hypergeometric Formula, and Parameter Inversion (`arXiv:2407.00027v1`)

Formalizes Section 3.2.1 and the first part of Section 3.3 (`Cantilever_meniscus.tex:252-365`):

1. Pinch-off boundary condition `\eqref{height}`, the meniscus integral `meniscusIntegral`, and
   the repaired pinch-off integral relation `\eqref{int}`, together with a refutation of the
   literal missing-factor-of-`2` formula in `\eqref{int}`;
2. Exact representation of `meniscusIntegral a` (`|a| < 1`) as
   `(4 * a / 3) * ₃F₂(1/2, 1, 3/2; 5/4, 7/4; a^2)`;
3. Repaired height-to-width factor `heightWidthFactor` (`\eqref{formula}`) and `\eqref{hyper}`,
   refutation of the literal `3 / 4` formulas, Remark 2 divergence as `\vartheta \to 0^+`,
   strict monotonicity and boundary limits on `(0, \pi/2)`, unique inversion
   `\vartheta = \mathcal{F}^{-1}(\mathcal{H}/W)`, and effective surface-tension-to-density
   recovery `\eqref{final}`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2407_00027.meniscusIntegral`
* `Papers.arxiv_2407_00027.heightWidthFactor`
* `Papers.arxiv_2407_00027.pinchoff_width_eq_neg_integral`
* `Papers.arxiv_2407_00027.pinchoff_width_eq_neg_integral_deriv`
* `Papers.arxiv_2407_00027.width_eq_half_neck_mul_meniscusIntegral`
* `Papers.arxiv_2407_00027.meniscusIntegral_pos`
* `Papers.arxiv_2407_00027.pinchoff_integral_repaired`
* `Papers.arxiv_2407_00027.literal_pinchoff_integral_false`
* `Papers.arxiv_2407_00027.meniscusIntegral_eq_generalized_three_two`
* `Papers.arxiv_2407_00027.generalized_three_two_pos_of_abs_lt_one`
* `Papers.arxiv_2407_00027.heightWidthFactor_eq_div_meniscusIntegral`
* `Papers.arxiv_2407_00027.height_eq_heightWidthFactor_mul_width`
* `Papers.arxiv_2407_00027.hyper_pinchoff_repaired`
* `Papers.arxiv_2407_00027.literal_formula_false`
* `Papers.arxiv_2407_00027.literal_hyper_false`
* `Papers.arxiv_2407_00027.integral_one_sub_div_one_sub_eq`
* `Papers.arxiv_2407_00027.tendsto_integral_one_sub_div_one_sub_atTop`
* `Papers.arxiv_2407_00027.continuousOn_heightWidthFactor`
* `Papers.arxiv_2407_00027.strictMonoOn_heightWidthFactor`
* `Papers.arxiv_2407_00027.tendsto_heightWidthFactor_zero`
* `Papers.arxiv_2407_00027.tendsto_heightWidthFactor_pi_div_two`
* `Papers.arxiv_2407_00027.existsUnique_angle_of_height_width_ratio`
* `Papers.arxiv_2407_00027.effective_surface_tension_div_density`
* `Papers.arxiv_2407_00027.pinchoff_hypergeometric_nonvacuity_witness`

## Source correspondence

* `Cantilever_meniscus.tex:260-264` (`\eqref{height}`):
  `pinchoff_width_eq_neg_integral`, `pinchoff_width_eq_neg_integral_deriv`.
* `Cantilever_meniscus.tex:278-306` (`\eqref{int}`):
  `meniscusIntegral`, `width_eq_half_neck_mul_meniscusIntegral`,
  `pinchoff_integral_repaired`, `literal_pinchoff_integral_false`.
* `Cantilever_meniscus.tex:314` (`₃F₂` identity):
  `meniscusIntegral_eq_generalized_three_two`, `generalized_three_two_pos_of_abs_lt_one`.
* `Cantilever_meniscus.tex:322-355` (`\eqref{formula}`, Remark 2, `\eqref{hyper}`):
  `heightWidthFactor`, `height_eq_heightWidthFactor_mul_width`, `hyper_pinchoff_repaired`,
  `literal_formula_false`, `literal_hyper_false`, `integral_one_sub_div_one_sub_eq`,
  `tendsto_integral_one_sub_div_one_sub_atTop`, `continuousOn_heightWidthFactor`,
  `strictMonoOn_heightWidthFactor`, `tendsto_heightWidthFactor_zero`,
  `tendsto_heightWidthFactor_pi_div_two`, `existsUnique_angle_of_height_width_ratio`.
* `Cantilever_meniscus.tex:361-363` (`\eqref{final}`):
  `effective_surface_tension_div_density`.

## Formalization Notes

* `Cantilever_meniscus.tex:303` (`\eqref{int}`): omitting the factor `1/2` from `dx/d\lambda`
  makes `(W / H) \sqrt{(1 + \cos \vartheta) / \cos \vartheta} = I(\cos \vartheta)` false for all
  valid pinch-off configurations (`literal_pinchoff_integral_false`), repaired by a factor of `2`
  in `pinchoff_integral_repaired`.
* `Cantilever_meniscus.tex:324,353` (`\eqref{formula}`, `\eqref{hyper}`): the factor `3/4`
  inherits the missing `2` from `\eqref{int}` (`literal_formula_false`, `literal_hyper_false`),
  repaired to `3/2` in `heightWidthFactor`, `height_eq_heightWidthFactor_mul_width`, and
  `hyper_pinchoff_repaired`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2407_00027

/-! ### 1. Pinch-Off Integral and Repaired `\eqref{int}` -/

/-- The pinch-off meniscus integral
`\int_0^1 (\lambda a) / \sqrt{(1 - \lambda)(1 - \lambda^2 a^2)}\, d\lambda`. -/
def meniscusIntegral (a : ℝ) : ℝ :=
  ∫ lam in (0 : ℝ)..1, (lam * a) / √((1 - lam) * (1 - lam ^ 2 * a ^ 2))

/-- Definitional expansion of `meniscusIntegral`. -/
theorem meniscusIntegral_def :
    meniscusIntegral = fun a : ℝ ↦
      ∫ lam in (0 : ℝ)..1, (lam * a) / √((1 - lam) * (1 - lam ^ 2 * a ^ 2)) := by
  rfl

/-- Pointwise evaluation of `meniscusIntegral`. -/
@[simp]
theorem meniscusIntegral_apply (a : ℝ) :
    meniscusIntegral a =
      ∫ lam in (0 : ℝ)..1, (lam * a) / √((1 - lam) * (1 - lam ^ 2 * a ^ 2)) := by
  rfl

/-- Repaired height-to-width ratio function `\mathcal{F}(\vartheta)` from `\eqref{formula}`
(`Cantilever_meniscus.tex:324`, repaired factor `3 / 2` in place of `3 / 4`). -/
def heightWidthFactor (ϑ : ℝ) : ℝ :=
  (3 / 2) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
    Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2)

/-- Definitional expansion of `heightWidthFactor`. -/
theorem heightWidthFactor_def :
    heightWidthFactor = fun ϑ : ℝ ↦
      (3 / 2) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) := by
  rfl

/-- Pointwise evaluation of `heightWidthFactor`. -/
theorem heightWidthFactor_apply (ϑ : ℝ) :
    heightWidthFactor ϑ =
      (3 / 2) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) := by
  rfl

/-- **Pinch-off width integral `\eqref{height}` (`Cantilever_meniscus.tex:262`)**:
when the meniscus curve vanishes at `D`, `-W = \int_0^D \dot{x}(z)\,dz`. -/
theorem pinchoff_width_eq_neg_integral
    {ρ g σ W ϑ D : ℝ} (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    -W = ∫ z in (0 : ℝ)..D, meniscusDeriv ρ g σ ϑ z := by
  rw [meniscusCurve_apply] at hpinch
  linarith

private lemma cos_pos_of_Ioo {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2) :
    0 < Real.cos ϑ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hϑ1⟩

private lemma cos_lt_one_of_Ioo {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2) :
    Real.cos ϑ < 1 := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
    ⟨hϑ0.le, by linarith [hϑ1, Real.pi_pos]⟩ hϑ0
  rwa [Real.cos_zero] at hlt

private lemma abs_cos_lt_one_of_Ioo {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2) :
    |Real.cos ϑ| < 1 := by
  rw [abs_of_pos (cos_pos_of_Ioo hϑ0 hϑ1)]
  exact cos_lt_one_of_Ioo hϑ0 hϑ1

/-- Derivative form of `\eqref{height}` on `[0, D] \subset (-H, H)`: for `0 < \vartheta < \pi/2`,
`-W = \int_0^D \dot{x}(z)\,dz` where `\dot{x}` is `deriv (meniscusCurve ρ g σ W ϑ)`. -/
theorem pinchoff_width_eq_neg_integral_deriv
    {ρ g σ W ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    -W = ∫ z in (0 : ℝ)..D, deriv (meniscusCurve ρ g σ W ϑ) z := by
  let H := √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ))
  have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ0 hϑ1
  have hD_nn : 0 ≤ D := by rw [hD]; positivity
  have hD_lt : D < H := by
    rw [hD]; dsimp [H]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [show 0 < 2 * σ / (ρ * g) by positivity])
  rw [pinchoff_width_eq_neg_integral hpinch]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le hD_nn] at hz
  exact ((hasDerivAt_meniscusCurve hρ hg hσ hϑ0 hϑ1.le (rfl : H = _)
    (by linarith [hz.1, hD_lt]) (lt_of_le_of_lt hz.2 hD_lt)).deriv).symm

section Helpers

private lemma one_sub_sq_mul_sq_pos {a lam : ℝ} (ha : |a| < 1) (hlam0 : -1 ≤ lam)
    (hlam1 : lam ≤ 1) : 0 < 1 - lam ^ 2 * a ^ 2 := by
  have ha2 : a ^ 2 < 1 := by
    have := sq_lt_sq' (abs_lt.mp ha).1 (abs_lt.mp ha).2
    simpa using this
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg lam, sq_nonneg a]

private lemma meniscusIntegrand_intervalIntegrable {a : ℝ} (ha : |a| < 1) :
    IntervalIntegrable
      (fun lam : ℝ ↦ (lam * a) / √((1 - lam) * (1 - lam ^ 2 * a ^ 2))) volume 0 1 := by
  have hbeta : IntervalIntegrable
      (fun lam : ℝ ↦ lam ^ ((1 : ℝ) - 1) * (1 - lam) ^ ((1 / 2 : ℝ) - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one (by norm_num)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun lam : ℝ ↦ (lam * a) / √(1 - lam ^ 2 * a ^ 2))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro lam hlam
    have hpos : 0 < 1 - lam ^ 2 * a ^ 2 :=
      one_sub_sq_mul_sq_pos ha (by linarith [hlam.1]) hlam.2
    have hne : √(1 - lam ^ 2 * a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hc : ContinuousAt (fun x : ℝ ↦ (x * a) / √(1 - x ^ 2 * a ^ 2)) lam :=
      ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop)) hne
    exact hc.continuousWithinAt
  have hmul := hbeta.mul_continuousOn hcont
  refine hmul.congr_uIoo fun lam hlam ↦ ?_
  rw [Set.uIoo_of_le zero_le_one] at hlam
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
  simp only [sub_self, Real.rpow_zero, one_mul]
  rw [Real.sqrt_mul h1.le, show (1 - lam) ^ (1 / 2 - 1 : ℝ) = (√(1 - lam))⁻¹ by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]]
  ring

private lemma meniscusIntegral_eq_two_mul_trig {a : ℝ} (ha : |a| < 1) :
    meniscusIntegral a =
      2 * ∫ t in (0 : ℝ)..(π / 2),
        (Real.cos t ^ 3 * a) / √(1 - Real.cos t ^ 4 * a ^ 2) := by
  let g : ℝ → ℝ := fun lam ↦ (lam * a) / √((1 - lam) * (1 - lam ^ 2 * a ^ 2))
  let h : ℝ → ℝ := fun t ↦ (Real.cos t ^ 3 * a) / √(1 - Real.cos t ^ 4 * a ^ 2)
  have hcont_h : Continuous h := by
    refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun t ↦ ?_
    have h1 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
    have hpos : 0 < 1 - Real.cos t ^ 4 * a ^ 2 := by
      have ha2 : a ^ 2 < 1 := by
        have := sq_lt_sq' (abs_lt.mp ha).1 (abs_lt.mp ha).2
        simpa using this
      have hc4 : Real.cos t ^ 4 ≤ 1 := by nlinarith [h1, sq_nonneg (Real.cos t)]
      nlinarith [sq_nonneg (Real.cos t ^ 2), sq_nonneg a]
    exact (Real.sqrt_pos.mpr hpos).ne'
  have heq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (π / 2),
      ∫ lam in (0 : ℝ)..(Real.cos ε ^ 2), g lam = 2 * ∫ t in ε..(π / 2), h t := by
    intro ε hε
    let φ : ℝ → ℝ := fun t ↦ Real.cos t ^ 2
    let φ' : ℝ → ℝ := fun t ↦ -2 * Real.cos t * Real.sin t
    have hφ_deriv : ∀ t ∈ Set.uIcc ε (π / 2), HasDerivAt φ (φ' t) t := by
      intro t _
      have hp : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2)
          ((2 : ℕ) * Real.cos t ^ (2 - 1) * (-Real.sin t)) t :=
        (Real.hasDerivAt_cos t).fun_pow 2
      refine hp.congr_deriv ?_
      dsimp [φ']; norm_num
    have hφ'_cont : ContinuousOn φ' (Set.uIcc ε (π / 2)) := by
      dsimp [φ']; fun_prop
    have hg_cont : ContinuousOn g (φ '' Set.uIcc ε (π / 2)) := by
      rintro lam ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le hε.2.le] at ht
      have ht_Icc : t ∈ Set.Icc 0 π := ⟨by linarith [hε.1, ht.1], by linarith [ht.2, Real.pi_pos]⟩
      have hcos_lt : Real.cos t < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ht_Icc (by linarith [hε.1, ht.1])
      rw [Real.cos_zero] at hcos_lt
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, ht.1, Real.pi_pos], ht.2⟩
      have hlam_lt : φ t < 1 := by dsimp [φ]; nlinarith
      have h1_pos : 0 < 1 - φ t := sub_pos.mpr hlam_lt
      have h2_pos : 0 < 1 - φ t ^ 2 * a ^ 2 :=
        one_sub_sq_mul_sq_pos ha (by dsimp [φ]; linarith [sq_nonneg (Real.cos t)]) hlam_lt.le
      have hrad_ne : √((1 - φ t) * (1 - φ t ^ 2 * a ^ 2)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos h1_pos h2_pos)).ne'
      have hc : ContinuousAt g (φ t) := by
        dsimp [g]
        exact ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop)) hrad_ne
      exact hc.continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
    have hsimp : ∫ t in ε..(π / 2), (g ∘ φ) t * φ' t = -2 * ∫ t in ε..(π / 2), h t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hε.2.le] at ht
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1, ht.1]) (by linarith [ht.2, Real.pi_pos])
      have h2_pos : 0 < 1 - Real.cos t ^ 4 * a ^ 2 := by
        have h1 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
        have ha2 : a ^ 2 < 1 := by
          have := sq_lt_sq' (abs_lt.mp ha).1 (abs_lt.mp ha).2; simpa using this
        have hc4 : Real.cos t ^ 4 ≤ 1 := by nlinarith [h1, sq_nonneg (Real.cos t)]
        nlinarith [sq_nonneg (Real.cos t ^ 2), sq_nonneg a]
      have hpow : φ t ^ 2 = Real.cos t ^ 4 := by dsimp [φ]; ring
      dsimp [g, h, φ, φ', Function.comp_apply]
      rw [show (1 - Real.cos t ^ 2) * (1 - (Real.cos t ^ 2) ^ 2 * a ^ 2) =
          Real.sin t ^ 2 * (1 - Real.cos t ^ 4 * a ^ 2) by
        rw [← hpow, show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by
          linarith [Real.sin_sq_add_cos_sq t]]]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin_pos.le]
      field_simp [hsin_pos.ne', (Real.sqrt_pos.mpr h2_pos).ne']
    rw [hsimp] at hcomp
    have hpi2 : φ (π / 2) = 0 := by dsimp [φ]; simp [Real.cos_pi_div_two]
    rw [hpi2, intervalIntegral.integral_symm 0 (φ ε)] at hcomp
    dsimp [φ] at hcomp
    linarith
  have hlhs_tend : Tendsto (fun ε : ℝ ↦ ∫ lam in (0 : ℝ)..(Real.cos ε ^ 2), g lam)
      (𝓝[>] 0) (𝓝 (meniscusIntegral a)) := by
    have hcont_prim : ContinuousOn (fun u : ℝ ↦ ∫ lam in (0 : ℝ)..u, g lam) (Set.uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' (meniscusIntegrand_intervalIntegrable ha)
        (Set.left_mem_uIcc)
    have hc1 : ContinuousWithinAt (fun u : ℝ ↦ ∫ lam in (0 : ℝ)..u, g lam) (Set.uIcc 0 1) 1 :=
      hcont_prim 1 Set.right_mem_uIcc
    have hcos_tend : Tendsto (fun ε : ℝ ↦ Real.cos ε ^ 2) (𝓝[>] 0) (𝓝[Set.uIcc 0 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hca : ContinuousAt (fun ε : ℝ ↦ Real.cos ε ^ 2) 0 := by fun_prop
        simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε _
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨sq_nonneg _, Real.cos_sq_le_one ε⟩
    have hcomp := hc1.tendsto.comp hcos_tend
    simpa [meniscusIntegral_apply, g, Function.comp_def] using hcomp
  have hrhs_tend : Tendsto (fun ε : ℝ ↦ 2 * ∫ t in ε..(π / 2), h t)
      (𝓝[>] 0) (𝓝 (2 * ∫ t in (0 : ℝ)..(π / 2), h t)) := by
    have hint_all : ∀ x y : ℝ, IntervalIntegrable h volume x y :=
      fun x y ↦ hcont_h.intervalIntegrable x y
    have hcont_left : Continuous fun ε : ℝ ↦ ∫ t in ε..(π / 2), h t := by
      have : (fun ε : ℝ ↦ ∫ t in ε..(π / 2), h t) = fun ε ↦ -∫ t in (π / 2)..ε, h t := by
        ext ε; exact intervalIntegral.integral_symm _ _
      rw [this]
      exact (intervalIntegral.continuous_primitive hint_all (π / 2)).neg
    have hca : ContinuousAt (fun ε : ℝ ↦ 2 * ∫ t in ε..(π / 2), h t) 0 :=
      (continuous_const.mul hcont_left).continuousAt
    exact hca.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      ∫ lam in (0 : ℝ)..(Real.cos ε ^ 2), g lam = 2 * ∫ t in ε..(π / 2), h t := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε using heq_eps ε hε
  exact tendsto_nhds_unique (hlhs_tend.congr' hev) hrhs_tend

private lemma integral_meniscusDeriv_eq_neg_neck_mul_trig
    {ρ g σ ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ)) :
    ∫ z in (0 : ℝ)..D, meniscusDeriv ρ g σ ϑ z =
      -D * ∫ t in (0 : ℝ)..(π / 2),
        (Real.cos t ^ 3 * Real.cos ϑ) / √(1 - Real.cos t ^ 4 * Real.cos ϑ ^ 2) := by
  let a := Real.cos ϑ
  let H := √((2 * σ / (ρ * g)) * (1 + a))
  have ha_pos : 0 < a := cos_pos_of_Ioo hϑ0 hϑ1
  have hD_nn : 0 ≤ D := by rw [hD]; positivity
  have hD_lt : D < H := by
    rw [hD]; dsimp [H]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [show 0 < 2 * σ / (ρ * g) by positivity])
  have hD_sq : D ^ 2 = (2 * σ / (ρ * g)) * a := by
    rw [hD, Real.sq_sqrt (by positivity)]
  let f : ℝ → ℝ := fun t ↦ D * Real.sin t
  let f' : ℝ → ℝ := fun t ↦ D * Real.cos t
  have hf_deriv : ∀ t ∈ Set.uIcc 0 (π / 2), HasDerivAt f (f' t) t := by
    intro t _; exact (Real.hasDerivAt_sin t).const_mul D
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 (π / 2)) := by dsimp [f']; fun_prop
  have hm_cont : ContinuousOn (meniscusDeriv ρ g σ ϑ) (f '' Set.uIcc 0 (π / 2)) := by
    refine (continuousOn_meniscusDeriv_Ioo hρ hg hσ hϑ0 hϑ1.le (rfl : H = _)).mono ?_
    rintro z ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le (by positivity)] at ht
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hsin_le : Real.sin t ≤ 1 := Real.sin_le_one t
    have hfz_nn : 0 ≤ D * Real.sin t := mul_nonneg hD_nn hsin_nn
    have hfz_le : D * Real.sin t ≤ D := mul_le_of_le_one_right hD_nn hsin_le
    exact ⟨by linarith, lt_of_le_of_lt hfz_le hD_lt⟩
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hm_cont
  have hf0 : f 0 = 0 := by dsimp [f]; simp
  have hfpi2 : f (π / 2) = D := by dsimp [f]; simp
  rw [hf0, hfpi2] at hcomp
  rw [← hcomp]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hcoeff : ρ * g / (2 * σ) * D ^ 2 = a := by
    rw [hD_sq]; field_simp [hρ.ne', hg.ne', hσ.ne']
  have hu_eq : ρ * g / (2 * σ) * (D * Real.sin t) ^ 2 - a = -(Real.cos t ^ 2 * a) := by
    calc ρ * g / (2 * σ) * (D * Real.sin t) ^ 2 - a
        = (ρ * g / (2 * σ) * D ^ 2) * Real.sin t ^ 2 - a := by ring
      _ = a * Real.sin t ^ 2 - a := by rw [hcoeff]
      _ = -(1 - Real.sin t ^ 2) * a := by ring
      _ = -(Real.cos t ^ 2 * a) := by
        rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
        ring
  dsimp [f, f', Function.comp_apply]
  rw [meniscusDeriv_apply]
  change (ρ * g / (2 * σ) * (D * Real.sin t) ^ 2 - a) /
      √(1 - (ρ * g / (2 * σ) * (D * Real.sin t) ^ 2 - a) ^ 2) * (D * Real.cos t) =
    -D * (Real.cos t ^ 3 * a / √(1 - Real.cos t ^ 4 * a ^ 2))
  rw [hu_eq]
  have hsq_eq : 1 - (-(Real.cos t ^ 2 * a)) ^ 2 = 1 - Real.cos t ^ 4 * a ^ 2 := by ring
  rw [hsq_eq]
  ring

end Helpers

/-- **Pinch-off width formula (`Cantilever_meniscus.tex:278-291`)**:
at pinch-off `meniscusCurve ρ g σ W ϑ D = 0` (`0 < \vartheta < \pi/2`),
`W = (D / 2) * meniscusIntegral (Real.cos ϑ)`. -/
theorem width_eq_half_neck_mul_meniscusIntegral
    {ρ g σ W ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    W = (D / 2) * meniscusIntegral (Real.cos ϑ) := by
  have hw := pinchoff_width_eq_neg_integral hpinch
  have h1 := integral_meniscusDeriv_eq_neg_neck_mul_trig hρ hg hσ hϑ0 hϑ1 hD
  have h2 := meniscusIntegral_eq_two_mul_trig (abs_cos_lt_one_of_Ioo hϑ0 hϑ1)
  rw [h1] at hw
  rw [h2]
  linarith

/-- Positivity of `meniscusIntegral a` for `0 < a < 1`. -/
theorem meniscusIntegral_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < meniscusIntegral a := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  rw [meniscusIntegral_apply]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (meniscusIntegrand_intervalIntegrable ha_abs) ?_ zero_lt_one
  intro lam hlam
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
  have h2 : 0 < 1 - lam ^ 2 * a ^ 2 :=
    one_sub_sq_mul_sq_pos ha_abs (by linarith [hlam.1]) hlam.2.le
  exact div_pos (mul_pos hlam.1 ha0) (Real.sqrt_pos.mpr (mul_pos h1 h2))

/-- **Repaired `\eqref{int}` (`Cantilever_meniscus.tex:303`)**:
under pinch-off `meniscusCurve ρ g σ W ϑ D = 0` (`0 < \vartheta < \pi/2`),
`(2 * W / H) * \sqrt{(1 + \cos \vartheta) / \cos \vartheta} =`
`meniscusIntegral (\cos \vartheta)`. -/
theorem pinchoff_integral_repaired
    {ρ g σ W H ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    (2 * W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) = meniscusIntegral (Real.cos ϑ) := by
  have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ0 hϑ1
  have h1cos_pos : 0 < 1 + Real.cos ϑ := by linarith
  have hc_pos : 0 < 2 * σ / (ρ * g) := by positivity
  have hw := width_eq_half_neck_mul_meniscusIntegral hρ hg hσ hϑ0 hϑ1 hD hpinch
  have hD_eq : D = √(2 * σ / (ρ * g)) * √(Real.cos ϑ) := by
    rw [hD, Real.sqrt_mul hc_pos.le]
  have hH_eq : H = √(2 * σ / (ρ * g)) * √(1 + Real.cos ϑ) := by
    rw [hH, Real.sqrt_mul hc_pos.le]
  have hsqrt_div : √((1 + Real.cos ϑ) / Real.cos ϑ) = √(1 + Real.cos ϑ) / √(Real.cos ϑ) :=
    Real.sqrt_div h1cos_pos.le _
  have hc_sqrt_ne : √(2 * σ / (ρ * g)) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hcos_sqrt_ne : √(Real.cos ϑ) ≠ 0 := (Real.sqrt_pos.mpr hcos_pos).ne'
  have h1cos_sqrt_ne : √(1 + Real.cos ϑ) ≠ 0 := (Real.sqrt_pos.mpr h1cos_pos).ne'
  rw [hw, hsqrt_div]
  calc (2 * (D / 2 * meniscusIntegral (Real.cos ϑ)) / H) *
        (√(1 + Real.cos ϑ) / √(Real.cos ϑ))
      = (D / H) * (√(1 + Real.cos ϑ) / √(Real.cos ϑ)) * meniscusIntegral (Real.cos ϑ) := by
        ring
    _ = ((√(2 * σ / (ρ * g)) * √(Real.cos ϑ)) /
          (√(2 * σ / (ρ * g)) * √(1 + Real.cos ϑ))) *
          (√(1 + Real.cos ϑ) / √(Real.cos ϑ)) * meniscusIntegral (Real.cos ϑ) := by
        rw [hD_eq, hH_eq]
    _ = meniscusIntegral (Real.cos ϑ) := by
        field_simp [hc_sqrt_ne, hcos_sqrt_ne, h1cos_sqrt_ne]

/-- **Refutation of literal `\eqref{int}` (`Cantilever_meniscus.tex:303`)**:
for every valid pinch-off configuration (`ρ, g, σ, W > 0`, `0 < \vartheta < \pi/2`),
the literal equation `(W / H) * \sqrt{(1 + \cos \vartheta) / \cos \vartheta} = I(\cos \vartheta)`
is false because the left-hand side omits a factor of `2`. -/
theorem literal_pinchoff_integral_false
    {ρ g σ W H ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hW : 0 < W)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    (W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) ≠ meniscusIntegral (Real.cos ϑ) := by
  have hrep := pinchoff_integral_repaired hρ hg hσ hϑ0 hϑ1 hD hH hpinch
  have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ0 hϑ1
  have hH_pos : 0 < H := by rw [hH]; positivity
  have hpos : 0 < (W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) :=
    mul_pos (div_pos hW hH_pos) (Real.sqrt_pos.mpr (div_pos (by linarith) hcos_pos))
  intro hlit
  have h2 : 2 * ((W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ)) =
      (W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) := by
    calc 2 * ((W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ))
        = (2 * W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) := by ring
      _ = meniscusIntegral (Real.cos ϑ) := hrep
      _ = (W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) := hlit.symm
  linarith

/-! ### 2. Generalized Hypergeometric `₃F₂` Representation (`Cantilever_meniscus.tex:314`) -/

section HypergeometricHelpers

open Finset Polynomial

private lemma ring_choose_one_half_add_sub_one (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n =
      (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) := by
  rw [← Ring.multichoose_eq]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hns := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hns
  exact (eq_div_iff hfac).mpr (by linarith)

private lemma beta_two_mul_add_two_one_half (n : ℕ) :
    ProbabilityTheory.beta (2 * (n : ℝ) + 2) (1 / 2) =
      (4 / 3 : ℝ) * (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (3 / 2) /
        ((ascPochhammer ℝ n).eval (5 / 4) * (ascPochhammer ℝ n).eval (7 / 4)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, ascPochhammer_zero, eval_one, mul_one, div_one]
    have h1 : ProbabilityTheory.beta 1 (1 / 2 : ℝ) = 2 := by
      rw [ProbabilityTheory.beta_one_left (by norm_num)]; norm_num
    have h2 : ProbabilityTheory.beta (1 + 1 : ℝ) (1 / 2 : ℝ) =
        (1 / (1 + 1 / 2 : ℝ)) * ProbabilityTheory.beta 1 (1 / 2 : ℝ) :=
      ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num)
    rw [show ProbabilityTheory.beta (2 : ℝ) (1 / 2 : ℝ) =
      ProbabilityTheory.beta (1 + 1 : ℝ) (1 / 2 : ℝ) by norm_num, h2, h1]
    norm_num
  | succ n ih =>
    have hstep1 : ProbabilityTheory.beta (2 * (n : ℝ) + 3) (1 / 2) =
        (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 5 / 2) *
          ProbabilityTheory.beta (2 * (n : ℝ) + 2) (1 / 2) := by
      have h := ProbabilityTheory.beta_add_one_left (a := 2 * (n : ℝ) + 2) (b := 1 / 2)
        (by positivity) (by positivity)
      convert h using 2 <;> ring
    have hstep2 : ProbabilityTheory.beta (2 * ((n + 1 : ℕ) : ℝ) + 2) (1 / 2) =
        (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 7 / 2) *
          ProbabilityTheory.beta (2 * (n : ℝ) + 3) (1 / 2) := by
      have h := ProbabilityTheory.beta_add_one_left (a := 2 * (n : ℝ) + 3) (b := 1 / 2)
        (by positivity) (by positivity)
      push_cast
      convert h using 2 <;> ring
    have hp1 : (ascPochhammer ℝ (n + 1)).eval (1 : ℝ) = (ascPochhammer ℝ n).eval 1 * (1 + n) :=
      ascPochhammer_succ_eval n 1
    have hp2 : (ascPochhammer ℝ (n + 1)).eval (3 / 2 : ℝ) =
        (ascPochhammer ℝ n).eval (3 / 2) * (3 / 2 + n) :=
      ascPochhammer_succ_eval n (3 / 2)
    have hp3 : (ascPochhammer ℝ (n + 1)).eval (5 / 4 : ℝ) =
        (ascPochhammer ℝ n).eval (5 / 4) * (5 / 4 + n) :=
      ascPochhammer_succ_eval n (5 / 4)
    have hp4 : (ascPochhammer ℝ (n + 1)).eval (7 / 4 : ℝ) =
        (ascPochhammer ℝ n).eval (7 / 4) * (7 / 4 + n) :=
      ascPochhammer_succ_eval n (7 / 4)
    have hpos3 : (ascPochhammer ℝ n).eval (5 / 4 : ℝ) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩; linarith
    have hpos4 : (ascPochhammer ℝ n).eval (7 / 4 : ℝ) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩; linarith
    rw [hstep2, hstep1, ih, hp1, hp2, hp3, hp4]
    have hd1 : (2 * (n : ℝ) + 5 / 2) ≠ 0 := by positivity
    have hd2 : (2 * (n : ℝ) + 7 / 2) ≠ 0 := by positivity
    have hd3 : (5 / 4 + (n : ℝ)) ≠ 0 := by positivity
    have hd4 : (7 / 4 + (n : ℝ)) ≠ 0 := by positivity
    field_simp [hpos3, hpos4, hd1, hd2, hd3, hd4]
    ring

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma generalizedCoeff_three_two_nonneg (a : ℝ) (n : ℕ) :
    0 ≤ Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (a ^ 2) n := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 : 0 < (ascPochhammer ℝ n).eval (1 / 2) := ascPochhammer_eval_pos_of_pos (by norm_num) n
  have h2 : 0 < (ascPochhammer ℝ n).eval 1 := ascPochhammer_eval_pos_of_pos one_pos n
  have h3 : 0 < (ascPochhammer ℝ n).eval (3 / 2) := ascPochhammer_eval_pos_of_pos (by norm_num) n
  have h4 : 0 < (ascPochhammer ℝ n).eval (5 / 4) := ascPochhammer_eval_pos_of_pos (by norm_num) n
  have h5 : 0 < (ascPochhammer ℝ n).eval (7 / 4) := ascPochhammer_eval_pos_of_pos (by norm_num) n
  positivity

private lemma hasSum_meniscus_series {a : ℝ} (ha : |a| < 1) :
    HasSum
      (fun n : ℕ ↦ (4 * a / 3) *
        Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (a ^ 2) n)
      (meniscusIntegral a) := by
  have ha2_lt : |a ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg a) ha (by norm_num)
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let c : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) * a ^ (2 * n + 1)
  let F : ℕ → ℝ → ℝ := fun n lam ↦ c n * (lam ^ (2 * n + 1) * (1 - lam) ^ (-(1 / 2 : ℝ)))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hint : IntegrableOn
        (fun lam : ℝ ↦ lam ^ ((2 * (n : ℝ) + 2) - 1) * (1 - lam) ^ ((1 / 2 : ℝ) - 1))
        (Set.Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, by norm_num⟩
    have hcongr : IntegrableOn
        (fun lam : ℝ ↦ lam ^ (2 * n + 1) * (1 - lam) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) := by
      refine hint.congr_fun (fun lam _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [show (2 * (n : ℝ) + 2) - 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    exact hcongr.const_mul (c n)
  have h_binom_sum :
      Summable (fun n : ℕ ↦ Ring.choose ((1 / 2 : ℝ) + n - 1) n * (a ^ 2) ^ n) := by
    have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum_sub
      (y := a ^ 2) (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
        simpa [Real.norm_eq_abs] using ha2_lt)
    refine hs.summable.congr fun n ↦ ?_
    rw [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hF_sum : Summable fun n : ℕ ↦ ∫ lam, ‖F n lam‖ ∂μ := by
    have hbound_sum : Summable
        (fun n : ℕ ↦ (2 * |a|) * (Ring.choose ((1 / 2 : ℝ) + n - 1) n * (a ^ 2) ^ n)) :=
      h_binom_sum.mul_left (2 * |a|)
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      hbound_sum
    have hint_one : IntegrableOn (fun lam : ℝ ↦ (1 - lam) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) := by
      have hint : IntegrableOn
          (fun lam : ℝ ↦ lam ^ ((1 : ℝ) - 1) * (1 - lam) ^ ((1 / 2 : ℝ) - 1)) (Set.Ioo 0 1) :=
        TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨one_pos, by norm_num⟩
      refine hint.congr_fun (fun lam _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [sub_self, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    have hint_val : ∫ lam in Set.Ioo (0 : ℝ) 1, (1 - lam) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := (1 : ℝ)) (b := 1 / 2)
        one_pos (by norm_num)
      have hb1 : ProbabilityTheory.beta 1 (1 / 2 : ℝ) = 2 := by
        rw [ProbabilityTheory.beta_one_left (by norm_num)]; norm_num
      rw [hb1] at hb
      refine (intervalIntegral.integral_congr fun lam _ ↦ ?_).trans hb
      rw [sub_self, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    have hnorm_le : ∀ᵐ lam ∂μ,
        ‖F n lam‖ ≤ (|c n|) * (1 - lam) ^ (-(1 / 2 : ℝ)) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with lam hlam
      have hlam_pow_nn : 0 ≤ lam ^ (2 * n + 1) := pow_nonneg hlam.1.le _
      have hlam_pow_le : lam ^ (2 * n + 1) ≤ 1 := pow_le_one₀ hlam.1.le hlam.2.le
      have h1m_nn : 0 ≤ (1 - lam) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.mpr hlam.2).le _
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul (lam ^ (2 * n + 1)), abs_of_nonneg hlam_pow_nn,
        abs_of_nonneg h1m_nn]
      calc |c n| * (lam ^ (2 * n + 1) * (1 - lam) ^ (-(1 / 2 : ℝ)))
          ≤ |c n| * (1 * (1 - lam) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = |c n| * (1 - lam) ^ (-(1 / 2 : ℝ)) := by ring
    have hcn_eq : |c n| = |a| * (Ring.choose ((1 / 2 : ℝ) + n - 1) n * (a ^ 2) ^ n) := by
      have hpoch_nn : 0 ≤ (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) := by
        have := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) n
        positivity
      dsimp [c]
      rw [ring_choose_one_half_add_sub_one, abs_mul, abs_of_nonneg hpoch_nn, abs_pow, pow_add,
        pow_one, pow_mul, ← abs_pow a 2, abs_of_nonneg (sq_nonneg a)]
      ring
    calc ∫ lam, ‖F n lam‖ ∂μ
        ≤ ∫ lam, |c n| * (1 - lam) ^ (-(1 / 2 : ℝ)) ∂μ :=
          integral_mono_ae (hF_int n).norm (hint_one.const_mul _) hnorm_le
      _ = |c n| * ∫ lam in Set.Ioo (0 : ℝ) 1, (1 - lam) ^ (-(1 / 2 : ℝ)) :=
          integral_const_mul _ _
      _ = (2 * |a|) * (Ring.choose ((1 / 2 : ℝ) + n - 1) n * (a ^ 2) ^ n) := by
          rw [hint_val, hcn_eq]; ring
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have h_eval_int : ∀ n : ℕ, ∫ lam, F n lam ∂μ =
      (4 * a / 3) *
        Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (a ^ 2) n := by
    intro n
    have hint_beta : ∫ lam, lam ^ (2 * n + 1) * (1 - lam) ^ (-(1 / 2 : ℝ)) ∂μ =
        ProbabilityTheory.beta (2 * (n : ℝ) + 2) (1 / 2) := by
      dsimp [μ]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := 2 * (n : ℝ) + 2) (b := 1 / 2)
        (by positivity) (by norm_num)
      refine (intervalIntegral.integral_congr fun lam _ ↦ ?_).trans hb
      rw [show (2 * (n : ℝ) + 2) - 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
    dsimp [F]
    rw [integral_const_mul, hint_beta, beta_two_mul_add_two_one_half]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp [c]
    rw [pow_add, pow_one, pow_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h4 : (ascPochhammer ℝ n).eval (5 / 4 : ℝ) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by norm_num) n).ne'
    have h5 : (ascPochhammer ℝ n).eval (7 / 4 : ℝ) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by norm_num) n).ne'
    field_simp [hfac, h4, h5]
  have h_sum_pt : ∫ lam, (∑' n : ℕ, F n lam) ∂μ = meniscusIntegral a := by
    rw [meniscusIntegral_apply, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun lam hlam ↦ ?_
    have hx : lam ^ 2 * a ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs, abs_mul, abs_pow]
      have hlam2 : |lam| ^ 2 < 1 := by
        rw [abs_of_pos hlam.1]; nlinarith [hlam.1, hlam.2]
      nlinarith [sq_nonneg |lam|, sq_nonneg a]
    have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum_sub hx
    have hs' : HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) *
        (lam ^ 2 * a ^ 2) ^ n) (1 / √(1 - lam ^ 2 * a ^ 2)) := by
      rw [Real.sqrt_eq_rpow]
      refine hs.congr_fun fun n ↦ ?_
      rw [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        ring_choose_one_half_add_sub_one]
    have hs_mul := hs'.mul_left ((lam * a) / √(1 - lam))
    have hF_eq : (fun n : ℕ ↦ ((lam * a) / √(1 - lam)) *
        (((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) * (lam ^ 2 * a ^ 2) ^ n)) =
        fun n ↦ F n lam := by
      ext n
      have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg h1.le]
      dsimp [F, c]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
    rw [hF_eq] at hs_mul
    rw [hs_mul.tsum_eq]
    have h1 : 0 ≤ 1 - lam := (sub_pos.mpr hlam.2).le
    rw [Real.sqrt_mul h1]
    ring
  rw [h_sum_pt] at hsum_int
  exact hsum_int.congr_fun fun n ↦ (h_eval_int n).symm

end HypergeometricHelpers

/-- **Hypergeometric representation of `meniscusIntegral` (`Cantilever_meniscus.tex:314`)**:
for `|a| < 1`,
`meniscusIntegral a = (4 * a / 3) * ₃F₂(1/2, 1, 3/2; 5/4, 7/4; a^2)`. -/
theorem meniscusIntegral_eq_generalized_three_two {a : ℝ} (ha : |a| < 1) :
    meniscusIntegral a =
      (4 * a / 3) * Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (a ^ 2) := by
  have hs := hasSum_meniscus_series ha
  rw [← hs.tsum_eq, tsum_mul_left, Hypergeometric.generalized_def]

/-- Strict positivity of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; a^2)` for `|a| < 1`. -/
theorem generalized_three_two_pos_of_abs_lt_one {a : ℝ} (ha : |a| < 1) :
    0 < Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (a ^ 2) := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Hypergeometric.generalized_zero]
  · have hsum : Summable
        (Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (a ^ 2)) := by
      have hs := (hasSum_meniscus_series ha).summable.mul_left ((4 * a / 3)⁻¹)
      have hc : (4 * a / 3 : ℝ) ≠ 0 := by positivity
      refine hs.congr fun n ↦ ?_
      field_simp [hc]
    rw [Hypergeometric.generalized_def]
    have hle := hsum.le_tsum 0 (fun n _ ↦ generalizedCoeff_three_two_nonneg a n)
    rw [Hypergeometric.generalizedCoeff_zero] at hle
    linarith

/-! ### 3. Repaired `\eqref{formula}`, `\eqref{hyper}`, Remark 2, and Parameter Inversion -/

/-- Exact integral form of `heightWidthFactor ϑ` on `(0, π / 2)`:
`heightWidthFactor ϑ =`
`2 * \sqrt{(1 + \cos \vartheta) / \cos \vartheta} / meniscusIntegral (\cos \vartheta)`. -/
theorem heightWidthFactor_eq_div_meniscusIntegral {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo 0 (π / 2)) :
    heightWidthFactor ϑ =
      2 * √((1 + Real.cos ϑ) / Real.cos ϑ) / meniscusIntegral (Real.cos ϑ) := by
  have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ.1 hϑ.2
  have ha_abs : |Real.cos ϑ| < 1 := abs_cos_lt_one_of_Ioo hϑ.1 hϑ.2
  have h32_pos := generalized_three_two_pos_of_abs_lt_one ha_abs
  have hm := meniscusIntegral_eq_generalized_three_two ha_abs
  rw [heightWidthFactor_apply, hm]
  have hsqrt : √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) =
      √((1 + Real.cos ϑ) / Real.cos ϑ) / Real.cos ϑ := by
    rw [show (1 + Real.cos ϑ) / Real.cos ϑ ^ 3 =
        ((1 + Real.cos ϑ) / Real.cos ϑ) / (Real.cos ϑ ^ 2) by ring,
      Real.sqrt_div (div_nonneg (by linarith) hcos_pos.le), Real.sqrt_sq hcos_pos.le]
  rw [hsqrt]
  field_simp [hcos_pos.ne', h32_pos.ne']
  ring

/-- **Repaired `\eqref{formula}` (`Cantilever_meniscus.tex:324`)**:
at pinch-off `meniscusCurve ρ g σ W ϑ D = 0` (`0 < \vartheta < \pi/2`),
`\mathcal{H} = \mathcal{F}(\vartheta) W`. -/
theorem height_eq_heightWidthFactor_mul_width
    {ρ g σ W H ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    H = heightWidthFactor ϑ * W := by
  have hH_pos : 0 < H := by rw [hH]; have := cos_pos_of_Ioo hϑ0 hϑ1; positivity
  have hm_pos : 0 < meniscusIntegral (Real.cos ϑ) :=
    meniscusIntegral_pos (cos_pos_of_Ioo hϑ0 hϑ1) (cos_lt_one_of_Ioo hϑ0 hϑ1)
  have hrep := pinchoff_integral_repaired hρ hg hσ hϑ0 hϑ1 hD hH hpinch
  rw [heightWidthFactor_eq_div_meniscusIntegral ⟨hϑ0, hϑ1⟩]
  have heq : 2 * √((1 + Real.cos ϑ) / Real.cos ϑ) * W =
      meniscusIntegral (Real.cos ϑ) * H := by
    have := congrArg (· * H) hrep
    field_simp [hH_pos.ne'] at this ⊢
    linarith
  field_simp [hm_pos.ne']
  linarith

/-- **Repaired `\eqref{hyper}` (`Cantilever_meniscus.tex:353`)**:
under pinch-off `meniscusCurve ρ g σ W ϑ D = 0` (`0 < \vartheta < \pi/2`),
`₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2 \vartheta) \sqrt{\cos^3 \vartheta / (1 + \cos \vartheta)} =`
`(3 W) / (2 H)`. -/
theorem hyper_pinchoff_repaired
    {ρ g σ W H ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) *
        √(Real.cos ϑ ^ 3 / (1 + Real.cos ϑ)) = (3 * W) / (2 * H) := by
  have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ0 hϑ1
  have h1cos_pos : 0 < 1 + Real.cos ϑ := by linarith
  have hH_pos : 0 < H := by rw [hH]; positivity
  have h32_pos := generalized_three_two_pos_of_abs_lt_one (abs_cos_lt_one_of_Ioo hϑ0 hϑ1)
  have hf := height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ0 hϑ1 hD hH hpinch
  rw [heightWidthFactor_apply] at hf
  have hsqrt_inv : √(Real.cos ϑ ^ 3 / (1 + Real.cos ϑ)) =
      (√((1 + Real.cos ϑ) / Real.cos ϑ ^ 3))⁻¹ := by
    rw [Real.sqrt_div (pow_nonneg hcos_pos.le 3), Real.sqrt_div h1cos_pos.le, inv_div]
  have hsqrt_ne : √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos h1cos_pos (pow_pos hcos_pos 3))).ne'
  rw [hsqrt_inv]
  field_simp [hH_pos.ne', h32_pos.ne', hsqrt_ne] at hf ⊢
  linarith

/-- **Refutation of literal `\eqref{formula}` (`Cantilever_meniscus.tex:324`)**:
for every valid pinch-off configuration (`ρ, g, σ, W > 0`, `0 < \vartheta < \pi/2`),
the literal `3 / 4` coefficient in `\eqref{formula}` does not yield `\mathcal{H}`. -/
theorem literal_formula_false
    {ρ g σ W H ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hW : 0 < W)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    H ≠ (3 / 4) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) * W := by
  have hH_pos : 0 < H := by rw [hH]; have := cos_pos_of_Ioo hϑ0 hϑ1; positivity
  have hrep := height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ0 hϑ1 hD hH hpinch
  rw [heightWidthFactor_apply] at hrep
  intro hlit
  have hratio_pos : 0 < H / W := div_pos hH_pos hW
  have hratio1 : H / W =
      (3 / 2) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) := by
    field_simp [hW.ne'] at hrep ⊢; linarith
  have hratio2 : H / W =
      (3 / 4) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) := by
    field_simp [hW.ne'] at hlit ⊢; linarith
  have h2 : H / W = 2 * (H / W) := by
    calc H / W = (3 / 2) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
          Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4]
            (Real.cos ϑ ^ 2) := hratio1
      _ = 2 * ((3 / 4) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
          Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4]
            (Real.cos ϑ ^ 2)) := by ring
      _ = 2 * (H / W) := by rw [← hratio2]
  linarith

/-- **Refutation of literal `\eqref{hyper}` (`Cantilever_meniscus.tex:353`)**:
for every valid pinch-off configuration (`ρ, g, σ, W > 0`, `0 < \vartheta < \pi/2`),
the literal right-hand side `(3 * W) / (4 * \mathcal{H})` is false. -/
theorem literal_hyper_false
    {ρ g σ W H ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hW : 0 < W)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) *
        √(Real.cos ϑ ^ 3 / (1 + Real.cos ϑ)) ≠ (3 * W) / (4 * H) := by
  have hH_pos : 0 < H := by rw [hH]; have := cos_pos_of_Ioo hϑ0 hϑ1; positivity
  have hrep := hyper_pinchoff_repaired hρ hg hσ hϑ0 hϑ1 hD hH hpinch
  intro hlit
  have hpos : 0 < (3 * W) / (4 * H) := by positivity
  have h2 : (3 * W) / (2 * H) = 2 * ((3 * W) / (4 * H)) := by ring
  linarith

/-- **Exact near-wetting integral**:
for `0 < ε < 1`, `\int_0^{1-\varepsilon} u / (1 - u)\,du = \varepsilon - 1 - \ln \varepsilon`. -/
theorem integral_one_sub_div_one_sub_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ u in (0 : ℝ)..(1 - ε), u / (1 - u) = ε - 1 - Real.log ε := by
  have hle : (0 : ℝ) ≤ 1 - ε := sub_nonneg.mpr hε1.le
  have hint : IntervalIntegrable (fun u : ℝ ↦ u / (1 - u)) volume 0 (1 - ε) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle fun u hu ↦ ?_
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    exact (ContinuousAt.div continuousAt_id
      (continuousAt_const.sub continuousAt_id) h1u).continuousWithinAt
  have hderiv : ∀ u ∈ Set.uIcc 0 (1 - ε),
      HasDerivAt (fun t : ℝ ↦ -t - Real.log (1 - t)) (u / (1 - u)) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - u)) u := by
      refine ((Real.hasDerivAt_log h1u).comp u ((hasDerivAt_id u).const_sub 1)).congr_deriv ?_
      ring
    refine ((hasDerivAt_id u).neg.sub hlog).congr_deriv ?_
    field_simp [h1u]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_zero, neg_zero, Real.log_one, sub_sub_cancel]
  ring

/-- **Logarithmic divergence of the near-wetting integral**:
`\lim_{\varepsilon \to 0^+} \int_0^{1-\varepsilon} u / (1 - u)\,du = +\infty`. -/
theorem tendsto_integral_one_sub_div_one_sub_atTop :
    Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..(1 - ε), u / (1 - u)) (𝓝[>] 0) atTop := by
  have hneg_log : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlin : Tendsto (fun ε : ℝ ↦ ε - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ε - (1 : ℝ)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun ε : ℝ ↦ (ε - 1) + (-Real.log ε)) (𝓝[>] 0) atTop :=
    (Filter.Tendsto.atTop_add hneg_log hlin).congr (fun ε ↦ add_comm _ _)
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      (ε - 1) + (-Real.log ε) = ∫ u in (0 : ℝ)..(1 - ε), u / (1 - u) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [integral_one_sub_div_one_sub_eq hε.1 hε.2]
    ring
  exact hsum.congr' hev

/-- Continuity of `heightWidthFactor` on `(0, π / 2)`. -/
theorem continuousOn_heightWidthFactor :
    ContinuousOn heightWidthFactor (Set.Ioo 0 (π / 2)) := by
  have hcont_m : ContinuousOn meniscusIntegral (Set.Ioo (-1) 1) := by
    have hm_eq : Set.EqOn meniscusIntegral
        (fun a ↦ 2 * ∫ t in (0 : ℝ)..(π / 2),
          (Real.cos t ^ 3 * a) / √(1 - Real.cos t ^ 4 * a ^ 2)) (Set.Ioo (-1) 1) :=
      fun a ha ↦ meniscusIntegral_eq_two_mul_trig (abs_lt.mpr ha)
    refine ContinuousOn.congr ?_ hm_eq
    rw [continuousOn_iff_continuous_domRestrict]
    have hunc : Continuous (fun p : Set.Ioo (-1 : ℝ) 1 × ℝ ↦
        (Real.cos p.2 ^ 3 * (p.1 : ℝ)) / √(1 - Real.cos p.2 ^ 4 * (p.1 : ℝ) ^ 2)) := by
      refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun p ↦ ?_
      have ha : |(p.1 : ℝ)| < 1 := abs_lt.mpr p.1.2
      have ha2 : (p.1 : ℝ) ^ 2 < 1 := by
        have := sq_lt_sq' (abs_lt.mp ha).1 (abs_lt.mp ha).2; simpa using this
      have hc4 : Real.cos p.2 ^ 4 ≤ 1 := by
        nlinarith [Real.cos_sq_le_one p.2, sq_nonneg (Real.cos p.2)]
      have hpos : 0 < 1 - Real.cos p.2 ^ 4 * (p.1 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (Real.cos p.2 ^ 2), sq_nonneg (p.1 : ℝ)]
      exact (Real.sqrt_pos.mpr hpos).ne'
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 (π / 2))
  refine ContinuousOn.congr ?_ (fun ϑ hϑ ↦ heightWidthFactor_eq_div_meniscusIntegral hϑ)
  refine ContinuousOn.div ?_ ?_ fun ϑ hϑ ↦ ?_
  · refine ContinuousOn.const_mul (ContinuousOn.sqrt (ContinuousOn.div ?_ ?_ ?_)) 2
    · exact continuousOn_const.add Real.continuous_cos.continuousOn
    · exact Real.continuous_cos.continuousOn
    · intro ϑ' hϑ'
      exact (cos_pos_of_Ioo hϑ'.1 hϑ'.2).ne'
  · refine hcont_m.comp Real.continuous_cos.continuousOn fun ϑ hϑ ↦ ?_
    have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ.1 hϑ.2
    exact ⟨by linarith, cos_lt_one_of_Ioo hϑ.1 hϑ.2⟩
  · exact (meniscusIntegral_pos (cos_pos_of_Ioo hϑ.1 hϑ.2) (cos_lt_one_of_Ioo hϑ.1 hϑ.2)).ne'

/-- Strict monotonicity of `heightWidthFactor` on `(0, π / 2)`. -/
theorem strictMonoOn_heightWidthFactor :
    StrictMonoOn heightWidthFactor (Set.Ioo 0 (π / 2)) := by
  have hmono_m : StrictMonoOn meniscusIntegral (Set.Ioo 0 1) := by
    intro a₁ ha₁ a₂ ha₂ ha_lt
    have ha₁_abs : |a₁| < 1 := by rw [abs_of_pos ha₁.1]; exact ha₁.2
    have ha₂_abs : |a₂| < 1 := by rw [abs_of_pos ha₂.1]; exact ha₂.2
    rw [meniscusIntegral_apply, meniscusIntegral_apply]
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      zero_le_one (meniscusIntegrand_intervalIntegrable ha₁_abs)
      (meniscusIntegrand_intervalIntegrable ha₂_abs) ?_ ?_
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with lam hlam
      rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
      · simp
      · have h1 : 0 < 1 - lam := sub_pos.mpr hlam_lt
        have h22 : 0 < 1 - lam ^ 2 * a₂ ^ 2 :=
          one_sub_sq_mul_sq_pos ha₂_abs (by linarith [hlam.1]) hlam.2
        have ha_sq : a₁ ^ 2 ≤ a₂ ^ 2 := by nlinarith [ha₁.1, ha_lt]
        have hden : √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2)) ≤
            √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left ha_sq (sq_nonneg lam)) 1) h1.le)
        have hden_pos : 0 < √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos h1 h22)
        have hnum_le : lam * a₁ ≤ lam * a₂ := mul_le_mul_of_nonneg_left ha_lt.le hlam.1.le
        calc lam * a₁ / √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2))
            ≤ lam * a₂ / √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2)) :=
              div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
          _ ≤ lam * a₂ / √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2)) :=
              div_le_div_of_nonneg_left (mul_pos hlam.1 ha₂.1).le hden_pos hden
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆
          {lam : ℝ | lam * a₁ / √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2)) <
            lam * a₂ / √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2))} ∩ Set.Ioc 0 1 := by
        intro lam hlam
        refine ⟨?_, Ioo_subset_Ioc_self hlam⟩
        have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
        have h21 : 0 < 1 - lam ^ 2 * a₁ ^ 2 :=
          one_sub_sq_mul_sq_pos ha₁_abs (by linarith [hlam.1]) hlam.2.le
        have h22 : 0 < 1 - lam ^ 2 * a₂ ^ 2 :=
          one_sub_sq_mul_sq_pos ha₂_abs (by linarith [hlam.1]) hlam.2.le
        have ha_sq : a₁ ^ 2 ≤ a₂ ^ 2 := by nlinarith [ha₁.1, ha_lt]
        have hden : √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2)) ≤
            √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left ha_sq (sq_nonneg lam)) 1) h1.le)
        have hden_pos2 : 0 < √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos h1 h22)
        have hden_pos1 : 0 < √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos h1 h21)
        have hnum_lt : lam * a₁ < lam * a₂ := mul_lt_mul_of_pos_left ha_lt hlam.1
        calc lam * a₁ / √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2))
            < lam * a₂ / √((1 - lam) * (1 - lam ^ 2 * a₁ ^ 2)) :=
              div_lt_div_of_pos_right hnum_lt hden_pos1
          _ ≤ lam * a₂ / √((1 - lam) * (1 - lam ^ 2 * a₂ ^ 2)) :=
              div_le_div_of_nonneg_left (mul_pos hlam.1 ha₂.1).le hden_pos2 hden
      intro h0
      have hmeas : volume.restrict (Set.Ioc 0 1) (Set.Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun lam hlam ↦ (hsub hlam).1) h0
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Ioo_subset_Ioc_self,
        Real.volume_Ioo] at hmeas
      norm_num at hmeas
  intro ϑ₁ hϑ₁ ϑ₂ hϑ₂ hlt
  rw [heightWidthFactor_eq_div_meniscusIntegral hϑ₁,
    heightWidthFactor_eq_div_meniscusIntegral hϑ₂]
  have ha₁_pos : 0 < Real.cos ϑ₁ := cos_pos_of_Ioo hϑ₁.1 hϑ₁.2
  have ha₂_pos : 0 < Real.cos ϑ₂ := cos_pos_of_Ioo hϑ₂.1 hϑ₂.2
  have ha₁_lt : Real.cos ϑ₁ < 1 := cos_lt_one_of_Ioo hϑ₁.1 hϑ₁.2
  have ha_lt : Real.cos ϑ₂ < Real.cos ϑ₁ :=
    Real.strictAntiOn_cos ⟨hϑ₁.1.le, by linarith [hϑ₁.2, Real.pi_pos]⟩
      ⟨hϑ₂.1.le, by linarith [hϑ₂.2, Real.pi_pos]⟩ hlt
  have hnum_lt : 2 * √((1 + Real.cos ϑ₁) / Real.cos ϑ₁) <
      2 * √((1 + Real.cos ϑ₂) / Real.cos ϑ₂) := by
    have hid₁ : (1 + Real.cos ϑ₁) / Real.cos ϑ₁ = (Real.cos ϑ₁)⁻¹ + 1 := by
      field_simp [ha₁_pos.ne']
    have hid₂ : (1 + Real.cos ϑ₂) / Real.cos ϑ₂ = (Real.cos ϑ₂)⁻¹ + 1 := by
      field_simp [ha₂_pos.ne']
    rw [hid₁, hid₂]
    gcongr
  have hm_lt : meniscusIntegral (Real.cos ϑ₂) < meniscusIntegral (Real.cos ϑ₁) :=
    hmono_m ⟨ha₂_pos, lt_trans ha_lt ha₁_lt⟩ ⟨ha₁_pos, ha₁_lt⟩ ha_lt
  have hm₂_pos : 0 < meniscusIntegral (Real.cos ϑ₂) :=
    meniscusIntegral_pos ha₂_pos (lt_trans ha_lt ha₁_lt)
  have hm₁_pos : 0 < meniscusIntegral (Real.cos ϑ₁) := meniscusIntegral_pos ha₁_pos ha₁_lt
  calc 2 * √((1 + Real.cos ϑ₁) / Real.cos ϑ₁) / meniscusIntegral (Real.cos ϑ₁)
      < 2 * √((1 + Real.cos ϑ₂) / Real.cos ϑ₂) / meniscusIntegral (Real.cos ϑ₁) :=
        div_lt_div_of_pos_right hnum_lt hm₁_pos
    _ ≤ 2 * √((1 + Real.cos ϑ₂) / Real.cos ϑ₂) / meniscusIntegral (Real.cos ϑ₂) :=
        div_le_div_of_nonneg_left (by positivity) hm₂_pos hm_lt.le

/-- **Zero limit of `heightWidthFactor` at `0^+`**:
`\lim_{\vartheta \to 0^+} \mathcal{F}(\vartheta) = 0`. -/
theorem tendsto_heightWidthFactor_zero :
    Tendsto heightWidthFactor (𝓝[>] 0) (𝓝 0) := by
  have hm_top : Tendsto (fun ϑ : ℝ ↦ meniscusIntegral (Real.cos ϑ)) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    have hM := (tendsto_atTop.mp tendsto_integral_one_sub_div_one_sub_atTop) (2 * √3 * max M 1)
    obtain ⟨ε, hε_ge, hε_mem⟩ := (hM.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 4))).exists
    have hε0 : 0 < ε := hε_mem.1
    have hε34 : ε < 3 / 4 := hε_mem.2
    have hε1 : ε < 1 := by linarith
    have hcos_tend : Tendsto (fun ϑ : ℝ ↦ Real.cos ϑ ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ϑ : ℝ ↦ Real.cos ϑ ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev_a : ∀ᶠ ϑ in 𝓝[>] 0, 1 - ε ≤ Real.cos ϑ ^ 2 :=
      ((tendsto_order.1 hcos_tend).1 (1 - ε) (by linarith)).mono fun _ h ↦ h.le
    filter_upwards [hev_a, Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ϑ ha2 hϑ
    have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ.1 hϑ.2
    have ha_abs : |Real.cos ϑ| < 1 := abs_cos_lt_one_of_Ioo hϑ.1 hϑ.2
    have ha_half : 1 / 2 ≤ Real.cos ϑ := by nlinarith [ha2, hε34, hcos_pos]
    have hint_g := meniscusIntegrand_intervalIntegrable ha_abs
    have hsplit : ∫ lam in (0 : ℝ)..(1 - ε),
          (lam * Real.cos ϑ) / √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) ≤
        meniscusIntegral (Real.cos ϑ) := by
      rw [meniscusIntegral_apply]
      refine intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) ?_ hint_g
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with lam hlam
      exact div_nonneg (mul_nonneg hlam.1.le hcos_pos.le) (Real.sqrt_nonneg _)
    have hint_u : IntervalIntegrable (fun lam : ℝ ↦ (1 / (2 * √3)) * (lam / (1 - lam)))
        volume 0 (1 - ε) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun lam hlam ↦ ?_
      have h1 : 1 - lam ≠ 0 := by linarith [hlam.2]
      exact (ContinuousAt.const_mul (ContinuousAt.div continuousAt_id
        (continuousAt_const.sub continuousAt_id) h1) _).continuousWithinAt
    have hint_g_sub : IntervalIntegrable
        (fun lam : ℝ ↦ (lam * Real.cos ϑ) / √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)))
        volume 0 (1 - ε) :=
      hint_g.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (by linarith))
    have hmono_sub : ∫ lam in (0 : ℝ)..(1 - ε), (1 / (2 * √3)) * (lam / (1 - lam)) ≤
        ∫ lam in (0 : ℝ)..(1 - ε),
          (lam * Real.cos ϑ) / √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_u hint_g_sub fun lam hlam ↦ ?_
      have h1_pos : 0 < 1 - lam := by linarith [hlam.2]
      have h2_pos : 0 < 1 - lam ^ 2 * Real.cos ϑ ^ 2 :=
        one_sub_sq_mul_sq_pos ha_abs (by linarith [hlam.1]) (by linarith [hlam.2])
      have h3_bound : 1 - lam ^ 2 * Real.cos ϑ ^ 2 ≤ 3 * (1 - lam) := by
        have hlam_le1 : lam ≤ 1 := by linarith [hlam.2]
        have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam_le1]
        have h1_lam2 : 1 - lam ^ 2 ≤ 2 * (1 - lam) := by nlinarith [hlam.1]
        have h1_a2 : 1 - Real.cos ϑ ^ 2 ≤ 1 - lam := by linarith [hlam.2, ha2]
        have h1_cos : 0 ≤ 1 - Real.cos ϑ ^ 2 := by linarith [Real.cos_sq_le_one ϑ]
        calc 1 - lam ^ 2 * Real.cos ϑ ^ 2
            = (1 - lam ^ 2) + lam ^ 2 * (1 - Real.cos ϑ ^ 2) := by ring
          _ ≤ 2 * (1 - lam) + 1 * (1 - lam) :=
              add_le_add h1_lam2 (mul_le_mul hlam_sq h1_a2 h1_cos zero_le_one)
          _ = 3 * (1 - lam) := by ring
      have hden_le : √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) ≤ √3 * (1 - lam) := by
        calc √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2))
            ≤ √(3 * (1 - lam) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [h1_pos])
          _ = √3 * (1 - lam) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq h1_pos.le]
      have hden_pos : 0 < √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) :=
        Real.sqrt_pos.mpr (mul_pos h1_pos h2_pos)
      have hs3 : (√3 : ℝ) ≠ 0 := by positivity
      calc (1 / (2 * √3)) * (lam / (1 - lam))
          = (lam * (1 / 2)) / (√3 * (1 - lam)) := by
            field_simp [hs3, h1_pos.ne']
        _ ≤ (lam * Real.cos ϑ) / (√3 * (1 - lam)) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_half hlam.1) (by positivity)
        _ ≤ (lam * Real.cos ϑ) / √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) :=
            div_le_div_of_nonneg_left (mul_nonneg hlam.1 hcos_pos.le) hden_pos hden_le
    rw [intervalIntegral.integral_const_mul] at hmono_sub
    have hM_le : M ≤ (1 / (2 * √3)) * ∫ lam in (0 : ℝ)..(1 - ε), lam / (1 - lam) := by
      have hsqrt3 : (0 : ℝ) < 2 * √3 := by positivity
      calc M ≤ max M 1 := le_max_left M 1
        _ = (1 / (2 * √3)) * (2 * √3 * max M 1) := by field_simp [hsqrt3.ne']
        _ ≤ (1 / (2 * √3)) * ∫ lam in (0 : ℝ)..(1 - ε), lam / (1 - lam) := by gcongr
    linarith
  have hnum_tend : Tendsto (fun ϑ : ℝ ↦ 2 * √((1 + Real.cos ϑ) / Real.cos ϑ))
      (𝓝[>] 0) (𝓝 (2 * √2)) := by
    have hc : ContinuousAt (fun ϑ : ℝ ↦ 2 * √((1 + Real.cos ϑ) / Real.cos ϑ)) 0 := by
      refine ContinuousAt.const_mul (ContinuousAt.sqrt (ContinuousAt.div ?_ ?_ ?_)) 2
      · fun_prop
      · fun_prop
      · simp
    have h0 : 2 * √((1 + Real.cos 0) / Real.cos 0) = 2 * √2 := by
      rw [Real.cos_zero]; norm_num
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := hnum_tend.div_atTop hm_top
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ϑ hϑ
  exact (heightWidthFactor_eq_div_meniscusIntegral hϑ).symm

/-- Limit of `heightWidthFactor` as `\vartheta \to (\pi / 2)^-` is `+\infty`. -/
theorem tendsto_heightWidthFactor_pi_div_two :
    Tendsto heightWidthFactor (𝓝[<] (π / 2)) atTop := by
  have hcos_tend : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [Real.cos_pi_div_two] using
        (Real.continuous_cos.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with ϑ hϑ
      exact cos_pos_of_Ioo hϑ.1 hϑ.2
  have hlow_tend : Tendsto (fun ϑ : ℝ ↦ (2 * Real.cos ϑ * √(Real.cos ϑ))⁻¹)
      (𝓝[<] (π / 2)) atTop := by
    have hinner : Tendsto (fun a : ℝ ↦ 2 * a * √a) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun a : ℝ ↦ 2 * a * √a) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact mul_pos (mul_pos two_pos ha) (Real.sqrt_pos.mpr ha)
    exact (tendsto_inv_nhdsGT_zero.comp hinner).comp hcos_tend
  refine tendsto_atTop_mono' _ ?_ hlow_tend
  have hev_half : ∀ᶠ ϑ in 𝓝[<] (π / 2), Real.cos ϑ ≤ 1 / 2 :=
    ((tendsto_order.1 (hcos_tend.mono_right nhdsWithin_le_nhds)).2 (1 / 2)
      (by norm_num)).mono fun _ h ↦ h.le
  filter_upwards [hev_half, Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with ϑ hcos_half hϑ
  have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ.1 hϑ.2
  have hcos_lt : Real.cos ϑ < 1 := by linarith
  have ha_abs : |Real.cos ϑ| < 1 := by rw [abs_of_pos hcos_pos]; exact hcos_lt
  have hm_pos : 0 < meniscusIntegral (Real.cos ϑ) := meniscusIntegral_pos hcos_pos hcos_lt
  have hm_le : meniscusIntegral (Real.cos ϑ) ≤ 4 * Real.cos ϑ := by
    have hint_g := meniscusIntegrand_intervalIntegrable ha_abs
    have hint_u : IntervalIntegrable
        (fun lam : ℝ ↦ (2 * Real.cos ϑ) * (1 - lam) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      have hb := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := (1 : ℝ)) (b := 1 / 2)
        one_pos (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      refine (hb.const_mul (2 * Real.cos ϑ)).congr fun lam _ ↦ ?_
      rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    have hpt : ∫ lam in (0 : ℝ)..1,
          (lam * Real.cos ϑ) / √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) ≤
        ∫ lam in (0 : ℝ)..1, (2 * Real.cos ϑ) * (1 - lam) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_g hint_u fun lam hlam ↦ ?_
      rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
      · simp
      · have h1_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
        have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
        have hcos_sq : Real.cos ϑ ^ 2 ≤ 1 / 4 := by nlinarith [hcos_pos, hcos_half]
        have h2_ge : 1 / 4 ≤ 1 - lam ^ 2 * Real.cos ϑ ^ 2 := by
          nlinarith [sq_nonneg lam, sq_nonneg (Real.cos ϑ)]
        have hsqrt2 : 1 / 2 ≤ √(1 - lam ^ 2 * Real.cos ϑ ^ 2) := by
          calc (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ = √(1 / 4) := by norm_num
            _ ≤ √(1 - lam ^ 2 * Real.cos ϑ ^ 2) := Real.sqrt_le_sqrt h2_ge
        have hden_ge : (1 / 2) * √(1 - lam) ≤ √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) := by
          rw [Real.sqrt_mul h1_pos.le, mul_comm (√(1 - lam))]
          exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
        have hnum_le : lam * Real.cos ϑ ≤ Real.cos ϑ :=
          mul_le_of_le_one_left hcos_pos.le hlam.2
        have hden_pos : 0 < (1 / 2) * √(1 - lam) := by positivity
        have hdiv_le : lam * Real.cos ϑ / √((1 - lam) * (1 - lam ^ 2 * Real.cos ϑ ^ 2)) ≤
            Real.cos ϑ / ((1 / 2) * √(1 - lam)) :=
          div_le_div₀ hcos_pos.le hnum_le hden_pos hden_ge
        refine hdiv_le.trans_eq ?_
        rw [Real.sqrt_eq_rpow, Real.rpow_neg h1_pos.le]
        ring
    have hu_eq : ∫ lam in (0 : ℝ)..1, (2 * Real.cos ϑ) * (1 - lam) ^ (-(1 / 2 : ℝ)) =
        4 * Real.cos ϑ := by
      rw [intervalIntegral.integral_const_mul]
      have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := (1 : ℝ)) (b := 1 / 2)
        one_pos (by norm_num)
      have hb1 : ProbabilityTheory.beta 1 (1 / 2 : ℝ) = 2 := by
        rw [ProbabilityTheory.beta_one_left (by norm_num)]; norm_num
      rw [hb1] at hb
      have heq : ∫ lam in (0 : ℝ)..1, (1 - lam) ^ (-(1 / 2 : ℝ)) = 2 := by
        refine (intervalIntegral.integral_congr fun lam _ ↦ ?_).trans hb
        rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      rw [heq]; ring
    rw [meniscusIntegral_apply]
    linarith
  rw [heightWidthFactor_eq_div_meniscusIntegral hϑ]
  have hnum_ge : 2 / √(Real.cos ϑ) ≤ 2 * √((1 + Real.cos ϑ) / Real.cos ϑ) := by
    rw [Real.sqrt_div (by linarith)]
    have hsqrt1 : (1 : ℝ) ≤ √(1 + Real.cos ϑ) := by
      calc (1 : ℝ) = √1 := by norm_num
        _ ≤ √(1 + Real.cos ϑ) := Real.sqrt_le_sqrt (by linarith)
    calc 2 / √(Real.cos ϑ) = 2 * (1 / √(Real.cos ϑ)) := by ring
      _ ≤ 2 * (√(1 + Real.cos ϑ) / √(Real.cos ϑ)) := by gcongr
  calc (2 * Real.cos ϑ * √(Real.cos ϑ))⁻¹
      = (2 / √(Real.cos ϑ)) / (4 * Real.cos ϑ) := by
        field_simp [hcos_pos.ne', (Real.sqrt_pos.mpr hcos_pos).ne']
        norm_num
    _ ≤ (2 * √((1 + Real.cos ϑ) / Real.cos ϑ)) / (4 * Real.cos ϑ) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
    _ ≤ (2 * √((1 + Real.cos ϑ) / Real.cos ϑ)) / meniscusIntegral (Real.cos ϑ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos hm_le

/-- **Unique wetting angle inversion (`Cantilever_meniscus.tex:331,349`)**:
for any positive `W` and `H`, there exists a unique `\vartheta \in (0, \pi / 2)` such that
`heightWidthFactor \vartheta = H / W`. -/
theorem existsUnique_angle_of_height_width_ratio {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    ∃! ϑ : ℝ, ϑ ∈ Set.Ioo 0 (π / 2) ∧ heightWidthFactor ϑ = H / W := by
  have hsub1 : 𝓝[>] (0 : ℝ) ≤ 𝓟 (Set.Ioo 0 (π / 2)) :=
    le_principal_iff.mpr (Ioo_mem_nhdsGT (by positivity))
  have hsub2 : 𝓝[<] (π / 2) ≤ 𝓟 (Set.Ioo 0 (π / 2)) :=
    le_principal_iff.mpr (Ioo_mem_nhdsLT (by positivity))
  have him := isPreconnected_Ioo.intermediate_value_Ioi hsub1 hsub2
    continuousOn_heightWidthFactor tendsto_heightWidthFactor_zero
    tendsto_heightWidthFactor_pi_div_two
  obtain ⟨ϑ, hϑ_mem, hϑ_eq⟩ := him (div_pos hH hW)
  refine ⟨ϑ, ⟨hϑ_mem, hϑ_eq⟩, ?_⟩
  intro ϑ' ⟨hϑ'_mem, hϑ'_eq⟩
  exact strictMonoOn_heightWidthFactor.injOn hϑ'_mem hϑ_mem (hϑ'_eq.trans hϑ_eq.symm)

/-- **Effective surface-tension-to-density ratio `\eqref{final}`
(`Cantilever_meniscus.tex:362`)**:
from `H^2 = (2 \sigma / (\rho g)) (1 + \cos \vartheta)`, we recover
`\sigma / \rho = g H^2 / (2 (1 + \cos \vartheta))`. -/
theorem effective_surface_tension_div_density
    {ρ g σ H ϑ : ℝ} (hρ : 0 < ρ) (hg : 0 < g)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hH : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ)) :
    σ / ρ = g * H ^ 2 / (2 * (1 + Real.cos ϑ)) := by
  have hcos_nn : 0 ≤ Real.cos ϑ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hϑ0, Real.pi_pos], hϑ1⟩
  have h1cos_ne : 1 + Real.cos ϑ ≠ 0 := by linarith
  rw [hH]
  field_simp [hρ.ne', hg.ne', h1cos_ne]

/-- **Joint non-vacuity witness**: for concrete physical parameters (`\rho = 1000`, `g = 10`,
`\sigma = 1/10`, `\vartheta = \pi / 3`) and pinch-off width `W = (D / 2) * I(\cos(\pi/3))`,
all pinch-off hypotheses hold jointly (`0 < W`, `0 < H`,
`meniscusCurve \rho g \sigma W \vartheta D = 0`), together with all repaired identities and
literal-formula refutations. -/
theorem pinchoff_hypergeometric_nonvacuity_witness :
    let ρ : ℝ := 1000
    let g : ℝ := 10
    let σ : ℝ := 1 / 10
    let ϑ : ℝ := π / 3
    let D := √((2 * σ / (ρ * g)) * Real.cos ϑ)
    let H := √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ))
    let W := (D / 2) * meniscusIntegral (Real.cos ϑ)
    0 < W ∧ 0 < H ∧ meniscusCurve ρ g σ W ϑ D = 0 ∧
      H = heightWidthFactor ϑ * W ∧
      (2 * W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) = meniscusIntegral (Real.cos ϑ) ∧
      Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) *
        √(Real.cos ϑ ^ 3 / (1 + Real.cos ϑ)) = (3 * W) / (2 * H) ∧
      (W / H) * √((1 + Real.cos ϑ) / Real.cos ϑ) ≠ meniscusIntegral (Real.cos ϑ) ∧
      H ≠ (3 / 4) * √((1 + Real.cos ϑ) / Real.cos ϑ ^ 3) /
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) * W ∧
      Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) *
        √(Real.cos ϑ ^ 3 / (1 + Real.cos ϑ)) ≠ (3 * W) / (4 * H) ∧
      σ / ρ = g * H ^ 2 / (2 * (1 + Real.cos ϑ)) := by
  intro ρ g σ ϑ D H W
  have hρ : 0 < ρ := by norm_num
  have hg : 0 < g := by norm_num
  have hσ : 0 < σ := by norm_num
  have hϑ0 : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑ1 : ϑ < π / 2 := by dsimp [ϑ]; linarith [Real.pi_pos]
  have hD_pos : 0 < D := by dsimp [D]; have := cos_pos_of_Ioo hϑ0 hϑ1; positivity
  have hH_pos : 0 < H := by dsimp [H]; have := cos_pos_of_Ioo hϑ0 hϑ1; positivity
  have hm_pos : 0 < meniscusIntegral (Real.cos ϑ) :=
    meniscusIntegral_pos (cos_pos_of_Ioo hϑ0 hϑ1) (cos_lt_one_of_Ioo hϑ0 hϑ1)
  have hW_pos : 0 < W := mul_pos (div_pos hD_pos two_pos) hm_pos
  have hpinch : meniscusCurve ρ g σ W ϑ D = 0 := by
    rw [meniscusCurve_apply, integral_meniscusDeriv_eq_neg_neck_mul_trig hρ hg hσ hϑ0 hϑ1 rfl]
    dsimp [W]
    rw [meniscusIntegral_eq_two_mul_trig (abs_cos_lt_one_of_Ioo hϑ0 hϑ1)]
    ring
  have hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ) := by
    dsimp [H]; exact Real.sq_sqrt (by have := cos_pos_of_Ioo hϑ0 hϑ1; positivity)
  refine ⟨hW_pos, hH_pos, hpinch,
    height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ0 hϑ1 rfl rfl hpinch,
    pinchoff_integral_repaired hρ hg hσ hϑ0 hϑ1 rfl rfl hpinch,
    hyper_pinchoff_repaired hρ hg hσ hϑ0 hϑ1 rfl rfl hpinch,
    literal_pinchoff_integral_false hρ hg hσ hW_pos hϑ0 hϑ1 rfl rfl hpinch,
    literal_formula_false hρ hg hσ hW_pos hϑ0 hϑ1 rfl rfl hpinch,
    literal_hyper_false hρ hg hσ hW_pos hϑ0 hϑ1 rfl rfl hpinch,
    effective_surface_tension_div_density hρ hg hϑ0.le hϑ1.le hH_sq⟩

end Papers.arxiv_2407_00027
