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

public import Papers.arxiv_2407_00027.HypergeometricAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Near-Perfect Wetting Asymptotics, Remark 2, and Exponential Accuracy (`arXiv:2407.00027v1`)

Formalizes the near-perfect wetting (`\vartheta \to 0^+`, `\mathcal{H} \ll W`) asymptotics from
Remark 2 (`Cantilever_meniscus.tex:335-345`) and Section 3.3.2
(`Cantilever_meniscus.tex:498-536`):

1. Repaired prefactor `truePrefactorA = 8 \exp(\sqrt{2} - 2) / (1 + \sqrt{2})` vs the paper's
   `paperPrefactorA = \exp(\sqrt{2} c / 2)` (`\eqref{A}`), together with the strict separation
   `paperPrefactorA \ne truePrefactorA`;
2. Non-perturbative pinch-off asymptotic
   `\vartheta \cdot \exp(2 W / \mathcal{H}) \to A_{\mathrm{true}}` both in `\vartheta \to 0^+` and
   along arbitrary physical pinch-off families;
3. Canonical inverse wetting-angle map `pinchoffAngle = \mathcal{F}^{-1}`, its limit at `0^+`,
   and the Remark 2 dichotomy (`W \to \infty` when `\mathcal{H}` is bounded below, or
   `\mathcal{H} \to 0^+` when `W` is bounded above);
4. Repaired `\eqref{algorithm}` asymptotic
   `[(\sigma/\rho)/(g\mathcal{H}^2/4) - 1] \cdot \exp(4W/\mathcal{H}) \to A_{\mathrm{true}}^2/4`,
   zeroth-order limit `\sigma/\rho \sim g\mathcal{H}^2/4`, beyond-all-orders algebraic accuracy
   `o((\mathcal{H}/W)^N)` for every `N`, refutations of the literal `\eqref{A}` and
   `\eqref{algorithm}` formulas, and a concrete physical sequence witness.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2407_00027.truePrefactorA`
* `Papers.arxiv_2407_00027.paperPrefactorA`
* `Papers.arxiv_2407_00027.meniscusIntegralAsympConst_lt_one`
* `Papers.arxiv_2407_00027.paperPrefactorA_ne_truePrefactorA`
* `Papers.arxiv_2407_00027.tendsto_two_mul_inv_heightWidthFactor_add_log`
* `Papers.arxiv_2407_00027.tendsto_angle_mul_exp_two_div_heightWidthFactor`
* `Papers.arxiv_2407_00027.tendsto_angle_mul_exp_pinchoff`
* `Papers.arxiv_2407_00027.pinchoffAngle`
* `Papers.arxiv_2407_00027.tendsto_pinchoffAngle_nhdsGT_zero`
* `Papers.arxiv_2407_00027.tendsto_angle_iff_tendsto_height_width_ratio`
* `Papers.arxiv_2407_00027.remark2_near_perfect_wetting_dichotomy`
* `Papers.arxiv_2407_00027.tendsto_relative_capillary_correction_div_sq`
* `Papers.arxiv_2407_00027.tendsto_relative_capillary_correction_mul_exp`
* `Papers.arxiv_2407_00027.repaired_algorithm_asymptotic`
* `Papers.arxiv_2407_00027.literal_wetting_expansion_false`
* `Papers.arxiv_2407_00027.literal_algorithm_false`
* `Papers.arxiv_2407_00027.literal_pinchoff_formulas_false`
* `Papers.arxiv_2407_00027.near_perfect_wetting_nonvacuity_witness`

## Source correspondence

* `Cantilever_meniscus.tex:335-345` (Remark 2 dichotomy and `\mathcal{F}^{-1}`):
  `pinchoffAngle`, `pinchoffAngle_mem_Ioo`, `heightWidthFactor_pinchoffAngle`,
  `pinchoffAngle_heightWidthFactor`, `tendsto_pinchoffAngle_nhdsGT_zero`,
  `tendsto_angle_iff_tendsto_height_width_ratio`, `remark2_near_perfect_wetting_dichotomy`.
* `Cantilever_meniscus.tex:498-510` (`\eqref{A}` and `\vartheta \simeq A e^{-2W/\mathcal{H}}`):
  `truePrefactorA`, `paperPrefactorA`, `paperPrefactorA_ne_truePrefactorA`,
  `tendsto_two_mul_inv_heightWidthFactor_add_log`,
  `tendsto_angle_mul_exp_two_div_heightWidthFactor`, `tendsto_angle_mul_exp_pinchoff`,
  `literal_wetting_expansion_false`.
* `Cantilever_meniscus.tex:511-535` (`\eqref{algorithm}`, 0th-order limit, beyond-all-orders
  exponential accuracy): `tendsto_relative_capillary_correction_div_sq`,
  `tendsto_relative_capillary_correction_mul_exp`, `repaired_algorithm_asymptotic`,
  `literal_algorithm_false`, `literal_pinchoff_formulas_false`.

## Formalization Notes

* `Cantilever_meniscus.tex:501-508` (`\eqref{A}`): the true non-perturbative asymptotic as
  `\vartheta \to 0^+` is `\vartheta \sim A_{\mathrm{true}} e^{-2 W / \mathcal{H}}` with
  `A_{\mathrm{true}} = 8 e^{\sqrt{2} - 2} / (1 + \sqrt{2})`, whereas the paper states
  `A = e^{\sqrt{2} c / 2}` (`paperPrefactorA_ne_truePrefactorA`) and exponent `-W / (4\mathcal{H})`
  (`literal_wetting_expansion_false`).
* `Cantilever_meniscus.tex:514-525` (`\eqref{algorithm}`): correspondingly, the true exponential
  correction is `(A_{\mathrm{true}}^2 / 4) e^{-4 W / \mathcal{H}}`, whereas the paper's
  `(A^2 / 4) e^{-W / (2 \mathcal{H})}` has the wrong exponent and prefactor
  (`literal_algorithm_false`, `literal_pinchoff_formulas_false`). The zeroth-order limit
  `\sigma / \rho \sim g\mathcal{H}^2 / 4` (`Cantilever_meniscus.tex:532`) and beyond-all-orders
  exponential accuracy remain valid (`repaired_algorithm_asymptotic`).
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2407_00027

section Helpers

private lemma cos_mem_Ioo_of_Ioo_pi_div_three {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 3) :
    1 / 2 < Real.cos ϑ ∧ Real.cos ϑ < 1 := by
  have h1 : 1 / 2 < Real.cos ϑ := by
    have hlt := Real.strictAntiOn_cos ⟨hϑ0.le, by linarith [hϑ1, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hϑ1
    rwa [Real.cos_pi_div_three] at hlt
  have h2 : Real.cos ϑ < 1 := by
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨hϑ0.le, by linarith [hϑ1, Real.pi_pos]⟩ hϑ0
    rwa [Real.cos_zero] at hlt
  exact ⟨h1, h2⟩

private lemma sin_div_self_tendsto_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
  have hlow : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 - x ^ 2 / 6 ≤ Real.sin x / x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have h := Real.sin_gt_sub_cube hx.1
    rw [le_div_iff₀ hx.1]
    nlinarith
  have hup : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.sin x / x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (div_le_one hx).mpr (Real.sin_lt hx).le
  have ht : Tendsto (fun x : ℝ ↦ 1 - x ^ 2 / 6) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2 / 6) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds hlow hup

private lemma cos_pos_of_Ioo {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2) :
    0 < Real.cos ϑ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ0, Real.pi_pos], hϑ1⟩

private lemma cos_lt_one_of_Ioo {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2) :
    Real.cos ϑ < 1 := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
    ⟨hϑ0.le, by linarith [hϑ1, Real.pi_pos]⟩ hϑ0
  rwa [Real.cos_zero] at hlt

private lemma heightWidthFactor_pos_of_Ioo {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo 0 (π / 2)) :
    0 < heightWidthFactor ϑ := by
  rw [heightWidthFactor_eq_div_meniscusIntegral hϑ]
  have hcos_pos := cos_pos_of_Ioo hϑ.1 hϑ.2
  have hcos_lt := cos_lt_one_of_Ioo hϑ.1 hϑ.2
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (by linarith) hcos_pos)))
    (meniscusIntegral_pos hcos_pos hcos_lt)

private lemma tendsto_heightWidthFactor_nhdsGT_zero :
    Tendsto heightWidthFactor (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_heightWidthFactor_zero, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ϑ hϑ
  exact heightWidthFactor_pos_of_Ioo hϑ

end Helpers

/-! ### 1. True and Literal Prefactors `A_{\mathrm{true}}` and `A` (`\eqref{A}`) -/

/-- Exact prefactor `A_{\mathrm{true}} = 8 \exp(\sqrt{2} - 2) / (1 + \sqrt{2})` in the repaired
near-perfect wetting asymptotic `\vartheta \cdot \exp(2 W / \mathcal{H}) \to A_{\mathrm{true}}`. -/
def truePrefactorA : ℝ :=
  8 * Real.exp (√2 - 2) / (1 + √2)

/-- Definitional expansion of `truePrefactorA`. -/
theorem truePrefactorA_def :
    truePrefactorA = 8 * Real.exp (√2 - 2) / (1 + √2) := by
  rfl

/-- Strict positivity of `truePrefactorA`. -/
theorem truePrefactorA_pos : 0 < truePrefactorA := by
  rw [truePrefactorA_def]
  positivity

/-- Logarithm identity `\ln A_{\mathrm{true}} = \mathrm{meniscusIntegralAsympConst} / \sqrt{2}`. -/
theorem log_truePrefactorA :
    Real.log truePrefactorA = meniscusIntegralAsympConst / √2 := by
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [truePrefactorA_def, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, meniscusIntegralAsympConst_def]
  push_cast
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc 3 * Real.log 2 + (√2 - 2) - Real.log (1 + √2)
      = (√2 * (√2 - 2) + √2 * (3 * Real.log 2 - Real.log (1 + √2))) / √2 := by
        field_simp [hs2]
        ring
    _ = (2 - 2 * √2 + √2 * (3 * Real.log 2 - Real.log (1 + √2))) / √2 := by
        have hid : √2 * (√2 - 2) = 2 - 2 * √2 := by
          calc √2 * (√2 - 2) = √2 * √2 - 2 * √2 := by ring
            _ = 2 - 2 * √2 := by rw [h2]
        rw [hid]

/-- Literal constant `A = \exp(\sqrt{2} c / 2)` from `\eqref{A}` (`Cantilever_meniscus.tex:508`). -/
def paperPrefactorA : ℝ :=
  Real.exp (√2 * paperAsympConst / 2)

/-- Definitional expansion of `paperPrefactorA`. -/
theorem paperPrefactorA_def :
    paperPrefactorA = Real.exp (√2 * paperAsympConst / 2) := by
  rfl

/-- Strict positivity of `paperPrefactorA`. -/
theorem paperPrefactorA_pos : 0 < paperPrefactorA := by
  rw [paperPrefactorA_def]
  exact Real.exp_pos _

/-- Strict upper bound `meniscusIntegralAsympConst < 1` (showing `meniscusIntegralAsympConst` is
strictly below `paperAsympConst > 1`). -/
theorem meniscusIntegralAsympConst_lt_one : meniscusIntegralAsympConst < 1 := by
  have hs2_gt : (1.414 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_lt : √2 < (1.415 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  let y : ℝ := (1 + √2) / 2
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy_inv_lt : y⁻¹ < (0.83 : ℝ) := by
    rw [inv_eq_one_div, div_lt_iff₀ hy_pos]
    dsimp [y]
    linarith
  have hlog_y_gt : (0.17 : ℝ) < Real.log y := by
    have h := Real.one_sub_inv_le_log_of_pos hy_pos
    linarith
  have hlog_s2 : Real.log (1 + √2) = Real.log 2 + Real.log y := by
    have hmul : 1 + √2 = 2 * y := by dsimp [y]; ring
    rw [hmul, Real.log_mul two_ne_zero hy_pos.ne']
  have h_bracket : 3 * Real.log 2 - Real.log (1 + √2) < (1.218 : ℝ) := by
    rw [hlog_s2]
    linarith
  rw [meniscusIntegralAsympConst_def]
  have hs2_pos : (0 : ℝ) < √2 := by positivity
  have hmul_le : √2 * (3 * Real.log 2 - Real.log (1 + √2)) ≤ (1.415 : ℝ) * (1.218 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h_bracket.le hs2_pos.le
    have h2 : √2 * (1.218 : ℝ) ≤ (1.415 : ℝ) * (1.218 : ℝ) :=
      mul_le_mul_of_nonneg_right hs2_lt.le (by norm_num)
    exact h1.trans h2
  linarith

/-- **Prefactor separation (`Cantilever_meniscus.tex:508`)**:
`paperPrefactorA` strictly exceeds `truePrefactorA`. -/
theorem paperPrefactorA_ne_truePrefactorA : paperPrefactorA ≠ truePrefactorA := by
  have hs2_pos : (0 : ℝ) < √2 := by positivity
  have hlog_true : Real.log truePrefactorA < 1 / √2 := by
    rw [log_truePrefactorA]
    exact div_lt_div_of_pos_right meniscusIntegralAsympConst_lt_one hs2_pos
  have hlog_paper : 1 / √2 < Real.log paperPrefactorA := by
    rw [paperPrefactorA_def, Real.log_exp]
    have h1 : (1 : ℝ) / √2 = √2 / 2 := by
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs2_pos.ne']
      linarith [h2]
    rw [h1]
    have hlt := mul_lt_mul_of_pos_left one_lt_paperAsympConst hs2_pos
    linarith
  intro heq
  rw [heq] at hlog_paper
  linarith

/-! ### 2. Non-Perturbative Asymptotic `\vartheta \cdot e^{2W/\mathcal{H}} \to A_{\mathrm{true}}` -/

/-- **Logarithmic ratio asymptotic**:
`2 / heightWidthFactor ϑ + \ln ϑ \to \ln truePrefactorA` as `\vartheta \to 0^+`. -/
theorem tendsto_two_mul_inv_heightWidthFactor_add_log :
    Tendsto (fun ϑ : ℝ ↦ 2 / heightWidthFactor ϑ + Real.log ϑ)
      (𝓝[>] 0) (𝓝 (Real.log truePrefactorA)) := by
  let q : ℝ → ℝ := fun ϑ ↦ √((1 + Real.cos ϑ) / Real.cos ϑ)
  have hq_tend : Tendsto q (𝓝[>] 0) (𝓝 √2) := by
    have hca : ContinuousAt q 0 := by
      dsimp only [q]
      refine Real.continuous_sqrt.continuousAt.comp ?_
      exact (continuousAt_const.add Real.continuous_cos.continuousAt).div
        Real.continuous_cos.continuousAt (by simp)
    have h0 : q 0 = √2 := by
      dsimp only [q]
      rw [Real.cos_zero]
      norm_num
    exact (hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mono_right
      (by rw [h0])
  have heq : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ),
      2 / heightWidthFactor ϑ + Real.log ϑ =
        (meniscusIntegral (Real.cos ϑ) + √2 * Real.log ϑ) / q ϑ +
          (1 - √2 / q ϑ) * Real.log ϑ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    have hϑ' : ϑ ∈ Set.Ioo 0 (π / 2) := ⟨hϑ.1, lt_trans hϑ.2 (by linarith [Real.pi_pos])⟩
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ioo_of_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have hm_pos : 0 < meniscusIntegral (Real.cos ϑ) := meniscusIntegral_pos hcos_pos hcos_lt
    have hq_pos : 0 < q ϑ := by dsimp only [q]; positivity
    rw [heightWidthFactor_eq_div_meniscusIntegral hϑ']
    change 2 / (2 * q ϑ / meniscusIntegral (Real.cos ϑ)) + Real.log ϑ = _
    field_simp [hq_pos.ne', hm_pos.ne']
    ring
  have hmain :
      Tendsto (fun ϑ : ℝ ↦ (meniscusIntegral (Real.cos ϑ) + √2 * Real.log ϑ) / q ϑ)
        (𝓝[>] 0) (𝓝 (meniscusIntegralAsympConst / √2)) :=
    tendsto_meniscusIntegral_add_log.div hq_tend (by positivity)
  have hrem_zero : Tendsto (fun ϑ : ℝ ↦ (1 - √2 / q ϑ) * Real.log ϑ) (𝓝[>] 0) (𝓝 0) := by
    have hmullog : Tendsto (fun ϑ : ℝ ↦ ϑ * |ϑ * Real.log ϑ|) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ϑ : ℝ ↦ ϑ * |ϑ * Real.log ϑ|) 0 :=
        continuousAt_id.mul (Real.continuous_mul_log.continuousAt.norm)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine squeeze_zero_norm' ?_ hmullog
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ioo_of_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have h1cos : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
      have h := Real.cos_two_mul (ϑ / 2)
      rw [show 2 * (ϑ / 2) = ϑ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
    have hq_eq : q ϑ = √(1 + Real.cos ϑ) / √(Real.cos ϑ) := by
      dsimp only [q]
      exact Real.sqrt_div (by linarith) _
    have hs1c : 1 ≤ √(1 + Real.cos ϑ) := by
      calc (1 : ℝ) = √1 := by norm_num
        _ ≤ √(1 + Real.cos ϑ) := Real.sqrt_le_sqrt (by linarith)
    have hs2c : 1 ≤ √(2 * Real.cos ϑ) := by
      calc (1 : ℝ) = √1 := by norm_num
        _ ≤ √(2 * Real.cos ϑ) := Real.sqrt_le_sqrt (by linarith)
    have hsum_ge2 : 2 ≤ √(1 + Real.cos ϑ) + √(2 * Real.cos ϑ) := by linarith
    have hden_ge2 : 2 ≤ √(1 + Real.cos ϑ) * (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ)) := by
      nlinarith
    have hconj :
        1 - √2 / q ϑ =
          (1 - Real.cos ϑ) / (√(1 + Real.cos ϑ) * (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ))) := by
      rw [hq_eq]
      have hs1c_ne : √(1 + Real.cos ϑ) ≠ 0 := by linarith
      have hsc_ne : √(Real.cos ϑ) ≠ 0 := (Real.sqrt_pos.mpr hcos_pos).ne'
      have hsum_ne : √(1 + Real.cos ϑ) + √(2 * Real.cos ϑ) ≠ 0 := by linarith
      have hsq :
          (√(1 + Real.cos ϑ) - √(2 * Real.cos ϑ)) *
              (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ)) =
            1 - Real.cos ϑ := by
        calc (√(1 + Real.cos ϑ) - √(2 * Real.cos ϑ)) *
                (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ))
            = √(1 + Real.cos ϑ) ^ 2 - √(2 * Real.cos ϑ) ^ 2 := by ring
          _ = (1 + Real.cos ϑ) - 2 * Real.cos ϑ := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          _ = 1 - Real.cos ϑ := by ring
      have hmul_rt : √2 * √(Real.cos ϑ) = √(2 * Real.cos ϑ) :=
        (Real.sqrt_mul (by norm_num) (Real.cos ϑ)).symm
      rw [eq_div_iff (mul_ne_zero hs1c_ne hsum_ne)]
      calc (1 - √2 / (√(1 + Real.cos ϑ) / √(Real.cos ϑ))) *
              (√(1 + Real.cos ϑ) * (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ)))
          = (√(1 + Real.cos ϑ) - √2 * √(Real.cos ϑ)) *
              (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ)) := by
            field_simp [hs1c_ne, hsc_ne]
        _ = (√(1 + Real.cos ϑ) - √(2 * Real.cos ϑ)) *
              (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ)) := by
            rw [hmul_rt]
        _ = 1 - Real.cos ϑ := hsq
    have hsin_le : |Real.sin (ϑ / 2)| ≤ ϑ / 2 := by
      have h := Real.abs_sin_le_abs (x := ϑ / 2)
      rwa [abs_of_pos (by linarith [hϑ.1] : 0 < ϑ / 2)] at h
    have hnum_le : 1 - Real.cos ϑ ≤ ϑ ^ 2 / 2 := by
      rw [h1cos]
      have hsq : Real.sin (ϑ / 2) ^ 2 ≤ (ϑ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (ϑ / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      nlinarith
    have hdiff_le : |1 - √2 / q ϑ| ≤ ϑ ^ 2 := by
      rw [hconj, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      calc (1 - Real.cos ϑ) /
            (√(1 + Real.cos ϑ) * (√(1 + Real.cos ϑ) + √(2 * Real.cos ϑ)))
          ≤ (ϑ ^ 2 / 2) / 2 := div_le_div₀ (by positivity) hnum_le two_pos hden_ge2
        _ ≤ ϑ ^ 2 := by linarith [sq_nonneg ϑ]
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 - √2 / q ϑ| * |Real.log ϑ|
        ≤ ϑ ^ 2 * |Real.log ϑ| := mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
      _ = ϑ * |ϑ * Real.log ϑ| := by rw [abs_mul, abs_of_pos hϑ.1]; ring
  have htot := hmain.add hrem_zero
  rw [add_zero, ← log_truePrefactorA] at htot
  exact htot.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Near-perfect wetting exponential asymptotic**:
`\vartheta \cdot \exp(2 / heightWidthFactor \vartheta) \to A_{\mathrm{true}}` as
`\vartheta \to 0^+`. -/
theorem tendsto_angle_mul_exp_two_div_heightWidthFactor :
    Tendsto (fun ϑ : ℝ ↦ ϑ * Real.exp (2 / heightWidthFactor ϑ))
      (𝓝[>] 0) (𝓝 truePrefactorA) := by
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp
    tendsto_two_mul_inv_heightWidthFactor_add_log
  rw [Real.exp_log truePrefactorA_pos] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
  dsimp only [Function.comp_apply]
  rw [Real.exp_add, Real.exp_log hϑ]
  ring

/-- **Physical-family pinch-off wetting asymptotic (repaired `\eqref{A}`)**:
for any physical pinch-off family `(ρ, g, σ, W, H, ϑ, D)` along a filter `l` with
`\vartheta \to 0^+`, `\vartheta \cdot \exp(2 W / \mathcal{H}) \to A_{\mathrm{true}}` and
`\vartheta / (A_{\mathrm{true}} \exp(-2 W / \mathcal{H})) \to 1`. -/
theorem tendsto_angle_mul_exp_pinchoff {ι : Type*} {l : Filter ι}
    {ρ g σ W H ϑ D : ι → ℝ}
    (hphys : ∀ᶠ x in l,
      0 < ρ x ∧ 0 < g x ∧ 0 < σ x ∧ 0 < W x ∧ 0 < H x ∧
        ϑ x ∈ Set.Ioo 0 (π / 2) ∧
        D x = √((2 * σ x / (ρ x * g x)) * Real.cos (ϑ x)) ∧
        H x = √((2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x))) ∧
        meniscusCurve (ρ x) (g x) (σ x) (W x) (ϑ x) (D x) = 0)
    (hϑ_tend : Tendsto ϑ l (𝓝[>] 0)) :
    Tendsto (fun x ↦ ϑ x * Real.exp (2 * W x / H x)) l (𝓝 truePrefactorA) ∧
      Tendsto (fun x ↦ ϑ x / (truePrefactorA * Real.exp (-(2 * W x / H x)))) l (𝓝 1) := by
  have heq : ∀ᶠ x in l,
      ϑ x * Real.exp (2 * W x / H x) = ϑ x * Real.exp (2 / heightWidthFactor (ϑ x)) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, hW, hH, hϑ, hD, hH_eq, hpinch⟩
    have hf := height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ.1 hϑ.2 hD hH_eq hpinch
    have h2 : 2 * W x / H x = 2 / heightWidthFactor (ϑ x) := by
      have hf_pos : 0 < heightWidthFactor (ϑ x) := by
        nlinarith [show 0 < H x by exact hH, show 0 < W x by exact hW]
      rw [hf]
      field_simp [hW.ne', hf_pos.ne']
    rw [h2]
  have h1 : Tendsto (fun x ↦ ϑ x * Real.exp (2 * W x / H x)) l (𝓝 truePrefactorA) :=
    (tendsto_angle_mul_exp_two_div_heightWidthFactor.comp hϑ_tend).congr'
      (heq.mono fun _ h ↦ h.symm)
  have h2 : Tendsto (fun x ↦ ϑ x / (truePrefactorA * Real.exp (-(2 * W x / H x)))) l (𝓝 1) := by
    have hdiv := h1.div_const truePrefactorA
    rw [div_self truePrefactorA_pos.ne'] at hdiv
    refine hdiv.congr fun x ↦ ?_
    rw [Real.exp_neg]
    field_simp [truePrefactorA_pos.ne', (Real.exp_pos _).ne']
  exact ⟨h1, h2⟩

/-! ### 3. Inverse Angle `\mathcal{F}^{-1}` and Remark 2 (`Cantilever_meniscus.tex:331-345`) -/

/-- Canonical inverse `\mathcal{F}^{-1}` of `heightWidthFactor` on `(0, \infty)`: for `q > 0`,
`pinchoffAngle q` is the unique `\vartheta \in (0, \pi/2)` with `heightWidthFactor \vartheta = q`
(`0` for `q \le 0`). -/
def pinchoffAngle (q : ℝ) : ℝ :=
  if h : 0 < q then
    Classical.choose (existsUnique_angle_of_height_width_ratio one_pos h).exists
  else 0

/-- Definitional expansion of `pinchoffAngle`. -/
theorem pinchoffAngle_def :
    pinchoffAngle = fun q : ℝ ↦
      if h : 0 < q then
        Classical.choose (existsUnique_angle_of_height_width_ratio one_pos h).exists
      else 0 := by
  rfl

/-- For `q > 0`, `pinchoffAngle q \in (0, \pi / 2)`. -/
theorem pinchoffAngle_mem_Ioo {q : ℝ} (hq : 0 < q) :
    pinchoffAngle q ∈ Set.Ioo 0 (π / 2) := by
  rw [pinchoffAngle_def]
  dsimp only
  split_ifs
  exact (Classical.choose_spec (existsUnique_angle_of_height_width_ratio one_pos hq).exists).1

/-- For `q > 0`, `heightWidthFactor (pinchoffAngle q) = q`. -/
theorem heightWidthFactor_pinchoffAngle {q : ℝ} (hq : 0 < q) :
    heightWidthFactor (pinchoffAngle q) = q := by
  rw [pinchoffAngle_def]
  dsimp only
  split_ifs
  exact (Classical.choose_spec (existsUnique_angle_of_height_width_ratio one_pos hq).exists).2.trans
    (div_one q)

/-- Left inverse property `\mathcal{F}^{-1}(\mathcal{F}(\vartheta)) = \vartheta` on
`(0, \pi / 2)`. -/
theorem pinchoffAngle_heightWidthFactor {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo 0 (π / 2)) :
    pinchoffAngle (heightWidthFactor ϑ) = ϑ := by
  have hF_pos : 0 < heightWidthFactor ϑ := heightWidthFactor_pos_of_Ioo hϑ
  exact strictMonoOn_heightWidthFactor.injOn (pinchoffAngle_mem_Ioo hF_pos) hϑ
    (heightWidthFactor_pinchoffAngle hF_pos)

/-- Strict monotonicity of `pinchoffAngle` on `(0, \infty)`. -/
theorem strictMonoOn_pinchoffAngle : StrictMonoOn pinchoffAngle (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  by_contra hnot
  have hle : pinchoffAngle q₂ ≤ pinchoffAngle q₁ := le_of_not_gt hnot
  have hF_le : heightWidthFactor (pinchoffAngle q₂) ≤ heightWidthFactor (pinchoffAngle q₁) :=
    strictMonoOn_heightWidthFactor.monotoneOn
      (pinchoffAngle_mem_Ioo hq₂) (pinchoffAngle_mem_Ioo hq₁) hle
  rw [heightWidthFactor_pinchoffAngle hq₂, heightWidthFactor_pinchoffAngle hq₁] at hF_le
  linarith

/-- Near-perfect wetting limit of `\mathcal{F}^{-1}`: `pinchoffAngle q \to 0^+` as `q \to 0^+`. -/
theorem tendsto_pinchoffAngle_nhdsGT_zero :
    Tendsto pinchoffAngle (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let ϑ₀ : ℝ := min ε (π / 4)
    have hϑ₀_mem : ϑ₀ ∈ Set.Ioo 0 (π / 2) :=
      ⟨lt_min hε (by positivity), lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])⟩
    have hq₀_pos : 0 < heightWidthFactor ϑ₀ := heightWidthFactor_pos_of_Ioo hϑ₀_mem
    refine ⟨heightWidthFactor ϑ₀, hq₀_pos, fun q hq hdist ↦ ?_⟩
    have hq_lt : q < heightWidthFactor ϑ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq] at hdist
      exact hdist
    have hlt_ang : pinchoffAngle q < ϑ₀ := by
      have hmono := strictMonoOn_pinchoffAngle (hq : 0 < q) hq₀_pos hq_lt
      rwa [pinchoffAngle_heightWidthFactor hϑ₀_mem] at hmono
    have hpos_ang : 0 < pinchoffAngle q := (pinchoffAngle_mem_Ioo hq).1
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos_ang]
    exact lt_of_lt_of_le hlt_ang (min_le_left _ _)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (pinchoffAngle_mem_Ioo hq).1

/-- **Equivalence `\vartheta \to 0^+ \iff \mathcal{H} / W \to 0^+ \iff W / \mathcal{H} \to \infty`**
for any physical pinch-off family along a filter `l`. -/
theorem tendsto_angle_iff_tendsto_height_width_ratio {ι : Type*} {l : Filter ι}
    {ρ g σ W H ϑ D : ι → ℝ}
    (hphys : ∀ᶠ x in l,
      0 < ρ x ∧ 0 < g x ∧ 0 < σ x ∧ 0 < W x ∧ 0 < H x ∧
        ϑ x ∈ Set.Ioo 0 (π / 2) ∧
        D x = √((2 * σ x / (ρ x * g x)) * Real.cos (ϑ x)) ∧
        H x = √((2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x))) ∧
        meniscusCurve (ρ x) (g x) (σ x) (W x) (ϑ x) (D x) = 0) :
    (Tendsto ϑ l (𝓝[>] 0) ↔ Tendsto (fun x ↦ H x / W x) l (𝓝[>] 0)) ∧
      (Tendsto ϑ l (𝓝[>] 0) ↔ Tendsto (fun x ↦ W x / H x) l atTop) := by
  have hev_ratio : ∀ᶠ x in l, H x / W x = heightWidthFactor (ϑ x) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, hW, _, hϑ, hD, hH_eq, hpinch⟩
    rw [height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ.1 hϑ.2 hD hH_eq hpinch]
    field_simp [hW.ne']
  have hev_ang : ∀ᶠ x in l, pinchoffAngle (H x / W x) = ϑ x := by
    filter_upwards [hphys, hev_ratio] with x ⟨_, _, _, _, _, hϑ, _, _, _⟩ hrat
    rw [hrat, pinchoffAngle_heightWidthFactor hϑ]
  have hiff1 : Tendsto ϑ l (𝓝[>] 0) ↔ Tendsto (fun x ↦ H x / W x) l (𝓝[>] 0) := by
    constructor
    · intro hϑ
      exact (tendsto_heightWidthFactor_nhdsGT_zero.comp hϑ).congr'
        (hev_ratio.mono fun _ h ↦ h.symm)
    · intro hHW
      exact (tendsto_pinchoffAngle_nhdsGT_zero.comp hHW).congr' hev_ang
  have hiff2 : Tendsto (fun x ↦ H x / W x) l (𝓝[>] 0) ↔ Tendsto (fun x ↦ W x / H x) l atTop := by
    constructor
    · intro hHW
      refine (tendsto_inv_nhdsGT_zero.comp hHW).congr fun x ↦ ?_
      dsimp only [Function.comp_apply]
      rw [inv_div]
    · intro hWH
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · refine (tendsto_inv_atTop_zero.comp hWH).congr fun x ↦ ?_
        dsimp only [Function.comp_apply]
        rw [inv_div]
      · filter_upwards [hphys] with x ⟨_, _, _, hW, hH, _, _, _, _⟩
        exact div_pos hH hW
  exact ⟨hiff1, hiff1.trans hiff2⟩

/-- **Near-perfect wetting physical dichotomy**: along any pinch-off family with
`\vartheta \to 0^+`:
1. If `W` is bounded above, then `\mathcal{H} \to 0^+` (break-off right on contact);
2. If `\mathcal{H}` is bounded away from `0`, then `W \to \infty` (infinitely-wide slab);
3. Both `\mathcal{H} \ge H_{\min} > 0` and `W \le W_{\max}` cannot hold simultaneously
   (`[NeBot l]`). -/
theorem remark2_near_perfect_wetting_dichotomy {ι : Type*} {l : Filter ι}
    {ρ g σ W H ϑ D : ι → ℝ}
    (hphys : ∀ᶠ x in l,
      0 < ρ x ∧ 0 < g x ∧ 0 < σ x ∧ 0 < W x ∧ 0 < H x ∧
        ϑ x ∈ Set.Ioo 0 (π / 2) ∧
        D x = √((2 * σ x / (ρ x * g x)) * Real.cos (ϑ x)) ∧
        H x = √((2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x))) ∧
        meniscusCurve (ρ x) (g x) (σ x) (W x) (ϑ x) (D x) = 0) :
    (Tendsto ϑ l (𝓝[>] 0) →
      (∀ Wmax : ℝ, (∀ᶠ x in l, W x ≤ Wmax) → Tendsto H l (𝓝[>] 0)) ∧
      (∀ Hmin : ℝ, 0 < Hmin → (∀ᶠ x in l, Hmin ≤ H x) → Tendsto W l atTop)) ∧
    ([NeBot l] → ∀ Hmin Wmax : ℝ, 0 < Hmin →
      (∀ᶠ x in l, Hmin ≤ H x) → (∀ᶠ x in l, W x ≤ Wmax) → ¬ Tendsto ϑ l (𝓝[>] 0)) := by
  have hiff := tendsto_angle_iff_tendsto_height_width_ratio hphys
  refine ⟨fun hϑ_tend ↦ ⟨fun Wmax hW_bd ↦ ?_, fun Hmin hHmin hH_bd ↦ ?_⟩, ?_⟩
  · have hHW := hiff.1.mp hϑ_tend
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hzero : Tendsto (fun x ↦ (H x / W x) * Wmax) l (𝓝 0) := by
        simpa using (hHW.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const Wmax
      refine squeeze_zero' ?_ ?_ hzero
      · filter_upwards [hphys] with x ⟨_, _, _, _, hH, _, _, _, _⟩
        exact hH.le
      · filter_upwards [hphys, hW_bd] with x ⟨_, _, _, hW, hH, _, _, _, _⟩ hW_le
        calc H x = (H x / W x) * W x := by field_simp [hW.ne']
          _ ≤ (H x / W x) * Wmax := mul_le_mul_of_nonneg_left hW_le (div_nonneg hH.le hW.le)
    · filter_upwards [hphys] with x ⟨_, _, _, _, hH, _, _, _, _⟩
      exact hH
  · have hWH := hiff.2.mp hϑ_tend
    rw [tendsto_atTop] at hWH ⊢
    intro M
    have hWH_M := hWH (max M 0 / Hmin)
    filter_upwards [hphys, hH_bd, hWH_M] with x ⟨_, _, _, hW, hH, _, _, _, _⟩ hH_ge hrat
    have hM1 : max M 0 ≤ (W x / H x) * Hmin := by
      have := mul_le_mul_of_nonneg_right hrat hHmin.le
      rwa [div_mul_cancel₀ _ hHmin.ne'] at this
    have hM2 : (W x / H x) * Hmin ≤ (W x / H x) * H x :=
      mul_le_mul_of_nonneg_left hH_ge (div_nonneg hW.le hH.le)
    have hM3 : (W x / H x) * H x = W x := by field_simp [hH.ne']
    linarith [le_max_left M 0]
  · intro hne Hmin Wmax hHmin hH_bd hW_bd hϑ_tend
    have hHW := (hiff.1.mp hϑ_tend).mono_right (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hWmax : 0 < Wmax := by
      obtain ⟨x, hx, hle⟩ := (hphys.and hW_bd).exists
      exact lt_of_lt_of_le hx.2.2.2.1 hle
    have hlt := ((tendsto_order.1 hHW).2 (Hmin / Wmax) (div_pos hHmin hWmax)).and
      (hphys.and (hH_bd.and hW_bd))
    obtain ⟨x, hx_lt, hx_p, hx_H, hx_W⟩ := hlt.exists
    have hge : Hmin / Wmax ≤ H x / W x :=
      div_le_div₀ hx_p.2.2.2.2.1.le hx_H hx_p.2.2.2.1 hx_W
    linarith

/-! ### 4. Repaired `\eqref{algorithm}`, Beyond-All-Orders Accuracy, and Literal Refutations -/

/-- **Relative correction scaling**:
`(2 / (1 + \cos \vartheta) - 1) / \vartheta^2 \to 1 / 4` as `\vartheta \to 0^+`. -/
theorem tendsto_relative_capillary_correction_div_sq :
    Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) / ϑ ^ 2) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have heq : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ),
      (2 / (1 + Real.cos ϑ) - 1) / ϑ ^ 2 =
        ((1 / 2 : ℝ) * (Real.sin (ϑ / 2) / (ϑ / 2)) ^ 2) / (1 + Real.cos ϑ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ϑ hϑ
    have hcos_pos : 0 < Real.cos ϑ := cos_pos_of_Ioo hϑ.1 hϑ.2
    have h1cos_ne : 1 + Real.cos ϑ ≠ 0 := by linarith
    have h1cos : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
      have h := Real.cos_two_mul (ϑ / 2)
      rw [show 2 * (ϑ / 2) = ϑ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
    have hϑ_ne : ϑ ≠ 0 := hϑ.1.ne'
    calc (2 / (1 + Real.cos ϑ) - 1) / ϑ ^ 2
        = ((1 - Real.cos ϑ) / (1 + Real.cos ϑ)) / ϑ ^ 2 := by
          field_simp [h1cos_ne, hϑ_ne]; ring
      _ = ((2 * Real.sin (ϑ / 2) ^ 2) / (1 + Real.cos ϑ)) / ϑ ^ 2 := by rw [h1cos]
      _ = ((1 / 2 : ℝ) * (Real.sin (ϑ / 2) / (ϑ / 2)) ^ 2) / (1 + Real.cos ϑ) := by
          field_simp [h1cos_ne, hϑ_ne]
  have hhalf : Tendsto (fun ϑ : ℝ ↦ ϑ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ϑ : ℝ ↦ ϑ / 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
      exact div_pos hϑ two_pos
  have hsinc := sin_div_self_tendsto_nhdsGT_zero.comp hhalf
  have hnum : Tendsto (fun ϑ : ℝ ↦ (1 / 2 : ℝ) * (Real.sin (ϑ / 2) / (ϑ / 2)) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hsinc.pow 2)
  have hden : Tendsto (fun ϑ : ℝ ↦ 1 + Real.cos ϑ) (𝓝[>] 0) (𝓝 2) := by
    have hc : ContinuousAt (fun ϑ : ℝ ↦ 1 + Real.cos ϑ) 0 :=
      continuousAt_const.add Real.continuous_cos.continuousAt
    have h0 : 1 + Real.cos 0 = 2 := by simp [Real.cos_zero]; norm_num
    exact (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mono_right
      (by rw [h0])
  have hdiv := hnum.div hden two_ne_zero
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hdiv
  exact hdiv.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Repaired `\eqref{algorithm}` angular asymptotic**:
`(2 / (1 + \cos \vartheta) - 1) \cdot \exp(4 / heightWidthFactor \vartheta) \to`
`A_{\mathrm{true}}^2 / 4` as `\vartheta \to 0^+`. -/
theorem tendsto_relative_capillary_correction_mul_exp :
    Tendsto
      (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) * Real.exp (4 / heightWidthFactor ϑ))
      (𝓝[>] 0) (𝓝 (truePrefactorA ^ 2 / 4)) := by
  have heq : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ),
      (2 / (1 + Real.cos ϑ) - 1) * Real.exp (4 / heightWidthFactor ϑ) =
        ((2 / (1 + Real.cos ϑ) - 1) / ϑ ^ 2) *
          (ϑ * Real.exp (2 / heightWidthFactor ϑ)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
    have h4 : Real.exp (4 / heightWidthFactor ϑ) =
        Real.exp (2 / heightWidthFactor ϑ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h4]
    field_simp [hϑ.ne']
  have hprod := tendsto_relative_capillary_correction_div_sq.mul
    (tendsto_angle_mul_exp_two_div_heightWidthFactor.pow 2)
  rw [show (1 / 4 : ℝ) * truePrefactorA ^ 2 = truePrefactorA ^ 2 / 4 by ring] at hprod
  exact hprod.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Repaired `\eqref{algorithm}`, 0th-order limit, and beyond-all-orders accuracy
(`Cantilever_meniscus.tex:514-535`)**:
along any physical pinch-off family `(ρ, g, σ, W, H, ϑ, D)` with `\vartheta \to 0^+`:
1. Zeroth-order limit: `(\sigma / \rho) / (g \mathcal{H}^2 / 4) \to 1`;
2. Exponential correction: `[(\sigma/\rho)/(g\mathcal{H}^2/4) - 1] \cdot \exp(4W/\mathcal{H}) \to`
   `A_{\mathrm{true}}^2 / 4`;
3. Ratio form:
   `[(\sigma/\rho)/(g\mathcal{H}^2/4) - 1] / ((A_{\mathrm{true}}^2/4)\exp(-4W/\mathcal{H})) \to 1`;
4. Beyond-all-orders accuracy in `\mathcal{H}/W`: for every `N : ℕ`,
   `[(\sigma/\rho) / (g\mathcal{H}^2/4) - 1] \cdot (W/\mathcal{H})^N \to 0`. -/
theorem repaired_algorithm_asymptotic {ι : Type*} {l : Filter ι}
    {ρ g σ W H ϑ D : ι → ℝ}
    (hphys : ∀ᶠ x in l,
      0 < ρ x ∧ 0 < g x ∧ 0 < σ x ∧ 0 < W x ∧ 0 < H x ∧
        ϑ x ∈ Set.Ioo 0 (π / 2) ∧
        D x = √((2 * σ x / (ρ x * g x)) * Real.cos (ϑ x)) ∧
        H x = √((2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x))) ∧
        meniscusCurve (ρ x) (g x) (σ x) (W x) (ϑ x) (D x) = 0)
    (hϑ_tend : Tendsto ϑ l (𝓝[>] 0)) :
    Tendsto (fun x ↦ (σ x / ρ x) / (g x * H x ^ 2 / 4)) l (𝓝 1) ∧
      Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) *
          Real.exp (4 * W x / H x)) l (𝓝 (truePrefactorA ^ 2 / 4)) ∧
      Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) /
          ((truePrefactorA ^ 2 / 4) * Real.exp (-(4 * W x / H x)))) l (𝓝 1) ∧
      ∀ N : ℕ, Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) *
          (W x / H x) ^ N) l (𝓝 0) := by
  have hev_ratio : ∀ᶠ x in l,
      (σ x / ρ x) / (g x * H x ^ 2 / 4) = 2 / (1 + Real.cos (ϑ x)) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, _, hH, hϑ, _, hH_eq, _⟩
    have hcos_nn : 0 ≤ Real.cos (ϑ x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hϑ.1, Real.pi_pos], hϑ.2.le⟩
    have hH_sq : H x ^ 2 = (2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x)) := by
      rw [hH_eq, Real.sq_sqrt (by positivity)]
    have h1c : 1 + Real.cos (ϑ x) ≠ 0 := by linarith
    have heff := effective_surface_tension_div_density hρ hg hϑ.1.le hϑ.2.le hH_sq
    rw [heff]
    field_simp [hg.ne', hH.ne', h1c]
    norm_num
  have hev_F : ∀ᶠ x in l, 4 * W x / H x = 4 / heightWidthFactor (ϑ x) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, hW, hH, hϑ, hD, hH_eq, hpinch⟩
    have hf := height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ.1 hϑ.2 hD hH_eq hpinch
    have hf_pos : 0 < heightWidthFactor (ϑ x) := by nlinarith
    rw [hf]
    field_simp [hW.ne', hf_pos.ne']
  have h0th : Tendsto (fun x ↦ (σ x / ρ x) / (g x * H x ^ 2 / 4)) l (𝓝 1) := by
    have hcos_tend : Tendsto (fun ϑ : ℝ ↦ 2 / (1 + Real.cos ϑ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ϑ : ℝ ↦ 2 / (1 + Real.cos ϑ)) 0 :=
        continuousAt_const.div (continuousAt_const.add Real.continuous_cos.continuousAt) (by simp)
      have h0 : 2 / (1 + Real.cos 0) = (1 : ℝ) := by rw [Real.cos_zero]; norm_num
      exact (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mono_right
        (by rw [h0])
    exact (hcos_tend.comp hϑ_tend).congr' (hev_ratio.mono fun _ h ↦ h.symm)
  have hexp_corr :
      Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) * Real.exp (4 * W x / H x)) l
        (𝓝 (truePrefactorA ^ 2 / 4)) := by
    have hcomp := tendsto_relative_capillary_correction_mul_exp.comp hϑ_tend
    refine hcomp.congr' ?_
    filter_upwards [hev_ratio, hev_F] with x hr hF
    dsimp only [Function.comp_apply]
    rw [hr, hF]
  have hrel :
      Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) /
          ((truePrefactorA ^ 2 / 4) * Real.exp (-(4 * W x / H x)))) l (𝓝 1) := by
    have hc_pos : (0 : ℝ) < truePrefactorA ^ 2 / 4 :=
      div_pos (pow_pos truePrefactorA_pos 2) (by norm_num)
    have hdiv := hexp_corr.div_const (truePrefactorA ^ 2 / 4)
    rw [div_self hc_pos.ne'] at hdiv
    refine hdiv.congr fun x ↦ ?_
    rw [Real.exp_neg]
    field_simp [hc_pos.ne', (Real.exp_pos _).ne']
  refine ⟨h0th, hexp_corr, hrel, fun N ↦ ?_⟩
  have hWH : Tendsto (fun x ↦ W x / H x) l atTop :=
    (tendsto_angle_iff_tendsto_height_width_ratio hphys).2.mp hϑ_tend
  have h4WH : Tendsto (fun x ↦ 4 * (W x / H x)) l atTop :=
    Tendsto.const_mul_atTop (by norm_num) hWH
  have hpow_exp :
      Tendsto (fun x ↦ (W x / H x) ^ N * Real.exp (-(4 * W x / H x))) l (𝓝 0) := by
    have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp h4WH).const_mul
      ((1 / 4 : ℝ) ^ N)
    rw [mul_zero] at ht
    refine ht.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow, show -(4 * (W x / H x)) = -(4 * W x / H x) by ring]
    calc (1 / 4 : ℝ) ^ N * ((4 : ℝ) ^ N * (W x / H x) ^ N * Real.exp (-(4 * W x / H x)))
        = ((1 / 4 : ℝ) * 4) ^ N * ((W x / H x) ^ N * Real.exp (-(4 * W x / H x))) := by
          rw [mul_pow]; ring
      _ = (W x / H x) ^ N * Real.exp (-(4 * W x / H x)) := by norm_num
  have hprod := hexp_corr.mul hpow_exp
  rw [mul_zero] at hprod
  refine hprod.congr fun x ↦ ?_
  calc ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) * Real.exp (4 * W x / H x) *
          ((W x / H x) ^ N * Real.exp (-(4 * W x / H x)))
      = ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) * (W x / H x) ^ N *
          (Real.exp (4 * W x / H x) * Real.exp (-(4 * W x / H x))) := by ring
    _ = ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) * (W x / H x) ^ N := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Refutation of literal `\eqref{A}` (`Cantilever_meniscus.tex:501-508`)**:
1. With the paper's exponent `-1 / (4 F)`, the ratio `\vartheta / (A \exp(-1 / (4 F)))` tends to
   `0`, not `1`;
2. Even with the repaired exponent `-2 / F`, using `paperPrefactorA` instead of `truePrefactorA`
   yields limit `truePrefactorA / paperPrefactorA \ne 1`. -/
theorem literal_wetting_expansion_false :
    (Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(1 / (4 * heightWidthFactor ϑ)))))
        (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(1 / (4 * heightWidthFactor ϑ)))))
        (𝓝[>] 0) (𝓝 1)) ∧
    (Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(2 / heightWidthFactor ϑ))))
        (𝓝[>] 0) (𝓝 (truePrefactorA / paperPrefactorA)) ∧
      ¬ Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(2 / heightWidthFactor ϑ))))
        (𝓝[>] 0) (𝓝 1)) := by
  have hF_inv : Tendsto (fun ϑ : ℝ ↦ (heightWidthFactor ϑ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_heightWidthFactor_nhdsGT_zero
  have hexp_decay : Tendsto (fun ϑ : ℝ ↦ Real.exp (-(7 / (4 * heightWidthFactor ϑ))))
      (𝓝[>] 0) (𝓝 0) := by
    have h74 : Tendsto (fun ϑ : ℝ ↦ -(7 / (4 * heightWidthFactor ϑ))) (𝓝[>] 0) atBot := by
      have htop : Tendsto (fun ϑ : ℝ ↦ (7 / 4 : ℝ) * (heightWidthFactor ϑ)⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by norm_num) hF_inv
      refine (tendsto_neg_atTop_atBot.comp htop).congr fun ϑ ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    exact Real.tendsto_exp_atBot.comp h74
  have hlit_lim :
      Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(1 / (4 * heightWidthFactor ϑ)))))
        (𝓝[>] 0) (𝓝 0) := by
    have hmul := (tendsto_angle_mul_exp_two_div_heightWidthFactor.div_const paperPrefactorA).mul
      hexp_decay
    rw [mul_zero] at hmul
    refine hmul.congr fun ϑ ↦ ?_
    have hexp_mul :
        Real.exp (2 / heightWidthFactor ϑ) * Real.exp (-(7 / (4 * heightWidthFactor ϑ))) =
          Real.exp (1 / (4 * heightWidthFactor ϑ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ϑ * Real.exp (2 / heightWidthFactor ϑ) / paperPrefactorA *
            Real.exp (-(7 / (4 * heightWidthFactor ϑ)))
        = (ϑ / paperPrefactorA) *
            (Real.exp (2 / heightWidthFactor ϑ) *
              Real.exp (-(7 / (4 * heightWidthFactor ϑ)))) := by ring
      _ = (ϑ / paperPrefactorA) * Real.exp (1 / (4 * heightWidthFactor ϑ)) := by rw [hexp_mul]
      _ = ϑ / (paperPrefactorA * Real.exp (-(1 / (4 * heightWidthFactor ϑ)))) := by
          rw [Real.exp_neg]
          field_simp [paperPrefactorA_pos.ne', (Real.exp_pos _).ne']
  have hlit_ne :
      ¬ Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(1 / (4 * heightWidthFactor ϑ)))))
          (𝓝[>] 0) (𝓝 1) := by
    intro h1
    have := tendsto_nhds_unique hlit_lim h1
    norm_num at this
  have hpref_lim :
      Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(2 / heightWidthFactor ϑ))))
        (𝓝[>] 0) (𝓝 (truePrefactorA / paperPrefactorA)) := by
    have hdiv := tendsto_angle_mul_exp_two_div_heightWidthFactor.div_const paperPrefactorA
    refine hdiv.congr fun ϑ ↦ ?_
    rw [Real.exp_neg]
    field_simp [paperPrefactorA_pos.ne', (Real.exp_pos _).ne']
  have hpref_ne :
      ¬ Tendsto (fun ϑ : ℝ ↦ ϑ / (paperPrefactorA * Real.exp (-(2 / heightWidthFactor ϑ))))
          (𝓝[>] 0) (𝓝 1) := by
    intro h1
    have hrat := tendsto_nhds_unique hpref_lim h1
    have heq : paperPrefactorA = truePrefactorA := by
      have := congrArg (· * paperPrefactorA) hrat
      field_simp [paperPrefactorA_pos.ne'] at this
      linarith
    exact paperPrefactorA_ne_truePrefactorA heq
  exact ⟨⟨hlit_lim, hlit_ne⟩, ⟨hpref_lim, hpref_ne⟩⟩

/-- **Refutation of literal `\eqref{algorithm}` (`Cantilever_meniscus.tex:514-525`)**:
1. With the paper's exponent `-1 / (2 F)`, the relative correction ratio tends to `0`, not `1`;
2. Even with the repaired exponent `-4 / F`, using `paperPrefactorA` yields
   `(truePrefactorA / paperPrefactorA)^2 \ne 1`. -/
theorem literal_algorithm_false :
    (Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(1 / (2 * heightWidthFactor ϑ)))))
        (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(1 / (2 * heightWidthFactor ϑ)))))
        (𝓝[>] 0) (𝓝 1)) ∧
    (Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(4 / heightWidthFactor ϑ))))
        (𝓝[>] 0) (𝓝 ((truePrefactorA / paperPrefactorA) ^ 2)) ∧
      ¬ Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(4 / heightWidthFactor ϑ))))
        (𝓝[>] 0) (𝓝 1)) := by
  have hF_inv : Tendsto (fun ϑ : ℝ ↦ (heightWidthFactor ϑ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_heightWidthFactor_nhdsGT_zero
  have hexp_decay : Tendsto (fun ϑ : ℝ ↦ Real.exp (-(7 / (2 * heightWidthFactor ϑ))))
      (𝓝[>] 0) (𝓝 0) := by
    have htop : Tendsto (fun ϑ : ℝ ↦ (7 / 2 : ℝ) * (heightWidthFactor ϑ)⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by norm_num) hF_inv
    have hbot : Tendsto (fun ϑ : ℝ ↦ -(7 / (2 * heightWidthFactor ϑ))) (𝓝[>] 0) atBot := by
      refine (tendsto_neg_atTop_atBot.comp htop).congr fun ϑ ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    exact Real.tendsto_exp_atBot.comp hbot
  have hc_pos : (0 : ℝ) < paperPrefactorA ^ 2 / 4 :=
    div_pos (pow_pos paperPrefactorA_pos 2) (by norm_num)
  have hlit_lim :
      Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(1 / (2 * heightWidthFactor ϑ)))))
        (𝓝[>] 0) (𝓝 0) := by
    have hmul := (tendsto_relative_capillary_correction_mul_exp.div_const
      (paperPrefactorA ^ 2 / 4)).mul hexp_decay
    rw [mul_zero] at hmul
    refine hmul.congr fun ϑ ↦ ?_
    have hexp_mul :
        Real.exp (4 / heightWidthFactor ϑ) * Real.exp (-(7 / (2 * heightWidthFactor ϑ))) =
          Real.exp (1 / (2 * heightWidthFactor ϑ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (2 / (1 + Real.cos ϑ) - 1) * Real.exp (4 / heightWidthFactor ϑ) /
              (paperPrefactorA ^ 2 / 4) * Real.exp (-(7 / (2 * heightWidthFactor ϑ)))
        = ((2 / (1 + Real.cos ϑ) - 1) / (paperPrefactorA ^ 2 / 4)) *
            (Real.exp (4 / heightWidthFactor ϑ) *
              Real.exp (-(7 / (2 * heightWidthFactor ϑ)))) := by ring
      _ = ((2 / (1 + Real.cos ϑ) - 1) / (paperPrefactorA ^ 2 / 4)) *
            Real.exp (1 / (2 * heightWidthFactor ϑ)) := by rw [hexp_mul]
      _ = (2 / (1 + Real.cos ϑ) - 1) /
            ((paperPrefactorA ^ 2 / 4) * Real.exp (-(1 / (2 * heightWidthFactor ϑ)))) := by
          rw [Real.exp_neg]
          field_simp [hc_pos.ne', (Real.exp_pos _).ne']
  have hlit_ne :
      ¬ Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(1 / (2 * heightWidthFactor ϑ)))))
          (𝓝[>] 0) (𝓝 1) := by
    intro h1
    have := tendsto_nhds_unique hlit_lim h1
    norm_num at this
  have hpref_lim :
      Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(4 / heightWidthFactor ϑ))))
        (𝓝[>] 0) (𝓝 ((truePrefactorA / paperPrefactorA) ^ 2)) := by
    have hdiv := tendsto_relative_capillary_correction_mul_exp.div_const (paperPrefactorA ^ 2 / 4)
    rw [show (truePrefactorA ^ 2 / 4) / (paperPrefactorA ^ 2 / 4) =
      (truePrefactorA / paperPrefactorA) ^ 2 by field_simp [paperPrefactorA_pos.ne']] at hdiv
    refine hdiv.congr fun ϑ ↦ ?_
    rw [Real.exp_neg]
    field_simp [hc_pos.ne', (Real.exp_pos _).ne']
  have hpref_ne :
      ¬ Tendsto (fun ϑ : ℝ ↦ (2 / (1 + Real.cos ϑ) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(4 / heightWidthFactor ϑ))))
          (𝓝[>] 0) (𝓝 1) := by
    intro h1
    have hsq := tendsto_nhds_unique hpref_lim h1
    have hpos_rat : 0 < truePrefactorA / paperPrefactorA :=
      div_pos truePrefactorA_pos paperPrefactorA_pos
    have hrat : truePrefactorA / paperPrefactorA = 1 := by
      have hfac :
          (truePrefactorA / paperPrefactorA - 1) * (truePrefactorA / paperPrefactorA + 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · linarith
    have heq : paperPrefactorA = truePrefactorA := by
      have := congrArg (· * paperPrefactorA) hrat
      field_simp [paperPrefactorA_pos.ne'] at this
      linarith
    exact paperPrefactorA_ne_truePrefactorA heq
  exact ⟨⟨hlit_lim, hlit_ne⟩, ⟨hpref_lim, hpref_ne⟩⟩

/-- **Physical-family refutation of literal `\eqref{A}` and `\eqref{algorithm}`**:
along any nontrivial (`[NeBot l]`) physical pinch-off family with `\vartheta \to 0^+`, both literal
ratio expressions converge to `0` and therefore fail to converge to `1`. -/
theorem literal_pinchoff_formulas_false {ι : Type*} {l : Filter ι} [NeBot l]
    {ρ g σ W H ϑ D : ι → ℝ}
    (hphys : ∀ᶠ x in l,
      0 < ρ x ∧ 0 < g x ∧ 0 < σ x ∧ 0 < W x ∧ 0 < H x ∧
        ϑ x ∈ Set.Ioo 0 (π / 2) ∧
        D x = √((2 * σ x / (ρ x * g x)) * Real.cos (ϑ x)) ∧
        H x = √((2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x))) ∧
        meniscusCurve (ρ x) (g x) (σ x) (W x) (ϑ x) (D x) = 0)
    (hϑ_tend : Tendsto ϑ l (𝓝[>] 0)) :
    (Tendsto (fun x ↦ ϑ x / (paperPrefactorA * Real.exp (-(W x / (4 * H x))))) l (𝓝 0) ∧
      ¬ Tendsto (fun x ↦ ϑ x / (paperPrefactorA * Real.exp (-(W x / (4 * H x))))) l (𝓝 1)) ∧
    (Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) /
        ((paperPrefactorA ^ 2 / 4) * Real.exp (-(W x / (2 * H x))))) l (𝓝 0) ∧
      ¬ Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) /
        ((paperPrefactorA ^ 2 / 4) * Real.exp (-(W x / (2 * H x))))) l (𝓝 1)) := by
  have heq1 : ∀ᶠ x in l,
      ϑ x / (paperPrefactorA * Real.exp (-(W x / (4 * H x)))) =
        ϑ x / (paperPrefactorA * Real.exp (-(1 / (4 * heightWidthFactor (ϑ x))))) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, hW, hH, hϑ, hD, hH_eq, hpinch⟩
    have hf := height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ.1 hϑ.2 hD hH_eq hpinch
    have hf_pos : 0 < heightWidthFactor (ϑ x) := by nlinarith
    have harg : W x / (4 * H x) = 1 / (4 * heightWidthFactor (ϑ x)) := by
      rw [hf]
      field_simp [hW.ne', hf_pos.ne']
    rw [harg]
  have heq2 : ∀ᶠ x in l,
      ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(W x / (2 * H x)))) =
        (2 / (1 + Real.cos (ϑ x)) - 1) /
          ((paperPrefactorA ^ 2 / 4) * Real.exp (-(1 / (2 * heightWidthFactor (ϑ x))))) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, hW, hH, hϑ, hD, hH_eq, hpinch⟩
    have hcos_nn : 0 ≤ Real.cos (ϑ x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hϑ.1, Real.pi_pos], hϑ.2.le⟩
    have hH_sq : H x ^ 2 = (2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x)) := by
      rw [hH_eq, Real.sq_sqrt (by positivity)]
    have heff := effective_surface_tension_div_density hρ hg hϑ.1.le hϑ.2.le hH_sq
    have h1c : 1 + Real.cos (ϑ x) ≠ 0 := by linarith
    have hrat : (σ x / ρ x) / (g x * H x ^ 2 / 4) = 2 / (1 + Real.cos (ϑ x)) := by
      rw [heff]
      field_simp [hg.ne', hH.ne', h1c]
      norm_num
    have hf := height_eq_heightWidthFactor_mul_width hρ hg hσ hϑ.1 hϑ.2 hD hH_eq hpinch
    have hf_pos : 0 < heightWidthFactor (ϑ x) := by nlinarith
    have harg : W x / (2 * H x) = 1 / (2 * heightWidthFactor (ϑ x)) := by
      rw [hf]
      field_simp [hW.ne', hf_pos.ne']
    rw [hrat, harg]
  have ht1 : Tendsto (fun x ↦ ϑ x / (paperPrefactorA * Real.exp (-(W x / (4 * H x))))) l (𝓝 0) :=
    (literal_wetting_expansion_false.1.1.comp hϑ_tend).congr' (heq1.mono fun _ h ↦ h.symm)
  have ht2 : Tendsto (fun x ↦ ((σ x / ρ x) / (g x * H x ^ 2 / 4) - 1) /
      ((paperPrefactorA ^ 2 / 4) * Real.exp (-(W x / (2 * H x))))) l (𝓝 0) :=
    (literal_algorithm_false.1.1.comp hϑ_tend).congr' (heq2.mono fun _ h ↦ h.symm)
  refine ⟨⟨ht1, fun h1 ↦ ?_⟩, ⟨ht2, fun h1 ↦ ?_⟩⟩
  · have := tendsto_nhds_unique ht1 h1
    norm_num at this
  · have := tendsto_nhds_unique ht2 h1
    norm_num at this

/-- **Joint physical non-vacuity witness**: an explicit sequence of pinch-off meniscus equilibria
with fixed `ρ = 1000`, `g = 10`, `\mathcal{H} = 1`, aspect ratio `W_n / \mathcal{H}_n = n + 2`,
and `\vartheta_n = \mathcal{F}^{-1}(1 / (n + 2)) \to 0^+` jointly realizes all repaired asymptotics,
beyond-all-orders decay, unbounded-slab divergence (`W_n \to \infty`), and literal refutations. -/
theorem near_perfect_wetting_nonvacuity_witness :
    let ρ : ℕ → ℝ := fun _ ↦ 1000
    let g : ℕ → ℝ := fun _ ↦ 10
    let H : ℕ → ℝ := fun _ ↦ 1
    let ϑ : ℕ → ℝ := fun n ↦ pinchoffAngle (1 / ((n : ℝ) + 2))
    let σ : ℕ → ℝ := fun n ↦ ρ n * g n * H n ^ 2 / (2 * (1 + Real.cos (ϑ n)))
    let D : ℕ → ℝ := fun n ↦ √((2 * σ n / (ρ n * g n)) * Real.cos (ϑ n))
    let W : ℕ → ℝ := fun n ↦ -∫ z in (0 : ℝ)..(D n), meniscusDeriv (ρ n) (g n) (σ n) (ϑ n) z
    (∀ n : ℕ, 0 < ρ n ∧ 0 < g n ∧ 0 < σ n ∧ W n = (n : ℝ) + 2 ∧
        meniscusCurve (ρ n) (g n) (σ n) (W n) (ϑ n) (D n) = 0) ∧
      Tendsto ϑ atTop (𝓝[>] 0) ∧
      Tendsto W atTop atTop ∧
      Tendsto (fun n ↦ ϑ n * Real.exp (2 * W n / H n)) atTop (𝓝 truePrefactorA) ∧
      Tendsto (fun n ↦ (σ n / ρ n) / (g n * H n ^ 2 / 4)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ((σ n / ρ n) / (g n * H n ^ 2 / 4) - 1) *
        Real.exp (4 * W n / H n)) atTop (𝓝 (truePrefactorA ^ 2 / 4)) ∧
      (∀ N : ℕ, Tendsto (fun n ↦ ((σ n / ρ n) / (g n * H n ^ 2 / 4) - 1) *
        (W n / H n) ^ N) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n ↦ ϑ n / (paperPrefactorA * Real.exp (-(W n / (4 * H n))))) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ ((σ n / ρ n) / (g n * H n ^ 2 / 4) - 1) /
        ((paperPrefactorA ^ 2 / 4) * Real.exp (-(W n / (2 * H n))))) atTop (𝓝 1) := by
  intro ρ g H ϑ σ D W
  have hϑ_mem : ∀ n : ℕ, ϑ n ∈ Set.Ioo 0 (π / 2) := fun n ↦
    pinchoffAngle_mem_Ioo (by positivity)
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun _ ↦ by norm_num
  have hg_pos : ∀ n : ℕ, 0 < g n := fun _ ↦ by norm_num
  have hσ_pos : ∀ n : ℕ, 0 < σ n := fun n ↦ by
    have hcos_nn : 0 ≤ Real.cos (ϑ n) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hϑ_mem n).1, Real.pi_pos], (hϑ_mem n).2.le⟩
    dsimp only [σ, ρ, g, H]
    positivity
  have hH_eq : ∀ n : ℕ, H n = √((2 * σ n / (ρ n * g n)) * (1 + Real.cos (ϑ n))) := fun n ↦ by
    have hcos_nn : 0 ≤ Real.cos (ϑ n) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hϑ_mem n).1, Real.pi_pos], (hϑ_mem n).2.le⟩
    have h1c : 1 + Real.cos (ϑ n) ≠ 0 := by linarith
    have hrad : (2 * σ n / (ρ n * g n)) * (1 + Real.cos (ϑ n)) = 1 := by
      dsimp only [σ, ρ, g, H]
      field_simp [h1c]
    rw [hrad, Real.sqrt_one]
  have hpinch : ∀ n : ℕ, meniscusCurve (ρ n) (g n) (σ n) (W n) (ϑ n) (D n) = 0 := fun n ↦ by
    rw [meniscusCurve_apply]
    dsimp only [W]
    ring
  have hW_pos : ∀ n : ℕ, 0 < W n := fun n ↦ by
    have hcos_pos := cos_pos_of_Ioo (hϑ_mem n).1 (hϑ_mem n).2
    have hcos_lt := cos_lt_one_of_Ioo (hϑ_mem n).1 (hϑ_mem n).2
    have hD_pos : 0 < D n := by
      dsimp only [D]
      exact Real.sqrt_pos.mpr (mul_pos (div_pos (mul_pos two_pos (hσ_pos n))
        (mul_pos (hρ_pos n) (hg_pos n))) hcos_pos)
    have hw := width_eq_half_neck_mul_meniscusIntegral (hρ_pos n) (hg_pos n) (hσ_pos n)
      (hϑ_mem n).1 (hϑ_mem n).2 rfl (hpinch n)
    rw [hw]
    exact mul_pos (div_pos hD_pos two_pos) (meniscusIntegral_pos hcos_pos hcos_lt)
  have hW_eq : ∀ n : ℕ, W n = (n : ℝ) + 2 := fun n ↦ by
    have hf := height_eq_heightWidthFactor_mul_width (hρ_pos n) (hg_pos n) (hσ_pos n)
      (hϑ_mem n).1 (hϑ_mem n).2 rfl (hH_eq n) (hpinch n)
    have hF : heightWidthFactor (ϑ n) = 1 / ((n : ℝ) + 2) :=
      heightWidthFactor_pinchoffAngle (by positivity)
    rw [hF] at hf
    dsimp only [H] at hf
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn] at hf
    linarith
  have hphys : ∀ᶠ n in atTop,
      0 < ρ n ∧ 0 < g n ∧ 0 < σ n ∧ 0 < W n ∧ 0 < H n ∧
        ϑ n ∈ Set.Ioo 0 (π / 2) ∧
        D n = √((2 * σ n / (ρ n * g n)) * Real.cos (ϑ n)) ∧
        H n = √((2 * σ n / (ρ n * g n)) * (1 + Real.cos (ϑ n))) ∧
        meniscusCurve (ρ n) (g n) (σ n) (W n) (ϑ n) (D n) = 0 :=
    Eventually.of_forall fun n ↦
      ⟨hρ_pos n, hg_pos n, hσ_pos n, hW_pos n, one_pos, hϑ_mem n, rfl, hH_eq n, hpinch n⟩
  have hq_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ div_pos one_pos (by positivity)⟩
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hnat
  have hϑ_tend : Tendsto ϑ atTop (𝓝[>] 0) :=
    tendsto_pinchoffAngle_nhdsGT_zero.comp hq_tend
  have hW_tend : Tendsto W atTop atTop :=
    ((remark2_near_perfect_wetting_dichotomy hphys).1 hϑ_tend).2 1 one_pos
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hang := (tendsto_angle_mul_exp_pinchoff hphys hϑ_tend).1
  have halg := repaired_algorithm_asymptotic hphys hϑ_tend
  have hlit := literal_pinchoff_formulas_false hphys hϑ_tend
  exact ⟨fun n ↦ ⟨hρ_pos n, hg_pos n, hσ_pos n, hW_eq n, hpinch n⟩,
    hϑ_tend, hW_tend, hang, halg.1, halg.2.1, halg.2.2.2, hlit.1.2, hlit.2.2⟩

end Papers.arxiv_2407_00027
