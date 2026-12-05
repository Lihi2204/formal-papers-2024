module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassili N. Kolokoltsov, Egor M. Dranov,
   Denis E. Piskun, "A new approach to the theory of optimal income tax", arXiv:2408.14476 (v1),
   https://arxiv.org/abs/2408.14476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14476.TwoBracketOptimal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Balanced-Budget Welfare and Optimal No-Tax Theorem (Section 2)

Formalization of the balanced-budget subsidy formulas (`\eqref{eqaltwo1}`, repaired
`\eqref{eqaltwo2}`), reduced expected utility formulas and partial derivatives (lines 313–390),
and `Theorem 2.1` (`\label{thonekink}`, lines 219–223) from Section 2 (`\label{secstand}`,
"Piecewise-linear tax in the standard setting") of Vassili N. Kolokoltsov, Egor M. Dranov, and
Denis E. Piskun, *A new approach to the theory of optimal income tax*, `arXiv:2408.14476v1`,
under standard Lean axioms.

## Main declarations

* `twoBracket_budget_alpha_concave`, `twoBracket_budget_alpha_convex`,
  `twoBracket_expectedUtility_concave`, `twoBracket_expectedUtility_convex`: balanced-budget
  subsidy formulas and reduced expected utility.
* `hasDerivAt_twoBracketConcaveUtility_beta₂`, `hasDerivAt_twoBracketConcaveUtility_beta₁`,
  `hasDerivAt_twoBracketConvexUtility_beta₂`, `hasDerivAt_twoBracketConvexUtility_beta₁`:
  partial derivatives via the fundamental theorem of calculus and their nonnegativity.
* `thonekink_no_tax_optimal`, `thonekink_no_tax_optimal_effort`, `thonekink_isMaxOn`,
  `thonekink_eq_iff_ae`, `thonekink_eq_iff_of_pos`, `thonekink_eq_iff_linear`: global optimality
  of the no-tax schedule and equality characterizations.

## Source correspondence

From `kolvegaarx24.tex`, Section 2:

* `\eqref{eqaltwo1}`, repaired `\eqref{eqaltwo2}`: `twoBracket_budget_alpha_concave`,
  `twoBracket_budget_alpha_convex`.
* Lines 344–390: `twoBracket_expectedUtility_concave`, `twoBracket_expectedUtility_convex`,
  `hasDerivAt_twoBracketConcaveUtility_beta₂`, `hasDerivAt_twoBracketConcaveUtility_beta₁`,
  `hasDerivAt_twoBracketConvexUtility_beta₂`, `hasDerivAt_twoBracketConvexUtility_beta₁`.
* `\label{thonekink}`: `thonekink_no_tax_optimal`, `thonekink_no_tax_optimal_effort`,
  `thonekink_isMaxOn`.

## Formalization Notes

* Line 335 (`\eqref{eqaltwo2}`, `arXiv:2408.14476v1`): prints
  `(1 - \beta_1) y_1 \int_{\beta_1}^{\beta_2} f(n)\,dn` in the middle term of the convex-tax
  budget-balance formula. By `\label{lemmaonekink}`(ii) (lines 300–309), the pooled income regime
  $t_{\max}(n) = -\alpha + (1 - \beta_1) y_1$ occurs for $n \in [n_1, n_2]$, so the integration
  limits are $n_1 = \sqrt{y_1 / \beta_1}$ and $n_2 = \sqrt{y_1 / \beta_2}$, not $\beta_1$ and
  $\beta_2$. Formalized with the repaired limits in `twoBracket_budget_alpha_convex`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14476

open MeasureTheory Set Filter Topology

/-! ### Integrability, Budget Balance, and Reduced Expected Utility -/

private lemma aeStronglyMeasurable_twoBracketEffort (β₁ β₂ y₁ : ℝ) :
    AEStronglyMeasurable (twoBracketEffort β₁ β₂ y₁) (volume.restrict (Ioi 0)) := by
  have hm_sq : Measurable (fun n : ℝ ↦ n ^ 2) := measurable_id.pow_const 2
  have hm_b1 : Measurable (fun n : ℝ ↦ β₁ * n) := measurable_const.mul measurable_id
  have hm_b2 : Measurable (fun n : ℝ ↦ β₂ * n) := measurable_const.mul measurable_id
  rw [show twoBracketEffort β₁ β₂ y₁ = _ from funext (twoBracketEffort_def β₁ β₂ y₁)]; split_ifs
  · exact (hm_b1.piecewise (measurableSet_le (measurable_const.mul hm_sq) measurable_const)
      hm_b2).aestronglyMeasurable
  · exact (hm_b1.piecewise (measurableSet_lt (measurable_const.mul hm_sq) measurable_const)
      ((measurable_const.div measurable_id).piecewise
        (measurableSet_lt (measurable_const.mul hm_sq) measurable_const)
        hm_b2)).aestronglyMeasurable

private lemma twoBracketEffort_le_sum_mul {β₁ β₂ y₁ n : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hn : 0 < n) : twoBracketEffort β₁ β₂ y₁ n ≤ (β₁ + β₂) * n := by
  rw [twoBracketEffort_def]; split_ifs with hβ hle hlt1 hlt2
  · nlinarith
  · nlinarith
  · nlinarith
  · have : y₁ / n ≤ β₁ * n := (div_le_iff₀ hn).mpr (by nlinarith)
    nlinarith
  · nlinarith

theorem integrableOn_twoBracketTaxMax {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (α : ℝ) {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁) :
    IntegrableOn (fun n ↦ twoBracketTaxMax α β₁ β₂ y₁ n * f n) (Ioi 0) := by
  let C₁ : ℝ := |α| + (|1 - β₁| + |1 - β₂|) * y₁
  let C₂ : ℝ := (|1 - β₁| + |1 - β₂|) * (β₁ + β₂)
  refine ((hf_int.const_mul C₁).add (hf_mom2.const_mul C₂)).mono' ?_ ?_
  · exact ((continuous_twoBracketTax α β₁ β₂ y₁).measurable.comp_aemeasurable
      (aemeasurable_id.mul (aeStronglyMeasurable_twoBracketEffort β₁ β₂ y₁).aemeasurable)
      ).aestronglyMeasurable.mul hf_int.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with n (hn : 0 < n)
    have hfn := hf_nonneg n hn
    have hl0 := twoBracketEffort_nonneg hβ₁ hβ₂ hy₁ hn.le
    have hl_le := twoBracketEffort_le_sum_mul (y₁ := y₁) hβ₁ hβ₂ hn
    have hy_nonneg : 0 ≤ n * twoBracketEffort β₁ β₂ y₁ n := mul_nonneg hn.le hl0
    have hy_bound : n * twoBracketEffort β₁ β₂ y₁ n ≤ (β₁ + β₂) * n ^ 2 := by nlinarith [hn.le]
    have htax_le : |twoBracketTaxMax α β₁ β₂ y₁ n| ≤ C₁ + C₂ * n ^ 2 := by
      rw [twoBracketTaxMax_def, twoBracketTax_def]; split_ifs with hlt
      · have h1 : |(-α + (1 - β₁) * (n * twoBracketEffort β₁ β₂ y₁ n))| ≤
            |α| + |1 - β₁| * ((β₁ + β₂) * n ^ 2) := by
          calc _ ≤ |-α| + |(1 - β₁) * (n * twoBracketEffort β₁ β₂ y₁ n)| := abs_add_le _ _
            _ = |α| + |1 - β₁| * (n * twoBracketEffort β₁ β₂ y₁ n) := by
                rw [abs_neg, abs_mul, abs_of_nonneg hy_nonneg]
            _ ≤ _ := by gcongr
        have hc1 : |α| ≤ C₁ := by dsimp [C₁]; nlinarith [abs_nonneg (1 - β₁), abs_nonneg (1 - β₂)]
        have hc2 : |1 - β₁| * (β₁ + β₂) ≤ C₂ := by
          dsimp [C₂]; nlinarith [abs_nonneg (1 - β₂), add_nonneg hβ₁ hβ₂]
        nlinarith [sq_nonneg n]
      · have hab : |n * twoBracketEffort β₁ β₂ y₁ n - y₁| ≤ (β₁ + β₂) * n ^ 2 + y₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; linarith
        have h_tri : |-α + (1 - β₁) * y₁| ≤ |-α| + |(1 - β₁) * y₁| := abs_add_le _ _
        have h2 : |(-α + (1 - β₁) * y₁ + (1 - β₂) * (n * twoBracketEffort β₁ β₂ y₁ n - y₁))| ≤
            |α| + (|1 - β₁| + |1 - β₂|) * y₁ + |1 - β₂| * ((β₁ + β₂) * n ^ 2) := by
          calc _ ≤ |-α + (1 - β₁) * y₁| +
                |(1 - β₂) * (n * twoBracketEffort β₁ β₂ y₁ n - y₁)| := abs_add_le _ _
            _ ≤ (|-α| + |(1 - β₁) * y₁|) +
                |(1 - β₂) * (n * twoBracketEffort β₁ β₂ y₁ n - y₁)| := by gcongr
            _ ≤ |α| + |1 - β₁| * y₁ + |1 - β₂| * ((β₁ + β₂) * n ^ 2 + y₁) := by
                rw [abs_neg, abs_mul, abs_of_nonneg hy₁, abs_mul]; gcongr
            _ = _ := by ring
        have hc2 : |1 - β₂| * (β₁ + β₂) ≤ C₂ := by
          dsimp [C₂]; nlinarith [abs_nonneg (1 - β₁), add_nonneg hβ₁ hβ₂]
        nlinarith [sq_nonneg n]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfn]
    exact (mul_le_mul_of_nonneg_right htax_le hfn).trans_eq (by simp only [Pi.add_apply]; ring)

theorem integrableOn_twoBracketEffort_quad {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁) :
    IntegrableOn (fun n ↦
      (n * twoBracketEffort β₁ β₂ y₁ n - (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2) * f n)
      (Ioi 0) := by
  let C : ℝ := β₁ + β₂ + (β₁ + β₂) ^ 2 / 2
  refine (hf_mom2.const_mul C).mono' ?_ ?_
  · have hmeas_l := aeStronglyMeasurable_twoBracketEffort β₁ β₂ y₁
    exact (((aemeasurable_id.mul hmeas_l.aemeasurable).sub
      ((hmeas_l.aemeasurable.pow_const 2).div_const 2)).aestronglyMeasurable).mul
      hf_int.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with n (hn : 0 < n)
    have hfn := hf_nonneg n hn
    have hl0 := twoBracketEffort_nonneg hβ₁ hβ₂ hy₁ hn.le
    have hl_le := twoBracketEffort_le_sum_mul (y₁ := y₁) hβ₁ hβ₂ hn
    have h1 : 0 ≤ n * twoBracketEffort β₁ β₂ y₁ n := mul_nonneg hn.le hl0
    have h2 : n * twoBracketEffort β₁ β₂ y₁ n ≤ (β₁ + β₂) * n ^ 2 := by nlinarith [hn.le]
    have h3 : (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2 ≤ ((β₁ + β₂) ^ 2 / 2) * n ^ 2 := by
      have := sq_le_sq' (by linarith) hl_le
      linarith [show ((β₁ + β₂) * n) ^ 2 = (β₁ + β₂) ^ 2 * n ^ 2 by ring]
    have hbound : |n * twoBracketEffort β₁ β₂ y₁ n - (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2| ≤
        C * n ^ 2 := by
      rw [abs_le]; constructor <;> [dsimp [C]; dsimp [C]] <;>
        nlinarith [sq_nonneg (twoBracketEffort β₁ β₂ y₁ n), sq_nonneg (β₁ + β₂), sq_nonneg n]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfn]
    exact (mul_le_mul_of_nonneg_right hbound hfn).trans_eq (by ring)

theorem expectedUtility_eq_quad_of_expectedTax_eq_zero {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      ∫ n in Ioi 0,
        (n * twoBracketEffort β₁ β₂ y₁ n - (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2) * f n := by
  have hint_q := integrableOn_twoBracketEffort_quad hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁
  have hint_t := integrableOn_twoBracketTaxMax hf_nonneg hf_int hf_mom2 α hβ₁ hβ₂ hy₁
  have heq : (fun n ↦ agentUtility (twoBracketTax α β₁ β₂ y₁) n
      (twoBracketEffort β₁ β₂ y₁ n) * f n) =
      fun n ↦ (n * twoBracketEffort β₁ β₂ y₁ n - (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2) * f n -
        twoBracketTaxMax α β₁ β₂ y₁ n * f n :=
    funext fun n ↦ by
      simp only [twoBracketTaxMax_def, agentUtility_apply, afterTaxIncome_apply]; ring
  rw [expectedUtility_def, heq, integral_sub hint_q hint_t,
    show ∫ n in Ioi 0, twoBracketTaxMax α β₁ β₂ y₁ n * f n = 0 from htax, sub_zero]

private lemma integral_Ioi_zero_split {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {a : ℝ}
    (ha : 0 ≤ a) : ∫ n in Ioi 0, g n = (∫ n in (0 : ℝ)..a, g n) + ∫ n in Ioi a, g n :=
  (intervalIntegral.integral_interval_add_Ioi hg (hg.mono_set (Ioi_subset_Ioi ha))).symm

private lemma integral_Ioi_zero_split2 {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ n in Ioi 0, g n = (∫ n in (0 : ℝ)..a, g n) + (∫ n in a..b, g n) + ∫ n in Ioi b, g n := by
  have hga := hg.mono_set (Ioi_subset_Ioi ha)
  have hgb := hg.mono_set (Ioi_subset_Ioi (ha.trans hab))
  rw [integral_Ioi_zero_split hg ha, ← intervalIntegral.integral_interval_add_Ioi hga hgb]; ring

theorem expectedTax_twoBracket_concave_eq_zero_iff {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hy₁ : 0 ≤ y₁) :
    expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0 ↔
      α = twoBracketConcaveAlpha f β₁ β₂ y₁ := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  have hint := integrableOn_twoBracketTaxMax hf_nonneg hf_int hf_mom2 α hβ₁ hβ₂ hy₁
  have hconst_int := hf_int.const_mul (-α)
  let g : ℝ → ℝ := fun n ↦ (if (β₁ + β₂) / 2 * n ^ 2 ≤ y₁ then (1 - β₁) * β₁ * n ^ 2
    else (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n
  have hg_eq : ∀ n, twoBracketTaxMax α β₁ β₂ y₁ n * f n = (-α) * f n + g n := by
    intro n; dsimp [g]; by_cases hle : (β₁ + β₂) / 2 * n ^ 2 ≤ y₁
    · simp only [hle, ↓reduceIte]; rw [twoBracketTaxMax_concave_of_le hβ hle]; ring
    · simp only [hle, ↓reduceIte]; rw [twoBracketTaxMax_concave_of_lt hβ (lt_of_not_ge hle)]; ring
  have hg_int : IntegrableOn g (Ioi 0) :=
    (hint.sub hconst_int).congr_fun (fun n _ ↦ by
      change twoBracketTaxMax α β₁ β₂ y₁ n * f n - (-α) * f n = g n; rw [hg_eq n]; ring)
      measurableSet_Ioi
  have hsplit : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      (-α) + ∫ n in Ioi 0, g n := by
    rw [expectedTax_def]
    change ∫ n in Ioi 0, twoBracketTaxMax α β₁ β₂ y₁ n * f n = _
    rw [show (fun n ↦ twoBracketTaxMax α β₁ β₂ y₁ n * f n) = fun n ↦ (-α) * f n + g n from
      funext hg_eq, integral_add hconst_int hg_int, integral_const_mul, hf_prob, mul_one]
  have hval : ∫ n in Ioi 0, g n = twoBracketConcaveAlpha f β₁ β₂ y₁ := by
    rw [twoBracketConcaveAlpha_def]
    rcases eq_or_lt_of_le (add_nonneg hβ₁ hβ₂) with hsum0 | hsum_pos
    · have hb1 : β₁ = 0 := by linarith
      have hb2 : β₂ = 0 := by linarith
      subst hb1 hb2; have hk : kinkSkill₃ 0 0 y₁ = 0 := by simp [kinkSkill₃_def]
      rw [hk, intervalIntegral.integral_same, zero_add]
      exact setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by dsimp [g]; split_ifs <;> ring
    · have hk_nonneg : 0 ≤ kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_nonneg _
      rw [integral_Ioi_zero_split hg_int hk_nonneg]; congr 1
      · rw [intervalIntegral.integral_of_le hk_nonneg, intervalIntegral.integral_of_le hk_nonneg]
        exact setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ by
          dsimp [g]; simp [(le_kinkSkill₃_iff hy₁ hsum_pos hn.1.le).mp hn.2]
      · exact setIntegral_congr_fun measurableSet_Ioi fun n (hn : kinkSkill₃ β₁ β₂ y₁ < n) ↦ by
          have hgt := (kinkSkill₃_lt_iff hy₁ hsum_pos (hk_nonneg.trans hn.le)).mp hn
          dsimp [g]; simp [not_le_of_gt hgt]
  rw [hsplit, hval]; constructor <;> intro h <;> linarith

theorem twoBracket_budget_alpha_concave {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hβ₂ : β₂ ≤ 1) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    α = (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
      ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n ∧
    0 ≤ α := by
  have hα := (expectedTax_twoBracket_concave_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
    hβ₁ hβ hy₁).mp htax
  refine ⟨hα, ?_⟩
  rw [hα, twoBracketConcaveAlpha_def]
  have hk0 : 0 ≤ kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_nonneg _
  refine add_nonneg ?_ (setIntegral_nonneg measurableSet_Ioi fun n hn ↦ ?_)
  · rw [intervalIntegral.integral_of_le hk0]
    refine setIntegral_nonneg measurableSet_Ioc fun n hn ↦ ?_
    have hfn := hf_nonneg n hn.1; have h1b1 : 0 ≤ 1 - β₁ := sub_nonneg.mpr (hβ.trans hβ₂)
    positivity
  · have hfn := hf_nonneg n (lt_of_le_of_lt hk0 hn)
    have h1b2 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂
    have hb21 : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ
    have hb2_nonneg : 0 ≤ β₂ := hβ₁.trans hβ
    positivity

theorem expectedTax_twoBracket_convex_eq_zero_iff {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁) :
    expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0 ↔
      α = twoBracketConvexAlpha f β₁ β₂ y₁ := by
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  have hint := integrableOn_twoBracketTaxMax hf_nonneg hf_int hf_mom2 α hβ₁.le hβ₂.le hy₁
  have hconst_int := hf_int.const_mul (-α)
  let g : ℝ → ℝ := fun n ↦ (if β₁ * n ^ 2 < y₁ then (1 - β₁) * β₁ * n ^ 2
    else if β₂ * n ^ 2 < y₁ then (1 - β₁) * y₁
    else (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n
  have hg_eq : ∀ n ∈ Ioi (0 : ℝ), twoBracketTaxMax α β₁ β₂ y₁ n * f n = (-α) * f n + g n := by
    intro n hn; dsimp [g]; by_cases h1 : β₁ * n ^ 2 < y₁
    · simp only [h1, ↓reduceIte]; rw [twoBracketTaxMax_convex_of_lt hβ h1]; ring
    · simp only [h1, ↓reduceIte]; by_cases h2 : β₂ * n ^ 2 < y₁
      · simp only [h2, ↓reduceIte]
        rw [twoBracketTaxMax_convex_of_mid hβ hβ₂.le hn.le (le_of_not_gt h1) h2]; ring
      · simp only [h2, ↓reduceIte]; rw [twoBracketTaxMax_convex_of_ge hβ (le_of_not_gt h2)]; ring
  have hg_int : IntegrableOn g (Ioi 0) :=
    (hint.sub hconst_int).congr_fun (fun n hn ↦ by
      change twoBracketTaxMax α β₁ β₂ y₁ n * f n - (-α) * f n = g n; rw [hg_eq n hn]; ring)
      measurableSet_Ioi
  have hsplit : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      (-α) + ∫ n in Ioi 0, g n := by
    rw [expectedTax_def]
    change ∫ n in Ioi 0, twoBracketTaxMax α β₁ β₂ y₁ n * f n = _
    rw [setIntegral_congr_fun measurableSet_Ioi hg_eq, integral_add hconst_int hg_int,
      integral_const_mul, hf_prob, mul_one]
  have hn1_nonneg : 0 ≤ kinkSkill₁ β₁ y₁ := Real.sqrt_nonneg _
  have hn12 : kinkSkill₁ β₁ y₁ ≤ kinkSkill₂ β₂ y₁ := kinkSkill₁_le_kinkSkill₂ hβ₂ hβ hy₁
  have hval : ∫ n in Ioi 0, g n = twoBracketConvexAlpha f β₁ β₂ y₁ := by
    rw [twoBracketConvexAlpha_def, integral_Ioi_zero_split2 hg_int hn1_nonneg hn12]; congr 1
    · congr 1
      · rw [intervalIntegral.integral_of_le hn1_nonneg, intervalIntegral.integral_of_le hn1_nonneg,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun n hn ↦ by
          dsimp [g]; simp [(lt_kinkSkill₁_iff hβ₁ hn.1.le).mp hn.2]
      · rw [intervalIntegral.integral_of_le hn12, intervalIntegral.integral_of_le hn12,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ ?_
        have hn0 : 0 ≤ n := hn1_nonneg.trans hn.1.le
        have h1 : y₁ ≤ β₁ * n ^ 2 := (kinkSkill₁_le_iff hβ₁ hn0).mp hn.1.le
        have h2 : β₂ * n ^ 2 ≤ y₁ := (le_kinkSkill₂_iff hβ₂ hy₁ hn0).mp hn.2
        dsimp [g]; simp only [not_lt_of_ge h1, ↓reduceIte]
        rcases lt_or_eq_of_le h2 with h2lt | h2eq
        · simp only [h2lt, ↓reduceIte]
        · simp only [h2eq, lt_self_iff_false, ↓reduceIte]
          rw [show (1 - β₂) * β₂ * n ^ 2 = (1 - β₂) * (β₂ * n ^ 2) by ring, h2eq]; ring
    · exact setIntegral_congr_fun measurableSet_Ioi fun n (hn : kinkSkill₂ β₂ y₁ < n) ↦ by
        have h2 : y₁ ≤ β₂ * n ^ 2 :=
          (kinkSkill₂_le_iff hβ₂ ((hn1_nonneg.trans hn12).trans hn.le)).mp hn.le
        have h1 : y₁ ≤ β₁ * n ^ 2 := h2.trans (by nlinarith [sq_nonneg n])
        dsimp [g]; simp [not_lt_of_ge h1, not_lt_of_ge h2]
  rw [hsplit, hval]; constructor <;> intro h <;> linarith

theorem twoBracket_budget_alpha_convex {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hβ₁ : β₁ ≤ 1) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    α = (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
      (1 - β₁) * y₁ * (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, f n) +
      ∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n ∧
    0 ≤ α := by
  have hα := (expectedTax_twoBracket_convex_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
    hβ₂ hβ hy₁).mp htax
  refine ⟨hα, ?_⟩
  rw [hα, twoBracketConvexAlpha_def]
  have hk1 : 0 ≤ kinkSkill₁ β₁ y₁ := Real.sqrt_nonneg _
  have hk12 := kinkSkill₁_le_kinkSkill₂ hβ₂ hβ hy₁
  refine add_nonneg (add_nonneg ?_ ?_) (setIntegral_nonneg measurableSet_Ioi fun n hn ↦ ?_)
  · rw [intervalIntegral.integral_of_le hk1]
    refine setIntegral_nonneg measurableSet_Ioc fun n hn ↦ ?_
    have hfn := hf_nonneg n hn.1; have h1b1 : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁
    have hb1_nonneg : 0 ≤ β₁ := hβ₂.le.trans hβ; positivity
  · rw [intervalIntegral.integral_of_le hk12]
    refine mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) hy₁)
      (setIntegral_nonneg measurableSet_Ioc fun n hn ↦ hf_nonneg n (lt_of_le_of_lt hk1 hn.1))
  · have hn_pos : 0 < n := lt_of_le_of_lt (Real.sqrt_nonneg _) hn
    have hy_le : y₁ ≤ β₂ * n ^ 2 := (kinkSkill₂_le_iff hβ₂ hn_pos.le).mp hn.le
    have h1b2 : 0 ≤ 1 - β₂ := sub_nonneg.mpr (hβ.trans hβ₁)
    have h1b1 : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁
    exact mul_nonneg (by nlinarith) (hf_nonneg n hn_pos)

theorem twoBracket_expectedUtility_concave {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  have hint_q := integrableOn_twoBracketEffort_quad hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁
  rw [expectedUtility_eq_quad_of_expectedTax_eq_zero hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁ htax]
  rcases eq_or_lt_of_le (add_nonneg hβ₁ hβ₂) with hsum0 | hsum_pos
  · have hb1 : β₁ = 0 := by linarith
    have hb2 : β₂ = 0 := by linarith
    subst hb1 hb2; have hk : kinkSkill₃ 0 0 y₁ = 0 := by simp [kinkSkill₃_def]
    rw [hk, intervalIntegral.integral_same, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by simp [twoBracketEffort_def, hy₁]
  · have hk_nonneg : 0 ≤ kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_nonneg _
    rw [integral_Ioi_zero_split hint_q hk_nonneg]; congr 1
    · rw [intervalIntegral.integral_of_le hk_nonneg, intervalIntegral.integral_of_le hk_nonneg]
      exact setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ by
        rw [(lemmaonekink_concave_le (α := α) hβ hsum_pos hy₁ hn.1.le hn.2).1]; ring
    · exact setIntegral_congr_fun measurableSet_Ioi fun n (hn : kinkSkill₃ β₁ β₂ y₁ < n) ↦ by
        rw [(lemmaonekink_concave_gt (α := α) hβ hsum_pos hy₁ (hk_nonneg.trans hn.le) hn).1]; ring

theorem twoBracket_expectedUtility_convex {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
        (∫ n in Ioi (kinkSkill₂ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n) +
        ∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n := by
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  have hint_q := integrableOn_twoBracketEffort_quad hf_nonneg hf_int hf_mom2 hβ₁.le hβ₂.le hy₁
  have hn1_nonneg : 0 ≤ kinkSkill₁ β₁ y₁ := Real.sqrt_nonneg _
  have hn12 : kinkSkill₁ β₁ y₁ ≤ kinkSkill₂ β₂ y₁ := kinkSkill₁_le_kinkSkill₂ hβ₂ hβ hy₁
  rw [expectedUtility_eq_quad_of_expectedTax_eq_zero hf_nonneg hf_int hf_mom2 hβ₁.le hβ₂.le hy₁
    htax, integral_Ioi_zero_split2 hint_q hn1_nonneg hn12, add_right_comm]
  congr 1
  · congr 1
    · rw [intervalIntegral.integral_of_le hn1_nonneg, intervalIntegral.integral_of_le hn1_nonneg,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun n hn ↦ by
        rw [(lemmaonekink_convex (α := α) hβ₂ hβ hy₁ hn.1.le).1 hn.2 |>.1]; ring
    · exact setIntegral_congr_fun measurableSet_Ioi fun n (hn : kinkSkill₂ β₂ y₁ < n) ↦ by
        rw [(lemmaonekink_convex (α := α) hβ₂ hβ hy₁ ((hn1_nonneg.trans hn12).trans hn.le)).2.2
          hn.le |>.1]; ring
  · rw [intervalIntegral.integral_of_le hn12, intervalIntegral.integral_of_le hn12]
    refine setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ ?_
    have hn_pos : 0 < n := lt_of_le_of_lt hn1_nonneg hn.1
    rw [(lemmaonekink_convex (α := α) hβ₂ hβ hy₁ hn_pos.le).2.1 ⟨hn.1.le, hn.2⟩ |>.1,
      mul_div_cancel₀ y₁ hn_pos.ne']
    congr 1; field_simp [hn_pos.ne']

/-! ### Partial Derivatives of Reduced Expected Utility -/

private lemma hasDerivAt_sqrt_div_const_add {a b x : ℝ} (ha : 0 < a) (hbx : 0 < b + x) :
    HasDerivAt (fun s ↦ Real.sqrt (a / (b + s)))
      (-a / (2 * (b + x) ^ 2 * Real.sqrt (a / (b + x)))) x := by
  have hd : HasDerivAt (fun s ↦ a / (b + s)) (-a / (b + x) ^ 2) x := by
    simpa [div_eq_mul_inv, mul_comm] using
      (((hasDerivAt_id x).const_add b).fun_inv hbx.ne').const_mul a
  have hsq_ne : Real.sqrt (a / (b + x)) ≠ 0 := (Real.sqrt_pos.mpr (div_pos ha hbx)).ne'
  convert hd.sqrt (div_ne_zero ha.ne' hbx.ne') using 1
  field_simp [hbx.ne', hsq_ne]

private lemma hasDerivAt_kinkSkill₃_beta₂ {β₁ β₂ y₁ : ℝ} (hsum : 0 < β₁ + β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ kinkSkill₃ β₁ s y₁)
      (-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) β₂ := by
  have hsq_ne : Real.sqrt (2 * y₁ / (β₁ + β₂)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by positivity) hsum)).ne'
  convert hasDerivAt_sqrt_div_const_add (a := 2 * y₁) (b := β₁) (x := β₂)
    (by positivity) hsum using 1
  · ext s; simp [kinkSkill₃_def]
  · simp only [kinkSkill₃_def]; field_simp [hsum.ne', hsq_ne]

private lemma hasDerivAt_kinkSkill₃_beta₁ {β₁ β₂ y₁ : ℝ} (hsum : 0 < β₁ + β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ kinkSkill₃ s β₂ y₁)
      (-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) β₁ := by
  have hsq_ne : Real.sqrt (2 * y₁ / (β₁ + β₂)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by positivity) hsum)).ne'
  convert hasDerivAt_sqrt_div_const_add (a := 2 * y₁) (b := β₂) (x := β₁)
    (by positivity) (by linarith) using 1
  · ext s; simp [kinkSkill₃_def, add_comm]
  · simp only [kinkSkill₃_def, add_comm]; field_simp [hsum.ne', hsq_ne]

private lemma hasDerivAt_kinkSkill₁ {β₁ y₁ : ℝ} (hβ₁ : 0 < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ kinkSkill₁ s y₁) (-y₁ / (2 * β₁ ^ 2 * kinkSkill₁ β₁ y₁)) β₁ := by
  convert hasDerivAt_sqrt_div_const_add (a := y₁) (b := 0) (x := β₁) hy₁ (by linarith) using 1 <;>
    simp [kinkSkill₁_def]

private lemma hasDerivAt_kinkSkill₂ {β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ kinkSkill₂ s y₁) (-y₁ / (2 * β₂ ^ 2 * kinkSkill₂ β₂ y₁)) β₂ :=
  hasDerivAt_kinkSkill₁ hβ₂ hy₁

private lemma hasDerivAt_sub_half_sq (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - x) x := by
  have hd := (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)
  convert hd using 1; norm_num

private lemma hasDerivAt_integral_zero_comp {φ g : ℝ → ℝ} {x₀ g' : ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_int : IntegrableOn φ (Ioi 0))
    (hg : HasDerivAt g g' x₀) (hg_pos : 0 < g x₀) :
    HasDerivAt (fun x ↦ ∫ n in (0 : ℝ)..g x, φ n) (φ (g x₀) * g') x₀ :=
  (intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hg_pos.le).mpr
      (hφ_int.mono_set Ioc_subset_Ioi_self))
    ((hφ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi (g x₀) hg_pos)
    (hφ_cont.continuousAt (Ici_mem_nhds hg_pos))).comp x₀ hg

private lemma hasDerivAt_integral_Ioi_comp {φ g : ℝ → ℝ} {x₀ g' : ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_int : IntegrableOn φ (Ioi 0))
    (hg : HasDerivAt g g' x₀) (hg_pos : 0 < g x₀) :
    HasDerivAt (fun x ↦ ∫ n in Ioi (g x), φ n) (-φ (g x₀) * g') x₀ := by
  have hsub := (hasDerivAt_const x₀ (∫ n in Ioi 0, φ n)).fun_sub
    (hasDerivAt_integral_zero_comp hφ_cont hφ_int hg hg_pos)
  have hev : ∀ᶠ x in 𝓝 x₀, ∫ n in Ioi (g x), φ n =
      (∫ n in Ioi 0, φ n) - ∫ n in (0 : ℝ)..g x, φ n :=
    (continuousAt_const.eventually_lt hg.continuousAt hg_pos).mono fun x hx ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hφ_int
        (hφ_int.mono_set (Ioi_subset_Ioi hx.le)))
  simpa using hsub.congr_of_eventuallyEq hev

private lemma concaveDerivTerm_nonneg {f : ℝ → ℝ} (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n)
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hβ₂ : β₂ < 1) (hy₁ : 0 < y₁) :
    0 ≤ (-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
        (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
        f (kinkSkill₃ β₁ β₂ y₁) := by
  have hsum : 0 < β₁ + β₂ := by linarith
  have hk_pos : 0 < kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_pos.mpr (div_pos (by linarith) hsum)
  have hneg1 : -y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hprod12 : 0 ≤ (-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) * (β₁ - β₂) :=
    mul_nonneg_of_nonpos_of_nonpos hneg1 (by linarith)
  have hpos3 : 0 ≤ 1 - (β₁ + β₂) / 2 := by linarith
  have hpos5 : 0 ≤ f (kinkSkill₃ β₁ β₂ y₁) := hf_nonneg _ hk_pos
  exact mul_nonneg (mul_nonneg (mul_nonneg hprod12 hpos3) (sq_nonneg _)) hpos5

private lemma twoBracketConcaveUtility_split (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConcaveUtility f β₁ β₂ y₁ =
      (β₁ - β₁ ^ 2 / 2) * (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, n ^ 2 * f n) +
        (β₂ - β₂ ^ 2 / 2) * ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), n ^ 2 * f n := by
  rw [twoBracketConcaveUtility_def, ← intervalIntegral.integral_const_mul, ← integral_const_mul]
  congr 1
  · exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

theorem hasDerivAt_twoBracketConcaveUtility_beta₂ {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ twoBracketConcaveUtility f β₁ s y₁)
      ((-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
          (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
          f (kinkSkill₃ β₁ β₂ y₁) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (1 - β₂) * n ^ 2 * f n) β₂ := by
  have hsum : 0 < β₁ + β₂ := by linarith
  have hk_pos : 0 < kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_pos.mpr (div_pos (by linarith) hsum)
  have hφ : ContinuousOn (fun n ↦ n ^ 2 * f n) (Ici 0) :=
    (continuous_pow 2).continuousOn.mul hf_cont
  have hdn3 := hasDerivAt_kinkSkill₃_beta₂ hsum hy₁
  have hd1 := (hasDerivAt_integral_zero_comp (g := fun s ↦ kinkSkill₃ β₁ s y₁)
    hφ hf_mom2 hdn3 hk_pos).const_mul (β₁ - β₁ ^ 2 / 2)
  have hd2 := (hasDerivAt_sub_half_sq β₂).fun_mul
    (hasDerivAt_integral_Ioi_comp (g := fun s ↦ kinkSkill₃ β₁ s y₁) hφ hf_mom2 hdn3 hk_pos)
  rw [show (fun s ↦ twoBracketConcaveUtility f β₁ s y₁) = _ from
    funext fun s ↦ twoBracketConcaveUtility_split f β₁ s y₁]
  convert hd1.fun_add hd2 using 1
  rw [show (fun n ↦ (1 - β₂) * n ^ 2 * f n) = fun n ↦ (1 - β₂) * (n ^ 2 * f n) from
    funext fun _ ↦ mul_assoc _ _ _, integral_const_mul]; ring

theorem deriv_twoBracketConcaveUtility_beta₂_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n)
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hβ₂ : β₂ < 1) (hy₁ : 0 < y₁) :
    0 ≤ (-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
        (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
        f (kinkSkill₃ β₁ β₂ y₁) +
      ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (1 - β₂) * n ^ 2 * f n := by
  have hsum : 0 < β₁ + β₂ := by linarith
  have hk_pos : 0 < kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_pos.mpr (div_pos (by linarith) hsum)
  refine add_nonneg (concaveDerivTerm_nonneg hf_nonneg hβ₁ hβ hβ₂ hy₁)
    (setIntegral_nonneg measurableSet_Ioi fun n (hn : kinkSkill₃ β₁ β₂ y₁ < n) ↦ ?_)
  have hfn := hf_nonneg n (hk_pos.trans hn); have h1b2 : 0 ≤ 1 - β₂ := by linarith
  exact mul_nonneg (mul_nonneg h1b2 (sq_nonneg n)) hfn

theorem hasDerivAt_twoBracketConcaveUtility_beta₁ {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ twoBracketConcaveUtility f s β₂ y₁)
      ((-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
          (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
          f (kinkSkill₃ β₁ β₂ y₁) +
        ∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 - β₁) * n ^ 2 * f n) β₁ := by
  have hsum : 0 < β₁ + β₂ := by linarith
  have hk_pos : 0 < kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_pos.mpr (div_pos (by linarith) hsum)
  have hφ : ContinuousOn (fun n ↦ n ^ 2 * f n) (Ici 0) :=
    (continuous_pow 2).continuousOn.mul hf_cont
  have hdn3 := hasDerivAt_kinkSkill₃_beta₁ hsum hy₁
  have hd1 := (hasDerivAt_sub_half_sq β₁).fun_mul
    (hasDerivAt_integral_zero_comp (g := fun s ↦ kinkSkill₃ s β₂ y₁) hφ hf_mom2 hdn3 hk_pos)
  have hd2 := (hasDerivAt_integral_Ioi_comp (g := fun s ↦ kinkSkill₃ s β₂ y₁)
    hφ hf_mom2 hdn3 hk_pos).const_mul (β₂ - β₂ ^ 2 / 2)
  rw [show (fun s ↦ twoBracketConcaveUtility f s β₂ y₁) = _ from
    funext fun s ↦ twoBracketConcaveUtility_split f s β₂ y₁]
  convert hd1.fun_add hd2 using 1
  rw [show (fun n ↦ (1 - β₁) * n ^ 2 * f n) = fun n ↦ (1 - β₁) * (n ^ 2 * f n) from
    funext fun _ ↦ mul_assoc _ _ _, intervalIntegral.integral_const_mul]; ring

theorem deriv_twoBracketConcaveUtility_beta₁_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n)
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hβ₂ : β₂ < 1) (hy₁ : 0 < y₁) :
    0 ≤ (-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
        (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
        f (kinkSkill₃ β₁ β₂ y₁) +
      ∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 - β₁) * n ^ 2 * f n := by
  have hsum : 0 < β₁ + β₂ := by linarith
  have hk_pos : 0 < kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_pos.mpr (div_pos (by linarith) hsum)
  refine add_nonneg (concaveDerivTerm_nonneg hf_nonneg hβ₁ hβ hβ₂ hy₁) ?_
  rw [intervalIntegral.integral_of_le hk_pos.le]
  refine setIntegral_nonneg measurableSet_Ioc fun n hn ↦ ?_
  have hfn := hf_nonneg n hn.1; have h1b1 : 0 ≤ 1 - β₁ := by linarith
  exact mul_nonneg (mul_nonneg h1b1 (sq_nonneg n)) hfn

private lemma middleIntegrand_continuousOn {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (y₁ : ℝ) : ContinuousOn (fun n : ℝ ↦ (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n) (Ioi 0) :=
  (continuousOn_const.sub (continuousOn_const.div (by fun_prop)
    fun _ (hn : 0 < _) ↦ by positivity)).mul (hf_cont.mono Ioi_subset_Ici_self)

private lemma hasDerivAt_intervalIntegral_right_pos {ψ g : ℝ → ℝ} {a x₀ g' : ℝ}
    (hψ_cont : ContinuousOn ψ (Ioi 0)) (ha : 0 < a) (hg : HasDerivAt g g' x₀)
    (hg_pos : 0 < g x₀) :
    HasDerivAt (fun x ↦ ∫ n in a..g x, ψ n) (ψ (g x₀) * g') x₀ := by
  have hsub : uIcc a (g x₀) ⊆ Ioi 0 := fun _ hn ↦ lt_of_lt_of_le (lt_min ha hg_pos) hn.1
  exact (intervalIntegral.integral_hasDerivAt_right (hψ_cont.mono hsub).intervalIntegrable
    (hψ_cont.stronglyMeasurableAtFilter isOpen_Ioi (g x₀) hg_pos)
    (hψ_cont.continuousAt (Ioi_mem_nhds hg_pos))).comp x₀ hg

private lemma hasDerivAt_intervalIntegral_left_pos {ψ g : ℝ → ℝ} {b x₀ g' : ℝ}
    (hψ_cont : ContinuousOn ψ (Ioi 0)) (hb : 0 < b) (hg : HasDerivAt g g' x₀)
    (hg_pos : 0 < g x₀) :
    HasDerivAt (fun x ↦ ∫ n in g x..b, ψ n) (-ψ (g x₀) * g') x₀ := by
  have hsub : uIcc (g x₀) b ⊆ Ioi 0 := fun _ hn ↦ lt_of_lt_of_le (lt_min hg_pos hb) hn.1
  exact (intervalIntegral.integral_hasDerivAt_left (hψ_cont.mono hsub).intervalIntegrable
    (hψ_cont.stronglyMeasurableAtFilter isOpen_Ioi (g x₀) hg_pos)
    (hψ_cont.continuousAt (Ioi_mem_nhds hg_pos))).comp x₀ hg

theorem twoBracketConvex_boundary_vanish {β y₁ : ℝ} (hβ : 0 < β) (hy₁ : 0 ≤ y₁) :
    (y₁ - y₁ ^ 2 / (2 * (Real.sqrt (y₁ / β)) ^ 2)) -
      (β - β ^ 2 / 2) * (Real.sqrt (y₁ / β)) ^ 2 = 0 := by
  rw [Real.sq_sqrt (div_nonneg hy₁ hβ.le)]
  rcases eq_or_lt_of_le hy₁ with rfl | hy_pos
  · simp
  · field_simp [hβ.ne', hy_pos.ne']; ring

theorem hasDerivAt_twoBracketConvexUtility_beta₂ {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ twoBracketConvexUtility f β₁ s y₁)
      ((-y₁ / (2 * β₂ ^ 2 * kinkSkill₂ β₂ y₁)) *
          ((y₁ - y₁ ^ 2 / (2 * (kinkSkill₂ β₂ y₁) ^ 2)) -
            (β₂ - β₂ ^ 2 / 2) * (kinkSkill₂ β₂ y₁) ^ 2) * f (kinkSkill₂ β₂ y₁) +
        ∫ n in Ioi (kinkSkill₂ β₂ y₁), (1 - β₂) * n ^ 2 * f n) β₂ := by
  have hβ₁ : 0 < β₁ := hβ₂.trans hβ
  have hn1_pos : 0 < kinkSkill₁ β₁ y₁ := Real.sqrt_pos.mpr (by positivity)
  have hn2_pos : 0 < kinkSkill₂ β₂ y₁ := Real.sqrt_pos.mpr (by positivity)
  have hφ : ContinuousOn (fun n ↦ n ^ 2 * f n) (Ici 0) :=
    (continuous_pow 2).continuousOn.mul hf_cont
  have hdn2 := hasDerivAt_kinkSkill₂ hβ₂ hy₁
  have hd2 := (hasDerivAt_sub_half_sq β₂).fun_mul
    (hasDerivAt_integral_Ioi_comp (g := fun s ↦ kinkSkill₂ s y₁) hφ hf_mom2 hdn2 hn2_pos)
  have hdM := hasDerivAt_intervalIntegral_right_pos (g := fun s ↦ kinkSkill₂ s y₁)
    (middleIntegrand_continuousOn hf_cont y₁) hn1_pos hdn2 hn2_pos
  rw [show (fun s ↦ twoBracketConvexUtility f β₁ s y₁) =
      fun s ↦ (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
        (s - s ^ 2 / 2) * (∫ n in Ioi (kinkSkill₂ s y₁), n ^ 2 * f n) +
        ∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ s y₁, (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n by
    ext s; rw [twoBracketConvexUtility_def, ← integral_const_mul]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring]
  convert ((hasDerivAt_const β₂ _).fun_add hd2).fun_add hdM using 1
  rw [show (fun n ↦ (1 - β₂) * n ^ 2 * f n) = fun n ↦ (1 - β₂) * (n ^ 2 * f n) from
    funext fun _ ↦ mul_assoc _ _ _, integral_const_mul]; ring

theorem hasDerivAt_twoBracketConvexUtility_beta₂' {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ twoBracketConvexUtility f β₁ s y₁)
      (∫ n in Ioi (kinkSkill₂ β₂ y₁), (1 - β₂) * n ^ 2 * f n) β₂ := by
  convert hasDerivAt_twoBracketConvexUtility_beta₂ hf_cont hf_mom2 hβ₂ hβ hy₁ using 1
  rw [kinkSkill₂_def, twoBracketConvex_boundary_vanish hβ₂ hy₁.le]; ring

theorem deriv_twoBracketConvexUtility_beta₂_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁)
    (hβ₁ : β₁ < 1) (hy₁ : 0 < y₁) :
    0 ≤ ∫ n in Ioi (kinkSkill₂ β₂ y₁), (1 - β₂) * n ^ 2 * f n := by
  have hk_pos : 0 < kinkSkill₂ β₂ y₁ := Real.sqrt_pos.mpr (by positivity)
  refine setIntegral_nonneg measurableSet_Ioi fun n (hn : kinkSkill₂ β₂ y₁ < n) ↦ ?_
  have hfn := hf_nonneg n (hk_pos.trans hn); have h1b2 : 0 ≤ 1 - β₂ := by linarith
  exact mul_nonneg (mul_nonneg h1b2 (sq_nonneg n)) hfn

theorem hasDerivAt_twoBracketConvexUtility_beta₁ {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ twoBracketConvexUtility f s β₂ y₁)
      (-((-y₁ / (2 * β₁ ^ 2 * kinkSkill₁ β₁ y₁)) *
          ((y₁ - y₁ ^ 2 / (2 * (kinkSkill₁ β₁ y₁) ^ 2)) -
            (β₁ - β₁ ^ 2 / 2) * (kinkSkill₁ β₁ y₁) ^ 2) * f (kinkSkill₁ β₁ y₁)) +
        ∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * n ^ 2 * f n) β₁ := by
  have hβ₁ : 0 < β₁ := hβ₂.trans hβ
  have hn1_pos : 0 < kinkSkill₁ β₁ y₁ := Real.sqrt_pos.mpr (by positivity)
  have hn2_pos : 0 < kinkSkill₂ β₂ y₁ := Real.sqrt_pos.mpr (by positivity)
  have hφ : ContinuousOn (fun n ↦ n ^ 2 * f n) (Ici 0) :=
    (continuous_pow 2).continuousOn.mul hf_cont
  have hdn1 := hasDerivAt_kinkSkill₁ hβ₁ hy₁
  have hd1 := (hasDerivAt_sub_half_sq β₁).fun_mul
    (hasDerivAt_integral_zero_comp (g := fun s ↦ kinkSkill₁ s y₁) hφ hf_mom2 hdn1 hn1_pos)
  have hdM := hasDerivAt_intervalIntegral_left_pos (g := fun s ↦ kinkSkill₁ s y₁)
    (middleIntegrand_continuousOn hf_cont y₁) hn2_pos hdn1 hn1_pos
  rw [show (fun s ↦ twoBracketConvexUtility f s β₂ y₁) =
      fun s ↦ (s - s ^ 2 / 2) * (∫ n in (0 : ℝ)..kinkSkill₁ s y₁, n ^ 2 * f n) +
        (∫ n in Ioi (kinkSkill₂ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n) +
        ∫ n in kinkSkill₁ s y₁..kinkSkill₂ β₂ y₁, (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n by
    ext s; rw [twoBracketConvexUtility_def, ← intervalIntegral.integral_const_mul]
    congr 2; exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
  convert (hd1.fun_add (hasDerivAt_const β₁ _)).fun_add hdM using 1
  rw [show (fun n ↦ (1 - β₁) * n ^ 2 * f n) = fun n ↦ (1 - β₁) * (n ^ 2 * f n) from
    funext fun _ ↦ mul_assoc _ _ _, intervalIntegral.integral_const_mul]; ring

theorem hasDerivAt_twoBracketConvexUtility_beta₁' {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ twoBracketConvexUtility f s β₂ y₁)
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * n ^ 2 * f n) β₁ := by
  convert hasDerivAt_twoBracketConvexUtility_beta₁ hf_cont hf_mom2 hβ₂ hβ hy₁ using 1
  rw [kinkSkill₁_def, twoBracketConvex_boundary_vanish (hβ₂.trans hβ) hy₁.le]; ring

theorem deriv_twoBracketConvexUtility_beta₁_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁)
    (hβ₁ : β₁ < 1) (hy₁ : 0 < y₁) :
    0 ≤ ∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * n ^ 2 * f n := by
  have hβ₁_pos : 0 < β₁ := hβ₂.trans hβ
  have hk_pos : 0 < kinkSkill₁ β₁ y₁ := Real.sqrt_pos.mpr (by positivity)
  rw [intervalIntegral.integral_of_le hk_pos.le]
  refine setIntegral_nonneg measurableSet_Ioc fun n hn ↦ ?_
  have hfn := hf_nonneg n hn.1; have h1b1 : 0 ≤ 1 - β₁ := by linarith
  exact mul_nonneg (mul_nonneg h1b1 (sq_nonneg n)) hfn

theorem hasDerivAt_expectedUtility_concave_beta₂ {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_cont : ContinuousOn f (Ici 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ expectedUtility f
        (twoBracketTax (twoBracketConcaveAlpha f β₁ s y₁) β₁ s y₁)
        (twoBracketEffort β₁ s y₁))
      ((-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
          (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
          f (kinkSkill₃ β₁ β₂ y₁) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (1 - β₂) * n ^ 2 * f n) β₂ :=
  (hasDerivAt_twoBracketConcaveUtility_beta₂ hf_cont hf_mom2 hβ₁ hβ hy₁).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hβ) fun _ (hs : β₁ < _) ↦
      twoBracket_expectedUtility_concave hf_nonneg hf_int hf_mom2 hβ₁.le hs.le hy₁.le
        ((expectedTax_twoBracket_concave_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
          hβ₁.le hs.le hy₁.le).mpr rfl))

theorem hasDerivAt_expectedUtility_concave_beta₁ {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_cont : ContinuousOn f (Ici 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ expectedUtility f
        (twoBracketTax (twoBracketConcaveAlpha f s β₂ y₁) s β₂ y₁)
        (twoBracketEffort s β₂ y₁))
      ((-y₁ / ((β₁ + β₂) ^ 2 * kinkSkill₃ β₁ β₂ y₁)) *
          (β₁ - β₂) * (1 - (β₁ + β₂) / 2) * (kinkSkill₃ β₁ β₂ y₁) ^ 2 *
          f (kinkSkill₃ β₁ β₂ y₁) +
        ∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 - β₁) * n ^ 2 * f n) β₁ :=
  (hasDerivAt_twoBracketConcaveUtility_beta₁ hf_cont hf_mom2 hβ₁ hβ hy₁).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hβ₁ hβ) fun _ ⟨hs0, hs2⟩ ↦
      twoBracket_expectedUtility_concave hf_nonneg hf_int hf_mom2 hs0.le hs2.le hy₁.le
        ((expectedTax_twoBracket_concave_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
          hs0.le hs2.le hy₁.le).mpr rfl))

theorem hasDerivAt_expectedUtility_convex_beta₂ {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_cont : ContinuousOn f (Ici 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ expectedUtility f
        (twoBracketTax (twoBracketConvexAlpha f β₁ s y₁) β₁ s y₁)
        (twoBracketEffort β₁ s y₁))
      (∫ n in Ioi (kinkSkill₂ β₂ y₁), (1 - β₂) * n ^ 2 * f n) β₂ :=
  (hasDerivAt_twoBracketConvexUtility_beta₂' hf_cont hf_mom2 hβ₂ hβ hy₁).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hβ₂ hβ) fun _ ⟨hs0, hs1⟩ ↦
      twoBracket_expectedUtility_convex hf_nonneg hf_int hf_mom2 hs0 hs1.le hy₁.le
        ((expectedTax_twoBracket_convex_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
          hs0 hs1.le hy₁.le).mpr rfl))

theorem hasDerivAt_expectedUtility_convex_beta₁ {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_cont : ContinuousOn f (Ici 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ < β₁) (hy₁ : 0 < y₁) :
    HasDerivAt (fun s ↦ expectedUtility f
        (twoBracketTax (twoBracketConvexAlpha f s β₂ y₁) s β₂ y₁)
        (twoBracketEffort s β₂ y₁))
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * n ^ 2 * f n) β₁ :=
  (hasDerivAt_twoBracketConvexUtility_beta₁' hf_cont hf_mom2 hβ₂ hβ hy₁).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hβ) fun _ (hs : β₂ < _) ↦
      twoBracket_expectedUtility_convex hf_nonneg hf_int hf_mom2 hβ₂ hs.le hy₁.le
        ((expectedTax_twoBracket_convex_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
          hβ₂ hs.le hy₁.le).mpr rfl))

/-! ### Main Optimality Theorem -/

theorem expectedUtility_noTax (f : ℝ → ℝ) :
    expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) =
      (1 / 2) * ∫ n in Ioi 0, n ^ 2 * f n ∧
    expectedTax f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) = 0 := by
  have htax0 : ∀ y : ℝ, twoBracketTax 0 1 1 0 y = 0 := fun y ↦ by
    rw [twoBracketTax_eq_linearTax, linearTax_def]; ring
  have heff : ∀ n : ℝ, twoBracketEffort 1 1 0 n = n := fun n ↦ by simp [twoBracketEffort_def]
  refine ⟨?_, by rw [expectedTax_def]; simp [twoBracketTax_eq_linearTax, linearTax_def]⟩
  rw [expectedUtility_def, show (fun n ↦ agentUtility (twoBracketTax 0 1 1 0) n
      (twoBracketEffort 1 1 0 n) * f n) = fun n ↦ (1 / 2 : ℝ) * (n ^ 2 * f n) from
    funext fun n ↦ by rw [agentUtility_apply, afterTaxIncome_apply, htax0, heff]; ring,
    integral_const_mul]

private lemma expectedUtility_le_half_mom2 {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {t l : ℝ → ℝ} (hl_int : IntegrableOn (fun n ↦ (n * l n - (l n) ^ 2 / 2) * f n) (Ioi 0))
    (htax : expectedTax f t l = 0) :
    expectedUtility f t l ≤ (1 / 2) * ∫ n in Ioi 0, n ^ 2 * f n := by
  by_cases hti : IntegrableOn (fun n ↦ t (n * l n) * f n) (Ioi 0)
  · have hu_eq : (fun n ↦ agentUtility t n (l n) * f n) =
        fun n ↦ (n * l n - (l n) ^ 2 / 2) * f n - t (n * l n) * f n :=
      funext fun n ↦ by simp only [agentUtility_apply, afterTaxIncome_apply]; ring
    rw [expectedUtility_def, hu_eq, integral_sub hl_int hti,
      show ∫ n in Ioi 0, t (n * l n) * f n = 0 from htax, sub_zero, ← integral_const_mul]
    refine integral_mono_ae hl_int (hf_mom2.const_mul (1 / 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with n (hn : 0 < n)
    have hfn := hf_nonneg n hn; nlinarith [sq_nonneg (n - l n)]
  · have hu_not : ¬ IntegrableOn (fun n ↦ agentUtility t n (l n) * f n) (Ioi 0) := fun hu ↦ hti <|
      (hl_int.sub hu).congr_fun (fun n _ ↦ by
        simp only [Pi.sub_apply, agentUtility_apply, afterTaxIncome_apply]; ring) measurableSet_Ioi
    rw [expectedUtility_def, integral_undef hu_not]
    exact mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioi fun n hn ↦ mul_nonneg (sq_nonneg n) (hf_nonneg n hn))

theorem thonekink_no_tax_optimal {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} {l : ℝ → ℝ}
    (hl_int : IntegrableOn (fun n ↦ (n * l n - (l n) ^ 2 / 2) * f n) (Ioi 0))
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) l = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) l ≤
        expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) ∧
      expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) =
        (1 / 2) * ∫ n in Ioi 0, n ^ 2 * f n ∧
      (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ∈ Icc 0 1 ∧ (0 : ℝ) ≤ 0 ∧
      expectedTax f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) = 0 := by
  have hno := expectedUtility_noTax f
  refine ⟨?_, hno.1, le_rfl, ⟨zero_le_one, le_rfl⟩, le_rfl, hno.2⟩
  rw [hno.1]; exact expectedUtility_le_half_mom2 hf_nonneg hf_mom2 hl_int htax

theorem thonekink_no_tax_optimal_effort {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    (∀ n ≥ 0, IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) (Ici 0)
        (twoBracketEffort β₁ β₂ y₁ n)) ∧
      expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) ≤
        expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) ∧
      expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) =
        (1 / 2) * ∫ n in Ioi 0, n ^ 2 * f n ∧
      expectedTax f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) = 0 :=
  have hmain := thonekink_no_tax_optimal hf_nonneg hf_mom2
    (integrableOn_twoBracketEffort_quad hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁) htax
  ⟨fun _ hn ↦ isMaxOn_twoBracketEffort_Ici hβ₁ hβ₂ hy₁ hn,
    hmain.1, hmain.2.1, hmain.2.2.2.2.2⟩

theorem thonekink_isMaxOn {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0)) :
    (0, 1, 1, 0) ∈ {p : ℝ × ℝ × ℝ × ℝ |
        0 ≤ p.1 ∧ p.2.1 ∈ Icc 0 1 ∧ p.2.2.1 ∈ Icc 0 1 ∧ 0 ≤ p.2.2.2 ∧
        expectedTax f (twoBracketTax p.1 p.2.1 p.2.2.1 p.2.2.2)
          (twoBracketEffort p.2.1 p.2.2.1 p.2.2.2) = 0} ∧
    IsMaxOn (fun p : ℝ × ℝ × ℝ × ℝ ↦
        expectedUtility f (twoBracketTax p.1 p.2.1 p.2.2.1 p.2.2.2)
          (twoBracketEffort p.2.1 p.2.2.1 p.2.2.2))
      {p | 0 ≤ p.1 ∧ p.2.1 ∈ Icc 0 1 ∧ p.2.2.1 ∈ Icc 0 1 ∧ 0 ≤ p.2.2.2 ∧
        expectedTax f (twoBracketTax p.1 p.2.1 p.2.2.1 p.2.2.2)
          (twoBracketEffort p.2.1 p.2.2.1 p.2.2.2) = 0}
      (0, 1, 1, 0) :=
  ⟨⟨le_rfl, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, le_rfl, (expectedUtility_noTax f).2⟩,
   fun _ hp ↦ (thonekink_no_tax_optimal_effort hf_nonneg hf_int hf_mom2
     hp.2.1.1 hp.2.2.1.1 hp.2.2.2.1 hp.2.2.2.2).2.1⟩

theorem thonekink_eq_iff_ae {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
        expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) ↔
      ∀ᵐ n ∂(volume.restrict (Ioi 0)), f n = 0 ∨ twoBracketEffort β₁ β₂ y₁ n = n := by
  have hl_int := integrableOn_twoBracketEffort_quad hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁
  have hdiff_int : IntegrableOn
      (fun n ↦ (1 / 2 : ℝ) * (n - twoBracketEffort β₁ β₂ y₁ n) ^ 2 * f n) (Ioi 0) := by
    rw [show (fun n ↦ (1 / 2 : ℝ) * (n - twoBracketEffort β₁ β₂ y₁ n) ^ 2 * f n) =
        fun n ↦ (1 / 2 : ℝ) * (n ^ 2 * f n) -
          (n * twoBracketEffort β₁ β₂ y₁ n - (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2) * f n from
      funext fun _ ↦ by ring]
    exact (hf_mom2.const_mul (1 / 2)).sub hl_int
  have hdiff_nonneg : ∀ᵐ n ∂(volume.restrict (Ioi 0)),
      0 ≤ (1 / 2 : ℝ) * (n - twoBracketEffort β₁ β₂ y₁ n) ^ 2 * f n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with n (hn : 0 < n)
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hf_nonneg n hn)
  have hsub_val : (1 / 2) * (∫ n in Ioi 0, n ^ 2 * f n) -
      expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      ∫ n in Ioi 0, (1 / 2 : ℝ) * (n - twoBracketEffort β₁ β₂ y₁ n) ^ 2 * f n := by
    rw [expectedUtility_eq_quad_of_expectedTax_eq_zero hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁ htax,
      ← integral_const_mul, ← integral_sub (hf_mom2.const_mul (1 / 2)) hl_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [(expectedUtility_noTax f).1, eq_comm, ← sub_eq_zero, hsub_val,
    integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int]
  refine ⟨fun hae ↦ hae.mono fun n hn ↦ ?_, fun hae ↦ hae.mono fun n hn ↦ ?_⟩
  · rcases mul_eq_zero.mp hn with h1 | h2
    · exact Or.inr (eq_comm.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))
    · exact Or.inl h2
  · rcases hn with h | h <;> simp [h]

theorem thonekink_eq_iff_of_pos {f : ℝ → ℝ}
    (hf_pos : ∀ n, 0 < n → 0 < f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : β₁ ∈ Icc 0 1) (hβ₂ : β₂ ∈ Icc 0 1) (hy₁ : 0 < y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
        expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) ↔
      α = 0 ∧ β₁ = 1 ∧ β₂ = 1 := by
  have hf_nonneg : ∀ n, 0 < n → 0 ≤ f n := fun n hn ↦ (hf_pos n hn).le
  rw [thonekink_eq_iff_ae hf_nonneg hf_int hf_mom2 hβ₁.1 hβ₂.1 hy₁.le htax]
  refine ⟨fun hae ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have heff_ae : ∀ᵐ n ∂(volume.restrict (Ioi 0)), twoBracketEffort β₁ β₂ y₁ n = n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with n hn hdisj
      exact hdisj.elim (fun h0 ↦ absurd h0 (hf_pos n hn).ne') id
    have exists_in_Ioo : ∀ {a b : ℝ}, 0 ≤ a → a < b →
        ∃ n ∈ Ioo a b, twoBracketEffort β₁ β₂ y₁ n = n := by
      intro a b ha hab; by_contra hnone; push Not at hnone
      have hnull : volume.restrict (Ioi 0) (Ioo a b) = 0 :=
        measure_mono_null (fun n hn ↦ hnone n hn) (ae_iff.mp heff_ae)
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (fun (_ : ℝ) (hn : _ ∈ Ioo a b) ↦ lt_of_le_of_lt ha hn.1),
        Real.volume_Ioo] at hnull
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull
    rcases le_or_gt β₁ β₂ with hβ | hβ
    · have hsum : 0 < β₁ + β₂ := by
        by_contra hle
        have hb1 : β₁ = 0 := by linarith [hβ₁.1, hβ₂.1]
        have hb2 : β₂ = 0 := by linarith [hβ₁.1, hβ₂.1]
        obtain ⟨n, hn, heff⟩ := exists_in_Ioo (a := 0) (b := 1) le_rfl zero_lt_one
        have : twoBracketEffort β₁ β₂ y₁ n = 0 := by simp [twoBracketEffort_def, hb1, hb2, hy₁.le]
        linarith [hn.1]
      obtain ⟨n, hn, heff⟩ := exists_in_Ioo le_rfl (Real.sqrt_pos.mpr (div_pos (by linarith) hsum) :
        0 < kinkSkill₃ β₁ β₂ y₁)
      have hb1_1 : β₁ = 1 := by
        have h1 := (lemmaonekink_concave_le (α := α) hβ hsum hy₁.le hn.1.le hn.2.le).1
        nlinarith [hn.1]
      have hb2_1 : β₂ = 1 := le_antisymm hβ₂.2 (hb1_1 ▸ hβ)
      subst hb1_1 hb2_1
      have hα := (twoBracket_budget_alpha_concave hf_nonneg hf_int hf_prob hf_mom2
        hβ₁.1 hβ hβ₂.2 hy₁.le htax).1
      simp only [sub_self, zero_mul, add_zero, intervalIntegral.integral_zero, integral_zero] at hα
      exact ⟨hα, rfl, rfl⟩
    · exfalso; rcases eq_or_lt_of_le hβ₂.1 with hb2_0 | hb2_pos
      · have hβ₁_pos : 0 < β₁ := hb2_0 ▸ hβ
        let a : ℝ := max (Real.sqrt y₁) (kinkSkill₁ β₁ y₁) + 1
        have ha0 : 0 ≤ a := add_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) zero_le_one
        obtain ⟨n, hn, heff⟩ := exists_in_Ioo ha0 (lt_add_one a)
        have hn_pos : 0 < n := lt_of_le_of_lt ha0 hn.1
        have hlt_sq : Real.sqrt y₁ < n := lt_of_le_of_lt
          (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)) hn.1
        have hlt_k1 : kinkSkill₁ β₁ y₁ < n := lt_of_le_of_lt
          (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)) hn.1
        have heff_mid := twoBracketEffort_convex_of_mid hβ.le
          ((kinkSkill₁_le_iff hβ₁_pos hn_pos.le).mp hlt_k1.le) (by rw [← hb2_0]; simpa using hy₁)
        have hsq_eq : n ^ 2 = y₁ := by
          have := congrArg (· * n) (heff_mid.symm.trans heff)
          rwa [div_mul_cancel₀ y₁ hn_pos.ne', ← sq, eq_comm] at this
        have hsq_lt : y₁ < n ^ 2 := by
          calc y₁ = (Real.sqrt y₁) ^ 2 := (Real.sq_sqrt hy₁.le).symm
            _ < n ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg y₁]) hlt_sq
        linarith
      · have hk2 : 0 ≤ kinkSkill₂ β₂ y₁ := Real.sqrt_nonneg _
        obtain ⟨n, hn, heff⟩ := exists_in_Ioo hk2 (lt_add_one _)
        have hge := (lemmaonekink_convex (α := α) hb2_pos hβ.le hy₁.le
          (lt_of_le_of_lt hk2 hn.1).le).2.2 hn.1.le |>.1
        have : β₂ = 1 := by nlinarith [hn.1, hge]
        linarith [hβ₁.2]
  · subst h1 h2 h3; filter_upwards with n; right; simp [twoBracketEffort_def]

theorem thonekink_eq_iff_linear {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (hmom2_pos : 0 < ∫ n in Ioi 0, n ^ 2 * f n)
    {α β y₁ : ℝ} (hβ : β ∈ Icc 0 1) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β β y₁) (twoBracketEffort β β y₁) = 0) :
    expectedUtility f (twoBracketTax α β β y₁) (twoBracketEffort β β y₁) =
        expectedUtility f (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) ↔
      α = 0 ∧ β = 1 := by
  have heff : ∀ n : ℝ, twoBracketEffort β β y₁ n = β * n := fun n ↦ by simp [twoBracketEffort_def]
  rw [thonekink_eq_iff_ae hf_nonneg hf_int hf_mom2 hβ.1 hβ.1 hy₁ htax]
  refine ⟨fun hae ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hmul : (1 - β) ^ 2 * (∫ n in Ioi 0, n ^ 2 * f n) = 0 := by
      rw [← integral_const_mul]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with n hn
      rcases hn with hfn | heq
      · simp [hfn]
      · have h0 : (1 - β) * n = 0 := by linarith [(heff n).symm.trans heq]
        calc (1 - β) ^ 2 * (n ^ 2 * f n) = ((1 - β) * n) ^ 2 * f n := by ring
          _ = 0 := by rw [h0]; ring
    have hβ_1 : β = 1 := (mul_eq_zero.mp hmul).elim
      (fun h ↦ by linarith [sq_eq_zero_iff.mp h]) (fun h ↦ absurd h hmom2_pos.ne')
    subst hβ_1
    have hα := (twoBracket_budget_alpha_concave hf_nonneg hf_int hf_prob hf_mom2
      hβ.1 le_rfl hβ.2 hy₁ htax).1
    simp only [sub_self, zero_mul, add_zero, intervalIntegral.integral_zero, integral_zero] at hα
    exact ⟨hα, rfl⟩
  · subst h1 h2; filter_upwards with n; right; exact (heff n).trans (one_mul n)

end Papers.arxiv_2408_14476
