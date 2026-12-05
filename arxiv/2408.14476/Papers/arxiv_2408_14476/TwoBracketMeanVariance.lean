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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2408_14476.LinearMeanVariance
public import Papers.arxiv_2408_14476.TwoBracketOptimal
public import Papers.arxiv_2408_14476.TwoBracketWelfare

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Bracket Mean-Variance Analysis and Numerical Frontier (Section 4)

Formalization of Section 4 ("New paradigm: two bracket case",
lines 502–586), Table 1 (`\label{table:1}`, lines 563–567), and Figure 1 of
Vassili N. Kolokoltsov, Egor M. Dranov, and Denis E. Piskun, *A new approach to the theory of
optimal income tax*, `arXiv:2408.14476v1`, under standard Lean axioms.

## Main declarations

* `twoBracketConcaveVariance`, `twoBracketConvexVariance`: closed-form variance formulas
  `\sigma_u^2` (lines 515–516 and 530–533) for individually optimal utility under concave
  (`β₁ ≤ β₂`) and convex (`β₂ ≤ β₁`) two-bracket schedules.
* `twoBracket_expectedUtility_concave_expanded`, `twoBracket_expectedUtility_concave_repaired`,
  `twoBracket_expectedUtility_convex_expanded`, `twoBracket_expectedUtility_convex_repaired`:
  expanded and balanced-budget reduced expected utility identities (lines 519–526 and 536–546).
* `variance_twoBracketUtilityMax_eq_concave`, `variance_twoBracketUtilityMax_eq_convex`:
  identification of `ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁)` under
  `linearDensityMeasure f` with `twoBracketConcaveVariance` and `twoBracketConvexVariance`.
* `uniformTenDensity`, `integral_uniformTenDensity`, `integral_sq_uniformTenDensity`,
  `integral_pow4_uniformTenDensity`, `uniformTen_noTax_benchmark`: density, second and fourth
  moments (`100 / 3` and `2000`), and no-tax benchmark (`U = 50 / 3`, `σ_u = 100 / (3 * √5)`)
  for $N \sim \mathrm{Uniform}[0, 10]$ (line 551).
* `twoBracketConvexAlpha_uniformTen_eq`, `twoBracketConvexUtility_uniformTen_eq`,
  `twoBracketConvexVariance_uniformTen_eq`: exact fundamental-theorem-of-calculus evaluations
  on `uniformTenDensity` for `0 < β₂ ≤ β₁`, `0 < y₁`, `y₁ / β₂ ≤ 100`.
* `table1_row1_c01`, `table1_row2_c02`, `table1_row3_c03`, `table1_row4_c04`, `table1_row5_c05`,
  `table1_progressive`, `table1_strictly_improves_noTax`, `figure1_pareto_monotone`:
  certified 4-decimal enclosures for all five rows of Table 1, progressivity
  (`1 - β₁ < 1 - β₂`), strict welfare improvement over `(1, 1, 0)`, and monotonicity of the
  Pareto frontier curve $U(\sigma_u)$ in Figure 1.

## Formalization Notes

* Line 523 (`arXiv:2408.14476v1`): prints an extraneous factor `\frac{1}{2}` in front of
  `(\beta_1 - \frac{1}{2}\beta_1^2)` in the first integral of the concave reduced utility formula;
  formalized without the extraneous factor in `twoBracket_expectedUtility_concave_repaired`
  (matching line 344 of Section 2 and the `β₁ = β₂` linear limit).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2408_14476

/-! ### Two-Bracket Variance Definitions and `Uniform[0, 10]` Density -/

/-- Closed-form variance `\sigma_u^2` (lines 515–516) of individually optimal utility under a
balanced-budget concave two-bracket schedule (`β₁ ≤ β₂`). -/
noncomputable def twoBracketConcaveVariance (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 / 4) * β₁ ^ 4 * n ^ 4 * f n) +
    (∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ 2 * f n) -
    (twoBracketConcaveUtility f β₁ β₂ y₁ - twoBracketConcaveAlpha f β₁ β₂ y₁) ^ 2

/-- Closed-form variance `\sigma_u^2` (lines 530–533) of individually optimal utility under a
balanced-budget convex two-bracket schedule (`β₂ ≤ β₁`). -/
noncomputable def twoBracketConvexVariance (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 / 4) * β₁ ^ 4 * n ^ 4 * f n) +
    (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) ^ 2 * f n) +
    (∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ 2 * f n) -
    (twoBracketConvexUtility f β₁ β₂ y₁ - twoBracketConvexAlpha f β₁ β₂ y₁) ^ 2

/-- Probability density `f(n) = 1 / 10` on `(0, 10]` (and `0` elsewhere) for `N ~ Uniform[0, 10]`
(line 551). -/
noncomputable def uniformTenDensity : ℝ → ℝ :=
  Set.indicator (Set.Ioc 0 10) (fun _ ↦ (1 / 10 : ℝ))

theorem twoBracketConcaveVariance_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConcaveVariance f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 / 4) * β₁ ^ 4 * n ^ 4 * f n) +
        (∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ 2 * f n) -
        (twoBracketConcaveUtility f β₁ β₂ y₁ - twoBracketConcaveAlpha f β₁ β₂ y₁) ^ 2 := rfl

theorem twoBracketConvexVariance_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConvexVariance f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 / 4) * β₁ ^ 4 * n ^ 4 * f n) +
        (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) ^ 2 * f n) +
        (∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ 2 * f n) -
        (twoBracketConvexUtility f β₁ β₂ y₁ - twoBracketConvexAlpha f β₁ β₂ y₁) ^ 2 := rfl

theorem uniformTenDensity_def :
    uniformTenDensity = Set.indicator (Set.Ioc 0 10) (fun _ ↦ (1 / 10 : ℝ)) := rfl

theorem uniformTenDensity_nonneg (n : ℝ) : 0 ≤ uniformTenDensity n :=
  indicator_nonneg (fun _ _ ↦ by norm_num) n

theorem uniformTenDensity_of_mem {n : ℝ} (hn : n ∈ Set.Ioc (0 : ℝ) 10) :
    uniformTenDensity n = 1 / 10 := indicator_of_mem hn _

theorem uniformTenDensity_of_notMem {n : ℝ} (hn : n ∉ Set.Ioc (0 : ℝ) 10) :
    uniformTenDensity n = 0 := indicator_of_notMem hn _

/-! ### Expected Utility and Variance Identities (Lines 512–546) -/

private lemma integral_Ioi_zero_split {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {a : ℝ}
    (ha : 0 ≤ a) : ∫ n in Ioi 0, g n = (∫ n in (0 : ℝ)..a, g n) + ∫ n in Ioi a, g n :=
  (intervalIntegral.integral_interval_add_Ioi hg (hg.mono_set (Ioi_subset_Ioi ha))).symm

private lemma integral_Ioi_zero_split2 {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ n in Ioi 0, g n = (∫ n in (0 : ℝ)..a, g n) + (∫ n in a..b, g n) + ∫ n in Ioi b, g n := by
  have hga := hg.mono_set (Ioi_subset_Ioi ha)
  have hgb := hg.mono_set (Ioi_subset_Ioi (ha.trans hab))
  rw [integral_Ioi_zero_split hg ha, ← intervalIntegral.integral_interval_add_Ioi hga hgb]; ring

private lemma integrableOn_twoBracketUtilityMax {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (α : ℝ) {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁) :
    IntegrableOn (fun n ↦ twoBracketUtilityMax α β₁ β₂ y₁ n * f n) (Ioi 0) := by
  refine ((integrableOn_twoBracketEffort_quad hf_nonneg hf_int hf_mom2 hβ₁ hβ₂ hy₁).sub
    (integrableOn_twoBracketTaxMax hf_nonneg hf_int hf_mom2 α hβ₁ hβ₂ hy₁)).congr_fun
    (fun n _ ↦ ?_) measurableSet_Ioi
  change (n * twoBracketEffort β₁ β₂ y₁ n - (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2) * f n -
    twoBracketTaxMax α β₁ β₂ y₁ n * f n = twoBracketUtilityMax α β₁ β₂ y₁ n * f n
  rw [twoBracketUtilityMax_def, twoBracketTaxMax_def, agentUtility_apply, afterTaxIncome_apply]
  ring

private lemma expectedUtility_twoBracket_sub_alpha {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (α : ℝ) {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁) :
    IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) * f n) (Ioi 0) ∧
      expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
        α + ∫ n in Ioi 0, (twoBracketUtilityMax α β₁ β₂ y₁ n - α) * f n := by
  have hint_u := integrableOn_twoBracketUtilityMax hf_nonneg hf_int hf_mom2 α hβ₁ hβ₂ hy₁
  have ha_int : IntegrableOn (fun n ↦ α * f n) (Ioi 0) := hf_int.const_mul α
  have hg_int : IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) * f n) (Ioi 0) :=
    (hint_u.sub ha_int).congr_fun
      (fun n _ ↦ by change twoBracketUtilityMax α β₁ β₂ y₁ n * f n - α * f n = _; ring)
      measurableSet_Ioi
  refine ⟨hg_int, ?_⟩
  rw [expectedUtility_def]; change ∫ n in Ioi 0, twoBracketUtilityMax α β₁ β₂ y₁ n * f n = _
  rw [show (fun n ↦ twoBracketUtilityMax α β₁ β₂ y₁ n * f n) =
      fun n ↦ α * f n + (twoBracketUtilityMax α β₁ β₂ y₁ n - α) * f n from funext fun _ ↦ by ring,
    integral_add ha_int hg_int, integral_const_mul, hf_prob, mul_one]

private lemma integral_Ioi_twoBracket_concave_pow (k : ℕ) {f : ℝ → ℝ} (α : ℝ)
    {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hy₁ : 0 ≤ y₁)
    (hint : IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ k * f n) (Ioi 0)) :
    ∫ n in Ioi 0, (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ k * f n =
      (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, ((1 / 2) * β₁ ^ 2 * n ^ 2) ^ k * f n) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ k * f n := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  rcases eq_or_lt_of_le (add_nonneg hβ₁ hβ₂) with hsum0 | hsum_pos
  · have hb1 : β₁ = 0 := by linarith
    have hb2 : β₂ = 0 := by linarith
    subst hb1 hb2; have hk : kinkSkill₃ 0 0 y₁ = 0 := by simp [kinkSkill₃_def]
    rw [hk, intervalIntegral.integral_same, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by
      rw [twoBracketUtilityMax_concave_of_le le_rfl (by simp [hy₁])]; ring
  · have hk_nonneg : 0 ≤ kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_nonneg _
    rw [integral_Ioi_zero_split hint hk_nonneg]; congr 1
    · simp only [intervalIntegral.integral_of_le hk_nonneg]
      exact setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ by
        rw [(lemmaonekink_concave_le (α := α) hβ hsum_pos hy₁ hn.1.le hn.2).2.1]; ring
    · exact setIntegral_congr_fun measurableSet_Ioi fun n (hn : kinkSkill₃ β₁ β₂ y₁ < n) ↦ by
        rw [(lemmaonekink_concave_gt (α := α) hβ hsum_pos hy₁ (hk_nonneg.trans hn.le) hn).2.1]; ring

private lemma integral_Ioi_twoBracket_convex_pow (k : ℕ) {f : ℝ → ℝ} (α : ℝ)
    {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁)
    (hint : IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ k * f n) (Ioi 0)) :
    ∫ n in Ioi 0, (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ k * f n =
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, ((1 / 2) * β₁ ^ 2 * n ^ 2) ^ k * f n) +
        (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) ^ k * f n) +
        ∫ n in Ioi (kinkSkill₂ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ k * f n := by
  have hn1_nonneg : 0 ≤ kinkSkill₁ β₁ y₁ := Real.sqrt_nonneg _
  have hn12 : kinkSkill₁ β₁ y₁ ≤ kinkSkill₂ β₂ y₁ := kinkSkill₁_le_kinkSkill₂ hβ₂ hβ hy₁
  rw [integral_Ioi_zero_split2 hint hn1_nonneg hn12]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp only [intervalIntegral.integral_of_le hn1_nonneg, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun n hn ↦ by
      rw [(lemmaonekink_convex (α := α) hβ₂ hβ hy₁ hn.1.le).1 hn.2 |>.2.1]; ring
  · simp only [intervalIntegral.integral_of_le hn12]
    exact setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ by
      rw [(lemmaonekink_convex (α := α) hβ₂ hβ hy₁ (hn1_nonneg.trans hn.1.le)).2.1
        ⟨hn.1.le, hn.2⟩ |>.2.1]; ring
  · exact setIntegral_congr_fun measurableSet_Ioi fun n (hn : kinkSkill₂ β₂ y₁ < n) ↦ by
      rw [(lemmaonekink_convex (α := α) hβ₂ hβ hy₁ ((hn1_nonneg.trans hn12).trans hn.le)).2.2
        hn.le |>.2.1]; ring

/-- Expanded expected utility formula (lines 519–521) in the concave-tax regime `β₁ ≤ β₂`. -/
theorem twoBracket_expectedUtility_concave_expanded {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (α : ℝ) {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hy₁ : 0 ≤ y₁) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      α + (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 / 2) * β₁ ^ 2 * n ^ 2 * f n) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) * f n := by
  obtain ⟨hg_int, hsplit⟩ :=
    expectedUtility_twoBracket_sub_alpha hf_nonneg hf_int hf_prob hf_mom2 α hβ₁ (hβ₁.trans hβ) hy₁
  have hg1 : IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ 1 * f n) (Ioi 0) :=
    hg_int.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have h1 := integral_Ioi_twoBracket_concave_pow 1 α hβ₁ hβ hy₁ hg1
  simp only [pow_one] at h1; rw [hsplit, h1, add_assoc]

/-- Repaired expected utility identities (lines 519–526, without the extraneous `1 / 2` on
line 523) under balanced-budget taxation in the concave regime `β₁ ≤ β₂`. -/
theorem twoBracket_expectedUtility_concave_repaired {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      α + (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 / 2) * β₁ ^ 2 * n ^ 2 * f n) +
        (∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) * f n) ∧
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      twoBracketConcaveUtility f β₁ β₂ y₁ :=
  ⟨twoBracket_expectedUtility_concave_expanded hf_nonneg hf_int hf_prob hf_mom2 α hβ₁ hβ hy₁,
   twoBracket_expectedUtility_concave hf_nonneg hf_int hf_mom2 hβ₁ hβ hy₁ htax⟩

/-- Expanded expected utility formula (lines 536–538) in the convex-tax regime `β₂ ≤ β₁`. -/
theorem twoBracket_expectedUtility_convex_expanded {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (α : ℝ) {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      α + (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 / 2) * β₁ ^ 2 * n ^ 2 * f n) +
        (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n) +
        ∫ n in Ioi (kinkSkill₂ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) * f n := by
  obtain ⟨hg_int, hsplit⟩ := expectedUtility_twoBracket_sub_alpha hf_nonneg hf_int hf_prob hf_mom2
    α (lt_of_lt_of_le hβ₂ hβ).le hβ₂.le hy₁
  have hg1 : IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ 1 * f n) (Ioi 0) :=
    hg_int.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have h1 := integral_Ioi_twoBracket_convex_pow 1 α hβ₂ hβ hy₁ hg1
  simp only [pow_one] at h1; rw [hsplit, h1, ← add_assoc, ← add_assoc]

/-- Expected utility identities (lines 536–546) under balanced-budget taxation in the convex
regime `β₂ ≤ β₁`. -/
theorem twoBracket_expectedUtility_convex_repaired {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      α + (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 / 2) * β₁ ^ 2 * n ^ 2 * f n) +
        (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n) +
        (∫ n in Ioi (kinkSkill₂ β₂ y₁),
          ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) * f n) ∧
    expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) =
      twoBracketConvexUtility f β₁ β₂ y₁ :=
  ⟨twoBracket_expectedUtility_convex_expanded hf_nonneg hf_int hf_prob hf_mom2 α hβ₂ hβ hy₁,
   twoBracket_expectedUtility_convex hf_nonneg hf_int hf_mom2 hβ₂ hβ hy₁ htax⟩

private lemma integral_mul_linearDensityMeasure {f g : ℝ → ℝ}
    (hf_nonneg : ∀ n ∈ Set.Ioi (0 : ℝ), 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0)) :
    ∫ n, g n ∂(linearDensityMeasure f) = ∫ n in Ioi 0, g n * f n := by
  rw [linearDensityMeasure_eq_restrict, integral_withDensity_eq_integral_toReal_smul₀
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g]
  exact setIntegral_congr_fun measurableSet_Ioi fun n hn ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg n hn), mul_comm]

private lemma integrableOn_sq_sub_alpha_of_bound {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Ioi 0))
    (α β₁ β₂ y₁ C : ℝ)
    (hbound : ∀ n, 0 < n → |twoBracketUtilityMax α β₁ β₂ y₁ n - α| ≤ C * n ^ 2) :
    IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ 2 * f n) (Ioi 0) ∧
      MemLp (fun n ↦ twoBracketUtilityMax α β₁ β₂ y₁ n - α) 2 (linearDensityMeasure f) := by
  have hm_sq : Measurable (fun n : ℝ ↦ n ^ 2) := measurable_id.pow_const 2
  have hm_eff : Measurable (twoBracketEffort β₁ β₂ y₁) := by
    rw [show twoBracketEffort β₁ β₂ y₁ = _ from funext (twoBracketEffort_def β₁ β₂ y₁)]; split_ifs
    · exact (measurable_const.mul measurable_id).piecewise
        (measurableSet_le (measurable_const.mul hm_sq) measurable_const)
        (measurable_const.mul measurable_id)
    · exact (measurable_const.mul measurable_id).piecewise
        (measurableSet_lt (measurable_const.mul hm_sq) measurable_const)
        ((measurable_const.div measurable_id).piecewise
          (measurableSet_lt (measurable_const.mul hm_sq) measurable_const)
          (measurable_const.mul measurable_id))
  have hm_u : Measurable (fun n ↦ twoBracketUtilityMax α β₁ β₂ y₁ n - α) := by
    refine Measurable.sub ?_ measurable_const
    change Measurable fun n ↦
      (n * twoBracketEffort β₁ β₂ y₁ n -
        twoBracketTax α β₁ β₂ y₁ (n * twoBracketEffort β₁ β₂ y₁ n)) -
      (twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2
    exact ((measurable_id.mul hm_eff).sub
      ((continuous_twoBracketTax α β₁ β₂ y₁).measurable.comp (measurable_id.mul hm_eff))).sub
      ((hm_eff.pow_const 2).div_const 2)
  have hint_sq :
      IntegrableOn (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ 2 * f n) (Ioi 0) := by
    refine (hf4_int.const_mul (C ^ 2)).mono'
      ((hm_u.pow_const 2).aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with n (hn : 0 < n)
    have hsq : (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ 2 ≤ C ^ 2 * n ^ 4 := by
      have habs := pow_le_pow_left₀ (abs_nonneg _) (hbound n hn) 2
      rw [sq_abs] at habs; linarith [show (C * n ^ 2) ^ 2 = C ^ 2 * n ^ 4 by ring]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nonneg n hn))]
    exact (mul_le_mul_of_nonneg_right hsq (hf_nonneg n hn)).trans_eq (by ring)
  refine ⟨hint_sq, ?_⟩
  rw [memLp_two_iff_integrable_sq hm_u.aestronglyMeasurable, linearDensityMeasure_eq_restrict,
    integrable_withDensity_iff_integrable_smul₀'
      hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hint_sq.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun n hn ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg n hn), mul_comm])

private lemma abs_half_sq_sub_mul_le {z y₁ d B : ℝ} (hy₁ : 0 ≤ y₁) (hd : y₁ ≤ B) :
    |(1 / 2) * z ^ 2 - y₁ * d| ≤ (1 / 2) * z ^ 2 + |d| * B := by
  calc |(1 / 2) * z ^ 2 - y₁ * d| = |(1 / 2) * z ^ 2 + (-(y₁ * d))| := by ring_nf
    _ ≤ |(1 / 2) * z ^ 2| + |-(y₁ * d)| := abs_add_le _ _
    _ = (1 / 2) * z ^ 2 + y₁ * |d| := by
        rw [abs_of_nonneg (by positivity), abs_neg, abs_mul, abs_of_nonneg hy₁]
    _ ≤ (1 / 2) * z ^ 2 + |d| * B := by nlinarith [abs_nonneg d]

private lemma variance_sub_alpha_eq {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf_mom2 : IntegrableOn (fun n ↦ n ^ 2 * f n) (Ioi 0))
    (α : ℝ) {β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁)
    (hmem : MemLp (fun n ↦ twoBracketUtilityMax α β₁ β₂ y₁ n - α) 2 (linearDensityMeasure f)) :
    ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁) (linearDensityMeasure f) =
      (∫ n in Ioi 0, (twoBracketUtilityMax α β₁ β₂ y₁ n - α) ^ 2 * f n) -
        (expectedUtility f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) - α) ^ 2 := by
  have hprob : IsProbabilityMeasure (linearDensityMeasure f) :=
    isProbabilityMeasure_linearDensityMeasure hf_nonneg hf_int hf_prob
  have hfun : (fun n ↦ α + (twoBracketUtilityMax α β₁ β₂ y₁ n - α)) =
      twoBracketUtilityMax α β₁ β₂ y₁ := funext fun _ ↦ by ring
  conv_lhs => rw [← hfun]
  rw [ProbabilityTheory.variance_const_add hmem.aestronglyMeasurable α,
    @ProbabilityTheory.variance_eq_sub _ _ _ hprob _ hmem,
    integral_mul_linearDensityMeasure hf_nonneg hf_int,
    integral_mul_linearDensityMeasure hf_nonneg hf_int]
  simp only [Pi.pow_apply]; congr 2
  have h1 : (fun n ↦ (twoBracketUtilityMax α β₁ β₂ y₁ n - α) * f n) =
      fun n ↦ twoBracketUtilityMax α β₁ β₂ y₁ n * f n - α * f n := funext fun _ ↦ by ring
  rw [h1, integral_sub (integrableOn_twoBracketUtilityMax hf_nonneg hf_int hf_mom2 α hβ₁ hβ₂ hy₁)
    (hf_int.const_mul α), integral_const_mul, hf_prob, mul_one, expectedUtility_def]; rfl

/-- Variance identity (lines 515–516) in the concave-tax regime `β₁ ≤ β₂` under balanced-budget
taxation. -/
theorem variance_twoBracketUtilityMax_eq_concave {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁) (linearDensityMeasure f) =
      twoBracketConcaveVariance f β₁ β₂ y₁ := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  have hf_mom2 := integrableOn_sq_linearDensity hf_nonneg hf_int hf4_int
  have hα := (expectedTax_twoBracket_concave_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
    hβ₁ hβ hy₁).mp htax
  subst hα
  let C : ℝ := (1 / 2) * β₁ ^ 2 + (1 / 2) * β₂ ^ 2 + |β₂ - β₁| * ((β₁ + β₂) / 2)
  have hbound : ∀ n, 0 < n →
      |twoBracketUtilityMax (twoBracketConcaveAlpha f β₁ β₂ y₁) β₁ β₂ y₁ n -
        twoBracketConcaveAlpha f β₁ β₂ y₁| ≤ C * n ^ 2 := by
    intro n _
    by_cases hle : (β₁ + β₂) / 2 * n ^ 2 ≤ y₁
    · rw [twoBracketUtilityMax_concave_of_le hβ hle, add_sub_cancel_left,
        abs_of_nonneg (by positivity), show β₁ ^ 2 * n ^ 2 / 2 = ((1 / 2) * β₁ ^ 2) * n ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (by dsimp [C]; nlinarith [sq_nonneg β₂, abs_nonneg (β₂ - β₁), add_nonneg hβ₁ hβ₂])
        (sq_nonneg n)
    · have hgt : y₁ < (β₁ + β₂) / 2 * n ^ 2 := lt_of_not_ge hle
      rw [twoBracketUtilityMax_concave_of_lt hβ hgt,
        show twoBracketConcaveAlpha f β₁ β₂ y₁ + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) -
          twoBracketConcaveAlpha f β₁ β₂ y₁ = (1 / 2) * (β₂ * n) ^ 2 - y₁ * (β₂ - β₁) by ring]
      refine (abs_half_sq_sub_mul_le (z := β₂ * n) (d := β₂ - β₁) hy₁ hgt.le).trans ?_
      rw [show (1 / 2) * (β₂ * n) ^ 2 + |β₂ - β₁| * ((β₁ + β₂) / 2 * n ^ 2) =
        ((1 / 2) * β₂ ^ 2 + |β₂ - β₁| * ((β₁ + β₂) / 2)) * n ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg β₁]) (sq_nonneg n)
  obtain ⟨hint_sq, hmem⟩ := integrableOn_sq_sub_alpha_of_bound hf_nonneg hf_int hf4_int
    (twoBracketConcaveAlpha f β₁ β₂ y₁) β₁ β₂ y₁ C hbound
  rw [variance_sub_alpha_eq hf_nonneg hf_int hf_prob hf_mom2 _ hβ₁ hβ₂ hy₁ hmem,
    twoBracket_expectedUtility_concave hf_nonneg hf_int hf_mom2 hβ₁ hβ hy₁ htax,
    integral_Ioi_twoBracket_concave_pow 2 _ hβ₁ hβ hy₁ hint_sq, twoBracketConcaveVariance_def]
  congr 2; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Variance identity (lines 530–533) in the convex-tax regime `β₂ ≤ β₁` under balanced-budget
taxation. -/
theorem variance_twoBracketUtilityMax_eq_convex {f : ℝ → ℝ}
    (hf_nonneg : ∀ n, 0 < n → 0 ≤ f n) (hf_int : IntegrableOn f (Ioi 0))
    (hf_prob : ∫ n in Ioi 0, f n = 1) (hf4_int : IntegrableOn (fun n ↦ n ^ 4 * f n) (Ioi 0))
    {α β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁)
    (htax : expectedTax f (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) = 0) :
    ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁) (linearDensityMeasure f) =
      twoBracketConvexVariance f β₁ β₂ y₁ := by
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  have hf_mom2 := integrableOn_sq_linearDensity hf_nonneg hf_int hf4_int
  have hα := (expectedTax_twoBracket_convex_eq_zero_iff hf_nonneg hf_int hf_prob hf_mom2
    hβ₂ hβ hy₁).mp htax
  subst hα
  let C : ℝ := β₁ ^ 2 + (1 / 2) * β₂ ^ 2 + |β₂ - β₁| * β₂
  have hbound : ∀ n, 0 < n →
      |twoBracketUtilityMax (twoBracketConvexAlpha f β₁ β₂ y₁) β₁ β₂ y₁ n -
        twoBracketConvexAlpha f β₁ β₂ y₁| ≤ C * n ^ 2 := by
    intro n hn
    by_cases h1 : β₁ * n ^ 2 < y₁
    · rw [twoBracketUtilityMax_convex_of_lt hβ h1, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      calc β₁ ^ 2 * n ^ 2 / 2 ≤ β₁ ^ 2 * n ^ 2 := by nlinarith [sq_nonneg β₁, sq_nonneg n]
        _ ≤ C * n ^ 2 := mul_le_mul_of_nonneg_right
            (by dsimp [C]; nlinarith [sq_nonneg β₂, abs_nonneg (β₂ - β₁)]) (sq_nonneg n)
    · have hle1 : y₁ ≤ β₁ * n ^ 2 := le_of_not_gt h1
      by_cases h2 : β₂ * n ^ 2 < y₁
      · rw [twoBracketUtilityMax_convex_of_mid hβ hβ₂.le hn.le hle1 h2,
          show twoBracketConvexAlpha f β₁ β₂ y₁ + β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) -
            twoBracketConvexAlpha f β₁ β₂ y₁ = β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) by ring]
        have hpos : 0 ≤ β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) := by
          have : y₁ ^ 2 / (2 * n ^ 2) ≤ β₁ * y₁ := by
            rw [div_le_iff₀ (by positivity)]
            calc y₁ ^ 2 = y₁ * y₁ := sq y₁
              _ ≤ y₁ * (β₁ * n ^ 2) := mul_le_mul_of_nonneg_left hle1 hy₁
              _ ≤ β₁ * y₁ * (2 * n ^ 2) := by nlinarith [sq_nonneg n]
          linarith
        rw [abs_of_nonneg hpos]
        calc β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) ≤ β₁ ^ 2 * n ^ 2 := by
              nlinarith [div_nonneg (sq_nonneg y₁) (show (0 : ℝ) ≤ 2 * n ^ 2 by positivity)]
          _ ≤ C * n ^ 2 := mul_le_mul_of_nonneg_right
              (by dsimp [C]; nlinarith [sq_nonneg β₂, abs_nonneg (β₂ - β₁)]) (sq_nonneg n)
      · have hle2 : y₁ ≤ β₂ * n ^ 2 := le_of_not_gt h2
        rw [twoBracketUtilityMax_convex_of_ge hβ hle2,
          show twoBracketConvexAlpha f β₁ β₂ y₁ + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) -
            twoBracketConvexAlpha f β₁ β₂ y₁ = (1 / 2) * (β₂ * n) ^ 2 - y₁ * (β₂ - β₁) by ring]
        refine (abs_half_sq_sub_mul_le (z := β₂ * n) (d := β₂ - β₁) hy₁ hle2).trans ?_
        rw [show (1 / 2) * (β₂ * n) ^ 2 + |β₂ - β₁| * (β₂ * n ^ 2) =
          ((1 / 2) * β₂ ^ 2 + |β₂ - β₁| * β₂) * n ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg β₁]) (sq_nonneg n)
  obtain ⟨hint_sq, hmem⟩ := integrableOn_sq_sub_alpha_of_bound hf_nonneg hf_int hf4_int
    (twoBracketConvexAlpha f β₁ β₂ y₁) β₁ β₂ y₁ C hbound
  rw [variance_sub_alpha_eq hf_nonneg hf_int hf_prob hf_mom2 _ hβ₁.le hβ₂.le hy₁ hmem,
    twoBracket_expectedUtility_convex hf_nonneg hf_int hf_mom2 hβ₂ hβ hy₁ htax,
    integral_Ioi_twoBracket_convex_pow 2 _ hβ₂ hβ hy₁ hint_sq, twoBracketConvexVariance_def]
  congr 3; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-! ### `N ~ Uniform[0, 10]` Moments and Exact FTC Formulas -/

private lemma integral_pow_interval (k : ℕ) (a b : ℝ) :
    ∫ n in a..b, n ^ k = (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (x ^ k) x := by
    intro x _; convert (hasDerivAt_pow (k + 1) x).div_const ((k + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel]; field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow k).intervalIntegrable a b)]; ring

private lemma integral_inv_sq_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ n in a..b, 1 / n ^ 2 = 1 / a - 1 / b := by
  have hu : uIcc a b ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / x ^ 2) x := by
    intro x hx; have hx0 : x ≠ 0 := (hu hx).ne'
    exact (((hasDerivAt_id' x).fun_inv hx0).const_mul (-1 : ℝ)).congr_deriv
      (by simp only [one_div]; field_simp [hx0]) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.div (continuous_pow 2).continuousOn
      fun x hx ↦ pow_ne_zero 2 (hu hx).ne').intervalIntegrable)]; ring

private lemma integral_inv_pow4_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ n in a..b, 1 / n ^ 4 = (1 / a ^ 3 - 1 / b ^ 3) / 3 := by
  have hu : uIcc a b ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -1 / (3 * x ^ 3)) (1 / x ^ 4) x := by
    intro x hx; have hx0 : x ≠ 0 := (hu hx).ne'
    exact (((hasDerivAt_pow 3 x).fun_inv (pow_ne_zero 3 hx0)).const_mul (-1 / 3 : ℝ)).congr_deriv
      (by simp only [Nat.cast_ofNat]; field_simp [hx0]) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.div (continuous_pow 4).continuousOn
      fun x hx ↦ pow_ne_zero 4 (hu hx).ne').intervalIntegrable)]; ring

private lemma pow_mul_uniformTenDensity_eq (k : ℕ) :
    (fun n ↦ n ^ k * uniformTenDensity n) =
      Set.indicator (Set.Ioc 0 10) (fun n ↦ n ^ k * (1 / 10 : ℝ)) := by
  ext n; rw [uniformTenDensity_def]; by_cases hn : n ∈ Set.Ioc (0 : ℝ) 10 <;> simp [hn]

/-- `uniformTenDensity` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_uniformTenDensity : IntegrableOn uniformTenDensity (Ioi 0) := by
  rw [uniformTenDensity_def,
    integrableOn_indicator_iff (s := Set.Ioc (0 : ℝ) 10) measurableSet_Ioc.nullMeasurableSet,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- `uniformTenDensity` integrates to `1` on `Set.Ioi 0`. -/
theorem integral_uniformTenDensity : ∫ n in Ioi 0, uniformTenDensity n = 1 := by
  rw [uniformTenDensity_def, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self, setIntegral_const, Measure.real,
    Real.volume_Ioc]; norm_num

/-- `n ^ 2 * uniformTenDensity n` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_sq_uniformTenDensity :
    IntegrableOn (fun n ↦ n ^ 2 * uniformTenDensity n) (Ioi 0) := by
  rw [pow_mul_uniformTenDensity_eq 2,
    integrableOn_indicator_iff (s := Set.Ioc (0 : ℝ) 10) measurableSet_Ioc.nullMeasurableSet,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact ((continuous_pow 2).mul continuous_const).integrableOn_Ioc

/-- Second moment `E[N^2] = 100 / 3` for `N ~ Uniform[0, 10]`. -/
theorem integral_sq_uniformTenDensity :
    ∫ n in Ioi 0, n ^ 2 * uniformTenDensity n = 100 / 3 := by
  rw [pow_mul_uniformTenDensity_eq 2, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_mul_const, integral_pow_interval 2 0 10]; norm_num

/-- `n ^ 4 * uniformTenDensity n` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_pow4_uniformTenDensity :
    IntegrableOn (fun n ↦ n ^ 4 * uniformTenDensity n) (Ioi 0) := by
  rw [pow_mul_uniformTenDensity_eq 4,
    integrableOn_indicator_iff (s := Set.Ioc (0 : ℝ) 10) measurableSet_Ioc.nullMeasurableSet,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact ((continuous_pow 4).mul continuous_const).integrableOn_Ioc

/-- Fourth moment `E[N^4] = 2000` for `N ~ Uniform[0, 10]`. -/
theorem integral_pow4_uniformTenDensity :
    ∫ n in Ioi 0, n ^ 4 * uniformTenDensity n = 2000 := by
  rw [pow_mul_uniformTenDensity_eq 4, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_mul_const, integral_pow_interval 4 0 10]; norm_num

/-- `linearDensityMeasure uniformTenDensity` is a probability measure. -/
theorem isProbabilityMeasure_linearDensityMeasure_uniformTen :
    IsProbabilityMeasure (linearDensityMeasure uniformTenDensity) :=
  isProbabilityMeasure_linearDensityMeasure
    (fun n _ ↦ uniformTenDensity_nonneg n) integrableOn_uniformTenDensity integral_uniformTenDensity

/-- Under `N ~ Uniform[0, 10]`, the no-tax linear schedule `(0, 1, 1, 0)` yields expected utility
`U = 50 / 3`, utility variance `2000 / 9`, and utility standard deviation `σ_u = 100 / (3 * √5)`. -/
theorem uniformTen_noTax_benchmark :
    expectedUtility uniformTenDensity (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0) = 50 / 3 ∧
      ProbabilityTheory.variance (twoBracketUtilityMax 0 1 1 0)
        (linearDensityMeasure uniformTenDensity) = 2000 / 9 ∧
      Real.sqrt (ProbabilityTheory.variance (twoBracketUtilityMax 0 1 1 0)
        (linearDensityMeasure uniformTenDensity)) = 100 / (3 * Real.sqrt 5) := by
  have hU : expectedUtility uniformTenDensity (twoBracketTax 0 1 1 0)
      (twoBracketEffort 1 1 0) = 50 / 3 := by
    rw [(expectedUtility_noTax uniformTenDensity).1, integral_sq_uniformTenDensity]; norm_num
  have hfun : twoBracketUtilityMax 0 1 1 0 = fun n : ℝ ↦ (1 / 2 : ℝ) * n ^ 2 := by
    ext n; rw [twoBracketUtilityMax_def, agentUtility_apply, afterTaxIncome_apply,
      twoBracketTax_eq_linearTax, linearTax_def]
    simp [twoBracketEffort_def]; ring
  have hvar : ProbabilityTheory.variance (twoBracketUtilityMax 0 1 1 0)
      (linearDensityMeasure uniformTenDensity) = 2000 / 9 := by
    rw [hfun, ProbabilityTheory.variance_const_mul,
      variance_sq_linearDensityMeasure (fun n _ ↦ uniformTenDensity_nonneg n)
        integrableOn_uniformTenDensity integral_uniformTenDensity
        integrableOn_pow4_uniformTenDensity,
      integral_pow4_uniformTenDensity, integral_sq_uniformTenDensity]; norm_num
  have hstd : Real.sqrt (ProbabilityTheory.variance (twoBracketUtilityMax 0 1 1 0)
      (linearDensityMeasure uniformTenDensity)) = 100 / (3 * Real.sqrt 5) := by
    rw [hvar, show (2000 : ℝ) / 9 = (20 / 3) ^ 2 * 5 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq5]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  exact ⟨hU, hvar, hstd⟩

private lemma integral_Ioc_uniformTen {g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 10) :
    ∫ n in a..b, g n * uniformTenDensity n = (1 / 10 : ℝ) * ∫ n in a..b, g n := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun n hn ↦ by
    rw [uniformTenDensity_of_mem ⟨lt_of_le_of_lt ha hn.1, hn.2.trans hb⟩]; ring

private lemma integral_Ioi_uniformTen {g : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb10 : b ≤ 10) :
    ∫ n in Ioi b, g n * uniformTenDensity n = (1 / 10 : ℝ) * ∫ n in b..10, g n := by
  have hcongr : ∫ n in Ioi b, g n * uniformTenDensity n =
      ∫ n in Ioi b, Set.indicator (Set.Ioc (b : ℝ) 10) (fun n ↦ (1 / 10 : ℝ) * g n) n := by
    refine setIntegral_congr_fun measurableSet_Ioi fun n (hn_gt : b < n) ↦ ?_
    by_cases hn10 : n ≤ 10
    · rw [indicator_of_mem (show n ∈ Set.Ioc (b : ℝ) 10 from ⟨hn_gt, hn10⟩),
        uniformTenDensity_of_mem ⟨lt_of_le_of_lt hb0 hn_gt, hn10⟩]; ring
    · rw [indicator_of_notMem (fun (h : n ∈ Set.Ioc (b : ℝ) 10) ↦ hn10 h.2),
        uniformTenDensity_of_notMem (fun (h : n ∈ Set.Ioc (0 : ℝ) 10) ↦ hn10 h.2), mul_zero]
  rw [hcongr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hb10, intervalIntegral.integral_const_mul]

private lemma kinkSkill_bounds_of_convex {β₁ β₂ y₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 < y₁) (hbound : y₁ / β₂ ≤ 100) :
    0 < kinkSkill₁ β₁ y₁ ∧ kinkSkill₁ β₁ y₁ ≤ kinkSkill₂ β₂ y₁ ∧ kinkSkill₂ β₂ y₁ ≤ 10 := by
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  refine ⟨Real.sqrt_pos.mpr (div_pos hy₁ hβ₁), kinkSkill₁_le_kinkSkill₂ hβ₂ hβ hy₁.le, ?_⟩
  rw [kinkSkill₂_def]
  calc Real.sqrt (y₁ / β₂) ≤ Real.sqrt 100 := Real.sqrt_le_sqrt hbound
    _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact closed-form FTC evaluation of `twoBracketConvexAlpha` on `uniformTenDensity`. -/
theorem twoBracketConvexAlpha_uniformTen_eq {β₁ β₂ y₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 < y₁) (hbound : y₁ / β₂ ≤ 100) :
    let n₁ := kinkSkill₁ β₁ y₁
    let n₂ := kinkSkill₂ β₂ y₁
    twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁ =
      (1 / 10 : ℝ) *
        ((1 - β₁) * β₁ * (n₁ ^ 3 / 3) + (1 - β₁) * y₁ * (n₂ - n₁) +
          (1 - β₂) * β₂ * ((1000 - n₂ ^ 3) / 3) + (β₂ - β₁) * y₁ * (10 - n₂)) := by
  intro n₁ n₂
  obtain ⟨hn1_pos, hn12, hn2_le⟩ := kinkSkill_bounds_of_convex hβ₂ hβ hy₁ hbound
  rw [twoBracketConvexAlpha_def]
  change (∫ n in (0 : ℝ)..n₁, ((1 - β₁) * β₁ * n ^ 2) * uniformTenDensity n) +
      (1 - β₁) * y₁ * (∫ n in n₁..n₂, uniformTenDensity n) +
      ∫ n in Ioi n₂, ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * uniformTenDensity n = _
  have hi2 : ∫ n in n₁..n₂, uniformTenDensity n = (1 / 10 : ℝ) * (n₂ - n₁) := by
    rw [show uniformTenDensity = fun n ↦ (1 : ℝ) * uniformTenDensity n from funext fun _ ↦ by ring,
      integral_Ioc_uniformTen hn1_pos.le hn12 hn2_le, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  rw [hi2, integral_Ioc_uniformTen le_rfl hn1_pos.le (hn12.trans hn2_le),
    intervalIntegral.integral_const_mul, integral_pow_interval 2 0 n₁,
    integral_Ioi_uniformTen (hn1_pos.le.trans hn12) hn2_le,
    intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable n₂ 10 |>.const_mul _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_pow_interval 2 n₂ 10,
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Exact closed-form FTC evaluation of `twoBracketConvexUtility` on `uniformTenDensity`. -/
theorem twoBracketConvexUtility_uniformTen_eq {β₁ β₂ y₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 < y₁) (hbound : y₁ / β₂ ≤ 100) :
    let n₁ := kinkSkill₁ β₁ y₁
    let n₂ := kinkSkill₂ β₂ y₁
    twoBracketConvexUtility uniformTenDensity β₁ β₂ y₁ =
      (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * (n₁ ^ 3 / 3) + (β₂ - β₂ ^ 2 / 2) * ((1000 - n₂ ^ 3) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * (1 / n₂ - 1 / n₁)) := by
  intro n₁ n₂
  obtain ⟨hn1_pos, hn12, hn2_le⟩ := kinkSkill_bounds_of_convex hβ₂ hβ hy₁ hbound
  have hn2_pos : 0 < n₂ := lt_of_lt_of_le hn1_pos hn12
  have hu : uIcc n₁ n₂ ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min hn1_pos hn2_pos) hx.1
  have hint_inv : IntervalIntegrable (fun n : ℝ ↦ 1 / n ^ 2) volume n₁ n₂ :=
    (continuousOn_const.div (continuous_pow 2).continuousOn
      fun x hx ↦ pow_ne_zero 2 (hu hx).ne').intervalIntegrable
  rw [twoBracketConvexUtility_def]
  change (∫ n in (0 : ℝ)..n₁, ((β₁ - β₁ ^ 2 / 2) * n ^ 2) * uniformTenDensity n) +
      (∫ n in Ioi n₂, (β₂ - β₂ ^ 2 / 2) * n ^ 2 * uniformTenDensity n) +
      ∫ n in n₁..n₂, (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * uniformTenDensity n = _
  rw [integral_Ioc_uniformTen le_rfl hn1_pos.le (hn12.trans hn2_le),
    intervalIntegral.integral_const_mul, integral_pow_interval 2 0 n₁,
    integral_Ioi_uniformTen (hn1_pos.le.trans hn12) hn2_le,
    intervalIntegral.integral_const_mul, integral_pow_interval 2 n₂ 10,
    integral_Ioc_uniformTen hn1_pos.le hn12 hn2_le,
    show (fun n : ℝ ↦ y₁ - y₁ ^ 2 / (2 * n ^ 2)) =
      fun n ↦ y₁ - (y₁ ^ 2 / 2) * (1 / n ^ 2) from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub intervalIntegrable_const (hint_inv.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_inv_sq_interval hn1_pos hn2_pos]; ring

/-- Exact closed-form FTC evaluation of `twoBracketConvexVariance` on `uniformTenDensity`. -/
theorem twoBracketConvexVariance_uniformTen_eq {β₁ β₂ y₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 < y₁) (hbound : y₁ / β₂ ≤ 100) :
    let n₁ := kinkSkill₁ β₁ y₁
    let n₂ := kinkSkill₂ β₂ y₁
    twoBracketConvexVariance uniformTenDensity β₁ β₂ y₁ =
      (1 / 10 : ℝ) *
        (β₁ ^ 4 * n₁ ^ 5 / 20 +
          β₁ ^ 2 * y₁ ^ 2 * (n₂ - n₁) + β₁ * y₁ ^ 3 * (1 / n₂ - 1 / n₁) -
          (y₁ ^ 4 / 12) * (1 / n₂ ^ 3 - 1 / n₁ ^ 3) +
          β₂ ^ 4 * (100000 - n₂ ^ 5) / 20 -
          β₂ ^ 2 * y₁ * (β₂ - β₁) * ((1000 - n₂ ^ 3) / 3) +
          y₁ ^ 2 * (β₂ - β₁) ^ 2 * (10 - n₂)) -
      (twoBracketConvexUtility uniformTenDensity β₁ β₂ y₁ -
        twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁) ^ 2 := by
  intro n₁ n₂
  obtain ⟨hn1_pos, hn12, hn2_le⟩ := kinkSkill_bounds_of_convex hβ₂ hβ hy₁ hbound
  have hn2_pos : 0 < n₂ := lt_of_lt_of_le hn1_pos hn12
  have hu : uIcc n₁ n₂ ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min hn1_pos hn2_pos) hx.1
  have hint_inv2 : IntervalIntegrable (fun n : ℝ ↦ 1 / n ^ 2) volume n₁ n₂ :=
    (continuousOn_const.div (continuous_pow 2).continuousOn
      fun x hx ↦ pow_ne_zero 2 (hu hx).ne').intervalIntegrable
  have hint_inv4 : IntervalIntegrable (fun n : ℝ ↦ 1 / n ^ 4) volume n₁ n₂ :=
    (continuousOn_const.div (continuous_pow 4).continuousOn
      fun x hx ↦ pow_ne_zero 4 (hu hx).ne').intervalIntegrable
  rw [twoBracketConvexVariance_def]
  change (∫ n in (0 : ℝ)..n₁, ((1 / 4) * β₁ ^ 4 * n ^ 4) * uniformTenDensity n) +
      (∫ n in n₁..n₂, (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) ^ 2 * uniformTenDensity n) +
      (∫ n in Ioi n₂,
        ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ 2 * uniformTenDensity n) -
      (twoBracketConvexUtility uniformTenDensity β₁ β₂ y₁ -
        twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁) ^ 2 = _
  rw [integral_Ioc_uniformTen le_rfl hn1_pos.le (hn12.trans hn2_le),
    intervalIntegral.integral_const_mul, integral_pow_interval 4 0 n₁,
    integral_Ioc_uniformTen hn1_pos.le hn12 hn2_le,
    show (fun n : ℝ ↦ (β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2)) ^ 2) =
      fun n ↦ (β₁ ^ 2 * y₁ ^ 2 - (β₁ * y₁ ^ 3) * (1 / n ^ 2)) +
        (y₁ ^ 4 / 4) * (1 / n ^ 4) from funext fun _ ↦ by ring,
    intervalIntegral.integral_add
      (intervalIntegrable_const.sub (hint_inv2.const_mul _)) (hint_inv4.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const (hint_inv2.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_inv_sq_interval hn1_pos hn2_pos,
    intervalIntegral.integral_const_mul, integral_inv_pow4_interval hn1_pos hn2_pos,
    integral_Ioi_uniformTen (hn1_pos.le.trans hn12) hn2_le,
    show (fun n : ℝ ↦ ((1 / 2) * β₂ ^ 2 * n ^ 2 - y₁ * (β₂ - β₁)) ^ 2) =
      fun n ↦ ((1 / 4) * β₂ ^ 4 * n ^ 4 - β₂ ^ 2 * y₁ * (β₂ - β₁) * n ^ 2) +
        y₁ ^ 2 * (β₂ - β₁) ^ 2 from funext fun _ ↦ by ring,
    intervalIntegral.integral_add
      (((continuous_pow 4).intervalIntegrable n₂ 10 |>.const_mul _).sub
        ((continuous_pow 2).intervalIntegrable n₂ 10 |>.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub
      ((continuous_pow 4).intervalIntegrable n₂ 10 |>.const_mul _)
      ((continuous_pow 2).intervalIntegrable n₂ 10 |>.const_mul _),
    intervalIntegral.integral_const_mul, integral_pow_interval 4 n₂ 10,
    intervalIntegral.integral_const_mul, integral_pow_interval 2 n₂ 10,
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### Certified 4-Decimal Enclosures for Table 1 and Figure 1 -/

private lemma sqrt_rat_bounds {r lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 2 < r) (h2 : r < hi ^ 2) :
    lo < Real.sqrt r ∧ Real.sqrt r < hi := by
  have hhi_pos : 0 < hi := lt_of_le_of_ne hhi fun h0 ↦ by subst h0; nlinarith [sq_nonneg lo]
  exact ⟨(Real.lt_sqrt hlo).mpr h1, (Real.sqrt_lt' hhi_pos).mpr h2⟩

private lemma mul_box_bounds {c x Δ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Δ) :
    min 0 c * Δ ≤ c * x ∧ c * x ≤ max 0 c * Δ := by
  rcases le_total c 0 with hc | hc
  · rw [min_eq_right hc, max_eq_left hc]
    exact ⟨mul_le_mul_of_nonpos_left hx hc, by simpa using mul_nonpos_of_nonpos_of_nonneg hc hx0⟩
  · rw [min_eq_left hc, max_eq_right hc]
    exact ⟨by simpa using mul_nonneg hc hx0, mul_le_mul_of_nonneg_left hx hc⟩

private lemma quad_box_enclosure {c0 c1 c12 c11 c2 c22 d1 d2 Δ1 Δ2 lo hi : ℝ}
    (hd1 : 0 ≤ d1 ∧ d1 ≤ Δ1) (hd2 : 0 ≤ d2 ∧ d2 ≤ Δ2)
    (hlo : lo < c0 + min 0 c1 * Δ1 + min 0 c12 * (Δ1 * Δ2) + min 0 c11 * Δ1 ^ 2 +
      min 0 c2 * Δ2 + min 0 c22 * Δ2 ^ 2)
    (hhi : c0 + max 0 c1 * Δ1 + max 0 c12 * (Δ1 * Δ2) + max 0 c11 * Δ1 ^ 2 +
      max 0 c2 * Δ2 + max 0 c22 * Δ2 ^ 2 < hi) :
    lo < c0 + d1 * c1 + d1 * d2 * c12 + d1 ^ 2 * c11 + d2 * c2 + d2 ^ 2 * c22 ∧
      c0 + d1 * c1 + d1 * d2 * c12 + d1 ^ 2 * c11 + d2 * c2 + d2 ^ 2 * c22 < hi := by
  have b1 := mul_box_bounds (c := c1) hd1.1 hd1.2
  have b2 := mul_box_bounds (c := c2) hd2.1 hd2.2
  have b11 := mul_box_bounds (c := c11) (sq_nonneg d1) (pow_le_pow_left₀ hd1.1 hd1.2 2)
  have b12 := mul_box_bounds (c := c12) (mul_nonneg hd1.1 hd2.1)
    (mul_le_mul hd1.2 hd2.2 hd2.1 (hd1.1.trans hd1.2))
  have b22 := mul_box_bounds (c := c22) (sq_nonneg d2) (pow_le_pow_left₀ hd2.1 hd2.2 2)
  refine ⟨?_, ?_⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2, b11.1, b11.2, b12.1, b12.2, b22.1, b22.2]

private lemma convex_eval_kink_powers {β₁ β₂ y₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 < y₁) :
    let n₁ := kinkSkill₁ β₁ y₁
    let n₂ := kinkSkill₂ β₂ y₁
    n₁ ^ 3 = (y₁ / β₁) * n₁ ∧ n₁ ^ 5 = (y₁ / β₁) ^ 2 * n₁ ∧
      1 / n₁ = (β₁ / y₁) * n₁ ∧ 1 / n₁ ^ 3 = (β₁ / y₁) ^ 2 * n₁ ∧
      n₂ ^ 3 = (y₁ / β₂) * n₂ ∧ n₂ ^ 5 = (y₁ / β₂) ^ 2 * n₂ ∧
      1 / n₂ = (β₂ / y₁) * n₂ ∧ 1 / n₂ ^ 3 = (β₂ / y₁) ^ 2 * n₂ := by
  intro n₁ n₂
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  have hn1_pos : 0 < n₁ := Real.sqrt_pos.mpr (div_pos hy₁ hβ₁)
  have hn2_pos : 0 < n₂ := Real.sqrt_pos.mpr (div_pos hy₁ hβ₂)
  have hn1_sq : n₁ ^ 2 = y₁ / β₁ := Real.sq_sqrt (div_nonneg hy₁.le hβ₁.le)
  have hn2_sq : n₂ ^ 2 = y₁ / β₂ := Real.sq_sqrt (div_nonneg hy₁.le hβ₂.le)
  refine ⟨by linear_combination n₁ * hn1_sq,
    by linear_combination (n₁ ^ 3 + (y₁ / β₁) * n₁) * hn1_sq,
    ?_, ?_, by linear_combination n₂ * hn2_sq,
    by linear_combination (n₂ ^ 3 + (y₁ / β₂) * n₂) * hn2_sq, ?_, ?_⟩
  · field_simp [hn1_pos.ne', hy₁.ne']; rw [hn1_sq]; field_simp [hβ₁.ne']
  · field_simp [hn1_pos.ne', hy₁.ne']
    calc y₁ ^ 2 = (β₁ * (y₁ / β₁)) ^ 2 := by rw [mul_div_cancel₀ _ hβ₁.ne']
      _ = n₁ ^ 4 * β₁ ^ 2 := by rw [← hn1_sq]; ring
  · field_simp [hn2_pos.ne', hy₁.ne']; rw [hn2_sq]; field_simp [hβ₂.ne']
  · field_simp [hn2_pos.ne', hy₁.ne']
    calc y₁ ^ 2 = (β₂ * (y₁ / β₂)) ^ 2 := by rw [mul_div_cancel₀ _ hβ₂.ne']
      _ = n₂ ^ 4 * β₂ ^ 2 := by rw [← hn2_sq]; ring

private lemma uniformTen_convex_eval_formula {β₁ β₂ y₁ : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 < y₁) (hbound : y₁ / β₂ ≤ 100) :
    let α := twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁
    let n₁ := kinkSkill₁ β₁ y₁
    let n₂ := kinkSkill₂ β₂ y₁
    let U_val := (1 / 10 : ℝ) *
      ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
        (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
        y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁))
    let α_val := (1 / 10 : ℝ) *
      ((1 - β₁) * β₁ * ((y₁ / β₁) * n₁ / 3) + (1 - β₁) * y₁ * (n₂ - n₁) +
        (1 - β₂) * β₂ * ((1000 - (y₁ / β₂) * n₂) / 3) + (β₂ - β₁) * y₁ * (10 - n₂))
    expectedUtility uniformTenDensity (twoBracketTax α β₁ β₂ y₁)
      (twoBracketEffort β₁ β₂ y₁) = U_val ∧
    ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁)
      (linearDensityMeasure uniformTenDensity) =
      (1 / 10 : ℝ) *
        (β₁ ^ 4 * ((y₁ / β₁) ^ 2 * n₁) / 20 +
          β₁ ^ 2 * y₁ ^ 2 * (n₂ - n₁) + β₁ * y₁ ^ 3 * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁) -
          (y₁ ^ 4 / 12) * ((β₂ / y₁) ^ 2 * n₂ - (β₁ / y₁) ^ 2 * n₁) +
          β₂ ^ 4 * (100000 - (y₁ / β₂) ^ 2 * n₂) / 20 -
          β₂ ^ 2 * y₁ * (β₂ - β₁) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ ^ 2 * (β₂ - β₁) ^ 2 * (10 - n₂)) - (U_val - α_val) ^ 2 := by
  intro α n₁ n₂ U_val α_val
  have htax : expectedTax uniformTenDensity (twoBracketTax α β₁ β₂ y₁)
      (twoBracketEffort β₁ β₂ y₁) = 0 :=
    (expectedTax_twoBracket_convex_eq_zero_iff (fun n _ ↦ uniformTenDensity_nonneg n)
      integrableOn_uniformTenDensity integral_uniformTenDensity integrableOn_sq_uniformTenDensity
      hβ₂ hβ hy₁.le).mpr rfl
  have hU_eq := twoBracket_expectedUtility_convex (fun n _ ↦ uniformTenDensity_nonneg n)
    integrableOn_uniformTenDensity integrableOn_sq_uniformTenDensity hβ₂ hβ hy₁.le htax
  have hVar_eq := variance_twoBracketUtilityMax_eq_convex (fun n _ ↦ uniformTenDensity_nonneg n)
    integrableOn_uniformTenDensity integral_uniformTenDensity integrableOn_pow4_uniformTenDensity
    hβ₂ hβ hy₁.le htax
  have hα_f := twoBracketConvexAlpha_uniformTen_eq hβ₂ hβ hy₁ hbound
  have hU_f := twoBracketConvexUtility_uniformTen_eq hβ₂ hβ hy₁ hbound
  have hVar_f := twoBracketConvexVariance_uniformTen_eq hβ₂ hβ hy₁ hbound
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := convex_eval_kink_powers hβ₂ hβ hy₁
  dsimp only at hα_f hU_f hVar_f hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  rw [hp1, hp5] at hα_f; rw [hp1, hp5, hp3, hp7] at hU_f
  rw [hp2, hp3, hp4, hp8, hp5, hp6, hp7] at hVar_f
  refine ⟨?_, ?_⟩
  · calc expectedUtility uniformTenDensity (twoBracketTax α β₁ β₂ y₁)
          (twoBracketEffort β₁ β₂ y₁)
        = twoBracketConvexUtility uniformTenDensity β₁ β₂ y₁ := hU_eq
      _ = U_val := hU_f
  · calc ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁)
          (linearDensityMeasure uniformTenDensity)
        = twoBracketConvexVariance uniformTenDensity β₁ β₂ y₁ := hVar_eq
      _ = _ := hVar_f
      _ = _ := by rw [hU_f, hα_f]

private lemma uniformTen_table1_cert (c β₁ β₂ y₁ u s s1_lo s1_hi s2_lo s2_hi u_lo u_hi σ_lo σ_hi
    V_lo V_hi V_tab U_tab σ_tab ε_V ε_U ε_σ : ℝ)
    (hs0 : 0 ≤ s)
    (hu_eq : u = (1 / 10 : ℝ) *
      ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * kinkSkill₁ β₁ y₁ / 3) +
        (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * kinkSkill₂ β₂ y₁) / 3) +
        y₁ * (kinkSkill₂ β₂ y₁ - kinkSkill₁ β₁ y₁) +
        (y₁ ^ 2 / 2) * ((β₂ / y₁) * kinkSkill₂ β₂ y₁ - (β₁ / y₁) * kinkSkill₁ β₁ y₁)))
    (hs_sq : s ^ 2 =
      let U_val := (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * kinkSkill₁ β₁ y₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * kinkSkill₂ β₂ y₁) / 3) +
          y₁ * (kinkSkill₂ β₂ y₁ - kinkSkill₁ β₁ y₁) +
          (y₁ ^ 2 / 2) * ((β₂ / y₁) * kinkSkill₂ β₂ y₁ - (β₁ / y₁) * kinkSkill₁ β₁ y₁))
      let α_val := (1 / 10 : ℝ) *
        ((1 - β₁) * β₁ * ((y₁ / β₁) * kinkSkill₁ β₁ y₁ / 3) +
          (1 - β₁) * y₁ * (kinkSkill₂ β₂ y₁ - kinkSkill₁ β₁ y₁) +
          (1 - β₂) * β₂ * ((1000 - (y₁ / β₂) * kinkSkill₂ β₂ y₁) / 3) +
          (β₂ - β₁) * y₁ * (10 - kinkSkill₂ β₂ y₁))
      (1 / 10 : ℝ) *
        (β₁ ^ 4 * ((y₁ / β₁) ^ 2 * kinkSkill₁ β₁ y₁) / 20 +
          β₁ ^ 2 * y₁ ^ 2 * (kinkSkill₂ β₂ y₁ - kinkSkill₁ β₁ y₁) +
          β₁ * y₁ ^ 3 * ((β₂ / y₁) * kinkSkill₂ β₂ y₁ - (β₁ / y₁) * kinkSkill₁ β₁ y₁) -
          (y₁ ^ 4 / 12) * ((β₂ / y₁) ^ 2 * kinkSkill₂ β₂ y₁ - (β₁ / y₁) ^ 2 * kinkSkill₁ β₁ y₁) +
          β₂ ^ 4 * (100000 - (y₁ / β₂) ^ 2 * kinkSkill₂ β₂ y₁) / 20 -
          β₂ ^ 2 * y₁ * (β₂ - β₁) * ((1000 - (y₁ / β₂) * kinkSkill₂ β₂ y₁) / 3) +
          y₁ ^ 2 * (β₂ - β₁) ^ 2 * (10 - kinkSkill₂ β₂ y₁)) - (U_val - α_val) ^ 2)
    (hc : 0 < c) (hs1_0 : 0 ≤ s1_lo) (hs1_hi0 : 0 ≤ s1_hi) (hs2_0 : 0 ≤ s2_lo) (hs2_hi0 : 0 ≤ s2_hi)
    (hσ_0 : 0 ≤ σ_lo) (hσ_hi0 : 0 ≤ σ_hi)
    (hs1_sq : s1_lo ^ 2 < y₁ / β₁ ∧ y₁ / β₁ < s1_hi ^ 2)
    (hs2_sq : s2_lo ^ 2 < y₁ / β₂ ∧ y₁ / β₂ < s2_hi ^ 2)
    (hV_end : V_lo ≤ u_lo - c * σ_hi ∧ u_hi - c * σ_lo ≤ V_hi)
    (h_abs : |V_lo - V_tab| < ε_V ∧ |V_hi - V_tab| < ε_V ∧
      |u_lo - U_tab| < ε_U ∧ |u_hi - U_tab| < ε_U ∧
      |σ_lo - σ_tab| < ε_σ ∧ |σ_hi - σ_tab| < ε_σ)
    (hU_check : ∀ n₁ n₂ : ℝ, s1_lo < n₁ → n₁ < s1_hi → s2_lo < n₂ → n₂ < s2_hi →
      u_lo < (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁)) ∧
      (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁)) < u_hi)
    (hVar_check : ∀ n₁ n₂ : ℝ, s1_lo < n₁ → n₁ < s1_hi → s2_lo < n₂ → n₂ < s2_hi →
      let U_val := (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁))
      let α_val := (1 / 10 : ℝ) *
        ((1 - β₁) * β₁ * ((y₁ / β₁) * n₁ / 3) + (1 - β₁) * y₁ * (n₂ - n₁) +
          (1 - β₂) * β₂ * ((1000 - (y₁ / β₂) * n₂) / 3) + (β₂ - β₁) * y₁ * (10 - n₂))
      let Var_val := (1 / 10 : ℝ) *
        (β₁ ^ 4 * ((y₁ / β₁) ^ 2 * n₁) / 20 +
          β₁ ^ 2 * y₁ ^ 2 * (n₂ - n₁) + β₁ * y₁ ^ 3 * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁) -
          (y₁ ^ 4 / 12) * ((β₂ / y₁) ^ 2 * n₂ - (β₁ / y₁) ^ 2 * n₁) +
          β₂ ^ 4 * (100000 - (y₁ / β₂) ^ 2 * n₂) / 20 -
          β₂ ^ 2 * y₁ * (β₂ - β₁) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ ^ 2 * (β₂ - β₁) ^ 2 * (10 - n₂)) - (U_val - α_val) ^ 2
      σ_lo ^ 2 < Var_val ∧ Var_val < σ_hi ^ 2) :
    (V_lo < u - c * s ∧ u - c * s < V_hi) ∧ (u_lo < u ∧ u < u_hi) ∧ (σ_lo < s ∧ s < σ_hi) ∧
      (|u - c * s - V_tab| < ε_V ∧ |u - U_tab| < ε_U ∧ |s - σ_tab| < ε_σ) := by
  have hs1 := sqrt_rat_bounds hs1_0 hs1_hi0 hs1_sq.1 hs1_sq.2
  have hs2 := sqrt_rat_bounds hs2_0 hs2_hi0 hs2_sq.1 hs2_sq.2
  have hU_b : u_lo < u ∧ u < u_hi := by
    rw [hu_eq]; exact hU_check _ _ hs1.1 hs1.2 hs2.1 hs2.2
  have hVar_b : σ_lo ^ 2 < s ^ 2 ∧ s ^ 2 < σ_hi ^ 2 := by
    rw [hs_sq]; exact hVar_check _ _ hs1.1 hs1.2 hs2.1 hs2.2
  have hσ_b : σ_lo < s ∧ s < σ_hi := by
    simpa [Real.sqrt_sq hs0] using sqrt_rat_bounds hσ_0 hσ_hi0 hVar_b.1 hVar_b.2
  have hcs1 : c * σ_lo < c * s := mul_lt_mul_of_pos_left hσ_b.1 hc
  have hcs2 : c * s < c * σ_hi := mul_lt_mul_of_pos_left hσ_b.2 hc
  have hV_b : V_lo < u - c * s ∧ u - c * s < V_hi :=
    ⟨by linarith only [hU_b.1, hcs2, hV_end.1], by linarith only [hU_b.2, hcs1, hV_end.2]⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h_abs
  rw [abs_lt] at ha1 ha2 ha3 ha4 ha5 ha6
  refine ⟨hV_b, hU_b, hσ_b, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;>
    constructor <;> linarith only [hV_b.1, hV_b.2, hU_b.1, hU_b.2, hσ_b.1, hσ_b.2,
      ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2, ha4.1, ha4.2, ha5.1, ha5.2, ha6.1, ha6.2]

private lemma uniformTen_table1_row_cert (c β₁ β₂ y₁ u s s1_lo s1_hi s2_lo s2_hi u_lo u_hi σ_lo σ_hi
    V_lo V_hi V_tab U_tab σ_tab ε_V ε_U ε_σ : ℝ)
    (hu_def : u = expectedUtility uniformTenDensity
      (twoBracketTax (twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁) β₁ β₂ y₁)
      (twoBracketEffort β₁ β₂ y₁))
    (hs_def : s = Real.sqrt (ProbabilityTheory.variance
      (twoBracketUtilityMax (twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁) β₁ β₂ y₁)
      (linearDensityMeasure uniformTenDensity)))
    (hp : 0 < c ∧ 0 < β₂ ∧ β₂ ≤ β₁ ∧ 0 < y₁ ∧ y₁ / β₂ ≤ 100)
    (hb : 0 ≤ s1_lo ∧ 0 ≤ s1_hi ∧ 0 ≤ s2_lo ∧ 0 ≤ s2_hi ∧ 0 ≤ σ_lo ∧ 0 ≤ σ_hi ∧
      s1_lo ^ 2 < y₁ / β₁ ∧ y₁ / β₁ < s1_hi ^ 2 ∧
      s2_lo ^ 2 < y₁ / β₂ ∧ y₁ / β₂ < s2_hi ^ 2 ∧
      V_lo ≤ u_lo - c * σ_hi ∧ u_hi - c * σ_lo ≤ V_hi ∧
      |V_lo - V_tab| < ε_V ∧ |V_hi - V_tab| < ε_V ∧
      |u_lo - U_tab| < ε_U ∧ |u_hi - U_tab| < ε_U ∧
      |σ_lo - σ_tab| < ε_σ ∧ |σ_hi - σ_tab| < ε_σ)
    (hU_check : ∀ n₁ n₂ : ℝ, s1_lo < n₁ → n₁ < s1_hi → s2_lo < n₂ → n₂ < s2_hi →
      u_lo < (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁)) ∧
      (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁)) < u_hi)
    (hVar_check : ∀ n₁ n₂ : ℝ, s1_lo < n₁ → n₁ < s1_hi → s2_lo < n₂ → n₂ < s2_hi →
      let U_val := (1 / 10 : ℝ) *
        ((β₁ - β₁ ^ 2 / 2) * ((y₁ / β₁) * n₁ / 3) +
          (β₂ - β₂ ^ 2 / 2) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ * (n₂ - n₁) + (y₁ ^ 2 / 2) * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁))
      let α_val := (1 / 10 : ℝ) *
        ((1 - β₁) * β₁ * ((y₁ / β₁) * n₁ / 3) + (1 - β₁) * y₁ * (n₂ - n₁) +
          (1 - β₂) * β₂ * ((1000 - (y₁ / β₂) * n₂) / 3) + (β₂ - β₁) * y₁ * (10 - n₂))
      let Var_val := (1 / 10 : ℝ) *
        (β₁ ^ 4 * ((y₁ / β₁) ^ 2 * n₁) / 20 +
          β₁ ^ 2 * y₁ ^ 2 * (n₂ - n₁) + β₁ * y₁ ^ 3 * ((β₂ / y₁) * n₂ - (β₁ / y₁) * n₁) -
          (y₁ ^ 4 / 12) * ((β₂ / y₁) ^ 2 * n₂ - (β₁ / y₁) ^ 2 * n₁) +
          β₂ ^ 4 * (100000 - (y₁ / β₂) ^ 2 * n₂) / 20 -
          β₂ ^ 2 * y₁ * (β₂ - β₁) * ((1000 - (y₁ / β₂) * n₂) / 3) +
          y₁ ^ 2 * (β₂ - β₁) ^ 2 * (10 - n₂)) - (U_val - α_val) ^ 2
      σ_lo ^ 2 < Var_val ∧ Var_val < σ_hi ^ 2) :
    (V_lo < u - c * s ∧ u - c * s < V_hi) ∧ (u_lo < u ∧ u < u_hi) ∧ (σ_lo < s ∧ s < σ_hi) ∧
      (|u - c * s - V_tab| < ε_V ∧ |u - U_tab| < ε_U ∧ |s - σ_tab| < ε_σ) := by
  have hev := uniformTen_convex_eval_formula hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  exact uniformTen_table1_cert c β₁ β₂ y₁ u s s1_lo s1_hi s2_lo s2_hi u_lo u_hi σ_lo σ_hi
    V_lo V_hi V_tab U_tab σ_tab ε_V ε_U ε_σ (hs_def ▸ Real.sqrt_nonneg _)
    (hu_def.trans hev.1)
    (hs_def ▸ (Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _)).trans hev.2)
    hp.1 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1
    ⟨hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1⟩
    ⟨hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hU_check hVar_check

/-- Table 1 (`\label{table:1}`, line 563), row 1 (`c = 0.1`):
`(β₁, β₂, y₁) = (0.95, 0.92, 0.1)` yields `(V, U, σ_u) ≈ (15.2982, 16.5600, 12.6174)`. -/
theorem table1_row1_c01 :
    let α := twoBracketConvexAlpha uniformTenDensity (95 / 100) (92 / 100) (1 / 10)
    let U := expectedUtility uniformTenDensity
      (twoBracketTax α (95 / 100) (92 / 100) (1 / 10))
      (twoBracketEffort (95 / 100) (92 / 100) (1 / 10))
    let σ := Real.sqrt (ProbabilityTheory.variance
      (twoBracketUtilityMax α (95 / 100) (92 / 100) (1 / 10))
      (linearDensityMeasure uniformTenDensity))
    let V := U - (1 / 10) * σ
    (152982 / 10000 < V ∧ V < 152983 / 10000) ∧
      (1656000 / 100000 < U ∧ U < 1656004 / 100000) ∧
      (1261745 / 100000 < σ ∧ σ < 1261746 / 100000) ∧
      (|V - 152982 / 10000| < 2 / 10000 ∧
        |U - 165600 / 10000| < 1 / 10000 ∧ |σ - 126174 / 10000| < 1 / 10000) := by
  intro α U σ _
  exact uniformTen_table1_row_cert (1 / 10) (95 / 100) (92 / 100) (1 / 10) U σ
    (324442 / 1000000) (324443 / 1000000) (329690 / 1000000) (329691 / 1000000)
    (1656000 / 100000) (1656004 / 100000) (1261745 / 100000) (1261746 / 100000)
    (152982 / 10000) (152983 / 10000) (152982 / 10000) (165600 / 10000) (126174 / 10000)
    (2 / 10000) (1 / 10000) (1 / 10000) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ _ _ _ _ ↦ by ring_nf; constructor <;> linarith)
    (by
      intro n₁ n₂ h1l h1h h2l h2h; dsimp only
      have hn1 : n₁ = (324442 / 1000000) + (n₁ - (324442 / 1000000)) :=
        (add_sub_cancel (324442 / 1000000) n₁).symm
      have hn2 : n₂ = (329690 / 1000000) + (n₂ - (329690 / 1000000)) :=
        (add_sub_cancel (329690 / 1000000) n₂).symm
      have hd1 : 0 ≤ n₁ - (324442 / 1000000) ∧ n₁ - (324442 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h1l.le, by linarith⟩
      have hd2 : 0 ≤ n₂ - (329690 / 1000000) ∧ n₂ - (329690 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h2l.le, by linarith⟩
      rw [hn1, hn2]
      generalize (n₁ - (324442 / 1000000)) = d1 at hd1 ⊢
      generalize (n₂ - (329690 / 1000000)) = d2 at hd2 ⊢
      ring_nf; refine quad_box_enclosure hd1 hd2 ?_ ?_ <;> norm_num)

/-- Table 1 (`\label{table:1}`, line 564), row 2 (`c = 0.2`):
`(β₁, β₂, y₁) = (0.91, 0.85, 0.1)` yields `(V, U, σ_u) ≈ (14.1376, 16.2917, 10.7705)`. -/
theorem table1_row2_c02 :
    let α := twoBracketConvexAlpha uniformTenDensity (91 / 100) (85 / 100) (1 / 10)
    let U := expectedUtility uniformTenDensity
      (twoBracketTax α (91 / 100) (85 / 100) (1 / 10))
      (twoBracketEffort (91 / 100) (85 / 100) (1 / 10))
    let σ := Real.sqrt (ProbabilityTheory.variance
      (twoBracketUtilityMax α (91 / 100) (85 / 100) (1 / 10))
      (linearDensityMeasure uniformTenDensity))
    let V := U - (2 / 10) * σ
    (141375 / 10000 < V ∧ V < 141376 / 10000) ∧
      (1629167 / 100000 < U ∧ U < 1629170 / 100000) ∧
      (1077054 / 100000 < σ ∧ σ < 1077055 / 100000) ∧
      (|V - 141376 / 10000| < 2 / 10000 ∧
        |U - 162917 / 10000| < 1 / 10000 ∧ |σ - 107705 / 10000| < 1 / 10000) := by
  intro α U σ _
  exact uniformTen_table1_row_cert (2 / 10) (91 / 100) (85 / 100) (1 / 10) U σ
    (331496 / 1000000) (331497 / 1000000) (342997 / 1000000) (342998 / 1000000)
    (1629167 / 100000) (1629170 / 100000) (1077054 / 100000) (1077055 / 100000)
    (141375 / 10000) (141376 / 10000) (141376 / 10000) (162917 / 10000) (107705 / 10000)
    (2 / 10000) (1 / 10000) (1 / 10000) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ _ _ _ _ ↦ by ring_nf; constructor <;> linarith)
    (by
      intro n₁ n₂ h1l h1h h2l h2h; dsimp only
      have hn1 : n₁ = (331496 / 1000000) + (n₁ - (331496 / 1000000)) :=
        (add_sub_cancel (331496 / 1000000) n₁).symm
      have hn2 : n₂ = (342997 / 1000000) + (n₂ - (342997 / 1000000)) :=
        (add_sub_cancel (342997 / 1000000) n₂).symm
      have hd1 : 0 ≤ n₁ - (331496 / 1000000) ∧ n₁ - (331496 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h1l.le, by linarith⟩
      have hd2 : 0 ≤ n₂ - (342997 / 1000000) ∧ n₂ - (342997 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h2l.le, by linarith⟩
      rw [hn1, hn2]
      generalize (n₁ - (331496 / 1000000)) = d1 at hd1 ⊢
      generalize (n₂ - (342997 / 1000000)) = d2 at hd2 ⊢
      ring_nf; refine quad_box_enclosure hd1 hd2 ?_ ?_ <;> norm_num)

/-- Table 1 (`\label{table:1}`, line 565), row 3 (`c = 0.3`):
`(β₁, β₂, y₁) = (0.87, 0.79, 0.1)` yields `(V, U, σ_u) ≈ (13.1407, 15.9318, 9.3037)`. -/
theorem table1_row3_c03 :
    let α := twoBracketConvexAlpha uniformTenDensity (87 / 100) (79 / 100) (1 / 10)
    let U := expectedUtility uniformTenDensity
      (twoBracketTax α (87 / 100) (79 / 100) (1 / 10))
      (twoBracketEffort (87 / 100) (79 / 100) (1 / 10))
    let σ := Real.sqrt (ProbabilityTheory.variance
      (twoBracketUtilityMax α (87 / 100) (79 / 100) (1 / 10))
      (linearDensityMeasure uniformTenDensity))
    let V := U - (3 / 10) * σ
    (131405 / 10000 < V ∧ V < 131406 / 10000) ∧
      (1593168 / 100000 < U ∧ U < 1593169 / 100000) ∧
      (930374 / 100000 < σ ∧ σ < 930375 / 100000) ∧
      (|V - 131407 / 10000| < 5 / 10000 ∧
        |U - 159318 / 10000| < 5 / 10000 ∧ |σ - 93037 / 10000| < 1 / 10000) := by
  intro α U σ _
  exact uniformTen_table1_row_cert (3 / 10) (87 / 100) (79 / 100) (1 / 10) U σ
    (339031 / 1000000) (339032 / 1000000) (355784 / 1000000) (355785 / 1000000)
    (1593168 / 100000) (1593169 / 100000) (930374 / 100000) (930375 / 100000)
    (131405 / 10000) (131406 / 10000) (131407 / 10000) (159318 / 10000) (93037 / 10000)
    (5 / 10000) (5 / 10000) (1 / 10000) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ _ _ _ _ ↦ by ring_nf; constructor <;> linarith)
    (by
      intro n₁ n₂ h1l h1h h2l h2h; dsimp only
      have hn1 : n₁ = (339031 / 1000000) + (n₁ - (339031 / 1000000)) :=
        (add_sub_cancel (339031 / 1000000) n₁).symm
      have hn2 : n₂ = (355784 / 1000000) + (n₂ - (355784 / 1000000)) :=
        (add_sub_cancel (355784 / 1000000) n₂).symm
      have hd1 : 0 ≤ n₁ - (339031 / 1000000) ∧ n₁ - (339031 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h1l.le, by linarith⟩
      have hd2 : 0 ≤ n₂ - (355784 / 1000000) ∧ n₂ - (355784 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h2l.le, by linarith⟩
      rw [hn1, hn2]
      generalize (n₁ - (339031 / 1000000)) = d1 at hd1 ⊢
      generalize (n₂ - (355784 / 1000000)) = d2 at hd2 ⊢
      ring_nf; refine quad_box_enclosure hd1 hd2 ?_ ?_ <;> norm_num)

/-- Table 1 (`\label{table:1}`, line 566), row 4 (`c = 0.4`):
`(β₁, β₂, y₁) = (0.84, 0.74, 0.1)` yields `(V, U, σ_u) ≈ (12.2749, 15.5403, 8.1634)`. -/
theorem table1_row4_c04 :
    let α := twoBracketConvexAlpha uniformTenDensity (84 / 100) (74 / 100) (1 / 10)
    let U := expectedUtility uniformTenDensity
      (twoBracketTax α (84 / 100) (74 / 100) (1 / 10))
      (twoBracketEffort (84 / 100) (74 / 100) (1 / 10))
    let σ := Real.sqrt (ProbabilityTheory.variance
      (twoBracketUtilityMax α (84 / 100) (74 / 100) (1 / 10))
      (linearDensityMeasure uniformTenDensity))
    let V := U - (4 / 10) * σ
    (122746 / 10000 < V ∧ V < 122747 / 10000) ∧
      (1554003 / 100000 < U ∧ U < 1554004 / 100000) ∧
      (816340 / 100000 < σ ∧ σ < 816341 / 100000) ∧
      (|V - 122749 / 10000| < 5 / 10000 ∧
        |U - 155403 / 10000| < 5 / 10000 ∧ |σ - 81634 / 10000| < 1 / 10000) := by
  intro α U σ _
  exact uniformTen_table1_row_cert (4 / 10) (84 / 100) (74 / 100) (1 / 10) U σ
    (345032 / 1000000) (345033 / 1000000) (367607 / 1000000) (367608 / 1000000)
    (1554003 / 100000) (1554004 / 100000) (816340 / 100000) (816341 / 100000)
    (122746 / 10000) (122747 / 10000) (122749 / 10000) (155403 / 10000) (81634 / 10000)
    (5 / 10000) (5 / 10000) (1 / 10000) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ _ _ _ _ ↦ by ring_nf; constructor <;> linarith)
    (by
      intro n₁ n₂ h1l h1h h2l h2h; dsimp only
      have hn1 : n₁ = (345032 / 1000000) + (n₁ - (345032 / 1000000)) :=
        (add_sub_cancel (345032 / 1000000) n₁).symm
      have hn2 : n₂ = (367607 / 1000000) + (n₂ - (367607 / 1000000)) :=
        (add_sub_cancel (367607 / 1000000) n₂).symm
      have hd1 : 0 ≤ n₁ - (345032 / 1000000) ∧ n₁ - (345032 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h1l.le, by linarith⟩
      have hd2 : 0 ≤ n₂ - (367607 / 1000000) ∧ n₂ - (367607 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h2l.le, by linarith⟩
      rw [hn1, hn2]
      generalize (n₁ - (345032 / 1000000)) = d1 at hd1 ⊢
      generalize (n₂ - (367607 / 1000000)) = d2 at hd2 ⊢
      ring_nf; refine quad_box_enclosure hd1 hd2 ?_ ?_ <;> norm_num)

/-- Table 1 (`\label{table:1}`, line 567), row 5 (`c = 0.5`):
`(β₁, β₂, y₁) = (0.81, 0.69, 0.1)` yields `(V, U, σ_u) ≈ (11.5167, 15.0655, 7.0976)`. -/
theorem table1_row5_c05 :
    let α := twoBracketConvexAlpha uniformTenDensity (81 / 100) (69 / 100) (1 / 10)
    let U := expectedUtility uniformTenDensity
      (twoBracketTax α (81 / 100) (69 / 100) (1 / 10))
      (twoBracketEffort (81 / 100) (69 / 100) (1 / 10))
    let σ := Real.sqrt (ProbabilityTheory.variance
      (twoBracketUtilityMax α (81 / 100) (69 / 100) (1 / 10))
      (linearDensityMeasure uniformTenDensity))
    let V := U - (5 / 10) * σ
    (115162 / 10000 < V ∧ V < 115163 / 10000) ∧
      (1506504 / 100000 < U ∧ U < 1506508 / 100000) ∧
      (709760 / 100000 < σ ∧ σ < 709761 / 100000) ∧
      (|V - 115167 / 10000| < 6 / 10000 ∧
        |U - 150655 / 10000| < 5 / 10000 ∧ |σ - 70976 / 10000| < 1 / 10000) := by
  intro α U σ _
  exact uniformTen_table1_row_cert (5 / 10) (81 / 100) (69 / 100) (1 / 10) U σ
    (351364 / 1000000) (351365 / 1000000) (380693 / 1000000) (380694 / 1000000)
    (1506504 / 100000) (1506508 / 100000) (709760 / 100000) (709761 / 100000)
    (115162 / 10000) (115163 / 10000) (115167 / 10000) (150655 / 10000) (70976 / 10000)
    (6 / 10000) (5 / 10000) (1 / 10000) rfl rfl (by norm_num) (by norm_num)
    (fun _ _ _ _ _ _ ↦ by ring_nf; constructor <;> linarith)
    (by
      intro n₁ n₂ h1l h1h h2l h2h; dsimp only
      have hn1 : n₁ = (351364 / 1000000) + (n₁ - (351364 / 1000000)) :=
        (add_sub_cancel (351364 / 1000000) n₁).symm
      have hn2 : n₂ = (380693 / 1000000) + (n₂ - (380693 / 1000000)) :=
        (add_sub_cancel (380693 / 1000000) n₂).symm
      have hd1 : 0 ≤ n₁ - (351364 / 1000000) ∧ n₁ - (351364 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h1l.le, by linarith⟩
      have hd2 : 0 ≤ n₂ - (380693 / 1000000) ∧ n₂ - (380693 / 1000000) ≤ 1 / 1000000 :=
        ⟨sub_nonneg.mpr h2l.le, by linarith⟩
      rw [hn1, hn2]
      generalize (n₁ - (351364 / 1000000)) = d1 at hd1 ⊢
      generalize (n₂ - (380693 / 1000000)) = d2 at hd2 ⊢
      ring_nf; refine quad_box_enclosure hd1 hd2 ?_ ?_ <;> norm_num)

/-- Progressivity of all five Table 1 optimal tax schedules (line 574): in every row,
`0 < β₂ < β₁ < 1`, so the marginal tax rate `1 - β₁` below `y₁` is strictly smaller than the
marginal tax rate `1 - β₂` above `y₁`, and `twoBracketTax α β₁ β₂ y₁` is convex. -/
theorem table1_progressive :
    ∀ p ∈ ([(95 / 100, 92 / 100, 1 / 10), (91 / 100, 85 / 100, 1 / 10),
        (87 / 100, 79 / 100, 1 / 10), (84 / 100, 74 / 100, 1 / 10),
        (81 / 100, 69 / 100, 1 / 10)] : List (ℝ × ℝ × ℝ)),
      0 < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧
        0 < 1 - p.1 ∧ 1 - p.1 < 1 - p.2.1 ∧ 1 - p.2.1 < 1 ∧
        ∀ α : ℝ, ConvexOn ℝ univ (twoBracketTax α p.1 p.2.1 p.2.2) := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun α ↦ twoBracketTax_convex (by norm_num)⟩

/-- Strict two-criteria welfare improvement (`V = U - c * σ_u`) of every Table 1 schedule over the
no-tax linear schedule `(0, 1, 1, 0)` on `N ~ Uniform[0, 10]`. -/
theorem table1_strictly_improves_noTax :
    let U₀ := expectedUtility uniformTenDensity
      (twoBracketTax 0 1 1 0) (twoBracketEffort 1 1 0)
    let σ₀ := Real.sqrt (ProbabilityTheory.variance (twoBracketUtilityMax 0 1 1 0)
      (linearDensityMeasure uniformTenDensity))
    let evalV (c β₁ β₂ y₁ : ℝ) : ℝ :=
      let α := twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁
      expectedUtility uniformTenDensity (twoBracketTax α β₁ β₂ y₁) (twoBracketEffort β₁ β₂ y₁) -
        c * Real.sqrt (ProbabilityTheory.variance (twoBracketUtilityMax α β₁ β₂ y₁)
          (linearDensityMeasure uniformTenDensity))
    U₀ - (1 / 10) * σ₀ < evalV (1 / 10) (95 / 100) (92 / 100) (1 / 10) ∧
      U₀ - (2 / 10) * σ₀ < evalV (2 / 10) (91 / 100) (85 / 100) (1 / 10) ∧
      U₀ - (3 / 10) * σ₀ < evalV (3 / 10) (87 / 100) (79 / 100) (1 / 10) ∧
      U₀ - (4 / 10) * σ₀ < evalV (4 / 10) (84 / 100) (74 / 100) (1 / 10) ∧
      U₀ - (5 / 10) * σ₀ < evalV (5 / 10) (81 / 100) (69 / 100) (1 / 10) := by
  intro U₀ σ₀ evalV
  obtain ⟨hU₀, _, hσ₀⟩ := uniformTen_noTax_benchmark
  have hsq5 : Real.sqrt 5 < 2237 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hσ₀_gt : 1490 / 100 < σ₀ := by
    dsimp only [σ₀]; rw [hσ₀, lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]
    linarith [hsq5]
  have hV1 := table1_row1_c01.1.1; have hV2 := table1_row2_c02.1.1
  have hV3 := table1_row3_c03.1.1; have hV4 := table1_row4_c04.1.1
  have hV5 := table1_row5_c05.1.1
  dsimp only [U₀, evalV]; rw [hU₀]
  exact ⟨by linarith [hV1, hσ₀_gt], by linarith [hV2, hσ₀_gt], by linarith [hV3, hσ₀_gt],
    by linarith [hV4, hσ₀_gt], by linarith [hV5, hσ₀_gt]⟩

private lemma figure1_pareto_arith {u1 u2 u3 u4 u5 s1 s2 s3 s4 s5 : ℝ}
    (hu1 : 1656000 / 100000 < u1 ∧ u1 < 1656004 / 100000)
    (hu2 : 1629167 / 100000 < u2 ∧ u2 < 1629170 / 100000)
    (hu3 : 1593168 / 100000 < u3 ∧ u3 < 1593169 / 100000)
    (hu4 : 1554003 / 100000 < u4 ∧ u4 < 1554004 / 100000)
    (hu5 : 1506504 / 100000 < u5 ∧ u5 < 1506508 / 100000)
    (hs1 : 1261745 / 100000 < s1 ∧ s1 < 1261746 / 100000)
    (hs2 : 1077054 / 100000 < s2 ∧ s2 < 1077055 / 100000)
    (hs3 : 930374 / 100000 < s3 ∧ s3 < 930375 / 100000)
    (hs4 : 816340 / 100000 < s4 ∧ s4 < 816341 / 100000)
    (hs5 : 709760 / 100000 < s5 ∧ s5 < 709761 / 100000) :
    (s5 < s4 ∧ s4 < s3 ∧ s3 < s2 ∧ s2 < s1) ∧
      (u5 < u4 ∧ u4 < u3 ∧ u3 < u2 ∧ u2 < u1) ∧
      ((u1 - u2) / (s1 - s2) < (u2 - u3) / (s2 - s3) ∧
        (u2 - u3) / (s2 - s3) < (u3 - u4) / (s3 - s4) ∧
        (u3 - u4) / (s3 - s4) < (u4 - u5) / (s4 - s5)) := by
  have hs54 : s5 < s4 := by linarith [hs5.2, hs4.1]
  have hs43 : s4 < s3 := by linarith [hs4.2, hs3.1]
  have hs32 : s3 < s2 := by linarith [hs3.2, hs2.1]
  have hs21 : s2 < s1 := by linarith [hs2.2, hs1.1]
  refine ⟨⟨hs54, hs43, hs32, hs21⟩,
    ⟨by linarith [hu5.2, hu4.1], by linarith [hu4.2, hu3.1],
     by linarith [hu3.2, hu2.1], by linarith [hu2.2, hu1.1]⟩, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (sub_pos.mpr hs21) (sub_pos.mpr hs32)]
    nlinarith [hu1.1, hu1.2, hs1.1, hs1.2, hu2.1, hu2.2, hs2.1, hs2.2, hu3.1, hu3.2, hs3.1, hs3.2]
  · rw [div_lt_div_iff₀ (sub_pos.mpr hs32) (sub_pos.mpr hs43)]
    nlinarith [hu2.1, hu2.2, hs2.1, hs2.2, hu3.1, hu3.2, hs3.1, hs3.2, hu4.1, hu4.2, hs4.1, hs4.2]
  · rw [div_lt_div_iff₀ (sub_pos.mpr hs43) (sub_pos.mpr hs54)]
    nlinarith [hu3.1, hu3.2, hs3.1, hs3.2, hu4.1, hu4.2, hs4.1, hs4.2, hu5.1, hu5.2, hs5.1, hs5.2]

/-- Monotonicity and discrete concavity of the Pareto frontier curve $U(\sigma_u)$ (Figure 1,
`1.png`) across the five Table 1 points ordered from
`c = 0.5` to `c = 0.1`: both `σ_u` and `U` strictly increase as `c` decreases, and the discrete
frontier slopes `(U_{i+1} - U_i) / (σ_{i+1} - σ_i)` strictly decrease. -/
theorem figure1_pareto_monotone :
    let evalU (β₁ β₂ y₁ : ℝ) : ℝ :=
      expectedUtility uniformTenDensity
        (twoBracketTax (twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁) β₁ β₂ y₁)
        (twoBracketEffort β₁ β₂ y₁)
    let evalσ (β₁ β₂ y₁ : ℝ) : ℝ :=
      Real.sqrt (ProbabilityTheory.variance
        (twoBracketUtilityMax (twoBracketConvexAlpha uniformTenDensity β₁ β₂ y₁) β₁ β₂ y₁)
        (linearDensityMeasure uniformTenDensity))
    let U₁ := evalU (95 / 100) (92 / 100) (1 / 10)
    let U₂ := evalU (91 / 100) (85 / 100) (1 / 10)
    let U₃ := evalU (87 / 100) (79 / 100) (1 / 10)
    let U₄ := evalU (84 / 100) (74 / 100) (1 / 10)
    let U₅ := evalU (81 / 100) (69 / 100) (1 / 10)
    let σ₁ := evalσ (95 / 100) (92 / 100) (1 / 10)
    let σ₂ := evalσ (91 / 100) (85 / 100) (1 / 10)
    let σ₃ := evalσ (87 / 100) (79 / 100) (1 / 10)
    let σ₄ := evalσ (84 / 100) (74 / 100) (1 / 10)
    let σ₅ := evalσ (81 / 100) (69 / 100) (1 / 10)
    (σ₅ < σ₄ ∧ σ₄ < σ₃ ∧ σ₃ < σ₂ ∧ σ₂ < σ₁) ∧
      (U₅ < U₄ ∧ U₄ < U₃ ∧ U₃ < U₂ ∧ U₂ < U₁) ∧
      ((U₁ - U₂) / (σ₁ - σ₂) < (U₂ - U₃) / (σ₂ - σ₃) ∧
        (U₂ - U₃) / (σ₂ - σ₃) < (U₃ - U₄) / (σ₃ - σ₄) ∧
        (U₃ - U₄) / (σ₃ - σ₄) < (U₄ - U₅) / (σ₄ - σ₅)) :=
  figure1_pareto_arith table1_row1_c01.2.1 table1_row2_c02.2.1 table1_row3_c03.2.1
    table1_row4_c04.2.1 table1_row5_c05.2.1 table1_row1_c01.2.2.1 table1_row2_c02.2.2.1
    table1_row3_c03.2.2.1 table1_row4_c04.2.2.1 table1_row5_c05.2.2.1

end Papers.arxiv_2408_14476
