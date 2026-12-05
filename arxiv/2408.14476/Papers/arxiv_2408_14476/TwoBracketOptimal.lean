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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Order.OrderClosed

/-!
# Piecewise-Linear Two-Bracket Tax Schedules and Agent Best Response

Formalization of the definitions, structural properties, and individual effort optimization
(`Lemma 2.1`) from Section 2 (`\label{secstand}`, "Piecewise-linear tax
in the standard setting", lines 152–310) of Vassili N. Kolokoltsov, Egor M. Dranov, and
Denis E. Piskun, *A new approach to the theory of optimal income tax*, `arXiv:2408.14476v1`,
under standard Lean axioms.

## Main declarations

* `twoBracketTax`, `linearTax`, `afterTaxIncome`, `quasilinearUtility`, `agentUtility`,
  `branchUtility₁`, `branchUtility₂`, `kinkSkill₁`, `kinkSkill₂`, `kinkSkill₃`,
  `twoBracketEffort`, `twoBracketUtilityMax`, `twoBracketTaxMax`, `expectedUtility`,
  `expectedTax`, `twoBracketConcaveAlpha`, `twoBracketConvexAlpha`,
  `twoBracketConcaveUtility`, `twoBracketConvexUtility`: two-bracket piecewise-linear tax
  schedules, agent utility, optimal effort, and aggregate welfare/revenue integrals.
* `continuous_twoBracketTax`, `monotone_twoBracketTax`, `afterTaxIncome_twoBracketTax_convex`,
  `afterTaxIncome_twoBracketTax_concave`, `twoBracketTax_concave`, `twoBracketTax_convex`,
  `agentUtility_twoBracketTax_eq_max`, `agentUtility_twoBracketTax_eq_min`: continuity,
  monotonicity, convexity/concavity, and min/max branch representations.
* `isMaxOn_branchUtility₁`, `isMaxOn_branchUtility₂`, `isMaxOn_twoBracketEffort_univ`,
  `isMaxOn_twoBracketEffort_Ici`, `lemmaonekink_concave`, `lemmaonekink_convex`,
  `eq_twoBracketEffort_of_isMaxOn_convex`, `eq_twoBracketEffort_of_isMaxOn_concave`:
  agent best-response analysis and uniqueness away from the concave jump.
* `kinkSkill₁_def`, `kinkSkill₂_def`, `kinkSkill₃_def`, `kinkSkill₃_sq`, `kinkSkill₃_lt_iff`,
  `lt_kinkSkill₁_iff`, `kinkSkill₁_le_iff`, `le_kinkSkill₂_iff`, `kinkSkill₁_le_kinkSkill₂`,
  `twoBracketEffort_def`: threshold and optimal-effort unfolding API for downstream welfare and
  mean-variance modules.

## Source correspondence

From `kolvegaarx24.tex`, Section 2:

* `\eqref{eqtaxonekink}`, `\eqref{eqtaxlin}`: `twoBracketTax`, `linearTax`,
  `twoBracketTax_eq_linearTax`.
* `\eqref{eqtotu}`, `\eqref{eqtaxdist}`: `expectedUtility`, `expectedTax`.
* `\label{lemmaonekink}`: `isMaxOn_branchUtility₁`, `isMaxOn_branchUtility₂`,
  `isMaxOn_twoBracketEffort_univ`, `lemmaonekink_concave`, `lemmaonekink_convex`.

## Formalization Notes

* Line 335 (`\eqref{eqaltwo2}`, `arXiv:2408.14476v1`): prints
  `(1 - \beta_1) y_1 \int_{\beta_1}^{\beta_2} f(n)\,dn` in the middle term of the convex-tax
  budget-balance formula. By `\label{lemmaonekink}`(ii) (lines 300–309), the pooled income regime
  $t_{\max}(n) = -\alpha + (1 - \beta_1) y_1$ occurs for $n \in [n_1, n_2]$, so the integration
  limits are $n_1 = \sqrt{y_1 / \beta_1}$ and $n_2 = \sqrt{y_1 / \beta_2}$, not $\beta_1$ and
  $\beta_2$. Defined with the repaired limits in `twoBracketConvexAlpha`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14476

open MeasureTheory Set Filter Topology

/-! ### Tax, Consumption, Utility, and Effort Definitions -/

/-- Two-bracket piecewise-linear tax schedule with lump-sum subsidy `α`, retention rates
`β₁` below `y₁` and `β₂` above `y₁`, and kink income `y₁`. -/
noncomputable def twoBracketTax (α β₁ β₂ y₁ y : ℝ) : ℝ :=
  if y < y₁ then -α + (1 - β₁) * y
  else -α + (1 - β₁) * y₁ + (1 - β₂) * (y - y₁)

/-- Linear tax schedule with lump-sum subsidy `α` and retention rate `β`. -/
def linearTax (α β y : ℝ) : ℝ := -α + (1 - β) * y

/-- After-tax consumption `y - t y` under tax schedule `t`. -/
def afterTaxIncome (t : ℝ → ℝ) (y : ℝ) : ℝ := y - t y

/-- Quasilinear agent utility `c - l ^ 2 / 2` in consumption `c` and effort `l`. -/
noncomputable def quasilinearUtility (c l : ℝ) : ℝ := c - l ^ 2 / 2

/-- Agent utility `u(nl - t(nl), l)` at skill `n` and effort `l` under tax schedule `t`. -/
noncomputable def agentUtility (t : ℝ → ℝ) (n l : ℝ) : ℝ :=
  quasilinearUtility (afterTaxIncome t (n * l)) l

/-- Lower-bracket utility branch `α + β₁ * n * l - l ^ 2 / 2`. -/
noncomputable def branchUtility₁ (α β₁ n l : ℝ) : ℝ := α + β₁ * n * l - l ^ 2 / 2

/-- Upper-bracket utility branch `α + (β₁ - β₂) * y₁ + β₂ * n * l - l ^ 2 / 2`. -/
noncomputable def branchUtility₂ (α β₁ β₂ y₁ n l : ℝ) : ℝ :=
  α + (β₁ - β₂) * y₁ + β₂ * n * l - l ^ 2 / 2

/-- Lower kink skill threshold $\sqrt{y_1 / \beta_1}$. -/
noncomputable def kinkSkill₁ (β₁ y₁ : ℝ) : ℝ := Real.sqrt (y₁ / β₁)

/-- Upper kink skill threshold $\sqrt{y_1 / \beta_2}$. -/
noncomputable def kinkSkill₂ (β₂ y₁ : ℝ) : ℝ := Real.sqrt (y₁ / β₂)

/-- Indifference jump skill threshold $\sqrt{2 y_1 / (\beta_1 + \beta_2)}$ in the concave-tax
regime. -/
noncomputable def kinkSkill₃ (β₁ β₂ y₁ : ℝ) : ℝ := Real.sqrt (2 * y₁ / (β₁ + β₂))

/-- Optimal agent effort `l_max(n)` under a two-bracket tax schedule with parameters
`(β₁, β₂, y₁)`. -/
noncomputable def twoBracketEffort (β₁ β₂ y₁ n : ℝ) : ℝ :=
  if β₁ ≤ β₂ then
    if (β₁ + β₂) / 2 * n ^ 2 ≤ y₁ then β₁ * n else β₂ * n
  else
    if β₁ * n ^ 2 < y₁ then β₁ * n
    else if β₂ * n ^ 2 < y₁ then y₁ / n else β₂ * n

/-- Agent utility `u_max(n)` evaluated at `twoBracketEffort`. -/
noncomputable def twoBracketUtilityMax (α β₁ β₂ y₁ n : ℝ) : ℝ :=
  agentUtility (twoBracketTax α β₁ β₂ y₁) n (twoBracketEffort β₁ β₂ y₁ n)

/-- Tax payment `t_max(n)` evaluated at `twoBracketEffort`. -/
noncomputable def twoBracketTaxMax (α β₁ β₂ y₁ n : ℝ) : ℝ :=
  twoBracketTax α β₁ β₂ y₁ (n * twoBracketEffort β₁ β₂ y₁ n)

/-- Total expected utility `∫ n in Ioi 0, u(c(n l(n)), l(n)) f(n) dn`. -/
noncomputable def expectedUtility (f : ℝ → ℝ) (t l : ℝ → ℝ) : ℝ :=
  ∫ n in Ioi 0, agentUtility t n (l n) * f n

/-- Total expected tax revenue `∫ n in Ioi 0, t(n l(n)) f(n) dn`. -/
noncomputable def expectedTax (f : ℝ → ℝ) (t l : ℝ → ℝ) : ℝ :=
  ∫ n in Ioi 0, t (n * l n) * f n

/-- Balanced-budget subsidy `α` in the concave-tax regime `β₁ ≤ β₂`. -/
noncomputable def twoBracketConcaveAlpha (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
    ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n

/-- Balanced-budget subsidy `α` in the convex-tax regime `β₂ ≤ β₁`. -/
noncomputable def twoBracketConvexAlpha (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
    (1 - β₁) * y₁ * (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, f n) +
    ∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n

/-- Reduced expected utility `U` in the concave-tax regime `β₁ ≤ β₂` after substituting the
balanced-budget subsidy. -/
noncomputable def twoBracketConcaveUtility (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
    ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n

/-- Reduced expected utility `U` in the convex-tax regime `β₂ ≤ β₁` after substituting the
balanced-budget subsidy. -/
noncomputable def twoBracketConvexUtility (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
    (∫ n in Ioi (kinkSkill₂ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n) +
    ∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n

/-! ### Unfolding and Algebraic Lemmas -/

theorem twoBracketTax_def (α β₁ β₂ y₁ y : ℝ) :
    twoBracketTax α β₁ β₂ y₁ y = if y < y₁ then -α + (1 - β₁) * y
      else -α + (1 - β₁) * y₁ + (1 - β₂) * (y - y₁) := rfl

theorem linearTax_def (α β y : ℝ) : linearTax α β y = -α + (1 - β) * y := rfl

@[simp, grind =]
theorem afterTaxIncome_apply (t : ℝ → ℝ) (y : ℝ) : afterTaxIncome t y = y - t y := rfl

@[simp, grind =]
theorem quasilinearUtility_apply (c l : ℝ) : quasilinearUtility c l = c - l ^ 2 / 2 := rfl

@[simp, grind =]
theorem agentUtility_apply (t : ℝ → ℝ) (n l : ℝ) :
    agentUtility t n l = afterTaxIncome t (n * l) - l ^ 2 / 2 := rfl

@[simp, grind =]
theorem branchUtility₁_apply (α β₁ n l : ℝ) :
    branchUtility₁ α β₁ n l = α + β₁ * n * l - l ^ 2 / 2 := rfl

@[simp, grind =]
theorem branchUtility₂_apply (α β₁ β₂ y₁ n l : ℝ) :
    branchUtility₂ α β₁ β₂ y₁ n l = α + (β₁ - β₂) * y₁ + β₂ * n * l - l ^ 2 / 2 := rfl

theorem kinkSkill₁_def (β₁ y₁ : ℝ) : kinkSkill₁ β₁ y₁ = Real.sqrt (y₁ / β₁) := rfl
theorem kinkSkill₂_def (β₂ y₁ : ℝ) : kinkSkill₂ β₂ y₁ = Real.sqrt (y₁ / β₂) := rfl
theorem kinkSkill₃_def (β₁ β₂ y₁ : ℝ) :
    kinkSkill₃ β₁ β₂ y₁ = Real.sqrt (2 * y₁ / (β₁ + β₂)) := rfl

theorem twoBracketEffort_def (β₁ β₂ y₁ n : ℝ) :
    twoBracketEffort β₁ β₂ y₁ n =
      if β₁ ≤ β₂ then
        if (β₁ + β₂) / 2 * n ^ 2 ≤ y₁ then β₁ * n else β₂ * n
      else
        if β₁ * n ^ 2 < y₁ then β₁ * n
        else if β₂ * n ^ 2 < y₁ then y₁ / n else β₂ * n := rfl

theorem twoBracketUtilityMax_def (α β₁ β₂ y₁ n : ℝ) :
    twoBracketUtilityMax α β₁ β₂ y₁ n =
      agentUtility (twoBracketTax α β₁ β₂ y₁) n (twoBracketEffort β₁ β₂ y₁ n) := rfl

theorem twoBracketTaxMax_def (α β₁ β₂ y₁ n : ℝ) :
    twoBracketTaxMax α β₁ β₂ y₁ n =
      twoBracketTax α β₁ β₂ y₁ (n * twoBracketEffort β₁ β₂ y₁ n) := rfl

theorem expectedUtility_def (f : ℝ → ℝ) (t l : ℝ → ℝ) :
    expectedUtility f t l = ∫ n in Ioi 0, agentUtility t n (l n) * f n := rfl

theorem expectedTax_def (f : ℝ → ℝ) (t l : ℝ → ℝ) :
    expectedTax f t l = ∫ n in Ioi 0, t (n * l n) * f n := rfl

theorem twoBracketConcaveAlpha_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConcaveAlpha f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n := rfl

theorem twoBracketConvexAlpha_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConvexAlpha f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
        (1 - β₁) * y₁ * (∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, f n) +
        ∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n := rfl

theorem twoBracketConcaveUtility_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConcaveUtility f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n := rfl

theorem twoBracketConvexUtility_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConvexUtility f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
        (∫ n in Ioi (kinkSkill₂ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n) +
        ∫ n in kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁, (y₁ - y₁ ^ 2 / (2 * n ^ 2)) * f n := rfl

theorem twoBracketTax_lt {α β₁ β₂ y₁ y : ℝ} (hy : y < y₁) :
    twoBracketTax α β₁ β₂ y₁ y = -α + (1 - β₁) * y := by simp [twoBracketTax, hy]

theorem twoBracketTax_ge {α β₁ β₂ y₁ y : ℝ} (hy : y₁ ≤ y) :
    twoBracketTax α β₁ β₂ y₁ y = -α + (1 - β₁) * y₁ + (1 - β₂) * (y - y₁) := by
  simp [twoBracketTax, not_lt_of_ge hy]

theorem twoBracketTax_le {α β₁ β₂ y₁ y : ℝ} (hy : y ≤ y₁) :
    twoBracketTax α β₁ β₂ y₁ y = -α + (1 - β₁) * y := by
  rcases lt_or_eq_of_le hy with h | rfl
  · exact twoBracketTax_lt h
  · simp [twoBracketTax]

@[simp, grind =]
theorem twoBracketTax_at_kink (α β₁ β₂ y₁ : ℝ) :
    twoBracketTax α β₁ β₂ y₁ y₁ = -α + (1 - β₁) * y₁ := twoBracketTax_le le_rfl

@[simp, grind =]
theorem twoBracketTax_eq_linearTax (α β y₁ y : ℝ) :
    twoBracketTax α β β y₁ y = linearTax α β y := by
  rw [twoBracketTax_def, linearTax_def]; split_ifs <;> ring

private theorem twoBracketTax_eq_if_le (α β₁ β₂ y₁ y : ℝ) :
    twoBracketTax α β₁ β₂ y₁ y = if y ≤ y₁ then -α + (1 - β₁) * y
      else -α + (1 - β₁) * y₁ + (1 - β₂) * (y - y₁) := by
  by_cases hy : y ≤ y₁
  · simp [hy, twoBracketTax_le hy]
  · simp [hy, twoBracketTax_ge (le_of_not_ge hy)]

theorem continuous_twoBracketTax (α β₁ β₂ y₁ : ℝ) : Continuous (twoBracketTax α β₁ β₂ y₁) := by
  rw [show twoBracketTax α β₁ β₂ y₁ = fun y ↦
      if y ≤ y₁ then -α + (1 - β₁) * y else -α + (1 - β₁) * y₁ + (1 - β₂) * (y - y₁) from
    funext (twoBracketTax_eq_if_le α β₁ β₂ y₁)]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun _ hy ↦ by subst hy; ring

theorem monotone_twoBracketTax {α β₁ β₂ y₁ : ℝ} (hβ₁ : β₁ ≤ 1) (hβ₂ : β₂ ≤ 1) :
    Monotone (twoBracketTax α β₁ β₂ y₁) := by
  intro y z hyz
  have h1 : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁
  have h2 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂
  by_cases hy : y ≤ y₁ <;> by_cases hz : z ≤ y₁
  · rw [twoBracketTax_le hy, twoBracketTax_le hz]; nlinarith
  · rw [twoBracketTax_le hy, twoBracketTax_ge (lt_of_not_ge hz).le]; nlinarith
  · exact absurd (hyz.trans hz) hy
  · rw [twoBracketTax_ge (lt_of_not_ge hy).le, twoBracketTax_ge (lt_of_not_ge hz).le]; nlinarith

theorem afterTaxIncome_twoBracketTax_lt {α β₁ β₂ y₁ y : ℝ} (hy : y < y₁) :
    afterTaxIncome (twoBracketTax α β₁ β₂ y₁) y = α + β₁ * y := by
  rw [afterTaxIncome_apply, twoBracketTax_lt hy]; ring

theorem afterTaxIncome_twoBracketTax_le {α β₁ β₂ y₁ y : ℝ} (hy : y ≤ y₁) :
    afterTaxIncome (twoBracketTax α β₁ β₂ y₁) y = α + β₁ * y := by
  rw [afterTaxIncome_apply, twoBracketTax_le hy]; ring

theorem afterTaxIncome_twoBracketTax_ge {α β₁ β₂ y₁ y : ℝ} (hy : y₁ ≤ y) :
    afterTaxIncome (twoBracketTax α β₁ β₂ y₁) y = α + (β₁ - β₂) * y₁ + β₂ * y := by
  rw [afterTaxIncome_apply, twoBracketTax_ge hy]; ring

theorem afterTaxIncome_twoBracketTax_eq_max {α β₁ β₂ y₁ y : ℝ} (hβ : β₁ ≤ β₂) :
    afterTaxIncome (twoBracketTax α β₁ β₂ y₁) y =
      max (α + β₁ * y) (α + (β₁ - β₂) * y₁ + β₂ * y) := by
  by_cases hy : y ≤ y₁
  · rw [afterTaxIncome_twoBracketTax_le hy, max_eq_left]; nlinarith
  · rw [afterTaxIncome_twoBracketTax_ge (lt_of_not_ge hy).le, max_eq_right]; nlinarith

theorem afterTaxIncome_twoBracketTax_eq_min {α β₁ β₂ y₁ y : ℝ} (hβ : β₂ ≤ β₁) :
    afterTaxIncome (twoBracketTax α β₁ β₂ y₁) y =
      min (α + β₁ * y) (α + (β₁ - β₂) * y₁ + β₂ * y) := by
  by_cases hy : y ≤ y₁
  · rw [afterTaxIncome_twoBracketTax_le hy, min_eq_left]; nlinarith
  · rw [afterTaxIncome_twoBracketTax_ge (lt_of_not_ge hy).le, min_eq_right]; nlinarith

private theorem convexOn_affine (a b : ℝ) : ConvexOn ℝ univ (fun y : ℝ ↦ a + b * y) :=
  ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ le_of_eq (by
    simp only [smul_eq_mul]; linear_combination -a * hst)⟩

private theorem concaveOn_affine (a b : ℝ) : ConcaveOn ℝ univ (fun y : ℝ ↦ a + b * y) :=
  ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ le_of_eq (by
    simp only [smul_eq_mul]; linear_combination a * hst)⟩

theorem afterTaxIncome_twoBracketTax_convex {α β₁ β₂ y₁ : ℝ} (hβ : β₁ ≤ β₂) :
    ConvexOn ℝ univ (afterTaxIncome (twoBracketTax α β₁ β₂ y₁)) := by
  rw [show afterTaxIncome (twoBracketTax α β₁ β₂ y₁) =
      (fun y ↦ α + β₁ * y) ⊔ (fun y ↦ α + (β₁ - β₂) * y₁ + β₂ * y) from
    funext fun _ ↦ afterTaxIncome_twoBracketTax_eq_max hβ]
  exact (convexOn_affine α β₁).sup (convexOn_affine (α + (β₁ - β₂) * y₁) β₂)

theorem afterTaxIncome_twoBracketTax_concave {α β₁ β₂ y₁ : ℝ} (hβ : β₂ ≤ β₁) :
    ConcaveOn ℝ univ (afterTaxIncome (twoBracketTax α β₁ β₂ y₁)) := by
  rw [show afterTaxIncome (twoBracketTax α β₁ β₂ y₁) =
      (fun y ↦ α + β₁ * y) ⊓ (fun y ↦ α + (β₁ - β₂) * y₁ + β₂ * y) from
    funext fun _ ↦ afterTaxIncome_twoBracketTax_eq_min hβ]
  exact (concaveOn_affine α β₁).inf (concaveOn_affine (α + (β₁ - β₂) * y₁) β₂)

theorem twoBracketTax_concave {α β₁ β₂ y₁ : ℝ} (hβ : β₁ ≤ β₂) :
    ConcaveOn ℝ univ (twoBracketTax α β₁ β₂ y₁) := by
  rw [show twoBracketTax α β₁ β₂ y₁ =
      (fun y ↦ -α + (1 - β₁) * y) ⊓ (fun y ↦ -α + (β₂ - β₁) * y₁ + (1 - β₂) * y) by
    ext y; by_cases hy : y ≤ y₁
    · rw [twoBracketTax_le hy, Pi.inf_apply, min_eq_left (by nlinarith)]
    · have hy' : y₁ ≤ y := (lt_of_not_ge hy).le
      rw [twoBracketTax_ge hy', Pi.inf_apply, min_eq_right (by nlinarith)]; ring]
  exact (concaveOn_affine (-α) (1 - β₁)).inf (concaveOn_affine (-α + (β₂ - β₁) * y₁) (1 - β₂))

theorem twoBracketTax_convex {α β₁ β₂ y₁ : ℝ} (hβ : β₂ ≤ β₁) :
    ConvexOn ℝ univ (twoBracketTax α β₁ β₂ y₁) := by
  rw [show twoBracketTax α β₁ β₂ y₁ =
      (fun y ↦ -α + (1 - β₁) * y) ⊔ (fun y ↦ -α + (β₂ - β₁) * y₁ + (1 - β₂) * y) by
    ext y; by_cases hy : y ≤ y₁
    · rw [twoBracketTax_le hy, Pi.sup_apply, max_eq_left (by nlinarith)]
    · have hy' : y₁ ≤ y := (lt_of_not_ge hy).le
      rw [twoBracketTax_ge hy', Pi.sup_apply, max_eq_right (by nlinarith)]; ring]
  exact (convexOn_affine (-α) (1 - β₁)).sup (convexOn_affine (-α + (β₂ - β₁) * y₁) (1 - β₂))

theorem agentUtility_twoBracketTax_le {α β₁ β₂ y₁ n l : ℝ} (hl : n * l ≤ y₁) :
    agentUtility (twoBracketTax α β₁ β₂ y₁) n l = branchUtility₁ α β₁ n l := by
  rw [agentUtility_apply, afterTaxIncome_twoBracketTax_le hl, branchUtility₁_apply]; ring

theorem agentUtility_twoBracketTax_ge {α β₁ β₂ y₁ n l : ℝ} (hl : y₁ ≤ n * l) :
    agentUtility (twoBracketTax α β₁ β₂ y₁) n l = branchUtility₂ α β₁ β₂ y₁ n l := by
  rw [agentUtility_apply, afterTaxIncome_twoBracketTax_ge hl, branchUtility₂_apply]; ring

theorem agentUtility_twoBracketTax_eq_max {α β₁ β₂ y₁ n l : ℝ} (hβ : β₁ ≤ β₂) :
    agentUtility (twoBracketTax α β₁ β₂ y₁) n l =
      max (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₂ y₁ n l) := by
  rw [agentUtility_apply, afterTaxIncome_twoBracketTax_eq_max hβ,
    branchUtility₁_apply, branchUtility₂_apply]
  rcases le_total (α + β₁ * (n * l)) (α + (β₁ - β₂) * y₁ + β₂ * (n * l)) with h | h
  · rw [max_eq_right h, max_eq_right] <;> linarith
  · rw [max_eq_left h, max_eq_left] <;> linarith

theorem agentUtility_twoBracketTax_eq_min {α β₁ β₂ y₁ n l : ℝ} (hβ : β₂ ≤ β₁) :
    agentUtility (twoBracketTax α β₁ β₂ y₁) n l =
      min (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₂ y₁ n l) := by
  rw [agentUtility_apply, afterTaxIncome_twoBracketTax_eq_min hβ,
    branchUtility₁_apply, branchUtility₂_apply]
  rcases le_total (α + β₁ * (n * l)) (α + (β₁ - β₂) * y₁ + β₂ * (n * l)) with h | h
  · rw [min_eq_left h, min_eq_left] <;> linarith
  · rw [min_eq_right h, min_eq_right] <;> linarith

/-! ### Agent Effort Optimization -/

theorem isMaxOn_branchUtility₁ {α β₁ y₁ n : ℝ} (hn : 0 < n) :
    IsMaxOn (branchUtility₁ α β₁ n) {l | n * l ≤ y₁} (min (β₁ * n) (y₁ / n)) := by
  intro l hl
  dsimp only [mem_ofPred_eq]
  have hmem : l ≤ y₁ / n := (le_div_iff₀' hn).mpr hl
  simp only [branchUtility₁_apply]
  by_cases h : β₁ * n ≤ y₁ / n
  · rw [min_eq_left h]
    have hsq : 0 ≤ (l - β₁ * n) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hid : α + β₁ * n * (β₁ * n) - (β₁ * n) ^ 2 / 2 - (α + β₁ * n * l - l ^ 2 / 2) =
        (l - β₁ * n) ^ 2 / 2 := by ring
    linarith
  · have h' : y₁ / n < β₁ * n := lt_of_not_ge h
    rw [min_eq_right h'.le]
    have hsq : 0 ≤ (l - y₁ / n) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hprod : 0 ≤ (β₁ * n - y₁ / n) * (y₁ / n - l) :=
      mul_nonneg (sub_nonneg.mpr h'.le) (sub_nonneg.mpr hmem)
    have hid : α + β₁ * n * (y₁ / n) - (y₁ / n) ^ 2 / 2 - (α + β₁ * n * l - l ^ 2 / 2) =
        (l - y₁ / n) ^ 2 / 2 + (β₁ * n - y₁ / n) * (y₁ / n - l) := by ring
    linarith

theorem isMaxOn_branchUtility₂ {α β₁ β₂ y₁ n : ℝ} (hn : 0 < n) :
    IsMaxOn (branchUtility₂ α β₁ β₂ y₁ n) {l | y₁ ≤ n * l} (max (β₂ * n) (y₁ / n)) := by
  intro l hl
  dsimp only [mem_ofPred_eq]
  have hmem : y₁ / n ≤ l := (div_le_iff₀' hn).mpr hl
  simp only [branchUtility₂_apply]
  by_cases h : y₁ / n ≤ β₂ * n
  · rw [max_eq_left h]
    have hsq : 0 ≤ (l - β₂ * n) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hid : α + (β₁ - β₂) * y₁ + β₂ * n * (β₂ * n) - (β₂ * n) ^ 2 / 2 -
        (α + (β₁ - β₂) * y₁ + β₂ * n * l - l ^ 2 / 2) = (l - β₂ * n) ^ 2 / 2 := by ring
    linarith
  · have h' : β₂ * n < y₁ / n := lt_of_not_ge h
    rw [max_eq_right h'.le]
    have hsq : 0 ≤ (l - y₁ / n) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hprod : 0 ≤ (y₁ / n - β₂ * n) * (l - y₁ / n) :=
      mul_nonneg (sub_nonneg.mpr h'.le) (sub_nonneg.mpr hmem)
    have hid : α + (β₁ - β₂) * y₁ + β₂ * n * (y₁ / n) - (y₁ / n) ^ 2 / 2 -
        (α + (β₁ - β₂) * y₁ + β₂ * n * l - l ^ 2 / 2) =
        (l - y₁ / n) ^ 2 / 2 + (y₁ / n - β₂ * n) * (l - y₁ / n) := by ring
    linarith

theorem twoBracketEffort_nonneg {β₁ β₂ y₁ n : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n) : 0 ≤ twoBracketEffort β₁ β₂ y₁ n := by
  unfold twoBracketEffort; split_ifs <;> positivity

private lemma branchUtility₁_le_max (α β₁ n l : ℝ) :
    branchUtility₁ α β₁ n l ≤ α + β₁ ^ 2 * n ^ 2 / 2 := by
  simp only [branchUtility₁_apply]; nlinarith [sq_nonneg (l - β₁ * n)]

private lemma branchUtility₂_le_max (α β₁ β₂ y₁ n l : ℝ) :
    branchUtility₂ α β₁ β₂ y₁ n l ≤ α + (β₁ - β₂) * y₁ + β₂ ^ 2 * n ^ 2 / 2 := by
  simp only [branchUtility₂_apply]; nlinarith [sq_nonneg (l - β₂ * n)]

private lemma agentUtility_twoBracketEffort_gap_convex {α β₁ β₂ y₁ n l : ℝ}
    (hβ : β₂ ≤ β₁) (hn : 0 ≤ n) :
    (l - twoBracketEffort β₁ β₂ y₁ n) ^ 2 / 2 ≤
      agentUtility (twoBracketTax α β₁ β₂ y₁) n (twoBracketEffort β₁ β₂ y₁ n) -
        agentUtility (twoBracketTax α β₁ β₂ y₁) n l := by
  unfold twoBracketEffort; split_ifs with h1 hle hlt1 hlt2
  · have : β₁ = β₂ := le_antisymm h1 hβ; subst this
    have hnl : n * (β₁ * n) ≤ y₁ := by nlinarith [show n * (β₁ * n) = β₁ * n ^ 2 by ring]
    rw [agentUtility_twoBracketTax_le hnl, agentUtility_twoBracketTax_eq_min hβ]
    have hle' := min_le_left (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₁ y₁ n l)
    simp only [branchUtility₁_apply] at hle' ⊢
    nlinarith [sq_nonneg (l - β₁ * n)]
  · have : β₁ = β₂ := le_antisymm h1 hβ; subst this
    have hnl : y₁ ≤ n * (β₁ * n) := by nlinarith [show n * (β₁ * n) = β₁ * n ^ 2 by ring]
    rw [agentUtility_twoBracketTax_ge hnl, agentUtility_twoBracketTax_eq_min hβ]
    have hle' := min_le_right (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₁ y₁ n l)
    simp only [branchUtility₂_apply] at hle' ⊢
    nlinarith [sq_nonneg (l - β₁ * n)]
  · have hnl : n * (β₁ * n) ≤ y₁ := by nlinarith [show n * (β₁ * n) = β₁ * n ^ 2 by ring]
    rw [agentUtility_twoBracketTax_le hnl, agentUtility_twoBracketTax_eq_min hβ]
    have hle' := min_le_left (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₂ y₁ n l)
    simp only [branchUtility₁_apply] at hle' ⊢
    nlinarith [sq_nonneg (l - β₁ * n)]
  · have hy_le : y₁ ≤ β₁ * n ^ 2 := le_of_not_gt hlt1
    have hn_pos : 0 < n := by
      by_contra hn0; have : n = 0 := le_antisymm (le_of_not_gt hn0) hn
      subst this; simp at hlt2; linarith
    have hnl : n * (y₁ / n) = y₁ := mul_div_cancel₀ y₁ hn_pos.ne'
    have hstar : agentUtility (twoBracketTax α β₁ β₂ y₁) n (y₁ / n) =
        α + β₁ * y₁ - (y₁ / n) ^ 2 / 2 := by
      rw [agentUtility_twoBracketTax_le hnl.le, branchUtility₁_apply,
        show β₁ * n * (y₁ / n) = β₁ * (n * (y₁ / n)) by ring, hnl]
    rw [hstar, agentUtility_twoBracketTax_eq_min hβ]
    by_cases hl : l ≤ y₁ / n
    · have hle' := min_le_left (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₂ y₁ n l)
      simp only [branchUtility₁_apply] at hle' ⊢
      have hslope : 0 ≤ β₁ * n - y₁ / n := sub_nonneg.mpr ((div_le_iff₀ hn_pos).mpr (by nlinarith))
      have hid : α + β₁ * y₁ - (y₁ / n) ^ 2 / 2 - (α + β₁ * n * l - l ^ 2 / 2) =
          (l - y₁ / n) ^ 2 / 2 + (β₁ * n - y₁ / n) * (y₁ / n - l) := by
        field_simp [hn_pos.ne']; ring
      nlinarith [sq_nonneg (l - y₁ / n), mul_nonneg hslope (sub_nonneg.mpr hl)]
    · have hle' := min_le_right (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₂ y₁ n l)
      simp only [branchUtility₂_apply] at hle' ⊢
      have hslope : 0 ≤ y₁ / n - β₂ * n := sub_nonneg.mpr ((le_div_iff₀ hn_pos).mpr (by nlinarith))
      have hid : α + β₁ * y₁ - (y₁ / n) ^ 2 / 2 -
          (α + (β₁ - β₂) * y₁ + β₂ * n * l - l ^ 2 / 2) =
          (l - y₁ / n) ^ 2 / 2 + (y₁ / n - β₂ * n) * (l - y₁ / n) := by
        field_simp [hn_pos.ne']; ring
      nlinarith [sq_nonneg (l - y₁ / n), mul_nonneg hslope (sub_nonneg.mpr (lt_of_not_ge hl).le)]
  · have hy_le : y₁ ≤ β₂ * n ^ 2 := le_of_not_gt hlt2
    have hnl : y₁ ≤ n * (β₂ * n) := by nlinarith [show n * (β₂ * n) = β₂ * n ^ 2 by ring]
    rw [agentUtility_twoBracketTax_ge hnl, agentUtility_twoBracketTax_eq_min hβ]
    have hle' := min_le_right (branchUtility₁ α β₁ n l) (branchUtility₂ α β₁ β₂ y₁ n l)
    simp only [branchUtility₂_apply] at hle' ⊢
    nlinarith [sq_nonneg (l - β₂ * n)]

theorem isMaxOn_twoBracketEffort_univ {α β₁ β₂ y₁ n : ℝ} :
    0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ y₁ → 0 ≤ n →
    IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ (twoBracketEffort β₁ β₂ y₁ n) := by
  intro _ _ _ hn l _; dsimp only [mem_ofPred_eq]
  rcases le_or_gt β₁ β₂ with hβ | hβ
  · simp only [twoBracketEffort, hβ, ↓reduceIte]; split_ifs with hle
    · have hnl : n * (β₁ * n) ≤ y₁ := by
        nlinarith [sq_nonneg n, show n * (β₁ * n) = β₁ * n ^ 2 by ring]
      have hval : branchUtility₁ α β₁ n (β₁ * n) = α + β₁ ^ 2 * n ^ 2 / 2 := by
        simp only [branchUtility₁_apply]; ring
      rw [agentUtility_twoBracketTax_le hnl, agentUtility_twoBracketTax_eq_max hβ, hval]
      refine max_le (branchUtility₁_le_max α β₁ n l)
        ((branchUtility₂_le_max α β₁ β₂ y₁ n l).trans ?_)
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ) (sub_nonpos.mpr hle)]
    · have hlt : y₁ < (β₁ + β₂) / 2 * n ^ 2 := lt_of_not_ge hle
      have hnl : y₁ ≤ n * (β₂ * n) := by
        nlinarith [sq_nonneg n, show n * (β₂ * n) = β₂ * n ^ 2 by ring]
      have hval : branchUtility₂ α β₁ β₂ y₁ n (β₂ * n) =
          α + (β₁ - β₂) * y₁ + β₂ ^ 2 * n ^ 2 / 2 := by
        simp only [branchUtility₂_apply]; ring
      rw [agentUtility_twoBracketTax_ge hnl, agentUtility_twoBracketTax_eq_max hβ, hval]
      refine max_le ((branchUtility₁_le_max α β₁ n l).trans ?_)
        (branchUtility₂_le_max α β₁ β₂ y₁ n l)
      linarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hlt.le)]
  · linarith [sq_nonneg (l - twoBracketEffort β₁ β₂ y₁ n),
      agentUtility_twoBracketEffort_gap_convex (α := α) (y₁ := y₁) (l := l) hβ.le hn]

theorem isMaxOn_twoBracketEffort_Ici {α β₁ β₂ y₁ n : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n) :
    IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) (Ici 0) (twoBracketEffort β₁ β₂ y₁ n) :=
  fun _ _ ↦ isMaxOn_twoBracketEffort_univ hβ₁ hβ₂ hy₁ hn (mem_univ _)

/-! ### Case (i): Concave Tax (`\label{lemmaonekink}`(i)) -/

theorem twoBracketEffort_concave_of_le {β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hle : (β₁ + β₂) / 2 * n ^ 2 ≤ y₁) : twoBracketEffort β₁ β₂ y₁ n = β₁ * n := by
  simp [twoBracketEffort, hβ, hle]

theorem twoBracketUtilityMax_concave_of_le {α β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hle : (β₁ + β₂) / 2 * n ^ 2 ≤ y₁) :
    twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ ^ 2 * n ^ 2 / 2 := by
  have hnl : n * (β₁ * n) ≤ y₁ := by
    nlinarith [sq_nonneg n, show n * (β₁ * n) = β₁ * n ^ 2 by ring]
  rw [twoBracketUtilityMax_def, twoBracketEffort_concave_of_le hβ hle,
    agentUtility_twoBracketTax_le hnl, branchUtility₁_apply]; ring

theorem twoBracketTaxMax_concave_of_le {α β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hle : (β₁ + β₂) / 2 * n ^ 2 ≤ y₁) :
    twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * β₁ * n ^ 2 := by
  have hnl : n * (β₁ * n) ≤ y₁ := by
    nlinarith [sq_nonneg n, show n * (β₁ * n) = β₁ * n ^ 2 by ring]
  rw [twoBracketTaxMax_def, twoBracketEffort_concave_of_le hβ hle, twoBracketTax_le hnl]; ring

theorem twoBracketEffort_concave_of_lt {β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hlt : y₁ < (β₁ + β₂) / 2 * n ^ 2) : twoBracketEffort β₁ β₂ y₁ n = β₂ * n := by
  simp [twoBracketEffort, hβ, not_le_of_gt hlt]

theorem twoBracketUtilityMax_concave_of_lt {α β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hlt : y₁ < (β₁ + β₂) / 2 * n ^ 2) :
    twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) := by
  have hnl : y₁ ≤ n * (β₂ * n) := by
    nlinarith [sq_nonneg n, show n * (β₂ * n) = β₂ * n ^ 2 by ring]
  rw [twoBracketUtilityMax_def, twoBracketEffort_concave_of_lt hβ hlt,
    agentUtility_twoBracketTax_ge hnl, branchUtility₂_apply]; ring

theorem twoBracketTaxMax_concave_of_lt {α β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hlt : y₁ < (β₁ + β₂) / 2 * n ^ 2) :
    twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁ := by
  have hnl : y₁ ≤ n * (β₂ * n) := by
    nlinarith [sq_nonneg n, show n * (β₂ * n) = β₂ * n ^ 2 by ring]
  rw [twoBracketTaxMax_def, twoBracketEffort_concave_of_lt hβ hlt, twoBracketTax_ge hnl]; ring

theorem twoBracketUtilityMax_concave_of_ge {α β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hge : y₁ ≤ (β₁ + β₂) / 2 * n ^ 2) :
    twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) := by
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact twoBracketUtilityMax_concave_of_lt hβ hlt
  · rw [twoBracketUtilityMax_concave_of_le hβ heq.ge, heq]; ring

theorem isMaxOn_beta₂_mul_of_le {α β₁ β₂ y₁ n : ℝ} (hβ : β₁ ≤ β₂)
    (hge : y₁ ≤ (β₁ + β₂) / 2 * n ^ 2) :
    IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ (β₂ * n) := by
  intro l _; dsimp only [mem_ofPred_eq]
  have hnl : y₁ ≤ n * (β₂ * n) := by
    nlinarith [sq_nonneg n, show n * (β₂ * n) = β₂ * n ^ 2 by ring]
  have hval : branchUtility₂ α β₁ β₂ y₁ n (β₂ * n) =
      α + (β₁ - β₂) * y₁ + β₂ ^ 2 * n ^ 2 / 2 := by
    simp only [branchUtility₂_apply]; ring
  rw [agentUtility_twoBracketTax_ge hnl, agentUtility_twoBracketTax_eq_max hβ, hval]
  refine max_le ((branchUtility₁_le_max α β₁ n l).trans ?_) (branchUtility₂_le_max α β₁ β₂ y₁ n l)
  linarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hge)]

theorem kinkSkill₃_sq {β₁ β₂ y₁ : ℝ} (hy₁ : 0 ≤ y₁) (hsum : 0 < β₁ + β₂) :
    (kinkSkill₃ β₁ β₂ y₁) ^ 2 = 2 * y₁ / (β₁ + β₂) := by
  rw [kinkSkill₃_def, Real.sq_sqrt (div_nonneg (by linarith) hsum.le)]

theorem le_kinkSkill₃_iff {β₁ β₂ y₁ n : ℝ} (hy₁ : 0 ≤ y₁) (hsum : 0 < β₁ + β₂)
    (hn : 0 ≤ n) : n ≤ kinkSkill₃ β₁ β₂ y₁ ↔ (β₁ + β₂) / 2 * n ^ 2 ≤ y₁ := by
  rw [kinkSkill₃_def, Real.le_sqrt hn (div_nonneg (by linarith) hsum.le), le_div_iff₀ hsum]
  constructor <;> intro h <;> linarith

theorem kinkSkill₃_lt_iff {β₁ β₂ y₁ n : ℝ} (hy₁ : 0 ≤ y₁) (hsum : 0 < β₁ + β₂)
    (hn : 0 ≤ n) : kinkSkill₃ β₁ β₂ y₁ < n ↔ y₁ < (β₁ + β₂) / 2 * n ^ 2 := by
  rw [← not_le, ← not_le, le_kinkSkill₃_iff hy₁ hsum hn]

theorem kinkSkill₃_le_iff {β₁ β₂ y₁ n : ℝ} (hsum : 0 < β₁ + β₂) (hn : 0 ≤ n) :
    kinkSkill₃ β₁ β₂ y₁ ≤ n ↔ y₁ ≤ (β₁ + β₂) / 2 * n ^ 2 := by
  rw [kinkSkill₃_def, Real.sqrt_le_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [div_le_iff₀ hsum] at h; linarith,
    fun h ↦ ⟨hn, (div_le_iff₀ hsum).mpr (by linarith)⟩⟩

theorem lemmaonekink_concave_le {α β₁ β₂ y₁ n : ℝ}
    (hβ : β₁ ≤ β₂) (hsum : 0 < β₁ + β₂) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n)
    (hle : n ≤ kinkSkill₃ β₁ β₂ y₁) :
    twoBracketEffort β₁ β₂ y₁ n = β₁ * n ∧
      twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ ^ 2 * n ^ 2 / 2 ∧
      twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * β₁ * n ^ 2 :=
  let h := (le_kinkSkill₃_iff hy₁ hsum hn).mp hle
  ⟨twoBracketEffort_concave_of_le hβ h, twoBracketUtilityMax_concave_of_le hβ h,
    twoBracketTaxMax_concave_of_le hβ h⟩

theorem lemmaonekink_concave_gt {α β₁ β₂ y₁ n : ℝ}
    (hβ : β₁ ≤ β₂) (hsum : 0 < β₁ + β₂) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n)
    (hlt : kinkSkill₃ β₁ β₂ y₁ < n) :
    twoBracketEffort β₁ β₂ y₁ n = β₂ * n ∧
      twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) ∧
      twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁ :=
  let h := (kinkSkill₃_lt_iff hy₁ hsum hn).mp hlt
  ⟨twoBracketEffort_concave_of_lt hβ h, twoBracketUtilityMax_concave_of_lt hβ h,
    twoBracketTaxMax_concave_of_lt hβ h⟩

theorem lemmaonekink_concave_ge {α β₁ β₂ y₁ n : ℝ}
    (hβ : β₁ ≤ β₂) (hsum : 0 < β₁ + β₂) (hn : 0 ≤ n) (hge : kinkSkill₃ β₁ β₂ y₁ ≤ n) :
    IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ (β₂ * n) ∧
      twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) ∧
      twoBracketTax α β₁ β₂ y₁ (n * (β₂ * n)) = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁ := by
  have hge' := (kinkSkill₃_le_iff hsum hn).mp hge
  have hnl : y₁ ≤ n * (β₂ * n) := by nlinarith [sq_nonneg n, show n * (β₂ * n) = β₂ * n ^ 2 by ring]
  refine ⟨isMaxOn_beta₂_mul_of_le hβ hge', twoBracketUtilityMax_concave_of_ge hβ hge', ?_⟩
  rw [twoBracketTax_ge hnl]; ring

theorem lemmaonekink_concave {α β₁ β₂ y₁ n : ℝ}
    (hβ : β₁ ≤ β₂) (hsum : 0 < β₁ + β₂) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n) :
    (n ≤ kinkSkill₃ β₁ β₂ y₁ →
      twoBracketEffort β₁ β₂ y₁ n = β₁ * n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ ^ 2 * n ^ 2 / 2 ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * β₁ * n ^ 2) ∧
    (kinkSkill₃ β₁ β₂ y₁ < n →
      twoBracketEffort β₁ β₂ y₁ n = β₂ * n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) ∧
    (kinkSkill₃ β₁ β₂ y₁ ≤ n →
      IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ (β₂ * n) ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁)) :=
  ⟨lemmaonekink_concave_le hβ hsum hy₁ hn, lemmaonekink_concave_gt hβ hsum hy₁ hn,
    fun h ↦ ⟨(lemmaonekink_concave_ge hβ hsum hn h).1, (lemmaonekink_concave_ge hβ hsum hn h).2.1⟩⟩

/-! ### Case (ii): Convex Tax (`\label{lemmaonekink}`(ii)) -/

theorem twoBracketEffort_convex_of_lt {β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hlt : β₁ * n ^ 2 < y₁) : twoBracketEffort β₁ β₂ y₁ n = β₁ * n := by
  unfold twoBracketEffort; by_cases h1 : β₁ ≤ β₂
  · have : β₁ = β₂ := le_antisymm h1 hβ; subst this; simp
  · simp [h1, hlt]

theorem twoBracketUtilityMax_convex_of_lt {α β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hlt : β₁ * n ^ 2 < y₁) : twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ ^ 2 * n ^ 2 / 2 := by
  have hnl : n * (β₁ * n) ≤ y₁ := by nlinarith [show n * (β₁ * n) = β₁ * n ^ 2 by ring]
  rw [twoBracketUtilityMax_def, twoBracketEffort_convex_of_lt hβ hlt,
    agentUtility_twoBracketTax_le hnl, branchUtility₁_apply]; ring

theorem twoBracketTaxMax_convex_of_lt {α β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hlt : β₁ * n ^ 2 < y₁) : twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * β₁ * n ^ 2 := by
  have hnl : n * (β₁ * n) ≤ y₁ := by nlinarith [show n * (β₁ * n) = β₁ * n ^ 2 by ring]
  rw [twoBracketTaxMax_def, twoBracketEffort_convex_of_lt hβ hlt, twoBracketTax_le hnl]; ring

theorem twoBracketEffort_convex_of_mid {β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hle₁ : y₁ ≤ β₁ * n ^ 2) (hlt₂ : β₂ * n ^ 2 < y₁) :
    twoBracketEffort β₁ β₂ y₁ n = y₁ / n := by
  have hlt_b : β₂ < β₁ := lt_of_le_of_ne hβ (fun heq ↦ by subst heq; linarith)
  simp [twoBracketEffort, not_le_of_gt hlt_b, not_lt_of_ge hle₁, hlt₂]

theorem twoBracketUtilityMax_convex_of_mid {α β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁) :
    0 ≤ β₂ → 0 ≤ n → y₁ ≤ β₁ * n ^ 2 → β₂ * n ^ 2 < y₁ →
    twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) := by
  intro _ hn hle₁ hlt₂
  have hn_pos : 0 < n := by
    by_contra hn0; have : n = 0 := le_antisymm (le_of_not_gt hn0) hn; subst this; simp at hlt₂
    linarith
  have hnl : n * (y₁ / n) = y₁ := mul_div_cancel₀ y₁ hn_pos.ne'
  rw [twoBracketUtilityMax_def, twoBracketEffort_convex_of_mid hβ hle₁ hlt₂,
    agentUtility_twoBracketTax_le hnl.le, branchUtility₁_apply,
    show β₁ * n * (y₁ / n) = β₁ * (n * (y₁ / n)) by ring, hnl]
  field_simp [hn_pos.ne']

theorem twoBracketTaxMax_convex_of_mid {α β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁) :
    0 ≤ β₂ → 0 ≤ n → y₁ ≤ β₁ * n ^ 2 → β₂ * n ^ 2 < y₁ →
    twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * y₁ := by
  intro _ hn hle₁ hlt₂
  have hn_pos : 0 < n := by
    by_contra hn0; have : n = 0 := le_antisymm (le_of_not_gt hn0) hn; subst this; simp at hlt₂
    linarith
  rw [twoBracketTaxMax_def, twoBracketEffort_convex_of_mid hβ hle₁ hlt₂,
    mul_div_cancel₀ y₁ hn_pos.ne', twoBracketTax_at_kink]

theorem twoBracketEffort_convex_of_ge {β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hge : y₁ ≤ β₂ * n ^ 2) : twoBracketEffort β₁ β₂ y₁ n = β₂ * n := by
  unfold twoBracketEffort; by_cases h1 : β₁ ≤ β₂
  · have : β₁ = β₂ := le_antisymm h1 hβ; subst this; split_ifs <;> rfl
  · have hge1 : y₁ ≤ β₁ * n ^ 2 := hge.trans (by nlinarith [sq_nonneg n])
    simp [h1, not_lt_of_ge hge1, not_lt_of_ge hge]

theorem twoBracketUtilityMax_convex_of_ge {α β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hge : y₁ ≤ β₂ * n ^ 2) :
    twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) := by
  have hnl : y₁ ≤ n * (β₂ * n) := by nlinarith [show n * (β₂ * n) = β₂ * n ^ 2 by ring]
  rw [twoBracketUtilityMax_def, twoBracketEffort_convex_of_ge hβ hge,
    agentUtility_twoBracketTax_ge hnl, branchUtility₂_apply]; ring

theorem twoBracketTaxMax_convex_of_ge {α β₁ β₂ y₁ n : ℝ} (hβ : β₂ ≤ β₁)
    (hge : y₁ ≤ β₂ * n ^ 2) :
    twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁ := by
  have hnl : y₁ ≤ n * (β₂ * n) := by nlinarith [show n * (β₂ * n) = β₂ * n ^ 2 by ring]
  rw [twoBracketTaxMax_def, twoBracketEffort_convex_of_ge hβ hge, twoBracketTax_ge hnl]; ring

theorem lemmaonekink_convex_poly {α β₁ β₂ y₁ n : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ : β₂ ≤ β₁) (hn : 0 ≤ n) :
    (β₁ * n ^ 2 < y₁ →
      twoBracketEffort β₁ β₂ y₁ n = β₁ * n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ ^ 2 * n ^ 2 / 2 ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * β₁ * n ^ 2) ∧
    (y₁ ≤ β₁ * n ^ 2 ∧ β₂ * n ^ 2 < y₁ →
      twoBracketEffort β₁ β₂ y₁ n = y₁ / n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * y₁) ∧
    (y₁ ≤ β₂ * n ^ 2 →
      twoBracketEffort β₁ β₂ y₁ n = β₂ * n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) :=
  ⟨fun h ↦ ⟨twoBracketEffort_convex_of_lt hβ h, twoBracketUtilityMax_convex_of_lt hβ h,
      twoBracketTaxMax_convex_of_lt hβ h⟩,
   fun ⟨h1, h2⟩ ↦ ⟨twoBracketEffort_convex_of_mid hβ h1 h2,
      twoBracketUtilityMax_convex_of_mid hβ hβ₂ hn h1 h2,
      twoBracketTaxMax_convex_of_mid hβ hβ₂ hn h1 h2⟩,
   fun h ↦ ⟨twoBracketEffort_convex_of_ge hβ h, twoBracketUtilityMax_convex_of_ge hβ h,
      twoBracketTaxMax_convex_of_ge hβ h⟩⟩

theorem lt_kinkSkill₁_iff {β₁ y₁ n : ℝ} (hβ₁ : 0 < β₁) (hn : 0 ≤ n) :
    n < kinkSkill₁ β₁ y₁ ↔ β₁ * n ^ 2 < y₁ := by
  rw [kinkSkill₁_def, Real.lt_sqrt hn, lt_div_iff₀ hβ₁, mul_comm]

theorem kinkSkill₁_le_iff {β₁ y₁ n : ℝ} (hβ₁ : 0 < β₁) (hn : 0 ≤ n) :
    kinkSkill₁ β₁ y₁ ≤ n ↔ y₁ ≤ β₁ * n ^ 2 := by
  rw [← not_lt, ← not_lt, lt_kinkSkill₁_iff hβ₁ hn]

theorem le_kinkSkill₂_iff {β₂ y₁ n : ℝ} (hβ₂ : 0 < β₂) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n) :
    n ≤ kinkSkill₂ β₂ y₁ ↔ β₂ * n ^ 2 ≤ y₁ := by
  rw [kinkSkill₂_def, Real.le_sqrt hn (div_nonneg hy₁ hβ₂.le), le_div_iff₀ hβ₂, mul_comm]

theorem kinkSkill₂_le_iff {β₂ y₁ n : ℝ} (hβ₂ : 0 < β₂) (hn : 0 ≤ n) :
    kinkSkill₂ β₂ y₁ ≤ n ↔ y₁ ≤ β₂ * n ^ 2 := by
  rw [kinkSkill₂_def, Real.sqrt_le_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [div_le_iff₀ hβ₂] at h; linarith,
    fun h ↦ ⟨hn, (div_le_iff₀ hβ₂).mpr (by linarith)⟩⟩

theorem kinkSkill₁_le_kinkSkill₂ {β₁ β₂ y₁ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁)
    (hy₁ : 0 ≤ y₁) : kinkSkill₁ β₁ y₁ ≤ kinkSkill₂ β₂ y₁ :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hy₁ hβ₂ hβ)

theorem lemmaonekink_convex {α β₁ β₂ y₁ n : ℝ}
    (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n) :
    (n < kinkSkill₁ β₁ y₁ →
      twoBracketEffort β₁ β₂ y₁ n = β₁ * n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ ^ 2 * n ^ 2 / 2 ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * β₁ * n ^ 2) ∧
    (kinkSkill₁ β₁ y₁ ≤ n ∧ n ≤ kinkSkill₂ β₂ y₁ →
      twoBracketEffort β₁ β₂ y₁ n = y₁ / n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₁ * y₁ - y₁ ^ 2 / (2 * n ^ 2) ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₁) * y₁) ∧
    (kinkSkill₂ β₂ y₁ ≤ n →
      twoBracketEffort β₁ β₂ y₁ n = β₂ * n ∧
        twoBracketUtilityMax α β₁ β₂ y₁ n = α + β₂ ^ 2 * n ^ 2 / 2 - y₁ * (β₂ - β₁) ∧
        twoBracketTaxMax α β₁ β₂ y₁ n = -α + (1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) := by
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  have hpoly := lemmaonekink_convex_poly (α := α) (y₁ := y₁) hβ₂.le hβ hn
  refine ⟨fun h ↦ hpoly.1 ((lt_kinkSkill₁_iff hβ₁ hn).mp h), ?_,
    fun h ↦ hpoly.2.2 ((kinkSkill₂_le_iff hβ₂ hn).mp h)⟩
  rintro ⟨h1, h2⟩
  rcases lt_or_eq_of_le ((le_kinkSkill₂_iff hβ₂ hy₁ hn).mp h2) with hlt | heq
  · exact hpoly.2.1 ⟨(kinkSkill₁_le_iff hβ₁ hn).mp h1, hlt⟩
  · have h3 := hpoly.2.2 heq.symm.le
    have hy_eq : y₁ = β₂ * n ^ 2 := heq.symm
    refine ⟨h3.1.trans ?_, h3.2.1.trans ?_, h3.2.2.trans ?_⟩
    · rcases eq_or_lt_of_le hn with rfl | hn_pos <;> [simp [hy_eq]; (rw [hy_eq]; field_simp)]
    · rcases eq_or_lt_of_le hn with rfl | hn_pos
      · simp [hy_eq]
      · rw [hy_eq]; field_simp [hn_pos.ne']; ring
    · rw [hy_eq]; ring

/-! ### Uniqueness of Maximizer -/

theorem eq_twoBracketEffort_of_isMaxOn_convex {α β₁ β₂ y₁ n l : ℝ} :
    0 ≤ β₂ → β₂ ≤ β₁ → 0 ≤ n →
    IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ l →
    l = twoBracketEffort β₁ β₂ y₁ n := by
  intro _ hβ hn hl
  have hmax : agentUtility (twoBracketTax α β₁ β₂ y₁) n (twoBracketEffort β₁ β₂ y₁ n) ≤
      agentUtility (twoBracketTax α β₁ β₂ y₁) n l := hl (mem_univ _)
  have hgap := agentUtility_twoBracketEffort_gap_convex (α := α) (y₁ := y₁) (l := l) hβ hn
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem eq_twoBracketEffort_of_isMaxOn_concave {α β₁ β₂ y₁ n l : ℝ}
    (hβ : β₁ ≤ β₂) (hne : (β₁ + β₂) / 2 * n ^ 2 ≠ y₁)
    (hl : IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ l) :
    l = twoBracketEffort β₁ β₂ y₁ n := by
  have hmax : agentUtility (twoBracketTax α β₁ β₂ y₁) n (twoBracketEffort β₁ β₂ y₁ n) ≤
      agentUtility (twoBracketTax α β₁ β₂ y₁) n l := hl (mem_univ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnl : n * (β₁ * n) ≤ y₁ := by
      nlinarith [sq_nonneg n, show n * (β₁ * n) = β₁ * n ^ 2 by ring]
    rw [twoBracketEffort_concave_of_le hβ hlt.le, agentUtility_twoBracketTax_le hnl,
      agentUtility_twoBracketTax_eq_max hβ, branchUtility₁_apply] at hmax
    rw [twoBracketEffort_concave_of_le hβ hlt.le]
    rcases le_max_iff.mp hmax with h1 | h2
    · rw [branchUtility₁_apply] at h1
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (l - β₁ * n)])
        (sq_nonneg _)))
    · have h2' := h2.trans (branchUtility₂_le_max α β₁ β₂ y₁ n l)
      rcases eq_or_lt_of_le hβ with rfl | hβlt
      · rw [branchUtility₂_apply] at h2
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (l - β₁ * n)])
          (sq_nonneg _)))
      · exfalso; linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hβlt) (sub_neg.mpr hlt)]
  · have hnl : y₁ ≤ n * (β₂ * n) := by
      nlinarith [sq_nonneg n, show n * (β₂ * n) = β₂ * n ^ 2 by ring]
    rw [twoBracketEffort_concave_of_lt hβ hgt, agentUtility_twoBracketTax_ge hnl,
      agentUtility_twoBracketTax_eq_max hβ, branchUtility₂_apply] at hmax
    rw [twoBracketEffort_concave_of_lt hβ hgt]
    rcases le_max_iff.mp hmax with h1 | h2
    · have h1' := h1.trans (branchUtility₁_le_max α β₁ n l)
      rcases eq_or_lt_of_le hβ with rfl | hβlt
      · rw [branchUtility₁_apply] at h1
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (l - β₁ * n)])
          (sq_nonneg _)))
      · exfalso; linarith [mul_pos (sub_pos.mpr hβlt) (sub_pos.mpr hgt)]
    · rw [branchUtility₂_apply] at h2
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (l - β₂ * n)])
        (sq_nonneg _)))

theorem eq_twoBracketEffort_of_isMaxOn_concave_ne {α β₁ β₂ y₁ n l : ℝ}
    (hβ : β₁ ≤ β₂) (hsum : 0 < β₁ + β₂) (hy₁ : 0 ≤ y₁) (hn : 0 ≤ n)
    (hne : n ≠ kinkSkill₃ β₁ β₂ y₁)
    (hl : IsMaxOn (agentUtility (twoBracketTax α β₁ β₂ y₁) n) univ l) :
    l = twoBracketEffort β₁ β₂ y₁ n := by
  apply eq_twoBracketEffort_of_isMaxOn_concave hβ _ hl
  intro heq; apply hne
  have hsq : n ^ 2 = (kinkSkill₃ β₁ β₂ y₁) ^ 2 := by
    rw [kinkSkill₃_sq hy₁ hsum]; field_simp [hsum.ne']; linarith
  have hk0 : 0 ≤ kinkSkill₃ β₁ β₂ y₁ := Real.sqrt_nonneg _
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq hn, Real.sqrt_sq hk0] at this

end Papers.arxiv_2408_14476
