module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Irina Georgescu, "Inventory problems and the parametric measure m_λ", arXiv:2408.02700,
https://arxiv.org/abs/2408.02700. Original paper copyright (c) 2024 Irina Georgescu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_02700/README.md. -/

public import PaperLib.Probability.Possibility.TrapezoidalReciprocal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_02700.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multi-Item Fuzzy Inventory Optimization and Solutions (`arXiv:2408.02700`, Sections 4, 5, 8)

This module formalizes Sections 4, 5, and 8 (Appendix) of Irina Georgescu, *Inventory problems and
the parametric measure $m_\lambda$* (`arXiv:2408.02700`,
`manuscript.tex`), including:

1. **Section 4 (`ll. 244–360`)**: single-item profit $\pi_i(x_i, D_i)$ (Eq. 4.1), total profit
   $\pi(\vec{x}, \vec{D})$ (Eq. 4.2), exact reflection-duality expansion of $E_\lambda(\pi(\vec{x},
   \vec{D}))$ with $1 -
   \lambda$ vs. the reduced objective in Eq. (4.5) (`README.md#formalization-notes`, Item 6),
   credibilistic specialization at $\lambda = 1/2$ where both coincide (Eqs. 4.4, 4.7), first-order
   optimality characterization (Eq. 4.9), and global unique maximization on $[0, \infty)^n$ in
   Proposition 4.4 (Eq. 4.8).
2. **Section 5 (`ll. 362–538`)**: closed-form reciprocal $m_\lambda$-expectations $E_\lambda(1 / D)$
   for positive trapezoidal and triangular fuzzy numbers in both endpoint $(r_1, r_2, r_3, r_4)$ and
   spread $(a - \alpha, a, b, b + \beta)$ parametrizations (Proposition 5.1 Eq. 5.1, Corollary 5.2
   Eq. 5.4, Remark 5.3 Eqs. 5.5–5.6, Remark 5.4 Eq. 5.7, Remark 5.5 Eq. 5.8), general degenerate
   formulas via `invLogMean` (`README.md#formalization-notes`, Item 7), optimal order quantities
   $x_i^*$ for trapezoidal
   and triangular demands (Theorem 5.6 Eq. 5.9, Corollary 5.7 Eq. 5.10), specializations at
   $\lambda \in \{1/3, 1/2, 2/3\}$ (Eqs. 5.11–5.13), and constructive intended-domain realization on
   the positive product possibility space `trapezoidalProductMeasure`.
3. **Section 8 Appendix (`ll. 683–722`)**: monotonicity of $E_\lambda(\xi)$ for trapezoidal fuzzy
   variables (Lemma 8.1) and antitone parameter comparative statics $\lambda_1 \le \lambda_2
   \implies x_i^*(\lambda_1) \ge x_i^*(\lambda_2)$ (plus strict decrease when $\lambda_1 <
   \lambda_2$ and $r_{i,1} < r_{i,4}$) in Proposition 8.2.

## Main declarations

- `Papers.arxiv_2408_02700.itemInventoryProfit`, `ProbabilityTheory.totalInventoryProfit`,
  `Papers.arxiv_2408_02700.reducedInventoryObjective`, `ProbabilityTheory.inventoryOptOrder`:
  Section 4 profit functions, reduced objective (4.5)–(4.6), and optimal order quantities (4.8).
- `Papers.arxiv_2408_02700.parametricExpectation_totalInventoryProfit`,
  `Papers.arxiv_2408_02700.credibilityExpectation_totalInventoryProfit`,
  `Papers.arxiv_2408_02700.exists_not_parametricExpectation_totalInventoryProfit_eq_reduced`:
  exact expectation of $\pi(\vec{x}, \vec{D})$ under reflection duality ($1 - \lambda$), exact
  agreement with Eq. (4.5) at $\lambda = 1/2$, and compiling counterexample for $\lambda \ne 1/2$.
- `Papers.arxiv_2408_02700.hasDerivAt_reducedInventoryObjective_coord`,
  `Papers.arxiv_2408_02700.deriv_reducedInventoryObjective_eq_zero_iff`,
  `Papers.arxiv_2408_02700.isMaxOn_reducedInventoryObjective`,
  `Papers.arxiv_2408_02700.isMaxOn_expectation_totalInventoryProfit`:
  first-order condition (4.9) and unique global maximization on $\{x \mid \forall i, 0 \le x_i\}$
  for both Problem (4.6) and Problem (4.3).
- `Papers.arxiv_2408_02700.parametricExpectation_inv_spreadTrapezoidal`,
  `Papers.arxiv_2408_02700.parametricExpectation_inv_spreadTriangular`,
  `Papers.arxiv_2408_02700.trapezoidalOptOrder`, `ProbabilityTheory.triangularOptOrder`,
  `Papers.arxiv_2408_02700.inventoryOptOrder_eq_trapezoidalOptOrder`,
  `Papers.arxiv_2408_02700.inventoryOptOrder_eq_triangularOptOrder`:
  Section 5 closed-form reciprocal expectations and optimal order formulas (5.7)–(5.13).
- `Papers.arxiv_2408_02700.exists_trapezoidalInventoryRealization`: joint intended-domain
  inhabitation
  witness realizing mutually possibilistically independent, strictly positive trapezoidal demands
  whose unique optimal order quantities match Theorem 5.6.
- `Papers.arxiv_2408_02700.parametricExpectation_trapezoidal_mono_param`,
  `Papers.arxiv_2408_02700.inventoryOptOrder_trapezoidal_anti_param`,
  `Papers.arxiv_2408_02700.inventoryOptOrder_trapezoidal_strictAnti_param`:
  Section 8 Appendix Lemma 8.1 and Proposition 8.2.

## Source correspondence

All line references refer to `manuscript.tex` (`arXiv:2408.02700`):

- Section 4, Eqs. (4.1)–(4.7) (`ll. 280–333`): `itemInventoryProfit`, `totalInventoryProfit`,
  `reducedInventoryObjective`, `parametricExpectation_totalInventoryProfit`,
  `credibilityExpectation_totalInventoryProfit`,
  `exists_not_parametricExpectation_totalInventoryProfit_eq_reduced`.
- Section 4, Proposition 4.4 & Eqs. (4.8)–(4.9) (`ll. 335–359`): `inventoryOptOrder`,
  `hasDerivAt_reducedInventoryObjective_coord`,
  `deriv_reducedInventoryObjective_eq_zero_iff`,
  `reducedInventoryObjective_sub_eq_sum_sq`,
  `isMaxOn_reducedInventoryObjective`,
  `isMaxOn_credibility_totalInventoryProfit`,
  `isMaxOn_expectation_totalInventoryProfit`.
- Section 5, Proposition 5.1 Eq. (5.1), Corollary 5.2 Eq. (5.4), Remark 5.3 Eqs. (5.5)–(5.6),
  Remark 5.4 Eq. (5.7), and Remark 5.5 Eq. (5.8) (`ll. 374–486`):
  `parametricExpectation_inv_trapezoidal_paper`,
  `credibilityExpectation_inv_trapezoidal_paper`,
  `parametricExpectation_inv_triangular_paper`,
  `credibilityExpectation_inv_triangular_paper`,
  `not_parametricExpectation_inv_degenerate_eq_div_zero`,
  `generalTrapezoidalMembership_spread_eq`,
  `parametricExpectation_inv_spreadTrapezoidal`,
  `parametricExpectation_inv_spreadTriangular`.
- Section 5, Theorem 5.6 Eq. (5.9), Corollary 5.7 Eq. (5.10), and Eqs. (5.11)–(5.13)
  (`ll. 496–537`):
  `trapezoidalOptOrder`, `triangularOptOrder`,
  `inventoryOptOrder_eq_trapezoidalOptOrder`,
  `inventoryOptOrder_eq_triangularOptOrder`,
  `trapezoidalOptOrder_one_third`, `trapezoidalOptOrder_one_half`,
  `trapezoidalOptOrder_two_thirds`,
  `exists_trapezoidalInventoryRealization`.
- Section 8 Appendix, Lemma 8.1 (`ll. 688–694`) and Proposition 8.2 (`ll. 701–722`):
  `parametricExpectation_trapezoidal_mono_param`,
  `inventoryOptOrder_trapezoidal_anti_param`,
  `inventoryOptOrder_trapezoidal_strictAnti_param`.

## Formalization Notes

See `README.md#formalization-notes` (Items 6–7) for the reflection-duality sign flip between
Problem (4.3) and Eq. (4.5) when $\lambda \ne 1/2$ and the strict side-slope domain conditions
$\alpha_i > 0, \beta_i > 0$ ($r_1 < r_2, r_3 < r_4$) in Eqs. (5.1)–(5.13).
-/

@[expose] public section

namespace Papers.arxiv_2408_02700

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology Interval

section Section4InventoryModel

/-- Single-item profit function Eq. (4.1) (`manuscript.tex`, l. 282):
`π_i(x_i, D_i(ω)) = d_i x_i - c_i - (h_i x_i^2 / 2) * (1 / D_i(ω))`. -/
noncomputable def itemInventoryProfit {Ω : Type*} (d c h x : ℝ) (D : Ω → ℝ) (ω : Ω) : ℝ :=
  d * x - c - (h * x ^ 2 / 2) * (1 / D ω)

/-- Definitional unfolding of `itemInventoryProfit`. -/
@[simp, grind =]
lemma itemInventoryProfit_apply {Ω : Type*} (d c h x : ℝ) (D : Ω → ℝ) (ω : Ω) :
    itemInventoryProfit d c h x D ω = d * x - c - (h * x ^ 2 / 2) * (1 / D ω) := rfl

/-- Multi-item total profit function Eq. (4.2) (`manuscript.tex`, l. 286):
`π(x, D)(ω) = ∑ i, π_i(x_i, D_i(ω))`. -/
noncomputable def totalInventoryProfit {ι Ω : Type*} [Fintype ι] (d c h x : ι → ℝ)
    (D : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : ι, itemInventoryProfit (d i) (c i) (h i) (x i) (D i) ω

/-- Definitional unfolding of `totalInventoryProfit`. -/
lemma totalInventoryProfit_def {ι Ω : Type*} [Fintype ι] (d c h x : ι → ℝ)
    (D : ι → Ω → ℝ) (ω : Ω) :
    totalInventoryProfit d c h x D ω =
      ∑ i : ι, itemInventoryProfit (d i) (c i) (h i) (x i) (D i) ω := rfl

/-- Reduced separable objective function in Eqs. (4.5)–(4.6) (`manuscript.tex`, ll. 316, 321):
`∑ i, (d_i x_i - c_i - (h_i x_i^2 / 2) * E_λ(1 / D_i))`. -/
noncomputable def reducedInventoryObjective {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω)
    (lam : ℝ) (d c h : ι → ℝ) (D : ι → Ω → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (d i * x i - c i - (h i * (x i) ^ 2 / 2) *
    parametricExpectation Pos lam (fun ω ↦ 1 / D i ω))

/-- Definitional unfolding of `reducedInventoryObjective`. -/
lemma reducedInventoryObjective_def {ι Ω : Type*} [Fintype ι] (Pos : CompletePossibilityMeasure Ω)
    (lam : ℝ) (d c h : ι → ℝ) (D : ι → Ω → ℝ) (x : ι → ℝ) :
    reducedInventoryObjective Pos lam d c h D x =
      ∑ i : ι, (d i * x i - c i - (h i * (x i) ^ 2 / 2) *
        parametricExpectation Pos lam (fun ω ↦ 1 / D i ω)) := rfl

/-- Optimal order quantity Eq. (4.8) (`manuscript.tex`, l. 338):
`x_i^* = d_i / (h_i * E_λ(1 / D_i))`. -/
noncomputable def inventoryOptOrder {ι Ω : Type*} (Pos : CompletePossibilityMeasure Ω) (lam : ℝ)
    (d h : ι → ℝ) (D : ι → Ω → ℝ) (i : ι) : ℝ :=
  d i / (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω))

/-- Definitional unfolding of `inventoryOptOrder`. -/
@[simp, grind =]
lemma inventoryOptOrder_apply {ι Ω : Type*} (Pos : CompletePossibilityMeasure Ω) (lam : ℝ)
    (d h : ι → ℝ) (D : ι → Ω → ℝ) (i : ι) :
    inventoryOptOrder Pos lam d h D i =
      d i / (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω)) := rfl

private lemma itemProfit_eq_comp {Ω : Type*} (d c h x : ℝ) (D : Ω → ℝ) :
    itemInventoryProfit d c h x D =
      fun ω ↦ (-(h * x ^ 2 / 2)) * (1 / D ω) + (d * x - c) := by
  ext ω; simp [itemInventoryProfit]; ring

/-- Exact $m_\lambda$-expectation of the total profit $\pi(\vec{x}, \vec{D})$ under mutual
possibilistic independence (`README.md#formalization-notes`, Item 6): because the holding-cost
coefficient
`-h_i x_i^2 / 2` is nonpositive when `0 ≤ h_i`, Choquet reflection duality
`E_λ(-ξ) = -E_{1 - λ}(ξ)` implies that `E_λ(π(x, D))` equals
`reducedInventoryObjective Pos (1 - lam) d c h D x` (with reflected parameter `1 - λ` in
`E_{1 - λ}(1 / D_i)`). -/
theorem parametricExpectation_totalInventoryProfit {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (d c h x : ι → ℝ) (hh : ∀ i, 0 ≤ h i) {D : ι → Ω → ℝ}
    (hind : IsPossibilisticIndepFamily Pos D)
    (hInt : ∀ i, IsParametricIntegrable Pos (1 - lam) (fun ω ↦ 1 / D i ω)) :
    parametricExpectation Pos lam (totalInventoryProfit d c h x D) =
      reducedInventoryObjective Pos (1 - lam) d c h D x := by
  let f : ι → ℝ → ℝ := fun i t ↦ d i * x i - c i - (h i * (x i) ^ 2 / 2) * (1 / t)
  have hterm_int : ∀ i : ι, IsParametricIntegrable Pos lam (fun ω ↦ f i (D i ω)) := fun i ↦ by
    have hcoeff : -(h i * (x i) ^ 2 / 2) ≤ 0 := by
      have hnn : 0 ≤ h i * (x i) ^ 2 / 2 := div_nonneg (mul_nonneg (hh i) (sq_nonneg _)) zero_le_two
      linarith
    have hneg_int : IsParametricIntegrable Pos lam
        (fun ω ↦ (-(h i * (x i) ^ 2 / 2)) * (1 / D i ω)) := by
      rcases eq_or_lt_of_le hcoeff with heq0 | hlt0
      · have hzero : (fun ω : Ω ↦ (-(h i * (x i) ^ 2 / 2)) * (1 / D i ω)) = fun _ ↦ 0 := by
          ext ω; rw [heq0, zero_mul]
        rw [hzero]
        exact isParametricIntegrable_of_pos_bounded Pos h0 h1 (a := 0) (b := 0) (by simp) (by simp)
      · have hpos : 0 < h i * (x i) ^ 2 / 2 := by linarith
        have hscaled : IsParametricIntegrable Pos (1 - lam)
            (fun ω ↦ (h i * (x i) ^ 2 / 2) * (1 / D i ω)) :=
          (isParametricIntegrable_smul_pos Pos hpos _).mpr (hInt i)
        have hneg := (isParametricIntegrable_neg_iff Pos h0 h1
          (fun ω ↦ (h i * (x i) ^ 2 / 2) * (1 / D i ω))).mpr hscaled
        convert hneg using 1
        ext ω; simp [Pi.neg_apply]
    have hconst_int : IsParametricIntegrable Pos lam (fun _ : Ω ↦ d i * x i - c i) :=
      isParametricIntegrable_of_pos_bounded Pos h0 h1
        (a := d i * x i - c i) (b := d i * x i - c i) (by simp) (by simp)
    have hadd_int := isParametricIntegrable_add Pos h0 h1
      (isPossibilisticIndep_const_right Pos _ (d i * x i - c i)) hneg_int hconst_int
    convert hadd_int using 1
    ext ω; dsimp [f]; ring
  have hsum := parametricExpectation_sum Pos h0 h1 hind f Finset.univ (fun i _ ↦ hterm_int i)
  have htot : totalInventoryProfit d c h x D = fun ω ↦ ∑ i ∈ Finset.univ, f i (D i ω) := rfl
  rw [htot, hsum, reducedInventoryObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : -(h i * (x i) ^ 2 / 2) ≤ 0 := by
    have hnn : 0 ≤ h i * (x i) ^ 2 / 2 := div_nonneg (mul_nonneg (hh i) (sq_nonneg _)) zero_le_two
    linarith
  have hneg_int : IsParametricIntegrable Pos lam
      (fun ω ↦ (-(h i * (x i) ^ 2 / 2)) * (1 / D i ω)) := by
    rcases eq_or_lt_of_le hcoeff with heq0 | hlt0
    · have hzero : (fun ω : Ω ↦ (-(h i * (x i) ^ 2 / 2)) * (1 / D i ω)) = fun _ ↦ 0 := by
        ext ω; rw [heq0, zero_mul]
      rw [hzero]
      exact isParametricIntegrable_of_pos_bounded Pos h0 h1 (a := 0) (b := 0) (by simp) (by simp)
    · have hpos : 0 < h i * (x i) ^ 2 / 2 := by linarith
      have hscaled : IsParametricIntegrable Pos (1 - lam)
          (fun ω ↦ (h i * (x i) ^ 2 / 2) * (1 / D i ω)) :=
        (isParametricIntegrable_smul_pos Pos hpos _).mpr (hInt i)
      have hneg := (isParametricIntegrable_neg_iff Pos h0 h1
        (fun ω ↦ (h i * (x i) ^ 2 / 2) * (1 / D i ω))).mpr hscaled
      convert hneg using 1
      ext ω; simp [Pi.neg_apply]
  have hrew : (fun ω ↦ f i (D i ω)) =
      fun ω ↦ (-(h i * (x i) ^ 2 / 2)) * (1 / D i ω) + (d i * x i - c i) := by
    ext ω; dsimp [f]; ring
  rw [hrew, parametricExpectation_add_const Pos h0 h1 hneg_int (d i * x i - c i),
    parametricExpectation_smul_nonpos Pos h0 h1 hcoeff (fun ω ↦ 1 / D i ω)]
  ring

/-- At `λ = 1 / 2` (Remark 4.3 Eqs. 4.4 and 4.7, Li–Liu credibilistic model), `1 - λ = 1 / 2 = λ`,
so `E_C(π(x, D))` equals `reducedInventoryObjective Pos (1 / 2) d c h D x` literally without
parameter reflection. -/
theorem credibilityExpectation_totalInventoryProfit {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) (d c h x : ι → ℝ) (hh : ∀ i, 0 ≤ h i) {D : ι → Ω → ℝ}
    (hind : IsPossibilisticIndepFamily Pos D)
    (hInt : ∀ i, IsParametricIntegrable Pos (1 / 2) (fun ω ↦ 1 / D i ω)) :
    credibilityExpectation Pos (totalInventoryProfit d c h x D) =
      ∑ i : ι, (d i * x i - c i -
        (h i * (x i) ^ 2 / 2) * credibilityExpectation Pos (fun ω ↦ 1 / D i ω)) := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [credibilityExpectation_eq_parametricExpectation,
    parametricExpectation_totalInventoryProfit Pos (by norm_num) (by norm_num) d c h x hh hind
      (by simpa only [h12] using hInt),
    h12, reducedInventoryObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [credibilityExpectation_eq_parametricExpectation]

/-- Disproof of literal Eq. (4.5) when `λ ≠ 1 / 2` (`README.md#formalization-notes`, Item 6): on a
genuine 1-item
inventory problem (`ι = Fin 1`) with positive independent trapezoidal demand `D_0 = (1, 2, 3, 4)`,
`d_0 = 2, c_0 = 1, h_0 = 2 > 0`, and positive order quantity `x_0 = 1`, for every `λ ∈ [0, 1]` with
`λ ≠ 1 / 2` the true expected total profit `E_λ(π(x, D))` strictly differs from the reduced
expression `∑ i, (d_i x_i - c_i - (h_i x_i^2 / 2) E_λ(1 / D_i))`. -/
theorem exists_not_parametricExpectation_totalInventoryProfit_eq_reduced :
    ∃ (Pos : CompletePossibilityMeasure (Fin 1 → ℝ)) (d c h x : Fin 1 → ℝ)
      (D : Fin 1 → (Fin 1 → ℝ) → ℝ),
      (∀ i, 0 ≤ c i ∧ 0 ≤ d i ∧ 0 < h i ∧ 0 < x i) ∧
      (∀ i ω, 0 < D i ω) ∧
      IsPossibilisticIndepFamily Pos D ∧
      (∀ i, IsPossibilityDistribution Pos (D i) (FuzzySet.generalTrapezoidalMembership 1 2 3 4)) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, lam ≠ 1 / 2 →
        parametricExpectation Pos lam (totalInventoryProfit d c h x D) ≠
          reducedInventoryObjective Pos lam d c h D x := by
  let r₁ : Fin 1 → ℝ := fun _ ↦ 1
  let r₂ : Fin 1 → ℝ := fun _ ↦ 2
  let r₃ : Fin 1 → ℝ := fun _ ↦ 3
  let r₄ : Fin 1 → ℝ := fun _ ↦ 4
  have hr₂₃ : ∀ i : Fin 1, r₂ i ≤ r₃ i := fun _ ↦ by norm_num [r₂, r₃]
  let Pos := trapezoidalProductMeasure r₁ r₂ r₃ r₄ hr₂₃
  let D := clampedTrapezoidalFamily r₁
  let d : Fin 1 → ℝ := fun _ ↦ 2
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let h : Fin 1 → ℝ := fun _ ↦ 2
  let x : Fin 1 → ℝ := fun _ ↦ 1
  have hdist : ∀ i : Fin 1,
      IsPossibilityDistribution Pos (D i) (FuzzySet.generalTrapezoidalMembership 1 2 3 4) := fun i ↦
    isPossibilityDistribution_clampedTrapezoidalFamily
      (fun _ ↦ by norm_num [r₁]) (fun _ ↦ by norm_num [r₁, r₂]) hr₂₃ i
  have hind : IsPossibilisticIndepFamily Pos D :=
    isPossibilisticIndepFamily_clampedTrapezoidalFamily hr₂₃
  refine ⟨Pos, d, c, h, x, D, fun _ ↦ ⟨by norm_num [c], by norm_num [d], by norm_num [h],
      by norm_num [x]⟩,
    fun i ω ↦ clampedTrapezoidalFamily_pos (by norm_num [r₁]) ω, hind, hdist,
    fun lam hlam hne ↦ ?_⟩
  have h0' : 0 ≤ 1 - lam := by linarith [hlam.2]
  have h1' : 1 - lam ≤ 1 := by linarith [hlam.1]
  have hInt : ∀ i : Fin 1, IsParametricIntegrable Pos (1 - lam) (fun ω ↦ 1 / D i ω) := fun i ↦
    isParametricIntegrable_inv_trapezoidal Pos h0' h1' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (hdist i)
  rw [parametricExpectation_totalInventoryProfit Pos hlam.1 hlam.2 d c h x
    (fun _ ↦ by norm_num [h]) hind hInt]
  rw [reducedInventoryObjective_def, reducedInventoryObjective_def, Fin.sum_univ_one,
    Fin.sum_univ_one]
  dsimp only [d, c, h, x]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_param : lam < 1 - lam := by linarith
    have hstrict := parametricExpectation_inv_trapezoidal_strictMono_param Pos hlam.1 hlt_param h1'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hdist 0)
    intro heq
    linarith
  · have hgt_param : 1 - lam < lam := by linarith
    have hstrict := parametricExpectation_inv_trapezoidal_strictMono_param Pos h0' hgt_param hlam.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hdist 0)
    intro heq
    linarith

/-- Partial derivative along coordinate `i` of `reducedInventoryObjective` (Eq. 4.9,
`manuscript.tex`, ll. 349–353):
`∂/∂x_i reducedInventoryObjective(x) = d_i - h_i * E_λ(1 / D_i) * x_i`. -/
theorem hasDerivAt_reducedInventoryObjective_coord {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (Pos : CompletePossibilityMeasure Ω) (lam : ℝ) (d c h : ι → ℝ) (D : ι → Ω → ℝ) (x : ι → ℝ)
    (i : ι) :
    HasDerivAt (fun t : ℝ ↦ reducedInventoryObjective Pos lam d c h D (Function.update x i t))
      (d i - h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) * x i) (x i) := by
  let E := fun j ↦ parametricExpectation Pos lam (fun ω ↦ 1 / D j ω)
  have hfun : (fun t : ℝ ↦ reducedInventoryObjective Pos lam d c h D (Function.update x i t)) =
      fun t : ℝ ↦ (d i * t - c i - (h i * t ^ 2 / 2) * E i) +
        ∑ j ∈ Finset.univ.erase i, (d j * x j - c j - (h j * (x j) ^ 2 / 2) * E j) := by
    ext t
    rw [reducedInventoryObjective_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ d i * t - c i) (d i) (x i) := by
    simpa using ((hasDerivAt_id (x i)).const_mul (d i)).sub_const (c i)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (h i * t ^ 2 / 2) * E i) (h i * E i * x i) (x i) := by
    have hrew : (fun t : ℝ ↦ (h i * t ^ 2 / 2) * E i) =
        fun t : ℝ ↦ (h i * E i / 2) * t ^ 2 := by ext t; ring
    rw [hrew]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i) := by
      simpa using (hasDerivAt_pow 2 (x i))
    convert hsq.const_mul (h i * E i / 2) using 1
    ring
  exact (hd1.sub hd2).add_const _

/-- First-order stationarity characterization Eq. (4.9) (`manuscript.tex`, ll. 353–357): when
`0 < h_i` and `0 < E_λ(1 / D_i)`, the coordinate derivative at `x_i` vanishes if and only if
`x_i = inventoryOptOrder Pos lam d h D i`. -/
theorem deriv_reducedInventoryObjective_eq_zero_iff {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (Pos : CompletePossibilityMeasure Ω) (lam : ℝ) (d c h : ι → ℝ) (D : ι → Ω → ℝ) (x : ι → ℝ)
    (i : ι)
    (hh : 0 < h i) (hE : 0 < parametricExpectation Pos lam (fun ω ↦ 1 / D i ω)) :
    deriv (fun t : ℝ ↦ reducedInventoryObjective Pos lam d c h D (Function.update x i t)) (x i) = 0
      ↔ x i = inventoryOptOrder Pos lam d h D i := by
  rw [(hasDerivAt_reducedInventoryObjective_coord Pos lam d c h D x i).deriv,
    inventoryOptOrder_apply]
  have hprod : h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) ≠ 0 :=
    (mul_pos hh hE).ne'
  constructor
  · intro h0
    have heq : h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) * x i = d i := by linarith
    exact (eq_div_iff hprod).mpr (by linarith)
  · intro hx
    have heq : x i * (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω)) = d i :=
      (eq_div_iff hprod).mp hx
    linarith

/-- Exact completion-of-the-square identity for `reducedInventoryObjective` around
`x^* = inventoryOptOrder Pos lam d h D`:
`F(x^*) - F(x) = ∑ i, (h_i * E_λ(1 / D_i) / 2) * (x_i - x_i^*)^2`. -/
theorem reducedInventoryObjective_sub_eq_sum_sq {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) (lam : ℝ) (d c h : ι → ℝ) (D : ι → Ω → ℝ)
    (hh : ∀ i, h i ≠ 0)
    (hE : ∀ i, parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) ≠ 0) (x : ι → ℝ) :
    reducedInventoryObjective Pos lam d c h D (inventoryOptOrder Pos lam d h D) -
        reducedInventoryObjective Pos lam d c h D x =
      ∑ i : ι, (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) / 2) *
        (x i - inventoryOptOrder Pos lam d h D i) ^ 2 := by
  rw [reducedInventoryObjective_def, reducedInventoryObjective_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set Ei := parametricExpectation Pos lam (fun ω ↦ 1 / D i ω)
  rw [inventoryOptOrder_apply]
  have hhi := hh i
  have hEi := hE i
  field_simp [hhi, hEi]
  ring

/-- Proposition 4.4 (`manuscript.tex`, ll. 335–359, Eq. 4.8): for `d_i ≥ 0`, `h_i > 0`, and positive
integrable reciprocal demands (specifically `0 < λ ≤ 1` and `∀ ω, 0 < D_i ω`, or any `λ ∈ [0, 1]`
with `0 < E_λ(1 / D_i)`), `x^* = inventoryOptOrder Pos lam d h D` lies in the feasible orthant
`{x | ∀ i, 0 ≤ x i}`, globally maximizes `reducedInventoryObjective` (Problem 4.6), and is the
**unique** global maximizer on `{x | ∀ i, 0 ≤ x i}` (and on all of `ι → ℝ`). -/
theorem isMaxOn_reducedInventoryObjective {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) (lam : ℝ) (d c h : ι → ℝ) (D : ι → Ω → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i)
    (hE : ∀ i, 0 < parametricExpectation Pos lam (fun ω ↦ 1 / D i ω)) :
    let xStar := inventoryOptOrder Pos lam d h D
    (∀ i, 0 ≤ xStar i) ∧
      IsMaxOn (reducedInventoryObjective Pos lam d c h D) {x | ∀ i, 0 ≤ x i} xStar ∧
      ∀ x : ι → ℝ,
        reducedInventoryObjective Pos lam d c h D x ≤
          reducedInventoryObjective Pos lam d c h D xStar ∧
        (reducedInventoryObjective Pos lam d c h D x =
          reducedInventoryObjective Pos lam d c h D xStar ↔ x = xStar) := by
  dsimp only
  let xStar := inventoryOptOrder Pos lam d h D
  have hfeas : ∀ i, 0 ≤ xStar i := fun i ↦
    div_nonneg (hd i) (mul_pos (hh i) (hE i)).le
  have hdiff := fun x ↦ reducedInventoryObjective_sub_eq_sum_sq Pos lam d c h D
    (fun i ↦ (hh i).ne') (fun i ↦ (hE i).ne') x
  have hbound : ∀ x : ι → ℝ,
      reducedInventoryObjective Pos lam d c h D x ≤
        reducedInventoryObjective Pos lam d c h D xStar ∧
      (reducedInventoryObjective Pos lam d c h D x =
        reducedInventoryObjective Pos lam d c h D xStar ↔ x = xStar) := by
    intro x
    have hsub := hdiff x
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) / 2) *
          (x i - xStar i) ^ 2 := fun i _ ↦
      mul_nonneg (div_nonneg (mul_pos (hh i) (hE i)).le zero_le_two) (sq_nonneg _)
    have hsum_nonneg : 0 ≤ ∑ i : ι,
        (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) / 2) *
          (x i - xStar i) ^ 2 := Finset.sum_nonneg hterm_nonneg
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hsum_zero : ∑ i : ι,
          (h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) / 2) *
            (x i - xStar i) ^ 2 = 0 := by linarith
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
      ext i
      have hi0 := hall_zero i (Finset.mem_univ i)
      have hcoeff_pos : 0 < h i * parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) / 2 :=
        div_pos (mul_pos (hh i) (hE i)) two_pos
      have hsq0 : (x i - xStar i) ^ 2 = 0 :=
        (mul_eq_zero.mp hi0).resolve_left hcoeff_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    · rintro rfl; rfl
  exact ⟨hfeas, fun x _ ↦ (hbound x).1, hbound⟩

/-- Proposition 4.4 specialized directly to Problem (4.6) from positive demands `D_i > 0` for
`0 < λ ≤ 1`: using repaired Lemma 3.2 (`parametricExpectation_pos_of_pos`), `E_λ(1 / D_i) > 0`
is proved rather than assumed. -/
theorem isMaxOn_reducedInventoryObjective_of_pos_demands {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (d c h : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i) {D : ι → Ω → ℝ}
    (hD : ∀ i ω, 0 < D i ω)
    (hInt : ∀ i, IsParametricIntegrable Pos lam (fun ω ↦ 1 / D i ω)) :
    let xStar := inventoryOptOrder Pos lam d h D
    (∀ i, 0 ≤ xStar i) ∧
      IsMaxOn (reducedInventoryObjective Pos lam d c h D) {x | ∀ i, 0 ≤ x i} xStar ∧
      ∀ x : ι → ℝ,
        reducedInventoryObjective Pos lam d c h D x =
          reducedInventoryObjective Pos lam d c h D xStar ↔ x = xStar := by
  have hE : ∀ i, 0 < parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) := fun i ↦
    parametricExpectation_pos_of_pos Pos h0 h1 (fun ω ↦ one_div_pos.mpr (hD i ω)) (hInt i)
  obtain ⟨hf, hmax, huniq⟩ := isMaxOn_reducedInventoryObjective Pos lam d c h D hd hh hE
  exact ⟨hf, hmax, fun x ↦ (huniq x).2⟩

/-- Credibilistic optimization Problem (4.4) / (4.7) (`manuscript.tex`, ll. 305, 329): for mutually
possibilistically independent positive demands `D_i > 0`, `inventoryOptOrder Pos (1 / 2) d h D`
is the unique global maximizer of `x ↦ E_C(π(x, D))` over `{x | ∀ i, 0 ≤ x i}`. -/
theorem isMaxOn_credibility_totalInventoryProfit {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) (d c h : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i)
    {D : ι → Ω → ℝ} (hD : ∀ i ω, 0 < D i ω) (hind : IsPossibilisticIndepFamily Pos D)
    (hInt : ∀ i, IsParametricIntegrable Pos (1 / 2) (fun ω ↦ 1 / D i ω)) :
    let xStar := inventoryOptOrder Pos (1 / 2) d h D
    (∀ i, 0 ≤ xStar i) ∧
      IsMaxOn (fun x ↦ credibilityExpectation Pos (totalInventoryProfit d c h x D))
        {x | ∀ i, 0 ≤ x i} xStar ∧
      ∀ x : ι → ℝ,
        credibilityExpectation Pos (totalInventoryProfit d c h x D) =
          credibilityExpectation Pos (totalInventoryProfit d c h xStar D) ↔ x = xStar := by
  dsimp only
  have hobj : (fun x ↦ credibilityExpectation Pos (totalInventoryProfit d c h x D)) =
      reducedInventoryObjective Pos (1 / 2) d c h D := by
    ext x
    rw [credibilityExpectation_totalInventoryProfit Pos d c h x (fun i ↦ (hh i).le) hind hInt,
      reducedInventoryObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [credibilityExpectation_eq_parametricExpectation]
  simp_rw [congr_fun hobj]
  exact isMaxOn_reducedInventoryObjective_of_pos_demands Pos (by norm_num) (by norm_num) d c h hd hh
    hD hInt

/-- Repaired Problem (4.3) (`manuscript.tex`, l. 291; `README.md#formalization-notes`, Item 6): for
mutually
possibilistically independent demands with `0 < E_{1 - λ}(1 / D_i)`, the unreduced expected total
profit `x ↦ E_λ(π(x, D))` is uniquely globally maximized on `{x | ∀ i, 0 ≤ x i}` at
`inventoryOptOrder Pos (1 - lam) d h D`. -/
theorem isMaxOn_expectation_totalInventoryProfit {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (d c h : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i) {D : ι → Ω → ℝ}
    (hind : IsPossibilisticIndepFamily Pos D)
    (hInt : ∀ i, IsParametricIntegrable Pos (1 - lam) (fun ω ↦ 1 / D i ω))
    (hE : ∀ i, 0 < parametricExpectation Pos (1 - lam) (fun ω ↦ 1 / D i ω)) :
    let xStar := inventoryOptOrder Pos (1 - lam) d h D
    (∀ i, 0 ≤ xStar i) ∧
      IsMaxOn (fun x ↦ parametricExpectation Pos lam (totalInventoryProfit d c h x D))
        {x | ∀ i, 0 ≤ x i} xStar ∧
      ∀ x : ι → ℝ,
        parametricExpectation Pos lam (totalInventoryProfit d c h x D) =
          parametricExpectation Pos lam (totalInventoryProfit d c h xStar D) ↔ x = xStar := by
  dsimp only
  have hobj : ∀ x, parametricExpectation Pos lam (totalInventoryProfit d c h x D) =
      reducedInventoryObjective Pos (1 - lam) d c h D x := fun x ↦
    parametricExpectation_totalInventoryProfit Pos h0 h1 d c h x (fun i ↦ (hh i).le) hind hInt
  simp_rw [hobj]
  obtain ⟨hf, hmax, huniq⟩ := isMaxOn_reducedInventoryObjective Pos (1 - lam) d c h D hd hh hE
  exact ⟨hf, hmax, fun x ↦ (huniq x).2⟩

end Section4InventoryModel

section Section5TrapezoidalSolutions

/-- Proposition 5.1 Eq. (5.1) (`manuscript.tex`, ll. 374–379; `README.md#formalization-notes`, Item
7): for a positive
trapezoidal fuzzy variable `D = (r₁, r₂, r₃, r₄)` with non-degenerate side ramps
`0 < r₁ < r₂ ≤ r₃ < r₄` and `λ ∈ [0, 1]`,
`E_λ(1 / D) = (λ / (r₂ - r₁)) * log (r₂ / r₁) + ((1 - λ) / (r₄ - r₃)) * log (r₄ / r₃)`.
(For degenerate vertical slopes `r₁ = r₂` or `r₃ = r₄`, see
`ProbabilityTheory.parametricExpectation_inv_trapezoidal_general`.) -/
theorem parametricExpectation_inv_trapezoidal_paper {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      (lam / (r₂ - r₁)) * Real.log (r₂ / r₁) + ((1 - lam) / (r₄ - r₃)) * Real.log (r₄ / r₃) :=
  parametricExpectation_inv_trapezoidal Pos h0 h1 hr₁ hr₁₂ hr₂₃ hr₃₄ hdist

/-- Counterexample to applying literal Eq. (5.1) when `r₁ = r₂` and `r₃ = r₄`
(`README.md#formalization-notes`, Item 7):
for the crisp positive trapezoidal variable `D = (2, 2, 2, 2)` (`0 < 2 ≤ 2 ≤ 2 ≤ 2`), the true
reciprocal expectation is `E_λ(1 / D) = 1 / 2` for every `λ ∈ [0, 1]`, whereas the unguarded
quotient expression `(λ / (2 - 2)) * log(2 / 2) + ((1 - λ) / (2 - 2)) * log(2 / 2)` evaluates to
`0` under real division/logarithm totalization (`1 / 2 ≠ 0`). -/
theorem not_parametricExpectation_inv_degenerate_eq_div_zero :
    let μ := FuzzySet.generalTrapezoidalMembership 2 2 2 2
    let hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership 2 2 2 2 Set.univ
    let hnorm := FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
      (r₁ := 2) (r₂ := 2) (r₃ := 2) (r₄ := 2) le_rfl
    let Pos := CompletePossibilityMeasure.ofDistribution μ hunit hnorm
    ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      parametricExpectation Pos lam (fun x ↦ 1 / x) = 1 / 2 ∧
      parametricExpectation Pos lam (fun x ↦ 1 / x) ≠
        (lam / ((2 : ℝ) - 2)) * Real.log ((2 : ℝ) / 2) +
          ((1 - lam) / ((2 : ℝ) - 2)) * Real.log ((2 : ℝ) / 2) := by
  dsimp only
  let μ := FuzzySet.generalTrapezoidalMembership 2 2 2 2
  let hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership 2 2 2 2 Set.univ
  let hnorm := FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
    (r₁ := 2) (r₂ := 2) (r₃ := 2) (r₄ := 2) le_rfl
  let Pos := CompletePossibilityMeasure.ofDistribution μ hunit hnorm
  have hdist : IsPossibilityDistribution Pos id μ :=
    isPossibilityDistribution_ofDistribution_id μ hunit hnorm
  intro lam hlam
  have hval : parametricExpectation Pos lam (fun x ↦ 1 / x) = 1 / 2 := by
    have hg := parametricExpectation_inv_trapezoidal_general Pos hlam.1 hlam.2
      (by norm_num) le_rfl le_rfl le_rfl hdist
    simp only [id_eq, invLogMean_self] at hg
    linarith
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- Corollary 5.2 Eq. (5.4) (`manuscript.tex`, ll. 429–435): credibilistic reciprocal expected
value `E_C(1 / D)` for a non-degenerate positive trapezoidal fuzzy number
`0 < r₁ < r₂ ≤ r₃ < r₄`. -/
theorem credibilityExpectation_inv_trapezoidal_paper {Ω : Type*}
    (Pos : CompletePossibilityMeasure Ω)
    {D : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃)
    (hr₃₄ : r₃ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    credibilityExpectation Pos (fun ω ↦ 1 / D ω) =
      (1 / (2 * (r₂ - r₁))) * Real.log (r₂ / r₁) +
        (1 / (2 * (r₄ - r₃))) * Real.log (r₄ / r₃) :=
  credibilityExpectation_inv_trapezoidal Pos hr₁ hr₁₂ hr₂₃ hr₃₄ hdist

/-- Remark 5.3 Eq. (5.5) (`manuscript.tex`, ll. 441–446): for a positive triangular fuzzy variable
`D = (r₁, r₂, r₄)` (`0 < r₁ < r₂ < r₄`, where Eq. 5.5 prints `r₄ - r₃` with `r₂ = r₃`),
`E_λ(1 / D) = (λ / (r₂ - r₁)) * log (r₂ / r₁) + ((1 - λ) / (r₄ - r₂)) * log (r₄ / r₂)`. -/
theorem parametricExpectation_inv_triangular_paper {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {D : Ω → ℝ} {r₁ r₂ r₄ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₄ : r₂ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₂ r₄)) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      (lam / (r₂ - r₁)) * Real.log (r₂ / r₁) + ((1 - lam) / (r₄ - r₂)) * Real.log (r₄ / r₂) :=
  parametricExpectation_inv_trapezoidal Pos h0 h1 hr₁ hr₁₂ le_rfl hr₂₄ hdist

/-- Credibilistic triangular reciprocal expectation Eq. (5.6) (`manuscript.tex`, l. 450):
`E_C(1 / D) = (1 / (2 * (r₂ - r₁))) * log (r₂ / r₁) + (1 / (2 * (r₄ - r₂))) * log (r₄ / r₂)`. -/
theorem credibilityExpectation_inv_triangular_paper {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {D : Ω → ℝ} {r₁ r₂ r₄ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₄ : r₂ < r₄)
    (hdist : IsPossibilityDistribution Pos D (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₂ r₄)) :
    credibilityExpectation Pos (fun ω ↦ 1 / D ω) =
      (1 / (2 * (r₂ - r₁))) * Real.log (r₂ / r₁) +
        (1 / (2 * (r₄ - r₂))) * Real.log (r₄ / r₂) :=
  credibilityExpectation_inv_trapezoidal Pos hr₁ hr₁₂ le_rfl hr₂₄ hdist

/-- Remark 5.4 (`manuscript.tex`, ll. 452–463): in the spread parametrization
`D = (a - α, a, b, b + β)` with `a ≤ b` and `0 < α, 0 < β`, the membership function on the left and
right ramps matches `1 - (a - x) / α` and `1 - (x - b) / β`. -/
theorem generalTrapezoidalMembership_spread_eq {a b α β : ℝ} (hab : a ≤ b) (hα : 0 < α)
    (hβ : 0 < β) :
    (∀ x ∈ Set.Icc (a - α) a,
      FuzzySet.generalTrapezoidalMembership (a - α) a b (b + β) x = 1 - (a - x) / α) ∧
    (∀ x ∈ Set.Icc a b,
      FuzzySet.generalTrapezoidalMembership (a - α) a b (b + β) x = 1) ∧
    (∀ x ∈ Set.Icc b (b + β),
      FuzzySet.generalTrapezoidalMembership (a - α) a b (b + β) x = 1 - (x - b) / β) := by
  refine ⟨fun x hx ↦ ?_,
    fun x hx ↦ FuzzySet.generalTrapezoidalMembership_of_mem_Icc hx, fun x hx ↦ ?_⟩
  · rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_left (by linarith) hab hx]
    field_simp [hα.ne']; ring
  · rw [FuzzySet.generalTrapezoidalMembership_of_mem_Icc_right hab (by linarith) hx]
    field_simp [hβ.ne']; ring

/-- Remark 5.4 Eq. (5.7) (`manuscript.tex`, l. 476): for a spread-parametrized trapezoidal fuzzy
number `D = (a - α, a, b, b + β)` with `0 < a - α`, `a ≤ b`, `0 < α`, `0 < β`, and `λ ∈ [0, 1]`,
`E_λ(1 / D) = (λ / α) * log (a / (a - α)) + ((1 - λ) / β) * log ((b + β) / b)`. -/
theorem parametricExpectation_inv_spreadTrapezoidal {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {D : Ω → ℝ} {a b α β : ℝ}
    (haα : 0 < a - α) (hab : a ≤ b) (hα : 0 < α) (hβ : 0 < β)
    (hdist : IsPossibilityDistribution Pos D
      (FuzzySet.generalTrapezoidalMembership (a - α) a b (b + β))) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      (lam / α) * Real.log (a / (a - α)) + ((1 - lam) / β) * Real.log ((b + β) / b) := by
  rw [parametricExpectation_inv_trapezoidal Pos h0 h1 haα (by linarith) hab (by linarith) hdist]
  have h1' : a - (a - α) = α := by ring
  have h2' : b + β - b = β := by ring
  rw [h1', h2']

/-- Remark 5.5 Eq. (5.8) (`manuscript.tex`, l. 483): for a spread-parametrized triangular fuzzy
number `D = (a - α, a, a + β)` with `0 < a - α`, `0 < α`, `0 < β`, and `λ ∈ [0, 1]`,
`E_λ(1 / D) = (λ / α) * log (a / (a - α)) + ((1 - λ) / β) * log ((a + β) / a)`. -/
theorem parametricExpectation_inv_spreadTriangular {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {D : Ω → ℝ} {a α β : ℝ}
    (haα : 0 < a - α) (hα : 0 < α) (hβ : 0 < β)
    (hdist : IsPossibilityDistribution Pos D
      (FuzzySet.generalTrapezoidalMembership (a - α) a a (a + β))) :
    parametricExpectation Pos lam (fun ω ↦ 1 / D ω) =
      (lam / α) * Real.log (a / (a - α)) + ((1 - lam) / β) * Real.log ((a + β) / a) :=
  parametricExpectation_inv_spreadTrapezoidal Pos h0 h1 haα le_rfl hα hβ hdist

/-- Closed-form optimal order quantity Eq. (5.9) (`manuscript.tex`, l. 500) for trapezoidal demand
`(a - α, a, b, b + β)`:
`d / (h * ((λ / α) * log (a / (a - α)) + ((1 - λ) / β) * log ((b + β) / b)))`. -/
noncomputable def trapezoidalOptOrder (lam d h a b α β : ℝ) : ℝ :=
  d / (h * ((lam / α) * Real.log (a / (a - α)) + ((1 - lam) / β) * Real.log ((b + β) / b)))

/-- Definitional unfolding of `trapezoidalOptOrder`. -/
lemma trapezoidalOptOrder_def (lam d h a b α β : ℝ) :
    trapezoidalOptOrder lam d h a b α β =
      d / (h * ((lam / α) * Real.log (a / (a - α)) +
        ((1 - lam) / β) * Real.log ((b + β) / b))) := rfl

/-- Closed-form optimal order quantity Eq. (5.10) (`manuscript.tex`, l. 515) for triangular demand
`(a - α, a, a + β)`:
`d / (h * ((λ / α) * log (a / (a - α)) + ((1 - λ) / β) * log ((a + β) / a)))`. -/
noncomputable def triangularOptOrder (lam d h a α β : ℝ) : ℝ :=
  trapezoidalOptOrder lam d h a a α β

/-- Definitional unfolding of `triangularOptOrder`. -/
lemma triangularOptOrder_def (lam d h a α β : ℝ) :
    triangularOptOrder lam d h a α β =
      d / (h * ((lam / α) * Real.log (a / (a - α)) +
        ((1 - lam) / β) * Real.log ((a + β) / a))) := rfl

/-- Theorem 5.6 Eq. (5.9) (`manuscript.tex`, ll. 496–510): when the demands `D_i` are positive
spread-parametrized trapezoidal fuzzy numbers `(a_i - α_i, a_i, b_i, b_i + β_i)` (`0 < a_i - α_i`,
`a_i ≤ b_i`, `0 < α_i`, `0 < β_i`) and `d_i ≥ 0`, `h_i > 0`, `λ ∈ [0, 1]`, the optimal order vector
`x^*` of Problem (4.6) equals `fun i ↦ trapezoidalOptOrder lam (d i) (h i) (a i) (b i) (α i) (β i)`
and is the unique global maximizer of `reducedInventoryObjective` on `{x | ∀ i, 0 ≤ x i}`. -/
theorem inventoryOptOrder_eq_trapezoidalOptOrder {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (d c h a b α β : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i)
    (haα : ∀ i, 0 < a i - α i) (hab : ∀ i, a i ≤ b i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    {D : ι → Ω → ℝ}
    (hdist : ∀ i, IsPossibilityDistribution Pos (D i)
      (FuzzySet.generalTrapezoidalMembership (a i - α i) (a i) (b i) (b i + β i))) :
    let xStar := fun i ↦ trapezoidalOptOrder lam (d i) (h i) (a i) (b i) (α i) (β i)
    inventoryOptOrder Pos lam d h D = xStar ∧
      (∀ i, 0 ≤ xStar i) ∧
      IsMaxOn (reducedInventoryObjective Pos lam d c h D) {x | ∀ i, 0 ≤ x i} xStar ∧
      ∀ x : ι → ℝ,
        reducedInventoryObjective Pos lam d c h D x =
          reducedInventoryObjective Pos lam d c h D xStar ↔ x = xStar := by
  dsimp only
  have heq : inventoryOptOrder Pos lam d h D =
      fun i ↦ trapezoidalOptOrder lam (d i) (h i) (a i) (b i) (α i) (β i) := by
    ext i
    rw [inventoryOptOrder_apply, trapezoidalOptOrder_def,
      parametricExpectation_inv_spreadTrapezoidal Pos h0 h1 (haα i) (hab i) (hα i) (hβ i)
        (hdist i)]
  have hE : ∀ i, 0 < parametricExpectation Pos lam (fun ω ↦ 1 / D i ω) := fun i ↦
    parametricExpectation_inv_trapezoidal_pos Pos h0 h1 (haα i) (by linarith [hα i]) (hab i)
      (by linarith [hβ i]) (hdist i)
  obtain ⟨hf, hmax, huniq⟩ := isMaxOn_reducedInventoryObjective Pos lam d c h D hd hh hE
  rw [heq] at hf hmax huniq
  exact ⟨heq, hf, hmax, fun x ↦ (huniq x).2⟩

/-- Corollary 5.7 Eq. (5.10) (`manuscript.tex`, ll. 512–522): when the demands `D_i` are positive
spread-parametrized triangular fuzzy numbers `(a_i - α_i, a_i, a_i + β_i)` (`0 < a_i - α_i`,
`0 < α_i`, `0 < β_i`) and `d_i ≥ 0`, `h_i > 0`, `λ ∈ [0, 1]`, the unique optimal order vector of
Problem (4.6) (and of Problem 4.3 at `1 - λ`, or literally at `λ = 1 / 2`) equals
`fun i ↦ triangularOptOrder lam (d i) (h i) (a i) (α i) (β i)`. -/
theorem inventoryOptOrder_eq_triangularOptOrder {ι Ω : Type*} [Fintype ι]
    (Pos : CompletePossibilityMeasure Ω) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (d c h a α β : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i)
    (haα : ∀ i, 0 < a i - α i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    {D : ι → Ω → ℝ}
    (hdist : ∀ i, IsPossibilityDistribution Pos (D i)
      (FuzzySet.generalTrapezoidalMembership (a i - α i) (a i) (a i) (a i + β i))) :
    let xStar := fun i ↦ triangularOptOrder lam (d i) (h i) (a i) (α i) (β i)
    inventoryOptOrder Pos lam d h D = xStar ∧
      (∀ i, 0 ≤ xStar i) ∧
      IsMaxOn (reducedInventoryObjective Pos lam d c h D) {x | ∀ i, 0 ≤ x i} xStar ∧
      ∀ x : ι → ℝ,
        reducedInventoryObjective Pos lam d c h D x =
          reducedInventoryObjective Pos lam d c h D xStar ↔ x = xStar :=
  inventoryOptOrder_eq_trapezoidalOptOrder Pos h0 h1 d c h a a α β hd hh haα (fun _ ↦ le_rfl)
    hα hβ hdist

private lemma log_ratio_pos_of_spread {a α : ℝ} (haα : 0 < a - α) (hα : 0 < α) :
    0 < Real.log (a / (a - α)) :=
  Real.log_pos ((one_lt_div haα).mpr (by linarith))

private lemma log_upper_ratio_pos_of_spread {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) :
    0 < Real.log ((b + β) / b) :=
  Real.log_pos ((one_lt_div hb).mpr (by linarith))

/-- Pessimistic specialization `λ = 1 / 3`, Eq. (5.11) (`manuscript.tex`, l. 528):
`trapezoidalOptOrder (1 / 3) d h a b α β =
  (3 * d) / (h * ((1 / α) * log (a / (a - α)) + (2 / β) * log ((b + β) / b)))`. -/
theorem trapezoidalOptOrder_one_third {d h a b α β : ℝ} (hh : 0 < h) (haα : 0 < a - α)
    (hab : a ≤ b) (hα : 0 < α) (hβ : 0 < β) :
    trapezoidalOptOrder (1 / 3) d h a b α β =
      (3 * d) / (h * ((1 / α) * Real.log (a / (a - α)) + (2 / β) * Real.log ((b + β) / b))) := by
  rw [trapezoidalOptOrder_def]
  have hb : 0 < b := (by linarith : 0 < a).trans_le hab
  have hlog1 := log_ratio_pos_of_spread haα hα
  have hlog2 := log_upper_ratio_pos_of_spread hb hβ
  have hden1 : (1 / 3 / α) * Real.log (a / (a - α)) +
      ((1 - 1 / 3) / β) * Real.log ((b + β) / b) ≠ 0 := by positivity
  have hden2 : (1 / α) * Real.log (a / (a - α)) + (2 / β) * Real.log ((b + β) / b) ≠ 0 := by
    positivity
  field_simp [hh.ne', hα.ne', hβ.ne', hden1, hden2]
  ring

/-- Credibilistic specialization `λ = 1 / 2`, Eq. (5.12) (`manuscript.tex`, l. 532):
`trapezoidalOptOrder (1 / 2) d h a b α β =
  (2 * d) / (h * ((1 / α) * log (a / (a - α)) + (1 / β) * log ((b + β) / b)))`. -/
theorem trapezoidalOptOrder_one_half {d h a b α β : ℝ} (hh : 0 < h) (haα : 0 < a - α)
    (hab : a ≤ b) (hα : 0 < α) (hβ : 0 < β) :
    trapezoidalOptOrder (1 / 2) d h a b α β =
      (2 * d) / (h * ((1 / α) * Real.log (a / (a - α)) + (1 / β) * Real.log ((b + β) / b))) := by
  rw [trapezoidalOptOrder_def]
  have hb : 0 < b := (by linarith : 0 < a).trans_le hab
  have hlog1 := log_ratio_pos_of_spread haα hα
  have hlog2 := log_upper_ratio_pos_of_spread hb hβ
  have hden1 : (1 / 2 / α) * Real.log (a / (a - α)) +
      ((1 - 1 / 2) / β) * Real.log ((b + β) / b) ≠ 0 := by positivity
  have hden2 : (1 / α) * Real.log (a / (a - α)) + (1 / β) * Real.log ((b + β) / b) ≠ 0 := by
    positivity
  field_simp [hh.ne', hα.ne', hβ.ne', hden1, hden2]
  ring

/-- Optimistic specialization `λ = 2 / 3`, Eq. (5.13) (`manuscript.tex`, l. 536):
`trapezoidalOptOrder (2 / 3) d h a b α β =
  (3 * d) / (h * ((2 / α) * log (a / (a - α)) + (1 / β) * log ((b + β) / b)))`. -/
theorem trapezoidalOptOrder_two_thirds {d h a b α β : ℝ} (hh : 0 < h) (haα : 0 < a - α)
    (hab : a ≤ b) (hα : 0 < α) (hβ : 0 < β) :
    trapezoidalOptOrder (2 / 3) d h a b α β =
      (3 * d) / (h * ((2 / α) * Real.log (a / (a - α)) + (1 / β) * Real.log ((b + β) / b))) := by
  rw [trapezoidalOptOrder_def]
  have hb : 0 < b := (by linarith : 0 < a).trans_le hab
  have hlog1 := log_ratio_pos_of_spread haα hα
  have hlog2 := log_upper_ratio_pos_of_spread hb hβ
  have hden1 : (2 / 3 / α) * Real.log (a / (a - α)) +
      ((1 - 2 / 3) / β) * Real.log ((b + β) / b) ≠ 0 := by positivity
  have hden2 : (2 / α) * Real.log (a / (a - α)) + (1 / β) * Real.log ((b + β) / b) ≠ 0 := by
    positivity
  field_simp [hh.ne', hα.ne', hβ.ne', hden1, hden2]
  ring

/-- Constructive intended-domain non-vacuity theorem: for **any** finite nonempty item set `ι` and
any inventory parameters `c_i ≥ 0`, `d_i ≥ 0`, `h_i > 0` with spread trapezoidal demand parameters
`0 < a_i - α_i`, `a_i ≤ b_i`, `0 < α_i`, `0 < β_i`, the product space `ι → ℝ` equipped with
`trapezoidalProductMeasure` and `clampedTrapezoidalFamily` jointly satisfies all hypotheses of
Sections 4 and 5 (pointwise strict positivity `D_i(ω) > 0`, exact trapezoidal distributions, mutual
possibilistic independence, $m_\lambda$-integrability, closed-form optimal solution Eq. 5.9, and
unique global maximization). -/
theorem exists_trapezoidalInventoryRealization {ι : Type*} [Fintype ι] [Nonempty ι]
    (d c h a b α β : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i)
    (haα : ∀ i, 0 < a i - α i) (hab : ∀ i, a i ≤ b i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∃ (Pos : CompletePossibilityMeasure (ι → ℝ)) (D : ι → (ι → ℝ) → ℝ),
      (∀ i ω, 0 < D i ω) ∧
      IsPossibilisticIndepFamily Pos D ∧
      (∀ i, IsPossibilityDistribution Pos (D i)
        (FuzzySet.generalTrapezoidalMembership (a i - α i) (a i) (b i) (b i + β i))) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let xStar := fun i ↦ trapezoidalOptOrder lam (d i) (h i) (a i) (b i) (α i) (β i)
        inventoryOptOrder Pos lam d h D = xStar ∧
        IsMaxOn (reducedInventoryObjective Pos lam d c h D) {x | ∀ i, 0 ≤ x i} xStar := by
  let Pos := trapezoidalProductMeasure (fun i ↦ a i - α i) a b (fun i ↦ b i + β i) hab
  let D := clampedTrapezoidalFamily (fun i ↦ a i - α i)
  have hdist : ∀ i, IsPossibilityDistribution Pos (D i)
      (FuzzySet.generalTrapezoidalMembership (a i - α i) (a i) (b i) (b i + β i)) := fun i ↦
    isPossibilityDistribution_clampedTrapezoidalFamily haα
      (fun j ↦ by linarith [hα j]) hab i
  refine ⟨Pos, D, fun i ω ↦ clampedTrapezoidalFamily_pos (r₁ := fun j ↦ a j - α j) (haα i) ω,
    isPossibilisticIndepFamily_clampedTrapezoidalFamily hab, hdist, fun lam hlam ↦ ?_⟩
  obtain ⟨heq, -, hmax, -⟩ := inventoryOptOrder_eq_trapezoidalOptOrder Pos hlam.1 hlam.2
    d c h a b α β hd hh haα hab hα hβ hdist
  exact ⟨heq, hmax⟩

end Section5TrapezoidalSolutions

section Section8Appendix

/-- Lemma 8.1 (`manuscript.tex`, ll. 688–694): for any trapezoidal fuzzy variable
`ξ = (r₁, r₂, r₃, r₄)` (`r₁ ≤ r₂ ≤ r₃ ≤ r₄`) and parameters `0 ≤ λ₁ ≤ λ₂ ≤ 1`,
`E_{λ₁}(ξ) ≤ E_{λ₂}(ξ)`. -/
theorem parametricExpectation_trapezoidal_mono_param {Ω : Type*}
    (Pos : CompletePossibilityMeasure Ω)
    {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) (h1 : lam₂ ≤ 1)
    {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam₁ ξ ≤ parametricExpectation Pos lam₂ ξ :=
  parametricExpectation_mono_param Pos h12
    (isParametricIntegrable_trapezoidal Pos h0 (h12.trans h1) hr₁₂ hr₂₃ hr₃₄ hdist)
    (isParametricIntegrable_trapezoidal Pos (h0.trans h12) h1 hr₁₂ hr₂₃ hr₃₄ hdist)

/-- Proposition 8.2 (`manuscript.tex`, ll. 701–722): when the demands `D_i` are positive trapezoidal
fuzzy variables `(r₁ i, r₂ i, r₃ i, r₄ i)` (`0 < r₁ i ≤ r₂ i ≤ r₃ i ≤ r₄ i`) with `d_i ≥ 0` and
`h_i > 0`, `0 ≤ λ₁ ≤ λ₂ ≤ 1` implies `x_i^*(λ₂) ≤ x_i^*(λ₁)` (`x_i^* ≥ y_i^*`) for every item `i`.
Note that the proof uses `parametricExpectation_inv_trapezoidal_mono_param` directly on `1 / D_i`
(since `1 / D_i` is not itself trapezoidal), establishing `x_i^* - y_i^* =
(d_i / h_i) * (1 / E_{λ₁}(1 / D_i) - 1 / E_{λ₂}(1 / D_i)) ≥ 0`. -/
theorem inventoryOptOrder_trapezoidal_anti_param {ι Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) (h1 : lam₂ ≤ 1)
    (d h r₁ r₂ r₃ r₄ : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hh : ∀ i, 0 < h i)
    (hr₁ : ∀ i, 0 < r₁ i) (hr₁₂ : ∀ i, r₁ i ≤ r₂ i) (hr₂₃ : ∀ i, r₂ i ≤ r₃ i)
    (hr₃₄ : ∀ i, r₃ i ≤ r₄ i) {D : ι → Ω → ℝ}
    (hdist : ∀ i, IsPossibilityDistribution Pos (D i)
      (FuzzySet.generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i))) (i : ι) :
    inventoryOptOrder Pos lam₂ d h D i ≤ inventoryOptOrder Pos lam₁ d h D i := by
  rw [inventoryOptOrder_apply, inventoryOptOrder_apply]
  have hE₁ : 0 < parametricExpectation Pos lam₁ (fun ω ↦ 1 / D i ω) :=
    parametricExpectation_inv_trapezoidal_pos Pos h0 (h12.trans h1)
      (hr₁ i) (hr₁₂ i) (hr₂₃ i) (hr₃₄ i) (hdist i)
  have hmono : parametricExpectation Pos lam₁ (fun ω ↦ 1 / D i ω) ≤
      parametricExpectation Pos lam₂ (fun ω ↦ 1 / D i ω) :=
    parametricExpectation_inv_trapezoidal_mono_param Pos h0 h12 h1
      (hr₁ i) (hr₁₂ i) (hr₂₃ i) (hr₃₄ i) (hdist i)
  exact div_le_div_of_nonneg_left (hd i) (mul_pos (hh i) hE₁)
    (mul_le_mul_of_nonneg_left hmono (hh i).le)

/-- Strict comparative statics strengthening Proposition 8.2 (used in Remark 6.1, l. 656): whenever
`d_i > 0`, `h_i > 0`, `r₁ i < r₄ i`, and `0 ≤ λ₁ < λ₂ ≤ 1`, the optimal order quantity strictly
decreases: `x_i^*(λ₂) < x_i^*(λ₁)`. -/
theorem inventoryOptOrder_trapezoidal_strictAnti_param {ι Ω : Type*}
    (Pos : CompletePossibilityMeasure Ω)
    {lam₁ lam₂ : ℝ} (h0 : 0 ≤ lam₁) (hlt : lam₁ < lam₂) (h1 : lam₂ ≤ 1)
    (d h r₁ r₂ r₃ r₄ : ι → ℝ) (hd : ∀ i, 0 < d i) (hh : ∀ i, 0 < h i)
    (hr₁ : ∀ i, 0 < r₁ i) (hr₁₂ : ∀ i, r₁ i ≤ r₂ i) (hr₂₃ : ∀ i, r₂ i ≤ r₃ i)
    (hr₃₄ : ∀ i, r₃ i ≤ r₄ i) (hnc : ∀ i, r₁ i < r₄ i) {D : ι → Ω → ℝ}
    (hdist : ∀ i, IsPossibilityDistribution Pos (D i)
      (FuzzySet.generalTrapezoidalMembership (r₁ i) (r₂ i) (r₃ i) (r₄ i))) (i : ι) :
    inventoryOptOrder Pos lam₂ d h D i < inventoryOptOrder Pos lam₁ d h D i := by
  rw [inventoryOptOrder_apply, inventoryOptOrder_apply]
  have hE₁ : 0 < parametricExpectation Pos lam₁ (fun ω ↦ 1 / D i ω) :=
    parametricExpectation_inv_trapezoidal_pos Pos h0 (hlt.le.trans h1)
      (hr₁ i) (hr₁₂ i) (hr₂₃ i) (hr₃₄ i) (hdist i)
  have hstrict : parametricExpectation Pos lam₁ (fun ω ↦ 1 / D i ω) <
      parametricExpectation Pos lam₂ (fun ω ↦ 1 / D i ω) :=
    parametricExpectation_inv_trapezoidal_strictMono_param Pos h0 hlt h1
      (hr₁ i) (hr₁₂ i) (hr₂₃ i) (hr₃₄ i) (hnc i) (hdist i)
  exact div_lt_div_of_pos_left (hd i) (mul_pos (hh i) hE₁)
    (mul_lt_mul_of_pos_left hstrict (hh i))

end Section8Appendix

end Papers.arxiv_2408_02700
