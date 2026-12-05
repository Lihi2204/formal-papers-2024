module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
   "Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
   arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_14719/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.InactiveConstraint
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_14719.MultistageSetting

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multistage Portfolio Optimisation and Transient Intertemporal Sensitivity

Formalization of Section 4.2 (`Portfolio Optimisation`, Equation (10) ) of Egon
Peršak and Miguel F. Anjos, *"Decision-Focused Forecasting: A Differentiable Multistage
Optimisation Architecture"*, `arXiv:2405.14719`:

1. **Benchmark parameters, equally weighted portfolio, and no-shorting simplex**:
   `PortfolioParams`, `IsValidPortfolioParams`, the five-asset seven-day benchmark
   `portfolioDefaultParams` (`n = 5`, `h = 7`, `l = 21`, `γ = 1 / 2`, `Λ = 1 / 5`), equally
   weighted portfolio `ewpWeights`, and no-shorting / no-leverage simplex `portfolioSimplexSet`.
2. **Turnover-constrained $h$-stage feasibility, compactness, and recourse**:
   `portfolioStageSet`, `portfolioTurnoverConstraint`, `portfolioFeasibleSet`, convexity,
   compactness, constant-trajectory non-emptiness, and relatively complete recourse.
3. **Equation (10) planning objective, strict convexity, and unique optimizer**:
   `portfolioPlanningObj` rewritten as a stagewise sum of `Optimization.qpObj`, strict
   convexity `strictConvexOn_portfolioPlanningObj`, and existence + uniqueness
   `existsUnique_portfolioPlanningOpt`.
4. **Decoupled non-intertemporality and transient slackness insensitivity**:
   without `‖Δ_i‖₂ ≤ Λ`, `portfolioDecoupledOptSol` is independent of `sInit` with zero Fréchet
   derivative; under strict turnover slackness,
   `Optimization.hasFDerivAt_zero_of_strictConvexOn_isStrictlySlackAt` yields local constancy and
   zero intertemporal sensitivity `fderiv ℝ (portfolioOptSol ...) s₀ = 0`.
5. **Active-turnover intertemporal sensitivity witness**:
   concrete two-asset single-stage instance (`n = 2`, `h = 1`, `γ = 1 / 2`, `Λ = 1 / 5`, `Σ = I`)
   from `sInit = (1 / 2, 1 / 2)` with `θHat 0 = (2, 0)` where `‖s*_0 - sInit‖ = 1 / 5` is binding
   and the exact closed-form boundary minimizer has non-zero Fréchet derivative with respect to
   `sInit`.

## Main declarations

- `Papers.arxiv_2405_14719.PortfolioParams`, `Papers.arxiv_2405_14719.IsValidPortfolioParams`,
  `Papers.arxiv_2405_14719.portfolioDefaultParams`,
  `Papers.arxiv_2405_14719.isValidPortfolioParams_default`,
  `Papers.arxiv_2405_14719.ewpWeights`, `Papers.arxiv_2405_14719.portfolioSimplexSet`,
  `Papers.arxiv_2405_14719.ewpWeights_mem_portfolioSimplexSet`.
- `Papers.arxiv_2405_14719.portfolioStageSet`,
  `Papers.arxiv_2405_14719.portfolioTurnoverConstraint`,
  `Papers.arxiv_2405_14719.portfolioFeasibleSet`,
  `Papers.arxiv_2405_14719.convex_portfolioFeasibleSet`,
  `Papers.arxiv_2405_14719.isCompact_portfolioFeasibleSet`,
  `Papers.arxiv_2405_14719.nonempty_portfolioFeasibleSet`,
  `Papers.arxiv_2405_14719.hasRelativelyCompleteRecourseOn_portfolioStageSet`.
- `Papers.arxiv_2405_14719.portfolioPlanningObj`,
  `Papers.arxiv_2405_14719.strictConvexOn_portfolioPlanningObj`,
  `Papers.arxiv_2405_14719.portfolioOptSol`,
  `Papers.arxiv_2405_14719.existsUnique_portfolioPlanningOpt`.
- `Papers.arxiv_2405_14719.portfolioDecoupledFeasibleSet`,
  `Papers.arxiv_2405_14719.portfolioDecoupledOptSol`,
  `Papers.arxiv_2405_14719.portfolioDecoupledOptSol_independent_of_sInit`,
  `Papers.arxiv_2405_14719.fderiv_portfolioDecoupledOptSol_state_eq_zero`,
  `Papers.arxiv_2405_14719.fderiv_portfolioOptSol_state_eq_zero_of_strictlySlack`.
- `Papers.arxiv_2405_14719.portfolio_active_turnover_intertemporal_witness`.

## Source correspondence

In `main.tex`:
- Section 4.2 (`Portfolio Optimisation`, ): `PortfolioParams`,
  `IsValidPortfolioParams`, `portfolioDefaultParams`, `ewpWeights`, `portfolioSimplexSet`,
  `portfolioFeasibleSet`, `portfolioPlanningObj`, `strictConvexOn_portfolioPlanningObj`,
  `portfolioOptSol`, `existsUnique_portfolioPlanningOpt`, `portfolioDecoupledOptSol`,
  `portfolioDecoupledOptSol_independent_of_sInit`,
  `fderiv_portfolioOptSol_state_eq_zero_of_strictlySlack`, and
  `portfolio_active_turnover_intertemporal_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2405_14719

/-! ### 1. Benchmark Parameters, Equally Weighted Portfolio, and Simplex Constraints -/

section PortfolioSetup

/-- Hyperparameters for the $n$-asset multistage portfolio optimisation task: planning horizon
`h`, lookback horizon `lookback`, variance penalty `gamma`, Euclidean turnover bound `turnBound`,
and covariance matrix `cov`. -/
structure PortfolioParams (n : ℕ) where
  /-- Planning horizon $h$. -/
  h : ℕ
  /-- Contextual lookback horizon $l$. -/
  lookback : ℕ
  /-- Quadratic portfolio variance penalty $\gamma$. -/
  gamma : ℝ
  /-- Euclidean step-wise turnover limit $\Lambda$. -/
  turnBound : ℝ
  /-- Positive-definite asset return covariance matrix $\Sigma$. -/
  cov : Matrix (Fin n) (Fin n) ℝ

/-- Validity predicate for `PortfolioParams`. -/
def IsValidPortfolioParams {n : ℕ} (p : PortfolioParams n) : Prop :=
  0 < p.h ∧ 0 < p.lookback ∧ 0 < p.gamma ∧ 0 < p.turnBound ∧ p.cov.PosDef

theorem isValidPortfolioParams_def {n : ℕ} (p : PortfolioParams n) :
    IsValidPortfolioParams p =
      (0 < p.h ∧ 0 < p.lookback ∧ 0 < p.gamma ∧ 0 < p.turnBound ∧ p.cov.PosDef) := rfl

@[simp, grind =]
lemma isValidPortfolioParams_iff {n : ℕ} {p : PortfolioParams n} :
    IsValidPortfolioParams p ↔
      0 < p.h ∧ 0 < p.lookback ∧ 0 < p.gamma ∧ 0 < p.turnBound ∧ p.cov.PosDef := Iff.rfl

/-- Section 4.2 benchmark hyperparameters (`n = 5`, `h = 7`, `l = 21`, `γ = 1 / 2`, `Λ = 1 / 5`,
`cov = 1`). -/
noncomputable def portfolioDefaultParams : PortfolioParams 5 where
  h := 7
  lookback := 21
  gamma := 1 / 2
  turnBound := 1 / 5
  cov := 1

/-- `portfolioDefaultParams` satisfies `IsValidPortfolioParams`. -/
theorem isValidPortfolioParams_default : IsValidPortfolioParams portfolioDefaultParams :=
  ⟨by decide, by decide, show (0 : ℝ) < 1 / 2 by norm_num, show (0 : ℝ) < 1 / 5 by norm_num,
    Matrix.PosDef.one⟩

/-- Equally weighted portfolio (`1 / n` on each of the `n` assets). -/
noncomputable def ewpWeights (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ 1 / (n : ℝ))

theorem ewpWeights_def (n : ℕ) :
    ewpWeights n = WithLp.toLp 2 (fun _ : Fin n ↦ 1 / (n : ℝ)) := rfl

@[simp, grind =]
lemma ewpWeights_apply (n : ℕ) (j : Fin n) : ewpWeights n j = 1 / (n : ℝ) := rfl

/-- Single-period no-shorting (`s_j ≥ 0`) and no-leverage (`∑ j, s_j ≤ 1`) simplex set. -/
def portfolioSimplexSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {s | (∀ j, 0 ≤ s j) ∧ ∑ j, s j ≤ 1}

theorem portfolioSimplexSet_def (n : ℕ) :
    portfolioSimplexSet n = {s | (∀ j, 0 ≤ s j) ∧ ∑ j, s j ≤ 1} := rfl

@[simp, grind =]
lemma mem_portfolioSimplexSet_iff {n : ℕ} {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ portfolioSimplexSet n ↔ (∀ j, 0 ≤ s j) ∧ ∑ j, s j ≤ 1 := Iff.rfl

/-- `ewpWeights n` belongs to `portfolioSimplexSet n` for every `n : ℕ`. -/
theorem ewpWeights_mem_portfolioSimplexSet (n : ℕ) :
    ewpWeights n ∈ portfolioSimplexSet n := by
  refine ⟨fun _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg n), ?_⟩
  simp only [ewpWeights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [mul_one_div_cancel hn_pos.ne']

/-- `portfolioSimplexSet n` is convex over `ℝ`. -/
theorem convex_portfolioSimplexSet (n : ℕ) : Convex ℝ (portfolioSimplexSet n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ j, x j + b * ∑ j, y j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

private lemma continuous_euclideanCoord {n : ℕ} (j : Fin n) :
    Continuous fun s : EuclideanSpace ℝ (Fin n) ↦ s j :=
  (continuous_apply j).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- `portfolioSimplexSet n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_portfolioSimplexSet (n : ℕ) : IsClosed (portfolioSimplexSet n) := by
  have heq : portfolioSimplexSet n =
      (⋂ j : Fin n, {s : EuclideanSpace ℝ (Fin n) | 0 ≤ s j}) ∩
        {s : EuclideanSpace ℝ (Fin n) | ∑ j : Fin n, s j ≤ 1} := by
    ext s; simp [portfolioSimplexSet]
  rw [heq]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_euclideanCoord j)).inter
    (isClosed_le (continuous_finsetSum _ fun j _ ↦ continuous_euclideanCoord j) continuous_const)

/-- Every portfolio in `portfolioSimplexSet n` lies in `Metric.closedBall 0 1`. -/
theorem portfolioSimplexSet_subset_closedBall (n : ℕ) :
    portfolioSimplexSet n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖s‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin n, ‖s j‖ ^ 2 ≤ s j := fun j ↦ by
      have hj0 : 0 ≤ s j := hs.1 j
      have hj1 : s j ≤ 1 :=
        (Finset.single_le_sum (fun k _ ↦ hs.1 k) (Finset.mem_univ j)).trans hs.2
      rw [Real.norm_eq_abs, sq_abs]; nlinarith
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans hs.2
  nlinarith [norm_nonneg s]

/-- `portfolioSimplexSet n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_portfolioSimplexSet (n : ℕ) : IsCompact (portfolioSimplexSet n) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
    (isClosed_portfolioSimplexSet n) (portfolioSimplexSet_subset_closedBall n)

end PortfolioSetup

/-! ### 2. Turnover-Constrained Multistage Feasible Set, Compactness, and Recourse -/

section PortfolioFeasibility

/-- Single-stage portfolio constraint set from previous portfolio `sPrev`. -/
def portfolioStageSet (n : ℕ) (turnBound : ℝ) (_ : ℕ)
    (sPrev : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {s | s ∈ portfolioSimplexSet n ∧ ‖s - sPrev‖ ≤ turnBound}

theorem portfolioStageSet_def (n : ℕ) (turnBound : ℝ) (k : ℕ)
    (sPrev : EuclideanSpace ℝ (Fin n)) :
    portfolioStageSet n turnBound k sPrev =
      {s | s ∈ portfolioSimplexSet n ∧ ‖s - sPrev‖ ≤ turnBound} := rfl

@[simp, grind =]
lemma mem_portfolioStageSet_iff {n : ℕ} {turnBound : ℝ} {k : ℕ}
    {sPrev s : EuclideanSpace ℝ (Fin n)} :
    s ∈ portfolioStageSet n turnBound k sPrev ↔
      s ∈ portfolioSimplexSet n ∧ ‖s - sPrev‖ ≤ turnBound := Iff.rfl

/-- Stagewise turnover inequality constraint `‖s_i - s_{i-1}‖ - turnBound ≤ 0`. -/
noncomputable def portfolioTurnoverConstraint (n h : ℕ) (turnBound : ℝ) (i : Fin h)
    (s : Fin h → EuclideanSpace ℝ (Fin n)) (sInit : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖s i - trajPrevState id sInit s i‖ - turnBound

theorem portfolioTurnoverConstraint_def (n h : ℕ) (turnBound : ℝ) (i : Fin h)
    (s : Fin h → EuclideanSpace ℝ (Fin n)) (sInit : EuclideanSpace ℝ (Fin n)) :
    portfolioTurnoverConstraint n h turnBound i s sInit =
      ‖s i - trajPrevState id sInit s i‖ - turnBound := rfl

@[simp, grind =]
lemma portfolioTurnoverConstraint_apply {n h : ℕ} {turnBound : ℝ} {i : Fin h}
    {s : Fin h → EuclideanSpace ℝ (Fin n)} {sInit : EuclideanSpace ℝ (Fin n)} :
    portfolioTurnoverConstraint n h turnBound i s sInit =
      ‖s i - trajPrevState id sInit s i‖ - turnBound := rfl

/-- Turnover-constrained $h$-stage portfolio feasible set in Equation (10). -/
def portfolioFeasibleSet (n h : ℕ) (turnBound : ℝ) (sInit : EuclideanSpace ℝ (Fin n)) :
    Set (Fin h → EuclideanSpace ℝ (Fin n)) :=
  {s | ∀ i : Fin h, s i ∈ portfolioSimplexSet n ∧ ‖s i - trajPrevState id sInit s i‖ ≤ turnBound}

theorem portfolioFeasibleSet_def (n h : ℕ) (turnBound : ℝ) (sInit : EuclideanSpace ℝ (Fin n)) :
    portfolioFeasibleSet n h turnBound sInit =
      {s | ∀ i : Fin h, s i ∈ portfolioSimplexSet n ∧
        ‖s i - trajPrevState id sInit s i‖ ≤ turnBound} := rfl

@[simp, grind =]
lemma mem_portfolioFeasibleSet_iff {n h : ℕ} {turnBound : ℝ}
    {sInit : EuclideanSpace ℝ (Fin n)} {s : Fin h → EuclideanSpace ℝ (Fin n)} :
    s ∈ portfolioFeasibleSet n h turnBound sInit ↔
      ∀ i : Fin h, s i ∈ portfolioSimplexSet n ∧ ‖s i - trajPrevState id sInit s i‖ ≤ turnBound :=
  Iff.rfl

/-- `portfolioFeasibleSet` coincides with `multistageFeasibleSet` for `portfolioStageSet`. -/
theorem portfolioFeasibleSet_eq_multistageFeasibleSet (n h : ℕ) (turnBound : ℝ)
    (sInit : EuclideanSpace ℝ (Fin n)) :
    portfolioFeasibleSet n h turnBound sInit =
      multistageFeasibleSet id (portfolioStageSet n turnBound) sInit 0 h := rfl

/-- Decoupled $h$-stage portfolio feasible set without turnover constraints. -/
def portfolioDecoupledFeasibleSet (n h : ℕ) : Set (Fin h → EuclideanSpace ℝ (Fin n)) :=
  {s | ∀ i : Fin h, s i ∈ portfolioSimplexSet n}

theorem portfolioDecoupledFeasibleSet_def (n h : ℕ) :
    portfolioDecoupledFeasibleSet n h = {s | ∀ i : Fin h, s i ∈ portfolioSimplexSet n} := rfl

@[simp, grind =]
lemma mem_portfolioDecoupledFeasibleSet_iff {n h : ℕ} {s : Fin h → EuclideanSpace ℝ (Fin n)} :
    s ∈ portfolioDecoupledFeasibleSet n h ↔ ∀ i : Fin h, s i ∈ portfolioSimplexSet n := Iff.rfl

/-- `portfolioFeasibleSet` as `Optimization.paramIneqFeasibleSet` over the decoupled simplex set. -/
theorem portfolioFeasibleSet_eq_paramIneqFeasibleSet (n h : ℕ) (turnBound : ℝ)
    (sInit : EuclideanSpace ℝ (Fin n)) :
    portfolioFeasibleSet n h turnBound sInit =
      Optimization.paramIneqFeasibleSet (portfolioDecoupledFeasibleSet n h)
        (portfolioTurnoverConstraint n h turnBound) sInit := by
  ext s
  simp only [mem_portfolioFeasibleSet_iff, Optimization.mem_paramIneqFeasibleSet_iff,
    mem_portfolioDecoupledFeasibleSet_iff, portfolioTurnoverConstraint_apply, sub_nonpos]
  exact ⟨fun hs ↦ ⟨fun i ↦ (hs i).1, fun i ↦ (hs i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-- `portfolioFeasibleSet n h turnBound sInit` is convex over `ℝ`. -/
theorem convex_portfolioFeasibleSet (n h : ℕ) (turnBound : ℝ)
    (sInit : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (portfolioFeasibleSet n h turnBound sInit) := by
  intro x hx y hy a b ha hb hab i
  refine ⟨convex_portfolioSimplexSet n (hx i).1 (hy i).1 ha hb hab, ?_⟩
  have hprev : trajPrevState id sInit (a • x + b • y) i =
      a • trajPrevState id sInit x i + b • trajPrevState id sInit y i :=
    trajPrevState_affine_comb (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      sInit x y hab i
  have hdiff : (a • x + b • y) i - trajPrevState id sInit (a • x + b • y) i =
      a • (x i - trajPrevState id sInit x i) + b • (y i - trajPrevState id sInit y i) := by
    rw [hprev]; simp only [Pi.add_apply, Pi.smul_apply]; module
  rw [hdiff]
  calc ‖a • (x i - trajPrevState id sInit x i) + b • (y i - trajPrevState id sInit y i)‖
      ≤ ‖a • (x i - trajPrevState id sInit x i)‖ + ‖b • (y i - trajPrevState id sInit y i)‖ :=
        norm_add_le _ _
    _ = a * ‖x i - trajPrevState id sInit x i‖ + b * ‖y i - trajPrevState id sInit y i‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * turnBound + b * turnBound :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = turnBound := by rw [← add_mul, hab, one_mul]

private lemma continuous_trajPrevState {n h : ℕ} (sInit : EuclideanSpace ℝ (Fin n)) (i : Fin h) :
    Continuous fun s : Fin h → EuclideanSpace ℝ (Fin n) ↦ trajPrevState id sInit s i := by
  rw [funext (trajPrevState_def id sInit · i)]
  split_ifs with hi
  · exact continuous_const
  · exact continuous_apply _

/-- `portfolioFeasibleSet n h turnBound sInit` is closed. -/
theorem isClosed_portfolioFeasibleSet (n h : ℕ) (turnBound : ℝ)
    (sInit : EuclideanSpace ℝ (Fin n)) :
    IsClosed (portfolioFeasibleSet n h turnBound sInit) := by
  have heq : portfolioFeasibleSet n h turnBound sInit =
      ⋂ i : Fin h, ({s | s i ∈ portfolioSimplexSet n} ∩
        {s | ‖s i - trajPrevState id sInit s i‖ ≤ turnBound}) := by
    ext s; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    ((isClosed_portfolioSimplexSet n).preimage (continuous_apply i)).inter
      (isClosed_le
        (continuous_norm.comp ((continuous_apply i).sub (continuous_trajPrevState sInit i)))
        continuous_const)

/-- `portfolioDecoupledFeasibleSet n h` is compact. -/
theorem isCompact_portfolioDecoupledFeasibleSet (n h : ℕ) :
    IsCompact (portfolioDecoupledFeasibleSet n h) := by
  have heq : portfolioDecoupledFeasibleSet n h =
      Set.univ.pi (fun _ : Fin h ↦ portfolioSimplexSet n) := by
    ext s; simp
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_portfolioSimplexSet n

/-- `portfolioFeasibleSet n h turnBound sInit` is compact. -/
theorem isCompact_portfolioFeasibleSet (n h : ℕ) (turnBound : ℝ)
    (sInit : EuclideanSpace ℝ (Fin n)) :
    IsCompact (portfolioFeasibleSet n h turnBound sInit) :=
  (isCompact_portfolioDecoupledFeasibleSet n h).of_isClosed_subset
    (isClosed_portfolioFeasibleSet n h turnBound sInit) fun _ hs i ↦ (hs i).1

/-- Relatively complete recourse on `portfolioSimplexSet n` when `0 ≤ turnBound`. -/
theorem hasRelativelyCompleteRecourseOn_portfolioStageSet (n : ℕ) {turnBound : ℝ}
    (hturn : 0 ≤ turnBound) :
    HasRelativelyCompleteRecourseOn (portfolioSimplexSet n) id (portfolioStageSet n turnBound) :=
  fun _ s hs ↦ ⟨s, ⟨hs, by simpa using hturn⟩, hs⟩

/-- The constant trajectory `fun _ ↦ sInit` is feasible whenever `0 ≤ turnBound` and
`sInit ∈ portfolioSimplexSet n`. -/
theorem const_mem_portfolioFeasibleSet {n : ℕ} (h : ℕ) {turnBound : ℝ} (hturn : 0 ≤ turnBound)
    {sInit : EuclideanSpace ℝ (Fin n)} (hsInit : sInit ∈ portfolioSimplexSet n) :
    (fun _ : Fin h ↦ sInit) ∈ portfolioFeasibleSet n h turnBound sInit := by
  intro i
  have hprev : trajPrevState id sInit (fun _ : Fin h ↦ sInit) i = sInit := by
    rw [trajPrevState_def]; split_ifs <;> rfl
  refine ⟨hsInit, ?_⟩
  rw [hprev, sub_self, norm_zero]
  exact hturn

/-- `portfolioFeasibleSet n h turnBound sInit` is non-empty for `sInit ∈ portfolioSimplexSet n`
when `0 ≤ turnBound`. -/
theorem nonempty_portfolioFeasibleSet {n : ℕ} (h : ℕ) {turnBound : ℝ} (hturn : 0 ≤ turnBound)
    {sInit : EuclideanSpace ℝ (Fin n)} (hsInit : sInit ∈ portfolioSimplexSet n) :
    (portfolioFeasibleSet n h turnBound sInit).Nonempty :=
  ⟨fun _ ↦ sInit, const_mem_portfolioFeasibleSet h hturn hsInit⟩

end PortfolioFeasibility

/-! ### 3. Equation (10) Planning Objective, Strict Convexity, and Unique Optimizer -/

section PortfolioObjectiveAndOptimizer

/-- Equation (10) multistage portfolio planning objective. -/
noncomputable def portfolioPlanningObj {n h : ℕ} (gamma : ℝ) (cov : Matrix (Fin n) (Fin n) ℝ)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    (s : Fin h → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin h, (-inner ℝ (θHat i) (s i) + gamma * ((s i).ofLp ⬝ᵥ Matrix.mulVec cov (s i).ofLp))

theorem portfolioPlanningObj_def {n h : ℕ} (gamma : ℝ) (cov : Matrix (Fin n) (Fin n) ℝ)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    (s : Fin h → EuclideanSpace ℝ (Fin n)) :
    portfolioPlanningObj gamma cov θHat s =
      ∑ i : Fin h,
        (-inner ℝ (θHat i) (s i) + gamma * ((s i).ofLp ⬝ᵥ Matrix.mulVec cov (s i).ofLp)) := rfl

private lemma euclidean_inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Stagewise reformulation of `portfolioPlanningObj` via `Optimization.qpObj`. -/
theorem portfolioPlanningObj_eq_sum_qpObj {n h : ℕ} (gamma : ℝ) (cov : Matrix (Fin n) (Fin n) ℝ)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    (s : Fin h → EuclideanSpace ℝ (Fin n)) :
    portfolioPlanningObj gamma cov θHat s =
      ∑ i : Fin h, Optimization.qpObj ((2 * gamma) • cov) (-(θHat i).ofLp) (s i).ofLp := by
  rw [portfolioPlanningObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Optimization.qpObj_def, euclidean_inner_eq_dotProduct, neg_dotProduct,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- `portfolioPlanningObj gamma cov θHat` is continuous. -/
theorem continuous_portfolioPlanningObj {n h : ℕ} (gamma : ℝ) (cov : Matrix (Fin n) (Fin n) ℝ)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) :
    Continuous (portfolioPlanningObj gamma cov θHat) := by
  have heq : portfolioPlanningObj gamma cov θHat =
      fun s ↦ ∑ i : Fin h, Optimization.qpObj ((2 * gamma) • cov) (-(θHat i).ofLp) (s i).ofLp :=
    funext (portfolioPlanningObj_eq_sum_qpObj gamma cov θHat)
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    (Optimization.continuous_qpObj _ _).comp
      ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp (continuous_apply i))

/-- **Strict convexity of Equation (10)** whenever `0 < gamma` and `cov.PosDef`. -/
theorem strictConvexOn_portfolioPlanningObj {n h : ℕ} {gamma : ℝ} (hgamma : 0 < gamma)
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (portfolioPlanningObj gamma cov θHat) := by
  have hH : ((2 * gamma) • cov).PosDef := hcov.smul (by linarith)
  refine ⟨convex_univ, fun s₁ _ s₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [portfolioPlanningObj_eq_sum_qpObj, portfolioPlanningObj_eq_sum_qpObj,
    portfolioPlanningObj_eq_sum_qpObj, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hle : ∀ i ∈ Finset.univ,
      Optimization.qpObj ((2 * gamma) • cov) (-(θHat i).ofLp) ((a • s₁ + b • s₂) i).ofLp ≤
        a * Optimization.qpObj ((2 * gamma) • cov) (-(θHat i).ofLp) (s₁ i).ofLp +
          b * Optimization.qpObj ((2 * gamma) • cov) (-(θHat i).ofLp) (s₂ i).ofLp := by
    intro i _
    have hcombo : ((a • s₁ + b • s₂) i).ofLp = a • (s₁ i).ofLp + b • (s₂ i).ofLp := rfl
    rw [hcombo]
    simpa only [smul_eq_mul] using
      (Optimization.convexOn_qpObj_of_posSemidef hH.posSemidef (-(θHat i).ofLp)).2
        (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  refine Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hcombo₀ : ((a • s₁ + b • s₂) i₀).ofLp = a • (s₁ i₀).ofLp + b • (s₂ i₀).ofLp := rfl
  have hne₀ : (s₁ i₀).ofLp ≠ (s₂ i₀).ofLp := fun h ↦ hi₀ (WithLp.ofLp_injective 2 h)
  rw [hcombo₀]
  simpa only [smul_eq_mul] using
    (Optimization.strictConvexOn_qpObj_of_posDef hH (-(θHat i₀).ofLp)).2
      (Set.mem_univ _) (Set.mem_univ _) hne₀ ha hb hab

/-- Optimal $h$-stage portfolio trajectory selector for Equation (10). -/
noncomputable def portfolioOptSol {n h : ℕ} (gamma turnBound : ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    (sInit : EuclideanSpace ℝ (Fin n)) : Fin h → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hopt : ∃ s ∈ portfolioFeasibleSet n h turnBound sInit,
      IsMinOn (portfolioPlanningObj gamma cov θHat)
        (portfolioFeasibleSet n h turnBound sInit) s
    then Classical.choose hopt
    else fun _ ↦ sInit

/-- Feasibility and global optimality of `portfolioOptSol` when the feasible set is non-empty. -/
theorem portfolioOptSol_mem_and_isMinOn {n h : ℕ} (gamma turnBound : ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ) (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    {sInit : EuclideanSpace ℝ (Fin n)}
    (hne : (portfolioFeasibleSet n h turnBound sInit).Nonempty) :
    portfolioOptSol gamma turnBound cov θHat sInit ∈ portfolioFeasibleSet n h turnBound sInit ∧
      IsMinOn (portfolioPlanningObj gamma cov θHat)
        (portfolioFeasibleSet n h turnBound sInit)
        (portfolioOptSol gamma turnBound cov θHat sInit) := by
  classical
  have hex : ∃ s ∈ portfolioFeasibleSet n h turnBound sInit,
      IsMinOn (portfolioPlanningObj gamma cov θHat)
        (portfolioFeasibleSet n h turnBound sInit) s :=
    (isCompact_portfolioFeasibleSet n h turnBound sInit).exists_isMinOn hne
      (continuous_portfolioPlanningObj gamma cov θHat).continuousOn
  have heq : portfolioOptSol gamma turnBound cov θHat sInit = Classical.choose hex := by
    simp only [portfolioOptSol]; exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `portfolioOptSol` under `0 < gamma` and `cov.PosDef`. -/
theorem eq_portfolioOptSol_of_isMinOn {n h : ℕ} {gamma turnBound : ℝ} (hgamma : 0 < gamma)
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) {sInit : EuclideanSpace ℝ (Fin n)}
    {s : Fin h → EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ portfolioFeasibleSet n h turnBound sInit)
    (hmin : IsMinOn (portfolioPlanningObj gamma cov θHat)
      (portfolioFeasibleSet n h turnBound sInit) s) :
    s = portfolioOptSol gamma turnBound cov θHat sInit := by
  obtain ⟨hopt_mem, hopt_min⟩ :=
    portfolioOptSol_mem_and_isMinOn gamma turnBound cov θHat ⟨s, hs⟩
  by_contra hne
  let sOpt := portfolioOptSol gamma turnBound cov θHat sInit
  have hm_mem : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • sOpt ∈ portfolioFeasibleSet n h turnBound sInit :=
    convex_portfolioFeasibleSet n h turnBound sInit hs hopt_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hm_le : portfolioPlanningObj gamma cov θHat s ≤
      portfolioPlanningObj gamma cov θHat ((1 / 2 : ℝ) • s + (1 / 2 : ℝ) • sOpt) :=
    hmin hm_mem
  have hs_le : portfolioPlanningObj gamma cov θHat sOpt ≤ portfolioPlanningObj gamma cov θHat s :=
    hopt_min hs
  have hlt : portfolioPlanningObj gamma cov θHat ((1 / 2 : ℝ) • s + (1 / 2 : ℝ) • sOpt) <
      (1 / 2 : ℝ) * portfolioPlanningObj gamma cov θHat s +
        (1 / 2 : ℝ) * portfolioPlanningObj gamma cov θHat sOpt := by
    simpa only [smul_eq_mul] using
      (strictConvexOn_portfolioPlanningObj hgamma hcov θHat).2
        (Set.mem_univ s) (Set.mem_univ sOpt) hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  linarith

/-- **Existence and uniqueness of the Equation (10) optimal portfolio trajectory**. -/
theorem existsUnique_portfolioPlanningOpt {n h : ℕ} {gamma turnBound : ℝ}
    (hgamma : 0 < gamma) (hturn : 0 ≤ turnBound)
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    {sInit : EuclideanSpace ℝ (Fin n)} (hsInit : sInit ∈ portfolioSimplexSet n) :
    ∃! s ∈ portfolioFeasibleSet n h turnBound sInit,
      IsMinOn (portfolioPlanningObj gamma cov θHat)
        (portfolioFeasibleSet n h turnBound sInit) s := by
  obtain ⟨hmem, hmin⟩ := portfolioOptSol_mem_and_isMinOn gamma turnBound cov θHat
    (nonempty_portfolioFeasibleSet h hturn hsInit)
  exact ⟨portfolioOptSol gamma turnBound cov θHat sInit, ⟨hmem, hmin⟩,
    fun _ ⟨hs, hmins⟩ ↦ eq_portfolioOptSol_of_isMinOn hgamma hcov θHat hs hmins⟩

end PortfolioObjectiveAndOptimizer

/-! ### 4. Unconstrained-Turnover Decoupling and Transient Slackness Insensitivity -/

section DecouplingAndTransientSensitivity

/-- `portfolioDecoupledFeasibleSet n h` is convex over `ℝ`. -/
theorem convex_portfolioDecoupledFeasibleSet (n h : ℕ) :
    Convex ℝ (portfolioDecoupledFeasibleSet n h) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_portfolioSimplexSet n (hx i) (hy i) ha hb hab

/-- `portfolioDecoupledFeasibleSet n h` is non-empty, witnessed by `fun _ ↦ ewpWeights n`. -/
theorem nonempty_portfolioDecoupledFeasibleSet (n h : ℕ) :
    (portfolioDecoupledFeasibleSet n h).Nonempty :=
  ⟨fun _ ↦ ewpWeights n, fun _ ↦ ewpWeights_mem_portfolioSimplexSet n⟩

/-- Optimal $h$-stage portfolio trajectory selector without turnover constraints. -/
noncomputable def portfolioDecoupledOptSol {n h : ℕ} (gamma : ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) : Fin h → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hopt : ∃ s ∈ portfolioDecoupledFeasibleSet n h,
      IsMinOn (portfolioPlanningObj gamma cov θHat) (portfolioDecoupledFeasibleSet n h) s
    then Classical.choose hopt
    else fun _ ↦ ewpWeights n

/-- `portfolioDecoupledOptSol` belongs to and minimizes over `portfolioDecoupledFeasibleSet n h`. -/
theorem portfolioDecoupledOptSol_mem_and_isMinOn {n h : ℕ} (gamma : ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ) (θHat : Fin h → EuclideanSpace ℝ (Fin n)) :
    portfolioDecoupledOptSol gamma cov θHat ∈ portfolioDecoupledFeasibleSet n h ∧
      IsMinOn (portfolioPlanningObj gamma cov θHat) (portfolioDecoupledFeasibleSet n h)
        (portfolioDecoupledOptSol gamma cov θHat) := by
  classical
  have hex : ∃ s ∈ portfolioDecoupledFeasibleSet n h,
      IsMinOn (portfolioPlanningObj gamma cov θHat) (portfolioDecoupledFeasibleSet n h) s :=
    (isCompact_portfolioDecoupledFeasibleSet n h).exists_isMinOn
      (nonempty_portfolioDecoupledFeasibleSet n h)
      (continuous_portfolioPlanningObj gamma cov θHat).continuousOn
  have heq : portfolioDecoupledOptSol gamma cov θHat = Classical.choose hex := by
    simp only [portfolioDecoupledOptSol]; exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact Classical.choose_spec hex

/-- **Non-intertemporality without turnover bounds**: `portfolioDecoupledOptSol` is independent of
`sInit`. -/
theorem portfolioDecoupledOptSol_independent_of_sInit {n h : ℕ} (gamma : ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ) (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    (sInit₁ sInit₂ : EuclideanSpace ℝ (Fin n)) :
    (fun _ : EuclideanSpace ℝ (Fin n) ↦ portfolioDecoupledOptSol gamma cov θHat) sInit₁ =
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ portfolioDecoupledOptSol gamma cov θHat) sInit₂ := rfl

/-- Without turnover constraints, the Fréchet derivative with respect to `sInit` vanishes. -/
theorem fderiv_portfolioDecoupledOptSol_state_eq_zero {n h : ℕ} (gamma : ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ) (θHat : Fin h → EuclideanSpace ℝ (Fin n))
    (s₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ portfolioDecoupledOptSol gamma cov θHat) s₀ = 0 :=
  fderiv_const_apply _

private lemma continuous_portfolioTurnoverConstraint {n h : ℕ} (turnBound : ℝ) (i : Fin h) :
    Continuous
      (Function.uncurry (portfolioTurnoverConstraint n h turnBound i)) := by
  have hprev : Continuous
      (fun p : (Fin h → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        trajPrevState id p.2 p.1 i) := by
    rw [funext fun p : (Fin h → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      trajPrevState_def id p.2 p.1 i]
    split_ifs with hi
    · exact continuous_snd
    · exact (continuous_apply _).comp continuous_fst
  exact (continuous_norm.comp (((continuous_apply i).comp continuous_fst).sub hprev)).sub
    continuous_const

/-- Under strict turnover slackness at `s₀`, `portfolioOptSol` equals `portfolioDecoupledOptSol`. -/
theorem portfolioOptSol_eq_decoupled_of_isStrictlySlackAt {n h : ℕ} {gamma turnBound : ℝ}
    (hgamma : 0 < gamma) {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) (s₀ : EuclideanSpace ℝ (Fin n))
    (hslack : ∀ i : Fin h,
      ‖portfolioDecoupledOptSol gamma cov θHat i -
        trajPrevState id s₀ (portfolioDecoupledOptSol gamma cov θHat) i‖ < turnBound) :
    portfolioOptSol gamma turnBound cov θHat s₀ = portfolioDecoupledOptSol gamma cov θHat := by
  obtain ⟨hdec_mem, hdec_min⟩ := portfolioDecoupledOptSol_mem_and_isMinOn gamma cov θHat
  have hfeas : portfolioDecoupledOptSol gamma cov θHat ∈
      portfolioFeasibleSet n h turnBound s₀ :=
    fun i ↦ ⟨hdec_mem i, (hslack i).le⟩
  exact (eq_portfolioOptSol_of_isMinOn hgamma hcov θHat hfeas
    fun y hy ↦ hdec_min fun i ↦ (hy i).1).symm

/-- **Local coincidence with the decoupled optimum under strict turnover slackness**. -/
theorem portfolioOptSol_eventuallyEq_decoupled_of_strictlySlack {n h : ℕ} {gamma turnBound : ℝ}
    (hgamma : 0 < gamma) {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) (s₀ : EuclideanSpace ℝ (Fin n))
    (hslack : ∀ i : Fin h,
      ‖portfolioDecoupledOptSol gamma cov θHat i -
        trajPrevState id s₀ (portfolioDecoupledOptSol gamma cov θHat) i‖ < turnBound) :
    portfolioOptSol gamma turnBound cov θHat =ᶠ[𝓝 s₀]
      fun _ ↦ portfolioDecoupledOptSol gamma cov θHat := by
  obtain ⟨hdec_mem, _⟩ := portfolioDecoupledOptSol_mem_and_isMinOn gamma cov θHat
  have hslack_g : Optimization.IsStrictlySlackAt (portfolioTurnoverConstraint n h turnBound)
      (portfolioDecoupledOptSol gamma cov θHat) s₀ := fun i ↦ sub_neg.mpr (hslack i)
  have hgp : ∀ i : Fin h, ContinuousAt
      (fun sInit ↦ portfolioTurnoverConstraint n h turnBound i
        (portfolioDecoupledOptSol gamma cov θHat) sInit) s₀ :=
    fun i ↦ ((continuous_portfolioTurnoverConstraint turnBound i).comp
      (continuous_const.prodMk continuous_id)).continuousAt
  have hev_feas : ∀ᶠ sInit in 𝓝 s₀,
      portfolioDecoupledOptSol gamma cov θHat ∈ portfolioFeasibleSet n h turnBound sInit :=
    (hslack_g.eventually_param hgp).mono fun sInit hs i ↦ ⟨hdec_mem i, sub_nonpos.mp (hs i).le⟩
  have hxStar : ∀ᶠ sInit in 𝓝 s₀,
      portfolioOptSol gamma turnBound cov θHat sInit ∈
          Optimization.paramIneqFeasibleSet (portfolioDecoupledFeasibleSet n h)
            (portfolioTurnoverConstraint n h turnBound) sInit ∧
        IsMinOn (portfolioPlanningObj gamma cov θHat)
          (Optimization.paramIneqFeasibleSet (portfolioDecoupledFeasibleSet n h)
            (portfolioTurnoverConstraint n h turnBound) sInit)
          (portfolioOptSol gamma turnBound cov θHat sInit) :=
    hev_feas.mono fun sInit hfeas ↦ by
      rw [← portfolioFeasibleSet_eq_paramIneqFeasibleSet]
      exact portfolioOptSol_mem_and_isMinOn gamma turnBound cov θHat ⟨_, hfeas⟩
  have hslack_opt : Optimization.IsStrictlySlackAt (portfolioTurnoverConstraint n h turnBound)
      (portfolioOptSol gamma turnBound cov θHat s₀) s₀ := by
    rw [portfolioOptSol_eq_decoupled_of_isStrictlySlackAt hgamma hcov θHat s₀ hslack]
    exact hslack_g
  have hgx : ∀ i : Fin h, ContinuousAt
      (fun s ↦ portfolioTurnoverConstraint n h turnBound i s s₀)
      (portfolioOptSol gamma turnBound cov θHat s₀) :=
    fun i ↦ ((continuous_portfolioTurnoverConstraint turnBound i).comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have hgp_opt : ∀ i : Fin h, ContinuousAt
      (fun sInit ↦ portfolioTurnoverConstraint n h turnBound i
        (portfolioOptSol gamma turnBound cov θHat s₀) sInit) s₀ :=
    fun i ↦ ((continuous_portfolioTurnoverConstraint turnBound i).comp
      (continuous_const.prodMk continuous_id)).continuousAt
  have hstrictC : StrictConvexOn ℝ (portfolioDecoupledFeasibleSet n h)
      (portfolioPlanningObj gamma cov θHat) :=
    ⟨convex_portfolioDecoupledFeasibleSet n h, fun x _ y _ hxy a b ha hb hab ↦
      (strictConvexOn_portfolioPlanningObj hgamma hcov θHat).2
        (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab⟩
  have heq_const := Optimization.eventuallyEq_of_strictConvexOn_isStrictlySlackAt
    hstrictC hxStar hslack_opt hgx hgp_opt
  rw [portfolioOptSol_eq_decoupled_of_isStrictlySlackAt hgamma hcov θHat s₀ hslack] at heq_const
  exact heq_const

/-- **Transient intertemporality (`HasFDerivAt = 0`)**: under strict turnover slackness at `s₀`,
`portfolioOptSol` has Fréchet derivative `0` with respect to `sInit`. -/
theorem hasFDerivAt_portfolioOptSol_state_zero_of_strictlySlack {n h : ℕ} {gamma turnBound : ℝ}
    (hgamma : 0 < gamma) {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) (s₀ : EuclideanSpace ℝ (Fin n))
    (hslack : ∀ i : Fin h,
      ‖portfolioDecoupledOptSol gamma cov θHat i -
        trajPrevState id s₀ (portfolioDecoupledOptSol gamma cov θHat) i‖ < turnBound) :
    HasFDerivAt (portfolioOptSol gamma turnBound cov θHat)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin h → EuclideanSpace ℝ (Fin n))) s₀ :=
  (hasFDerivAt_const (portfolioDecoupledOptSol gamma cov θHat) s₀).congr_of_eventuallyEq
    (portfolioOptSol_eventuallyEq_decoupled_of_strictlySlack hgamma hcov θHat s₀ hslack)

/-- **Transient intertemporality (`fderiv = 0`)**: under strict turnover slackness at `s₀`,
`fderiv ℝ (portfolioOptSol ...) s₀ = 0`. -/
theorem fderiv_portfolioOptSol_state_eq_zero_of_strictlySlack {n h : ℕ} {gamma turnBound : ℝ}
    (hgamma : 0 < gamma) {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (θHat : Fin h → EuclideanSpace ℝ (Fin n)) (s₀ : EuclideanSpace ℝ (Fin n))
    (hslack : ∀ i : Fin h,
      ‖portfolioDecoupledOptSol gamma cov θHat i -
        trajPrevState id s₀ (portfolioDecoupledOptSol gamma cov θHat) i‖ < turnBound) :
    fderiv ℝ (portfolioOptSol gamma turnBound cov θHat) s₀ = 0 :=
  (hasFDerivAt_portfolioOptSol_state_zero_of_strictlySlack hgamma hcov θHat s₀ hslack).fderiv

end DecouplingAndTransientSensitivity

/-! ### 5. Active-Turnover Intertemporal Sensitivity Witness -/

section ActiveTurnoverWitness

private noncomputable def twoAssetBoundaryCoord0 (sInit : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (sInit 0 + 1 - sInit 1) / 2 + Real.sqrt (1 / 50 - (sInit 0 + sInit 1 - 1) ^ 2 / 4)

private noncomputable def twoAssetBoundaryTraj (sInit : EuclideanSpace ℝ (Fin 2)) :
    Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![twoAssetBoundaryCoord0 sInit, 1 - twoAssetBoundaryCoord0 sInit]

private def twoAssetWitnessNbhd : Set (EuclideanSpace ℝ (Fin 2)) :=
  {sInit | |sInit 0 - 1 / 2| < 1 / 40 ∧ |sInit 1 - 1 / 2| < 1 / 40}

private lemma twoAssetWitnessNbhd_mem_nhds :
    twoAssetWitnessNbhd ∈ 𝓝 (ewpWeights 2) := by
  have hopen : IsOpen twoAssetWitnessNbhd :=
    (isOpen_lt (continuous_norm.comp ((continuous_euclideanCoord (0 : Fin 2)).sub continuous_const))
      continuous_const).inter
      (isOpen_lt
        (continuous_norm.comp ((continuous_euclideanCoord (1 : Fin 2)).sub continuous_const))
        continuous_const)
  refine hopen.mem_nhds ⟨?_, ?_⟩ <;> simp [ewpWeights_apply]

private lemma twoAsset_obj_apply (θHat : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (hθ : θHat 0 = WithLp.toLp 2 ![2, 0]) (s : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    portfolioPlanningObj (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) θHat s =
      -2 * (s 0 0) + (1 / 2) * ((s 0 0) ^ 2 + (s 0 1) ^ 2) := by
  rw [portfolioPlanningObj_def, Fin.sum_univ_one, hθ, euclidean_inner_eq_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.one_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma twoAsset_norm_sq_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma twoAssetBoundaryTraj_eq_optSol (θHat : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (hθ : θHat 0 = WithLp.toLp 2 ![2, 0]) {sInit : EuclideanSpace ℝ (Fin 2)}
    (hsInit : sInit ∈ twoAssetWitnessNbhd) :
    portfolioOptSol (1 / 2) (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) θHat sInit =
      twoAssetBoundaryTraj sInit := by
  rcases hsInit with ⟨ha_abs, hb_abs⟩
  rw [abs_lt] at ha_abs hb_abs
  obtain ⟨a, ha⟩ : ∃ a, a = sInit 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sInit 1 := ⟨_, rfl⟩
  rw [← ha] at ha_abs
  rw [← hb] at hb_abs
  obtain ⟨rad, hrad⟩ : ∃ rad, rad = 1 / 50 - (a + b - 1) ^ 2 / 4 := ⟨_, rfl⟩
  have hrad_gt : 1 / 100 < rad := by rw [hrad]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt rad := ⟨_, rfl⟩
  have hr_sq : r ^ 2 = rad := hr ▸ Real.sq_sqrt (by linarith)
  have hr_nn : 0 ≤ r := hr ▸ Real.sqrt_nonneg rad
  have hr_gt : 1 / 10 < r := by nlinarith
  have hr_lt : r < 1 / 6 := by nlinarith
  obtain ⟨w0, hw0_def⟩ : ∃ w0, w0 = (a + 1 - b) / 2 + r := ⟨_, rfl⟩
  have hw0_eq_coord : twoAssetBoundaryCoord0 sInit = w0 := by
    rw [hw0_def, hr, hrad, ha, hb]; rfl
  obtain ⟨w1, hw1_def⟩ : ∃ w1, w1 = 1 - w0 := ⟨_, rfl⟩
  have hw0_gt_a : a < w0 := by linarith
  have hw1_lt_b : w1 < b := by linarith
  have hw0_pos : 0 < w0 := by linarith
  have hw1_pos : 0 < w1 := by linarith
  obtain ⟨dx, hdx_def⟩ : ∃ dx, dx = w0 - a := ⟨_, rfl⟩
  obtain ⟨dy, hdy_def⟩ : ∃ dy, dy = w1 - b := ⟨_, rfl⟩
  have hdx_pos : 0 < dx := by linarith
  have hdy_neg : dy < 0 := by linarith
  have hdist_sq : dx ^ 2 + dy ^ 2 = 1 / 25 := by
    have heq : dx ^ 2 + dy ^ 2 = 2 * r ^ 2 + (a + b - 1) ^ 2 / 2 := by
      rw [hdx_def, hdy_def, hw1_def, hw0_def]; ring
    rw [heq, hr_sq, hrad]; ring
  have hfeas : twoAssetBoundaryTraj sInit ∈
      portfolioFeasibleSet 2 1 (1 / 5) sInit := by
    intro i; fin_cases i
    refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · fin_cases j <;>
        simp [twoAssetBoundaryTraj, hw0_eq_coord, ← hw1_def, hw0_pos.le, hw1_pos.le]
    · simp [Fin.sum_univ_two, twoAssetBoundaryTraj]
    · change ‖twoAssetBoundaryTraj sInit 0 - trajPrevState id sInit
          (twoAssetBoundaryTraj sInit) 0‖ ≤ 1 / 5
      have hsq_le : ‖twoAssetBoundaryTraj sInit 0 - trajPrevState id sInit
          (twoAssetBoundaryTraj sInit) 0‖ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        rw [trajPrevState_zero, twoAsset_norm_sq_eq]
        simp only [twoAssetBoundaryTraj, Matrix.cons_val_zero, Matrix.cons_val_one,
          hw0_eq_coord, ← hw1_def, ← ha, ← hb, ← hdx_def, ← hdy_def]
        linarith
      nlinarith only [hsq_le, norm_nonneg (twoAssetBoundaryTraj sInit 0 -
        trajPrevState id sInit (twoAssetBoundaryTraj sInit) 0)]
  obtain ⟨lam2, hlam2_def⟩ : ∃ lam2, lam2 = (2 - w0 + w1) / (dx - dy) := ⟨_, rfl⟩
  have hnum_pos : 0 < 2 - w0 + w1 := by linarith
  have hden_gt : 1 / 5 < dx - dy := by linarith
  have hlam2_pos : 0 < lam2 := by rw [hlam2_def]; exact div_pos hnum_pos (by linarith)
  have hlam2_lt : lam2 < 15 := by
    rw [hlam2_def, div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨lam1, hlam1_def⟩ : ∃ lam1, lam1 = 2 - w0 - lam2 * dx := ⟨_, rfl⟩
  have hstat1 : lam1 + lam2 * dx = 2 - w0 := by rw [hlam1_def]; ring
  have hstat2 : lam1 + lam2 * dy = -w1 := by
    have hmul : lam2 * (dx - dy) = 2 - w0 + w1 := by
      rw [hlam2_def]; exact div_mul_cancel₀ _ (by linarith)
    rw [hlam1_def]; linarith
  have hlam1_pos : 0 < lam1 := by
    have hdxy : dx + dy = -(a + b - 1) := by linarith
    have hw01 : w0 + w1 = 1 := by linarith
    have h2 : 2 * lam1 = 1 + lam2 * (a + b - 1) := by
      linear_combination hstat1 + hstat2 - lam2 * hdxy - hw01
    nlinarith only [h2, hlam2_pos, hlam2_lt, ha_abs.1, ha_abs.2, hb_abs.1, hb_abs.2]
  refine (eq_portfolioOptSol_of_isMinOn (by norm_num) Matrix.PosDef.one θHat hfeas ?_).symm
  intro u hu
  change portfolioPlanningObj (1 / 2) 1 θHat (twoAssetBoundaryTraj sInit) ≤
    portfolioPlanningObj (1 / 2) 1 θHat u
  rw [twoAsset_obj_apply θHat hθ, twoAsset_obj_apply θHat hθ]
  have hu01 : u 0 0 + u 0 1 ≤ 1 := by simpa [Fin.sum_univ_two] using (hu 0).1.2
  have hu_ball : (u 0 0 - a) ^ 2 + (u 0 1 - b) ^ 2 ≤ 1 / 25 := by
    have h2 := (hu 0).2
    rw [trajPrevState_zero] at h2
    have hsq : ‖u 0 - sInit‖ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [twoAsset_norm_sq_eq, ← ha, ← hb] at hsq
    linarith
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = u 0 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = u 0 1 := ⟨_, rfl⟩
  rw [← hu0, ← hu1] at hu01 hu_ball ⊢
  simp only [twoAssetBoundaryTraj, Matrix.cons_val_zero, Matrix.cons_val_one,
    hw0_eq_coord, ← hw1_def]
  have hdiff : (-2 * u0 + (1 / 2) * (u0 ^ 2 + u1 ^ 2)) -
      (-2 * w0 + (1 / 2) * (w0 ^ 2 + w1 ^ 2)) =
      -lam1 * (u0 + u1 - 1) -
        (lam2 / 2) * ((u0 - a) ^ 2 + (u1 - b) ^ 2 - 1 / 25) +
        ((1 + lam2) / 2) * ((u0 - w0) ^ 2 + (u1 - w1) ^ 2) := by
    have hid : (-2 * u0 + (1 / 2) * (u0 ^ 2 + u1 ^ 2)) -
        (-2 * w0 + (1 / 2) * (w0 ^ 2 + w1 ^ 2)) =
        -(2 - w0) * (u0 - w0) - (-w1) * (u1 - w1) +
          (1 / 2) * ((u0 - w0) ^ 2 + (u1 - w1) ^ 2) := by ring
    rw [hid, ← hstat1, ← hstat2, hdx_def, hdy_def]
    have hsq' : (w0 - a) ^ 2 + (w1 - b) ^ 2 = 1 / 25 := by
      rw [← hdx_def, ← hdy_def]; exact hdist_sq
    have hw01' : -lam1 + lam1 * w0 + lam1 * w1 = 0 := by rw [hw1_def]; ring
    linear_combination (lam2 / 2) * hsq' + hw01'
  have ht1 : 0 ≤ -lam1 * (u0 + u1 - 1) := by nlinarith only [hlam1_pos, hu01]
  have ht2 : 0 ≤ -(lam2 / 2) * ((u0 - a) ^ 2 + (u1 - b) ^ 2 - 1 / 25) := by
    nlinarith only [hlam2_pos, hu_ball]
  have ht3 : 0 ≤ ((1 + lam2) / 2) * ((u0 - w0) ^ 2 + (u1 - w1) ^ 2) := by positivity
  linarith

/-- **Active-turnover intertemporal sensitivity witness**: for `n = 2`, `h = 1`, `γ = 1 / 2`,
`Λ = 1 / 5`, `Σ = I` starting at `sInit = (1 / 2, 1 / 2)` with `θHat 0 = (2, 0)`, the turnover
bound `‖s*_0 - sInit‖ = 1 / 5` is active and the closed-form boundary minimizer has non-zero
Fréchet derivative with respect to `sInit`. -/
theorem portfolio_active_turnover_intertemporal_witness
    (θHat : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (hθ : θHat 0 = WithLp.toLp 2 ![2, 0]) :
    let s₀ := ewpWeights 2
    let sStar := portfolioOptSol (1 / 2) (1 / 5) (1 : Matrix (Fin 2) (Fin 2) ℝ) θHat
    ‖sStar s₀ 0 - s₀‖ = 1 / 5 ∧
      ¬ Optimization.IsStrictlySlackAt (portfolioTurnoverConstraint 2 1 (1 / 5)) (sStar s₀) s₀ ∧
      sStar s₀ 0 =
        WithLp.toLp 2 ![1 / 2 + Real.sqrt (1 / 50), 1 / 2 - Real.sqrt (1 / 50)] ∧
      fderiv ℝ sStar s₀ ≠ 0 := by
  intro s₀ sStar
  have hs₀_mem : s₀ ∈ twoAssetWitnessNbhd := by
    refine ⟨?_, ?_⟩ <;> simp [s₀, ewpWeights_apply]
  have hsStar_eq : sStar s₀ = twoAssetBoundaryTraj s₀ :=
    twoAssetBoundaryTraj_eq_optSol θHat hθ hs₀_mem
  have hclosed : sStar s₀ 0 =
      WithLp.toLp 2 ![1 / 2 + Real.sqrt (1 / 50), 1 / 2 - Real.sqrt (1 / 50)] := by
    rw [hsStar_eq]
    ext j; fin_cases j
    · simp only [twoAssetBoundaryTraj, twoAssetBoundaryCoord0, s₀, ewpWeights_apply,
        Fin.isValue, Fin.zero_eta, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat,
        one_div, Real.sqrt_inv, Matrix.cons_val_zero]
      rw [show (50⁻¹ - (2⁻¹ + 2⁻¹ - 1) ^ 2 / 4 : ℝ) = 50⁻¹ by norm_num, Real.sqrt_inv]
      ring
    · simp only [twoAssetBoundaryTraj, twoAssetBoundaryCoord0, s₀, ewpWeights_apply,
        Fin.isValue, Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat,
        one_div, Real.sqrt_inv, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (50⁻¹ - (2⁻¹ + 2⁻¹ - 1) ^ 2 / 4 : ℝ) = 50⁻¹ by norm_num, Real.sqrt_inv]
      ring
  have hnorm_eq : ‖sStar s₀ 0 - s₀‖ = 1 / 5 := by
    have hsq : ‖sStar s₀ 0 - s₀‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [hclosed, twoAsset_norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s₀, ewpWeights_apply]
      have h50 : Real.sqrt (1 / 50) ^ 2 = 1 / 50 := Real.sq_sqrt (by norm_num)
      linarith
    nlinarith [norm_nonneg (sStar s₀ 0 - s₀)]
  have hnot_slack :
      ¬ Optimization.IsStrictlySlackAt (portfolioTurnoverConstraint 2 1 (1 / 5)) (sStar s₀) s₀ := by
    intro hslack
    have hlt := hslack 0
    simp only [portfolioTurnoverConstraint_apply, trajPrevState_zero, sub_neg] at hlt
    linarith
  have hfderiv_ne : fderiv ℝ sStar s₀ ≠ 0 := by
    have hev : sStar =ᶠ[𝓝 s₀] twoAssetBoundaryTraj :=
      Filter.eventually_of_mem twoAssetWitnessNbhd_mem_nhds fun s hs ↦
        twoAssetBoundaryTraj_eq_optSol θHat hθ hs
    have hc0 : DifferentiableAt ℝ (fun s : EuclideanSpace ℝ (Fin 2) ↦ s 0) s₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).differentiableAt
    have hc1 : DifferentiableAt ℝ (fun s : EuclideanSpace ℝ (Fin 2) ↦ s 1) s₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).differentiableAt
    have hdiff_rad : DifferentiableAt ℝ
        (fun s : EuclideanSpace ℝ (Fin 2) ↦ 1 / 50 - (s 0 + s 1 - 1) ^ 2 / 4) s₀ := by
      fun_prop
    have hrad_ne : (1 / 50 - (s₀ 0 + s₀ 1 - 1) ^ 2 / 4 : ℝ) ≠ 0 := by
      simp [s₀, ewpWeights_apply]; norm_num
    have hdiff_sqrt : DifferentiableAt ℝ
        (fun s : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (1 / 50 - (s 0 + s 1 - 1) ^ 2 / 4)) s₀ :=
      ((Real.hasDerivAt_sqrt hrad_ne).comp_hasFDerivAt s₀ hdiff_rad.hasFDerivAt).differentiableAt
    have hdiff_lin : DifferentiableAt ℝ
        (fun s : EuclideanSpace ℝ (Fin 2) ↦ (s 0 + 1 - s 1) / 2) s₀ := by
      have h1 : DifferentiableAt ℝ
          (fun s : EuclideanSpace ℝ (Fin 2) ↦ s 0 + 1 - s 1) s₀ :=
        (hc0.add (differentiableAt_const (1 : ℝ))).sub hc1
      simpa [div_eq_mul_inv] using h1.mul_const ((2 : ℝ)⁻¹)
    have hdiff_c0 : DifferentiableAt ℝ twoAssetBoundaryCoord0 s₀ :=
      hdiff_lin.add hdiff_sqrt
    have hdiff_traj : DifferentiableAt ℝ twoAssetBoundaryTraj s₀ := by
      rw [differentiableAt_pi]
      intro i
      have heq_vec : (fun s : EuclideanSpace ℝ (Fin 2) ↦ twoAssetBoundaryTraj s i) =
          fun s ↦ twoAssetBoundaryCoord0 s • WithLp.toLp 2 ![1, -1] + WithLp.toLp 2 ![0, 1] := by
        ext s j; fin_cases j <;> simp [twoAssetBoundaryTraj]; ring
      rw [heq_vec]
      exact (hdiff_c0.smul_const _).add (differentiableAt_const _)
    have hdiff_star : DifferentiableAt ℝ sStar s₀ := hdiff_traj.congr_of_eventuallyEq hev
    intro hzero
    have hf0 : HasFDerivAt sStar (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) s₀ := by
      rw [← hzero]; exact hdiff_star.hasFDerivAt
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let read0 : (Fin 1 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) (0 : Fin 1))
    have hline : HasFDerivAt (fun t : ℝ ↦ s₀ + t • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add s₀
    have hread0 : HasFDerivAt read0 read0 (sStar (s₀ + (0 : ℝ) • v)) :=
      read0.hasFDerivAt
    have hf0' : HasFDerivAt sStar (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) (s₀ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf0
    have hcomp : HasFDerivAt (fun t : ℝ ↦ read0 (sStar (s₀ + t • v))) (0 : ℝ →L[ℝ] ℝ) 0 := by
      have h1 := hread0.comp (0 : ℝ) (hf0'.comp (0 : ℝ) hline)
      have hzero_eq : read0.comp ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) = (0 : ℝ →L[ℝ] ℝ) := by
        ext; simp
      rwa [hzero_eq] at h1
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ read0 (sStar (s₀ + t • v))) 0 0 := by
      simpa using hcomp.hasDerivAt
    have hline_ev : ∀ᶠ t : ℝ in 𝓝 0,
        read0 (sStar (s₀ + t • v)) = 1 / 2 + t + Real.sqrt (1 / 50) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 40)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have hmem_t : s₀ + t • v ∈ twoAssetWitnessNbhd := by
        refine ⟨?_, ?_⟩ <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s₀, v, ewpWeights_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          rw [abs_lt] <;> constructor <;> linarith
      dsimp only [sStar]
      rw [twoAssetBoundaryTraj_eq_optSol θHat hθ hmem_t]
      change (twoAssetBoundaryTraj (s₀ + t • v) 0).ofLp 0 = 1 / 2 + t + Real.sqrt (1 / 50)
      simp only [twoAssetBoundaryTraj, twoAssetBoundaryCoord0, s₀, v, ewpWeights_apply,
        Fin.isValue, Nat.cast_ofNat, one_div, Real.sqrt_inv,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (50⁻¹ - (2⁻¹ + t * 1 + (2⁻¹ + t * -1) - 1) ^ 2 / 4 : ℝ) =
        50⁻¹ by ring, Real.sqrt_inv]
      ring
    have hderiv1 : HasDerivAt (fun t : ℝ ↦ read0 (sStar (s₀ + t • v))) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).add_const
        (Real.sqrt (1 / 50))).congr_of_eventuallyEq hline_ev
    have h01 := hderiv0.unique hderiv1
    norm_num at h01
  exact ⟨hnorm_eq, hnot_slack, hclosed, hfderiv_ne⟩

end ActiveTurnoverWitness

end Papers.arxiv_2405_14719
