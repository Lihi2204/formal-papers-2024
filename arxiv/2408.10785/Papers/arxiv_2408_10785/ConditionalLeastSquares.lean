module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10785.ConditionalMeanHedging
public import Papers.arxiv_2408_10785.QuadraticAbsOptimization

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional Least-Squares Hedging in a Jump-Diffusion Model

This module formalizes Conditional Least-Squares Hedging (CLH) from Sections 4 and 6 of Almani,
Shokrollahi, and Sottinen, *Hedging in Jump Diffusion Model with Transaction Costs*
(`arXiv:2408.10785v1`), proved under standard Lean axioms on canonical `Mathlib` and `TauCeti`
carriers.

## Main declarations

* `Papers.«arxiv-2408.10785».oneStepCandidateValue`,
  `Papers.«arxiv-2408.10785».clhCondObjective`, and
  `Papers.«arxiv-2408.10785».IsCLHStrategy` — one-step candidate portfolio value, conditional
  mean-squared hedging error objective, and definition of CLH strategies (`dfn: CLH`,
  `eq:cl-hedge`).
* `Papers.«arxiv-2408.10785».clhTestU`, `Papers.«arxiv-2408.10785».clhQuadCoeffA`,
  `Papers.«arxiv-2408.10785».clhQuadCoeffB`, `Papers.«arxiv-2408.10785».clhQuadCoeffC`, and
  `Papers.«arxiv-2408.10785».clhCondObjective_eq_quadAbsObj` — the CLH test statistic `U_{t_i}`
  (`eq: test_U`) and almost-sure reduction of the conditional squared-error objective to the
  scalar quadratic-plus-absolute-value objective `quadAbsObj`.
* `Papers.«arxiv-2408.10785».clh_step_iff`, `Papers.«arxiv-2408.10785».thm_CLH`,
  `Papers.«arxiv-2408.10785».clh_iff`, `Papers.«arxiv-2408.10785».clh_long_expanded`, and
  `Papers.«arxiv-2408.10785».clh_short_expanded` — characterization of CLH strategies into the
  no-trade regime (`U_{t_i} ≤ 0`) and the symmetric long/short branches (`U_{t_i} > 0`,
  `thm: CLH`, `eq: long`, `eq: short`).
* `Papers.«arxiv-2408.10785».clhEmpiricalEll`, `Papers.«arxiv-2408.10785».clhTheoreticalEll`,
  `Papers.«arxiv-2408.10785».clhTestU_eq_sub`, `Papers.«arxiv-2408.10785».clh_no_trade_of_ell_le`,
  `Papers.«arxiv-2408.10785».clh_trade_of_ell_gt`, and
  `Papers.«arxiv-2408.10785».clh_step_jump_scaling` — empirical vs. theoretical CLH test
  (`rem: CLH_test`, `eq: ell_N`, `eq: ell_p`) and `1 / κ` jump-amplification scaling
  (`rem: reason`).

## Source correspondence

* `HedgingWJ.tex` lines 411--419 (Section 4): `dfn: CLH`, `eq:cl-hedge`.
* `HedgingWJ.tex` lines 456--505 (Section 4): `thm: CLH`, `eq: test_U`, `eq: long`, `eq: short`.
* `HedgingWJ.tex` lines 542--550 (Section 4): `rem: CLH_test`, `eq: ell_N`, `eq: ell_p`.
* `HedgingWJ.tex` lines 656--660 (Section 6): `rem: reason`.

## Formalization notes

* Lemma 4.1 (`lmm: opt`, lines 428 and 453) claims minimum value `0` in the `b < 0` branch; the
  sharp minimum value is `c - b ^ 2 / (4 * a)` (proved in `QuadraticAbsOptimization.lean`).
  Theorem 4.1 (`thm: CLH`) uses only the optimal arguments `x* = x₀ ± b / (2 * a)`, which are
  unaffected.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2408_10785

/-! ### 1. Conditional Least-Squares Hedging Objective (`dfn: CLH`, `eq:cl-hedge`) -/

/-- One-step candidate portfolio value on `[t_cur, t_next)` starting from portfolio value `V_prev`
and current holding `π_cur` when rebalancing to holding `x` at `t_next` under proportional
transaction cost rate `κ`. -/
def oneStepCandidateValue {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V_prev π_cur x : ℝ)
    (t_cur t_next : ℝ≥0) (ω : Ω) : ℝ :=
  V_prev + π_cur * (S t_next ω - S t_cur ω) - κ * S t_next ω * |x - π_cur|

/-- Unfolding lemma for `oneStepCandidateValue`. -/
theorem oneStepCandidateValue_def {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V_prev π_cur x : ℝ)
    (t_cur t_next : ℝ≥0) (ω : Ω) :
    oneStepCandidateValue S κ V_prev π_cur x t_cur t_next ω =
      V_prev + π_cur * (S t_next ω - S t_cur ω) - κ * S t_next ω * |x - π_cur| := by rfl

/-- Pointwise evaluation lemma for `oneStepCandidateValue`. -/
@[simp]
theorem oneStepCandidateValue_apply {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V_prev π_cur x : ℝ)
    (t_cur t_next : ℝ≥0) (ω : Ω) :
    oneStepCandidateValue S κ V_prev π_cur x t_cur t_next ω =
      V_prev + π_cur * (S t_next ω - S t_cur ω) - κ * S t_next ω * |x - π_cur| := by rfl

/-- Evaluating `oneStepCandidateValue` at `x = strategyAt πN i.succ ω` recovers
`portfolioValue S κ V₀ grid πN i.succ ω`. -/
theorem oneStepCandidateValue_strategyAt {n : ℕ} {Ω : Type*} (S : ℝ≥0 → Ω → ℝ) (κ V₀ : ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    oneStepCandidateValue S κ (portfolioValue S κ V₀ grid πN i.castSucc ω)
        (πN.holdings i ω) (strategyAt πN i.succ ω)
        (grid.times i.castSucc) (grid.times i.succ) ω =
      portfolioValue S κ V₀ grid πN i.succ ω := by
  rw [oneStepCandidateValue_def, portfolioValue_succ]

/-- Conditional least-squares hedging objective
`E[(V^{cand}_{t_{i+1}}(x) - g(t_{i+1}, S^BS_{t_{i+1}}))^2 | ℱ_{t_i}]` at trading step `i` for an
`ℱ_{t_i}`-measurable candidate holding `x : Ω → ℝ` (`eq:cl-hedge`). -/
def clhCondObjective {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (S₀ μ σ κ V₀ : ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (i : Fin n) (x : Ω → ℝ) : Ω → ℝ :=
  P[fun ω ↦
      (oneStepCandidateValue S κ (portfolioValue S κ V₀ grid πN i.castSucc ω)
          (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2 |
    ℱ (grid.times i.castSucc)]

/-- Unfolding lemma for `clhCondObjective`. -/
theorem clhCondObjective_def {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (S₀ μ σ κ V₀ : ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (i : Fin n) (x : Ω → ℝ) :
    clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i x =
      P[fun ω ↦
          (oneStepCandidateValue S κ (portfolioValue S κ V₀ grid πN i.castSucc ω)
              (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2 |
        ℱ (grid.times i.castSucc)] := by rfl

/-- Pointwise evaluation lemma for `clhCondObjective`. -/
@[simp]
theorem clhCondObjective_apply {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (S₀ μ σ κ V₀ : ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (i : Fin n) (x : Ω → ℝ) (ω : Ω) :
    clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i x ω =
      P[fun ω' ↦
          (oneStepCandidateValue S κ (portfolioValue S κ V₀ grid πN i.castSucc ω')
              (πN.holdings i ω') (x ω') (grid.times i.castSucc) (grid.times i.succ) ω' -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω')) ^ 2 |
        ℱ (grid.times i.castSucc)] ω := by rfl

/-- At `x = strategyAt πN i.succ`, `clhCondObjective` equals the conditional mean-squared
hedging error `E[(V^{π^N, κ}_{t_{i+1}} - g(t_{i+1}, S^BS_{t_{i+1}}))^2 | ℱ_{t_i}]`. -/
theorem clhCondObjective_strategyAt {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (S₀ μ σ κ V₀ : ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) :
    clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i (strategyAt πN i.succ) =
      P[fun ω ↦
          (portfolioValue S κ V₀ grid πN i.succ ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2 |
        ℱ (grid.times i.castSucc)] := by
  rw [clhCondObjective_def]
  congr 1 with ω
  rw [oneStepCandidateValue_strategyAt]

/-- **Conditional Least-Squares Hedging (`dfn: CLH`, `eq:cl-hedge`)**: a discrete-time strategy
`π^N` is a conditional least-squares hedging (CLH) strategy relative to `g` if at every trading
step `i : Fin n`, `π^N_{t_{i+1}}` minimizes `clhCondObjective` almost surely among all
`ℱ_{t_i}`-measurable square-integrable candidate holdings `x : Ω → ℝ`. -/
def IsCLHStrategy {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (S₀ μ σ κ V₀ : ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) : Prop :=
  ∀ (i : Fin n) (x : Ω → ℝ),
    Measurable[ℱ (grid.times i.castSucc)] x →
    Integrable (fun ω ↦
      (oneStepCandidateValue S κ (portfolioValue S κ V₀ grid πN i.castSucc ω)
          (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) P →
    clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i (strategyAt πN i.succ) ≤ᵐ[P]
      clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i x

/-- Specification equivalence for `IsCLHStrategy`. -/
theorem isCLHStrategy_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {S₀ μ σ κ V₀ : ℝ}
    {g : ℝ → ℝ → ℝ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} :
    IsCLHStrategy P ℱ S W S₀ μ σ κ V₀ g grid πN ↔
      ∀ (i : Fin n) (x : Ω → ℝ),
        Measurable[ℱ (grid.times i.castSucc)] x →
        Integrable (fun ω ↦
          (oneStepCandidateValue S κ (portfolioValue S κ V₀ grid πN i.castSucc ω)
              (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) P →
        clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i (strategyAt πN i.succ) ≤ᵐ[P]
          clhCondObjective P ℱ S W S₀ μ σ κ V₀ g grid πN i x := by
  rfl

/-! ### 2. Test Statistic `U_{t_i}` and Quadratic Expansion (`thm: CLH`, `eq: test_U`) -/

/-- Strict positivity of `condSecondMomentSpot` whenever `S₀ > 0` and `ξ j ω > -1`. -/
theorem condSecondMomentSpot_pos {Ω : Type*} {S₀ : ℝ} (hS₀ : 0 < S₀) (μ σ : ℝ) (lam : ℝ≥0)
    (F : Measure ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) (u t : ℝ≥0) (ω : Ω) :
    0 < condSecondMomentSpot S₀ μ σ lam F W N ξ u t ω := by
  rw [condSecondMomentSpot_def]
  exact mul_pos (sq_pos_of_pos (jdPrice_pos hS₀ μ σ hξ u ω)) (Real.exp_pos _)

/-- The CLH trade-trigger test statistic `U_{t_i}` (`eq: test_U`, Theorem 4.1):
`U_{t_i} = (V^{π^N, κ}_{t_i} - π^N_{t_i} S_{t_i}) Ŝ_{t_{i+1}}(t_i) - \widehat{S.V^π}_{t_{i+1}}(t_i)`
`+ π^N_{t_i} \widehat{S^2}_{t_{i+1}}(t_i)`. -/
def clhTestU {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) : ℝ :=
  (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
    πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
    condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
  condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) ω +
  πN.holdings i ω *
    condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω

/-- Unfolding lemma for `clhTestU`. -/
theorem clhTestU_def {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω =
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
      condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) ω +
      πN.holdings i ω *
        condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Pointwise evaluation lemma for `clhTestU`. -/
@[simp]
theorem clhTestU_apply {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω =
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω -
      condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) ω +
      πN.holdings i ω *
        condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Quadratic coefficient `a_i(ω) = κ ^ 2 * \widehat{S^2}_{t_{i+1}}(t_i)(ω)` in Theorem 4.1. -/
def clhQuadCoeffA {n : ℕ} {Ω : Type*} (S₀ μ σ κ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) : ℝ :=
  κ ^ 2 * condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω

/-- Unfolding lemma for `clhQuadCoeffA`. -/
theorem clhQuadCoeffA_def {n : ℕ} {Ω : Type*} (S₀ μ σ κ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    clhQuadCoeffA S₀ μ σ κ lam F W N ξ grid i ω =
      κ ^ 2 *
        condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Pointwise evaluation lemma for `clhQuadCoeffA`. -/
@[simp]
theorem clhQuadCoeffA_apply {n : ℕ} {Ω : Type*} (S₀ μ σ κ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    clhQuadCoeffA S₀ μ σ κ lam F W N ξ grid i ω =
      κ ^ 2 *
        condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Strict positivity of `clhQuadCoeffA` when `S₀ > 0`, `κ > 0`, and `ξ j ω > -1`. -/
theorem clhQuadCoeffA_pos {n : ℕ} {Ω : Type*} {S₀ μ σ κ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    (lam : ℝ≥0) (F : Measure ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    0 < clhQuadCoeffA S₀ μ σ κ lam F W N ξ grid i ω :=
  mul_pos (sq_pos_of_pos hκ) (condSecondMomentSpot_pos hS₀ μ σ lam F hξ _ _ ω)

/-- Absolute-value coefficient `b_i(ω) = -2 * κ * U_{t_i}(ω)` in Theorem 4.1. -/
def clhQuadCoeffB {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) : ℝ :=
  -2 * κ * clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω

/-- Unfolding lemma for `clhQuadCoeffB`. -/
theorem clhQuadCoeffB_def {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhQuadCoeffB S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω =
      -2 * κ * clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω := by rfl

/-- Pointwise evaluation lemma for `clhQuadCoeffB`. -/
@[simp]
theorem clhQuadCoeffB_apply {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhQuadCoeffB S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω =
      -2 * κ * clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω := by rfl

/-- Constant term `c_i(ω)` in the quadratic expansion of `clhCondObjective` (Theorem 4.1),
representing the conditional mean-squared hedging error when `π^N_{t_{i+1}} = π^N_{t_i}`. -/
def clhQuadCoeffC {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S₀ μ σ κ V₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (i : Fin n) (ω : Ω) : ℝ :=
  P[fun ω' ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω' -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω') +
        πN.holdings i ω' *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω' -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω')) ^ 2 |
    ℱ (grid.times i.castSucc)] ω

/-- Unfolding lemma for `clhQuadCoeffC`. -/
theorem clhQuadCoeffC_def {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S₀ μ σ κ V₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (i : Fin n) (ω : Ω) :
    clhQuadCoeffC P ℱ S₀ μ σ κ V₀ W N ξ g grid πN i ω =
      P[fun ω' ↦
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω' -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω') +
            πN.holdings i ω' *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω' -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω')) ^ 2 |
        ℱ (grid.times i.castSucc)] ω := by rfl

/-- Pointwise evaluation lemma for `clhQuadCoeffC`. -/
@[simp]
theorem clhQuadCoeffC_apply {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S₀ μ σ κ V₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (i : Fin n) (ω : Ω) :
    clhQuadCoeffC P ℱ S₀ μ σ κ V₀ W N ξ g grid πN i ω =
      P[fun ω' ↦
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω' -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω') +
            πN.holdings i ω' *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω' -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω')) ^ 2 |
        ℱ (grid.times i.castSucc)] ω := by rfl

/-- Almost-sure nonnegativity of `clhQuadCoeffC`. -/
theorem clhQuadCoeffC_nonneg {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (S₀ μ σ κ V₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) :
    0 ≤ᵐ[P] clhQuadCoeffC P ℱ S₀ μ σ κ V₀ W N ξ g grid πN i :=
  condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)

section ExpansionProofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

private lemma condExp_jdPrice_mul_residual_step (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ κ V₀ : ℝ) {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hIntBase : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P) :
    P[fun ω ↦ jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
          πN.holdings i ω *
            (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
              jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) |
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi) (grid.times i.castSucc)] =ᵐ[P]
      clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let alphaFn : Ω → ℝ := fun ω ↦
    portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
      πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω
  let spotNext : Ω → ℝ := jdPrice S₀ μ σ W N ξ (grid.times i.succ)
  let crossBS : Ω → ℝ := fun ω ↦
    spotNext ω * g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)
  let holdSq : Ω → ℝ := fun ω ↦ πN.holdings i ω * (spotNext ω) ^ 2
  have hsplit : (fun ω ↦ spotNext ω *
        (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
          πN.holdings i ω *
            (spotNext ω - jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω))) =
      (alphaFn * spotNext - crossBS) + holdSq := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, alphaFn, spotNext, crossBS, holdSq]
    ring
  have halpha_meas : StronglyMeasurable[ℱ (grid.times i.castSucc)] alphaFn :=
    (hVi_meas.sub (m := ℱ (grid.times i.castSucc))
      (hcur_meas.mul (m := ℱ (grid.times i.castSucc))
        (hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.castSucc)))).stronglyMeasurable
  have hmom2' : ∀ j ≤ 2, Integrable (fun x : ℝ ↦ x ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom1
    · exact hmom2
  have hspot_int : Integrable spotNext P :=
    hJD.integrable_jdPrice S₀ μ σ (grid.times i.succ) hmom1
  have hspot2_int : Integrable (fun ω ↦ (spotNext ω) ^ 2) P :=
    hJD.integrable_jdPrice_pow S₀ μ σ (grid.times i.succ) 2 hmom2'
  rw [hsplit]
  have hce1 := condExp_add (μ := P) (f := alphaFn * spotNext - crossBS) (g := holdSq)
    (hIntBase.sub hIntCrossBS) hIntHoldSq (ℱ (grid.times i.castSucc))
  have hce2 := condExp_sub (μ := P) (f := alphaFn * spotNext) (g := crossBS)
    hIntBase hIntCrossBS (ℱ (grid.times i.castSucc))
  have hce3 := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (m := ℱ (grid.times i.castSucc)) halpha_meas hIntBase hspot_int
  have hce4 := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (m := ℱ (grid.times i.castSucc)) hcur_meas.stronglyMeasurable hIntHoldSq hspot2_int
  have hce_spot := condExp_jdPrice_step hJD S₀ μ σ grid i hmom1
  have hce_cross := condExp_jdPrice_mul_bsValue_step hJD S₀ μ σ grid i hg_meas hmom1 hIntCrossBS
  have hce_sq := condExp_jdPrice_sq_step hJD S₀ μ σ grid i hmom1 hmom2
  filter_upwards [hce1, hce2, hce3, hce4, hce_spot, hce_cross, hce_sq] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.mul_apply]
  dsimp only [holdSq, crossBS, spotNext]
  rw [show (fun ω ↦ πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω ^ 2) =
      πN.holdings i * fun ω ↦ jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω ^ 2 from rfl,
    h4, Pi.mul_apply, h5, h6, h7, clhTestU_def]

/-- **Quadratic-plus-absolute-value expansion of `clhCondObjective` (Theorem 4.1)**:
for any `ℱ_{t_i}`-measurable candidate holding `x : Ω → ℝ` satisfying the step `L^2`
integrability conditions,
`clhCondObjective ... x ω = a_i(ω) (x(ω) - π^N_{t_i}(ω))^2 + b_i(ω) |x(ω) - π^N_{t_i}(ω)| + c_i(ω)`
almost surely. -/
theorem clhCondObjective_eq_quadAbsObj (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ κ V₀ : ℝ) {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hIntBase : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntResSq : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    {x : Ω → ℝ}
    (hx_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)] x)
    (hx_sq : Integrable (fun ω ↦
      (x ω - πN.holdings i ω) ^ 2 * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hx_cross : Integrable (fun ω ↦
      |x ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P) :
    clhCondObjective P
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi)
        (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ g grid πN i x =ᵐ[P]
      fun ω ↦
        quadAbsObj
          (clhQuadCoeffA S₀ μ σ κ lam F W N ξ grid i ω)
          (clhQuadCoeffB S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω)
          (πN.holdings i ω)
          (clhQuadCoeffC P
            (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
              hJD.measurable_xi)
            S₀ μ σ κ V₀ W N ξ g grid πN i ω)
          (x ω) := by
  have : IsProbabilityMeasure P := hJD.isProbabilityMeasure
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let spotNext : Ω → ℝ := jdPrice S₀ μ σ W N ξ (grid.times i.succ)
  let resFn : Ω → ℝ := fun ω ↦
    portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
      g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
      πN.holdings i ω *
        (spotNext ω - jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
  let dxSq : Ω → ℝ := fun ω ↦ (x ω - πN.holdings i ω) ^ 2
  let dxAbs : Ω → ℝ := fun ω ↦ |x ω - πN.holdings i ω|
  let t1 : Ω → ℝ := fun ω ↦ κ ^ 2 * (dxSq ω * (spotNext ω) ^ 2)
  let t2 : Ω → ℝ := fun ω ↦ (2 * κ) * (dxAbs ω * (spotNext ω * resFn ω))
  let t3 : Ω → ℝ := fun ω ↦ (resFn ω) ^ 2
  have hsplit : (fun ω ↦
        (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
            (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
            (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) =
      (t1 - t2) + t3 := by
    ext ω
    calc (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
            (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
            (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2
        = κ ^ 2 * (|x ω - πN.holdings i ω| ^ 2 * (spotNext ω) ^ 2) -
            (2 * κ) * (|x ω - πN.holdings i ω| * (spotNext ω * resFn ω)) + (resFn ω) ^ 2 := by
          simp only [resFn, spotNext, oneStepCandidateValue_def]
          ring
      _ = ((t1 - t2) + t3) ω := by
          simp only [Pi.add_apply, Pi.sub_apply, t1, t2, t3, dxSq, dxAbs]
          rw [sq_abs]
  have hdx_meas : Measurable[ℱ (grid.times i.castSucc)] (fun ω ↦ x ω - πN.holdings i ω) :=
    hx_meas.sub (m := ℱ (grid.times i.castSucc)) hcur_meas
  have hdxSq_meas : StronglyMeasurable[ℱ (grid.times i.castSucc)] dxSq :=
    (hdx_meas.pow_const 2).stronglyMeasurable
  have hdxAbs_meas : StronglyMeasurable[ℱ (grid.times i.castSucc)] dxAbs :=
    (continuous_norm.measurable.comp hdx_meas).stronglyMeasurable
  have hmom2' : ∀ j ≤ 2, Integrable (fun y : ℝ ↦ y ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom1
    · exact hmom2
  have hspot2_int : Integrable (fun ω ↦ (spotNext ω) ^ 2) P :=
    hJD.integrable_jdPrice_pow S₀ μ σ (grid.times i.succ) 2 hmom2'
  have hcross_int : Integrable (fun ω ↦ spotNext ω * resFn ω) P := by
    have heq : (fun ω ↦ spotNext ω * resFn ω) =
        fun ω ↦ ((portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
          πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) * spotNext ω -
          spotNext ω * g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) +
          πN.holdings i ω * (spotNext ω) ^ 2 := by
      ext ω
      simp only [resFn]
      ring
    rw [heq]
    exact (hIntBase.sub hIntCrossBS).add hIntHoldSq
  have ht1_int : Integrable t1 P := hx_sq.const_mul (κ ^ 2)
  have ht2_int : Integrable t2 P := hx_cross.const_mul (2 * κ)
  rw [clhCondObjective_def, hsplit]
  have hce1 := condExp_add (μ := P) (f := t1 - t2) (g := t3)
    (ht1_int.sub ht2_int) hIntResSq (ℱ (grid.times i.castSucc))
  have hce2 := condExp_sub (μ := P) (f := t1) (g := t2)
    ht1_int ht2_int (ℱ (grid.times i.castSucc))
  have hce3 := condExp_smul (μ := P) (𝕜 := ℝ) (κ ^ 2)
    (fun ω ↦ dxSq ω * (spotNext ω) ^ 2) (ℱ (grid.times i.castSucc))
  have hce4 := condExp_smul (μ := P) (𝕜 := ℝ) (2 * κ)
    (fun ω ↦ dxAbs ω * (spotNext ω * resFn ω)) (ℱ (grid.times i.castSucc))
  have hce5 := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (m := ℱ (grid.times i.castSucc)) hdxSq_meas hx_sq hspot2_int
  have hce6 := condExp_mul_of_stronglyMeasurable_left (μ := P)
    (m := ℱ (grid.times i.castSucc)) hdxAbs_meas hx_cross hcross_int
  have hce_sq := condExp_jdPrice_sq_step hJD S₀ μ σ grid i hmom1 hmom2
  have hce_res := condExp_jdPrice_mul_residual_step hJD S₀ μ σ κ V₀ grid πN i hg_meas
    hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq
  filter_upwards [hce1, hce2, hce3, hce4, hce5, hce6, hce_sq, hce_res] with
    ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.add_apply, h2, Pi.sub_apply,
    show t1 = κ ^ 2 • (fun ω ↦ dxSq ω * (spotNext ω) ^ 2) from rfl,
    show t2 = (2 * κ) • (fun ω ↦ dxAbs ω * (spotNext ω * resFn ω)) from rfl,
    h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul]
  dsimp only [spotNext, resFn, t3]
  rw [show (fun ω ↦ dxSq ω * jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω ^ 2) = dxSq * _ from rfl,
    show (fun ω ↦ dxAbs ω * _) = dxAbs * _ from rfl,
    h5, Pi.mul_apply, h6, Pi.mul_apply, h7, h8]
  simp only [dxSq, dxAbs, quadAbsObj_apply, clhQuadCoeffA_apply, clhQuadCoeffB_apply,
    clhQuadCoeffC_apply]
  ring

private def clhStepResidual {n : ℕ} (S₀ μ σ κ V₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (g : ℝ → ℝ → ℝ) (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) : ℝ :=
  portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
    g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
    πN.holdings i ω *
      (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
        jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)

private lemma measurable_clhStepResidual (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ κ V₀ : ℝ) {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i)) :
    Measurable (clhStepResidual S₀ μ σ κ V₀ W N ξ g grid πN i) := by
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  have hVi_amb := hVi_meas.mono (ℱ.le _) le_rfl
  have hcur_amb := hcur_meas.mono (ℱ.le _) le_rfl
  have hSn_amb := (hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.succ)).mono
    (ℱ.le _) le_rfl
  have hSc_amb := (hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.castSucc)).mono
    (ℱ.le _) le_rfl
  have hBS_amb := hg_meas.comp
    ((hJD.measurable_bsPrice_filtration S₀ μ σ (grid.times i.succ)).mono (ℱ.le _) le_rfl)
  exact (hVi_amb.sub hBS_amb).add (hcur_amb.mul (hSn_amb.sub hSc_amb))

private lemma integrable_oneStepCandidate_sq_of_bound (hJD : IsJumpDiffusion P lam F W N ξ)
    (S₀ μ σ κ V₀ : ℝ) {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hIntBase : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntResSq : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    {x : Ω → ℝ}
    (hx_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)] x)
    {M : ℝ} (_hM : 0 ≤ M) (hx_bdd : ∀ ω, |x ω - πN.holdings i ω| ≤ M) :
    Integrable (fun ω ↦
      (x ω - πN.holdings i ω) ^ 2 * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P ∧
    Integrable (fun ω ↦
      |x ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P ∧
    Integrable (fun ω ↦
      (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
          (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) P := by
  have : IsProbabilityMeasure F := hJD.isProbabilityMeasure_jump
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let resFn := clhStepResidual S₀ μ σ κ V₀ W N ξ g grid πN i
  have hmom2' : ∀ j ≤ 2, Integrable (fun y : ℝ ↦ y ^ j) F := fun j hj ↦ by
    interval_cases j
    · simp
    · simpa only [pow_one] using hmom1
    · exact hmom2
  have hspot2_int : Integrable (fun ω ↦
      (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P :=
    hJD.integrable_jdPrice_pow S₀ μ σ (grid.times i.succ) 2 hmom2'
  have hcross_int : Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω) P := by
    have heq : (fun ω ↦ jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω) =
        fun ω ↦ ((portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
          πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
            jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
          jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) +
          πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2 := by
      ext ω
      simp only [resFn, clhStepResidual]
      ring
    rw [heq]
    exact (hIntBase.sub hIntCrossBS).add hIntHoldSq
  have hdx_meas : Measurable (fun ω ↦ x ω - πN.holdings i ω) :=
    ((hx_meas.sub (m := ℱ (grid.times i.castSucc)) hcur_meas).mono (ℱ.le _) le_rfl)
  have hspot_meas : Measurable (jdPrice S₀ μ σ W N ξ (grid.times i.succ)) :=
    (hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.succ)).mono (ℱ.le _) le_rfl
  have hres_meas : Measurable resFn :=
    measurable_clhStepResidual hJD S₀ μ σ κ V₀ grid πN i hg_meas hVi_meas hcur_meas
  have hx_sq : Integrable (fun ω ↦
      (x ω - πN.holdings i ω) ^ 2 * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P := by
    refine (hspot2_int.const_mul (M ^ 2)).mono'
      (((hdx_meas.pow_const 2).mul (hspot_meas.pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_sq, ← sq_abs (x ω - πN.holdings i ω)]
    have hsq : |x ω - πN.holdings i ω| ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hx_bdd ω) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hx_cross : Integrable (fun ω ↦
      |x ω - πN.holdings i ω| * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω)) P := by
    refine (hcross_int.norm.const_mul M).mono'
      (((continuous_norm.measurable.comp hdx_meas).mul
        (hspot_meas.mul hres_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right (hx_bdd ω) (abs_nonneg _)
  refine ⟨hx_sq, hx_cross, ?_⟩
  have hsplit : (fun ω ↦
        (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
            (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
            (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) =
      fun ω ↦ κ ^ 2 * ((x ω - πN.holdings i ω) ^ 2 *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) -
        (2 * κ) * (|x ω - πN.holdings i ω| *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω)) + (resFn ω) ^ 2 := by
    ext ω
    calc (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
            (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
            (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2
        = κ ^ 2 * (|x ω - πN.holdings i ω| ^ 2 *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) -
            (2 * κ) * (|x ω - πN.holdings i ω| *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω)) + (resFn ω) ^ 2 := by
          simp only [resFn, clhStepResidual, oneStepCandidateValue_def]
          ring
      _ = κ ^ 2 * ((x ω - πN.holdings i ω) ^ 2 *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) -
            (2 * κ) * (|x ω - πN.holdings i ω| *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω)) + (resFn ω) ^ 2 := by
          rw [sq_abs]
  rw [hsplit]
  exact ((hx_sq.const_mul (κ ^ 2)).sub (hx_cross.const_mul (2 * κ))).add hIntResSq

private lemma integrable_step_terms_of_candidate_sq (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hIntResSq : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    {x : Ω → ℝ}
    (hx_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)] x)
    (hx_int : Integrable (fun ω ↦
      (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
          (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) P) :
    Integrable (fun ω ↦
      (x ω - πN.holdings i ω) ^ 2 * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P ∧
    Integrable (fun ω ↦
      |x ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P := by
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let resFn := clhStepResidual S₀ μ σ κ V₀ W N ξ g grid πN i
  let costFn : Ω → ℝ := fun ω ↦
    κ * jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * |x ω - πN.holdings i ω|
  have hdx_meas : Measurable (fun ω ↦ x ω - πN.holdings i ω) :=
    ((hx_meas.sub (m := ℱ (grid.times i.castSucc)) hcur_meas).mono (ℱ.le _) le_rfl)
  have hspot_meas : Measurable (jdPrice S₀ μ σ W N ξ (grid.times i.succ)) :=
    (hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.succ)).mono (ℱ.le _) le_rfl
  have hres_meas : Measurable resFn :=
    measurable_clhStepResidual hJD S₀ μ σ κ V₀ grid πN i hg_meas hVi_meas hcur_meas
  have hcost_meas : Measurable costFn :=
    (measurable_const.mul hspot_meas).mul (continuous_norm.measurable.comp hdx_meas)
  have hdiff_eq : (fun ω ↦ (resFn ω - costFn ω) ^ 2) =
      fun ω ↦
        (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
            (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
            (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2 := by
    ext ω
    simp only [resFn, clhStepResidual, costFn, oneStepCandidateValue_def]
    ring
  have hdiff_int : Integrable (fun ω ↦ (resFn ω - costFn ω) ^ 2) P := by
    rwa [hdiff_eq]
  have hcost2_int : Integrable (fun ω ↦ (costFn ω) ^ 2) P := by
    refine ((hIntResSq.add hdiff_int).const_mul 2).mono'
      ((hcost_meas.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    simp only [Pi.add_apply, resFn, clhStepResidual]
    set R : ℝ := portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
      g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
      πN.holdings i ω *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
          jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
    set C : ℝ := costFn ω
    have hsq : 0 ≤ (2 * R - C) ^ 2 := sq_nonneg _
    linarith
  have hκ2_ne : κ ^ 2 ≠ 0 := (sq_pos_of_pos hκ).ne'
  have h2κ_ne : 2 * κ ≠ 0 := by positivity
  have hx_sq : Integrable (fun ω ↦
      (x ω - πN.holdings i ω) ^ 2 * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P := by
    have heq : (fun ω ↦
          (x ω - πN.holdings i ω) ^ 2 * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) =
        fun ω ↦ (1 / κ ^ 2) * (costFn ω) ^ 2 := by
      ext ω
      simp only [costFn]
      have habs2 : |x ω - πN.holdings i ω| ^ 2 = (x ω - πN.holdings i ω) ^ 2 := sq_abs _
      field_simp [hκ2_ne]
      rw [habs2]
      ring
    rw [heq]
    exact hcost2_int.const_mul _
  have hx_cross : Integrable (fun ω ↦
      |x ω - πN.holdings i ω| * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω)) P := by
    have heq : (fun ω ↦
          |x ω - πN.holdings i ω| * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω * resFn ω)) =
        fun ω ↦ (1 / (2 * κ)) * ((resFn ω) ^ 2 + (costFn ω) ^ 2 - (resFn ω - costFn ω) ^ 2) := by
      ext ω
      simp only [costFn]
      field_simp [h2κ_ne]
      ring
    rw [heq]
    exact ((hIntResSq.add hcost2_int).sub hdiff_int).const_mul _
  exact ⟨hx_sq, hx_cross⟩

end ExpansionProofs

/-! ### 3. Characterization of CLH Strategies (`thm: CLH`, `eq: long`, `eq: short`) -/

section CLHCharacterization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0} {F : Measure ℝ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}

/-- **One-step CLH characterization (`thm: CLH`, `eq: long`, `eq: short`)**:
for `S₀ > 0`, `κ > 0`, and predictable holdings at step `i`, `π^N_{t_{i+1}}` minimizes
`clhCondObjective` almost surely among all `ℱ_{t_i}`-measurable square-integrable candidates if
and only if almost surely:
* when `U_{t_i}(ω) ≤ 0`, `π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω)` (no trade);
* when `U_{t_i}(ω) > 0`,
  `π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω) ± U_{t_i}(ω) / (κ \widehat{S^2}_{t_{i+1}}(t_i)(ω))`. -/
theorem clh_step_iff (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (g (grid.times i.succ : ℝ)))
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hVi_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc))
    (hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i))
    (hnext_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (strategyAt πN i.succ))
    (hIntBase : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntResSq : Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    (hIntStepSq : Integrable (fun ω ↦
      (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntStepCross : Integrable (fun ω ↦
      |strategyAt πN i.succ ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P) :
    (∀ x : Ω → ℝ,
      Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
        hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)] x →
      Integrable (fun ω ↦
        (oneStepCandidateValue (jdPrice S₀ μ σ W N ξ) κ
            (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω)
            (πN.holdings i ω) (x ω) (grid.times i.castSucc) (grid.times i.succ) ω -
          g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) ^ 2) P →
      clhCondObjective P
          (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
            hJD.measurable_xi)
          (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ g grid πN i (strategyAt πN i.succ) ≤ᵐ[P]
        clhCondObjective P
          (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
            hJD.measurable_xi)
          (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ g grid πN i x) ↔
      ∀ᵐ ω ∂P,
        (clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω ≤ 0 →
          strategyAt πN i.succ ω = πN.holdings i ω) ∧
        (0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω →
          strategyAt πN i.succ ω =
            πN.holdings i ω +
              clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
                (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω) ∨
          strategyAt πN i.succ ω =
            πN.holdings i ω -
              clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
                (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω)) := by
  let ℱ := jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
    hJD.measurable_xi
  let aFn : Ω → ℝ := clhQuadCoeffA S₀ μ σ κ lam F W N ξ grid i
  let bFn : Ω → ℝ := clhQuadCoeffB S₀ μ σ κ V₀ lam F W N ξ g grid πN i
  let cFn : Ω → ℝ := clhQuadCoeffC P ℱ S₀ μ σ κ V₀ W N ξ g grid πN i
  have hobj_strat := clhCondObjective_eq_quadAbsObj hJD S₀ μ σ κ V₀ grid πN i hg_meas
    hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq hIntResSq
    hnext_meas hIntStepSq hIntStepCross
  have ha_pos : ∀ ω, 0 < aFn ω := fun ω ↦
    clhQuadCoeffA_pos hS₀ hκ lam F hJD.jump_gt_neg_one grid i ω
  have hS2_pos : ∀ ω, 0 < condSecondMomentSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω := fun ω ↦
    condSecondMomentSpot_pos hS₀ μ σ lam F hJD.jump_gt_neg_one _ _ ω
  have hdiv_eq : ∀ ω,
      bFn ω / (2 * aFn ω) =
        -(clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω)) := by
    intro ω
    have hS2_ne : condSecondMomentSpot S₀ μ σ lam F W N ξ
        (grid.times i.castSucc) (grid.times i.succ) ω ≠ 0 := (hS2_pos ω).ne'
    simp only [aFn, bFn, clhQuadCoeffA_apply, clhQuadCoeffB_apply]
    field_simp [hκ.ne', hS2_ne]
  constructor
  · intro hmin
    have h0_bdd : ∀ ω, |πN.holdings i ω - πN.holdings i ω| ≤ 0 := fun ω ↦ by simp
    obtain ⟨h0_sq, h0_cross, h0_int⟩ := integrable_oneStepCandidate_sq_of_bound hJD S₀ μ σ κ V₀
      grid πN i hg_meas hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq hIntResSq
      hcur_meas le_rfl h0_bdd
    have hobj_0 := clhCondObjective_eq_quadAbsObj hJD S₀ μ σ κ V₀ grid πN i hg_meas
      hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq hIntResSq
      hcur_meas h0_sq h0_cross
    have hle_0 : ∀ᵐ ω ∂P,
        quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω) (strategyAt πN i.succ ω) ≤
          quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω) (πN.holdings i ω) := by
      filter_upwards [hmin (πN.holdings i) hcur_meas h0_int, hobj_strat, hobj_0] with ω h1 h2 h3
      rwa [← h2, ← h3]
    let stepRatio : Ω → ℝ := fun ω ↦
      clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
        (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
          (grid.times i.castSucc) (grid.times i.succ) ω)
    have hSc_meas := hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times i.castSucc)
    have hBS_meas := hJD.measurable_bsPrice_filtration S₀ μ σ (grid.times i.castSucc)
    have hS1_meas : Measurable[ℱ (grid.times i.castSucc)]
        (condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ)) := by
      rw [show condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) = _ from
        funext (condMeanSpot_def S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ))]
      exact hSc_meas.mul measurable_const
    have hS2_meas : Measurable[ℱ (grid.times i.castSucc)]
        (condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ)) := by
      rw [show condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) =
          _ from funext (condSecondMomentSpot_def S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ))]
      exact (hSc_meas.pow_const 2).mul measurable_const
    have hU_meas : Measurable[ℱ (grid.times i.castSucc)]
        (clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i) := by
      have hSV_meas : Measurable[ℱ (grid.times i.castSucc)]
          (condSpotMulBSValue S₀ μ σ lam F W N ξ g
            (grid.times i.castSucc) (grid.times i.succ)) := by
        let fn : ℝ × ℝ → ℝ := fun p ↦
          p.1 * Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) *
            ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))) *
          ∫ z, Real.exp (σ * z) * g (grid.times i.succ)
            (p.2 * Real.exp ((μ - σ ^ 2 / 2) *
              ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ)) + σ * z))
            ∂gaussianReal 0 (grid.times i.succ - grid.times i.castSucc)
        have hfn_meas : Measurable fn := by
          let hg2 : ℝ → ℝ → ℝ := fun p2 z ↦ Real.exp (σ * z) *
            g (grid.times i.succ) (p2 * Real.exp ((μ - σ ^ 2 / 2) *
              ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ)) + σ * z))
          have hg2_meas : Measurable (Function.uncurry hg2) :=
            (measurable_exp.comp (measurable_const.mul measurable_snd)).mul
              (hg_meas.comp (measurable_fst.mul (measurable_exp.comp
                (measurable_const.add (measurable_const.mul measurable_snd)))))
          have hint_meas : Measurable (fun p2 : ℝ ↦
              ∫ z, hg2 p2 z ∂gaussianReal 0 (grid.times i.succ - grid.times i.castSucc)) :=
            hg2_meas.stronglyMeasurable.integral_prod_right'.measurable
          exact (measurable_fst.mul measurable_const).mul (hint_meas.comp measurable_snd)
        rw [show condSpotMulBSValue S₀ μ σ lam F W N ξ g
              (grid.times i.castSucc) (grid.times i.succ) = _ from
          funext (condSpotMulBSValue_def S₀ μ σ lam F W N ξ g
            (grid.times i.castSucc) (grid.times i.succ))]
        exact hfn_meas.comp (hSc_meas.prodMk hBS_meas)
      rw [show clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i = _ from
        funext (clhTestU_def S₀ μ σ κ V₀ lam F W N ξ g grid πN i)]
      exact (((hVi_meas.sub (hcur_meas.mul hSc_meas)).mul hS1_meas).sub hSV_meas).add
        (hcur_meas.mul hS2_meas)
    have hratio_meas : Measurable[ℱ (grid.times i.castSucc)] stepRatio :=
      hU_meas.div (measurable_const.mul hS2_meas)
    have hle_trunc : ∀ M : ℕ, ∀ᵐ ω ∂P,
        |stepRatio ω| ≤ (M : ℝ) →
          quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω) (strategyAt πN i.succ ω) ≤
            quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω)
              (πN.holdings i ω + stepRatio ω) := by
      intro M
      let xM : Ω → ℝ := fun ω ↦
        if |stepRatio ω| ≤ (M : ℝ) then πN.holdings i ω + stepRatio ω else πN.holdings i ω
      have hxM_meas : Measurable[ℱ (grid.times i.castSucc)] xM := by
        have hset : MeasurableSet[ℱ (grid.times i.castSucc)] {ω | |stepRatio ω| ≤ (M : ℝ)} :=
          (continuous_norm.measurable.comp hratio_meas) measurableSet_Iic
        exact Measurable.ite hset (hcur_meas.add hratio_meas) hcur_meas
      have hxM_bdd : ∀ ω, |xM ω - πN.holdings i ω| ≤ (M : ℝ) := by
        intro ω
        dsimp only [xM]
        split_ifs with hle
        · simpa using hle
        · simp
      obtain ⟨hxM_sq, hxM_cross, hxM_int⟩ := integrable_oneStepCandidate_sq_of_bound hJD S₀ μ σ κ V₀
        grid πN i hg_meas hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq hIntResSq
        hxM_meas (Nat.cast_nonneg M) hxM_bdd
      have hobj_xM := clhCondObjective_eq_quadAbsObj hJD S₀ μ σ κ V₀ grid πN i hg_meas
        hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq hIntResSq
        hxM_meas hxM_sq hxM_cross
      filter_upwards [hmin xM hxM_meas hxM_int, hobj_strat, hobj_xM] with ω h1 h2 h3 hle
      have h4 : quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω) (strategyAt πN i.succ ω) ≤
          quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω) (xM ω) := by
        rwa [← h2, ← h3]
      have hxM_eq : xM ω = πN.holdings i ω + stepRatio ω :=
        ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rwa [hxM_eq] at h4
    rw [← ae_all_iff] at hle_trunc
    filter_upwards [hle_0, hle_trunc] with ω h0 htrunc
    refine ⟨fun hU_le ↦ ?_, fun hU_pos ↦ ?_⟩
    · have hb_nonneg : 0 ≤ bFn ω := by
        simp only [bFn, clhQuadCoeffB_apply]
        nlinarith
      exact eq_of_quadAbsObj_le_of_nonneg (ha_pos ω) hb_nonneg h0
    · have hb_neg : bFn ω < 0 := by
        simp only [bFn, clhQuadCoeffB_apply]
        nlinarith
      obtain ⟨M, hM⟩ := exists_nat_ge |stepRatio ω|
      have hle_opt : quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω)
          (strategyAt πN i.succ ω) ≤
            quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω)
              (πN.holdings i ω + stepRatio ω) := htrunc M hM
      have hright_eq : πN.holdings i ω - bFn ω / (2 * aFn ω) =
          πN.holdings i ω + stepRatio ω := by
        rw [hdiv_eq ω]; ring
      have hleft_eq : πN.holdings i ω + bFn ω / (2 * aFn ω) =
          πN.holdings i ω - stepRatio ω := by
        rw [hdiv_eq ω]; ring
      have hmin_on : IsMinOn (quadAbsObj (aFn ω) (bFn ω) (πN.holdings i ω) (cFn ω)) Set.univ
          (strategyAt πN i.succ ω) := by
        rw [isMinOn_univ_iff]
        intro y
        have hmin_r := isMinOn_univ_iff.mp
          (isMinOn_quadAbsObj_of_neg_right (x₀ := πN.holdings i ω) (c := cFn ω)
            (ha_pos ω) hb_neg) y
        rw [hright_eq] at hmin_r
        exact hle_opt.trans hmin_r
      rcases (isMinOn_quadAbsObj_of_neg_iff (ha_pos ω) hb_neg).mp hmin_on with hL | hR
      · right; rwa [hleft_eq] at hL
      · left; rwa [hright_eq] at hR
  · intro hopt x hx_meas hx_int
    obtain ⟨hx_sq, hx_cross⟩ := integrable_step_terms_of_candidate_sq hJD hκ grid πN i hg_meas
      hVi_meas hcur_meas hIntResSq hx_meas hx_int
    have hobj_x := clhCondObjective_eq_quadAbsObj hJD S₀ μ σ κ V₀ grid πN i hg_meas
      hmom1 hmom2 hVi_meas hcur_meas hIntBase hIntCrossBS hIntHoldSq hIntResSq
      hx_meas hx_sq hx_cross
    filter_upwards [hobj_strat, hobj_x, hopt] with ω h1 h2 ⟨h_le, h_gt⟩
    rw [h1, h2]
    rcases le_or_gt (clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω) 0 with hU_le | hU_pos
    · have hb_nonneg : 0 ≤ bFn ω := by
        simp only [bFn, clhQuadCoeffB_apply]
        nlinarith
      rw [h_le hU_le]
      exact isMinOn_univ_iff.mp
        (isMinOn_quadAbsObj_of_nonneg (x₀ := πN.holdings i ω) (c := cFn ω)
          (ha_pos ω) hb_nonneg) (x ω)
    · have hb_neg : bFn ω < 0 := by
        simp only [bFn, clhQuadCoeffB_apply]
        nlinarith
      rcases h_gt hU_pos with hlong | hshort
      · rw [hlong, show πN.holdings i ω +
            clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
              (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                (grid.times i.castSucc) (grid.times i.succ) ω) =
            πN.holdings i ω - bFn ω / (2 * aFn ω) by rw [hdiv_eq ω]; ring]
        exact isMinOn_univ_iff.mp
          (isMinOn_quadAbsObj_of_neg_right (x₀ := πN.holdings i ω) (c := cFn ω)
            (ha_pos ω) hb_neg) (x ω)
      · rw [hshort, show πN.holdings i ω -
            clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
              (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                (grid.times i.castSucc) (grid.times i.succ) ω) =
            πN.holdings i ω + bFn ω / (2 * aFn ω) by rw [hdiv_eq ω]; ring]
        exact isMinOn_univ_iff.mp
          (isMinOn_quadAbsObj_of_neg_left (x₀ := πN.holdings i ω) (c := cFn ω)
            (ha_pos ω) hb_neg) (x ω)

/-- **Theorem 4.1 (`thm: CLH`, `eq: long`, `eq: short`)**: for a predictable discrete strategy
`π^N`, `S₀ > 0`, and `κ > 0`, `π^N` is a Conditional Least-Squares Hedging (CLH) strategy if and
only if at every trading step `i : Fin n`, almost surely:
* (I) if `U_{t_i}(ω) ≤ 0`, then `^*π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω)`;
* (II) if `U_{t_i}(ω) > 0`, then `^*π^N_{t_{i+1}}(ω)` equals either
  `π^N_{t_i}(ω) + U_{t_i}(ω) / (κ \widehat{S^2}_{t_{i+1}}(t_i)(ω))` (long) or
  `π^N_{t_i}(ω) - U_{t_i}(ω) / (κ \widehat{S^2}_{t_{i+1}}(t_i)(ω))` (short). -/
theorem thm_CLH (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (hpred : IsPredictableDiscreteStrategy
      (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
        hJD.measurable_xi) grid πN)
    {g : ℝ → ℝ → ℝ} (hg_meas : ∀ i : Fin n, Measurable (g (grid.times i.succ : ℝ)))
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hIntBase : ∀ i : Fin n, Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : ∀ i : Fin n, Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : ∀ i : Fin n, Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntResSq : ∀ i : Fin n, Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    (hIntStepSq : ∀ i : Fin n, Integrable (fun ω ↦
      (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntStepCross : ∀ i : Fin n, Integrable (fun ω ↦
      |strategyAt πN i.succ ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P) :
    IsCLHStrategy P
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi)
        (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ g grid πN ↔
      ∀ i : Fin n, ∀ᵐ ω ∂P,
        (clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω ≤ 0 →
          strategyAt πN i.succ ω = πN.holdings i ω) ∧
        (0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω →
          strategyAt πN i.succ ω =
            πN.holdings i ω +
              clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
                (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω) ∨
          strategyAt πN i.succ ω =
            πN.holdings i ω -
              clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
                (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω)) := by
  rw [isCLHStrategy_iff]
  refine forall_congr' fun i ↦ ?_
  have hVi_meas := measurable_portfolioValue
    (fun k ↦ hJD.measurable_jdPrice_filtration S₀ μ σ (grid.times k))
    κ V₀ hpred.isAdapted i.castSucc
  have hcur_meas : Measurable[(jumpDiffusionFiltration W N ξ hJD.measurable_W
      hJD.isPoisson.measurable hJD.measurable_xi) (grid.times i.castSucc)]
      (πN.holdings i) := by
    have h0 := isAdaptedDiscreteStrategy_iff.mp hpred.isAdapted i.castSucc
    rwa [show strategyAt πN i.castSucc = πN.holdings i from
      funext (strategyAt_castSucc πN i)] at h0
  exact clh_step_iff hJD hS₀ hκ grid πN i (hg_meas i) hmom1 hmom2
    hVi_meas hcur_meas ((isPredictableDiscreteStrategy_iff.mp hpred).2 i)
    (hIntBase i) (hIntCrossBS i) (hIntHoldSq i)
    (hIntResSq i) (hIntStepSq i) (hIntStepCross i)

/-- Alias for `thm_CLH` matching `cmh_iff`. -/
theorem clh_iff (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {n : ℕ} (grid : TradingGrid n) (πN : DiscreteStrategy n Ω)
    (hpred : IsPredictableDiscreteStrategy
      (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
        hJD.measurable_xi) grid πN)
    {g : ℝ → ℝ → ℝ} (hg_meas : ∀ i : Fin n, Measurable (g (grid.times i.succ : ℝ)))
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hIntBase : ∀ i : Fin n, Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : ∀ i : Fin n, Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : ∀ i : Fin n, Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntResSq : ∀ i : Fin n, Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    (hIntStepSq : ∀ i : Fin n, Integrable (fun ω ↦
      (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntStepCross : ∀ i : Fin n, Integrable (fun ω ↦
      |strategyAt πN i.succ ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            g (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P) :
    IsCLHStrategy P
        (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
          hJD.measurable_xi)
        (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ g grid πN ↔
      ∀ i : Fin n, ∀ᵐ ω ∂P,
        (clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω ≤ 0 →
          strategyAt πN i.succ ω = πN.holdings i ω) ∧
        (0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω →
          strategyAt πN i.succ ω =
            πN.holdings i ω +
              clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
                (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω) ∨
          strategyAt πN i.succ ω =
            πN.holdings i ω -
              clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
                (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω)) :=
  thm_CLH hJD hS₀ hκ grid πN hpred hg_meas hmom1 hmom2
    hIntBase hIntCrossBS hIntHoldSq hIntResSq hIntStepSq hIntStepCross

end CLHCharacterization

/-! ### 4. Expanded Branches (`eq: long`, `eq: short`), Test (`rem: CLH_test`), and Scaling -/

section ExpandedBranchesAndRemarks

/-- **Expanded algebraic form of the long CLH update (`eq: long`, second equality)**:
`π^N_{t_i} + U_{t_i} / (κ \widehat{S^2}_{t_{i+1}}(t_i))` equals
`π^N_{t_i} + (1 / κ) * (π^N_{t_i} - (\widehat{S.V^π}_{t_{i+1}}(t_i) -`
`(V^{π^N, κ}_{t_i} - π^N_{t_i} S_{t_i}) Ŝ_{t_{i+1}}(t_i)) / \widehat{S^2}_{t_{i+1}}(t_i))`. -/
theorem clh_long_expanded {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : κ ≠ 0)
    (lam : ℝ≥0) (F : Measure ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) (g : ℝ → ℝ → ℝ) (grid : TradingGrid n)
    (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    πN.holdings i ω +
        clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) =
      πN.holdings i ω +
        (1 / κ) *
          (πN.holdings i ω -
            (condSpotMulBSValue S₀ μ σ lam F W N ξ g
                (grid.times i.castSucc) (grid.times i.succ) ω -
              (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
                πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
                condMeanSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω) /
              condSecondMomentSpot S₀ μ σ lam F W N ξ
                (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have hS2_ne : condSecondMomentSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω ≠ 0 :=
    (condSecondMomentSpot_pos hS₀ μ σ lam F hξ _ _ ω).ne'
  rw [clhTestU_def]
  field_simp [hκ, hS2_ne]
  ring

/-- **Expanded algebraic form of the short CLH update (`eq: short`, second equality)**:
`π^N_{t_i} - U_{t_i} / (κ \widehat{S^2}_{t_{i+1}}(t_i))` equals
`π^N_{t_i} - (1 / κ) * (π^N_{t_i} - (\widehat{S.V^π}_{t_{i+1}}(t_i) -`
`(V^{π^N, κ}_{t_i} - π^N_{t_i} S_{t_i}) Ŝ_{t_{i+1}}(t_i)) / \widehat{S^2}_{t_{i+1}}(t_i))`. -/
theorem clh_short_expanded {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : κ ≠ 0)
    (lam : ℝ≥0) (F : Measure ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) (g : ℝ → ℝ → ℝ) (grid : TradingGrid n)
    (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    πN.holdings i ω -
        clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) =
      πN.holdings i ω -
        (1 / κ) *
          (πN.holdings i ω -
            (condSpotMulBSValue S₀ μ σ lam F W N ξ g
                (grid.times i.castSucc) (grid.times i.succ) ω -
              (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
                πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
                condMeanSpot S₀ μ σ lam F W N ξ
                  (grid.times i.castSucc) (grid.times i.succ) ω) /
              condSecondMomentSpot S₀ μ σ lam F W N ξ
                (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have hS2_ne : condSecondMomentSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω ≠ 0 :=
    (condSecondMomentSpot_pos hS₀ μ σ lam F hξ _ _ ω).ne'
  rw [clhTestU_def]
  field_simp [hκ, hS2_ne]
  ring

/-- Empirical quantity
`ℓ^N_{t_i} = (V^{π^N, κ}_{t_i} - π^N_{t_i} S_{t_i}) Ŝ_{t_{i+1}}(t_i)`
`+ π^N_{t_i} \widehat{S^2}_{t_{i+1}}(t_i)` (`eq: ell_N`, Remark 4.3). -/
def clhEmpiricalEll {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) : ℝ :=
  (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
    πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
    condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω +
  πN.holdings i ω *
    condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω

/-- Unfolding lemma for `clhEmpiricalEll`. -/
theorem clhEmpiricalEll_def {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω =
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω +
      πN.holdings i ω *
        condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Pointwise evaluation lemma for `clhEmpiricalEll`. -/
@[simp]
theorem clhEmpiricalEll_apply {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω =
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        condMeanSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω +
      πN.holdings i ω *
        condSecondMomentSpot S₀ μ σ lam F W N ξ (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Theoretical quantity `ℓ^π_{t_i} = \widehat{S.V^π}_{t_{i+1}}(t_i)` (`eq: ell_p`, Remark 4.3). -/
def clhTheoreticalEll {n : ℕ} {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) : ℝ :=
  condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) ω

/-- Unfolding lemma for `clhTheoreticalEll`. -/
theorem clhTheoreticalEll_def {n : ℕ} {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω =
      condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Pointwise evaluation lemma for `clhTheoreticalEll`. -/
@[simp]
theorem clhTheoreticalEll_apply {n : ℕ} {Ω : Type*} (S₀ μ σ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (i : Fin n) (ω : Ω) :
    clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω =
      condSpotMulBSValue S₀ μ σ lam F W N ξ g (grid.times i.castSucc) (grid.times i.succ) ω := by
  rfl

/-- Decomposition `U_{t_i} = ℓ^N_{t_i} - ℓ^π_{t_i}` (Remark 4.3). -/
theorem clhTestU_eq_sub {n : ℕ} {Ω : Type*} (S₀ μ σ κ V₀ : ℝ) (lam : ℝ≥0) (F : Measure ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ)
    (grid : TradingGrid n) (πN : DiscreteStrategy n Ω) (i : Fin n) (ω : Ω) :
    clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω =
      clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
        clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω := by
  rw [clhTestU_def, clhEmpiricalEll_def, clhTheoreticalEll_def]
  ring

/-- **No-trade regime (`rem: CLH_test`)**: when `ℓ^N_{t_i}(ω) ≤ ℓ^π_{t_i}(ω)` (equivalently
`U_{t_i}(ω) ≤ 0`), any CLH-optimal step satisfies `^*π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω)`. -/
theorem clh_no_trade_of_ell_le {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ : ℝ} {lam : ℝ≥0}
    {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    {g : ℝ → ℝ → ℝ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} {i : Fin n} {ω : Ω}
    (hopt : clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω ≤ 0 →
      strategyAt πN i.succ ω = πN.holdings i ω)
    (hle : clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω ≤
      clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω) :
    strategyAt πN i.succ ω = πN.holdings i ω := by
  refine hopt ?_
  rw [clhTestU_eq_sub]
  linarith

/-- **Active rebalancing regime (`rem: CLH_test`)**: when `ℓ^N_{t_i}(ω) > ℓ^π_{t_i}(ω)`
(equivalently `U_{t_i}(ω) > 0`), any CLH-optimal step satisfies
`^*π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω) ± (ℓ^N_{t_i}(ω) - ℓ^π_{t_i}(ω))`
`  / (κ \widehat{S^2}_{t_{i+1}}(t_i)(ω))`. -/
theorem clh_trade_of_ell_gt {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ : ℝ} {lam : ℝ≥0}
    {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    {g : ℝ → ℝ → ℝ} {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} {i : Fin n} {ω : Ω}
    (hopt : 0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω →
      strategyAt πN i.succ ω =
        πN.holdings i ω +
          clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
            (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
              (grid.times i.castSucc) (grid.times i.succ) ω) ∨
      strategyAt πN i.succ ω =
        πN.holdings i ω -
          clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
            (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
              (grid.times i.castSucc) (grid.times i.succ) ω))
    (hgt : clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω <
      clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω) :
    strategyAt πN i.succ ω =
      πN.holdings i ω +
        (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
          clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω) /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) ∨
    strategyAt πN i.succ ω =
      πN.holdings i ω -
        (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
          clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω) /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have hU_pos : 0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω := by
    rw [clhTestU_eq_sub]
    linarith
  have h := hopt hU_pos
  rwa [clhTestU_eq_sub] at h

/-- **Jump-induced rebalancing magnitude (`rem: reason`, Remark 6.1)**: in an active CLH
rebalancing step (`U_{t_i}(ω) > 0`), the step size `|^*π^N_{t_{i+1}}(ω) - π^N_{t_i}(ω)|` equals
`(ℓ^N_{t_i}(ω) - ℓ^π_{t_i}(ω)) / (κ \widehat{S^2}_{t_{i+1}}(t_i)(ω))`, explaining the `1 / κ`
amplification of jump-induced discrepancies observed in Section 6. -/
theorem clh_step_jump_scaling {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ)
    {lam : ℝ≥0} {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ j ω, -1 < ξ j ω) {g : ℝ → ℝ → ℝ} {grid : TradingGrid n}
    {πN : DiscreteStrategy n Ω} {i : Fin n} {ω : Ω}
    (hU_pos : 0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω)
    (hstep :
      strategyAt πN i.succ ω =
        πN.holdings i ω +
          clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
            (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
              (grid.times i.castSucc) (grid.times i.succ) ω) ∨
      strategyAt πN i.succ ω =
        πN.holdings i ω -
          clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
            (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
              (grid.times i.castSucc) (grid.times i.succ) ω)) :
    |strategyAt πN i.succ ω - πN.holdings i ω| =
      (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
        clhTheoreticalEll S₀ μ σ lam F W N ξ g grid i ω) /
        (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
          (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have hS2_pos : 0 < condSecondMomentSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω :=
    condSecondMomentSpot_pos hS₀ μ σ lam F hξ _ _ ω
  have hden_pos : 0 < κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
      (grid.times i.castSucc) (grid.times i.succ) ω :=
    mul_pos hκ hS2_pos
  have hratio_pos : 0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
      (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
        (grid.times i.castSucc) (grid.times i.succ) ω) :=
    div_pos hU_pos hden_pos
  rw [← clhTestU_eq_sub]
  rcases hstep with hlong | hshort
  · have hdiff : strategyAt πN i.succ ω - πN.holdings i ω =
        clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) := by linarith
    rw [hdiff, abs_of_pos hratio_pos]
  · have hdiff : strategyAt πN i.succ ω - πN.holdings i ω =
        -(clhTestU S₀ μ σ κ V₀ lam F W N ξ g grid πN i ω /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω)) := by linarith
    rw [hdiff, abs_neg, abs_of_pos hratio_pos]

end ExpandedBranchesAndRemarks

end Papers.arxiv_2408_10785

end
