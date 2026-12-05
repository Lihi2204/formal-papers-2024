module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Bramao, Ilia Tarygin, "The New Era
   of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming",
   arXiv:2402.14844, https://arxiv.org/abs/2402.14844. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14844.ElasticityEstimation
public import Papers.arxiv_2402_14844.MultiIndexPricingQP
public import Papers.arxiv_2402_14844.SegmentQPOptimization
public import Papers.arxiv_2402_14844.SimulationAndLSTM
public import Papers.arxiv_2402_14844.UncertaintyAndRisk

/-!
# Dynamic Pricing via Supervised Learning and Quadratic Programming

Top-level umbrella module re-exporting and bridging the Lean 4 formalization of Gustavo Bramao
and Ilia Tarygin, *"The New Era of Dynamic Pricing: Synergizing Supervised Learning and Quadratic
Programming"* (`arXiv:2402.14844`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Formalization Summary

The source preprint is an applied operations-research and statistical-modeling paper formulating a
car-rental dynamic pricing pipeline rather than a theorem-proof pure-mathematics paper. Its
mathematical models, optimization problems, statistical estimators, and structural properties are
formalized across five modules in `namespace Papers.arxiv_2402_14844`:

1. **`Papers.arxiv_2402_14844.SimulationAndLSTM`** (Section II.1–II.2): rule-averaged baseline
   heuristic price `baselinePrice`, six-component simulation feature vector `PricingFeatures`,
   risk-adjusted margin objective `riskAdjustedObjective`, and the six-equation LSTM demand
   forecasting cell (`LSTMWeights`, `LSTMState`, `lstmStep`, `lstmRollout`) with open-unit-interval
   gate bounds, `(-1, 1)` candidate/hidden state bounds, cell-state growth bounds, `C^∞` input
   smoothness, and a concrete `Fin 2` hidden / `Fin 3` input witness.
2. **`Papers.arxiv_2402_14844.SegmentQPOptimization`** (Section II.3): booking segments
   `BookingSegment` (`long`, `medium`, `short`), linear-elasticity demand, revenue, cost, and
   margin equations, stochastic mean-variance quadratic optimization (`integral_segmentMargin_eq`,
   `variance_segmentMargin_eq`, `meanVarMarginObj`), global existence, uniqueness, and KKT
   optimality via `Optimization.qpObj` (`existsUnique_segmentQP_primalOpt`,
   `isSegmentQP_primalOpt_iff_exists_kkt`), risk-aversion comparative statics
   (`variance_le_of_meanVarOpt_le`), Euclidean policy risk aggregation `cumulativePolicyRisk`,
   choice and fleet-reallocation opportunity costs (`opportunityCost`, `vehicleOpportunityCost`),
   and a 3-segment witness.
3. **`Papers.arxiv_2402_14844.ElasticityEstimation`** (Section III): log-log price-demand
   specification `LogLogDemandPred`, equivalence to multiplicative power-law demand `powerLawDemand`
   with constant point price elasticity `pointElasticity_powerLawDemand`, finite-sample log-log OLS
   estimation (`logLogSlope`, `logLogIntercept`, `logLogR2`) with global optimality, noiseless
   recovery, and zero-mean exogeneity unbiasedness (`integral_logLogSlope_eq_of_zero_mean_error`),
   Bayesian Time-Varying Coefficient (BTVC) conjugate Gaussian posterior updating
   (`btvcPosteriorMeasure_eq_gaussianReal`, variance shrinkage, zero-predictor prior collapse),
   and Prophet additive time-series decomposition (`prophetForecast`).
4. **`Papers.arxiv_2402_14844.MultiIndexPricingQP`** (Appendix): multi-index horizon
   `PricingIdx N M L`, slice linear-elasticity demand and margin (`linearElasticityDemand`,
   `linearElasticityMargin`), daily fleet utilization `dailyUtilization` with nested `Finset.Icc`
   and `ContinuousAffineMap` representations, the multi-index quadratic pricing program
   `multiIndexTotalMargin` bridged to `Optimization.qpObj` (`multiIndexTotalMargin_eq_sub_qpObj`),
   global existence, uniqueness, and KKT optimality under both full-index and interior-box
   constraints (`existsUnique_optimalPricingFull`, `existsUnique_optimalPricingInteriorBox`),
   percentage-vs-fraction unit normalization, fleet-expansion monotonicity, and a concrete
   `N = 2, M = 1, L = 1` witness.
5. **`Papers.arxiv_2402_14844.UncertaintyAndRisk`** (Appendix, "Dealing with uncertainty"):
   independent normal sum and product moments (`indep_gaussianReal_add_hasLaw`,
   `indep_gaussianReal_mul_integral`, `indep_gaussianReal_mul_variance`), Gaussian law of random
   daily utilization (`hasLaw_randomUtilization_gaussianReal`), Gaussian two-tailed threshold risk
   probability (`utilizationRiskProb_eq_trueUtilRiskIntegral`), centered logistic CDF chance
   constraints (`utilizationChanceConstraint_logistic_iff`), and formal counterexamples and repairs
   for four mathematical discrepancies in the appendix.

Two figure files referenced in the LaTeX source (`solver_qp.png` and `utilization_risk.png`) are
not included in the staged LaTeX source directory; all mathematical equations and risk-area
integrals they illustrate are formalized directly from the compiled text.

## Main declarations

- Re-exports all public declarations from `Papers.arxiv_2402_14844.SimulationAndLSTM`,
  `Papers.arxiv_2402_14844.SegmentQPOptimization`,
  `Papers.arxiv_2402_14844.ElasticityEstimation`,
  `Papers.arxiv_2402_14844.MultiIndexPricingQP`, and
  `Papers.arxiv_2402_14844.UncertaintyAndRisk`.
- Cross-module bridge theorems in `Papers.arxiv_2402_14844`:
  - `Papers.arxiv_2402_14844.dailyUtilization_eq_trueUtilMean`: identifies the deterministic
    multi-index utilization `dailyUtilization` with `trueUtilMean` over active slices.
  - `Papers.arxiv_2402_14844.hasLaw_multiIndexRandomUtilization_gaussianReal`: derives the exact
    Gaussian law of stochastic multi-index daily utilization centered at `dailyUtilization`.

## Source correspondence

- `paper.tex` (`arXiv:2402.14844`, `CC BY 4.0`):
  - Section II.1–II.2: `Papers.arxiv_2402_14844.SimulationAndLSTM`
  - Section II.3: `Papers.arxiv_2402_14844.SegmentQPOptimization`
  - Section III: `Papers.arxiv_2402_14844.ElasticityEstimation`
  - Appendix (QP formulation): `Papers.arxiv_2402_14844.MultiIndexPricingQP`
  - Appendix ("Dealing with uncertainty"): `Papers.arxiv_2402_14844.UncertaintyAndRisk`

## Formalization Notes

See `README.md#formalization-notes` for four statement discrepancies in the Appendix
("Dealing with uncertainty") of `paper.tex`, together with compiling
counterexamples and repaired theorems in `Papers.arxiv_2402_14844.UncertaintyAndRisk`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2402_14844

/-- Identifies the deterministic multi-index daily utilization `dailyUtilization F D ε ΔP t`
from `MultiIndexPricingQP` with `trueUtilMean` over the filtered active index set
`Finset.univ.filter (isUtilActive t)` from `UncertaintyAndRisk`. -/
theorem dailyUtilization_eq_trueUtilMean {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) (t : Fin (N + 1)) :
    dailyUtilization F D ε ΔP t =
      trueUtilMean (F t) (Finset.univ.filter (isUtilActive t)) D
        (fun idx ↦ ε (idx.2.1, idx.2.2)) ΔP := by
  classical
  rw [dailyUtilization_eq_sum_pricingIdx, trueUtilMean_apply, Finset.sum_filter]
  congr 1

/-- Exact Gaussian law of stochastic multi-index daily utilization on day `t : Fin (N + 1)` under
mutually independent normal demand forecasts `Dhat idx ~ N(D idx, vD idx)`: the mean equals
`dailyUtilization F D ε ΔP t` and the variance equals `trueUtilVariance` over active slices. -/
theorem hasLaw_multiIndexRandomUtilization_gaussianReal {N M L : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {F : Fin (N + 1) → ℝ} {t : Fin (N + 1)}
    (hF : 0 < F t) {Dhat : PricingIdx N M L → Ω → ℝ} (hIndep : iIndepFun Dhat P)
    {D : PricingIdx N M L → ℝ} {vD : PricingIdx N M L → ℝ≥0}
    (hLaw : ∀ idx, isUtilActive t idx → HasLaw (Dhat idx) (gaussianReal (D idx) (vD idx)) P)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (ΔP : PricingIdx N M L → ℝ) :
    HasLaw
      (randomUtilization (F t) (Finset.univ.filter (isUtilActive t)) Dhat
        (fun idx ↦ ε (idx.2.1, idx.2.2)) ΔP)
      (gaussianReal (dailyUtilization F D ε ΔP t)
        (trueUtilVarianceNNReal (F t) (Finset.univ.filter (isUtilActive t))
          (fun idx ↦ ε (idx.2.1, idx.2.2)) ΔP vD)) P := by
  rw [dailyUtilization_eq_trueUtilMean]
  exact hasLaw_randomUtilization_gaussianReal hF (Finset.univ.filter (isUtilActive t)) hIndep
    (fun idx hidx ↦ hLaw idx (Finset.mem_filter.mp hidx).2)
    (fun idx ↦ ε (idx.2.1, idx.2.2)) ΔP

end Papers.arxiv_2402_14844
