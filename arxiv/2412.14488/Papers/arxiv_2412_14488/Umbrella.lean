module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_14488.Algorithm
public import Papers.arxiv_2412_14488.DoubleMomentum
public import Papers.arxiv_2412_14488.MeanSquaredCounterexample
public import Papers.arxiv_2412_14488.MultiMomentum
public import Papers.arxiv_2412_14488.Parameters
public import Papers.arxiv_2412_14488.Schedules

/-!
# Stochastic First-Order Method with Multi-Extrapolated Momentum (`arXiv:2412.14488v1`)

This umbrella module re-exports the Lean 4 formalization of Chuan He, *"A stochastic first-order
method with multi-extrapolated momentum for highly smooth unconstrained optimization"*
(`arXiv:2412.14488v1`, `https://arxiv.org/abs/2412.14488`), and instantiates both the `p = 3` and
general `p ≥ 2` convergence and sample-complexity theorems end-to-end on the non-mean-squared-smooth
Gaussian counterexample from Section 4 and Appendix A.

## Scope & Axioms

- Every declaration in `Papers.«arxiv-2412.14488»` is proved in Lean 4 with zero `sorry`s using
  only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalized sections: all theoretical results from Sections 2, 3, 5, and Appendix A, together with
  the explicit non-mean-squared-smooth stochastic gradient oracle `counterexampleOracle` on
  `EuclideanSpace ℝ (Fin 2)` from Section 4 and Appendix A.
- Experimental benchmark figures (Section 4): Section 4 also reports MATLAB numerical convergence
  plots on synthetic sigmoid data fitting and UCI datasets (`red wine quality`,
  `white wine quality`, and `real estate valuation`).

## Main declarations

- `Papers.«arxiv-2412.14488».Parameters`: convex-integral partial-sum bounds, complexity inversion
  lemma, Lagrange interpolation, and Vandermonde weight system (`lem:series`, `lem:rate-complexity`,
  `lem:lag-inter`, `lem:p-sol`).
- `Papers.«arxiv-2412.14488».Schedules`: parameter schedules and estimates for `p = 3` and
  general `p ≥ 2` (`lem:ppt-3`, `lem:pth-theta-p`).
- `Papers.«arxiv-2412.14488».Algorithm`: higher-order Taylor gradient bound, oracle assumptions,
  algorithm iterates, canonical filtration, and one-step descent (`lem:pth-desc`, `alg:unf-sfom`,
  `lem:1-desc`).
- `Papers.«arxiv-2412.14488».DoubleMomentum`: `p = 3` recurrence, potential descent, and
  `Otilde(ε^(-10/3))` rate (`lem:3rd-rec`, `thm:3rd-conv`, `cor:rate-3`).
- `Papers.«arxiv-2412.14488».MultiMomentum`: general `p ≥ 2` recurrence, potential descent, and
  `Otilde(ε^(-(3p+1)/p))` rate (`lem:pth-rec`, `thm:pth-conv`, `cor:rate-p`).
- `Papers.«arxiv-2412.14488».MeanSquaredCounterexample`: mean-squared smoothness equivalence,
  counterexample on `EuclideanSpace ℝ (Fin 2)`, and i.i.d. Gaussian product space witness
  (`pro:special`, `apx:ctexp`).
- `Papers.«arxiv-2412.14488».counterexample_rate3_prod_uniform_le`
- `Papers.«arxiv-2412.14488».counterexample_rate3_prod_complexity_le`
- `Papers.«arxiv-2412.14488».counterexample_rateP_prod_uniform_le`
- `Papers.«arxiv-2412.14488».counterexample_rateP_prod_complexity_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2412_14488

/-- End-to-end instantiation of the `p = 3` gradient-norm convergence rate (`rate3_prod_uniform_le`)
on `EuclideanSpace ℝ (Fin 2)` with the non-mean-squared-smooth Gaussian counterexample oracle
`counterexampleOracle` and i.i.d. standard normal process `iidGaussianRV`. -/
theorem counterexample_rate3_prod_uniform_le (x0 : EuclideanSpace ℝ (Fin 2))
    {K : ℕ} (hK : 5 ≤ K) :
    ∫ r : (ℕ → ℝ) × Fin K,
        ‖counterexampleGrad
            (sfomX counterexampleOracle x0 2 eta3 gamma3 theta3 iidGaussianRV r.2 r.1)‖ ∂
          (iidGaussianMeasure.prod (uniformFinMeasure K (by omega))) ≤
      rate3Const counterexampleObj x0 (-1) (Real.sqrt 2) 1 1 *
        (K : ℝ) ^ (-(3 : ℝ) / 10) * Real.log (K : ℝ) :=
  rate3_prod_uniform_le counterexampleObj_ge_neg_one counterexampleObj_hasLipschitzGrad
    (counterexampleObj_contDiff 3) (counterexampleObj_hasLipschitzIteratedFDeriv 3)
    counterexampleOracle_isUnbiasedBoundedVar measurable_uncurry_counterexampleOracle
    measurable_iidGaussianRV map_iidGaussianRV iIndepFun_iidGaussianRV x0 hK

/-- End-to-end instantiation of the `p = 3` sample complexity bound (`rate3_prod_complexity_le`)
on `EuclideanSpace ℝ (Fin 2)` with `counterexampleOracle` and `iidGaussianRV`. -/
theorem counterexample_rate3_prod_complexity_le (x0 : EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {K : ℕ}
    (hK : max (((20 * rate3Const counterexampleObj x0 (-1) (Real.sqrt 2) 1 1 / (3 * ε)) *
          Real.log (20 * rate3Const counterexampleObj x0 (-1) (Real.sqrt 2) 1 1 / (3 * ε))) ^
            ((10 : ℝ) / 3)) 5 ≤
        (K : ℝ)) :
    ∫ r : (ℕ → ℝ) × Fin K,
        ‖counterexampleGrad
            (sfomX counterexampleOracle x0 2 eta3 gamma3 theta3 iidGaussianRV r.2 r.1)‖ ∂
          (iidGaussianMeasure.prod (uniformFinMeasure K (by
            have hK5 : 5 ≤ K := by exact_mod_cast (le_max_right _ 5).trans hK
            omega))) ≤ ε :=
  rate3_prod_complexity_le counterexampleObj_ge_neg_one counterexampleObj_hasLipschitzGrad
    (counterexampleObj_contDiff 3) (counterexampleObj_hasLipschitzIteratedFDeriv 3)
    counterexampleOracle_isUnbiasedBoundedVar measurable_uncurry_counterexampleOracle
    measurable_iidGaussianRV map_iidGaussianRV iIndepFun_iidGaussianRV x0 hε hK

/-- End-to-end instantiation of the general `p ≥ 2` gradient-norm convergence rate
(`rateP_prod_uniform_le`) on `EuclideanSpace ℝ (Fin 2)` with `counterexampleOracle` and
`iidGaussianRV`. -/
theorem counterexample_rateP_prod_uniform_le (x0 : EuclideanSpace ℝ (Fin 2))
    {p K : ℕ} (hp : 2 ≤ p) (hK : 2 * p ≤ K) :
    ∫ r : (ℕ → ℝ) × Fin K,
        ‖counterexampleGrad
            (sfomX counterexampleOracle x0 (p - 1) (etaP p) (gammaP p) (thetaP p)
              iidGaussianRV r.2 r.1)‖ ∂
          (iidGaussianMeasure.prod (uniformFinMeasure K (by omega))) ≤
      ratePConst counterexampleObj x0 (-1) 1 1 (Real.sqrt 2) p *
        (K : ℝ) ^ (-(p : ℝ) / (3 * (p : ℝ) + 1)) * Real.log (K : ℝ) :=
  rateP_prod_uniform_le hp counterexampleObj_ge_neg_one counterexampleObj_hasLipschitzGrad
    (counterexampleObj_contDiff p) (counterexampleObj_hasLipschitzIteratedFDeriv p)
    counterexampleOracle_isUnbiasedBoundedVar measurable_uncurry_counterexampleOracle
    x0 measurable_iidGaussianRV map_iidGaussianRV iIndepFun_iidGaussianRV hK

/-- End-to-end instantiation of the general `p ≥ 2` sample complexity bound
(`rateP_prod_complexity_le`) on `EuclideanSpace ℝ (Fin 2)` with `counterexampleOracle` and
`iidGaussianRV`. -/
theorem counterexample_rateP_prod_complexity_le (x0 : EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {p K : ℕ} (hp : 2 ≤ p)
    (hK : max ((((6 * (p : ℝ) + 2) *
              ratePConst counterexampleObj x0 (-1) 1 1 (Real.sqrt 2) p / ((p : ℝ) * ε)) *
            Real.log ((6 * (p : ℝ) + 2) *
              ratePConst counterexampleObj x0 (-1) 1 1 (Real.sqrt 2) p / ((p : ℝ) * ε))) ^
            ((3 * (p : ℝ) + 1) / (p : ℝ))) (2 * (p : ℝ)) ≤
        (K : ℝ)) :
    ∫ r : (ℕ → ℝ) × Fin K,
        ‖counterexampleGrad
            (sfomX counterexampleOracle x0 (p - 1) (etaP p) (gammaP p) (thetaP p)
              iidGaussianRV r.2 r.1)‖ ∂
          (iidGaussianMeasure.prod (uniformFinMeasure K (by
            have hK2p : 2 * p ≤ K := by exact_mod_cast (le_max_right _ (2 * (p : ℝ))).trans hK
            omega))) ≤ ε :=
  rateP_prod_complexity_le hp counterexampleObj_ge_neg_one counterexampleObj_hasLipschitzGrad
    (counterexampleObj_contDiff p) (counterexampleObj_hasLipschitzIteratedFDeriv p)
    counterexampleOracle_isUnbiasedBoundedVar measurable_uncurry_counterexampleOracle
    x0 measurable_iidGaussianRV map_iidGaussianRV iIndepFun_iidGaussianRV hε hK

end Papers.arxiv_2412_14488
