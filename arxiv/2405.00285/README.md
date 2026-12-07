# iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Lemma 1 and its proof, bilevel MTSP
reformulation, attention/softmax allocation properties, and control-variate gradient-estimator
identities from Yifan Guo, Zhongqiang Ren, and Chen Wang, *iMTSP: Solving Min-Max Multiple
Traveling Salesman Problem with Imperative Learning* (`arXiv:2405.00285`).

All formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2405_00285`, building on canonical definitions
from `Mathlib` and `CslibFrontier`. Section 5 of the preprint reports empirical experiments,
runtime benchmarks, and ablation tables rather than mathematical theorems and is outside the
scope of formal proof.

## Source & Attribution

- **Title**: *iMTSP: Solving Min-Max Multiple Traveling Salesman Problem with Imperative Learning*
- **Author(s)**: Yifan Guo, Zhongqiang Ren, Chen Wang
- **Copyright**: Copyright © 2024 Yifan Guo, Zhongqiang Ren, Chen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00285 (`arXiv:2405.00285v4`); arXiv:2405.00285
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2405_00285.lean` — Top-level export umbrella for `Papers.arxiv_2405_00285`.
- `Papers/arxiv_2405_00285/MTSP.lean` — Section 3 (Equations (1)–(2),
  `main.tex:134-147`) and Section 4.1 (Equation (3), `main.tex:153-167`):
  - `MTSPInstance`, `MTSPSolution`, `tourCost` (via `Cslib.Algorithms.Lean.TSP.walkCost`),
    `tourCost_eq_sum_fin`, and `makespan`.
  - `optSingleTSPCost` and `isLeast_optSingleTSPCost` (via `Cslib.Algorithms.Lean.TSP.heldKarp`
    and `isLeast_heldKarp`).
  - `bilevelMakespan`, `bilevel_reformulation_isLeast_iff`, and `exists_optimal_mtspSolution`,
    proving exact equivalence between joint Min-Max MTSP optimization and bilevel
    allocation-plus-TSP decomposition.
  - `nonvacuity_mtsp_bilevel` (concrete 4-city, 2-agent 2-D Euclidean witness).
- `Papers/arxiv_2405_00285/AllocationNetwork.lean` — Section 4.2 (`main.tex:175-219`):
  - `scaledDotScore`, `attentionWeights` (via `Cslib.GameTheory.PredictionMarket.lmsrPrice`),
    `agentEmbedding`, and `agentEmbedding_mem_convexHull`.
  - `clippedImportance`, `abs_clippedImportance_lt`, `allocationProb`,
    `allocationProb_mem_openProbSimplex`, `allocationProb_ratio_bounds`, and
    `allocationProb_gt_lower_bound`.
  - `allocationJointProb`, `allocationPMF`, `sum_allocationJointProb`, and
    `nonvacuity_allocationNetwork` (at the paper's clip constant `α = 10`, `main.tex:409`).
- `Papers/arxiv_2405_00285/ControlVariate.lean` — Section 4.3 (Equation `\label{eq:control-variate}`,
  Lemma 1 and its proof, `main.tex:235-275`, and strict reduction interval, `main.tex:304`),
  built on `Mathlib`'s `ProbabilityTheory.variance` and `ProbabilityTheory.covariance`:
  - `controlVariate`, `optimalCoeff`, and `correlation`.
  - `integral_controlVariate`, `variance_controlVariate`,
    `hasDerivAt_variance_controlVariate`, `deriv_variance_controlVariate_eq_zero_iff`,
    `variance_controlVariate_eq_optimal_add`, `variance_controlVariate_optimal_le`,
    `covariance_sq_le_variance_mul_variance`, `abs_correlation_le_one`, and
    `variance_controlVariate_optimal_eq`.
  - `control_variate_lemma` (Lemma 1): unbiasedness, strict variance reduction when correlated,
    minimum variance `(1 - ρ²) Var(h)`, `ρ ∈ [-1, 1]`, and global optimality over `ζ : ℝ`.
  - `variance_controlVariate_lt_iff_of_pos_cov` (exact strict reduction interval
    `(-2 Cov(h, c) / Var(c), 0)` at `main.tex:304`), `variance_controlVariate_neg_one_lt_iff`,
    `tendsto_variance_controlVariate_optimal_zero` (limit as `|ρ| → 1`), and
    `nonvacuity_control_variate`.
- `Papers/arxiv_2405_00285/GradientEstimator.lean` — Section 4.3 (`Gradient`, `Control Variate`,
  and `Surrogate Network`, `main.tex:221-233, 306-328`):
  - `hasFDerivAt_expectedCost_eq_score` and `hasDerivAt_expectedCost_eq_score`: exact
    log-derivative / REINFORCE gradient identity (`main.tex:231`).
  - `expected_baselineReinforceFDeriv_eq_fderiv`: unbiasedness for any sample-independent
    baseline.
  - `cvGradFDeriv`, `cvGradDeriv`, `cvGradDeriv_eq_controlVariate`,
    `expected_cvGradFDeriv_eq_fderiv`, and `expected_cvGradDeriv_eq_deriv`: unbiased
    control-variate gradient estimator with sample-dependent surrogate `c` matching Lemma 1 at
    `ζ = -1`.
  - `surrogateObjective`, `hasDerivAt_variance_eq_deriv_expected_sq`, and
    `hasDerivAt_surrogateObjective_cvGrad`: surrogate variance-gradient identity
    `∂U_γ/∂γ = ∂/∂γ 𝔼[(∂U_θ/∂θ)²]` (Equation `\label{eq:grad-gamma}`, `main.tex:324-325`).
  - `nonvacuity_gradient_estimator`, plus counterexamples for the two statement discrepancies
    recorded below.

## Formalization Notes

1. **Unbiasedness condition for the control-variate gradient estimator (`main.tex:306-317`,
   `arXiv:2405.00285`, Equation `\label{eq:upper-theta}`):**
   At `main.tex:306-315`, the gradient estimator
   `[L(μ*) - L'] ∂_θ log P(θ) + ∂_θ s(P(θ); γ)` is derived from Equation
   `\label{eq:control-variate}` by substituting the surrogate log-derivative estimator for `c(d)`
   and the surrogate expectation gradient for `𝔼[c(d)]`, while `main.tex:311, 317` describe `L'`
   as the output of `s(P(θ); γ)` evaluated on the probability matrix `P(θ)` rather than on the
   sampled allocation `A`. When `L' = s(P(θ); γ)` does not depend on the discrete sample `A`, the
   baseline term `-L' ∂_θ log P_θ(A)` already has zero expectation, so adding `+∂_θ s(P(θ); γ)`
   introduces an additive bias equal to `∂_θ s(P(θ); γ)`. This is proved in
   `Papers.arxiv_2405_00285.expected_deterministicSurrogateGradDeriv_eq` and witnessed by the
   concrete counterexample `Papers.arxiv_2405_00285.counterexample_deterministic_surrogate_biased`.
   Two sharp unbiased formulations are formalized:
   - Using a sample-dependent surrogate `c(A)` with exact expectation `𝔼_{A ~ P_θ}[c(A)]`
     (`Papers.arxiv_2405_00285.cvGradFDeriv`, `expected_cvGradFDeriv_eq_fderiv`,
     `cvGradDeriv_eq_controlVariate`), which realizes Lemma 1 at `ζ = -1` and supports Equation
     `\label{eq:grad-gamma}` (`hasDerivAt_surrogateObjective_cvGrad`).
   - Using a deterministic baseline `b = s(P(θ); γ)` without the `+∂_θ s` term
     (`Papers.arxiv_2405_00285.expected_baselineReinforceFDeriv_eq_fderiv`).

2. **Vanishing term in the surrogate variance gradient (`main.tex:324-327`, `arXiv:2405.00285`,
   Equation `\label{eq:grad-gamma}`):**
   Equation `\label{eq:grad-gamma}` (`main.tex:324-325`) correctly simplifies
   `∂U_γ/∂γ = ∂/∂γ 𝔼[(∂U_θ/∂θ)²] - ∂/∂γ (𝔼[∂U_θ/∂θ])² = ∂/∂γ 𝔼[(∂U_θ/∂θ)²]` because the
   unbiased expectation `𝔼[∂U_θ/∂θ]` does not depend on `γ` (formalized in
   `Papers.arxiv_2405_00285.hasDerivAt_variance_eq_deriv_expected_sq` and
   `Papers.arxiv_2405_00285.hasDerivAt_surrogateObjective_cvGrad`). The immediately following
   sentence at `main.tex:327` inadvertently names `∂/∂γ 𝔼[(∂U_θ/∂θ)²]` as the always-zero term
   instead of `∂/∂γ (𝔼[∂U_θ/∂θ])²`. The theorem
   `Papers.arxiv_2405_00285.counterexample_surrogate_expected_sq_deriv_nonzero` constructs an
   explicit unbiased control-variate gradient family where `∂/∂γ (𝔼[G(γ)])² = 0` while
   `∂/∂γ 𝔼[G(γ)²] = -1/4 ≠ 0`.
