# Distributionally Robust Stochastic Optimal Control (`arXiv:2406.05648`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record mathematical discrepancies found in the compiled text of Alexander Shapiro and Yan Li, *"Distributionally robust stochastic optimal control"* (`arXiv:2406.05648`, `DR-SOC-Rev.tex`), together with formalized counterexamples under all standing assumptions and verified repairs under standard Lean axioms.

1. **Section 7 (Appendix, `DR-SOC-Rev.tex`, lines 979–980) and Theorem 7.1 (lines 988–992): Definition of lower semicontinuity of a multifunction**
   - **Source text**: The Appendix states that a multifunction $\Phi : \Gamma \rightrightarrows \mathcal{X}$ is lower semicontinuous if *"for any $\bar{\gamma} \in \Gamma$ and any neighborhood $\mathcal{V}$ of $\Phi(\bar{\gamma})$ there is a neighborhood $\mathcal{U}$ of $\bar{\gamma}$ such that $\mathcal{V} \cap \Phi(\gamma) \neq \emptyset$ for any $\gamma \in \mathcal{U}$."*
   - **Note**: Quantifying over neighborhoods $\mathcal{V}$ of the *entire* fiber $\Phi(\bar{\gamma})$ is strictly weaker than standard lower hemicontinuity (which requires that for every open set $\mathcal{V}$ intersecting $\Phi(\bar{\gamma})$, $\mathcal{V} \cap \Phi(\gamma) \neq \emptyset$ near $\bar{\gamma}$). In fact, when $\Phi$ is nonempty-valued and upper hemicontinuous, the literal condition holds automatically (`isLiteralAppendixLSC_of_upperHemicontinuous`), yet Berge's maximum theorem (Theorem 7.1) and continuity of the dynamic programming value functions (Proposition 2.1) fail.
   - **Counterexamples**:
     - `exists_counterexample_literalAppendixLSC_berge` (`MultifunctionMinimax.lean`): on $\mathcal{X} = \Gamma = [0, 1]$, $f(x, \gamma) = x$, $\Phi(0) = [0, 1]$ and $\Phi(\gamma) = \{0\}$ for $\gamma > 0$, $\Phi$ has closed graph, nonempty values, and satisfies the literal Appendix condition, yet $v(\gamma) = \sup_{x \in \Phi(\gamma)} f(x, \gamma)$ is discontinuous at $\gamma = 0$.
     - `exists_discontinuous_pureValueFun_of_literalAppendixLSC` (`DynamicEquations.lean`): a two-stage problem satisfying `IsCompactContinuousProblem`, nonempty closed-graph fibers, convexity, and `IsLiteralAppendixLSC` yields a discontinuous value function $\mathcal{V}_1$.
   - **Formalization**: Defining `IsContinuousMultifunction` via closed graph, nonempty fibers, and standard `LowerHemicontinuous` (`Mathlib.Topology.Semicontinuity.Hemicontinuity`) recovers Berge's theorem (`continuous_paramSupVal_of_isContinuousMultifunction`), Proposition 2.1 (`continuous_pureValueFun`), and Proposition 2.2 (`continuous_randValueFun`).

2. **Section 4, Corollary 4.1 (`DR-SOC-Rev.tex`, lines 835–839): Omitted convexity of the terminal cost $f_{T+1}(x_{T+1})$**
   - **Source text**: Corollary 4.1 assumes that $\mathcal{U}_t$ are convex, $f_t(x_t, u_t, \xi_t)$ are jointly convex in $(x_t, u_t)$, $F_t(x_t, u_t, \xi_t) = A_t(\xi_t) x_t + B_t(\xi_t) u_t + b_t(\xi_t)$ are affine, $\mathbb{M}_t$ are continuous and convex-valued, and Assumption 2.1 holds, and concludes that $V_t(x_t, \xi_{[t-1]}) = \mathcal{V}_t(x_t, \xi_{[t-1]})$ are convex in $x_t$ and a non-randomized optimal policy exists.
   - **Note**: Without assuming convexity of the terminal cost $f_{T+1}(x_{T+1})$, all stated hypotheses hold while the conclusions fail.
   - **Counterexample**: `exists_counterexample_cor1_without_convex_terminalCost` (`DualityAndNonrandomized.lean`) constructs a one-stage problem with $\mathcal{U}_1 = \Xi_1 = [-1, 1]$, full ambiguity set $\mathcal{M}_1 = \mathcal{P}([-1, 1])$, $f_1 \equiv 0$, affine transition $F_1(x_1, u_1, \xi_1) = x_1 + u_1 - \xi_1$, and non-convex continuous terminal cost $f_2(x_2) = -x_2^2$. All explicit hypotheses of Corollary 4.1 hold, yet $V_1(0) \le -1 < 0 = \mathcal{V}_1(0)$, $\mathcal{V}_1$ is not convex on $\mathbb{R}$, and no non-randomized optimal policy exists.
   - **Formalization**: Adding `ConvexOn ℝ Set.univ P.terminalCost` to `IsConvexAffineProblem` restores convexity of $\mathcal{V}_t(\cdot, \xi_{[t-1]})$, $V_t = \mathcal{V}_t$, and existence of a Borel-measurable pure optimal policy (`convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex`).

## Source & Attribution

- **Title**: *Distributionally robust stochastic optimal control*
- **Author(s)**: Alexander Shapiro, Yan Li
- **Copyright**: Copyright © 2024 Alexander Shapiro, Yan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05648 (`arXiv:2406.05648`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `DR-SOC-Rev.tex` (`arXiv:2406.05648v2`, submitted 2024-06-09, updated 2024-10-12).
- **Discrepancies**: Two compiled source discrepancies in the Appendix (Section 7) definition of lower semicontinuity and Corollary 4.1 are documented with formalized counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`MultifunctionMinimax.lean`](Papers/arxiv_2406_05648/MultifunctionMinimax.lean) | Remark 1.3, Remark 1.4, Section 7 (Appendix), Theorem 7.1 | `IsClosedGraphMultifunction`, `IsContinuousMultifunction`, `continuous_paramSupVal_of_isContinuousMultifunction`, `exists_measurable_eps_argmax_of_caratheodory`, `exists_saddlePoint_randomized_measure`, `exists_counterexample_literalAppendixLSC_berge` |
| [`RiskFoundations.lean`](Papers/arxiv_2406_05648/RiskFoundations.lean) | Section 5 ((5.1), AV@R duality, Wasserstein balls) | `BoundedRV`, `drRiskFunctional`, `isCoherentRiskMeasure_drRiskFunctional`, `IsLawInvariantRisk`, `avarRisk_eq_drRiskFunctional_avarAmbiguitySet`, `wassersteinAmbiguitySet`, `isClosed_wassersteinAmbiguitySet` |
| [`ControlProblem.lean`](Papers/arxiv_2406_05648/ControlProblem.lean) | Section 1 ((1.1), (1.2), Remark 1.2), Section 2 (Assumption 2.1) | `StochasticControlProblem`, `IsCompactContinuousProblem`, `PurePolicy`, `HistoryPolicy`, `MarkovPolicy`, `RandomizedPolicy`, `sInf_historyPolicy_eq_sInf_purePolicy`, `exists_optimal_markovPolicy_of_product` |
| [`DynamicEquations.lean`](Papers/arxiv_2406_05648/DynamicEquations.lean) | Section 2.1–2.2 ((2.7), Proposition 2.1, (2.10), Proposition 2.2) | `pureValueFun`, `continuous_pureValueFun`, `exists_optimal_purePolicy`, `randValueFun`, `continuous_randValueFun`, `exists_optimal_randomizedPolicy`, `exists_discontinuous_pureValueFun_of_literalAppendixLSC` |
| [`GameNestedStagewise.lean`](Papers/arxiv_2406_05648/GameNestedStagewise.lean) | Section 2 ((2.6), Remark 2.1, Remark 2.2, Sections 2.3–2.4) | `NaturePolicy`, `pureGameValue_eq_pureValueFun_and_bellmanOptimal_isMinOn`, `pureValueFun_historyOnly`, `exists_counterexample_rem_opt_bellman_not_necessary`, `nestedRisk_eq_pureValueFun_and_bellmanOptimal_isMinOn`, `valueFun_history_indep_and_exists_markov_optimal_of_stagewiseIndependent`, `staticProductRobustValue_le_pureValueFun` |
| [`DualityAndNonrandomized.lean`](Papers/arxiv_2406_05648/DualityAndNonrandomized.lean) | Sections 3–4 (Proposition 3.1, Theorem 4.1, Corollary 4.1, (4.1)) | `dualValueFun`, `dualValueFun_eq_randValueFun_and_exists_saddlePoint`, `exists_nonrandomized_optimal_policy_iff_saddlePoint`, `convexOn_pureValueFun_and_exists_nonrandomized_optimal_of_convex`, `exists_counterexample_cor1_without_convex_terminalCost`, `exists_optimal_purePolicy_inventoryModel` |
| [`ConditionalAmbiguity.lean`](Papers/arxiv_2406_05648/ConditionalAmbiguity.lean) | Sections 5–6 ((5.2), (5.3), continuity regimes) | `condDistKernel`, `condDistKernel_disintegration`, `condAvarRisk_eq_drRiskFunctional`, `condWassersteinAmbiguitySet`, `continuous_pureValueFun_of_const_ambiguity`, `continuous_pureValueFun_of_finite_distElem`, `exists_counterexample_uhc_ambiguity_not_semicontinuous` |
| [`RandomizedGame.lean`](Papers/arxiv_2406_05648/RandomizedGame.lean) | Section 2.2 ((2.5), (2.9), (2.10), Proposition 2.2) | `FullHistory`, `FullRandomizedPolicy`, `FullNaturePolicy`, `jointRandGameLaw`, `randGameExpectedCost`, `randGameValue`, `randGameExpectedCost_le_randValueFun_of_bellmanOptimal`, `exists_admissible_fullNaturePolicy_eps_optimal`, `randGameValue_eq_randValueFun_and_bellmanOptimal_isMinOn` |
