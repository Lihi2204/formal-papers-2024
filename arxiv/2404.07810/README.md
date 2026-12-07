# Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R. Almassalkhi, and Feng Liu, *Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation* (`arXiv:2404.07810v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Strict versus non-strict envelope inequality in Appendix A (Property C4)**:
   - **Source location**: `PDSR.tex` (`arXiv:2404.07810v3`), Appendix A (proof of Proposition 1, Property C4).
   - **Note**: In verifying Property C4 ($d(\zeta_k, \xi_i) < \lambda(\zeta_k) + \lambda(\xi_i)$ for a measurable, bounded function $\lambda$), the proof defines
     $$\lambda_0(\xi_i) = 2 \sup_{z \in Z} |F(z, \xi_i)|$$
     and deduces the strict inequality $d(\zeta_k, \xi_i) < \lambda_0(\zeta_k) + \lambda_0(\xi_i)$. While the non-strict bound $d(\zeta_k, \xi_i) \le \lambda_0(\zeta_k) + \lambda_0(\xi_i)$ holds for every bounded objective $F$, the strict inequality fails on boundary cases such as the identically zero bounded objective $F(z, \xi) = 0$ on $Z = \{0\} \subset \mathbb{R}$, where $d(\zeta_k, \xi_i) = 0$ and $\lambda_0(\zeta_k) + \lambda_0(\xi_i) = 0$ (so $0 < 0$ is false).
   - **Formalization & counterexample**:
     - `Papers.arxiv_2404_07810.c4_strict_zero_objective_counterexample` exhibits this boundary counterexample on $Z = \{0\} \subset \mathbb{R}$ with $F(z, \xi) = 0$.
     - `Papers.arxiv_2404_07810.problemDrivenDist_le_pddBoundVal_add` proves the non-strict bound $d(\zeta_k, \xi_i) \le \lambda_0(\zeta_k) + \lambda_0(\xi_i)$ for `pddBoundVal`, and `Papers.arxiv_2404_07810.problemDrivenDist_lt_pddStrictBoundVal_add` proves the strict inequality $d(\zeta_k, \xi_i) < \lambda(\zeta_k) + \lambda(\xi_i)$ for the shifted envelope `pddStrictBoundVal` ($\lambda(\xi_i) = \lambda_0(\xi_i) + 1$). Under uniform boundedness of $F(z, \xi)$, `problemDrivenDist_c4_pddStrictBoundVal`, `problemDrivenDist_c4_discrete`, and `problemDrivenDist_c4` additionally establish measurability and uniform boundedness of the strict envelope function $\lambda$.

2. **Implicit minimizer uniqueness and regularization parameter in Appendix A (Property C1)**:
   - **Source location**: `PDSR.tex` (`arXiv:2404.07810v3`), Appendix A (proof of Proposition 1, Property C1).
   - **Note**: In deriving $z^\ast_{\zeta_k} = z^\ast_{\xi_i}$ from $c(\zeta_k, \xi_i) = c(\xi_i, \zeta_k) = 0$, the proof leaves uniqueness of scenario minimizers implicit, and after introducing the regularized distance $\tilde{d}$ with $\mu > 0$ remarks that $\tilde{d}(\xi_i, \zeta_k) = 0 \Rightarrow \zeta_k = \xi_i$ holds "for any $\mu$" (whereas $\mu = 0$ reduces $\tilde{d}$ to $d$).
   - **Formalization**: `Papers.arxiv_2404_07810.problemDrivenDist_eq_zero_iff_of_unique_min` and `Papers.arxiv_2404_07810.problemDrivenDist_eq_zero_iff` state the minimizer-uniqueness / mutual-optimality injectivity hypotheses explicitly for $d$, and `Papers.arxiv_2404_07810.regProblemDrivenDist_eq_zero_iff` proves consistency unconditionally for $\tilde{d}$ whenever $0 < \mu$.

3. **Initial commitment and horizon-boundary truncation in Appendix B (Unit Commitment)**:
   - **Source location**: `PDSR.tex` (`arXiv:2404.07810v3`), Appendix B (Formulation of the Two-Stage Stochastic Unit Commitment Problem, Eqs. `(26e)`, `(26j)`–`(26n)`).
   - **Note**: The switching indicator $v_{g,t} = u_{g,t} - u_{g,t-1}$ at $t = 0$ and the minimum up/down time sums $\sum_{\tau = t+1}^{t + T_g^{\mathrm{on}}} u_{g,\tau}$ and $\sum_{\tau = t+1}^{t + T_g^{\mathrm{off}}} (1 - u_{g,\tau})$ when $t + T_g^{\mathrm{on}} \ge T$ or $t + T_g^{\mathrm{off}} \ge T$ do not specify boundary conventions past the horizon $[0, T)$.
   - **Formalization**: `Papers.arxiv_2404_07810.IsUcFirstStageFeasible` introduces an explicit prior-commitment parameter `uInit` at $t = 0$, enforces ramp-rate constraints on `t + 1 < T`, and enforces the minimum up/down time constraints `(26m)`–`(26n)` on all interior windows `t + T_g^{on} < T` and `t + T_g^{off} < T`.

## Source & Attribution

- **Title**: *Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation*
- **Author(s)**: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R. Almassalkhi, Feng Liu
- **Copyright**: Copyright © 2024 Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R. Almassalkhi, Feng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07810 (`arXiv:2404.07810v3`); DOI: https://doi.org/10.1109/TPWRS.2024.3523220; arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical framework, optimization formulations, and structural theorems of `arXiv:2404.07810v3` under standard Lean axioms:

- **Two-Stage Stochastic Optimization & Optimality Gap Bounds (Section II-A–B)**: Scenario-specific objectives `scenarioObj`, full and cluster-reduced two-stage stochastic objectives built on `Optimization.IsProbWeights`, `Optimization.twoStageObjective`, `Optimization.IsScenarioPartition`, and `Optimization.groupWeight`, nonnegativity of the scenario-reduction optimality gap `srOptimalityGap`, the two-sided objective-difference bound, cluster-wise decomposition, and Lipschitz/bounded-domain upper bounds.
- **Problem Space Projection & Problem-Driven Distance (Section II-C–D, Proposition 1, Appendix A)**: Problem-space evaluation matrix `problemSpaceMatrix`, directional opportunity cost `opportunityCost`, symmetric problem-driven distance `problemDrivenDist`, norm-regularized problem-driven distance `regProblemDrivenDist`, properties C1–C4 (consistency, symmetricity, uniform convergence under Lipschitz continuity, and measurable boundedness envelopes), and the end-to-end optimality gap bound `srOptimalityGap_le_two_mul_bound_pdd`.
- **MILP Clustering Reformulation & Evaluation Indices (Section II-E–F, Section IV-B–C)**: Exact correspondence between MILP-feasible binary clustering solutions (`IsMILPClusterFeasible`, `milpClusterObj`) and `Optimization.IsScenarioPartition`, *ex-ante* evaluation indices (`spdd`, `pddbi`), *ex-post* evaluation indices (`pctOptimalityGap`, `scenarioEffectiveness`), the second-order difference adaptability outlier indicator, and the parallel runtime complexity formula (`pdsrParallelTime`).
- **Two-Stage Stochastic Power System Formulations (Section III, Appendix B)**: Active distribution network two-stage stochastic economic dispatch with directed-line LinDistFlow power flow (`AdnFirstStage`, `AdnSecondStage`, `IsAdnSecondStageFeasible`), two-stage stochastic unit commitment with DC power flow and nodal active power balance (`UcFirstStage`, `UcSecondStage`, `IsUcFirstStageFeasible`, `IsUcSecondStageFeasible`, with minimum up/down time constraints `(26m)`–`(26n)` enforced on all interior windows `t + T_g^{on} < T` and `t + T_g^{off} < T`), cost decompositions, complementarity conditions, telescoping state-of-charge periodicity, network-wide active power balance, and concrete non-vacuity witnesses (`exists_nondegenerate_pdsr_witness`, `exists_nondegenerate_adn_feasible`, `exists_nondegenerate_uc_feasible`).

Numerical solver benchmarks and empirical simulations on the IEEE 33-bus and IEEE 14-bus test systems (Tables I–II and Figures 2–5) are empirical experiments and are outside the scope of formal proof.

## Section-to-Module Mapping

| Source Section (`PDSR.tex`, `arXiv:2404.07810v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-A–B (Eqs. (1)–(8)) | `Papers.arxiv_2404_07810.OptimalityGap` | `scenarioObj`, `reducedTwoStageObj`, `srOptimalityGap`, `srOptimalityGap_nonneg`, `srOptimalityGap_le_two_mul_bound` |
| Section II-C–D, Prop. 1, App. A (Eqs. (9)–(11), (24)) | `Papers.arxiv_2404_07810.ProblemDrivenDistance` | `problemSpaceMatrix`, `opportunityCost`, `problemDrivenDist`, `regProblemDrivenDist`, `problemDrivenDist_eq_zero_iff`, `regProblemDrivenDist_eq_zero_iff`, `problemDrivenDist_lt_of_norm_sub_le`, `problemDrivenDist_c4`, `srOptimalityGap_le_two_mul_bound_pdd` |
| Section II-E–F, Section IV-B–C (Eqs. (12)–(16)) | `Papers.arxiv_2404_07810.ClusteringAndIndices` | `spdd`, `pddbi`, `pctOptimalityGap`, `scenarioEffectiveness`, `IsMILPClusterFeasible`, `isScenarioPartition_milpCluster`, `spdd_milpCluster_eq_sum_epigraph`, `exists_isMILPClusterFeasible_of_partition`, `pdsrParallelTime` |
| Section III, App. B (Eqs. (17)–(23), (25)–(26)) | `Papers.arxiv_2404_07810.PowerSystemDispatch` | `AdnFirstStage`, `AdnSecondStage`, `IsAdnSecondStageFeasible`, `adn_soc_telescoping`, `UcFirstStage`, `UcSecondStage`, `IsUcFirstStageFeasible`, `exists_nondegenerate_pdsr_witness`, `exists_nondegenerate_adn_feasible`, `exists_nondegenerate_uc_feasible`, `c4_strict_zero_objective_counterexample` |
