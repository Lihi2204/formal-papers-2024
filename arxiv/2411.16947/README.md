# Online $b$-Matching with Stochastic Rewards (`arXiv:2411.16947`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Susanne Albers and Sebastian Schubert, *Online $b$-Matching with Stochastic Rewards* (`arXiv:2411.16947`). Every compiled result in the paper—the $1 - 1/e$ upper bound for every capacity $b \ge 1$ against both the stochastic benchmark $\mathrm{SOpt}$ and the non-stochastic benchmark $\mathrm{Opt}$ (Lemmas 1–7, Theorem 1, Corollary 1) and the primal-dual analysis of `StochasticBalance` achieving a ratio approaching $1 - 1/e$ as $b \to \infty$ for unweighted uniform capacities as well as variable capacities and vertex weights (Algorithm 1, Fact 1, Lemmas 8–14, Theorems 2–3, Appendix A)—is formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two repairable source discrepancies documented with compiled counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Online $b$-Matching with Stochastic Rewards*
- **Author(s)**: Susanne Albers, Sebastian Schubert
- **Copyright**: Copyright © 2024 Susanne Albers, Sebastian Schubert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16947 (`arXiv:2411.16947v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2411_16947` and are exported by [`Papers/arxiv_2411_16947.lean`](Papers/arxiv_2411_16947/):

- [`Defs.lean`](Papers/arxiv_2411_16947/Defs.lean): Core bipartite stochastic-rewards model (`BMatchingInstance`), independent Bernoulli edge realizations via `Cslib.Probability.PMF.pi` (`edgePMF`, `restPMF`, `serverPMF`, `combineZ`), deterministic offline/online and randomized online algorithms (`DetOfflineAlg`, `DetOnlineAlg`, `RandOnlineAlg`), equivalence between pre-sampled realizations and sequential coin flips (`edgePMF_map_runHistoryUpTo`), and Yao's minimax principle (`avg_expectedReward_le`, `exists_expectedReward_le`).
- [`Benchmarks.lean`](Papers/arxiv_2411_16947/Benchmarks.lean): Non-stochastic LP benchmark `Opt` (`IsPrimalFeasible`, `IsDualFeasible`, `opt`, weak duality `opt_le_dualObj`) bridged to `Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP`, stochastic benchmark `SOpt` (`sopt`), `sopt_le_opt`, subgraph monotonicity (`sopt_mono_neighbors`), and exact vertex-splitting invariance (`vertexSplit`, `sopt_vertexSplit`).
- [`UpperBoundSBal.lean`](Papers/arxiv_2411_16947/UpperBoundSBal.lean): Upper-bound instance family $G_n^b(K, p)$ (`upperGraph`, `permInstance`), `matchBalance` and `IsMinLoadStochasticBalance`, **Lemma 2** (`round_matchCount_dist_exact`, `tendsto_truncBinomProb_pois`), and universal **Lemmas 3–4** (`lemma_online_server_bound`, `lemma_sbalserver`, `lemma_online_total_bound`, `lemma_sbal`, `tendsto_lemma_sbal_bound`).
- [`UpperBoundSOpt.lean`](Papers/arxiv_2411_16947/UpperBoundSOpt.lean): Offline `Greedy` algorithm (`greedyAlg`, `greedyGraph`, `greedyExpectedFin`, `greedyExpectedPois`), **Lemma 5** (`lemma_Trec_lt`, `lemma_Trec_eq`), **Lemma 6** (`lemma_Tsolved`), and **Lemma 7** (`lemma_Gre_eq`, `lemma_Gre_tendsto`).
- [`UpperBoundMain.lean`](Papers/arxiv_2411_16947/UpperBoundMain.lean): Vertex-splitting + subgraph reduction (`sopt_upperGraph_unit_le_cap`), **Theorem 1** (`theorem_upper_bound_sopt`), and **Corollary 1** (`corollary_upper_bound_opt`).
- [`Lemma1Unit.lean`](Papers/arxiv_2411_16947/Lemma1Unit.lean): Exact dynamic-programming proof of **Lemma 1** for unit capacity $b = 1$ (`lemma_MP_unit_capacity`).
- [`Lemma1Counterexample.lean`](Papers/arxiv_2411_16947/Lemma1Counterexample.lean): Exact disproof of **Lemma 1** for $b = 2$ on $G_2^2(2q, 1/q)$ for every $q \ge 2$ (`lemma_MP_counterexample_exact`, `lemma_MP_counterexample_finite`, `lemma_MP_counterexample_vanishing`).
- [`PrimalDual.lean`](Papers/arxiv_2411_16947/PrimalDual.lean): Penalty function `balanceF` ($f_b$), **Algorithm 1** (`stochasticBalance`), dual variables (`xHat`, `yHat`, `xBar`, `yBar`), primal-dual identity (`expectedReward_stochasticBalance_eq_dualObj`), **Lemma 8** (`lemma_xHat_integral`, `lemma_xHat_integral_unweighted`), **Lemma 9** (`lemma_identical_executions`, `lemma_identical_executions_step`), and **Lemma 10** (`assignedReqs_eq_take_stopIndex`, `lemma_assignments_of_s`).
- [`PrimalDualMain.lean`](Papers/arxiv_2411_16947/PrimalDualMain.lean): **Fact 1** (`fact_summation_by_parts`), **Lemma 11** (`lemma_x_integral_expect_eq`, `lemma_x_cond_lower`, `lemma_x_cond_lower_unweighted`, `lemma_x_eq_counterexample`), **Lemma 12** (`lemma_y_cond_lower`, `lemma_y_cond_lower_unweighted`), **Lemma 13** (`poissonBinom_var_le_mean`, `poissonBinom_ge_prob_le`, `lemma_probTo1`), **Lemma 14** (`sbalRatio`, `dualEps`, `monotone_sbalRatio`, `tendsto_sbalRatio`, `tendsto_dualEps`, `lemma_cond_satisfiability`), **Theorem 3** (`theorem_sbal_ext_opt`, `theorem_sbal_ext_sopt`), **Theorem 2** (`theorem_sbal_opt`, `theorem_sbal_sopt`), and a non-degenerate joint non-vacuity witness (`nonvacuity_theorem_sbal_ext`).

## Upstream Library Reuse

- **CSLib / cslib-frontier**:
  - `Cslib.Probability.PMF.pi`, `pi_apply`, `pi_bind_update`, `pi_map_piEquivPiSubtypeProd`, `pi_map_eval`, `sum_map_mul`, `sum_bind_mul` (`CslibFrontier.Probability.Product`, `Product.Split`, `PMF.Expect`, `PMF.ToReal`) for independent Bernoulli product measures (`Defs.lean`, `PrimalDualMain.lean`).
  - `Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP` (`CslibFrontier.Algorithms.Lean.OnlineMatching.AdWords`) for bridging the non-stochastic LP benchmark `Opt` (`Benchmarks.lean`).
  - `Cslib.Algorithms.Lean.OnlineMatching.AdWords.argmaxOver`, `argmaxOver_eq_some_iff` for deterministic tie-breaking in `StochasticBalance` and `matchBalance` (`UpperBoundSBal.lean`, `PrimalDual.lean`).
- **Mathlib**:
  - `ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop` for Poisson convergence of binomial laws (`UpperBoundSBal.lean`, `UpperBoundSOpt.lean`).
  - `Stirling.le_factorial_stirling` and `Filter.Tendsto.cesaro_smul` for asymptotic evaluation of `Greedy` (`UpperBoundSOpt.lean`).
  - `intervalIntegral` (`integral_mono_on`, `integral_add_adjacent_intervals`, `integral_eq_sub_of_hasDerivAt`) for Riemann-sum bounds and closed-form integrals of $f_b$ (`PrimalDual.lean`, `PrimalDualMain.lean`).

## Mapping from Source Paper to Lean 4

Every item in `main.tex` maps 1:1 to declarations under `namespace Papers.arxiv_2411_16947`:

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:MP`, L321) | `lemma_MP_unit_capacity` ($b = 1$); `lemma_MP_counterexample_exact`, `lemma_MP_counterexample_finite`, `lemma_MP_counterexample_vanishing` ($b = 2$ counterexample) | `Lemma1Unit`, `Lemma1Counterexample` |
| Lemma 2 (`lem:round`, L356) | `round_matchCount_dist_exact`, `tendsto_truncBinomProb_pois`, `expect_truncBinomProb_le`, `expect_truncPoisProb_le` | `UpperBoundSBal` |
| Lemma 3 (`lem:sbalserver`, L386) | `lemma_online_server_bound`, `lemma_sbalserver` | `UpperBoundSBal` |
| Lemma 4 (`lem:sbal`, L412) | `lemma_online_total_bound`, `lemma_sbal`, `tendsto_lemma_sbal_bound` | `UpperBoundSBal` |
| Lemma 5 (`lem:Trec`, L467) | `lemma_Trec_lt`, `lemma_Trec_eq` | `UpperBoundSOpt` |
| Lemma 6 (`lem:Tsolved`, L507) | `lemma_Tsolved` | `UpperBoundSOpt` |
| Lemma 7 (`lem:Gre`, L567) | `lemma_Gre_eq`, `lemma_Gre_tendsto` | `UpperBoundSOpt` |
| Theorem 1 (L590) | `sopt_upperGraph_unit_le_cap`, `theorem_upper_bound_sopt` | `UpperBoundMain` |
| Corollary 1 (L619) | `corollary_upper_bound_opt` | `UpperBoundMain` |
| Algorithm 1 (`alg:StochasticBalance`, L639) | `stochasticBalance`, `balanceF` | `PrimalDual` |
| Theorem 2 (`theo:SBalSOPT`, L657) | `theorem_sbal_opt`, `theorem_sbal_sopt`, `tendsto_sbalRatio` | `PrimalDualMain` |
| Theorem 3 (`theo:ext`, L663; App. A, L1027) | `theorem_sbal_ext_opt`, `theorem_sbal_ext_sopt`, `monotone_sbalRatio`, `tendsto_sbalRatio`, `nonvacuity_theorem_sbal_ext` | `PrimalDualMain` |
| Lemma 8 (`lem:x(s)Integral`, L732) | `riemann_sum_ge_integral`, `lemma_xHat_integral`, `lemma_xHat_integral_unweighted` | `PrimalDual` |
| Lemma 9 (`lem:IdenticalExecutions`, L797) | `lemma_identical_executions`, `lemma_identical_executions_step` | `PrimalDual` |
| Lemma 10 (`lem:AssignmentsOfS`, L818) | `assignedReqs_eq_take_stopIndex`, `lemma_assignments_of_s` | `PrimalDual` |
| Lemma 11 (`lem:x(s)`, L840) | `lemma_x_integral_expect_eq`, `lemma_x_cond_lower`, `lemma_x_cond_lower_unweighted`, `lemma_x_eq_counterexample` | `PrimalDualMain` |
| Fact 1 (`fac:sbp`, L857) | `fact_summation_by_parts` | `PrimalDualMain` |
| Lemma 12 (`lem:y(r)`, L880) | `lemma_y_cond_lower`, `lemma_y_cond_lower_unweighted` | `PrimalDualMain` |
| Lemma 13 (`lem:probTo1`, L908) | `poissonBinom_var_le_mean`, `poissonBinom_ge_prob_le`, `lemma_probTo1` | `PrimalDualMain` |
| Lemma 14 (`lem:condSatisfiability`, L936) | `lemma_cond_satisfiability`, `tendsto_dualEps`, `antitone_dualEps` | `PrimalDualMain` |

## Formalization Notes

1. **Lemma 1 (`lem:MP`, `main.tex:321–324`, `arXiv:2411.16947`) — optimality of minimum-load `StochasticBalance` on $G_n^b(K, p)$**:
   The statement cites Mehta and Panigrahi's Lemma 12 (proved for unit capacity $b = 1$) as holding for general capacity $b \ge 1$. For $b = 1$, optimality holds and is formalized in `Papers.arxiv_2411_16947.lemma_MP_unit_capacity` (`Lemma1Unit.lean`). For $b = 2$ and $n = 2$, however, matching servers by minimum *expected load* does not prevent round $0$ from producing an unbalanced $(2, 0)$ match state, whereas matching servers by minimum *realized matches* (`matchBalance`) keeps round-$0$ match counts within $1$ and avoids the $(2, 0)$ state altogether. On the random-permutation instance $G_2^2(2q, 1/q)$, `Papers.arxiv_2411_16947.lemma_MP_counterexample_exact` proves that `matchBalance` strictly outperforms *every* minimum-load `StochasticBalance` algorithm (under arbitrary, even match-aware tie-breaking) by the exact margin $(1 - 1/q)^{4q - 2} > 0$ for all $q \ge 2$ (`lemma_MP_counterexample_finite` specializes to $q = 2$ with gap $1/64$, and `lemma_MP_counterexample_vanishing` shows the gap converges to $e^{-4} > 0$ even as $p = 1/q \to 0$ with $Kp = b = 2$). Crucially, all downstream upper-bound results (Lemmas 3–4, Theorem 1, Corollary 1) remain completely valid for all $b \ge 1$ and are proved unconditionally for every randomized online algorithm directly via permutation symmetry in `lemma_online_server_bound` and `lemma_online_total_bound` (`UpperBoundSBal.lean`), without invoking Lemma 1.

2. **Lemma 11 (`lem:x(s)`, `main.tex:840–847`, specifically line 844, `arXiv:2411.16947`) — `≥` versus literal `=`**:
   Line 844 states $\mathbb{E}_{Z_s}[\hat{x}(s) \mid Z_{-s}] = \frac{1}{c} \sum_{j=0}^{k-1} (I_{j+1} - I_j)(1 - \Pr[L_s \le j])$ with equality (`=`), whereas the preceding display (line 834) and the proof's application of Lemma 8 (line 850) yield a lower bound (`≥`). `Papers.arxiv_2411_16947.lemma_x_eq_counterexample` (`PrimalDualMain.lean`) verifies on the 1-server, 1-request unweighted unit-capacity instance with $p = 1$ that $\mathbb{E}_{Z_s}[\hat{x}(s) \mid Z_{-s}] = e^{-1}/c$ strictly exceeds $(e^{-1} - e^{-2})/c$. We formalize both the exact equality for the expectation of the integral lower bound (`lemma_x_integral_expect_eq`) and the sharp lower bound `≥` (`lemma_x_cond_lower`, `lemma_x_cond_lower_unweighted`), which is all that Lemma 14 and Theorems 2–3 require.

## Implementation Notes

- **Explicit closed-form competitive ratio (`sbalRatio` / `dualEps`)**: Evaluating $\int_{-1}^{b - b^{2/3} - 1} f_b(x)\,dx$ directly on $[-1, b - b^{2/3} - 1]$ (valid for all $b \ge 2$) yields the explicit monotone competitive-ratio lower bound `sbalRatio b = (1 - b^(-1/3)) * exp(-1/b) * (exp(-b^(-1/3)) - exp(-1))`, which is strictly positive for every $b \ge 2$ (`sbalRatio_pos`), monotone non-decreasing (`monotone_sbalRatio`), and converges to $1 - e^{-1}$ (`tendsto_sbalRatio`), with corresponding antitone dual slack `dualEps b = 1 - sbalRatio b / (1 - e⁻¹) → 0` (`tendsto_dualEps`).
