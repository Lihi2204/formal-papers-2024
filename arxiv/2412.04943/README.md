# Individually Fair $k$-Center in Subquadratic Time (`arXiv:2412.04943`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, claims, lemmas, theorems, and remarks in *"A Subquadratic Time Approximation Algorithm for Individually Fair k-Center"* (`arXiv:2412.04943v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *A Subquadratic Time Approximation Algorithm for Individually Fair k-Center*
- **Author(s)**: Matthijs Ebbens, Nicole Funk, Jan Höckendorff, Christian Sohler, Vera Weil
- **Copyright**: Copyright © 2024 Matthijs Ebbens, Nicole Funk, Jan Höckendorff, Christian Sohler, Vera Weil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04943 (`arXiv:2412.04943v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live under `namespace Papers.arxiv_2412_04943`, re-exported via `Papers/arxiv_2412_04943.lean`, and build directly on canonical upstream libraries:

- **`Mathlib`**: `MetricSpace`, `Fintype`, `Finset`, `Real.log`, `Real.exp`, `Nat.log`, `Nat.clog`.
- **`TauCeti`**: `TauCeti.orderStatistic` (`TauCeti.Data.Fin.Tuple.OrderStatistic`) for exact order-statistic characterization of $k$-fairness radii $r_k(p)$ and sampled radii $r'(p)$.
- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Algorithms.Lean.KCenter.{centerDist, radius, optRadius, IsFarthestFirst, IsFarthestFirst.centerDist_le_two_mul}` (`CslibFrontier.Algorithms.Lean.KCenter.{Basic, Gonzalez}`, Gonzalez's 2-approximation for $k$-center);
  - `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`, `FreeM.eval`, `FreeM.countQueries`) for our structural real-RAM + constant-time metric-distance-oracle operation-count model (`MetricOp`);
  - `List.mergeSortM` (`Cslib.Algorithms.Lean.Query.Sort.Merge.Defs`), `Cslib.Query.eval_mergeSortM`, and `Cslib.Query.mergeSortM_countQueries_le` (`CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound`, $O(m \log m)$ comparison mergesort);
  - `Cslib.Query.select`, `Cslib.Query.partition3`, `Cslib.Query.eval_select_eq_getElem?_mergeSort`, and `Cslib.Query.select_countQueries_le` (`CslibFrontier.Algorithms.Lean.Query.Select.{Defs, Correctness, Cost}`, CLRS Theorem 9.3 linear-time median-of-medians selection with $\le 37 m$ comparisons);
  - `Cslib.Probability.PMF.{uniformOfFintype, pi, pi_uniformOfFintype, pi_sum_ge_one_add_mul_of_le_one, pi_sum_le_one_sub_mul}` (`CslibFrontier.Probability.{Product, Chernoff, PMF.UniformBridge}`, uniform product PMFs and multiplicative Chernoff upper/lower tail bounds).

### Modules

- `Papers/arxiv_2412_04943/Defs.lean`: Metric preliminaries (`centerDist`, `clusteringCost`, `optKCenterCost`, `closedBallFinset`, `fairRadius`, `IsIndividuallyFair`, `IsFeasible`, `fairOptCost`, `IsBicriteriaApprox`), Claim 12 (`fairRadius_le_dist_add`), real-RAM + distance-oracle query monad `FreeM (MetricOp n)`, linear-time selection (`selectProg`), mergesort (`sortByKeyProg`), and median-partition binary search (`medianSearchProg`).
- `Papers/arxiv_2412_04943/ApproxTwoTwo.lean`: Algorithm 1 (`FairCenter`), Lemma 6 (`card_fairCenter_le`), Lemma 7 (`fairCenter_bicriteria_approx`, `fairCenter_approx_of_radius_bounds`), Algorithm 2 (`approxFairCenter22Prog`), Theorem 8 / Result 1 (`theorem_result_discrete`), and the post-Theorem 8 infeasibility remark (`approxFairCenter22_infeasible_remark`).
- `Papers/arxiv_2412_04943/CostCandidates.lean`: Geometric grids (`geometricGridProg`), `O(k n)` Gonzalez farthest-first traversal (`gonzalezProg`), Algorithm 3 (`costCandidatesProg`), and Lemma 9 (`costCandidatesProg_spec`, `costCandidatesProg_size_and_time_real`).
- `Papers/arxiv_2412_04943/FairSampling.lean`: Algorithm 4 (`fairSamplingProg`), Lemma 10 (`fairSampling_prob_ge`, `countQueries_fairSamplingProg_le`, `countQueries_fairSamplingProg_real_le`), Algorithm 5 (`approxFairRadiiProg`), and Lemma 11 / Result 2 (`lemma_approx_fair_radii`).
- `Papers/arxiv_2412_04943/Subquadratic.lean`: Algorithm 6 (`subquadraticApproxFairCenterProg`) and Theorem 13 / Result 3 (`subquadraticApproxFairCenter_prob_ge`, `countQueries_subquadraticApproxFairCenterProg_real_le`, `theorem_subquadratic_time`).
- `Papers/arxiv_2412_04943/Witnesses.lean`: Unconditional non-degenerate intended-domain joint witness (`intended_domain_joint_witness`) and compiling counterexamples backing `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2412_04943.*`) |
| :--- | :--- |
| Definition 1: $k$-center cost & $d(p, C)$ (`main.tex:131-140`) | `centerDist`, `clusteringCost`, `optKCenterCost` |
| Definition 2: $k$-fairness radius $r_k(p)$ (`main.tex:142-147`) | `closedBallFinset`, `fairRadius`, `fairRadius_eq_orderStatistic`, `fairRadius_le_iff` |
| Definitions 3–4: $(\alpha, k)$-individual fairness & feasibility (`main.tex:149-165`) | `IsIndividuallyFair`, `IsFeasible`, `fairOptCost` |
| Definition 5: $(\beta, \gamma)$-bicriteria approximation (`main.tex:168-176`) | `IsBicriteriaApprox`, `exists_card_eq_of_isBicriteriaApprox` |
| Algorithm 1 `FairCenter` (`main.tex:201-217`) | `fairCenterList`, `fairCenter`, `fairCenterProg` |
| Lemma 6 (`main.tex:220-243`) | `length_fairCenterList_le`, `card_fairCenter_le` |
| Lemma 7 (`main.tex:246-253`) | `fairCenter_bicriteria_approx`, `fairCenter_approx_of_radius_bounds` |
| Algorithm 2 `(2, 2)-ApproxFairCenter` (`main.tex:257-276`) | `approxFairCenter22Prog` |
| Theorem 8 & Result 1 (`main.tex:86-90, 279-294`) | `approxFairCenter22_correct`, `countQueries_approxFairCenter22Prog_real_le`, `theorem_result_discrete` |
| Post-Theorem 8 infeasibility remark (`main.tex:296-300`) | `approxFairCenter22_infeasible_remark` |
| Algorithm 3 `CostCandidates` (`main.tex:318-331`) | `gonzalezProg`, `geometricGridProg`, `costCandidatesProg` |
| Lemma 9 (`main.tex:334-375`) | `costCandidatesProg_spec`, `costCandidatesProg_size_and_time_real` |
| Algorithm 4 `FairSampling` (`main.tex:382-399`) | `sampleSize`, `rankThreshold`, `fairSamplingRadius`, `fairSamplingProg` |
| Lemma 10 (`main.tex:402-441`) | `fairSampling_prob_ge`, `countQueries_fairSamplingProg_le`, `countQueries_fairSamplingProg_real_le` |
| Algorithm 5 `ApproxFairRadii` (`main.tex:453-485`) | `approxFairRadiiLoopProg`, `approxFairRadiiProg` |
| Claim 12 (`main.tex:496-498`) | `fairRadius_le_dist_add` |
| Lemma 11 & Result 2 (`main.tex:94-98, 488-523`) | `eval_approxFairRadiiProg_of_good_sample`, `countQueries_approxFairRadiiProg_real_le`, `lemma_approx_fair_radii` |
| Algorithm 6 `(10, 2 + \varepsilon)-ApproxFairCenter` (`main.tex:531-557`) | `subquadraticCoreProg`, `subquadraticApproxFairCenterProg` |
| Theorem 13 & Result 3 (`main.tex:102-109, 560-584`) | `subquadraticApproxFairCenter_prob_ge`, `countQueries_subquadraticApproxFairCenterProg_real_le`, `theorem_subquadratic_time` |
| Intended-domain joint non-vacuity witness | `intended_domain_joint_witness` |

## Formalization Notes

1. **Order of the $(\beta, \gamma)$-approximation tuple (`main.tex:55-57, 102-109, 168-176, 560-579`)**:
   In Definition 5 (`main.tex:168-176`), a $(\beta, \gamma)$-approximation is defined with the cost factor first and fairness factor second: $\operatorname{cost}(P, C) \le \beta \Delta^*$ and $C$ is $(\gamma \alpha, k)$-fair. In the abstract (`main.tex:55-57`), Result 3 (`main.tex:102-109`), and Theorem 13 (`main.tex:560-579`), the tuple is written in reversed order as a $(10, 2 + \varepsilon)$-approximation, while the proof (`main.tex:576-578`) explicitly establishes $d(p, C) \le 2 \min\{\alpha \cdot 5 r_k(p), (1 + \varepsilon / 2)\operatorname{cost}(P, C^*)\}$ (cost factor $2 + \varepsilon$, fairness factor $10$). In Lean, `IsBicriteriaApprox k α costFactor fairnessFactor C` uses explicit roles `(costFactor, fairnessFactor)`, giving `(2, 2)` in `theorem_result_discrete` and `(2 + ε, 10)` in `theorem_subquadratic_time`. The theorem `Papers.arxiv_2412_04943.swapped_bicriteria_tuple_counterexample` constructs a 6-point metric space `{0, 1, 9, 10, 100, 120} ⊂ ℝ` with $k = 3$, $\alpha = 1$, $\varepsilon = 1/2$, $\Delta = 20 = \Delta^*$, and $\tilde{r} = 5 r_3$ where `FairCenter(3, 1, 20, \tilde{r})` satisfies `IsBicriteriaApprox 3 1 (2 + 1 / 2) 10` but does not satisfy the swapped bound `IsBicriteriaApprox 3 1 10 (2 + 1 / 2)`.

2. **Final `FairCenter` call in Algorithm 6 (`main.tex:548, 554, 573-579`)**:
   Line 554 of Algorithm 6 in `arXiv:2412.04943` (`main.tex:554`) prints `FairCenter(k, \alpha, \Delta, r_k)` with exact radii $r_k$, whereas the binary search on Line 548 (`main.tex:548`) tests $|FairCenter(k, \alpha, \Delta, \tilde{r})| \le k$, the proof of Theorem 13 (`main.tex:573-579`) analyzes `FairCenter(k, \alpha, \Delta', \tilde{r})`, and computing exact $r_k$ for all points would require $\Theta(n^2)$ time. Moreover, $|FairCenter(k, \alpha, \Delta, \tilde{r})| \le k$ does not imply $|FairCenter(k, \alpha, \Delta, r_k)| \le k$: `Papers.arxiv_2412_04943.fairCenter_exact_radii_exceeds_k_counterexample` exhibits a 6-point instance (`{0, 1, 9, 10, 100, 120} ⊂ ℝ`, $k = 3$, $\alpha = 1$, $\Delta = 5$, $\tilde{r} = 5 r_3$) where `FairCenter` with $\tilde{r}$ returns $3 \le k$ centers while `FairCenter` with $r_3$ returns $4 > k$ centers. Accordingly, `subquadraticCoreProg` calls `fairCenterProg k α Δ rtilde sorted`, matching the proof at `main.tex:573-579`.

3. **Non-monotonicity of $|FairCenter(k, \alpha, \Delta, r)|$ below $\Delta^*$ (`main.tex:266, 547`)**:
   Algorithms 2 and 6 describe binary search over $\Delta$ to find the "smallest $\Delta$ such that $|FairCenter(k, \alpha, \Delta, r)| \le k$" (`main.tex:266, 547`). However, $|FairCenter(k, \alpha, \Delta, r)|$ is not monotone non-increasing in $\Delta$ below $\Delta^*$: `Papers.arxiv_2412_04943.fairCenter_card_not_antitone` exhibits a 6-point subset of $\mathbb{R}^2$ (with $\ell_\infty$ metric), $k = 2$, and $\alpha = 10$ where $|FairCenter(2, 10, 1, r_2)| = 2 \le k$ yet $|FairCenter(2, 10, 3/2, r_2)| = 3 > k$. Crucially, Lemma 6 guarantees that $|FairCenter(k, \alpha, \Delta, r)| \le k$ holds on the entire upper suffix $\Delta \ge \Delta^*$. Our median-partition binary search `medianSearchProg` (`eval_medianSearchProg_spec`) requires only this suffix-validity property and still provably returns a candidate $\Delta \le \Delta^*$ (respectively $\Delta \le \Delta_0 \le (1 + \varepsilon / 2)\Delta^*$) with $|FairCenter| \le k$, so Theorems 8 and 13 hold without modification.

4. **Parameter & standing-assumption details (`main.tex:310, 336, 534`)**:
   - Section 5's standing assumption of distinct pairwise distances (`main.tex:310`) is used solely to ensure $|B(p, r_{3k}(p))| = \lceil n / (3k) \rceil$ in Lemma 10; our formalization relaxes this to `∀ p : P, Function.Injective (dist p)`.
   - In Lemma 9 (`main.tex:336`), `costCandidatesProg_size_and_time_real` proves $|L| \le 8 k^2 + 6 k^2 / \varepsilon$ for all $\varepsilon > 0$ (and $|L| \le 14 k^2 / \varepsilon$ for $\varepsilon \in (0, 1]$), while the running-time bounds for both Lemma 9 (`15 k n + 6 k^2 / \varepsilon`) and Theorem 13 (`11000 (k n \ln(n / \delta) + k^2 / \varepsilon)`) hold for all $\varepsilon > 0$.
   - The asymptotic running-time statements (`theorem_result_discrete`, `lemma_approx_fair_radii`, `theorem_subquadratic_time`) include `2 ≤ Fintype.card P` so that $\ln n \ge \ln 2 > 0$ and $\ln(n / \delta) \ge \ln 2 > 0$; `subquadraticApproxFairCenterProg` also takes $\varepsilon > 0$ explicitly as an input (omitted in the input header at `main.tex:534` though used at `main.tex:537, 545`).
   - `Papers.arxiv_2412_04943.intended_domain_joint_witness` confirms that all hypotheses across all headline theorems are jointly satisfiable on a non-degenerate 6-point metric space entering the subquadratic branch of Algorithm 6.
