# Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity (`arXiv:2407.04474`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ioannis Caragiannis, Kurt Mehlhorn, and Nidhi Rathi,
*Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity* (`arXiv:2407.04474`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Welfare-Optimal Serial Dictatorships have Polynomial Query Complexity*
- **Author(s)**: Ioannis Caragiannis, Kurt Mehlhorn, Nidhi Rathi
- **Copyright**: Copyright © 2024 Ioannis Caragiannis, Kurt Mehlhorn, Nidhi Rathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04474 (`arXiv:2407.04474v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the *Optimal Sequence for Matchings* (`OSM`) problem over a complete bipartite weighted graph
$G = K_{n,n}$ with nonnegative agent-item weights $w : [n]^2 \to \mathbb{R}_{\ge 0}$ and
weight-consistent strict rankings $\{r_i\}_{i \in [n]}$, an algorithm has access to $G$ solely
through action-sequence queries $\mathsf{Query}(i, S) = (v_i(S), \mu_i(S))$, returning the item
$\mu_i(S)$ agent $i$ selects when acting immediately after subsequence $S \in \mathcal{S}_{-i}$
together with her value $v_i(S) = w(i, \mu_i(S))$.

Building directly on the canonical strict preference profiles `Profile`, Pareto-optimal matchings
`IsParetoEfficientPerm`, and deterministic serial dictatorship `serialDictatorship` in
`CslibFrontier.GameTheory.RandomAssignment`, this formalization proves that:

1. Every welfare-optimal action sequence induces a maximum-weight matching (Theorem 4.1,
   `thm:posd`), proved via the Abdulkadiroğlu–Sönmez characterization of Pareto-optimal matchings
   as serial dictatorships.
2. Algorithm 1 (`alg:matching-poly`), accessing the instance exclusively through a `QueryOracle`,
   computes a welfare-optimal action sequence for every $n$-agent `OSM` instance using at most
   $n^5$ queries — and in fact at most $n^4$ distinct oracle queries for all $n \in \mathbb{N}$,
   at most $n^4$ raw single-pass calls for $n \ge 2$, and at most $n^5$ raw two-pass calls for
   $n \ge 2$ (Theorem 4.2, `thm:matching-poly`, and the distinct-weights specialization of
   Section 3).

## Module Structure

- `Papers/arxiv_2407_04474.lean`: root entrypoint importing all submodules.
- `Papers/arxiv_2407_04474/Defs.lean`: `OSMInstance`, `RankConsistent`, `matchingWeight`,
  `IsMaxWeightMatching`, `IsMaxWeightMatchingIn`, `socialWelfare`, `IsWelfareOptimal`,
  `ActionQuery`, `QueryOracle`, and the equivalence theorem
  `queryItem_prefixQuery_eq_serialDictatorship` linking the query oracle to
  `Cslib.GameTheory.RandomAssignment.serialDictatorship`.
- `Papers/arxiv_2407_04474/PoSD.lean`: existence of maximum-weight Pareto-optimal matchings
  (`exists_maxWeight_isParetoEfficientPerm`), serial-dictatorship characterization of
  Pareto-optimal matchings (`exists_actionSequence_of_isParetoEfficientPerm`), the `mwpo`
  protocol, and Theorem 4.1 (`welfareOptimal_induces_maxWeightMatching`).
- `Papers/arxiv_2407_04474/Algorithm.lean`: single-item rank reinsertion (`moveRank`,
  `reinsertPred`, `reinsertProfileTop`, `reinsertProfileBottom`), the `KnownBeforeUnknown`
  tie-breaking invariant, `ProxyState`, `AlgState`, `phase1`, `phase2`, `whileStep`, `iterState`,
  and `algMatchingPoly`.
- `Papers/arxiv_2407_04474/Invariants.lean`: `ProxyInvariant`, `AlgInvariant`, Lemma 4.4
  (`algInvariant_iterState`), Corollary 4.5 (`cor_wmsw`), Lemma 4.6 (`lem_optimal`), repaired
  conditional Theorem 4.3 (`thm_matching_proxy_cond`), Lemma 4.7 (`lem_while_loop_conditions`),
  Corollary 4.9 (`cor_edge_updates_le_sq`), and Corollary 4.10 (`cor_weight_from_true`,
  `cor_weight_updates_le`).
- `Papers/arxiv_2407_04474/Progress.lean`: rank metrics (`rankL1Dist`, `rankL2DistSq`,
  `rankInversions`, `knownRankInversions`, `unrevealedEqualPairs`, `agentRankPotential`),
  Observation 4.11 (`obs_rank_l1_le_sq`, `obs_rank_inversions_le_choose`,
  `obs_rank_inversions_le_sq`), Case `(C4)` swap strict decrease, and repaired Lemma 4.8
  (`lem_progress`, `lem_progress_monotonicity`).
- `Papers/arxiv_2407_04474/Complexity.lean`: the global additive potential function
  `potential`, Theorem 4.2 (`thm_matching_poly`, `thm_matching_poly_n4`,
  `thm_matching_poly_raw_queries`), Section 3's distinct-weights result
  (`thm_matching_poly_distinct_weights`), and repaired existential Theorem 4.3
  (`thm_matching_proxy_exists`).
- `Papers/arxiv_2407_04474/Witnesses.lean`: intended-domain non-vacuity witnesses
  (`introExampleInstance`, `introExample_socialWelfare`, `tiedExampleInstance`) and compiling
  counterexamples for every statement discrepancy noted below.

## Correspondence with Source Claims

| Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2407_04474.*`) |
| :--- | :--- |
| Section 1 Example (`main.tex:203`) | `introExampleInstance`, `introExample_socialWelfare` |
| Section 2 Preliminaries (`main.tex:237-262`) | `OSMInstance`, `RankConsistent`, `socialWelfare`, `ActionQuery`, `QueryOracle`, `queryItem_prefixQuery_eq_serialDictatorship` |
| Section 3 Distinct-Weights Bound (`main.tex:218, 265-280`) | `thm_matching_poly_distinct_weights` |
| Theorem 4.1 (`thm:posd`, `main.tex:286-288`) | `welfareOptimal_induces_maxWeightMatching`, `exists_welfareOptimal_actionSequence` |
| Theorem 4.2 (`thm:matching-poly`, `main.tex:292-294, 570-582`) | `thm_matching_poly`, `thm_matching_poly_n4`, `thm_matching_poly_raw_queries` |
| Theorem 4.3 (`thm:matching-proxy`, `main.tex:299-311`) | `thm_matching_proxy_cond`, `thm_matching_proxy_exists` (counterexample to literal fixed-proxy phrasing: `thm_matching_proxy_literal_counterexample`) |
| Algorithm 1 (`alg:matching-poly`, `main.tex:359-415`) | `phase1`, `phase2`, `whileStep`, `iterState`, `algMatchingPoly` |
| Lemma 4.4 (`lem:invariant`, `main.tex:420-453`) | `algInvariant_phase2`, `algInvariant_whileStep`, `algInvariant_iterState` |
| Corollary 4.5 (`cor:wmsw`, `main.tex:456-464`) | `cor_wmsw` |
| Lemma 4.6 (`lem:optimal`, `main.tex:468-477`) | `lem_optimal`, `isWelfareOptimal_of_socialWelfare_eq_proxy` |
| Lemma 4.7 (`lem:while-loop-conditions`, `main.tex:481-510`) | `lem_while_loop_conditions`, `deviating_step_bounds` |
| Lemma 4.8 (`lem:progress`, `main.tex:514-541`) | `lem_progress`, `lem_progress_monotonicity` (counterexamples to literal `ℓ₁` and `SW` clauses: `lem_progress_l1_counterexample`, `lem_progress_sw_counterexample`) |
| Corollary 4.9 (`cor:edge`, `main.tex:547-549`) | `cor_edge_updates_le_sq` |
| Corollary 4.10 (`cor:weight`, `main.tex:552-559`) | `cor_weight_from_true`, `cor_weight_updates_le` |
| Observation 4.11 (`obs:rank`, `main.tex:561-565`) | `obs_rank_l1_le_sq`, `obs_rank_inversions_le_choose`, `obs_rank_inversions_le_sq` |
| `MWPO` Protocol (`main.tex:585-591`) | `mwpo`, `mwpo_isMaxWeightMatching`, `mwpo_isParetoEfficientPerm`, `mwpo_serialDictatorship` (perturbation remark note: `mwpo_perturbation_counterexample`) |

## Formalization Notes

During formalization of `arXiv:2407.04474`, four statement discrepancies in `main.tex` were
identified, verified with compiling counterexamples under standard Lean axioms, and repaired so
that the full correctness and polynomial query complexity of Algorithm 1 hold unconditionally:

1. **Theorem 4.3 (`thm:matching-proxy`, `main.tex:299-311`) — fixed proxy vs. conditional /
   existential quantifier**: Read literally for arbitrary fixed `G'`, `w'`, `r'`, and `E*`
   satisfying the proxy invariant, the conclusion *"there exists a pair `(M', π)` such that
   `SW(π; G) = w'(M') = w'(M*)`"* does not hold whenever `w'` strictly overestimates edges outside
   `E*`. This is witnessed by `Papers.arxiv_2407_04474.thm_matching_proxy_literal_counterexample`
   on `n = 2`, where `w'(M*) = 2` while every maximum-weight matching `M'` in `G'` has
   `w'(M') = 200`. As noted in `main.tex:297`, the paper uses the conditional implication (formalized
   in `thm_matching_proxy_cond` and `lem_optimal`: if `SW(π; G) = w'(M') = w'(M*)`, then `π` is
   welfare-optimal in `G`), and the existential statement holds once `(G', E*)` is allowed to be
   chosen (formalized in `thm_matching_proxy_exists`).

2. **Lemma 4.8 (`lem:progress`, `main.tex:519, 540`) — `ℓ₁` rank sum vs. inversion count and
   squared `ℓ₂` distance**: Swapping an inverted pair `(m, t)` with `r'_i(m) < r'_i(t)` and
   `r_i(t) < r_i(m)` in Case `(C4)` need not strictly decrease the `ℓ₁` rank sum
   `∑ j, |r'_i(j) - r_i(j)|`. As proved in
   `Papers.arxiv_2407_04474.lem_progress_l1_counterexample` (`n = 3`, `p'_0 = [0, 1, 2]`,
   `p_0 = [2, 1, 0]`, swapping `0` and `1`), the `ℓ₁` sum stays equal to `4` before and after the
   swap. Both the inversion count `rankInversions` (bounded by `n(n - 1)/2 ≤ n^2`) and the squared
   `ℓ₂` distance `rankL2DistSq` strictly decrease on every Case `(C4)` swap (`rankInversions_swap_lt`,
   `rankL2DistSq_swap_lt`), and `lem_progress` establishes progress using these metrics.

3. **Lemma 4.8 (`lem:progress`, `main.tex:524`) — non-monotonicity of `SW(π; G)`**: The concluding
   sentence states that `w(M')` decreases while `w(M*)` and `SW(π; G)` increase across iterations.
   While `w'(M')` is indeed non-increasing and `w'(M*) = w(M*)` is non-decreasing
   (`lem_progress_monotonicity`), the true social welfare `SW(π; G)` of the candidate sequence `π`
   can strictly decrease between consecutive iterations. This is witnessed by
   `Papers.arxiv_2407_04474.lem_progress_sw_counterexample` on the 3-agent instance
   `tiedExampleInstance`: after Phase 2 a valid maximum-weight PO pair achieves `SW(π₁; G) = 19`,
   whereas after the Case `(C2)` update learning `(2, 1)`, every maximum-weight matching `M'₂` and
   every action sequence `π₂` inducing `M'₂` in the updated proxy graph satisfies
   `SW(π₂; G) ≤ 18 < 19`. Neither correctness nor the potential-function bound depends on
   monotonicity of `SW(π; G)`.

4. **Rank-consistency restoration (`main.tex:381-386, 410`) and `MWPO` perturbation remark
   (`main.tex:588`)**:
   - In `main.tex:588`, setting `ε = min_i ε_i` (the minimum nonzero difference between weights of
     edges incident to a single agent) in `w''(i, j) = w'(i, j) + ((n - r'_i(j)) / n^2) * ε` can
     alter the maximum-weight matching when two matchings have total weights differing by less than
     `ε`, as verified by `Papers.arxiv_2407_04474.mwpo_perturbation_counterexample` (`n = 3`,
     `ε = 1`, where `M₁ = id` has `w(M₁) = 3 < 3.01 = w(swap 0 1)` yet uniquely maximizes `w''`
     at `32/9 > 3109/900`). Our `mwpo` directly selects a maximum-weight matching minimizing the
     total rank sum `∑ i, r'_i(M(i))`, which is guaranteed to be both maximum-weight and
     Pareto-optimal (`exists_maxWeight_isParetoEfficientPerm`).
   - In Phase 2 (`main.tex:381-386`) and line 410 (`step:rank`), implementing rank restoration via
     single-item reinsertion (`reinsertProfileTop` for newly known edges in Phase 2 / `(C2)`, and
     `reinsertProfileBottom` for unknown weight-decreased edges in `(C3)`) preserves both
     `RankConsistent` and the `KnownBeforeUnknown` tie-breaking invariant within each equal-weight
     bucket. This yields an additive natural-number potential function bounded by `n^2 * (n - 1)`
     that strictly decreases on every non-terminating iteration, giving at most `n^4 ≤ n^5` distinct
     queries for all `n : ℕ` (including `n = 1` via query memoization; raw single-pass calls are
     also `≤ n^4 ≤ n^5` and raw two-pass calls are `≤ n^5` for every `n ≥ 2`) and guaranteeing
     zero Case `(C4)` steps on pairwise-distinct-weight instances.
