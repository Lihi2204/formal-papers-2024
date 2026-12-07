# Online Load and Graph Balancing for Random Order Inputs (`arXiv:2405.07949`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Online Load and Graph Balancing for Random Order Inputs*
- **Author(s)**: Sungjin Im, Ravi Kumar, Shi Li, Aditya Petety, Manish Purohit
- **Copyright**: Copyright (c) 2024 the author(s)
- **Source**: https://arxiv.org/abs/2405.07949 (`arXiv:2405.07949v2`); DOI: https://doi.org/10.1145/3626183.3659983
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a complete, `sorry`-free Lean 4 formalization of all definitions, claims, lemmas, and theorems in *Online Load and Graph Balancing for Random Order Inputs* (`arXiv:2405.07949`), establishing:

1. **Theorem 1 (Section 3)**: An explicit strictly causal deterministic online algorithm (`twoPhaseDoublingAlg`) achieving an `O(log m / log log m)` competitive ratio (explicit constant `576`, `|M| ≥ 3`) for makespan minimization on unrelated machines under uniformly random job arrivals.
2. **Theorem 2 (Section 4.1)**: An `Ω(log n / log log n)` high-probability lower bound (explicit constant `1 / 5`, probability `≥ 1 - 1 / n`) on `n`-node trees for the `Greedy` online graph balancing algorithm with random tie-breaking.
3. **Theorem 3 (Section 4.2)**: An `Ω(√(log n))` high-probability lower bound (explicit constant `1 / 24`, probability `≥ 1 - 1 / n`) and `Ω(√(log n))` expected maximum load lower bound (explicit constant `1 / 48`) on `n`-node trees for **arbitrary** deterministic and randomized online graph balancing algorithms (`DetGraphAlg` and `RandGraphAlg`, via Yao's minimax principle).
4. **Theorem `thm:chernoff` (Appendix A)**: The multiplicative lower-tail Chernoff bound for independent Bernoulli random variables, proved both on general probability spaces and for finite `PMF.pi` products.

## Upstream Declarations Reused

- `Cslib.GameTheory.UnrelatedLoadBalancingGame` (`CslibFrontier.GameTheory.LoadBalancing.Basic`): bridged directly in `Defs.lean` (`toUnrelatedLoadBalancingGame`, `makespan_toGame_eq`) for finite-load instances.
- `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` (`CslibFrontier.Probability.Chernoff`): reused in `Chernoff.lean` (`chernoff_lower_tail_pmf`) and `GreedyBadSubtree.lean`.
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFintype_apply` (`Cslib.Probability.PMF`): reused in `GreedyBadSubtree.lean` (`randGreedyAlg`, `prob_isBadNode_ge`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2405_07949.lean` | Public package entrypoint re-exporting all submodules |
| `Papers/arxiv_2405_07949/Defs.lean` | Unrelated-machine instances, `DetOnlineAlg`, `GraphOrientation`, `DetGraphAlg`, `RandGraphAlg`, offline tree orientation (`maxLoad ≤ 1`) |
| `Papers/arxiv_2405_07949/Chernoff.lean` | Appendix A multiplicative lower-tail Chernoff bound (`thm:chernoff`) |
| `Papers/arxiv_2405_07949/SoftmaxPotential.lean` | Section 3 softmax potential `ψ`, Claims 1 & 2, random-order prefix-adapted inner-product inequality, scaled first-half bound |
| `Papers/arxiv_2405_07949/UpperBound.lean` | Two-phase adaptive doubling algorithm (`twoPhaseDoublingAlg`) and Theorem 1 |
| `Papers/arxiv_2405_07949/GreedyTree.lean` | Complete `d`-ary trees `completeTreeGraph`, `Greedy` algorithm, pointwise monotonicity, exact bucket-arrival coupling (`lexPerm`) |
| `Papers/arxiv_2405_07949/GreedyBadSubtree.lean` | `greedyAlg`, `randGreedyAlg`, `IsBadNode`, Lemma `lem:badnode`, `IsBadSubtree`, Lemma `lem:badsubtree` |
| `Papers/arxiv_2405_07949/GreedyLowerBound.lean` | `IsBottomToTopOrder`, Lemma `lem:bad-tree-alone`, and Theorem 2 |
| `Papers/arxiv_2405_07949/GenTree.lean` | Recursive trees `GenTree D d` (`T_D`), hanging trees `hungGenTreeGraph D` (`T̃_D`), Size Lemma, exact subtree-swap involutions |
| `Papers/arxiv_2405_07949/GenTreeAnalysis.lean` | `IsBadPerm`, `IsBadPermHung`, Claim 3, Bad-Probability Lemma, expected root load `≥ D / 4`, reverse Markov on `T̃_D` |
| `Papers/arxiv_2405_07949/BellmanProduct.lean` | Finite-horizon Bellman backward-induction product theorem for interleaved independent streams |
| `Papers/arxiv_2405_07949/GeneralLowerBound.lean` | Multi-copy padded tree `superGenTreeGraph`, double-counting reduction, and Theorem 3 (deterministic, randomized via Yao's minimax, expectation) |
| `Papers/arxiv_2405_07949/Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses for headline definitions, predicates, and theorems |

## Main Results

All 15 compiled items in `main.tex` are formalized 1-to-1 under `namespace Papers.arxiv_2405_07949`:

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Claim 1 (`claim:deri-change`) | `main.tex:293-296` | `softmaxGrad_l1_norm`, `softmaxGrad_add_le` |
| Claim 2 | `main.tex:319-333` | `inner_softmaxGrad_greedy_le` |
| Theorem 1 | `main.tex:360-362` | `twoPhaseDoublingAlg_expectedMakespan_le`, `exists_unrelated_online_alg_competitive` |
| Definition (Bad node) | `main.tex:396-398` | `IsBadNode` |
| Lemma (`lem:badnode`) | `main.tex:404-411` | `prob_isBadNode_ge` |
| Definition (Bad subtree) | `main.tex:414-416` | `IsBadSubtree` |
| Lemma (`lem:badsubtree`) | `main.tex:420-430` | `prob_exists_badSubtree_ge` |
| Lemma (`lem:bad-tree-alone`) | `main.tex:432-443` | `greedy_badTree_alone_prob_ge_raw`, `greedy_badTree_alone_prob_ge` |
| Theorem 2 | `main.tex:450-452` | `exists_tree_greedy_lower_bound` |
| Definition (Bad permutation) | `main.tex:499-505` | `IsBadPerm`, `IsBadPermHung` |
| Claim 3 | `main.tex:509-514` | `detAlg_orient_half_of_bad`, `detAlg_orient_half_of_bad_hung` |
| Bad-Probability Lemma | `main.tex:521-527` | `prob_first_root_edge_bad_ge_half`, `prob_first_root_edge_bad_hung_ge_half` |
| Size Lemma | `main.tex:531-546` | `GenTree.card_genTree_le`, `GenTree.genTree_depth_ge_sqrt_log` |
| Theorem 3 | `main.tex:548-550` | `exists_tree_general_lower_bound`, `exists_tree_general_lower_bound_rand`, `exists_tree_general_lower_bound_expectation` |
| Theorem (`thm:chernoff`) | `main.tex:723-730` | `chernoff_lower_tail_strict`, `chernoff_lower_tail_le_exp`, `chernoff_lower_tail_pmf` |

## Implementation Notes

- **Machine count condition in Theorem 1 (`main.tex:355, 360-362`)**: The asymptotic ratio `log m / log log m` requires `log log m > 0` (i.e., `m ≥ 3`, since `log log 2 < 0`). `exists_unrelated_online_alg_competitive` therefore states `3 ≤ Fintype.card M`, while `twoPhaseDoublingAlg_expectedMakespan_le` holds unconditionally for every nonempty finite machine set `M` with `phaseCap |M|`.
- **Two-phase adaptive doubling (`main.tex:272, 356-359`)**: The paper sketches standard doubling-guess elimination of the known-`OPT` assumption in prose. `UpperBound.lean` gives a complete, self-contained strictly causal two-phase doubling algorithm `twoPhaseDoublingAlg` that resets at `⌊n / 2⌋` jobs so both halves satisfy the random-order first-half prefix analysis without knowledge of `OPT`.
- **Explicit parameter thresholds in Theorem 2 (`main.tex:381, 450-452`)**: For the "sufficiently large `k`" threshold in Section 4.1, `GreedyLowerBound.lean` uses explicit `k ≥ 32` and explicit leaf padding (`paddedCompleteTree`) so Theorem 2 holds for all `n ≥ N₀` (not merely along powers-of-`k` tree sizes) with explicit constant `1 / 5` and probability `≥ 1 - 1 / n`.
- **High-probability amplification in Theorem 3 (`main.tex:529, 548-550`)**: Section 4.2 proves expected root load `Ω(D)` on `T_D` (`expected_root_load_ge_div_four`) and states Theorem 3 with high probability. `GenTreeAnalysis.lean`, `BellmanProduct.lean`, and `GeneralLowerBound.lean` complete the high-probability amplification rigorously without independence shortcuts by attaching `K = 40 * D ^ 2` copies of `T_D` to a common super-root (plus padding leaves for arbitrary `n ≥ superBaseSize 8`) and proving a finite-horizon Bellman backward-induction product bound (`bellman_product_bound`), lifted to arbitrary randomized online algorithms via Yao's minimax principle (`exists_tree_general_lower_bound_rand`).
