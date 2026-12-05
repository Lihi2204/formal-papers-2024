# Learning-Augmented Online Caching: New Upper Bounds (`arXiv:2410.01760`)

Lean 4 formalization of *Learning-Augmented Online Caching: New Upper Bounds* by Daniel Skachkov, Denis Ponomaryov, Yuri Dorn, and Alexander Demin (`arXiv:2410.01760`).

## Source & Attribution

- **Title**: *Learning-Augmented Online Caching: New Upper Bounds*
- **Author(s)**: Daniel Skachkov, Denis Ponomaryov, Yuri Dorn, Alexander Demin
- **Copyright**: Copyright © 2024 Daniel Skachkov, Denis Ponomaryov, Yuri Dorn, Alexander Demin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01760 (`arXiv:2410.01760`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, algorithms, eviction-graph constructions, combining theorems, and competitive-ratio upper bounds from `main.tex` inside `namespace Papers.arxiv_2410_01760`, proved unconditionally under standard Lean axioms with zero `sorry`s:

1. **Combining theorems (Section 2)**: deterministic 2-competitive strategy combining (Theorem 2.1) and stochastic Hedge / optimal-transport `(1 + γ)`-competitive combining with additive `4 γ⁻¹ k` overhead for behavioral randomized paging strategies (Theorem 2.2).
2. **Improved `BlindOracle` bounds and combinations (Sections 3 and 6)**: `OBJ_B ≤ min(OPT + η, 3 · OPT + 3 η / k)` via uncolored and colored eviction graphs (Lemmas 6.1–6.6, Corollaries 6.5 and 6.7), together with online deterministic and randomized combinations with LRU and Marking.
3. **`AlternatingOracle` and `Corrector` (Sections 3, 5, 6, and 7)**: chain-colored eviction graphs (Lemma 6.8), Algorithms 1 and 2 (`AlternatingOracle` and `Corrector`) both as an online recursive expectation and as a `Cslib.DataStructure.Online.BehavioralStrategy` coupled to a miss-indexed `ν`-sorted rank tape, the long-chain loss bound (Lemma 7.1), the Bernoulli prefix Chernoff bound (Lemma 7.2), the explicit `k ≥ 10` bound (Lemma 7.3), the robustness bound `OBJ_B ≤ 3 · OPT + 3 η` (Lemma 7.4), unconditional `O(√(η / (k · OPT)))`-competitiveness for all `k ≥ 1` (Theorem 5.1), and the Section 3 combination with Marking achieving `O(min{√(η / (k · OPT)), H_k})`.

## Main Results (1:1 Source Mapping)

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 2.1 (`theorem_combining_deterministic`, `main.tex:141–148`) | `Papers.arxiv_2410_01760.theorem_combining_deterministic`, `Papers.arxiv_2410_01760.theorem_combining_deterministic_rand` | `CombiningDet.lean` |
| Theorem 2.2 (`theorem_combining_stohastic`, `main.tex:154–160`) | `Papers.arxiv_2410_01760.theorem_combining_stohastic`, `Papers.arxiv_2410_01760.theorem_combining_stohastic_det` | `CombiningStoch.lean` |
| Section 3 improved `BlindOracle` bound (`main.tex:204–206`) | `Papers.arxiv_2410_01760.blindOracle_min_bound`, `Papers.arxiv_2410_01760.blindOracleStrategy_cost_le` | `BlindOracleBounds.lean` |
| Section 3 `BlindOracle` + LRU bound (`main.tex:209`) | `Papers.arxiv_2410_01760.blindOracle_combined_lru` | `BlindOracleBounds.lean` |
| Section 3 `BlindOracle` + Marking bound (`main.tex:213`) | `Papers.arxiv_2410_01760.blindOracle_combined_marking` | `BlindOracleBounds.lean` |
| Section 3 `AlternatingOracle` + Marking bound (`main.tex:217`) | `Papers.arxiv_2410_01760.alternatingOracle_combined_marking` | `CombinedAlternating.lean` |
| Section 4 problem model (`ν`, `η`, `OPT`, `I_Q`, `main.tex:219–264`) | `Papers.arxiv_2410_01760.nextReq`, `loss`, `totalLoss`, `CacheTrace`, `IsBelady`, `beladyTrace`, `opt`, `belady_optimal` | `Defs.lean`, `EvictionGraph.lean` |
| Algorithm 1 (`alg:AlternatingOracle`, `main.tex:274–293`) | `Papers.arxiv_2410_01760.alternatingOracleExpectedCost`, `alternatingOracleTrace`, `alternatingOracleStrategy`, `alternatingOracleStrategy_expectedCost_eq` | `AlternatingOracle.lean`, `CombinedAlternating.lean` |
| Algorithm 2 (`alg:Corrector`, `main.tex:296–308`) | `Papers.arxiv_2410_01760.correctorChoice`, `correctorChoice_mem`, `correctorChoice_le_of_lt` | `AlternatingOracle.lean` |
| Theorem 5.1 (`Theorem_MainResult`, `main.tex:310–312`) | `Papers.arxiv_2410_01760.theorem_mainResult`, `Papers.arxiv_2410_01760.theorem_mainResult_ratio` | `MainResult.lean` |
| Lemma 6.1 (`Lemma_LeftRightError`, `main.tex:340–345`) | `Papers.arxiv_2410_01760.lemma_leftRightError` | `EvictionGraph.lean` |
| Lemma 6.2 (`Lemma_ErrorGraphForest`, `main.tex:370–373`) | `Papers.arxiv_2410_01760.EvictionGraph.lemma_errorGraphForest` | `EvictionGraph.lean` |
| Lemma 6.3 (`Lemma_EdgeProperties`, `main.tex:383–388`) | `Papers.arxiv_2410_01760.EvictionGraph.lemma_edgeProperties` | `EvictionGraph.lean` |
| Lemma 6.4 (`Lemma_ErrorGraphExistence`, `main.tex:394–399`) | `Papers.arxiv_2410_01760.lemma_errorGraphExistence` | `EvictionGraph.lean` |
| Corollary 6.5 (`Cor_1`, `main.tex:495–500`) | `Papers.arxiv_2410_01760.cor_1` | `EvictionGraph.lean` |
| Lemma 6.6 (`Lemma_ColoredErrorGraphExistence1`, `main.tex:528–540`) | `Papers.arxiv_2410_01760.lemma_coloredErrorGraphExistence1` | `ColoredEvictionGraph.lean` |
| Corollary 6.7 (`Cor_2`, `main.tex:579–584`) | `Papers.arxiv_2410_01760.cor_2` | `BlindOracleBounds.lean` |
| Lemma 6.8 (`Lemma_ColoredErrorGraphExistence`, `main.tex:648–660`) | `Papers.arxiv_2410_01760.lemma_coloredErrorGraphExistence` | `ChainEvictionGraph.lean` |
| Lemma 7.1 (`Lemma_LongChain`, `main.tex:716–721`) | `Papers.arxiv_2410_01760.lemma_longChain` | `MainResult.lean` |
| Lemma 7.2 (`Lemma_RandAlg`, `main.tex:750–756`) | `Papers.arxiv_2410_01760.lemma_randAlg` | `RandAlg.lean` |
| Lemma 7.3 (`Lemma_MainResult`, `main.tex:799–805`) | `Papers.arxiv_2410_01760.lemma_mainResult`, `Papers.arxiv_2410_01760.lemma_mainResult_explicit` | `MainResult.lean` |
| Lemma 7.4 (`Lemma_NotMuchWorse`, `main.tex:873–878`) | `Papers.arxiv_2410_01760.lemma_notMuchWorse`, `Papers.arxiv_2410_01760.lemma_notMuchWorse_det` | `AlternatingOracleBounds.lean` |

## Upstream Library Reuse

This formalization directly reuses the following `Cslib` and `CslibFrontier` interfaces and theorems (in addition to `Mathlib`):

- `Cslib.DataStructure.Online`: `Problem`, `DetStrategy`, `RandStrategy`, `BehavioralStrategy`, `BehavioralStrategy.expectedCost`, `BehavioralStrategy.ofDetStrategy` (`CslibFrontier.DataStructure.Online.*`)
- `Cslib.DataStructure.Paging`: `ValidCache`, `ValidStep`, `stepCost`, `problem`, `lruStrategy`, `lruStrategy_isCompetitive`, `markingStrategy`, `markingStrategy_expectedCost_le` (`CslibFrontier.DataStructure.Paging.*`)
- `Cslib.Probability.PMF`: `uniformOfFintype`, `uniformOfFinset`, `pi`, `pi_apply`, `sum_map_mul`, `tsum_map_mul`, `tsum_bind_mul`, `ext_bool`, `apply_true_add_apply_false`, `pi_sum_ge_one_add_mul` (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.*`)

## Module Structure

- `Papers/arxiv_2410_01760.lean` — top-level umbrella re-exporting all 12 submodules.
- `Papers/arxiv_2410_01760/Defs.lean` — core request/prediction model, `CacheTrace`, Belady's algorithm, `BlindOracle`, and `Cslib.DataStructure.Paging.problem` bridge.
- `Papers/arxiv_2410_01760/EvictionGraph.lean` — triggers, chains, eviction graphs, dynamic bipartite matching, Lemmas 6.1–6.4, Belady optimality, and Corollary 6.5.
- `Papers/arxiv_2410_01760/CombiningDet.lean` — lazy single-page tightening and Theorem 2.1.
- `Papers/arxiv_2410_01760/CombiningStoch.lean` — Hedge optimal-transport switching combiner and Theorem 2.2.
- `Papers/arxiv_2410_01760/RandAlg.lean` — Bernoulli product measures and Lemma 7.2.
- `Papers/arxiv_2410_01760/ColoredEvictionGraph.lean` — Lemma 6.6 (colored eviction graph).
- `Papers/arxiv_2410_01760/BlindOracleBounds.lean` — Corollary 6.7, online `blindOracleStrategy`, and Section 3 LRU / Marking combined bounds.
- `Papers/arxiv_2410_01760/ChainEvictionGraph.lean` — Lemma 6.8 (chain-colored eviction graph).
- `Papers/arxiv_2410_01760/AlternatingOracle.lean` — Algorithms 1 and 2, online expected cost, and rank-tape coupling.
- `Papers/arxiv_2410_01760/AlternatingOracleBounds.lean` — Lemma 7.4 and unconditional `(3 k + 4) · OPT` potential bound.
- `Papers/arxiv_2410_01760/MainResult.lean` — Lemma 7.1, Lemma 7.3, and Theorem 5.1.
- `Papers/arxiv_2410_01760/CombinedAlternating.lean` — online `BehavioralStrategy` for `AlternatingOracle`, Section 3 Marking combined bound, and concrete non-vacuity witnesses (`witness_blindOracle_evictionGraph`, `witness_alternatingOracle_k10`).
