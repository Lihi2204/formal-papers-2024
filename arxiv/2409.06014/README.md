# Robust Max Selection (`arXiv:2409.06014`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Trung Dang and Zhiyi Huang, *"Robust Max Selection"* (`arXiv:2409.06014`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and `CslibFrontier` (`Cslib.DecisionTree`, `Cslib.RandomizedCost`, and `Cslib.Probability.HasBoundedDifferences`).

All main results of the paper — the output-size lower and upper bounds (Lemmas 1–2), the deterministic query lower bound and `DetMaxFind` upper bound (Theorems 3–4, Lemma 5, Theorem 6), the randomized query lower bound (Theorem 7, Lemmas 8–9), Stage 1 of `PruneAndRank` (Lemma 11), and the main randomized upper bound (Theorem 10, together with its small-`k` and `O(n + k polylog k)` specializations) — are formally proved. Two statement discrepancies in the intermediate single-round Stage-2 analysis (Lemmas 12–13) are documented with compiling counterexamples and sharp repairs under `## Formalization Notes`, preserving Theorem 10 unconditionally as stated.

## Source & Attribution

- **Title**: *Robust Max Selection*
- **Author(s)**: Trung Dang, Zhiyi Huang
- **Copyright**: Copyright © 2024 Trung Dang, Zhiyi Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06014 (`arXiv:2409.06014v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2409_06014` and are re-exported by `Papers/arxiv_2409_06014.lean`:

- `Papers/arxiv_2409_06014/Defs.lean`: comparison graphs (`CompGraph`), unordered distinct pairs (`Pair`), valid `k`-corrupted instances (`Instance`), unique uncorrupted maximum (`Instance.max`), deterministic/randomized decision-tree algorithms (`DetAlg`, `RandAlg`), and `Cslib.RandomizedCost` bridge (`robustMaxCost`).
- `Papers/arxiv_2409_06014/SetSize.lean`: Section 2.2 output-size lower bound (`output_size_lower_bound`, Lemma 1) and rank-selection upper bound (`topMinRanks_mem_max`, `rankSelectAlg_correct`, Lemma 2).
- `Papers/arxiv_2409_06014/Deterministic.lean`: Section 3 deterministic query lower bound (`det_query_lower_bound`, Theorem 3), explicit cached decision-tree implementation of Algorithm 1 `DetMaxFind` (`detMaxFindTree`), correctness (`detMaxFindTree_correct`, Lemma 5), exact query count (`detMaxFindTree_depth_eq`, `detMaxFindTree_card_queries_eq`, Theorem 6), and combined upper bound (`exists_det_alg`, Theorem 4).
- `Papers/arxiv_2409_06014/RandomizedLowerBound.lean`: Section 4.1 permuted cyclic hard distribution (`hardInstanceDist`), cyclic automorphism symmetry (`sum_max_mem_eq_sum_inter_critical`), unseen-output bound (`expect_inter_critical_le`, Lemma 8), martingale invariance and queried-critical bound (`expect_unseen_density_eq`, `expect_critical_inter_seen_le`, Lemma 9), and Yao-minimax randomized lower bound (`randomized_query_lower_bound`, Theorem 7).
- `Papers/arxiv_2409_06014/Stage2Sampling.lean`: exact Stage-2 empirical rank sampling distribution (`sampleRank`, `stage2SampleDist`), binomial mass formula (`sampleRank_eq_prob`), independence lemmas, and counterexample to literal Lemma 13 (`pairwiseComparison_literal_counterexample`).
- `Papers/arxiv_2409_06014/Stage2Counterexample.lean`: elementary quadratic KL bounds, binomial Chernoff and Stirling tail bounds, adversarial Stage-2 instance (`advStage2Instance`), and counterexample to literal single-round Lemma 12 (`stage2_literal_counterexample`).
- `Papers/arxiv_2409_06014/PruneAndRankStage1.lean`: adaptive tree-PMF monadic composition (`treeBindPMF`) and Stage 1 of Algorithm 2 (`stage1Alg`, `stage1Alg_depth_le`, `pruneAndRank_stage1_prob`, Lemma 11).
- `Papers/arxiv_2409_06014/PairwiseComparison.lean`: repaired general Hoeffding separation lemma (`pairwiseComparison_high_prob_general`, proved via `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`), direct/coarse/fine corollaries, and reusable rank-sampling substage (`rankSubstageAlg`, `rankSubstageAlg_mem_max`).
- `Papers/arxiv_2409_06014/RandomizedUpperBound.lean`: zero-query subset sampling / padding (`uniformSubsetOrPadAlg`), repaired two-substage Stage 2 (`repairedStage2ToT_prob`, `repairedStage2Alg_prob`, Lemma 12), complete `pruneAndRankAlg`, main randomized upper bound (`main_thm_randomized`, Theorem 10), small-`k` companion (`main_thm_randomized_small_k`), and polylogarithmic specialization (`main_thm_randomized_polylog`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2409_06014.*`) | Notes |
| :--- | :--- | :--- |
| Lemma 1 (`lem:setsizelb`, L208–212) | `output_size_lower_bound`, `output_size_lower_bound_fn` | Exact for all `k < n` |
| Lemma 2 (`lem:setsizeub`, L227–229) | `topMinRanks_mem_max`, `rankSelectAlg_correct` | Arbitrary tie-breaking |
| Theorem 3 (`t:detlb`, L250–253) | `det_query_lower_bound`, `det_query_lower_bound_queries`, `det_lower_bound_formula` | Exact bound `(n - (2k + 1))(k + 1)` |
| Theorem 4 (`t:det`, L273–277) | `exists_det_alg`, `det_upper_bound_formula` | Exact bound `(n - (k + 1))(2k + 1)` |
| Algorithm 1 (`alg:det`, L281–296) | `detMaxFind`, `detMaxFindTree` | Explicit cached `Cslib.DecisionTree` |
| Lemma 5 (`lem:detoutputmax`, L300–303) | `detMaxFindTree_correct`, `detMaxFindTree_outputsSize` | Exact |
| Theorem 6 (`t:detquerynum`, L311–314) | `detMaxFindTree_depth_eq`, `detMaxFindTree_card_queries_eq` | Exact depth & per-instance query count |
| Theorem 7 (`thm:randomized-lb`, L332–334) | `randomized_query_lower_bound`, `not_solves_randomized_lt_quarter` | Uses `Cslib.RandomizedCost` Yao minimax |
| Lemma 8 (`lem:tech-lem-1-randomized`, L344–346) | `expect_inter_critical_le` | Exact |
| Lemma 9 (`lem:tech-lem-2-randomized`, L364–366) | `expect_unseen_density_eq`, `expect_critical_inter_seen_le` | Exact via martingale constancy |
| Theorem 10 (`thm:main-thm-randomized`, L385–387) | `main_thm_randomized`, `main_thm_randomized_small_k`, `main_thm_randomized_polylog` | Explicit constants `C_p = 8`, `C_q = 270` |
| Algorithm 2 (`alg:prune-and-rank`, L393–417) | `stage1Alg`, `repairedStage2Alg`, `pruneAndRankAlg` | Two-substage Stage-2 repair |
| Lemma 11 (`lem:prune-and-rank-stage-1`, L425–428) | `stage1Alg_depth_le`, `pruneAndRank_stage1_prob` | Explicit `≤ 3n` queries, `≥ 1 - 5 k^{-c} log k` |
| Lemma 12 (`lem:prune-and-rank-stage-2`, L443–445) | `stage2_literal_counterexample`, `repairedStage2ToT_prob`, `repairedStage2Alg_prob` | Counterexample + sharp repair (see below) |
| Lemma 13 (`lem:pairwise-comparison-high-prob`, L449–451) | `pairwiseComparison_literal_counterexample`, `pairwiseComparison_high_prob_general` | Counterexample + sharp repair (see below) |

## Formalization Notes

During formalization of `arXiv:2409.06014`, two statement discrepancies were identified in the intermediate Stage-2 lemmas (Lemmas 13 and 12) when using the single-round sample count `q = 3 k^{2c} \log k` on a set `X` of size `|X| \le k^{1+c}`. Both discrepancies are repairable without weakening the paper's main randomized theorem (Theorem 10, `thm:main-thm-randomized`), which is proved unconditionally with its exact `O(n + k^{1+3c} \log k)` query budget and `1 - O(k^{-c} \log k)` success probability.

1. **Pairwise rank-comparison concentration (`lem:pairwise-comparison-high-prob`, `main.tex:449-463`)**:
   In the Hoeffding calculation at `main.tex:459-460`, simplifying `\frac{2(q / k^{2c})^2}{2q}` yields `\frac{q}{k^{4c}}` rather than `\frac{q}{k^{2c}}`, so `q = 3 k^{2c} \log k` gives exponent `3 k^{-2c} \log k` instead of `3 \log k`.
   - **Counterexample**: `Papers.arxiv_2409_06014.pairwiseComparison_literal_counterexample` (paired with `lemma13_counterexample_sample_count`) constructs a valid `Instance 16 4` satisfying all standing (`n = 16 > 2k + 1 = 9`) and local (`|X| = 16 \le 4^{1+1}`, `c = 1`, `r_i - r_j = 8 - 7 = 1 \ge 4^{1-1}`) hypotheses for which, at both `q = \lfloor 3 \cdot 4^2 \log 4 \rfloor = 66` and `q = \lceil 3 \cdot 4^2 \log 4 \rceil = 67`, `\Pr[w_i > w_j] < 1 - 1 / 4^{2+1}`.
   - **Sharp repair**: `Papers.arxiv_2409_06014.pairwiseComparison_high_prob_general` proves the exact Hoeffding bound `\Pr[w_i \le w_j] \le \exp(-q ((r_i - r_j) / (|X| - 1))^2)`. As immediate corollaries, `pairwiseComparison_high_prob_repaired_samples` recovers `\Pr[w_i > w_j] \ge 1 - 1 / k^{2+c}` for `|X| \le k^{1+c}` and `r_i - r_j \ge k^{1-c}` when `q \ge 3 k^{4c} \log k`, while `pairwiseComparison_coarse` (gap `r_i - r_j \ge k` on `|X| \le k^{1+c}`, `q \ge 4 k^{2c} \log k`) and `pairwiseComparison_fine` (gap `r_i - r_j \ge k^{1-c}` on `|X| \le 4k`, `q \ge 64 k^{2c} \log k`) each achieve `\Pr[w_i \le w_j] \le 1 / k^4`.

2. **Single-round Stage-2 retention bound (`lem:prune-and-rank-stage-2`, `main.tex:443-445, 467-471`)**:
   In single-round Stage 2 on `|X| = k^{1+c}` with `q = 3 k^{2c} \log k`, when `r_m = k` (note also that `r_m \le k` rather than `k - 1` when all `k` corrupted elements claim to beat `x_m`), the standard deviation of `w_m` scales as `\Theta(\sqrt{k^c \log k})`, which masks rank shifts of size `M = \Theta(k^{1 - c/2} / \sqrt{\log k}) \gg k^{1-c}` across `2k + M` competing elements.
   - **Counterexample**: `Papers.arxiv_2409_06014.stage2_literal_counterexample` (using `advStage2Instance` and `lemma12_counterexample_sample_count`) exhibits a valid instance at `k = 2^{28}`, `c = 1/2`, `N = 2^{42} = k^{1+c}` (`N > 2k + 1`) where, for both `q = \lfloor 3 k^{2c} \log k \rfloor` and `q = \lceil 3 k^{2c} \log k \rceil`, at least `2k + \lfloor k^{1-c} \rfloor` other elements have strictly smaller empirical rank `w_v < w_m` with probability strictly exceeding `1 / k`. Thus under every tie-breaking rule, the top `2k + \lfloor k^{1-c} \rfloor` set `T` omits `x_m` with probability strictly greater than `1 / k`.
   - **Sharp repair**: Replacing single-round Stage 2 with a two-substage refinement (`repairedStage2ToT`, `repairedStage2Alg`) — coarse rank-pruning from `|X| \le k^{1+c}` to `|X''| \le 3k + 1 \le 4k` with `q_a = \lceil 4 k^{2c} \log k \rceil`, followed by fine rank-pruning from `|X''| \le 4k` to `|T| \le 2k + \lfloor k^{1-c} \rfloor + 1` with `q_b = \lceil 64 k^{2c} \log k \rceil` — stays strictly within the paper's `O(k^{1+3c} \log k)` Stage-2 query budget (`repairedStage2Alg_depth_le`) and proves both `\Pr[x_m \in T] \ge 1 - 1 / k` (`repairedStage2ToT_prob`) and `\Pr[x_m \in S] \ge 1 - \frac{3}{2} k^{-c}` (`repairedStage2Alg_prob`), establishing Theorem 10 (`main_thm_randomized`) unconditionally.
