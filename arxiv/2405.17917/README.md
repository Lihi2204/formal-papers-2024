# Cascaded Group Testing (`arXiv:2405.17917v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cascaded Group Testing* by Waqar Mirza, Nikhil Karamchandani, and Niranjan Balachandran (`arXiv:2405.17917v2`).

## Source & Attribution

- **Title**: *Cascaded Group Testing*
- **Author(s)**: Waqar Mirza, Nikhil Karamchandani, Niranjan Balachandran
- **Copyright**: Copyright © 2024 Waqar Mirza, Nikhil Karamchandani, Niranjan Balachandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17917 (`arXiv:2405.17917v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries in `arXiv:2405.17917v2` are formalized inside `namespace Papers.arxiv_2405_17917` and proved unconditionally under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2405_17917.lean`](Papers/arxiv_2405_17917/): Root umbrella module re-exporting all six formalization modules.
- [`Papers/arxiv_2405_17917/Basic.lean`](Papers/arxiv_2405_17917/Basic.lean): Cascaded tests (`CascadedTest`), precedence order (`CascadedTest.Precedes`), test outcomes (`CascadedTest.outcome`), non-adaptive designs (`TestingDesign`), feasibility (`TestingDesign.IsFeasible`), first-position counts (`TestingDesign.firstCount`), disjoint-fibers bound (`sum_firstCount_le`), and Example 2.1 (`example_2_1`).
- [`Papers/arxiv_2405_17917/Adaptive.lean`](Papers/arxiv_2405_17917/Adaptive.lean): Deterministic adaptive strategies (`AdaptiveStrategy`), greedy adaptive recovery (`adaptiveRecoverStrategy`), achievability in at most $K$ tests (`adaptive_upper_bound`), and the matching lower bound (`adaptive_lower_bound`).
- [`Papers/arxiv_2405_17917/Characterization.lean`](Papers/arxiv_2405_17917/Characterization.lean): Necessary and sufficient feasibility characterization (`TestingDesign.isFeasible_iff_forall_card_eq`, Theorem 1 / Appendix A), non-adaptive reconstruction algorithm (`TestingDesign.reconstruct_response_eq`, Claim 1), optimal test count $T(N, K)$ (`optimalTests`, Definition 1), systematic form (`TestingDesign.IsSystematic`, Definition 2), head-erasure reduction (`TestingDesign.isFeasible_erase_head`, Lemma 1; `TestingDesign.exists_isSystematic_isFeasible`, Theorem 2 / Appendix B), Example 5.1 (`example_5_1`), and Corollary 1 (`optimalTests_eq_min_systematic`).
- [`Papers/arxiv_2405_17917/LowerBounds.lean`](Papers/arxiv_2405_17917/LowerBounds.lean): Feasibility characterization for systematic designs (`TestingDesign.isFeasible_iff_firstCount_ge_of_isSystematic`, Theorem 3 / Appendix C), parametric lower bound (`optimalTests_ge_mul_of_add_eq`, Theorem 4), $\Omega(K^2)$ lower bound (`optimalTests_ge_half_mul_half`, Corollary 2), and the Erdős–Szekeres $\lfloor \log_2 \log_2 (N - 1) \rfloor$ lower bound for $K \ge 3$ (`optimalTests_gt_floor_log2_log2`, Claim 2).
- [`Papers/arxiv_2405_17917/RandomUpperBound.lean`](Papers/arxiv_2405_17917/RandomUpperBound.lean): Probabilistic / uniform-permutation existence upper bound $T(N, K) \le \lfloor \log_{K/(K-1)}(K \binom{N}{K}) \rfloor + 1 \le \lceil K \log(K \binom{N}{K}) \rceil$ for $2 \le K \le N$ (`optimalTests_le_floor_logb_add_one` and `floor_logb_add_one_le_ceil_mul_log`, Claim 5 / Appendix D).
- [`Papers/arxiv_2405_17917/Constructions.lean`](Papers/arxiv_2405_17917/Constructions.lean): Exact optimal designs for $K = 1, 2$ (`optimalTests_eq_one`, `optimalTests_eq_two`), Kronecker composition of permutations (`kroneckerPerm`), Procedure $\mathcal{A}$ (`procA3`), Example 6.1 (`example_6_1`), Equation (6) (`optimalTests_sq_three_le`), Generalized Procedure $\mathcal{A}$ (`genProcA`, `isFeasible_genProcA`, Claim 3 / Appendix E), Equation (7) (`optimalTests_sq_le`), and the asymptotic bound $T(N, K) = O((\log \log N)^{2^{K-2}-1})$ for fixed $K \ge 3$ (`optimalTests_isBigO_logLog`, Claim 4 / Appendix F).
