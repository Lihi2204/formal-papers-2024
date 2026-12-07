# Amortized Analysis of Leftist Heaps (`arXiv:2411.11051`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Berry Schoenmakers, *Amortized Analysis of Leftist Heaps* (`arXiv:2411.11051v1`, full version extended with Appendix B). All theorems, lemmas, and equations of the paper — including the cited golden-tree and Kaldewaij–Schoenmakers lemmas — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`'s canonical `BinaryTree`, `WithTop`, `Real.goldenRatio`, `Real.logb`, and `Nat.fib` types.

## Source & Attribution

- **Title**: *Amortized Analysis of Leftist Heaps*
- **Author(s)**: Berry Schoenmakers
- **Copyright**: Copyright © 2024 Berry Schoenmakers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11051 (`arXiv:2411.11051v1`); DOI: https://doi.org/10.1007/978-3-031-75783-9_3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) for the Lean 4 formalization files and documentation.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_11051.lean` | Top-level entry point re-exporting all submodules. |
| `Papers/arxiv_2411_11051/Defs.lean` | Section 2 heap operations (Figure 1), invariants, comparison cost `T`, Eq. (1), worst-case bounds, composition rules, and Section 3 simple amortized bounds. |
| `Papers/arxiv_2411_11051/WeightBiased.lean` | Section 4 bases `α`, `β`, Kaldewaij–Schoenmakers inequality, Eqs. (2)–(3), **Theorem 1**, convex combination trade-off, and Section 7 Sleator–Tarjan potential remark. |
| `Papers/arxiv_2411_11051/RankBiased.lean` | Section 5 **Lemma 1**, minor-rank potential bounds, counterexample family `W_k` / `V_k`, skewed tree view, and Appendix B **Equation (4)**. |
| `Papers/arxiv_2411_11051/Reachability.lean` | Appendix A **Lemma 2**, **Theorem 3**, and analogous reachability for weight-biased and skew heaps. |
| `Papers/arxiv_2411_11051/GoldenTrees.lean` | Section 6 Hofstadter's G-sequence `L(n)` / `R(n)`, golden trees `G_n`, Fibonacci-tree correspondence, self-recreating unlabeled meld, and exact Fibonacci rank lower bounds (`c = 3 / 2 < 2`). |
| `Papers/arxiv_2411_11051/LowerBound.lean` | Section 6 strict heaps, inverse melding `unmeld`, strategy agreement on golden heaps `H_n`, operational semantics, **Theorem 2**, and non-vacuity witnesses. |

## Correspondence with Source Paper (`main.tex`, `arXiv:2411.11051v1`)

All declarations live inside `namespace Papers.arxiv_2411_11051`.

| Paper reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Fig. 1 (Section 2, L303–338) | `Strategy`, `rank`, `empty`, `isEmpty`, `single`, `heapMin`, `bal`, `meld`, `delmin`, `insert`, `IsHeap`, `IsWeightBiased`, `IsRankBiased`, `isHeap_meld`, `isWeightBiased_meld`, `isRankBiased_meld` |
| Cost `T` (Section 2, L354–357) | `meldCost`, `delminCost`, `meldCost_eq_rank_add_rank`, `delminCost_node` |
| Eq. (1) (Section 2, L359–361) | `rank_le_logb_two_of_isRankBiased`, `rank_le_logb_two_of_isWeightBiased` |
| Worst-case bounds (Section 2, L364–367) | `meldCost_le_two_mul_logb_two_of_isRankBiased`, `meldCost_le_two_mul_logb_two_of_isWeightBiased`, `delminCost_le_two_mul_logb_two_of_isRankBiased`, `delminCost_le_two_mul_logb_two_of_isWeightBiased` |
| Amortized composition (Section 2, L374–383) | `amortizedUnary`, `amortizedUnary_comp` |
| Section 3 simple bounds (L385–401) | `amortizedMeld_rank_le_logb_two_rankBiased`, `amortizedDelmin_rank_le_two_mul_logb_two_rankBiased`, `amortizedMeld_rank_le_logb_two_weightBiased`, `amortizedDelmin_rank_le_two_mul_logb_two_weightBiased`, `amortizedMeld_le_logb_two_of_rank_le_le_logb_rankBiased`, `amortizedDelmin_le_two_mul_logb_two_of_rank_le_le_logb_rankBiased`, `amortizedMeld_le_logb_two_of_rank_le_le_logb_weightBiased`, `amortizedDelmin_le_two_mul_logb_two_of_rank_le_le_logb_weightBiased` |
| Eq. (2) (Section 4, L420–423) | `wbPairPot_swap_le`, `wbPairPot_nonneg`, `wbPairPot_le_one` |
| KS inequality (Section 4, L451–452) | `ks_log_ineq` |
| Eq. (3) (Section 4, L427–456) | `amortizedMeld_wbPotential_le_ind`, `logb_alpha_goldenRatio_add_two_logb_beta`, `amortizedMeld_wbPotential_le_logb_goldenRatio`, `amortizedDelmin_wbPotential_le_logb_goldenRatio` |
| **Theorem 1** (Section 4, L458–461) | `theorem_weightBiased_amortized_bounds` (via `wbZeroPotential`) |
| Convex trade-off (Section 4, L466–471) | `convexPotential`, `amortizedMeld_convexPotential_le`, `amortizedDelmin_convexPotential_le` |
| `B_k^a`, `T_k`, `U_k`, `W_k`, `V_k` (Section 5, L485–505) | `perfectTree`, `treeT`, `treeU`, `treeW`, `treeV`, `isRankBiasedHeap_treeW`, `rank_treeV`, `delminCost_treeW`, `amortizedDelmin_rank_treeW`, `not_isWeightBiased_treeV` |
| **Lemma 1** (Section 5, L513–523) | `lemma_rankMeld`, `amortizedMeld_minorRank_le_logb_two_add_one`, `amortizedDelmin_minorRank_le_two_mul_logb_two`, `amortizedDelmin_minorRank_treeW` |
| **Eq. (4)** (Section 5, L532–538; Appendix B, L834–882) | `toSkewed`, `ofSkewed`, `unclippedPotential`, `unclippedPotential_treeV_sub_treeW` |
| Golden trees `G_n` & `L, R` (Section 6, L564–594) | `hofstadterL`, `hofstadterR`, `hofstadterL_eq_floor`, `hofstadterR_eq_floor`, `hofstadterR_le_hofstadterL`, `hofstadterR_mono`, `tendsto_hofstadterL_div_hofstadterR`, `goldenTree`, `goldenTree_fib`, `isWeightBiased_goldenTree`, `isRankBiased_goldenTree`, `umeld`, `umeld_goldenTree`, `rank_goldenTree_eq_iff`, `rank_goldenTree_L_add_R_eq_iff`, `meld_unmeld_eq` |
| **Theorem 2** (Section 6, L612–616) | `HeapOp`, `execStep`, `TraceValid`, `ReachesWeight`, `lowerBoundSeq`, `theorem_lowerBound_leftist_heaps` |
| Section 7 ST86 remark (L630–631) | `stPotential`, `stPotential_eq_zero_of_isWeightBiased` |
| **Lemma 2** (Appendix A, L797–810) | `lemma_exists_meld_nil_rankBiased` |
| **Theorem 3** (Appendix A, L812–831) | `Reachable`, `theorem_reachable_rankBiased`, `theorem_reachable_weightBiased`, `theorem_reachable_skew` |

Open research questions explicitly left open by the paper — namely closing the gap between `log_φ |x|` and `2 log_2 |x|` for `delmin` on rank-biased leftist heaps (Sections 5 and 7) and analyzing randomized leftist heaps (Section 7) — are not claimed as theorems in the source paper.

## Formalization Notes

1. **Singleton potential in Section 4 (`main.tex:411–417` vs. Theorem 1, `main.tex:458–461`, `arXiv:2411.11051v1`)**:
   For the potential `Φ` displayed in Section 4 (`wbPotential`), a singleton heap `⟨a⟩ = ⟨⟨⟩, a, ⟨⟩⟩` has `Φ(⟨a⟩) = φ(⟨⟩, ⟨⟩) = 1 - log_β 2 > 0` (`wbPotential_single`, `wbPotential_single_pos`), so `A_Φ[single](a) = 1 - log_β 2` rather than `0`. Modifying `φ` only on the empty pair `(⟨⟩, ⟨⟩)` to `φ'(⟨⟩, ⟨⟩) = 0` (`wbZeroPairPot`, `wbZeroPotential`) yields a nonnegative potential `Φ'` satisfying `Φ'(empty) = Φ'(single a) = 0` and preserving the bounds `A_{Φ'}[meld](x, y) ≤ log_φ(|x| + |y|)` and `A_{Φ'}[delmin](x) ≤ log_φ |x|` (using AM-GM and `β < 8 = 2^3`). Thus Theorem 1 (`theorem_weightBiased_amortized_bounds`) holds verbatim, and Eq. (3) and the convex-combination bounds are proved for `wbPotential`.

2. **Weight-biasedness of `W_k` (Section 5, `main.tex:494–495`, `arXiv:2411.11051v1`)**:
   The parenthetical remark in Section 5 states that `|T_k| = 2^(k+1) - 4` and `|U_k| = 2^(k+1) - 2`, "(hence `W_k` is also weight-biased)." Since `W_k = ⟨T_k, 0, U_k⟩` has left subtree weight `#T_k = 2^(k+1) - 5 < 2^(k+1) - 3 = #U_k`, `W_k` is rank-biased (`isRankBiasedHeap_treeW`) but not weight-biased for any `k ≥ 2` (`not_isWeightBiased_treeW`). Both `T_k` and `U_k`, as well as the root-swapped heap `⟨U_k, 0, T_k⟩`, are weight-biased (`isWeightBiased_treeT`, `isWeightBiased_treeU`, `isWeightBiased_treeW_swapped`). Nothing downstream uses weight-biasedness of `W_k`. Similarly, in the remark at `main.tex:529`, `V_2 = delmin W_2` is weight-biased (`isWeightBiased_treeV_two`), whereas `V_k` fails weight-biasedness for every `k ≥ 3` (`not_isWeightBiased_treeV`).

3. **Empty right-subtree subcase in Appendix A (Theorem 3, `main.tex:827`, `arXiv:2411.11051v1`)**:
   In the induction proof of Theorem 3, the branch `†t > †u` recurses on `⟨t, a, ⟨⟩⟩`, which coincides with `x` when `u = ⟨⟩`. The theorem statement itself holds verbatim: when `u = ⟨⟩` and `t ≠ ⟨⟩`, taking a rank-biased heap `y` with `⟨⟩ ⋈ y = t` via Lemma 2 yields `single a ⋈ y = bal ⟨⟨⟩, a, t⟩ = ⟨t, a, ⟨⟩⟩ = x` with strictly smaller recursive weight (`theorem_reachable_rankBiased`).
