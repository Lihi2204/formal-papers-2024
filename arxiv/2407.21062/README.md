# Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models (`arXiv:2407.21062`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the theoretical results on Quadratic Unconstrained Binary Optimization (QUBO), closed-form `r`-flip evaluation, and local-optimality pruning criteria from Bahram Alidaee, Haibo Wang, Lutfu S. Sua, and Wade W. Liu (`arXiv:2407.21062`).

## Source & Attribution

- **Title**: *Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models*
- **Author(s)**: Bahram Alidaee, Haibo Wang, Lutfu S. Sua, Wade W. Liu
- **Copyright**: Copyright © 2024 Bahram Alidaee, Haibo Wang, Lutfu S. Sua, Wade W. Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21062 (`arXiv:2407.21062v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers **100% of the theoretical mathematical definitions, closed-form formulas, lemmas, propositions, theorems, and corollaries** present in the source paper (`paper.tex`, Sections 1–3), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_21062`.

Sections 4 and 5 of the preprint consist of C++ computational experiments comparing heuristic algorithms against Palubeckis's MST2 solver (Tables 1–9 and Friedman/Nemenyi/Wilcoxon statistical tests) and concluding discussion; these empirical benchmark sections contain no mathematical theorems. Two external appendix items mentioned in the text (Appendix 1's "Proposition 2" referenced in Section 3 and Appendix 2's SVM-to-QUBO demonstration referenced in Section 1) are not included in the `paper.tex` source file.

## Module Structure

- `Papers/arxiv_2407_21062.lean`: root re-export module for `Papers.arxiv_2407_21062`.
- `Papers/arxiv_2407_21062/Defs.lean`: binary encoding (`bitVal`, `bitVec`), QUBO objective (`quboObj`, Eq. 1) and matrix quadratic-form identities (`quboObj_eq_halfOffDiag_quadForm`, `quboObj_eq_upperTriangular_quadForm`), 1-flip and `r`-flip operators (`flipOne`, `flipSet`, `flipDelta`), discrete derivatives (`quboDeriv`, Eq. 3), reduced derivatives (`pairReducedDeriv`, `setReducedDeriv`, Eq. 9), local/global optimality predicates (`IsOneFlipLocalOpt`, `IsRFlipLocalOpt`, `IsGlobalOpt`, `IsImprovingRFlip`), coefficient bound `φ` (`maxAbsCoeff`) and threshold `M = φ * C(r, 2)` (`rFlipThreshold`), and candidate sets `D(n)` (`strategy1Set`) and `D(1)` (`strategy2Set`).
- `Papers/arxiv_2407_21062/ClosedFormFlips.lean`: Section 2 closed-form formulas — Fact 1 / Eq. (4), Eq. (5) characterizations, Eq. (6) 1-flip derivative updates, Eq. (7) `r`-flip objective change, Eq. (8) `r`-flip derivative updates, and Eqs. (9)–(10) reduced-derivative formulations.
- `Papers/arxiv_2407_21062/LocalOptimality.lean`: Section 3 results — Lemma 1 (Eq. 11), Lemma 2 (Eq. 12), Theorem 1 (Eqs. 13 and 15), Proposition 1 (Eqs. 16–17), `r`-flip and global optimality corollaries, Example 1, Strategy 1 / Lemma 3 (Eqs. 18–21) with sorted-prefix pruning optimality, and Strategy 2 / Corollary 1 (Eq. 22) with cardinality pruning optimality.
- `Papers/arxiv_2407_21062/Witnesses.lean`: unconditional non-degenerate joint-hypothesis witnesses and compiling counterexamples supporting the notes below.

## Source-to-Lean Correspondence

| Source item (`paper.tex`) | Lean declaration (`Papers.arxiv_2407_21062.*`) |
| :--- | :--- |
| Eq. (1), QUBO objective (Section 1) | `quboObj`, `quboObj_eq_sum_orderedPairs`, `quboObj_eq_halfOffDiag_quadForm`, `quboObj_eq_upperTriangular_quadForm` |
| Eq. (3), discrete derivative (Section 2) | `quboDeriv`, `quboDeriv_eq_sum_erase` |
| Fact 1 / Eq. (4), 1-flip `Δf` (Section 2) | `fact1_oneFlip_change`, `fact1_oneFlip_change_one_sub_two`, `flipDelta_eq_one_sub_two_mul` |
| Eq. (5), 1-flip local optimality (Sections 2–3) | `IsOneFlipLocalOpt`, `eq5_isOneFlipLocalOpt_iff_cases`, `eq5_isOneFlipLocalOpt_iff_imp` |
| Eq. (6), 1-flip derivative update (Section 2) | `eq6_oneFlip_deriv_update_lt`, `eq6_oneFlip_deriv_update_gt`, `eq6_oneFlip_deriv_update_self` |
| Eq. (7), `r`-flip `Δf` (Section 2) | `eq7_rFlip_change` |
| Eq. (8), `r`-flip derivative update (Section 2) | `eq8_rFlip_deriv_update_not_mem`, `eq8_rFlip_deriv_update` |
| Eqs. (9)–(10), reduced-derivative `Δf` (Section 2) | `pairReducedDeriv`, `setReducedDeriv`, `eq10_twoFlip_change_alt`, `eq10_rFlip_change_alt` |
| Sec. 3 params `φ`, `M = φ C(r, 2)` (Section 3) | `maxAbsCoeff`, `rFlipThreshold`, `exists_abs_entry_eq_maxAbsCoeff` |
| Lemma 1 / Eq. (11) (Section 3) | `lemma1_oneFlip_deriv_nonpos`, `neg_flipDelta_mul_deriv_eq_abs` |
| Lemma 2 / Eq. (12) (Section 3) | `lemma2_rFlip_quadTerm_le_threshold` |
| Theorem 1 / Eqs. (13), (15) (Section 3) | `theorem1_improving_rFlip_iff`, `theorem1_nondecreasing_rFlip_iff` |
| Proposition 1 / Eqs. (16)–(17) (Section 3) | `proposition1_improving_rFlip_sum_abs_lt` |
| Corollaries of Theorem 1 & Prop. 1 (Section 3) | `isRFlipLocalOpt_of_forall_not_theorem1`, `isRFlipLocalOpt_of_forall_not_proposition1`, `isGlobalOpt_of_forall_not_theorem1`, `isGlobalOpt_of_forall_not_proposition1` |
| Example 1 (Section 3) | `example1_fourFlip_all_nonempty_subsets`, `sum_abs_deriv_subset_lt_of_improving_rFlip` |
| Strategy 1, Eqs. (18)–(21) & Lemma 3 (Section 3) | `derivSortPerm`, `monotone_abs_deriv_comp_derivSortPerm`, `prefixCandidateSet`, `strategy1Cutoff`, `strategy1Set`, `lemma3_subset_strategy1Set_lt_threshold`, `lemma3_subset_strategy1Set_lt_threshold_of_cutoff_pos`, `eq21_prefix_candidate_lt_threshold`, `prefixAbsDerivSum_le_sum_of_monotone`, `isRFlipLocalOpt_of_strategy1Cutoff_lt` |
| Strategy 2, Eq. (22) & Corollary 1 (Section 3) | `strategy2Set`, `corollary1_improving_rFlip_mem_abs_lt`, `corollary1_improving_rFlip_subset_strategy2Set`, `isRFlipLocalOpt_of_card_strategy2Set_lt`, `strategy1Set_subset_strategy2Set` |

## Formalization Notes

1. **Theorem 1 / Equation (13) vs. Equation (15) (Section 3, `arXiv:2407.21062`)**: The displayed condition in Equation (13) writes a non-strict inequality `∑_{i ∈ S} |E(x_i)| ≤ ∑_{i,j ∈ S, i < j} (x'_i - x_i)(x'_j - x_j) q_{i,j}`, whereas the proof (Section 3, Equation 15) and Proposition 1 (Section 3, Equation 16) establish and apply the strict inequality `<` for strictly improving moves (`Δf > 0`). When equality holds, `Δf = 0` and the move does not strictly improve the objective; this boundary case is witnessed on a 2-variable symmetric QUBO in `Papers.arxiv_2407_21062.eq13_nonstrict_not_strictly_improving`. Both equivalences are formalized: `theorem1_improving_rFlip_iff` (strict `<` characterizes `Δf > 0`) and `theorem1_nondecreasing_rFlip_iff` (non-strict `≤` characterizes `Δf ≥ 0`).
2. **Example 1 subset thresholds (Section 3, `arXiv:2407.21062`)**: For a 1-flip local optimum `x` and an improving 4-flip `S`, Proposition 1 implies `∑_{i ∈ S} |E(x_i)| < M_4 = 6 φ`, and by nonnegativity of `|E(x_i)|` all 15 nonempty subsets `T ⊆ S` satisfy `∑_{i ∈ T} |E(x_i)| < M_4` (`example1_fourFlip_all_nonempty_subsets`). The parenthetical gloss in Example 1 (Section 3) suggesting per-subset thresholds `M_{|T|} = φ C(|T|, 2)` does not hold in general (for `|T| = 1`, `M_1 = 0`, and `Papers.arxiv_2407_21062.example1_perSubset_threshold_counterexample` constructs a 4-variable symmetric QUBO whose improving 4-flip fails `∑_{i ∈ T} |E(x_i)| < M_{|T|}` on every proper nonempty subset `T ⊂ S`).
3. **Equations (9)–(10) convention (Section 2, `arXiv:2407.21062`)**: Equation (9) writes `E'(x_i) = E(x_i) - q_i - q_{i,j} x_j` for a pair `i < j`, while Equation (10) sums over `j ∈ S, j ≤ i` using the matrix convention `q_{i,i} = q_i` (so the `j = i` term `(1 - 2 x_i) q_{i,i}` cancels the subtracted `q_i`). We formalize both the literal 2-flip identity using `pairReducedDeriv` (`eq10_twoFlip_change_alt`) and the general-`S` identity using `setReducedDeriv Q x S i = E(x_i) - q_i - ∑_{j ∈ S \ {i}} q_{i,j} x_j` (`eq10_rFlip_change_alt`).
4. **Strategy 1 threshold positivity (Section 3, `arXiv:2407.21062`)**: Equation (19) defines `K` as the largest `k ∈ {1, …, n}` with `∑_{i=1}^k |E(x_{π(i)})| < M`, which requires `0 < M` (in particular, `K > 0`). Lemma 3 is proved under both `0 < rFlipThreshold Q r` (`lemma3_subset_strategy1Set_lt_threshold`) and `0 < strategy1Cutoff Q x π r` (`lemma3_subset_strategy1Set_lt_threshold_of_cutoff_pos`). In addition, `Papers.arxiv_2407_21062.improving_rFlip_not_subset_strategy1Set` illustrates the remark following Lemma 3 (Section 3) by exhibiting an improving 2-flip outside Strategy 1's prefix set `D(n)` that necessarily lies inside Strategy 2's set `D(1)`.
