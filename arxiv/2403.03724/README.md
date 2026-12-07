# In the Search of Optimal Tree Networks: Hardness and Heuristics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, NP-completeness proof, and structural
heuristic properties from Maxim Buzdalov, Pavel Martynov, Sergey Pankratov, Vitaly Aksenov, and
Stefan Schmid, *"In the Search of Optimal Tree Networks: Hardness and Heuristics"*
(`arXiv:2403.03724`).

All formalizable mathematical results in Sections 2–4 of `arXiv:2403.03724`—including the
unconditional NP-completeness of Optimal Linear Arrangement (`OLA`) via a polynomial-time
reduction from `SimpleMaxCut` and Theorem 1 (NP-completeness of the Optimal Binary Tree Problem,
`OBT`)—are proved unconditionally under standard Lean axioms, with zero `sorry`s and no external
axioms. Section 5 of the paper reports empirical runtime and solution-quality benchmarks and is
outside the scope of theorem proving.

## Source & Attribution

- **Title**: *In the Search of Optimal Tree Networks: Hardness and Heuristics*
- **Author(s)**: Maxim Buzdalov, Pavel Martynov, Sergey Pankratov, Vitaly Aksenov, Stefan Schmid
- **Copyright**: Copyright © 2024 Maxim Buzdalov, Pavel Martynov, Sergey Pankratov, Vitaly Aksenov, Stefan Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03724 (`arXiv:2403.03724v1`); arXiv:2403.03724
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2403_03724` and are re-exported by
[`Papers/arxiv_2403_03724.lean`](Papers/arxiv_2403_03724/):

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2403_03724.Defs` | Binary tree topologies (`IsBinaryTree`, `IsRootedBinaryTreeAt`), Eq. (1) network cost (`networkCost`), Problem 1 (`OBTInstance`, `encOBT`, `OBT`, `obtCost`), and Problem 2 (`OLAInstance`, `encOLA`, `OLA`, `olaCost`). |
| `Papers.arxiv_2403_03724.TreeDistance` | Tree path-uniqueness, edge deletion, edge replacement, spine projection (`exists_spine_projection`, `dist_of_adj_spine`), degree-`≤ 2` count bound (`card_degree_le_two`), and edge-cut distance identity (`dist_eq_ncard_separating_edges`). |
| `Papers.arxiv_2403_03724.NP` | Polynomial-time verifiers proving `OLA_mem_NP` (`OLA ∈ NP encOLA`) and `OBT_mem_NP` (`OBT ∈ NP encOBT`). |
| `Papers.arxiv_2403_03724.OLAHardness` | Polynomial-time reduction from `Cslib.Complexity.SimpleMaxCut` to `OLA` (Garey–Johnson–Stockmeyer 1976), proving `OLA_npHard` and `OLA_npComplete`. |
| `Papers.arxiv_2403_03724.Reduction` | Polynomial-time reduction `olaToOBT` from `OLA` to `OBT` proving Theorem 1 (`OBT_npComplete`), Figure 1 and NO-instance witnesses (`fig1_nonvacuity_witness`, `obt_no_instance_witness`), and the `|H| = n + 3` source-note counterexample (`literalReduction_not_mem_OBT`, `counterexample_literal_n_add_three`). |
| `Papers.arxiv_2403_03724.Heuristics` | Mathematical properties of the Section 4 heuristics: edge-cut cost decomposition (`obtCost_eq_sum_edgeCuts`), BST reversal symmetry (`bst_reversal_symmetry`), lexicographical suffix-length count and `< n! · e` amortized bound (`card_hasChangedSuffixLen`, `sum_lex_suffix_lengths_eq`, `sum_lex_suffix_lengths_lt_exp`, `counterexample_lex_perm_typo`), MST connection invariance (`mst_component_connection_invariance`), Edge Switch (`isBinaryTree_edgeSwitch`, `edgeSwitch_dist_cases`, `edgeSwitch_networkCost_diff`), Edge Replace and Optimal Replace (`isBinaryTree_edgeReplace`, `edgeReplace_networkCost_decomp`, `optimalReplace_step_delta`), and Subtree Swap (`isBinaryTree_subtreeSwap`). |

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2403_03724.*`) |
| :--- | :--- |
| Section 2, Eq. (1) (`main.tex:293`) & Problem 1 (`main.tex:313–323`) | `IsBinaryTree`, `isBinaryTree_iff_exists_root`, `networkCost`, `obtCost`, `networkCost_eq_two_mul_obtCost`, `OBTInstance`, `encOBT`, `OBT` |
| Section 3, Problem 2 (`main.tex:338–350`) | `olaCost`, `OLAInstance`, `encOLA`, `OLA`, `OLA_mem_NP`, `OLA_npHard`, `OLA_npComplete` |
| Section 3, Theorem 1 (`main.tex:393–516`) | `olaToOBT`, `olaToOBT_mem_iff`, `computableInPolyTime_olaToOBT`, `polyTimeReducible_OLA_OBT`, `OBT_mem_NP`, `OBT_npHard`, `OBT_npComplete` |
| Section 3, Figure 1 (`main.tex:371–383`) | `fig1OLA`, `fig1_nonvacuity_witness`, `obt_no_instance_witness` |
| Section 4.3.1, BST reversal symmetry (`main.tex:558–578`) | `obtCost_eq_sum_edgeCuts`, `IsBSTCompatible`, `bst_reversal_symmetry` |
| Section 4.3.2, Lexicographical suffix-length bound (`main.tex:569–574`) | `HasChangedSuffixLen`, `card_hasChangedSuffixLen`, `sum_lex_suffix_lengths_eq`, `sum_lex_suffix_lengths_lt_exp` |
| Section 4.3.3, MST component-connection invariance (`main.tex:587`) | `mst_component_connection_invariance` |
| Section 4.4.1, Edge Switch (`main.tex:595–633`) | `edgeSwitch`, `isBinaryTree_edgeSwitch`, `edgeSwitch_dist_cases`, `edgeSwitch_networkCost_diff` |
| Section 4.4.2–4.4.3, Edge Replace & Optimal Replace (`main.tex:639–770`) | `card_degree_le_two`, `edgeReplace`, `isBinaryTree_edgeReplace`, `edgeReplace_networkCost_decomp`, `optimalReplace_step_delta` |
| Section 4.4.4, Subtree Swap (`main.tex:819`) | `subtreeSwap`, `isBinaryTree_subtreeSwap` |

## Formalization Notes

During formalization of `arXiv:2403.03724`, two localized typographical discrepancies in the
compiled LaTeX source were identified and repaired, and both literal statements are documented
by compiling counterexample theorems under standard Lean axioms:

1. **Spine vertex count in the Section 3 reduction (`main.tex:411, 421, 423`, `arXiv:2403.03724`)**:
   The prose introduces the auxiliary spine set as `H = {h_1, …, h_{n+3}}` (`|H| = n + 3`, giving
   `2n + 3` total vertices and `n + 2` edges in `L`) and defines `I = V × {h_2, h_{n+2}}`.
   However, Equation (3) (`C = (n + 1) d_2 + n(n + 1) d_1 + X + 2m`), Figure 1(b) (where `n = 5`,
   `H = {f, …, l}` has `7 = n + 2` vertices, `d_1 = 18`, `d_2 = 558`, and `C = 3905`), and the
   entire proof (`main.tex:447–513`, e.g., `|L| = n + 1` and `x_i = D_B(v_i, h_2) + D_B(v_i, h_{n+1}) ≥ n + 1`)
   all use `|H| = n + 2` (`2n + 2` vertices) and `I = V × {h_2, h_{n+1}}`. Under the literal
   `|H| = n + 3` sizing with Equation (3)'s bound `C`, the `n + 2` spine edges alone force cost at
   least `(n + 2) d_2 = C + 1 > C`, so every reduced instance is unsatisfiable. This is formalized
   in `Papers.arxiv_2403_03724.literalReduction_not_mem_OBT` and the concrete counterexample
   `Papers.arxiv_2403_03724.counterexample_literal_n_add_three` on `K_2`. The repaired
   construction `olaToOBT` uses `|H| = n + 2` (`2n + 2` vertices) and adds the two `I`-edge
   weights (`d_1` for `h_2` plus `d_1` for `h_{n+1}`, handling `n = 1` uniformly where
   `h_2 = h_{n+1}`), reproducing Figure 1(b) exactly (`fig1_nonvacuity_witness`) and completing
   Theorem 1 (`olaToOBT_mem_iff`, `OBT_npComplete`).

2. **Factorial factor in the Section 4.3.2 lexicographical suffix-length count (`main.tex:570, 572`, `arXiv:2403.03724`)**:
   The prose writes `(u - 1) · C(n, u) · u!` for the number of consecutive lexicographical
   permutation pairs whose changed suffix has length `u`, and asserts
   `∑_{u=2}^n u(u - 1) C(n, u) u! = ∑_{u=2}^n n! / (u - 2)! < n! · e`. Because the unchanged
   prefix has length `n - u`, the factor should be `(n - u)!` rather than `u!`. With the literal
   `u!` factor at `n = 3`, the LHS evaluates to `48` whereas the RHS evaluates to `12`
   (`Papers.arxiv_2403_03724.counterexample_lex_perm_typo`). With the corrected `(n - u)!`
   factor, both the exact permutation count (`card_hasChangedSuffixLen`) and the amortized upper
   bound `< n! · e` (`sum_lex_suffix_lengths_eq`, `sum_lex_suffix_lengths_lt_exp`) hold for all
   `n ≥ 2`.

3. **Minor notation conventions**:
   - In Problem 2 (`main.tex:343, 349`), the cost threshold is written `X` in the input
     specification and `W` in the inequality; `OLAInstance.bound` unifies these.
   - Equation (1) (`main.tex:293`, `networkCost`) sums over ordered pairs `(i, j)` while Problem 1
     (`main.tex:322`, `obtCost`) sums over unordered pairs `i < j`; `networkCost_eq_two_mul_obtCost`
     relates the two conventions for any symmetric demand matrix (since `D_B(i, i) = 0`).
   - In Section 3 (`main.tex:399`), the opening sentence says "reduce OBT to OLA", while the
     construction and proof immediately following reduce `OLA` to `OBT`.
   - In Section 4.4.2 (`main.tex:683`), the text refers to "at least `⌈n / 2⌉` edges ... with
     degree two or less", meaning vertices of degree at most `2` (`card_degree_le_two`).
