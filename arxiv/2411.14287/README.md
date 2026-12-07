# Constructing Strictly Sign Regular Matrices of All Sizes and Sign Patterns

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Projesh Nath Choudhury and Shivangi Yadav**, *"Constructing strictly sign regular matrices of all sizes and sign patterns"* (`arXiv:2411.14287v2`).

## Formalization Notes

All definitions, lemmas, remarks, and theorems in Sections 1–3 of `arXiv:2411.14287v2`, as well as Algorithms 1 and 2 in Section 4, hold as stated. Below we record two minor pseudocode discrepancies in Section 4, both of which are resolved directly using companion material already present in `arXiv:2411.14287v2` (Appendix A and Remark 2.8).

---

### 1. Square-Growth Loop Guard and Iteration Count in Section 4, Algorithm 3 (`SSR_construction`)

- **Source location**: `main.tex` (`arXiv:2411.14287v2`), Section 4, Algorithm 3 (`SSR_construction`), Step 1 (line 578), Step 6 (line 602), Step 7 (line 604), and Step 12 (line 614).
- **Note**: In the Python implementation of `SSR_construction` in Appendix A (`main.tex` line 1178), growing the initial $2 \times 2$ seed matrix to a $\mathrm{min\_dim} \times \mathrm{min\_dim}$ square matrix uses `for square in range(1, 2*min_dim - 3):`, which executes $2(\mathrm{min\_dim} - 2) = 2\,\mathrm{min\_dim} - 4$ alternating `add_col_left` + transpose passes (`0` passes when $\mathrm{min\_dim} = 2$, `2` passes when $\mathrm{min\_dim} = 3$, etc.). In the prose pseudocode of Algorithm 3 in Section 4, `i` is initialized to `0` (Step 1), Step 6 checks `If max_dim = 2` rather than `If min_dim = 2`, `i` is incremented at Step 7 before the body, and Step 12 repeats while `i < 2(min_dim) - 3`, which executes $2\,\mathrm{min\_dim} - 3$ passes whenever $\mathrm{max\_dim} > 2$:
  - For $(m, n) = (2, 3)$ ($\mathrm{min\_dim} = 2$, $\mathrm{max\_dim} = 3 \neq 2$) and $\epsilon = (1, 1)$, entering Step 7 executes $2(2) - 3 = 1$ pass of `(add_col_left ·)^T` to produce a $3 \times 2$ matrix $M_1$, after which Step 14's $|2 - 3| = 1$ call to `add_col_left` produces a $3 \times 3$ singular matrix $M_2$ ($\det M_2 = 0$, not `SSR` and of dimension $3 \times 3$ rather than $2 \times 3$).
  - For $(m, n) = (3, 3)$ ($\mathrm{min\_dim} = \mathrm{max\_dim} = 3$), executing $2(3) - 3 = 3$ passes of `(r, c) ↦ (c + 1, r)` from $(2, 2)$ terminates at dimension $(4, 3)$ rather than $(3, 3)$.
- **Lean witness**: `Papers.arxiv_2411_14287.algThreeLiteralPass_discrepancy` (`Papers/arxiv_2411_14287/Construction.lean`).
- **Amended formalization**: Matching Appendix A (`main.tex` line 1178), `Papers.arxiv_2411_14287.ssrSquareConstruction` and `Papers.arxiv_2411_14287.ssrConstruction` skip the square-growth loop when $\min\{m, n\} = 2$ and execute $2(\min\{m, n\} - 2)$ alternating `addColLeft` + transpose passes (`\min\{m, n\} - 2` full dimension-increment rounds, with `addPerturbation` on each square step), proved in `Papers.arxiv_2411_14287.isStrictlySignRegularWith_ssrConstruction` to yield an $m \times n$ `SSR(ε)` matrix for all $m, n$ and $\epsilon$.

---

### 2. Leading-$p$-Column Reduction in Section 4, Algorithm 4 (`SSR_p_construction`, Step 5)

- **Source location**: `main.tex` (`arXiv:2411.14287v2`), Section 4, Algorithm 4 (`SSR_p_construction`), Step 5 (line 645), and Appendix A (`SSR_p_construction`, lines 1205–1206).
- **Note**: Algorithm 1 (`add_col_left`, lines 509 and 525) requires its input $A$ to be a full-order `SSR(ε)` matrix so that for every $1 \le k \le \min\{\mathrm{row}, \mathrm{col}\} - 1$, all leading $k \times k$ contiguous minor denominators $\det[\boldsymbol{c}^1 \mid \cdots \mid \boldsymbol{c}^k]_{I \times [k]}$ in Step 6 are nonzero. In Algorithm 4, after Step 4 transposes the $p \times m$ `SSR(ε)` matrix to an $m \times p$ `SSR(ε)` matrix $B_0$ ($1 \le p < \min\{m, n\}$), Step 5 calls full-width `add_col_left` $|n - p|$ times directly. After the first call, the $m \times (p + 1)$ matrix $B_1$ has rank $p$ and all $(p + 1) \times (p + 1)$ minors equal to zero (as stated in Algorithm 1's specification, line 511), so $B_1$ is no longer `SSR`; after a second call, $B_2 \in \mathbb{R}^{m \times (p + 2)}$ still has rank $p$ and all $(p + 1) \times (p + 1)$ minors equal to zero; consequently, whenever $m \ge p + 2$ and $n - p \ge 3$ (for example $(m, n, p) = (3, 4, 1)$ with $\epsilon = (1)$), the third call's Step 6 at $k = p + 1 = 2$ encounters identically zero denominators $\det[\boldsymbol{c}^1 \mid \boldsymbol{c}^2]_{I \times [2]} = 0$.
- **Lean witness**: `Papers.arxiv_2411_14287.algFourLiteralStepFive_discrepancy` (`Papers/arxiv_2411_14287/Construction.lean`), proved on $(m, n, p) = (3, 4, 1)$ and $\epsilon = 1$.
- **Amended formalization**: Following Remark 2.8 (`\label{Remark_SSR_p_border}`, `main.tex` lines 330–332), `Papers.arxiv_2411_14287.addColLeftOfOrder` computes each prepended left column from the leading $m \times p$ `SSR(ε)` submatrix $A_{[m] \times [p]}$ (where every minor of order $1 \le k \le p$ is strictly nonzero), and `Papers.arxiv_2411_14287.ssrOrderConstruction` iterates `addColLeftOfOrder p` $(n - p)$ times in Step 5, proved in `Papers.arxiv_2411_14287.isStrictlySignRegularOfOrderWith_ssrOrderConstruction` and `Papers.arxiv_2411_14287.ssrOrderConstruction_spec_of_lt_min` to produce an $m \times n$ `SSR_p(ε)` matrix with vanishing minors above order $p$ (and hence not fully `SSR`) whenever $p < \min\{m, n\}$.

## Source & Attribution

- **Title**: *Constructing strictly sign regular matrices of all sizes and sign patterns*
- **Author(s)**: Projesh Nath Choudhury, Shivangi Yadav
- **Copyright**: Copyright © 2025 Projesh Nath Choudhury, Shivangi Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14287 (`arXiv:2411.14287v2`); DOI: https://doi.org/10.1112/blms.70080; *Bulletin of the London Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Sections 1–4 of `arXiv:2411.14287v2` (including the mathematical algorithms corresponding to the Python implementation in Appendix A) on real rectangular matrices `Matrix (Fin m) (Fin n) ℝ` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero conditional conjecture assumptions:

1. **Alternating column dependence and Karlin's criterion (Section 2)**: Every column of an $(n - 1) \times n$ strictly sign-regular (`SSR(ε)`) matrix (`n ≥ 2`) is an alternating-sign real linear combination of the remaining columns (Lemma 2.2), its converse fails on an explicit $3 \times 4$ matrix whose trailing $3 \times 3$ block is `SSR` (Remark 2.3), and order-$p$ strict sign regularity is equivalent to strict sign consistency of contiguous minors up to order $p$ (Theorem 2.4, Karlin).
2. **Border line insertion (Theorem A & Section 2)**: Every $m \times n$ `SSR(ε)` matrix extends at any of its four borders (left column, right column, top row, bottom row) to a higher-dimension `SSR` matrix preserving all existing minor signs and achieving either prescribed sign $\pm 1$ on newly occurring $(\min\{m, n\} + 1) \times (\min\{m, n\} + 1)$ minors (Theorem 2.5, Remark 2.6, Theorem 2.7, and Theorem A), together with the order-$p$ border analogue for `SSR_p(ε)` matrices (Remark 2.8).
3. **Interior line insertion between consecutive rows or columns (Theorem B & Section 3)**: Every even-order square $2n \times 2n$ `SSR(ε)` matrix admits a middle column or middle row preserving `SSR(ε)` via a positive-coefficient symmetric linear combination (Theorem 3.1); consequently, a column or row can be inserted between any two consecutive columns or rows of an arbitrary $m \times n$ `SSR(ε)` matrix (Theorem B, including the totally positive specialization) or `SSR_p(ε)` matrix for $p < \min\{m, n\}$ (Theorem 3.2).
4. **Explicit constructive algorithms (Section 4 & Appendix A)**: Formal definitions and correctness proofs for `addColLeft` (Algorithm 1, `add_col_left`), `addPerturbation` (Algorithm 2, `add_perturbation`), `ssrConstruction` (Algorithm 3, `SSR_construction`), and `ssrOrderConstruction` (Algorithm 4, `SSR_p_construction`), constructively producing `m × n` `SSR(ε)` and `SSR_p(ε)` matrices for all dimensions and sign patterns. Two minor pseudocode notes in Algorithms 3 and 4 (resolved using Appendix A's loop bound and Remark 2.8's leading-$p$-column reduction) are documented in `## Formalization Notes`.

## Module Mapping

All paper-specific declarations are placed inside `namespace Papers.arxiv_2411_14287` and re-exported by `Papers/arxiv_2411_14287.lean`:

| Module | Source Coverage (`arXiv:2411.14287v2`) | Principal Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_14287/Defs.lean` | Section 1 definitions; Section 2, Definition 2.1, Lemma 2.2, Remark 2.3, Theorem 2.4 | `insertCol`, `insertRow`, `prependCol`, `appendCol`, `prependRow`, `appendRow`, `exists_col_linear_combination_of_isStrictlySignRegularWith`, `counterexampleColRelationMatrix_props`, `karlin_isStrictlySignRegularOfOrderWith_iff` |
| `Papers/arxiv_2411_14287/BorderInsertion.lean` | Section 1, Theorem A; Section 2, Theorem 2.5, Remark 2.6, Theorem 2.7, Remark 2.8; Section 4, Algorithm 1 | `addColLeft`, `addColLeftOfOrder`, `appendColOfOrder`, `square_border_line_insertion`, `exists_prependCol_isStrictlySignRegularWith_of_le`, `exists_prependCol_isStrictlySignRegularWith_of_gt`, `border_line_insertion_with`, `border_line_insertion`, `border_line_insertion_ofOrderWith` |
| `Papers/arxiv_2411_14287/EvenMiddle.lean` | Section 3, Theorem 3.1 and unified downward-induction middle-insertion core | `middleComboCol`, `exists_pos_coeffs_middle_insertCol_ofOrderWith`, `exists_pos_coeffs_middle_insertCol_even_square`, `even_square_middle_line_insertion` |
| `Papers/arxiv_2411_14287/MiddleInsertion.lean` | Section 1, Theorem B (and totally positive case); Section 3, Theorem 3.2 | `exists_insertCol_isStrictlySignRegularWith_of_pattern`, `exists_insertRow_isStrictlySignRegularWith_of_pattern`, `line_insertion_between_consecutive_with`, `line_insertion_between_consecutive`, `line_insertion_between_consecutive_isTotallyPositive`, `line_insertion_between_consecutive_ofOrderWith` |
| `Papers/arxiv_2411_14287/Construction.lean` | Section 4, Algorithms 2, 3, and 4; Appendix A algorithmic correspondence; discrepancy witnesses and benchmarks | `addPerturbation`, `isStrictlySignRegularWith_addPerturbation`, `ssrSeedTwo`, `ssrSquareConstruction`, `ssrConstruction`, `isStrictlySignRegularWith_ssrConstruction`, `ssrOrderConstruction`, `ssrOrderConstruction_spec_of_lt_min`, `algThreeLiteralPass_discrepancy`, `algFourLiteralStepFive_discrepancy` |
