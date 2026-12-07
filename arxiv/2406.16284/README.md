# A Scalar Matching Factor on the Birkhoff Polytope Characterizing Permutation and Uniform Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2406.16284` (`2024-06-23`, `main.tex`) by Suvadip Sana. All definitions, lemmas, main characterization theorems, remarks, and concrete matrix examples in Sections 2–3 of the paper are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, custom axioms, or external megatheorems.

## Source & Attribution

- **Title**: *A scalar matching factor on the Birkhoff polytope characterizing permutation and uniform matrices*
- **Author(s)**: Suvadip Sana
- **Copyright**: Copyright © 2024 Suvadip Sana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16284 (`arXiv:2406.16284v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2406_16284.lean`, `Papers/arxiv_2406_16284/Defs.lean`, `Papers/arxiv_2406_16284/VectorInequalities.lean`, `Papers/arxiv_2406_16284/Characterization.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For a positive integer $n \ge 1$ and an $n \times n$ real matrix $A$:

1. **Matrix classes on the Birkhoff polytope and nonnegative matrices (Section 2)**:
   - $\mathcal{B}_n$ (`birkhoffPolytope n`, backed by Mathlib's `doublyStochastic ℝ (Fin n)`): nonnegative $n \times n$ matrices whose rows and columns each sum to $1$.
   - $\mathcal{P}_n$ (`permMatrixSet n` / `IsPermMatrix`): permutation matrices (bridged to `Equiv.Perm.permMatrix ℝ` and characterized entrywise by `isPermMatrix_iff_bistochastic_unique_one` as bistochastic matrices with a unique nonzero entry, equal to $1$, in every row and column).
   - $U_n$ (`uniformMatrix n` / `IsUniformMatrix`): the unique bistochastic matrix with all entries equal to $1/n$ (`existsUnique_uniformMatrix`).
   - $\mathcal{B}_n^*$ (`IsStarPositive` / `starPositiveSet`): nonnegative matrices with at least one strictly positive entry in every row and column.
   - $\mathcal{P}_n^*$ (`IsStarPermMatrix` / `starPermMatrixSet`): nonnegative matrices with a unique strictly positive entry in every row and column (characterized in `isStarPermMatrix_iff_exists_perm_pos` as products of positive diagonal matrices with permutation matrices).
   - $\mathcal{U}_n^*$ (`IsStarUniformMatrix` / `starUniformMatrixSet`): $*$-positive matrices with all entries equal (equivalently, constant positive matrices `c > 0`, `isStarUniformMatrix_iff_exists_const`).

2. **Scalar matching factor on the Birkhoff polytope (Section 3, Theorem 1)**:
   For $B \in \mathcal{B}_n$, define $\lambda(k) = \|B_{k\cdot}\|_2^2 \|B_{\cdot k}\|_2^2$ (`rowColMatchingFactor B k`) and $M(B) = \prod_{k=1}^n \lambda(k)$ (`matchingFactor B`). Then
   $$\frac{1}{n^{2n}} \le M(B) \le 1,$$
   with $\max_{B \in \mathcal{B}_n} M(B) = 1$ attained exclusively on $\mathcal{P}_n$ (`matchingFactor_eq_one_iff`, `argmax_matchingFactor_eq`) and $\min_{B \in \mathcal{B}_n} M(B) = \frac{1}{n^{2n}}$ attained exclusively at $\{U_n\}$ (`matchingFactor_eq_inv_pow_two_mul_iff`, `argmin_matchingFactor_eq`).

3. **Extension to $*$-positive matrices (Section 3, Theorem 2)**:
   For $A \in \mathcal{B}_n^*$, define the row- and column-sum normalized $k$-th matching factor
   $$\lambda^*(k) = \frac{\|A_{k\cdot}\|_2^2 \|A_{\cdot k}\|_2^2}{\left(\sum_{i=1}^n A_{ki}\right)^2 \left(\sum_{j=1}^n A_{jk}\right)^2}$$
   (`starRowColMatchingFactor A k`) and $M^*(A) = \prod_{k=1}^n \lambda^*(k)$ (`starMatchingFactor A`), which agrees with $M(B)$ when $B \in \mathcal{B}_n$ (`starMatchingFactor_eq_matchingFactor_of_mem_doublyStochastic`). Then
   $$\frac{1}{n^{2n}} \le M^*(A) \le 1,$$
   with $\max_{A \in \mathcal{B}_n^*} M^*(A) = 1$ attained exclusively on $\mathcal{P}_n^*$ (`starMatchingFactor_eq_one_iff`, `argmax_starMatchingFactor_eq`) and $\min_{A \in \mathcal{B}_n^*} M^*(A) = \frac{1}{n^{2n}}$ attained exclusively on $\mathcal{U}_n^*$ (`starMatchingFactor_eq_inv_pow_two_mul_iff`, `argmin_starMatchingFactor_eq`).

Note on matrix order: the paper writes $n \in \mathbb{N}$ following the positive-integer convention $n \ge 1$ so that $1/n$ and $1/n^{2n}$ are well-defined without division by zero; in Lean (`0 : ℕ`), positive order is stated explicitly as `0 < n`.

## Module Mapping

| Source section (`arXiv:2406.16284`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 2 (`\label{sec2}`, Definitions 1–6 & 12 matrix examples) & Section 3 matching-factor definitions | `Papers/arxiv_2406_16284/Defs.lean` | `birkhoffPolytope`, `permMatrixSet`, `IsPermMatrix`, `isPermMatrix_iff_bistochastic_unique_one`, `uniformMatrix`, `IsUniformMatrix`, `existsUnique_uniformMatrix`, `IsStarPositive`, `starPositiveSet`, `IsStarPermMatrix`, `starPermMatrixSet`, `isStarPermMatrix_iff_exists_perm_pos`, `IsStarUniformMatrix`, `starUniformMatrixSet`, `isStarUniformMatrix_iff_exists_const`, `rowNormSq`, `colNormSq`, `rowColMatchingFactor`, `matchingFactor`, `starRowColMatchingFactor`, `starMatchingFactor`, `starMatchingFactor_eq_matchingFactor_of_mem_doublyStochastic`, Section 2 `2 × 2` and `3 × 3` matrix examples |
| Section 3 (`\label{lemma}`, Cauchy–Schwarz & product equality rigidity) | `Papers/arxiv_2406_16284/VectorInequalities.lean` | `sum_sq_le_sq_sum_of_nonneg`, `sum_sq_eq_sq_sum_iff_of_nonneg`, `exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one`, `existsUnique_eq_one_iff_sum_sq_eq_sq_sum_eq_one`, `existsUnique_ne_zero_iff_sum_sq_eq_sq_sum_pos`, `existsUnique_pos_iff_sum_sq_eq_sq_sum_pos`, `two_mul_card_mul_sum_sq_sub_sq_sum`, `sq_sum_le_card_mul_sum_sq_real`, `sq_sum_eq_card_mul_sum_sq_iff`, `inv_card_le_sum_sq_of_sum_eq_one`, `sum_sq_eq_inv_card_iff_of_sum_eq_one`, `vecSqRatio`, `vecSqRatio_le_one`, `vecSqRatio_eq_one_iff`, `inv_card_le_vecSqRatio`, `vecSqRatio_eq_inv_card_iff`, `prod_le_one_of_nonneg_le_one`, `prod_eq_one_iff_of_nonneg_le_one`, `pow_card_le_prod_of_le`, `prod_eq_pow_card_iff_of_pos_le` |
| Section 3 (`\label{characterization theorem}`, `\label{lower bound}` & interior evaluations) | `Papers/arxiv_2406_16284/Characterization.lean` | `rowColMatchingFactor_le_one`, `rowColMatchingFactor_eq_one_iff`, `inv_sq_le_rowColMatchingFactor`, `rowColMatchingFactor_eq_inv_sq_iff`, `matchingFactor_bounds`, `matchingFactor_eq_one_iff`, `argmax_matchingFactor_eq`, `isGreatest_matchingFactor`, `sSup_matchingFactor`, `matchingFactor_eq_inv_pow_two_mul_iff`, `argmin_matchingFactor_eq`, `isLeast_matchingFactor`, `sInf_matchingFactor`, `starRowColMatchingFactor_le_one`, `starRowColMatchingFactor_eq_one_iff`, `inv_sq_le_starRowColMatchingFactor`, `starRowColMatchingFactor_eq_inv_sq_iff`, `starMatchingFactor_bounds`, `starMatchingFactor_eq_one_iff`, `argmax_starMatchingFactor_eq`, `isGreatest_starMatchingFactor`, `sSup_starMatchingFactor`, `starMatchingFactor_eq_inv_pow_two_mul_iff`, `argmin_starMatchingFactor_eq`, `isLeast_starMatchingFactor`, `sInf_starMatchingFactor`, `matchingFactor_exBistochasticThree_strict_bounds`, `starMatchingFactor_exStarPosTwo_strict_bounds` |
| Paper umbrella | `Papers/arxiv_2406_16284.lean` | Re-exports `Defs`, `VectorInequalities`, and `Characterization` |
