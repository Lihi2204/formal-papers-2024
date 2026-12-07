# Linear Complementary Equi-Dual Codes (`arXiv:2408.05509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Missing matrix factor `A` in `Corollary \ref{c1dd}` (`main.tex`, lines 883–889 of `arXiv:2408.05509v1`)**:
   - **Note**: The compiled LaTeX prints the left-hand side as
     `$$\sum_{\pi \in S_k} C_{P_\pi}(x) = k!\ x^k - (k-1)!\left(\sum_{i,j=1}^k a_{ij}\right)x^{k-1},$$`
     where `C_{P_\pi}(x)` omits the `k × k` matrix `A` (whereas the proof invokes `Theorems \ref{CA}`, `\ref{delta}`, and `\ref{delta2}` for `P_\pi A`, and the proof of `Corollary \ref{c3dd}` substitutes `C_{P_\pi M}(x)` and applies `Corollary \ref{c1dd}`). As literally printed, the left-hand side does not depend on `A` and evaluates by `Corollary \ref{c2dd}` to `k! (x^k - x^{k-1})`, whereas the right-hand side varies with `\sum_{i,j} a_{ij}`.
   - **Formal counterexample**: In [`CharpolyPermSum.lean`](Papers/arxiv_2408_05509/CharpolyPermSum.lean), `Papers.arxiv_2408_05509.errata_cor_c1dd_counterexample` exhibits `k = 1` and `A = 0 : Matrix (Fin 1) (Fin 1) ℚ`, where the literal left-hand side is `x - 1` while the right-hand side is `x`.
   - **Formalized statement**: `Papers.arxiv_2408_05509.sum_charpoly_permMatrix_mul` in [`CharpolyPermSum.lean`](Papers/arxiv_2408_05509/CharpolyPermSum.lean) proves the intended identity with `(Matrix.permMatrixHom (R := R) π * A).charpoly` (`C_{P_\pi A}(x)`) on the left-hand side for every commutative ring `R` and `k ≥ 1`.

## Source & Attribution

- **Title**: *Linear Complementary Equi-Dual Codes*
- **Author(s)**: Ashkan Nikseresht, Shohreh Namazi, Marziyeh Beygi Khormaei
- **Copyright**: Copyright © 2024 Ashkan Nikseresht, Shohreh Namazi, Marziyeh Beygi Khormaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05509 (`arXiv:2408.05509v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
mathematical examples in `main.tex` (`arXiv:2408.05509v1`), stated
on canonical `TauCeti.LinearCode`, `Submodule.euclideanDual`, `TauCeti.IsPermutationEquivalent`,
`TauCeti.IsMonomialEquivalent`, `TauCeti.cyclicCodeOfGenPoly`, `Matrix.permMatrixHom`, and
`Matrix.principalMinorSum` carriers inside `namespace Papers.arxiv_2408_05509`.

All proofs compile **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
without custom axioms. The two open conjectures proposed in the paper — Conjecture 1 (`\ref{guess}`,
modeled as `ConjectureLCEDFor` / `ConjectureLCED`) and Conjecture 2 (`\ref{conj Pk}`, modeled as
`ConjecturePi` / `StrongConjecturePi`) — are stated as explicit `Prop` predicates and passed as
explicit hypotheses in conditional theorems (`isLCED_of_not_ringChar_dvd`,
`exists_isMonomialEquivalent_euclideanDual_and_isLCP`, and `Conjecture \ref{guess}`/`\Pi_k`
bridges). A literal typographical omission in `Corollary \ref{c1dd}` (`C_{P_\pi}(x)` in place of
`C_{P_\pi A}(x)`) is documented and repaired in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage (`arXiv:2408.05509v1`) | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_05509/Defs.lean) | Section 2 definitions & invariance (`\ref{main defn}`, `\ref{LCP mat}`, `\ref{GC}`, `\ref{defn mat LCED}`, `\ref{3e}`, `\ref{c2}`, `\ref{c2d}`, `\ref{gt}`, `\ref{guess}`, `\ref{conj Pk}`) | `IsLCP`, `IsLCED`, `IsLCEDMatrix`, `PiCondition`, `ConjectureLCEDFor`, `ConjectureLCED`, `ConjecturePi`, `StrongConjecturePi`, `isLCP_iff_finrank_and_isUnit_mul_transpose`, `isLCED_iff_exists_perm_isUnit_mul_transpose`, `isLCEDMatrix_tfae`, `isLCED_euclideanDual_iff`, `isLCEDMatrix_fromCols_one_iff_neg_transpose` |
| [`Basic.lean`](Papers/arxiv_2408_05509/Basic.lean) | Examples & Section 2–3 fundamentals (`\ref{ex1}`–`\ref{ex3}`, `\ref{c1}`, `\ref{3eg}`, Remark, `\ref{011}`, `\ref{l2}`, `\ref{consequence}`) | `exists_standardForm_of_linearIndependent`, `isLCEDMatrix_iff_standardForm`, `isLCEDMatrix_fromCols_one_tfae`, `isLCEDMatrix_fromCols_one_of_smul_one`, `isLCEDMatrix_fromCols_one_of_isNilpotent`, `not_isLCEDMatrix_of_nec`, `not_isLCED_of_allOnes_mem_inf_euclideanDual`, `conjectureLCEDFor_iff_standardForm`, `isLCED_of_not_ringChar_dvd`, `exists_isMonomialEquivalent_euclideanDual_and_isLCP`, `example_ex1_not_isLCED`, `example_ex2_real_isLCEDMatrix`, `example_ex3_binary_not_isLCD_and_isLCED` |
| [`CyclicConstacyclic.lean`](Papers/arxiv_2408_05509/CyclicConstacyclic.lean) | Cyclic & constacyclic LCED codes (`\ref{consta}`, block `[3r, 2r]` construction, `\ref{25t}`, `\ref{reciprocal}`, `\ref{exre}`) | `euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C`, `isLCED_cyclicCodeOfGenPoly_of_isCoprime`, `isLCED_cyclicCodeOfGenPoly_of_gcd_eq_one`, `isConstacyclicCode_and_isLCED_of_isCoprime`, `isConstacyclicCode_and_isLCED_of_gcd_eq_one`, `isCoprime_of_isLCP_cyclicCodeOfGenPoly_of_isCyclicCode`, `cyclicUpper_mul_lower_transpose_add_eq_zero_iff`, `isLCED_cyclicCodeOfGenPoly_three_mul`, `example_exre_isLCED`, `example_exre_no_cyclic_LCP` |
| [`CodimOneAndEigen.lean`](Papers/arxiv_2408_05509/CodimOneAndEigen.lean) | Codimension-1, dimension-1, eigenvalue `-1`, `\Pi_k`, and `2 × 2` symmetric matrices (`\ref{l3}`, `\ref{g4}`, Example, `\ref{guess2}`, `\ref{eigen}`, `\ref{alpha}`, `\ref{char2 odd k,n-k}`, `\ref{-1root2*2}`) | `det_fromCols_one_col_mul_perm_mul_transpose`, `det_one_add_sq_allOnes`, `not_isLCEDMatrix_fromCols_one_col_iff`, `not_isLCEDMatrix_two_three_stdForm_iff`, `not_isLCEDMatrix_fromCols_one_row_iff`, `hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix`, `exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition`, `rowSum_and_colSum_eq_one_of_char_two_odd`, `symm_two_eq_of_forall_perm_hasEigenvalue_neg_one` |
| [`CharpolyPermSum.lean`](Papers/arxiv_2408_05509/CharpolyPermSum.lean) | Permutation-matrix sums, charpoly sums, & `\Pi_k` (`\ref{33}`, `\ref{psigma}`, `\ref{CA}`, `\ref{delta2}`, `\ref{correspondence}`, `\ref{delta}`, `\ref{c1dd}`–`\ref{c4dd}`, Section 4) | `sum_permMatrixHom_even`, `sum_permMatrixHom_odd`, `sum_det_smul_permMatrixHom`, `sum_permMatrixHom`, `charpoly_eq_sum_principalMinorSum`, `sum_principalMinorSum_one_permMatrix_mul`, `sum_eq_zero_of_involution_neg`, `sum_principalMinorSum_permMatrix_mul_eq_zero`, `sum_charpoly_permMatrix_mul`, `errata_cor_c1dd_counterexample`, `sum_charpoly_permMatrix`, `factorial_pred_mul_add_sum_eq_zero`, `trace_eq_one_of_symm_char_two`, `piCondition_of_char_zero_or_le_char`, `piCondition_one`, `piCondition_two`, `piCondition_three`, `hasEigenvalue_neg_one_permMatrix_mul_of_rowSum_or_colSum_neg_one` |
| [`RankTwoAndApplications.lean`](Papers/arxiv_2408_05509/RankTwoAndApplications.lean) | Special families & rank-2 / codim-2 cases (`\ref{gu2}`, `\ref{char=0}`, Legendre example, `\ref{k=2}`, codim-2 corollary, non-vacuity) | `allOnes_mem_inf_euclideanDual_of_char_two_fin_six_finrank_three`, `isLCED_of_charZero_not_isSquare`, `isLCED_of_example_legendre_cases_fintype`, `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_two`, `allOnes_mem_inf_euclideanDual_of_finrank_two`, `allOnes_mem_inf_euclideanDual_of_codim_two`, `nonvacuity_char_two_three_six`, `nonvacuity_char_two_rank_two`, `nonvacuity_charZero_and_legendre` |
