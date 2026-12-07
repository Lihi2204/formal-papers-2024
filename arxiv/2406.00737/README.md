# Perturbation Analysis of Higham Squared Maximum Gaussian Elimination Growth Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in *On a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices* (`arXiv:2406.00737`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies or statement discrepancies were found in the compiled theoretical statements of `main.tex` (`arXiv:2406.00737`, 2025-04-15 e-print).

1. **Zero-indexed coordinates (`Fin (m + 1)`)**: The paper indexes `n × n` matrices by `{1, …, n}` and decomposes `A` into a leading `(n - 1) × (n - 1)` block and trailing border row/column. In Lean, `n = m + 1` is indexed by `Fin (m + 1)` via `Fin.castSucc : Fin m → Fin (m + 1)` for indices `0, …, m - 1` (corresponding to `1, …, n - 1`) and `Fin.last m : Fin (m + 1)` for index `m` (corresponding to `n`).
2. **Dimension regime `n ≥ 3` (`n = m' + 3`) in Corollary 2.5**: In the top-right `(1, n - 1)` perturbation bound (Corollary 2.5, Inequality (2.3)), the paper's formula uses the `1 < n - 1 < n` branch of Theorem 2.3 (Equation (2.2)), which requires `n ≥ 3` (`n = m' + 3`). The Lean theorem `IsUnpermutedHighamSqMatrix.abs_perturbedLastPivot_topRight_le` makes this dimension `n = m' + 3` explicit on `Fin (m' + 3)`.
3. **Automatic LU existence under perturbation**: Where the paper writes *"the LU factorization, if it exists, of `A + ε e_i e_j^T`"*, the Lean statements include the explicit hypothesis `(A + ε • Matrix.single i.castSucc j.castSucc 1).HasUniqueLU` in the interior `(n - 1) × (n - 1)` block (while proving unconditionally that `HasUniqueLU` holds for all `ε ∈ ℝ` in the last row and last column, for `|ε| > 2 ^ (-(n - 4))` in the `(1, n - 1)` top-right perturbation, and whenever `√n < |p_ε^{(i, j)}|` in the condition number bound).
4. **All five coordinate cases in Corollary 2.4**: The proof of Corollary 2.4 in `main.tex` explicitly checks the `j ≤ i < n` regime and leaves the remaining four coordinate regimes of `(i, j)` to the reader; `IsUnpermutedHighamSqMatrix.l2CondNumber_ge_of_perturbedLastPivot` formalizes all five regimes completely.

## Source & Attribution

- **Title**: *On a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices*
- **Author(s)**: Alan Edelman, John Urschel, Bowen Zhu
- **Copyright**: Copyright © 2025 Alan Edelman, John Urschel, Bowen Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00737 (`arXiv:2406.00737v2`); arXiv math.NA (2025-04-15 e-print)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All theoretical definitions, lemmas, propositions, theorems, and corollaries in Sections 1 and 2 of `main.tex` are formalized inside `namespace Papers.arxiv_2406_00737` on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix types (`Matrix (Fin n) (Fin n) ℝ`, `Matrix.IsUnitLowerTriangular`, `Matrix.IsUpperTriangular`, `Matrix.vecMulVec`, and `Matrix.l2CondNumber`), with zero unproved axioms or `sorry` placeholders:

1. **Gaussian Elimination with Partial Pivoting & Higham² Characterization (`Defs.lean`, `PartialPivoting.lean`)**:
   - LU factorization without pivoting (`IsLUFactorization`, `IsGENPLU`, `HasUniqueLU`), equivalence with nonvanishing strict leading principal minors (`hasUniqueLU_iff_leadingPrincipalMinors_ne_zero`), determinant-ratio formula for the last pivot (`HasUniqueLU.luLastPivot_eq_det_div`), and the submatrix last-pivot principle (`IsGENPLU.luLastPivot_submatrix_luSubmatrixCol`).
   - Partial-pivoting LU factorization (`IsPartialPivotingLU`, `exists_isPartialPivotingLU`), step-by-step elimination stages (`luElimStage`), Wilkinson's `2 ^ (n - 1)` growth factor upper bound (`IsPartialPivotingLU.geppGrowthFactor_le_two_pow`), and attainment by Wilkinson's matrix (`wilkinsonGrowthMatrix`, `geppGrowthFactor_wilkinsonGrowthMatrix`).
   - Complete bidirectional proof of the Higham–Higham characterization of real nonsingular unit max-norm matrices achieving growth factor `2 ^ (n - 1)` (`isHighamSqMatrix_iff_exists_signDiagonal_perm`, `isUnpermutedHighamSqMatrix_iff_isHighamSqMatrix`).

2. **Entrywise Perturbations of Bordered LU & Higham² Matrices (`PivotPerturbation.lean`)**:
   - Exact non-infinitesimal last-pivot perturbation formulas across all four coordinate regimes for general invertible bordered block-LU matrices (`perturbedLastPivot_border_castSucc_castSucc`, `perturbedLastPivot_border_castSucc_last`, `perturbedLastPivot_border_last_castSucc`, `perturbedLastPivot_border_last_last`).
   - Closed-form rational dyadic expressions for `p_ε^{(i, j)}` across all five coordinate regimes of unpermuted Higham² matrices (`IsUnpermutedHighamSqMatrix.perturbedLastPivot_of_lt`, `perturbedLastPivot_of_le`, `perturbedLastPivot_castSucc_last`, `perturbedLastPivot_last_castSucc`, `perturbedLastPivot_last_last`), plus explicit specializations to Wilkinson's matrix (`U_hat = 1`).

3. **Condition Number & Top-Right Perturbation Bounds (`HighamCorollaries.lean`)**:
   - Spectral (`ℓ₂`) condition number lower bound `κ₂(A) ≥ √n * |3 * ε * p_ε^{(i, j)}|⁻¹` whenever `|ε| < 1` and `√n < |p_ε^{(i, j)}| < 2 ^ (n - 5)` (`IsUnpermutedHighamSqMatrix.l2CondNumber_ge_of_perturbedLastPivot`), proved across all five coordinate regimes `(i, j)`.
   - Guaranteed `(4 + |o_n(1)|) / |ε|` decay of the top-right `(1, n - 1)` perturbed pivot for `|ε| > 2 ^ (-(n - 4))` with `|o_n(1)| < 2 ^ (-(n - 6)) * |ε|⁻¹` (`IsUnpermutedHighamSqMatrix.abs_perturbedLastPivot_topRight_le`), along with the submatrix extension to trailing-column entries of `U` (`IsUnpermutedHighamSqMatrix.abs_submatrix_perturbedLastPivot_topRight_le`).

Section 3 reports numerical experiments in double precision and contains no mathematical theorem statements.

## Module Structure

- `Papers/arxiv_2406_00737.lean`: Root module re-exporting all formalization components.
- `Papers/arxiv_2406_00737/Defs.lean`: Core definitions, bordered block-LU calculus, Higham² parameterization, sign-diagonal matrices, Wilkinson's matrix, and submatrix restrictions.
- `Papers/arxiv_2406_00737/PartialPivoting.lean`: Partial-pivoting LU factorization, elimination stages, Wilkinson's growth bound, and the Higham–Higham characterization.
- `Papers/arxiv_2406_00737/PivotPerturbation.lean`: Entrywise last-pivot perturbation formulas for bordered LU matrices, Higham² matrices, and Wilkinson's matrix.
- `Papers/arxiv_2406_00737/HighamCorollaries.lean`: Spectral condition number bound, top-right `(1, n - 1)` pivot decay bound, and submatrix trailing-column extension.
- `## Formalization Notes`: Formalization notes and discrepancy check against `arXiv:2406.00737`.
