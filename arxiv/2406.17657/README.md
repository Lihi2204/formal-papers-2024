# A Multidimensional Rado Theorem (`arXiv:2406.17657v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aaron Robertson's *A Multidimensional Rado Theorem* (`arXiv:2406.17657v1`,
DOI `10.1016/j.aam.2026.103050`, compiled LaTeX source
`MultidimRadoAIC.tex`, lines 127–920).

## Scope

Every compiled definition, intermediate lemma, proposition, theorem, quantitative counting bound,
mixed-system example, and threshold result from `arXiv:2406.17657v1` is formalized inside
`namespace Papers.arxiv_2406_17657` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero megatheorems. Classical one-dimensional prerequisites
(Deuber's `(m, p, c)`-set theorem and Rado's theorem in
`PaperLib.Combinatorics.Ramsey.Deuber`, and Frankl–Graham–Rödl's quantitative counting bound in
`PaperLib.Combinatorics.Ramsey.QuantitativeRado`) are proved in `PaperLib` under standard
Lean axioms.

Two statement discrepancies in `arXiv:2406.17657v1` are documented in `## Formalization Notes`
together with compiling counterexamples and sharp amended statements:

1. **Dimension hypothesis in the Multidimensional Rado Theorem**: every finite
   subset of `(ℕ+)¹` is degenerate (`isDegeneratePointSet_of_dim_one`), so `2 ≤ d` is required in
   `multidim_rado_theorem`. The `d = 1` counterexample is formalized in
   `multidim_rado_dim_one_counterexample`, and sharpness of `ℓ + 2 ≤ k` is witnessed at
   `k - ℓ = 1` by `multidim_rado_sharp_rank_diff_one`.
2. **Quantifier scope in Rado's theorem**: quantifying `r ∈ ℤ⁺` outside the
   equivalence fails at `r = 1` for `2x₁ - x₂ = 0`. Both the fixed-`r` sufficiency statement
   (`rado_theorem_of_columnsCond`) and the universal `∀ r ≥ 1` equivalence (`rado_theorem`) are
   proved, alongside the `r = 1` counterexample `rado_theorem_fixed_r_counterexample`.

## Module Overview

All declarations below reside in `namespace Papers.arxiv_2406_17657`.

| Module | Source correspondence | Main declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_17657/Defs.lean) | `\label{colcond}`, dummy-variable remark | `ColumnsCondRenumbered`, `columnsCondRenumbered_iff_satisfiesColumnsCondition`, `rado_theorem_of_columnsCond`, `rado_theorem`, `hadamardProd`, `IsDegeneratePointSet`, `isDegeneratePointSet_of_dim_one`, `IsLinearVectorSol`, `IsDiagLinearVectorSol`, `padCols` |
| [`Vandermonde.lean`](Papers/arxiv_2406_17657/Vandermonde.lean) | `\label{BLRThm}`, `\label{Obs}` | `exists_mono_sum_eq_last_linearIndependent`, `exists_mono_sum_eq_sum_linearIndependent_disjoint` |
| [`MultidimDeuber.lean`](Papers/arxiv_2406_17657/MultidimDeuber.lean) | `\label{DeuberThm}`, `\label{OffDiagDeub}` | `deuber_theorem`, `mpc_ramsey_mono_colors`, `mpc_ramsey_mono_params`, `mpc_ramsey_pow_shift`, `IsMultiMPCSet`, `multiMPCSet_ncard_lt`, `multidim_deuber_theorem`, `IsPiMPCSet`, `offDiag_multidim_deuber_theorem` |
| [`OffDiagRado.lean`](Papers/arxiv_2406_17657/OffDiagRado.lean) | `\label{FGRThm}`, `\label{OffDiagMRado}` | `fgr_theorem`, `monoVectorSols`, `monoPointSets`, `exists_mono_deuber_levels_pi`, `num_mono_vector_sols_lower_bound`, `offDiag_multidim_rado_theorem`, `offDiag_multidim_rado_theorem_padCols` |
| [`MultidimRado.lean`](Papers/arxiv_2406_17657/MultidimRado.lean) | `\label{LastRem}`, sharpness & formalization notes witnesses | `monoDegenerateVectorSols`, `num_oneDim_sols_lower_bound`, `card_oneDim_sols_le`, `card_monoDegenerateVectorSols_le`, `multidim_rado_theorem`, `multidim_rado_schur3_nonvacuous`, `multidim_rado_dim_one_counterexample`, `rado_theorem_fixed_r_counterexample`, `multidim_rado_sharp_rank_diff_one` |
| [`Examples.lean`](Papers/arxiv_2406_17657/Examples.lean) | Section 1 2D example & motivating question; Section 3.3 3D example & `n = 9` theorem | `mixed3D_example_counting`, `mixed3D_example_pnat`, `mixed3D_example_int`, `schurAP2D_example_counting`, `exists_mono_schur_arithProg3_pnat`, `HasMonoSchurAP`, `IsSchurAPRamsey`, `not_isSchurAPRamsey_of_le_eight`, `isSchurAPRamsey_nine`, `schurAP_ramsey_min_eq_nine`, `exists_min_schur_arithProg3` |

## Formalization Notes

The notes below record two mathematical statement discrepancies observed in the compiled LaTeX source
`MultidimRadoAIC.tex` (`arXiv:2406.17657v1`,
lines 127–920), together with compiling counterexamples and the repaired Lean statements inside
`namespace Papers.arxiv_2406_17657`.

### 1. Missing `d ≥ 2` Hypothesis in `\label{MRado}`

- **Source location**: `MultidimRadoAIC.tex`, Theorem
  `\label{MRado}` (lines 645–648), `arXiv:2406.17657v1`.
- **Note**: The theorem states:
  > Let $r, d \in \mathbb{Z}^+$. Consider the linear vector system $A\mathbf{v}=\mathbf{0}$. If $A$
  > is an $\ell \times k$ matrix of rank $\ell \leq k-2$ that satisfies the columns condition, then
  > every $r$-coloring of $(\mathbb{Z}^+)^d$ admits a monochromatic non-degenerate solution.

  Under `d = 1` (which satisfies `d ∈ ℤ⁺`), every finite subset `P ⊆ (ℕ+)¹` is degenerate with
  `v = (1)` (`Papers.arxiv_2406_17657.isDegeneratePointSet_of_dim_one`). Consequently, no
  `r`-coloring of `(ℕ+)¹` admits a non-degenerate solution for any matrix `A`.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2406_17657.multidim_rado_dim_one_counterexample` in
  [`MultidimRado.lean`](Papers/arxiv_2406_17657/MultidimRado.lean), taking `d = 1`, `r = 1`, and the `1 × 3` Schur matrix
  `A = [1, 1, -1]` (rank `1 ≤ 3 - 2`, satisfying `Papers.arxiv_2406_17657.ColumnsCondRenumbered`).
- **Formalized statement**: `Papers.arxiv_2406_17657.multidim_rado_theorem` in
  [`MultidimRado.lean`](Papers/arxiv_2406_17657/MultidimRado.lean) requires `2 ≤ d` (and `ℓ + 2 ≤ k`).

### 2. Quantifier Scope in Rado's Theorem

- **Source location**: `MultidimRadoAIC.tex`, Theorem
  `\label{RadoFullThm}` (lines 184–187), `arXiv:2406.17657v1`.
- **Note**: The theorem states:
  > Let $r \in \mathbb{Z}^+$ and let $A\mathbf{v} = \mathbf{0}$ be a system of equations, where
  > $A$ is a matrix with integer coefficients. Any $r$-coloring of $\mathbb{Z}^+$ admits a
  > monochromatic solution to the system if and only if $A$ satisfies the columns condition.

  Placing `r ∈ ℤ⁺` outside the biconditional yields a false equivalence for fixed `r`: at `r = 1`,
  every `1`-coloring of `ℕ+` is constant and admits the solution `(x₁, x₂) = (1, 2)` to
  `2x₁ - x₂ = 0`, even though `A = [2, -1]` fails Rado's columns condition.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2406_17657.rado_theorem_fixed_r_counterexample` in
  [`MultidimRado.lean`](Papers/arxiv_2406_17657/MultidimRado.lean), exhibiting `r = 1` and `A = [2, -1]`.
- **Amended statements**: `Papers.arxiv_2406_17657.rado_theorem_of_columnsCond` (fixed-`r`
  sufficiency for `1 ≤ r`) and `Papers.arxiv_2406_17657.rado_theorem` (full biconditional with
  `∀ r ≥ 1` inside the equivalence) in [`Defs.lean`](Papers/arxiv_2406_17657/Defs.lean).

## Source & Attribution

- **Title**: *A Multidimensional Rado Theorem*
- **Author(s)**: Aaron Robertson
- **Copyright**: Copyright © 2026 Aaron Robertson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17657 (`arXiv:2406.17657v1`); DOI: https://doi.org/10.1016/j.aam.2026.103050; Advances in Applied Mathematics (Rank #207)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification

Build and check the umbrella module from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2406_17657'
```
