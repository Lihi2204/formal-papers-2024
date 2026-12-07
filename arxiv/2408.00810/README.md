# Formalization of `arXiv:2408.00810`: *$p$-adic Equiangular Lines and $p$-adic van Lint–Seidel Relative Bound*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancy 1: Degenerate $\gamma = 1$ Case in the Real Gerzon Universal Bound (Theorem 2.11)

1. **Exact Source Location**:
   - `P-ADIC_EQUIANGULAR.tex`, Section 1, lines 97–100 (definition of real $\gamma$-equiangular lines) and Section 2, Theorem 2.11 (`\label{GBT}`, **Gerzon Universal Bound**, lines 315–322).
   - Lines 97–100 define: *"Let $d \in \mathbb{N}$ and $\gamma \in [0, 1]$. Recall that a collection $\{\tau_j\}_{j=1}^n$ of unit vectors in $\mathbb{R}^d$ is said to be **$\gamma$-equiangular lines** if $|\langle \tau_j, \tau_k \rangle| = \gamma, \quad \forall 1 \le j, k \le n, j \ne k$."*
   - Lines 315–322 state: *"Let $\{\tau_j\}_{j=1}^n$ be a collection of $\gamma$-equiangular lines in $\mathbb{R}^d$. Then $n \le \frac{d(d+1)}{2}$."*

2. **Mathematical Explanation of the Counterexample**:
   - Because Section 1 permits the boundary parameter $\gamma = 1$ in the closed interval $[0, 1]$ without requiring $\gamma < 1$ or that the spanned one-dimensional subspaces $\mathbb{R}\tau_j$ be pairwise distinct, two antipodal unit vectors in $\mathbb{R}^1$ ($d = 1, n = 2, \gamma = 1$), namely $\tau_1 = (1)$ and $\tau_2 = (-1)$, are distinct unit vectors ($\tau_1 \ne \tau_2$, $\|\tau_1\| = \|\tau_2\| = 1$) satisfying $|\langle \tau_1, \tau_2 \rangle| = |-1| = 1 = \gamma \in [0, 1]$.
   - However, $n = 2 > 1 = \frac{1(1 + 1)}{2} = \frac{d(d + 1)}{2}$, violating the conclusion of Theorem 2.11. (Compare Theorem 2.12 (`\label{PGERZON}`, line 329), where the author explicitly included the corresponding non-collinearity hypothesis $a^2 \neq b$ in the $p$-adic Gerzon bound, and the cited textbook reference S. F. D. Waldron, *An Introduction to Finite Tight Frames* `\cite{WALDRONBOOK}`, where equiangular lines represent distinct one-dimensional subspaces so that $|\langle \tau_j, \tau_k \rangle| = \gamma < 1$ whenever $n \ge 2$.)

3. **Lean 4 counterexample and formalization**:
   - Formalized in `Papers/arxiv_2408_00810/RealEquiangular.lean` inside `namespace Papers.arxiv_2408_00810`:
     - `Papers.arxiv_2408_00810.EuclideanSpace.antipodalUnitLines : Fin 2 → EuclideanSpace ℝ (Fin 1)` (`0 ↦ EuclideanSpace.single 0 1`, `1 ↦ -EuclideanSpace.single 0 1`)
     - `Papers.arxiv_2408_00810.EuclideanSpace.injective_antipodalUnitLines : Function.Injective EuclideanSpace.antipodalUnitLines`
     - `Papers.arxiv_2408_00810.EuclideanSpace.isEquiangularLines_antipodalUnitLines` (certifying `EuclideanSpace.IsEquiangularLines 1 EuclideanSpace.antipodalUnitLines` together with failure of both the `ℕ` and `ℝ` Gerzon bounds at $d = 1, n = 2$)
     - `Papers.arxiv_2408_00810.EuclideanSpace.exists_counterexample_gerzon_at_gamma_one : ∃ d n γ (τ : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective τ ∧ EuclideanSpace.IsEquiangularLines γ τ ∧ ¬ n ≤ d * (d + 1) / 2 ∧ ¬ (n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2`

4. **Sharp Amended Theorems**:
   - Formalized in `Papers/arxiv_2408_00810/RealEquiangular.lean` under both standard mathematical non-degeneracy conditions:
     - **Strict angle bound ($\gamma < 1$)**: `Papers.arxiv_2408_00810.EuclideanSpace.IsEquiangularLines.card_le_choose_of_lt_one` (`hτ : EuclideanSpace.IsEquiangularLines γ τ`, `hγ : γ < 1` $\implies$ `n ≤ d * (d + 1) / 2`) and its real-valued companion `Papers.arxiv_2408_00810.EuclideanSpace.IsEquiangularLines.cast_card_le_choose_of_lt_one` (`(n : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2`).
     - **Pairwise distinct spanned lines ($\mathbb{R}\tau_j \ne \mathbb{R}\tau_k$ for $j \ne k$, valid for all $\gamma \in [0, 1]$ including $n \le 1$ at $\gamma = 1$)**: `Papers.arxiv_2408_00810.EuclideanSpace.IsEquiangularLines.card_le_choose_of_pairwise_span_ne` (`hτ : EuclideanSpace.IsEquiangularLines γ τ`, `hspan : Pairwise fun j k ↦ ℝ ∙ τ j ≠ ℝ ∙ τ k` $\implies$ `n ≤ d * (d + 1) / 2`).

## Source & Attribution

- **Title**: *p-adic Equiangular Lines and p-adic van Lint-Seidel Relative Bound*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2025 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00810 (`arXiv:2408.00810v3`); DOI: https://doi.org/10.4064/ba240825-18-10; Bulletin Polish Acad. Sci. Math. 72 (2024), 103-110
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source file**: `P-ADIC_EQUIANGULAR.tex` (`arXiv:2408.00810`)
- **Root module**: `Papers.arxiv_2408_00810` (`Papers/arxiv_2408_00810.lean`)

## Architecture & Module Map

### Shared Library Results (`PaperLib`)
- `PaperLib/Analysis/EquiangularTightFrame/RelativeBound.lean`:
  - `Matrix.mem_selfAdjointMatricesSubmodule_one`, `Matrix.selfAdjointMatricesSubmoduleOneEquivSym2`, and `Matrix.finrank_selfAdjointMatricesSubmodule_one` ($\dim_K \mathrm{Sym}_d(K) = d(d + 1)/2$ over any field $K$ in arbitrary characteristic, stated on Mathlib's `selfAdjointMatricesSubmodule (1 : Matrix n n K)`).
  - Characteristic-free linear independence of rank-one outer products $v_j v_j^\top$ over any integral domain (`Matrix.linearIndependent_vecMulVec_self_of_dotProduct`), algebraic $d(d + 1)/2$ Gerzon bound (`Matrix.card_le_choose_of_dotProduct_sq_eq`), and sharp real Gerzon bound (`Matrix.IsEquiangular.card_le_choose_of_lt`, `Matrix.IsETF.card_le_choose_real`, `Matrix.IsETF.not_real_card_two_four`, `Matrix.isEquiangular_antipodalFinOneTwoMatrix`).
  - Hermitian Welch trace inequality (`Matrix.welch_sum_norm_inner_sq`), real/complex van Lint–Seidel relative bounds (`Matrix.IsEquiangular.vanLintSeidel_bound`, `Matrix.IsEquiangular.card_le_div_of_lt`), and regular tetrahedron ETF saturation (`Matrix.regularTetrahedronMatrix`, `Matrix.isETF_regularTetrahedronMatrix`).

### Paper Formalization Modules (`Papers/arxiv_2408_00810/`, inside `namespace Papers.arxiv_2408_00810`)
- `Papers/arxiv_2408_00810/RealEquiangular.lean`:
  - **Section 1 inline definition (lines 97–100)**: `Papers.arxiv_2408_00810.EuclideanSpace.IsEquiangularLines` on `Fin n → EuclideanSpace ℝ (Fin d)`.
  - **Theorem 1.2 (`\label{VSTHEOREM}`, lines 106–120)**: `Papers.arxiv_2408_00810.EuclideanSpace.IsEquiangularLines.vanLintSeidel_bound` and `Papers.arxiv_2408_00810.EuclideanSpace.IsEquiangularLines.card_le_div_of_lt_inv_sqrt`.
  - **Theorem 2.11 (`\label{GBT}`, lines 315–322)**: Compiling $\gamma = 1$ disproof (`antipodalUnitLines`, `isEquiangularLines_antipodalUnitLines`, `exists_counterexample_gerzon_at_gamma_one`) and sharp amended bounds (`card_le_choose_of_lt_one`, `cast_card_le_choose_of_lt_one`, `card_le_choose_of_pairwise_span_ne`).
  - **Real saturation witness**: `Papers.arxiv_2408_00810.EuclideanSpace.regularTetrahedronUnitLines` and `isEquiangularLines_regularTetrahedronUnitLines` ($d = 3, n = 4, \gamma = 1/3$).
- `Papers/arxiv_2408_00810/UltrametricHilbert.lean`:
  - **Definition 2.1 (`\label{PADICDEF}`, lines 128–136)**: `Papers.arxiv_2408_00810.NormedSpace.IsPadicHilbertInnerProduct` and `Papers.arxiv_2408_00810.NormedSpace.IsPadicHilbertSpace` over arbitrary ultrametric normed fields and non-Archimedean Banach spaces, derived $K$-bilinearity (`toBilinForm`), standard coordinate non-Archimedean Hilbert spaces (`isPadicHilbertInnerProduct_dotProduct`, `isPadicHilbertSpace_pi`, `norm_pi_eq_sup'`), and negative benchmark witnesses (`not_isPadicHilbertInnerProduct_zero`, `not_isPadicHilbertSpace_real`).
  - **Frame matrices, rank-one operators, and similarity traces**: `Papers.arxiv_2408_00810.Matrix.dotFrameMatrix`, `rankOneOp` ($\tau_j \otimes \tau_j$), `trace_eq_sum_of_toLin'_conj_diagonal`, `trace_mul_self_eq_sum_sq_of_toLin'_conj_diagonal`, `exists_conj_diagonal_iff_exists_eigenbasis`, and `sum_dotProduct_smul_of_orthonormalBasis`.
- `Papers/arxiv_2408_00810/UltrametricBounds.lean`:
  - **Concluding Remark (line 366, non-Archimedean field generalization of Section 2)**: `Papers.arxiv_2408_00810.Matrix.IsUltrametricTightFrame`, `IsUltrametricScaledEquiangularLines`, `IsUltrametricEquiangularLines`, `ultrametric_welch_bound`, `ultrametric_vanLintSeidel_bound` (+ regimes), `IsUltrametricScaledEquiangularLines.vanLintSeidel_bound` (+ regimes), `IsUltrametricEquiangularLines.vanLintSeidel_bound` (+ regimes), `ultrametric_scaledVanLintSeidel_of_tightFrame`, `ultrametric_vanLintSeidel_of_tightFrame`, `ultrametric_scaledWelch_bound`, `ultrametric_unit_welch_bound`, `linearIndependent_rankOneOp`, and `ultrametric_gerzon_bound`.
- `Papers/arxiv_2408_00810/PadicEquiangular.lean`:
  - **Example 2.2 (lines 138–147)**: Standard $p$-adic Hilbert space `Fin d → ℚ_[p]` equipped with Mathlib's canonical `dotProduct` (`a ⬝ᵥ b = ∑ j, a j * b j`) and sup norm `norm_pi_eq_sup'`, certified via `isPadicHilbertInnerProduct_dotProduct` and `isPadicHilbertSpace_pi`.
  - **Definition 2.3 (`\label{EL}`, lines 149–163) & Observations 1–2 (lines 165–175)**: `Papers.arxiv_2408_00810.Padic.frameOp`, `exists_conj_diagonal_iff_exists_eigenbasis`, `sum_dotProduct_smul_of_orthonormalBasis`, `IsTightFrame`, and `IsEquiangularLines`.
  - **Theorem 2.4 (`\label{PE}`, lines 178–194), Corollary 2.5 (lines 211–225), & Theorem 2.6 (lines 227–244)**: `Papers.arxiv_2408_00810.Padic.IsEquiangularLines.vanLintSeidel_bound`, `vanLintSeidel_of_norm_le`, `vanLintSeidel_of_norm_ge`, `vanLintSeidel_of_tightFrame`, `welch_bound`, and `welch_bound_of_one_lt`.
  - **Definition 2.7 (`\label{A}`, lines 246–260), Theorem 2.8 (lines 264–280), Corollary 2.9 (lines 281–295), & Theorem 2.10 (lines 296–313)**: `Papers.arxiv_2408_00810.Padic.IsScaledEquiangularLines`, `IsScaledEquiangularLines.vanLintSeidel_bound` (+ `(i)` and `(ii)`), `scaledVanLintSeidel_of_tightFrame`, `scaledWelch_bound`, and `scaledWelch_bound_of_one_lt`.
  - **Theorem 2.12 (`\label{PGERZON}`, lines 324–365)**: `Papers.arxiv_2408_00810.Padic.rankOneOp`, `Padic.linearIndependent_rankOneOp`, `Padic.gerzon_bound`, and `Padic.gerzon_bound_real`.
- `Papers/arxiv_2408_00810/PadicTetrahedron.lean`:
  - **Intended-domain joint non-vacuity witnesses**:
    1. `Papers.arxiv_2408_00810.Padic.distinctEigPadic3` ($p = 3, d = 2, n = 2, a = 1, \gamma = 1$, non-scalar diagonalizable $S_\tau$ with distinct eigenvalues $18/25 \ne 32/25$, `¬ Padic.IsTightFrame`).
    2. `Papers.arxiv_2408_00810.Padic.padicTetrahedronFamily` ($d = 3, n = 4 > d, a = 3, \gamma = 1$, valid for every prime $p$, with `Padic.padicTetrahedronFamily_two_regime_le` exercising $|a^2 n|_2 < \gamma^2$).
    3. `Papers.arxiv_2408_00810.Padic.unitTetrahedronPadic11` ($p = 11, d = 3, n = 4 > d, a = 1, \gamma = 1 > 0$, constructed via Hensel's lemma on $X^2 - 3$ in $\mathbb{Z}_{11}$, simultaneously satisfying Definitions 2.3 & 2.7, Theorems 2.4, 2.6, 2.8, 2.10, & 2.12, and Corollaries 2.5 & 2.9).
