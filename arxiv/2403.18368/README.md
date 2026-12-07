# `arxiv-2403.18368` — The Mercer–Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Eyal Neuman and Sturmius Tuschmann, *The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*, *Positivity* **29**, 35 (2025), DOI `10.1007/s11117-025-01123-1` (`arXiv:2403.18368`, source in `mercer-young.tex`).

## Formalization Notes

Source inspected: `mercer-young.tex` (Eyal Neuman and Sturmius Tuschmann, *The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*, *Positivity* **29**, 35 (2025), `arXiv:2403.18368`). All theorem statements in the paper (Theorem 1.1, Theorem 1.2, Remark, Lemma 2.1) hold unconditionally; one intermediate proof step in Section 2 requires a localized convergence statement on non-compact domains.

### 1. Proof-Step Discrepancy: Uniform Convergence on Non-Compact $X \times X$ in Case 1 (`mercer-young.tex`, Section 2, lines 423–426)

#### Source Statement
In the Case 1 proof of `(i) ⇒ (iii)` for Theorem 1.2 (`mercer-young.tex`, lines 423–426, equation (2.15)), the paper assumes that $X$ is a separable metric space equipped with a finite Borel measure $\mu$ of support $X$, and that $K : X \times X \to \mathbb{R}^{N \times N}$ is bounded, continuous, symmetric ($K(x, y) = K(y, x)^\top$), and positive definite. Citing Theorem 4.1 and Theorem A.1 of De Vito, Umanità, and Villa (2013), the proof writes:

$$K_{\ell m}(x, y) = \sum_{k \in I} \sigma_k \overline{\varphi_k^\ell(x)} \varphi_k^m(y), \qquad \text{for all } (x, y) \in X \times X, \ \ell, m \in \{1, \dots, N\},$$

and states *"where the series converges uniformly on $X \times X$"*.

#### Note
Without compactness of $X$, the Mercer series need **not** converge uniformly on all of $X \times X$ (De Vito–Umanità–Villa Theorem 4.1 establishes uniform convergence on compact subsets of $X \times X$, together with pointwise convergence on $X \times X$). Note that the remainder of the Case 1 calculation in `mercer-young.tex` (lines 427–464) relies only on pointwise equality and dominated/Fubini interchange, so the proof of Theorem 1.2 remains unaffected once global uniform convergence is replaced by pointwise convergence.

#### Lean Counterexample
In `Papers/arxiv_2403_18368/MercerExpansionErratum.lean`:
- Take $X = \mathbb{R}$, $N = 1$, and $\mu = \mathrm{gaussianReal}\ 0\ 1$ (a Borel probability measure on $\mathbb{R}$ with `IsFiniteMeasure` and $\mathrm{support}(\mu) = \mathbb{R}$, proved in `Papers.arxiv_2403_18368.gaussianReal_zero_one_isFiniteMeasure` and `Papers.arxiv_2403_18368.gaussianReal_zero_one_support_eq_univ`).
- Define $K(x, y) = \sum_{n=0}^{\infty} \psi(x - (n + 1))\,\psi(y - (n + 1))$ with $\psi(t) = \max(0, 1 - 4|t|)$, lifted to $1 \times 1$ matrices as `Papers.arxiv_2403_18368.erratumMatrixKernel`. This kernel satisfies every hypothesis of Case 1 (`continuous_erratumMatrixKernel`, `isBoundedMatrixKernel_erratumMatrixKernel`, `isSymmMatrixKernel_erratumMatrixKernel`, `isPosDefRealMatrixKernel_erratumMatrixKernel`).
- `Papers.arxiv_2403_18368.not_uniformly_convergent_mercer_series_erratumMatrixKernel` proves that for *any* index type $I$, *any* family of continuous functions $\varphi_k \in C(\mathbb{R}, \mathbb{C})$ with $\|\varphi_k\|_{L^2(\mu)} \le 1$, *any* $\sigma_k > 0$ satisfying the eigenfunction equation $\int_{\mathbb{R}} K(x, y) \varphi_k(y)\, d\mu(y) = \sigma_k \varphi_k(x)$, and *any* finite subset $F \subseteq I$, there exists $x \in \mathbb{R}$ such that
  $$\left| K_{00}(x, x) - \sum_{k \in F} \sigma_k \overline{\varphi_k(x)} \varphi_k(x) \right| \ge \frac{1}{2},$$
  because at $x = m + 1$ Cauchy–Schwarz bounds $|\sigma_k \varphi_k(m+1)|^2 \le \mu([m + 3/4, m + 5/4]) \to 0$ as $m \to \infty$ while $K_{00}(m + 1, m + 1) = 1$.

#### Sharp Amended Statements
In `Papers/arxiv_2403_18368/MercerExpansionErratum.lean` and `Papers/arxiv_2403_18368/IntegralPositivity.lean`:
- `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix` (and scalar `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_scalar`) proves the sharp Mercer expansion under the exact Case 1 hypotheses: there exist a countable index type $I$, positive eigenvalues $\sigma_k > 0$, and continuous $L^2$-orthonormal eigenfunctions $\varphi_k \in C(X, \mathbb{R}^N)$ such that the Mercer series converges **pointwise** everywhere on $X \times X$ and **uniformly on $S \times S$ for every compact subset $S \subseteq X$**.
- `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix_compact` establishes global uniform convergence on $X \times X$ under the additional compactness hypothesis `[CompactSpace X]`.
- `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel_of_isFiniteMeasure` proves Case 1 of `(i) ⇒ (iii)` unconditionally under standard Lean axioms without requiring uniform convergence on $X \times X$.

## Source & Attribution

- **Title**: *The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*
- **Author(s)**: Eyal Neuman, Sturmius Tuschmann
- **Copyright**: Copyright © 2025 Eyal Neuman, Sturmius Tuschmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18368 (`arXiv:2403.18368v2`); DOI: https://doi.org/10.1007/s11117-025-01123-1; Positivity 29, 35 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal results in the compiled paper—Theorem 1.1, Theorem 1.2, its accompanying compact-interval Remark (Remark 1.3), Lemma 2.1, and the full Section 2 proof constructions—are formalized unconditionally under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

- The three-way real equivalences in Theorem 1.2 (`mercerYoung_matrix_tfae`) and Theorem 1.1 (`mercerYoung_compactInterval_tfae`) are proved without assuming kernel symmetry $K(x, y) = K(y, x)^\top$, strictly generalizing the stated hypotheses; symmetry is included where required for complex positive definiteness (`mercerYoung_matrix_four_way_tfae`, Lemma 2.1) and the spectral Mercer expansion (`exists_countable_mercer_expansion_matrix`).
- Theorem 1.1 (`mercerYoung_compactInterval_tfae` and `mercerYoung_compactInterval_subtype_tfae`) makes explicit the standard non-degeneracy hypothesis $a < b$ for compact intervals $[a, b] \subset \mathbb{R}$, matching the full-support hypothesis in the paper's Remark and verified sharp by `compactInterval_self_sharpness_witness`.
- The narrative applications discussion in Section 1 (potential theory equilibrium energy, stochastic/deterministic control ill-posedness, kernel least-squares estimation, and numerical PDEs) contains no formal theorem environments in the source and is outside formalization scope.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2403.18368.lean` | Re-export umbrella for all five modules. |
| `Papers/arxiv-2403.18368/MatrixKernels.lean` | Matrix-valued kernel predicates (`IsSymmMatrixKernel`, `IsBoundedMatrixKernel`, `IsPosDefRealMatrixKernel`, `IsPosDefComplexMatrixKernel`), integral positivity predicates (`IsIntegrallyPosDefContinuous`, `IsIntegrallyPosDefL1`), Lemma 2.1 (`isPosDefRealMatrixKernel_iff_complex`), Frobenius bounds, product-measure integrability, and `Lp` / `EuclideanSpace` bridges. |
| `Papers/arxiv-2403.18368/UrysohnCutoff.lean` | Distinct-point reduction, `[0, 1]`-valued Urysohn metric-ball cutoffs (`urysohnBallCutoff`), closed-ball right-continuity, cutoff vector integral decompositions, and the `(ii) ⇒ (i)` implication (`isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous`). |
| `Papers/arxiv-2403.18368/IntegralPositivity.lean` | Product-measure moment proof for Case 1 (finite Borel measures) and monotone open exhaustion + dominated convergence for Case 2 (locally finite Borel measures on separable metric spaces), proving `(i) ⇒ (iii)` (`isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel`). |
| `Papers/arxiv-2403.18368/MercerYoung.lean` | Theorem 1.2 (`mercerYoung_matrix_tfae`, `mercerYoung_matrix_four_way_tfae`) and interface corollaries, `scalarLiftMatrix` specialization to compact intervals `[a, b]` (`mercerYoung_compactInterval_subtype_tfae`, `mercerYoung_compactInterval_tfae`), and non-compact `2 × 2` and sharpness witnesses. |
| `Papers/arxiv-2403.18368/MercerExpansionErratum.lean` | Counterexample on `(ℝ, gaussianReal 0 1)` refuting global uniform convergence of the Case 1 Mercer series on non-compact `X × X` (`not_uniformly_convergent_mercer_series_erratumMatrixKernel`), together with the sharp pointwise and compact-subset-uniform Mercer expansions (`exists_countable_mercer_expansion_scalar`, `exists_countable_mercer_expansion_matrix`, `exists_countable_mercer_expansion_matrix_compact`). |

## Source Correspondence Table

| Source item (`mercer-young.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (lines 132–148) | `Papers.arxiv_2403_18368.mercerYoung_compactInterval_tfae`, `Papers.arxiv_2403_18368.mercerYoung_compactInterval_subtype_tfae` | Non-degenerate interval $a < b$; generalizes by omitting kernel symmetry. |
| Section 1, Theorem 1.2 (lines 150–166) | `Papers.arxiv_2403_18368.mercerYoung_matrix_tfae`, `Papers.arxiv_2403_18368.mercerYoung_matrix_four_way_tfae`, `Papers.arxiv_2403_18368.mercerYoung_matrix_openPos_tfae`, `Papers.arxiv_2403_18368.mercerYoung_matrix_frobenius_tfae`, `Papers.arxiv_2403_18368.mercerYoung_matrix_lp_tfae`, `Papers.arxiv_2403_18368.mercerYoung_matrix_euclidean_tfae` | Full separable metric space & locally finite full-support Borel measure; 3-way form omits symmetry, 4-way form adds complex PSD under symmetry. |
| Section 1, Remark 1.3 (lines 167–169) | `Papers.arxiv_2403_18368.scalarLiftMatrix`, `Papers.arxiv_2403_18368.mercerYoung_compactInterval_subtype_tfae` | Derives the `[a, b]` Lebesgue specialization directly from Theorem 1.2 with `N = 1`. |
| Section 2, equations (1.1), (2.1) | `Papers.arxiv_2403_18368.IsPosDefRealMatrixKernel`, `Papers.arxiv_2403_18368.IsPosDefComplexMatrixKernel` | Real and complex matrix-kernel positive definiteness predicates. |
| Section 2, equations (1.2), (1.3) | `Papers.arxiv_2403_18368.IsIntegrallyPosDefContinuous`, `Papers.arxiv_2403_18368.IsIntegrallyPosDefL1`, `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_of_isIntegrallyPosDefL1` | Integral positive definiteness predicates and trivial `(iii) ⇒ (ii)` implication. |
| Section 2, Lemma 2.1 (lines 248–265) | `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff_complex` | Proved on arbitrary types `X` and dimensions `N : ℕ` under `IsSymmMatrixKernel K`. |
| Section 2, `(ii) ⇒ (i)` ((2.2)–(2.13), lines 273–407) | `Papers.arxiv_2403_18368.exists_injective_quadForm_eq`, `Papers.arxiv_2403_18368.urysohnBallCutoff`, `Papers.arxiv_2403_18368.urysohnCutoffVec`, `Papers.arxiv_2403_18368.integral_integral_quadForm_urysohnCutoffVec`, `Papers.arxiv_2403_18368.abs_sum_integral_sdiff_quadForm_urysohnCutoffVec_le`, `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous` | Faithful Urysohn cutoff construction and closed-ball right-continuity limit. |
| Section 2, `(i) ⇒ (iii)` Case 1 & Case 2 (lines 409–491) | `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel_of_isFiniteMeasure`, `Papers.arxiv_2403_18368.exists_monotone_open_covering_measure_lt_top`, `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel`, `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix` | Proved directly under standard Lean axioms; see `## Formalization Notes` for the Case 1 uniform-convergence proof-step note. |
