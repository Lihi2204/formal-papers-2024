# Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional Sparse Data (`arXiv:2410.15231`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statements in Vartan Choulakian's *"Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional Sparse Data"* (`arXiv:2410.15231`, compiled TeX `GeoRobTSVDneg.tex`) that fail as stated without additional hypotheses, together with formally verified counterexamples and adjusted formulations in `Papers.arxiv_2410_15231`.

---

### 1. Section 3, Eq (4) — Hypothesis for Strict Euclidean Pythagorean Failure

- **Compiled Location**: Section 3 (*Pythagorean Theorem*), Eq (4), lines 282–288 of `GeoRobTSVDneg.tex`.
- **Statement in Paper**: For any two linearly independent non-orthogonal vectors $\mathbf{y}$ and $\mathbf{z}$,
  $$\|\mathbf{y}\|_2^2 \neq \|\mathbf{y} - \mathbf{z}\|_2^2 + \|\mathbf{z}\|_2^2.$$
- **Mathematical Issue**: Since $\|\mathbf{y}\|_2^2 - \|\mathbf{y} - \mathbf{z}\|_2^2 - \|\mathbf{z}\|_2^2 = 2(\mathbf{y} - \mathbf{z})'\mathbf{z}$, equality holds whenever $(\mathbf{y} - \mathbf{z})'\mathbf{z} = 0$, which is compatible with $\mathbf{y}$ and $\mathbf{z}$ being linearly independent and non-orthogonal ($\mathbf{y}'\mathbf{z} = \|\mathbf{z}\|_2^2 \neq 0$).
- **Counterexample**: For $\mathbf{y} = (1, 1)'$ and $\mathbf{z} = (1, 0)'$, $\mathbf{y}$ and $\mathbf{z}$ are linearly independent, $\mathbf{y}'\mathbf{z} = 1 \neq 0$, and $\|\mathbf{y}\|_2^2 = 2 = 1 + 1 = \|\mathbf{y} - \mathbf{z}\|_2^2 + \|\mathbf{z}\|_2^2$ (proved in `erratum_eq4_counterexample` in [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean)).
- **Formalization**: $\|\mathbf{y}\|_2^2 \neq \|\mathbf{y} - \mathbf{z}\|_2^2 + \|\mathbf{z}\|_2^2$ holds if and only if $(\mathbf{y} - \mathbf{z})'\mathbf{z} \neq 0$ (proved in `eq4_l2_ne_pythagorean_iff` in [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean)).

---

### 2. Section 4.1, Corollary 1 — Strict Triangle Inequality for Taxicab Projections

- **Compiled Location**: Section 4.1 (*Regression by $l_1$-norm projection operator*), Corollary 1 and its proof, lines 388–441 of `GeoRobTSVDneg.tex`.
- **Statement in Paper**: Whenever $\mathbf{x}, \mathbf{y} \in l_1^n$ are linearly independent and $\mathbf{y} - \widehat{\mathbf{y}}_{l1proj} \neq \mathbf{0}$ (where $\widehat{\mathbf{y}}_{l1proj} = \frac{\operatorname{sgn}(\mathbf{x})'\mathbf{y}}{\|\mathbf{x}\|_1}\mathbf{x}$), strict inequality holds in Eq (6):
  $$\|\mathbf{y}\|_1 < \|\widehat{\mathbf{y}}_{l1proj}\|_1 + \|\mathbf{y} - \widehat{\mathbf{y}}_{l1proj}\|_1.$$
- **Mathematical Issue**: By Proposition 1 (Eq (5)), equality holds if and only if $\widehat{y}_{l1proj}(i)$ lies between $0$ and $y_i$ for every coordinate $i$. Two edge cases overlooked in the proof allow this even for linearly independent vectors with nonzero residual:
  1. When $\operatorname{sgn}(\mathbf{x})'\mathbf{y} = 0$ (not covered by Case a or the subcases $\alpha_{l1proj} < 0$ and $\alpha_{l1proj} > 0$ of Case b), $\widehat{\mathbf{y}}_{l1proj} = \mathbf{0}$ and $\|\mathbf{y}\|_1 = 0 + \|\mathbf{y} - \mathbf{0}\|_1$.
  2. When some coordinate $x_i = 0$ while $y_i \neq 0$, $\widehat{y}_{l1proj}(i) = 0$ lies between $0$ and $y_i$, so Case b's sign-reversal argument can occur on a zero coordinate of $\mathbf{x}$.
- **Counterexamples**:
  - Full-support witness: $\mathbf{x} = (1, 1)'$ and $\mathbf{y} = (1, -1)'$ are linearly independent with all entries nonzero and $\mathbf{y} - \widehat{\mathbf{y}}_{l1proj} = \mathbf{y} \neq \mathbf{0}$, yet $\|\mathbf{y}\|_1 = 2 = 0 + 2 = \|\widehat{\mathbf{y}}_{l1proj}\|_1 + \|\mathbf{y} - \widehat{\mathbf{y}}_{l1proj}\|_1$ (`erratum_corollary1_counterexample_nonzero` in [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean)).
  - Zero-coordinate witness with $\operatorname{sgn}(\mathbf{x})'\mathbf{y} \neq 0$: $\mathbf{x} = (1, 0)'$ and $\mathbf{y} = (2, 1)'$ are linearly independent with $\operatorname{sgn}(\mathbf{x})'\mathbf{y} = 2 \neq 0$ and $\widehat{\mathbf{y}}_{l1proj} = (2, 0)'$, yet $\|\mathbf{y}\|_1 = 3 = 2 + 1 = \|\widehat{\mathbf{y}}_{l1proj}\|_1 + \|\mathbf{y} - \widehat{\mathbf{y}}_{l1proj}\|_1$ (`erratum_corollary1_counterexample_zero_coord` in [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean)).
- **Formalization**: Strict inequality holds if and only if $\widehat{y}_{l1proj}(i) \notin [0, y_i]$ (or $[y_i, 0]$) for at least one coordinate $i$ (`corollary1_repaired_iff` in [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean)). Under the additional hypotheses that all coordinates of $\mathbf{x}$ and $\mathbf{y}$ are nonzero and $\operatorname{sgn}(\mathbf{x})'\mathbf{y} \neq 0$, strict inequality always holds (`corollary1_repaired_of_all_ne_zero` in [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean)).

---

### 3. Section 6.1, Item (a) — Monotonicity of Stepwise TSVD Dispersion Values

- **Compiled Location**: Section 6.1 (*SVD and TSVD*), Item (a), lines 734–738 of `GeoRobTSVDneg.tex`.
- **Statement in Paper**: In a stepwise rank-$k$ Taxicab SVD ($\delta_\alpha = \|\mathbf{X}_\alpha\|_{\infty \to 1}$ with rank-1 deflation $\mathbf{X}_{\alpha+1} = \mathbf{X}_\alpha - \mathbf{a}_\alpha \mathbf{b}_\alpha' / \delta_\alpha$), the dispersion values are ordered:
  $$\delta_1 \geq \delta_2 \geq \cdots \geq \delta_k > 0.$$
- **Mathematical Issue**: Unlike the spectral norm $\|\cdot\|_{2 \to 2}$ under orthogonal rank-1 deflation, the Grothendieck norm $\|\cdot\|_{\infty \to 1}$ can strictly increase after subtracting a rank-1 TSVD component.
- **Counterexample**: For the $2 \times 2$ symmetric matrix
  $$\mathbf{X} = \begin{pmatrix} 3 & 1 \\ 1 & -3 \end{pmatrix},$$
  $\delta_1 = \|\mathbf{X}\|_{\infty \to 1} = 6$, and every step-1 transition maximizer $(\mathbf{a}_1, \mathbf{b}_1)$ yields a rank-1 residual $\mathbf{X}_2$ with $\delta_2 = \|\mathbf{X}_2\|_{\infty \to 1} = \frac{20}{3} > 6 = \delta_1$ (proved in `erratum_tsvd_ordering_counterexample` in [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean)).

---

### 4. Section 6.1, Eq (21) — Strict Inequality in the Entrywise $l_1$ Dispersion Bound

- **Compiled Location**: Section 6.1 (*SVD and TSVD*), Eq (21), lines 826–829 of `GeoRobTSVDneg.tex`.
- **Statement in Paper**: For a rank-$k$ TSVD with $k > 1$,
  $$\|\mathbf{X}\|_1 = \sum_{i,j} |x_{ij}| < \sum_{\alpha=1}^k \delta_\alpha \quad \text{for } k > 1 \text{ by Corollary 1}.$$
- **Mathematical Issue**: Applying the triangle inequality to $\mathbf{X} = \sum_{\alpha=1}^k \mathbf{a}_\alpha \mathbf{b}_\alpha' / \delta_\alpha$ yields the non-strict inequality $\|\mathbf{X}\|_1 \leq \sum_{\alpha=1}^k \delta_\alpha$. Because Corollary 1 admits equality cases (Note 2 above), the rank-1 components can have disjoint supports (or non-opposing signs), making equality hold even when $k > 1$, $\delta_1 \geq \cdots \geq \delta_k > 0$, and every entry of $\mathbf{X}$ is nonzero.
- **Counterexample**: For
  $$\mathbf{X} = \begin{pmatrix} 5 & 5 \\ 5 & 5 \\ 1 & -1 \end{pmatrix},$$
  $\operatorname{rank}(\mathbf{X}) = 2$, all six entries of $\mathbf{X}$ are nonzero, and $\mathbf{X}$ admits an ordered TSVD with $\delta_1 = 20$ and $\delta_2 = 2$ (supported on disjoint row blocks), so $\|\mathbf{X}\|_1 = 22 = 20 + 2 = \delta_1 + \delta_2$ (proved in `erratum_eq21_strict_counterexample` in [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean)).
- **Formalization**: $\|\mathbf{X}\|_1 \leq \sum_{\alpha=1}^k \delta_\alpha$ holds unconditionally for any TSVD (`eq21_l1_mat_le` in [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean)), and strict inequality $\|\mathbf{X}\|_1 < \sum_{\alpha=1}^k \delta_\alpha$ holds for $k \geq 2$ under full support on the leading rank-1 factors, i.e., when every entry of $\mathbf{a}_1$ and $\mathbf{b}_1$ is nonzero (`∀ i, D.a 0 i ≠ 0` and `∀ j, D.b 0 j ≠ 0`, proved in `eq21_l1_mat_lt_of_all_ne_zero` in [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean)).

---

### 5. Section 6.2, Eq (23) — Normalization in $l_{1\min}$-SVD Transition Equations

- **Compiled Location**: Section 6.2 (*SVD and $l_{1\min}$-SVD*), Item (c), Eq (23), lines 867–875 of `GeoRobTSVDneg.tex`.
- **Statement in Paper**: Writing the rank-1 step as $\mathbf{X}_{\alpha+1} = \mathbf{X}_\alpha - \mathbf{a}_\alpha \mathbf{b}_\alpha' / \delta_\alpha$ (Eq (22)), the transition formulas are given as
  $$a_\alpha(i) = \arg\min_\theta \|\mathbf{X}_\alpha(i,) - \theta \mathbf{b}_\alpha\|_1, \qquad b_\alpha(j) = \arg\min_\theta \|\mathbf{X}_\alpha(,j) - \theta \mathbf{a}_\alpha\|_1, \qquad \delta_\alpha^2 = \|\mathbf{a}_\alpha\|_1 \|\mathbf{b}_\alpha\|_1.$$
- **Mathematical Issue**: In Eq (22), the rank-1 approximation is $\frac{1}{\delta_\alpha}\mathbf{a}_\alpha \mathbf{b}_\alpha'$, whereas $\arg\min_\theta \|\mathbf{X}_\alpha(i,) - \theta \mathbf{b}_\alpha\|_1$ fits $\mathbf{X}_\alpha(i,) \approx a_\alpha(i)\mathbf{b}_\alpha$ without the $1/\delta_\alpha$ scale factor. Requiring $\mathbf{X} = \frac{1}{\delta_1}\mathbf{a}_1 \mathbf{b}_1'$ simultaneously with unscaled minimizers $a_1(i) = \arg\min_\theta \|\mathbf{X}(i,) - \theta \mathbf{b}_1\|_1$ forces both $a_1(i) b_1(j) / \delta_1 = x_{ij}$ and $a_1(i) b_1(j) = x_{ij}$, which is inconsistent whenever $\mathbf{X} \neq \mathbf{0}$ and $\delta_1 \neq 1$.
- **Counterexample**: For the rank-1 matrix $\mathbf{X} = \operatorname{Diag}(9, 0)$, any solution to $\mathbf{X} = \frac{1}{\delta_1}\mathbf{a}_1 \mathbf{b}_1'$ with $\delta_1^2 = \|\mathbf{a}_1\|_1 \|\mathbf{b}_1\|_1$ requires $\delta_1 = 3$ and $a_1(1) b_1(1) = 27$, whereas unscaled $l_1$-regression of row 1 on $\mathbf{b}_1$ requires $a_1(1) b_1(1) = 9$ (proved in `erratum_eq23_inconsistent` in [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean)).
- **Formalization**: Either omit the $1/\delta_\alpha$ factor in Eq (22) (so $\mathbf{X}_{\alpha+1} = \mathbf{X}_\alpha - \mathbf{a}_\alpha \mathbf{b}_\alpha'$, as used in Section 6.3 Example 4(a)), or scale the $l_{1\min}$-regression objective to $\min_\theta \|\mathbf{X}_\alpha(i,) - (\theta / \delta_\alpha)\mathbf{b}_\alpha\|_1$ (formalized in `IsL1MinSVD` in [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean)).

## Source & Attribution

- **Title**: *Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional Sparse Data*
- **Author(s)**: Vartan Choulakian
- **Copyright**: Copyright © 2026 Vartan Choulakian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15231 (`arXiv:2410.15231v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Vartan Choulakian's paper *"Geometric Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional Sparse Data"* (`arXiv:2410.15231`, compiled source `GeoRobTSVDneg.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2410_15231` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PiLp`, `EuclideanSpace ℝ (Fin d)`, `Matrix`, `Matrix.CompactSVD`, `Real.sign`, `Set.uIcc`, `MeasureTheory.volume`, `Real.Gamma`, and `Stirling`).

## Module Map

| Module | Paper Coverage | Key Definitions & Theorems |
|:--- |:--- |:--- |
| [`Papers/arxiv_2410_15231.lean`](Papers/arxiv_2410_15231/) | Root export | Re-exports all five submodules of `Papers.arxiv_2410_15231`. |
| [`LpProjections.lean`](Papers/arxiv_2410_15231/LpProjections.lean) | Sections 2, 3, 4 | `l1Dual`, `l2Dual`, `l1Proj`, `l2Proj`, `lemma1_a_l2`, `lemma1_a_l1`, `lemma1_b_l2`, `lemma1_b_l1`, `gramSchmidtL2`, `gramSchmidtL1`, `example1_l1_lowerTriangular`, `example1_l2_diagonal`, `eq3_l2_pythagorean_iff`, `eq4_l2_ne_pythagorean_iff`, `erratum_eq4_counterexample`, `example2_case_a`, `example2_case_b`, `prop1_taxicab_pythagorean_iff`, `prop1_taxicab_pythagorean_orthant_iff`, `l1VecNorm_l1Proj`, `erratum_corollary1_counterexample_nonzero`, `erratum_corollary1_counterexample_zero_coord`, `corollary1_repaired_iff`, `corollary1_repaired_of_all_ne_zero`, `eq12_l1VecNorm_sub_smul`, `exists_isL1MinCoeff_eq_div`, `corollary2_l1min`. |
| [`MatrixNorms.lean`](Papers/arxiv_2410_15231/MatrixNorms.lean) | Sections 6.0, 6.1 | `l1MatNorm`, `l2MatNorm`, `spectralMatNorm`, `grothendieckMatNorm`, `l2MatNorm_eq_frobeniusNorm`, `exists_spectralMatNorm_attained_bilinear`, `spectralMatNorm_eq_sSup_bilinear`, `exists_grothendieckMatNorm_corners`, `grothendieckMatNorm_eq_max_right`, `grothendieckMatNorm_eq_max_left`, `grothendieckMatNorm_eq_sSup_bilinear`, `exists_tsvd_step_transition`. |
| [`GardnerExample.lean`](Papers/arxiv_2410_15231/GardnerExample.lean) | Section 5 | `gardnerA`, `gardnerC`, `gardnerModC`, `example3_eq14_euclidean_iff`, `example3_eq14_euclidean_not_linearIndependent`, `example3_eq14_taxicab_iff`, `example3_eq14_taxicab_rect_iff`, `example3_eq14_taxicab_infinite`, `gardner_norms`, `gardner_eucl_proj`, `gardner_l1proj`, `gardner_l1min`, `gardnerMod_norms`, `gardnerMod_eucl_proj`, `gardnerMod_l1proj`, `gardnerMod_l1min`. |
| [`StepwiseSVDs.lean`](Papers/arxiv_2410_15231/StepwiseSVDs.lean) | Section 6 | `StepwiseDecomposition`, `IsOrderedSVD`, `IsTaxicabSVD`, `IsL1MinSVD`, `exists_isOrderedSVD`, `exists_isTaxicabSVD`, `eq19_l2_proj_col`, `eq19_l1_proj_col`, `eq20_l2_col_energy`, `eq20_l2_row_energy`, `eq20_l2_frobenius`, `eq21_l1_col_le`, `eq21_l1_row_le`, `eq21_l1_mat_le`, `eq21_l1_mat_lt_of_all_ne_zero`, `erratum_tsvd_ordering_counterexample`, `erratum_eq21_strict_counterexample`, `erratum_eq23_inconsistent`, `example4a_svd_and_l1minSVD`, `example4a_loss_ge_one`, `example4a_loss_attained`, `example4b_tsvd`. |
| [`HighDimGeometry.lean`](Papers/arxiv_2410_15231/HighDimGeometry.lean) | Section 7 | `hypercube`, `hypersphereBall`, `ballToCubeRatio`, `volume_hypercube_eq`, `hypercube_volume_tendsto_atTop`, `hypercube_volume_eq_one`, `hypercube_volume_tendsto_zero`, `volume_hypersphereBall_eq`, `stirling_gamma_real_isEquivalent`, `tendsto_ballToCubeRatio_zero`, `tendsto_volume_hypersphereBall_zero`, `abs_ballToCubeRatio_three_sub_approx`, `abs_ballToCubeRatio_seven_sub_approx`, `tendsto_hypercube_collar_ratio_one`, `tendsto_hypercube_outside_ball_ratio_one`, `exists_isCornerVec_dotProduct_eq_l1VecNorm`, `tendsto_hypersphereThinShell_volume_ratio_one`, `corner_sparse_l2_cosine_eq`, `corner_sparse_l1_cosine_eq`, `tendsto_arccos_sqrt_div_atTop`, `l2Proj_sparsePrefixVec_norm_ratio_le`, `isL1MinCoeff_sparsePrefixVec_norm_ratio_le`, `l1Proj_corner_of_orthant`, `volume_hypercube_orthant_eq`. |

## Formalization Context

Five statements in `arXiv:2410.15231` require additional hypotheses to hold in full generality; each is documented with a formal counterexample and sharp amended theorem in `## Formalization Notes`:

1. **Section 3, Eq (4)**: Non-orthogonality of linearly independent `y, z` does not imply `‖y‖₂² ≠ ‖y - z‖₂² + ‖z‖₂²` (the exact condition is `(y - z) ⬝ᵥ z ≠ 0`; see `erratum_eq4_counterexample` and `eq4_l2_ne_pythagorean_iff`).
2. **Section 4.1, Corollary 1**: Linear independence of `x, y` and `y - ŷ_{l1proj} ≠ 0` do not imply strict inequality `‖y‖₁ < ‖ŷ_{l1proj}‖₁ + ‖y - ŷ_{l1proj}‖₁` when `sgn(x) ⬝ᵥ y = 0` or when a coordinate vanishes (see `erratum_corollary1_counterexample_nonzero`, `erratum_corollary1_counterexample_zero_coord`, `corollary1_repaired_iff`, and `corollary1_repaired_of_all_ne_zero`).
3. **Section 6.1, Item (a)**: Stepwise TSVD dispersion values `δ_α` need not satisfy `δ_1 ≥ δ_2 ≥ ⋯ ≥ δ_k` (see `erratum_tsvd_ordering_counterexample`).
4. **Section 6.1, Eq (21)**: For `k > 1`, `‖X‖₁ ≤ ∑_{α=1}^k δ_α` holds generally, whereas strict inequality `<` can fail even when all entries of `X` are nonzero and `δ` is antitone (see `erratum_eq21_strict_counterexample`, `eq21_l1_mat_le`, and `eq21_l1_mat_lt_of_all_ne_zero`).
5. **Section 6.2, Eq (23)**: Combining `X = a_1 b_1ᵀ / δ_1` with unscaled coordinate `l_1`-regressions and `δ_1² = ‖a_1‖₁ ‖b_1‖₁` is inconsistent whenever `X ≠ 0` and `δ_1 ≠ 1` (see `erratum_eq23_inconsistent`).

## Verification

The formalization builds cleanly with zero `sorry`s and depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_15231
lake exe axioms --module Papers.arxiv_2410_15231
```
