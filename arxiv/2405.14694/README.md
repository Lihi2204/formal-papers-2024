# Completely Hyperexpansive Operators with Finite Rank Defect Operator and de Branges–Rovnyak Spaces (`arXiv:2405.14694`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor discrepancies and formalization adjustments were identified in the compiled LaTeX source (`CH_operators_and_deBR_spaces.tex`, `arXiv:2405.14694v1`, submitted 2024-05-23) during formalization. Each item is documented below together with the amended statement proved in the formalization (and compiling Lean 4 counterexamples where applicable).

---

### 1. Missing factor of $2$ and constant-symbol case in the $2$-isometry condition in Theorem 1.1

- **Source location**: `CH_operators_and_deBR_spaces.tex`, Section 1, Theorem 1.1 (line 187).
- **Note**: Theorem 1.1 states that $S|_{\mathcal{H}(b)}$ is a $2$-isometry if and only if $b(z) = \frac{c + \gamma z}{1 - \beta z}$ with $1 + |\beta|^2 - |c|^2 - |\gamma|^2 = |\beta + \overline{c}\gamma|$. Two adjustments are required:
  1. In the Pythagorean-mate identity $\rho^2 + |\sigma|^2 = 1 + |\beta|^2 - |c|^2 - |\gamma|^2$ and $\rho \sigma = \beta + \overline{c}\gamma$ ($\rho > 0$), the $2$-isometry condition $\rho = |\sigma|$ gives $(\rho - |\sigma|)^2 = 0$, i.e., $\rho^2 + |\sigma|^2 = 2\rho|\sigma| = 2|\beta + \overline{c}\gamma|$, so the right-hand side carries a factor of $2$.
  2. When $b$ is constant ($b(z) = c_0$ with $|c_0| < 1$), $S^* b = 0$, so $\Delta_{S|_{\mathcal{H}(b)}} = 0$ and $S|_{\mathcal{H}(b)}$ is an isometry (hence a $2$-isometry), whereas $1 + |\beta|^2 - |c|^2 - |\gamma|^2 = 2|\beta + \overline{c}\gamma|$ fails (for $c = c_0, \gamma = \beta = 0$, $1 - |c_0|^2 > 0 \ne 0$).
- **Counterexample and formalization**:
  - For $c = 0$, $\beta = 1/2$, $\gamma = 1/2$, we have $|\beta| < 1$ and $1 + |\beta|^2 - |c|^2 - |\gamma|^2 = 1 = 2|\beta + \overline{c}\gamma|$ (so $S|_{\mathcal{H}(b)}$ is a $2$-isometry), whereas $1 + |\beta|^2 - |c|^2 - |\gamma|^2 = 1 \ne 1/2 = |\beta + \overline{c}\gamma|$ (`Papers.arxiv_2405_14694.erratum_theorem_1_1_two_isometry_counterexample`).
  - For $b = 0$ ($\mathcal{H}(0) = H^2(\mathbb{T})$), $S|_{\mathcal{H}(0)}$ is an isometry, yet $b = 0$ admits no representation $(c + \gamma z)/(1 - \beta z)$ satisfying $1 + |\beta|^2 - |c|^2 - |\gamma|^2 = 2|\beta + \overline{c}\gamma|$ (`Papers.arxiv_2405_14694.erratum_theorem_1_1_constant_symbol_counterexample`).
  - Both counterexamples live in `Papers/arxiv_2405_14694/BoundaryCorollary.lean`, and the sharp equivalence is formalized in `Papers.arxiv_2405_14694.isTwoIsometry_deBrangesRovnyakShift_iff` (`Papers/arxiv_2405_14694/DeBrangesRovnyakHyperexpansive.lean`).

---

### 2. Argument condition on $\rho$ vs. $\sigma$ in Proposition 3.1's Pythagorean mate

- **Source location**: `CH_operators_and_deBR_spaces.tex`, Section 3, proof of Proposition 3.1 (line 387).
- **Note**: In the parameterization $a(z) = \frac{\rho - \sigma z}{1 - \beta z}$ of the Pythagorean mate of $b(z) = \frac{c + \gamma z}{1 - \beta z}$, condition (iii) writes $\arg(\rho) = \arg(\beta + \overline{c}\gamma)$. Because $a$ is normalized by $a(0) = \rho > 0$, $\arg(\rho) = 0$ always, whereas equating the $z^1$ coefficients of $|a(\zeta)|^2 + |b(\zeta)|^2 = 1$ on $\mathbb{T}$ yields $\rho\sigma = \beta + \overline{c}\gamma$, so it is $\sigma$ (when $\beta + \overline{c}\gamma \ne 0$) that has the same argument as $\beta + \overline{c}\gamma$.
- **Counterexample and formalization**: For $c = 0$, $\beta = i/2$, $\gamma = 1/2$, we have $|\beta| = 1/2 < 1$ and $\beta + \overline{c}\gamma = i/2$ (argument $\pi/2$), while $\rho > 0$ has $\arg(\rho) = 0 \ne \pi/2$ and $\sigma = \frac{i}{2\rho}$ has $\arg(\sigma) = \pi/2$ (verified in `Papers.arxiv_2405_14694.erratum_proposition_3_1_mate_arg_counterexample` in `Papers/arxiv_2405_14694/BoundaryCorollary.lean`). The exact algebraic relation $(\rho : \mathbb{C})\sigma = \beta + \overline{c}\gamma$ is formalized in `Papers.arxiv_2405_14694.exists_rational_pythagoreanMate_params` (`Papers/arxiv_2405_14694/DeBrangesRovnyakHyperexpansive.lean`).

---

### 3. Zero-measure ($\alpha = 0$) and $\lambda = 0$ numerator in Theorem 1.3

- **Source location**: `CH_operators_and_deBR_spaces.tex`, Section 1, Theorem 1.3 (lines 195–200) and Section 4, proof of Theorem 1.3 (lines 470–471).
- **Discrepancies**:
  1. When $\mu = 0$ ($\alpha = 0$), $D(0) = H^2(\mathbb{T}) = \mathcal{H}(0)$ holds with $b = 0$, whereas the point-mass formula $B_\lambda = \frac{|A_\lambda|^2 \overline{\lambda}}{|\alpha|^2}$ divides by $|\alpha|^2 = 0$ and the $\lambda = 0$ branch gives $|A_0|^2 = 1$ (an inner/extreme symbol). Thus the point-mass parameterization applies to $\alpha \ne 0$, with $\mu = 0 \iff b = 0$ as the zero-measure case.
  2. For $\alpha \ne 0$ and $\lambda = 0$, equating $\frac{|\gamma|^2}{|1 - \beta z|^2} = \frac{|\alpha|^2}{|1 - \overline{\lambda}z|^2 + |\alpha|^2}$ on $\mathbb{T}$ gives $|\gamma|^2(1 + |\alpha|^2) = |\alpha|^2$, i.e., $|A_0|^2 = \frac{|\alpha|^2}{1 + |\alpha|^2}$ (matching the $\lambda \to 0$ limit of the $\lambda \ne 0$ branch and Example 4.1 when $|\alpha|^2 = 1$), rather than $\frac{1}{1 + |\alpha|^2}$.
- **Counterexample and formalization**: For $\alpha = 2$ ($\mu = 4\delta_0$, $\lambda = 0$), $D(4\delta_0) = \mathcal{H}(b)$ holds with equality of norms for $b(z) = \frac{2}{\sqrt{5}} z$ ($|A_0|^2 = 4/5$), whereas $\frac{1}{1 + |\alpha|^2} = 1/5 \ne 4/5$ (verified in `Papers.arxiv_2405_14694.erratum_theorem_1_3_lambda_zero_counterexample` in `Papers/arxiv_2405_14694/BoundaryCorollary.lean`). Both the zero-measure case and the amended formula `dirichletASq` are formalized in `Papers.arxiv_2405_14694.sameHilbertSubspaceOfHardy_iff` (`Papers/arxiv_2405_14694/MainTheorem.lean`).

---

### 4. Non-constant symbol hypothesis ($S^* b \ne 0$) in Proposition 3.2

- **Source location**: `CH_operators_and_deBR_spaces.tex`, Section 3, Proposition 3.2 (lines 413–429).
- **Note**: Proposition 3.2 states that for a non-extreme symbol $b$ in the unit ball of $H^\infty(\mathbb{T})$, the defect operator $\Delta_T = T^* T - I = |a(0)|^{-2} (S^* b \otimes S^* b)$ of $T = S|_{\mathcal{H}(b)}$ has rank $1$. When $b$ is constant ($b(z) = c_0$ with $|c_0| < 1$), $S^* b = 0$, so $\Delta_T = 0$ has rank $0$ rather than $1$. The formalization `Papers.arxiv_2405_14694.finrank_range_defectOperator_deBrangesRovnyakShift` (`Papers/arxiv_2405_14694/DeBrangesRovnyakShift.lean`) therefore includes the explicit hypothesis `hsb : sStarB_b ≠ 0` (`S^* b ≠ 0`).

---

### 5. Zero-measure branch in Corollary 1.2

- **Source location**: `CH_operators_and_deBR_spaces.tex`, Section 1, Corollary 1.2 (lines 189–191) and Section 4, proof of Corollary 1.2 (lines 511–528).
- **Note**: When $\mu = 0$, $D(0) = H^2(\mathbb{T}) = \mathcal{H}(0)$ holds with $b = 0$, whereas the boundary point-mass parameterization requires $\beta \ne 0$ and $c > 0$. The formalization `Papers.arxiv_2405_14694.sameHilbertSubspaceOfHardy_circle_iff` (`Papers/arxiv_2405_14694/BoundaryCorollary.lean`) matches Corollary 1.2 without an extra `IsNonExtremeSymbol b` hypothesis (deducing non-extremality of $b$ directly from $D(\mu) = \mathcal{H}(b)$ via polynomial containment) while including the zero-measure branch `(μ = 0 ∧ b = 0)` alongside the boundary point-mass branch.

## Source & Attribution

- **Title**: *Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak spaces*
- **Author(s)**: Saee A. Joshi, Vinayak M. Sholapurkar
- **Copyright**: Copyright © 2024 Saee A. Joshi, Vinayak M. Sholapurkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14694v1 (`arXiv:2405.14694v1`, submitted 2024-05-23); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, worked examples, and corollaries in Sections 1–4 of Joshi and Sholapurkar (`arXiv:2405.14694v1`, `CH_operators_and_deBR_spaces.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Operator classes & local Dirichlet integrals (Section 1)**: Cyclic and analytic operators, defect operators $\Delta_T = T^*T - I$, $2$-isometries, $k$-hyperexpansive and completely hyperexpansive operators, local Dirichlet integrals $D_\zeta(f)$ on $\overline{\mathbb{D}}$ via the quotient operator $(f - f(\zeta)) / (z - \zeta)$ in $H^2(\mathbb{T})$ (proved equivalent on $\mathbb{T}$ to existence of nontangential limits `Complex.HasNontangentialLimit` and $L^2(\mathbb{T})$ boundary quotient integrability via `hasLocalDirichlet_iff_hasNontangentialLimit_memLp`, together with `toReal_localDirichletIntegral_eq_integral`), and the weighted Dirichlet space $D(\mu)$ for finite positive Borel measures $\mu$ supported on $\overline{\mathbb{D}}$.
2. **Finite-rank defect characterization on $D(\mu)$ (Section 2, Proposition 2.1)**: The shift $M_z$ on $D(\mu)$ is cyclic, analytic, and completely hyperexpansive, is a $2$-isometry if and only if $\mu(\mathbb{D}) = 0$, and has defect operator $\Delta_{M_z}$ of finite rank $k$ if and only if $\mu = \sum_{i=1}^k c_i \delta_{\zeta_i}$ with $c_i > 0$ and distinct $\zeta_i \in \overline{\mathbb{D}}$.
3. **Completely hyperexpansive shift on $\mathcal{H}(b)$ (Section 3, Theorem 1.1, Proposition 3.1, Proposition 3.2)**: `IsNonExtremeSymbol b` is defined geometrically as $b$ belonging to the closed unit ball of $H^\infty(\mathbb{T})$ without being an extreme point (`extremePoints ℝ`), and proved equivalent to the existence of an outer Pythagorean mate $a$ via the de Leeuw–Rudin / Szegő theorem (`isNonExtremeSymbol_iff_exists_isPythagoreanMate`). For a non-extreme symbol $b$ with Pythagorean mate $a$, $T = S|_{\mathcal{H}(b)}$ is cyclic and analytic, $\Delta_T = |a(0)|^{-2} (S^*b \otimes S^*b)$ has rank $1$, $T$ is concave ($2$-hyperexpansive) and completely hyperexpansive if and only if $b(z) = \frac{c + \gamma z}{1 - \beta z}$ on $\mathbb{D}$ with $|\beta| < 1$, and $T$ is a $2$-isometry if and only if either $b$ is constant ($S^* b = 0$, so $T$ is an isometry) or $b(z) = \frac{c + \gamma z}{1 - \beta z}$ with $|\beta| < 1$ and $1 + |\beta|^2 - |c|^2 - |\gamma|^2 = 2|\beta + \overline{c}\gamma|$.
4. **Equality $D(\mu) = \mathcal{H}(b)$ and boundary corollary (Section 4, Theorem 1.3, Examples 4.1–4.2, Corollary 1.2)**: $D(\mu) = \mathcal{H}(b)$ with equality of norms if and only if either $\mu = 0$ and $b = 0$, or $\mu = |\alpha|^2 \delta_\lambda$ ($\alpha \ne 0$, $\lambda \in \overline{\mathbb{D}}$) and $b(z) = \frac{A_\lambda z}{1 - B_\lambda z}$ with $|A_\lambda|^2$ and $B_\lambda$ given by the explicit algebraic formulas in `dirichletASq` and `dirichletB`. Specializing to $\lambda \in \mathbb{T}$ recovers the Chevrot–Guillot–Ransford boundary characterization (`Corollary 1.2`).

Minor algebraic and boundary-case discrepancies in the compiled preprint source are documented in `## Formalization Notes` and repaired in the formalized theorem statements.

## Module Guide

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Lines 203–212): Cyclic, analytic, $2$-isometric, $k$- and completely hyperexpansive operators | `Papers/arxiv_2405_14694/OperatorClasses.lean` | `IsCyclicOperator`, `IsAnalyticOperator`, `defectOperator`, `IsTwoIsometry`, `hyperexpansiveForm`, `IsKHyperexpansive`, `IsCompletelyHyperexpansive`, `isCompletelyHyperexpansive_of_hyperexpansiveForm_two_and_ratio` |
| Section 1 (Lines 217–221): Local Dirichlet integral $D_\zeta(f)$ on $\overline{\mathbb{D}}$ | `Papers/arxiv_2405_14694/LocalDirichlet.lean` | `HasLocalDirichlet`, `dirichletEval`, `dirichletQuotient`, `localDirichletIntegral`, `hasNontangentialLimit_of_hasLocalDirichlet`, `toReal_localDirichletIntegral_eq_integral`, `hasLocalDirichlet_iff_hasNontangentialLimit_memLp`, `dirichletQuotient_reproducingKernel` |
| Section 1 (Lines 222–225): Weighted Dirichlet space $D(\mu)$ and reproducing kernels | `Papers/arxiv_2405_14694/DirichletSpace.lean` | `IsInDirichletSpace`, `DirichletMeasureSpace`, `dirichletMonomial`, `dirichletReproducingKernel`, `dirichletPointKernel` |
| Section 2, Proposition 2.1 (Lines 244–369): Shift $M_z$ on $D(\mu)$ and finite-rank $\Delta_{M_z}$ | `Papers/arxiv_2405_14694/DirichletShift.lean` | `dirichletShift`, `isAnalyticOperator_dirichletShift`, `isCompletelyHyperexpansive_dirichletShift`, `isTwoIsometry_dirichletShift_iff`, `finrank_range_defectOperator_dirichletShift_iff` |
| Section 1 (Lines 226–238): de Branges–Rovnyak spaces $\mathcal{H}(b)$ and Pythagorean mates | `Papers/arxiv_2405_14694/DeBrangesRovnyak.lean` | `defectContractionOp`, `defectSqrtOp`, `DeBrangesRovnyakSpace`, `deBrangesRovnyakKernel`, `symbolDiskFun`, `IsPythagoreanMate`, `IsNonExtremeSymbol`, `isNonExtremeSymbol_iff_exists_isPythagoreanMate`, `pythagoreanMate` |
| Section 1 (Lines 237–238): Sarason range characterization $f \in \mathcal{H}(b) \iff T_{\overline{b}} f \in T_{\overline{a}} H^2$ | `Papers/arxiv_2405_14694/DeBrangesRovnyakSarason.lean` | `mem_deBrangesRovnyakSpace_iff_exists_mate`, `inner_deBrangesRovnyakSpace_eq_add_mate` |
| Section 3, Proposition 3.2 (Lines 413–429): Shift $T = S|_{\mathcal{H}(b)}$ and rank-one $\Delta_T$ | `Papers/arxiv_2405_14694/DeBrangesRovnyakShift.lean` | `deBrangesRovnyakShift`, `dense_span_hardyBasis_deBrangesRovnyakSpace`, `isCyclicOperator_deBrangesRovnyakShift`, `isAnalyticOperator_deBrangesRovnyakShift`, `defectOperator_deBrangesRovnyakShift_apply`, `finrank_range_defectOperator_deBrangesRovnyakShift` |
| Section 1 & Section 3, Theorem 1.1 & Proposition 3.1 (Lines 186–188, 379–411) | `Papers/arxiv_2405_14694/DeBrangesRovnyakHyperexpansive.lean` | `rationalDiskFun`, `rationalMultiplier`, `isKHyperexpansive_two_deBrangesRovnyakShift_iff`, `isTwoIsometry_deBrangesRovnyakShift_iff`, `re_inner_hyperexpansiveForm_deBrangesRovnyakShift_eq_geometric`, `isCompletelyHyperexpansive_deBrangesRovnyakShift_iff` |
| Section 1 & Section 4, Theorem 1.3 (Lines 194–200, 431–494): Equality $D(\mu) = \mathcal{H}(b)$ | `Papers/arxiv_2405_14694/MainTheorem.lean` | `SameHilbertSubspaceOfHardy`, `dirichletIsoDeBrangesRovnyak`, `dirichletASq`, `dirichletB`, `sameHilbertSubspaceOfHardy_zero_iff`, `sameHilbertSubspaceOfHardy_iff` |
| Section 1 & Section 4, Examples 4.1–4.2 & Corollary 1.2 (Lines 189–191, 496–528) | `Papers/arxiv_2405_14694/BoundaryCorollary.lean` | `example_delta_zero`, `example_delta_half`, `sameHilbertSubspaceOfHardy_circle_iff`, `erratum_*` |
