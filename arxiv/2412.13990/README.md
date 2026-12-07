# Formalization of `arXiv:2412.13990`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Foivos Alimisis and Bart Vandereycken, *"A geodesic convexity-like
structure for the polar decomposition of a square matrix"* (`arXiv:2412.13990v2`).

## Formalization Notes

This section records statement discrepancies observed while formalizing Foivos Alimisis and Bart
Vandereycken, *"A geodesic convexity-like structure for the polar decomposition of a square
matrix"*, `arXiv:2412.13990v2` (`main.tex`), together with the
verified counterexamples and adjusted formulations proved in Lean 4 under standard Lean axioms.

### 1. Parallel transport formula (`main.tex:197`) and $L$-smoothness (`main.tex:571–621`)

* **Source location**: `main.tex`, Section 3 (line 197)
  and Section 4, Definition 6 (Eq. (9), lines 571–578) / Proposition 7
  (lines 597–600), `arXiv:2412.13990v2`.
* **Note**: The unnumbered equation at `main.tex:197` states the parallel transport from $X$ to $Y$
  along a geodesic in $\mathbb{O}(n)$ as
  $$\Gamma_X^Y(X\Omega) = Y(X^T Y \Omega Y^T X).$$
  While this map preserves $T_Y\mathbb{O}(n)$ and the Frobenius norm—and coincides with the
  bi-invariant Levi-Civita parallel transport for $n \le 2$ (where $\mathbb{SO}(2)$ is
  abelian)—for $n \ge 3$ it conjugates $\Omega$ in the Lie algebra by $X^T Y = \exp_m(A)$ rather
  than by $\exp_m(-A/2)$ (or equivalently $\exp_m(A/2)$ depending on convention), so it does not
  agree with Levi-Civita parallel transport along $s \mapsto X\exp_m(sA)$ (whose true value is
  $Y \exp_m(-A/2)\,\Omega\,\exp_m(A/2)$). As a consequence, the literal smoothness inequality
  $\|\mathrm{grad}\,f(X) - \Gamma_Y^X \mathrm{grad}\,f(Y)\|_F \le \sigma_{\max}(C)\,\mathrm{dist}(X,Y)$
  in Definition 6 (Eq. (9)) / Proposition 7 fails for $n \ge 3$.
* **Counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2412_13990.smoothness_paper_pt_counterexample` in
  `Papers/arxiv_2412_13990/Smoothness.lean`. On $\mathbb{O}(3)$, taking the cyclic permutation
  matrix $C = \begin{pmatrix}0&1&0\\0&0&1\\1&0&0\end{pmatrix}$ ($\sigma_{\max}(C) = 1$), $X = I_3$,
  and $Y = \mathrm{diag}(R(\pi/2), 1) \in \mathbb{SO}(3)$ yields
  $\|\mathrm{grad}\,f(X) - \Gamma_Y^X \mathrm{grad}\,f(Y)\|_F^2 = 11/2 > \pi^2/2 \ge
  \sigma_{\max}(C)^2\,\mathrm{dist}^2(X, Y)$, giving a counterexample to `IsOrthLSmooth (procrustesGrad C) (sigmaMax C)`.
* **Amended formalization**:
  - `Papers.arxiv_2412_13990.orthLeviCivitaPT` (`Papers/arxiv_2412_13990/OrthogonalGeometry.lean`):
    bi-invariant Levi-Civita parallel transport along $s \mapsto X\exp_m(sA)$ from $X$ to
    $Y = X\exp_m(A)$, given by $V \mapsto Y(\exp_m(-A/2)(X^T V)\exp_m(A/2))$.
  - `Papers.arxiv_2412_13990.IsOrthLSmoothLC` and
    `Papers.arxiv_2412_13990.procrustes_geodesic_lSmooth` (`Papers/arxiv_2412_13990/Smoothness.lean`):
    establishes geodesic $\sigma_{\max}(C)$-smoothness of `procrustesGrad C` along minimal geodesics
    in all dimensions $n$. The downstream smoothness consequences (Eq. (10),
    Eq. (11), Proposition 9, Theorem 10, Theorem 11) hold unconditionally under the
    repaired Hessian and Taylor expansion proofs.

### 2. Unprojected Riemannian Hessian formula (Section 4, Eq. (8))

* **Source location**: `main.tex`, Section 4,
  Eq. (8) (lines 320–323), `arXiv:2412.13990v2`.
* **Note**: Eq. (8) writes the Riemannian Hessian of
  $f(X) = -\mathrm{Tr}(CX)$ as the ambient directional derivative of $\mathrm{grad}\,f$:
  $$\mathrm{Hess}\,f(X)[\dot{X}] = -\dot{X}\,\mathrm{skew}(X^T C^T) - X\,\mathrm{skew}(\dot{X}^T C^T),$$
  omitting the orthogonal tangent projection $P_X$. While the second term belongs to
  $T_X\mathbb{O}(n)$, the first term $-\dot{X}\,\mathrm{skew}(X^T C^T) = -X\Omega\,\mathrm{skew}(X^T C^T)$
  need not be skew-symmetric after left multiplication by $X^T$ when $n \ge 3$ (the product of two
  skew-symmetric matrices is not skew-symmetric in general). Taking the inner product against a
  tangent vector $W \in T_X\mathbb{O}(n)$ automatically projects out the normal component, so the
  paper's quadratic-form computation (line 614) and Hessian eigenvalue bound (Proposition 7) remain
  unaffected.
* **Counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2412_13990.riem_hess_not_tangent_fin_three` in
  `Papers/arxiv_2412_13990/Smoothness.lean`. On $\mathbb{O}(3)$, for the cyclic permutation matrix
  $C$, $X = I_3$, and $V = E_{01} - E_{10} \in T_{I_3}\mathbb{O}(3)$, the $(0,0)$ entry of
  `procrustesHess C X V` equals $-1/2 \ne 0$, so `procrustesHess C X V ∉ T_{I_3}\mathbb{O}(3)`.
* **Amended formalization**:
  - `Papers.arxiv_2412_13990.procrustesProjectedHess` (`Papers/arxiv_2412_13990/Smoothness.lean`):
    defines $\mathrm{Hess}\,f(X)[V] = P_X(\text{literal formula})$ via `orthProj X (procrustesHess C X V)`.
  - `Papers.arxiv_2412_13990.procrustesProjectedHess_mem_tangent`,
    `Papers.arxiv_2412_13990.procrustesProjectedHess_add`,
    `Papers.arxiv_2412_13990.procrustesProjectedHess_smul`,
    `Papers.arxiv_2412_13990.procrustesProjectedHess_inner_eq`,
    `Papers.arxiv_2412_13990.procrustesProjectedHess_symm` (`Smoothness.lean`), and
    `Papers.arxiv_2412_13990.procrustesProjectedHess_norm_le` (`HessianAndGradientBounds.lean`)
    establish tangency, $\mathbb{R}$-linearity, symmetry, identical quadratic/bilinear form on
    $T_X\mathbb{O}(n)$, and the operator-norm bound $\|\mathrm{Hess}\,f(X)[V]\|_F \le
    \sigma_{\max}(C)\,\|V\|_F$.

## Source & Attribution

- **Title**: *A geodesic convexity-like structure for the polar decomposition of a square matrix*
- **Author(s)**: Foivos Alimisis, Bart Vandereycken
- **Copyright**: Copyright © 2024 Foivos Alimisis, Bart Vandereycken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.13990v2 (`arXiv:2412.13990v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, and remarks in
`main.tex` (lines 1–997, up to `\end{document}`, excluding the
`%`-commented draft section *"Noisy polar decomposition"* at lines 903–957) are formalized inside
`namespace Papers.arxiv_2412_13990` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

* **Source discrepancies & repairs**: Two statement discrepancies in `main.tex` (the
  non-Levi-Civita parallel transport formula at line 197 affecting Definition 6 (Eq. (9)) / Proposition 7, and
  the unprojected Riemannian Hessian formula in Eq. (8), line 322) have verified
  `Fin 3` counterexamples under standard Lean axioms and full general-$n$ repairs; see
  [Formalization Notes](#formalization-notes).
* **Domain & totalization guards**:
  - `orthDist` defaults to `0` (`sInf ∅` in `ℝ`) across disconnected components, so connected
    component membership (`Even D.n_pi` / `Even D₀.n_pi`, equivalent to $\det(X^T Y) = 1$) is
    explicitly assumed in `orthDist_eq_norm_signedAngles`, `procrustes_quadratic_growth`,
    `rgd_linear_convergence`, and `rgd_algebraic_convergence`.
  - Division by $\sigma_{\max}(C)$ in `procrustes_grad_norm_sq_le` (Eq. (11)) and
    `rgd_one_step_contraction` requires `C ≠ 0` (explicitly guarded).
  - Theorem 10 (`rgd_linear_convergence`) is proved for any `C ≠ 0`, generalizing the invertible
    case (`0 < sigmaMin C`) to cover the Remark at `main.tex:784–786` for singular $C$ as well.
* **Canonical upstream carriers**: Uses `Matrix.orthogonalGroup n ℝ`, `Matrix.Norms.Frobenius`,
  `Matrix.Norms.L2Operator`, `NormedSpace.exp`, `TauCeti.Analysis.Matrix.Frobenius`,
  `TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal`, and
  `PaperLib.Analysis.Matrix.OrthogonalProcrustes` (`Matrix.exists_real_svd`,
  `Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self`, `Matrix.frobenius_sub_mul_sq_eq`).

## Module Structure

* [`Papers/arxiv_2412_13990.lean`](Papers/arxiv_2412_13990/) — root export importing all 14
  modules below.
* [`OrthogonalGeometry.lean`](Papers/arxiv_2412_13990/OrthogonalGeometry.lean) — skew-symmetric part `skewPart`, tangent
  space `IsOrthTangent`, orthogonal projection `orthProj`, Riemannian exponential `orthExp`,
  literal and Levi-Civita parallel transports `orthParallelTransport` / `orthLeviCivitaPT`,
  Frobenius bi-invariance, smooth curves `IsOrthSmoothCurve`, length `orthCurveLength`, and
  geodesic distance `orthDist`.
* [`CanonicalForm.lean`](Papers/arxiv_2412_13990/CanonicalForm.lean) — planar $2 \times 2$ blocks `rot2Block` and
  `skew2Block`, and canonical block-diagonal structure `OrthBlockData` for $Q = P D P^T$.
* [`OrthogonalDecomposition.lean`](Papers/arxiv_2412_13990/OrthogonalDecomposition.lean) — existence of real canonical
  block-diagonal decompositions `exists_orthBlockData` for all $Q \in \mathbb{O}(n)$.
* [`OrthogonalExpInjectivity.lean`](Papers/arxiv_2412_13990/OrthogonalExpInjectivity.lean) — complexification
  `realToComplexMat`, skew-symmetric spectral diagonalization, `exp_inj_on_skew_l2_opNorm_lt_pi`,
  and `orthExp_inj_on_ball` (Eq. (2)).
* [`OrthogonalLogarithm.lean`](Papers/arxiv_2412_13990/OrthogonalLogarithm.lean) — determinant parity
  `det_mul_eq_neg_one_pow_n_pi`, `no_orthSmoothCurve_of_odd_n_pi` (Lemma 1),
  and Riemannian logarithm `orthLog` with inverse laws (Eq. (4)).
* [`OrthogonalDistanceFormula.lean`](Papers/arxiv_2412_13990/OrthogonalDistanceFormula.lean) — geodesic generator
  `exists_geodesic_generator_of_even`, exact distance formula `orthDist_eq_norm_signedAngles`
  (Eq. (5)), `orthDist_eq_norm_orthLog`, and `maxAngle_le_orthDist`.
* [`OrthogonalDistanceBounds.lean`](Papers/arxiv_2412_13990/OrthogonalDistanceBounds.lean) — Duhamel exponential bound
  `orthDist_exp_le_norm_sub` and geodesic law of cosines `orthDist_le_norm_orthLog_sub` /
  `orthDist_sq_le_law_of_cosines` (Proposition 2).
* [`OrthogonalComponents.lean`](Papers/arxiv_2412_13990/OrthogonalComponents.lean) — connected component characterization
  `exists_orthSmoothCurve_iff_even_n_pi`, geodesic uniqueness `unique_minimal_geodesic_of_n_pi_eq_zero`,
  and multiplicity `exists_two_minimal_geodesics_of_even_pos_n_pi` (Lemma 1).
* [`ProcrustesLandscape.lean`](Papers/arxiv_2412_13990/ProcrustesLandscape.lean) — Procrustes objective `procrustesObj`,
  two-sided to one-sided reduction, singular values `sigmaMax` / `sigmaMin`, SVD polar minimizer
  `exists_svd_polar_minimizer`, uniqueness criterion `unique_minimizer_iff_isUnit`, gradient
  `procrustesGrad`, Hessian `procrustesHess`, and Hessian quadratic form.
* [`ProcrustesConvexity.lean`](Papers/arxiv_2412_13990/ProcrustesConvexity.lean) — weak-quasi-convexity
  `procrustes_geodesic_wqc` (Proposition 3), quadratic growth `procrustes_quadratic_growth`
  (Proposition 4), and weak-quasi-strong-convexity `procrustes_wqsc` (Proposition 5).
* [`Smoothness.lean`](Papers/arxiv_2412_13990/Smoothness.lean) — literal and Levi-Civita $L$-smoothness `IsOrthLSmooth` /
  `IsOrthLSmoothLC` (Definition 6, Eq. (9)), Note 1 counterexample
  `smoothness_paper_pt_counterexample` and repair `procrustes_geodesic_lSmooth`
  (Proposition 7), Note 2 counterexample `riem_hess_not_tangent_fin_three` and
  projected Hessian `procrustesProjectedHess` with linearity/symmetry API.
* [`HessianAndGradientBounds.lean`](Papers/arxiv_2412_13990/HessianAndGradientBounds.lean) — Hessian bounds
  `procrustesHess_inner_le` / `procrustesProjectedHess_norm_le`, descent inequalities
  `procrustes_descent_inequality` (Eq. (10)) and `procrustes_grad_norm_sq_le`
  (Eq. (11)), spectral gradient bound `procrustesGrad_l2_opNorm_le`
  (Lemma 8), and $2 \times 2$ non-convexity `procrustes_nonconvex_fin_two`.
* [`RiemannianGDLinear.lean`](Papers/arxiv_2412_13990/RiemannianGDLinear.lean) — RGD step `rgdStep` and iterates
  `rgdIterates` (Eq. (12)), one-step contraction `rgd_one_step_contraction`
  (Proposition 9), and linear rate `rgd_linear_convergence`
  (Theorem 10).
* [`RiemannianGD.lean`](Papers/arxiv_2412_13990/RiemannianGD.lean) — $\mathcal{O}(1/t)$ rate `rgd_algebraic_convergence`
  (Theorem 11) and concrete `Fin 2` joint non-vacuity witnesses for Theorems 10
  and 11.

## Source Correspondence

| Source Location (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2412_13990`) | Status |
|:--- |:--- |:--- |
| §3 Projection (Eq. (1), line 135) | `orthProj`, `orthProj_mem_tangent`, `orthProj_of_isOrthTangent` | Formalized |
| §3 Lemma 1 (Eq. (2), lines 159–170) | `orthExp_inj_on_ball`, `exists_orthSmoothCurve_iff_even_n_pi`, `unique_minimal_geodesic_of_n_pi_eq_zero`, `exists_two_minimal_geodesics_of_even_pos_n_pi` | Formalized |
| §3 Exp / Log (Eqs. (3)–(4), lines 178–191) | `orthExp`, `orthLog`, `orthExp_orthLog`, `orthLog_orthExp` | Formalized |
| §3 Parallel transport (line 197) | `orthParallelTransport`, `orthLeviCivitaPT`, `smoothness_paper_pt_counterexample` | Repaired (see `## Formalization Notes`) |
| §3 Canonical form & Distance (Eq. (5), lines 203–243) | `exists_orthBlockData`, `orthDist_eq_norm_signedAngles`, `orthDist_eq_norm_orthLog` | Formalized |
| §3 Proposition 2 (lines 248–266) | `orthDist_sq_le_law_of_cosines`, `orthDist_le_norm_orthLog_sub` | Formalized |
| §4 Procrustes reduction & Polar minimizer (Eq. (6), lines 275–303) | `procrustesTwoSided_eq_oneSided`, `procrustesReduction_sq_frobenius`, `exists_svd_polar_minimizer`, `unique_minimizer_iff_isUnit` | Formalized |
| §4 Riemannian gradient (Eq. (7), line 309) | `procrustesGrad`, `procrustesGrad_def`, `procrustesGrad_mem_tangent` | Formalized |
| §4 Riemannian Hessian (Eq. (8), line 321) | `procrustesHess`, `riem_hess_not_tangent_fin_three`, `procrustesProjectedHess` | Repaired (see `## Formalization Notes`) |
| §4 Proposition 3 (lines 329–474) | `procrustes_geodesic_wqc` | Formalized |
| §4 Proposition 4 (lines 480–540) | `procrustes_quadratic_growth` | Formalized |
| §4 Proposition 5 (lines 544–567) | `procrustes_wqsc` | Formalized |
| §4 Definition 6 (Eq. (9)) & Proposition 7 (lines 571–621) | `IsOrthLSmooth`, `IsOrthLSmoothLC`, `procrustes_geodesic_lSmooth`, `procrustesHess_inner_le`, `procrustesProjectedHess_norm_le` | Repaired (see `## Formalization Notes`) |
| §4 Descent inequalities (Eqs. (10)–(11), lines 581–595) | `procrustes_descent_inequality`, `procrustes_grad_norm_sq_le` | Formalized |
| §4 Non-convexity Remark (lines 629–666) | `procrustes_nonconvex_fin_two` | Formalized |
| §4 Lemma 8 (lines 671–689) | `procrustesGrad_l2_opNorm_le` | Formalized |
| §5 RGD iteration (Eq. (12), line 695) | `rgdStep`, `rgdIterates` | Formalized |
| §5 Proposition 9 (lines 702–739) | `rgd_one_step_contraction` | Formalized |
| §5 Theorem 10 (lines 742–781) & Remark (lines 784–786) | `rgd_linear_convergence`, `rgd_linear_convergence_nonvacuous_fin_two` | Formalized (generalized to `C ≠ 0`) |
| §5 Theorem 11 (lines 795–900) | `rgd_algebraic_convergence`, `rgd_algebraic_convergence_nonvacuous_fin_two` | Formalized |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_13990
lake exe axioms --module Papers.arxiv_2412_13990
```
