# Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space (`arXiv:2403.06721`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX source `main.tex` (`arXiv:2403.06721`, C. R. Acad. Bulg. Sci., vol. 77, no. 2 (2024), pp. 167–178) and the mathematically valid statements proved in Lean 4.

### 1. Sign Discrepancy in Equation (iv) of Subcase II(a) and `Theorem \ref{Th:FundTh6f3}`

- **Source location**: `main.tex` (`arXiv:2403.06721`), Section 3, Subcase II(a), displayed fourth equation (lines 496–502, specifically line 500) and `Theorem \ref{Th:FundTh6f3}` (lines 507–535, specifically equation `(iv)` on line 526).
- **Note**: In Subcase II(a) ($\mu_1 \neq 0$, $\mu_2 = 0$, $\lambda_2 \neq 0$), writing $P = \nu_u + (\lambda_1)_v + \lambda_1 (\ln f^2)_v$, the normal connection coefficients are
  $$f\beta_2 = \frac{P}{\mu_1}, \qquad f\beta_1 = -\frac{\nu P}{\mu_1 \lambda_2}.$$
  Substituting these into the sixth integrability equation \eqref{E:integrCondIsotr6_2},
  $$(f\beta_2)_u - (f\beta_1)_v + f^2 \mu_1 \lambda_2 = 0,$$
  and multiplying by $\mu_1 \lambda_2$ yields
  $$\lambda_2 P_u + \nu P_v + f^2 \mu_1^2 \lambda_2^2 + P\left(-\lambda_2 \frac{(\mu_1)_u}{\mu_1} + \nu_v - \nu \frac{(\mu_1)_v}{\mu_1} - \nu \frac{(\lambda_2)_v}{\lambda_2}\right) = 0.$$
  Factoring a minus sign out of the final $P$-term gives
  $$- P \Bigl(\lambda_2 (\ln |\mu_1|)_u - \nu_v + \nu (\ln |\mu_1|)_v + \nu (\ln |\lambda_2|)_v\Bigr),$$
  whereas lines 500 and 526 of `main.tex` print
  $$- P \Bigl(\lambda_2 (\ln |\mu_1|)_u + \nu_v - \nu (\ln |\mu_1|)_v - \nu (\ln |\lambda_2|)_v\Bigr),$$
  retaining the pre-factorization signs on the last three terms inside the parenthesis.
- **Counterexample in Lean**: `Papers.arxiv_2403_06721.secondType_printed_counterexample` in `Papers/arxiv_2403_06721/SecondType.lean` constructs the smooth quintuple on $\mathbb{R}^2$:
  $$f(u, v) = e^{3v}, \quad \nu(u, v) = 6, \quad \lambda_1(u, v) = 36 e^{-2v}, \quad \mu_1(u, v) = 72 e^{-6v}, \quad \lambda_2(u, v) = e^{2v}.$$
  It satisfies every standing assumption ($C^\infty$ on $\mathbb{R}^2$, $f > 0$, $\nu > 0$, $\mu_1 \neq 0$, $\lambda_2 \neq 0$, $\beta_1^2 + \beta_2^2 > 0$) and all four printed equations (`SecondTypePrintedConds`) identically on $\mathbb{R}^2$, yet admits no smooth isotropic timelike surface of second type realizing $(f, \nu, \lambda_1, \mu_1, \lambda_2)$ on any nonempty open subset $\mathcal{D}_0 \subseteq \mathbb{R}^2$.
  Conversely, `Papers.arxiv_2403_06721.secondType_intended_domain_witness` constructs a genuine non-minimal, non-parallel-mean-curvature timelike surface of second type in $\mathbb{R}^4_1$ (with $f(u,v) = e^{3v}$, $\nu = 1$, $\lambda_1(u,v) = -\tfrac{1}{2}e^{-2v}$, $\mu_1(u,v) = e^{-6v}$, $\lambda_2(u,v) = -2e^{2v}$) whose realized invariants satisfy the amended condition and violate the printed equation `(iv)` at every point.
- **Amended statement in Lean**: `Papers.arxiv_2403_06721.SecondTypeConds` and `Papers.arxiv_2403_06721.fundamental_theorem_secondType` (together with `integrabilityConds6_iff_secondTypeConds`, `secondTypeConds_of_geomFrame`, `fundamental_theorem_secondType_unique`, and `fundamental_theorem_secondType_rigid`) in `Papers/arxiv_2403_06721/SecondType.lean`, proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space*
- **Author(s)**: Victoria Bencheva, Velichka Milousheva
- **Copyright**: Copyright © 2024 Victoria Bencheva, Velichka Milousheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06721 (`arXiv:2403.06721v1`); DOI: https://doi.org/10.7546/CRABS.2024.02.01; C. R. Acad. Bulg. Sci., vol. 77, no. 2 (2024), pp. 167-178
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, derivative formulas, integrability conditions, remarks, and the three fundamental Bonnet-type existence and uniqueness theorems of Bencheva and Milousheva (`arXiv:2403.06721`) for smooth timelike surfaces in the four-dimensional Minkowski space $\mathbb{R}^4_1$, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatic pillars.

The ambient Minkowski inner product, quadratic form, pseudo-orthonormal frames, and Lorentz transformations reuse `PseudoEuclidean.minkowski31Inner`, `PseudoEuclidean.minkowski31Quad`, `PseudoEuclidean.IsPseudoOrthonormalFrame`, and `PseudoEuclidean.IsLorentz31Transformation` from `PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass`, and local integration of compatible 2D linear PDE systems uses the Frobenius integrability theorem `TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt` and uniqueness theorem `TauCeti.eventuallyEq_of_eventually_hasFDerivAt` from `TauCeti.Analysis.ODE.Frobenius`.

Notes on scope and source statements:
- All local results are formalized directly on smooth isotropic parametrizations $(u, v) \in \mathcal{D} \subset \mathbb{R}^2$ into $\mathbb{R}^4_1$ (the classical local existence of isotropic coordinates on a timelike surface, cited from Larsen [1996] in Section 2, is taken as the starting parametrization convention of Section 2 and Section 3).
- In Subcase II(a) (`Theorem \ref{Th:FundTh6f3}`), equation `(iv)` in `main.tex` (lines 500 and 526) has three sign discrepancies inside the final parenthesized factor; both the amended theorem (`fundamental_theorem_secondType`) and a compiling counterexample to the printed statement (`secondType_printed_counterexample`) are included (see `## Formalization Notes`).
- All three fundamental theorems state the paper's standing non-minimality and non-inflection hypotheses explicitly ($\nu = \|H\| > 0$ for first and second type, $(\ln f^2)_{uv} > 0$ for third type so $\nu = f^{-1}\sqrt{(\ln f^2)_{uv}} > 0$ is smooth and positive, and $\mu_1 \neq 0$ for Case II second and third type) and reconstruct surfaces with faithful non-minimal geometric frames `IsGeomFrame` ($H = \|H\| n_1 \neq 0$).
- Each of the three fundamental theorems is paired with a concrete smooth non-minimal, non-parallel-mean-curvature intended-domain witness in $\mathbb{R}^4_1$.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2403_06721` and are exported through `Papers/arxiv_2403_06721.lean`.

| Source section / item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: Minkowski 4-space $\mathbb{R}^4_1$, geometric frames, 2D calculus, Frobenius PDE engine | `Papers/arxiv_2403_06721/MinkowskiFrame.lean` | `R41`, `minkowskiInner`, `minkowskiQuad`, `IsMinkowskiGeomFrame`, `isMinkowskiGeomFrame_iff_isPseudoOrthonormalFrame`, `exists_smooth_frame_pde`, `frame_pde_unique_on_ball`, `isMinkowskiGeomFrame_of_frame_pde`, `exists_smooth_closed_one_form`, `exists_lorentz_map_of_isMinkowskiGeomFrame` |
| Section 2 (`E:Eq-g`, `E:DerivFormIsotr`, `E:DerivNormFormIsotr`) & Section 3 (`E:Eq-3`, `E:integrCondIsotr1_2`–`E:integrCondIsotr6_2`) | `Papers/arxiv_2403_06721/TimelikeSurface.lean` | `IsIsotropicTimelikeParam`, `isotropicUnitX`, `isotropicUnitY`, `IsAdaptedGeomFrame`, `meanCurvVec`, `invNu`–`invBeta2`, `du_isotropicUnitX`–`dv_normal2`, `genMatA`, `genMatB`, `IntegrabilityConds6`, `isMatrixPDECompatible_genMat_iff`, `integrabilityConds6_of_geomFrame` |
| Section 2: Causal types, Gauss & Weingarten formulas (`E:Eq-1`, `E:Eq-2`), Remark 2.1 | `Papers/arxiv_2403_06721/SurfaceGeometry.lean` | `IsTimelikeSurface`, `IsSpacelikeSurface`, `IsLightlikeSurface`, `isTimelikeSurface_iff_det_neg`, `isSpacelikeSurface_iff_det_pos`, `isLightlikeSurface_iff_det_eq_zero`, `secondFundForm`, `tangentConn`, `normalConn`, `shapeOperator`, `gauss_formula`, `weingarten_formula`, `exists_local_adaptedGeomFrame`, `adaptedGeomFrame_n2_unique_on_ball`, `isotropicParam_swap_uv` |
| Section 2 (non-minimal geometric frames, parallel / parallel normalized $H$) & Section 3 (Remark 3.1 on first normal space, general Bonnet reconstruction) | `Papers/arxiv_2403_06721/SurfaceReconstruction.lean` | `IsTimelikeSurface.isRegularSurfaceImmersion`, `IsGeomFrame`, `isGeomFrame_iff_meanCurvVec`, `invNu_eq_minkowskiNorm_meanCurvVec`, `HasParallelMeanCurvVec`, `HasParallelNormalizedMeanCurvVec`, `hasParallelMeanCurvVec_iff`, `hasParallelNormalizedMeanCurvVec_iff`, `firstNormalSpace`, `firstNormalSpace_eq_span_n1_of_mu_eq_zero`, `finrank_firstNormalSpace_le_one_of_mu_eq_zero`, `firstNormalSpace_eq_span_n1_n2`, `exists_timelikeSurface_of_integrabilityConds6`, `timelikeSurface_unique_on_ball`, `timelikeSurface_lorentz_rigid_on_ball` |
| Section 3, Case I: Theorem `\ref{Th:FundTh6f}` (first type, 6 functions) | `Papers/arxiv_2403_06721/FirstType.lean` | `IsFirstTypeTimelikeSurface`, `firstTypeBeta1`, `firstTypeBeta2`, `FirstTypeConds`, `firstType_beta_eq_of_geomFrame`, `integrabilityConds6_iff_firstTypeConds`, `firstTypeConds_of_geomFrame`, `fundamental_theorem_firstType`, `fundamental_theorem_firstType_unique`, `fundamental_theorem_firstType_rigid`, `firstType_intended_domain_witness` |
| Section 3, Subcase II(a): Theorem `\ref{Th:FundTh6f3}` (second type, 5 functions; amended equation `(iv)` + counterexample) | `Papers/arxiv_2403_06721/SecondType.lean` | `IsSecondTypeTimelikeSurface`, `secondTypeBeta1`, `secondTypeBeta2`, `SecondTypeConds`, `SecondTypePrintedConds`, `secondType_beta_eq_of_geomFrame`, `integrabilityConds6_iff_secondTypeConds`, `secondTypeConds_of_geomFrame`, `fundamental_theorem_secondType`, `fundamental_theorem_secondType_unique`, `fundamental_theorem_secondType_rigid`, `secondType_printed_counterexample`, `secondType_intended_domain_witness` |
| Section 3, Subcase II(b): Theorem `\ref{Th:FundTh6f2}` (third type, 3 functions) | `Papers/arxiv_2403_06721/ThirdType.lean` | `IsThirdTypeTimelikeSurface`, `thirdTypeNu`, `thirdTypeBeta1`, `ThirdTypeConds`, `integrabilityConds6_iff_thirdTypeConds`, `thirdType_invariants_of_geomFrame`, `fundamental_theorem_thirdType`, `fundamental_theorem_thirdType_unique`, `fundamental_theorem_thirdType_rigid`, `thirdType_intended_domain_witness` |

## Verification

Build and audit under standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_06721'
```
