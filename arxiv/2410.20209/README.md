# On a Pointwise Inequality for Even Legendre Polynomials in High Dimensional Spheres

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Title**: *On a pointwise inequality for even Legendre polynomials in high dimensional spheres*
- **Authors**: Shirong Chen, Yi C. Huang, Jian-Yang Zhang
- **Source**: `arXiv:2410.20209v1` (`main.tex`; published in *Bulletin des Sciences Mathématiques*, 2025)

## Formalization Notes

**Paper**: Shirong Chen, Yi C. Huang, and Jian-Yang Zhang, *On a pointwise inequality for even Legendre polynomials in high dimensional spheres*, `arXiv:2410.20209v1` (source: `main.tex`; published in *Bulletin des Sciences Mathématiques*, 2025).

### Note

#### 1. Sign typographical slip in the intermediate degree-two Legendre formula (Section 2, line 179)

- **Source location**: `main.tex`, Section 2, line 179 (`arXiv:2410.20209v1`).
- **Source statement**: Near the end of the proof of Proposition 2, the text writes:
  $$P_2(x) = x^2 + \frac{1 - x^2}{d - 1}.$$
- **Note**: The normalized degree-$2$ spherical Legendre polynomial in ambient dimension $d \ge 2$ satisfies $P_2(x) = \frac{d x^2 - 1}{d - 1} = x^2 - \frac{1 - x^2}{d - 1}$ (with a minus sign rather than a plus sign). For every $d \ge 2$ and every interior point $x \in (-1, 1)$, we have $\frac{1 - x^2}{d - 1} > 0$, so
  $$P_2(x) = x^2 - \frac{1 - x^2}{d - 1} < x^2 + \frac{1 - x^2}{d - 1}.$$
  The immediately following equation on line 180 uses the true identity $1 - P_2(x) = \frac{d}{d - 1}(1 - x^2)$, so the spectral-gap ratio $\frac{\lambda_{2(\ell+1)} - \lambda_{2\ell}}{\lambda_2}(1 - P_2(x)) = \frac{4\ell + d}{d - 1}(1 - x^2)$ and the main inequality in Proposition 2 (Eq. (3)) hold verbatim.
- **Lean counterexample** (`Papers/arxiv_2410_20209/LegendreSpectralGap.lean`):
  - `Papers.arxiv_2410_20209.Polynomial.eval_sphericalGegenbauerPoly_two_ne_add`: proves $(P_2^{(d)})(x) \neq x^2 + \frac{1 - x^2}{d - 1}$ for all $d \ge 2$ and $x \in (-1, 1)$.
  - `Papers.arxiv_2410_20209.Polynomial.eval_sphericalGegenbauerPoly_three_two_zero_ne_add`: concrete disproof at $d = 3$, $x = 0 \in [-1, 1]$, where $P_2^{(3)}(0) = -1/2 \neq +1/2$.
- **Amended Lean statements** (`Papers/arxiv_2410_20209/LegendreSpectralGap.lean`):
  - `Papers.arxiv_2410_20209.Polynomial.eval_sphericalGegenbauerPoly_two_eq`: proves $P_2^{(d)}(x) = x^2 - \frac{1 - x^2}{d - 1}$ for all $d \ge 2$ and $x \in \mathbb{R}$.
  - `Papers.arxiv_2410_20209.Polynomial.one_sub_eval_sphericalGegenbauerPoly_two`: proves $1 - P_2^{(d)}(x) = \frac{d}{d - 1}(1 - x^2)$ for all $d \ge 2$ and $x \in \mathbb{R}$.

## Source & Attribution

- **Title**: *On a pointwise inequality for even Legendre polynomials in high dimensional spheres*
- **Author(s)**: Shirong Chen, Yi C. Huang, Jian-Yang Zhang
- **Copyright**: Copyright © 2024 Shirong Chen, Yi C. Huang, Jian-Yang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20209v1 (`arXiv:2410.20209v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical statements and proofs in Sections 1 and 2 of `main.tex` (`arXiv:2410.20209v1`) without `sorry` or non-standard axioms:

- **Canonical spherical harmonic and Legendre carriers**: The unit sphere $\mathbb{S}^{d-1}$ in ambient dimension $d \ge 2$ is modeled as `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` equipped with the Euclidean surface measure `MeasureTheory.Measure.toSphere volume` (shown equal to the Riemannian volume measure `TauCeti.riemannianVolume (𝓡 (d - 1))`) and intrinsic Riemannian Laplace–Beltrami operator `TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1))`. The normalized Legendre polynomials $P_\ell^{(d)}$ are `Polynomial.sphericalGegenbauerPoly ℝ d ℓ`, and the unique axially symmetric spherical harmonics are constructed directly from `MvPolynomial.zonalHarmonic` in `MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ`.
- **Reusable Laplace integral infrastructure**: The Laplace integral representations for classical Gegenbauer polynomials (`Polynomial.gegenbauerPoly`), normalized spherical Gegenbauer polynomials (`Polynomial.sphericalGegenbauerPoly`), and classical 3D Legendre polynomials (`Polynomial.legendre`) are developed in `PaperLib/Analysis/OrthogonalPolynomials/GegenbauerLaplace.lean`.
- **Note on the quadratic-form Poincaré inequality**: Both the factor-`2` operator inequality `2 * C_P(d, b) * ⟨-ℬ_b f, f⟩ ≤ ⟨-Δ f, f⟩` (with exact equality on degree-$2$ antipodally even spherical harmonics) and the stated operator inequality `C_P(d, b) * ⟨-ℬ_b f, f⟩ ≤ ⟨-Δ f, f⟩` (obtained by halving when $C_P(d, b) \langle -\mathcal{B}_b f, f \rangle \ge 0$), together with the symmetric jump-form Poincaré inequality `C_P(d, b) * ∬ (f(σ') - f(σ))² b(σ' · σ) ≤ ⟨-Δ f, f⟩`, are formalized for antipodally even $C^2$ functions on $\mathbb{S}^{d-1}$.
- **Minor intermediate sign slip**: An intermediate step on line 179 of `main.tex` contains a sign typo in the formula for $P_2(x)$, documented and disproved in `## Formalization Notes`.

## Module Structure

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| `PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace` | Laplace integral representations of Gegenbauer, spherical Legendre, and classical Legendre polynomials on `[-1, 1]` and `[0, π]`, uniform `[-1, 1]` bounds for `d ≥ 2`, and off-interval sharpness | Section 2, Lemma 5 |
| `Papers.arxiv_2410_20209.TrigonometricBounds` | $d = 2$ cosine evaluation $P_\ell^{(2)}(\cos\Theta) = \cos(\ell\Theta)$, sum-to-product and double-angle equivalences (Eq. (4) and Eq. (5)), inductive odd-multiple sine bounds, Lemma 6, and complex difference-integrand upper bounds | Section 2, Eq. (4)–(6) and Lemma 6 (lines 114–169) |
| `Papers.arxiv_2410_20209.SphericalBoltzmann` | Intrinsic spherical Laplacian eigenvalues $\lambda_\ell = \ell(\ell + d - 2)$ on `Fin d`, existence and uniqueness of axially symmetric spherical harmonics $Y_\ell(\sigma) = P_\ell^{(d)}(e \cdot \sigma)$, unified Funk–Hecke formula for all $d \ge 2$, spherical Boltzmann collision operator $\mathcal{B}_b$, explicit Poincaré constant $C_P(d, b)$, and modal Parseval / symmetric jump identities | Section 1, lines 71–94 |
| `Papers.arxiv_2410_20209.LegendreSpectralGap` | Gamma moment evaluations, repaired degree-`2` Legendre formula and sign-slip counterexamples, Proposition 2 (Eq. (3)), telescoping derivation of Proposition 1 (Eq. (1), Remark 3), Boltzmann–Laplace eigenvalue comparison (Eq. (2)), spherical Poincaré inequalities for antipodally even $C^2$ functions, $\mathbb{S}^2$ joint non-vacuity/equality witness, and odd-mode sharpness | Section 1 (Proposition 1, Eq. (1)–(3), Proposition 2, Remark 3) & Section 2 (lines 170–181) |
| `Papers.arxiv_2410_20209` | Umbrella re-exporting all paper modules and `GegenbauerLaplace` | Full paper |

## Verification

All modules build cleanly with zero `sorry`s, pass `runLinter`, satisfy the Lean `module` system checks, and depend solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
lake exe runLinter --no-build PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
lake exe module-system PaperLib
lake exe axioms --module Papers.arxiv_2410_20209
lake exe axioms --module PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
```
