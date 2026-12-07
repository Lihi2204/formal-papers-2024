# The Laurent-Horner method for validated evaluation of Chebyshev expansions (`arXiv:2409.14952`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Jared L. Aurentz, Behnam Hashemi
- **Journal**: *Applied Mathematics Letters* (DOI: `10.1016/j.aml.2019.106113`)
- **arXiv identifier**: `arXiv:2409.14952` (staged manuscript: `AML_AML-D-19-01680.tex`; no explicit `vN` revision metadata file is bundled beyond the 2024-09-23 source notice)
- **Umbrella target**: `Papers.arxiv_2409_14952` ([`Papers/arxiv_2409_14952.lean`](Papers/arxiv_2409_14952/))
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *The Laurent-Horner method for validated evaluation of Chebyshev expansions*
- **Author(s)**: Jared L. Aurentz, Behnam Hashemi
- **Copyright**: Copyright © 2024 Jared L. Aurentz, Behnam Hashemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14952 (`arXiv:2409.14952v1`); DOI: https://doi.org/10.1016/j.aml.2019.106113
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, identities, interval enclosure algorithms, operation-count complexity bounds, radius-amplification estimates, eigenvector condition-number divergence results, and quality metrics from Sections 1–3 (Equations (1)–(6)) of the paper over exact real intervals, complex rectangles, Rump midpoint–radius complex discs, and fixed-point integer-scaled intervals (`PaperLib.NumericalAnalysis.IntervalArithmetic`, `PaperLib.NumericalAnalysis.Approximation.Joukowsky`, `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis`).

**Empirical benchmark note**: The MATLAB/INTLAB execution times and Chebfun `randfun(0.0007)` floating-point plots in Figures 1–2 of Section 3 are empirical software runs outside the scope of a purely mathematical formalization. Their underlying metrics (`rad`, `correctDigits`, `meanCorrectDigits`), degree-9150 perturbation bound (`rc ≤ 2 × 10⁻¹⁵`), `O(n)` arithmetic operation count, asymptotic dominance over interval companion-matrix Clenshaw iteration, and boundary superiority at `x = ±1` are proved rigorously, complemented by kernel-verified fixed-point interval certificates (`by decide`) at interior and boundary points.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1, Eqs. (1)–(3) | Finite Chebyshev expansions, Clenshaw backward recurrence & algebraic correctness, $2 \times 2$ companion dynamical system | [`Clenshaw.lean`](Papers/arxiv_2409_14952/Clenshaw.lean) |
| Section 1, Eqs. (4)–(5) | Spectral decomposition $M = V D V^{-1}$, diagonalized iteration, spectral radii $\rho(\lvert D \rvert) = 1$ vs. $\rho(\lvert M \rvert) \in [1, 1 + \sqrt{2}]$, Euclidean condition number $\kappa_2(V) \to \infty$ as $x \to \pm 1$ | [`SpectralClenshaw.lean`](Papers/arxiv_2409_14952/SpectralClenshaw.lean) |
| Section 2, Eq. (6) | Joukowski conformality, Bernstein ellipses, 2-to-1 unit-circle fiber & companion spectrum, Chebyshev–Laurent conversion, eigenvector-avoiding cancellation | [`JoukowskyChebyshev.lean`](Papers/arxiv_2409_14952/JoukowskyChebyshev.lean) |
| Sections 1–3 & Abstract | Inverse-Joukowski & two-step Laurent–Horner evaluators, inclusion soundness on $[-1, 1]$, `2 * n + 3 = O(n)` operation count, zero-amplification disc radius bounds, `correctDigits` / `meanCorrectDigits` & degree-9150 bound, comparison with interval Clenshaw & eigenvalue Clenshaw, fixed-point `by decide` certificates | [`LaurentHorner.lean`](Papers/arxiv_2409_14952/LaurentHorner.lean) |

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2409_14952'
```
