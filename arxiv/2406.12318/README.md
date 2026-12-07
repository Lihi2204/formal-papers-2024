# Intrinsic Phenomena of Delta Shock Waves in a More Realistic Chaplygin Aw–Rascle Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Priyanka and M. Zafar, *"Intrinsic phenomena of delta shock waves in a more realistic Chaplygin Aw–Rascle model"* (`arXiv:2406.12318`).

## Source & Attribution

- **Title**: *Intrinsic phenomena of delta shock waves in a more realistic Chaplygin Aw-Rascle model*
- **Author(s)**: Priyanka, M. Zafar
- **Copyright**: Copyright © 2025 Priyanka, M. Zafar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12318 (`arXiv:2406.12318v2`); DOI: https://doi.org/10.1080/00036811.2025.2537681; Published (math.AP, DOI 10.1080/00036811.2025.2537681)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2406_12318` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Sections 1–3 (Analytical Theory)**: Completely formalized, including the extended Chaplygin pressure law on $(0, 1/a)$, strict hyperbolicity, genuine nonlinearity of the 1-characteristic family and linear degeneracy of the 2-characteristic family, elementary waves ($R$, $J$, $S$), phase-plane decomposition into Regions $I$ and $II$, unique intermediate state $(\varrho_*, \upsilon_r)$, weak conservation law verification (`\eqref{p22}`), Lemmas 3.1–3.4, Theorem 3.5 (pointwise velocity limit, vanishing intermediate flux, 1D weak convergence, and 2D spacetime distributional convergence on `TestFunction` to $H(x - \upsilon_r t) + \varrho_l(\upsilon_l - \upsilon_r)t\,\delta_{x = \upsilon_r t}$), uniform density boundedness in Region $I(b)$, and non-vacuum lower bounds in Region $II$.
- **Section 4 (Numerical Scheme & Benchmark Regimes)**: Scoped to the exact Split-Coefficient Matrix eigendecomposition $B = R \Lambda L$, flux splitting $B^\pm = \frac{1}{2}(B \pm |B|)$, first-order upwind scheme operator, constant-state preservation, and exact phase-plane regime classification of the three benchmark initial-data sets (`\eqref{p107}`–`\eqref{p109}`). Finite-difference mesh execution and figure plotting are outside the formalization scope.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_12318.lean` | All | Root export module re-exporting all submodules |
| `Papers/arxiv_2406_12318/Basic.lean` | Sections 1–2 (`\eqref{p1}`–`\eqref{p5}`) | Parameters, extended Chaplygin pressure $p(\varrho)$, derivatives and boundary limits on $(0, 1/a)$, Jacobian $B$, eigenvalues, eigenvectors, genuine nonlinearity & linear degeneracy |
| `Papers/arxiv_2406_12318/ElementaryWaves.lean` | Section 2 (`\eqref{p6}`–`\eqref{p12}`) | Self-similar smooth solution trichotomy, 1-rarefaction wave $R$ and $\partial_\varrho \lambda_1 < 0$, contact discontinuity $J$, Rankine–Hugoniot jump relations, Lax-admissible 1-shock $S$ |
| `Papers/arxiv_2406_12318/RiemannSolution.lean` | Sections 2–3 (`\eqref{p13}`–`\eqref{p15}`, `\eqref{p21}`–`\eqref{p22}`, `\eqref{p31}`–`\eqref{p33}`) | Phase-plane regions $I$ and $II$, unique intermediate state $(\varrho_*, \upsilon_r)$, explicit $S + J$ and $R + J$ solutions, self-similar weak conservation law `\eqref{p22}` |
| `Papers/arxiv_2406_12318/DeltaShockLimit.lean` | Section 3 (Lemmas 3.1–3.4, Theorem 3.5, `\eqref{p17}`–`\eqref{p33}`) | Subregions $I(a)$ and $I(b)$, vanishing-pressure limit $(a, A) \to (0^+, 0^+)$, $\varrho_* \to +\infty$, wave-speed coalescence, shock-layer mass, 1D & 2D spacetime delta-shock convergence, Region $I(b)$ boundedness, Region $II$ non-vacuum |
| `Papers/arxiv_2406_12318/NumericalScheme.lean` | Section 4 (`\eqref{p101}`–`\eqref{p109}`) | Split-Coefficient Matrix factorization $B = R\Lambda L$, flux splitting $B^\pm$, first-order upwind operator, and regime verification for benchmark Riemann data |
