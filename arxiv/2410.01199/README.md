# Some Identities on Degenerate Trigonometric Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Some identities on degenerate trigonometric functions* by Taekyun Kim and Dae San Kim (`arXiv:2410.01199v1` / `arXiv:2410.01199v1`).

## Source & Attribution

- **Title**: *Some identities on degenerate trigonometric functions*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01199 (`arXiv:2410.01199v1`, `arXiv:2410.01199v1`, submitted 2024-10-01); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate derivations, main theorems, and classical $\lambda \to 0$ specializations in Sections 1–3 of `arXiv:2410.01199v1` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture assumptions. All paper-specific definitions and theorems are placed in `namespace Papers.arxiv_2410_01199`, reusing `degenerateDescFactorial` and `Real.degenerateExp` from `PaperLib.Combinatorics.Enumerative.DegenerateStirling` together with Mathlib's Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T`.

Routine analytic domain guards are stated explicitly:
- On $1 + \lambda a > 0$ (extending the convergence disk $|\lambda a| < 1$ of the power series $e_\lambda^z(a) = \sum_{n=0}^\infty (z)_{n,\lambda} a^n / n!$), the base $e_\lambda(a) = (1 + \lambda a)^{1/\lambda}$ (with $e_0(a) = e^a$) is strictly positive and $\log e_\lambda(a) \neq 0 \iff a \neq 0$.
- The multiple-angle tangent and cotangent summation identities carry $0 < m$, $a \neq 0$ (per Section 1), and $\sin_\lambda(2mt : a) \neq 0$, which is proved equivalent to nonvanishing of all $2m$ shifted cosine and sine denominators on the right-hand side.

## Module Mapping

- [`Papers/arxiv_2410_01199.lean`](Papers/arxiv_2410_01199/): top-level umbrella re-exporting all modules of the formalization.
- [`Papers/arxiv_2410_01199/Defs.lean`](Papers/arxiv_2410_01199/Defs.lean): Section 1 complex-exponent degenerate exponential `complexDegenerateExp` (with power-series convergence on $|\lambda t| < 1$ and $\lambda \to 0$ limit), degenerate hyperbolic functions (`degenerateCosh`, `degenerateSinh`, `degenerateTanh`, `degenerateCoth`), degenerate trigonometric functions (`degenerateCos`, `degenerateSin`, `degenerateTan`, `degenerateCot`, Equations (1)–(3), and $\lambda \to 0$ limits), and Section 2 Pythagorean, double-angle, angle-addition/subtraction, and differentiation identities (Equations (4)–(7), Theorem 2.1, and Theorem 2.2).
- [`Papers/arxiv_2410_01199/MultipleAngle.lean`](Papers/arxiv_2410_01199/MultipleAngle.lean): Section 2 cyclotomic product, shifted degenerate cosine and sine product formulas, logarithmic derivative identities, and multiple-angle tangent and cotangent summation theorems (Equations (8)–(15), Theorem 2.3, and Theorem 2.4); Chebyshev recurrences, the degree-$m$ polynomial $K_m$ (`oddSinPoly`) and its root factorization, and the odd-multiple degenerate sine product formula (Equations (16)–(28) and Theorem 2.5); Section 2–3 classical $\lambda \to 0$ specializations; and a joint intended-domain non-vacuity witness (`exists_multipleAngle_intended_domain_witness`).
- `## Formalization Notes`: statement discrepancy record (`None.`).
