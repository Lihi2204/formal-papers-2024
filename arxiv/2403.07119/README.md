# Solvability of a Class of Systems of Quadratic Integral Equations (`arXiv:2403.07119v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yuming Chen and Vitali Vougalter, *"Solvability of a class of
systems of quadratic integral equations"* (`arXiv:2403.07119v1`, 2024), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Complete formalization of all definitions, standing assumptions (Assumptions 1.1 and 1.2),
intermediate functional-analytic and integral estimates, main results (Theorems 1.3 and 1.4), the
nontriviality observation for $u = u_0 + u_p$, and a concrete non-degenerate $N = 2$ instantiation
with Lorentzian kernels and potentials.

## Module Map

- [`Papers/arxiv_2403_07119.lean`](Papers/arxiv_2403_07119/): Public umbrella re-exporting all
  formalized modules.
- [`Papers/arxiv_2403_07119/C1Ball.lean`](Papers/arxiv_2403_07119/C1Ball.lean): Uniform supremum norm $\|\cdot\|_{C(I)}$,
  coordinate partial derivatives $\partial/\partial z_n$, scalar $C^1(I)$ and vector
  $C^1(I, \mathbb{R}^N)$ norms, closed ball $D_M$, gradient operator-norm bounds, and segment
  integral / Lipschitz / sublinear bounds on closed Euclidean balls.
- [`Papers/arxiv_2403_07119/Setup.lean`](Papers/arxiv_2403_07119/Setup.lean): Vector Sobolev space
  $H^1(\mathbb{R}, \mathbb{R}^N)$, canonical continuous representative, vector Agmon inequality,
  closed balls $B_\rho$ and $I$, Assumptions 1.1 and 1.2, constant $Q$, $W^{1,\infty}(\mathbb{R})$
  multiplier instantiation, auxiliary operator $\tau_g$, and pointwise equivalence of systems
  (\ref{p}) and (\ref{pert}).
- [`Papers/arxiv_2403_07119/Existence.lean`](Papers/arxiv_2403_07119/Existence.lean): Section 2 self-mapping and
  contraction estimates (\ref{auxub})–(\ref{sigm}), Theorem 1.3 (`theorem_1_3` and
  `theorem_1_3_sqrt_two`), and nontriviality of $u = u_0 + u_p$ (`resultingSolution_ne_zero`).
- [`Papers/arxiv_2403_07119/Continuity.lean`](Papers/arxiv_2403_07119/Continuity.lean): Section 3 stability estimates
  (\ref{up1up2})–(\ref{p1p2}), Theorem 1.4 (`theorem_1_4` and `theorem_1_4_sqrt_two`), and
  concrete non-degenerate $N = 2$ instantiation (`witness_satisfies_theorem_1_3_and_1_4`).
- `## Formalization Notes`: Source-discrepancy record (`None.`).

Shared whole-line Sobolev prerequisites are formalized in
`PaperLib/Analysis/Sobolev/RealLineAlgebra.lean` ($H^1(\mathbb{R})$ Banach-algebra multiplication
bound and $W^{1,1}(\mathbb{R}) \times L^2(\mathbb{R}) \to H^1(\mathbb{R})$ Young–Sobolev
convolution) and `PaperLib/Analysis/Sobolev/RealLineMultiplier.lean` ($W^{1,\infty}(\mathbb{R})$
multiplier action on $H^1(\mathbb{R})$ and whole-line FTC constructors).

## Source & Attribution

- **Title**: *Solvability of a class of systems of quadratic integral equations*
- **Author(s)**: Yuming Chen, Vitali Vougalter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.07119 (`arXiv:2403.07119v1`); arXiv math.AP (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
