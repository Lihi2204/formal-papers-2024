# Stability Analysis of a Three-Dimensional System of Topp Model with Diabetes (`arXiv:2405.00323v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete-time three-dimensional Topp model of glucose ($x$), insulin
($y$), and pancreatic $\beta$-cell mass ($z$) dynamics studied by Z. S. Boxonov and U. A. Rozikov
(`RB-GIB.tex`, `arXiv:2405.00323v1`). All declarations live inside
`namespace Papers.arxiv_2405_00323` and are proved from `Mathlib` under standard Lean axioms.

## Formalization Notes

Checked against `RB-GIB.tex` (`arXiv:2405.00323v1`).

None.

## Source & Attribution

- **Title**: *Stability analysis of a three-dimensional system of Topp model with diabetes*
- **Author(s)**: Z. S. Boxonov, U. A. Rozikov
- **Copyright**: Copyright © 2024 Z. S. Boxonov, U. A. Rozikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00323 (`arXiv:2405.00323v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2405_00323/`](Papers/arxiv_2405_00323/): Directory containing the five
  formalization modules.
- [`Papers/arxiv_2405_00323/Model.lean`](Papers/arxiv_2405_00323/Model.lean): Positive parameter structure `ToppParams`,
  derived bounds $A, B, C$, admissible and two-fixed-point parameter regimes, compact box
  $\Omega$, subboxes $\Omega_1, \Omega_2$, discrete-time evolution operator $W$, forward
  invariance $W(\Omega) \subset \Omega$ (Lemma 1), and numerical parameter configurations.
- [`Papers/arxiv_2405_00323/FixedPoints.lean`](Papers/arxiv_2405_00323/FixedPoints.lean): Exact characterization of fixed
  points $u_1^* = (g_0/g_1, 0, 0)$ and $u_2^* = (x^*, y^*, z^*)$ in $\Omega$ (Proposition 1) and
  nonexistence of periodic points of prime period $p \ge 2$ in $\Omega$ (Theorem 2).
- [`Papers/arxiv_2405_00323/QuadraticRoots.lean`](Papers/arxiv_2405_00323/QuadraticRoots.lean): Complete root-location
  classification for real quadratic polynomials $F(\lambda) = \lambda^2 + B^* \lambda + C^*$
  relative to the unit circle (Lemma 2, items `(i.1)`–`(i.6)`, `(ii)`, `(iii.1)`–`(iii.2)`).
- [`Papers/arxiv_2405_00323/LocalStability.lean`](Papers/arxiv_2405_00323/LocalStability.lean): Hyperbolicity and local
  stability classification for $3 \times 3$ matrices (Definitions 1 and 2, plus semi-attracting),
  Fréchet differentiability and Jacobian $J_W(u)$ of $W$, characteristic polynomials at $u_1^*$
  and $u_2^*$, and local stability of the fixed points (Theorem 1).
- [`Papers/arxiv_2405_00323/GlobalBehavior.lean`](Papers/arxiv_2405_00323/GlobalBehavior.lean): Coordinate recurrences,
  monotonicity and sequential convergence lemmas (Lemma 3), global asymptotic convergence to $u_1^*$
  on $\Omega$ when $r_1^2 < 4 r_2 d_0$ (Theorem 3), forward invariance of $\Omega_1$ and $\Omega_2$
  (Proposition 2), regime-by-regime asymptotic behavior on $\Omega \setminus \Omega_1$, $\Omega_2$,
  and $\Omega_1 \setminus \Omega_2$ when $r_1^2 = 4 r_2 d_0$ (Theorem 4), and trajectory
  convergence for the numerical parameter configurations in Figures 1 and 2 (both initial points
  $(0.5, 0.3, 0.016)$ and $(0.5, 0.18, 0.016)$ in each figure, plus the supplementary $\Omega_2$
  witness $(0.5, 0.1, 0.01)$).

## Mathematical Scope

Every definition, lemma, proposition, and theorem in `RB-GIB.tex`
(Definitions 1–2, Lemmas 1–3, Propositions 1–2, and Theorems 1–4, together with the numerical
trajectory convergence assertions in Figures 1 and 2) is formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4.1 ("Biological interpretation")
summarizes the clinical interpretation of Theorems 3 and 4 in prose without introducing new
mathematical claims.
