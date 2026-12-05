# Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave Equations (`arXiv:2402.16669`)

## Formalization Notes

### 1. Parenthesization in the Dispersive Entropy Source Term $M_\alpha$ (`dispersive_SWE.tex`, Theorem 2.1, line 333)

- **Source location**: `dispersive_SWE.tex`, Section 2.2, Theorem 2.1 (Eq. (2.21), line 333) and the accompanying dispersive entropy flux $F_\alpha(\mathbf{u})$ (line 351), in `arXiv:2402.16669`.
- **Note**: In the statement of Theorem 2.1, the dispersive contribution $M_\alpha$ is printed as
  $$M_\alpha = g\bigl((h + b)\hat\alpha(\hat\alpha(h + b)_x)_x\bigr)_x - \frac{1}{2}g(\hat\alpha(h + b)_x^2)_x + \frac{1}{2}\bigl(v^2\hat\alpha(\hat\alpha(h + b)_x)_x\bigr)_x,$$
  where the middle term writes $\hat\alpha(h + b)_x^2$ instead of $(\hat\alpha(h + b)_x)^2$ (and similarly $-\frac{1}{2}g\hat\alpha(h + b)_x^2$ instead of $-\frac{1}{2}g(\hat\alpha(h + b)_x)^2$ in $F_\alpha(\mathbf{u})$ on line 351). Because $\hat\alpha(x)$ varies in space with the still water depth $D(x)$, expanding the product rule for $g(h + b)\bigl(\hat\alpha(\hat\alpha(h + b)_x)_x\bigr)_x$ yields
  $$g(h + b)\bigl(\hat\alpha(\hat\alpha(h + b)_x)_x\bigr)_x = g\bigl((h + b)\hat\alpha(\hat\alpha(h + b)_x)_x\bigr)_x - g(h + b)_x\hat\alpha(\hat\alpha(h + b)_x)_x = g\bigl((h + b)\hat\alpha(\hat\alpha(h + b)_x)_x\bigr)_x - \frac{1}{2}g\bigl((\hat\alpha(h + b)_x)^2\bigr)_x.$$
  Note that the paper's semidiscrete proof of Theorem 3.11 (`dispersive_SWE.tex`, lines 817–820) uses $\mathbf{z} = \hat{\boldsymbol{\alpha}} D_1(\mathbf{h} + \mathbf{b})$ and $-g\langle D_1\mathbf{z}, \mathbf{z}\rangle_M$, confirming that $(\hat\alpha(h + b)_x)^2$ is the intended expression.
- **Counterexample & formal repair (`Papers/arxiv_2402_16669/Models.lean`)**:
  - `Papers.arxiv_2402_16669.not_svaerd_kalisch_entropy_balance_law_literal_paper_formula` exhibits an explicit smooth solution of the Svärd–Kalisch equations with $g = 1$, $b(x) = x$, $\hat\alpha(x) = 2 + x$, $\hat\beta(x) = \hat\gamma(x) = 0$, $h(t, x) = 1 + t > 0$, and $v(t, x) = -t$, for which $\partial_t U + \partial_x F = 1$ at $(t, x) = (0, 0)$ while the unparenthesized literal formula evaluates to $5/2 \neq 1$.
  - `Papers.arxiv_2402_16669.svaerd_kalisch_entropy_balance_law` proves the exact continuous balance law $\partial_t U + \partial_x F = M_\alpha + M_\beta + M_\gamma$ and conservation law $\partial_t \hat U + \partial_x \hat F = 0$ with the corrected middle term $-\frac{1}{2}g\bigl((\hat\alpha(h + b)_x)^2\bigr)_x$.

## Source & Attribution

- **Title**: *Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave Equations*
- **Author(s)**: Joshua Lampert, Hendrik Ranocha
- **Copyright**: Copyright © 2025 Joshua Lampert, Hendrik Ranocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16669 (`arXiv:2402.16669`); DOI: https://doi.org/10.1007/s44207-025-00006-3; Computational Science and Engineering 2(2), 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all analytical definitions, lemmas, and theorems in Joshua Lampert and Hendrik Ranocha, *Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave Equations* (`arXiv:2402.16669`, `dispersive_SWE__arXiv.tex` -> `dispersive_SWE.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Continuous Dispersive Shallow Water Models (`Papers/arxiv_2402_16669/Models.lean`, Section 2)**:
  - Classical 1D shallow water equations (`eq:swe-mass`--`eq:swe-momentum`, `eq:balance-law`, `eq:swe-prim1`--`eq:swe-prim2`), mathematical partial entropy pair `(U, F)` (`eq:entropy-swe`--`eq:entropy-flux-swe`), primitive-variable energy (`eq:entropy-swe-prim`), entropy-flux compatibility, smooth entropy balance law, and lake-at-rest equilibrium.
  - Variable-bathymetry BBM–BBM system (`eq:BBMBBM1`--`eq:BBMBBM2`), conservation form, continuous energy conservation law (`eq:primitive-total-entropy`), analytical solitary wave solution (`eq:BBMBBM-soliton1`--`eq:BBMBBM-soliton2`) with full PDE verification, and linear dispersion relation comparison against the Euler phase velocity (`eq:disp-rel-Euler`).
  - Generalized Svärd–Kalisch dispersive shallow water system (`eq:svaerd-kalisch1`--`eq:svaerd-kalisch2`, `eq:SK-coefficients`--`eq:SK-coefficients2`), parameter sets 1–5, modified entropy pair (`eq:mod-entropy`), and the continuous entropy balance law (`th:entropy-cons-SK`) with a parenthesization correction documented in `## Formalization Notes`.
- **Summation-by-Parts Operators (`Papers/arxiv_2402_16669/SbpOperators.lean`, Subsection 3.1)**:
  - Order-accurate derivative matrices (`eq:order`), first-derivative SBP operators (`def:first-derivative-SBP`, `eq:1-sbp`, `eq:1-per-sbp`), first-derivative upwind SBP operators, second-derivative SBP operators (`def:second-derivative-SBP`, `eq:2-per-sbp`), periodic SBP quadrature/skew-symmetry/definiteness properties (`le:per-SBP-prop`), explicit second-order uniform finite-difference SBP operators (`ex:first-sbp-operators`), and Dirichlet/Neumann reflecting boundary projections.
- **BBM–BBM Semidiscretizations (`Papers/arxiv_2402_16669/BbmBbmSemidiscrete.lean`, Subsection 3.2)**:
  - Invertibility of variable-bathymetry elliptic operators, conservation-form equivalence, and linear invariant conservation, quadratic energy conservation, and well-balancedness for central periodic (`th:semi-props-BBMBBM`), upwind periodic (`eq:semi-up-BBM-BBM1`--`eq:semi-up-BBM-BBM2`), reflecting boundary (`th:semi-props-BBMBBM-reflecting`), and upwind reflecting semidiscretizations.
- **Svärd–Kalisch Semidiscretizations (`Papers/arxiv_2402_16669/SvaerdKalischSemidiscrete.lean`, Subsection 3.3)**:
  - Invertibility of the elliptic velocity operator, primitive-variable equivalence, and conservation of total mass, constant-bathymetry total discharge, modified entropy (`eq:discrete-total-mod-entropy`), upwind modified entropy dissipation, and well-balancedness across central periodic (`th:semi-props-SK`), upwind periodic (`eq:semi-up-SK1`--`eq:semi-up-SK2`), and reflecting boundary (`eq:semi-SK1-reflecting`--`eq:semi-SK2-reflecting`) schemes.
- **Relaxation Runge–Kutta Time Integration & Analytical Benchmarks (`Papers/arxiv_2402_16669/RelaxationTimeIntegration.lean`, Subsection 3.4 & Subsection 4.3)**:
  - Fully discrete conservation of linear invariants (`M`, `V`) and nonlinear invariants (`E`, `\hat{E}`), monotone modified-entropy dissipation for upwind schemes, and preservation of lake-at-rest equilibria across arbitrary explicit relaxation Runge–Kutta (RRK) rollouts, together with the discontinuous-bathymetry lake-at-rest benchmark (Subsection 4.3) and a concrete three-node periodic SBP joint non-vacuity witness.
  - Note: Numerical PDE simulations, convergence plots, and experimental gauge comparisons in Section 4 (`sect:results`, Subsections 4.1–4.2 and 4.4–4.6) are computational experiments rather than mathematical theorems and are not part of the formal theorem inventory.

## Module Map

- `Papers/arxiv_2402_16669.lean`: Root re-export module for `Papers.arxiv_2402_16669`.
- `Papers/arxiv_2402_16669/Models.lean`: Continuous shallow water, BBM–BBM, and Svärd–Kalisch models (`Section 2`).
- `Papers/arxiv_2402_16669/SbpOperators.lean`: Summation-by-parts operators and reflecting boundary operators (`Subsection 3.1`).
- `Papers/arxiv_2402_16669/BbmBbmSemidiscrete.lean`: Structure-preserving BBM–BBM semidiscretizations (`Subsection 3.2`).
- `Papers/arxiv_2402_16669/SvaerdKalischSemidiscrete.lean`: Structure-preserving Svärd–Kalisch semidiscretizations (`Subsection 3.3`).
- `Papers/arxiv_2402_16669/RelaxationTimeIntegration.lean`: Fully discrete RRK time integration, lake-at-rest benchmark, and joint non-vacuity witness (`Subsection 3.4`, `Subsection 4.3`).
- `## Formalization Notes`: Formalization notes and compiled-source statement discrepancy analysis.
