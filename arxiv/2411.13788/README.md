# `arxiv-2411.13788` — Gradient Bounds and Liouville Property for a Class of Hypoelliptic Diffusion via Coupling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bin Qian and Beibei Zhang, *Gradient bounds and Liouville property for a
class of hypoelliptic diffusion via coupling* (`arXiv:2411.13788`,
DOI: `10.1515/forum-2023-0413`).

## Scope

All compiled definitions, propositions, theorems, corollaries, and quantitative remarks in
`main.tex` (Sections 1–3) are formalized in Lean 4 inside
`namespace Papers.arxiv_2411_13788`, proved under **standard Lean axioms** with zero `sorry`s.

For the right logarithmic Bakry–Émery and right logarithmic Sobolev inequalities on positive
globally Lipschitz $C^1$/$C^2$ observables (Proposition `prop-BEln-3`, Corollary `BEln-cor-3`, and
Theorem `thm-LSI-3`), the formalization provides:
- unconditional `ℝ≥0∞`-valued inequalities (`*_ennreal`),
- `ℝ`-valued inequalities under integrability of the Fisher-information integrand,
- unconditional `ℝ`-valued inequalities for uniformly positive observables (`*_of_pos_lower_bound`),
  and
- unconditional `ℝ`-valued inequalities for $C^2$ positive bounded observables with bounded second
  derivative via the Glaeser inequality (`glaeser_inequality`, `*_of_bounded_second_deriv`).

## Formalization Notes

Four statement discrepancies in the compiled source `main.tex`
(single staged version, `arXiv:2411.13788`) are verified by compiling counterexamples on the genuine
classical Kolmogorov domain ($r = 1$, $m = (1, 1)$, $B_1 = I_1$) in
`Papers/arxiv_2411_13788/Errata.lean` and repaired in the corresponding theorem modules:

1. **Positive semidefinite vs. positive definite $A_0$ (`main.tex`, lines 91, 101, 591)**:
   Hypothesis `\eqref{ABM}` (line 91) assumes that $A_0$ is an $m_0 \times m_0$ symmetric *positive
   semidefinite* matrix and that each $B_k$ has rank $m_k$, after which line 101 asserts that
   $\mathcal{C}(t) > 0$ (positive definite) for every $t > 0$ and Theorem 3.6 (`Liou3`, line 591)
   asserts that every positive bounded solution to $\mathcal{L} u = 0$ is constant. Positive
   semidefiniteness of $A_0$ alone permits $A_0 = 0$, in which case $\mathcal{C}(t) = 0$ is not
   positive definite for any $t > 0$ and the operator reduces to pure drift
   $\mathcal{L} u(x^{(1)}, x^{(2)}) = \langle x^{(1)}, B_1 \nabla^{(2)} u \rangle$, so any
   non-constant smooth positive bounded function of $x^{(1)}$ alone, such as
   $u(x^{(1)}, x^{(2)}) = 2 + \sin(x^{(1)}_1)$, satisfies $\mathcal{L} u = 0$.
   - *Counterexample*: `Papers.arxiv_2411_13788.erratum_1_posSemidef_counterexample`
     (`Papers/arxiv_2411_13788/Errata.lean`).
   - *Repair*: Assume $A_0$ is symmetric *positive definite* (`A₀.PosDef`, matching
     Lanconelli–Polidoro `[LP94, Proposition 2.1]`), under which `posDef_kolmogorovCov` establishes
     $\mathcal{C}(t) > 0$ for every $t > 0$ and all results of Sections 2–3 hold.

2. **Missing $\ln$ in the reverse logarithmic Bakry–Émery inequality (`main.tex`, Corollary `BEln-cor-3`, `\eqref{zero-t2-3}`, line 438)**:
   Equation `\eqref{zero-t2-3}` (line 438) prints
   $$P_t f(x) \langle E(t) A E^*(t) \nabla P_t f(x), \nabla P_t f(x) \rangle \le 2 P_t(f \Gamma(\ln f))(x)$$
   with $\nabla P_t f(x)$ in place of $\nabla \ln P_t f(x)$ on the left-hand side (repeated in the
   display at line 516). The left-hand side is homogeneous of degree $3$ in $f$ while the right-hand
   side is homogeneous of degree $1$ in $f$; for $r = 1$, $m = (1, 1)$, $A_0 = I_1$, $B_1 = I_1$,
   and $f(x) = 2(2 + \sin(x_1))$ at $t = 1$, $x = 0$, the printed inequality fails strictly
   ($2 P_1(f \Gamma(\ln f))(0) \le 2 < 16 e^{-1}$).
   - *Counterexample*: `Papers.arxiv_2411_13788.erratum_2_belncor3_counterexample`
     (`Papers/arxiv_2411_13788/Errata.lean`).
   - *Repair*: Replace $\nabla P_t f(x)$ with $\nabla \ln P_t f(x)$ on the left-hand side, proved
     in `corollary_2_10_bakryEmery_log_reverse` (and its variants in
     `Papers/arxiv_2411_13788/BakryEmery.lean`).

3. **Missing exponent $2$ in the right Poincaré block expansion (`main.tex`, lines 479–482)**:
   The displayed block expansion of `\eqref{PI-0-3}` (line 480) prints the diagonal $A_0$-seminorm
   terms as $\left\|\prod_{j=1}^k B_j \nabla^{(k+1)} f\right\|_{A_0}$ without the square, which
   scales linearly rather than quadratically in $f$; for $r = 1$, $m = (1, 1)$, $A_0 = I_1$,
   $B_1 = I_1$, and $f(x) = 4 \sin(x_1)$ at $t = 1$, $x = 0$, the printed bound fails strictly.
   - *Counterexample*: `Papers.arxiv_2411_13788.erratum_3_poincare_block_counterexample`
     (`Papers/arxiv_2411_13788/Errata.lean`).
   - *Repair*: Restore the square $\left\|\prod_{j=1}^k B_j \nabla^{(k+1)} f\right\|_{A_0}^2$,
     proved in `poincare_right_block_sum` (`Papers/arxiv_2411_13788/FunctionalInequalities.lean`).

4. **Missing exponent $2$ in the reverse Poincaré block expansion (`main.tex`, lines 483–487)**:
   The displayed block expansion of `\eqref{RPI-0-3}` (line 485) prints the diagonal $A_0$-seminorm
   terms as $\left\|\prod_{j=1}^k B_j \nabla^{(k+1)} P_t f\right\|_{A_0}$ without the square; for
   $r = 1$, $m = (1, 1)$, $A_0 = I_1$, $B_1 = I_1$, and $f(x) = \frac{1}{4}\sin(x_1)$ at $t = 1$,
   $x = 0$, the printed lower bound exceeds the variance strictly.
   - *Counterexample*: `Papers.arxiv_2411_13788.erratum_4_reverse_poincare_block_counterexample`
     (`Papers/arxiv_2411_13788/Errata.lean`).
   - *Repair*: Restore the square $\left\|\prod_{j=1}^k B_j \nabla^{(k+1)} P_t f\right\|_{A_0}^2$,
     proved in `poincare_reverse_block_sum` (`Papers/arxiv_2411_13788/FunctionalInequalities.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2411_13788.lean`](Papers/arxiv_2411_13788/) | Top-level umbrella export |
| [`Defs.lean`](Papers/arxiv_2411_13788/Defs.lean) | Block index space $\mathbb{R}^{m_0} \times \cdots \times \mathbb{R}^{m_r}$, matrices $A, B$, $A_0$-seminorm, iterated block products, block gradients, and carr\'e du champ $\Gamma$ |
| [`Covariance.lean`](Papers/arxiv_2411_13788/Covariance.lean) | Drift exponential $E(t) = \exp(-t B^*)$, coupling directions, controllability covariances $\mathcal{C}(t)$ and $\mathcal{C}_{\mathrm{fwd}}(t)$, homogeneous dilations $\delta_\lambda$, strict positive definiteness $\mathcal{C}(t) > 0$, block-sum identities, and weighted Cauchy–Schwarz |
| [`Semigroup.lean`](Papers/arxiv_2411_13788/Semigroup.lean) | Hypoelliptic Gaussian kernel $h(x, t; \xi, \tau)$, transition measure, standard-Gaussian coupling representation, Chapman–Kolmogorov semigroup property, and polynomial-growth integrability |
| [`Generator.lean`](Papers/arxiv_2411_13788/Generator.lean) | Kolmogorov operator $\mathcal{L} = \frac{1}{2}\mathrm{div}(A D) + \langle x, B D \rangle$, product rule, carr\'e du champ identity $\Gamma(f, g) = \frac{1}{2}(\mathcal{L}(fg) - f\mathcal{L}g - g\mathcal{L}f)$, and chain rule $\mathcal{L}(\Phi \circ f) = \Phi'(f)\mathcal{L}f + \Phi''(f)\Gamma(f)$ |
| [`Calculus.lean`](Papers/arxiv_2411_13788/Calculus.lean) | Smoothness $P_t f \in C^\infty$, Bismut-type gradient formula, and directional derivative commutation with $P_t$ |
| [`Errata.lean`](Papers/arxiv_2411_13788/Errata.lean) | Compiling counterexamples for the four compiled-source statement discrepancies (`erratum_1_posSemidef_counterexample` through `erratum_4_reverse_poincare_block_counterexample`) |
| [`BakryEmery.lean`](Papers/arxiv_2411_13788/BakryEmery.lean) | Section 2.1 (`proposition_2_1_bakryEmery_r1`, `remark_2_2_bakryEmery_r1_lipschitz`, `corollary_2_3_bakryEmery_r1_right`, `corollary_2_3_bakryEmery_r1_reverse`) and Section 2.2 (`proposition_2_5_bakryEmery`, `remark_2_6_bakryEmery_lipschitz`, `remark_2_6_bakryEmery_lq`, `corollary_2_7_bakryEmery_right`, `corollary_2_7_bakryEmery_reverse`, `glaeser_inequality`, `proposition_2_9_bakryEmery_log*`, `corollary_2_10_bakryEmery_log_*`) |
| [`HeatKernelPDE.lean`](Papers/arxiv_2411_13788/HeatKernelPDE.lean) | Matrix Lyapunov ODE, fundamental solution heat equation $\partial_t h = \mathcal{L}_x h$, uniform weighted derivative bounds on $h$, and Gaussian moment estimates |
| [`ParabolicUniqueness.lean`](Papers/arxiv_2411_13788/ParabolicUniqueness.lean) | Classical heat solutions (`IsKolmogorovHeatSolution`) and $\mathcal{L}$-harmonic functions (`IsKolmogorovHarmonic`), generator–semigroup commutation, joint continuity, and quadratic-barrier Phragm\'en–Lindel\"of parabolic uniqueness ($u(x, t) = P_t f(x)$) |
| [`SemigroupInterpolation.lean`](Papers/arxiv_2411_13788/SemigroupInterpolation.lean) | Bakry–\'Emery variance and entropy semigroup interpolation identities (`poincare_semigroup_interpolation`, `logSobolev_semigroup_interpolation`) |
| [`FunctionalInequalities.lean`](Papers/arxiv_2411_13788/FunctionalInequalities.lean) | Section 3, Theorem 3.1 (`theorem_3_1_poincare_right`, `theorem_3_1_poincare_reverse`, repaired block expansions `poincare_right_block_sum`, `poincare_reverse_block_sum`) and Theorem 3.2 (`theorem_3_2_logSobolev_right*`, `theorem_3_2_logSobolev_reverse*`) |
| [`HeatEstimates.lean`](Papers/arxiv_2411_13788/HeatEstimates.lean) | Section 3, Theorem 3.3 (`theorem_3_3_wang_harnack`), Proposition 3.4 (`proposition_3_4_hamilton_gradient_estimate`), Corollary 3.5 (`corollary_3_5_hamilton_harnack`), Theorem 3.6 (`theorem_3_6_liouville`), and intended-domain joint non-vacuity witnesses (`nonvacuity_r1_kolmogorov`, `nonvacuity_r2_kolmogorov`) |

## Source & Attribution

- **Title**: *Gradient bounds and Liouville property for a class of hypoelliptic diffusion via coupling*
- **Author(s)**: Bin Qian, Beibei Zhang
- **Copyright**: Copyright © 2024 Bin Qian, Beibei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13788 (`arXiv:2411.13788v1`); DOI: https://doi.org/10.1515/forum-2023-0413; De Gruyter Mathematics (Crelle / Forum Math. / Adv. Calc. Var.) (Rank #140)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
