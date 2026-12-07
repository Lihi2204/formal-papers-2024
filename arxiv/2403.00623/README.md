# Analysis of the Particle Relaxation Method for Generating Uniform Particle Distributions in Smoothed Particle Hydrodynamics (`arXiv:2403.00623v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in `ex_article.tex` (`arXiv:2403.00623v1`) during formalization, together with constructive counterexamples verified in [`Papers/arxiv_2403_00623/Errata.lean`](Papers/arxiv_2403_00623/Errata.lean).

### 1. Exterior Negativity in the Smoothed-Analytical Volume Fraction (Section 3.1, Eq. (10))

- **Source location**: `ex_article.tex`, Section 3.1, Eq. (10) (lines 221–229).
- **Note**: Eq. (10) states
  $$0 \le P(-\phi(\mathbf{x})) = 1 - 2\int_{-\phi(\mathbf{x})}^h W_1(\max\{r, 0\}, h)\,dr \le 1$$
  and remarks that the left equality holds if and only if $\phi(\mathbf{x}) \in [0, \infty)$. When $\phi(\mathbf{x}) > 0$ (outside the domain $\mathscr{D} = \{\phi \le 0\}$), the lower integration limit $-\phi(\mathbf{x})$ is strictly negative, and $\max\{r, 0\} = 0$ on $[-\phi(\mathbf{x}), 0]$. Splitting the integral at $0$ gives
  $$1 - 2\left(\int_{-\phi(\mathbf{x})}^0 W_1(0, h)\,dr + \int_0^h W_1(r, h)\,dr\right) = 1 - 2\left(\phi(\mathbf{x})\,W_1(0, h) + \frac{1}{2}\right) = -2\,\phi(\mathbf{x})\,W_1(0, h) < 0,$$
  violating $0 \le P(-\phi(\mathbf{x}))$.
- **Counterexample and formalization**: Proved in `rawSmoothedVolumeFraction_neg_of_pos` and instantiated concretely on $\mathbb{R}^2$ with the normalized quintic Wendland kernel ($h = 1$), the unit disk $\mathscr{D} = \{\|\mathbf{x}\| \le 1\}$, and $\mathbf{x}_0 = (3/2, 0)$ ($\phi(\mathbf{x}_0) = 1/2 > 0$), where Eq. (10) evaluates to $-3/2 < 0$ (`rawSmoothedVolumeFraction_unitDisk_counterexample`). Placing $\max\{-\phi(\mathbf{x}), 0\}$ in the lower integration limit (`smoothedVolumeFraction`) coincides identically with Eq. (10) on $\mathscr{D} = \{\phi \le 0\}$ (`smoothedVolumeFraction_eq_rawSmoothedVolumeFraction_of_nonpos`) while satisfying $0 \le P(-\phi(\mathbf{x})) \le 1$ globally (`smoothedVolumeFraction_nonneg`, `smoothedVolumeFraction_le_one`, `smoothedVolumeFraction_eq_zero_iff`).

### 2. Sign in the Definition of the Deep-Interior Region $\mathscr{D}_i$ (Section 3, line 173)

- **Source location**: `ex_article.tex`, line 173 (compared with line 229).
- **Note**: Alongside the boundary band $\mathscr{D}_b = \{\mathbf{x} \in \mathbb{R}^d : \phi(\mathbf{x}) \in (-h, 0)\}$, line 173 writes $\mathscr{D}_i = \{\mathbf{x} \in \mathbb{R}^d : \phi(\mathbf{x}) < h\}$ (missing the minus sign in $-h$). With $\phi(\mathbf{x}) < h$, $\mathscr{D}_i$ contains the entire boundary band $(-h, 0)$ and part of the exterior $[0, h)$, whereas the deep interior where $P(-\phi(\mathbf{x})) = 1$ is $\{\mathbf{x} \in \mathbb{R}^d : \phi(\mathbf{x}) \le -h\}$ (as stated in line 229).
- **Counterexample and formalization**: Proved in `deepInterior_sign_counterexample` on $\mathbb{R}^2$ for the disk of radius $2$ and $h = 1$ at $\mathbf{x}_1 = (3/2, 0)$, where $\phi(\mathbf{x}_1) = -1/2 < 1 = h$ yet $\mathbf{x}_1 \in \mathscr{D}_b$ and $P(-\phi(\mathbf{x}_1)) < 1$. All interior theorems (`boundaryErrorTerm_eq_zero_of_interior`, `discreteTotalError_eq_interior_of_interior`) use the sharp condition $\phi(\mathbf{x}_i) \le -h$.

### 3. Bound Direction on Near-Boundary Particle Volumes (Section 5.2, lines 473 and 485, Eq. (33))

- **Source location**: `ex_article.tex`, lines 473 and 485 (Eq. (33)).
- **Note**: Line 473 assumes $N_1$ near-boundary particles "each with unknown volume but bounded by $v_b = O(h)$" (an upper bound $v_p \le v_b$), and Eq. (33) (line 485) deduces
  $$\tilde{v} v_0 \left(-N_1 \frac{1}{v_b} + N_2 \frac{1}{v_c^d}\right) \le E_P \le \tilde{v} v_0 \left(N_1 \frac{1}{v_b} + N_2 \frac{1}{v_c^d}\right).$$
  Bounding $1 / v_p \le 1 / v_b$ from above requires a positive *lower* bound $0 < v_b \le v_p$ (such as $v_b = (M W(0))^{-1}$ from Section 3.2, Eq. (15)), whereas an upper bound $v_p \le v_b$ gives $1 / v_p \ge 1 / v_b$ and does not imply the upper inequality in Eq. (33).
- **Counterexample and formalization**: Proved in `boundaryVolume_upperBound_counterexample` via a two-particle configuration on $\mathbb{R}^2$ with the quintic Wendland kernel ($h = 1$, $v_b = 1$) where $v_p \le v_b$ holds yet $E_P = 2\pi / 7 > 1 + \pi / 7$. Under the lower-bound hypothesis $0 < v_b \le v_p$, both inequalities in Eq. (33) hold (`boundedPatternError_sandwich`).

## Source & Attribution

- **Title**: *Analysis of the particle relaxation method for generating uniform particle distributions in smoothed particle hydrodynamics*
- **Author(s)**: Yu Fan, Xiaoliang Li, Shuoguo Zhang, Xiangyu Hu, Nikolaus A. Adams
- **Copyright**: Copyright © 2024 Yu Fan, Xiaoliang Li, Shuoguo Zhang, Xiangyu Hu, Nikolaus A. Adams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00623 (`arXiv:2403.00623v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical results, derivations, and structural propositions of `arXiv:2403.00623v1` (`ex_article.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on compactly supported $C^1$ radial mollifiers (`PaperLib.NumericalAnalysis.RadialKernel.Basic`) and normalized $d$-dimensional quintic Wendland kernels (`PaperLib.NumericalAnalysis.RadialKernel.Wendland`):

- **Time-Stepping & Interior Gradient Equivalence (`Sections 2, 3.1, 3.3, 6`, `Appendix A`)**: pairwise SPH repulsive force laws, equivalence between zero-reset acceleration stepping and acoustic pseudo-force stepping (including $c = 1/32 \leftrightarrow \Delta t = \frac{1}{4}\sqrt{h / \max_i \|\mathbf{F}_i\|}$), smoothed domain volume fraction bounds, exact coordinatewise Euclidean gradient $-\nabla_{\mathbf{x}_i} E_{\mathrm{int}}$, scale invariance under replacing $\tilde{v}$ by $v_0$, monotone energy dissipation $dE_{\mathrm{int}}/dt \le 0$ along gradient trajectories, and comparison with damped inertial SPH relaxation.
- **Optimization Objective & Positivity (`Section 3.1–3.2`)**: discrete particle-based and smoothed-analytical volume fractions, total mass conservation $\int_{\mathbb{R}^d} \alpha(\mathbf{x})\,d\mathbf{x} = \mathcal{V}$, local particle volume bounds $(M W(0))^{-1} \le v_i \le W(0)^{-1}$, near-boundary quadrature bounds, and unconditional non-negativity $E_{\mathrm{disc}} \ge \mathcal{V}(\tilde{v}/H - 1) \ge \mathcal{V}(\tilde{v}/\bar{v} - 1) \ge 0$ via the arithmetic–harmonic mean inequality.
- **Bounded-Domain Correction & Multi-Region Decomposition (`Section 4`, `Appendix C`)**: 1D boundary force balance via the Fundamental Theorem of Calculus, continuous exterior boundary clamping, exact interior gradient identification $-\nabla_{\mathbf{x}_i} E_{\mathrm{disc}}$ on $\{\phi < 0\}$, hexagonal first-layer wall-distance counterexample ($\sqrt{3}\Delta x / 4 < \Delta x / 2$) to surface bounding, and concentric disk/annulus signed-distance decomposition.
- **2D Bravais Lattices & Pattern Prediction (`Section 5`, `Appendix B`)**: non-degenerate planar Bravais bases, cutoff-box independence, characteristic volumes $v_c$, unit-area parameterizations of all five planar Bravais families (`Table 1`), variational inclusion hierarchy $v_{\mathrm{square}} \le v_{\mathrm{rectangle}} \le v_{\mathrm{parallelogram}}$ and $v_{\mathrm{hexagon}} \le v_{\mathrm{diamond}} \le v_{\mathrm{parallelogram}}$, 2D quintic Wendland scale invariance under $dp = \sqrt{v_0}$, and bounded-domain boundary/interior asymptotic equivalence as $N \to \infty$.

*(Numerical simulation outputs and floating-point tables in `Table 2` / `Table 3` / `Figs. 6–15` are empirical simulation plots/tables rather than symbolic theorems; the underlying analytical lattice functionals and characteristic-volume variational formulas in `Eq. (37)` are formalized in full.)*

## Module Map

- [`Papers/arxiv_2403_00623.lean`](Papers/arxiv_2403_00623/) — Root umbrella exporting all formalization modules.
- [`Papers/arxiv_2403_00623/PlanarBravais.lean`](Papers/arxiv_2403_00623/PlanarBravais.lean) — 2D Bravais lattice bases, characteristic volumes, unit-area families, and variational hierarchy (`Section 5.1`, `Appendix B`).
- [`Papers/arxiv_2403_00623/OptimizationFramework.lean`](Papers/arxiv_2403_00623/OptimizationFramework.lean) — Volume fractions, local particle volume bounds, boundary error estimate, and AM–HM non-negativity (`Section 3.1–3.2`).
- [`Papers/arxiv_2403_00623/RelaxationDynamics.lean`](Papers/arxiv_2403_00623/RelaxationDynamics.lean) — SPH repulsive forces, time-step equivalence, exact interior gradient, energy dissipation, and damped inertial comparison (`Sections 2, 3.1, 3.3, 6`, `Appendix A`).
- [`Papers/arxiv_2403_00623/BoundaryExtension.lean`](Papers/arxiv_2403_00623/BoundaryExtension.lean) — Boundary compensating force, bounded-domain gradient, hexagonal wall-distance counterexample, and nested circle/annulus decomposition (`Section 4`, `Appendix C`).
- [`Papers/arxiv_2403_00623/PatternPrediction.lean`](Papers/arxiv_2403_00623/PatternPrediction.lean) — Characteristic-volume pattern selection, 2D Wendland scaling under $dp = \sqrt{v_0}$, and bounded-domain asymptotic sandwich bounds (`Section 5`, `Appendix B`).
- [`Papers/arxiv_2403_00623/Errata.lean`](Papers/arxiv_2403_00623/Errata.lean) — Constructive counterexamples for the source statement discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes` — Statement discrepancies and repairs for `arXiv:2403.00623v1`.
