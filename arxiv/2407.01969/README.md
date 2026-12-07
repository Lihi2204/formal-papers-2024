# Formalization of `arXiv:2407.01969v1` — *Global Dynamics of a Discrete Mosquito Model with Allee Effect*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to the compiled LaTeX source `main.tex` of
Z.S. Boxonov, *Global Dynamics of a Discrete Mosquito Model with Allee Effect*,
`arXiv:2407.01969v1` (submitted 2024-07-02).

### 1. Section 3, Theorem 1(iii) (`main.tex` lines 351 & 360) — Local Type of $(x_2^*, y_2^*)$ for $\beta > \nu$

- **Source statement (`arXiv:2407.01969v1`, lines 351 & 360)**: For $\beta > \nu$ under the standing
  parameter conditions in Equation (2.2) ($\alpha > 0$, $\beta > 0$, $\gamma > 0$, $0 < \mu \le 1$,
  $d_0 > 0$, $\alpha + d_0 \le 1$, $d_1 = 0$), line 351 states that at $x^* = x_2^*$ both
  $F(1) < 0$ and $F(-1) < 0$ hold for the Jacobian characteristic polynomial
  $F(\lambda) = \lambda^2 + B \lambda + C$, concluding via Lemma 2(iii.1) that $\lambda_1 > 1$ and
  $\lambda_2 < -1$ and therefore in Theorem 1(iii) (line 360) that $(x_2^*, y_2^*)$ is always
  repelling in the sense of Definition 2(2) (both eigenvalues having modulus strictly greater than
  $1$).
- **Analysis**: At $(x_2^*, y_2^*)$, the identity
  \[
    F(1) = \frac{d_0 \mu (\alpha + \gamma \mu)(x_2^*)^2 - \gamma \mu^2 (\alpha + d_0)}
                {(1 + x_2^*)\bigl(\gamma \mu + (\alpha + \gamma \mu) x_2^*\bigr)} < 0
  \]
  always holds, so $J_{W_0}(x_2^*, y_2^*)$ always has one real eigenvalue $\lambda_1 > 1$ (in
  particular, $(x_2^*, y_2^*)$ is unstable). However,
  \[
    F(-1) = F(1) - 2 B
          = F(1) + 2\Bigl(2 - \mu - d_0 - \frac{\alpha}{(1 + x_2^*)^2}\Bigr)
  \]
  is the sum of $F(1) < 0$ and a strictly positive term, so $F(-1)$ can be positive, zero, or
  negative within the admissible parameter region:
  - For the paper's own Example 2 parameters ($\alpha = 2/5$, $\beta = 9$, $\gamma = 1$,
    $d_0 = 1/2$, $\mu = 3/5$, `main.tex` line 814), all standing hypotheses in Equation (2.2)
    and $\beta > \nu = \frac{9}{4}(2 + \sqrt{3})$ hold, $(x_2^*, y_2^*) = (3/5, 1/4)$,
    $F(1) = -9/80 < 0$, and $F(-1) = 11/8 > 0$. By Lemma 2(iii.2), the second eigenvalue lies in
    $(-1, 1)$, so $(x_2^*, y_2^*)$ is a hyperbolic **saddle** under Definition 2(3), not repelling.
  - Conversely, for $\alpha = 1/2$, $\beta = 100$, $\gamma = 1$, $d_0 = 1/2$, $\mu = 1$, one has
    $F(-1) < 0$, so $(x_2^*, y_2^*)$ is indeed **repelling**.
- **Lean counterexample, repelling witness & sharp amended theorem (`Papers/arxiv_2407_01969/FixedPoints.lean`)**:
  - Counterexample on Example 2 parameters:
    `Papers.arxiv_2407_01969.mosquitoAlleeMap_saddle_counterexample_coexistencePtLower` proves that
    $(\alpha, \beta, \gamma, \mu, d_0) = (2/5, 9, 1, 3/5, 1/2)$ satisfies every standing inequality
    of Equation (2.2) and $\nu < \beta$, yet `PaperLib.Dynamics.IsPlanarSaddleFixedPt` holds and
    `¬ PaperLib.Dynamics.IsPlanarRepellingFixedPt` holds at `Papers.arxiv_2407_01969.coexistencePtLower`.
  - Genuine repelling witness:
    `Papers.arxiv_2407_01969.mosquitoAlleeMap_repelling_witness_coexistencePtLower` proves
    `PaperLib.Dynamics.IsPlanarRepellingFixedPt` at $(\alpha, \beta, \gamma, \mu, d_0) = (1/2, 100, 1, 1, 1/2)$.
  - Sharp amended Theorem 1(iii):
    `Papers.arxiv_2407_01969.isPlanarSaddleFixedPt_coexistencePtLower_iff`,
    `Papers.arxiv_2407_01969.not_isPlanarHyperbolicFixedPt_coexistencePtLower_iff`,
    `Papers.arxiv_2407_01969.isPlanarRepellingFixedPt_coexistencePtLower_iff`,
    `Papers.arxiv_2407_01969.coexistencePtLower_stability_trichotomy`, and
    `Papers.arxiv_2407_01969.fixedPt_type_of_gt`.
  - Note that Theorem 4 (global convergence on $\Omega_1(x_2^*, y_2^*)$ and
    $\Omega_2(x_2^*, y_2^*)$) remains unconditionally valid for all $\beta > \nu$ under Equation
    (2.2) regardless of the sign of $F(-1)$
    (`Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower` and
    `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower` in
    `Papers/arxiv_2407_01969/GlobalDynamics.lean`).

### 2. Subsection 4.2, Example 1 (`main.tex` line 811) — Inline Display Formula $\alpha / \mu = 9 - 5\sqrt{3}$

- **Source statement (`arXiv:2407.01969v1`, line 811)**: For $\alpha = 0.4$,
  $\beta = \frac{9}{4}(2 + \sqrt{3})$, $\gamma = 1$, $d_0 = 0.5$, $\mu = 0.6$ and initial points
  $z_3^{(0)} = (0.1, 0.6)$ and $z_4^{(0)} = (3, 0.1)$, the prose on line 810 correctly identifies
  the second-coordinate limit as $y_1^* = 9 - 5\sqrt{3}$, but the displayed equation on line 811
  writes
  \[
    \lim_{n \to \infty} x^{(n)} = \frac{3\sqrt{3}}{5}, \qquad
    \lim_{n \to \infty} y^{(n)} = \frac{\alpha}{\mu} = 9 - 5\sqrt{3}.
  \]
- **Analysis**: With $\alpha = 2/5$ and $\mu = 3/5$, one has $\alpha / \mu = 2/3 = \omega_2 \approx
  0.6667$, whereas $y_1^* = \frac{\alpha x_1^*}{\mu(1 + x_1^*)} = 9 - 5\sqrt{3} \approx 0.3397$.
  The trajectories of $z_3^{(0)}$ and $z_4^{(0)}$ indeed converge to
  $(x_1^*, y_1^*) = (3\sqrt{3}/5, 9 - 5\sqrt{3})$, while the intermediate expression $\alpha / \mu$
  in the display does not equal $9 - 5\sqrt{3}$.
- **Lean verification (`Papers/arxiv_2407_01969/Examples.lean`)**:
  - `Papers.arxiv_2407_01969.example1_tendsto_z3` and
    `Papers.arxiv_2407_01969.example1_tendsto_z4` prove convergence of both trajectories to
    `(3 * √3 / 5, 9 - 5 * √3)`.
  - `Papers.arxiv_2407_01969.example1_snd_limit_ne_alpha_div_mu` proves
    `(2 / 5 : ℝ) / (3 / 5) ≠ 9 - 5 * √3`.

### 3. Subsection 4.2, Example 2 (`main.tex` lines 804 & 818) — Initial Point $z_6^{(0)} = (4, 0.3)$

- **Source statement (`arXiv:2407.01969v1`, lines 804 & 818)**: Subsection 4.2 introduces Examples
  1 and 2 as illustrating initial points in $\Omega \setminus (\Omega_1 \cup \Omega_2)$, and
  Example 2 includes $z_6^{(0)} = (4, 0.3)$ among the initial points converging to
  $(x_3^*, y_3^*) = (9/5, 3/7)$.
- **Analysis**: For the Example 2 parameters ($\alpha = 2/5$, $\beta = 9$, $\gamma = 1$,
  $d_0 = 1/2$, $\mu = 3/5$), the absorbing-box endpoints are $\omega_1 = 24/5$ and $\omega_2 = 2/3$,
  while $(x_2^*, y_2^*) = (3/5, 1/4)$. Because $3/5 \le 4 \le 24/5$ and $1/4 \le 3/10 \le 2/3$ with
  $(4, 3/10) \ne (3/5, 1/4)$, the sixth initial point $z_6^{(0)} = (4, 3/10)$ already lies inside
  $\Omega_2(x_2^*, y_2^*)$ rather than $\Omega \setminus (\Omega_1 \cup \Omega_2)$. Its trajectory
  still converges to $(9/5, 3/7)$ by Theorem 4.
- **Lean verification (`Papers/arxiv_2407_01969/Examples.lean`)**:
  - `Papers.arxiv_2407_01969.example2_initPts_mem_diff` verifies that $z_1^{(0)}, \dots,
    z_5^{(0)}$ belong to $\Omega \setminus (\Omega_1(x_2^*, y_2^*) \cup \Omega_2(x_2^*, y_2^*))$.
  - `Papers.arxiv_2407_01969.example2_z6_mem_upperInvariantRegion` verifies
    `(4, 3 / 10) ∈ upperInvariantRegion ...`, and `Papers.arxiv_2407_01969.example2_tendsto_z6`
    proves convergence of its trajectory to `(9 / 5, 3 / 7)`.

## Source & Attribution

- **Title**: *Global Dynamics of a Discrete Mosquito Model with Allee Effect*
- **Author(s)**: Z.S. Boxonov (V. I. Romanovskiy Institute of Mathematics, Tashkent, Uzbekistan)
- **Copyright**: Copyright © 2024 Z.S. Boxonov (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: https://arxiv.org/abs/2407.01969v1 (`arXiv:2407.01969v1`, submitted 2024-07-02; staged LaTeX source at `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original source work is provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_01969.lean` and `Papers/arxiv_2407_01969/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2407.01969v1`, translating its mathematical definitions, lemmas, propositions, theorems, and examples into machine-checked Lean 4 code. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2407_01969.lean` (`Papers.arxiv_2407_01969`)
- **Formalized version**: `arXiv:2407.01969v1`
- **Verification & axioms**: All compiled definitions, lemmas, propositions, theorems, and numerical trajectory examples of `arXiv:2407.01969v1` are formalized without `sorry` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero additional hypotheses.

## Mathematical Overview

This formalization establishes the local and global dynamical behavior of the Euler-discretized planar stage-structured mosquito population model with mate-finding Allee effect on $\mathbb{R}_+^2 = [0, \infty)^2$:
\[
  W_0(x, y) = \left(\frac{\beta y^2}{\gamma + y} + \left(1 - d_0 - \frac{\alpha}{1 + x}\right) x,\; \frac{\alpha x}{1 + x} + (1 - \mu) y\right),
\]
under the standing parameter regime $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $0 < \mu \le 1$, $d_0 > 0$, $\alpha + d_0 \le 1$ ($d_1 = 0$), governed by the critical birth-rate threshold
\[
  \nu = \frac{\mu}{\alpha^2}\left(\sqrt{d_0 \gamma \mu} + \sqrt{(\alpha + d_0)(\alpha + \gamma \mu)}\right)^2.
\]

1. **General Monotone Map, Dancer–Hess & Quadratic Jury Infrastructure (`PaperLib/Dynamics/FixedPoint/MonotoneMap/`)**:
   - Generalized-quadrant (orthant) cones and order intervals on $\mathbb{R}^n$, planar North-East ($\preceq_{\mathrm{NE}}$, cooperative) and South-East ($\preceq_{\mathrm{SE}}$, competitive) partial orders on $\mathbb{R}^2$, discrete basins of attraction, absorbing sets, and monotone box global convergence (`OrthantOrder.lean`, supporting Proposition 3).
   - The finite-dimensional Dancer–Hess order-interval basin dichotomy proved via the topological fixed-point index (`DancerHess.lean`), covering Proposition 1.
   - Complete Jury root-location criteria for real monic quadratics $F(\lambda) = \lambda^2 + B \lambda + C$ across $F(1) > 0$, $F(1) = 0$, and $F(1) < 0$, together with Fréchet-derivative Jacobian eigenvalue classifications of hyperbolic, attracting, repelling, saddle, and semi-attracting planar fixed points (`QuadraticJury.lean`), covering Definitions 1–2 and Lemma 2.
2. **Operators, Quadrant Invariance & Equilibrium Structure (`Papers/arxiv_2407_01969/Defs.lean`)**:
   - Defines the general evolution operator $W$ (Section 1, Equation (1.3)) and the $d_1 = 0$ operator $W_0$ (Section 2, Equation (2.3)), proving forward invariance of $\mathbb{R}_+^2$ under the standing parameters of Equation (2.2) (Section 2, Lemma 1).
   - Factors the positive fixed-point quadratic (Section 3, Equation (3.2)) and its discriminant $D = \alpha^4 (\beta - \nu_-)(\beta - \nu)$ (Equation (3.3)), defines $(x_1^*, y_1^*)$, $(x_2^*, y_2^*)$, and $(x_3^*, y_3^*)$ (Equation (3.4)), and defines the compact absorbing rectangle $\Omega = [0, \omega_1] \times [0, \omega_2]$ (Section 4, Equation (4.1)) and punctured invariant subrectangles $\Omega_1(x^*, y^*)$ and $\Omega_2(x^*, y^*)$ (Section 4.1).
3. **Fixed-Point Multiplicity & Linearized Stability (`Papers/arxiv_2407_01969/FixedPoints.lean`)**:
   - Proves Section 3, Proposition 2: exact fixed-point sets in $\mathbb{R}_+^2$ of cardinality $1$ ($\beta < \nu$), $2$ ($\beta = \nu$), and $3$ ($\beta > \nu$).
   - Computes the Fréchet derivative $D W_0(x, y)$ and characteristic polynomial (Section 3, Equation (3.5)), proving Theorem 1(i)–(ii) and the sharp amended Theorem 1(iii) classifying $(0, 0)$ and $(x_3^*, y_3^*)$ as always attracting while classifying $(x_2^*, y_2^*)$ into saddle ($F(-1) > 0$), non-hyperbolic ($F(-1) = 0$), and repelling ($F(-1) < 0$) regimes, accompanied by explicit saddle and repelling witnesses (see `## Formalization Notes`).
4. **Absorbing Rectangle, Cooperativity & Global Basin Convergence (`Papers/arxiv_2407_01969/GlobalDynamics.lean`)**:
   - Proves that $\Omega = [0, \omega_1] \times [0, \omega_2]$ is a globally absorbing set for all trajectories starting in $\mathbb{R}_+^2$ (Section 4, Definition 3 and Lemma 3), including at the boundary $\mu = 1$.
   - Proves subthreshold global extinction on $\Omega$ and on all of $\mathbb{R}_+^2$ when $\beta < \nu$ (Section 4, Theorem 2).
   - Proves forward invariance of $\Omega_1(x^*, y^*)$ and $\Omega_2(x^*, y^*)$ (Section 4.1, Lemma 4) and North-East cooperativity of $W_0$ on $\mathbb{R}_+^2$ (Section 4.1, Lemma 5), establishing global convergence of all trajectories starting anywhere in $\Omega_1$ or $\Omega_2$ (including boundary points) at $\beta = \nu$ (Theorem 3) and $\beta > \nu$ (Theorem 4).
5. **Rigorous Verification of Numerical Examples (`Papers/arxiv_2407_01969/Examples.lean`)**:
   - Proves all four trajectory limits in Example 1 ($\beta = \nu$) and all six trajectory limits in Example 2 ($\beta > \nu$, noting that $z_6^{(0)} \in \Omega_2(x_2^*, y_2^*)$ while $z_1^{(0)}, \dots, z_5^{(0)} \in \Omega \setminus (\Omega_1 \cup \Omega_2)$), together with a concrete subthreshold benchmark ($\beta < \nu$).

## Section-to-Module Mapping

| Source Item (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Equation (1.3) (evolution operator $W$, lines 161–171) | `Papers/arxiv_2407_01969/Defs.lean` | `Papers.arxiv_2407_01969.mosquitoEvolutionMap`, `Papers.arxiv_2407_01969.mosquitoEvolutionMap_eq_mosquitoAlleeMap` |
| Sec. 2, Orthant / NE / SE orders & Proposition 1 (Dancer–Hess basin dichotomy, lines 190–206) | `PaperLib/Dynamics/FixedPoint/MonotoneMap/{OrthantOrder,DancerHess}.lean` | `PaperLib.Dynamics.OrthantLE`, `PaperLib.Dynamics.NorthEastLE`, `PaperLib.Dynamics.SouthEastLE`, `PaperLib.Dynamics.IsCooperativeOn`, `PaperLib.Dynamics.IsCompetitiveOn`, `PaperLib.Dynamics.interior_orthantInterval_subset_discreteBasin_or`, `PaperLib.Dynamics.interior_northEastInterval_subset_discreteBasin_or` |
| Sec. 2, Lemma 1 (quadrant invariance) & Equations (2.2)–(2.3) (standing parameters and reduced map $W_0$, lines 208–224) | `Papers/arxiv_2407_01969/Defs.lean` | `Papers.arxiv_2407_01969.nonnegQuadrant`, `Papers.arxiv_2407_01969.mosquitoAlleeMap`, `Papers.arxiv_2407_01969.mapsTo_mosquitoEvolutionMap_nonnegQuadrant`, `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_nonnegQuadrant` |
| Sec. 2, Definitions 1–2 (hyperbolic, attracting, repelling, saddle fixed points) & Lemma 2 (quadratic Jury root-location criteria, lines 226–260) | `PaperLib/Dynamics/FixedPoint/MonotoneMap/QuadraticJury.lean` | `PaperLib.Dynamics.IsPlanarHyperbolicFixedPt`, `PaperLib.Dynamics.IsPlanarAttractingFixedPt`, `PaperLib.Dynamics.IsPlanarRepellingFixedPt`, `PaperLib.Dynamics.IsPlanarSaddleFixedPt`, `PaperLib.Dynamics.IsPlanarSemiAttractingFixedPt`, `PaperLib.Dynamics.jury_norm_lt_one_iff`, `PaperLib.Dynamics.jury_neg_one_single_root_iff`, `PaperLib.Dynamics.jury_saddle_roots_of_pos_iff`, `PaperLib.Dynamics.jury_norm_gt_one_of_pos_iff`, `PaperLib.Dynamics.jury_nonreal_unit_circle_iff`, `PaperLib.Dynamics.jury_neg_one_double_root_iff`, `PaperLib.Dynamics.jury_one_root_other_eq`, `PaperLib.Dynamics.jury_real_roots_of_neg` |
| Sec. 3, Proposition 2 (fixed-point classification) & Equation (3.4) (positive equilibrium coordinates, lines 289–306) | `Papers/arxiv_2407_01969/{Defs,FixedPoints}.lean` | `Papers.arxiv_2407_01969.alleeThreshold`, `Papers.arxiv_2407_01969.coexistencePtTan`, `Papers.arxiv_2407_01969.coexistencePtLower`, `Papers.arxiv_2407_01969.coexistencePtUpper`, `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_lt`, `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_eq`, `Papers.arxiv_2407_01969.fixedPts_mosquitoAlleeMap_nonnegQuadrant_eq_of_gt` |
| Sec. 3, Equation (3.5) (characteristic polynomial) & Theorem 1 (local stability types, lines 312–363) | `Papers/arxiv_2407_01969/FixedPoints.lean` | `Papers.arxiv_2407_01969.planarJacobianMatrix_mosquitoAlleeMap`, `Papers.arxiv_2407_01969.isPlanarAttractingFixedPt_mosquitoAlleeMap_zero`, `Papers.arxiv_2407_01969.fixedPt_type_of_lt`, `Papers.arxiv_2407_01969.fixedPt_type_of_eq`, `Papers.arxiv_2407_01969.fixedPt_type_of_gt`, `Papers.arxiv_2407_01969.coexistencePtLower_stability_trichotomy`, `Papers.arxiv_2407_01969.mosquitoAlleeMap_saddle_counterexample_coexistencePtLower` |
| Sec. 4, Equation (4.1) (absorbing rectangle $\Omega$), Definition 3 (absorbing set) & Lemma 3 (absorbing-set property of $\Omega$, lines 389–481) | `Papers/arxiv_2407_01969/{Defs,GlobalDynamics}.lean` | `Papers.arxiv_2407_01969.absorbingBox`, `Papers.arxiv_2407_01969.IsMosquitoAbsorbingSet`, `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_absorbingBox`, `Papers.arxiv_2407_01969.isMosquitoAbsorbingSet_absorbingBox` |
| Sec. 4, Proposition 3 (monotone-box unique fixed point and convergence, lines 485–601) | `PaperLib/Dynamics/FixedPoint/MonotoneMap/OrthantOrder.lean` | `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box`, `PaperLib.Dynamics.existsUnique_fixedPt_and_tendsto_prod_of_monotoneOn_box` |
| Sec. 4, Theorem 2 (subthreshold global extinction on $\Omega$, lines 604–612) | `Papers/arxiv_2407_01969/GlobalDynamics.lean` | `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_absorbingBox`, `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_nonnegQuadrant` |
| Sec. 4.1, Lemma 4 (invariance of $\Omega_1$ and $\Omega_2$) & Lemma 5 (North-East cooperativity of $W_0$, lines 616–651) | `Papers/arxiv_2407_01969/GlobalDynamics.lean` | `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_lowerInvariantRegion`, `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_upperInvariantRegion`, `Papers.arxiv_2407_01969.isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant` |
| Sec. 4.1, Theorem 3 (critical-regime convergence on $\Omega_1, \Omega_2$, lines 654–667) & Theorem 4 (superthreshold convergence on $\Omega_1, \Omega_2$, lines 670–696) | `Papers/arxiv_2407_01969/GlobalDynamics.lean` | `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan`, `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan`, `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower`, `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower` |
| Sec. 4.2, Example 1 (critical regime, lines 806–812) & Example 2 (bistable regime, lines 814–820) | `Papers/arxiv_2407_01969/Examples.lean` | `Papers.arxiv_2407_01969.example1_tendsto_z1`, `Papers.arxiv_2407_01969.example1_tendsto_z2`, `Papers.arxiv_2407_01969.example1_tendsto_z3`, `Papers.arxiv_2407_01969.example1_tendsto_z4`, `Papers.arxiv_2407_01969.example2_tendsto_z1`, `Papers.arxiv_2407_01969.example2_tendsto_z2`, `Papers.arxiv_2407_01969.example2_tendsto_z3`, `Papers.arxiv_2407_01969.example2_tendsto_z4`, `Papers.arxiv_2407_01969.example2_tendsto_z5`, `Papers.arxiv_2407_01969.example2_tendsto_z6` |
