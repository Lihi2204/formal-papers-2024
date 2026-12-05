# The Hanging Chain Problem with Respect to a Circle (`arXiv:2405.12947v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Rafael López, *"The hanging chain problem with respect to a circle"*, `arXiv:2405.12947v1` (`catenary-circle-vAMS.tex`, compiled body lines 1–553). Each item is accompanied by a compiling Lean 4 counterexample on genuine domain objects in `Papers/arxiv_2405_12947/ErrataAndWitnesses.lean` and the corresponding amended theorem.

---

### 1. Curvature orientation sign in Proposition 2.2 and Proposition 3.1

- **Source location**: `arXiv:2405.12947v1`, Section 2, Proposition 2.2 (Eqs. (5)–(6)), and Section 3, Proposition 3.1.
- **Description**: Under the positively oriented polar frame
  $$T = \frac{(r' \cos s - r \sin s,\; r' \sin s + r \cos s)}{\sqrt{r^2 + r'^2}}, \qquad N = \frac{(-r' \sin s - r \cos s,\; r' \cos s - r \sin s)}{\sqrt{r^2 + r'^2}},$$
  with signed curvature $\kappa = \frac{2r'^2 + r^2 - r r''}{(r^2 + r'^2)^{3/2}}$ and angle $\varphi$ between $N$ and $-\gamma$ ($\cos\varphi = \frac{r}{\sqrt{r^2 + r'^2}}$), substituting the Euler–Lagrange equation into $\kappa$ yields
  $$\kappa = -\alpha \frac{\cos\varphi}{r - 1}$$
  rather than $\kappa = \alpha \frac{\cos\varphi}{r - 1}$. In particular, for the interior constant circle catenary $r(s) = 1/2$ ($\alpha = 1$), $\kappa = 2$ and $\cos\varphi = 1$, whereas $\frac{\cos\varphi}{r - 1} = -2$.
- **Lean counterexample**: `Papers.arxiv_2405_12947.erratum_1_counterexample` (`Papers/arxiv_2405_12947/ErrataAndWitnesses.lean`).
- **Amended theorems**: `isPowerCatenaryODE_iff_polarCurvature` and `isCatenaryODE_iff_polarCurvature` (`Papers/arxiv_2405_12947/CurvatureAndBenchmark.lean`).

---

### 2. Missing factor $r$ in the quadrature denominator in Proposition 2.6

- **Source location**: `arXiv:2405.12947v1`, Section 2, Proposition 2.6, Eq. (10).
- **Description**: From the first integral $r'^2 r_0^2 (r_0 - 1)^2 = r^2(r^2(r - 1)^2 - r_0^2(r_0 - 1)^2)$ (Eq. (11)), solving for $r'$ gives $r' = \pm \frac{r\sqrt{r^2(r - 1)^2 - r_0^2(r_0 - 1)^2}}{r_0(r_0 - 1)}$, so separating variables requires a factor of $r$ in the denominator:
  $$\pm \int_{r_0}^{r} \frac{du}{u\sqrt{u^2(u - 1)^2 - r_0^2(r_0 - 1)^2}} = \frac{s}{r_0(r_0 - 1)} + c_1.$$
  The proof of Theorem 2.8 uses the form with $r$ in the denominator; omitting $r$ in Eq. (10) alters the integral for every non-constant solution.
- **Lean counterexample**: `Papers.arxiv_2405_12947.erratum_2_counterexample` (`Papers/arxiv_2405_12947/ErrataAndWitnesses.lean`).
- **Amended theorems**: `catenary_quadrature_of_deriv_pos` and `catenary_quadrature_of_deriv_neg` (`Papers/arxiv_2405_12947/PhasePlaneAndFirstIntegral.lean`).

---

### 3. Period $T$ versus half-period $T / 2$ in Theorem 2.7(2)

- **Source location**: `arXiv:2405.12947v1`, Section 2, Theorem 2.7(2).
- **Description**: For a non-constant interior solution $r(s; r_0)$ ($r_0 \in (0, 1) \setminus \{1/2\}$) of minimal period $T > 0$, shifting by the full period $T$ yields $r(s + T; r_0) = r(s; r_0)$, which evaluates at $s = 0$ to $r_0 \neq 1 - r_0$. As shown by the proof's intermediate critical point $s_1 \in (0, T)$, the reflection identity holds at the half-period $T / 2$:
  $$r(s + T / 2; r_0) = r(s; 1 - r_0).$$
- **Lean counterexample**: `Papers.arxiv_2405_12947.erratum_3_counterexample` (`Papers/arxiv_2405_12947/ErrataAndWitnesses.lean`).
- **Amended theorems**: `catenary_halfPeriod_conjugate_shift` and `exists_halfPeriod_and_periodic_of_mem_Ioo` (`Papers/arxiv_2405_12947/PositivePowerCatenaries.lean`).

---

### 4. Sign of $\lim_{s \to -s_1^+} r'(s)$ in Theorem 3.5

- **Source location**: `arXiv:2405.12947v1`, Section 3, Theorem 3.5.
- **Description**: Because any solution of the initial-value problem with $r'(0) = 0$ is even on its symmetric domain $(-s_1, s_1)$ (Proposition 2.5), its derivative $r'$ is odd ($r'(-s) = -r'(s)$). Thus $\lim_{s \to s_1^-} r'(s) = +\infty$ implies $\lim_{s \to (-s_1)^+} r'(s) = -\infty$ rather than $+\infty$.
- **Lean counterexample**: `Papers.arxiv_2405_12947.erratum_4_counterexample` (`Papers/arxiv_2405_12947/ErrataAndWitnesses.lean`).
- **Amended theorems**: `theorem_t4_interior`, `theorem_t4_middle`, and `theorem_t4_exterior` (`Papers/arxiv_2405_12947/NegativePowerCatenaries.lean`).

---

### 5. Global concavity for $1 < r_0 < \frac{1}{1+\alpha}$ ($\alpha \in (-1, 0)$) and $r_0 > 1$ ($\alpha \le -1$) in Theorems 3.5(1) and 3.7

- **Source location**: `arXiv:2405.12947v1`, Section 3, Theorem 3.5(1) and Theorem 3.7.
- **Description**: In the Euler–Lagrange equation
  $$r'' = \frac{((\alpha + 2)r - 2)r'^2 + ((\alpha + 1)r - 1)r^2}{r(r - 1)},$$
  when $\alpha \in (-2, 0)$ and $r > \frac{2}{\alpha + 2}$, the coefficient $(\alpha + 2)r - 2$ of $r'^2$ is strictly positive. For sufficiently large initial radius $r_0 > 1$ (with $r_0 < \frac{1}{1 + \alpha}$ if $\alpha \in (-1, 0)$), $r''(0) < 0$ initially, so $r$ decreases while $|r'|$ grows; before $r$ reaches $1$, the positive $((\alpha + 2)r - 2)r'^2$ term dominates and $r''$ changes sign. Explicitly, for $\alpha = -1$ and $r_0 = 100$, the exact rational first integral $\frac{(r - 1)^2}{r^4} r'^2 - \frac{2r - 1}{r^2} = -\frac{199}{10000}$ gives $r'(s_*)^2 = \frac{433881}{40000}$ and $r''(s_*) = \frac{24627}{80000} > 0$ at the interior point $s_* > 0$ where $r(s_*) = 3$. Initial concavity $r''(0) < 0$ holds throughout both regimes, and global concavity holds whenever $\alpha \le -2$ (where $(\alpha + 2)r - 2 < 0$ for all $r > 0$).
- **Lean counterexample**: `Papers.arxiv_2405_12947.erratum_5_counterexample` (`Papers/arxiv_2405_12947/ErrataAndWitnesses.lean`).
- **Amended theorems**: `deriv_deriv_maxPowerSol_zero_neg`, `strictConcaveOn_maxPowerSol_of_le_threshold`, `theorem_t4_middle`, and `theorem_t6_exterior` (`Papers/arxiv_2405_12947/NegativePowerCatenaries.lean`).

---

### 6. Classical Euclidean catenary differential equation in Section 1 and Remark 2.3

- **Source location**: `arXiv:2405.12947v1`, Section 1 and Section 2, Remark 2.3.
- **Description**: The Euler–Lagrange equation for the classical gravitational potential $\int_a^b y\sqrt{1 + y'^2}\,dx$ is $y y'' = 1 + y'^2$ rather than $y y'' = \sqrt{1 + y'^2}$. The standard catenary $y(x) = a\cosh\left(\frac{x - b}{a}\right)$ solves $y y'' = 1 + y'^2$, which together with $\kappa = \frac{y''}{(1 + y'^2)^{3/2}}$ and $\cos\psi = \frac{1}{\sqrt{1 + y'^2}}$ gives $\kappa = \frac{1}{y\sqrt{1 + y'^2}} = \frac{\cos\psi}{y}$.
- **Lean counterexample**: `Papers.arxiv_2405_12947.erratum_6_counterexample` (`Papers/arxiv_2405_12947/ErrataAndWitnesses.lean`).
- **Formalized statement**: `classicalCatenary_mul_deriv_deriv` (`Papers/arxiv_2405_12947/CurvatureAndBenchmark.lean`).

## Source & Attribution

- **Title**: *The hanging chain problem with respect to a circle*
- **Author(s)**: Rafael López (Universidad de Granada)
- **Copyright**: Copyright © 2024 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12947 (`arXiv:2405.12947v1`); arXiv `math.DG` (May 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace**: `Papers.arxiv_2405_12947`
- **Axioms**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview and Scope

This formalization covers all definitions, propositions, theorems, and corollaries in the compiled body of `arXiv:2405.12947v1` (`catenary-circle-vAMS.tex`, lines 1–553), characterizing planar critical curves $\gamma$ of the circle-distance potential energy
$$E[\gamma] = \int_{s_1}^{s_2} \operatorname{dist}(\gamma(s), \mathbb{S}^1)\,ds = \int_{s_1}^{s_2} |r(s) - 1|\sqrt{r(s)^2\theta'(s)^2 + r'(s)^2}\,ds$$
and its power-law generalizations
$$E_\alpha[\gamma] = \int_{s_1}^{s_2} |r(s) - 1|^\alpha \sqrt{r(s)^2 + r'(s)^2}\,ds \qquad (\alpha \in \mathbb{R}).$$

All statements are formulated on canonical Euclidean carriers (`EuclideanSpace ℝ (Fin 2)`), polar coordinates (`PaperLib.Geometry.MinimalSurface.PolarCover`), first-variation directional derivatives (`PaperLib.Analysis.CalculusOfVariations.ShapeDerivative`), and planar autonomous ODE trajectories (`PaperLib.Analysis.ODE.PlanarEquilibrium`). Discrepancies identified during formalization are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section / Results | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| **Section 1**: Euclidean distance to $\mathbb{S}^1$, polar/nonparametric circle-distance energies `E` and `E_α`, classical catenary benchmark (Eqs. (1)–(2)) | [`Basic.lean`](Papers/arxiv_2405_12947/Basic.lean), [`CurvatureAndBenchmark.lean`](Papers/arxiv_2405_12947/CurvatureAndBenchmark.lean) | `infDist_unitCircle_eq_abs_norm_sub_one`, `circleEnergy`, `circlePowerEnergy`, `IsCircleCatenaryPolar`, `IsCircleCatenary`, `IsPowerExtremal`, `classicalCatenary_mul_deriv_deriv` |
| **Section 2**, **Proposition 2.1**, **Section 3**, **Proposition 3.1**: First variation and Euler–Lagrange ODEs (Eqs. (3) and (13)) | [`VariationalEquations.lean`](Papers/arxiv_2405_12947/VariationalEquations.lean), [`PolarClassification.lean`](Papers/arxiv_2405_12947/PolarClassification.lean) | `hasDerivAt_nonparamPowerEnergy`, `isPowerExtremal_iff_isPowerCatenaryODE`, `isCircleCatenary_iff_isCatenaryODE`, `isCircleCatenaryPolar_iff_of_isPreconnected` |
| **Section 2**, **Proposition 2.2** & **Remark 2.3**; **Section 3**, **Proposition 3.1**: Curvature characterization (Eqs. (5)–(6)) | [`CurvatureAndBenchmark.lean`](Papers/arxiv_2405_12947/CurvatureAndBenchmark.lean) | `isPowerCatenaryODE_iff_polarCurvature`, `isCatenaryODE_iff_polarCurvature`, `isCircleCatenary_iff_polarCurvature`, `isPowerExtremal_iff_polarCurvature` |
| **Section 2**, **Propositions 2.4–2.5** & **Section 3**: Non-crossing of $r \in \{0, 1\}$, constant solutions, reflection symmetry, maximal symmetric IVP solutions (Eq. (8)) | [`PhasePlaneAndFirstIntegral.lean`](Papers/arxiv_2405_12947/PhasePlaneAndFirstIntegral.lean), [`MaximalSolutions.lean`](Papers/arxiv_2405_12947/MaximalSolutions.lean) | `ne_one_of_isPowerCatenaryODE`, `ne_zero_of_isPowerCatenaryODE_regular`, `isPowerCatenaryODE_const_iff`, `even_of_isPowerCatenaryIVP`, `maxPowerDomain`, `maxPowerSol`, `isGlobalPowerIVP_of_compact_bounds` |
| **Section 2** (Eq. (9)) & **Section 3** (Eq. (14)): Autonomous phase plane, equilibria $P_\alpha = (\frac{1}{1+\alpha}, 0)$, linearization, Lyapunov stability vs. saddle instability | [`PhasePlaneAndFirstIntegral.lean`](Papers/arxiv_2405_12947/PhasePlaneAndFirstIntegral.lean) | `powerPhaseField`, `powerLinearizationMatrix`, `hasFDerivAt_powerPhaseField_equilibrium`, `charpoly_powerLinearizationMatrix_roots_pos`, `charpoly_powerLinearizationMatrix_roots_neg`, `isLyapunovStable_powerEquilibrium`, `not_isLyapunovStable_powerEquilibrium` |
| **Section 2**, **Proposition 2.6** & **Section 3**, **Proposition 3.2**, **Remark 3.3**: First integrals (Eqs. (11) and (15)), quadrature (Eq. (10)), Bernoulli integrating factors (Eq. (16)) | [`PhasePlaneAndFirstIntegral.lean`](Papers/arxiv_2405_12947/PhasePlaneAndFirstIntegral.lean) | `powerFirstIntegral`, `power_first_integral`, `catenary_first_integral`, `int_power_first_integral`, `nat_power_first_integral`, `power_quadrature_of_deriv_pos`, `catenary_quadrature_of_deriv_pos`, `bernoulli_factor_neg_one`, `bernoulli_factor_neg_two`, `bernoulli_factor_neg_three` |
| **Section 2**, **Theorems 2.7 & 2.8**; **Section 3**, **Theorem 3.4**: Positive-exponent ($\alpha > 0$) interior periodicity, half-period $r_0 \leftrightarrow 1 - r_0$ duality, $r_0 \to 0^+$ / $r_0 \to 1^-$ segment limits, and exterior radial-graph blow-up on $(-s_1, s_1) \subseteq (-\frac{\pi}{2}, \frac{\pi}{2})$ | [`PositivePowerCatenaries.lean`](Papers/arxiv_2405_12947/PositivePowerCatenaries.lean) | `isGlobalPowerIVP_of_mem_Ioo_zero_one`, `exists_unique_conjugateRadius`, `exists_halfPeriod_and_periodic_of_mem_Ioo`, `catenary_halfPeriod_conjugate_shift`, `tendsto_catenaryHalfPeriod_zero_and_one`, `catenary_boundary_segment_convergence`, `strictConvexOn_maxPowerSol_of_one_lt`, `maxPowerHalfSpan_le_pi_div_two_of_one_lt`, `tendsto_infDist_nonparamCurve_rayFromOrigin_of_one_lt` |
| **Section 3**, **Theorems 3.5 & 3.7**, **Corollary 3.8**: Negative-exponent ($\alpha \in (-1, 0)$ and $\alpha \le -1$) finite-span blow-up, orthogonal intersection with $\mathbb{S}^1$, convexity/concavity regimes, and $\alpha = -2$ circle-inversion symmetry | [`NegativePowerCatenaries.lean`](Papers/arxiv_2405_12947/NegativePowerCatenaries.lean) | `theorem_t4_interior`, `theorem_t4_middle`, `theorem_t4_exterior`, `theorem_t6_interior`, `theorem_t6_exterior`, `strictConcaveOn_maxPowerSol_of_le_threshold`, `isPowerCatenaryODE_neg_two_inv`, `maxPowerDomain_neg_two_inv`, `maxPowerSol_neg_two_inv` |
| Joint intended-domain non-vacuity witnesses and formalization notes counterexamples | [`ErrataAndWitnesses.lean`](Papers/arxiv_2405_12947/ErrataAndWitnesses.lean), `## Formalization Notes` | `nonvacuity_const_half_circleCatenary`, `nonvacuity_ray_circleCatenaryPolar`, `nonvacuity_powerEquilibrium_circle`, `nonvacuity_maxPowerSol_exterior`, `nonvacuity_maxPowerSol_interior`, `nonvacuity_maxPowerSol_negative_alpha`, `erratum_1_counterexample`–`erratum_6_counterexample` |
