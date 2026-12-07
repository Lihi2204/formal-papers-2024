# A Novel Route to Oscillations via Non-Central SNICeroclinic Bifurcation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, ODE models, Shil'nikov local and global return
maps, and codimension-three Type I unfolding from `arXiv:2412.12298` (`main-rev.tex`, *SIAM Journal
on Applied Dynamical Systems*, DOI: `10.1137/24m1719438`).

## Formalization Notes

Source: Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
*A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the Separatrix
Loop Between a Saddle-Node and a Saddle*, `arXiv:2412.12298` (staged TeX file
`main-rev.tex`; *SIAM Journal on Applied Dynamical Systems*,
DOI: `10.1137/24m1719438`).

Below we record four typographical or sign discrepancies encountered in the compiled TeX text while
formalizing the paper in Lean 4, together with their compiling Lean counterexamples and the repaired
statements proved in `Papers/arxiv-2412.12298/`. None of these affect the paper's main qualitative
conclusions once the intended formulas from the surrounding derivations are used.

---

### 1. Section 2.1 (`main-rev.tex`, line 113): Printed $x$-nullcline linear equations

- **Compiled TeX statement**: For $g(x) = a x^2 + b x + c$ and the drop points
  $pq_1 = (-2, -2)$ and $p_2 = (2, 2)$ of the polynomial fast-slow system (Section 2.1), line 113
  writes:
  > *"This gives us two equations $-2=4a+3b+c$ and $2=4a+3b+c$ for the $x$-nullcline."*
- **Formalization note**: The two printed equations have identical right-hand sides $4a + 3b + c$ set
  equal to $-2$ and $2$, so they have no solution $(a, b, c) \in \mathbb{R}^3$. Evaluating the
  $x$-nullcline $y = g(x)$ at $(x, y) = (-2, -2)$ and $(x, y) = (2, 2)$ instead gives
  $4a - 2b + c = -2$ and $4a + 2b + c = 2$; combined with the tangency condition $-4a + b = 1/9$,
  this uniquely yields the parameter triple $(a, b, c) = (2/9, 1, -8/9)$ reported immediately
  afterward in the paper.
- **Lean counterexample & amended theorem** (`Papers/arxiv-2412.12298/Examples.lean`):
  - Counterexample: `Papers.arxiv_2412_12298.polySlowFast_erratum_inconsistent_nullcline` proves
    `¬∃ a b c : ℝ, (-2 : ℝ) = 4 * a + 3 * b + c ∧ (2 : ℝ) = 4 * a + 3 * b + c`.
  - Repaired characterization: `Papers.arxiv_2412_12298.polySlowFast_singular_params_iff` proves that
    for every $\varepsilon \ne 0$, the points $(-2, -2)$ and $(2, 2)$ are equilibria of
    `polySlowFastField ε a b c` with nullcline tangency $2 a (-2) + b = 1/9$ if and only if
    $(a, b, c) = (2/9, 1, -8/9)$.

---

### 2. Section 3.3 (`main-rev.tex`, line 314): Omitted factor $\rho$ in the displayed $T_{12}$ formula for $\mu_1 > 0$

- **Compiled TeX statement**: Substituting the flight time
  $$\tau = \frac{1}{2\sqrt{\mu_1}}\left[\ln\left|\frac{\delta - \sqrt{\mu_1}}{\delta + \sqrt{\mu_1}}\right| - \ln\left|\frac{x_0 - \sqrt{\mu_1}}{x_0 + \sqrt{\mu_1}}\right|\right]$$
  (line 309) into $y_1 = \delta e^{\tau \rho}$ (line 310), line 314
  displays:
  $$T_{12} = \delta \exp\left[\frac{1}{2\sqrt{\mu_1}}\left[\ln\left|\frac{\delta - \sqrt{\mu_1}}{\delta + \sqrt{\mu_1}}\right| - \ln\left|\frac{x - \sqrt{\mu_1}}{x + \sqrt{\mu_1}}\right|\right]\right].$$
- **Formalization note**: The factor $\rho$ from $y_1 = \delta e^{\tau \rho}$ is omitted in the
  exponent of line 314 (compare the $\mu_1 < 0$ and $\mu_1 = 0$ formulas on lines 290 and 340, which
  both retain $\rho$). Without $\rho$, for $\rho < 0$ (Type I) and $\sqrt{\mu_1} < x < \delta$ one has
  $\tau > 0$, so $\delta e^\tau > \delta$ lies outside $\Sigma_2$ whereas the actual exit height
  $\delta e^{\rho \tau}$ lies in $(0, \delta)$ and approaches $0$ as $x \to (\sqrt{\mu_1})^+$.
- **Lean counterexample & amended theorem** (`Papers/arxiv-2412.12298/LocalMaps.lean`):
  - Counterexample: `Papers.arxiv_2412_12298.t12Pos_unscaled_erratum_counterexample` proves on the
    saddle-node normal form ($\mu_1 = 1/4$, $\rho = -2$, $\delta = 1$, $x_0 = 3/4 \in (\sqrt{\mu_1}, \delta)$)
    that the unique ODE trajectory starting at $(x_0, \delta) \in \Sigma_1$ hits $x = \delta$ at time
    $\tau = \text{tau12Pos}\,\mu_1\,\delta\,x_0 > 0$ with $y$-coordinate `t12Pos μ₁ ρ δ x₀` strictly
    distinct from $\delta \exp(\tau)$ (and $\delta \exp(\tau) > \delta$).
  - Amended definition and theorem: `Papers.arxiv_2412_12298.t12Pos` retains $\rho$ in
    $\delta \exp(\rho \tau)$, verified by exact ODE integration in
    `Papers.arxiv_2412_12298.snNormalForm_pos_hits_sigma2`.

---

### 3. Section 3.4 (`main-rev.tex`, line 401): Eigenvalue comparison $\lambda_s > \lambda_u$ vs. $|\lambda_s| > |\lambda_u|$

- **Compiled TeX statement**: At the end of Section 3.4 (line 401), referring to Figure 5(A),
  the text states:
  > *"In our analysis we only consider the case when $\lambda_s>\lambda_u$, depicted in Figure 5(A)."*
- **Formalization note**: Under hypothesis **H2** (Section 3.2, line 221), the saddle $p_2$ satisfies
  $\lambda_s < 0 < \lambda_u$, so $\lambda_s < \lambda_u$ always holds and $\lambda_s > \lambda_u$ is
  unsatisfiable. Both Table 1 (line 82) and the caption of Figure 5(A) (line 351)
  write the intended magnitude inequality $|\lambda_s| > |\lambda_u|$, under which the exponent
  $-\lambda_s / \lambda_u > 1$ makes $T_{34}$ contracting near $x = 0^-$.
- **Lean counterexample & amended theorem** (`Papers/arxiv-2412.12298/LocalMaps.lean`):
  - Counterexample: `Papers.arxiv_2412_12298.not_lamS_gt_lamU_of_isPlanarHyperbolicSaddle` proves that
    for any planar hyperbolic saddle satisfying `IsPlanarHyperbolicSaddle f p₂ lamS lamU` (**H2**),
    `¬(lamS > lamU)`.
  - Amended statement: `Papers.arxiv_2412_12298.t34_hasDerivWithinAt_zero_of_typeI` and
    `Papers.arxiv_2412_12298.exists_eta_lipschitzOnWith_t34` establish the zero-derivative tangency
    and local contraction of $T_{34}$ on $[-\eta, 0]$ under $|\lambda_u| < |\lambda_s|$.

---

### 4. Section 4.2 (`main-rev.tex`, line 492): Closing summary sign $\mu_1 > 0$ in the $\mu_1 < 0$ subsection

- **Compiled TeX statement**: At the end of Section 4.2 (*Changes in the qualitative dynamics with
  one hyperbolic saddle ($\mu_1 < 0$)*, line 492), the closing sentence reads:
  > *"In summary, when $\mu_1>0$ the system can only be in three states: persistence of periodic
  > solutions, homoclinic loop with $p_2$, which then serves as a mechanism for destruction of these
  > solution."*
- **Formalization note**: Section 4.2 analyzes the regime $\mu_1 < 0$, where $pq_1$ has disappeared
  and the parameter plane $(\mu_2, \mu_3)$ is partitioned into those three qualitative states across
  $\mu_2 = -a_1 T_{12}(\mu_3)$. When $\mu_1 > 0$ (analyzed in Section 4.3), $pq_1$ splits into two
  equilibria in $U_1$ and additional regimes occur, including the bidirectional heteroclinic loop
  $p_1 \leftrightarrow p_2$ at $(\mu_2, \mu_3) = (0, \sqrt{\mu_1})$ and the $p_1 \to p_1$ homoclinic
  curve $\mu_3 = -a_2 T_{34}(\mu_2) + \sqrt{\mu_1}$ ($\mu_2 < 0$).
- **Lean counterexample & amended theorem** (`Papers/arxiv-2412.12298/UnfoldingNonzero.lean`):
  - Counterexample for $\mu_1 > 0$: `Papers.arxiv_2412_12298.unfoldingPos_erratum_beyond_three_states`
    exhibits, on a genuine Type I configuration with $0 < \mu_1 < \delta^2$, both the two distinct
    equilibria $(\pm\sqrt{\mu_1}, 0) \in U_1$, the $p_1 \leftrightarrow p_2$ heteroclinic fixed point
    at $(\mu_2, \mu_3) = (0, \sqrt{\mu_1})$, and a $p_1 \to p_1$ homoclinic parameter pair with
    $\mu_2 < 0$ where $R_1(\sqrt{\mu_1}) = \sqrt{\mu_1}$ while $R_3(0) < 0$.
  - Repaired $\mu_1 < 0$ theorem: `Papers.arxiv_2412_12298.unfoldingNeg_homoclinicP2_trichotomy`
    establishes the exact three-state trichotomy (attracting periodic orbit, $p_2 \to p_2$ homoclinic
    loop, or iterate escape with no equilibria in $U_1$) for $\mu_1 < 0$.

## Source & Attribution

- **Title**: *A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
  Separatrix Loop Between a Saddle-Node and a Saddle*
- **Authors / Creators**: Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova
  (University of Exeter)
- **Source**: [https://arxiv.org/abs/2412.12298](https://arxiv.org/abs/2412.12298) (`arXiv:2412.12298v3`,
  staged source `main-rev.tex`); published in *SIAM Journal on Applied Dynamical Systems*
  (DOI: [`10.1137/24m1719438`](https://doi.org/10.1137/24m1719438)). Notice in compiled source:
  *"For the purpose of open access, the author has applied a 'Creative Commons Attribution (CC BY)
  licence to any Author Accepted Manuscript version arising."*
- **Copyright**: Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira
  Tsaneva-Atanasova, retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: As provided in Section 5 of `CC BY 4.0`, the licensed source work is
  provided "as-is" and "as-available", without warranties of any kind; this adapted Lean 4
  formalization is likewise provided without warranties of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv-2412.12298.lean` and
  `Papers/arxiv-2412.12298/*.lean`, together with `README.md`, are an AI-generated
  formal mathematical adaptation of the source paper `arXiv:2412.12298` into Lean 4.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement,
  sponsorship, or approval by Kateryna Nechyporenko, Peter Ashwin, Krasimira Tsaneva-Atanasova,
  the University of Exeter, or SIAM.

## Mathematical Scope

Every theorem in this formalization is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or external megatheorems.

### Formalized Analytical Content

1. **General `n`-dimensional and planar SNICeroclinic definitions (`Defs.lean`)**:
   - Autonomous vector-field flows `IsFlowOf` and neighborhood-scoped `IsFlowOfOn` on
     finite-dimensional real inner product spaces and `EuclideanSpace ℝ (Fin 2)`.
   - Generic saddle-node equilibria `IsGenericSaddleNode` (**H1\***: simple zero eigenvalue via
     `LinearMap.charpoly`, non-central spectrum strictly on one side of the imaginary axis, and
     nonzero quadratic center-projection pairing `HasNonzeroQuadraticCenter`) and hyperbolic saddles
     `IsHyperbolicSaddle` (**H2\***), together with the Section 5.1 invariant-subspace dimension
     splitting $k_s \ge 1$, $k_u \ge 1$, $k_s + k_u = n$
     (`exists_dichotomy_dim_split_of_isHyperbolicSaddle`).
   - Heteroclinic connecting sets $\Gamma_1 = W^u(pq_1) \cap W^s(p_2)$ (`heteroclinicGamma1`),
     $\Gamma_2 = W^u(p_2) \cap W^s(pq_1)$ (`heteroclinicGamma2`), contour
     $\Gamma = \overline{\Gamma_1 \cup \Gamma_2}$ (`heteroclinicContour`), exponential non-central
     arrival `IsNonCentralArrival`, general SNICeroclinic loops `IsSniceroclinicLoop` (**H1\*–H4\***)
     and non-central SNICeroclinic loops `IsNonCentralSniceroclinicLoop` (**H1\*–H5\***) on open
     contour neighborhoods `U`.
   - Planar specializations `IsPlanarSaddleNode` (**H1**) and `IsPlanarHyperbolicSaddle` (**H2**),
     explicit $2 \times 2$ Jacobian criteria, the Table 1 four-case classification
     `SniceroclinicType` (`classifyType`) with exact time-reversal duality `classifyType_neg`, and
     three-parameter Melnikov-splitting planar unfoldings `IsPlanarSniceroclinicUnfolding` (**H6**).
   - Interval Banach contraction and monotone iterate-escape theorems on `Set.Icc a b`.

2. **Motivating two-dimensional ODE systems (`Examples.lean`)**:
   - *Section 2.1 polynomial fast-slow system*: exact fold calculation $(y = \pm 1)$ and drop points
     $(-2, -2), (2, 2)$ of $x = y^3 - 3y$; unique singular-limit nullcline-tangency parameters
     $(a, b, c) = (2/9, 1, -8/9)$ (`polySlowFast_singular_params_iff`,
     `polySlowFast_singular_equilibria_iff`); exact Fréchet derivatives,
     quadratic center coefficient $\frac{104}{3}\varepsilon \ne 0$, planar saddle-node **H1** at
     $pq_1 = (-2, -2)$, planar hyperbolic saddle **H2** at $p_2 = (2, 2)$, and Type I classification
     verified at $\varepsilon = 1$ and $\varepsilon = 0.01$.
   - *Section 2.2 GTPase activation model*: $C^\infty$ smoothness on $\{L > 0, G \ge 0\}$
     (`gtpaseField_contDiffAt`, `gtpaseField_contDiffOn`), Intermediate Value Theorem steady-state
     existence on $(0, G_T)$ (`gtpase_exists_equilibrium`, specialized to the Table 2 biochemical
     parameters in `gtpaseTable2_exists_equilibrium`), local flow construction around the Table 2
     equilibrium via radial Lipschitz retraction (`gtpaseTable2_exists_localFlow`), and exact
     Type IV $\leftrightarrow$ Type I time-reversal equivalence (`gtpase_time_reversal_typeIV_iff_typeI`).

3. **Local Shil'nikov cross-section maps (`LocalMaps.lean`)**:
   - Exact time-of-flight $\tau_{12}$ and local transition map $T_{12} : \Sigma_1 \to \Sigma_2$ for
     the saddle-node normal form $\dot{x} = x^2 - \mu_1$, $\dot{y} = \rho y$ on $U_1 = [-\delta, \delta]^2$
     across $\mu_1 < 0$ (`snNormalForm_neg_hits_sigma2`), $\mu_1 > 0$
     (`snNormalForm_pos_hits_sigma2`), and $\mu_1 = 0$ (`snNormalForm_zero_hits_sigma2`), plus the
     distinction between non-central arrival along the $y$-axis (`snNormalForm_zero_nonCentral_orbit`)
     and algebraic $1/t$ central arrival (`snNormalForm_zero_not_nonCentral_left_orbit`).
   - Exact time-of-flight $\tau_{34}$ and local transition map
     $T_{34}(x) = -\varepsilon^{1 + \lambda_s/\lambda_u} |x|^{-\lambda_s/\lambda_u}$ for the linear
     saddle normal form $\dot{x} = \lambda_u x$, $\dot{y} = \lambda_s y$ on
     $U_2 = [-\varepsilon, \varepsilon]^2$, the three qualitative trajectory fates from Section 3.4,
     and all three eigenvalue-ratio regimes $|\lambda_s| > |\lambda_u|$, $|\lambda_s| = |\lambda_u|$,
     and $|\lambda_s| < |\lambda_u|$ of Figure 5.

4. **Global Poincaré return maps and continuous planar loop realizations (`ReturnMaps.lean`)**:
   - Affine global maps $T_{23}(y) = a_1 y + \mu_2$ and $T_{41}(y) = a_2 y + \mu_3$, the four cyclic
     return maps $R_1, R_2, R_3, R_4$, exact semi-conjugacies and fixed-point transport, strict
     monotonicity at $a_1 = a_2 = -1$, and local contraction bounds in the Type I regime.
   - Continuous 4-stage `EuclideanSpace ℝ (Fin 2)` trajectory concatenations stitching the exact ODE
     solutions in $U_1$ and $U_2$ with smooth corridor transitions, realizing attracting periodic
     orbits (`planarLoopOrbit_periodic_of_isFixedPt_returnMap1`), non-central SNIC loops
     (`planarLoopNonCentralSnic_of_returnMap1_zero`), $p_2 \to p_2$ homoclinic loops
     (`planarLoopHomoclinicP2_of_returnMap3_zero`), and $p_1 \leftrightarrow p_2$ heteroclinic loops
     (`planarLoopHeteroclinic_of_params`).

5. **Codimension-three Type I unfolding and 3D spherical diagram (`UnfoldingZero.lean`,
   `UnfoldingNonzero.lean`, `UniformBounds.lean`, `BifurcationDiagram.lean`)**:
   - **Slice $\mu_1 = 0$ (`UnfoldingZero.lean`, Section 4.1 / Figure 6)**: non-central heteroclinic
     loop at $(0, 0)$, axis persistence along $\mu_2 = 0$ and $\mu_3 = 0$, exact $p_2 \to p_2$
     homoclinic curve $\mu_2 = T_{12}(0, \mu_3)$ ($\mu_3 > 0$) and periodic/homoclinic/escape
     trichotomy, exact non-central SNIC curve $\mu_3 = T_{34}(\mu_2)$ ($\mu_2 < 0$) and periodic /
     non-central SNIC / central SNIC trichotomy, and separatrix convergence in Quadrants I, II, III.
   - **Slice $\mu_1 < 0$ (`UnfoldingNonzero.lean`, Section 4.2 / Figure 7)**: disappearance of
     equilibria in $U_1$ and global three-state trichotomy across $\mu_2 = T_{12}(\mu_1, \mu_3)$.
   - **Slice $\mu_1 > 0$ (`UnfoldingNonzero.lean`, Section 4.3 / Figure 8)**: persistence of the
     hyperbolic heteroclinic loop at $(0, \sqrt{\mu_1})$, single-branch connections along
     $\mu_3 = \sqrt{\mu_1}$ and $\mu_2 = 0$, $p_1 \to p_1$ homoclinic trichotomy across
     $\mu_3 = T_{34}(\mu_2) + \sqrt{\mu_1}$ ($\mu_2 < 0$), $p_2 \to p_2$ homoclinic trichotomy across
     $\mu_2 = T_{12}(\mu_1, \mu_3)$ ($\mu_3 > \sqrt{\mu_1}$), and joint separatrix convergence vs.
     joint escape.
   - **Three-parameter spherical unfolding (`UniformBounds.lean`, `BifurcationDiagram.lean`,
     Section 4.4 / Figure 9)**: uniform-in-$\mu_1$ Lipschitz bounds on $T_{12}(\mu_1, \cdot)$ across
     $\mu_1 < 0$, $\mu_1 = 0$, and $\mu_1 > 0$, existence of uniform contraction radii
     `exists_uniform_unfolding_radii`, unique heteroclinic locus
     $\mu_1 = \frac{-1 + \sqrt{1 + 4r^2}}{2}$ on every small sphere $\|\mu\| = r \le r_0$
     (`heteroclinic_point_on_sphere`), complete spherical partition
     `bifurcationDiagram_sphere_partition`, and joint intended-domain non-vacuity witnesses
     (`nonvacuity_typeI_polySlowFast_sphere`, `nonvacuity_typeI_concrete_regimes`).

### Scope Boundary

Following Sections 3.3–4 of the paper, the codimension-three unfolding is proved directly on the
Kuznetsov saddle-node normal form, linearized saddle normal form, and affine cross-section transition
maps. External center-manifold normal-form reduction and $C^2$ Sternberg linearization from an
arbitrary smooth planar vector field satisfying **H1–H6** to these normal-form coordinates, the
numerical boundary-value / continuation plots in Section 2 (Figures 1(C,D) and 2), and the mixed
Type II / Type III SNIPER unfolding cited from Dumortier, Roussarie, and Sotomayor (1994) are outside
the paper's analytical proofs and are not formalized here.

## Architecture & Section Correspondence

| File | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2412.12298.lean` | Umbrella | Public re-exports and overview |
| `Papers/arxiv-2412.12298/Defs.lean` | Sections 2 (Table 1), 3.1, 3.2, 5.1 | General $n$-D and planar loop predicates **H1\*–H5\***, **H1–H6**, Table 1 types, 1D contraction/escape |
| `Papers/arxiv-2412.12298/Examples.lean` | Sections 2.1, 2.2 | Polynomial fast-slow singular parameters & Type I proof; GTPase steady-state existence & Type IV duality |
| `Papers/arxiv-2412.12298/LocalMaps.lean` | Sections 3.3, 3.4 | Exact ODE integration of $T_{12}$ ($\mu_1 < 0, = 0, > 0$) and $T_{34}$ (Figure 5 regimes) |
| `Papers/arxiv-2412.12298/ReturnMaps.lean` | Sections 3.5–3.7 | Global maps $T_{23}, T_{41}$, return maps $R_1 \dots R_4$, semi-conjugacies, continuous 4-stage orbits in $\mathbb{R}^2$ |
| `Papers/arxiv-2412.12298/UnfoldingZero.lean` | Section 4.1 | Unfolding at $\mu_1 = 0$ (Figure 6): heteroclinic, $p_2$ homoclinic, non-central & central SNIC, periodic orbits |
| `Papers/arxiv-2412.12298/UnfoldingNonzero.lean` | Sections 4.2, 4.3 | Unfoldings for $\mu_1 < 0$ (Figure 7) and $\mu_1 > 0$ (Figure 8): $p_1$ & $p_2$ homoclinics, heteroclinic loop |
| `Papers/arxiv-2412.12298/UniformBounds.lean` | Sections 3.3, 4.4 | Uniform-in-$\mu_1$ derivative/Lipschitz bounds for $T_{12}$ and uniform 3-parameter unfolding radii |
| `Papers/arxiv-2412.12298/BifurcationDiagram.lean` | Section 4.4 | Complete spherical-boundary unfolding on $\|\mu\| = r$ (Figure 9) and Type I joint non-vacuity |
| `## Formalization Notes` | Sections 2.1, 3.3, 3.4, 4.2 | Four typographical/sign statement notes with compiling counterexamples and amended theorems |

## Verification

From the repository root, build, lint, and check axioms on the umbrella module with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2412_12298'
```
