# Formalization of `arXiv:2410.08653v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *From gymnastics to virtual nonholonomic constraints: energy injection,
dissipation, and regulation for the acrobot* (`arXiv:2410.08653v1`).

## Formalization Notes

### Formalization Notes and Statement Discrepancies (`arXiv:2410.08653v1`)

All items below refer to the compiled LaTeX source `main.tex` of
Adan Moran-MacDonald, Manfredi Maggiore, and Xingbo Wang, *From gymnastics to virtual nonholonomic
constraints: energy injection, dissipation, and regulation for the acrobot* (`arXiv:2410.08653v1`,
DOI: `10.1109/TCST.2023.3294065`). Every counterexample and adjusted formulation is verified in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2410_08653/Errata.lean` and the corresponding main modules.

### 1. Theorem 2 (`main.tex:520-521`): Open-neighborhood vs. pointwise $dh_{p_a} = 0$

- **Compiled source statement**: Theorem 2 (`main.tex:518-528`)
  states:
  > *"A relation $h(q,p) = 0$ for system (10) is a regular VNHC of order $k$ if and only if
  > $dh_{p_a} = \mathbf{0}_{k \times k}$ and the decoupling matrix $H(q,p) \eqdef
  > (\mathcal{A}(q,p_u) - dh_{p_u}\mathcal{M}(q,p)) [\mathbf{0}_{(n-k)\times k}; I_k]$ is
  > invertible everywhere on the constraint manifold $\Gamma$."*
- **Note**: In `main.tex:520-521`, the vanishing condition $dh_{p_a} =
  \mathbf{0}_{k \times k}$ omits its domain quantifier (and the proof at `main.tex:531-533`
  considers $dh_{p_a} = 0$ pointwise on $\Gamma$). By the cited definition of vector relative degree
  $\{2, \ldots, 2\}$ everywhere on $\Gamma$ (`Isi95`, cited at `main.tex:508`), $L_{G_j} h = 0$ (or
  equivalently $dh_{p_a} = 0$) must hold on an open neighborhood $U \supseteq \Gamma$ so that the
  Lie derivatives along $G_j$ vanish identically near $\Gamma$ and $L_{G_j} L_{F_0} h_i$ matches the
  algebraic formula $H(q, p)$.
- **Counterexample (`Papers/arxiv_2410_08653/Errata.lean`)**:
  On the 2-DOF unit-mass Euclidean system `Papers.arxiv_2410_08653.unitEuclideanSystem`
  ($D = I_2$, $P = 0$, $B = [0; 1]$), the smooth constraint
  `Papers.arxiv_2410_08653.pointwiseZeroPaVNHC` ($h(q, p) = q_1 + p_1^2$) satisfies all axioms of
  Definition 1 (`Papers.arxiv_2410_08653.isVNHC_pointwiseZeroPaVNHC`), has $dh_{p_a} = 0$
  everywhere on $\Gamma = \{q_1 = 0, p_1 = 0\}$
  (`Papers.arxiv_2410_08653.dh_pa_pointwiseZeroPaVNHC_eq_zero_on_manifold`), and has invertible
  decoupling matrix $H = [1]$ everywhere on $\Gamma$
  (`Papers.arxiv_2410_08653.isUnit_decouplingMatrix_pointwiseZeroPaVNHC_on_manifold`), yet is not a
  regular VNHC (`Papers.arxiv_2410_08653.not_isRegularVNHC_pointwiseZeroPaVNHC`).
- **Formalization**: Requiring $\exists U \text{ open},\ \Gamma \subseteq U \land \forall z \in U,\
  dh_{p_a}(z) = 0$ yields an exact necessary and sufficient condition in
  `Papers.arxiv_2410_08653.vnhc_regularity_iff` (and
  `Papers.arxiv_2410_08653.vnhc_regularity_iff_of_pa_indep` when $h$ is globally independent of
  $p_a$).

### 2. Unnumbered display for $g(q_u, p_u)$ (`main.tex:761-764`): Missing $m l^2$ scale factor

- **Compiled source statement**: In Section 4 (`main.tex:759-766`), substituting the acrobot
  inertia eq. (3) and constraint eq. (19) into Theorem 3's formula
  eq. (18) (`main.tex:602-612`) is printed as:
  $$g(q_u, p_u) = \frac{(1 + c_a) p_u}{m l^2 (3 + 2 c_a)} - \frac{m g l \bar{q}_a I (2 - c_a^2)(2 s_u + s_{ua})}{(3 + 2 c_a)(1 + I^2 p_u^2)}.$$
- **Note**: Evaluating eq. (18) directly gives `Papers.arxiv_2410_08653.acrobotGTrue`:
  $$g(q_u, p_u) = \frac{(1 + c_a) p_u}{3 + 2 c_a} - \frac{m^2 g l^3 \bar{q}_a I (2 - c_a^2)(2 s_u + s_{ua})}{(3 + 2 c_a)(1 + I^2 p_u^2)},$$
  which differs from the printed display (`Papers.arxiv_2410_08653.acrobotGPaperDisplay`) by an
  overall factor of $m l^2$ (`Papers.arxiv_2410_08653.acrobotGPaperDisplay_eq_div_inertiaScale`).
  The immediately following numbered reduced dynamics eq. (20) (`main.tex:768-776`) is consistent
  with `acrobotGTrue`, not with the display `main.tex:761-764`.
- **Counterexample (`Papers/arxiv_2410_08653/Errata.lean`)**:
  For `Papers.arxiv_2410_08653.counterAcrobot` ($m = 1$, $l = 2$, $g = 1$, so $m l^2 = 4 \neq 1$),
  `Papers.arxiv_2410_08653.acrobotGPaperDisplay_ne_acrobotGTrue`,
  `Papers.arxiv_2410_08653.acrobotGPaperDisplay_fullField_ne_constrainedField`, and
  `Papers.arxiv_2410_08653.acrobotGPaperDisplay_violates_drift` prove that the printed display
  disagrees with eq. (18) and breaks both $\dot{q}_u$ in eq. (20) and
  the constraint drift equation $\dot{q}_a = f'(p_u)\dot{p}_u$.
- **Formalization**: `Papers.arxiv_2410_08653.zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue`
  and `Papers.arxiv_2410_08653.zero_dynamics_acrobotConstraint_eq_field` establish that eq. (18)
  evaluates to `acrobotGTrue`, which satisfies the exact drift identity
  `Papers.arxiv_2410_08653.acrobotGTrue_drift_identity` and yields eq. (20).

### 3. Section 4.2 oscillation supervisor (`main.tex:969, 977`): Right endpoint $\delta = \pi / q_{\mathrm{des}} - 1$

- **Compiled source statement**: Section 4.2 (`main.tex:969-977`) chooses $q_{\mathrm{des}} \in (0, \pi)$
  and $\delta \in [0, \pi / q_{\mathrm{des}} - 1]$, enabling dissipation when $|q_u| > (1 + \delta)
  q_{\mathrm{des}}$ and extension ($q_a = 0$) when $(1 - \delta) q_{\mathrm{des}} \le |q_u| \le
  (1 + \delta) q_{\mathrm{des}}$, noting (`main.tex:977`) that when the supervisor triggers at
  $|q_u| = \pi$ it automatically enables dissipation.
- **Note**: At the right endpoint $\delta = \pi / q_{\mathrm{des}} - 1$, one has
  $(1 + \delta) q_{\mathrm{des}} = \pi$, so at $|q_u| = \pi$ the branch $(1 - \delta) q_{\mathrm{des}}
  \le |q_u| \le (1 + \delta) q_{\mathrm{des}}$ holds and selects extension rather than dissipation.
- **Counterexample (`Papers/arxiv_2410_08653/Errata.lean`)**:
  `Papers.arxiv_2410_08653.oscillationSupervisor_endpoint_eq_extend` and the concrete instantiation
  $q_{\mathrm{des}} = \pi / 2$, $\delta = 1$ in
  `Papers.arxiv_2410_08653.oscillationSupervisor_endpoint_witness` verify that
  `oscillationSupervisor (Real.pi / 2) 1 Real.pi = .extend` (and `≠ .dissipate`).
- **Formalization**: `Papers.arxiv_2410_08653.oscillationSupervisor_at_pi_iff_lt` and
  `Papers.arxiv_2410_08653.oscillationSupervisor_at_pi` prove that `.dissipate` is selected at
  $|q_u| = \pi$ if and only if $\delta < \pi / q_{\mathrm{des}} - 1$, i.e., $\delta \in [0, \pi / q_{\mathrm{des}} - 1)$.

### 4. Section 7.2 inverse chart $T^{-1}$ (`main.tex:1531`): Parenthesization inside $\cos(\cdot)$

- **Compiled source statement**: In Section 7.2 (`main.tex:1526-1532`), the inverse oscillation
  coordinate map $T^{-1}(r, \theta) = (q_u, p_u)$ is printed as $q_u = r \cos(\theta)$ and:
  $$p_u = -\operatorname{sgn}(\sin(\theta)) \sqrt{30 m^2 g l^3 \cos(r \cos(\theta) - \cos(r))}.$$
- **Note**: In `main.tex:1531`, $-\cos(r)$ is parenthesized inside the outer
  $\cos(\cdot)$ rather than subtracted after $\cos(r \cos(\theta))$. Inverting
  $r = \arccos(\cos(q_u) - p_u^2 / (30 m^2 g l^3))$ with $q_u = r \cos(\theta)$ requires
  $\cos(r \cos(\theta)) - \cos(r)$.
- **Counterexample (`Papers/arxiv_2410_08653/Errata.lean`)**:
  On `Papers.arxiv_2410_08653.unitAcrobot` at $(r, \theta) = (1, \pi/2) \in ]0, \pi[ \times
  \mathbb{S}^1$, `Papers.arxiv_2410_08653.oscPaperInvMomentum_ne_true_formula` and
  `Papers.arxiv_2410_08653.oscForwardR_comp_oscPaperInvMomentum_ne` prove that the literally
  parenthesized expression `Papers.arxiv_2410_08653.oscPaperInvMomentum` fails the left-inverse
  property $(T \circ T^{-1})(1, \pi/2) = (1, \pi/2)$.
- **Formalization**: Using `Papers.arxiv_2410_08653.oscTrueInvMomentum` (and its smooth
  division-kernel form `Papers.arxiv_2410_08653.oscInverseLift`),
  `Papers.arxiv_2410_08653.oscForwardR_comp_oscTrueInvMomentum` and
  `Papers.arxiv_2410_08653.oscForwardMap_oscInverseMap` establish $(T \circ T^{-1}) = \mathrm{id}$
  on all of $\mathcal{V} = ]0, \pi[ \times \mathbb{S}^1$.

## Source & Attribution

- **Title**: *From gymnastics to virtual nonholonomic constraints: energy injection, dissipation, and regulation for the acrobot*
- **Author(s)**: Adan Moran-MacDonald, Manfredi Maggiore, Xingbo Wang
- **Copyright**: Copyright © 2024 Adan Moran-MacDonald, Manfredi Maggiore, Xingbo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08653 (`arXiv:2410.08653v1`); DOI: https://doi.org/10.1109/TCST.2023.3294065; IEEE Transactions on Control Systems Technology, 32: 47-60, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, assumption, lemma, proposition, theorem, and proof argument in
Sections 1–4 and Section 7 of `main.tex` (`arXiv:2410.08653v1`) is
formalized inside `namespace Papers.arxiv_2410_08653` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external
megatheorems. In particular, Section 7.2's numerical plot check (Figure 2, `main.tex:1579-1592`) is
replaced by a complete analytic proof (`oscillationDriftIntegral_pos`), and Theorem 5's integral
positivity hypothesis $S(r) \ge \varepsilon > 0$ is verified to hold unconditionally for every
physical acrobot and $\bar{q}_a > 0$ (`exists_rotation_band_SIntegral_ge_pos`,
`rotation_energy_nonvacuous`).

Four statement/typographical discrepancies identified during formalization are logged collegially in
[Formalization Notes](#formalization-notes) with compiling counterexamples, adjusted formulations,
and Section 3.2 definition soundness witnesses (`not_isVNHC_uncontrollableCoordVNHC`,
`not_hasVectorRelativeDegreeTwoOn_nonC2ScalarVNHC`) in [`Errata.lean`](Papers/arxiv_2410_08653/Errata.lean). Sections 5,
6, Remark 2, and Section 8 present distributed-mass numerical simulations, physical hardware
experiments on SUGAR, and qualitative empirical commentary rather than proved mathematical theorems.

## Module Architecture

Import entry point: [`../arxiv_2410_08653.lean`](Papers/arxiv_2410_08653/).

| Module | Mathematical Content | Source Sections |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2410_08653/Defs.lean) | Product configuration manifolds $\mathcal{Q}$, `MechanicalLagrangian`, `Acrobot`, inertia/potential/Hamiltonian, full field, and Section 4.2 supervisors | Sections 1, 2, 4.2 |
| [`SimplyActuatedLemma.lean`](Papers/arxiv_2410_08653/SimplyActuatedLemma.lean) | Matrix-gradient Kronecker calculus, forced Hamilton equations, Lemma 1 (`exists_feedback_leftSemiOrthogonal`), and left annihilator `boldMatrix` | Sections 1, 3.1 |
| [`SimplyActuated.lean`](Papers/arxiv_2410_08653/SimplyActuated.lean) | Canonical symplectomorphism and Theorem 1 (`simply_actuated_canonical_transform`) | Section 3.1 |
| [`PhaseGeometry.lean`](Papers/arxiv_2410_08653/PhaseGeometry.lean) | Coordinate partitioning (`unactIdx`, `actIdx`), local manifold lifts, $\mathcal{A}$, $\mathcal{M}$, and constraint/potential Jacobians | Section 3.2 |
| [`VirtualConstraints.lean`](Papers/arxiv_2410_08653/VirtualConstraints.lean) | Local trajectories (`IsMechHamiltonianCurveOn`), Definition 1 (`IsVNHC`), MIMO vector relative degree `{2, ..., 2}` (`HasVectorRelativeDegreeTwoOn`), Definition 2 (`IsRegularVNHC`) | Section 3.2 |
| [`VirtualConstraintsDecoupling.lean`](Papers/arxiv_2410_08653/VirtualConstraintsDecoupling.lean) | Equivalence with `Dynamics.HasNonlinearRelativeDegreeOn` and decoupling identity (`lieDecouplingMatrix_eq_decouplingMatrix`) | Section 3.2 |
| [`RegularVNHCController.lean`](Papers/arxiv_2410_08653/RegularVNHCController.lean) | Second drift Lie derivative (`vnhcSecondDriftDeriv`), invariance controller (`vnhcInvarianceController`), stabilizing controller (`stabilizingController`), and closed-loop error ODE | Section 3.2 |
| [`RegularVNHCExistence.lean`](Papers/arxiv_2410_08653/RegularVNHCExistence.lean) | Local Cauchy–Peano trajectory existence (`exists_local_mechHamiltonianCurveOn_of_continuous`) for continuous state-feedback controllers | Section 3.2 |
| [`RegularVNHCExtension.lean`](Papers/arxiv_2410_08653/RegularVNHCExtension.lean) | Continuity of decoupling matrix and invariance controller, plus global Urysohn extension (`exists_continuous_controller_eq_vnhcInvarianceController`) | Section 3.2 |
| [`RegularVNHC.lean`](Papers/arxiv_2410_08653/RegularVNHC.lean) | Invariance theorem, Theorem 2 (`vnhc_regularity_iff`), and embedded submanifold geometry of $\Gamma$ | Section 3.2 |
| [`ConstrainedDynamics.lean`](Papers/arxiv_2410_08653/ConstrainedDynamics.lean) | Proposed arctangent VNHC, global two-sided flow `acrobotSol`, nominal energy conservation at $I = 0$, Poincaré sections, discrete crossings, and $S(r)$ | Sections 4, 4.1, 7 |
| [`ZeroDynamics.lean`](Papers/arxiv_2410_08653/ZeroDynamics.lean) | Lifted acrobot equivalence (`isMechHamiltonianCurve_acrobot_iff`), Assumption 1 (`IsInertiallyActuated`), Theorem 3 (`zero_dynamics_of_isInertiallyActuated`), Proposition 1 (`isRegularVNHC_acrobotCirclePuVNHC`, `isRegularVNHC_acrobotPuVNHC`), and constrained acrobot zero dynamics | Sections 2, 3.2, 4 |
| [`ParametricODEExpansion.lean`](Papers/arxiv_2410_08653/ParametricODEExpansion.lean) | Existence/uniqueness, regularity, and uniform $O(I^2)$ Poincaré-map and perturbed angular section bounds | Section 7.1 |
| [`CylinderTransform.lean`](Papers/arxiv_2410_08653/CylinderTransform.lean) | Cylindrical intervals and domains, transformed vector fields (`TransformsConstrainedDynamics`), local Euclidean lifts, and flow correspondence | Section 7.1 |
| [`LevelBandGeometry.lean`](Papers/arxiv_2410_08653/LevelBandGeometry.lean) | Radial nominal energy, level-band monotonicity, connectedness of oscillation/rotation levels, lifted section angles, and crossing enumeration | Section 7.1 |
| [`GainLoseLemma.lean`](Papers/arxiv_2410_08653/GainLoseLemma.lean) | Lemma 2 (`gain_lose_lemma`): cylindrical energy gain and loss along Poincaré crossings | Section 7.1 |
| [`OscillationIntegral.lean`](Papers/arxiv_2410_08653/OscillationIntegral.lean) | Sinc kernel `oscPhi`, analytic positivity of $\int_0^{2\pi} a(r, \theta)\, d\theta$ on $(0, \pi)$, and asymptotic positivity of $S(r)$ | Sections 4.1, 7.2 |
| [`OscillationTransform.lean`](Papers/arxiv_2410_08653/OscillationTransform.lean) | $C^\infty$ oscillation chart `oscChartDiffeo`, Theorem 4 (`acrobot_oscillations_energy`), and `unitAcrobot` non-vacuity witness | Section 7.2, Theorem 4 |
| [`RotationTransform.lean`](Papers/arxiv_2410_08653/RotationTransform.lean) | $C^\infty$ rotation charts `rotChartDiffeo`, Theorem 5 (`acrobot_rotations_energy`), and `unitAcrobot` non-vacuity witness | Section 7.3, Theorem 5 |
| [`Errata.lean`](Papers/arxiv_2410_08653/Errata.lean) | Formal counterexamples, adjusted formulations, and definition soundness witnesses | `## Formalization Notes` |

## Theorem & Definition Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Configuration space $\mathcal{Q}$ & acrobot model (eqs. (3)–(7), `main.tex:296-327`) | `ConfigSpace`, `MechanicalLagrangian`, `Acrobot`, `acrobotInertia`, `acrobotPotential`, `acrobotB`, `acrobotHamiltonian`, `acrobotFullField`, `isMechHamiltonianCurve_acrobot_iff` | Exact correspondence on $\mathbb{S}^1 \times \mathbb{S}^1$ via `AddCircle (2 * Real.pi)` |
| Kronecker notation & Hamilton's equations (eqs. (1)–(2), (8)–(9), `main.tex:260-281, 352-378`) | `vecGrad`, `matGrad`, `kroneckerGradQuadratic`, `IsMechHamiltonianCurve`, `isMechHamiltonianCurve_iff_fullDynamics` | Reuses `Mathlib.LinearAlgebra.Matrix.Kronecker` |
| Lemma 1 (`main.tex:384-403`) | `exists_feedback_leftSemiOrthogonal` | Proved via full SVD (`Matrix.exists_unitary_full_svd` from `PaperLib`) |
| Theorem 1 (eqs. (10)–(11), `main.tex:417-455`) | `canonicalPhaseSymplecticForm`, `canonicalTransformLinearEquiv`, `simplyActuatedSystem`, `simply_actuated_canonical_transform` | Symplectomorphism, Poisson bracket invariance, and trajectory equivalence via `TauCeti.SymplecticForm` |
| Definition 1 (eq. (12), `main.tex:478-488`) & $\Gamma$ embedded submanifold (`main.tex:490`) | `IsMechHamiltonianCurveOn`, `vnhcManifold`, `IsVNHC`, `isClosed_vnhcManifold`, `IsRegularVNHC.isEmbeddedSubmanifold_vnhcManifold` | Continuous controller, local trajectory existence on `Γ`, connected local invariance, and `Manifold.IsEmbeddedSubmanifold` |
| Definition 2 (`main.tex:504-506`) | `HasVectorRelativeDegreeTwoOn`, `hasVectorRelativeDegreeTwoOn_iff_hasNonlinearRelativeDegreeOn`, `IsRegularVNHC` | Regular VNHC via vector relative degree $\{2, \ldots, 2\}$ on $\Gamma$ and `ContMDiffOn 2` regularity |
| Theorem 2 (eqs. (15)–(16), `main.tex:518-558`) | `decouplingMatrix`, `stabilizingController`, `closedLoop_error_dynamics`, `vnhc_regularity_iff`, `vnhc_regularity_iff_of_pa_indep` | Repaired open-neighborhood $dh_{p_a} = 0$ condition + counterexample (`## Formalization Notes` §1) |
| Assumption 1 (`main.tex:577-580`) | `IsInertiallyActuated`, `matM_eq_zero_of_isInertiallyActuated`, `isInertiallyActuated_acrobot` | Verified for all physical `Acrobot` instances |
| Theorem 3 (eqs. (17)–(18), `main.tex:582-635`) | `graphVNHC`, `zeroDynamicsMomentum`, `actProjMatrix_mulVec_eq_zeroDynamicsMomentum`, `zero_dynamics_of_isInertiallyActuated` | Exact reduced $(q_u, p_u)$ dynamics on $\Gamma$ |
| Proposition 1 (`main.tex:695-706`) | `acrobotCirclePuVNHC`, `acrobotPuVNHC`, `isRegularVNHC_acrobotCirclePuVNHC`, `isRegularVNHC_acrobotPuVNHC` | Covers both $\mathbb{S}^1$-valued and $\mathbb{R}$-valued $C^2$ constraints |
| Proposed VNHC (eqs. (19)–(20), `main.tex:743-776`) | `abs_mul_arctan_lt_of_le`, `acrobotConstraintF`, `acrobotGTrue`, `acrobotConstrainedFieldLift`, `acrobotSol`, `isRegularVNHC_acrobotConstraint`, `zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue`, `zero_dynamics_acrobotConstraint_eq_field` | Repaired $g(q_u, p_u)$ display factor (`## Formalization Notes` §2) + global two-sided flow |
| Nominal energy & Poincaré crossings (eqs. (21)–(22), `main.tex:784-856`) | `nominalEnergy`, `Rbar`, `nominalEnergy_acrobotSol_I_zero`, `energyBand`, `poincareOsc`, `poincareRot`, `OscillationGainsEnergy`, `OscillationLosesEnergy`, `RotationGainsEnergy`, `RotationLosesEnergy` | Exact first-integral conservation at $I = 0$ and unique crossing-time enumeration |
| Lemma 2 (`main.tex:1383-1499`) | `gain_lose_lemma` | Proven via `IsPicardLindelof`, $O(I^2)$ Taylor bounds, and cylindrical connectedness |
| Theorem 4 (Sections 4.1 & 7.2, `main.tex:860-866, 1503-1592`) | `oscChartDiffeo`, `frOsc`, `fθOsc`, `oscillationDriftIntegral_pos`, `acrobot_oscillations_energy`, `acrobot_oscillations_energy_witness` | Analytic positivity proof replacing Fig. 2 + repaired $T^{-1}$ (`## Formalization Notes` §4) |
| Theorem 5 (Sections 4.1 & 7.3, `main.tex:869-896, 1595-1638`) | `bIntegrand`, `SIntegral`, `rotChartDiffeo`, `tendsto_sq_mul_SIntegral_atTop`, `exists_rotation_band_SIntegral_ge_pos`, `acrobot_rotations_energy`, `rotation_energy_nonvacuous` | Unconditional supercritical band existence + joint non-vacuity witness on `unitAcrobot` |
| Section 4.2 supervisors (`main.tex:942-977`) | `SupervisorMode`, `rotationSupervisor`, `oscillationSupervisor`, `oscillationSupervisor_at_pi` | Repaired half-open endpoint $\delta < \pi / q_{\mathrm{des}} - 1$ (`## Formalization Notes` §3) |

## Verification

All modules compile cleanly with zero `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). To build and check the formalization locally:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_08653
lake exe axioms --module Papers.arxiv_2410_08653
```
