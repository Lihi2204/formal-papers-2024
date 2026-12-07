# On Gauge Transformations in Twistless-Torsional Newton--Cartan Geometry (`arXiv:2402.05105v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Arian L. von Blanckenburg and
Philip K. Schwartz, *"On gauge transformations in twistless-torsional Newton--Cartan geometry"*
(`arXiv:2402.05105v3`, published in *Classical and Quantum Gravity* **42**, 225021 (2025)).

All theorems, definitions, constructions, and counterexamples are proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two mathematical discrepancies were identified in Section 3.2 of `arXiv:2402.05105v3` (a missing
square in the denominator of Eq. (3.10) and an incomplete case split at spatial stationary points
of the integrating factor $f$); see `## Formalization Notes` for details, compiling
counterexamples, and repairs.

This note documents mathematical discrepancies identified during the Lean 4 formalization of
Arian L. von Blanckenburg and Philip K. Schwartz, *"On gauge transformations in twistless-torsional
Newton--Cartan geometry"*, `arXiv:2402.05105v3` (compiled source:
`Gauge_trafo_Newton--Cartan.tex`).

### 1. Missing square in the denominator of Eq. (3.10)

- **Compiled location**: `Gauge_trafo_Newton--Cartan.tex`, Section 3.2, Eq. (3.9)–(3.10) (lines
  706–716).
- **Statement in source**: On the non-stationary locus $\partial_a f \ne 0$, Eq. (3.10) proposes
  $$\lambda^a = \hat\phi \, \frac{\delta^{ab} \partial_b \ln f}{\sqrt{\delta^{cd} (\partial_c \ln f)(\partial_d \ln f)}}$$
  as a solution to $\hat\phi = \lambda^a \partial_a \ln f$ (Eq. (3.9)).
- **Note**: Contracting $\lambda^a$ from Eq. (3.10) with $\partial_a \ln f$ yields
  $\hat\phi \, \sqrt{\delta^{cd} (\partial_c \ln f)(\partial_d \ln f)}$, which equals $\hat\phi$
  only when the Euclidean norm $\|\nabla_x \ln f\| = 1$ (or $\hat\phi = 0$). On any point where
  $\|\nabla_x \ln f\| \notin \{0, 1\}$ and $\hat\phi \ne 0$, Eq. (3.10) fails to solve Eq. (3.9).
- **Formalized counterexample**: `Papers.arxiv_2402_05105.counterexample_eq310_sqrt_denominator`
  in `Papers/arxiv_2402_05105/GaugeFixingTheorems.lean` exhibits the genuine twistless-torsional
  Galilei manifold `scaledModelGalileiManifold` ($n = 1$) with $f(t, x^1) = \exp(2 x^1)$ and
  `scaledModelBargmannForm` ($c_0 = 1$, giving $\hat\phi(0) = 1$, $\partial_1 \ln f(0) = 2$), for
  which Eq. (3.10) gives $\lambda^1 \partial_1 \ln f = 2 \ne 1 = \hat\phi(0)$.
- **Formalization**: Omitting the square root in the denominator,
  $$\lambda^a = \hat\phi \, \frac{\delta^{ab} \partial_b \ln f}{\delta^{cd} (\partial_c \ln f)(\partial_d \ln f)},$$
  solves Eq. (3.9) identically whenever $\sum_c (\partial_c \ln f)^2 \ne 0$, proved in
  `Papers.arxiv_2402_05105.repaired_eq310_solves_eq39`
  (`Papers/arxiv_2402_05105/GaugeFixingTheorems.lean`).

### 2. Case split between locally spatially constant and non-stationary $f$ in Section 3.2

- **Compiled location**: `Gauge_trafo_Newton--Cartan.tex`, Section 3.2 (lines 709–722).
- **Statement in source**: The Section 3.2 argument splits into two cases for the integrating factor
  $f$ in $\tau = f\,\mathrm{d}t$: (i) "$f$ is not locally spatially constant, i.e.
  $\partial_a f \ne 0$", solved via a spacelike Type II transformation $\zeta = \lambda$ obeying
  Eq. (3.9); and (ii) "$f$ is locally spatially constant in some region", where $\mathrm{d}\tau = 0$
  and Type I and Type II gauge transformations coincide.
- **Note**: Being not spatially constant on any neighborhood of $x_0$ does not imply
  $\nabla_x f(x_0) \ne 0$. When $x_0$ is a spatial stationary point ($\partial_a f(x_0) = 0$) around
  which $f$ is non-constant on every neighborhood, neither branch of the stated case split applies:
  by Eq. (3.8), every smooth spacelike Type II transformation $\zeta = \lambda$ satisfies
  $\hat\phi(x_0) \mapsto \hat\phi(x_0) - \lambda^a(x_0)\partial_a f(x_0) / f(x_0) = \hat\phi(x_0)$,
  leaving $\hat\phi(x_0) \ne 0$ invariant, while $\mathrm{d}\tau \ne 0$ arbitrarily close to $x_0$.
- **Formalized counterexample**: `Papers.arxiv_2402_05105.counterexample_eq310_stationary_point`
  in `Papers/arxiv_2402_05105/GaugeFixingTheorems.lean` constructs `scaledModelGalileiManifold`
  ($n = 1$) with $f(t, x^1) = \exp((x^1)^2)$ and $c_0 = 1$, proving that $f$ is non-constant on
  every neighborhood of $0$, yet $\partial_1 f(0) = 0$ and every smooth spacelike vector field
  $\lambda$ leaves $\hat\phi(0) \ne 0$ nonzero under a Type II gauge transformation.
- **Formalization**: Using a purely timelike Type II gauge transformation $\zeta = -\chi v_0$ as set up
  in Section 3.2 Eq. (3.6), solving the resulting first-order contact Hamilton--Jacobi PDE
  $\partial_t \chi + \tilde{H}_{\mathrm{II}}(t, x, \chi, \partial_x \chi) = 0$
  (`exists_contDiffAt_contactHamiltonJacobi` in `Papers/arxiv_2402_05105/HamiltonJacobi.lean`)
  yields a $C^{r'+1}$ solution $\zeta$ ($r' = r - 2$) valid uniformly at all points (including
  spatial stationary points of $f$), proved in
  `Papers.arxiv_2402_05105.thm_Bargmann_gauge_v_0_typeII`
  (`Papers/arxiv_2402_05105/TypeIIGaugeFixing.lean`).

## Source & Attribution

- **Title**: *On gauge transformations in twistless-torsional Newton--Cartan geometry*
- **Author(s)**: Arian L. von Blanckenburg, Philip K. Schwartz
- **Copyright**: Copyright © 2025 Arian L. von Blanckenburg, Philip K. Schwartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05105 (`arXiv:2402.05105v3`); DOI: https://doi.org/10.1088/1361-6382/ae1801; Classical and Quantum Gravity 42, 225021 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled mathematical definition, proposition, theorem, and corollary in
`Gauge_trafo_Newton--Cartan.tex` (`arXiv:2402.05105v3`) is
formalized inside `namespace Papers.arxiv_2402_05105` and re-exported by
`Papers/arxiv_2402_05105.lean`:

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Galilei manifolds, absolute time, TTNC, Galilei group & Bargmann rep, local frames, Bargmann forms, $\hat v$, $\hat\phi$, Type I/II gauge | Sec. 2, Eqs. (2.1)–(2.10) | `GalileiManifold`, `GalileiGroup`, `bargmannRep`, `LocalGalileiFrame`, `BargmannForm`, `invariantVectorFieldOn`, `invariantPotentialOn`, `typeIGauge`, `typeIIGauge` (`Defs.lean`, `LocalFrames.lean`, `GalileiBargmann.lean`, `InvariantFields.lean`) |
| Finite-regularity Hamilton--Jacobi & contact Hamilton--Jacobi Cauchy solver | Sec. 3.1–3.2 | `exists_contDiffAt_hamiltonJacobi`, `exists_contDiffAt_contactHamiltonJacobi` (`HamiltonJacobi.lean`) |
| Gauge transformation of $\hat\phi$ and Frobenius chart $\tau = f\,\mathrm{d}t$ | Sec. 3.1–3.2, Eqs. (3.1)–(3.6) | `BargmannForm.invariantPotentialOn_typeIGauge`, `BargmannForm.invariantPotentialOn_typeIIGauge`, `GalileiManifold.exists_frobeniusChart` (`GaugeFixing.lean`) |
| **Theorem 1**: local gauge fixing $a_v = 0$ (Type I & Type II), closure $\mathrm{d}\tilde a = 0$, and equivalence $a_v = 0 \iff v = \hat v \wedge \hat\phi = 0$ | Sec. 3–4.1, lines 753–788 | `thm_Bargmann_gauge_v_0_typeI`, `thm_Bargmann_gauge_v_0_typeI_closed`, `BargmannForm.rep_eq_zero_iff_eq_invariantVectorFieldOn_and_potential_zero` (`GaugeFixingTheorems.lean`), `thm_Bargmann_gauge_v_0_typeII` (`TypeIIGaugeFixing.lean`) |
| **Theorem 2**: local parametrisation of TTNC geometries up to gauge via $(h, v)$ | Sec. 4.1, Eqs. (4.1)–(4.2), lines 827–844 | `existsUnique_clockForm_of_spaceMetric_timelike` (`CometricParametrization.lean`), `isTwistlessTorsional_iff_spaceMetric_condition`, `thm_param_TTNC_forward` (`Parametrization.lean`), `thm_param_TTNC_converse_typeI`, `thm_param_TTNC_converse_typeII` (`TypeIIGaugeFixing.lean`) |
| **Theorem 3**: local parametrisation of TTNC geometries up to gauge via $(\Sigma, \gamma)$ | Sec. 4.1, Eqs. (4.3)–(4.4), lines 875–891 | `existsUnique_clockForm_of_integrableDistribution`, `thm_param_TTNC_Sigma_forward` (`Parametrization.lean`), `thm_param_TTNC_Sigma_converse_typeI`, `thm_param_TTNC_Sigma_converse_typeII` (`TypeIIGaugeFixing.lean`) |
| Galilei connections, torsion constraint $\tau(T) = \mathrm{d}\tau$, covariant space metric $h_\flat$, Newton--Coriolis form $\Omega$, existence/uniqueness from $(T, v, \Omega)$, extended/mass torsion, Newtonian connections $\iff \mathrm{d}\Omega = 0 \iff$ locally vanishing extended torsion | Sec. 4.2, Eqs. (4.5)–(4.8), lines 894–1014 | `IsGalileiConnection`, `covariantSpaceMetric` (`Connections.lean`), `newtonCoriolisForm`, `exists_isGalileiConnection_of_torsion_newtonCoriolisForm`, `eq_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq`, `massTorsion`, `eq_of_isGalileiConnection_of_extendedTorsion_eq` (`NewtonCoriolis.lean`), `IsNewtonianConnection`, `isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero` (`NewtonianConnections.lean`), `isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero` (`ExtendedTorsionEquivalence.lean`) |
| **Corollary 4**: local existence of unit timelike $v$ with $\Omega_v = 0$ for any Newtonian connection | Sec. 4.3, lines 1022–1039 | `thm_boost_NC_form_zero` (`NewtonianParametrization.lean`) |
| **Theorem 5**: local parametrisation of standard Newton--Cartan geometries via $(h, v)$ and Eq. (4.9) | Sec. 4.3, Eq. (4.9), lines 1066–1085 | `IsAbsoluteTimeSpaceMetric`, `hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric`, `thm_param_ATNC_forward`, `thm_param_ATNC_converse` (`NewtonianParametrization.lean`) |
| **Theorem 6** (unlabelled): local parametrisation of standard Newton--Cartan geometries via $(\Sigma, \gamma)$ with closed $\tau$ | Sec. 4.3, lines 1090–1104 | `thm_param_ATNC_Sigma_forward`, `thm_param_ATNC_Sigma_of_distribution`, `thm_param_ATNC_Sigma_converse` (`NewtonianParametrization.lean`) |

## Non-Degenerate Model Spacetimes

The formalization constructs explicit non-degenerate intended-domain models to confirm non-vacuity
of every central structure:

- `flatGalileiManifold` and `flatBargmannForm` (`InvariantFields.lean`): flat absolute-time
  spacetime on $\mathbb{R} \times \mathbb{R}^n$ ($n \ge 1$).
- `ttncManifold` and `ttncBargmannForm` (`InvariantFields.lean`): genuinely twistless-torsional
  spacetime ($\tau \wedge \mathrm{d}\tau = 0$ with $\mathrm{d}\tau \ne 0$) and non-vanishing
  locally Galilei-invariant potential $\hat\phi \ne 0$.
- `newtonianGravityConnection` (`ExtendedTorsionEquivalence.lean`): curved harmonic-potential
  Newtonian gravity connection ($\Gamma^1_{00} = x^1$, $R(\partial_1, \partial_t)\partial_t =
  \partial_1 \ne 0$), instantiated in `newtonianGravityConnection_exists_zero_newtonCoriolisForm`
  (`NewtonianParametrization.lean`).

## Module Structure

- `Papers/arxiv_2402_05105.lean`: top-level umbrella re-exporting all 16 modules.
- `Papers/arxiv_2402_05105/Defs.lean`: core geometric definitions for Section 2.
- `Papers/arxiv_2402_05105/LocalFrames.lean`: Galilei group, Bargmann representation, and local
  frame transformations.
- `Papers/arxiv_2402_05105/GalileiBargmann.lean`: local Galilei frame existence and Bargmann-form
  correspondence.
- `Papers/arxiv_2402_05105/InvariantFields.lean`: invariance of $\hat v$ and $\hat\phi$, absolute-time
  gauge coincidence, and flat/TTNC model spacetimes.
- `Papers/arxiv_2402_05105/HamiltonJacobi.lean`: local $C^{k-1}$ method-of-characteristics Cauchy
  solver for standard and contact Hamilton--Jacobi PDEs.
- `Papers/arxiv_2402_05105/GaugeFixing.lean`: potential transformation formulas and Frobenius charts.
- `Papers/arxiv_2402_05105/GaugeFixingTheorems.lean`: Type I Theorem 1, closure corollary, and
  Section 3.2 counterexamples and repairs.
- `Papers/arxiv_2402_05105/CometricParametrization.lean`: cometric $\gamma = h + v \otimes v$ and
  Eq. (4.1) clock-form recovery.
- `Papers/arxiv_2402_05105/Parametrization.lean`: Eq. (4.2), zero-representative Bargmann forms,
  forward Theorem 2, Eq. (4.3), and forward Theorem 3.
- `Papers/arxiv_2402_05105/TypeIIGaugeFixing.lean`: uniform Type II Theorem 1 via contact
  Hamilton--Jacobi characteristics, open-submanifold pullbacks, and converse Theorems 2 and 3.
- `Papers/arxiv_2402_05105/Connections.lean`: Galilei connections, torsion, auxiliary Riemannian
  metric, and covariant space metric $h_\flat$.
- `Papers/arxiv_2402_05105/NewtonCoriolis.lean`: Newton--Coriolis two-form $\Omega$, $(T, v, \Omega)$
  classification, mass torsion, and extended-torsion uniqueness.
- `Papers/arxiv_2402_05105/NewtonianConnections.lean`: Newtonian connections and equivalence of
  Trautman curvature symmetry with $\mathrm{d}\Omega = 0$.
- `Papers/arxiv_2402_05105/OpenConnections.lean`: open-submanifold restriction of connections,
  torsion, curvature, and Newton--Coriolis forms.
- `Papers/arxiv_2402_05105/ExtendedTorsionEquivalence.lean`: local Poincaré equivalence with
  vanishing extended torsion and non-flat Newtonian gravity witness.
- `Papers/arxiv_2402_05105/NewtonianParametrization.lean`: Corollary 4, Eq. (4.9), Theorem 5, and
  Theorem 6.
- `## Formalization Notes`: formalization notes noted in Section 3.2 with formalized
  counterexamples and repairs.
