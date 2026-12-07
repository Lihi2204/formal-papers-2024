# Lattice Boltzmann for Linear Elastodynamics (`arXiv:2408.01081`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Oliver Boolakee, Martin Geier, and Laura De Lorenzis,
> *Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet boundary conditions*,
> Computer Methods in Applied Mechanics and Engineering (2024), DOI: `10.1016/j.cma.2024.117469`, `arXiv:2408.01081`.

## Formalization Notes

The notes below record statement discrepancies and formalization conventions identified while formalizing Oliver Boolakee, Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet boundary conditions* (`arXiv:2408.01081v2`, updated `2024-10-29`, DOI `10.1016/j.cma.2024.117469`; staged LaTeX source `main.tex`). All Lean declarations live in namespace `Papers.arxiv_2408_01081.Elastodynamics`. Each discrepancy is backed by a Lean counterexample satisfying the paper's standing assumptions and by a verified amended formulation.

---

### Note

#### 1. Missing Lattice-Speed Factor $1/c$ in Dirichlet Boundary Source and Bounce-Back Displays

- **Source location**: `main.tex` (`arXiv:2408.01081v2`), Section 3.4.2 (Eq. (39)) and Section 4.3 (Eq. (58), Eq. (59), and combined boundary displays Eqs. (60)–(61)).
- **Note**: From the D2Q4$^5$ equilibrium populations (Eq. (31)),
  $$\boldsymbol{f}_{ij}^{eq}(\tilde{\boldsymbol{U}}) = \frac{1}{4}\left[\tilde{\boldsymbol{U}} + \frac{2}{c}\left(i \tilde{\boldsymbol{\Phi}}_x(\tilde{\boldsymbol{U}}) + j \tilde{\boldsymbol{\Phi}}_y(\tilde{\boldsymbol{U}})\right)\right],$$
  subtracting the opposite equilibrium population yields
  $$\boldsymbol{f}_{ij}^{eq}(\tilde{\boldsymbol{U}}) - \boldsymbol{f}_{\bar{\imath}\bar{\jmath}}^{eq}(\tilde{\boldsymbol{U}}) = \frac{1}{c}\left(i \tilde{\boldsymbol{\Phi}}_x(\tilde{\boldsymbol{U}}) + j \tilde{\boldsymbol{\Phi}}_y(\tilde{\boldsymbol{U}})\right).$$
  Consequently, the lower three rows (rows `2`, `3`, `4` in 0-based indexing) of the boundary source $\boldsymbol{S}_{ij}$ in Eq. (39), as well as the flux terms in Eq. (58), Eq. (59), and the combined boundary displays in Section 4.3, require the factor $1/c$. The printed expressions omit $1/c$ and therefore agree with the equilibrium difference only when $c = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2408_01081.Elastodynamics.exists_bcSourceVecLiteral_ne_equilPop_diff` (`Papers/arxiv_2408_01081/VectorialLBM.lean`): takes positive elastic speeds and lattice speed $(c_K, c_\mu, c) = (1, 1, 4)$ satisfying the CFL bound $2\sqrt{c_K^2 + c_\mu^2} < c$, state $\boldsymbol{U} = \boldsymbol{e}_0$, direction $(1, 0)$, and boundary velocity $\partial_t \boldsymbol{u}_D = (1, 0)$ satisfying the continuum mixed Dirichlet condition $\boldsymbol{\Psi}(\boldsymbol{U}) = \boldsymbol{S}_{bc}\,\partial_t \boldsymbol{u}_D$, and proves that the leading-order reflection residual differs from `Papers.arxiv_2408_01081.Elastodynamics.bcSourceVecLiteral`.
  - `Papers.arxiv_2408_01081.Elastodynamics.errata_bb0_coefficient_counterexample` (`Papers/arxiv_2408_01081/BoundaryConsistency.lean`): proves the corresponding discrepancy in Eq. (58) at $(c_K, c_\mu, c) = (11/10, 2/5, 5/2)$.
- **Amended statements**:
  - `Papers.arxiv_2408_01081.Elastodynamics.bcSourceVec` restores $1/c$ on rows `2`, `3`, `4` (`Papers/arxiv_2408_01081/VectorialLBM.lean`).
  - `Papers.arxiv_2408_01081.Elastodynamics.equilPop_sub_bcReflectMat_eq_bcSourceVec_iff` establishes exact equivalence between the leading-order reflection condition and $\boldsymbol{\Psi}(\boldsymbol{U}) = \boldsymbol{S}_{bc}\,\partial_t \boldsymbol{u}_D$ for every $c \neq 0$.
  - `Papers.arxiv_2408_01081.Elastodynamics.bcOrder0Residual_one` establishes the $1/c$-scaled leading-order bounce-back equation (`Papers/arxiv_2408_01081/BoundaryConsistency.lean`).

---

#### 2. First-Order Wall-Distance Error Coefficients in Pure Anti-Bounce-Back and Pure Bounce-Back Expansions

- **Source location**: `main.tex` (`arXiv:2408.01081v2`), Section 4.3, Eq. (57) and Eq. (59).
- **Note**: Expanding $\boldsymbol{f}_{ij}(\boldsymbol{x}_b + q_{ij}\Delta t \boldsymbol{c}_{ij}, t_b + \Delta t/2) - \boldsymbol{D}\boldsymbol{f}^*_{\bar{\imath}\bar{\jmath}}(\boldsymbol{x}_b + q_{ij}\Delta t \boldsymbol{c}_{ij}, t_b - \Delta t/2)$ around $(\boldsymbol{x}_b, t_b)$ using the interior order-1 relations cancels all $\partial_t \boldsymbol{f}^{(0)eq}$ terms and produces $(q_{ij} - \frac{1}{2}) c (i\partial_x + j\partial_y)(\boldsymbol{f}^{(0)eq}_{ij} - \boldsymbol{D}\boldsymbol{f}^{(0)eq}_{\bar{\imath}\bar{\jmath}})$ at order $\Delta t^1$:
  - For pure anti-bounce-back ($\boldsymbol{D} = -\boldsymbol{I}_5$), $\boldsymbol{f}^{(k)eq}_{ij} + \boldsymbol{f}^{(k)eq}_{\bar{\imath}\bar{\jmath}} = \frac{1}{2}\boldsymbol{U}^{(k)}$, so the exact $\Delta t^1$ equation is
    $$\frac{1}{2}\boldsymbol{U}^{(1)} + \frac{c}{2}\left(q_{ij} - \frac{1}{2}\right)\left(i\partial_x \boldsymbol{U}^{(0)} + j\partial_y \boldsymbol{U}^{(0)}\right) = \boldsymbol{0},$$
    whereas Eq. (57) prints coefficient $1/8$ in place of $c/2$ (which differs even at $c = 1$ whenever $q_{ij} \neq 1/2$).
  - For pure bounce-back ($\boldsymbol{D} = \boldsymbol{I}_5$), $\boldsymbol{f}^{(k)eq}_{ij} - \boldsymbol{f}^{(k)eq}_{\bar{\imath}\bar{\jmath}} = \frac{1}{c}(i\tilde{\boldsymbol{\Phi}}_x(\boldsymbol{U}^{(k)}) + j\tilde{\boldsymbol{\Phi}}_y(\boldsymbol{U}^{(k)}))$, so the exact $\Delta t^1$ equation is
    $$\frac{1}{c}\left(i\tilde{\boldsymbol{\Phi}}_x(\boldsymbol{U}^{(1)}) + j\tilde{\boldsymbol{\Phi}}_y(\boldsymbol{U}^{(1)})\right) + \left(q_{ij} - \frac{1}{2}\right)\left(i^2\tilde{\boldsymbol{\Phi}}_x(\partial_x\boldsymbol{U}^{(0)}) + j^2\tilde{\boldsymbol{\Phi}}_y(\partial_y\boldsymbol{U}^{(0)})\right) = \boldsymbol{0},$$
    whereas Eq. (59) omits $1/c$ on the first term and carries coefficient $1/4$ in place of $1$ on the second term.
  Because Proposition 2 sets $q_{ij} = 1/2$ (Eq. (40)), the $(q_{ij} - 1/2)$ error terms vanish and the proposition's conclusion holds once $1/c$ is restored in $\boldsymbol{S}_{ij}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2408_01081.Elastodynamics.errata_abb1_coefficient_counterexample` (`Papers/arxiv_2408_01081/BoundaryConsistency.lean`): constructs a CFL-satisfying smooth linear state with $(c_K, c_\mu, c) = (11/10, 2/5, 5/2)$ and $q = 1$, showing that the exact $\Delta t^1$ Taylor derivative of the anti-bounce-back residual is $(5/8)\boldsymbol{e}_0$ while the printed formula gives $(1/16)\boldsymbol{e}_0$.
  - `Papers.arxiv_2408_01081.Elastodynamics.errata_bb1_coefficient_counterexample` (`Papers/arxiv_2408_01081/BoundaryConsistency.lean`): proves the corresponding mismatch for pure bounce-back, where the exact $\Delta t^1$ derivative is $(1/2)\boldsymbol{\Phi}_x(\boldsymbol{e}_0)$ while the printed expression gives $(1/8)\boldsymbol{\Phi}_x(\boldsymbol{e}_0)$.
- **Amended statements**: `Papers.arxiv_2408_01081.Elastodynamics.bcOrder1Residual_neg_one`, `Papers.arxiv_2408_01081.Elastodynamics.bcOrder1Residual_one`, and `Papers.arxiv_2408_01081.Elastodynamics.prop_consistency_dbc` (`Papers/arxiv_2408_01081/BoundaryConsistency.lean`).

---

#### 3. Multiplicative vs. Additive Stability Estimate Under Nonzero Body Force

- **Source location**: `main.tex` (`arXiv:2408.01081v2`), Section 5.2, Eq. (75).
- **Note**: For bounded nonzero forcing $\tilde{\boldsymbol{B}}$, the printed estimate
  $$\|\boldsymbol{f}\|_{\boldsymbol{P}}(t) \le C \|\boldsymbol{f}\|_{\boldsymbol{P}}(0) \qquad \forall t \in \mathbb{T}$$
  for a discretization-independent constant $C \in \mathbb{R}$ fails whenever $\boldsymbol{f}_0 = \boldsymbol{0}$ and $\tilde{\boldsymbol{B}} \neq \boldsymbol{0}$, because $\|\boldsymbol{f}\|_{\boldsymbol{P}}(0) = 0$ while $\|\boldsymbol{f}\|_{\boldsymbol{P}}(\Delta t) > 0$.
- **Lean counterexample**: `Papers.arxiv_2408_01081.Elastodynamics.errata_forcing_multiplicative_counterexample` (`Papers/arxiv_2408_01081/D2Q4InhomogeneousStability.lean`) instantiates a CFL-stable $2 \times 2$ periodic D2Q4$^5$ lattice with $(c_K, c_\mu, c, \Delta t) = (11/10, 2/5, 5/2, 1/400)$, $\omega = 2$, $\boldsymbol{f}_0 = \boldsymbol{0}$, and constant unit forcing $\boldsymbol{b} = \boldsymbol{e}_x$, proving $\|\boldsymbol{f}\|_{\boldsymbol{P}}(0) = 0$ and $\|\boldsymbol{f}\|_{\boldsymbol{P}}(\Delta t) = 1/200 > C \cdot 0$ for every $C \in \mathbb{R}$.
- **Amended statements**:
  - `Papers.arxiv_2408_01081.Elastodynamics.periodicForcedRun_weightedGridNorm_le` and `Papers.arxiv_2408_01081.Elastodynamics.periodicForcedRun_weightedGridNorm_le_of_bound` (`Papers/arxiv_2408_01081/D2Q4InhomogeneousStability.lean`) establish the exact additive growth estimate.
  - `Papers.arxiv_2408_01081.Elastodynamics.dx_mul_periodicForcedRun_weightedGridNorm_le_of_bound` proves the continuum-$L^2$-scaled bound $\Delta x \|\boldsymbol{f}_m\|_{\boldsymbol{P}} \le \Delta x \|\boldsymbol{f}_0\|_{\boldsymbol{P}} + T \sqrt{L_x L_y}\,M_B$, whose forcing bound $T \sqrt{L_x L_y}\,M_B$ is independent of the discretization parameters $\Delta x, \Delta t$.
  - `Papers.arxiv_2408_01081.Elastodynamics.dbcForcedRun_weightedGridNorm_le` and `Papers.arxiv_2408_01081.Elastodynamics.dbcForcedRun_weightedGridNorm_le_of_bound` establish the corresponding additive estimate for inhomogeneous Dirichlet boundaries and forcing.

---

### Formalization Notes

- **Velocity index set (Section 3.1, Eqs. (25)–(26))**: Formalized on the inductive 4-element type `Papers.arxiv_2408_01081.Elastodynamics.VelDir` with explicit $\mathbb{Z}^2$ coordinates (`Papers.arxiv_2408_01081.Elastodynamics.velIndexSet_not_subset_nat`).
- **Periodicity conventions (Section 2.1, Eq. (8))**: Eq. (8) prints a single diagonal shift $\boldsymbol{u}(\boldsymbol{x} + L_x\boldsymbol{e}_x + L_y\boldsymbol{e}_y, t) = \boldsymbol{u}(\boldsymbol{x}, t)$, while the surrounding prose specifies periodicity along each Cartesian axis independently; both `Papers.arxiv_2408_01081.Elastodynamics.IsAxisPeriodic` and `Papers.arxiv_2408_01081.Elastodynamics.IsShiftPeriodic` are formalized and separated by `Papers.arxiv_2408_01081.Elastodynamics.exists_isShiftPeriodic_not_isAxisPeriodic` (`Papers/arxiv_2408_01081/ContinuumElastodynamics.lean`).
- **Section 6.2 notational shorthands**: The stability test initial-data display writes $\boldsymbol{u}_0(\boldsymbol{x})$ with an explicit time shift $t$, representing evaluation at $t = 0$ of the time-dependent field `Papers.arxiv_2408_01081.Elastodynamics.homogDirichletAnsatz`; the spatial norm $\mathrm{L2}^\Omega(\boldsymbol{e}^{\boldsymbol{u}})$ is formalized over $\boldsymbol{x} \in \mathbb{G}$ (`Papers.arxiv_2408_01081.Elastodynamics.spatialL2Norm`), and the grid-refinement supremum chain is formalized for the pointwise Euclidean norm $\|\tilde{\boldsymbol{B}}\|$ (`Papers.arxiv_2408_01081.Elastodynamics.sSup_norm_coarse_le_fine_le_domain`).

## Source & Attribution

- **Title**: *Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet boundary conditions*
- **Author(s)**: Oliver Boolakee, Martin Geier, Laura De Lorenzis
- **Copyright**: Copyright © 2024 Oliver Boolakee, Martin Geier, Laura De Lorenzis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01081 (`arXiv:2408.01081`); DOI: https://doi.org/10.1016/j.cma.2024.117469
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Pin and Mathematical Scope

- **Staged source**: `main.tex` (`arXiv:2408.01081v2`, updated `2024-10-29`; published in CMAME 2024, DOI: `10.1016/j.cma.2024.117469`).
- **Axioms and verification**: Every declaration in `Papers.arxiv_2408_01081` and its supporting `PaperLib` modules is proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Formalized scope**: Covers all analytical definitions, PDE/system equivalences, discrete schemes, asymptotic consistency derivations, stability theorems, and analytical numerical-verification setups across Sections 2–6 of the paper. The empirical floating-point solver runs and plots reported in Section 6 (Figures 3–10) are not executed numerically; instead, Section 6's method of manufactured solutions, discrete $L^2$/$L^\infty$/spatial-$L^2$ error norms, explicit manufactured ansätze, acoustic scaling, stable and unstable CFL regimes, and grid-refinement supremum monotonicity are verified symbolically.
- **Reusable mathematical prerequisites**: General matrix pre-stability theory (`PaperLib.Analysis.Matrix.Prestability`) and composite trapezoidal quadrature error bounds (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`) are developed in reusable library modules.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Topics Covered |
|:--- |:--- |:--- |
| Section 2.1–2.3 | `Papers/arxiv_2408_01081/ContinuumElastodynamics.lean` | Second-order continuum elastodynamics (`IsElastodynamicsSol`), first-order symmetric hyperbolic system (`fluxX`, `fluxY`, `IsFirstOrderSol`), forward equivalence, mixed Dirichlet boundary operator (`bcOperator`, `bcSourceMat`), periodicity, and nondimensionalization (`NondimScales`). |
| Section 2.2 (converse & uniqueness) | `Papers/arxiv_2408_01081/ContinuumUniqueness.lean` | Converse equivalence (`dispFromHyperbolic`, `exists_isElastodynamicsSol_of_isFirstOrderSol`) via time integration, pointwise energy balance (`energy_balance_pointwise`), and continuum uniqueness on periodic and rectangular Dirichlet domains via the divergence theorem. |
| Section 3.1–3.6 | `Papers/arxiv_2408_01081/VectorialLBM.lean` | D2Q4$^5$ velocity set (`VelDir`), lattice grids (`boxGridPoint`, `boxDomain`), equilibrium populations (`equilPop`), vectorial BGK collision (`elastoCollision`), second-order initialization (`initPop`), half-cell Dirichlet boundary sets and reflection operator (`bcReflectMat`, `bcSourceVec`), and two-stage trapezoidal displacement postprocessing (`trapDispSeq`, `norm_trapDispSeq_sub_le`). |
| Section 4.1–4.2 | `Papers/arxiv_2408_01081/AsymptoticConsistency.lean` | Directional convective derivatives (`convDeriv`, `convDeriv2`), formal expansion residuals (`order0Residual`–`order2Residual`), $O(\Delta t^3)$ LBE Taylor truncation bound (`exists_norm_lbeStepResidual_asympExpand2_le`), Proposition 1 (`isFirstOrderSol_asympMacro0_of_order01`, `isFirstOrderSol_asympMacro1_of_order012`), and second-order consistent initialization equivalence (`asymp_ic1_mod_eq`, `initPop_second_order_consistent_of_order01`, `asympMacro_eq_of_forall_dt_eq_initPop`). |
| Section 4.3 (& Prop. 1 conclusion) | `Papers/arxiv_2408_01081/BoundaryConsistency.lean` | Boundary step Taylor expansion (`bcStepResidual_deriv0_and_deriv1`), $O(\Delta t^2)$ boundary truncation (`exists_norm_bcStepResidual_asympExpand2_le`), pure anti-bounce-back and bounce-back equations (`bcOrder0Residual_neg_one`, `bcOrder1Residual_neg_one`, `bcOrder0Residual_one`, `bcOrder1Residual_one`), Proposition 2 (`prop_consistency_dbc`), end-to-end periodic and Dirichlet second-order consistency (`periodic_second_order_consistency`, `dirichlet_box_second_order_consistency`), and Eq. (57)/Eq. (58)/Eq. (59) counterexamples. |
| Section 5.1–5.3 (homogeneous) | `Papers/arxiv_2408_01081/D2Q4Stability.lean` | Equilibrium block matrices (`d2q4EquilBlock`), projector idempotence and spectra (`spectrum_d2q4EquilMatrix`, `spectrum_d2q4CollisionMatrix`), exact sub-characteristic CFL equivalence (`forall_posDef_d2q4EquilBlock_iff`), pre-stability symmetrizer (`d2q4_exists_prestability_weight`), parity congruence (`d2q4_parity_congruence`), and Propositions 3 and 4 (`periodicElastoStep_weightedGridNorm_eq`, `dbcElastoHomogStep_weightedGridNorm_eq`). |
| Section 5.2–5.3 (inhomogeneous) | `Papers/arxiv_2408_01081/D2Q4InhomogeneousStability.lean` | Macroscopic $L^2$ norm control (`sum_norm_sq_macroState_le_weightedGridNormSq`), forcing and boundary-source grid shifts (`forcingGrid`, `bcShiftGrid`), additive inhomogeneous periodic and Dirichlet stability bounds (`periodicForcedRun_weightedGridNorm_le_of_bound`, `dx_mul_periodicForcedRun_weightedGridNorm_le_of_bound`, `dbcForcedRun_weightedGridNorm_le_of_bound`), and the forcing counterexample (`errata_forcing_multiplicative_counterexample`). |
| Section 6.1–6.2 | `Papers/arxiv_2408_01081/Verification.lean` | Method of manufactured solutions (`mmsBodyLoad`, `isFirstOrderSol_mmsBodyLoad`), discrete $L^2$/$L^\infty$/spatial-$L^2$ error norms, smooth periodic and homogeneous Dirichlet manufactured solutions (`periodicMovingAnsatz`, `homogDirichletAnsatz`), convergence grid acoustic scaling (`convergenceGridPairs`), stable/unstable CFL setups (`stable_regime_cfl_and_conservation`, `unstable_regime_not_posDef`), and grid-refinement supremum monotonicity (`sSup_norm_coarse_le_fine_le_domain`). |

## Source Discrepancies

Three statement discrepancies were identified in the compiled LaTeX source (each accompanied by a compiling Lean counterexample on genuine carriers satisfying the paper's standing assumptions, plus a amended theorem); see `## Formalization Notes` for full details.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2408_01081
```
