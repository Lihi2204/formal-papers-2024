# Initial Boundary Value Problem For A Non-conservative System In Elastodynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Initial Boundary Value Problem For A Non-conservative System In
Elastodynamics* (`arXiv:2408.08748`) by Kayyunnapara Divya Joseph and P. A Dinesh.

## Formalization Notes

During the line-by-line Lean 4 formalization of `main.tex`
(Kayyunnapara Divya Joseph and P. A Dinesh, *Initial Boundary Value Problem For A Non-conservative
System In Elastodynamics*), several algebraic, index, and sign typographical errors or boundary edge
cases were identified in the TeX manuscript. For each item below, this package provides both a
public Lean counterexample theorem refuting the literal printed expression and the sharp repaired
theorem verified purely from standard Lean axioms.

---

### 1. Section 2, Case 2: Duplicated `2k` Factor in Boundary Formula (`main.tex`, lines 354 & 361)

- **Printed formula**: Solving line 338
  `(k β + α) w_2(0, t) + (k β - α) w_1(0, t) = 2 k γ(t)`
  for `w_1(0, t)` when `k β - α ≠ 0` divides both sides by `k β - α`, yielding coefficient
  `2 k / (k β - α)`. Lines 354 and 361 printed `\frac{2k}{(k\beta - \alpha)} 2k \gamma(...)`,
  duplicating the factor `2k` (`4 k^2 / (k β - α)`). (Line 243 also wrote `R → R^2` for the scalar
  component perturbations `\tilde{u}, \tilde{\sigma} : ℝ × ℝ → ℝ`, and line 451 wrote `\beta_{11}=1`
  where `\beta_{22}=1` gives the pure Dirichlet specialization `\sigma(0,t)=\gamma_2(t)`.)
- **Public counterexample**: `Papers.arxiv_2408_08748.not_linearizedCase2Literal_boundaryCondition`
  (`Section2LinearizedIBVP.lean`) shows that for `k = 1, \bar{u} = 0, α = 0, β = 1, γ ≡ 1,
  u_0 ≡ 0, σ_0 ≡ 0`, the literal duplicated-`2k` formula gives `α u(0, t) + β σ(0, t) = 2 ≠ 1 =
  γ(t)` for all `t > 0`.
- **Repaired theorem**: `Papers.arxiv_2408_08748.linearizedIBVP_case2_solution` proves exact
  satisfaction of the initial condition, the boundary relation `α u(0, t) + β σ(0, t) = γ(t)`, and
  the linearized system (2.1) with the corrected coefficient `2 k / (k β - α)`.

---

### 2. Section 3, Equation (3.8): Strict Open Simplex vs. Diagonal Attainment (`main.tex`, line 611)

- **Printed formula**: Equation (3.8) writes `\min_{0 \leq \tau_1 < \tau_2 < t}` for `B(x, y, t)`.
  However, when `(u_b(s) + (-1)^j k)^+ = 0` on `[0, t]`, `J(x, y, t, τ_1, τ_2)` is strictly
  increasing in `τ_2`, so the infimum over strict `τ_1 < τ_2` is never attained on the open simplex
  and is achieved on the diagonal `τ_1 = τ_2` (as used in `main.tex` line 589 `0 < τ_1 ≤ τ_2 < t`
  and Section 4 lines 915, 967, 1036). Moreover, `y > 0` requires `τ_1 > 0` (`τ_1 = 0` applies when
  `y = 0`, line 600).
- **Public counterexample**: `Papers.arxiv_2408_08748.not_exists_isMinOn_strictBoundaryTimes`
  (`Section3PathAction.lean`) proves that for `k = 1, j = 1, u_b ≡ 0, x = 1, y = 0, t = 1`, no
  `(τ_1, τ_2)` with `0 ≤ τ_1 < τ_2 < 1` minimizes `boundaryPathAction`.
- **Repaired theorems**:
  - `Papers.arxiv_2408_08748.sInf_strictBoundaryTimes_eq_boundaryMinAction` proves equality of the
    infima over `0 ≤ τ_1 < τ_2 < t` and `0 ≤ τ_1 ≤ τ_2 < t`.
  - `Papers.arxiv_2408_08748.exists_minimizer_boundaryMinAction` proves unconditional attainment
    on `admissibleBoundaryTimes y t`.
  - `Papers.arxiv_2408_08748.boundaryMinimizer_strict_and_exitSlope` proves that whenever
    `B(x, y, t) < A(x, y, t)`, every minimizer automatically satisfies strict `τ_1 < τ_2` and the
    first-order exit optimality condition `x / (t - τ_2) = (u_b(τ_2) + (-1)^j k)^+`.

---

### 3. Section 3, Theorem 3.1: Exit-Time Index, Rarefaction Ties `A = B`, and Non-Unique `y(x, t)`

- **3A. Swapped boundary time index in `(3.13)` & `(3.19)` (`main.tex`, lines 674 & 765)**:
  In Section 3 (`0 ≤ τ_1 ≤ τ_2 < t`), the outgoing interior segment from `(0, τ_2)` to `(x, t)` has
  action `x^2 / (2 (t - τ_2))` (Eq. (3.7), line 596), so `∂_x B = x / (t - τ_2)`. Lines 674 and
  765 printed `x / (t - t_1(x,t))` and `x / (t - τ_1(x,t))` (mixing in Section 4's reversed
  numbering `0 ≤ τ_2 ≤ τ_1 < t` on line 915).
  - **Public counterexample**: `Papers.arxiv_2408_08748.not_literal_swapped_exit_index_e3_13`
    (`Section3ErrataWitnesses.lean`).
- **3B. Equality `A = B` on open rarefaction cones (`main.tex`, lines 668–670)**:
  Lines 668–670 state that a.e. either `A < B` or `B < A`. In centered rarefaction sectors (such as
  Case 4 `{0 < x < \bar{u}_0 t}` when `\bar{u}_b ≤ 0 < \bar{u}_0`), the unique minimizer is `y = 0`
  with `τ_1 = τ_2 = 0`, giving `A(x, 0, t) = B(x, 0, t) = x^2 / (2 t)` on an open cone of infinite
  2D Lebesgue measure (where both `(x - 0) / t` and `x / (t - 0)` coincide at `x / t`, matching `≤`
  in equation (3.11) on line 638).
  - **Public counterexample**:
    `Papers.arxiv_2408_08748.rarefaction_cone_interior_eq_boundary_infinite_measure`.
- **3C. Non-uniqueness of `y(x, t)` in the `B < A` regime (`main.tex`, lines 666–668)**:
  When `B(x, y, t) < A(x, y, t)`, `y` enters only through the pre-boundary entry cost
  `y^2 / (2 τ_1) + \int_{0}^{τ_1} (v_b^+)^2 / 2 + U_0(y)`, which is independent of `(x, t)`. For
  piecewise constant initial data matching `-v_b < 0` on `[0, 1]`, every `y ∈ [0, 1]` minimizes
  `U(x, t)` on an open region of infinite 2D Lebesgue measure; what is uniquely determined a.e. is
  the active spatial slope `p(x, t) = ∂_x U(x, t)` (`y` when `A ≤ B` and exit time `τ_2` when
  `B ≤ A`).
  - **Public counterexample**:
    `Papers.arxiv_2408_08748.boundary_dominated_minimizer_nonunique_infinite_measure`.
- **Repaired theorems**: `Papers.arxiv_2408_08748.variationalPotential_envelope_calculus`,
  `Papers.arxiv_2408_08748.tie_minimizers_eq_zero_at_diff`,
  `Papers.arxiv_2408_08748.variationalSlope_eq_formula_ae`, and
  `Papers.arxiv_2408_08748.theorem_3_1_levelSet_ibvp`.

---

### 4. Section 3, Remark: Flipped Inequality in the BLN Boundary Condition (`main.tex`, line 830)

- **Printed formula**: Line 830 printed `(u(0+, t) - (-1)^{j+1} k)^2 ≤ [(u_b(t) - (-1)^{j+1} k)^+]^2`
  in the second disjunct (`u(0+, t) - (-1)^{j+1} k ≤ 0`). Whenever `u_b(t) - (-1)^{j+1} k ≤ 0`, the
  right-hand side is `0`, forcing `u(0+, t) - (-1)^{j+1} k = 0` and contradicting line 720
  `(-∞, 0]` as well as Section 4 Cases 2 and 5 (`u(0+, t) - (-1)^{j+1} k = \bar{u}_0 < 0`). The
  Bardos–le Roux–Nédélec / LeFloch boundary condition has `≥`:
  `(u(0+, t) - (-1)^{j+1} k)^2 ≥ [(u_b(t) - (-1)^{j+1} k)^+]^2`.
- **Public counterexample**: `Papers.arxiv_2408_08748.not_literal_printed_bln_boundary`
  (`Section3ErrataWitnesses.lean`).
- **Repaired theorems**: `Papers.arxiv_2408_08748.isRepairedBLNBoundaryCondition_iff_admissibleSet`
  and `Papers.arxiv_2408_08748.variationalVelocity_repaired_bln_boundary`
  (`Section3TracesEntropy.lean`).

---

### 5. Section 4, Theorem 4.1: Shift/Sign Omissions, Sector Thresholds, and Case 6 Copy-Paste Typo

- **Printed formulas (`main.tex`, lines 862–908, 1043–1046)**:
  1. By `(3.14)` and `(3.18)`, `u = p + (-1)^{j+1} k` and `σ = (-1)^{j+1} k u + c`. In Cases 1–6
     (lines 864–905), the printed expressions wrote `p` (`u_0 - (-1)^{j+1} k`, `u_b - (-1)^{j+1} k`,
     `x/t - (-1)^{j+1} k`) in place of `u = p + (-1)^{j+1} k` (`u_0`, `u_b`, `x/t + (-1)^{j+1} k`),
     and omitted the sign factor `(-1)^{j+1}` in `σ`.
  2. In Case 3 (lines 879–883) and Case 4 (lines 890–892), the sector thresholds were written with
     unbarred `u_b t` and `u_0 t` instead of `\bar{u}_b t` and `\bar{u}_0 t` (derived in the proof
     on lines 930, 959, 1038–1039).
  3. In **Case 6 (line 904)**, the `{x > s t}` branch copy-pasted the `{x < s t}` boundary state
     `u_b` instead of the initial state `u_0` (derived in lines 1025–1028).
  4. On lines 1044–1045, the conditions `x > \bar{u}_0 t` and `x < \bar{u}_0 t` in `U(x, t)` were
     transposed relative to lines 1038–1039.
  5. Complementary boundary/sign configurations (`\bar{u}_b = 0`, `\bar{u}_0 = 0`, and
     `0 < \bar{u}_b` with `\bar{u}_0 + \bar{u}_b ≤ 0`) are also covered in our unified formalization.
- **Public counterexamples** (`Section4RiemannPotential.lean`):
  - `Papers.arxiv_2408_08748.not_literal_case1_printed_formula`
  - `Papers.arxiv_2408_08748.not_literal_case3_unbarred_sector`
  - `Papers.arxiv_2408_08748.not_literal_case6_copy_paste_ub`
  - `Papers.arxiv_2408_08748.not_literal_case4_potential_flipped`
- **Repaired theorems**:
  `Papers.arxiv_2408_08748.variationalPotential_const_eq_min`,
  `Papers.arxiv_2408_08748.riemannConstantRegimes_velocity_stress`,
  `Papers.arxiv_2408_08748.riemannCase3_velocity_stress`,
  `Papers.arxiv_2408_08748.riemannCase4_velocity_stress`,
  `Papers.arxiv_2408_08748.riemannCase6_velocity_stress`, and
  `Papers.arxiv_2408_08748.theorem_4_1_riemann_vanishing_viscosity`.

## Source & Attribution

- **Title**: *Initial Boundary Value Problem For A Non-conservative System In Elastodynamics*
- **Author(s)**: Kayyunnapara Divya Joseph, P. A Dinesh
- **Copyright**: Copyright © 2024 Kayyunnapara Divya Joseph, P. A Dinesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08748 (`arXiv:2408.08748v1`); DOI: https://doi.org/10.1016/S0252-9602(18)30800-2; Acta Mathematica Scientia. Vol 38, 3 (2018) 1043-1056 (`main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2408_08748` and are proved from standard Lean
axioms with zero `sorry` and zero megatheorems:

- `Papers/arxiv_2408_08748/Section1RiemannInvariants.lean`: Section 1 nonlinear elastodynamics
  system `(1.1)`–`(1.3)`, matrix formulation, local and global non-conservativity, strict
  hyperbolicity `(1.4)`, characterization of `1`- and `2`-Riemann invariants, and Lemma `(1.5)`
  characteristic transport equivalence and constancy along `1`- and `2`-characteristics.
- `Papers/arxiv_2408_08748/Section2LinearizedIBVP.lean`: Section 2 perturbation derivation of the
  linearized system `(2.1)`, Riemann-invariant decoupling `(2.2)`, explicit scalar transport formula
  `(2.3)` with corner `C^1` compatibility and uniqueness, Cases 1–3 `(2.4)`–`(2.6)`, Dirichlet
  specializations, and the counterexample/repair for the duplicated `2k` typo in Case 2.
- `Papers/arxiv_2408_08748/Section3PathAction.lean`: Section 3 parabolic regularization `(3.1)`,
  level-set Burgers equivalence `(3.3)`–`(3.4)`, quarter-plane path functional `J(β)` and actions
  `A`, `B`, `Q`, `U_0`, `U` `(3.5)`–`(3.10)` with explicit `Set.Nonempty`, `BddBelow`, and
  `IntervalIntegrable` guards, strict-vs.-closed boundary-time analysis, and strict exit-slope
  optimality `x / (t - τ_2) = (u_b(τ_2) + (-1)^j k)^+` when `B < A`.
- `Papers/arxiv_2408_08748/Section3RegularityEnvelope.lean`: Continuity of `y ↦ B(x, y, t)`,
  coercivity and attainment of `y(x, t)` in `U(x, t)` `(3.10)`–`(3.12)`, global Lipschitz bounds on
  finite-horizon strips, Rademacher almost-everywhere Fréchet differentiability, Hamilton–Jacobi
  envelope equation `∂_t U + (1/2)(∂_x U)^2 = 0`, and tie-agreement `y = 0, τ_2 = 0`.
- `Papers/arxiv_2408_08748/Section3WeakSolution.lean`: Explicit variational fields `(p, u, σ)`
  `(3.13)`–`(3.14)`, Hopf–Cole PDE and Robin-boundary reduction `(3.18)`, viscous weak-limit passage
  by dominated convergence, and distributional weak solution proof via Lipschitz integration by
  parts, Clairaut symmetry, Fubini, and envelope Hamilton–Jacobi calculus.
- `Papers/arxiv_2408_08748/Section3HeatDefs.lean`, `Section3RobinKernel.lean`,
  `Section3RobinExistence.lean`, `Section3RobinSolution.lean`: Abel–Volterra single-layer
  construction of the general-data Hopf–Cole Robin heat solution `robinHeatSolution` (`w^ε`) on
  `[0, ∞) × [0, ∞)` using `PaperLib.Analysis.IntegralEquation.Volterra.SingularGronwall` and
  `PaperLib.Probability.GaussianTail.MillsRatio`, proving `C^4` interior heat regularity,
  exponential growth bounds, joint continuity, and exact Robin boundary trace `(3.18)`.
- `Papers/arxiv_2408_08748/Section3ParabolicBounds.lean`: Phragmén–Lindelöf Robin and Dirichlet
  corner comparison principles and interior Bernstein/Oleinik semiconcavity for viscous Burgers
  Hopf–Cole solutions `viscousBurgers_semiconcave_interior`.
- `Papers/arxiv_2408_08748/Section3DiscreteActions.lean`, `Section3ActionSandwich.lean`,
  `Section3VaradhanUpper.lean`, `Section3VaradhanLower.lean`, `Section3VaradhanBounds.lean`,
  `Section3ConstRobinPDE.lean`, `Section3ConstRobin.lean`, `Section3RobinSemigroup.lean`:
  Constant-Robin heat-kernel evolution `constRobinSol`, piecewise-constant discrete dynamic
  programming sandwich `discreteActionIter`, Laplace-asymptotic upper/lower bounds, uniform
  Varadhan potential convergence `-2 ε log w^ε → U`, and 3-point semiconcave derivative
  convergence `tendsto_deriv_of_semiconcave_tendsto`.
- `Papers/arxiv_2408_08748/Section3ViscousRegularity.lean`, `Section3ViscousBounds.lean`: Strict
  positivity of `w^ε`, uniform `ε`-independent Hopf–Cole strip bounds for `(u^ε, σ^ε)`,
  parabolic PDE `(3.1)` and Robin/Dirichlet boundary traces, and pointwise initial trace `(3.2)` at
  continuity points of `u_0`.
- `Papers/arxiv_2408_08748/Section3VanishingViscosity.lean`: Almost-everywhere pointwise
  vanishing-viscosity convergence `lim_{ε→0+} (u^ε, σ^ε) = (u, σ)` at all Fréchet
  differentiability points of `U`, distributional convergence against compactly supported continuous
  test functions, viscous weak identity, and packaged general-data existence/convergence theorem.
- `Papers/arxiv_2408_08748/Section3TracesEntropy.lean`: Initial trace `(1.2)` for `U` and `(u, σ)`,
  one-sided Oleinik semiconcavity and entropy jump condition `u(x-, t) ≥ u(x+, t)`, verification of
  the repaired Bardos–le Roux–Nédélec (BLN) boundary condition, and full packaged Theorem 3.1
  (`theorem_3_1_levelSet_ibvp`, including existence of `(u^ε, σ^ε)` and general vanishing-viscosity
  convergence).
- `Papers/arxiv_2408_08748/Section3ErrataWitnesses.lean`: Public counterexamples for the four
  Section 3 presentation/sign discrepancies (swapped index in `(3.13)`/`(3.19)`, `A = B` on open
  rarefaction cones, non-uniqueness of `y(x, t)` when `B < A`, and flipped `≤` in the BLN remark).
- `Papers/arxiv_2408_08748/Section4RiemannPotential.lean`: Unified closed-form evaluation
  `U(x, t) = min (riemannAmin \bar{u}_0 x t) (riemannB0 \bar{u}_b x t)` for constant Riemann data,
  explicit repaired formulas for Cases 1–6 (plus complementary Case 7), and Section 4 statement
  discrepancy counterexamples.
- `Papers/arxiv_2408_08748/Section4RobinHeatKernel.lean`: Shifted Mills'-ratio monotonicity,
  second-order Gaussian-tail asymptotics, closed-form positive Robin heat solution
  `riemannRobinHeatSol`, exact heat PDE, Robin boundary, and `t → 0^+` / joint quarter-plane
  initial-datum trace verification, and uniform convex combination bounds
  `min \bar{u}_0 \bar{u}_b ≤ v^ε ≤ max \bar{u}_0 \bar{u}_b`.
- `Papers/arxiv_2408_08748/Section4VanishingViscosity.lean`: Vanishing-viscosity convergence
  `ε → 0^+` across initial-wave, boundary-wave, and rarefaction-fan regimes (including resonant
  `\bar{u}_0 + \bar{u}_b = 0`), a.e. pointwise and distributional convergence of `(u^ε, σ^ε)`, and
  Theorem 4.1 (`theorem_4_1_riemann_vanishing_viscosity`).

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| §1 System `(1.1)`–`(1.3)` (L43–88) | `IsClassicalElastodynamicsSolution`, `elastodynamics_matrix_form_iff`, `HasQuarterPlaneInitialTrace`, `HasStrongBoundaryTrace` |
| §1 Non-conservativity of `(1.1)` (L97–109) | `IsConservativeFluxOn`, `not_exists_local_conservativeFlux`, `not_exists_conservativeFlux` |
| §1 Eigenvalues `(1.4)` & eigenvectors (L114–139) | `charSpeedOne`, `charSpeedTwo`, `rightEigvecOne`, `rightEigvecTwo`, `det_sub_elastodynamicsMatrix_eq_zero_iff`, `charSpeedOne_lt_charSpeedTwo`, `elastodynamicsMatrix_mulVec_rightEigvecOne`, `elastodynamicsMatrix_mulVec_rightEigvecTwo` |
| §1 Riemann invariants & Lemma `(1.5)` (L141–207) | `riemannInvariantOne`, `riemannInvariantTwo`, `isFirstRiemannInvariant_iff_exists_profile`, `isSecondRiemannInvariant_iff_exists_profile`, `isClassicalElastodynamicsSolution_iff_riemannTransport`, `fieldRiemannOne_const_along_secondCharacteristic`, `fieldRiemannTwo_const_along_firstCharacteristic` |
| §2 Perturbation & linearized system `(2.1)`–`(2.2)` (L210–279) | `linearized_residual_hasDerivAt_zero`, `IsLinearizedElastodynamicsSolution`, `isLinearizedElastodynamicsSolution_iff_riemannTransport` |
| §2 Scalar transport `(2.3)` (L281–316) | `scalarTransport_neg_speed_solution_and_unique`, `quarterPlaneTransportSol`, `quarterPlaneTransportSol_properties`, `scalarTransport_pos_speed_unique` |
| §2 Linearized IBVP Cases 1–3 `(2.4)`–`(2.6)` (L317–466) | `linearizedIBVP_case1_solution`, `not_linearizedCase2Literal_boundaryCondition`, `linearizedIBVP_case2_solution`, `linearizedCase3_riemannBoundary_det`, `linearizedCase3Boundary_solves_relations`, `linearizedIBVP_case3_solution`, `linearizedCase3Boundary_dirichlet` |
| §3 Parabolic system `(3.1)` & Burgers reduction `(3.3)`–`(3.4)` (L490–550, L691–733) | `IsParabolicElastodynamicsSolution`, `IsViscousBurgersSolution`, `IsInviscidBurgersSolution`, `isClassicalElastodynamicsSolution_levelSet_iff`, `isParabolicElastodynamicsSolution_levelSet_iff`, `isParabolicElastodynamicsSolution_rationalWave` |
| §3 Path action `J(β)` & `A, B, Q, U_0, U` `(3.5)`–`(3.10)` (L551–633) | `interiorAction`, `threePieceBoundaryPath_action_eq`, `boundaryPathAction`, `boundaryMinAction`, `combinedAction`, `initialPotential`, `variationalPotential`, `sInf_strictBoundaryTimes_eq_boundaryMinAction`, `not_exists_isMinOn_strictBoundaryTimes`, `exists_minimizer_boundaryMinAction`, `boundaryMinimizer_strict_and_exitSlope` |
| §3 Attainment `(3.11)`–`(3.12)`, Lipschitz regularity & envelope HJ (L634–683) | `exists_minimizer_variationalPotential`, `lipschitzOnWith_variationalPotential_strip`, `locallyLipschitzOn_variationalPotential`, `ae_differentiableAt_variationalPotential`, `variationalPotential_envelope_calculus`, `tie_minimizers_eq_zero_at_diff` |
| §3 General parabolic/Hopf–Cole existence `(3.1)`–`(3.2)`, `(3.18)` & vanishing-viscosity convergence `ε → 0+` (L490–550, L662–798) | `robinHeatSolution`, `robinBoundaryDensity_eq`, `robinHeatSolution_smooth_heat`, `robinHeatSolution_pos`, `robinHeatSolution_parabolic_and_robinBC`, `robinHeatSolution_viscousVelocity_strip_bound`, `robinHeatSolution_viscous_initial_trace`, `robinHeatSolution_varadhan_bounds`, `tendsto_hopfCole_potential_robinHeatSolution`, `viscousBurgers_semiconcave_interior`, `tendsto_deriv_of_semiconcave_tendsto`, `robinHeatSolution_tendsto_at_differentiableAt`, `robinHeatSolution_ae_tendsto_variational`, `robinHeatSolution_tendsto_distributions`, `robinHeatSolution_viscous_weak_identity`, `robinHeatSolution_existence_and_vanishing_viscosity` |
| §3 Theorem 3.1, weak solution, BLN & entropy (L662–837) | `variationalSlope_eq_formula_ae`, `hopfCole_heat_to_viscousBurgers_and_parabolic`, `weak_limit_passage_dominated_convergence`, `variational_isWeakLevelSetElastodynamicsSolution`, `variationalPotential_tendsto_initialPotential`, `variationalVelocity_tendsto_initial_at_continuousAt`, `variationalSlope_semiconcave_step`, `variationalVelocity_oleinik_entropy_jump`, `variationalVelocity_repaired_bln_boundary`, `theorem_3_1_levelSet_ibvp` |
| §3 Formalization-note counterexamples (L666–676, L763–767, L830) | `not_literal_swapped_exit_index_e3_13`, `rarefaction_cone_interior_eq_boundary_infinite_measure`, `boundary_dominated_minimizer_nonunique_infinite_measure`, `not_literal_printed_bln_boundary` |
| §4 Constant Riemann potential & sector formulas (L862–1055) | `variationalPotential_const_eq_min`, `riemannConstantRegimes_velocity_stress`, `riemannCase3_velocity_stress`, `riemannCase4_velocity_stress`, `riemannCase6_velocity_stress`, `not_literal_case1_printed_formula`, `not_literal_case3_unbarred_sector`, `not_literal_case6_copy_paste_ub`, `not_literal_case4_potential_flipped` |
| §4 Robin heat kernel & Theorem 4.1 vanishing viscosity (L743–759, L850–911) | `riemannRobinHeatSol_pos_and_hopfCole_bounds`, `riemannRobinHeatSol_heat_eq`, `riemannRobinHeatSol_tendsto_initial`, `riemannViscous_parabolic_and_boundary`, `riemannViscous_initial_trace`, `tendsto_hopfCole_riemannRobinHeatSol_regimes`, `riemannViscous_tendsto_ae`, `riemannViscous_tendsto_distributions`, `theorem_4_1_riemann_vanishing_viscosity` |

See `## Formalization Notes` above for detailed notes on all source observations, counterexample
theorems, and repaired formulations.
