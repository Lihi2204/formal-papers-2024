# An Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a One-dimensional Blood Flow Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongle Liu and Wasilij Barsukow, *An Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a One-dimensional Blood Flow Model* (`arXiv:2404.18124`, arXiv math.NA, 2024).

## Formalization Notes

Formalization notes on compiled LaTeX statements in `Liu_Barsukow_blood_flow.tex` (`arXiv:2404.18124`, Yongle Liu and Wasilij Barsukow, *An Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a One-dimensional Blood Flow Model*, arXiv math.NA, 2024). All cited counterexamples and amended formulations below compile under standard Lean axioms in `namespace Papers.arxiv_2404_18124`.

---

### 1. Logarithmic Singularity at $n = -1$ in Eq. (1.4)

- **Compiled source**: `Liu_Barsukow_blood_flow.tex:86-89` (Eq. (1.4), Section 1; dependent formulations Eq. (1.5) at `90-100` and Eq. (2.2) at `186-193`; `arXiv:2404.18124`).
- **Note**: Section 1 specifies the general tube-law exponent range $m > 0$ and $n \in (-2, 0]$, and defines
  $$\Phi(a) = \frac{1}{m+1}a^{m+1} - \frac{1}{n+1}a^{n+1}, \qquad \widetilde{\Phi}(a) = \frac{m}{m+1}a^{m+1} - \frac{n}{n+1}a^{n+1}.$$
  Because $-1 \in (-2, 0]$, the denominator $n + 1$ vanishes at $n = -1$, where the antiderivative of $-a^{-1}$ is logarithmic rather than a power law.
- **Lean counterexamples** (`Papers/arxiv_2404_18124/BloodFlowPDE.lean`):
  - `criticalExponentTubeLaw` constructs a valid `TubeLaw` instance with `m = 1 / 2 > 0` and `n = -1 ∈ (-2, 0]`.
  - `criticalExponentTubeLaw_not_hasDerivAt_transmuralAntideriv` and `criticalExponentTubeLaw_not_hasDerivAt_transmuralFluxPotential` prove that for every $a > 0$, `TubeLaw.transmuralAntideriv` and `TubeLaw.transmuralFluxPotential` fail to satisfy $\Phi'(a) = \phi(a)$ and $\widetilde{\Phi}'(a) = a\phi'(a)$.
- **Formalized repair** (`BloodFlowPDE.lean`):
  - Power-law identities and smooth balance-law equivalences carry the hypothesis `tl.n ≠ -1` (`hasDerivAt_transmuralAntideriv`, `hasDerivAt_transmuralFluxPotential`, `transmuralFluxPotential_eq_mul_sub`, `steadyState_iff_const_on_Ioo`, `pde_nonconservative_iff_balanceLaw`, `pde_balanceLaw_iff_primitive`, `pde_nonconservative_iff_primitive`), automatically satisfied by both arterial (`arteryTubeLaw_n_ne_neg_one`) and venous (`veinTubeLaw_n_ne_neg_one`) laws.
  - At $n = -1$, the logarithmic potentials `transmuralAntiderivLog m a = a ^ (m + 1) / (m + 1) - Real.log a` and `transmuralFluxPotentialLog m a = m / (m + 1) * a ^ (m + 1) + Real.log a - 1` satisfy the exact derivative and Legendre-type relations (`hasDerivAt_transmuralAntiderivLog_of_n_eq`, `hasDerivAt_transmuralFluxPotentialLog_of_n_eq`, `transmuralFluxPotentialLog_eq_mul_sub_of_n_eq`).

---

### 2. Exponent Typo and Zero-Discharge Claims in Remark 3.1

- **Compiled source**: `Liu_Barsukow_blood_flow.tex:559-600` (Remark 3.1, lines `562` and `581-589`, Section 3.3; `arXiv:2404.18124`).
- **Discrepancies**:
  1. **Exponent typo (`line 562`)**: prints $\digamma'(A) = 0 \Leftrightarrow \frac{\mathcal{K}}{\rho}\bigl[m\frac{A^{m+2}}{(A_0)^m} - n\frac{A^{n+1}}{(A_0)^n}\bigr] - Q^2 = 0$, writing $A^{n+1}$ instead of $A^{n+2}$ (the auxiliary function $g(A)$ on line `567` corrects this to $A^{n+2}$).
  2. **Zero-discharge derivative at $A \to 0^+$ (`lines 583-587`)**: writes $\digamma'(A^* = 0) = 0$ for $Q = 0$. For the paper's arterial ($m = 1/2, n = 0$) and venous ($m = 10, n = -3/2$) exponents, $\digamma'(A) \to +\infty$ as $A \to 0^+$.
  3. **Zero-discharge boundary criterion (`line 589`)**: states that for $Q = 0$, $\digamma(A)$ has a unique root in $(0, +\infty)$ whenever $\digamma(A^*) \le 0$. While a unique positive root always exists when $n < 0$, for $n = 0$ the right-hand limit $\lim_{A \to 0^+} \digamma(A) = (p_{\rm ext} - \mathcal{K})/\rho - E$ must satisfy the **strict** inequality $(p_{\rm ext} - \mathcal{K})/\rho - E < 0$: at equality $\lim_{A \to 0^+} \digamma(A) = 0$, $\digamma(A) > 0$ for all $A > 0$ and no positive root exists.
- **Lean counterexamples** (`LocalSteadyState.lean`, `ExamplesAndErrata.lean`):
  - `erratum_rmk_iota_exponent_counterexample`: for `veinTubeLaw 1` ($m = 10, n = -3/2, \rho = 1$) at $\mathcal{K} = 1, A_0 = 1, A = 4, Q = \sqrt{167772163}$, both `digammaDeriv` and `criticalPoly` vanish, whereas the printed $A^{n+1}$ expression evaluates to $-9/4 \ne 0$.
  - `artery_digammaDeriv_tendsto_atTop_at_zero` and `vein_digammaDeriv_tendsto_atTop_at_zero`: prove $\digamma'(A) \to +\infty$ as $A \to 0^+$ at $Q = 0$.
  - `artery_digamma_boundary_tendsto_zero` and `artery_digamma_boundary_no_pos_root`: prove that for arterial parameters at $Q = 0$ and $E = (p_{\rm ext} - \mathcal{K})/\rho$, $\lim_{A \to 0^+} \digamma(A) = 0$ yet $0 < \digamma(A)$ for every $A > 0$.
- **Formalized repair** (`LocalSteadyState.lean`): `mul_cube_digammaDeriv_eq_criticalPoly` and `digammaDeriv_eq_zero_iff_criticalPoly_eq_zero` establish the exact $A^{n+2}$ equivalence for $A > 0$; `existsUnique_root_of_Q_zero_n_neg` ($n < 0$), `existsUnique_root_iff_of_Q_zero_n_zero` ($n = 0$, strict threshold $(p_{\rm ext} - \mathcal{K})/\rho - E < 0$), `digamma_closedForm_of_Q_zero_n_zero`, and `hasEquilibriumRoot_iff` capture the sharp necessary and sufficient solvability conditions.

---

### 3. Simplified Arterial Characteristic Speeds in Section 3.4

- **Compiled source**: `Liu_Barsukow_blood_flow.tex:634-644` (Section 3.4, Eqs. (3.25)–(3.26); `arXiv:2404.18124`).
- **Note**: Eqs. (3.25)–(3.26) use the general tube-law eigenvector matrix $\Upsilon$ with ratio $\sqrt{\rho A A_0 / (\mathcal{K}\phi'(A/A_0))}$, but line `637` writes the eigenvalues via the simplified arterial formula $\lambda_{1,2} = u_{j+1/2} \mp \sqrt{\frac{\beta}{2}}(A_{j+1/2})^{1/4}$ (where $\beta$ is not defined in the general-tube-law section, and indices $\lambda_1, \lambda_2$ are swapped relative to Eq. (2.3) on lines `200-201`). For non-arterial laws such as veins, the true wave speed $c = \sqrt{(\mathcal{K}/\rho)(A/A_0)\phi'(A/A_0)}$ does not take the power-law form $\sqrt{\beta/2}\,A^{1/4}$.
- **Lean counterexamples** (`Papers/arxiv_2404_18124/PointValueUpdate.lean`):
  - `vein_primEigenvalue_ne_arterial_formula`: for `veinTubeLaw 1` at $(\mathcal{K}, A_0, A, u) = (1, 1, 1, 0)$, `waveSpeed` equals $\sqrt{23/2}$, differing from $\sqrt{1/2}$.
  - `vein_waveSpeed_not_arterial_powerLaw`: proves $\neg \exists \beta \in \mathbb{R},\ \forall A > 0,\ c(A) = \sqrt{\beta/2}\,A^{1/4}$ for the unit venous tube law.
- **Formalized repair** (`BloodFlowPDE.lean`, `PointValueUpdate.lean`): uses the general characteristic speeds `eigenvalueMinus` ($u - c$) and `eigenvaluePlus` ($u + c$), proves `primJacobian_eq_conj_diag` ($J_{\bm V} = \Upsilon\,\mathrm{diag}(u - c, u + c)\,\Upsilon^{-1}$) for arbitrary `TubeLaw`, and recovers the simplified arterial formulas in `artery_eigenvalueMinus_eq` and `artery_eigenvaluePlus_eq` when $\beta = \kappa / (\rho\sqrt{\pi})$.

---

### 4. Equilibrium Root Branch Selection in Propositions 3.1 and 3.2

- **Compiled source**: `Liu_Barsukow_blood_flow.tex:698-725` (Proposition 3.1, Eq. (3.30)) and `749-771` (Proposition 3.2, Eq. (3.31), Section 3.5; Eq. (3.22) at `549-552`; `arXiv:2404.18124`).
- **Note**: When $Q \ne 0$ and $\digamma(A^*) < 0$, Eq. (3.22) has two distinct positive solutions: a subcritical root $A_{\rm sub} > A^*$ ($S_h < 1$) and a supercritical root $A_{\rm sup} < A^*$ ($S_h > 1$) (`artery_two_distinct_roots_example` in `LocalSteadyState.lean`).
  1. **Proposition 3.1**: states well-balancing under Eq. (3.30) without specifying matching of the root branch of Eq. (3.22) to the flow regime of the discrete steady state. Selecting the subcritical branch on a steady state containing supercritical nodes selects $\widehat{\bm{U}}_k \ne \bm{U}_k$, yielding a nonzero moment RHS.
  2. **Proposition 3.2**: asserts $\widehat{\bm{U}}_k$ are constants when $\mathcal{K}, A_0, p_{\rm ext}$ are constants. Constant equilibrium states follow only when the **same** solution branch of Eq. (3.22) is used across all quadrature nodes $k$ of the cell (if mixed branches are picked at different nodes, $\widehat{\bm{F}}_{j+1/2} \ne \widehat{\bm{F}}_{j-1/2}$).
- **Lean counterexamples** (`Papers/arxiv_2404_18124/ExamplesAndErrata.lean`):
  - `erratum_proposition1_branch_mismatch_counterexample`: exhibits a globally continuous arterial steady state ($r = 2, \Delta x = 1, \mathcal{K} \equiv 2, A_0 \equiv 1, \rho = 1, Q \equiv 1, E \equiv 65/32$) satisfying every hypothesis of Eq. (3.30) with supercritical/sonic cell nodes, where selecting `.subcritical` produces `cellLocalRefState ... 0 = some ![ ![4, 1], ![4, 1], ![1, 1] ]`, `momentRHS ... 0 0 1 < 0`, and `hybridSchemeRHS ... ≠ 0`.
  - `erratum_proposition2_mixed_branch_counterexample` (via `conservativeFlux_one_strict_lt_of_super_sub`): proves that under constant arterial parameters ($\mathcal{K} = 2, A_0 = 1, p_{\rm ext} = 0, Q = 1, E = 65/32$), placing the supercritical root at the left endpoint and the subcritical root $A = 4$ at the right endpoint gives `0 < discreteMomentSourceRHS ... 1` and `discreteMomentSourceRHS ... ≠ 0`.
- **Formalized repair** (`LocalSteadyState.lean`, `WellBalancedScheme.lean`): parameterizing `solveEquilibriumArea`, `localRefState`, and `hybridSchemeRHS` by `branch : FlowBranch`:
  - **Proposition 3.1**: proved with regime-matched branches in `proposition1_wellBalanced_subcritical` ($S_h \le 1$) and `proposition1_wellBalanced_supercritical` ($Q = 0$ or $S_h \ge 1$), and unconditionally for any `branch` at blood-at-rest (`proposition1_wellBalanced_bloodAtRest`), together with exact discrete time-step preservation (`hybridForwardEulerStep_eq_self_of_rhs_zero`, `hybridSSPRK3Step_iterate_eq_self_of_rhs_zero`).
  - **Proposition 3.2**: proved for any fixed node-independent `branch : FlowBranch` in `proposition2_momentRHS_zero_eq_flux_diff`, `proposition2_forwardEuler_eq_conservativeUpdate`, `proposition2_forwardEuler_sum_conserved`, and `proposition2_ssprk3_exact_conservation`.

## Source & Attribution

- **Title**: *An Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a One-dimensional Blood Flow Model*
- **Author(s)**: Yongle Liu, Wasilij Barsukow
- **Copyright**: Copyright © 2024 Yongle Liu, Wasilij Barsukow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18124 (`arXiv:2404.18124v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All declarations live in `namespace Papers.arxiv_2404_18124` and all theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized megatheorems, and zero open-conjecture hypotheses.

- **Formalized mathematical core (Sections 1–3)**: constitutive tube laws (arterial, venous, and critical $n = -1$), flux/source potentials, smooth PDE equivalences (nonconservative $\leftrightarrow$ conservative balance law $\leftrightarrow$ primitive equilibrium formulation), flux Jacobian diagonalization and hyperbolicity, steady-state characterizations, arbitrary-order ($r \ge 2$) moment finite element unisolvence and Gauss–Lobatto–Legendre (GLL) exactness, explicit $r = 2, 3, 4$ shape functions and biased interface derivative stencils with $O(\Delta x^r)$ consistency, equilibrium-residual ($\digamma$) solvability and Algorithm 1 reference search, the coupled semi-discrete hybrid scheme (Algorithm 2), forward Euler and 3-stage SSP-RK3 time integration, Proposition 3.1 (well-balancedness), Proposition 3.2 (exact conservation for constant vessel parameters), hyperbolicity breakdown at $A \le 0$, first-order Local Lax–Friedrichs (LLF) positivity and SSP-RK3 invariance, and the `5th → 4th → 3rd → 1st` MOOD cascade.
- **Section 4 analytical witnesses vs. empirical plots**: PDE simulation plots, wave profiles, and CPU timing tables in Section 4 (Examples 1–9) are numerical experiments rather than mathematical theorems. The discrete $L^1$ and $L^\infty$ error norms, zero-error preservation across SSP-RK3 iterations, loaded arterial blood-at-rest profile (Example 2), arterial inlet Shapiro-number verification for $S_{\rm in} \in \{0.5, 0.1, 0.01\}$ (Example 4), smooth non-constant arterial and venous moving-blood steady-state witnesses with spatially varying $(\mathcal{K}, A_0, p_{\rm ext})$ (motivated by Examples 8 and 9, alongside `interfacePointRHS_eq_zero_of_steadyState` covering discontinuous inter-cell jumps), and 4-periodic exact conservation witness are formally proved.
- **Compiled-source statement notes**: four minor discrepancies in the compiled LaTeX source (`Liu_Barsukow_blood_flow.tex`) are documented with Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- **`Papers/arxiv_2404_18124.lean`**: Root aggregator exporting all seven paper modules.
- **`Papers/arxiv_2404_18124/BloodFlowPDE.lean`**: Tube laws (`TubeLaw`, `arteryTubeLaw`, `veinTubeLaw`, `criticalExponentTubeLaw`), transmural pressure and antiderivative/flux potentials (including logarithmic repair `transmuralAntiderivLog` / `transmuralFluxPotentialLog` at $n = -1$), conservative/primitive/equilibrium variables (`conservativeFlux`, `sourceTerm`, `equilibriumVars`, `consToPrim`, `primToCons`), Shapiro number and flow-regime predicates (`IsSubcritical`, `IsCritical`, `IsSupercritical`), conservative Jacobian diagonalization (`fluxJacobian_eq_conj_diag`), steady-state equivalences (`steadyState_iff_const_on_Ioo`, `bloodAtRest_iff_const_pressure_on_Ioo`), and smooth PDE equivalences (`pde_nonconservative_iff_balanceLaw`, `pde_balanceLaw_iff_primitive`, `pde_nonconservative_iff_primitive`).
- **`Papers/arxiv_2404_18124/MomentSpace.lean`**: Arbitrary-order finite element triple (`momentDof`, `cellMoment`, `feDof`, `IsDualShapeBasis`), integration by parts (`integral_deriv_mul_shift_eq`, `cellMoment_deriv_eq`), monomial basis and parity normalizations (`monomialBasis`, `momentNormConst`), arbitrary-order unisolvence (`eq_zero_of_refFeDof_eq_zero`), existence/uniqueness of dual shape bases (`refShapeBasis`, `physShapeBasis`), physical reconstruction and GLL equivalence (`cellMomentReconstruct`, `gllCellMoment`, `cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct`), and explicit $r = 2, 3, 4$ shape bases (`refShapeBasis_two_eq`, `refShapeBasis_three_eq`, `refShapeBasis_four_eq`).
- **`Papers/arxiv_2404_18124/LocalSteadyState.lean`**: Equilibrium residual `digamma`, derivative `digammaDeriv`, monotone auxiliary function `criticalPoly` (`strictMonoOn_criticalPoly`), critical area `criticalArea`, zero- and nonzero-discharge root existence/uniqueness (`existsUnique_subcritical_root`, `existsUnique_supercritical_root`, `existsUnique_root_of_Q_zero_n_neg`, `existsUnique_root_iff_of_Q_zero_n_zero`), $A \to 0^+$ limit analyses (`artery_digammaDeriv_tendsto_atTop_at_zero`, `vein_digammaDeriv_tendsto_atTop_at_zero`, `artery_digamma_boundary_no_pos_root`), greedy reference-index search Algorithm 1 (`findRefIndex`), and branch-resolved steady-state solver (`FlowBranch`, `solveEquilibriumArea`, `localRefState`).
- **`Papers/arxiv_2404_18124/PointValueUpdate.lean`**: Equilibrium GLL interpolant `equilInterpolant` (plus explicit $r = 2, 3, 4$ Lagrange bases), primitive Jacobian diagonalization (`primJacobian_eq_conj_diag`), general vs. simplified arterial eigenvalues (`artery_eigenvalueMinus_eq`, `vein_waveSpeed_not_arterial_powerLaw`), upwind splitting (`jacobianSignPlus`, `jacobianSignMinus`), biased interface stencils (`leftBiasedEquilDiff`, `rightBiasedEquilDiff`), semi-discrete point-value update `pointValueRHS`, constant-equilibrium vanishing (`pointValueRHS_const`), polynomial exactness (`pointValueRHS_eval_poly`), and $O(\Delta x^r)$ consistency (`abs_pointValueRHS_add_deriv_le`).
- **`Papers/arxiv_2404_18124/WellBalancedScheme.lean`**: Continuous and discrete flux-gradient moment source reformulation (`continuous_moment_source_reformulation`, `discreteMomentSourceRHS`), coupled semi-discrete hybrid scheme Algorithm 2 (`momentRHS`, `interfacePointRHS`, `hybridSchemeRHS`), forward Euler and SSP-RK3 steppers (`hybridForwardEulerStep`, `hybridSSPRK3Step`), Proposition 3.1 (`proposition1_wellBalanced_subcritical`, `proposition1_wellBalanced_supercritical`, `proposition1_wellBalanced_bloodAtRest`, `hybridSSPRK3Step_iterate_eq_self_of_rhs_zero`), and Proposition 3.2 (`proposition2_momentRHS_zero_eq_flux_diff`, `proposition2_forwardEuler_eq_conservativeUpdate`, `proposition2_forwardEuler_sum_conserved`, `proposition2_ssprk3_exact_conservation`).
- **`Papers/arxiv_2404_18124/PositivityAndMOOD.lean`**: Hyperbolicity breakdown for linear tube law (`linearTubeLaw`) at $A < 0$ and $A = 0$, first-order LLF blood-flow update (`llfBloodStep`) with convex-combination positivity (`llfBloodStep_area_pos_of_localViscosity`, `llfBloodStep_area_pos_of_cfl`) and exact conservation (`llfBloodStep_exact_conservation`), SSP-RK3 positive-area invariance (`ssprk3_preserves_posAreaGridSet`, `llfBloodSSPRK3_area_pos`), and MOOD cascade (`MoodOrder`, `moodCascadeSelect`, `moodBloodCellPosSelect_area_pos`, `moodBloodCellPosSelect_preserves_steadyState`).
- **`Papers/arxiv_2404_18124/ExamplesAndErrata.lean`**: Discrete $L^1$/$L^\infty$ error norms (`discreteL1Error`, `discreteLInfError`), Section 4 steady-state and conservation witnesses (`example2_loaded_wellBalanced_witness`, `example4Inlet_isSubcritical_paper_cases`, `example8_subcritical_wellBalanced_witness`, `example9_venous_subcritical_wellBalanced_witness`, `proposition2_periodic_conservation_witness`), and formalization notes counterexamples (`erratum_rmk_iota_exponent_counterexample`, `erratum_proposition1_branch_mismatch_counterexample`, `erratum_proposition2_mixed_branch_counterexample`).

### Shared Numerical-Analysis Carrier Dependencies

- `PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs` (cell geometry, conservative updates, LLF fluxes, CFL predicate, telescoping sums)
- `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto` (GLL nodes and quadrature weights)
- `PaperLib.NumericalAnalysis.ActiveFlux.GaussLobattoInterp` (symmetric cell GLL nodes/weights/Lagrange basis/quadrature, biased interface derivative stencils, explicit $r = 2, 3, 4$ formulas, and $O(\Delta x^r)$ consistency)
- `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta` (forward Euler and Shu–Osher SSP-RK3 tableaux/stages)
- `PaperLib.NumericalAnalysis.FiniteDifference.GridFlux` (SSP-RK3 convex invariance)

## Source Correspondence

| Source Location (`Liu_Barsukow_blood_flow.tex`) | Formalized Declarations (`Papers.arxiv_2404_18124`) |
|:--- |:--- |
| Sec. 1, Eqs. (1.1)–(1.6) | `TubeLaw`, `arteryTubeLaw`, `veinTubeLaw`, `pde_nonconservative_iff_balanceLaw`, `pde_nonconservative_iff_primitive` |
| Sec. 1, Eq. (1.4) (L86–89) | `TubeLaw.transmuralAntideriv`, `TubeLaw.transmuralFluxPotential`, `transmuralAntiderivLog`, `transmuralFluxPotentialLog` (see `## Formalization Notes`) |
| Sec. 2.1, Eqs. (2.1)–(2.5) | `conservativeFlux`, `sourceTerm`, `equilibriumVars`, `shapiroNumber`, `fluxJacobian_eq_conj_diag` |
| Sec. 2.2, Defs. 2.1–2.2, Eqs. (2.6)–(2.16) | `cellMoment_deriv_eq`, `eq_zero_of_refFeDof_eq_zero`, `refShapeBasis`, `refShapeBasis_two_eq`/`three_eq`/`four_eq` |
| Sec. 3.1, Eqs. (3.1)–(3.3) | `steadyState_iff_const_on_Ioo`, `steadyState_const_on_Icc`, `bloodAtRest_iff_const_pressure_on_Ioo` |
| Sec. 3.2, Eqs. (3.4)–(3.10) | `cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct`, `equilInterpolant`, `equilInterpolantRef` |
| Sec. 3.3, Eqs. (3.19)–(3.22), Alg. 1, Rmk. 3.1 | `digamma`, `criticalPoly`, `existsUnique_subcritical_root`, `existsUnique_supercritical_root`, `findRefIndex`, `solveEquilibriumArea`, `localRefState` (see `## Formalization Notes`) |
| Sec. 3.4, Eqs. (3.23)–(3.29) | `primJacobian_eq_conj_diag`, `jacobianSignPlus`/`Minus`, `leftBiasedEquilDiff`/`rightBiasedEquilDiff`, `pointValueRHS`, `abs_pointValueRHS_add_deriv_le` |
| Sec. 3.3 & 3.5, Eq. (3.17), Alg. 2, Prop. 3.1 (Eq. (3.30)) | `continuous_moment_source_reformulation`, `hybridSchemeRHS`, `proposition1_wellBalanced_subcritical`, `proposition1_wellBalanced_supercritical`, `proposition1_wellBalanced_bloodAtRest` |
| Sec. 3.5, Prop. 3.2 (Eq. (3.31)) | `proposition2_momentRHS_zero_eq_flux_diff`, `proposition2_forwardEuler_sum_conserved`, `proposition2_ssprk3_exact_conservation` |
| Sec. 3.5, Rmk. 3.2 (Nonlinear stability / MOOD) | `linearTubeLaw_waveSpeedSq_neg`, `llfBloodStep_area_pos_of_cfl`, `llfBloodSSPRK3_area_pos`, `moodBloodCellPosSelect_area_pos` |
| Sec. 4, Exs. 2, 4, 8, 9 & error norms | `discreteL1Error`, `discreteLInfError`, `example2_loaded_wellBalanced_witness`, `example4Inlet_isSubcritical_paper_cases`, `example8_subcritical_wellBalanced_witness`, `example9_venous_subcritical_wellBalanced_witness` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_18124
lake exe axioms --module Papers.arxiv_2404_18124
```
