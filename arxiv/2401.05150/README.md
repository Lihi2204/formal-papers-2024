# Piston Driven Shock Waves in Non-Homogeneous Planar Media (`arXiv:2401.05150v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory of strong shock waves driven by a time-dependent power-law pressure piston $p(0, t) = p_0 t^\tau$ into a planar polytropic ideal gas with initial power-law density $\rho(x, 0) = \rho_0 x^{-\omega}$.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source (`manuscript_tex.tex`, `arXiv:2401.05150v1`) during Lean 4 formalization, together with their exact algebraic repairs and compiling counterexamples.

### 1. Sonic-Locus Power-Law Exponent (Section 5, final paragraph)

- **Source location**: `manuscript_tex.tex` (`arXiv:2401.05150v1`), Section 5, final paragraph (inline formula).
- **Note**: Along the sonic determinant locus $\Delta(V, P) = 0$, substituting $P(\xi) = \frac{a^2 \xi^2 V(\xi)}{1 + r}$ and $V(\xi) = B \xi^l$ into the similarity energy balance equation (Eq. 21) is stated in the paper to yield
  $$l_{\mathrm{paper}} = \frac{1}{r}\left(2 + \frac{\tau}{a}\right) + \left(1 + \frac{1}{r}\right)\frac{\omega}{1 - \omega}.$$
  Expanding Eq. (21) with $P(\xi) = \frac{a^2 \xi^2 V(\xi)}{1 + r}$ and $V(\xi) = B \xi^l$ actually produces a common factor $\frac{a^3 \xi^2 V^2}{r(1+r)} \left[\frac{\tau}{a} - 2 + (r+1)\frac{\omega}{1-\omega} - (r+2)l\right] = 0$, so the unique power-law exponent satisfying Eq. (21) along the sonic locus is
  $$l = \frac{1}{r + 2}\left(\frac{\tau}{a} - 2 + (r + 1)\frac{\omega}{1 - \omega}\right).$$
- **Formalization & Counterexample**:
  - Corrected exponent and exact equivalence: `sonicPowerExp` and `sonicPowerExp_satisfies_energySimODE_iff` in [`Papers/arxiv_2401_05150/SimilarityAsymptotics.lean`](Papers/arxiv_2401_05150/SimilarityAsymptotics.lean).
  - Compiling counterexample at the admissible parameter point $r = 1, \omega = 0, \tau = 0, B = 1, \xi = 1$ (where $l_{\mathrm{paper}} = 2$ whereas $l = -2/3$): `paperSonicPowerExp_erratum_counterexample` in [`Papers/arxiv_2401_05150/SimilarityAsymptotics.lean`](Papers/arxiv_2401_05150/SimilarityAsymptotics.lean).

### 2. Constant Shock Velocity Condition (Section 6, text following Eq. 62)

- **Source location**: `manuscript_tex.tex` (`arXiv:2401.05150v1`), Section 6, text following Eq. (62) (contrast Fig. 8 caption).
- **Note**: The text following Eq. (62) states that *"The line $\frac{2+\tau}{2-\omega} = 0$ represents a family of solutions with a constant shock velocity"*, whereas the caption of Figure 8 correctly states that *"The line $\frac{2+\tau}{2-\omega} = 1$ represents solutions with a constant shock speed"*. Since $x_s(t) \propto t^{\frac{2+\tau}{2-\omega}}$, the shock velocity scales as $\dot{x}_s(t) \propto \frac{2+\tau}{2-\omega} t^{\frac{\tau+\omega}{2-\omega}}$, which is constant and nonzero when $\frac{2+\tau}{2-\omega} = 1$ ($\tau + \omega = 0$), whereas $\frac{2+\tau}{2-\omega} = 0$ corresponds to $\tau = -2$ (the boundary of the forward-shock regime $\tau > -2$, where $\dot{m} = 0$).
- **Formalization & Counterexample**:
  - Exact speed-regime equivalences: `posTimeExp_eq_one_iff`, `posTimeExp_gt_one_iff`, and `posTimeExp_lt_one_iff` in [`Papers/arxiv_2401_05150/RealSpaceSolution.lean`](Papers/arxiv_2401_05150/RealSpaceSolution.lean).
  - Compiling counterexample at the admissible uniform constant-pressure state $r = 1, \omega = 0, \tau = 0, v_0 = 1, p_0 = 1$ (where the shock propagates at constant positive velocity $\sqrt{3/2}$ and $\frac{2+\tau}{2-\omega} = 1 \ne 0$): `posTimeExp_erratum_counterexample` in [`Papers/arxiv_2401_05150/RealSpaceSolution.lean`](Papers/arxiv_2401_05150/RealSpaceSolution.lean).

### 3. Division by $3\tau - \tau\omega + 2$ in Closed-Form Total Energy Integrals (Section 7, Eqs. 70–71)

- **Source location**: `manuscript_tex.tex` (`arXiv:2401.05150v1`), Section 7, Eqs. (70)–(71).
- **Note**: Equations (70) and (71) divide by $3\tau - \tau\omega + 2$ without excluding the constant-energy curve $3\tau - \tau\omega + 2 = 0$, i.e., $\tau = -\frac{2}{3-\omega}$. For every $\omega < 1$, this curve lies strictly inside the admissible parameter domain $\tau > -2$ (for instance, $\tau = -2/3 > -2$ when $\omega = 0$). Along $3\tau - \tau\omega + 2 = 0$, the denominator in Eqs. (70)–(71) vanishes, and the un-divided total-energy conservation identity $\frac{3\tau - \tau\omega + 2}{2 - \omega} \int_0^{\xi_s} \left(\frac{PV}{r} + \frac{1}{2}U^2\right)\,d\xi = U(0)$ implies $U(0) = 0$.
- **Formalization & Counterexample**:
  - Un-divided energy conservation identities (valid for all $\omega < 1$): `integral_dimlessEnergy_mul_denom` and `integral_dimlessTotalEnergy_mul_denom` in [`Papers/arxiv_2401_05150/SystemEnergy.lean`](Papers/arxiv_2401_05150/SystemEnergy.lean).
  - Side-condition-guarded closed-form integrals ($3\tau - \tau\omega + 2 \ne 0$): `integral_dimlessEnergy_eq_closedForm`, `integral_dimlessTotalEnergy_eq_closedForm`, and `totalEnergy_eq_closedForm` in [`Papers/arxiv_2401_05150/SystemEnergy.lean`](Papers/arxiv_2401_05150/SystemEnergy.lean).
  - Compiling counterexample at $r = 1, \omega = 0, \tau = -2/3, v_0 = 1, p_0 = 1$: `energyDenom_vanishes_counterexample` in [`Papers/arxiv_2401_05150/SystemEnergy.lean`](Papers/arxiv_2401_05150/SystemEnergy.lean).

### 4. Shock Position Temporal Exponent in Test Case 3 (Section 8, item 3)

- **Source location**: `manuscript_tex.tex` (`arXiv:2401.05150v1`), Section 8, item 3.
- **Note**: For the third simulation test case $\tau = 0.5, \omega = 0.5$, Section 8, item 3 prints the shock position scaling as $x_s(t) \propto t^{5/2}$. Substituting $\tau = 0.5$ and $\omega = 0.5$ into Eq. (62) gives
  $$\frac{2 + \tau}{2 - \omega} = \frac{2 + 0.5}{2 - 0.5} = \frac{2.5}{1.5} = \frac{5}{3} \ne \frac{5}{2}.$$
  (In addition, Section 8, item 1 cites Figures 17–18 for the $\tau = \omega = 0$ profiles, whereas those profiles are plotted in Figures 15–16.)
- **Formalization & Counterexample**:
  - Verified exact exponent $\frac{5}{3} \ne \frac{5}{2}$: `testCase3_posTimeExp_erratum` in [`Papers/arxiv_2401_05150/RealSpaceSolution.lean`](Papers/arxiv_2401_05150/RealSpaceSolution.lean).

## Source & Attribution

- **Title**: *Piston driven shock waves in non-homogeneous planar media*
- **Author(s)**: Menahem Krief
- **Copyright**: Copyright © 2024 Menahem Krief (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05150 (`arXiv:2401.05150v1`); DOI: https://doi.org/10.1063/5.0145896; Physics of Fluids 35, 046102 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalizations are verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized analytical content (Sections 2–8 of `manuscript_tex.tex`)**:
  - Governing planar Lagrangian conservation laws for mass, momentum, internal energy, and conservative total energy under a polytropic ideal gas equation of state $\gamma = r + 1$, $pv = re$.
  - Initial power-law density and specific volume profiles, finite-mass constraint $\omega < 1$, and exact Eulerian–Lagrangian coordinate transformation $m(x, 0) \leftrightarrow x(m, 0)$.
  - Self-similar ansatz, exact PDE-to-ODE reduction, and Cramer's rule conversion to the explicit canonical ODE system $\boldsymbol{y}' = \boldsymbol{f}(\boldsymbol{y})$.
  - General and strong-shock Rankine–Hugoniot jump conditions, shocked mass trajectory $m_s(t)$, shock mass flux $\dot{m}(t)$, forward-propagation criterion $\tau > -2$, and closed-form post-shock similarity values $(V_s, U_s, P_s)$.
  - Shooting condition $F(\xi_s) = P_{\xi_s}(0) - 1 = 0$, near-piston asymptotic specific-volume exponent $q(\omega, \tau)$ and density divergence/vanishing regimes, exact closed-form constant solution for $\tau = \omega = 0$, and sonic-locus ($\Delta = 0$) analysis.
  - Real-space Lagrangian-to-Eulerian trajectory $x(m, t)$, closed-form evaluation of $\int_0^\xi V(\xi')\,d\xi'$, piston trajectory $x_p(t)$, continuity across the shock trajectory $x_s(t)$, and shock velocity/acceleration exponent classification $\frac{2+\tau}{2-\omega}$.
  - Self-similar scaling of total internal energy $E_{\mathrm{in}}(t)$, kinetic energy $E_k(t)$, and time-independent ratio $E_k / E_{\mathrm{in}}$, conservative total-energy similarity ODE, exact analytical integration of total energy in terms of $U(0)$, and kinetic/internal energy equipartition for $\tau = \omega = 0$.
- **Out of analytical theorem scope**: Numerical Runge–Kutta shooting integrations and staggered-mesh artificial-viscosity finite-difference simulations (Figures 2–22 and the empirical mesh-convergence plots in Section 8) are computational experiments rather than analytical theorems; the analytical test-case scaling exponents and energy ratios cited in Section 8 are formalized.
- **Discrepancies documented in `## Formalization Notes`**: Four minor algebraic/typographical discrepancies in `arXiv:2401.05150v1` (Sections 5, 6, 7, and 8) are amended in the theorem statements and accompanied by compiling counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2401_05150.lean`](Papers/arxiv_2401_05150/): Root umbrella re-exporting all six formalization modules.
- [`Papers/arxiv_2401_05150/ProblemSetup.lean`](Papers/arxiv_2401_05150/ProblemSetup.lean): Governing PDEs, equation of state, boundary/initial conditions, and Eulerian–Lagrangian coordinate map (Section 2 & Section 4, Eq. 22).
- [`Papers/arxiv_2401_05150/SelfSimilarODE.lean`](Papers/arxiv_2401_05150/SelfSimilarODE.lean): Self-similar variables, PDE-to-ODE reduction, and Cramer canonical ODE system (Section 3 & Section 5, Eqs. 42–49).
- [`Papers/arxiv_2401_05150/JumpConditions.lean`](Papers/arxiv_2401_05150/JumpConditions.lean): Rankine–Hugoniot jump relations, shocked mass/flux, $\tau > -2$ criterion, and closed-form shock state (Section 4, Eqs. 23–41).
- [`Papers/arxiv_2401_05150/SimilarityAsymptotics.lean`](Papers/arxiv_2401_05150/SimilarityAsymptotics.lean): Shooting condition, near-piston asymptotics $q(\omega, \tau)$, $\tau = \omega = 0$ exact solution, and sonic-locus analysis (Section 5, Eqs. 50–56 and sonic-locus analysis).
- [`Papers/arxiv_2401_05150/RealSpaceSolution.lean`](Papers/arxiv_2401_05150/RealSpaceSolution.lean): Real-space trajectory $x(m, t)$, analytical volume integral, piston trajectory $x_p(t)$, shock trajectory $x_s(t)$, and shock speed/acceleration exponents (Section 6, Eqs. 57–62 & Section 8).
- [`Papers/arxiv_2401_05150/SystemEnergy.lean`](Papers/arxiv_2401_05150/SystemEnergy.lean): Internal, kinetic, and total energy scaling, conservative total-energy similarity ODE, analytical total-energy integral, and $\tau = \omega = 0$ equipartition (Section 7, Eqs. 63–71 & Section 8).
