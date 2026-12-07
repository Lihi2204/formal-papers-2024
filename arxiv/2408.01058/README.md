# Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Shantanu Singh and Nikolaos Bekiaris-Liberis, *Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow* (`arXiv:2408.01058v1`, `BloodFlow_Lyapunov_Numerical_Analysis.tex`). Every discrepancy is accompanied by a compiling Lean counterexample on a genuine domain object and a proved amended theorem under standard Lean axioms.

---

### 1. Section II, eq. (13): $\beta^2$ Typeset in the Exponent of $4$ Instead of the Denominator

- **Source location**: `BloodFlow_Lyapunov_Numerical_Analysis.tex` (`arXiv:2408.01058v1`), Section II, eq. (13).
- **Compiled statement**: Substituting the inverse Riemann transformations $A = \frac{\rho^2 A_0^2}{4^5 \beta^2}(u - v)^4$ and $V = \frac{u + v}{2}$ from eq. (9) into the physical inlet flow boundary condition $A(0, t) V(0, t) = Q_{\mathrm{in}}(t)$ of eq. (4) gives
  $$\frac{\rho^2 A_0^2}{4^{\frac{11}{2}}\beta^2}\bigl(u(0, t) + v(0, t)\bigr)\bigl(u(0, t) - v(0, t)\bigr)^4 = Q_{\mathrm{in}}(t),$$
  with $4^{\frac{11}{2}}\beta^2 = 2048\beta^2$, whereas eq. (13) places $\beta^2$ inside the exponent of $4$:
  $$\frac{\rho^2 A_0^2}{4^{\frac{11}{2}\beta^2}}\bigl(u(0, t) + v(0, t)\bigr)\bigl(u(0, t) - v(0, t)\bigr)^4 = Q_{\mathrm{in}}(t).$$
- **Lean counterexample**: `Papers.arxiv_2408_01058.ArteryParams.compiledInletFlowRiemann_ne_mul_abdominalAorta` (`Papers/arxiv_2408_01058/Model.lean`) shows that on every subcritical state $(A, V) \in \Omega$ of the clinical abdominal aorta (`abdominalAortaParams`, where $\beta > 1$), the compiled eq. (13) expression disagrees with $A V$.
- **Amended formalization**: `Papers.arxiv_2408_01058.ArteryParams.inletFlowRiemann` and `ArteryParams.inletFlowBC_iff_riemann` (`Papers/arxiv_2408_01058/Model.lean`) prove exact equivalence between `InletFlowBC` and $\frac{\rho^2 A_0^2}{4^{11/2}\beta^2}(u(0, t) + v(0, t))(u(0, t) - v(0, t))^4 = Q_{\mathrm{in}}(t)$.

---

### 2. Section II, eq. (15) vs. eq. (5): Stenosis Loss Coefficient and Missing Overall Factor $32$

- **Source location**: `BloodFlow_Lyapunov_Numerical_Analysis.tex` (`arXiv:2408.01058v1`), Section II, eqs. (14)–(16), compared against Section II, eq. (5).
- **Compiled statement**: Under the inverse Riemann transformation $A = \left(\frac{u - v}{8\sqrt{\beta / (2\rho A_0)}}\right)^4$ and $V = \frac{u + v}{2}$ of eq. (9), multiplying the physical stenosis pressure-drop residual
  $$R_{\mathrm{phys}}(A, V) = P(A) - R_T A V - \frac{K_s \rho}{2} V^2 \left(\frac{A}{A_s} - 1\right)^2$$
  by $32$ yields
  $$G(u, v) = \rho (u - v)^2 - \frac{32\beta}{\sqrt{A_0}} - d_1 (u - v)^4 (u + v) - 4 K_s \rho (u + v)^2 \bigl(d_2 (u - v)^4 - 1\bigr)^2 = 32\,R_{\mathrm{phys}}(A, V),$$
  whereas eq. (15) equates $G(u, v)$ directly to the unscaled residual without the factor of $32$ on the left-hand side, and eq. (5) writes the dynamic-pressure loss coefficient as $K_s / \rho$ instead of $K_s \rho / 2$.
- **Lean counterexample**: `Papers.arxiv_2408_01058.ArteryParams.stenosisBoundaryG_riemann_ne_32_mul_stenosisDropResidual` (`Papers/arxiv_2408_01058/Model.lean`) proves that for every `ArteryParams` with $\rho \ne \sqrt{2}$ (in particular `abdominalAortaParams`, where $\rho = 1060$) and every state with $A \ge 0$, $A \ne A_{\mathrm{s}}$, and $V \ne 0$, $G(u(A, V), v(A, V))$ differs from $32\,R_{\mathrm{sten}}(A, V)$ (and `stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann` shows $G(u, v) = 32\,R_{\mathrm{phys}}(A, V)$).
- **Amended formalization**: `Papers.arxiv_2408_01058.ArteryParams.PhysicalStenosisOutletBC`, `ArteryParams.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann`, `ArteryParams.physicalStenosisOutletBC_iff_stenosisBoundaryG`, and `ArteryParams.stenosisOutletRiemannBC_iff_invRiemann` (`Papers/arxiv_2408_01058/Model.lean`) define the physical-form outlet BC predicate, establish the exact identity $G(u, v) = 32\,R_{\mathrm{phys}}(A(u, v), V(u, v))$, and prove the equivalence $R_{\mathrm{phys}}(A, V) = 0 \iff G(u, v) = 0$.

---

### 3. Section IV-A, eq. (29): Missing Square on $\|z\|_{L^2}$ in the Quadratic Lyapunov Bounds

- **Source location**: `BloodFlow_Lyapunov_Numerical_Analysis.tex` (`arXiv:2408.01058v1`), Section IV-A, eq. (29), and Proposition IV.1.
- **Compiled statement**: For the quadratic Lyapunov functional
  $$\mathcal{V}(z) = \int_0^L z(x)^\top \mathcal{P}(x) z(x)\,\mathrm{d}x,$$
  eq. (29) writes
  $$m \|z\|_{L^2} \le \mathcal{V}(z) \le M \|z\|_{L^2}$$
  without squaring the spatial $L^2$ norm $\|z\|_{L^2} = \left(\int_0^L \|z(x)\|_2^2\,\mathrm{d}x\right)^{1/2}$. Because $\mathcal{V}(c z) = c^2 \mathcal{V}(z)$ is homogeneous of degree $2$ while $\|c z\|_{L^2} = |c| \|z\|_{L^2}$ is homogeneous of degree $1$, the unsquared inequalities fail for every nonzero state $z$ at sufficiently small or large amplitude $|c|$.
- **Lean counterexamples**:
  - `Papers.arxiv_2408_01058.not_forall_unsquared_lyapunovFunctional_bounds_of_pos` (`Papers/arxiv_2408_01058/QuadraticLyapunov.lean`) disproves the universal unsquared double inequality for all $L > 0$, $p_1, p_2 > 0$, $\mu \in \mathbb{R}$, and $m, M > 0$.
  - `Papers.arxiv_2408_01058.exists_lt_lyapunovMinWeight_mul_spatialL2Norm` and `exists_lyapunovMaxWeight_mul_spatialL2Norm_lt` (`Papers/arxiv_2408_01058/QuadraticLyapunov.lean`) construct explicit smooth nonzero perturbations violating the lower bound at small amplitude and the upper bound at large amplitude for the exact eigenvalues $m, M$ of $\mathcal{P}(x)$.
- **Amended formalization**: `lyapunovMinWeight_mul_spatialL2Norm_sq_le` and `lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq` (`Papers/arxiv_2408_01058/QuadraticLyapunov.lean`) prove the squared equivalence $m \|z\|_{L^2}^2 \le \mathcal{V}(z) \le M \|z\|_{L^2}^2$, which is propagated into `ArteryParams.bloodFlow_linearized_exponential_stability` (`Papers/arxiv_2408_01058/Stability.lean`) to obtain $\mathcal{V}(t) \le e^{-(\delta / M) t} \mathcal{V}(0)$ and $\|e(\cdot, t)\|_{L^2} \le \sqrt{M/m}\,e^{-(\delta / (2 M)) t}\,\|e(\cdot, 0)\|_{L^2}$.

---

### 4. Section IV-B, eq. (38): Unscaled Loewner Bound $R(x, t) \ge \delta \mathcal{P}(x)$

- **Source location**: `BloodFlow_Lyapunov_Numerical_Analysis.tex` (`arXiv:2408.01058v1`), Section IV-B, eq. (38).
- **Compiled statement**: Dividing both sides of $\frac{\delta}{M} \le \frac{\lambda_{\min}(R(x, t))}{M}$ by $M > 0$ yields $\lambda_{\min}(R(x, t)) \ge \delta$, i.e., $R(x, t) \ge \delta I_2$. Since $\mathcal{P}(x) \le M I_2$ on $[0, L]$, this implies the scaled Loewner bound
  $$R(x, t) \ge \frac{\delta}{M}\,\mathcal{P}(x),$$
  and therefore $\dot{\mathcal{V}}(t) \le -\frac{\delta}{M}\,\mathcal{V}(t)$. Equation (38) omits the factor $1/M$ on the right-hand side, asserting $R(x, t) \ge \delta \mathcal{P}(x)$ and decay rate $\delta$, which fails whenever $M = \max_{x \in [0, L]} \lambda_{\max}(\mathcal{P}(x)) > 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2408_01058.exists_not_posSemidef_sub_smul_lyapunovWeightMatrix_of_one_lt` (`Papers/arxiv_2408_01058/QuadraticLyapunov.lean`) proves that for every $L > 0$, $p_1, p_2 > 0$, $\mu \in \mathbb{R}$, and $\delta > 0$ with $M > 1$, the symmetric matrix $R = \delta I_2$ satisfies $\lambda_{\min}(R)/M \ge \delta/M$ yet violates $R \ge \delta \mathcal{P}(x)$ at some $x \in [0, L]$.
  - `Papers.arxiv_2408_01058.exists_abdominalAorta_loewner_unscaled_counterexample` (`Papers/arxiv_2408_01058/Stability.lean`) instantiates this counterexample on the paper's clinical abdominal-aorta parameters ($L = 0.06\,\mathrm{m}$, $p_1 = 1$, $p_2 = 0.98$, $\mu = 1$).
- **Amended formalization**: `posSemidef_sub_div_smul_lyapunovWeightMatrix` (`Papers/arxiv_2408_01058/QuadraticLyapunov.lean`) and `ArteryParams.bloodFlow_linearized_stability_of_symmMinEig2` (`Papers/arxiv_2408_01058/Stability.lean`) establish $R(x, t) \ge \delta I_2$, the scaled bound $R(x, t) \ge (\delta / M)\mathcal{P}(x)$, and exponential $L^2$ stability with rate $\delta / (2 M)$.

## Source & Attribution

- **Title**: *Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow*
- **Author(s)**: Shantanu Singh, Nikolaos Bekiaris-Liberis
- **Copyright**: Copyright © 2024 Shantanu Singh, Nikolaos Bekiaris-Liberis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01058 (`arXiv:2408.01058v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

This directory contains a Lean 4 formalization of `arXiv:2408.01058v1` (`BloodFlow_Lyapunov_Numerical_Analysis.tex`). All declarations reside in `namespace Papers.arxiv_2408_01058` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Analytical sections (Sections II, III equations, and IV)**: Every mathematical definition, coordinate transformation, PDE equivalence, linearization, boundary reflection formula, Lyapunov inequality, Proposition IV.1, and Section IV-B minimum-eigenvalue stability criterion is formalized and proved in Lean. Four mathematical discrepancies identified in the compiled preprint (`eq. (13)`, `eq. (15)`, `eq. (29)`, and `eq. (38)`) are shown not to hold as stated via counterexample on genuine domain objects and proved in amended form (see `## Formalization Notes`).
- **Numerical experiments (Section III discretization & Section IV-B simulation trajectories)**: The conservative finite-volume system (`eq. (17)`), HLL Riemann flux, Van Leer slope limiter, semi-implicit time stepping (Section III lines 281–295), and all six clinical abdominal-aorta parameter sets (`r055`, `r040`, `r030`, `r022`, `r017`, `r015` in Fig. 2) are formalized with discrete mass-conservation and limiter bounds, whereas empirical simulation plots/time-series curves (Figs. 1–7) are numerical experiments rather than mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Model.lean`](Papers/arxiv_2408_01058/Model.lean) | Space-time domain `[0, L] × [0, ∞)` and partials; Section II `(A, V)` PDEs, pressure law, inlet/stenosis BCs, subcritical domain `Ω`, characteristic speeds, Riemann homeomorphism & PDE equivalence; Section III conservative `(A, Q)` PDE & HLL/Van Leer finite-volume scheme |
| [`QuadraticLyapunov.lean`](Papers/arxiv_2408_01058/QuadraticLyapunov.lean) | Weighted quadratic Lyapunov functional `V`, squared `L²` norm equivalence bounds (`m ‖z‖² ≤ V ≤ M ‖z‖²`), interior dissipation matrix `R(x, t)`, and Loewner eigenvalue bounds |
| [`HyperbolicDecay.lean`](Papers/arxiv_2408_01058/HyperbolicDecay.lean) | Boundary flux dissipation, Leibniz differentiation under the integral sign, spatial integration by parts, and Grönwall exponential energy and `L²`-norm decay for `2 × 2` hyperbolic systems |
| [`Linearization.lean`](Papers/arxiv_2408_01058/Linearization.lean) | Section IV linearization of the Riemann PDE and inlet/stenosis boundary conditions around a reference trajectory, reflection coefficients, and the six abdominal-aorta stenosis scenarios (`r055`–`r015`) |
| [`Stability.lean`](Papers/arxiv_2408_01058/Stability.lean) | Section IV-A Proposition IV.1 (repaired), Section IV-B minimum-eigenvalue stability criterion (repaired), clinical abdominal-aorta joint non-vacuity witness, and Loewner counterexample |

## Paper-to-Lean Fidelity Table

| Paper Item | Section / Label | Lean Declaration (`Papers.arxiv_2408_01058`) | Module | Axiom Status | Discrepancy / Repair | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Physical arterial parameters & tube-law pressure $P(A)$ | Sec. II, eqs. (1)–(3) | `ArteryParams`, `wallStiffness`, `stenosisPercent`, `ArteryParams.arterialPressure` | `Model.lean` | Standard Lean axioms | None | Includes `abdominalAortaParams` and `healthyAortaParams` |
| Nonlinear $(A, V)$ blood-flow PDE system | Sec. II, eqs. (1)–(2) | `ArteryParams.IsNonlinearBloodFlowSol` | `Model.lean` | Standard Lean axioms | None | $C^1$ solutions on $[0, L] \times [0, \infty)$ |
| Inlet flow BC & stenosis outlet drop BC | Sec. II, eqs. (4)–(5) | `InletFlowBC`, `ArteryParams.stenosisDropResidual`, `ArteryParams.physicalStenosisDropResidual`, `ArteryParams.StenosisOutletBC`, `ArteryParams.PhysicalStenosisOutletBC` | `Model.lean` | Standard Lean axioms | See Note 2 | Distinguishes compiled eq. (5) ($K_s / \rho$) from physical $K_s \rho / 2$ form |
| Wave speed $c(A)$, subcritical domain $\Omega$, eigenvalues $\lambda_{1,2}$ | Sec. II, eqs. (6)–(7) | `ArteryParams.waveSpeed`, `ArteryParams.subcriticalDomain`, `ArteryParams.charSpeed₁`, `ArteryParams.charSpeed₂`, `ArteryParams.charSpeed₂_lt_zero_and_zero_lt_charSpeed₁`, `ArteryParams.hasEigenvalue_bloodFlowFluxMatrix_iff` | `Model.lean` | Standard Lean axioms | None | Proves $\Omega$ is nonempty, open, connected, and $\lambda_2 < 0 < \lambda_1$ on $\Omega$ |
| Riemann invariants $(u, v)$, inverse map, and homeomorphism | Sec. II, eqs. (8)–(9) | `ArteryParams.riemannU`, `ArteryParams.riemannV`, `ArteryParams.invRiemannA`, `invRiemannV`, `riemannSubcriticalDomain`, `ArteryParams.subcriticalRiemannEquiv`, `ArteryParams.subcriticalRiemannHomeomorph` | `Model.lean` | Standard Lean axioms | None | Exact bijection and homeomorphism $\Omega \simeq \Omega_{\mathrm{R}}$ |
| Quasilinear Riemann PDE equivalence $(A, V) \leftrightarrow (u, v)$ | Sec. II, eqs. (10)–(12) | `ArteryParams.IsQuasilinearRiemannSol`, `ArteryParams.isNonlinearBloodFlowSol_iff_isQuasilinearRiemannSol` | `Model.lean` | Standard Lean axioms | None | Proved via chain rule and inverse Riemann map |
| Transformed inlet Riemann boundary condition | Sec. II, eq. (13) | `ArteryParams.inletFlowRiemann`, `ArteryParams.InletFlowRiemannBC`, `ArteryParams.inletFlowBC_iff_riemann`, `ArteryParams.inletFlowRiemannBC_iff_invRiemann`, `ArteryParams.compiledInletFlowRiemann_ne_mul_abdominalAorta` | `Model.lean` | Standard Lean axioms | **Note 1**: denominator $4^{\frac{11}{2}\beta^2}$ vs. $4^{\frac{11}{2}}\beta^2 = 2048\beta^2$ | Counterexample + exact equivalence proved |
| Transformed stenosis outlet functional $G(u, v) = 0$ | Sec. II, eqs. (14)–(16) | `ArteryParams.d₁Coeff`, `ArteryParams.d₂Coeff`, `ArteryParams.stenosisBoundaryG`, `ArteryParams.StenosisOutletRiemannBC`, `ArteryParams.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann`, `ArteryParams.physicalStenosisOutletBC_iff_stenosisBoundaryG`, `ArteryParams.stenosisOutletRiemannBC_iff_invRiemann`, `ArteryParams.stenosisBoundaryG_riemann_ne_32_mul_stenosisDropResidual` | `Model.lean` | Standard Lean axioms | **Note 2**: $K_s/\rho$ vs. $K_s\rho/2$ and missing factor $32$ in eq. (15) | Counterexample + exact $32$-scaled identity proved |
| Conservative $(A, Q)$ PDE equivalence | Sec. III, eq. (17) | `ArteryParams.conservativeFlux`, `ArteryParams.conservativeSource`, `ArteryParams.IsConservativeBloodFlowSol`, `ArteryParams.isNonlinearBloodFlowSol_iff_isConservativeBloodFlowSol` | `Model.lean` | Standard Lean axioms | None | Proved for $C^1$ solutions with $A > 0$ |
| HLL flux, Van Leer limiter, and semi-implicit FV step | Sec. III, lines 281–295 | `ArteryParams.bloodFlowHLLFlux`, `vanLeerLimiter`, `abs_vanLeerLimiter_le_two_mul_min`, `ArteryParams.semiImplicitStep`, `ArteryParams.semiImplicitMeshStep`, `ArteryParams.sum_semiImplicitMeshStep_area` | `Model.lean` | Standard Lean axioms | None | Built on `NumericalAnalysis.FiniteVolume.hllFlux`; proves discrete mass conservation |
| Linearized Riemann error PDE & reaction Jacobian $\Gamma(x, t)$ | Sec. IV, eqs. (18)–(20) | `linearizedCharSpeed₁`, `linearizedCharSpeed₂`, `ArteryParams.linearizedReactionMatrix`, `ArteryParams.IsLinearizedErrorSol` | `Linearization.lean` | Standard Lean axioms | None | Proves Fréchet derivatives of source terms match $\Gamma(x, t)$ |
| Linearized inlet and outlet boundary conditions & reflection coeffs | Sec. IV, eqs. (21)–(24) | `ArteryParams.inletFlowRiemannDerivU`, `ArteryParams.inletFlowRiemannDerivV`, `inletReflectionCoeff`, `LinearizedInletBC`, `ArteryParams.stenosisBoundaryDerivU`, `ArteryParams.stenosisBoundaryDerivV`, `ArteryParams.outletReflectionCoeff`, `ArteryParams.LinearizedOutletBC` | `Linearization.lean` | Standard Lean axioms | None | Exact partial derivatives of inlet and stenosis outlet BCs |
| Weighted quadratic Lyapunov functional $\mathcal{V}(z)$ & $L^2$ bounds | Sec. IV-A, eqs. (28)–(29) | `spatialL2Norm`, `lyapunovWeightMatrix`, `lyapunovMinWeight`, `lyapunovMaxWeight`, `lyapunovFunctional`, `lyapunovMinWeight_mul_spatialL2Norm_sq_le`, `lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq` | `QuadraticLyapunov.lean` | Standard Lean axioms | **Note 3**: missing square on $\|z\|_{L^2}$ in eq. (29) | Three disproofs of unsquared bounds + squared bounds proved |
| Dissipation matrix $R(x, t)$ & general $2 \times 2$ hyperbolic Grönwall decay | Sec. IV-A, eqs. (25)–(37) | `dissipationMatrix`, `left_boundary_flux_nonpos`, `right_boundary_flux_nonneg`, `hasDerivWithinAt_lyapunovFunctional_ibp`, `derivWithin_lyapunovFunctional_le_neg_div_mul`, `lyapunovFunctional_le_exp_mul_init`, `spatialL2Norm_le_sqrt_mul_exp_mul_init`, `exists_nonzero_hyperbolic_lyapunov_decay_witness` | `QuadraticLyapunov.lean`, `HyperbolicDecay.lean` | Standard Lean axioms | None | Leibniz rule, spatial IBP, and Grönwall decay proved |
| **Proposition IV.1**: Exponential $L^2$ stability of linearized blood flow | Sec. IV-A, Prop. IV.1, eqs. (25)–(37) | `ArteryParams.bloodFlowDissipationMatrix`, `ArteryParams.bloodFlow_linearized_exponential_stability`, `ArteryParams.bloodFlow_linearized_exponential_stability_of_subcritical`, `exists_abdominalAorta_reference_and_lyapunov_witness` | `Stability.lean` | Standard Lean axioms | Incorporates Note 3 squared $L^2$ bounds | Includes clinical abdominal-aorta joint satisfiability witness |
| Minimum-eigenvalue stability criterion & stenosis scenarios | Sec. IV-B, eq. (38), Fig. 2 | `symmMinEig2`, `posSemidef_sub_div_smul_lyapunovWeightMatrix`, `ArteryParams.bloodFlow_linearized_stability_of_symmMinEig2`, `exists_abdominalAorta_loewner_unscaled_counterexample`, `r055`–`r015` | `QuadraticLyapunov.lean`, `Linearization.lean`, `Stability.lean` | Standard Lean axioms | **Note 4**: unscaled $R \ge \delta \mathcal{P}$ vs. scaled $R \ge (\delta / M)\mathcal{P}$ | Counterexample on clinical parameters + amended theorem proved |
