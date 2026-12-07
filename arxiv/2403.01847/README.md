# Formalization of `arxiv-2403.01847`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of:

> **Numerical Simulation of Phase Transition with the Hyperbolic Godunov-Peshkov-Romenski Model**
> Pascal Mossier, Steven Jöns, Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz (2024)
> Source: `gpr_paper_23.tex` (`arXiv:2403.01847v1`)

## Formalization Notes

Source audited: `gpr_paper_23.tex` (*Numerical Simulation of Phase
Transition with the Hyperbolic Godunov-Peshkov-Romenski Model*, Pascal Mossier, Steven Jöns,
Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, `arXiv:2403.01847v1`, 2024-03-04).

Each discrepancy below cites the compiled TeX source location in `arXiv:2403.01847v1`, explains the
mathematical inconsistency under the paper's own standing assumptions, identifies the compiling
Lean 4 counterexample witness, and links to the repaired formal statement.

---

### 1. Negative Sign and Missing $\alpha^4$ Exponent in the Bulk Entropy Production Source

- **Source location**: Section 2.1, Eq. (1c) (line 173), and Section 2.2, Eq. (16) (line 292).
- **Printed statement**:
  - Line 173 writes the entropy balance source term as
    $-\frac{\rho}{\theta(\tau) T} \alpha^2 \mathbf{j} \cdot \mathbf{j}$.
  - Line 292 writes
    $$S_{\rho \chi} = -\frac{\rho}{\Theta(\tau) T} \alpha^4 \mathbf{j}\mathbf{j}
      = -S_{\rho j} \frac{\alpha^2 \mathbf{j}}{T},$$
    together with $\mathbf{S}_{\rho j} = -\frac{\alpha^2 \rho \mathbf{j}}{\Theta(\tau)}$
    (Eq. (15), line 287).
- **Note**: Substituting $\mathbf{S}_{\rho j}$ from line 287 into
  $-S_{\rho j} \frac{\alpha^2 \mathbf{j}}{T}$ yields
  $$+\frac{\rho}{\Theta(\tau) T} \alpha^4 \|\mathbf{j}\|^2 \ge 0,$$
  not the negated expression printed on the left. For any $\rho, \theta, T > 0$, $\alpha \ne 0$,
  and $\mathbf{j} \ne 0$, the printed right-hand side is strictly negative (violating the Second
  Law of thermodynamics and breaking the SHTC total energy conservation identity), and line 173
  additionally carries $\alpha^2$ rather than $\alpha^4$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2403_01847/BulkGPR.lean` and
  `BulkSHTC.lean`):
  - Counterexamples: `Papers.arxiv_2403_01847.printedEntropySource_neg`,
    `Papers.arxiv_2403_01847.printedEq3Source_ne_printedSourceEntropy`.
  - Amended definitions & theorems: `Papers.arxiv_2403_01847.gprEntropySource`,
    `Papers.arxiv_2403_01847.gprEntropySource_nonneg`,
    `Papers.arxiv_2403_01847.gprEntropySource_eq_neg_inner_thermalSource`,
    `Papers.arxiv_2403_01847.gpr_energy_conservation_of_shtc_system`.

---

### 2. Linear $\alpha$ Exponent in the Non-Equilibrium Thermal Energy Potential

- **Source location**: Section 2.1, Eq. (6) (line 208; see also prose on
  line 205 referring to internal energy as $u$, and lines 759, 804).
- **Printed statement**: Equation (6) prints
  $$e = \epsilon + \frac{1}{2} \alpha \mathbf{j} \cdot \mathbf{j} + \frac{1}{2} \mathbf{u} \cdot \mathbf{u},$$
  whereas the immediately preceding prose (line 206) states *"the mesoscopic non-equilibrium part
  of the energy $\frac{1}{2}\alpha^2 \mathbf{j}\cdot\mathbf{j}$"*.
- **Note**: Thermodynamic compatibility of the SHTC system with entropy flux
  $\rho \chi \mathbf{u} + \alpha^2 \mathbf{j}$, impulse equation Eq. (1d),
  and heat flux $\mathbf{q} = \alpha^2 T \mathbf{j}$ requires $\partial_{\mathbf{j}} e =
  \alpha^2 \mathbf{j}$, hence $e = \varepsilon + \frac{1}{2} \alpha^2 \|\mathbf{j}\|^2 +
  \frac{1}{2} \|\mathbf{u}\|^2$. Whenever $\alpha \notin \{0, 1\}$ and $\mathbf{j} \ne 0$, the
  printed formula $\frac{1}{2} \alpha \|\mathbf{j}\|^2$ disagrees with the SHTC potential.
- **Lean counterexample & amended statements** (`Papers/arxiv_2403_01847/BulkGPR.lean` and
  `BulkSHTC.lean`):
  - Counterexample: `Papers.arxiv_2403_01847.printedTotalEnergy_ne_gprTotalEnergy`.
  - Amended definition & theorems: `Papers.arxiv_2403_01847.gprTotalEnergy`,
    `Papers.arxiv_2403_01847.fderiv_gprTotalEnergy_j_apply`,
    `Papers.arxiv_2403_01847.shtc_energy_entropy_identity`,
    `Papers.arxiv_2403_01847.gpr_energy_conservation_of_shtc_system`.

---

### 3. Missing Minus Sign in the Stiff-Limit Fourier Recovery Identity

- **Source location**: Section 2.1, Eq. (9) (line 230).
- **Printed statement**:
  $$\mathbf{q} = \alpha^2 T \mathbf{j} = \tau \alpha^2 \frac{T_0}{\rho_0} \nabla T := -\lambda \nabla T.$$
- **Note**: With $\theta(\tau) = \tau \alpha^2 \frac{\rho}{\rho_0}
  \frac{T_0}{T}$ (Eq. (8), line 224) and $\lambda = \alpha^2 \tau \frac{T_0}{\rho_0}$
  (Eq. (10), line 235), the leading-order Chapman–Enskog balance
  $\mathbf{S}_{\rho j} = -\frac{\alpha^2 \rho}{\theta(\tau)} \mathbf{j} = \nabla T$ gives
  $\mathbf{j} = -\frac{\tau T_0}{\rho_0 T} \nabla T$ and hence
  $$\mathbf{q} = \alpha^2 T \mathbf{j} = -\tau \alpha^2 \frac{T_0}{\rho_0} \nabla T = -\lambda \nabla T.$$
  The middle expression on line 230 omits the minus sign and has the opposite sign from
  $-\lambda \nabla T$ whenever $\lambda > 0$ and $\nabla T \ne 0$.
- **Lean counterexample & amended statement** (`Papers/arxiv_2403_01847/BulkGPR.lean`):
  - Counterexample: `Papers.arxiv_2403_01847.printedFourierFlux_ne_fourierHeatFlux`.
  - Amended statement: `Papers.arxiv_2403_01847.gprHeatFlux_stiff_fourier`.

---

### 4. Sign Inversion and Missing $R$ Factor in the Cipolla Onsager Coefficients

- **Source location**: Section 2.2, Eqs. (21)–(23) (lines 331–334).
- **Printed statement**:
  $$L_{mm} = \frac{-k_2}{k_1 k_2 - k_3^2} \rho_v \sqrt{\frac{2 T_l}{R}}, \quad
    L_{me} = L_{em} = \frac{-k_3}{k_1 k_2 - k_3^2} \rho_v T_l \sqrt{2 T_l}, \quad
    L_{ee} = \frac{-k_1}{k_1 k_2 - k_3^2} p_s(T_l) T_l \sqrt{2 T_l}.$$
  *(Also line 326 prints the Onsager reciprocal relation as $L_{me} = L_{me}$ rather than
  $L_{me} = L_{em}$.)*
- **Note**: For all physical condensation coefficients
  $\sigma_c \ge \frac{1}{2}$ (in fact whenever $k_1 k_2 - k_3^2 > 0$, and $k_1, k_2, k_3 > 0$),
  the negative numerators $-k_2, -k_3, -k_1$ make $L_{mm} < 0$ and $L_{ee} < 0$. Consequently,
  for any physical state with $T_l > T_v > 0$ and $X_m = 0$, the printed Onsager coefficients yield
  strictly negative interfacial entropy production $\chi^\Gamma < 0$, violating the Second Law
  $\chi^\Gamma \ge 0$ (Eq. (17)). In addition, $L_{me}$ and $L_{ee}$ omit the specific
  gas constant factor $R$ inside $\sqrt{2 R T_l}$, creating a velocity-scale mismatch of
  $\sqrt{R}$ relative to $L_{mm}$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2403_01847/KineticClosures.lean`):
  - Counterexamples: `Papers.arxiv_2403_01847.printedCipollaLmm_neg`,
    `Papers.arxiv_2403_01847.printedCipollaLee_neg`,
    `Papers.arxiv_2403_01847.printedCipolla_entropy_neg_counterexample`.
  - Amended definitions & theorems: `Papers.arxiv_2403_01847.cipollaLmm`,
    `Papers.arxiv_2403_01847.cipollaLme`, `Papers.arxiv_2403_01847.cipollaLee`,
    `Papers.arxiv_2403_01847.cipollaOnsager_det_pos`,
    `Papers.arxiv_2403_01847.cipollaOnsager_entropy_pos`.

---

### 5. Inverted Free-Volume Ratio in the Nagayama Condensation Coefficient

- **Source location**: Section 2.2, Eq. (27) (line 345).
- **Printed statement**:
  $$\sigma_c = \left(1 - \sqrt[3]{\frac{\nu_l}{\nu_v}}\right)
    \exp\left(-\frac{1}{2}\frac{1}{\sqrt[3]{\nu_l / \nu_v} - 1}\right).$$
- **Note**: For every subcritical liquid–vapor pair $0 < \nu_l < \nu_v$, one
  has $\sqrt[3]{\nu_l / \nu_v} \in (0, 1)$, so the denominator $\sqrt[3]{\nu_l / \nu_v} - 1 < 0$
  makes the exponential argument strictly positive: setting $x = 1 - \sqrt[3]{\nu_l / \nu_v} > 0$,
  $\sigma_c^{\mathrm{print}} = x \exp\bigl(\frac{1}{2x}\bigr) \ge \frac{e}{2} > 1.359 > 1$,
  violating $\sigma_c \in (0, 1)$ (and falling outside the physical condensation-probability range
  for all subcritical states, including n-Dodecane in Section 4.4). Replacing $\nu_l / \nu_v$ inside
  the exponential denominator by $\nu_v / \nu_l$ restores the standard Nagayama–Tsuruta expression
  and guarantees $\sigma_c \in (0, 1)$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2403_01847/KineticClosures.lean`
  and `Benchmarks.lean`):
  - Counterexamples: `Papers.arxiv_2403_01847.half_exp_one_le_printedNagayamaSigmaC`,
    `Papers.arxiv_2403_01847.one_lt_printedNagayamaSigmaC`.
  - Amended definition & theorems: `Papers.arxiv_2403_01847.nagayamaSigmaC`,
    `Papers.arxiv_2403_01847.nagayamaSigmaC_mem_Ioo`,
    `Papers.arxiv_2403_01847.dodecane_nagayama_subcritical`.

---

### 6. Initial Condition of the Modified Relaxation ODE

- **Source location**: Section 3.3, Eq. (34) (line 455) vs. Eq. (35) (line 461).
- **Printed statement**: Line 455 poses the modified ODE
  $$\frac{\partial \mathbf{J}}{\partial t} = \mathbf{P}^* + S(\mathbf{J})
    \quad \text{in } \Omega \times [t^n, t^{n+1}] \quad \text{with} \quad
    \mathbf{J}(\mathbf{x}, t^n) = \mathbf{J}^*,$$
  while line 461 prints the exact solution
  $$\mathbf{J}^{n+1} = (\mathbf{J}^n - \tau_H \mathbf{P}^*)\exp(-\Delta t / \tau_H) +
    \tau_H \mathbf{P}^*.$$
- **Note**: Solving the inhomogeneous linear ODE
  $\mathbf{J}' = \mathbf{P}^* - \tau_H^{-1} \mathbf{J}$ from $\mathbf{J}(t^n) = \mathbf{J}^*$
  produces $(\mathbf{J}^* - \tau_H \mathbf{P}^*)\exp(-\Delta t / \tau_H) + \tau_H \mathbf{P}^*$,
  which differs from line 461's update $\mathbf{J}^{n+1}$ whenever $\mathbf{J}^* \ne \mathbf{J}^n$.
  Line 461 is the exact solution starting from $\mathbf{J}(\mathbf{x}, t^n) = \mathbf{J}^n$
  (matching Chiocchetti et al., 2023).
- **Lean counterexample & amended statements**
  (`Papers/arxiv_2403_01847/SemiAnalyticalRelaxation.lean`):
  - Counterexample: `Papers.arxiv_2403_01847.literalModifiedODE_init_ne_semiAnalyticalStep`.
  - Amended theorems: `Papers.arxiv_2403_01847.hasDerivAt_semiAnalyticalTrajectory`,
    `Papers.arxiv_2403_01847.semiAnalyticalTrajectory_init_eq`,
    `Papers.arxiv_2403_01847.semiAnalyticalTrajectory_eq_semiAnalyticalStep`,
    `Papers.arxiv_2403_01847.tendsto_inv_smul_semiAnalyticalStep_stiff`,
    `Papers.arxiv_2403_01847.tendsto_semiAnalyticalHeatFlux_fourier_stiff`.

---

### 7. Outer Mass Fluxes Instead of $\dot{m}^*$ in the Interface Jump and `HLLP_m` Correction Equations

- **Source location**: Section 3.4, interfacial energy jump (line 714), interfacial thermal impulse
  jump (line 720), and `HLLP_m` liquid heat-flux correction (line 813).
- **Printed statement**: Line 714 writes
  $$\dot{m}_v e_v^* + u_v^* p_v^* + q_v^* = \dot{m}_l e_l^* + u_l^* p_l^* + q_l^* + s^{\#}\Delta p_\sigma,$$
  line 720 writes $\dot{m}_v j_v^* + T_v^* = \dot{m}_l j_l^* + T_l^* + \Delta T$, and line 813
  writes
  $$q_l^* = \dot{m}_v e_v^* + u_v^* p_v^* + q_v^* - (\dot{m}_l e_l^* + u_l^* p_l^* + s^{\#} \Delta p_\sigma).$$
- **Note**: Across the phase interface moving at speed $s^{\#}$, the interfacial
  Rankine–Hugoniot jump (Eqs. (13c)–(13d), lines 269–270) multiplies jumps by
  the interfacial mass flux $\dot{m}^*$, not by the distinct outer-wave mass fluxes $\dot{m}_v$
  and $\dot{m}_l$. Substituting the literal printed interface jump into the 3-equation `HLLP_{mq}`
  energy jump system (Section 3.4, lines 713–715) admits no solution even for a uniform resting
  state with $e \ne 0$, and the printed `HLLP_m` formula on line 813 generates a nonzero spurious
  heat flux $-(\rho_v c_{s,v} + \rho_l c_{s,l}) e \ne 0$ on uniform resting data. Replacing
  $\dot{m}_v, \dot{m}_l$ by $\dot{m}^*$ restores uniform consistency and exact 3-wave integral
  energy conservation.
- **Lean counterexamples & amended statements**
  (`Papers/arxiv_2403_01847/ThermodynamicRiemann.lean` and `HllpMSolver.lean`):
  - Counterexamples: `Papers.arxiv_2403_01847.not_exists_satisfiesPrintedEnergyJump_uniform`,
    `Papers.arxiv_2403_01847.printedHllpMHeatFluxLeft_spurious_uniform`.
  - Amended definitions & theorems: `Papers.arxiv_2403_01847.SatisfiesEnergyJump`,
    `Papers.arxiv_2403_01847.satisfiesEnergyJump_iff`,
    `Papers.arxiv_2403_01847.hllpMq_energy_self`,
    `Papers.arxiv_2403_01847.hllpMq_integral_energy_balance`,
    `Papers.arxiv_2403_01847.hllpMCorrHeatFluxLeft`,
    `Papers.arxiv_2403_01847.hllpMCorr_eq_hllpMq_of_zero_massFlux`.

---

### 8. Residual $T^*$ Under the Square Root and Vapor-Side Subscript Mix-Up in the Quadratic Temperature Solver

- **Source location**: Section 3.4, lines 735–741.
- **Printed statement**: Line 736 prints $\dot{m}_v j_l + T_v = \dot{m}_v \frac{q_l^*}{\alpha^2 T_l^*} + T_v^*$,
  and lines 740–741 print
  $$T_{l_{1,2}}^* = \frac{1}{2}\left(\dot{m}_l j_l + T_l \pm \sqrt{(\dot{m}_l j_l + T_l)^2 - 4 \frac{\dot{m}_l q_l^*}{\alpha^2 T_l^*}}\right),$$
  $$T_{v_{1,2}}^* = \frac{1}{2}\left(\dot{m}_v j_v + T_v \pm \sqrt{(\dot{m}_v j_v + T_v)^2 - 4 \frac{\dot{m}_v q_v^*}{\alpha^2 T_v^*}}\right).$$
- **Note**: Line 736 mixes liquid subscripts $j_l, q_l^*, T_l^*$ into the vapor
  equation (cf. the vapor-side thermal impulse jump and heat-flux closure in Section 3.4), and
  clearing the denominator $T^*$ in
  $\dot{m} \frac{q^*}{\alpha^2 T^*} + T^* = \dot{m} j + T$ gives the quadratic
  $(T^*)^2 - (\dot{m} j + T) T^* + \frac{\dot{m} q^*}{\alpha^2} = 0$, whose discriminant is
  $(\dot{m} j + T)^2 - 4 \frac{\dot{m} q^*}{\alpha^2}$ without $T^*$ in the denominator under the
  square root. Evaluating the printed formula on $(\dot{m}, j, T, \alpha, q^*, T^*) =
  (1, 1, 3, 1, 3, 3)$ yields $\frac{1}{2}(4 + \sqrt{12}) \ne 3$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2403_01847/ThermodynamicRiemann.lean`):
  - Counterexample: `Papers.arxiv_2403_01847.printedQuadraticTempFormula_ne_solution`.
  - Amended definitions & theorems: `Papers.arxiv_2403_01847.hllpTempDiscriminant`,
    `Papers.arxiv_2403_01847.hllpTempPlusRoot`, `Papers.arxiv_2403_01847.hllpTempMinusRoot`,
    `Papers.arxiv_2403_01847.hllpTemp_quadratic_iff`.

---

### 9. Positive Exponent Sign and $c_p / c_v$ Substitution in the Rayleigh–Bénard Hydrostatic Profile

- **Source location**: Section 4.2, lines 898–901.
- **Printed statement**:
  $$p(y) = p_0 \exp\left(\frac{g y}{T_0 k}\right) \quad \text{with } T_0 = 2.0,\; p_0 = 2.5,\;
    k = \frac{c_p}{c_v},$$
  with line 901 also writing $R = \frac{c_p}{c_v}$.
- **Note**: Under downward gravity ($-g \hat{\mathbf{y}}$ with $g = 1.0$) for an
  isothermal ideal gas ($p = \rho R T_0$), hydrostatic balance requires
  $\frac{dp}{dy} = -\rho g = -\frac{g}{R T_0} p(y)$, whose solution is
  $p(y) = p_0 \exp\bigl(-\frac{g y}{R T_0}\bigr)$ with negative exponent and specific gas constant
  $R = c_p - c_v = 0.287$. The printed positive exponent causes $p(y)$ to increase strictly upward
  ($p_{\mathrm{print}}(1) > p_0$ with positive residual $p' + \rho g > 0$ everywhere), and uses the
  dimensionless heat-capacity ratio $k = c_p / c_v$ in place of $R = c_p - c_v$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2403_01847/Benchmarks.lean`):
  - Counterexample: `Papers.arxiv_2403_01847.printedHydrostatic_unphysical_increasing`.
  - Amended definition & theorems: `Papers.arxiv_2403_01847.isothermalHydrostaticPressure`,
    `Papers.arxiv_2403_01847.isothermalHydrostatic_ode`,
    `Papers.arxiv_2403_01847.isothermalHydrostatic_strictAnti`.

---

### 10. Ten-Fold Critical Pressure Unit Slip in Table 3 (n-Dodecane Peng–Robinson Parameters)

- **Source location**: Section 4.4, Table 3 (line 1223).
- **Printed statement**: Prints critical pressure $p_c = 18.17\,\mathrm{MPa}$ alongside
  $\rho_c = 226.55\,\mathrm{kg/m^3}$, $T_c = 658.1\,\mathrm{K}$, $M = 0.1703\,\mathrm{kg/mol}$,
  and $\omega = 0.576$.
- **Note**: With $p_c = 18.17\,\mathrm{MPa} = 1.817 \times 10^7\,\mathrm{Pa}$,
  the critical compressibility factor is $Z_c = \frac{p_c M}{\rho_c R_u T_c} > 2.4$, whereas the
  physical critical pressure of n-Dodecane is $p_c = 18.17\,\mathrm{bar} = 1.817\,\mathrm{MPa}$
  ($= 1.817 \times 10^6\,\mathrm{Pa}$), yielding $Z_c \in (0.24, 0.26) < 1$ and positive
  Peng–Robinson liquid pressure denominator $v_l - b > 0$.
- **Lean witness & verification** (`Papers/arxiv_2403_01847/Benchmarks.lean`):
  - `Papers.arxiv_2403_01847.dodecaneZc_printed_vs_actual`,
    `Papers.arxiv_2403_01847.dodecane_molarVolume_gt_covolume`.

---

### 11. Shock–Droplet Weber Number Evaluation and Pre-/Post-Shock Normal-Shock Table 5 Mismatch

- **Source location**: Section 4.5, line 1322 and Table 5 (lines 1374–1375).
- **Printed statement**: Line 1322 gives surface tension $\sigma_c = 0.009\,\mathrm{N\,m}^{-1}$,
  droplet radius $r = 1\,\mathrm{mm}$ ($D = 0.002\,\mathrm{m}$), and states $We = 25549$;
  Table 5 gives pre-shock vapor $(\rho_1, u_1, p_1) = (4.383\,\mathrm{kg/m^3}, 0,
  0.10\,\mathrm{MPa})$ and post-shock vapor $(\rho_2, u_2, p_2) = (9.696\,\mathrm{kg/m^3},
  108.87\,\mathrm{m/s}, 0.227\,\mathrm{MPa})$.
- **Note**:
  1. Using the stated post-shock vapor density and velocity gives
     $\mathrm{We} = \frac{9.696 \times 108.87^2 \times 0.002}{0.009} = 25538.5678272 \in
     (25538, 25539) \ne 25549$.
  2. Any exact steady planar Rankine–Hugoniot normal shock satisfies the shock-speed-independent
     mechanical invariant $(\rho_2 - \rho_1)(p_2 - p_1) - \rho_1 \rho_2 (u_2 - u_1)^2 = 0$; the
     printed Table 5 pre-shock and post-shock states have residual
     $5.313 \times 1.27\times 10^5 - 4.383 \times 9.696 \times 108.87^2 > 1.71 \times 10^5 \ne 0$.
- **Lean witnesses & theorems** (`Papers/arxiv_2403_01847/Benchmarks.lean`):
  - `Papers.arxiv_2403_01847.shockDropletWeber_check`,
    `Papers.arxiv_2403_01847.normalShockRHResidual_eq_zero_of_RH`,
    `Papers.arxiv_2403_01847.normalShockRHResidual_table_mismatch`.

## Source & Attribution

- **Title**: *Numerical Simulation of Phase Transition with the Hyperbolic Godunov-Peshkov-Romenski Model*
- **Author(s)**: Pascal Mossier, Steven Jöns, Simone Chiocchetti, Andrea D. Beck, Claus-Dieter Munz
- **Source**: [https://arxiv.org/abs/2403.01847](https://arxiv.org/abs/2403.01847) ([`arXiv:2403.01847v1`](https://arxiv.org/abs/2403.01847v1), 2024-03-04)
- **Copyright**: Copyright © 2024 Pascal Mossier, Steven Jöns, Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2403_01847/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal equations, thermodynamic closures, numerical methods, and analytical claims were translated into Lean 4 declarations with machine-checked proofs, and statement discrepancies identified during formalization are documented in `## Formalization Notes`. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This formalization is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and general numerical-analysis and signed-distance libraries (`RiemannSolver`, `GaussLegendreLobatto`, `LagrangeInterpolation`, `RungeKutta`, `SignedDistance`), covering all analytical equations, thermodynamic closures, two-phase Riemann solvers, discretization properties, and benchmark consistency checks across Sections 2–4 of `arXiv:2403.01847v1`:

- **Formalized**:
  - 3D bulk GPR constitutive laws, total energy potential, stiff Chapman–Enskog Fourier recovery, Jordan kinetic and thermomass relaxation-time closures, full 3D SHTC PDE energy–entropy compatibility theorem with joint non-vacuity witness, and interface-normal projection (Sections 2.1–2.2).
  - Interfacial Rankine–Hugoniot jump system and pillbox conservation equivalence, Young–Laplace law, interfacial entropy production and Onsager reciprocity (Sylvester criterion and strict positivity), repaired Cipolla kinetic closure, repaired Nagayama condensation coefficient, and semi-analytical relaxation ODE with rigorous stiff asymptotic-preserving convergence vs. naive splitting collapse (Sections 2.2 & 3.3).
  - Level-set signed-distance geometry, spherical droplet/cavity mean curvature (`±2σ / R` for inward droplet and outward cavity conventions), Lagrangian characteristic zero-contour invariance with translating-droplet witness, 1D and $d$-dimensional / 3D hexahedral tensor-product Gauss–Legendre DGSEM interpolation and conservative $N_{\mathrm{FV}}^d$ ($N_{\mathrm{FV}}^3$) FV subcell projection (on both `[0, 1]^d` and physical hexahedral boxes $\Omega^e$), shifted-Legendre Parseval modal energy decomposition (`1D` and `d`-dimensional), Williamson `2N` two-register low-storage RK equivalence and the 5-stage 4th-order `2N` Carpenter–Kennedy scheme (order 1–4 Butcher residuals `< 10⁻²⁵`), classical 4-stage RK4 with 3-register accumulating equivalence, and Ghost-Fluid phase-flip mass conservation defect (Sections 2.3 & 3.1–3.2).
  - Two-phase approximate Riemann solvers `HLLP_{mq}` and `HLLP_m`: Davis outer wave speeds, full existence/uniqueness of the 7-equation mechanical system, exact HLLC star-flux bridge, repaired 3-equation energy jump system and 3-wave integral energy conservation, quadratic temperature equation + EOS fallback, coupled evaporating `HLLP_{mq}` witness, and `HLLP_m` vs. `HLLP_{mq}` residual analysis (Section 3.4).
  - Parameter verifications, hydrostatic profile ODE analysis, cosine flux mean/bounds, Peng–Robinson covolume/attraction/compressibility checks, Weber number check, and planar normal-shock Rankine–Hugoniot invariant checks for all five Section 4 benchmarks (Sections 4.1–4.5).
- **Outside Formal Scope**:
  - Multi-dimensional DNS/FEM numerical executions and post-processed figure plots (Figures 3, 5–10, 12–19), dynamic load balancing execution, and empirical/tabulated external EOS libraries (CoolProp, Heier LJTS EOS, Chung thermal conductivity).

## Module Structure

Modules under `Papers/arxiv_2403_01847/` (library `Papers_arxiv_2403_01847`, namespace `Papers.arxiv_2403_01847`):

| Module | Source Sections | Key Formalized Contents |
|---|---|---|
| `PhaseTransition.lean` | Sec. 2.2 (Eqs. (13)–(20)) | `NormalFluidState`, `SatisfiesInterfaceJump`, `satisfiesInterfaceJump_iff_pillboxRH`, `youngLaplaceJump`, `enthalpyHeatJump_eq_neg_kineticThermalJump`, `onsagerEntropyNonneg_iff`, `onsagerEntropy_pos_of_posDef`, and concrete evaporating witnesses (`sampleEvaporatingLiquid`, `sampleEvaporatingVapor`). |
| `KineticClosures.lean` | Sec. 2.2 (Eqs. (21)–(27)) | Repaired Cipolla kinetic closure (`cipollaLmm`, `cipollaLme`, `cipollaLee`, `cipollaOnsager_det_pos`, `cipollaOnsager_entropy_pos`), repaired Nagayama condensation coefficient (`nagayamaSigmaC`, `nagayamaSigmaC_mem_Ioo`), and Cipolla/Nagayama formalization note witnesses. |
| `SemiAnalyticalRelaxation.lean` | Sec. 3.3 (Eqs. (33)–(35)) | `semiAnalyticalStep`, `hasDerivAt_semiAnalyticalTrajectory`, `tendsto_inv_smul_semiAnalyticalStep_stiff`, `tendsto_semiAnalyticalHeatFlux_fourier_stiff`, `tendsto_inv_smul_naiveSplittingStep_zero`, and modified ODE initial-condition formalization note witness. |
| `BulkGPR.lean` | Secs. 2.1 & 2.2 (Eqs. (4)–(12), (15)–(16)) | `gprHeatFlux`, `thermoAcousticSpeed`, `gprTotalEnergy`, `gprTheta`, `gprConductivity`, `gprThermalSource`, `gprEntropySource`, `gprHeatFlux_stiff_fourier`, `jordanRelaxationTime`, `thermomassRelaxationTime`, `thermoAcousticSpeed_jordan_eq`, `bulkStateToNormal`, and bulk energy/entropy/Fourier formalization note witnesses. |
| `BulkSHTC.lean` | Secs. 2.1 & 2.2 (Eqs. (1a)–(1d), (2)) | `shtc_energy_entropy_identity`, `gpr_energy_conservation_of_shtc_system`, and joint smooth non-vacuity witness `gpr_shtc_joint_witness` using `gradient` and `EuclideanGeometry.euclideanDiv`. |
| `MechanicalRiemann.lean` | Sec. 3.4 | `davisWaveSpeedLeft`/`Right`, `SatisfiesMechanicalJump`, `satisfiesMechanicalJump_iff`, `hllpStarDensityLeft_pos`/`Right_pos`, `hllp_massFlux_eq_hllcStarFlux_left`/`right`, and `hllp_momentumFlux_eq_hllcStarFlux_left`/`right`. |
| `ThermodynamicRiemann.lean` | Sec. 3.4 (`HLLP_{mq}`) | `SatisfiesEnergyJump`, `satisfiesEnergyJump_iff`, `hllpMq_integral_energy_balance`, `hllpMq_integral_energy_balance_hllState`, `hllpTemp_quadratic_iff`, `hllpMqTempWithFallback`, `hllpStarThermalImpulse`, `hllpEffectiveTempJump`, and energy/quadratic formalization note witnesses. |
| `HllpMSolver.lean` | Sec. 3.4 (`HLLP_{mq}`, `HLLP_m`) | `hllpMq_coupled_evaporating_witness`, `hllpMInitEnergyLeft`/`Right`, `hllpMCorrHeatFluxLeft`, `hllpMCorrEnergyLeft`/`Right`, `hllpMCorr_eq_hllpMq_of_zero_massFlux`, `hllpMCorr_interface_energy_residual`, and `printedHllpMHeatFluxLeft_spurious_uniform`. |
| `LevelSetGeometry.lean` | Sec. 2.3 (Eq. (31)) | `levelSetUnitNormal`, `sphericalSignedDist`, `isEikonalOn_sphericalSignedDist`, `meanCurvature_sphericalSignedDist`, `dropletCapillaryJump_eq_spherical3D`, `dropletCapillaryJump_inward_eq_spherical3D`, `hasDerivAt_levelSet_along_characteristic`, `levelSet_zero_contour_invariance`, and `translatingDroplet_zero_contour_witness`. |
| `DGSEMSubcellRK4.lean` | Secs. 3.1 & 3.2 | 1D & $d$-D/3D tensor-product DGSEM (`dgPolyNodal`, `dgTensorPolyNodal`, `dg_tensor_gaussLegendre_exact`, `dg_tensor_fv_subcell_conservation`, `dgHexahedral3D_fv_subcell_conservation`, `dg_hexahedralBox_fv_subcell_conservation`, `dg_tensor_modal_parseval_L2`, `tensorModalTruncationRatio_mem_Icc`), Williamson `2N` 5-stage Carpenter–Kennedy RK4 (`twoRegisterRKStep_eq_stageOut`, `carpenterKennedy54Step_eq_stageOut`, `carpenterKennedy54Tableau_orderFour_residuals`), classical RK4 (`rk4Tableau_orderFour_conditions`, `rk4AccumStep_eq_rk4Step`), and `ghostFluidCellChangeDefect_hllpMq_bridge`. |
| `Benchmarks.lean` | Secs. 4.1–4.5 (Tables 1–5) | 1D heat conduction parameters and Robin flux signs; Rayleigh–Bénard hydrostatic ODE and cosine perturbation; LJTS shock tube densities, reference time, and Table 2 speedup; n-Dodecane Peng–Robinson EOS, compressibility check, and Nagayama subcritical bridge; shock–droplet effective DOFs, Weber number, planar normal-shock Rankine–Hugoniot invariant, and Table 3 / Table 5 / hydrostatic formalization note witnesses. |

Reusable numerical and geometric foundations imported from `PaperLib` include `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour` (`rk4Stage1`–`rk4Stage4`, `rk4Step`), `PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver` (`hllState`, `hllcStarFlux`), `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto` (`gaussLegendreUnitNodes`, `gaussLegendreUnitRule`, `shiftedLegendreReal`, `Lagrange.nodalReconstruct`), `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta` (`ButcherTableau.IsExplicit`, `IsNodeConsistent`, `IsOrderThree`, `stageOut`), and `PaperLib.Geometry.Euclidean.SignedDistance.Differential` (`levelSet`, `IsEikonalOn`, `euclideanDiv`, `sphereSignedDist`).

## Verification

All modules compile cleanly with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system`
- `lake exe axioms`
- `python3 .lake/packages/PaperLib/scripts/pre_commit.py`
