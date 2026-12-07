# Fault-Ride-Through (FRT) Control of a Grid-Connected Fixed-Speed WECS Using STATCOM (`arXiv:2407.03429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical coordinate transformations, aerodynamic
and electromechanical differential-algebraic models, STATCOM $dq$ filter dynamics, and cascaded PI
fault-ride-through (FRT) control laws from `arXiv:2407.03429v1`.

## Formalization Notes

All citations below refer strictly to the compiled LaTeX source
`main.tex` of `arXiv:2407.03429v1` (submitted 2024-07-03).

---

### 1. Column Alignment of the Rotor Slip Block in the SCIG Flux-Coupling Matrix $F$

- **Source location (`arXiv:2407.03429v1`)**:
  Section IV-B (*Squirrel Cage Induction Generator Model (SCIG)*), Equation (7) (`main.tex`
  lines 200–202) together with the unnumbered display of $F \in \mathbb{R}^{4 \times 4}$ (`main.tex`
  lines 218–228).
- **Mathematical note**:
  Line 199 introduces $\dot{\mathbf{\Phi}} = F \mathbf{\Phi} - N \mathbf{i} + \mathbf{v}$ as the
  synchronous $dq0$-frame flux model of a shorted-rotor SCIG under Park's transformation $T(\theta)$
  from Equation (1), with state vector
  $\mathbf{\Phi} = [\psi_{ds}, \psi_{qs}, \psi_{dr}, \psi_{qr}]^\top$, resistance matrix
  $N = \mathrm{diag}(r_s, r_s, r_r, r_r)$, and shorted-rotor voltage
  $\mathbf{v} = [v_{ds}, v_{qs}, 0, 0]^\top$. Lines 221–226 typeset $F$ as
  $$
  F_{\mathrm{printed}} = \begin{bmatrix}
    0 & \omega & 0 & 0 \\
    -\omega & 0 & 0 & 0 \\
    0 & \omega - \omega_r & 0 & 0 \\
    -(\omega - \omega_r) & 0 & 0 & 0
  \end{bmatrix},
  $$
  which places the slip angular-frequency entries $\pm(\omega - \omega_r)$ of rows 3 and 4 in
  columns 1 and 2 (multiplying stator fluxes $\psi_{ds}, \psi_{qs}$) rather than columns 3 and 4
  (multiplying rotor fluxes $\psi_{dr}, \psi_{qr}$).

  Applying Park's $dq$ projection from Equation (1) to the stationary stator Faraday law
  $\dot{\psi}_{s,abc} = -r_s i_{s,abc} + v_{s,abc}$ at synchronous angle $\theta_s$
  ($\dot{\theta}_s = \omega$) and to the shorted-rotor Faraday law
  $\dot{\psi}_{r,abc} = -r_r i_{r,abc}$ at slip angle $\theta_s - \theta_r$
  ($\dot{\theta}_s - \dot{\theta}_r = \omega - \omega_r$) yields the skew-symmetric block-diagonal
  matrix
  $$
  F = \mathrm{diag}\!\left(\omega J,\, (\omega - \omega_r) J\right) = \begin{bmatrix}
    0 & \omega & 0 & 0 \\
    -\omega & 0 & 0 & 0 \\
    0 & 0 & 0 & \omega - \omega_r \\
    0 & 0 & -(\omega - \omega_r) & 0
  \end{bmatrix}.
  $$
  The two matrices coincide if and only if $\omega = \omega_r$ (zero slip). Whenever
  $\omega \neq \omega_r$, $F_{\mathrm{printed}}$ is not skew-symmetric and omits rotor flux
  cross-coupling on $(\psi_{dr}, \psi_{qr})$. In particular, on the Table 1 physical parameters
  ($r_s = r_r = 0.01\,\Omega$, $l_s = l_r = 0.041\,\mathrm{H}$, $l_m = 0.035\,\mathrm{H}$) at
  rated grid angular frequency $\omega = 100\pi\,\mathrm{rad\,s^{-1}} > 0$ and slip-shifted rotor
  frequency $\omega_r = 98\pi\,\mathrm{rad\,s^{-1}} > 0$, a balanced sinusoidal shorted-rotor
  steady state with constant synchronous-frame $dq$ fluxes ($\dot{\mathbf{\Phi}} = 0$) satisfies
  Faraday's laws in $abc$ coordinates and $\mathbf{\Phi}(t) = L \mathbf{i}(t)$ for all
  $t \in \mathbb{R}$, yet the fourth component of $F_{\mathrm{printed}} \mathbf{\Phi}(0) -
  N \mathbf{i}(0) + \mathbf{v}(0)$ equals $(\omega - \omega_r)^2 (l_s l_r - l_m^2) > 0 \neq 0$.
- **Lean counterexample** ([InductionGenerator.lean](Papers/arxiv_2407_03429/InductionGenerator.lean)):
  - `Papers.arxiv_2407_03429.scigFluxMatrixPrinted_eq_scigFluxMatrix_iff`: proves
    `scigFluxMatrixPrinted ω ωr = scigFluxMatrix ω ωr ↔ ω = ωr`.
  - `Papers.arxiv_2407_03429.not_skewSymm_scigFluxMatrixPrinted`: proves
    `(scigFluxMatrixPrinted ω ωr).transpose ≠ -scigFluxMatrixPrinted ω ωr` whenever `ω ≠ ωr`.
  - `Papers.arxiv_2407_03429.erratum_scigFluxRHSPrinted_counterexample`: constructs smooth
    balanced three-phase stator and shorted-rotor trajectories on `table1ScigParameters` with
    $\omega = 100\pi > 0$ and $\omega_r = 98\pi > 0$ satisfying Faraday's laws and
    $\mathbf{\Phi}(t) = L \mathbf{i}(t)$ for all $t \in \mathbb{R}$ whose Park-transformed $dq$ flux
    satisfies `scigFluxRHS` everywhere while giving a counterexample to `scigFluxRHSPrinted` at $t = 0$.
- **Amended statement** ([InductionGenerator.lean](Papers/arxiv_2407_03429/InductionGenerator.lean)):
  - `Papers.arxiv_2407_03429.scigFluxMatrix` and
    `Papers.arxiv_2407_03429.scig_dq_flux_hasDerivAt_of_abc`: formalize the block-diagonal matrix
    $F = \mathrm{diag}(\omega J, (\omega - \omega_r) J)$ and prove that Park-transforming any
    three-phase stator and shorted-rotor Faraday trajectory along $\dot{\theta}_s = \omega$ and
    $\dot{\theta}_r = \omega_r$ yields
    $\dot{\mathbf{\Phi}} = F \mathbf{\Phi} - N \mathbf{i} + \mathbf{v}$, together with the
    frame-invariant magnetic power balance
    `Papers.arxiv_2407_03429.hasDerivAt_scigMagneticEnergy`.

## Source & Attribution

- **Title**: Fault-Ride-Through (FRT) Control of a grid-connected Fixed-Speed Wind Energy Conversion
  System using STATCOM
- **Authors / Creators**: Ayobami Olajube, Satish Vedula, Koto Omiloli, and Olugbenga Moses Anubi
- **Source**: [https://arxiv.org/abs/2407.03429](https://arxiv.org/abs/2407.03429)
  (`arXiv:2407.03429v1`, `math.OC`, 2024-07-03)
- **Copyright**: Copyright © 2024 Ayobami Olajube, Satish Vedula, Koto Omiloli, and Olugbenga Moses
  Anubi (retained under the source license; no separate copyright line is embedded in
  `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and this adaptation are provided without
  warranties of any kind (see Section 5 of `CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_03429.lean` and
  `Papers/arxiv_2407_03429/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2407.03429v1`, translating the mathematical
  equations and control models into Lean 4 and incorporating the matrix column-alignment repair
  documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

All Lean declarations in this directory are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero
open-conjecture hypotheses.

Because `arXiv:2407.03429v1` is a power-systems control-modeling and Simulink simulation paper
containing numbered dynamical equations and parameter tables rather than formal
`\begin{theorem}` / `\begin{proof}` blocks, this formalization covers:

1. **Park $dq0$ coordinate theory and three-phase AC signals (Section II)**: exact orthogonality
   $T(\theta)^{-1} = T(\theta)^\top$ and special-orthogonality $\det T(\theta) = 1$ of Park's
   power-invariant transformation matrix, balanced zero-sequence characterization,
   exact DC reduction $[\sqrt{3/2}\,X_m(t), 0, 0]^\top$ of symmetric three-phase signals, and the
   angular time-differentiation law along $\dot{\theta} = \omega$.
2. **Grid-code FRT voltage envelope, Table 1 rated parameters, and wind-turbine aerodynamics
   (Sections I, III, IV-A, and VI)**: tip-speed ratio $\lambda = \omega_T L / \nu$, aerodynamic
   mechanical power $P_m = \frac{1}{2}\rho A_w \nu^3 C_P(\lambda, \beta)$, cubic wind-speed scaling
   (`64×` between $3\,\mathrm{m\,s^{-1}}$ and rated $12\,\mathrm{m\,s^{-1}}$), shaft torque,
   three-region grid-code FRT specification ($1.0\,\mathrm{pu}$ pre-fault, $0.15\,\mathrm{pu}$ ride-through
   floor on $[t_0, t_1]$, and $0.8\,\mathrm{pu}$ recovery threshold), and Table 1 rated machine and
   network parameters.
3. **Squirrel-cage induction generator (SCIG) electromechanical $dq$ model (Section IV-B)**:
   positive definiteness and closed-form inversion of the $4 \times 4$ stator–rotor inductance
   matrix $L$ on Table 1 parameters ($l_s l_r - l_m^2 = \frac{57}{125000} > 0$), Park derivation of
   the block-diagonal flux ODE $\dot{\mathbf{\Phi}} = F\mathbf{\Phi} - N\mathbf{i} + \mathbf{v}$,
   statement-discrepancy witness for the printed matrix $F$, frame-invariant magnetic energy
   balance, and swing-equation rotor acceleration during fault torque imbalance.
4. **STATCOM $dq$ filter dynamics and cascaded PI FRT regulation (Sections IV-C, V, and VI)**:
   Park derivation of $l_f \dot{\mathbf{i}}_t = -(r_f I_2 - \omega l_f J)\mathbf{i}_t + \mathbf{v}_t - \mathbf{v}$, Assumption 1 small-capacitor current-error bound, open-loop filter
   passivity and exact exponential current norm decay under arbitrary time-varying $\omega(t)$,
   decoupled active/reactive power injection, continuous-time PI differential calculus and
   internal-model zero steady-state error necessity for `idref` and `iqref`, global exponential
   convergence of coupled and decoupled inner-loop STATCOM PI current controllers and outer
   DC-link/PCC PI voltage loops, and a joint `[0.8, 0.82]` three-phase fault ride-through benchmark.

**Outside analytical scope**: Hardware-level Simulink switching blocks — specifically the 48-pulse
gate-turn-off (GTO) converter with phase-shifting zigzag transformers, internal phase-locked loop
(PLL) circuit implementation, PWM carrier-comparison switching harmonics, and the empirical
time-domain simulation plots in Figures 6–10 — are numerical circuit-simulation artifacts rather
than closed-form analytical theorems and are not modeled at the switching-device level.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2407_03429`:

| Paper Section (`arXiv:2407.03429v1`) | Lean Module | Key Formalized Contents (`Papers.arxiv_2407_03429.*`) |
|:--- |:--- |:--- |
| Section I, Section III, Section IV-A | [WindTurbine.lean](Papers/arxiv_2407_03429/WindTurbine.lean) | `tipSpeedRatio`, `windTurbinePower`, `windTurbineTorque`, `MeetsFRTGridCodeOn`, Table 1 rated constants, `ratedInductance_det_pos`, `windTurbinePower_rated_vs_initial` |
| Section II (`\label{sec:notations}`, Eqs. (1)–(4)) | [ParkTransform.lean](Papers/arxiv_2407_03429/ParkTransform.lean) | `skewJ`, `IsBalancedThreePhase`, `parkMatrix`, `parkMatrix_inv_eq_transpose`, `det_parkMatrix`, `parkTransform_symmetricThreePhase`, `hasDerivAt_parkDQProj_mulVec` |
| Section IV-B (`\label{swing equation}`, Eqs. (7)–(9)) | [InductionGenerator.lean](Papers/arxiv_2407_03429/InductionGenerator.lean) | `ScigParameters`, `table1ScigParameters`, `posDef_scigInductanceMatrix`, `scigFluxMatrix`, `scig_dq_flux_hasDerivAt_of_abc`, `erratum_scigFluxRHSPrinted_counterexample`, `hasDerivAt_scigMagneticEnergy`, `scig_rotor_speed_lt_of_torque_imbalance` |
| Section IV-C (`\label{statcom dynamics}`, Assumption 1), Section V, Section VI | [StatcomControl.lean](Papers/arxiv_2407_03429/StatcomControl.lean) | `statcomImpedanceMatrix`, `isStatcomDQTrajectory_of_balanced_abc`, `statcom_matched_voltage_norm_sq_eq`, `idRefPI`, `iqRefPI`, `vdc_lim_eq_of_idRefPI_bdd`, `vg_lim_eq_of_iqRefPI_bdd`, `closedLoopStatcomPICurrent_exp_decay`, `pcc_pi_postfault_voltage_eq`, `frt_statcom_joint_benchmark_witness` |
