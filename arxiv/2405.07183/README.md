# Quantitative Bio-Marker Correlations and Optimal Drug Regimen of Type-I Lepra Reaction (`arXiv:2405.07183v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Minor typographical slips in several displayed formulas of Sections 4.1 and 5.1 are documented in
`## Formalization Notes`, together with their amended formulations in `Defs.lean`, `Costate.lean`, and
`Pontryagin.lean` and concrete clinical-parameter discrepancy witnesses in `Pontryagin.lean`.

**Source**: CH Ramanjaneyulu, Dinesh Nayak, and D K K Vamsi, *"A Study of Quantitative Correlations
Between Crucial Bio-markers and the Optimal Drug Regimen of Type-I Lepra Reaction"*,
`arXiv:2405.07183v1` (2024), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). See `README.md` for full attribution details.

All analytical existence claims in the source preprint hold after accounting for five minor
typographical slips in displayed equations of Sections 4.1 and 5.1 (`main.tex`).
Each item below records the printed line in `main.tex`, the intended mathematical expression
consistent with the surrounding model equations, the repaired Lean definition, and the
corresponding public discrepancy theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Control Gradient Component $g_2(D_2)$ in Section 4.1 (`main.tex:466`)

- **Printed display (`main.tex:466`)**:
  $$g_2(D_2) = 2 Q D_2(t) + \frac{\lambda_2}{V_1}.$$
- **Note**: In the plasma equation (`\label{sec2equ1}`, `main.tex:286`) and Hamiltonian
  (`main.tex:419-422`), all three single-dosage controls $(D_1, D_2, D_3)$ enter the first
  compartment $\dot c_1 = (D_1 + D_2 + D_3)/V_1 - (k_{12} + k_1) c_1$ paired with co-state
  $\lambda_1$ (as confirmed by Section 5.1 `main.tex:1400-1401`, which prints $\lambda_1 / V_1$
  for $g_{21}$ and $g_{22}$). Differentiating $\mathcal{H}$ with respect to $D_2$ therefore gives
  $$g_2(D_2) = \frac{\partial \mathcal{H}}{\partial D_2} = 2 Q D_2(t) + \frac{\lambda_1}{V_1}.$$
- **Formalization**: Amended in `Papers.arxiv_2405_07183.singleControlGradient` and verified by
  `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_control`. The discrepancy on
  `clinicalLepraKinetics` is witnessed by `Papers.arxiv_2405_07183.printed_sec4_g2_ne_control_deriv`.

---

### 2. Fourth Co-State Equation $d\lambda_4 / dt$ in Sections 4.1 and 5.1 (`main.tex:440`, `main.tex:1374`)

- **Printed displays**:
  - Section 4.1 (`main.tex:440`) omits the minus sign before $\beta_{T_\alpha} I_\gamma \lambda_7$,
    printing $+ (\delta_{I_\gamma}^{T_\alpha} T_\alpha + \dots) \lambda_6 \beta_{T_\alpha} I_\gamma \lambda_7$.
  - Section 5.1 (`main.tex:1374`) prints $+ \beta_{T_\alpha} I_\gamma \lambda_7$ with a plus sign.
- **Note**: Because compartment 7 ($\dot T_\alpha = \beta_{T_\alpha} I_\gamma I - \mu_{T_\alpha}(T_\alpha - q_{T_\alpha})$,
  `main.tex:292, 1339`) contributes $+\lambda_7 \beta_{T_\alpha} I_\gamma I$ to the Hamiltonian,
  the canonical co-state derivative $-\partial \mathcal{H} / \partial I$ carries
  $-\beta_{T_\alpha} I_\gamma \lambda_7$ (matching the minus signs on
  $-\beta_{I_{12}} I_\gamma \lambda_9$, $-\beta_{I_{15}} I_\gamma \lambda_{10}$, and
  $-\beta_{I_{17}} I_\gamma \lambda_{11}$ on the next lines).
- **Formalization**: Amended in `Papers.arxiv_2405_07183.coreCostateRHS` and verified by
  `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_state` and
  `Papers.arxiv_2405_07183.hasDerivAt_delayDosageHamiltonian_state`. The discrepancies at
  `clinicalLepraKinetics` and `clinicalInitialVec` are witnessed by
  `Papers.arxiv_2405_07183.printed_sec4_costate4_ne_neg_state_deriv` and
  `Papers.arxiv_2405_07183.printed_sec5_costate4_ne_neg_state_deriv`.

---

### 3. Sixth Co-State Equation $d\lambda_6 / dt$ in Sections 4.1 and 5.1 (`main.tex:443`, `main.tex:1377`)

- **Printed displays (`main.tex:443`, `main.tex:1377`)**:
  $$\frac{d\lambda_6}{dt} = \mu_{I_\gamma} \lambda_6 - \beta_{T_\alpha} I \lambda_7
    + \delta_{I_{10}}^{I_\gamma} I \lambda_8 - \beta_{I_{12}} I \lambda_9
    - \beta_{I_{15}} I \lambda_{10} - \beta_{I_{17}} I \lambda_{11}.$$
- **Note**: In the IL-10 state equation (`\label{sec2equ8}` at `main.tex:293` and `\label{sec5equ8}`
  at `main.tex:1340`), $\dot I_{10} = \alpha_{I_{10}} I - \delta_{I_\gamma}^{I_{10}} I_\gamma -
  \mu_{I_{10}}(I_{10} - q_{I_{10}})$ is linear in $I_\gamma$ without a factor of $I$. Consequently,
  $-\partial \mathcal{H} / \partial I_\gamma$ contains $+\delta_{I_\gamma}^{I_{10}} \lambda_8$
  rather than $+\delta_{I_\gamma}^{I_{10}} I \lambda_8$.
- **Formalization**: Amended in `Papers.arxiv_2405_07183.coreCostateRHS` and verified by
  `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_state`. The discrepancy at
  `clinicalLepraKinetics` and `clinicalInitialVec` is witnessed by
  `Papers.arxiv_2405_07183.printed_costate6_ne_neg_state_deriv`.

---

### 4. First Co-State Equation $d\lambda_1 / dt$ Under Positive Toxicity Delay (`main.tex:435`, `main.tex:1369`)

- **Printed displays**:
  - Section 4.1 (`main.tex:435`): $\frac{d\lambda_1}{dt} = (k_{12} + k_1)\lambda_1 - k_{12}\frac{V_1}{V_2}\lambda_2 + (\mu_{d_1}+\mu_{d_2}+\mu_{d_3}) S \lambda_3$.
  - Section 5.1 (`main.tex:1369`): $\frac{d\lambda_1}{dt} = (k_{12} + k_1)\lambda_1 - k_{12}\frac{V_1}{V_2}\lambda_2 + 2(\mu_{d_1}+\mu_{d_2}+\mu_{d_3}) S \lambda_3$.
- **Note**: In Eq. `\label{sec2equ3}` (`main.tex:288`), the Schwann-cell toxicity term depends on
  the delayed plasma concentration $c_1(t - \tau_d) S(t)$ (and in Eq. `\label{sec5equ3}`,
  `main.tex:1333`, on $c_1(t - \tau - \tau_d) S(t) + c_1(t - \tau_d) S(t)$). Thus:
  1. At zero delay ($\tau_d = 0$, resp. $\tau = \tau_d = 0$), the printed formulas hold literally,
     as formalized in `Papers.arxiv_2405_07183.singleDosageZeroDelayCostateRHS` and
     `Papers.arxiv_2405_07183.delayDosageZeroDelayCostateRHS` and verified by
     `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_zeroDelay_state`.
  2. When $\tau_d > 0$ so delayed plasma concentration is independent of instantaneous $c_1(t)$, the
     instantaneous partial derivative $-\partial \mathcal{H}/\partial c_1$ omits the current-time
     $S\lambda_3$ term (`Papers.arxiv_2405_07183.singleDosageInstantaneousCostateRHS` and
     `Papers.arxiv_2405_07183.delayDosageInstantaneousCostateRHS`), while the time-delay
     transversality adjoint equation on $[0, T]$ instead carries the advanced term
     $\mathbf{1}_{[0, T-\tau_d]}(t)(\mu_{d_1}+\mu_{d_2}+\mu_{d_3}) S(t+\tau_d)\lambda_3(t+\tau_d)$
     (`Papers.arxiv_2405_07183.singleDosageAdvancedCostateRHS`).
  The distinction between the zero-delay and instantaneous expressions on `clinicalLepraKinetics`
  is witnessed by `Papers.arxiv_2405_07183.printed_costate1_ne_instantaneous_neg_state_deriv`.

---

### 5. Second-Dosage Subscripts in Section 5.1 Plasma Dynamics (`main.tex:1330`)

- **Printed display (`main.tex:1330`)**:
  $$\frac{dc_1}{dt} = \frac{D_{11}(t-\tau) + D_{21}(t-\tau) + D_{31}(t-\tau)}{V_1}
    + \frac{D_{12}(t) + D_2(t) + D_3(t)}{V_1} - (k_{12} + k_1) c_1.$$
- **Note**: As defined in the Section 5.1 prose (`main.tex:1319, 1324-1325`) and used in the
  running cost and control gradients (`main.tex:1400-1403`),
  the second-dosage MDT controls are denoted $D_{12}(t), D_{22}(t), D_{32}(t)$ rather than
  $D_{12}(t), D_2(t), D_3(t)$.
- **Formalization**: `Papers.arxiv_2405_07183.delayDosageRHS` uses the consistent subscripted
  controls $(u_{\text{now},3}, u_{\text{now},4}, u_{\text{now},5}) = (D_{12}(t), D_{22}(t), D_{32}(t))$.

## Source & Attribution

- **Title**: *A Study of Quantitative Correlations Between Crucial Bio-markers and the Optimal Drug Regimen of Type-I Lepra Reaction*
- **Author(s)**: CH Ramanjaneyulu, Dinesh Nayak, D K K Vamsi
- **Copyright**: Copyright © 2024 CH Ramanjaneyulu, Dinesh Nayak, D K K Vamsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07183 (`arXiv:2405.07183v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory formalizes the mathematical analysis of `arXiv:2405.07183v1` under standard Lean
axioms inside `namespace Papers.arxiv_2405_07183`:

1. **11-Compartment Pharmacokinetic-Immunological System (Section 2.1, `Defs.lean`,
   `Subsystems.lean`, `WellPosedness.lean`)**:
   - Models plasma drug concentration $c_1$, site-of-action concentration $c_2$, susceptible and
     infected Schwann cells $(S, I)$, bacterial load $B$, and the six Type-I Lepra reaction
     cytokine biomarkers $(I_\gamma, T_\alpha, I_{10}, I_{12}, I_{15}, I_{17})$ with Heaviside
     minimum-effective-concentration clearance $\max(c_2 - C_{\min}, 0)$ and delayed plasma
     toxicity $c_1(t - \tau_d)$.
   - Exploits the lower-triangular subsystem cascade $(c_1, c_2) \to (S, I, B) \to
     (I_\gamma, T_\alpha, I_{10}, I_{12}, I_{15}, I_{17})$ to prove global Carathéodory
     existence, uniqueness, core-compartment nonnegativity $(c_1, c_2, S, I, B \ge 0)$, and
     explicit control-independent norm bounds on `[0, T]` (`existsUnique_singleDosageTrajectory`
     and `existsUnique_delayDosageTrajectory`).

2. **Single-Dosage Optimal Multidrug Therapy Existence (Section 3, Theorem 1 `\label{th1}`,
   `OptimalControl.lean`)**:
   - Proves `tendstoUniformlyOn_downstream_of_pk` (uniform convergence of $(c_1, c_2)$ and the
     delayed toxicity input implies uniform convergence of all 11 compartments on `[0, T]`) and
     combines sequential weak-$^*$ compactness in $L^2([0, T]; \mathbb{R}^3)$, control-affine
     pharmacokinetic limit passage, and Mazur convex lower semicontinuity to establish
     `exists_optimal_singleDosage_control` unconditionally for all toxicity delays $\tau_d \ge 0$,
     horizons $T \ge 0$, weights $P, Q, R \ge 0$, and caps $D_{i,\max} \ge 0$.

3. **Pontryagin Optimality System, Co-State Equations, and Control Updates (Section 4.1,
   `Costate.lean`, `Pontryagin.lean`)**:
   - Formalizes `singleDosageHamiltonian` and `delayDosageHamiltonian` via
     `Dynamics.pontryaginHamiltonian`, defines the repaired 11-compartment co-state vector fields
     (`singleDosageInstantaneousCostateRHS`, `singleDosageZeroDelayCostateRHS`,
     `singleDosageAdvancedCostateRHS`, `delayDosageInstantaneousCostateRHS`,
     `delayDosageZeroDelayCostateRHS`), and proves exact partial-derivative identities
     $-\partial \mathcal{H}/\partial x_j = (\dot\lambda)_j$ for all $j \in \mathrm{Fin}\,11$
     together with global backward existence and uniqueness with $\lambda(T) = 0$
     (`existsUnique_coreCostate`).
   - Proves exact control-gradient formulas (`hasDerivAt_singleDosageHamiltonian_control`,
     `hasDerivAt_delayDosageHamiltonian_delayedControl`,
     `hasDerivAt_delayDosageHamiltonian_instantControl`), strict Hamiltonian descent of the
     Newton-gradient control update (`singleDosageHamiltonian_newtonGradientControlStep_lt`),
     uniqueness of the box-clamped Hamiltonian minimizer
     (`singleDosageHamiltonian_clamped_le_and_unique`), and the full Pontryagin Minimum Principle
     in the smooth sub-threshold zero-delay regime
     (`pontryagin_singleDosage_zeroDelay_subthreshold`).

4. **Two-Dosage Delayed Drug Regimen (Section 5.1, `DelayOptimalControl.lean`)**:
   - Formalizes the six-control delayed-administration system $(D_{11}, D_{21}, D_{31}, D_{12},
     D_{22}, D_{32})$ with dosage delay $\tau \ge 0$ and toxicity delay $\tau_d \ge 0$, and proves
     global existence of an optimal two-dosage regimen attaining the infimum of `delayDosageCost`
     (`exists_optimal_delayDosage_control`) via an effective-control reduction and Mazur weak
     closure of the pre-initial history constraint in $L^2([0, T]; \mathbb{R}^6)$.

5. **Clinical Benchmark Parameters and Numerical Sections (Sections 4.2–4.3 and 5.2–5.3)**:
   - Sections 4.2–4.3 and 5.2–5.3 of the source preprint report numerical fourth-order
     Runge–Kutta forward-backward sweep and MATLAB `fminsearch` simulations and summary tables for
     30-day single-dosage and 60-day two-dosage MDT regimens. While numerical time-stepping plots
     are computational illustrations rather than analytical theorems, the clinical rate constants
     and initial bio-marker profile from Tables 1–2 are
     formalized in `clinicalLepraKinetics` and `clinicalInitialVec`, with verified positivity and
     optimal-control existence instantiations `nonnegKinetics_clinicalLepraKinetics`,
     `nonnegCoreCompartments_clinicalInitialVec`, `exists_optimal_clinical_singleDosage`, and
     `exists_optimal_clinical_delayDosage`.

## Module Summary

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2405_07183.lean` | Top-level umbrella module re-exporting all submodules |
| `Papers/arxiv_2405_07183/Defs.lean` | Kinetics, clinical parameters, 11-compartment dynamics, and cost functionals |
| `Papers/arxiv_2405_07183/Subsystems.lean` | Pharmacokinetic and cellular-bacterial subsystem Carathéodory well-posedness |
| `Papers/arxiv_2405_07183/WellPosedness.lean` | Cytokine subsystem and global 11-compartment well-posedness (single & delayed) |
| `Papers/arxiv_2405_07183/OptimalControl.lean` | Downstream trajectory stability and Section 3 Theorem 1 optimal control existence |
| `Papers/arxiv_2405_07183/DelayOptimalControl.lean` | Section 5.1 two-dosage delayed optimal control existence |
| `Papers/arxiv_2405_07183/Costate.lean` | Pontryagin Hamiltonians, repaired co-state equations, and backward well-posedness |
| `Papers/arxiv_2405_07183/Pontryagin.lean` | Control gradients, clamped minimizers, smooth PMP, and discrepancy theorems |
