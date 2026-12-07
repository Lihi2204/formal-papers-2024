# A Magnetic Oriented Approach to the Systematic Coupling of Field and Circuit Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Herbert Egger, Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu, *A magnetic oriented approach to the systematic coupling of field and circuit equations* (`arXiv:2404.15438v1`).

## Formalization Notes

The notes below record three minor typographical / notation discrepancies identified in the compiled LaTeX source (`shashkov_manuscript.tex`, `arXiv:2404.15438v1`, submitted 2024-04-23) during formalization, together with the amended formulations and compiling counterexamples verified in Lean 4.

### 1. Missing Transpose in the Reduced R-L-I Inductive Term (Eq. (9))

- **Source location**: Section 2, Remark 1, Eq. (9) (`shashkov_manuscript.tex`, line 237).
- **Printed statement**: For a circuit consisting only of resistors, inductors, and current sources, the reduced equation is written as
  $$A_R G A_R^\top \partial_t \psi + A_L L^{-1} A_L \psi = -A_I i_{\mathrm{src}}.$$
- **Note**: Comparing with Eq. (5) (line 214), the right incidence factor on the inductive term is $A_L^\top$ rather than $A_L$. Since $A_L \in \mathbb{R}^{n_{\mathrm{node}} \times n_L}$ maps inductive branches to non-reference nodes, $A_L^\top \psi$ forms the branch magnetic fluxes $\phi_L$, whereas the matrix product $A_L L^{-1} A_L$ is undefined whenever $n_{\mathrm{node}} \neq n_L$ and fails to be symmetric even when $n_{\mathrm{node}} = n_L$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2404_15438.LinearCircuit.IsRLISolutionAt` (`Defs.lean`) uses the dimensionally consistent operator $(A_L L^{-1} A_L^\top)\psi$, which yields the exact R-L-I power balance in `Papers.arxiv_2404_15438.rli_hasDerivAt_energy` (`SubsystemModels.lean`).
  - `Papers.arxiv_2404_15438.rli_untransposed_counterexample` (`SubsystemModels.lean`) constructs a three-node, two-inductor directed graph (`nNode = Fin 2`, `nL = Fin 2`) with $G = I_2$ and $L = I_2$ on which $A_L L^{-1} A_L$ is asymmetric and an exact smooth solution of $(A_R G A_R^\top)\psi' + (A_L L^{-1} A_L)\psi = 0$ violates the circuit power balance $\frac{d}{dt} H(\psi, 0) = -\|A_R^\top \psi'\|_G^2$.

### 2. Missing Transpose in the Inductive Energy Derivative Display (Theorem 3.1)

- **Source location**: Section 3, first display in the proof of Theorem 3.1 (`shashkov_manuscript.tex`, line 281).
- **Printed statement**:
  $$\frac{d}{dt} H(\psi, q_C, a) = \langle A_L^\top L^{-1} A_L \psi, \partial_t \psi \rangle + \langle C^{-1} q_C, \partial_t q_C \rangle + \langle K_\nu a, \partial_t a \rangle.$$
- **Note**: Differentiating $\frac{1}{2} \|A_L^\top \psi\|_{L^{-1}}^2 = \frac{1}{2} (A_L^\top \psi)^\top L^{-1} (A_L^\top \psi)$ for symmetric $L$ yields $\langle (A_L L^{-1} A_L^\top)\psi, \partial_t \psi \rangle$ (with the transpose on the right incidence factor, matching Eq. (10) used in the immediately following substitution on line 282).
- **Formalization**: `Papers.arxiv_2404_15438.hasDerivAt_half_quadForm_transpose_mulVec` (`Defs.lean`) and `Papers.arxiv_2404_15438.coupled_hasDerivAt_energy` (`CoupledPowerBalance.lean`) prove and use the exact identity $\frac{d}{dt}\bigl(\frac{1}{2}\|A_L^\top \psi\|_{L^{-1}}^2\bigr) = \langle (A_L L^{-1} A_L^\top)\psi, \partial_t \psi \rangle$.

### 3. Omission of the Current-Source Block in the Compact Source Vector (Section 3)

- **Source location**: Section 3, "Abstract problem structure and consequences" (`shashkov_manuscript.tex`, line 345).
- **Printed statement**: Writing the coupled system Eqs. (10)–(14) in the compact form $C(\partial_t y) + \partial_y H(y) = f(y)$, the source vector is given as
  $$f(y) = (0, 0, -v_{\mathrm{src}}, 0, 0).$$
- **Note**: Eq. (10) (line 251) contains the nonhomogeneous current-source excitation $-A_I i_{\mathrm{src}}$ on the right-hand side of the first block (corresponding to the supplied power term $-\langle v_I, i_{\mathrm{src}}\rangle$ in Eq. (15)). Setting the first component of $f$ to $0$ holds only when $A_I i_{\mathrm{src}} = 0$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2404_15438.coupledSourceVec` (`CoupledPowerBalance.lean`) defines $f(i_{\mathrm{src}}, v_{\mathrm{src}}) = (-A_I i_{\mathrm{src}}, 0, -v_{\mathrm{src}}, 0, 0)$, establishing the exact equivalence `Papers.arxiv_2404_15438.isSolutionAt_iff_compactEq` with Eqs. (10)–(14) and the compact power balance `Papers.arxiv_2404_15438.compact_power_balance`, while recovering $(0, 0, -v_{\mathrm{src}}, 0, 0)$ when $i_{\mathrm{src}} = 0$ (`Papers.arxiv_2404_15438.coupledSourceVec_zero_left`).
  - `Papers.arxiv_2404_15438.coupled_compactEq_ne_voltageOnly_of_mulVec_ne_zero` and the concrete two-vertex graph-coupled witness `Papers.arxiv_2404_15438.unitGraphCoupling_compactEq_ne_voltageOnly` (`CoupledPowerBalance.lean`) prove that $C(y') + \partial_y H(y) \neq (0, 0, -v_{\mathrm{src}}, 0, 0)$ whenever $A_I i_{\mathrm{src}} \neq 0$.

## Source & Attribution

- **Title**: *A magnetic oriented approach to the systematic coupling of field and circuit equations*
- **Author(s)**: Herbert Egger, Idoia Cortes Garcia, Vsevolod Shashkov, Michael Wiesheu
- **Copyright**: Copyright © 2024 Herbert Egger, Idoia Cortes Garcia, Vsevolod Shashkov, Michael Wiesheu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.15438 (`arXiv:2404.15438v1`); arXiv math.NA (2024, submitted 2024-04-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable mathematical models, differential-algebraic formulations, continuous-time and discrete-time power balances, subsystem reductions, gradient-dissipative operator decompositions, Galerkin model-order reductions, and full-wave rectifier benchmark properties in Sections 1–4 of `arXiv:2404.15438v1` are formalized in Lean 4 under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and no custom axioms.

- **Empirical simulation outputs**: Section 4 (Figure 2) reports numerical convergence experiments ($\tau$, $\epsilon_\tau$, e.o.c., $\epsilon_H$) produced by a 2D finite-element / Newton solver for the FEMM transformer benchmark. Those empirical floating-point tables are not formalized as symbolic theorems; instead, the exact underlying mathematical statements—the Shockley diode law, nonlinear-resistor continuous power balance, implicit midpoint single-step and multi-step telescoping discrete power balances, zero initial state consistency, and existence of an exact nontrivial rectifying midpoint step on the five-node Graetz bridge rectifier—are proved analytically.
- **Statement discrepancies**: Three minor print discrepancies in `arXiv:2404.15438v1` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Paper Section / Results | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2404_15438.lean`](Papers/arxiv_2404_15438/) | Umbrella export | Re-exports all five modules under `namespace Papers.arxiv_2404_15438`. |
| [`Defs.lean`](Papers/arxiv_2404_15438/Defs.lean) | Sec. 2 (Eqs. (2)–(9)), Sec. 3 (Eqs. (10)–(14)), Sec. 4 | Quadratic forms (`quadForm`), continuous & midpoint energy differentiation rules, full/reduced directed-graph incidence matrices (`branchIncidenceMatrix`, `reducedIncidenceMatrix`), `MagneticDevice`, `LinearCircuit`, `CoupledState`, `HasCoupledDerivAt`, and `FieldCircuitCoupling`. |
| [`EddyCurrentPDE.lean`](Papers/arxiv_2404_15438/EddyCurrentPDE.lean) | Sec. 2 (Eqs. (1)–(2)) | 3D $A^*$-formulation eddy-current PDE (`IsEddyCurrentFieldAt`, `electricField3D`, `magneticFlux3D`, `strandedCurrent3D`), uniform-flux rotational potential (`uniformFluxPotential3D`), and spatial finite-element Galerkin assembly of Eq. (2) (`feMassMatrix`, `feCurl3DMatrix`, `feWindingMatrix`, `feGalerkin3D_iff_matrixEq`). |
| [`SubsystemModels.lean`](Papers/arxiv_2404_15438/SubsystemModels.lean) | Sec. 1, Sec. 2 (Eqs. (2)–(9), Remark 1), Sec. 3 (Remark 2: canonical subsystem embeddings) | First-principles MONA circuit derivation (`mona_kinematics_constitutive_implies_isSolutionAt`), standalone magnetic-device and electric-circuit power balances (`magneticDevice_hasDerivAt_energy`, `linearCircuit_hasDerivAt_energy`), R-L-I reduction (`magneticDeviceOfRLI`, `rli_hasDerivAt_energy`, `rli_untransposed_counterexample`), subsystem embeddings (`couplingOfMagneticDevice`, `couplingOfLinearCircuit`), and joint consistency witness (`exists_nontrivial_coupled_solution`). |
| [`CoupledPowerBalance.lean`](Papers/arxiv_2404_15438/CoupledPowerBalance.lean) | Sec. 3 (Theorem 3.1, Eq. (15), Remark 2: subsystem specializations, Abstract problem structure) | Main coupled power balance (`coupled_hasDerivAt_energy`, `coupled_deriv_energy_eq`), zero-source energy monotonicity (`coupled_energy_antitone`), gradient-dissipative operator structure (`coupledDissipationOp`, `coupledEnergyGrad`, `coupledSourceVec`, `isSolutionAt_iff_compactEq`, `compact_power_balance`), Galerkin model-order reduction (`MagneticDevice.galerkinProject`, `galerkinProject_coupled_hasDerivAt_energy`), and subsystem reductions of Theorem 3.1 (`coupled_isSolutionAt_iff_circuit_of_isEmpty`, `deviceOnlyCoupling`, `coupled_hasDerivAt_deviceOnlyCoupling_energy`). |
| [`RectifierMidpoint.lean`](Papers/arxiv_2404_15438/RectifierMidpoint.lean) | Sec. 4 (Figs. 1–2) | Shockley diode model (`diodeCurrent`), nonlinear-resistor coupling (`NonlinearCoupling`, `nonlinearCoupled_hasDerivAt_energy`), implicit midpoint scheme (`IsMidpointStepAt`), discrete power balances (`nonlinearCoupled_midpoint_energy_balance`, `rectifier_midpoint_power_balance`, `nonlinearCoupled_midpoint_energy_telescoping`), and full-wave Graetz bridge rectifier (`bridgeRectifier`, `sampleTransformer`, `exists_nontrivial_bridgeRectifier_midpoint_step`). |
