# Decentralized Droop-based Finite-Control-Set Model Predictive Control of Inverter-based Resources in Islanded AC Microgrid

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical models, control laws, switching space-vector geometry, passivity dissipation identities, and bounded-stability results from Ayobami Olajube, Koto Omiloli, Satish Vedula, and Olugbenga Moses Anubi, *Decentralized Droop-based Finite-Control-Set Model Predictive Control of Inverter-based Resources in Islanded AC Microgrid*, `arXiv:2407.07281`.

## Formalization Notes

The notes below record statement and proof discrepancies identified in `main.tex` (`arXiv:2407.07281`, submitted 2024-07-09) during formalization and how each item is addressed in `Papers.arxiv_2407_07281`.

### 1. Swapped Quadratic Bound Constant $\alpha_1$ vs. $\alpha_2$ in Theorem 1 (`main.tex:118, 139–150`)

- **Source text**: Given $\alpha_1 \|\mathbf{x}\|^2 \le V(\mathbf{x}) \le \alpha_2 \|\mathbf{x}\|^2$ and $V(f(\mathbf{x}, \bar{u}(\mathbf{x}))) - V(\mathbf{x}) \le -\alpha_3 \|\mathbf{x}\|^2$ (`main.tex:94–95`), Theorem 1 assumes $\alpha_3 / \alpha_1 < 2$ (`main.tex:118`) and bounds
  $$-\alpha_3 \|\mathbf{x}_k\|^2 \le -\frac{\alpha_3}{\alpha_1} V_k \quad (\text{`main.tex:139`}),$$
  concluding $\lim_{k \to \infty} V(\mathbf{x}_k) \le \frac{2 L_v \alpha_1 \alpha_4 \bar{\mathbf{z}}}{\alpha_3}\epsilon$ (`main.tex:150`) and $\lim_{k \to \infty} \|\mathbf{x}(k)\| \le \sqrt{\frac{2 L_v \alpha_4 \bar{\mathbf{z}}}{\alpha_3}\epsilon}$ (`main.tex:122, 154`).
- **Note**: Because $V(\mathbf{x}_k) \le \alpha_2 \|\mathbf{x}_k\|^2$, one has $-\|\mathbf{x}_k\|^2 \le -V(\mathbf{x}_k) / \alpha_2$, not $-V(\mathbf{x}_k) / \alpha_1$. Whenever $\alpha_1 < \alpha_2$ (for example, $V(x_1, x_2) = x_1^2 + 4x_2^2$ has $\alpha_1 = 1 < \alpha_2 = 4$, and at $x = (0, 1)$ we have $-x_1^2 - x_2^2 = -1 > -4 = -V(x)/\alpha_1$), the bound $-\alpha_3 \|\mathbf{x}_k\|^2 \le -(\alpha_3/\alpha_1) V_k$ is reversed, and $1 - \alpha_3/\alpha_1$ can even be negative when $\alpha_1 < \alpha_3 \le \alpha_2$.
- **Formalization resolution**: In [`Stability.lean`](Papers/arxiv_2407_07281/Stability.lean), we replace $\alpha_1$ by $\alpha_2$ in the Lyapunov contraction step:
  - Whenever $\mathcal{X}$ contains a nonzero point and is positively invariant under nominal feedback $\bar{u}$, nonnegativity of $V(f(\mathbf{x}, \bar{u}(\mathbf{x})))$ automatically implies $\alpha_3 \le \alpha_2$, so $0 \le 1 - \alpha_3/\alpha_2 < 1$ without needing the extraneous condition $\alpha_3/\alpha_1 < 2$ (`IsFCSLyapunov.alpha3_le_alpha2`).
  - The general finite-step and asymptotic bounds (`fcs_mpc_finite_step_bound`, `fcs_mpc_ultimate_boundedness`) yield
    $$\limsup_{k \to \infty} \|\mathbf{x}(k)\| \le \sqrt{\frac{2 L_v \alpha_2 \alpha_4 \bar{z} \epsilon}{\alpha_1 \alpha_3}}.$$
  - The paper's exact bound $\sqrt{\frac{2 L_v \alpha_4 \bar{z} \epsilon}{\alpha_3}}$ is recovered in two natural regimes: when $\alpha_1 = \alpha_2$ (`fcs_mpc_limsup_of_alpha_eq`), and without assuming $\alpha_1 = \alpha_2$ whenever $\|\mathbf{x}(k)\|$ converges (`Tendsto`) via Cesàro telescoping of the one-step inequality (`fcs_mpc_limit_bound_of_tendsto`).

### 2. Ultimate Boundedness ($\limsup$) vs. Stability and Single Limit ($\lim$) (`main.tex:120, 122, 154`)

- **Source text**: Theorem 1 states that the origin of $\mathbf{x}(k+1) = f(\mathbf{x}(k), \mathbf{u}(k))$ under the finite-set control law is stable and writes $\lim_{k \to \infty} \|\mathbf{x}(k)\| \le \sqrt{2 L_v \alpha_4 \bar{\mathbf{z}} \epsilon / \alpha_3}$.
- **Note**: For fixed quantization error $\epsilon > 0$, discrete-time quantized trajectories can oscillate within a bounded neighborhood of the origin without converging to a single limit $\lim_{k \to \infty} \|\mathbf{x}(k)\|$, and the origin is practically ultimately bounded rather than Lyapunov stable (trajectories starting arbitrarily close to $0$ can move out to radius $O(\sqrt{\epsilon})$).
- **Formalization resolution**: `fcs_mpc_ultimate_boundedness` and `fcs_mpc_limsup_of_alpha_eq` state the bound using `Filter.limsup`, while `fcs_mpc_limit_bound_of_tendsto` treats the convergent-norm case.

### 3. Control Lipschitz Domain, Telescoping Algebra, and Forward Invariance (`main.tex:124, 129–134`)

- **Source text**: Line 124 describes $L_v$ as "a Lipschitz constant of the function $f(x)$ in (1)", lines 129–133 expand $V(f(\mathbf{x}, \mathbf{u}(\mathbf{x}))) - V(\mathbf{x})$ with typographical sign and argument errors, and the proof evaluates the local inequalities of eq. `(2)` along closed-loop iterates $\mathbf{x}(k)$ without explicitly assuming forward invariance of $\mathcal{X}$.
- **Formalization resolution**: In `IsFCSLyapunov` ([`Stability.lean`](Papers/arxiv_2407_07281/Stability.lean)), $L_v \ge 0$ is specified as the uniform input Lipschitz constant $\|f(\mathbf{x}, \mathbf{u}_1) - f(\mathbf{x}, \mathbf{u}_2)\| \le L_v \|\mathbf{u}_1 - \mathbf{u}_2\|$ for $\mathbf{x} \in \mathcal{X}$ and $\mathbf{u}_1, \mathbf{u}_2 \in \mathcal{U}$; `fcs_mpc_one_step_lyap_bound` gives the telescoping proof via `IsFCSLyapunov.abs_sub_le_two_mul`; and `isPositiveInvariantSet_sublevel_of_quantized` establishes sufficient sublevel positive invariance of $\mathcal{X} = \{\mathbf{x} \mid V(\mathbf{x}) \le R\}$ under quantized feedback.

### 4. Minor Notational Typos in Preliminaries and State-Space Dimensions (`main.tex:103, 108, 202, 204, 307`)

- **Domain of nominal feedback (`main.tex:103`)**: Written $\bar{u} : \mathbb{R} \to \mathcal{U}$; formalized with the state-space domain $\bar{u} : \mathbb{R}^n \to \mathcal{U}$ (`EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`).
- **Quantizer index range (`main.tex:108`)**: Written $\min_{1 \ll i \le M} \|\mathbf{u} - \mathbf{u}_i\|_2 \le \epsilon$; formalized over the nonempty finite set $U_s$ (`HasQuantizationError`).
- **Transmission-line resistance matrix (`main.tex:202`)**: Equation `(5)` writes $(\omega_g (J \otimes L_t) + R I_m)\mathbf{i}_{tdq}$ where $R \in \mathbb{R}^{n \times n}$ is the filter resistance matrix and $R_t = \mathrm{diag}(r_{t1}, \dots, r_{tm}) \in \mathbb{R}^{m \times m}$ is the transmission-line resistance matrix defined on line 208; formalized using `lineResMat` ($R_t$) in `IsDqTrajectory` and `MicrogridCircuit.stateMat` ([`MicrogridModel.lean`](Papers/arxiv_2407_07281/MicrogridModel.lean)).
- **Output vector dimension (`main.tex:204, 217, 307`)**: Equation `(5)` defines $\mathbf{y}_{dq} = [\mathbf{v}_{dq}; \mathbf{i}_{dq}]$ (stacking two vectors in $\mathbb{R}^{2n}$, hence in $\mathbb{R}^{4n}$), whereas lines 217 and 307 write $\mathbf{y} \in \mathbb{R}^{2n}$ and $C \in \mathbb{R}^{2n \times 4n}$; formalized with output space `(Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)` of dimension $4n$ and `outputMat` of size $4n \times (4n + 2m)$.

## Source & Attribution

- **Title**: *Decentralized Droop-based Finite-Control-Set Model Predictive Control of Inverter-based Resources in Islanded AC Microgrid*
- **Author(s)**: Ayobami Olajube, Koto Omiloli, Satish Vedula, Olugbenga Moses Anubi
- **Copyright**: Copyright © 2024 Ayobami Olajube, Koto Omiloli, Satish Vedula, Olugbenga Moses Anubi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07281 (`arXiv:2407.07281v2`, submitted 2024-07-09); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every mathematical definition, state-space equivalence, passivity dissipation identity, droop power-sharing law, three-phase two-level inverter switching hexagon geometry, finite-control-set model predictive control (FCS-MPC) bounded-stability theorem, and the Section 5 three-IBR benchmark configuration is formalized. In Section 2.1 (Theorem 1), minor algebraic and constant discrepancies in the source proof are repaired with full formal proofs (documented in `## Formalization Notes`). Time-domain numerical simulation waveforms in Section 5 (Figures 4–5) are outside the scope of symbolic proof.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2407_07281` and are re-exported from [`Papers/arxiv_2407_07281.lean`](Papers/arxiv_2407_07281/):

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [`Prelims.lean`](Papers/arxiv_2407_07281/Prelims.lean) | Section 2 (Notations and Preliminaries) | Skew-symmetric `2 × 2` matrix `J` (`skewJ`), Kronecker block operators `I_2 ⊗ M` (`blk2`) and `J ⊗ M` (`jKron`), isometric Euclidean reindexing (`euclideanProdFinEquiv`), and finite-set nearest-neighbor quantization (`HasQuantizationError`, `nearestQuantizer`). |
| [`Switching.lean`](Papers/arxiv_2407_07281/Switching.lean) | Sections 2.1 & 4.2 (eqs. `(3)`, `(15)`, `(16)`) | Three-phase two-level inverter space vectors $S_{abc}$ (`switchingComplex`, `switchingVec2`), 7-point regular hexagon control set $\mathcal{U}$ (`inverterSwitchingSet`) and $7^n$-point product set (`multiInverterSwitchingSet`), inscribed disk (`closedBall_subset_convexHull_inverterSwitchingSet`), and sharp covering radius $(2 / (3\sqrt{3})) V_{\mathrm{dc}}$. |
| [`DroopControl.lean`](Papers/arxiv_2407_07281/DroopControl.lean) | Section 4.1 (eqs. `(7)`–`(13)`) | Nonlinear and small-angle linearized inductive line power flow with cubic/quadratic truncation error bounds, `Q - V` (`droopVoltage`) and `P - ω` (`droopFrequency`) droop laws, instantaneous `dq` active/reactive power (`activePower`, `reactivePower`), and steady-state proportional active power and `d`-axis current sharing. |
| [`MicrogridModel.lean`](Papers/arxiv_2407_07281/MicrogridModel.lean) | Sections 2.2 & 3 (eqs. `(5)`–`(6)`) | Communicationless microgrid topology (`MicrogridGraph`, `incidenceMat`), RLC circuit parameters (`MicrogridCircuit`), stacked coordinates (`MicrogridIdx`, `packState`), and equivalence between coupled `dq0` ODEs (`IsDqTrajectory`) and continuous-time state-space dynamics (`isDqTrajectory_iff_stateSpace`). |
| [`PassivityAndMpc.lean`](Papers/arxiv_2407_07281/PassivityAndMpc.lean) | Sections 3, 4.2 & 5 (eqs. `(14)`, `(17)`, `(18)`, Table 1) | Electromagnetic stored-energy passivity (`microgridEnergy`, `hasDerivAt_microgridEnergy`, `microgridEnergy_antitone_unforced`), forward-Euler discretization (`discA`, `discB`, `discE`, `discTrajectory`), closed-loop Lyapunov contraction (`exists_small_ts_lyapunov_of_dissipative_load`), one-step FCS-MPC (`fcsMpcStepCost`, `fcsMpcControl`), PI voltage-loop reference current (`piVoltageRef`), and the Section 5 three-IBR benchmark (`threeIbrGraph`, `threeIbrCircuit`). |
| [`Stability.lean`](Papers/arxiv_2407_07281/Stability.lean) | Section 2.1 (eqs. `(1)`–`(4)`, Theorem 1) | FCS-MPC Lyapunov structure (`IsFCSLyapunov`), nominal geometric convergence (`nominal_geometric_decay`, `nominal_tendsto_zero`), repaired finite-step and `limsup` ultimate-boundedness theorems (`fcs_mpc_finite_step_bound`, `fcs_mpc_ultimate_boundedness`), sharp equal-weight and Cesàro special cases (`fcs_mpc_limsup_of_alpha_eq`, `fcs_mpc_limit_bound_of_tendsto`), sublevel positive invariance (`isPositiveInvariantSet_sublevel_of_quantized`), and a concrete 2D linear-quadratic witness (`exists_linear_quadratic_fcs_witness`). |
