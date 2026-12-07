# Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control Problems (`arXiv:2409.03884`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Praveen Jawaharlal Ayyanathan & Ehsan Taheri, *"Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control Problems"*, `arXiv:2409.03884` (`MainAASCO.tex`).

### 1. Sign of the Second Trigger Factor $\mu_2$ in Eq. `\eqref{eq:mu1mu2}` (Section 3, lines 170–176)

- **Source location**: `MainAASCO.tex`, Section 3, Eq. `\eqref{eq:mu1mu2}` and following paragraph, lines 170–176 (`arXiv:2409.03884`).
- **Note**: Equation `\eqref{eq:mu1mu2}` defines both trigger factors with a plus sign before $\tanh$:
  $$\mu_1(t; t_1, \rho) = \frac{1}{2}\left[1 + \tanh\left(\frac{t - t_1}{\rho}\right)\right], \qquad \mu_2(t; t_2, \rho) = \frac{1}{2}\left[1 + \tanh\left(\frac{t - t_2}{\rho}\right)\right],$$
  and immediately states: *"Note that $\mu_1 \times \mu_2$ becomes equal to $1$, when $t_1 \leq t \leq t_2$, and becomes $0$ for all other values of $t$."* Under the paper's standing assumptions ($t_0 \le t_1 < t_2 \le t_f$ and $\rho > 0$, specifically $\rho = 1.0 \times 10^{-5}$), the printed product $\mu_1(t)\mu_2(t)$ is strictly less than $1/2$ throughout $[t_1, t_2]$, strictly less than $1/4$ at the interval midpoint $t = (t_1 + t_2)/2$, strictly greater than $1/4$ for all $t > t_2$, and converges as $\rho \to 0^+$ to $0$ on $(t_1, t_2)$ and to $1$ on $(t_2, \infty)$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2409_03884/TriggerFactors.lean`):
  - `Papers.arxiv_2409_03884.printedTriggerProduct_lt_half_on_Icc`: for any $t_1 < t_2$, $0 < \rho$, and $t \in [t_1, t_2]$, `printedTriggerProduct t t₁ t₂ ρ < 1 / 2`.
  - `Papers.arxiv_2409_03884.printedTriggerProduct_midpoint_lt_quarter`: at the midpoint $t = (t_1 + t_2)/2$, `printedTriggerProduct ((t₁ + t₂) / 2) t₁ t₂ ρ < 1 / 4` (verified on the representative parameters $t_1 = 200$, $t_2 = 700$, $\rho = 10^{-5}$ in `windowTrigger_benchmark_witness`).
  - `Papers.arxiv_2409_03884.printedTriggerProduct_gt_quarter_of_gt` and `Papers.arxiv_2409_03884.tendsto_printedTriggerProduct_one_of_gt`: for $t > t_2$, `1 / 4 < printedTriggerProduct t t₁ t₂ ρ` and `Tendsto (fun ρ ↦ printedTriggerProduct t t₁ t₂ ρ) (𝓝[>] 0) (𝓝 1)`.
- **Formalized statement**: Replacing the second factor with the descending sigmoid
  $$\mu_2^{\mathrm{corr}}(t; t_2, \rho) = \frac{1}{2}\left[1 - \tanh\left(\frac{t - t_2}{\rho}\right)\right] = \frac{1}{2}\left[1 + \tanh\left(\frac{t_2 - t}{\rho}\right)\right]$$
  (`offTrigger` and `windowTrigger` in `Papers/arxiv_2409_03884/TriggerFactors.lean`) yields a smooth window factor taking values strictly in $(0, 1)$, symmetric around $(t_1 + t_2)/2$ (`windowTrigger_symm`), maximized at $(t_1 + t_2)/2$ (`windowTrigger_le_midpoint`), converging pointwise as $\rho \to 0^+$ to $1$ on $(t_1, t_2)$, $1/2$ at $t_1$ and $t_2$, and $0$ outside $[t_1, t_2]$ (`tendsto_windowTrigger_one_of_mem_Ioo`, `tendsto_windowTrigger_half_left`, `tendsto_windowTrigger_half_right`, `tendsto_windowTrigger_zero_of_lt`, `tendsto_windowTrigger_zero_of_gt`), and satisfying $L^1$ interval-integral convergence `tendsto_integral_windowTrigger_mul` over $[t_0, t_f]$ to $\int_{t_1}^{t_2} g(t)\,dt$.

### 2. Dispersion Column Transposition and Parameter Printing in Section 5 Tables (lines 219, 233–251, 272, 292–305, 334, 353–366)

- **Source location**: `MainAASCO.tex`, Section 5: Subsection 5.1 (line 219 and Table `\ref{tab:EC_260}`, lines 233–251), Subsection 5.2 (line 272 and Table `\ref{tab:ED_1950}`, lines 287–306), and Subsection 5.3 (line 334 and Table `\ref{tab:OR_2p12}`, lines 348–367) (`arXiv:2409.03884`).
- **Discrepancies**:
  1. In Table `\ref{tab:EC_260}` (Earth–Comet 67P), $d$ is defined as $|m(t_f) - m_{\mathrm{nom}}(t_f)|$ under $\pm 5\%$ thrust perturbations. From the reported final masses, the $+5\%$ and $-5\%$ dispersion pairs are $|2049.6331 - 2049.1819| = 0.4512\text{ kg}$ and $|2049.8615 - 2049.1819| = 0.6796\text{ kg}$ for $t_2 = 260\text{ days}$, and $|1999.3869 - 2000.5518| = 1.1649\text{ kg}$ and $|2000.0582 - 2000.5518| = 0.4936\text{ kg}$ for $t_2 = 1776\text{ days}$. Table `\ref{tab:EC_260}` prints the $t_2 = 1776$ pair (`1.1649` and `0.4937`) in the $t_2 = 260$ rows and the $t_2 = 260$ pair (`0.4512` and `0.6797`) in the $t_2 = 1776$ rows. Additionally, the text in line 219 states $Q = 0.001$ whereas Table `\ref{tab:EC_260}` lists $Q = 0.0001$.
  2. In Table `\ref{tab:ED_1950}` (Earth–Dionysus), the $t_2 = 1950\text{ days}$ rows print $Q = 0$ (whereas line 272 fixes $Q = 0.0001$) and report $d = 0.650$ and $d = 0.857$, whereas $|2574.3378 - 2573.9745| = 0.3633$ and $|2573.1139 - 2573.9745| = 0.8606$ (while for $t_2 = 3534\text{ days}$, $|2558.9599 - 2558.1230| = 0.8369 \approx 0.837$ and $|2557.2601 - 2558.1230| = 0.8629 \approx 0.863$).
  3. In Subsection 5.3 (Orbit-Raising), line 334 states $Q = 0.0004$ and refers to the dispersion in $m(t_f)$ (rather than $r(t_f)$, as stated in lines 336 and 338), whereas Table `\ref{tab:OR_2p12}` prints $Q = 0$ for $t_2 = 2.12$ and $Q = 0.0001$ for $t_2 = 3.32$, with radius dispersions $|1.3447 - 1.3158| = 0.0289 \approx 0.029$, $|1.2883 - 1.3158| = 0.0275 \approx 0.028$, $|1.3427 - 1.3134| = 0.0293 \approx 0.029$, and $|1.2860 - 1.3134| = 0.0274 \approx 0.027$.
- **Compiling Lean verification** (`Papers/arxiv_2409_03884/MissionBenchmarks.lean`):
  - `Papers.arxiv_2409_03884.earthComet67P_mass_gain_and_table_discrepancy`
  - `Papers.arxiv_2409_03884.earthDionysus_mass_gain_and_table_checks`
  - `Papers.arxiv_2409_03884.orbitRaising_table_dispersion_and_radius_gain`

## Source & Attribution

- **Title**: *Time-Triggered Reduced Desensitization Formulation For Solving Optimal Control Problems*
- **Author(s)**: Praveen Jawaharlal Ayyanathan, Ehsan Taheri
- **Copyright**: Copyright © 2024 Praveen Jawaharlal Ayyanathan, Ehsan Taheri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03884 (`arXiv:2409.03884v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Overview

This formalization models the continuous-time optimal control problems, Pontryagin optimality and switching conditions, Composite Smooth Control (CSC) hyperbolic-tangent trigger functions, Reduced Desensitization Formulation (RDF) thrust-costate equations, variational cost and final-mass trade-off inequalities, planar orbit-raising equations and balance laws, and numerical mission benchmark specifications of `arXiv:2409.03884` (`MainAASCO.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because the numerical trajectory optimizations in Section 5 of the preprint were computed externally using MATLAB pseudospectral collocation and nonlinear programming software (`GPOPS-II` with `IPOPT`), this formalization does not re-implement a numerical collocation solver in Lean; instead, it formalizes the complete continuous-time dynamical systems, analytical costate equations, trigger window limits, variational optimality trade-offs, Picard–Lindelöf local ODE existence, exact closed-form trajectory witnesses, and benchmark parameter/table arithmetic.

## Section-to-Module Mapping

| Source Section (`MainAASCO.tex`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2409_03884.lean`](Papers/arxiv_2409_03884/) | Public re-export of all five paper modules |
| Section 2 (`\label{sec:sensitive}`, lines 102–145) | [`FuelOptimalOCP.lean`](Papers/arxiv_2409_03884/FuelOptimalOCP.lean) | Control-affine 6D spacecraft dynamics `\eqref{eq:EOM}`, Tsiolkovsky depletion, Hamiltonian, Lawden primer vector `\hat{u}^*`, bang-off throttle `\delta^*`, switching function `S`, TPBVP residual `\eqref{eq:bcTPBVP}`, Mangasarian–Pontryagin sufficiency bridge |
| Section 3 triggers (`\label{eq:mu1mu2}`, lines 165–184) | [`TriggerFactors.lean`](Papers/arxiv_2409_03884/TriggerFactors.lean) | Printed trigger product `\eqref{eq:mu1mu2}` counterexamples, sign-corrected `windowTrigger`, CSC sigmoid bridge, `(0, 1)` bounds, midpoint symmetry & peak, `cosh` derivatives, `\rho \to 0^+` pointwise & dominated-convergence `L^1` limits |
| Section 3 RDF (`\label{sec:time_state_rdf}`, lines 146–192) | [`ReducedDesensitization.lean`](Papers/arxiv_2409_03884/ReducedDesensitization.lean) | Thrust elevation `\dot{T} = 0`, `-\partial H/\partial T` and MEE velocity-costate reduction `\eqref{eq:thrustcostateMEE}`, integral formula & coasting invariance, Cauchy–Schwarz bounds, full vs. time-triggered cost functionals, variational final-mass & costate-norm trade-offs, direct RDF residual `\eqref{eq:bcalt}` |
| Section 4 (`\label{sec:orbraisrdf}`, lines 193–212) | [`OrbitRaisingRDF.lean`](Papers/arxiv_2409_03884/OrbitRaisingRDF.lean) | Planar polar dynamics `\eqref{eq:OR_eq}`, mass denominator equivalence, orbit-raising Hamiltonian & thrust costate ODE `\eqref{eq:OR_CT}` with closed-form logarithmic/linear solutions, angular momentum & energy balance laws, circular-orbit residual `\eqref{eq:bcor}`, Picard–Lindelöf local ODE existence |
| Section 5 (`\label{sec:results}`, lines 213–375) | [`MissionBenchmarks.lean`](Papers/arxiv_2409_03884/MissionBenchmarks.lean) | Earth–Comet 67P (`\ref{tab:EC_260}`), Earth–Dionysus (`\ref{tab:ED_1950}`), and Orbit-Raising (`\ref{tab:OR_2p12}`) state vectors, parameters, thrust perturbations, active-thrust trajectory witnesses, and table dispersion/gain checks |
| Statement discrepancies | `## Formalization Notes` | Sign discrepancy in `\eqref{eq:mu1mu2}` (`\mu_2`) and Section 5 table/text discrepancies |

## Highlighted Theorems

- **Pontryagin Pointwise Hamiltonian Minimization** (`FuelOptimalOCP.lean`): `isMinOn_fuelOptimalHamiltonian_steering`, `isMinOn_fuelOptimalHamiltonian_throttle`, and `isMinOn_fuelOptimalHamiltonian` prove via Cauchy–Schwarz on `EuclideanSpace ℝ (Fin 3)` that Lawden's primer vector `\hat{u}^* = -\mathbb{B}^\top \lambda_x / \|\mathbb{B}^\top \lambda_x\|` and bang-off throttle `\delta^* \in \{0, 1\}` governed by `S = c\|\mathbb{B}^\top \lambda_x\|/m + \lambda_m` minimize the optimal control Hamiltonian pointwise.
- **Mangasarian–Pontryagin Global Sufficiency** (`FuelOptimalOCP.lean`): `fuelOptimalCost_le_of_pontryagin_fixed_endpoint` bridges fixed-time fuel-optimal rendezvous trajectories on `WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)` with terminal Mayer cost `-m(t_f)` and transversality `\lambda_m(t_f) = -1` to `Dynamics.bolzaCost_le_of_pontryagin_conic_transversality`.
- **CSC Window Trigger Analysis & Dominated Convergence** (`TriggerFactors.lean`): `windowTrigger_le_midpoint` establishes unimodality with global peak at `(t_1 + t_2)/2`, `tendsto_windowTrigger_one_of_mem_Ioo` / `tendsto_windowTrigger_half_left` / `tendsto_windowTrigger_zero_of_lt` establish sharp-smoothing limits as `\rho \to 0^+`, and `tendsto_integral_windowTrigger_mul` proves convergence of `∫ t in t₀..tf, windowTrigger t t₁ t₂ ρ * g t` to `∫ t in t₁..t₂, g t`.
- **RDF Cost Ordering & Final-Mass Trade-Offs** (`ReducedDesensitization.lean`): `finalMass_desensitized_le_sensitive` and `finalMass_desensitized_lt_sensitive_of_pos_penalty` formalize the fuel-mass penalty of desensitization (`m(t_f)_{@Q>0} \le m(t_f)_{@Q=0}`), while `outside_window_penalty_full_le_timeTriggered` and `finalMass_timeTriggered_sub_full_ge` quantify the exact mass-vs.-window-sensitivity trade-off between time-triggered and full-horizon desensitization.
- **Planar Orbit-Raising Balance Laws & Local Existence** (`OrbitRaisingRDF.lean`): `hasDerivAt_specificAngularMomentum`, `hasDerivAt_specificMechanicalEnergy`, `hasDerivAt_orbitRaisingThrustCostateConst`, and `exists_local_orbitRaising_solution_at_benchmark_init` establish exact conservation/balance laws, closed-form logarithmic thrust costates, and Picard–Lindelöf local trajectory existence from `(r_0, u_0, v_0) = (1, 0, 1)`.
