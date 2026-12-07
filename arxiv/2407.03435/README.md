# Optimal Synchronisation to a Limit Cycle (`arXiv:2407.03435v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-time optimal synchronization results of C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, and A. Prados, *Optimal synchronisation to a limit cycle* (`Chaos` 34, 103146 (2024), compiled source `RPGyP24-Chaos-v2.tex`, `arXiv:2407.03435v2`).

All formal definitions and theorems reside in `namespace Papers.arxiv_2407_03435` and are proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom pillars or conjectures.

## Formalization Notes

All discrepancies listed below refer strictly to the compiled LaTeX source `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435v2`; C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados, *Optimal synchronisation to a limit cycle*, *Chaos* 34, 103146 (2024)). Every discrepancy has an explicit compiling counterexample on genuine Liénard/van der Pol carriers and a corresponding adjusted formulation in [ErrataCounterexamples.lean](Papers/arxiv_2407_03435/ErrataCounterexamples.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Spurious Factor `4` in Minimum Non-Conservative Work and Speed Limits

- **Compiled location**: `RPGyP24-Chaos-v2.tex`, lines 405 (`\eqref{eq:Wnc-min}`), 422 (`\eqref{eq:W-min-unbounded}`), 431 (`\eqref{eq:W-min-unbounded-v2}`), 435 (`\eqref{eq:W-min-unbounded-small-mu}`), 477, 481, and 485 (Sections 3.4, 3.5, and 4.1).
- **Note**: The printed expressions write
  $$W_{\mathrm{nc}}^{\min} = \mu \frac{[g(x_{1f}) - g(x_{10})]^2}{4 t_f}, \qquad \widetilde{W}_{\mathrm{nc}}^{\;\min} = \frac{[g(\widetilde{x}_{\ell c}^{\;\max}) - g(|x_{10}|)]^2}{4 s_f} H(|x_{10}| - \widetilde{x}_{\ell c}^{\;\max}),$$
  and propagate the factor `4` into the speed-limit lower bound on `s_f W_nc` and minimum scaled time `s_f^{min}`. However, from the first integral `\dot{x}_1 \sqrt{h(x_1)} = C_1` with `g'(x) = \sqrt{h(x)}` and `C_1 = [g(x_{1f}) - g(x_{10})] / t_f` (`\eqref{eq:C0-C1}`), the integrand `h(x_1) \dot{x}_1^2` equals `C_1^2`, giving `W_{\mathrm{nc}} = \mu C_1^2 t_f = \mu [g(x_{1f}) - g(x_{10})]^2 / t_f` without any factor of `4` in the denominator. Note that the factor `4` is already absent in the paper's own Section 4.2 equation `\eqref{eq:possibility2-total-work}` (`x_{2f} = 2[g(x_{1f}) - g(x_{10})]/(t_f \sqrt{h(x_{1f})})`).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2407_03435.erratum1_optimalELTraj_disproof` (van der Pol oscillator `μ = 1`, `x₁₀ = 3`, `x₁f = 2`, `t_f = 1`: `optimalELTraj` achieves `(vanDerPolG 2 - vanDerPolG 3)^2`, strictly four times `paperWncELFormula 1 vanDerPolG 3 2 1`).
  - `Papers.arxiv_2407_03435.erratum1_witnessOrbit_minWnc_disproof`, `erratum1_witnessOrbit_every_traj_gt`, `erratum1_witnessOrbit_admissible_exists` (explicit symmetric Liénard witness `witnessOrbit` with `limitCycleMaxAmp witnessOrbit = 2`: every admissible dissipative trajectory from `x₁₀ = 3` reaching `witnessOrbit` at `t_f = 1` strictly exceeds the printed `/ 4` bounds).
  - `Papers.arxiv_2407_03435.erratum1_speedLimit_disproof` (both `s_f W_nc` and the printed minimum time `s_f^{min} = 1/4` fail for `W₀ = (vanDerPolG 2 - vanDerPolG 3)^2`).
- **Formalization**: Remove the spurious factor `4` in `minWnc`, `minWncScaled`, `smallDampingMinWnc`, `speedLimit_Wnc`, `speedLimit_time`, `erratum1_optimalELTraj_sharp_repair`, and `erratum1_sharp_repair`.

### 2. Inverted Radicand `\sqrt{1 - x_1^2}` in Euler–Lagrange Endpoint Velocities

- **Compiled location**: `RPGyP24-Chaos-v2.tex`, line 345 (Section 3.2).
- **Note**: The printed endpoint velocities state
  $$x_2(0^+) = \frac{C_1}{\sqrt{1 - x_{10}^2}}, \qquad x_2(t_f^-) = \frac{C_1}{\sqrt{1 - x_{1f}^2}},$$
  whereas the active domain satisfying the generalized Legendre–Clebsch condition is `|x_1| > 1` and the first integral (`\eqref{eq:first-integral-EL}`) is `\dot{x}_1 \sqrt{x_1^2 - 1} = C_1`.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2407_03435.erratum2_endpoint_vel_disproof`: for `(x₁₀, x₁f, t_f) = (2, 3, 1)` on `ODE.vanDerPolDamping`, `1 - 2^2 < 0` and `1 - 3^2 < 0` cause `paperEndpointVel` under real `Real.sqrt` to vanish, whereas `deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1)` is strictly positive at both endpoints `t = 0` and `t = 1`.
- **Formalization**: Replace `\sqrt{1 - x_1^2}` by `\sqrt{x_1^2 - 1}` (`repairedEndpointVel`, `optimalPos_endpoint_vel_vanDerPol`, `erratum2_sharp_repair`).

### 3. Sign of the Damping Term and Restoring Term in General Liénard `F_EL(t)`

- **Compiled location**: `RPGyP24-Chaos-v2.tex`, line 552 (Section 4.1).
- **Note**: The general Liénard driving force display prints
  $$F_{\mathrm{EL}}(t) = -C_1^2 \frac{h'(x_1)}{2 h^2(x_1)} - \mu C_1 \sqrt{h(x_1)} + x_1,$$
  which flips the sign of `\mu C_1 \sqrt{h(x_1)}` relative to the van der Pol formula `\eqref{F-opt-func-t-EL}` (line 353) and specializes `V'(x_1)` to the harmonic potential derivative `x_1`. Substituting `x_1'' = -C_1^2 h'(x_1) / (2 h^2(x_1))` and `x_1' = C_1 / \sqrt{h(x_1)}` into `\ddot{x}_1 + \mu h(x_1)\dot{x}_1 + V'(x_1) = F(t)` gives `+ \mu C_1 \sqrt{h(x_1)} + V'(x_1)`.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2407_03435.erratum3_vanDerPol_disproof`: on `ODE.vanDerPolDamping` and `ODE.vanDerPolPotential` at `(x₁₀, x₁f, t_f, μ) = (2, 3, 1, 1)`, `paperLienardELForce` disagrees pointwise with `optimalELForce` and fails `IsDrivenLienardTraj` on `optimalELTraj`.
  - `Papers.arxiv_2407_03435.erratum3_witness_disproof`: on `witnessPotential`, `deriv witnessPotential 3 = 183 / 16 ≠ 3`, so `paperLienardELForce` fails `IsDrivenLienardTraj` even for the static solution `C₁ = 0` (`x₁₀ = x₁f = 3`) as well as along `(x₁₀, x₁f, t_f) = (2, 3, 1)`.
- **Formalization**: Use `optimalELForce μ h V C₁ x₁ = -C₁^2 h'(x₁) / (2 h(x₁)^2) + μ C₁ √(h(x₁)) + V'(x₁)` (`isDrivenLienardTraj_optimalELTraj`, `erratum3_sharp_repair`).

### 4. Sign of the Initial Phase `\phi_0` in the Small-Damping Multiple-Scale Solution

- **Compiled location**: `RPGyP24-Chaos-v2.tex`, lines 228–229 (Section 2, together with lines 220–223).
- **Note**: The leading-order expressions `x_1(t) \sim r(t) \cos(t + \phi_0)` and `x_2(t) \sim -r(t) \sin(t + \phi_0)` (`\eqref{eq:vdP-x(t)-small-mu}`–`\eqref{eq:vdP-xdot(t)-small-mu}`) are paired at line 228 with `\phi_0 = \arctan(x_{20} / x_{10})`. At `t = 0` with `x_{10} > 0`, `r(0) = \sqrt{x_{10}^2 + x_{20}^2}` gives `-r_0 \sin(\arctan(x_{20}/x_{10})) = -x_{20}` rather than `+x_{20}`.
- **Counterexample (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2407_03435.erratum4_initPhi_disproof`: refutes the initial velocity condition at `(x₁₀, x₂₀) = (1, 1)` (giving `-1 ≠ 1`) and for every `x₁₀ > 0`, `x₂₀ ≠ 0`.
- **Formalization**: Set `\phi_0 = -\arctan(x_{20} / x_{10})` for `x_{10} > 0` (`repairedInitPhi`, `cos_repairedInitPhi`, `neg_sin_repairedInitPhi`, `erratum4_sharp_repair`).

## Source & Attribution

- **Title**: *Optimal synchronisation to a limit cycle*
- **Author(s)**: C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados
- **Copyright**: Copyright © 2024 C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03435 (`arXiv:2407.03435v2`); DOI: https://doi.org/10.1063/5.0227287; Chaos 34, 103146 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Unformalized Heuristic/Numerical Material

- **Formalized analytical content (Sections 2–4 and Appendix A)**:
  - Driven van der Pol and general Liénard trajectory admissibility, post-synchronization force switch-off invariance on the limit cycle (`postSyncTraj`, `isDrivenLienardTraj_postSync`), work-energy decomposition (`W = ΔE + W_nc`), dissipative region boundary (`h(x) ≥ 0 ↔ |x| ≥ b`), limit-cycle predicates, and damping-root primitives `g(x)`.
  - Appendix A Bolza transversality along both directional and curved-manifold (`g(x_f) = 0`) terminal variations (`transversality_curve_endpoint_of_localMin`, `transversality_limitCycle_endpoint`), Section 3.1/4.1 Lagrange-multiplier Euler–Lagrange reduction, Pontryagin Hamiltonian correspondence, and the generalized Legendre–Clebsch second-order optimality condition `h(x₁) ≥ 0`.
  - Section 3.2/4.1 closed-form optimal position `x₁(t)`, driving force `F_EL(t)`, cubic-Hermite boundary-layer regularization matching arbitrary initial and final velocities `(x₂₀, x₂f)`, and convergence of trajectory, non-conservative work, and boundary delta-peak force integrals.
  - Limit-cycle geometry (`b < a < x_LC^{max}`, zero-velocity characterization at `±x_LC^{max}`, upper and lower branches), small-damping circular-orbit work selection (`A = 2`), general conservative-orbit damping quadrature (`conservativeOrbitHalfWork`), and an explicit polynomial Liénard system (`witnessPotential`, `witnessOrbit` with `μ = 1`, `h(x) = x² - 1`, `x_LC^{max} = 2`) proving joint satisfiability under standard Lean axioms.
  - Section 3.3–3.5 and 4.1 transversality trichotomy (`T1`–`T3`), Cauchy–Schwarz global optimality of `W_nc^{min}`, speed-limit inequalities, branch achievability, `x₂₀`-independence, monotonicity/asymptotic limits in `s_f` and `x₁₀`, and small-damping convergence.
  - Section 4.2 total-work minimization, modified transversality (`MT1`–`MT3`), canonical half-cycle branch times (`lcPeakTime`, `lcTroughTime`, `lcNextPeakTime`), branch energy ordering, inside-regime (`b < x₁₀ ≤ x_LC^{max}`) interior `MT2` minimization with limits `x_opt → x₁₀` (`s_f → 0⁺`) and `x_opt → b` (`s_f → ∞`), outside-regime (`x_LC^{max} < x₁₀`) first-order phase transition at a critical scaled time `s_f^* > 0` (pre-transition `MT1`, coexistence at `s_f^*`, post-transition jump into `MT2`, continuous `minTotalWork`, `x_opt → b` as `s_f → ∞`), and reflection duality for `x₁₀ ≤ -b`.
  - Compiling counterexamples and adjusted formulations for four source statement discrepancies in `## Formalization Notes`.
- **Boundary vs. interior hypotheses on variational infima**: The variational achievability and `sInf` theorems (`minWnc_achievable_on_limitCycle`, `sInf_nonConservativeWork_eq_minWnc`, `minTotalWork_achievable`, `sInf_totalExternalWork_eq_minTotalWork`) require `b < |x₁₀|` (or `b < x₀ 0`) so that smoothed trajectories remain strictly inside `{|x₁| > b}` where `1 / √(h(x₁))` is smooth. The boundary initial position `x₁₀ = ±b` is covered separately by the constant trajectory theorem (`isDrivenLienardTraj_optimalELTraj_const`) and strict boundary optimality (`lowerTotalWork_eq_b_min_at_root`).
- **Heuristic, asymptotic, and numerical material left outside Lean**:
  - Formal multiple-scale `O(μ)` asymptotic derivations in `Eq. (7)` (`\eqref{eq:vdP-sol-small-mu}`, lines 217–225 of `RPGyP24-Chaos-v2.tex`). (The resulting closed-form slow-flow amplitude `slowFlowAmp`, repaired initial phase `repairedInitPhi`, `e^{-4} < 0.02` relaxation estimate, and `A = 2` circular-orbit work selection are formalized.)
  - Literature numerical bound `2 ≤ x_LC^{max} ≤ 2.0672` (Turner 2015, cited at line 234) and specific finite numerical evaluations quoted from simulations (`x_LC^{max} = 2.00010` at `μ = 0.1`, `s_f^* ≃ 174.7` at `x₁₀ = 5`).
  - Informal Section 4.2 small-`μ` perturbation scalings (`x₂f = O(1)`, `x₁f - x₁₀ = O(μ)` for `s_f = O(1)` or `s_f ≪ 1`, and `μ s_f ≫ 1`, line 610).
  - Numerical integration plots (Figures 1–6).

## Module Map

| Module | Contents & Key Declarations |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2407_03435/Defs.lean) | Energies (`lienardTotalEnergy`, `vanDerPolTotalEnergy`), work functionals (`nonConservativeWork`, `totalExternalWork`), `IsDrivenLienardTraj`, post-sync invariance (`postSyncTraj`, `isDrivenLienardTraj_postSync`), work-energy identity (`totalExternalWork_eq`), `HasUniquePositiveRoot`, `IsLienardLimitCycle`, `IsSymmLienardLimitCycle`, `heaviside`, `lienardG`, `vanDerPolG`. |
| [BolzaTransversality.lean](Papers/arxiv_2407_03435/BolzaTransversality.lean) | Appendix A `bolzaFunctional`, `transversality_orthogonality_of_localMin`, and curved-target `transversality_curve_endpoint_of_localMin`/`transversality_limitCycle_endpoint`; Section 3.1/4.1 `augmentedLagrangian`, `IsConstrainedELSolution`, reduced Euler–Lagrange ODEs, `controlHamiltonian` vs. `Dynamics.pontryaginHamiltonian`, and generalized Legendre–Clebsch condition (`generalized_legendre_clebsch_iff`). |
| [OptimalPath.lean](Papers/arxiv_2407_03435/OptimalPath.lean) | Invertibility of `lienardG` (`lienardGInv`), integration constants `elConstC0`/`elConstC1`, closed-form optimal position `optimalPos`, trajectory `optimalELTraj`, optimal driving force `optimalELForce`, admissibility (`isDrivenLienardTraj_optimalELTraj`), and work formula `nonConservativeWork_optimalELTraj_eq`. |
| [LimitCycleGeometry.lean](Papers/arxiv_2407_03435/LimitCycleGeometry.lean) | Small-damping `slowFlowAmp`, `repairedInitPhi`, `circOrbit` work selection, general limit-cycle geometry (`limitCycleMaxAmp_pos`, `dampingZero_gt_root`, `vel_eq_zero_iff_extremal`, upper/lower branches), and polynomial Liénard witness (`witnessPotential`, `isLienard_witness`, `witnessOrbit`, `isSymmLienardLimitCycle_witness`). |
| [BoundaryLayer.lean](Papers/arxiv_2407_03435/BoundaryLayer.lean) | Cubic-Hermite boundary-layer regularization (`smoothedELPos`, `smoothedELTraj`, `smoothedELForce`), admissibility (`isDrivenLienardTraj_smoothedELTraj`), uniform convergence (`tendstoUniformlyOn_smoothedELPos`), work convergence, and delta-peak force-integral limits. |
| [MinNonConservativeWork.lean](Papers/arxiv_2407_03435/MinNonConservativeWork.lean) | Global `hasDerivAt_lienardG`, branch connectivity, Cauchy–Schwarz lower bound (`min_nonConservativeWork_le_of_dissipative`), `T1`–`T3` transversality, `minWnc`, `minWncScaled`, `smallDampingMinWnc`, `speedLimit_Wnc`, `speedLimit_time`, achievability, `sInf_nonConservativeWork_eq_minWnc`, `conservativeOrbitHalfWork`, and asymptotics. |
| [MinTotalWork.lean](Papers/arxiv_2407_03435/MinTotalWork.lean) | Modified transversality (`MT1`–`MT3`), canonical half-cycle branch times (`lcPeakTime`, `lcTroughTime`, `lcNextPeakTime`), branch energy ordering (`lcLowerEnergy_lt_lcUpperEnergy`), `lowerTotalWork`, `minTotalWork`, achievability (`minTotalWork_achievable`), inside-regime asymptotics, outside critical time `criticalTransitionSf`, first-order phase transition (`outside_lt_critical_unique_MT1`, `outside_at_critical_coexistence`, `outside_gt_critical_jump_MT2`), `continuousOn_minTotalWork`, negative-branch duality, and `witness_minTotalWork_nonvacuous`. |
| [ErrataCounterexamples.lean](Papers/arxiv_2407_03435/ErrataCounterexamples.lean) | Disproofs and adjusted formulations for the four source discrepancies documented in `## Formalization Notes`. |
| [../arxiv-2407.03435.lean](Papers/arxiv_2407_03435/) | Root umbrella re-exporting all eight submodules. |

## Build & Verification

- Build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2407_03435'`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2407_03435'` (only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
