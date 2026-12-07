# Bearing-Only Solution for Fermat-Weber Location Problem: Generalized Algorithms (`arXiv:2410.18470v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Le-Phan, Nguyen, Ahn, and Trinh, *"Bearing-Only Solution for Fermat-Weber Location Problem: Generalized Algorithms"* (`arXiv:2410.18470v1`, `autosam.tex`).

## Source & Attribution

- **Title**: *Bearing-Only Solution for Fermat-Weber Location Problem: Generalized Algorithms*
- **Author(s)**: Nhat-Minh Le-Phan, Phuoc Doan Nguyen, Hyo-Sung Ahn, Minh Hoang Trinh
- **Copyright**: Copyright © 2024 Nhat-Minh Le-Phan, Phuoc Doan Nguyen, Hyo-Sung Ahn, Minh Hoang Trinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18470 (`arXiv:2410.18470v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live in `namespace Papers.arxiv_2410_18470`, are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Matrix.IsHermitian.minEigenvalue`/`maxEigenvalue`, `StrongConvexOn`, `ODE.IsNonautDiffInclusionSolFrom`, `ODE.IsAbsolutelyContinuousOn`), and are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

The formalization covers Sections 2–5 of `autosam.tex` (through `\end{document}` at line 1019):

- **Section 2 (Problem formulation & equilibrium)**: orthogonal bearing projections (`projMatrix`), positive definiteness of `M* = ∑ i, ω_i P_{g_i*}`, existence/uniqueness of the Fermat–Weber point (Lemma 1), and its weighted convex-combination / convex-hull characterization.
- **Section 3 (Single-integrator agent)**:
  - *Stationary beacons*: bearing Lyapunov inequalities (Lemmas 2–3, Corollaries 1–2), safe ball `B_R` and acute-angle polyhedral set `C` (Lemma 5, Remarks 1 & 3, Fig. 1), Hessian positive definiteness and strong convexity on `B_R` (Lemma 4), global exponential stability (Theorem 1), robustness against rotation measurement errors in arbitrary dimension and 2D angle condition `|θ| < π / 2` (Theorem 2, Remark 2), and finite-time convergence (Theorem 3).
  - *Moving beacons*: translation equivariance `p*(t) = p*(0) + c(t)`, constant-velocity adaptive PI control (Theorem 4), bounded-velocity Filippov sliding-mode control (Theorem 5), adaptive sliding-mode control (Theorem 6), and sublevel collision avoidance across all four single-integrator laws (Lemma 6). Uniform positive separation from the beacons along collision-free Lipschitz trajectories is proved automatically from `BeaconConfig.SubgradientCondition` (`BeaconSeparation.lean`) without adding artificial distance-floor assumptions.
- **Section 4 (Double-integrator agent)**: stationary PD-like control (Theorem 7) together with global ODE solution existence on safe-ball Lyapunov sublevels (`exists_isDoubleIntegratorSol_stationaryControl`), constant-velocity adaptive PD control (Theorem 8), and time-varying Filippov sliding-mode observer-controller (Theorem 9; while `autosam.tex:763, 772` refers to "uniformly bounded velocity" in prose, `line 763` explicitly sets `‖v*'(t)‖_∞ ≤ η` and Simulation 2c at `line 963` uses `‖v*(t)‖_∞ = 1 = β` while `‖v*'(t)‖_∞ = 1 / 2 < β`, so `tendsto_of_doubleIntegratorBoundedControl` makes `hvStar`, `haStar_cont`, and `haStar_bd` explicit).
- **Section 5 (Simulation configurations)**: `Examples.lean` formalizes the exact 2D 6-beacon (`sim1Config`) and 3D 8-beacon cube (`sim2Config`) configurations, spectra, rotation-error bounds, velocities, accelerations, and joint-hypothesis closed-loop witnesses for Theorems 1–9 and Lemma 6. Numerical ODE integrations and simulation plots in Section 5 are not simulated numerically.

## Formalization Notes

During formalization of `autosam.tex` (`arXiv:2410.18470v1`), the following minor local discrepancies in the printed text were identified, formally refuted under all standing hypotheses using standard Lean axioms, and repaired in the downstream theorems:

1. **Lemma 4 (, Eq. `(18)`, `autosam.tex:355-359`, `arXiv:2410.18470v1`) — Gradient evaluation point in strong convexity**:
   - *Printed statement*: Eq. `(18)` writes $f(\mathbf{p}) - f(\mathbf{q}) \ge \frac{\partial f(\mathbf{p})}{\partial \mathbf{p}}(\mathbf{p} - \mathbf{q}) + \frac{m}{2}\|\mathbf{p} - \mathbf{q}\|^2$ for all $\mathbf{p}, \mathbf{q} \in \mathcal{B}_R$, evaluating the gradient at $\mathbf{p}$ instead of $\mathbf{q}$ (whereas the proof of Theorem 2 at `autosam.tex:379` uses the standard evaluation at $\mathbf{q} = \mathbf{p}^*$).
   - *Counterexample (`Papers.arxiv_2410_18470.BeaconConfig.not_printed_eq18_strongConvexity`, `GeometryBounds.lean`)*: Under all standing hypotheses (`cfg.SubgradientCondition`, `ε < cfg.minEqDist pStar`, `0 < m`), taking $\mathbf{p} = \mathbf{p}^*$ and $\mathbf{q} = \mathbf{p}^* + \frac{R/2}{d_{i_0}^*}(\mathbf{p}_{i_0} - \mathbf{p}^*) \in \mathcal{B}_R$ gives $f(\mathbf{p}^*) - f(\mathbf{q}) \le 0 < \frac{m}{2}(R/2)^2$.
   - *Repair (`GeometryBounds.lean`)*: `BeaconConfig.cost_sub_cost_ge_of_mem_safeBall` and `BeaconConfig.strongConvexOn_cost_safeBall` prove the standard strong convexity inequality with the gradient evaluated at $\mathbf{q}$, supporting Theorem 2 in `SingleIntegratorStationary.lean`.

2. **Theorem 2 (`autosam.tex:363-384`, `arXiv:2410.18470v1`) — Safe-ball invariance and finite-time bound**:
   - *Printed statement & proof*: Theorem 2's qualitative UUB conclusion holds globally for all $\mathbf{p}(0) \in \mathbb{R}^d$ with $\Lambda > 0$ (`BeaconConfig.uub_of_noisyGradControl_global`), generalizing $\mathbf{p}(0) \in \mathcal{B}_R$. However, the proof at `autosam.tex:367-384` applies Lemma 4 on $\mathcal{B}_R$ and asserts the quantitative bound $\|\bm{\delta}(t)\| \le \sqrt{2(1-\Lambda)f(\mathbf{p}^*)/((1-\mu)m\Lambda)}$ within a finite time without ensuring $\mathcal{B}_R$-invariance or $\Lambda < 1$.
   - *Counterexamples (`NoisyGradCounterexamples.lean`)*: On the symmetric 4-beacon square `sqConfig` (`(±1, ±1)`) with `ε = √2 - 1/4`, `m = 1/5`, and collision-free trajectories starting in $\mathcal{B}_R$:
     - `Papers.arxiv_2410_18470.not_safeBall_exp_bound_of_noisyGradControl_without_small_error` and `Papers.arxiv_2410_18470.not_safeBall_uub_of_noisyGradControl_without_small_error` take `Λ = 1/1000 < 1`, `μ = 1/4`, and `p(0) = 0 ∈ B_R`, constructing a collision-free solution reaching `‖p(t)‖ ≥ 900` (exiting $\mathcal{B}_{1/4}$ and exceeding the UUB radius `< 900`).
     - `Papers.arxiv_2410_18470.not_safeBall_uub_of_noisyGradControl_at_one` takes `R_i(t) = I₂`, `Λ = 1`, `μ = 1/4`, and `p(0) = (0, 1/8) ∈ B_R` (satisfying `hsmall`), proving `‖p(t)‖ ≥ (1/8) exp(-8t) > 0` for all `t ≥ 0` so finite-time entry into the zero-radius ball fails when `Λ = 1`.
   - *Repair (`SingleIntegratorStationary.lean`)*: `BeaconConfig.uub_of_noisyGradControl_global` preserves the unconditioned global Theorem 2 statement; `BeaconConfig.exp_bound_of_noisyGradControl_mem_safeBall` and `BeaconConfig.uub_of_noisyGradControl_safeBall` make `hsmall : 2 (1 - Λ) f(p*) / (m Λ) < R²` (and `hΛ_lt : Λ < 1` for finite-time UUB) explicit.

3. **Theorem 3 (, `autosam.tex:473-476, 509, 511`, `arXiv:2410.18470v1`) — Norm comparison direction and settling-time exponent**:
   - *Printed statements*: Line 475 writes $-\sum_{k=1}^d (w_k^2)^{(a+1)/2} \le -d^{(1-a)/2} (\sum_{k=1}^d w_k^2)^{(a+1)/2}$ (reversing Hölder's inequality for $d \ge 2$, $a \in (0, 1)$) and propagates $d^{(1-a)/2}$ into $\dot{V} \le -\kappa V^{(a+1)/2}$ on line 509; line 511 prints the settling-time denominator as $\kappa^{(a+1)/2}(1 - a)$ instead of $\kappa(1 - a)$.
   - *Counterexamples (`FiniteTimeControl.lean`)*: `Papers.arxiv_2410_18470.not_dim_rpow_mul_norm_le_sum_abs_rpow` refutes $(d : \mathbb{R})^{(1-a)/2}\|x\|^{a+1} \le \sum_k |x_k|^{a+1}$ at the coordinate vector $e_0$ for all $d \ge 2$, $a \in (0, 1)$; `Papers.arxiv_2410_18470.not_eq_zero_at_printed_settling_time` constructs the exact solution of $V'(t) = -\kappa V(t)^{(a+1)/2}$ for $\kappa \in (0, 1)$ and proves $0 < V(T_{\text{printed}})$.
   - *Repair (`FiniteTimeControl.lean`)*: `Papers.arxiv_2410_18470.norm_rpow_add_one_le_sum_abs_rpow` establishes $\|x\|^{a+1} \le \sum_k |x_k|^{a+1}$ for $a \in [0, 1]$, and `BeaconConfig.finiteTimeDecayRate` ($\kappa = (\chi h(R))^{(a+1)/2}$) gives the corrected settling-time bound $T_0 = \frac{2 V_0(\mathbf{p}(0))^{(1-a)/2}}{\kappa(1 - a)}$ in `BeaconConfig.finiteTime_of_finiteTimeControl_mem_safeBall`, `BeaconConfig.finiteTime_of_finiteTimeControl_sublevel`, and `BeaconConfig.exists_eq_of_finiteTimeControl`.

4. **Theorem 6 (, `autosam.tex:648-708`, Eq. `(28)`, `arXiv:2410.18470v1`) — Safe-ball invariance / large-gain condition**:
   - *Printed statement*: Theorem 6 asserts convergence to a small neighborhood of $\mathbf{p}^*(t)$ assuming only collision avoidance and $\mathbf{p}(0) \in \mathcal{B}_R$ (while the proof at line 707 notes selecting $k, k_\beta \tau_\beta$ large enough).
   - *Counterexample (`Papers.arxiv_2410_18470.not_uub_of_adaptiveSMC_without_invariance`, `AdaptiveSMCErrata.lean`)*: On `sim1Config` with $k = k_\beta = 1$, $\tau_\beta = 1000$, $\eta_v = 20$, $\bar{\beta} = 30$, $\beta(0) = 1$, $c(0) = 0$, and $\mathbf{p}(0) - c(0) = 0 \in \mathcal{B}_{1/2}$, an exact collision-free Filippov solution has $\|\mathbf{p}(t) - (\mathbf{p}^* + c(t))\| = t \to \infty$.
   - *Repair (`SingleIntegratorAdaptive.lean`)*: `BeaconConfig.uub_of_adaptiveSMC_mem_safeBall` (explicit $\mathbf{p}(t) - c(t) \in \mathcal{B}_R$ invariance) and `BeaconConfig.uub_of_adaptiveSMC_sublevel` (unconditional from $\max(V(0), \tau_\beta \bar{\beta}^2 / (2\varrho)) < \lambda_{\min}(M^*) R^2 / (2(R + \max_i d_i^*))$).

5. **Lemma 6 (, `autosam.tex:710-714`, Eq. `(28)`, `arXiv:2410.18470v1`) — Steady-state gain bound under Eq. `(28)`**:
   - *Printed statement*: Lemma 6 asserts existence of $\alpha > 0$ such that $V(0) \le \alpha$ guarantees collision avoidance under Eq. `(28)`.
   - *Counterexamples (`AdaptiveSMCErrata.lean`)*: Because Eq. `(28)` satisfies $\dot{V} \le -\varrho V + \frac{\tau_\beta}{2}\bar{\beta}^2$ rather than $\dot{V} \le 0$, `Papers.arxiv_2410_18470.not_collisionAvoidance_of_adaptiveSMC_without_eq_bound` shows that without $\tau_\beta \bar{\beta}^2 / (2\varrho) \le \alpha$, trajectories starting with $V(0) = 0 \le \alpha$ for every $\alpha > 0$ escape $\mathcal{B}_{1/2}$ and approach beacon `4`; `Papers.arxiv_2410_18470.exists_collision_of_adaptiveSMC_zero_lyap` constructs a trajectory starting from $V(0) = 0$ that hits beacon `sim1Config.pos 4` at $t_{\text{hit}} = 1 + \sqrt{\log 3}$.
   - *Repair (`CollisionAvoidance.lean`)*: `BeaconConfig.collisionAvoidance_of_adaptiveSMC` includes the steady-state threshold $\tau_\beta \bar{\beta}^2 / (2\varrho) \le \alpha$ alongside $V(0) \le \alpha$.

## Module Structure

- `Papers/arxiv_2410_18470.lean` — Top-level export importing all fourteen modules.
- `Papers/arxiv_2410_18470/Defs.lean` — `BeaconConfig`, bearing geometry, `projMatrix`, `eqProjMatrix` positive definiteness, Lemma 1, convex-hull formula, and `safeBall`.
- `Papers/arxiv_2410_18470/GeometryBounds.lean` — Lemmas 2–5, Corollaries 1–2, Remark 3, Hessian strong convexity, Lemma 4 Eq. `(18)` counterexample, and Lyapunov calculus.
- `Papers/arxiv_2410_18470/BeaconSeparation.lean` — Automatic uniform beacon separation from `SubgradientCondition` and collision avoidance.
- `Papers/arxiv_2410_18470/SingleIntegratorStationary.lean` — Theorem 1, Remark 1, Theorem 2, and Remark 2 (`rot2D`).
- `Papers/arxiv_2410_18470/NoisyGradCounterexamples.lean` — Counterexamples for unguarded Theorem 2 safe-ball invariance, UUB radius, and `Λ = 1` finite-time arrival.
- `Papers/arxiv_2410_18470/FiniteTimeControl.lean` — Theorem 3 global and safe-ball finite-time convergence and Theorem 3 discrepancy disproofs.
- `Papers/arxiv_2410_18470/MovingBeacons.lean` — Moving-beacon translation equivariance and shared Lipschitz/AC lemmas.
- `Papers/arxiv_2410_18470/SingleIntegratorMoving.lean` — Theorems 4 and 5 (constant-velocity PI and bounded-velocity Filippov SMC).
- `Papers/arxiv_2410_18470/SingleIntegratorAdaptive.lean` — Theorem 6 (adaptive sliding-mode control).
- `Papers/arxiv_2410_18470/CollisionAvoidance.lean` — Lemma 6 (sublevel collision avoidance across all four single-integrator controllers).
- `Papers/arxiv_2410_18470/DoubleIntegratorStationary.lean` — Double-integrator dynamics, global ODE existence on safe-ball Lyapunov sublevels, and Theorem 7.
- `Papers/arxiv_2410_18470/DoubleIntegratorMoving.lean` — Theorems 8 and 9 (double-integrator moving-beacon tracking).
- `Papers/arxiv_2410_18470/Examples.lean` — Section 5 Simulation 1 (2D 6-beacon) and Simulation 2 (3D 8-beacon cube) joint-hypothesis witnesses.
- `Papers/arxiv_2410_18470/AdaptiveSMCErrata.lean` — Counterexamples for unguarded Theorem 6 and Lemma 6 under Eq. `(28)`.

## Source-to-Lean Correspondence

| Paper item (`autosam.tex`) | Lean declaration(s) in `Papers.arxiv_2410_18470` |
| :--- | :--- |
| Section 2.1, `projMatrix` (`150-163`) | `BeaconConfig.{disp,distTo,bearing}`, `projMatrix`, `projMatrix_mulVec_eq_zero_iff`, `card_projMatrix_eigenvalues_{one,zero}` |
| Section 2.2, `eq:double` (`173-185`) | `BeaconConfig`, `BeaconConfig.cost`, `IsDoubleIntegratorSol` |
| Lemma 1 (`lem:existence`, `188-202`) | `BeaconConfig.SubgradientCondition`, `BeaconConfig.existsUnique_fermatWeberPoint`, `BeaconConfig.fermatWeberPoint`, `BeaconConfig.fermatWeberPoint_{eq_convexComb,mem_convexHull}` |
| Lemma 2 (`lemma 3`, `252-261`) | `BeaconConfig.{bearingLyap,eqBearingLyap}`, `BeaconConfig.bearingLyap_{nonneg,eq_zero_iff}`, `BeaconConfig.eqBearingLyap_{nonpos,eq_zero_iff}` |
| Lemma 3 (`lemma: boundness_di`, `273-282`) | `BeaconConfig.distTo_le_norm_sub_add_maxEqDist`, `BeaconConfig.norm_sub_sub_maxEqDist_le_distTo`, `BeaconConfig.minEqDist_sub_norm_le_distTo` |
| Corollary 1 (`cor:1a`, `287-294`) | `BeaconConfig.cor1a_bearingLyap_ge`, `quadBoundRoot`, `BeaconConfig.norm_sub_le_quadBoundRoot` |
| Theorem 1 (`309-336`) | `BeaconConfig.gradControl`, `BeaconConfig.norm_sub_le_exp_of_gradControl`, `BeaconConfig.tendsto_of_gradControl` (+ `_fermatWeberPoint_`) |
| Remark 1 (`remark:collision_first_stationary`, `338-342`) | `BeaconConfig.safeRadius`, `BeaconConfig.safeBall`, `BeaconConfig.mem_safeBall_of_gradControl` (+ `_fermatWeberPoint_`) |
| Lemma 4 (`lem:hessian`, `351-361`) | `BeaconConfig.hessianMatrix`, `BeaconConfig.posDef_hessianMatrix_of_ne`, `BeaconConfig.exists_pos_minEigenvalue_hessianMatrix`, `BeaconConfig.strongConvexOn_cost_safeBall`, `BeaconConfig.cost_sub_cost_ge_of_mem_safeBall`, `BeaconConfig.not_printed_eq18_strongConvexity` |
| Theorem 2 (`363-384`) | `BeaconConfig.noisyGradControl`, `BeaconConfig.uub_of_noisyGradControl_global`, `BeaconConfig.exp_bound_of_noisyGradControl_mem_safeBall`, `BeaconConfig.uub_of_noisyGradControl_safeBall` (+ `_fermatWeberPoint_`), `not_safeBall_{exp_bound,uub}_of_noisyGradControl_without_small_error`, `not_safeBall_uub_of_noisyGradControl_at_one` |
| Remark 2 (`387-396`) | `rot2D`, `rot2D_transpose_mul_self`, `rot2D_det`, `minEigenvalue_rot2D_add_transpose`, `posDef_rot2D_add_transpose_iff_abs_lt` |
| Lemma 5 (`lemma: closed region`, `406-409`) | `BeaconConfig.inner_bearing_eqBearing_pos_of_mem_safeBall` |
| Remark 3 & Fig. 1 (`fig:triangle`, `432-440`) | `BeaconConfig.bearingHalfSpace`, `BeaconConfig.bearingCone`, `BeaconConfig.bearingCone_eq_iInter_halfSpace`, `BeaconConfig.convex_bearingCone`, `BeaconConfig.safeBall_subset_bearingCone` |
| Corollary 2 (`co:2`, `442-447`) | `BeaconConfig.co2_bearingLyap_le` |
| Theorem 3 (`thm:finite time`, `458-531`) | `sigPow`, `BeaconConfig.finiteTimeControl`, `BeaconConfig.tendsto_of_finiteTimeControl`, `BeaconConfig.finiteTime_of_finiteTimeControl_{mem_safeBall,sublevel}`, `BeaconConfig.exists_eq_of_finiteTimeControl`, `not_dim_rpow_mul_norm_le_sum_abs_rpow`, `not_eq_zero_at_printed_settling_time` |
| Section 3.2 translation (`533-546`) | `BeaconConfig.translate`, `BeaconConfig.translate_fermatWeberPoint`, `BeaconConfig.hasDerivAt_movingFermatWeberPoint` |
| Theorem 4 (`thm:single_constant_v`, `558-571`) | `BeaconConfig.piLyap`, `BeaconConfig.norm_sub_moving_le_of_piControl`, `BeaconConfig.tendsto_of_piControl` (+ `_fermatWeberPoint_`) |
| Theorem 5 (`thm:bound moving first order`, `580-600`) | `BeaconConfig.filippovSMCControlSet`, `BeaconConfig.norm_sub_moving_le_of_boundedSMC`, `BeaconConfig.tendsto_of_boundedSMC` (+ `_fermatWeberPoint_`) |
| Theorem 6 (`thm:SMC_linkage`, `648-708`) | `BeaconConfig.adaptiveSMCLyap`, `BeaconConfig.adaptiveSMCDecayRate`, `BeaconConfig.uub_of_adaptiveSMC_{mem_safeBall,sublevel}` (+ `_fermatWeberPoint_`), `not_uub_of_adaptiveSMC_without_invariance` |
| Lemma 6 (`collision avoidance`, `710-714`) | `BeaconConfig.quarterSafeThresh`, `BeaconConfig.collisionAvoidance_of_{finiteTimeControl,piControl,boundedSMC,adaptiveSMC,singleIntegratorLaws}` (+ `_fermatWeberPoint_`), `not_collisionAvoidance_of_adaptiveSMC_without_eq_bound`, `exists_collision_of_adaptiveSMC_zero_lyap` |
| Theorem 7 (`thm:1a`, `721-733`) | `BeaconConfig.doubleIntegratorStationaryControl`, `BeaconConfig.doubleIntegratorStationaryLyap`, `BeaconConfig.tendsto_of_doubleIntegratorStationaryControl` (+ `_fermatWeberPoint_`), `BeaconConfig.exists_isDoubleIntegratorSol_{stationaryControl,and_tendsto_stationaryControl,fermatWeberPoint_stationaryControl}` |
| Theorem 8 (`thm:constant_2_order`, `744-760`) | `BeaconConfig.doubleIntegratorConstantVelControl`, `BeaconConfig.doubleIntegratorConstantVelEstimatorRHS`, `BeaconConfig.doubleIntegratorConstantVelLyap`, `BeaconConfig.tendsto_of_doubleIntegratorConstantVelControl` (+ `_fermatWeberPoint_`) |
| Theorem 9 (`thm: moving 2nd order`, `771-785`) | `BeaconConfig.doubleIntegratorBoundedObserverRHS`, `BeaconConfig.doubleIntegratorBoundedFilippovRHS`, `BeaconConfig.doubleIntegratorBoundedLyap`, `BeaconConfig.tendsto_of_doubleIntegratorBoundedControl` (+ `_fermatWeberPoint_`) |
| Section 5 (`810-964`, Simulations 1 & 2) | `sim1Config`, `sim1aAngles`, `sim1bVel`, `sim1cVel`, `sim1cShift`, `sim1a_theorems_nonvacuous`, `sim1b_theorem4_witness`, `sim1c_theorem5_witness`, `sim1c_theorem6_and_lemma6_witness`, `sim2Config`, `sim2bVel`, `sim2cVel`, `sim2cAcc`, `sim2cShift`, `sim2_theorems_nonvacuous` |
