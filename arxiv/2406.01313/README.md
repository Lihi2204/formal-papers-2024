# Formalization of `arXiv:2406.01313v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. All declarations live strictly inside `namespace Papers.arxiv_2406_01313`.

## Formalization Notes

The notes below record six statement and formulation discrepancies observed in the compiled LaTeX source `double.tex` of Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park, and Gaofeng Pan, *3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`). Note that in `double.tex`, the interference-threshold displayed equation (compiled eq. `(9)`, `double.tex:453`) shifts subsequent compiled equation numbers relative to the author label names, and Table II (*List of Simulation Parameters*, encoded in `table1Params`, `double.tex:908-964`) follows Table I (`double.tex:166-244`, with an earlier commented-out notation table at `double.tex:281-331`). Each item below cites the compiled number and `double.tex` line and includes a verified Lean 4 counterexample on canonical and Table II carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean) together with a minimal repair under which the paper's optimization subproblems and Algorithm 1 convergence analysis hold under standard Lean axioms.

---

### 1. Norm/Absolute-Value Kinematic Equations `(10g)` and `(10k)` (`double.tex:471, 475`)

- **Compiled source statements**:
  - Compiled equation `(10g)` (`double.tex:471`) writes `\|\mathbf{q}_B[n+1] - \mathbf{q}_B[n]\| = \delta_t v_{xy}[n]`, comparing a scalar Euclidean norm on the left to a speed scalar on the right rather than matching vector increments. Interpreting the right-hand side with the Euclidean speed norm gives `\|\mathbf{q}_B[n+1] - \mathbf{q}_B[n]\| = \delta_t \|\mathbf{v}_{xy}[n]\|`.
  - Compiled equation `(10k)` (`double.tex:475`) writes `\|z_B[n+1] - z_B[n]\| = \delta_t v_z[n]` (absolute vertical displacement equal to signed vertical velocity times `\delta_t`).
- **Note**:
  - Under `(10k)` literally, any descending slot `z_B[n+1] < z_B[n]` with `\delta_t > 0` forces `v_z[n] > 0` and therefore charges positive vertical climb power `W v_z[n] > 0`, contradicting both the paper's zero-power descent law (`P_{ver}[n] = 0` for `v_z[n] < 0`, `double.tex:432`) and periodic trajectories (`z_B[N] = z_B[1]`) unless the UAV hovers at constant altitude.
  - Under the norm form of `(10g)`, the UAV can reverse horizontal direction (`!₂[336, 187] → !₂[337, 187] → !₂[336, 187]`) while holding constant velocity `!₂[1, 0]` with zero acceleration, violating signed kinematics.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean)):
  - `IsFeasibleP0Literal.vZ_pos_of_descent`, `IsFeasibleP0Literal.verPropPower_pos_of_descent`, and `not_isFeasibleP0Literal_of_descent`.
  - Table II witnesses: `table1DescentState_feasible` (`IsFeasibleP0`) together with `table1DescentState_not_literal` (`¬ IsFeasibleP0Literal`) and `table1DescentState_verPropPower_descent`; and `table1ReversalState_literal_feasible` (`IsFeasibleP0Literal`) together with `table1ReversalState_step1_ne` and `table1ReversalState_not_feasible` (`¬ IsFeasibleP0`).
- **Formalization**: Use signed difference equations `q_B[n+1] - q_B[n] = \delta_t \cdot v_{xy}[n]` and `z_B[n+1] - z_B[n] = \delta_t v_z[n]` in `IsFeasibleP0`, `IsFeasibleP32Convex`, and `IsFeasibleP42`, making all kinematic constraints affine.

---

### 2. Sign Typo in `F_2^{(κ)}[n]` for Constraint `(17b)` (`double.tex:610, 617`)

- **Compiled source statement**: In `(17b)` (`double.tex:610, 617`), the paper asserts `e^{b \phi_{BD}[n]} \ge F_2^{(\kappa)}[n]` with
  $$F_2^{(\kappa)}[n] = e^{b \phi_{BD}^{(\kappa)}[n]} + b e^{-b \phi_{BD}^{(\kappa)}[n]} \left(\phi_{BD}[n] - \phi_{BD}^{(\kappa)}[n]\right).$$
- **Note**: The derivative of `\phi \mapsto e^{b\phi}` at `\phi^{(\kappa)}` is `b e^{+b \phi^{(\kappa)}}`, not `b e^{-b \phi^{(\kappa)}}`. Whenever `b > 0` and `\phi_{BD}^{(\kappa)} \neq 0`, the affine minorant claim fails at `\phi_{BD} = 0`.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean)):
  - `literalF2`, `literalF2_refutes_ineq_at_zero`, `literalF2_refutes_ineq`, and Table II witness `table1_literalF2_witness`.
- **Formalization**: Replace `-b` by `+b` in the derivative factor (`scaF2Corr` in [`SCAInequalities.lean`](Papers/arxiv_2406_01313/SCAInequalities.lean)), for which `scaF2Corr_le_exp` holds unconditionally.

---

### 3. Stray `+` Sign in `F_{3,h}^{(κ)}[n]` for Constraint `(17c)` (`double.tex:611, 618`)

- **Compiled source statement**: In `(17c)` (`double.tex:611, 618`), the paper defines
  $$F_{3,h}^{(\kappa)}[n] = (d_{BD}^{(\kappa)}[n])^{\alpha_h} + \alpha_h (d_{BD}^{(\kappa)}[n])^{\alpha_h - 2} + (\mathbf{q}_B^{(\kappa)}[n] - \mathbf{w}_D)^T (\mathbf{q}_B[n] - \mathbf{q}_B^{(\kappa)}[n]).$$
- **Note**: A stray `+` separates the scalar factor `\alpha_h (d_{BD}^{(\kappa)})^{\alpha_h - 2}` from the inner product, adding a strictly positive constant `\alpha_h (d_{BD}^{(\kappa)})^{\alpha_h - 2} > 0` even at the expansion point `\mathbf{q}_B = \mathbf{q}_B^{(\kappa)}`, where `(17c)` is violated whenever `\alpha_h > 0` and `z_B > 0`.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean)):
  - `literalF3`, `literalF3_refutes_ineq`, and Table II witness `table1_literalF3_witness`.
- **Formalization**: Multiply the coefficient by the inner product (`scaF3Corr` in [`SCAInequalities.lean`](Papers/arxiv_2406_01313/SCAInequalities.lean)), giving exact equality at `\mathbf{q}_B = \mathbf{q}_B^{(\kappa)}` and validity `scaF3Corr_le` for all `\alpha_h \ge 1`.

---

### 4. Reversed Inequality Sign in `(24b)` for `F_7^{(κ)}[n]` (`double.tex:722, 727`)

- **Compiled source statement**: Compiled equation `(24b)` (`double.tex:722`) writes `\arctan(z_B[n] / \|\mathbf{q}_B[n] - \mathbf{w}_D\|) \ge F_7^{(\kappa)}[n]`, where `F_7^{(\kappa)}[n]` (`double.tex:727`) is the first-order Taylor expansion of `z \mapsto \arctan(z / r)` at `z_B^{(\kappa)}[n]`.
- **Note**: For fixed `r = \|\mathbf{q}_B[n] - \mathbf{w}_D\| > 0`, `z \mapsto \arctan(z / r)` is strictly concave on `[0, \infty)`, so its first-order tangent `F_7^{(\kappa)}[n]` is a global **upper** bound rather than a lower bound (`\arctan(z / r) < F_7^{(\kappa)}[n]` for all `z \ge 0` with `z \neq z_B^{(\kappa)}`). Constraint `(25b)` (`\theta_{BD}[n] \ge \frac{180}{\pi} F_7^{(\kappa)}[n]`, `double.tex:735`) remains a valid inner tightening of `(16c)`.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean)):
  - `literalF7`, `arctan_div_lt_literalF7`, and Table II witness `table1_literalF7_witness`.
- **Formalization**: Reverse the direction in `(24b)` to `\arctan(z_B / r) \le F_7^{(\kappa)}` (`arctan_div_le_scaF7` in [`SCAInequalities.lean`](Papers/arxiv_2406_01313/SCAInequalities.lean)), while retaining `(25b)` unchanged (`elevationAngle_le_of_scaF7_le`).

---

### 5. Non-Convexity of `(16c)` in Subproblem `\mathcal{P}_{3.2}` (`double.tex:586, 686, 692`)

- **Compiled source statement**: Subproblem `\mathcal{P}_{3.2}` (`double.tex:682-692`) includes constraint `(16c)` (`double.tex:586`),
  $$\theta_{BD}[n] \ge \frac{180}{\pi} \arctan\!\left(\frac{z_B[n]}{\|\mathbf{q}_B[n] - \mathbf{w}_D\|}\right),$$
  and `double.tex:692` states that `\mathcal{P}_{3.2}` is a convex optimization problem.
- **Note**: For any fixed altitude `z > 0`, `r \mapsto \arctan(z / r)` is convex on `(0, \infty)` and strictly decreasing, while `\mathbf{q}_B \mapsto \|\mathbf{q}_B - \mathbf{w}_D\|` is convex rather than concave. Their composition `\mathbf{q}_B \mapsto \arctan(z / \|\mathbf{q}_B - \mathbf{w}_D\|)` is therefore **not** convex: for `q_1 = w_D + (z, z)` and `q_2 = w_D + (z, -z)`, both `(q_1, \theta(q_1))` and `(q_2, \theta(q_1))` lie in the epigraph, yet their midpoint `(w_D + (z, 0), \theta(q_1))` violates the inequality because `\|q_{mid} - w_D\| = z < \sqrt{2}\,z = \|q_1 - w_D\|`.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean)):
  - `constraint15cSet`, `constraint15cSet_not_convex`, and Table II witness `table1_constraint15cSet_not_convex`.
- **Formalization**: Introduce a positive radial slack variable `r_D[n] > 0` constrained by the affine first-order minorant of `\|\mathbf{q}_B[n] - \mathbf{w}_D\|`:
  $$r_D[n] \le \|\mathbf{q}_B^{(\kappa)}[n] - \mathbf{w}_D\| + \frac{(\mathbf{q}_B^{(\kappa)}[n] - \mathbf{w}_D)^T (\mathbf{q}_B[n] - \mathbf{q}_B^{(\kappa)}[n])}{\|\mathbf{q}_B^{(\kappa)}[n] - \mathbf{w}_D\|}, \qquad \theta_{BD}[n] \ge \frac{180}{\pi} \arctan\!\left(\frac{z_B[n]}{r_D[n]}\right).$$
  Because `r \mapsto \arctan(z_B / r)` is convex on `(0, \infty)`, this yields a genuinely convex inner tightening `IsFeasibleP32Convex` (`convex_feasibleSetP32Convex`, `IsFeasibleP32Convex.to_IsFeasibleP32`) that coincides with `(16c)` at the expansion point (`IsFeasibleP0.to_P32Convex`) and preserves Algorithm 1 feasibility and monotonicity.

---

### 6. Unindexed Slack `x_L[n]` in `(19b)` and `(29)`–`(30)` (`double.tex:641, 646, 798, 806`)

- **Compiled source statement**: Constraint `(19b)` (`double.tex:641, 646`) introduces a single per-slot slack `x_L[n]` (unindexed by user `r`) satisfying `x_L[n] \ge 1 + a e^{ab} e^{-b \theta_{BU_r}[n]}` for all cognitive users `r = 1, \dots, R`, while `(29)`–`(30)` (`double.tex:798, 806`) claim equality `R(\dots) = R^{\mathrm{lb}}(\dots)` at the current iterate `\mathbf{Q}^{(\kappa)}` (step `(a)`).
- **Note**: For `R \ge 2`, whenever an unscheduled user `r_2` lies strictly farther horizontally from the UAV than the scheduled user `r_1`, `(19b)` forces `x_L[n] \ge (P_{BU_{r_2}}^L[n])^{-1} > (P_{BU_{r_1}}^L[n])^{-1}`. Consequently, step `(a)` in `(29)`–`(30)` holds only with strict inequality `R^{\mathrm{lb}} < R`, which permits the unindexed surrogate objective to strictly increase on a trajectory move that strictly decreases the true lower-bound rate `\bar{\Phi}`.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean)):
  - `shared_xL_strict_gap_of_farther_user`, `table1_hover_shared_xL_strict_gap`, `shared_xL_surrogate_diverges_on_table1_values`, and `table1_shared_xL_surrogate_diverges` (concrete Table II move from `(336, 187)` to `(241, 153)` at `z = 30` with user `r = 2` scheduled, where the unindexed surrogate increases while the true LoS rate decreases).
- **Formalization**: Index the LoS inverse-probability slack by both user and slot (`x_{r,L}[n]`), matching `t_{r,L}[n]` in `(19d)`. At `(q_B^{(\kappa)}, z_B^{(\kappa)})`, setting `x_{r,L}^{(\kappa)}[n] = (P_{BU_r}^L[n])^{-1}` restores exact equality in `p32ObjLB_canonical_self` (`IsFeasibleP0.to_P32Convex`, `IsFeasibleP0.to_P42`) and proves `(27)`–`(31)`.

---

### Additional Regularity, Subproblem, and Appendix Notes

- **Ground-node avoidance regularity (`TrajAvoidsUsers`, `Defs.lean:395-397`)**: Makes explicit the implicit condition `\mathbf{q}_B[n] \neq \mathbf{w}_{U_r}, \mathbf{w}_D` for all `n, r` so that `(1a)`–`(1b)` elevation angles `\arctan(z_B[n] / \|\mathbf{q}_B[n] - \mathbf{w}_X\|)` avoid `0`-denominator singularities and the horizontal SCA gradients (`F_4`, `F_5`, `r_D`) and vertical bound `F_7` remain differentiable (`IsFeasibleP32Convex.qB_ne_wD`, `IsAlg1Sequence.avoidsUsers`).
- **Algorithm 1 Step 3/4 formulation (`IsAlg1Step3`, `IsAlg1Step4`, `AlgorithmConvergence.lean:243-257, 334-346`)**: Explicitly updates the elevation-angle block `\mathbf{\Theta}` via `(1a)`–`(1b)` in Step 3 (`(29)`) as well as Step 4 (`(30)`) so every intermediate iterate remains `\mathcal{P}_0`-feasible, and models Step 3 and Step 4 via any non-decreasing feasible iterate of `\mathcal{P}_{3.2}` (`IsFeasibleP32Convex`) and `\mathcal{P}_{4.2}` (`IsFeasibleP42`), generalizing exact maximization (which is proved to satisfy both predicates via `IsAlg1Step3.of_optimal_P32Convex` and `IsAlg1Step4.of_optimal_P42`).
- **Appendix A intermediate bound (`(34)`, `double.tex:1067`)**: The intermediate lower-bound substitution omits a factor of `2` from `2 \log_2(1 + A/y) \ge 2 A \log_2(e) / (y + A)` before subtracting the cross term; [`LogRateConvexity.lean`](Papers/arxiv_2406_01313/LogRateConvexity.lean) proves the sharper `(3y + A)` numerator and deduces the final `(34)` inequality (`logRateHessian_det_ge`).

## Source & Attribution

- **Title**: *3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS Channel*
- **Author(s)**: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park, Gaofeng Pan
- **Copyright**: Copyright © 2024 Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park, Gaofeng Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01313 (`arXiv:2406.01313v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Formalized results**: Every mathematical definition, optimization formulation, convexity theorem, successive convex approximation (SCA) bound, subproblem reformulation, and convergence proof in Sections II–IV and Appendix A of `double.tex` (`arXiv:2406.01313v1`) is proved under standard Lean axioms:
  - System model, PLoS elevation-angle channel, rotary-wing horizontal/vertical propulsion power, cognitive interference threshold, problem $\mathcal{P}_0$, global rate upper bound, and a full Table II (*List of Simulation Parameters*) feasibility witness ([`SystemModel.lean`](Papers/arxiv_2406_01313/SystemModel.lean)).
  - Lemma 1 and Appendix A Hessian positive-semidefiniteness proof of joint convexity for $f(x, y) = \frac{1}{x} \log_2(1 + A/y)$ on $(0, \infty)^2$ and the inverse-product interference kernel $1/(p t)$ ([`LogRateConvexity.lean`](Papers/arxiv_2406_01313/LogRateConvexity.lean)).
  - All SCA first-order supporting-hyperplane inequalities (`F_1`, repaired `F_2`, repaired `F_{3,h}`, `F_4`, `F_5`, `F_6`, `F_7`, horizontal induced-power slack $\lambda_B$, and `rateSlackTaylor`), joint convexity/concavity certificates, and slack conservativeness proofs ([`SCAInequalities.lean`](Papers/arxiv_2406_01313/SCAInequalities.lean)).
  - Subproblems $\mathcal{P}_{1.1}$ (LP relaxation and global optimality of binary scheduling `bestBinarySchedule`) and $\mathcal{P}_{2.1}$ (convex transmit-power optimization and existence of an optimal power vector by compactness) ([`SubproblemSchedulingPower.lean`](Papers/arxiv_2406_01313/SubproblemSchedulingPower.lean)).
  - Subproblems $\mathcal{P}_{3.1} \to \mathcal{P}_{3.2}$ (both literal `IsFeasibleP32` and convexified `IsFeasibleP32Convex` with radial slack $r_D$ repairing `(16c)` at `double.tex:586`) and $\mathcal{P}_{4.1} \to \mathcal{P}_{4.2}$ (`IsFeasibleP42`), including step `(a)` canonical slack feasibility and step `(c)` $\mathcal{P}_0$-feasibility preservation ([`SubproblemTrajectory.lean`](Papers/arxiv_2406_01313/SubproblemTrajectory.lean)).
  - Algorithm 1 iterative monotonicity `(27)`–`(31)`, feasibility invariance, convergence to a finite limit bounded by $\log_2(1 + P_B^{\max}\gamma / H_{\min}^{\alpha_L})$, finite-step $\varepsilon$-termination, general sequence existence, and a concrete strictly improving trajectory on the Table II parameters ([`AlgorithmConvergence.lean`](Papers/arxiv_2406_01313/AlgorithmConvergence.lean)).
- **Source discrepancies & repairs**: Six typographical/formulation discrepancies found in `double.tex` (`arXiv:2406.01313v1`) have compiling counterexamples on general and Table II parameters in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean) and are documented with their amended formulations in `## Formalization Notes`.
- **Non-theorem content**: Section V numerical benchmark plots (Figs. 2–6, generated via CVX in simulation) and the textbook interior-point complexity remark $O(N^{3.5}\log(1/\varepsilon))$ (`double.tex:820`) are empirical/complexity remarks rather than proved mathematical theorems; the Table II simulation parameters themselves (`double.tex:908-964`, completed with standard rotary-wing propulsion constants from `[14]`) are encoded in `table1Params` and verified in feasibility, counterexample, and strict-improvement witnesses.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_01313/Defs.lean) | Secs. II–III (`(1a)`–`(10m)`) | `SystemParams`, `SystemParams.Physical`, `CRNState`, `elevationAngle`, `losProb`, `losChannelGain`, `nlosChannelGain`, `avgRateLB`, `IsFeasibleP0`, `IsFeasibleP0Literal`, `TrajAvoidsUsers` |
| [`SystemModel.lean`](Papers/arxiv_2406_01313/SystemModel.lean) | Secs. II–III, Fig. 1, Table II | `losProb_strictMono`, `avgRateLB_le_avgExpectedRate`, `IsFeasibleP0.avgRateLB_le_upperBound`, `table1Params`, `table1HoverState`, `exists_table1_feasible_p0` |
| [`LogRateConvexity.lean`](Papers/arxiv_2406_01313/LogRateConvexity.lean) | Lemma 1, App. A (`(32)`–`(34)`) | `logRateKernel2D`, `logRateGrad`, `logRateHessian`, `logRateHessian_det_ge`, `convexOn_logRateKernel2D`, `rateSlackTaylor_le`, `convexOn_invMulKernel2D` |
| [`SCAInequalities.lean`](Papers/arxiv_2406_01313/SCAInequalities.lean) | Secs. IV-C–IV-D (`(14)`–`(25)`) | `canonicalLambdaB`, `lambdaScaRHS_le`, `scaF1_le_exp`, `scaF2Corr_le_exp`, `scaF3Corr_le`, `scaArctanHorTaylor_le_arctan`, `scaF6_le`, `arctan_div_le_scaF7`, `interference_le_of_slacks`, `rateSlackTaylor_le_slotRateLB` |
| [`SubproblemSchedulingPower.lean`](Papers/arxiv_2406_01313/SubproblemSchedulingPower.lean) | Secs. IV-A–IV-B (`P_{1.1}`, `P_{2.1}`) | `IsFeasibleP11`, `convex_feasibleSetP11`, `bestBinarySchedule`, `bestBinarySchedule_optimal_P11`, `IsFeasibleP21`, `concaveOn_avgRateLB_pB`, `convex_feasibleSetP21`, `table1_P11_witness`, `table1_P21_witness` |
| [`SubproblemTrajectory.lean`](Papers/arxiv_2406_01313/SubproblemTrajectory.lean) | Secs. IV-C–IV-D (`P_{3.2}`, `P_{4.2}`) | `p32ObjLB`, `IsFeasibleP32`, `IsFeasibleP32Convex`, `convex_feasibleSetP32Convex`, `IsFeasibleP0.to_P32Convex`, `IsFeasibleP32Convex.to_IsFeasibleP0`, `IsFeasibleP42`, `convex_feasibleSetP42`, `subproblemTrajectory_witness` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2406_01313/ErrataCounterexamples.lean) | `double.tex` formalization notes witnesses | `not_isFeasibleP0Literal_of_descent`, `table1DescentState_not_literal`, `table1ReversalState_not_feasible`, `literalF2_refutes_ineq`, `literalF3_refutes_ineq`, `arctan_div_lt_literalF7`, `constraint15cSet_not_convex`, `table1_shared_xL_surrogate_diverges` |
| [`AlgorithmConvergence.lean`](Papers/arxiv_2406_01313/AlgorithmConvergence.lean) | Sec. IV-E (`(27)`–`(31)`, Alg. 1) | `IsAlg1Step1`, `IsAlg1Step2`, `exists_optimal_P21`, `IsAlg1Step3`, `IsAlg1Step4`, `IsAlg1FullIteration.feasible_and_monotone`, `IsAlg1Sequence.converges`, `IsAlg1Sequence.terminates_within_tol`, `table1_alg1_strict_improvement_witness` |
