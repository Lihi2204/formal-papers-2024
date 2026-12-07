# Formalization of `arXiv:2412.03678` — Robust Control Barrier Function Design for High Relative Degree Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four statement discrepancies identified in the compiled LaTeX source
`root.tex` (`arXiv:2412.03678`, 2024-12-04) during formalization,
together with machine-checked counterexamples and amended formulations.

### 1. Missing exponent in the disturbance Lie-derivative norm (Eq. (49), line 423)

- **Source location**: `root.tex`, Section 6.2, line 423 (Eq. (49)).
- **Note**: Equation (49) states
  `\|L_p h_1(\mathbf{x})\| = 4(x - x_d)^2 + 4(y - y_d)^2`,
  omitting the square on the left-hand side. Because
  `L_p h_1(\mathbf{x}) = [-2(x - x_d), -2(y - y_d)]`, its Euclidean operator norm is
  `\|L_p h_1(\mathbf{x})\| = 2 \sqrt{(x - x_d)^2 + (y - y_d)^2}`, whereas
  `4(x - x_d)^2 + 4(y - y_d)^2` equals `\|L_p h_1(\mathbf{x})\|^2` (which is the quantity used in
  `\delta_1(\mathbf{x}) = \sqrt{\varepsilon_1 + \|L_p h_1(\mathbf{x})\|^2}` and in the Appendix
  formulas on lines 476–482).
- **Machine-checked witness**: `Papers.arxiv_2412_03678.not_norm_lieDerivMap_bicycleP_bicycleH1_eq_sq` in
  `UnicycleKinematics.lean` and `Papers.arxiv_2412_03678.errata_bicycle_Lph_discrepancy` in `ErrataWitnesses.lean`
  evaluate both sides at the safe interior state `z = (1, 0, 0, 0, 0, 0)` with `r = 1 / 2`
  (`h₁(z) = 3 / 4 > 0`, `Papers.arxiv_2412_03678.IsBarrierCandidate`, `Papers.arxiv_2412_03678.HasNonzeroSafeGradient`), obtaining
  `‖L_p h₁(z)‖ = 2 ≠ 4 = 4(x - x_d)^2 + 4(y - y_d)^2`.
- **Formalized statement**: `Papers.arxiv_2412_03678.norm_sq_lieDerivMap_bicycleP_bicycleH1` and
  `Papers.arxiv_2412_03678.norm_lieDerivMap_bicycleP_bicycleH1` in `UnicycleKinematics.lean`.

### 2. Nominal relative degree does not preserve control authority along the disturbed backstepping chain (Section 5 / Theorem 1, lines 247, 303–305)

- **Source location**: `root.tex`, Section 5, line 247 and
  Theorem 1 (lines 303–305).
- **Note**: Theorem 1 assumes that `h_1` has relative degree `n > 1` (along with
  Assumptions 1–2 and the gain bounds (29)), and asserts that the QP
  (30)–(31) and explicit KKT law (32) guarantee `h_1(x(t)) ≥ 0`
  for all `t ≥ t_0`. In the disturbed backstepping chain (28), however, each step
  subtracts `M δ_{i-1}(x) = M √(ε_{i-1} + ‖L_p h_{i-1}(x)‖²)`. When `L_p h_{i-1}` depends on
  actuated coordinates (`L_g L_p h_{i-1} ≠ 0`), uniform nominal relative degree `n` of `h_1` with
  respect to `u` neither prevents `L_g h_k ≠ 0` for `k < n` nor prevents `L_g h_n = 0`. When
  `L_g h_n(x) = 0` and `η(x, u_0) < 0`, the QP (30)–(31) has an empty feasible
  set and (32) divides by `‖L_g h_n(x)‖² = 0`.
- **Machine-checked witness**: `Papers.arxiv_2412_03678.errata_nominal_relDeg_insufficient_for_robust_chain` in
  `ErrataWitnesses.lean` constructs a smooth `EuclideanSpace ℝ (Fin 2)` system with
  `h₁(z) = z₀`, `f(z) = (z₁ - 10) e₀`, `g(z) u = u₁ e₁`, `p(z) d = z₁ d₀ e₀`, `M = 2`,
  `ε = (3, 1)`, `c = (1, 1 / 100)`, `x₀ = (100, 1)`, `u₀ = 0`, `d = (-2, 0)`. This system
  satisfies `Papers.arxiv_2412_03678.IsBarrierCandidate`, `Papers.arxiv_2412_03678.HasNonzeroSafeGradient`, uniform nominal relative degree
  two everywhere (`L_g h₁ ≡ 0` and `L_g L_f h₁ ≠ 0` everywhere), and `Papers.arxiv_2412_03678.IsRobustInitialGain`,
  yet along `x(t) = (100 - 11 t, 1)` one has `L_g h₂(x(t)) = 0`, `η(x(t), u₀) < 0`, empty QP
  feasible set for all `t ≥ 0`, and `h₁(x(10)) = -10 < 0`.
- **Formalized statement**: `Papers.arxiv_2412_03678.srcbf_backstepping_safety` in `SafetyTheorem.lean` explicitly
  assumes the backstepping chain decoupling and non-degeneracy conditions
  `∀ k < n - 1, L_g h_k(x(t)) = 0` and `L_g h_{n-1}(x(t)) ≠ 0` along the closed-loop trajectory
  (alongside existence of the closed-loop trajectory and `C^n` / `C^{n-1}` regularity).

### 3. Singular locus of `L_g h_2` in the simplified bicycle model (Section 6, lines 350, 440–443)

- **Source location**: `root.tex`, Section 6.1, line 350 and
  Section 6.2, lines 440–443 (Eq. (54)).
- **Note**: Section 6.1 states that introducing the state `v` yields a "homogeneous relative
  degree two problem." However, from the Appendix formula (lines 478–479),
  `L_g h_2(x) = [2(x - x_d) cos θ + 2(y - y_d) sin θ, 2 v ((y - y_d) cos θ - (x - x_d) sin θ)]`,
  which vanishes on the safe-set locus `{v = 0 ∧ (x - x_d) cos θ + (y - y_d) sin θ = 0}` even when
  `r > 0`, `h_1 > 0`, and `h_2 > 0`. At such configurations, the QP (54) can be
  infeasible and collision can occur under bounded obstacle velocity `‖d‖ ≤ M`.
- **Machine-checked witness**: `Papers.arxiv_2412_03678.errata_bicycle_singular_locus_infeasible` in
  `ErrataWitnesses.lean` places the 6-state `Papers.arxiv_2412_03678.BicycleState` system (`r = 2`, `M = 1`, `c₁ = 2`,
  `c₂ = 1`, `ε₁ = ε₂ = 1 / 100`) at the safe rest state `z₀ = (0, 3, 0, 0, 0, 0)` where
  `h₁(z₀) = 5 > 0`, `Papers.arxiv_2412_03678.IsRobustInitialGain` holds, and `h₂(z₀) > 0`, with `u₀ = 0` and
  `d = (0, 1)`. Then `L_g h₂(z₀) = 0`, `η(z₀, u₀) < 0`, `Papers.arxiv_2412_03678.robustQPFeasibleSet = ∅` at `z₀`, and
  the trajectory `z(t) = (0, 3, 0, 0, 0, t)` satisfies `h₁(z(2)) = -3 < 0`.
- **Formalized statement**: `Papers.arxiv_2412_03678.lieDerivMap_bicycleG_bicycleH2_ne_zero_of_mem_safeSet`
  (`UnicycleKinematics.lean`) characterizes `L_g h₂ ≠ 0` on `safeSet (bicycleH1 r)` (`r ≠ 0`) as
  `v ≠ 0 ∨ (x - x_d) cos θ + (y - y_d) sin θ ≠ 0`, and
  `Papers.arxiv_2412_03678.bicycle_collision_avoidance_of_nondegenerate` (`UnicycleAvoidance.lean`) assumes `r ≠ 0` and
  that non-singularity condition along the trajectory.

### 4. Equality vs. strict inequality in the chain derivative and integrand typo (Proof of Theorem 1, lines 318, 325, 334)

- **Source location**: `root.tex`, proof of Theorem 1, lines 318,
  325, and 334.
- **Note**: Line 318 writes `\frac{d}{dt} h_j(x(t)) = -c_j h_j(x(t)) + h_{j+1}(x(t))` (and
  line 325 writes the corresponding variation-of-constants equality (38)), whereas because
  `L_p h_j(x) d ≥ -M ‖L_p h_j(x)‖ > -M √(ε_j + ‖L_p h_j(x)‖²) = -M δ_j(x)` strictly whenever
  `M > 0` and `ε_j > 0`, the derivative satisfies a strict inequality `>` rather than `=` (when
  `L_g h_j = 0`). In addition, line 334 contains a typographical exponent `-(c_n + c_{n-1})(t - τ)(τ - t_0)`
  in place of `-c_n (τ - t_0) - c_{n-1}(t - τ)`. Neither affects the monotonicity conclusion
  `\geq 0`.
- **Machine-checked witness**: `Papers.arxiv_2412_03678.strict_chain_ineq_of_pos_eps_pos_distBound` in
  `ErrataWitnesses.lean` proves the strict inequality `-c h(x) + h_{next}(x) < L_{f+gu+pd} h(x)`
  whenever `0 < M`, `0 < ε`, `L_g h(x) = 0`, and `‖d‖ ≤ M`; the repaired `≥` chain bounds are
  formalized in `Papers.arxiv_2412_03678.hasDerivWithinAt_robustBackstepChain_lt` (`SafetyTheorem.lean`) and
  `Papers.arxiv_2412_03678.variation_of_constants_le_of_hasDerivWithinAt` (`Comparison.lean`).

## Source & Attribution

- **Title**: *Robust Control Barrier Function Design for High Relative Degree Systems: Application to Unknown Moving Obstacle Collision Avoidance*
- **Authors**: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić
- **Copyright**: Copyright © 2024 Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2412.03678](https://arxiv.org/abs/2412.03678) (`arXiv:2412.03678v1`, 2024-12-04; staged TeX source at `root.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2412.03678.lean` and `Papers/arxiv-2412.03678/*.lean`), and `README.md` constitute an AI-generated formalization adapted from the source preprint, translating its definitions, backstepping chains, QP-KKT controllers, safety theorems, and kinematic obstacle-avoidance formulas into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Umbrella Target**: `Papers.arxiv_2412_03678` (`Papers/arxiv-2412.03678.lean`).
- **Dependencies**: Built over `Mathlib`, `TauCeti` (`TauCeti.Dynamics.Flow.OfLipschitz`, `TauCeti.Analysis.ODE.GlobalSolution`), and `PaperLib` (`PaperLib.Analysis.ODE.ControlBarrier`, `PaperLib.Analysis.ODE.GlobalRay`, `PaperLib.Analysis.ODE.LyapunovComparison`).
- **Formalization Scope**:
  - Every mathematical definition, assumption, backstepping chain, quadratic-program KKT characterization, closed-loop forward-invariance theorem, augmented simplified bicycle Lie-derivative identity, and simulation initial-condition/disturbance verification from Sections 2–6 and the Appendix of `root.tex` is formalized in full generality (using real normed/Hilbert state, control, and disturbance spaces for Sections 2, 4, and 5, and `EuclideanSpace ℝ (Fin 5)` / `EuclideanSpace ℝ (Fin 6)` / `EuclideanSpace ℝ (Fin 2)` for Sections 3 and 6).
  - Theorem 1 and the Section 6 collision avoidance theorem explicitly state the relative-degree decoupling/non-vanishing conditions on the disturbed backstepping chain (`L_g h_k = 0` for `k < n - 1` and `L_g h_{n-1} ≠ 0`, or geometric radius `r ≠ 0` plus kinematic non-singularity `v ≠ 0 ∨ (x - x_d) cos θ + (y - y_d) sin θ ≠ 0`), trajectory existence, and regularity needed for QP feasibility and invariance; see `## Formalization Notes` for machine-checked counterexamples when those hypotheses are omitted.
  - The empirical numerical simulation curves and event timestamps reported in Section 6.3 (Figures 1–2) are outside deductive formalization scope, while the exact simulation parameters, initial safe-set/gain conditions, unit-speed obstacle velocity bound, non-vanishing initial control authority, and conditional closed-loop collision-avoidance theorem are formally verified.

## Highlights

- **Smooth Robust CBF Framework (`Defs.lean`)**: Formalizes Lie derivatives `Papers.arxiv_2412_03678.lieDeriv` and `Papers.arxiv_2412_03678.lieDerivMap`, Riesz dual transpose `Papers.arxiv_2412_03678.lieDerivDual`, barrier candidates `Papers.arxiv_2412_03678.IsBarrierCandidate` (guarded via `EReal` extrema), `Papers.arxiv_2412_03678.IsExtendedClassKInf`, `Papers.arxiv_2412_03678.IsControlBarrier`, `Papers.arxiv_2412_03678.IsRobustControlBarrier`, smooth norm regularization `Papers.arxiv_2412_03678.smoothRegNorm` (`√(ε + ‖L_p h(x)‖²)`), `Papers.arxiv_2412_03678.IsSmoothRobustControlBarrier`, `C^m` smoothness preservation on real Hilbert disturbance spaces, and the implication chain `sRCBF → RCBF → CBF` for `M ≥ 0`.
- **Backstepping Chains & KKT Optimality (`Backstepping.lean`)**: Formalizes both nominal (`Papers.arxiv_2412_03678.nominalBackstepChain`, `Papers.arxiv_2412_03678.IsNominalInitialGain`, `Papers.arxiv_2412_03678.nominalCBFControlLaw`) and robust (`Papers.arxiv_2412_03678.robustBackstepChain`, `Papers.arxiv_2412_03678.IsRobustInitialGain`, `Papers.arxiv_2412_03678.sRCBFControlLaw`) chains for arbitrary order `n`, proves `C^{n-k}` regularity propagation, proves positivity of every initial chain value from the gain thresholds, and establishes feasibility, global minimum-norm optimality (`IsMinOn`), uniqueness, and off-singularity continuity of the explicit KKT override law.
- **Closed-Loop Safety & Global Trajectory Witnesses (`Comparison.lean`, `SafetyTheorem.lean`)**: Establishes right-derivative lower exponential comparison and variation-of-constants lower bounds, proves Theorem 1 (`Papers.arxiv_2412_03678.srcbf_backstepping_safety`) by backward strong induction, bridges to `ODE.IsGlobalODESolutionIci` and `ODE.IsForwardInvariantOn`, proves Cauchy–Lipschitz global existence and uniqueness (`Papers.arxiv_2412_03678.existsUnique_srcbf_closedLoop_safety`), and constructs an explicit `EuclideanSpace ℝ (Fin 2)` trajectory along which the KKT safety override (`η < 0`) remains active for all `t ≥ 0`.
- **Kinematic Unicycle & Simplified Bicycle Collision Avoidance (`UnicycleKinematics.lean`, `UnicycleAvoidance.lean`)**: Formalizes the 5-state kinematic unicycle (showing `u_θ` has zero coefficient in the first derivative of the Euclidean barrier), formalizes the 6-state augmented simplified bicycle model, derives all Appendix Lie derivatives (`L_f h₂`, `L_g h₂`, `L_p h₂`) directly from `HasFDerivAt`, characterizes the exact `L_g h₂ = 0` singular locus, proves collision avoidance via a first-exit `sInf` argument (`Papers.arxiv_2412_03678.bicycle_collision_avoidance_of_nondegenerate`), verifies the Section 6.3 simulation configuration (`Papers.arxiv_2412_03678.isRobustInitialGain_simInit`, `Papers.arxiv_2412_03678.norm_simObstacleDist`), and exhibits a concrete global closed-loop collision-free trajectory on `Papers.arxiv_2412_03678.BicycleState`.

## Module Architecture

| Module | Role & Source Coverage |
|:--- |:--- |
| `Defs.lean` | Section 2, Eqs. (1)–(7), Definitions 1–4, Assumption 1 gradient predicate, smooth regularization `\delta_k`, `C^m` smoothness, `sRCBF → RCBF → CBF`, and `EuclideanSpace ℝ (Fin 2)` witnesses. |
| `Comparison.lean` | Right-derivative lower exponential comparison, variation-of-constants lower inequalities and equalities (Eqs. (38), (39)), backward positivity steps, time-shift bridges to `ODE.IsGlobalODESolutionIci`, and active/sharpness scalar witnesses. |
| `Backstepping.lean` | Section 4 nominal chain, initial gains, and QP; Section 5 robust chain (Eqs. (27)–(28)), initial gains (Eq. (29)), `C^m` propagation, and KKT optimality/uniqueness/continuity of Eq. (32). |
| `SafetyTheorem.lean` | Section 5 Theorem 1 chain inequalities, variation-of-constants bounds, backward induction (`Papers.arxiv_2412_03678.srcbf_backstepping_safety`), nominal specialization, `ODE.IsForwardInvariantOn` bridge, Cauchy–Lipschitz global existence/safety, and active `η < 0` trajectory witness. |
| `UnicycleKinematics.lean` | Section 3 5-state unicycle mixed relative degree obstruction; Section 6.1–6.2 6-state augmented simplified bicycle model, exact `h₁`/`h₂` Fréchet derivatives, Appendix `L_f h₂`/`L_g h₂`/`L_p h₂` identities, repaired Eq. (49), and control-authority characterization. |
| `UnicycleAvoidance.lean` | Section 6.2–6.3 bicycle collision avoidance (`Papers.arxiv_2412_03678.bicycle_collision_avoidance_of_nondegenerate`), simulation parameter/disturbance verification (`Papers.arxiv_2412_03678.simInit`, `Papers.arxiv_2412_03678.simObstacleDist`, `Papers.arxiv_2412_03678.bicycle_sim_collision_avoidance`), and global `Papers.arxiv_2412_03678.BicycleState` trajectory witness. |
| `ErrataWitnesses.lean` | Machine-checked counterexamples and formalization notes on genuine `EuclideanSpace` carriers for the four statement discrepancies documented in `## Formalization Notes`. |
