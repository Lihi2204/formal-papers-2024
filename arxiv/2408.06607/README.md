# Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD (`arXiv:2408.06607v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the mathematical framework, spectral stability
guarantees, Polyflow lifting theory, multi-step rollout loss, Koopman Model Predictive Control
(KMPC) convexity, and benchmark dynamical systems from Sakib and Pan (`arXiv:2408.06607v6`).

## Formalization Notes

**Paper:** *Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD*
**Authors:** Shahriar Akbar Sakib, Shaowu Pan
**Source:** `arXiv:2408.06607v6` (https://arxiv.org/abs/2408.06607v6)

None.

## Source & Attribution

- **Title:** Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD
- **Author(s):** Shahriar Akbar Sakib, Shaowu Pan
- **Copyright:** Copyright © 2025 Shahriar Akbar Sakib, Shaowu Pan (retained under the source
  license)
- **Source:** https://arxiv.org/abs/2408.06607v6 (`arXiv:2408.06607v6`, August 22, 2025)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original source paper is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0
  International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2408_06607.lean` and
  `Papers/arxiv_2408_06607/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the `arXiv:2408.06607v6` preprint, translating its
  mathematical definitions, equations, and theoretical guarantees into machine-checked Lean 4
  declarations and proofs. No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope & Mathematical Summary

Every mathematical definition, equation, spectral stability claim, and convex optimization property
in the compiled preprint (`root.tex`) is formalized in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
megatheorems:

- **Controlled Koopman Operator & Lifted Predictors (Section II.A–B):**
  Extended state-control space `(Fin n → ℝ) × (ℕ → Fin m → ℝ)` with left shift
  `Papers.arxiv_2408_06607.leftShift`, extended transition `Papers.arxiv_2408_06607.extendedDynamics`, and Koopman
  composition operator `Papers.arxiv_2408_06607.controlledKoopmanOp` (reusing
  `Dynamics.Semigroup.discreteKoopmanOp`), proving linearity, multiplicativity, and `k`-step
  trajectory composition (`controlledKoopmanOp_iterate`). Formalizes the finite-dimensional lifted
  linear predictor `Papers.arxiv_2408_06607.liftedLinearState` / `Papers.arxiv_2408_06607.liftedLinearOutput` (reusing
  `Matrix.controlTrajectory` with exact variation-of-constants expansion
  `liftedLinearState_eq_pow_add_sum`) and the bilinear realization `Papers.arxiv_2408_06607.bilinearState` /
  `Papers.arxiv_2408_06607.bilinearOutput` (`bilinearState_zero_control`).
- **Polyflow Basis, EDMD Loss & Multi-Step Rollout Loss (Section II.C–F):**
  Known-dynamics Polyflow lifting `Papers.arxiv_2408_06607.polyflowLift` (`eq:polyflow`) and learned
  recursive lifting `Papers.arxiv_2408_06607.recursivePolyflowLift` (`eq:unknown_recursive`) into
  `Fin N × Fin n → ℝ`, canonical state-recovery projection `Papers.arxiv_2408_06607.polyflowReadout`
  (`polyflowReadout_mulVec_polyflowLift`), Krylov/Hankel block-shift identity
  `polyflowLift_zeroInput_shift`, exact finite-dimensional Koopman closure
  `polyflowLift_exact_linear_embedding`, and exact linear-system lifting
  `polyflowLift_linear_dynamics`. Formalizes the one-step EDMD objective
  `Papers.arxiv_2408_06607.oneStepEdmdLoss` (`eq:one-step loss`) and multi-step rollout objective
  `Papers.arxiv_2408_06607.rolloutLoss` (`eq:optimization_with_roll-out`), proving nonnegativity, exact
  `R = 1` reduction (`rolloutLoss_one_eq_oneStepEdmdLoss`), exact zero-loss characterization
  (`rolloutLoss_eq_zero_of_exact_lifted`), and monotonicity in the rollout horizon `R` underlying
  the progressive curriculum rollout schedule (`rolloutLoss_mono`).
- **Stabilized Dissipative Koopman Parameterization & Spectral Stability (Section II.G, V.A):**
  Continuous-time dissipative generator
  $\tilde{A} = Q - Q^\top + \mathrm{diag}(-\sigma_1^2, \dots, -\sigma_{\tilde{n}}^2)$
  (`Papers.arxiv_2408_06607.dissipativeGenerator`), discrete-time exponential
  $\hat{A} = \exp(\Delta t \cdot \tilde{A})$ (`Papers.arxiv_2408_06607.dissipativeDiscreteBase`), and
  similarity-transformed Koopman matrix $A = P \hat{A} P^{-1}$
  (`Papers.arxiv_2408_06607.dissipativeKoopmanMatrix`). Proves:
  - Closed left half-plane eigenvalue containment $\mathrm{Re}(\lambda) \le 0$
    (`re_eigenvalue_dissipativeGenerator_le_zero`) and strict Hurwitz stability
    $\mathrm{Re}(\lambda) < 0$ (`isHurwitzStable_dissipativeGenerator`) when every $\sigma_i \ne 0$.
  - Discrete-time unit-disk eigenvalue bounds $|\mu| \le 1$ for $\Delta t \ge 0$
    (`norm_eigenvalue_dissipativeKoopmanMatrix_le_one`) and strict unit-disk containment $|\mu| < 1$
    for $\Delta t > 0$, $\sigma_i \ne 0$ (`norm_eigenvalue_dissipativeKoopmanMatrix_lt_one`).
  - Spectral radius bounds $\rho(A) \le 1$ (`spectralRadius_dissipativeKoopmanMatrix_le_one`) and
    $\rho(A) < 1$ (`spectralRadius_dissipativeKoopmanMatrix_lt_one`).
  - Euclidean contraction $\|\hat{A}\|_2 \le 1$ (`l2OpNorm_dissipativeDiscreteBase_le_one`),
    uniform rollout power bound $\|A^k\|_2 \le \|P\|_2 \|P^{-1}\|_2$
    (`l2OpNorm_pow_dissipativeKoopmanMatrix_le`), discrete-time asymptotic Schur stability
    (`isSchurStable_dissipativeKoopmanMatrix`), and nontrivial `Fin 2` witnesses contrasting
    dissipative vs. unconstrained Koopman matrices (`dissipative_fin_two_witness`,
    `unconstrained_unstable_witness`).
- **Koopman Model Predictive Control (Section I, II.H):**
  Finite-horizon quadratic tracking objective `Papers.arxiv_2408_06607.kmpcCost` and box-constrained
  state/input feasible set `Papers.arxiv_2408_06607.kmpcFeasibleSet` (`eq:mpc_cost`), proving convexity of
  the feasible set (`convex_kmpcFeasibleSet`), nonnegativity and convexity of the KMPC objective
  for positive-semidefinite weight matrices (`kmpcCost_nonneg`, `convexOn_kmpcCost`), and strict
  convexity under positive-definite control penalty (`strictConvexOn_kmpcCost`).
- **Benchmark Systems & Normalized Trajectory Error (Section III.A–B):**
  Autonomous Van der Pol oscillator `Papers.arxiv_2408_06607.vanDerPolField` with its RK4 discretization
  `Papers.arxiv_2408_06607.vanDerPolRK4Step` (reusing `rk4Step`), controlled CartPole system
  `Papers.arxiv_2408_06607.cartPoleField` with denominator positivity `cartPoleDenom_pos`, upright and
  downward equilibria, and RK4 discretization `Papers.arxiv_2408_06607.cartPoleRK4Step`, and the normalized
  Frobenius error `Papers.arxiv_2408_06607.normalizedFrobeniusError` (`\|\hat{X} - X\|_F / \|X\|_F`) with
  nonnegativity, zero characterization, scale invariance, and triangle inequality.

**Out-of-scope empirical content:** Neural-network training experiments with Adam/SOAP/L-BFGS and
cyclic learning-rate schedules, black-box Gymnasium/panda-gym simulator environments (Mountain Car,
Lunar Lander, Panda robot), GPU timing/memory benchmark tables, iterative closed-loop empirical
trajectories, and ablation study plots in Sections III.C–F, IV, and V.B–E are empirical numerical
studies with no formal theorem statements.

## Section-to-Module Mapping

| Paper section (`root.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II.A–F, II.H (`eq:nonlinear_system` – `eq:optimization_with_roll-out`, `eq:mpc_cost`) | `Papers.arxiv_2408_06607.Framework` | `leftShift`, `extendedDynamics`, `controlledKoopmanOp`, `controlledKoopmanOp_iterate`, `liftedLinearState`, `liftedLinearOutput`, `bilinearState`, `polyflowLift`, `recursivePolyflowLift`, `polyflowReadout_mulVec_polyflowLift`, `polyflowLift_exact_linear_embedding`, `oneStepEdmdLoss`, `rolloutLoss`, `rolloutLoss_one_eq_oneStepEdmdLoss`, `rolloutLoss_mono`, `kmpcCost`, `kmpcFeasibleSet`, `convex_kmpcFeasibleSet`, `convexOn_kmpcCost`, `strictConvexOn_kmpcCost` |
| Section II.G (`sec:stabilized_formulation`), Section V.A | `Papers.arxiv_2408_06607.StabilizedKoopman` | `dampingDiagonal`, `dissipativeGenerator`, `dissipativeDiscreteBase`, `dissipativeKoopmanMatrix`, `re_eigenvalue_dissipativeGenerator_le_zero`, `isHurwitzStable_dissipativeGenerator`, `norm_eigenvalue_dissipativeKoopmanMatrix_le_one`, `norm_eigenvalue_dissipativeKoopmanMatrix_lt_one`, `spectralRadius_dissipativeKoopmanMatrix_le_one`, `spectralRadius_dissipativeKoopmanMatrix_lt_one`, `l2OpNorm_dissipativeDiscreteBase_le_one`, `l2OpNorm_pow_dissipativeKoopmanMatrix_le`, `isSchurStable_dissipativeKoopmanMatrix`, `dissipative_fin_two_witness`, `unconstrained_unstable_witness` |
| Section III.A–B (Van der Pol, CartPole, normalized Frobenius error) | `Papers.arxiv_2408_06607.Benchmarks` | `vanDerPolField`, `vanDerPolRK4Step`, `cartPoleDenom_pos`, `cartPoleField`, `cartPoleRK4Step`, `normalizedFrobeniusError`, `normalizedFrobeniusError_eq_zero_iff`, `normalizedFrobeniusError_smul`, `normalizedFrobeniusError_triangle` |
| Umbrella export | `Papers.arxiv_2408_06607` | Re-exports all three submodules |
