# Coupled Degrade-and-Fire Oscillators with Common Activator (`arXiv:2405.07752v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits in populations of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms or external assumptions.

## Source & Attribution

- **Title**: *Feedback-delay dependence of the stability of cluster periodic orbits in populations of degrade-and-fire oscillators with common activator*
- **Author(s)**: Bastien Fernandez, Matteo Tanzi
- **Copyright**: Copyright © 2024 Bastien Fernandez, Matteo Tanzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07752 (`arXiv:2405.07752v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every numbered definition, claim, lemma, proposition, theorem, and corollary in `DFOscillatorsCommonActivator.tex` (`arXiv:2405.07752v1`) is formalized in `Papers.arxiv_2405_07752` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with sharp repairs and explicit counterexamples for five source discrepancies (see `## Formalization Notes` below). In Section 4.5, Lemma 4.5(ii) and Corollary 4.6 are proved in full generality for all `N ≥ 2` (and Lemma 4.5 without assuming `(CONDORDER)`), in addition to the paper's `N ∈ {2, 3, 4, 5}` statements.
- **Illustrative figures**: Figures `TrajN10Tau0.pdf`, `TrajN10Tau02.pdf` (`TIMESERIES`), and `Figure.pdf` (`Fig:FlowPlusReturnMap`) in `arXiv:2405.07752v1` are numerical trajectory plots and phase-plane/return-map illustrations rather than theorem statements; the underlying analytical equations and results (`F₁`, `(MAINRES)`, `(ODE1)`–`(ODE2)`) are formalized directly.

## Module Architecture (`Papers.arxiv_2405_07752`)

1. **`Papers/arxiv_2405_07752.lean`**: Root module re-exporting all submodules below.
2. **Section 2 — Dynamics, Well-Posedness, Order & Return Maps**:
   - [`Defs.lean`](Papers/arxiv_2405_07752/Defs.lean): Norms (`prefixSupNorm`, `supNormOn`, `supNormShiftDiff`), mean concentration (`meanConc`), variation-of-constants activator operator `phiFlow` (`Eq:EvforA`, `BCKVC`), firing sequence `firingSeq`, and global trajectory predicate `IsDFTrajectory` for `(ODE1)`–`(ODE2)`.
   - [`GlobalExistence.lean`](Papers/arxiv_2405_07752/GlobalExistence.lean): Event-by-event global construction `(dfTrajX, dfTrajA)`, existence/uniqueness (`existsUnique_dfTrajectory`), time-shift semigroup invariance, finite-history congruence for `τ < R`, and invariant-box propagation.
   - [`WellPosedness.lean`](Papers/arxiv_2405_07752/WellPosedness.lean): Backward linear profile `bwdLinearProfile`, threshold `bwdThreshold`, finite-dimensional trajectory `(finDimTrajX, finDimTrajA)`, Claim 2.1 (`claim_finite_dim`), `(DOMAINFN)` (`claim_finite_dim_of_domainFN`), and Claim 2.1 counterexample (`counterexample_claim_finite_dim_interval_tau`).
   - [`Basic.lean`](Papers/arxiv_2405_07752/Basic.lean): Lemma 2.2 (`lemma_attracting_set`, `tendsto_limsup_attractingSet`), uniform `β * A_max`-Lipschitz continuity of `A`, `(CONDORDER)`, sharp Claim 2.3 repairs (`claim_order_of_succ`, `claim_order_of_tau_zero`, `claim_order_of_lipschitz`), `k = 0` counterexample (`counterexample_claim_order_k0`), cyclic order preservation (`firingMap_order_preserved`), and full/finite-dimensional return maps (`S-RETMAP`, `Eq:ReturnMap`).
   - [`Lipschitz.lean`](Papers/arxiv_2405_07752/Lipschitz.lean): Appendix A (`LIPCONT`), uniform return-map Lipschitz continuity independent of `N` and initial data (`lemma_return_map_lipschitz`, `lemma_return_map_lipschitz_exists`).
3. **Section 3 — Synchronized Periodic Orbit (`MAINRES`)**:
   - [`SyncMap.lean`](Papers/arxiv_2405_07752/SyncMap.lean): One-dimensional map `syncReturnMap` (`F₁`), parameters `(R_τ, ν_τ)` and `(Eq:Cond3)` (`condSync`), monotonicity/concavity, global attraction (`tendsto_syncReturnMap_iterate`), and `τ = 0` upper bound `syncAFP_zero_lt_half`.
   - [`SyncBridge.lean`](Papers/arxiv_2405_07752/SyncBridge.lean): Finite-dimensional iteration `finDimReturnMapIter`, exact `N = 1` reduction to `syncReturnMap`, and fixed-point invariance of `(0, syncAFP)` for all `N ≥ 1`.
   - [`SyncUnstable.lean`](Papers/arxiv_2405_07752/SyncUnstable.lean): Proposition 3.1(i) (`prop_sync_unstable_tau_zero`) — instability of `(0, ..., 0, syncAFP)` at `τ = 0` for every `N ≥ 2`.
   - [`SyncPosDelayStep.lean`](Papers/arxiv_2405_07752/SyncPosDelayStep.lean): One-step contraction and perturbation estimates for `0 < τ`.
   - [`Synchronized.lean`](Papers/arxiv_2405_07752/Synchronized.lean): Proposition 3.1(ii) (`prop_sync_stable_pos_delay`) — positive-delay asymptotic stability in `(ℝ⁺)^N` uniformly for all `N ≥ 2`.
4. **Section 4 — Partially Synchronized & Equi-Distributed Periodic Orbits**:
   - [`ClusterSubspace.lean`](Papers/arxiv_2405_07752/ClusterSubspace.lean): Cluster distributions `ClusterDist`, contiguous block assignment `clusterAssign`, subspace embedding `clusterExpand`, cluster smearing `IsSmearing`, and uniform cluster scaling `clusterScale`.
   - [`ClusterDynamics.lean`](Papers/arxiv_2405_07752/ClusterDynamics.lean): Cluster subspace invariance, cluster return maps `(returnMapClusterY, returnMapClusterA)`, and population-scaling invariance.
   - [`PartSyncDefs.lean`](Papers/arxiv_2405_07752/PartSyncDefs.lean): `IsPartSyncFixedPoint`, Definition 4.1(i)–(ii) (`IsOneStepStableInSubspace`, `IsExpStableInSubspace`, `IsExpStableSmearing`), and interior positivity/scaling properties.
   - [`PartSyncSharpness.lean`](Papers/arxiv_2405_07752/PartSyncSharpness.lean): Explicit `K = 1` sharpness counterexample (`counterexample_stabcrit_nonlipschitz_init`) showing the `β * A_max`-Lipschitz history condition is necessary in Definition 4.1(ii) / Lemma 4.2.
   - [`PartSyncStability.lean`](Papers/arxiv_2405_07752/PartSyncStability.lean): Lemma 4.2 (`lemma_stabcrit`, `lemma_stabcrit_of_oneStep`) — delay stability criterion for cluster-smearing perturbations.
   - [`PartSyncInstability.lean`](Papers/arxiv_2405_07752/PartSyncInstability.lean): Lemma 4.3 (`lemma_instabcrit`, `lemma_instabcrit_lyapunov`) — zero-delay instability criterion.
   - [`PartSyncFiringMap.lean`](Papers/arxiv_2405_07752/PartSyncFiringMap.lean): Cyclic cluster rotations (`rotateDist`, `rotateDistPow`), smooth (`ContDiff ℝ ⊤`) single-step firing maps `firingStepMap` and composed return map `returnPhi`, and exact neighborhood equivalence with trajectory return maps.
   - [`EquidistRoot.lean`](Papers/arxiv_2405_07752/EquidistRoot.lean): Fixed-point scalar root analysis (`equidistRootFun`, `equidistActivatorFP`) and `β → +∞` asymptotics (`tendsto_mul_equidistActivatorFP_atTop`).
   - [`EquidistMatrix.lean`](Papers/arxiv_2405_07752/EquidistMatrix.lean): Asymptotic matrices `U_N`, `V_N`, closed-form `W_N` identity for all `N ≥ 2` (`equidistMatW_eq_formula`), Jacobian `M_N` (`equidistJacobianM`), and rescaled eigenbasis diagonalization.
   - [`EquidistContraction.lean`](Papers/arxiv_2405_07752/EquidistContraction.lean): General-`N` (`N ≥ 2`) contraction of `equidistJacobianM ^ N` in the rescaled eigenbasis norm for large `β`.
   - [`PartSyncFiringMapJac.lean`](Papers/arxiv_2405_07752/PartSyncFiringMapJac.lean): Exact Fréchet derivative bridges connecting `firingStepMap` / `returnPhi` at `equidistStateFP` (`τ = 0`) to `equidistJacobianM` and `equidistJacobianM ^ N`.
   - [`PartSyncPhase.lean`](Papers/arxiv_2405_07752/PartSyncPhase.lean): Packed-state norm bridges, cyclic rotation semiconjugacy, phase-shift invariance of exponential stability (`isExpStableInSubspace_rotateDistPow_zero`), and Rolle derivative sign lemma (`partSyncFixedPoint_zero_deriv_signs`).
   - [`PartSyncContinuation.lean`](Papers/arxiv_2405_07752/PartSyncContinuation.lean): Theorem 4.4 (`thm_stabpartsync`) — implicit-function continuation, local uniqueness, finite-dimensional MVT contraction, zero-delay large-`q` instability, and positive-delay smearing stability across every firing phase.
   - [`Equidistributed.lean`](Papers/arxiv_2405_07752/Equidistributed.lean): Lemma 4.5 (`lem_twoclust`, `lem_twoclust_i`, `lem_twoclust_ii_general`), Corollary 4.6 (`cor_equidist_stabpartsync`, `cor_equidist_stabpartsync_general`, including positive-delay continuation equi-distribution), joint non-vacuity (`equidist_corollary_joint_nonvacuity`), and Section 4.5 errata witnesses (`counterexample_equidist_deriv2`, `counterexample_equidist_W_sum_start`).

## Formalization Notes

All items below concern compiled mathematical statements and displayed equations in `DFOscillatorsCommonActivator.tex` (`arXiv:2405.07752v1`) that do not hold verbatim under the paper's standing assumptions. Each note gives the exact source location, a compiling Lean counterexample under all standing hypotheses, and the sharp corrected statement verified in the formalization.

### 1. Claim 2.1 (`CLAIMFINITEDIM`, Section 2.2.1, lines 134–142): Interval for Backward Lipschitz Constant `K`

- **Source statement (`arXiv:2405.07752v1`)**: Immediately before Claim 2.1 (line 134), `K = K_{x, A, β, τ}` is defined as the Lipschitz constant of the backward formula `(BCKVC)` on the interval `[0, τ]`, and Claim 2.1 assumes `max_{x⁰} < R + ν A⁰ + (ν K + 1) min_{x⁰} - (2 ν K + 1) τ` together with `A⁰ ≥ A_{x⁰}(τ)`.
- **Discrepancy**: On the backward interval `t ∈ [min_{x⁰} - τ, 0]`, the delayed argument `t - τ` enters `(BCKVC)` over `[τ, 2τ - min_{x⁰}] ⊆ [0, 2τ - min_{x⁰}]`, which extends beyond `[0, τ]` whenever `min_{x⁰} < τ`. Taking `K` on `[0, τ]` does not control `(BCKVC)` on `[τ, 2τ - min_{x⁰}]`.
- **Lean counterexample**: `Papers.arxiv_2405_07752.counterexample_claim_finite_dim_interval_tau` (`WellPosedness.lean`) constructs an `N = 20` pair of trajectories (`R = 2`, `β = 1/5`, `ν = 9/70`, `τ = 8/5`, satisfying `(CONDORDER)` and `(Eq:Cond3)`) remaining in the invariant box `Q` that share the same `(x₀, A₀)` at `t = 2τ`, satisfy `A₀ ≥ bwdThreshold β τ x₀`, and satisfy the Claim 2.1 inequality with the minimal `[0, τ]` Lipschitz constant `K_τ`, yet diverge immediately at `t = 2τ + 1/100`.
- **Sharp repair**: `claim_finite_dim` (`WellPosedness.lean`) takes the Lipschitz constant `K` of `s ↦ bwdLinearProfile β x₀ A₀ (-s)` on `[0, 2τ - minConc hN x₀]`, and `claim_finite_dim_of_domainFN` proves well-posedness under the paper's stronger condition `(DOMAINFN)`.

### 2. Claim 2.3 (`CLAIMORDER`, Section 2.2.3, lines 217–230): Initial History Regularity at `k = 0` for `τ > 0`

- **Source statement (`arXiv:2405.07752v1`)**: Under `(CONDORDER)` and `(x(t), A(t)) ∈ Q` for all `t ∈ ℝ⁺`, Claim 2.3 asserts `x_i((t_j^ℓ)^+) < x_j((t_j^ℓ)^+)` for all `k ∈ ℕ` (`k ≥ 0`) whenever `t_j^ℓ ∈ (t_i^k, t_i^{k+1})`, arguing that `(x(t), A(t)) ∈ Q` yields `|Ȧ(t)| ≤ β A_max`.
- **Discrepancy**: For the first firing interval (`k = 0` in 0-indexed `firingSeq`, corresponding to 1-indexed `t_i^1 = x_i^0` in the paper) when `τ > 0`, the delayed times `x_i^0 - τ` and `t_j^ℓ - τ` can lie in `[-τ, 0)`, where `A` is given by the initial datum `A|_{[-τ, 0]}`. The invariant-box condition `A|_{[-τ, 0]} ∈ [0, A_max]^{[-τ, 0]}` alone does not make `A|_{[-τ, 0]}` `β A_max`-Lipschitz (a requirement the paper separately assumes in Appendix A, line 808).
- **Lean counterexample**: `Papers.arxiv_2405_07752.counterexample_claim_order_k0` (`Basic.lean`) exhibits an `N = 2` trajectory (`R = 1`, `β = 1`, `ν = 1/4`, `τ = 1/2`, satisfying `(CONDORDER)`) with `C^∞` initial history `A_init(s) = (4/3)(-2s)^4 ∈ [0, A_max]` such that `(x(t), A(t)) ∈ Q` for all `t ≥ 0` and `t_1^0 ∈ (t_0^0, t_0^1)`, yet `R + ν A(t_1^0 - τ) < x_0(t_1^0)`.
- **Sharp repairs**: `claim_order_of_succ` (unconditional for all `1 ≤ k`), `claim_order_of_tau_zero` (unconditional for all `k ≥ 0` when `τ = 0`), and `claim_order_of_lipschitz` (all `k ≥ 0` when `A|_{[-τ, 0]}` is `β A_max`-Lipschitz) in `Basic.lean`.

### 3. Definition 4.1(ii) & Lemma 4.2 (`STABCRIT`, Sections 4.2–4.3, lines 460–498): `β A_max`-Lipschitz Regularity of Perturbed Initial Histories

- **Source statement (`arXiv:2405.07752v1`)**: Definition 4.1(ii) defines exponential stability with respect to smearing of cluster `K` over arbitrary initial histories `A|_{[-τ, 0]}` close in sup-norm to `A^{FP}|_{[-τ, 0]}` (implicitly inside `Q`), and Lemma 4.2 invokes Appendix A (`LIPCONT`) to deduce smearing stability for `τ > 0`.
- **Discrepancy**: As Appendix A (line 808) requires `A|_{[-τ, 0]}` to be `β A_max`-Lipschitz, arbitrary sup-norm-small `C^∞` perturbations in `[0, A_max]` with large negative derivative at `-τ` violate both `LIPCONT` and one-step smearing contraction, so Lemma 4.2 requires restricting initial activator histories in Definition 4.1(ii) to `β A_max`-Lipschitz functions on `[-τ, 0]`.
- **Lean counterexample**: `Papers.arxiv_2405_07752.counterexample_stabcrit_nonlipschitz_init` (`PartSyncSharpness.lean`) constructs a `K = 1`, `N = 2` fixed point (`R = 2`, `β = 1`, `ν = 1/4`, `τ = 1/2`) satisfying `(CONDORDER)`, `(Eq:Cond3)`, `IsExpStableInSubspace`, no firing on `[T_FP - τ, T_FP]`, and `Ȧ^{FP}(-τ) < 0`, together with arbitrarily small `C^∞` perturbations `(y, A_init)` into `[0, A_max]` that violate the exponential bound of Definition 4.1(ii) already at `n = 1`.
- **Sharp repair**: `IsExpStableSmearing` (`PartSyncDefs.lean`) includes `LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0)` (which is automatically propagated along trajectories inside `Q` by `dfTrajA_lipschitzOnWith_of_init`), under which `lemma_stabcrit` and `lemma_stabcrit_of_oneStep` (`PartSyncStability.lean`) hold cleanly.

### 4. Lemma 4.5(i) Proof (`TWOCLUST`, Section 4.5, line 734): Second-Derivative Formula `f''(A)`

- **Source display (`arXiv:2405.07752v1`)**: In the proof of Lemma 4.5(i), the displayed second derivative is written as
  `f''(A) = (β ν / N) (2(ν - β) - (β ν / N)(((N + 1)(R + ν A)) / (2N) - β A)) exp(-β (R + ν A) / N)`.
- **Discrepancy**: Exact second differentiation of `f(A)` gives constant term `ν - 2β` in place of `2(ν - β)`:
  `f''(A) = (β ν / N) ((ν - 2β) - (β ν / N)(((N + 1)(R + ν A)) / (2N) - β A)) exp(-β (R + ν A) / N)`.
  Uniqueness of the root in `[0, A_max]` is unaffected because the linear coefficient of `A` in the parenthesis remains strictly positive (`β > ν > ν (N + 1) / (2N)`).
- **Lean counterexample & exact identity**: `Papers.arxiv_2405_07752.counterexample_equidist_deriv2` (`Equidistributed.lean`, at `N = 2, R = 1, β = 2, ν = 1/2`) and `deriv_deriv_equidistRootFun` / `hasDerivAt_deriv_equidistRootFun` (`EquidistRoot.lean`).

### 5. Lemma 4.5(ii) Proof (`TWOCLUST`, Section 4.5, line 778): Lower Summation Limit in `W_N`

- **Source display (`arXiv:2405.07752v1`)**: In the proof of Lemma 4.5(ii), `W_N` is defined on line 778 as
  `W_N := U_N^N + (1 / β) ∑_{k=1}^{N-1} U_N^k V_N U_N^{N-1-k}`.
- **Discrepancy**: The sum must start at `k = 0` (`∑_{k=0}^{N-1} U_N^k V_N U_N^{N-1-k}`), including the `k = 0` term `V_N U_N^{N-1}`. Because the last row of `U_N` is zero, starting at `k = 1` makes the last row of `U_N^N + (1 / β) ∑_{k=1}^{N-1} U_N^k V_N U_N^{N-1-k}` vanish identically, contradicting the explicit matrix display on line 782 whose last row is `(1 / (N β), ..., 1 / (N β), -(N - 1) ν / (N β))`.
- **Lean counterexample & exact identity**: `Papers.arxiv_2405_07752.counterexample_equidist_W_sum_start` (`Equidistributed.lean`, at `N = 2, β = 2, ν = 1/2`) and `equidistMatW_eq_formula` (`EquidistMatrix.lean`, proved for all `N ≥ 2`).
