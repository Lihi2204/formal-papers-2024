# A Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations

Lean 4 formalization of the paper:

> Y. J. J. Heuts and M. C. F. Donkers, *A Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations*, `arXiv:2405.00447v1`, May 2024.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2405.00447v1`).

### 1. Section III-A LICQ Lemma: Active State/Input Box Constraints (`lines 287–289, 308`)

- **Compiled source statement (`arXiv:2405.00447v1`, Section III-A, lines 287–289 & 308)**: The LICQ Lemma states that Problem (13) satisfies LICQ whenever Requirements ii, iv, and v hold, omitting the box bounds (13e) from the stacked constraint Jacobian `\Xi(x,u,y)` with the remark that box constraints are always linearly independent.
- **Note**: When an inequality box bound `(13e)` is active at a feasible trajectory, its gradient row lies along a state or input coordinate direction, which can be linearly dependent on active converter and network constraint rows even when Requirements i–v hold strictly and the point is a unique global minimum.
- **Compiling counterexample**: [`licqCounterexampleOCP`](Papers/arxiv_2405_00447/LICQCounterexample.lean) constructs a single-stage, single-subsystem, conservative-node `PowerNetworkOCP` with nondegenerate input bounds `1 < 2`, `h(u,y) = (1/2) u^2 + u - y`, and network equation `y = 3/2`. It satisfies `ReqConvex`, `ReqStrictDecOutput`, `ReqStrictPosCostAndGain`, `ReqNoSelfLoop`, and `ReqFullRowRank`, yet [`not_hasLICQ_licqCounterexampleOCP`](Papers/arxiv_2405_00447/LICQCounterexample.lean) proves `¬ licqCounterexampleOCP.toRelaxedNLP.HasLICQ (Trajectory.equivEuclidean licqCounterexampleTraj)` at its unique feasible (and globally optimal) point `u = 1`.
- **Formalized statement**: Imposing strict state and input box interiority (`PowerNetworkOCP.IsStrictBoxInterior`, allowing arbitrary active converter and dissipative slack bounds) gives full LICQ ([`hasLICQ_toRelaxedNLP_of_strictBox`](Papers/arxiv_2405_00447/ConstraintQualification.lean)) and strong Lagrangian duality `dCR = pCR` ([`dCR_eq_pCR_of_isMinOn_strictBox`](Papers/arxiv_2405_00447/ConstraintQualification.lean)). Additionally, in lines 310–315 of `main.tex`, the `(3,2)` block multiplier matching `\Psi` in `\label{eq:Psi}` (line 318) carries sign `-(I ⊗ (E + G ∂y/∂x)) Γ_x⁻¹` (verified in [`premultMatrix_mul_stackedJacobian`](Papers/arxiv_2405_00447/ConstraintQualification.lean)).

### 2. Section III-A Main Exactness Theorem `\label{th}`: Conservative Nodes (`lines 339–357`)

- **Compiled source statement (`arXiv:2405.00447v1`, Theorem 2 `\label{th}`, lines 339–357)**: Claims that under Requirements i–v, `pCR = pNC` unconditionally and a global minimizer of the convex relaxation exists satisfying all converter constraints with equality. The proof writes `bᵀ + Gᵀ λ_k + (∂h/∂y) μ_k = 0` and infers that `λ_k < 0` cannot occur without violating `μ_k ≥ 0`, and that `y_k` can be decreased when `bᵀ + Gᵀ λ_k = 0` and `μ_k = 0`.
- **Note**: Because conservative nodes enforce equality `E x_k + F u_k + G y_k = v_k` (`s_{k,j} = 0`), their dual multipliers `λ_{k,j}` are unrestricted in sign rather than constrained to `λ_{k,j} ≥ 0`. Negative multipliers `-b_m / G_{j,m} ≤ λ_{k,j} < 0` keep `bᵀ + Gᵀ λ_k ≥ 0` and `μ_k ≥ 0` consistent while preventing `y_{k,m}` from being tightened independently of the equality node balance.
- **Compiling counterexample**: [`conservativeGapOCP`](Papers/arxiv_2405_00447/ConservativeGapCounterexample.lean) is a two-stage, single-subsystem, conservative-node `PowerNetworkOCP` with convex converter `h(x,u,y) = 2x^2 + (1/2)u^2 - y`, dynamics `x_{k+1} = x_k + u_k`, `x_0 = 0`, `a = -1`, `b = 1`, `G = 1`, `v_0 = 1/2`, `v_1 = 5/2`, and box bounds `-10 ≤ x ≤ 10`, `1/10 ≤ u ≤ 10`. It satisfies all five structural requirements and strict Slater feasibility ([`conservativeGapOCP_exists_strictSlater`](Papers/arxiv_2405_00447/ConservativeGapCounterexample.lean)), yet [`conservativeGapOCP_pCR_lt_pNC`](Papers/arxiv_2405_00447/ConservativeGapCounterexample.lean) proves `conservativeGapOCP.pCR = 1 / 2 < 1 = conservativeGapOCP.pNC` and [`conservativeGapOCP_no_relaxed_minimizer_mem_nonconvexFeasibleSet`](Papers/arxiv_2405_00447/ConservativeGapCounterexample.lean) proves that no relaxed minimizer is nonconvex feasible.
- **Amended theorems**:
  1. When converter outputs feed dissipative nodes (`IsOutputNodeDissipative`), output tightening reduces `y_{k,m}` while absorbing the change into `s_{k,j} ≥ 0`, proving `pCR = pNC` unconditionally ([`pCR_eq_pNC_of_outputNodeDissipative`](Papers/arxiv_2405_00447/ExactRelaxation.lean)).
  2. On general networks with conservative nodes, KKT stationarity yields `pCR = pNC` and converter equality whenever `0 < b_m + (Gᵀ λ_k)_m` (equivalently `0 ≤ λ_k` suffices), proved in [`exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint`](Papers/arxiv_2405_00447/ExactRelaxation.lean).
  3. Example 1 (`ecoDrivingOCP`), Example 2 (`cvemOCP` under `0 < σ_em`), and Example 3 (`phTerminalSOCOCP`) satisfy exactness on their intended regimes via [`ecoDrivingOCP_exact_of_isKKTPoint`](Papers/arxiv_2405_00447/Examples.lean), [`cvemOCP_exact_of_isKKTPoint`](Papers/arxiv_2405_00447/CVEM.lean), and [`phTerminalSOCOCP_reqs_and_exact`](Papers/arxiv_2405_00447/PortHamiltonian.lean).

### 3. Example 1 and Section IV: Network Node 2 Sign `y_{ℓ,k} + u_{v,k} = 0` (`lines 142, 396`)

- **Compiled source statement (`arXiv:2405.00447v1`, Example 1 line 142 & Section IV line 396)**: Writes the velocity–lethargy coupling constraint as `y_{ℓ,k} + u_{v,k} = 0` (`F = [[0,0,0], [0,1,0]]`, `G = [[0,1,0], [0,0,1]]`) together with positivity bounds `\underline{u}_{v,k} > 0` and `\underline{u}_{ℓ,k} > 0` (line 414) and converter `u_{ℓ,k} y_{ℓ,k} = 1` (relaxed `1 ≤ u_{ℓ,k} y_{ℓ,k}`).
- **Note**: Positivity `u_{ℓ,k} > 0` and `u_{ℓ,k} y_{ℓ,k} ≥ 1` force `y_{ℓ,k} > 0`, whereas `y_{ℓ,k} + u_{v,k} = 0` with `u_{v,k} > 0` forces `y_{ℓ,k} < 0`, making the relaxed feasible set empty. Physically `y_{ℓ,k} = 1 / u_{ℓ,k} = v_k = u_{v,k}`, corresponding to `y_{ℓ,k} - u_{v,k} = 0` (`F_{1,1} = -1`).
- **Compiling counterexample**: [`ecoSignPlusOCP_infeasible`](Papers/arxiv_2405_00447/NumericalStudy.lean) proves `(ecoSignPlusOCP ...).relaxedFeasibleSet = ∅` whenever `0 < K`, `0 < u_v_low`, and `0 < u_ℓ_low`.
- **Formalized statement**: [`ecoDrivingOCP`](Papers/arxiv_2405_00447/Examples.lean) uses `F_{1,1} = -1` (`y_{ℓ,k} - u_{v,k} = 0`), yielding non-empty feasible trajectories (`ecoTable1SampleTraj_mem_nonconvexFeasibleSet`) and `ecoDrivingOCP_exact_of_isKKTPoint`.

### 4. Section IV Case 3: Output Regularization Term `+ σ y_{ℓ,k}` (`line 391`)

- **Compiled source statement (`arXiv:2405.00447v1`, Section IV, line 391)**: Writes the Case 3 regularized objective as `min ∑_{k ∈ K} (y_{em,k} + σ y_{ℓ,k})` with `σ = 0.01`, while lines 391 and 432 state that Case 3 penalizes the lethargy (`u_{ℓ,k}`).
- **Note**: Because `y_{ℓ,k} = u_{v,k}` is velocity (the reciprocal of lethargy `u_{ℓ,k}`), adding `+ σ y_{ℓ,k}` with `σ > 0` incentivizes lowering velocity `y_{ℓ,k}` rather than increasing velocity toward the converter boundary `u_{ℓ,k} y_{ℓ,k} = 1`; on downhill scenarios with slack kinetic energy, this drives every relaxed minimizer strictly into the interior `1 - u_{ℓ,k} y_{ℓ,k} < 0` with a strict relaxation gap.
- **Compiling counterexample**: [`ecoDownhill_literalLine391_slack`](Papers/arxiv_2405_00447/NumericalStudy.lean) proves on the downhill eco-driving benchmark `ecoDownhillOCP (10^5) 0 (1/100)` (`σ_y = 1/100`) that every relaxed minimizer has strictly negative converter values at both steps (`evalConverter w 0 1 < 0` and `evalConverter w 1 1 < 0`), is nonconvex infeasible (`w ∉ P.nonconvexFeasibleSet`), and exhibits a strict relaxation gap `pCR = 1/100 < 3/100 ≤ pNC`.
- **Formalized statement**: Penalizing lethargy input `+ σ u_{ℓ,k}` (`σ_u = 1/100`, matching the prose of line 432 and consistent with KKT stationarity at node 2) yields a unique, exact relaxed global minimizer with `pCR = pNC = 3/200` ([`ecoDownhill_case3_exact`](Papers/arxiv_2405_00447/NumericalStudy.lean)).

## Source & Attribution

- **Title**: *A Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations*
- **Author(s)**: Y. J. J. Heuts, M. C. F. Donkers
- **Copyright**: Copyright © 2024 Y. J. J. Heuts, M. C. F. Donkers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00447 (`arXiv:2405.00447v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All modules build cleanly in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or `megatheorem` axioms.

Scope relative to `main.tex` (`arXiv:2405.00447v1`):
- **Formalized in full mathematical generality**: the canonical discrete-time power-network optimal control problem and convex relaxation (Section II-A–B), block-triangular LICQ analysis and Lagrangian strong duality (Section III-A), output-root tightening, dual-multiplier exactness, and output-penalty regularization (Section III-A–B), second-order cone representations for quadratic and hyperbolic converter models (Section III-C), the continuous-time models and canonical OCP embeddings for Examples 1–3 (Eco-Driving, Series-Hybrid CVEM, and Port-Hamiltonian energy management), and an exact symbolic/analytical counterpart of the Section IV eco-driving study (Table 1 parameterization, active time-budget exactness, downhill slack non-uniqueness, and regularization).
- **Numerical solver runs not re-executed inside Lean**: empirical MOSEK runtime benchmarks (`0.49`–`0.55` s on `K = 2500` steps) and plotted residual figures from external route height-map data are computational observations in the paper; instead, Lean proves exact structural requirements, KKT exactness, and non-vacuity trajectory witnesses on the exact Table 1 parameters (`ecoTable1OCP`) together with sharp 2-stage downhill exactness and gap theorems (`ecoDownhillOCP`).
- **Compiled-source statement discrepancies**: four verified discrepancies in `arXiv:2405.00447v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Module | Main Contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2405_00447.lean`](Papers/arxiv_2405_00447/) | Re-exports all 10 formalized submodules |
| §II-A–B, §III intro | [`Framework.lean`](Papers/arxiv_2405_00447/Framework.lean) | `PowerNetworkOCP`, `Trajectory`, `IsNonconvexFeasible`, `IsRelaxedFeasible`, `pNC`, `pCR`, `dCR`, weak duality `dCR ≤ pCR ≤ pNC`, Requirements `ReqConvex`, `ReqStrictDecOutput`, `ReqNonnegCostAndGain`, `ReqStrictPosCostAndGain`, `ReqNoSelfLoop`, `ReqFullRowRank`, `toRelaxedNLP` |
| §II-C Example 1 | [`Examples.lean`](Papers/arxiv_2405_00447/Examples.lean) | Kinetic energy coordinate transform, exact ZOH ODE integration, `ecoDrivingOCP`, structural requirements, SOCP representability, KKT exactness `ecoDrivingOCP_exact_of_isKKTPoint` |
| §II-C Example 2, §III-B | [`CVEM.lean`](Papers/arxiv_2405_00447/CVEM.lean) | Battery energy buffer integration `batteryBuffer_step_eq`, `cvemOCP`, structural requirements, SOCP representability, EM-branch KKT exactness `cvemOCP_exact_of_isKKTPoint`, witness `cvemSampleTraj` |
| §II-C Example 3 | [`PortHamiltonian.lean`](Papers/arxiv_2405_00447/PortHamiltonian.lean) | Continuous linear and state-dependent PH balance & Willems passivity, skew-symmetric interconnection, dc-dc power balance, discrete telescoping vs stagewise non-convexity, convex terminal converter `phTerminalSOCOCP` with unconditional `pCR = pNC` |
| §III-A LICQ & Duality | [`ConstraintQualification.lean`](Papers/arxiv_2405_00447/ConstraintQualification.lean) | Horizon rollout inverse `gammaXInv`, Schur matrix `schurMatrix` rank, premultiplication of `stackedJacobian`, repaired `hasLICQ_toRelaxedNLP_of_strictBox`, strong duality `dCR_eq_pCR_of_isMinOn_strictBox` |
| §III-A LICQ Note | [`LICQCounterexample.lean`](Papers/arxiv_2405_00447/LICQCounterexample.lean) | `licqCounterexampleOCP` satisfying Requirements i–v with active input bound `u = 1` failing `HasLICQ` (`not_hasLICQ_licqCounterexampleOCP`) |
| §III-A Theorem 2 & §III-B | [`ExactRelaxation.lean`](Papers/arxiv_2405_00447/ExactRelaxation.lean) | Output tightening `tightenTrajectory`, unconditional `pCR = pNC` under `IsOutputNodeDissipative`, KKT exactness `exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint`, regularization `PowerNetworkOCP.regularize`, `dissipativeMultiMinOCP_regularize_exact` |
| §III-A Theorem 2 Note | [`ConservativeGapCounterexample.lean`](Papers/arxiv_2405_00447/ConservativeGapCounterexample.lean) | Strict Slater `conservativeGapOCP` with conservative node satisfying Requirements i–v and `pCR = 1 / 2 < 1 = pNC` (`conservativeGapOCP_pCR_lt_pNC`) |
| §III-C SOCP | [`SecondOrderCone.lean`](Papers/arxiv_2405_00447/SecondOrderCone.lean) | PSD quadratic and polyhedral SOCP equivalences via `ProperCone.secondOrderCone` and `ProperCone.rotatedSecondOrderCone`, `quadPolyConverter`, `quadLossConverter`, `hyperbolicConverter`, `IsSOCRepresentableConverter`, `ecoDrivingSOCOCP` |
| §IV Numerical Study | [`NumericalStudy.lean`](Papers/arxiv_2405_00447/NumericalStudy.lean) | Infeasible literal `F_{1,1} = +1` sign (`ecoSignPlusOCP_infeasible`), Table 1 `ecoTable1OCP`, Case 1/Case 2/Case 3 downhill analyses (`ecoDownhill_case1_exact`, `ecoDownhill_case2_nonunique`, `ecoDownhill_literalLine391_slack`, `ecoDownhill_case3_exact`) |
