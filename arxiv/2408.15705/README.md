# Feedback boundary stabilization for the Hirota–Satsuma system with time-delay

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note documents four mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2408.15705v2`: Victor Hugo Gonzalez Martinez and Juan Ricardo Muñoz, *"Feedback boundary stabilization for the Hirota-Satsuma system with time-delay"*). Each entry holds under the paper's standing hypotheses (`L > 0`, `β > 0`, `h > 0`, and `0 < 2 α² + (3 / 2) β < 1 / 2`) and is accompanied by a compiling domain counterexample in `Papers/arxiv-2408.15705/ErrataCounterexamples.lean`.

### 1. Off-diagonal entry of the adjoint boundary matrix `\tilde{\Phi}_{\alpha,\beta}`

- **Source location**: Section 2.1, proof of Proposition 2.1, Eqs. (2.6)–(2.7) (`main.tex:323–330`).
- **Note**: Expanding $\frac{1}{4}\eta_x(L)^2 = (\alpha \omega_x(L) + \beta \theta(0))^2$ in $2 \langle A^* (\eta, \omega, \theta), (\eta, \omega, \theta) \rangle_H$ produces a cross term $2\alpha\beta \omega_x(L) \theta(0)$, so the symmetric matrix $\tilde{\Phi}_{\alpha,\beta}$ representing the boundary quadratic form has off-diagonal entries $2\alpha\beta$:
  $$\tilde{\Phi}_{\alpha,\beta} = \begin{pmatrix} 2\alpha^2 + \beta - 1 & 2\alpha\beta \\ 2\alpha\beta & 2\beta^2 - \beta \end{pmatrix}.$$
  Lines `327–329` instead print off-diagonal entries $\alpha\beta$, under which the printed inequality $\langle A^* (\eta,\omega,\theta), (\eta,\omega,\theta)\rangle_H \le \frac{1}{2} (\omega_x(L), \theta(0)) \tilde{\Phi}_{\alpha,\beta} (\omega_x(L), \theta(0))^\top$ at line `323` fails when $\alpha\beta \omega_x(L)\theta(0) > 0$. With the exact off-diagonal entry $2\alpha\beta$, $\det \tilde{\Phi}_{\alpha,\beta} = \beta (1 - 2\alpha^2 - 3\beta + 2\beta^2) > 0$ matches the admissibility condition (1.2).
- **Counterexample and formalization**: `Papers.arxiv_2408_15705.erratum_adjoint_off_diagonal_counterexample` exhibits an explicit state `W ∈ hsAdjointDomain 1 (1 / 8) (1 / 4) 2` with `ω_x(1) = 1`, `θ(0) = 3 / 2`, and `η_x(0) = 0` under `IsAdmissibleGain (1 / 8) (1 / 4)` for which the printed RHS evaluates to `-29 / 64 < -26 / 64 = ⟪A* W, W⟫_H`. The exact matrix is formalized in `adjointBoundaryMatrix`, `inner_hsAdjointGenerator_self_eq`, and `quadForm2_adjointBoundaryMatrix_nonpos`.

### 2. Missing delay factor `h` in Proposition 2.3, Eq. (2.10)

- **Source location**: Section 2.1, Proposition 2.3, Eq. (2.10) (`main.tex:357–359`).
- **Note**: Equation (2.10) states
  $$\|(u, v)\|_{X_0}^2 + \beta \|z\|_{L^2(0, 1)}^2 \le \|(u_0, v_0)\|_{X_0}^2 + \beta \|z_0(-h\cdot)\|_{L^2(0, 1)}^2,$$
  omitting the delay length `h` on the $L^2(0, 1)$ norm squared. The conserved/dissipative Hilbert norm on $H$ (`main.tex:221`) and energy `E(t)` (Eq. (1.3), `main.tex:125`) weight $\|z\|_{L^2(0, 1)}^2$ by `β * h`, and when `h ≠ 1` the unweighted sum with weight `β` need not be non-increasing along classical trajectories.
- **Counterexample and formalization**: At `(L, α, β, h) = (1, 0, 1 / 4, 1 / 4)` (`IsAdmissibleGain 0 (1 / 4)`), `Papers.arxiv_2408_15705.erratum_kato1_missing_delay_weight_counterexample` constructs `U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) (1 / 4)` whose semigroup orbit `U(t) = S(t) U₀` has positive initial right-derivative `1 / 2` for `‖u‖² + ‖v‖² + (1 / 4) ‖z‖²`, strictly exceeding its initial value at positive times. The exact weighted estimate is proved in `LinearSemigroup.norm_sq_hsSemigroup_le`.

### 3. Missing dissipation factor `1 / (2 𝒦)` and delay weight `β h` in Eq. (2.11)

- **Source location**: Section 2.1, Proposition 2.3, Eq. (2.11) (`main.tex:361–363`), and the resulting explicit constants in `main.tex:399` and `main.tex:686`.
- **Note**: Equation (2.11) states
  $$\|u_x(\cdot, L)\|_{L^2(0, T)}^2 + \|z(\cdot, 1)\|_{L^2(0, T)}^2 \le \|(u_0, v_0)\|_{X_0}^2 + \|z_0(-h\cdot)\|_{L^2(0, 1)}^2,$$
  omitting both the factor `1 / (2 * 𝒦(α, β))` from Proposition 2.2 (where `𝒦(α, β) > 0` approaches `0` as gains approach the boundary of `(1.2)`) and the delay weight `β * h` on `‖z₀‖²` (which makes `β h ‖z₀‖²` differ from `‖z₀‖²` when `β h ≠ 1`, while `1 / (2 * 𝒦)` causes failure even when `β h = 1`).
- **Counterexample and formalization**: At `(L, α, β, h, T) = (1, 0, 1 / 4, 4, 5)` (`β * h = 1` and `IsAdmissibleGain 0 (1 / 4)`), `Papers.arxiv_2408_15705.erratum_katotr0_missing_constant_counterexample` constructs `U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) 4` with `‖U₀.u‖² + ‖U₀.v‖² + ‖U₀.z‖² ≤ 19 / 48 < 1`, whereas the semigroup boundary trace energy satisfies `‖linearTraceUxRCLM ... U₀‖² + ‖linearTraceZ1RCLM ... U₀‖² ≥ 4 / 3 > 19 / 48`. The sharp bound with `(1 / (2 * dissipationConst α β)) * ‖U₀‖²` is proved in `LinearSemigroup.norm_sq_linearTraces_le` and propagated cleanly into `katoSmoothingConst` (`LinearEstimates.lean`) and `norm_sq_linearTraceVx0_le_symmetric` (`LinearObservabilityBounds.lean`).

### 4. Misprinted spatial boundary trace `u_x^2(t, 0)` in the delay transport identity

- **Source location**: Section 3.2, proof of Eq. (3.8) (`main.tex:707`).
- **Note**: Line `707` writes
  $$\int_0^T u_x^2(t, 0)\,dt + h \int_0^1 z_0^2(-h,\rho)\,d\rho = \int_0^T z^2(t, 1)\,dt + h \int_0^1 z^2(T, \rho)\,d\rho.$$
  Under the standing boundary condition $u_x(t, 0) = 0$ of (2.1), the first term on the left-hand side vanishes identically; the exact transport identity replaces $u_x^2(t, 0)$ by $z^2(t, 0) = u_x^2(t, L)$.
- **Counterexample and formalization**: At `(L, α, β, h, T) = (1, 0, 1 / 4, 1, 1)` (`IsAdmissibleGain 0 (1 / 4)`), `Papers.arxiv_2408_15705.erratum_transport_left_trace_counterexample` constructs `U₀ ∈ hsGeneratorDomain 1 0 (1 / 4) 1` whose semigroup orbit satisfies `u_x(t, 0) = 0` for all `t : ℝ`, yet `0 + 1 * ‖U₀.z‖² < ‖linearTraceZ1RCLM ... U₀‖² + 1 * ‖(S(1) U₀).z‖²` because `‖linearTraceUxRCLM ... U₀‖² > 0`. The exact identity is proved in `LinearObservabilityBounds.transport_energy_identity`.

## Source & Attribution

- **Title**: *Feedback boundary stabilization for the Hirota-Satsuma system with time-delay*
- **Author(s)**: Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz
- **Copyright**: Copyright © 2024 Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15705 (`arXiv:2408.15705`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all compiled mathematical definitions, propositions, theorems, and remarks of `arXiv:2408.15705v2` (`main.tex`) inside `namespace Papers.arxiv_2408_15705` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

In particular, the formalization covers:
- Feedback gain admissibility `0 < 2 α² + (3 / 2) β < 1 / 2`, boundary dissipation quadratic forms, and perturbed Lyapunov matrices (`GainMatrices.lean`);
- The weighted Hilbert state space `H = [L²(0, L)]² × L²(0, 1)` and Kato smoothing Banach space `ℬ = C([0, T], X₀) ∩ L²(0, T; [H¹(0, L)]²)` (`StateSpace.lean`, `KatoSpace.lean`);
- Unbounded primal and formal-adjoint third-order generators, $C_0$-contraction semigroup generation (Proposition 2.1), energy dissipation (Proposition 2.2), and Kato smoothing (`LinearOperator.lean`, `LinearSemigroup.lean`, `LinearEstimates.lean`);
- Nonlinear forcing estimates (Proposition 2.5), inhomogeneous $L^1(0, T; X_0)$ Bochner–Duhamel well-posedness (Theorem 2.4), local fixed-point well-posedness (Theorem 2.6), and global mild solutions via nonlinear energy monotonicity (Remark 2) (`NonlinearForcing.lean`, `InhomogeneousLinear.lean`, `InhomogeneousKato.lean`, `InhomogeneousWellPosedness.lean`, `NonlinearWellPosedness.lean`);
- Constructive Lyapunov exponential stabilization with explicit decay rate threshold (Theorem 1.1 and Remark 3) (`LyapunovFunctional.lean`, `LyapunovIdentities.lean`, `LyapunovStability.lean`);
- Symmetric Morawetz trace estimates, delay transport bounds, linear observability for `T > h` (Proposition 3.2), and generic nonlinear exponential stabilization (Theorem 1.2) (`LinearObservabilityBounds.lean`, `Observability.lean`, `GenericStabilization.lean`);
- Genuine-domain counterexamples to four formula discrepancies in `arXiv:2408.15705v2`, together with their sharp amended versions (`ErrataCounterexamples.lean` and `## Formalization Notes`).

All statements are formalized faithfully modulo four explicit repairs recorded in `## Formalization Notes` and four minor proof-level clarifications documented in the module headers:
1. Remark 3 (`GainMatrices.lean`, `LyapunovStability.lean`): both the `α ≠ 0` quotient form and an unconditional cleared-denominator regime valid when `α = 0` are formalized;
2. Theorem 2.6 (`NonlinearWellPosedness.lean`): the contraction radius uses the exact Lipschitz product `2 * C_K * K_nl * R ≤ 1 / 2`, avoiding an extraneous `C < 2 K` hypothesis;
3. Theorem 1.1 (`LyapunovStability.lean`): clarifies the small-data threshold `0 < r < 3 / (16 * L^(3/2))` (`main.tex:179` prints `3/16L^{3/2}` without parentheses around the denominator);
4. Theorem 1.2 (`GenericStabilization.lean`): absorbs the cubic and mixed Morawetz nonlinearities via the uniform small-data bound `‖U₀‖ ≤ 3 / (32 * L^(3/2))`, holding unconditionally for all `L > 0`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2408_15705` | Root export module importing all 18 submodules |
| `GainMatrices` | `IsAdmissibleGain`, `boundaryMatrix`, `adjointBoundaryMatrix`, `lyapunovMatrix`, negative definiteness |
| `StateSpace` | `SpatialL2`, `SpatialPairL2`, `DelayL2`, `HirotaSatsumaState`, weighted Hilbert norm & `totalEnergy` |
| `KatoSpace` | `SpatialH1`, `SpatialH1Pair`, `KatoSpace`, `IsZeroBoundary`, completeness and trace closures |
| `NonlinearForcing` | `katoNonlinearity`, `hsForcing`, `katoHSForcing`, Lipschitz/quadratic estimates (Proposition 2.5) |
| `LinearOperator` | `hsGenerator` (`A`), `hsAdjointGenerator` (`A*`), dense domains, closedness, formal adjointness, dissipativity |
| `ErrataCounterexamples` | Domain counterexamples for the four source discrepancies in `## Formalization Notes` |
| `LinearSemigroup` | Exact adjoint identity `A† = A*`, contraction semigroup `hsSemigroup`, Proposition 2.2, trace operators |
| `LinearEstimates` | Asymmetric Morawetz identity, `katoSmoothingConst`, `linearKatoCLM` (Proposition 2.3, Eq. (2.12)) |
| `InhomogeneousLinear` | Dense classical forcing, `StronglyContinuousSemigroup.duhamel` solutions, classical energy/trace bounds |
| `InhomogeneousKato` | Classical inhomogeneous Morawetz estimate and `classicalInhomKato` smoothing bound |
| `InhomogeneousWellPosedness` | Continuous extensions `inhomStateTrajCLM`, `inhomKatoCLM`, traces, Theorem 2.4, energy dissipation |
| `LinearObservabilityBounds` | Symmetric Morawetz (Eq. (3.6)), time-weighted identity (Eq. (3.7)), delay capture (Eq. (3.8)) |
| `Observability` | Aubin–Lions sequential compactness, zero-trace invariance & Rosier uniqueness, Proposition 3.2 |
| `NonlinearWellPosedness` | Fixed-point solution `localNonlinearKato`/`localNonlinearTraj` (Theorem 2.6), `globalNonlinearState` (Remark 2) |
| `LyapunovFunctional` | Perturbed Lyapunov functional `lyapunovFunctional = E + μ₁ V₁ + μ₂ V₂` and norm equivalence |
| `LyapunovIdentities` | Inhomogeneous `V₁` Morawetz identity and exponentially weighted Lyapunov inequality |
| `LyapunovStability` | Cubic/mixed Morawetz bounds, constructive exponential decay (Theorem 1.1, Remark 3) |
| `GenericStabilization` | Observability-based linear & nonlinear exponential stabilization (Eq. (3.5), Theorem 1.2) |

Shared interval Sobolev calculus, distributional regularity, Bochner Duhamel, Aubin–Lions compactness, and Hilbert adjoint-semigroup criteria reside in `PaperLib.Analysis.Sobolev.{IntervalDirichletCalculus,IntervalThirdOrder,IntervalSobolevLifts,IntervalDistributionalRegularity,BanachAubinLions}` and `PaperLib.Analysis.Semigroups.{AdjointGeneration,Duhamel}`.
