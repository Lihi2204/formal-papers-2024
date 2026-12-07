# Formalization of arXiv:2405.08623v1 (`Papers.arxiv_2405_08623`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sebastian Allmeier and Nicolas Gast, *"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems"* (`arXiv:2405.08623v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems*
- **Author(s)**: Sebastian Allmeier, Nicolas Gast
- **Copyright**: Copyright © 2024 Sebastian Allmeier, Nicolas Gast (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08623 (`arXiv:2405.08623v1`, submitted 2024-05-14; `math.PR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: Every definition, theorem, lemma, scoped notation, and local instance lives inside `namespace Papers.arxiv_2405_08623`.
- **Canonical carriers**:
  - Hilbert spaces `UnitIocL2 := MeasureTheory.Lp ℝ 2 unitIocMeasure` and `GraphonStateL2 S := PiLp 2 (fun _ : S ↦ UnitIocL2)` built on `unitIocMeasure := Measure.restrict volume (Set.Ioc 0 1)`, bridged to `TauCeti.DenseGraphLimits.Graphon`.
  - Integral operators `MeasureTheory.scalarKernelCLM` (`PaperLib.Analysis.IntegralOperator.RegularKernel`) and `‖·‖` via `TauCeti.Analysis.Matrix.{FunctionalCalculus,L2OpNorm}`.
  - Finite-`N` CTMC generator and semigroup `ProbabilityTheory.jumpGenerator` / `ProbabilityTheory.jumpSemigroup` (`PaperLib.Probability.InteractingParticleSystem.JumpGenerator`).
  - Banach ODE flows `ODE.nonautFlow` / `ODE.nonautFlowGlobal` (`PaperLib.Analysis.ODE.NonautonomousFlow`), Gronwall bounds (`TauCeti.norm_le_gronwallBound_of_norm_deriv_le`), and continuous-map calculus (`TauCeti.Analysis.Calculus.ContinuousMap.Basic`).
  - Intrinsic-dimension Matrix Bernstein (`PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic`) and multiplicative Chernoff bounds (`PaperLib.Probability.Concentration.MultiplicativeChernoff`).
- **Scope boundary for numerical plots**: All mathematical definitions, derivations, accuracy theorems (`approximation_accuracy*`, `corollary_het_approx_results*`, `corollary_graphon_results*`), and analytical Section 5 bounds for the JSQ(2) load-balancing and heterogeneous bike-sharing models are formalized cleanly; simulated trajectory plots in Figures 2–5 (`plot_n_single_40.pdf`, `server_at_least_k_N10_30_50.pdf`, `particle_n_*.pdf`, `Ode_State_Approximation2.pdf`, which are numerical Monte Carlo / NumPy ODE experiments rather than mathematical theorems) are outside theorem scope, while the exact theoretical bounds underlying those plots are formalized in `LoadBalancingModel.lean` and `Examples.lean`.
- **Verified source discrepancies**: Several printed displays in `arXiv:2405.08623v1` (Lemma 3 Lipschitz constant exponent, Lemma 7–8 / Theorem 1 / Corollary 1–2 un-square-rooted Cauchy–Schwarz error for unaligned `K ≥ 1` breakpoints, Section 5.2 unnormalized `(4/3)(1 - v/2)` graphon range and unclamped negative pairwise rates when `α < K_B`) are mathematically false as printed; our formalization proves both the exact repaired statements and genuine-carrier counterexamples to the unrepaired displays (see [Formalization Notes](#formalization-notes)).

## Module Map

Root umbrella module: [Papers/arxiv_2405_08623.lean](Papers/arxiv_2405_08623/)

| Module | Mathematical Contents & Key Source Labels |
| :--- | :--- |
| [TaylorRemainder.lean](Papers/arxiv_2405_08623/TaylorRemainder.lean) | `C^n` Banach Taylor expansion with oscillation-integral remainder |
| [Defs.lean](Papers/arxiv_2405_08623/Defs.lean) | `unitIocMeasure`, `UnitIocL2`, `GraphonStateL2`, uniform cells `iocCell`, `gridPoint`, step embeddings `vecStepL2`, `stateStepL2`, `basisStepState`, `matrixStepKernel` |
| [KernelOperator.lean](Papers/arxiv_2405_08623/KernelOperator.lean) | `IsBoundedKernelOnIoc`, `IsGraphon`, `IsWeightGraphon`, `IsSymmKernelOnIoc`, `kernelIntegralCLM`, `kernelL2OpNorm`, bridge to `TauCeti.DenseGraphLimits.Graphon` |
| [PiecewiseLipschitz.lean](Papers/arxiv_2405_08623/PiecewiseLipschitz.lean) | `IocPartition`, `IsPiecewiseLipschitzOn`, `IsPiecewiseLipschitz1D`, deterministic sampling `detSampleMatrix`/`detSampleKernel`, `IsLargeEnoughN`, `graphonPsi` |
| [DyadicPartition.lean](Papers/arxiv_2405_08623/DyadicPartition.lean) | Dyadic subcells `dyadicSubCell`, `dyadicBlockApprox`, and block-step Schur multiplier operator norm bounds |
| [SchurMultiplier.lean](Papers/arxiv_2405_08623/SchurMultiplier.lean) | `kernelL2OpNorm_mul_le_of_isPiecewiseLipschitzOn` for piecewise Lipschitz Schur multipliers on `L²((0, 1])` |
| [DiscretizationError.lean](Papers/arxiv_2405_08623/DiscretizationError.lean) | Sharp 1D/2D piecewise Lipschitz discretization bounds, `IsGridAlignedPartition`, `kernelL2OpNorm_sub_detSampleKernel_le*` |
| [GraphonSampling.lean](Papers/arxiv_2405_08623/GraphonSampling.lean) | Ambient Matrix Bernstein tail bound, stochastic Bernoulli graph sampling `IsStochasticGraphSample`/`CanonicalGraphSampleSpace`, high-probability `‖\|G - G^N‖|` |
| [ParticleSystem.lean](Papers/arxiv_2405_08623/ParticleSystem.lean) | Finite-`N` CTMC `particleJumpRate`, `discreteDrift`, `expectedParticleStateL2`, `summedTaylorRemainder`, Kolmogorov forward equations |
| [MeanFieldODE.lean](Papers/arxiv_2405_08623/MeanFieldODE.lean) | Continuum rate regularity `IsPiecewiseLipschitzRates`, `graphonDrift`, `drift_lipschitz`, `hasFDerivAt_graphonDrift` |
| [MeanFieldFlow.lean](Papers/arxiv_2405_08623/MeanFieldFlow.lean) | Smooth cutoff flow `graphonODE`, well-posedness and `C^∞` initial-data regularity, simplex invariance `IsStateDensityProfile`, variational equations |
| [CellProjection.lean](Papers/arxiv_2405_08623/CellProjection.lean) | Orthogonal cell projections `cellProjCLM`/`cellComplCLM`, localized `L¹`-to-`L²` estimates, drift-derivative localization |
| [DriftDifference.lean](Papers/arxiv_2405_08623/DriftDifference.lean) | Bridge `discreteDriftL2_eq_graphonDrift_sampled` and sharp drift-difference bounds |
| [SpikeSmoothRemainder.lean](Papers/arxiv_2405_08623/SpikeSmoothRemainder.lean) | `O(N^(-3/2))` / `O(N^(-2))` variational bounds along single-particle jumps and summed Taylor remainder `O(1/N)` bound |
| [ApproximationAccuracy.lean](Papers/arxiv_2405_08623/ApproximationAccuracy.lean) | Interpolation curve `nuCurve`, `hasDerivWithinAt_nuCurve`, Theorem 1, Corollaries 1–2, marginal cell projections |
| [LoadBalancingModel.lean](Papers/arxiv_2405_08623/LoadBalancingModel.lean) | Section 5.1 JSQ(2) kernel `lbGraphon`, degree `lbDegree`, Chernoff degree concentration, high-probability `‖\|lbTildeGraphon - tildeG^N‖|` |
| [Examples.lean](Papers/arxiv_2405_08623/Examples.lean) | Section 5.1 JSQ(2) accuracy and tail bounds, Section 5.2 bike-sharing accuracy and fleet invariance, joint non-vacuity witnesses |
| [Counterexamples.lean](Papers/arxiv_2405_08623/Counterexamples.lean) | Genuine-carrier counterexamples refuting unrepaired displays of Lemma 3, Lemma 8, Theorem 1, and Corollary 1 |

## Formalization Notes

Records compiled-source statement discrepancies identified during formalization of Sebastian Allmeier and Nicolas Gast, *"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems"* (`arXiv:2405.08623v1`, `graphon_accuracy.tex`), together with genuine-carrier counterexamples and formalization repairs.

### Substantive Statement Discrepancies (with Compiling Counterexamples)

### 1. Local Lipschitz Constant of `F^G` in Lemma 3 (`\label{lemma:drift_lipschitz}`, L850–856 vs. L875)
- **Source text (`arXiv:2405.08623v1`, L851)**: States $L_{\mathbf{F}^G} = 2(C_R |\mathcal{S}| + 2 C_R |\mathcal{S}|^2 \opnorm{G})$, whereas the final line of the proof (`L875`) derives $2(C_R |\mathcal{S}|^2 + 2 C_R |\mathcal{S}|^3 \opnorm{G})$.
- **Why the displayed statement fails**: In the second summand $(\bx_u - \by_u)^T \int_0^1 \mathbf{R}^{\mathrm{pair}}_{u,v,s} G_{u,v} \by_v \, dv$, summing over $|\mathcal{S}|$ rows, $|\mathcal{S}|$ columns, and $|\mathcal{S}|$ components $s \in \mathcal{S}$ produces an $|\mathcal{S}|^2$ growth factor in the $L^2$ constant that does not vanish when $\opnorm{G} \to 0$ while $\|G\|_\infty = 1$ (since $G \equiv 1$ on small strips can have $\opnorm{G} = O(\sqrt{\varepsilon})$ while $\int_0^1 G_{u,v} y_v\, dv$ remains $\Theta(1)$ on $u \in (0, \varepsilon]$).
- **Counterexample (`Counterexamples.lean`)**: `exists_counterexample_lemma3_drift_lipschitz` constructs `S = Fin 16`, constant rates `rUni = 0`, `rPair = 1` (`C_R = 1`), and symmetric `(0, 1]`-valued graphon `G u v = if u ≤ 10⁻⁶ ∨ v ≤ 10⁻⁶ then 1 else 10⁻⁶` (`kernelL2OpNorm G ≤ 2 / 1000`), together with bounded profiles `‖x‖, ‖y‖ ≤ 1` and `|x s u|, |y s u| ≤ 1`, violating `2 (C_R |S| + 2 C_R |S|^2 ‖|G‖|) ‖x - y‖`.
- **Formalization repair (`MeanFieldODE.lean`)**: `drift_lipschitz` establishes the exact bound `driftLipschitzConst S C_R G := 2 * (C_R * |S|^2 + 2 * C_R * |S|^3 * kernelL2OpNorm G)` matching L875.

### 2. Missing Square Root in Lemma 8 (`\label{lemma:lipschtiz_discretization_error}`, Appendix A.4, L1329–1346)
- **Source text (`arXiv:2405.08623v1`, L1333 & L1341–1342)**: Applies Cauchy–Schwarz without taking the square root of $\int_0^1 (B(u,v) - B^N(u,v))^2 dv$, stating
  $$\int_0^1 \left|\int_0^1 (B(u,v) - B^N(u,v)) f(v)\, dv\right| du \le \frac{2 L_B + 16 C_B^2 K}{N} - \frac{16 C_B^2 K^2}{N^2}$$
  under Definition 2 (`IsLargeEnoughN`).
- **Why the displayed statement fails**: When $B$ has $K \ge 1$ jump discontinuities that do not align with $\{k / N\}$, $B - B^N$ has error $\Theta(1)$ on $K$ boundary strips of width $1/N$, giving $\int |B - B^N|^2 = \Theta(K/N)$ and operator norm $\Theta(\sqrt{K/N}) \gg 1/N$. Only when $K = 0$ (globally Lipschitz) or breakpoints lie on $1/N\mathbb{Z}$ does the error drop to $O(1/N)$.
- **Counterexample (`Counterexamples.lean`)**: `exists_counterexample_lemma8_discretization_error` constructs a symmetric `(0, 1]`-valued `2 × 2` block graphon `B` (`K = 1` at `1 / 2`, `L_B = 0`, `C_B = 1`), `δ = 1 / 3`, odd `N = 10001` satisfying `IsLargeEnoughN`, and `f : UnitIocL2` with `‖f‖ ≤ 1`, strictly violating the printed `(2 L_B + 16 C_B^2 K)/N - 16 C_B^2 K^2 / N^2` bound.
- **Formalization repair (`DiscretizationError.lean`)**: Proves the exact squared Hilbert–Schmidt estimate `4 L_B^2 / N^2 + 16 C_B^2 K / N - 16 C_B^2 K^2 / N^2` for `2 * K ≤ N` (`integral_sq_sub_detSampleKernel_le_of_two_mul_le`), its `O(1/N + √(K/N))` operator-norm consequence (`kernelL2OpNorm_sub_detSampleKernel_le_of_two_mul_le`, `kernelL2OpNorm_sub_detSampleKernel_le`), and the exact `2 L_B / N` bound when `K = 0` or `IsGridAlignedPartition` holds (`kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned`).

### 3. Unaligned Discontinuous Rates or Graphon in Lemma 7, Theorem 1, Corollary 1, and Corollary 2
- **Source text (`arXiv:2405.08623v1`, L593–599, L617–623, L635–643, L987–996, L1273–1279)**: Propagates the un-square-rooted Lemma 8 bound into Lemma 7 (`O(1/N + \opnorm{G - G^N})`), Theorem 1 (`C_A/N + C_B \opnorm{G^N - G}`), Corollary 1 (`(C_A + C_B C_{G^N})/N`), and Corollary 2 (`C_A/N + C_B \psi_G(N)`, whose proof at L987–996 substitutes $\opnorm{G^N - G} \le \psi_G(N)$ directly into Theorem 1) for piecewise Lipschitz rates `rUni, rPair` (`K_R \ge 1`) and piecewise Lipschitz graphon `G` (`K_G \ge 1`).
- **Why the displayed statement fails**: Whenever a jump discontinuity of `rUni`/`rPair` (`K_R ≥ 1`) or `G` (`K_G ≥ 1`) falls inside an odd-grid cell `((N-1)/(2N), (N+1)/(2N)]`, evaluating at the right endpoint `gridPoint N m` yields an $O(1)$ discrepancy over a cell of measure $1/N$, creating an $L^2((0, 1])^S$ error of exact order $\Omega(1/\sqrt{N})$ (`‖x_cell‖_{L^2} = 1/\sqrt{N}`). In Theorem 1 and Corollary 1 this breaks even arbitrary existential constants `(C_A, C_B)` and `C`, while in Corollary 2 the printed `C_A / N + C_B \psi_G(N)` bound (with Theorem 1's constants `(C_A, C_B)`) omits the `C_J \sqrt{K_R / N}` rate-discretization term whenever `rUni`/`rPair` have unaligned `K_R ≥ 1` breakpoints.
- **Counterexamples (`Counterexamples.lean`)**:
  - `exists_counterexample_theorem1_unaligned_rate` exhibits `S = Bool`, constant graphon `G ≡ 1` (`K_G = 0`, `‖|G - G^N‖| = 0`), and `K_R = 1` rates jumping at `1 / 2`, where `‖E[X^N(1)] - Φ(1, X(0))‖` beats `C_A / N + C_B ‖|G - G^N‖|` for every `C_A, C_B` along odd `N = 2m + 1`.
  - `exists_counterexample_corollary1_unaligned_graphon` exhibits `S = Fin 3`, constant rates (`K_R = 0`), and a symmetric `K_G = 1` `(0, 1]`-valued block graphon jumping at `1 / 2`, beating `C / N` for every `C` along odd `N = 2m + 1`.
- **Formalization repair (`DriftDifference.lean`, `ApproximationAccuracy.lean`)**: Proves sharp general `O(1/N + √(K_R/N) + ‖|G - G^N‖|)` bounds (`approximation_accuracy_general`, `corollary_het_approx_results_general`, `corollary_graphon_results_general`) for arbitrary `K_R, K_G ≥ 0`, and exact `O(1/N + ‖|G - G^N‖|)`, `O(1/N)`, and `O(1/N + ψ_G(N))` bounds whenever rates/graphons are globally Lipschitz (`K = 0`, covering both Section 5 examples) or grid-aligned (`approximation_accuracy`, `corollary_het_approx_results`, `corollary_graphon_results`, and their `_of_gridAligned` variants).

### 4. Section 5.2 Heterogeneous Bike-Sharing Parameter Ranges (`\label{sec:bike_example}`, L742–759)
- **Source text (`arXiv:2405.08623v1`, L742–764)**:
  1. Defines `G_B(u, v) := p_B(v) / ∫₀¹ p_B(ν) dν` with `p_B(v) = 1 - 0.5 v` (giving `∫₀¹ p_B = 3/4` and `G_B(u, v) = (4/3)(1 - v/2)`), exceeding `1` on `v ∈ (0, 1/2)`.
  2. Writes `p_B(k/N) / ∫₀¹ p_B` in the finite-`N` arrival rate at station `k` (evaluating `p_B` at station `u`, whereas `G_B(u, v)` wrote `p_B(v)`), and writes the continuum drift `(p_B(u)/∫ p_B)(M - ∫₀¹ ∑_{s=0}^{K_B} x_{v,s} dv) μ_B 1_{s < K_B} - λ_B 1_{s > 0}`, which uses fleet `M = ⌊α N⌋` without `1/N` rescaling, omits the occupancy weight `s` inside `∑ s x_{v,s}`, and omits the negative outflow / positive inflow terms.
  3. Requires per-station rate `μ_B * (α - s_l)` when substituting `M = α N`, which becomes negative whenever `s_l > α` (`α < K_B`, such as `α = 7, K_B = 10`).
- **Counterexamples (`Examples.lean`)**:
  - `bike_literal_graphon_gt_one` proves `(4/3)(1 - v/2) > 1` on `(0, 1/2)` and `¬ IsWeightGraphon`.
  - `bike_literal_pair_rate_neg` proves unclamped `c * (α - s_l) < 0` at `s_l = K_B` whenever `α < K_B` (`¬ IsNonnegRates`).
- **Formalization resolution (`Examples.lean`)**: Uses normalized `(0, 1]`-valued `bikeGraphon u v := (2/3) * (1 - u/2)` paired with rescaled nonnegative `bikePairRate K_B mu α := 2 * mu * max (α - s_l) 0` (matching the exact literal product `(p_B(u)/(3/4)) * μ_B * max(α - s_l, 0)`), proves exact discrete/continuum drift and `O(1/N)` accuracy (`bike_discreteDrift_eq`, `bike_coeFn_graphonDrift_eq`, `bike_corollary_het_approx_results`), and additionally proves exact fleet-capacity invariance (`bikeLiteralJumpRate_eq_zero_of_sum_le_of_lt_sum`) and generator equivalence at `M = K_B * N` with `(mu / N)` per-destination scaling reconciling L748 vs. L758 (`bikeLiteralJumpRate_eq_particleJumpRate`).

### Additional Formalization & Display Notes

- **Definition 1 (`\label{def:piecewise_lipschitz_graphon}`, L346)**: Partition endpoints write $0 = a_0 < a_1 < \dots < a_{K_G} = 0$ with $k_1, k_2 \in [K + 1]$; `IocPartition K` formalizes `K + 1` intervals $(a_i, a_{i+1}]$ with `a 0 = 0` and `a (K + 1) = 1`, matching `K = 0` for globally Lipschitz kernels.
- **Taylor Remainder `R_1` in Appendix A.1–A.2 (L1134, L1238)**: Appendix A.1 (`\label{lemma:nu_derivative}`, L1134) and Appendix A.2 (`\label{lemma:remainder_bound}`, L1238) write an extra $(1 - \delta)$ factor in front of $(D_x \Phi(\dots) - D_x \Phi(\dots))$ (which should appear only before $D^2 \Phi$ after integration by parts) and `τ - δ` in L1238; Appendix A.5 at `n = 1` (`1 ≤ n`) has weight $(1 - \theta)^0 = 1$, which gives the exact identity formalized in `TaylorRemainder.lean`.
- **Lemma 5 (`\label{lemma:nu_derivative}`, L1089 & L1114)**: L1089 displays a scalar coordinate sum with mismatched dummy variables `v, s` and `du`, and L1114 omits the minus sign from $\frac{d}{d\tau}\Phi(t - \tau, x)$; `hasDerivWithinAt_nuCurve` formalizes the exact `GraphonStateL2 S`-valued derivative.
- **Section 5.1 Drift Display (`\label{subsec:load_balancing_example}`, L677 & L689)**: The continuum drift display prints the arrival inflow minus departure outflow without subtracting arrival outflow or adding service inflow, and uses `(X_{l,s'})` for `(X_{l,s_l})`; `lb_discreteDrift_eq` and `lb_coeFn_graphonDrift_eq` establish the exact conservative inflow-minus-outflow identities.
