# Decentralized Sum-of-Nonconvex Optimization (`arXiv:2402.02356v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Decentralized Sum-of-Nonconvex Optimization* by Zhuanghua Liu and
Bryan Kian Hsiang Low (`arXiv:2402.02356v1`, submitted 2024-02-04).

## Source & Attribution

- **Title**: *Decentralized Sum-of-Nonconvex Optimization*
- **Author(s)**: Zhuanghua Liu, Bryan Kian Hsiang Low
- **Copyright**: Copyright © 2024 Zhuanghua Liu, Bryan Kian Hsiang Low (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02356 (`arXiv:2402.02356v1`, 2024-02-04); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: Covers 100% of the compiled mathematical definitions, algorithms,
  lemmas, theorems, and corollaries in `{main,appendix}.tex`,
  including `FastMix` spectral contraction, the single-epoch decentralized SVRG inner loop,
  centralized SVRG, `PMGT-SVRG`, `PMGT-KatyushaX` (strongly convex linear convergence and SFO /
  communication complexities), and the Tikhonov-regularized general convex extension (`σ = 0`).
- **Repaired statements**: Several intermediate inequalities and theorem constants in the source
  preprint fail under its standing assumptions (off-consensus `ℓ₁ ℓ₂` gradient differences when
  `ℓ₁ < ℓ₂`, division by `σ_f = 0`, `(1 - p)⁻¹` at `p = 1`, dropped `outer_recur` factor of `10`,
  `128 L / σ` and `1750 L / (σ τ⁴)` distance bounds when `σ_ψ ≫ L`, non-causal outer tracking
  in Algorithm 3, and circular `ε_f` in the general convex reduction). Each discrepancy is paired
  with a compiling genuine-carrier counterexample in `ErrataAndWitnesses.lean` and a sharp
  proved repair in the corresponding module; the literal `ψ = 0` constants of Theorem 1 are also
  recovered separately in `theorem_strong_convex_zero_psi`. See [Formalization Notes](#formalization-notes).
- **Non-theorem sections**: Section 6 (`main.tex:754-823`, empirical plots on synthetic Bernoulli
  and Covtype shift-and-invert PCA benchmarks) consists of numerical experiments rather than
  mathematical theorems and is outside formal theorem scope, though `ErrataAndWitnesses.lean`
  provides fully verified non-degenerate quadratic sum-of-nonconvex `ProblemSpec` and
  `GeneralConvexSpec` instantiations.

## Module Map

| Module | Role & Key Declarations |
| :--- | :--- |
| `Papers/arxiv_2402_02356.lean` | Umbrella export re-exporting all 20 modules below |
| `Defs.lean` | `IsLowerUpperSmooth`, `smooth_bound`, `mirror_desc`, `prox_lemma`, `geometricMeasure_integral_sub_succ`, `fastMixParam`, `fastMix`, `ProblemSpec`, `compObj`, `totalStrong`, `avg_sq_norm_compGrad_sub_le`, `existsUnique_minimizer` |
| `FastMix.lean` | `finiteMean_fastMix`, `fastmix_lemma`, `fastmix_lemma_succ` (spectral Chebyshev proof) |
| `InnerSVRGMeasures.lean` | `EpochSample`, `unifBatchMeasure`, `unifTapeMeasure`, `epochMeasure`, geometric tower & integrability equivalences |
| `InnerSVRGTrace.lean` | `innerGradEst`, `innerW`, `innerS`, `innerV`, `innerWExit`, `innerWMean`, `decentral_grad`, `innerW_consensus_sq_le`, `innerS_consensus_sq_le` |
| `InnerSVRGConsensus.lean` | `expected_v_diff_sq_le`, `innerConsensusStep_le`, `inner_lemma_1`, `inner_exit_consensus_le` |
| `InnerSVRGVariance.lean` | `inner_lemma_2_pointwise`, `inner_lemma_2`, `variance_lemma`, `innerJ` |
| `InnerSVRGIntegrability.lean` | `inner_step_descent_le`, `inner_step_potential_le`, `inner_geometric_summable`, geometric integrability bounds |
| `InnerSVRG.lean` | `lemma_inner_integrable`, `lemma_inner`, `lemma_inner_exit_consensus` |
| `KatyushaXOuter.lean` | `katyushaXMeasure`, `KatyushaXState`, `katyushaXStep`, `katyushaXTrace`, `KatyushaXMeanInvariant`, `katyushaX_qBar_isMin`, `x_recur_lemma`, `kxZOut`, `katyushaXZOut_step_le` |
| `KatyushaXRecurrence.lean` | `katyushaX_inner_step_integrable`, `katyushaX_out_recursive_form`, `katyushaX_outer_recur`, `katyushaX_lyapunov_step_le` |
| `KatyushaXParameters.lean` | `exists_fastMix_rounds`, `katyushaXStepSize`, `katyushaXMomentum`, `katyushaXDualStep`, `epochStopProb`, `katyushaX_params_valid`, `katyushaXMixingThreshold` |
| `KatyushaXConvergence.lean` | `katyushaXTrace_integrable`, `katyushaXTrace_lyapunov_zOut_le` |
| `PMGTKatyushaXTheorem.lean` | `theorem_strong_convex_of_params`, `theorem_strong_convex`, `theorem_strong_convex_zero_psi`, `remark_strong_convex_complexity`, `corollary_strong_complexity`, `pmgt_katyushaX_complexity` |
| `CentralizedSVRGMeasures.lean` | `CentEpochSample`, `centTapeMeasure`, `centEpochMeasure`, `centOuterMeasure` |
| `CentralizedSVRGInner.lean` | `centSvrgInnerStep`, `centSvrgTapeW`, `centSvrgStep`, `centSvrgTrace`, `lem_SVRG` |
| `CentralizedSVRG.lean` | `centralized_svrg_theorem`, `centSvrgMinibatchGradEst`, `centralized_svrg_minibatch_theorem` |
| `PMGTSVRGOuter.lean` | `outerEpochMeasure`, `SvrgOuterState`, `svrgOuterStep`, `svrgOuterTrace`, `svrgSHatNext_consensus_sq_le`, `svrgOuterStep_potential_le` |
| `PMGTSVRG.lean` | `theorem_strong_at`, `theorem_strong`, `theorem_strong_SVRG` |
| `GeneralConvex.lean` | `GeneralConvexSpec`, `tikhonovPsi`, `tikhonovSpec`, `tikhonov_katyushaX_convergence`, `theorem_general_convex`, `theorem_general_convex_zero_init` |
| `ErrataAndWitnesses.lean` | `witnessProblemSpec`, `witnessProblemSpecZeroF`, `witnessGeneralConvexSpec`, Counterexamples 1–7, end-to-end instantiation witnesses (`witness_pmgt_svrg*`, `witness_pmgt_katyushaX*`, `witness_pmgt_general_convex*`) |

## Source-to-Lean Correspondence

| Compiled TeX Item | Lean Declaration(s) |
| :--- | :--- |
| Definition 1 (`main.tex:383-401`) | `StrongConvexOn`, `TauCeti.HasLipschitzGrad`, `IsLowerUpperSmooth` |
| Definition 2 (`main.tex:414-420`) | `Matrix.IsGossipMixing` (`PaperLib.LinearAlgebra.Matrix.ChebyshevGossip`) |
| Theorem (`main.tex:432-445`) | `theorem_strong_SVRG` |
| Algorithm 1 (`main.tex:525-558`) | `KatyushaXState`, `katyushaXInitState`, `katyushaXStep`, `katyushaXTrace`, `katyushaXQArg_eq_main` |
| Algorithm 2 (`main.tex:560-573`) | `fastMixParam`, `fastMix` |
| Theorem (`main.tex:634-649`) | `theorem_strong_convex_of_params`, `theorem_strong_convex`, `theorem_strong_convex_zero_psi` |
| Remark (`main.tex:650-663`) | `remark_strong_convex_complexity` |
| Corollary (`main.tex:668-678`) | `corollary_strong_complexity`, `pmgt_katyushaX_complexity` |
| Lemma (`main.tex:689-696`) | `fastmix_lemma`, `fastmix_lemma_succ`, `finiteMean_fastMix` |
| Proof sketch inner lemmas (`main.tex:700-744`) | `lemma_inner_exit_consensus`, `inner_lemma_2`, `variance_lemma`, `lemma_inner` |
| Geometric expectation (`appendix.tex:14-23`) | `geometricMeasure_integral_eq`, `geometricMeasure_integral_sub_succ` |
| Lemma (`appendix.tex:24-29`) | `smooth_bound`, `avg_sq_norm_compGrad_sub_le` |
| Lemma (`appendix.tex:48-57`) | `mirror_desc` |
| Lemma (`appendix.tex:70-79`) | `decentral_grad` (repaired via `localGrad_norm_sub_le` + `avg_sq_norm_compGrad_sub_le`) |
| Lemma (`appendix.tex:92-110`) | `prox_lemma` |
| Lemma (`appendix.tex:140-150`) | `finiteMean_innerS_eq`, `innerW_consensus_sq_le`, `innerS_consensus_sq_le` |
| Lemma (`appendix.tex:171-177`) | `unbiased_innerGradEst`, `expected_v_diff_sq_le` |
| Lemma (`appendix.tex:271-278, 281-284`) | `innerConsensusStep_le`, `inner_lemma_1` |
| Lemma (`appendix.tex:348-358`) | `inner_lemma_2_pointwise`, `inner_lemma_2` |
| Lemma (`appendix.tex:423-428`) | `variance_lemma` |
| Lemma (`appendix.tex:458-465`) | `lemma_inner_integrable`, `lemma_inner` |
| Lemma (`appendix.tex:570-580`) | `katyushaX_qBar_isMin`, `x_recur_lemma` |
| Lemma (`appendix.tex:605-645`) | `katyushaXXNext_consensus_sq_le`, `katyushaXSHatNext_consensus_sq_le`, `katyushaXYNext_consensus_sq_le`, `katyushaXQNext_consensus_sq_le`, `katyushaXZOut_step_le` |
| Theorem (`appendix.tex:855-864`) | `katyushaXTrace_integrable`, `katyushaXTrace_lyapunov_zOut_le`, `theorem_strong_convex_of_params` |
| Lemma (`appendix.tex:885-899`) | `katyushaX_out_recursive_form` |
| Lemma (`appendix.tex:958-979`) | `katyushaX_outer_recur`, `katyushaX_lyapunov_step_le` |
| Lemma (`appendix.tex:1148-1153`) | `lem_SVRG` |
| Theorem (`appendix.tex:1154-1159`) | `centralized_svrg_theorem`, `centralized_svrg_minibatch_theorem` |
| Algorithm 3 (`appendix.tex:1192-1218`) | `SvrgOuterState`, `svrgInitState`, `svrgOuterStep`, `svrgOuterTrace` |
| Lemma (`appendix.tex:1221-1231`) | `svrgSHatNext_consensus_sq_le`, `svrgOuterStep_phi_le` |
| Theorem (`appendix.tex:1311-1317`) | `theorem_strong_at`, `theorem_strong` |
| Theorem (`appendix.tex:1400-1413`) | `tikhonovSpec`, `tikhonov_katyushaX_convergence`, `theorem_general_convex`, `theorem_general_convex_zero_init` |

## Formalization Notes

This note documents mathematical discrepancies observed in the compiled LaTeX source of
Zhuanghua Liu and Bryan Kian Hsiang Low, *Decentralized Sum-of-Nonconvex Optimization*
(`arXiv:2402.02356v1`, 2024-02-04), together with their compiling genuine-carrier counterexamples
in `Papers/arxiv_2402_02356/ErrataAndWitnesses.lean` and the sharp repaired theorems proved in the
formalization.

### 1. Discrepancies Verified by Compiling Counterexamples

### 1.1 Off-Consensus `(ℓ₁, ℓ₂)` Gradient-Difference Bounds
- **Source locations**: `appendix.tex:70-79`, `appendix.tex:205-209`,
  `appendix.tex:407-409`, `appendix.tex:425, 444-451`, `appendix.tex:638-643, 668`, and
  `appendix.tex:1238`.
- **Discrepancy**: From component `(ℓ₁, ℓ₂)`-smoothness (`smooth_bound`, `appendix.tex:24`) and
  convexity of the global average `f = (mn)⁻¹ ∑_{i,j} f_{i,j}`, averaging over all `(i, j)` at a
  **common pair of points** `(x, y)` gives `((mn)⁻¹ ∑_{i,j} ‖∇f_{i,j}(x) - ∇f_{i,j}(y)‖²) ≤
  ℓ₁ ℓ₂ ‖x - y‖²` (`avg_sq_norm_compGrad_sub_le`). The appendix repeatedly applies the same
  `ℓ₁ ℓ₂` constant off consensus—e.g. claiming `m⁻¹ ∑_i ‖∇f_i(w̄) - ∇f_i(w_i)‖² ≤ (ℓ₁ ℓ₂ / m)
  ∑_i ‖w_i - w̄‖²` in `appendix.tex:407-409` and similarly bounding
  `‖∇f_{i,j}(w_i^t) - ∇f_{i,j}(w̄^t)‖²` or `‖∇f_i(x_i^{k+1}) - ∇f_i(x_i^k)‖²` via `ℓ₁ ℓ₂`
  (`appendix.tex:205-209, 425, 444-451, 638-643, 668, 1238`). When `ℓ₁ < ℓ₂` and individual
  components `f_{i,j}` are nonconvex, `f_{i,j}` and `f_i` are only `ℓ₂`-Lipschitz gradient, not
  `√(ℓ₁ ℓ₂)`-Lipschitz gradient.
- **Counterexamples**: `counterexample_smooth_bound_off_consensus` (on `witnessProblemSpec` with
  `ℓ₁ = 2, ℓ₂ = 3`, giving `9 > 6`) and `counterexample_decentral_grad_off_consensus` (on
  `counterexampleDegradSpec` with `ℓ₁ = 1, ℓ₂ = 2`, giving `6 > 4`).
- **Repair**: Off-consensus differences use `P.ℓ₂²` (`localGrad_norm_sub_le`), while consensus
  average-point differences `‖w̄^t - w̄^0‖²`, `‖x̄^{k+1} - x̄^k‖²`, and `‖ȳ^k - ȳ^{k-1}‖²` retain
  `P.ℓ₁ * P.ℓ₂` (`InnerSVRGTrace`, `InnerSVRGConsensus`, `InnerSVRGVariance`, `KatyushaXOuter`,
  `PMGTSVRGOuter`).

### 1.2 Division by `σ_f` in `inner_lemma_2` When `σ_f = 0`
- **Source locations**: `main.tex:405-406`, `appendix.tex:353, 400`.
- **Discrepancy**: The standing formulation (`main.tex:405-406`) explicitly permits `σ_f = 0` when
  `σ = σ_f + σ_ψ > 0`, whereas `appendix.tex:353, 400` places `σ_f` in denominators
  (`ℓ₁ ℓ₂ / (σ_f m)` and Young bound `σ_f⁻¹ ‖e‖²`).
- **Counterexample**: `counterexample_sigma_f_zero_inner` on `witnessProblemSpecZeroF`
  (`σ_f = 0, σ_ψ = 1`), where `σ_f⁻¹ ‖e‖² = 0 < 10 = ‖e‖ ‖w̄ - u‖ - (σ_f / 4) ‖w̄ - u‖²`.
- **Repair**: `InnerSVRGVariance.inner_lemma_2` splits `w̄^t - u = (w̄^t - w̄^{t+1}) + (w̄^{t+1} - u)`
  and shifts half of `(σ_f / 2) ‖w̄^t - u‖²` onto `w̄^{t+1}` under `η ≤ 1 / (4 * P.L)`, replacing
  `σ_f⁻¹` with `(totalStrong P)⁻¹` uniformly for all `σ_f ≥ 0`.

### 1.3 Geometric Expectation Formula at `p = 1` (`t₀ = 1`)
- **Source locations**: `appendix.tex:17`.
- **Discrepancy**: The geometric expectation identity `(p / (1 - p)) (D₀ - 𝔼[D_T])`
  (`appendix.tex:17`) divides by `0` when `t₀ = ⌈n / b⌉ = 1` (`p = 1`).
- **Counterexample**: `counterexample_geom_p_one` (`D n = n` at `p = 1` yields `-1 ≠ 0`).
- **Repair**: `Defs.geometricMeasure_integral_sub_succ` proves the cleared-denominator identity
  `(1 - p) ∫ (D n - D (n + 1)) = p (D 0 - ∫ D)`, and `InnerSVRGConsensus.inner_lemma_1` avoids
  `1 - p` in denominators, holding for all `p ∈ (0, 1]`.

### 1.4 Dropped Factor of `10` and Asymmetric `ρ²` Prefactors in `outer_recur`
- **Source locations**: `appendix.tex:994-1000`.
- **Discrepancy**: The intermediate lines `appendix.tex:994-996` drop `ρ²` from the `q`-consensus
  (`2 τ² (...)`) and `x`-consensus (`6 ℓ₁ ℓ₂ J η²`) terms while retaining `ρ²` on `y` and `ŝ`;
  at `τ = 1` (permitted in Algorithm 1, `main.tex:530`), the `q`-consensus coefficient is at least
  `2 J > J b` for `b = 1` regardless of `M`. Moreover, the subsequent chain `appendix.tex:997-1000`
  asserts `2 (2 J + (4 η m)⁻¹ + 9 ℓ₁ ℓ₂ η² J) ≤ J b` and bounds the sum by `J b ‖z_{out}^k‖²`,
  which fails for all `b = 1` and `(4 η m)⁻¹ ≤ J` (`≥ 4 J > J`).
- **Counterexample**: `counterexample_outer_recur_factor` on `witnessProblemSpec` (`b = 1, t₀ = 2`).
- **Repair**: Under `40 ρ² ≤ 1` and `128 ρ² η² ℓ₂² ≤ 1`, `KatyushaXRecurrence.katyushaX_outer_recur`
  absorbs all four consensus terms directly into `(1 / 4) innerJ P b η * kxZOut η st` (which also
  satisfies `≤ 10 * innerJ P b η * b * kxZOut η st`).

### 1.5 PMGT-KatyushaX Distance Bounds `128 L / σ` and `1750 L / (σ τ⁴)` When `σ_ψ ≫ L`
- **Source locations**: `main.tex:642, 647`,
  `appendix.tex:1112, 1136`.
- **Discrepancy**: The proof replaces `F(ȳ^0) - F(x*)` by `(L / 2) ‖ȳ^0 - x*‖²`, which only
  holds when `ψ = 0` (smooth objective) and fails when `ψ` is nonsmooth or `σ_ψ ≫ L` (making
  `128 L / σ < 1` and `1750 L / (σ τ⁴) < 1` already at `k = 0`).
- **Counterexample**: `counterexample_strong_convex_iterate_bound` on `highPsiProblemSpec`
  (`L = 1, σ_f = 1, σ_ψ = 40000`, `x* = 0`, `x^0 = (1, 0)` at `k = 0`).
- **Repair**: `PMGTKatyushaXTheorem.theorem_strong_convex` proves the general bound
  `rInv ^ k * (‖x0 - x*‖² + (C / σ) (F(x0) - F(x*)))` valid for arbitrary continuous convex
  `σ_ψ`-strongly convex `ψ`, while `theorem_strong_convex_zero_psi` recovers the exact literal
  coefficients `128 L / σ` and `1750 L / (σ τ⁴)` whenever `ψ = 0`.

### 1.6 Centralized SVRG `f(y^0) - f(x*)` vs `F(y^0) - F(x*)`
- **Source locations**: `appendix.tex:1154-1180`.
- **Discrepancy**: The theorem statement (`appendix.tex:1157`) writes `𝔼[F(y^k) - F(y^0)]`
  bounded by a multiple of `f(y^0) - f(x*)`, whereas `f(y^0) - f(x*)` can be strictly negative at
  the composite minimizer `x* = argmin (f + ψ)` while `0 ≤ F(y) - F(x*)`.
- **Counterexample**: `counterexample_centralized_svrg_smooth_only` on `shiftedPsiProblemSpec`.
- **Repair**: `CentralizedSVRG.centralized_svrg_theorem` and `centralized_svrg_minibatch_theorem`
  state and prove the bound on `𝔼[F(y^{k+1}) - F(x*)]` in terms of `F(y^0) - F(x*)`.

### 1.7 General Convex Tikhonov Parameter `ε_f` and Unguarded Logarithm
- **Source locations**: `appendix.tex:1402-1410, 1430, 1435`.
- **Discrepancy**: Setting `ε_f = min(ε, ε / ‖x_ε^*‖²)` (`appendix.tex:1402`) is circular because
  `x_ε^*` depends on `ε_f` (and collapses to `0` at `x_ε^* = 0` under totalized division by zero),
  the complexity logs (`appendix.tex:1405, 1410`) omit guards when `F(ȳ^0) - F(x*) < ε` (and have
  a parenthesis typo `F(\bar{y}^0 - F(x^*))`), and `appendix.tex:1430, 1435` write
  `(ε_f / 2) max(‖x_ε^*‖², 1)` in place of `(ε_f / 2) ‖x*‖²`.
- **Counterexample**: `counterexample_general_convex_log_and_tikhonov` on
  `zeroMinGeneralConvexSpec` and `witnessGeneralConvexSpec`.
- **Repair**: `GeneralConvex.theorem_general_convex` chooses the non-circular parameter
  `ε_f = min ε (ε / max 1 ‖x*‖²)` for a fixed minimizer `x*` of `F` and uses guarded logarithms
  `Real.log (max 1 (...))`.

### 2. Additional Formalization and Indexing Notes

- **Algorithm 1 initial gradient tracker (`main.tex:533`)**: `main.tex:533` initializes
  `\hat{s}_i^0 = ∇F(x_0)`, which is undefined when `ψ` is nonsmooth; `katyushaXInitState`
  initializes `\hat{s}_i^0 = ∇f(x_0)` (`globalGrad P x0`), matching the average of local smooth
  gradients `∇f_i(x_0)` required by gradient tracking.
- **Algorithm 2 (`FastMix`, `main.tex:560-573, 689-696`)**: the loop `for k = 0..M` performs
  `M + 1` steps while Lemma `fastmix_lemma` states the bound for `M` steps (and writes `λ₂(L)`
  for `λ₂(W)` under the symmetric doubly-stochastic spectral gap `0 ≤ λ₂(W) < 1`). Both
  `fastmix_lemma` (`M` steps) and `fastmix_lemma_succ` (`M + 1` steps) are proved in `FastMix.lean`.
- **Inner consensus absorption (`appendix.tex:625, 690-706`)**: `KatyushaXOuter` uses the direct
  coefficients `11 ρ²`, `8 ρ⁴`, `384 ρ⁴` from `lemma_inner_exit_consensus` in place of the
  collapsed `(1 + 16 ρ² η² ℓ₁ ℓ₂ t₀)` prefactor.
- **Minor notation typos in `appendix.tex`**: `appendix.tex:890` writes `(1 - τ_k)` inside the
  `48 ρ² ... / σ` multiplier on `F(ȳ^k) - F(x*)` while `appendix.tex:943` has `(1 - τ_k)²` (both
  agree under `1 - τ_k ≤ 1`); `appendix.tex:1149` (`lem:SVRG`) writes `\tilde{∇}_t = ∇f(w_t)`
  instead of unbiasedness `𝔼[\tilde{∇}_t] = ∇f(w_t)`.
- **Algorithm 3 (`PMGT-SVRG`, `appendix.tex:1199-1237, 1376-1385`) and `main.tex:437, 441`**:
  Algorithm 3 omits `\hat{s}^0` initialization, overwrites `w^0 = FastMix(y^k, M)` with `w_i^0 = y_i^k`,
  includes an unused Katyusha update `q_i^{k+1}`, and writes the non-causal tracking update
  `∇f_i(y_i^{k+1}) - ∇f_i(y_i^k)` in `appendix.tex:1201, 1224, 1237`; `PMGTSVRGOuter` implements
  the causal update `ν_i^{k+1} = \hat{s}_i^k + ∇f_i(y_i^k) - ∇f_i(y_i^{k-1})`. In addition,
  `PMGTSVRG` caps the geometric contraction base at `r = min 2 (1 + t₀ η σ / 4)` so the geometric
  tail sum in `appendix.tex:1376-1385` holds when `σ_ψ ≫ L`, and retains `2 + (t₀ η σ)⁻¹` inside
  `logTerm` (`main.tex:437, 441`).
