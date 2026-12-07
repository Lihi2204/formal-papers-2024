# Unraveling the Gradient Descent Dynamics of Transformers (`arXiv:2411.07538v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the literal statement discrepancies and convention choices identified while formalizing Bingqing Song, Boran Han, Shuai Zhang, Jie Ding, and Mingyi Hong, *"Unraveling the Gradient Descent Dynamics of Transformers"* (`arXiv:2411.07538v1`, compiled `neurips2024.tex` up to `\end{document}` at line 1652). Each discrepancy has a formal Lean counterexample constructed on the paper's actual Transformer operators satisfying every stated standing assumption, alongside the sharp amended theorem proved under standard Lean axioms.

---

### 1. Theorem 1: Multi-Head Contraction Rate under Block-Diagonal `W^V`

- **Source location**: `arXiv:2411.07538v1`, `neurips2024.tex:395-404` (Theorem 1).
- **Note**: Theorem 1 writes the block-diagonal value weights as `W^V = diag(W_1^V, ..., W_H^V)` (`neurips2024.tex:320, 342`) and states linear convergence with rate `α = ‖W^O‖^2 (λ̲^B)^2` whenever `λ̲^B = σ_min(B_0) > 0`. For `H = 1` or for unconstrained dense matrices `W ∈ ℝ^{HD × Hd}`, this rate holds verbatim. For `H ≥ 2` with block-diagonal updates `W^V = diag(W_1^V, ..., W_H^V)`, however, each head's gradient is scaled independently by its own output projection slice `W_h^O ∈ ℝ^{d × 1}`, so the Polyak–Łojasiewicz constant is governed by `min_{1 ≤ h ≤ H} ‖W_h^O‖_2^2 · (λ̲^B)^2` (`minHeadOutputNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2`) rather than `‖W^O‖_2^2 · (λ̲^B)^2`.
- **Lean counterexamples** (`Papers/arxiv_2411_07538/SoftmaxValueConvergence.lean`):
  - `thm_wv_multihead_rate_counterexample` (`N = n = D = d = 1`, `H = 2`, `X_1 = y_1 = [1]`, `W_Q0 = W_K0 = W_V0 = 0`, `W^O = (1, 0)ᵀ`): satisfies `0 < minRowSingularValue B_0` (`B_0` has singular value `√2`), `0 < opNorm W_O = 1`, `α_lit = 2 > 0`, and both stepsize bounds at `η = 1 / 4`, yet `(1 - η * α_lit)^1 * softmaxLoss ... < softmaxLoss ... (gdVTraj ... 1)` for every `η > 0`.
  - `thm_wv_multihead_rate_counterexample_nonzero_heads` (`W^O = (1, 1)ᵀ`, where **every** head slice is nonzero with `minHeadOutputNorm W_O = 1 > 0`): satisfies `α_lit = 4 > 0` and both stepsize bounds at `η = 1 / 8`, yet `(1 - η * α_lit)^1 * softmaxLoss ... < softmaxLoss ... (gdVTraj ... 1)` for every `η > 0`.
- **Amended theorems** (`Papers/arxiv_2411_07538/SoftmaxValueConvergence.lean`):
  - General multi-head block-diagonal `W^V`: `softmaxLoss_gdVTraj_le` and `exists_softmaxLoss_gdVTraj_le` with rate `minHeadOutputNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2`.
  - Single-head (`H = 1`) specialization matching the literal formula: `softmaxLoss_gdVTraj_le_of_one` and `exists_softmaxLoss_gdVTraj_le_of_one`.
  - Unconstrained dense `W ∈ ℝ^{HD × Hd}` for all `H`: `softmaxLoss_denseV_le` and `exists_softmaxLoss_denseV_le`.

---

### 2. Theorem 2 and Corollary 1: Multi-Head Output-Norm Condition, `1/4` Rate Factor, and `softmaxQKVInitBound`

- **Source location**: `arXiv:2411.07538v1`, `neurips2024.tex:424-443` (Theorem 2, Eq. (10)), `neurips2024.tex:451-455` (Corollary 1, Eq. (12)), and Appendix 1.3 (`neurips2024.tex:846-953`).
- **Note**: Theorem 2 states convergence for `M = {W^Q, W^K, W^V}` with rate `β = ‖W^O‖^2 (λ̲^B)^2 > 0` (whereas Appendix 1.3 derives `μ = (1 / 4)(λ̲^B)^2 ‖W^O‖_2^2`) and denominator `‖W^O‖_2` in Eq. (10) under `λ̲^B > 0` alone. For `H ≥ 2`, if a single head slice `W_h^O` is zero (or small compared to `‖W^O‖_2`), `‖W^O‖_2` can be arbitrarily large while `(W^Q, W^K, W_h^V)` fail to satisfy the uniform PL condition needed for joint linear convergence. Corollary 1 (Eq. (12)) inherits the same multi-head `minHeadOutputNorm W_O` dependence. In addition, the formalization uses the Appendix 1.3 `1 / 4` factor in the contraction rate `(1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2` (rather than the main text's unscaled `β` or `γ`), and replaces the informal Eq. (10) ratio (which Appendix 1.3 pairs with `ν = 1 / 54`) with the explicit sufficient residual threshold `softmaxQKVInitBound` ensuring that the `(W^Q, W^K, W^V)` trajectory drifts remain inside unit operator-norm balls around initialization and preserve `σ_min(B_t) ≥ (1 / 2) σ_min(B_0)`.
- **Lean counterexamples**:
  - `SoftmaxQKVConvergence.lean` — `thm_qkv_multihead_counterexample` (`N = 1`, `n = 2`, `H = 2`, `D = 2`, `d = 1`, `W^O = (M_val, 0)ᵀ`): for every `ν > 0`, constructs weights with `0 < minRowSingularValue B_0`, `0 < opNorm W_O`, `0 < opNorm (blockDiag W_V0) = 1`, unit query/key norms on every head, and `0 < softmaxLoss ...`, satisfying every head's literal Eq. (10) inequality `≤ ν` (under both the Section 4 `σ_max(W^V)` and Appendix 1.3 `(2 / 3)(1 + σ_max(W^V))` conventions), yet `(W_t^Q, W_t^K, W_{2,t}^V)` remain equal to `(W_0^Q, W_0^K, W_{2,0}^V)` and `1 / 4 ≤ softmaxLoss` for every `η` and `t`.
  - `LinearMLPConvergence.lean` — `thm_mlp_multihead_counterexample` (`N = 1`, `n = 2`, `H = 2`, `D = 2`, `d = 1`, `W^O = (1, 0)ᵀ`, `y_1 = (1, -1)ᵀ`): satisfies `0 < minRowSingularValue B_0` and `0 < opNorm W_O = 1` (with `headOutput W_O 1 = 0`), yet for every MLP depth `L`, width profile `dims` (`dims 0 = dims (Fin.last L) = 1`), initialization `(W_V0, W_mlp0)`, stepsize `η`, and contraction factor `c < 1`, `1 / 2 ≤ mlpLoss` along `gdMLPTraj` and linear convergence to `0` fails.
- **Amended theorems**:
  - `SoftmaxQKVConvergence.lean`: `softmaxLoss_gdQKVTraj_le` (requiring `0 < minHeadOutputNorm W_O` and `softmaxQKVInitBound`, with rate `(1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2`), `softmaxLoss_gdQKVTraj_le_of_one` (`H = 1`), and `softmaxLoss_gdQKVTraj_le_nonvacuous` (`H = 2`).
  - `LinearMLPConvergence.lean`: `exists_gdMLPTraj_linear_convergence` (general `H` under `0 < minHeadOutputNorm W_O`), `exists_gdMLPTraj_linear_convergence_of_one` (`H = 1` under `0 < opNorm W_O`), and `exists_gdMLPTraj_linear_convergence_nonvacuous` (`L = 3`, `dims = ![1, 3, 2, 1]`, `H = 2`).

---

### 3. Theorem 3(1) and Eq. (14): Missing `δ_h^2` Factor in Main-Text Initialization Bound

- **Source location**: `arXiv:2411.07538v1`, `neurips2024.tex:516-533` (Theorem 3(1), Eq. (14)) vs. Appendix 1.5 (`neurips2024.tex:1000-1003`).
- **Note**: The Appendix 1.5 initialization inequality includes a squared singular-value factor `δ^2` in the denominator (`δ^2 (min |V' W^O|)^2 min(δ, λ̄_h^Q)`) together with `ν' = 1 / 8` (`neurips2024.tex:1003`), whereas the main-text display Eq. (14) writes `(min |V' W^O|)^2 · min(δ_h, λ̄_h^Q)` without `δ_h^2`. Without `δ_h^2`, a residual of size `O(δ_h^2)` makes the literal Eq. (14) left-hand side of order `O(δ_h)` (hence `≤ 1 / 8` for small `δ_h > 0`), while the Appendix 1.5 trajectory-radius bound fails and `W_t^Q` can cross a stationary score region or stay bounded away from zero loss.
- **Lean counterexample** (`Papers/arxiv_2411_07538/GaussianConvergence.lean`):
  - `thm_Q_initial_cond_counterexample` (`N = n = H = D = d = 1`, `δ = 10^{-5}`, `X_1 = [1]`, `W_0^Q = [1 + δ]`, `W_0^K = W_0^V = W^O = [1]`, `y_1 = [1 + δ^2]`): satisfies `minRowSingularValue (gaussianScoreJacWQ ...) = δ > 0`, `minAbsEntry (valueStackMatrix X W_V0 * W_O) = 1 > 0`, and the literal Eq. (14) condition `≤ 1 / 8` (under both `σ_max(W_0^V)` and `(2 / 3)(1 + σ_max(W_0^V))` conventions), yet `(1 / 2) * δ ^ 4 ≤ gaussianLoss` for all `η` and `t`, giving a counterexample to linear convergence for any `η, γ > 0`.
- **Amended theorem** (`Papers/arxiv_2411_07538/GaussianConvergence.lean`):
  - `gaussianLoss_gdGaussianQTraj_le` under `gaussianWQInitBound` (which includes the `δ ^ 2` factor via `γ = (1 / 4) * δ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2`).

---

### 4. Theorem 3: Full Score Jacobian vs. Per-Head Score Jacobian (`H ≥ 2`)

- **Source location**: `arXiv:2411.07538v1`, `neurips2024.tex:516` (`δ_h := σ_min(∂C(M_0)/∂W_h^Q)`) vs. Appendix 1.5 (`neurips2024.tex:992, 998`, `∂C_h(M_r)/∂W_h^Q`).
- **Note**: In `neurips2024.tex:516`, `δ_h` is written with the full stacked score matrix `C(M_0)` across all `H` heads, whereas Appendix 1.5 (`neurips2024.tex:992, 998`) uses the per-head score matrix `C_h(M_r)`. Because `C_{ih'}` depends only on `(W_{h'}^Q, W_{h'}^K)`, differentiating `C` with respect to `W_h^Q` produces identically zero rows on every block `h' ≠ h` whenever `H ≥ 2`.
- **Lean verification** (`Papers/arxiv_2411_07538/GaussianConvergence.lean`):
  - `minRowSingularValue_gaussianScoreJacAllWQ_eq_zero`: proves that for any `H ≥ 2`, `minRowSingularValue (gaussianScoreJacAllWQ X W_Q W_K h) = 0` identically for every head `h` and all weights.
- **Amended theorem** (`Papers/arxiv_2411_07538/GaussianConvergence.lean`):
  - `gaussianLoss_gdGaussianQTraj_le` uses the per-head score Jacobian `gaussianScoreJacWQ X W_Q0 W_K h`, matching Appendix 1.5 (`neurips2024.tex:992, 998`).

---

### 5. Gaussian Pre-Attention Score Scaling (Eq. (13) vs. Section 4.2.1 / Appendix 1.1)

- **Source location**: `arXiv:2411.07538v1`, `neurips2024.tex:488` (Eq. (13), `-1 / √d`) vs. `neurips2024.tex:496` (Section 4.2.1) and `neurips2024.tex:777` (Appendix 1.1, `-1 / (2 √d)`).
- **Note**: Eq. (13) writes `(S(W_h^Q, W_h^K; X_i))_{kj} = exp(-(1 / √d)(X_{ik·} W_h^Q - X_{ij·} W_h^K)^2)`, whereas Section 4.2.1 and Appendix 1.1 define the Gaussian pre-attention score matrix as `(C_{ih})_{kj} = -‖X_{ik·} W_h^Q - X_{ij·} W_h^K‖^2 / (2 √d)` with `(S_{ih})_{kj} = exp((C_{ih})_{kj})`. The formalization adopts the Section 4.2.1 / Appendix 1.1 `-1 / (2 √d)` scaling in `gaussianScore` and `gaussianKernel` (`Defs.lean`), which makes the score Jacobian `gaussianScoreJacWQSample` (`Gradients.lean`) carry the exact `-(1 / √d)` factor used throughout Appendix 1.4 and Appendix 1.5 (Lemmas 6–8 and Theorem 3).

## Source & Attribution

- **Title**: *Unraveling the Gradient Descent Dynamics of Transformers*
- **Author(s)**: Bingqing Song, Boran Han, Shuai Zhang, Jie Ding, Mingyi Hong
- **Copyright**: Copyright © 2024 Bingqing Song, Boran Han, Shuai Zhang, Jie Ding, Mingyi Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07538 (`arXiv:2411.07538v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proofs across the 13 leaf modules in [Papers/arxiv_2411_07538/](Papers/arxiv_2411_07538/) are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2411_07538`, with zero `sorry`s and zero extra axioms.

- **Compiled theoretical coverage**: Every formalizable compiled definition, lemma, theorem, corollary, and worked example in `neurips2024.tex` (up to `\end{document}` at line 1652: Sections 3–4, Figure 1 `figure/trans.png`, and Appendix 1.1–1.5) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix, singular-value, Euclidean-space, softmax, and Fréchet-gradient carriers.
- **Empirical section outside scope**: Section 5 (`neurips2024.tex:609-730`, IMDb and Pathfinder training curves and 3D loss-landscape plots) is purely experimental and is not formalized.
- **Main-text discrepancies and amended theorems**: Four literal main-text formulations in `arXiv:2411.07538v1` (multi-head block-diagonal `W^V` output-norm scaling in Theorems 1–2 and Corollary 1, omission of the squared Jacobian singular-value factor `δ_h^2` in Eq. (14) for Theorem 3(1), and the full-vs-per-head score Jacobian in Theorem 3) admit explicit Lean counterexamples and are proved in sharp amended form (alongside `H = 1` and dense-`W^V` specializations matching the literal rates) as detailed in `## Formalization Notes`.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [MatrixNorms.lean](Papers/arxiv_2411_07538/MatrixNorms.lean) | Frobenius/operator norms, singular values (`largestSingularValue`, `minRowSingularValue`), `blockDiag`, `headOutput`, `minHeadOutputNorm`, vectorization (`vecCol`, `vecRow`), entrywise extrema |
| [Defs.lean](Papers/arxiv_2411_07538/Defs.lean) | Softmax & Gaussian kernels, multi-head models, `featureMatrix`, `valueStackMatrix`, `softmaxLoss`, `gaussianLoss` |
| [Gradients.lean](Papers/arxiv_2411_07538/Gradients.lean) | Exact analytical gradients, score Jacobians, isometric Hilbert packings (`packHead`, `packParam`), GD trajectories (`gdVTraj`, `gdQKVTraj`, `gdSoftmaxQTraj`, `gdGaussianQTraj`, `gdMLPTraj`), linear MLP extension (`mlpLoss`) |
| [SoftmaxGradients.lean](Papers/arxiv_2411_07538/SoftmaxGradients.lean) | Kronecker vectorization identities (Lemma 5), exact Softmax Fréchet gradients (Lemma 1), and `gradWVBlock` norm & PL bounds |
| [SoftmaxPerturbation.lean](Papers/arxiv_2411_07538/SoftmaxPerturbation.lean) | Row-wise Softmax `1`-Lipschitz property, kernel perturbation bounds, and query/key gradient norm bounds (Lemma 2) |
| [SoftmaxLipschitz.lean](Papers/arxiv_2411_07538/SoftmaxLipschitz.lean) | Bounded-ball Lipschitz continuity (Lemma 3) and segment descent inequality (Lemma 4) |
| [SoftmaxValueConvergence.lean](Papers/arxiv_2411_07538/SoftmaxValueConvergence.lean) | Value-only (`W^V`) global linear convergence for block-diagonal and dense `W^V` (Theorem 1), `H = 1` specialization, and `H = 2` rate counterexamples |
| [SoftmaxQKVConvergence.lean](Papers/arxiv_2411_07538/SoftmaxQKVConvergence.lean) | Joint `(W^Q, W^K, W^V)` Softmax linear convergence (Theorem 2, Appendix 1.3), `H = 1` specialization, `H = 2` non-vacuity witness, and `H = 2` stationary-head counterexample |
| [LinearMLPLemmas.lean](Papers/arxiv_2411_07538/LinearMLPLemmas.lean) | Linear MLP product bounds, `initMLP` drift stability, value interpolation (`exists_surj_V_star`), `C^2` smoothness, and exact gradient `gradient_mlpLoss` |
| [LinearMLPConvergence.lean](Papers/arxiv_2411_07538/LinearMLPConvergence.lean) | Joint Softmax + `L`-layer linear MLP convergence (Corollary 1, Eq. (12)), `H = 1` specialization, `L = 3, H = 2` non-vacuity witness, and `H = 2` zero-head counterexample |
| [GaussianLemmas.lean](Papers/arxiv_2411_07538/GaussianLemmas.lean) | Gaussian attention gradients (Lemma 6) and kernel/Jacobian/PL/norm bounds (Lemma 7) |
| [GaussianLipschitz.lean](Papers/arxiv_2411_07538/GaussianLipschitz.lean) | Bounded-ball Lipschitz continuity for `gaussianMHBatch`, `gaussianGradWQ`, and `gradient (gaussianLoss ...)` w.r.t. `W^Q` (Lemma 8) |
| [GaussianConvergence.lean](Papers/arxiv_2411_07538/GaussianConvergence.lean) | Joint Gaussian gradient Lipschitz bound (Lemma 8(2)), Theorem 3 counterexamples, repaired Gaussian `W^Q` convergence (Theorem 3(1)), Softmax `W^Q` descent (Theorem 3(2)), and `2 × 2` Softmax vanishing-gradient counterexample (Section 4.2) |

## Source-to-Lean Correspondence

| Compiled Source Reference (`neurips2024.tex`) | Principal Lean Declarations |
|:--- |:--- |
| Section 3 (Eqs. (1)–(8), lines 259–350) | `attentionHead`, `mhSample`, `softmaxScore`, `softmaxKernel`, `featureMatrix`, `blockDiag`, `mhBatch`, `softmaxLoss` |
| Section 4.1, Theorem 1 (lines 395–404) | `softmaxLoss_gdVTraj_le`, `exists_softmaxLoss_gdVTraj_le`, `softmaxLoss_gdVTraj_le_of_one`, `softmaxLoss_denseV_le`, `thm_wv_multihead_rate_counterexample`, `thm_wv_multihead_rate_counterexample_nonzero_heads` |
| Section 4.1, Theorem 2 & Eq. (10) (lines 424–443) & Appendix 1.3 (lines 846–953) | `softmaxQKVInitBound`, `softmaxLoss_gdQKVTraj_le`, `softmaxLoss_gdQKVTraj_le_of_one`, `softmaxLoss_gdQKVTraj_le_nonvacuous`, `thm_qkv_multihead_counterexample` |
| Section 4.1, Remark & Corollary 1 (Eq. (12), lines 444–455) | `mlpOutMat`, `mlpLoss`, `gdMLPTraj`, `exists_gdMLPTraj_linear_convergence`, `exists_gdMLPTraj_linear_convergence_of_one`, `exists_gdMLPTraj_linear_convergence_nonvacuous`, `thm_mlp_multihead_counterexample` |
| Section 4.2 (Eq. (13), lines 486–506) | `gaussianScore`, `gaussianKernel`, `gaussianMH`, `gaussianMHBatch`, `gaussianLoss` |
| Section 4.2, Theorem 3 & Eq. (14) (lines 514–541) & Appendix 1.5 (lines 988–1081) | `minRowSingularValue_gaussianScoreJacAllWQ_eq_zero`, `thm_Q_initial_cond_counterexample`, `gaussianWQInitBound`, `gaussianLoss_gdGaussianQTraj_le`, `softmaxLoss_gdSoftmaxQTraj_descent` |
| Section 4.2, `2 × 2` Softmax Example (lines 573–600) | `softmaxVanishingX`, `softmaxVanishingWV`, `softmaxVanishingWO`, `softmaxVanishingWQ0`, `softmaxVanishingWK0`, `softmaxVanishingY`, `softmaxVanishingMatchedY`, `softmaxVanishing_gdSoftmaxQTraj_const`, `softmaxVanishing_nonoptimal_and_init_satisfied`, `softmaxVanishing_literal_init_satisfied` |
| Appendix 1.2, Lemma 1 (lines 792–802) | `vecCol_gradWVDense`, `vecCol_gradWVDense_factored`, `hasGradientAt_softmaxLossDense_V`, `gradient_softmaxLossDense_V`, `gradient_softmaxLoss_{V,WQ,WK,QKV}` |
| Appendix 1.2, Lemma 2 (lines 804–817) | `frobNorm_softmaxMatrix_sub_le`, `frobNorm_softmaxKernel_sub_{WQ,WK,QKV}_le`, `frobNorm_softmaxGrad{WQ,WK}_le` |
| Appendix 1.2, Lemma 3 (lines 818–825) | `frobNorm_softmaxMHBatch_sub_le`, `lipschitz_softmaxLoss_grad_QKV`, `lipschitz_softmaxLoss_grad_WQ` |
| Appendix 1.2, Lemma 4 (lines 826–831) | `descent_lemma_of_segment_lipschitz` |
| Appendix 1.2, Lemma 5 (lines 832–841) | `vecCol_mul_mul_eq_left`, `vecCol_mul_mul_eq_right`, `vecCol_mul_eq_left`, `vecCol_mul_eq_right`, `vecCol_hadamard_eq`, `vecCol_mul_mul_mid` |
| Appendix 1.4, Lemma 6 (lines 956–966) | `hasGradientAt_gaussianLoss_{WQ,QKV}`, `gradient_gaussianLoss_{WQ,QKV}`, `vecRow_gaussianGradWQ_eq_transpose_mul` |
| Appendix 1.4, Lemma 7 (lines 967–978) | `frobNorm_gaussianScore_sub_WQ_le`, `frobNorm_gaussianScoreJacWQ_sub_le`, `frobNorm_gaussianScoreGradSample_sq_sum_ge`, `gaussianGradWQ_pl_bound`, `frobNorm_gaussianGradWQ_le` |
| Appendix 1.4, Lemma 8 (lines 979–986) | `frobNorm_gaussianMHBatch_sub_le`, `lipschitz_gaussianLoss_grad_WQ`, `lipschitz_gaussianLoss_grad_QKV` |
