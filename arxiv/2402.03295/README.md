# Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.03295v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement and formula discrepancies encountered when formalizing *Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural Networks* (`arXiv:2402.03295v1`, `sections/2-approach.tex`). Each item below is verified by a compiling Lean 4 counterexample on genuine Ginger carriers satisfying every standing assumption (`τ < d`, `0 < γ`, `0 < α < 1`, `Uᵀ * U = 1`, `0 ≤ σ`) in [ErrataWitnesses.lean](Papers/arxiv_2402_03295/ErrataWitnesses.lean), paired with the amended results in [GingerUpdate.lean](Papers/arxiv_2402_03295/GingerUpdate.lean).

### 1. Prose Sherman–Morrison factor $\beta_t$ and index $h_t$ (`sections/2-approach.tex`, `arXiv:2402.03295v1`, lines 122 & 140)

- **Compiled source statement**: In the Sherman–Morrison expansion of $(\alpha G_{t-1,\gamma/\alpha} + (1 - \alpha) d_t d_t^\top)^{-1}$ (`sections/2-approach.tex`, lines 116–123), line 122 defines
  $$h_t := G_{t,\gamma/a}^{-1} d_t, \qquad \beta_t := \frac{\alpha^{-1}}{\alpha + (1 - \alpha) h_t^\top d_t},$$
  while asserting the ideal inverse identity `eq:trueinv` (line 120) and the complement eigenvalue bound $0 \preceq U_{t-1}(\alpha^{-1} K_{t-1,\gamma/\alpha}) U_{t-1}^\top + \beta_t h_t h_t^\top \prec \gamma^{-1} I$ in `eq:complement-eig-bounds` (line 140).
- **Note**:
  1. **Omitted `- 1` in $\beta_t$**: Applying the Sherman–Morrison formula to $P + (1 - \alpha) d_t d_t^\top$ with $P := \alpha G_{t-1,\gamma/\alpha}$ and $h_t := G_{t-1,\gamma/\alpha}^{-1} d_t$ (so $P^{-1} d_t = \alpha^{-1} h_t$) gives
     $$\frac{1 - \alpha}{1 + (1 - \alpha) d_t^\top P^{-1} d_t} (\alpha^{-1} h_t)(\alpha^{-1} h_t)^\top = \frac{\alpha^{-1} - 1}{\alpha + (1 - \alpha) h_t^\top d_t} h_t h_t^\top.$$
     Thus the exact numerator is $\alpha^{-1} - 1$ (which matches Algorithm 1 line 214), not $\alpha^{-1}$. With $\alpha^{-1}$ in the numerator, both `eq:trueinv` and the strict upper bound $\prec \gamma^{-1} I$ in `eq:complement-eig-bounds` fail.
  2. **Index typo in $h_t$**: Line 122 writes $G_{t,\gamma/a}^{-1} d_t$ with time index $t$ instead of $G_{t-1,\gamma/\alpha}^{-1} d_t$ (whereas `eq:trueinv` updates from $G_{t-1,\gamma/\alpha}^{-1}$).
- **Compiling Lean counterexamples** ([ErrataWitnesses.lean](Papers/arxiv_2402_03295/ErrataWitnesses.lean)):
  - `errata_beta_literal_ne_inv_ema`: at `d = 2`, `τ = 1`, `γ = 1`, `α = 1/2`, `U = [[1], [0]]`, `σ = 0`, and `g = ![1, 0]`, `gingerIdealInvLiteral` has `(0,0)`-entry `1/3` whereas the exact EMA inverse `(γ • 1 + α • gingerUndamped U σ + (1 - α) • vecMulVec g g)⁻¹` has `(0,0)`-entry `2/3`.
  - `errata_beta_literal_violates_eig_bound`: at `d = 2`, `τ = 1`, `γ = 1`, `α = 3/4`, `U = [[1], [0]]`, `σ = 0`, and `g = ![2, 0]`, the literal complement matrix has `(0,0)`-entry `2 > 1 = γ⁻¹`, so `γ⁻¹ • 1 - gingerIdealComplementLiteral γ α U σ g` is not positive definite.
- **Amended formalization**: `gingerBeta`, `gingerIdealComplement`, `gingerIdealInv`, `gingerIdealInv_eq_inv_ema`, `gingerIdealComplement_posSemidef`, and `inv_smul_one_sub_gingerIdealComplement_posDef` in [GingerUpdate.lean](Papers/arxiv_2402_03295/GingerUpdate.lean), summarized in `errata_beta_repaired` ([ErrataWitnesses.lean](Papers/arxiv_2402_03295/ErrataWitnesses.lean)).

### 2. Algorithm 1 `upd` subroutine (`sections/2-approach.tex`, `arXiv:2402.03295v1`, lines 205–221)

- **Compiled source specification**: Algorithm 1 `upd(U, \sigma, d)` (`sections/2-approach.tex`, lines 208–218) reads:
  - line 208: $h \gets \mathrm{drt}(U, \alpha \sigma, d)$
  - line 212: $K_{\gamma/\alpha} \gets ((\gamma/\alpha)^2 I + (\gamma/\alpha)\Sigma)^{-1} \Sigma$
  - line 216: $U, K \gets \mathrm{r1u}(U, K_{\gamma/a}, \sqrt{\beta} h)$
  - line 218: $\sigma \gets \gamma^2 K (1 - \gamma K)^\dagger$
- **Note**:
  1. Line 208 evaluates $\mathrm{drt}$ at damping $\gamma$ and scaled eigenvalues $\alpha \sigma$, computing $(\gamma I + \alpha U \mathrm{diag}(\sigma) U^\top)^{-1} d = \alpha^{-1} G_{t-1,\gamma/\alpha}^{-1} d$ instead of $h = G_{t-1,\gamma/\alpha}^{-1} d = \mathrm{drt}_{\gamma/\alpha}(U, \sigma, d)$.
  2. Line 216 passes unscaled $K_{\gamma/\alpha}$ to $\mathrm{r1u}$ instead of $\alpha^{-1} K_{\gamma/\alpha}$ as required in `eq:trueinv`.
  3. Together, these two scalings cause the rank-1 update output to diverge from the rank-$\tau$ top eigen-truncation of the exact EMA inverse complement; moreover, the extra $\alpha^{-1}$ factor in $h$ can push the top eigenvalue of $U K_{\gamma/\alpha} U^\top + \beta h h^\top$ to $\gamma^{-1}$, where the Moore–Penrose pseudoinverse $(1 - \gamma K)^\dagger$ in line 218 maps $0^\dagger = 0$ and collapses $\sigma$ to zero.
- **Compiling Lean counterexamples** ([ErrataWitnesses.lean](Papers/arxiv_2402_03295/ErrataWitnesses.lean)):
  - `errata_alg1_literal_ne_ema_at_zero`: at `d = 2`, `τ = 1`, `γ = 1`, `α = 1/2`, `U₀ = [[1], [0]]`, `σ₀ = 0`, and `g = ![1, 0]`, `gingerUpdAlg1Literal` hits `K' 0 = 1 = γ⁻¹`, collapsing `σ_lit 0 = 0` (vs. `1/2` for `gingerUpd`) and giving inverse preconditioner `(0,0)`-entry `1 ≠ 2/3`.
  - `errata_alg1_literal_ne_ema_of_nonzero_sigma`: at `d = 2`, `τ = 1`, `γ = 1`, `α = 1/2`, `U₀ = [[1], [0]]`, `σ₀ = ![1]`, and `g = 0` (isolating the omitted `α⁻¹` on `K_{γ/α}` with `h = 0`, away from any pseudoinverse singularity), `gingerUpdAlg1Literal` produces `σ_lit 0 = 1/5` (vs. `1/2` for `gingerUpd`) and inverse `(0,0)`-entry `5/6 ≠ 2/3`.
- **Amended formalization**: `gingerUpd` (querying `gingerDrT (γ / α) U σ g` and passing `fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i` to `gingerRank1Update`) and `IsGingerUpdateStep` in [GingerUpdate.lean](Papers/arxiv_2402_03295/GingerUpdate.lean), proved in `gingerUpd_satisfies_isGingerUpdateStep`, `isGingerUpdateStep_optimal_l2`, `isGingerUpdateStep_optimal_frobenius`, and `isGingerUpdateStep_preserves_bound`, and bundled in `errata_alg1_repaired` ([ErrataWitnesses.lean](Papers/arxiv_2402_03295/ErrataWitnesses.lean)).

## Source & Attribution

- **Title**: *Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural Networks*
- **Author(s)**: Yongchang Hao, Yanshuai Cao, Lili Mou
- **Copyright**: Copyright © 2024 Yongchang Hao, Yanshuai Cao, Lili Mou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03295 (`arXiv:2402.03295v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical content in `arXiv:2402.03295v1` (`sections/2-approach.tex`, `sections/3-theory.tex`, and `supplement.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero imported megatheorems or open-conjecture assumptions:

- **Covered**: Generalized Gauss–Newton / Hessian decomposition, exponential-family and softmax Fisher equivalence, stochastic mini-batch EMA convergence (Section 2.1); exact and truncated QNG factorizations and Observation 1 (`obs:qng`) (Section 2.2); damped diagonal-plus-low-rank preconditioner, Woodbury inversion, Sherman–Morrison EMA identity, Eckart–Young optimality in `L2Operator` and `Frobenius` norms, Brand rank-1 SVD update, and trajectory spectral bounds (Section 2.3 and Algorithm 1); eigenvalue bounds, one-step expected/conditional descent inequalities, non-convex Robbins–Monro convergence guarantees, and a stochastic joint non-vacuity witness (Section 3 and `supplement.tex`).
- **Out of scope**: Empirical experiments and tables (Section 4), informal introduction/discussion/conclusion narrative (Sections 1, 5, 6), and asymptotic operation/memory `O(·)` complexity bounds beyond explicit matrix shapes.
- **Formalization conventions and source discrepancies**:
  - Iteration indices are unified to 0-based `ℕ` (`t ≥ 0`) across QNG recursion, Algorithm 1, Lemma 1, Lemma 2, and Theorem 1.
  - `qngBeta α 0` is set to `0` so the zero-query rank-1 factor reduces cleanly to `√α • 1` without division by zero.
  - Stochastic descent and convergence (`Convergence.lean`) make the filtration `ℱ` and conditional unbiasedness `μ[gradStoch t | ℱ t] =ᵐ gradLoss (θ t)` explicit, separating step-`t` stochasticity from history dependence rather than writing outer expectations directly inside `G_{t,γ}^{-1} E[∇L(θ_t; x_t, y_t)]`.
  - Minor typographic slips in proofs (`sections/3-theory.tex` line 126 omitting `^{-1}` in one occurrence of `\lambda_{\min}(G_{t,\gamma})`, and `supplement.tex` lines 14, 16, 62) do not affect the stated results and are handled transparently in the proved theorems.
  - Two formula discrepancies in Section 2.3 (prose `\beta_t`/`h_t` in lines 122 & 140, and Algorithm 1 `upd` in lines 208–218) require amended definitions in `GingerUpdate.lean` (`gingerBeta`, `gingerUpd`); exact counterexamples and repaired links are isolated in `ErrataWitnesses.lean` and detailed in `## Formalization Notes`.

## Module Structure & Source Mapping

Umbrella entry point: [Papers/arxiv-2402.03295.lean](Papers/arxiv_2402_03295/) (`Papers.arxiv_2402_03295`).

### 1. Background: Generalized Gauss–Newton, Fisher Information, and EMA ([FisherGGN.lean](Papers/arxiv_2402_03295/FisherGGN.lean))

Covers Section 2.1 (`sections/2-approach.tex`, lines 3–56):

- **Probabilistic model & MLE loss** (`eq:exp`, `eq:mle`): `probModel`, `sampleNllLoss`, `mleLoss`.
- **Hessian decomposition & GGN matrix** (Eq. (4), `eq:gn-def`): `euclideanJacobian`, `hessianMatrix`, `hessianMatrix_comp_eq`, `hessianMatrix_mleLoss_eq`, `hessianMatrix_mleLoss_eq_ggnMatrix_add`, `ggnMatrix`, `ggnMatrix_isHermitian`, `ggnMatrix_posSemidef`.
- **Exponential family & Fisher equivalence** (`eq:cov-hessian`, `eq:fisher-form`): `expLogPartition`, `expFamilyProb`, `hessianMatrix_neg_log_expFamilyProb_eq_cov`, `fisherMatrix`, `ggnMatrix_expFamily_eq_fisherMatrix`, instantiated on softmax (`softmaxProb`, `gradient_log_softmaxProb`, `hessianMatrix_neg_log_softmaxProb`, `ggnMatrix_softmax_eq_fisherMatrix`).
- **Stochastic EMA convergence** (`eq:ema`, `eq:def-d`, line 54): `emaGGN`, `emaGGN_closed_form`, `integral_emaGGN_eq`, `tendsto_integral_emaGGN`, `miniBatchScore`, `integral_vecMulVec_miniBatchScore`, `tendsto_integral_emaGGN_miniBatchScore`.
- **Non-vacuity witness**: `nonvacuity_fin2_fisher_ggn` on `EuclideanSpace ℝ (Fin 2)` with softmax, a nonlinear quadratic/linear network, a 2-point dataset, and a fair `Bool` probability space.

### 2. Quasi-Natural Gradient & Observation 1 ([QuasiNaturalGradient.lean](Papers/arxiv_2402_03295/QuasiNaturalGradient.lean))

Covers Section 2.2 (`sections/2-approach.tex`, lines 58–88):

- **Exact QNG recursion** (lines 59–68): `qngBeta`, `qngFactor`, `qngFactor_posDef`, `qngFactor_mul_transpose`, `qngExactFactor`, `qngExactFactor_isUnit`, `qngExactFactor_mul_transpose_zero`, `qngExactFactor_mul_transpose_succ`.
- **Truncated sliding-window QNG & Observation 1** (`obs:qng`, lines 70–86): `qngTruncatedProduct`, `qngTruncatedQuery`, `qngTruncatedFactor`, `qngTruncatedProduct_sub_smul_one_rank_le`, `qngTruncatedProduct_mul_transpose_sub_rank_le`, `observation_qng`, `observation_qng_coupled`.
- **Non-vacuity witness**: `nonvacuity_fin2_qng`.

### 3. Ginger Curvature Approximation & Rank-1 SVD Update ([GingerUpdate.lean](Papers/arxiv_2402_03295/GingerUpdate.lean))

Covers Section 2.3 and Algorithm 1 (`sections/2-approach.tex`, lines 89–254):

- **Damped preconditioner & Woodbury inversion** (`eq:dampened-ggn`, `eq:woodbury`, `eq:ksigma`, `eq:sigma-k`, `drt`): `gingerUndamped`, `gingerMatrix`, `gingerDiagK`, `gingerSigmaOfK`, `gingerDrT`, `gingerDrTMatrix`, `gingerMatrix_posDef`, `gingerMatrix_inv_eq_woodbury`, `gingerMatrix_inv_mulVec_eq_gingerDrT`, `gingerMatrix_inv_eq_posDef_woodbury`, and the monotone inverse correspondence (`gingerSigmaOfK_gingerDiagK`, `gingerDiagK_gingerSigmaOfK`).
- **Repaired Sherman–Morrison EMA inverse & complement spectrum** (`eq:trueinv`, `eq:complement-eig-bounds`): `gingerBeta`, `gingerIdealComplement`, `gingerIdealInv`, `gingerIdealInv_eq_inv_ema`, `gingerIdealComplement_posSemidef`, `inv_smul_one_sub_gingerIdealComplement_posDef`, `eigenvalues₀_gingerIdealComplement_lt`.
- **Eckart–Young optimality** (lines 124–131): `l2_opNorm_gingerIdealInv_sub_inv_eq`, `frobenius_norm_gingerIdealInv_sub_inv_eq`, `l2_opNorm_posSemidef_sub_topTrunc_le`, `frobenius_norm_posSemidef_sub_topTrunc_le`, `isGingerUpdateStep_optimal_l2`, `isGingerUpdateStep_optimal_frobenius`.
- **Brand rank-1 SVD update & trajectory invariant** (`r1u`, repaired `upd`, lines 144–249): `gingerRank1Full_spec`, `gingerRank1Update_spec`, `gingerRank1Update_optimal_l2`, `gingerRank1Update_optimal_frobenius`, `gingerUpd`, `IsGingerUpdateStep`, `gingerUpd_satisfies_isGingerUpdateStep`, `isGingerUpdateStep_preserves_bound`, `gingerMatrix_inv_loewner_sandwich`, `eigenvalues₀_gingerMatrix_inv_bounds`, `gingerTrajectory`, `gingerTrajectory_invariant`.
- **Non-vacuity witness**: `nonvacuity_fin2_gingerUpdate`.

### 4. Non-Convex Convergence Analysis ([Convergence.lean](Papers/arxiv_2402_03295/Convergence.lean))

Covers Section 3 (`sections/3-theory.tex`, lines 1–131) and Appendix (`supplement.tex`, lines 1–70):

- **Lemma 1** (bounded eigenvalues, `sections/3-theory.tex` lines 37–39 & `supplement.tex` Section 1.1): `norm_gingerMatrix_inv_toEuclideanLin_le`, `ginger_lemma1_boundeigs`, `ginger_lemma1_boundeigs_trajectory`, `ginger_lemma1_boundeigs_uniform`, `ginger_lemma1_boundeigs_trajectory_uniform`.
- **Lemma 2** (descent inequality, `sections/3-theory.tex` & `supplement.tex` Section 1.2): `ginger_lemma2_descent`, `ginger_lemma2_descent_uniform`, `ginger_lemma2_descent_condExp`.
- **Theorem 1** (global non-convex convergence under Assumptions 1–4, `sections/3-theory.tex`): `ginger_thm1_convergence`, `ginger_thm1_convergence_trajectory` (expected and `μ`-a.s. weighted summability of `η_t ‖∇L(θ_t)‖²`, vanishing running infimum `sInf`, and `Filter.liminf = 0`).
- **Joint stochastic non-vacuity witness**: `nonvacuity_ginger_convergence` on `Ω = ℕ → Bool` with the fair-coin product measure, prefix filtration, smooth quadratic objective `θ ↦ ‖θ‖² / 2`, step size `η t = 1 / (t + 2)`, non-stationary initial point, and diverging sample trajectories.

### 5. Statement Discrepancy Counterexamples ([ErrataWitnesses.lean](Papers/arxiv_2402_03295/ErrataWitnesses.lean))

Compiling counterexamples on genuine orthonormal Ginger carriers and repaired specifications:

- Discrepancy 1 (`sections/2-approach.tex`, lines 122 & 140): `errata_beta_literal_ne_inv_ema`, `errata_beta_literal_violates_eig_bound`, `errata_beta_repaired`.
- Discrepancy 2 (`sections/2-approach.tex`, Algorithm 1 `upd`, lines 208–218): `errata_alg1_literal_ne_ema_at_zero`, `errata_alg1_literal_ne_ema_of_nonzero_sigma`, `errata_alg1_repaired`.

## Verification

Build, lint, module-system, and axiom checks for the paper umbrella:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_03295'
lake exe axioms --module 'Papers.arxiv_2402_03295'
```
