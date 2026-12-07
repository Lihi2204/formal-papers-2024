# Coordinate Descent Methods Beyond Smoothness and Separability (`arXiv:2401.04640`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled source `Revision1-COAP.tex` (`arXiv:2401.04640v1`). Each discrepancy below has a compiling counterexample on genuine Euclidean carriers (`Euc n`) in `Papers/arxiv_2401_04640/Errata.lean` satisfying all stated standing assumptions, paired with the sharp repaired formalization.

### 1. Lemma 1 (Section 1.1 and Appendix A)

- **Compiled statement**: Assumes $f : \mathbb{R}^n \to \mathbb{R}$ is convex along coordinates and satisfies the block quadratic upper bound (7) for all $x, x + U_i h \in X$ on a closed convex set $X \subseteq \mathbb{R}^n$, and concludes block cocoercivity and block Lipschitz gradient on $X$ for all $x, x + U_i h \in X$. The appendix proof applies (7) at the auxiliary gradient step $x - \frac{1}{L_i} U_i \nabla r(0)$, which need not remain in $X$ when $X \neq \mathbb{R}^n$ and $\dim(U_i) \ge 2$ (and in fact has a syntax typo $r(x - \frac{1}{L_i} U_i \nabla r(0))$ rather than $r(-\frac{1}{L_i} \nabla r(0))$).
- **Counterexample (`erratum1_lemma1_counterexample`)**: On $\mathbb{R}^2$ with $N = 1$ (`BlockPartition.single 2`, block dimension $2$), closed convex segment $X = [0,1] \times \{0\}$, and convex quadratic $f(u,v) = \tfrac{1}{2}(u + 10v)^2$, (7) holds on $X$ with $L_0 = 1$, yet both conclusions fail at $x = (0,0)$ and $h = (1,0)$.
- **Repair (`Defs.lean`, `RelativeSmooth.lean`)**: Formalized with explicit step containment (`lemma1_of_step_mem`), globally on $\mathbb{R}^n$ (`lemma1_univ`), for scalar blocks $n_i = 1$ on arbitrary closed convex $X$ (`lemma1_scalar`), and on `closedBall 0 (3 * R)` covering a bounded level set (`mem_closedBall_three_mul_of_hasBlockLipschitzGradOn` and `IsRelSmoothAssump.of_closedBall`).

### 2. Algorithm 2 Step 1 and Theorems 5–6 (Section 4.2)

- **Compiled statement**: Algorithm 2 defines $\beta = \alpha / 2$ and divides by $\pi_\beta[i_k]$ in Step 5, whereas Step 1 instructs sampling $i_k$ from $\mathcal{R}_\alpha$. Theorems 5–6 assert $O(S_\beta^2(\gamma) \|x_0 - x_*\|_{1-\alpha}^2 / k^2)$ convergence under this sampling rule.
- **Counterexample (`erratum2_alg2_sampling_counterexample`)**: On $\mathbb{R}^2$ with scalar coordinates, $F(x) = F_\gamma(x) = \tfrac{1}{2} x_0^2 + 5 x_1^2$ ($L = (1, 10)$), $\alpha = 2$ ($\beta = 1$), $\sigma = 0$, $x_0 = (1,0)$, $x_* = (0,0)$, and $k = 30$, sampling $i_k \sim \mathcal{R}_2$ fixes the iterate at $x_0$ whenever $i_0 = \cdots = i_{29} = 1$ (probability $(100/101)^{30}$), violating the claimed bound $2 \cdot 11^2 / 30^2 < (71/202)$.
- **Repair (`AccelCoordDescent.lean`)**: Formalized Algorithm 2 (`alg2_lyapunov`, `theorem_alg2_convex_smooth`, `theorem_alg2_convex_orig`) with Step 1 sampling $i_k \sim \mathcal{R}_\beta$ ($\beta = \alpha / 2$).

### 3. Theorems 7–8 (Section 4.3)

- **Compiled statement**: Theorems 7–8 define $\bar{x}_k = [x_k]_{X^*}$ as the Euclidean projection onto $X^*$, while proving the one-step recursion for the weighted norm $\|x_{k+1} - \bar{x}_k\|_1^2$ and asserting monotonicity $\|x_{k+1} - \bar{x}_{k+1}\|_1^2 \le \|x_{k+1} - \bar{x}_k\|_1^2$. In addition, the convergence bound in Theorem 8 omits the $\tfrac{1}{2}$ factor multiplying $\|x - \bar{x}\|_1^2$ present in Theorem 7.
- **Counterexamples (`erratum3a_eucl_proj_counterexample`, `erratum3b_missing_half_counterexample`)**:
  - For Euclidean projections onto a non-singleton minimizer set with unequal $L_i$, on $\mathbb{R}^3$ with $F(x) = F_\gamma(x) = \tfrac{1}{2}(100(10x_0 - 9x_1 - x_2)^2 + (x_0 + x_1 - 2x_2)^2)$, $L = (10001, 8101, 104)$, $X^* = \{(t,t,t)\}$, and $x_0 = (1,0,0)$, both Theorem 7 and Theorem 8 fail at $k = 1$.
  - For the missing $\tfrac{1}{2}$ factor even when $X^* = \{0\}$ is a singleton and $L_i$ are equal, on $\mathbb{R}^5$ with $F(x) = F_\gamma(x) = \tfrac{1}{2}(\sum_i x_i)^2 + \tfrac{1}{200}\|x\|^2$, $L_i = 101/100$, and $x_0 = e_4$, the unscaled bound in Theorem 8 fails at $k = 1$.
- **Repair (`Defs.lean`, `CoordDescent.lean`)**: Formalized `theorem_alg1_qgrowth_smooth` and `theorem_alg1_qgrowth_orig` using the `‖·‖_1`-weighted projection `IsWeightedProj` and the matching $\tfrac{1}{2}$ factor, and proved `HasSmoothQGrowthOn.toWeighted` (yielding corollaries `theorem_alg1_qgrowth_smooth_of_eucl` and `theorem_alg1_qgrowth_orig_of_eucl`) so Assumption 3 (`HasSmoothQGrowthOn`) transfers automatically to `‖·‖_1`-projections with the same constants.

### 4. Theorem 9 (Section 4.4)

- **Compiled statement**: After running $2^J$ epochs $r = 0, \dots, 2^J - 1$ of lengths $K_0, \dots, K_{2^J - 1}$ starting from $\tilde{x}_0 = x_0$, the error bound in Theorem 9 evaluates the objective gap at iterate $\tilde{x}_{2^J - 1}$ (which is the input to the last epoch $r = 2^J - 1$, not its output $\tilde{x}_{2^J}$).
- **Counterexample (`erratum4_restart_index_counterexample`)**: On $\mathbb{R}^2$ with scalar coordinates, $F(x) = F_\gamma(x) = \tfrac{1}{2}\|x\|^2$, $L = (1,1)$, $x_0 = (1,0)$, $\bar{\kappa} = 1$, $\bar{q} = 2$, $\bar{\epsilon} = \tfrac{1}{2} e^{-2}$, and $K_0 = K^*$, all hypotheses of Assumptions 1, 3, and 4 hold with $J = 0$, so $2^J - 1 = 0$ gives $\tilde{x}_{2^J - 1} = x_0$ with $\mathbb{E}[F_\gamma(\tilde{x}_0) - F^*] = \tfrac{1}{2} > \tfrac{1}{2} e^{-2} = \bar{\epsilon}$, whereas the bound holds at $\tilde{x}_{2^J} = \tilde{x}_1$.
- **Repair (`AccelCoordDescent.lean`)**: Formalized `theorem_restarted_doubling` at the epoch-output iterate $\tilde{x}_{2^J}$.

### 5. Nesterov's Smoothing Block Lipschitz Constant (Section 2.4 A.3, Equation (25))

- **Compiled statement**: Subsection 2.4 assumes $d$ is $\sigma$-strongly convex on $Q$ with parameter $\sigma > 0$ and states in Equation (25) that the block coordinate-wise Lipschitz constant of $\nabla F_\gamma$ is
  $$L_i(F_\gamma) = L_i(f) + \frac{1}{\gamma} (\|A e_i\|_U^*)^2, \quad \text{where } \|A e_i\|_U^* = \max_u \{\langle A e_i, u \rangle : \|u\|_U \le 1\}.$$
  This formula omits $\sigma$ from the denominator (false whenever $\sigma < 1$) and uses the single column $A e_i$ rather than the $i$-th block submatrix $A U_i$ (false when block dimension $n_i \ge 2$).
- **Counterexample (`erratum5_nesterov_lip_counterexample`)**: Verified in Euclidean norm on $Q = \overline{B}(0, 1) \subset \mathbb{R}^2$ (where $\|A e_i\|^* = \|A e_i\|$) with $\phi \equiv 0$, $f(x) = \tfrac{1}{2}\|x\|^2$ ($L_i(f) = 1$), and $\gamma = 1$ in two instances:
  - For scalar blocks (`BlockPartition.scalar 2`), $A = I_2$, and $d(u) = \tfrac{1}{4}\|u\|^2$ ($\sigma = 1/2$), Equation (25) gives $L_0(F_\gamma) = 2$ while $\nabla F_\gamma(1/4, 0) = (3/4, 0)$ violates $2 \cdot \tfrac{1}{4} \ge \tfrac{3}{4}$.
  - For a multi-column block (`BlockPartition.single 2`, $N = 1$, $n_0 = 2$), $\sigma = 1$ with $d(u) = \tfrac{1}{2}\|u\|^2$, and $A(z_0, z_1) = (z_1, 0)$, $A e_0 = 0$ gives $L_0(F_\gamma) = 1$ while $\nabla F_\gamma(0, 1) = (0, 2)$ violates $1 \cdot 1 \ge 2$.
- **Repair (`NesterovSmoothing.lean`)**: Formalized `hasBlockLipschitzGradOn_nesterovSmooth` and `isSmoothApprox_nesterovSmooth` with the exact block Lipschitz constants $L_i(f) + \|A U_i\|^2 / (\gamma \sigma)$.

### 6. Quartic Composite Block Relative Smoothness Constants (Subsection 5.3)

- **Compiled statement**: Subsection 5.3 defines $F(x) = f(x) + \tfrac{1}{4}\|Ex\|^4 + \tfrac{1}{2}\|Ax - b\|_{\ell_4}^4$ with $L_i(f) > 0$, yet differentiates $\tfrac{1}{4}\|Ax - b\|_{\ell_4}^4$ instead of $\tfrac{1}{2}\|Ax - b\|_{\ell_4}^4$ (obtaining factor $3$ instead of $6$), and omits the exponent $2$ on $\|E\|$ in the final constant formula, asserting $L_i = L_i(f) + 3\|AU_i\|^2(\|b\| + \|A\|)^2 + 3\|EU_i\|^2\|E\|$.
- **Counterexample (`erratum6_quartic_composite_const_counterexample`)**: Verified on $\mathbb{R}^2$ with scalar coordinates (`BlockPartition.scalar 2`) and $f(z) = \tfrac{1}{2}\|z\|^2$ ($L_i(f) = 1 > 0$) for both defects independently:
  - With $E = 0$, $A = I_2$, and $b = (10, 0)$, the stated formula gives $L_0 \le 364$, failing at $x = 0$, $d = (1/10)$ since $F(0.1, 0) - F(0) - \langle \nabla F(0), (0.1, 0) \rangle = 2.98505 > 364 \cdot D_\phi((0.1, 0), 0) = 1.8291$.
  - With $E = 10 I_2$, $A = 0$, and $b = 0$, the stated formula gives $L_0 \le 3001$, failing at $x = 0$, $d = (10)$ since $F(10, 0) - F(0) = 2.500005 \times 10^7 > 3001 \cdot D_\phi((10, 0), 0) = 7.65255 \times 10^6$.
- **Repair (`RelativeSmoothExamples.lean`)**: Formalized `quarticComposite_isBlockRelSmooth` for arbitrary $c_A \ge 0$, specializing to `quarticComposite_isBlockRelSmooth_quarter` (factor $3$ when $c_A = 1/4$) and `quarticComposite_isBlockRelSmooth_half` (factor $6$ when $c_A = 1/2$), both with the exact $3\|E U_i\|^2\|E\|^2$ term.

## Source & Attribution

- **Title**: *Coordinate descent methods beyond smoothness and separability*
- **Author(s)**: Flavia Chorobura, Ion Necoara
- **Copyright**: Copyright © 2024 Flavia Chorobura, Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04640v1 (`arXiv:2401.04640v1`); Computational Optimization and Applications, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical framework and all compiled definitions, assumptions, lemmas, theorems, and corollaries of Flavia Chorobura and Ion Necoara, *Coordinate descent methods beyond smoothness and separability* (`Revision1-COAP.tex`, `arXiv:2401.04640v1`), strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All stochastic algorithms are constructed over genuine finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin n)`), block-partition embeddings/projections (`BlockPartition`), and canonical infinite-product probability spaces (`Measure.infinitePi` and `iIndepFun`). Six differences from the source statements discovered in the compiled source text are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

Section 6 reports empirical convergence plots and tables only and introduces no mathematical definitions or theorems.

## Module Map

| Module | Source Scope | Main Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2401_04640.lean`](Papers/arxiv_2401_04640/) | Umbrella export | Re-exports all modules of `Papers.arxiv_2401_04640`. |
| [`Defs.lean`](Papers/arxiv_2401_04640/Defs.lean) | Section 1.1, Lemma 1, Assumptions 1–3 | `BlockPartition`, weighted norms, `IsConvexAlongCoord`, `HasBlockLipschitzGradOn`, `HasBlockQuadUpperOn`, `lemma1_of_step_mem`, `lemma1_univ`, `lemma1_scalar`, `IsEuclProj`, `IsWeightedProj`, `IsSmoothApprox`, `HasFunctionalQGrowthOn`, `HasSmoothQGrowthOn`, `HasWeightedSmoothQGrowthOn`, `HasSmoothQGrowthOn.toWeighted`. |
| [`Prob.lean`](Papers/arxiv_2401_04640/Prob.lean) | Stochastic coordinate sampling | `IsCoordSampler`, `exists_coordSampler`, `detIterate`, `randIterate`, `integral_comp_randIterate_succ`, `condExp_comp_randIterate_succ_filtration`, `condExp_comp_randIterate_succ_state`, `IsEpochCoordSampler`, `exists_epochCoordSampler`, `epochIterate`, `integral_comp_epochIterate_succ`. |
| [`SmoothingExamples.lean`](Papers/arxiv_2401_04640/SmoothingExamples.lean) | Subsections 2.1–2.3 | `isSmoothApprox_moreauEnvelope`, `fbProx`, `fbEnvelope`, `isSmoothApprox_fbEnvelope_quad`, `drEnvelope`, `isSmoothApprox_drEnvelope_quad`. |
| [`NesterovSmoothing.lean`](Papers/arxiv_2401_04640/NesterovSmoothing.lean) | Subsection 2.4 | `nesterovObj`, `nesterovSmooth`, `nesterovSmooth_sandwich`, `hasGradientAt_nesterovSmooth`, `hasBlockLipschitzGradOn_nesterovSmooth`, `isSmoothApprox_nesterovSmooth`. |
| [`QGrowth.lean`](Papers/arxiv_2401_04640/QGrowth.lean) | Section 3 | `theorem_qgrowth_moreau`, `theorem_qgrowth_fb` (Theorem 1), `theorem_qgrowth_nesterov` (Theorem 2), `corollary_qgrowth_moreau`, `corollary_qgrowth_fb`, `corollary_qgrowth_nesterov` (Corollary 1). |
| [`CoordDescent.lean`](Papers/arxiv_2401_04640/CoordDescent.lean) | Sections 4.1 & 4.3 | `alg1Step`, `alg1Iter`, `alg1Step_descent`, `theorem_alg1_convex_smooth` (Theorem 3), `theorem_alg1_convex_orig` (Theorem 4), `theorem_alg1_qgrowth_smooth`, `theorem_alg1_qgrowth_orig`, `theorem_alg1_qgrowth_smooth_of_eucl`, `theorem_alg1_qgrowth_orig_of_eucl` (Theorems 7–8), `alg1_nesterov_small_gap_lt`. |
| [`AccelCoordDescent.lean`](Papers/arxiv_2401_04640/AccelCoordDescent.lean) | Sections 4.2 & 4.4 | `alg2Step`, `alg2Iter`, `alg2_lyapunov`, `theorem_alg2_convex_smooth` (Theorem 5), `theorem_alg2_convex_orig` (Theorem 6), `alg3Iter`, `lemma_restart_cond` (Lemma 2), `corollary_fixed_restart` (Corollary 2), `IsDoublingSchedule` (Assumption 4), `theorem_restarted_doubling` (Theorem 9). |
| [`RelativeSmooth.lean`](Papers/arxiv_2401_04640/RelativeSmooth.lean) | Subsections 5.0–5.1 | `BlockPartition.coordBregman`, `BlockPartition.IsBlockRelSmooth`, `IsRRCDSubproblemSol`, `IsRelSmoothAssump`, `rrcdStep`, `rrcdIter`, `lemma_rrcd_condExp_descent`, `lemma_rrcd_expected_descent` (Lemma 3), `theorem_rrcd_convex` (Theorem 10). |
| [`RelativeSmoothKL.lean`](Papers/arxiv_2401_04640/RelativeSmoothKL.lean) | Subsection 5.2 | `clusterPts`, `lemma_rrcd_kl_limitPts` (Lemma 4), `klBarSet`, `kl_of_convex_qgrowth`, `weighted_kl_of_convex_qgrowth`, `theorem_rrcd_kl_egorov_step`, `theorem_rrcd_kl` (Theorem 11). |
| [`RelativeSmoothExamples.lean`](Papers/arxiv_2401_04640/RelativeSmoothExamples.lean) | Subsection 5.3 | `quarticComposite_isBlockRelSmooth`, `pNormKernel`, `existsUnique_root_quarticPoly`, `existsUnique_rrcdSubproblemSol_pNormKernel`, `quadKernel`, `existsUnique_rrcdSubproblemSol_quadKernel`, `hasBlockLipschitzGradOn_quarticKernel_closedBall`, `hasBlockLipschitzGradOn_quadKernel_univ`. |
| [`Errata.lean`](Papers/arxiv_2401_04640/Errata.lean) | Formalization notes | `erratum1_lemma1_counterexample`, `erratum2_alg2_sampling_counterexample`, `erratum3a_eucl_proj_counterexample`, `erratum3b_missing_half_counterexample`, `erratum4_restart_index_counterexample`, `erratum5_nesterov_lip_counterexample`, `erratum6_quartic_composite_const_counterexample`. |
| [`Witnesses.lean`](Papers/arxiv_2401_04640/Witnesses.lean) | Intended-domain witnesses | `witness_moreau_nonsmooth_norm`, `witness_nesterov_nonsmooth_norm`, `witness_rrcd_quarticComposite`. |
