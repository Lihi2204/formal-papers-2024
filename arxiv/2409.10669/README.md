# Realistic Extreme Behavior Generation for Improved AV Testing (`arXiv:2409.10669v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical optimization, weight-space Laplace likelihood
approximation, spectral subspace projection, matrix sketching, Low-Rank Adaptation (LoRA)
second-order calculus, crash-feature Silhouette clustering, and reactive single-step Model
Predictive Control (MPC) formulations from `arXiv:2409.10669v1`.

## Formalization Notes

The notes below record three formula discrepancies encountered while formalizing the compiled LaTeX
source of Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling, Xilin Zhou,
and Marco Pavone, *Realistic Extreme Behavior Generation for Improved AV Testing*
(`arXiv:2409.10669v1`, submitted 2024-09-16). Each item cites the exact compiled source location,
describes the mathematical discrepancy under the paper's standing assumptions, references a
compiling Lean counterexample on canonical carriers, and points to the repaired formal statement.

---

### 1. Squared vs. Unsquared Euclidean Norm in the Ball Projection $\Pi_{\|\Delta \theta\| \le r}$

- **Compiled source location (`arXiv:2409.10669v1`)**: Section IV-E (*Optimization with Projection
  Feasibility Constraint*), Equation (9), `sections/04_approach.tex`, lines 117–123 (paired with
  Equation (8), lines 105–108).
- **Note**: Equation (8) defines the radial feasibility constraint of
  $\mathcal{C}_{\mathrm{realism}}$ using the unsquared Euclidean norm
  $\|\Delta \theta\|_2 = \|\theta - \theta^\star\|_2 \le r$ with $r > 0$. Immediately afterward,
  Equation (9) writes the ball projection with squared norms $\|\theta - \theta^\star\|_2^2$ in both
  the branch condition and the scaling denominator:
  $$\Pi_{\|\Delta \theta\| \le r}(\theta) = \begin{cases} \theta & \text{if } \|\theta - \theta^\star\|_2^2 \le r, \\ \theta^\star + \dfrac{r}{\|\theta - \theta^\star\|_2^2}(\theta - \theta^\star) & \text{otherwise.} \end{cases}$$
  When $0 < r < 1$ (such as the MTR hyperparameter $r = 0.003$ in Section V, `sections/07_results.tex`,
  line 38), points satisfying $r < \|\theta - \theta^\star\|_2 \le \sqrt{r}$ fall into the first
  branch and are left outside the ball $\|\Delta \theta\|_2 \le r$, while points satisfying
  $\|\theta - \theta^\star\|_2 > \sqrt{r}$ are mapped to distance $r / \|\theta - \theta^\star\|_2$
  from $\theta^\star$, which neither lies on the boundary of $\|\Delta \theta\|_2 \le r$ nor solves
  the Euclidean nearest-point problem onto $\|\Delta \theta\|_2^2 \le r$.
- **Lean counterexample**: `Papers.arxiv_2409_10669.paperBallProjFormula_counterexample_mtr_radius` in
  `Papers/arxiv-2409.10669/SubspaceProjection.lean` (at $n = 2$, $r = 3/1000 > 0$, $\theta^\star = 0$,
  with $\theta_1 = (1/20, 0)$ and $\theta_2 = (1/10, 0)$).
- **Formalized statement**: Replacing $\|\theta - \theta^\star\|_2^2$ by $\|\theta - \theta^\star\|_2$
  yields `Papers.arxiv_2409_10669.euclideanBallProj`, which maps into $\{ \tilde{\theta} \mid \|\tilde{\theta} -
  \theta^\star\|_2 \le r \}$ (`Papers.arxiv_2409_10669.norm_euclideanBallProj_sub_le`), is the unique Euclidean
  nearest-point projection onto that ball (`Papers.arxiv_2409_10669.norm_sub_euclideanBallProj_le`,
  `Papers.arxiv_2409_10669.eq_euclideanBallProj_of_norm_sub_le`), and composes with
  `Papers.arxiv_2409_10669.affineSubspaceProj` to give the unique Euclidean projection
  `Papers.arxiv_2409_10669.realismProj` onto $\mathcal{C}_{\mathrm{realism}}$
  (`Papers.arxiv_2409_10669.norm_sub_realismProj_le`, `Papers.arxiv_2409_10669.eq_realismProj_of_norm_sub_le`).

---

### 2. Sketch Matrix Factor $\Phi Q$ vs. $\Psi Q$ in Algorithm 1 (`low_rank`)

- **Compiled source location (`arXiv:2409.10669v1`)**: Appendix (*Sketching*),
  Algorithm 1 (`low_rank`), line 3, `sections/20_appendix.tex`, line 70.
- **Note**: Given left sketch $W = \Psi A$ and right sketch $Y = A \Phi$ with orthonormal
  range factor $Q, \_ \leftarrow \mathrm{qr}(Y)$, Algorithm 1 line 3 writes
  $U, T \leftarrow \mathrm{qr}(\Phi Q)$ before computing $X \leftarrow T^\dagger (U^* W)$. In the
  cited algorithm of J. A. Tropp, A. Yurtsever, M. Udell, and V. Cevher (*Practical Sketching
  Algorithms for Low-Rank Matrix Approximation*, SIAM J. Matrix Anal. Appl. 38(4), 2017,
  1454–1485, Section 4.2 / Algorithm 4), this QR step factors $\Psi Q$ rather than $\Phi Q$: for
  rectangular sketches with $k < n$, $\Phi \in \mathbb{R}^{n \times k}$ and
  $Q \in \mathbb{R}^{m \times k}$ have incompatible inner dimensions, and even in the square
  nonsingular case $m = n = \ell = k = 2$ with symmetric positive definite $A = I_2$, factoring
  $\Phi Q$ fails to recover $A$ when $\Psi \ne \Phi$.
- **Lean counterexample**: `Papers.arxiv_2409_10669.paperLowRankSketch_counterexample_fin_two` in
  `Papers/arxiv-2409.10669/MatrixSketching.lean` ($m = n = \ell = k = 2$, $A = I_2 \succ 0$,
  $\Phi = I_2$, $\Psi = \mathrm{diag}(2, 1)$, $Q = I_2$, and QR factorization $(U, T) = (I_2, I_2)$
  of $\Phi Q$).
- **Formalized statement**: Factoring $\Psi Q = U T$ with $U^\top U = I_k$ and nonsingular $T$ gives
  exact recovery $Q (T^{-1} U^\top (\Psi A)) = A$ across arbitrary dimensions $(m, n, k, \ell)$
  whenever $\mathrm{range}(A) \subseteq \mathrm{range}(Q)$
  (`Papers.arxiv_2409_10669.lowRankSketchApprox_eq_of_psi_qr` in
  `Papers/arxiv-2409.10669/MatrixSketching.lean`).

---

### 3. Kronecker-Product Congruence in the Vectorized LoRA $B$-Block Hessian

- **Compiled source location (`arXiv:2409.10669v1`)**: Appendix (*LoRA Hessian Computation*),
  display equations, `sections/20_appendix.tex`, lines 24–25.
- **Note**: For the LoRA reparametrization $\widetilde{W}_i = W_i + B_i A_i$ ($W_i \in
  \mathbb{R}^{m \times d}$, $B_i \in \mathbb{R}^{m \times k}$, $A_i \in \mathbb{R}^{k \times d}$)
  evaluated at $B_i = 0$ and trained network criticality $\nabla_{\widetilde{W}_i}
  \ell(\widetilde{W}_i) = 0$, line 25 writes the $B$-block Hessian in Kronecker notation as
  $\nabla_B^2 \ell = (I \otimes A^T) H A^T$. Under row-major vectorization, the linear map
  $\Delta B \mapsto \Delta B \, A$ has matrix $I_m \otimes A^\top$, so pulling back the ambient
  Hessian $H \in \mathbb{R}^{(md) \times (md)}$ produces the symmetric congruent product
  $(I_m \otimes A) H (I_m \otimes A^\top)$ (and $(B^\top \otimes I_d) H (B \otimes I_d) = 0$ at
  $B = 0$ on line 24). Omitting the transpose on the left Kronecker factor and the identity
  Kronecker lift on the right yields incompatible matrix dimensions when $m > 1$ or $k \ne d$, and
  produces a non-symmetric matrix distinct from the true Hessian even when $m = 1$ and $k = d = 2$.
  The paper's qualitative conclusion on lines 24–26 — that at $B_i = 0$ and $\nabla \ell(W_i) = 0$
  the $A$-block Hessian vanishes while the $B$-block Hessian carries the second-order curvature —
  holds unchanged.
- **Lean counterexample**: `Papers.arxiv_2409_10669.paperLoraHessianB_counterexample` in
  `Papers/arxiv-2409.10669/LoraHessian.lean` ($m = 1$, $k = d = 2$, $H = I$ realized as the exact
  Hessian of `Papers.arxiv_2409_10669.loraFrobeniusQuadLoss`, and $A = \begin{pmatrix} 1 & 1 \\ 0 & 1
  \end{pmatrix}$).
- **Formalized statement**: `Papers.arxiv_2409_10669.sndFDeriv_loraLoss_at_zero_right` and
  `Papers.arxiv_2409_10669.sndFDeriv_loraLossB_ne_zero` establish the coordinate-free Fréchet second-derivative
  reduction and nonvanishing on `Matrix`, while `Papers.arxiv_2409_10669.loraVecHessianA`,
  `Papers.arxiv_2409_10669.loraVecHessianB`, `Papers.arxiv_2409_10669.dotProduct_loraVecHessianB_mulVec`,
  `Papers.arxiv_2409_10669.isSymm_loraVecHessianB`, and `Papers.arxiv_2409_10669.posSemidef_loraVecHessianB` give the
  repaired row-major Kronecker Hessian identities.

## Source & Attribution

- **Title**: *Realistic Extreme Behavior Generation for Improved AV Testing*
- **Authors / Creators**: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward
  Schmerling, Xilin Zhou, and Marco Pavone
- **Source**: https://arxiv.org/abs/2409.10669v1 (`arXiv:2409.10669v1`, submitted 2024-09-16)
- **Copyright**: Copyright © 2024 Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward
  Schmerling, Xilin Zhou, and Marco Pavone (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the source work is provided
  "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2409.10669.lean` and
  `Papers/arxiv-2409.10669/*.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from the source preprint, translating its mathematical
  formulations and derivations into machine-checked Lean 4 definitions and theorems (including the
  formula repairs documented in `## Formalization Notes`).
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors or their affiliated institutions.

## Scope

All formalized definitions and theorems compile in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero megatheorems, and
zero open-conjecture hypotheses.

- **Formalized mathematical scope**:
  - **Section III (*Problem Formulation*)**: $T$-step Bird's-Eye-View planar trajectories
    ($\mathbb{R}^{T \times 2}$), collision-free multi-agent reference scenarios, parameterized
    behavior predictors, probability-density superlevel ("risk contour") realism envelopes, and
    minimum-cluster-size / Silhouette clustering criteria.
  - **Section IV (*Approach*)**: second-order Laplace approximation around a MAP critical point or
    local minimum, Gaussian parameter belief $\mathcal{N}(\theta^\star, H^{-1})$ and quadratic
    negative log-posterior, deterministic two-sided / symmetric / positive semidefinite matrix
    sketching algebra, optimal rank-$k$ subspace rejection $I - P^\star (P^\star)^\top$ minimizing
    both $\|H(I - P P^\top)\|_{\mathrm{op}}$ and worst-case unit-ball quadratic likelihood loss,
    `softmin` collision-loss objectives and their zero-temperature limit, realism-constrained
    Projected Gradient Descent on $\mathcal{C}_{\mathrm{realism}}$, pre-crash kinematic features and
    Silhouette score bounds, and LoRA weight reparametrization.
  - **Section V & Section VI-A (*Results* & *Discussion*)**: cluster-count capacity bounds from
    minimum cluster size constraints, single-step explicit-Euler MPC and constant-velocity
    time-to-collision safety monitoring, and invariance of hard-constrained minimizers under
    positive rescaling of the adversarial objective (contrasted with soft quadratic regularization).
  - **Appendix**: Fréchet and Kronecker-vectorized LoRA gradient and Hessian block identities at
    initialization ($B = 0$, $\nabla \ell(W) = 0$), exact recovery and Higham nearest-PSD Frobenius
    optimality for the reproduced Tropp et al. (2017) sketching subroutines (`low_rank`,
    `low_rank_sym`, `low_rank_psd`), single-step MPC strict convexity and closed-form box-clamped
    nominal control, and Table II crash dynamics features.
- **Empirical benchmarks outside formal scope**: Experimental evaluations of pre-trained MTR and
  Trajectron++ deep neural networks on the Waymo Open Dataset and nuScenes (Section V empirical
  cluster tables and plots, Section VI-B architecture comparisons, and Appendix subsections on
  empirical Global Information Projection convergence curves, trajectory visualizations, and
  Trajectron++ summary statistics) are empirical simulation benchmarks outside formal scope.

## Section-to-Module Mapping

| Paper Section (`arXiv:2409.10669v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2409.10669.lean` | Re-exports all seven modules below |
| III-B (Fig. 2), IV-A (Eqs. 1–3), Appendix (PSD Hessian) | `Papers/arxiv-2409.10669/LaplaceRealism.lean` | `Papers.arxiv_2409_10669.densityEnvelope`, `Papers.arxiv_2409_10669.laplaceQuadLoss`, `Papers.arxiv_2409_10669.taylor_two_isLittleO_of_fderiv_eq_zero`, `Papers.arxiv_2409_10669.hessianMatrix_posSemidef_of_isLocalMin`, `Papers.arxiv_2409_10669.gaussianNegLogPosterior_eq_add_quad`, `Papers.arxiv_2409_10669.mem_densityEnvelope_multivariateGaussianPDFReal_inv_iff` |
| IV-C (Eqs. 4–6, $P^\star = U_{:,1:k}$), IV-E (Eqs. 8–9) | `Papers/arxiv-2409.10669/SubspaceProjection.lean` | `Papers.arxiv_2409_10669.fullRankRangeProj`, `Papers.arxiv_2409_10669.orthRejectMatrix`, `Papers.arxiv_2409_10669.topCols`, `Papers.arxiv_2409_10669.tailSpectralBound`, `Papers.arxiv_2409_10669.opNorm_mul_orthRejectMatrix_topCols_le`, `Papers.arxiv_2409_10669.tailSpectralBound_le_sSup_inner_orthRejectVec`, `Papers.arxiv_2409_10669.realismConstraintSet`, `Papers.arxiv_2409_10669.affineSubspaceProj`, `Papers.arxiv_2409_10669.euclideanBallProj`, `Papers.arxiv_2409_10669.realismProj` |
| IV-B, Appendix *Sketching* (Algorithms 1–3) | `Papers/arxiv-2409.10669/MatrixSketching.lean` | `Papers.arxiv_2409_10669.lowRankSketchApprox`, `Papers.arxiv_2409_10669.lowRankSketchApprox_eq_of_psi_qr`, `Papers.arxiv_2409_10669.symSketchApprox`, `Papers.arxiv_2409_10669.frobenius_norm_sub_symSketchApprox_le`, `Papers.arxiv_2409_10669.psdSketchApprox`, `Papers.arxiv_2409_10669.posSemidef_psdSketchApprox`, `Papers.arxiv_2409_10669.frobenius_norm_sub_psdSketchApprox_le`, `Papers.arxiv_2409_10669.frobenius_norm_sub_psdSketchApprox_eq_iff` |
| IV-G, Appendix *LoRA Hessian Computation* | `Papers/arxiv-2409.10669/LoraHessian.lean` | `Papers.arxiv_2409_10669.loraWeight`, `Papers.arxiv_2409_10669.loraLoss`, `Papers.arxiv_2409_10669.frobenius_grad_loraLossA`, `Papers.arxiv_2409_10669.frobenius_grad_loraLossB`, `Papers.arxiv_2409_10669.fderiv_loraLoss_at_zero_right`, `Papers.arxiv_2409_10669.sndFDeriv_loraLossA_zero`, `Papers.arxiv_2409_10669.sndFDeriv_loraLoss_at_zero_right`, `Papers.arxiv_2409_10669.sndFDeriv_loraLossB_ne_zero`, `Papers.arxiv_2409_10669.loraVecHessianB` |
| III-B, IV-F, V ($k$ bound), Appendix *Features* (Table II) | `Papers/arxiv-2409.10669/CrashClustering.lean` | `Papers.arxiv_2409_10669.advSpeed`, `Papers.arxiv_2409_10669.longRelSpeed`, `Papers.arxiv_2409_10669.latRelSpeed`, `Papers.arxiv_2409_10669.sq_longRelSpeed_add_sq_latRelSpeed`, `Papers.arxiv_2409_10669.CrashType`, `Papers.arxiv_2409_10669.classifyImpactAngle`, `Papers.arxiv_2409_10669.HasMinClusterSize`, `Papers.arxiv_2409_10669.mul_le_card_of_hasMinClusterSize`, `Papers.arxiv_2409_10669.silhouettePoint_mem_Icc`, `Papers.arxiv_2409_10669.averageSilhouette_mem_Icc` |
| V (policy overview), Appendix *Baseline AV Policy* | `Papers/arxiv-2409_10669/BaselinePolicy.lean` | `Papers.arxiv_2409_10669.eulerPos`, `Papers.arxiv_2409_10669.eulerVel`, `Papers.arxiv_2409_10669.closestApproachTime`, `Papers.arxiv_2409_10669.minExtrapDist_le_extrapSep`, `Papers.arxiv_2409_10669.timeToCollision`, `Papers.arxiv_2409_10669.emergencyBrakeTrigger`, `Papers.arxiv_2409_10669.mpcTrackingCost`, `Papers.arxiv_2409_10669.nominalMpcAccel`, `Papers.arxiv_2409_10669.isMinOn_mpcTrackingCost_nominalMpcAccel` |
| III-A, IV-D (Eq. 7), IV-E (Eq. 8), VI-A, End-to-end synthesis | `Papers/arxiv-2409_10669/AdversarialFramework.lean` | `Papers.arxiv_2409_10669.Trajectory`, `Papers.arxiv_2409_10669.trajectoryMatrixEquiv`, `Papers.arxiv_2409_10669.softminTrajDist`, `Papers.arxiv_2409_10669.tendsto_softminTrajDist_atTop`, `Papers.arxiv_2409_10669.adversarialCollisionLoss`, `Papers.arxiv_2409_10669.exists_isMinOn_adversarialCollisionLoss`, `Papers.arxiv_2409_10669.realismPGDStep_eq_self_iff_variational`, `Papers.arxiv_2409_10669.isMinOn_pos_mul_realismConstraintSet_iff`, `Papers.arxiv_2409_10669.mem_gaussianRiskContour_of_mem_realismConstraintSet_topCols`, `Papers.arxiv_2409_10669.exists_endToEnd_counterfactual_av_scenario` |
