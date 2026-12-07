# Stochastic Multiresolution Image Sketching for Inverse Imaging Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
> *"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems"*,
> `arXiv:2412.10249v1` (`https://arxiv.org/abs/2412.10249`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt, *"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems"* (`arXiv:2412.10249v1`), together with formal counterexamples and amended statements proved in Lean 4 under standard Lean axioms.

### 1. Correlation Norms and Unbound Vector in Theorem 2.1 (`Sec2_ImaSk_Algorithm.tex`, lines 115–117)

- **Source statement**: Theorem 2.1 writes the convergence factor of `ImaSk` as
  $$\theta := \max\left(\frac{\mu + \sigma^2(\|\mathbf{K}\|^2 + (1+a)\|\bar{\mathbf{K}}_1\|^2)}{\mu (1 + \sigma)^2} + \frac{b}{\mu} \|\bar{\mathbf{K}}_2\mathbf{x}\|^2, \frac{(1+a^{-1})\sigma^2}{b(1 + \sigma)^2} + 1 - \min_i p_i\right),$$
  where $(\bar{\mathbf{K}}_1\mathbf{x})_i = p_i^{1/2}\mathbf{K}_i\mathbf{x}$ and $(\bar{\mathbf{K}}_2\mathbf{x})_i = p_i\mathbf{K}_i\mathbf{x}$.
- **Discrepancies**:
  1. The term $\frac{b}{\mu}\|\bar{\mathbf{K}}_2\mathbf{x}\|^2$ contains an unbound vector $\mathbf{x}$ instead of the squared operator norm $\|\bar{\mathbf{K}}_2\|^2$.
  2. When the sketched forward operators $\mathbf{K}_i = \mathbf{K}\mathbf{S}_i$ are not self-adjoint (which holds generically even when $\mathbf{S}_i^* = \mathbf{S}_i$, because $\mathbf{K}$ and $\mathbf{S}_i$ need not commute, or when $\mathbf{K}$ maps between spaces of different dimensions), the block saddle operators $\mathbf{B}_i(x, y) = \mu^{-1/2}(p_i \mathbf{K}_i^\dagger y, -p_i \mathbf{K}_i x)$ in Theorem 3.2 have squared correlation norms
     $$\mu \bar{L}_p^2 = \max\left(\|\bar{\mathbf{K}}_1\|^2, \|\bar{\mathbf{K}}_1^{\mathrm{adj}}\|^2\right), \qquad \mu \bar{L}^2 = \max\left(\|\bar{\mathbf{K}}_2\|^2, \|\bar{\mathbf{K}}_2^{\mathrm{adj}}\|^2\right),$$
     where $(\bar{\mathbf{K}}_1^{\mathrm{adj}}\mathbf{y})_i = p_i^{1/2}\mathbf{K}_i^\dagger\mathbf{y}$ and $(\bar{\mathbf{K}}_2^{\mathrm{adj}}\mathbf{y})_i = p_i\mathbf{K}_i^\dagger\mathbf{y}$. Using $\|\bar{\mathbf{K}}_1\|^2$ and $\|\bar{\mathbf{K}}_2\|^2$ alone is strictly too small when $\mathbf{K}_i$ is not self-adjoint.
- **Formal counterexample and repair**:
  - `imaSk_counterexample_corr_norms` in [`ImaSk.lean`](Papers/arxiv_2412_10249/ImaSk.lean) constructs a $2 \times 2$ multiresolution sketch family ($q = 1$, $r = 2$, $p = (1/2, 1/2)$) with forward operator $\mathbf{K}(x) = (3x_0 + x_1 + x_2 + x_3)e_0$, for which
    $$\|\bar{\mathbf{K}}_1\|^2 \le 20 < \frac{321}{16} \le \|\bar{\mathbf{K}}_1^{\mathrm{adj}}\|^2 \qquad \text{and} \qquad \|\bar{\mathbf{K}}_2\|^2 \le 10 < \frac{321}{32} \le \|\bar{\mathbf{K}}_2^{\mathrm{adj}}\|^2,$$
    refuting the correlation-norm identifications $\mu \bar{L}_p^2 = \|\bar{\mathbf{K}}_1\|^2$ and $\mu \bar{L}^2 = \|\bar{\mathbf{K}}_2\|^2$ (rather than the asymptotic rate bound directly).
  - `imaSk_expected_norm_sq_le` in [`ImaSk.lean`](Papers/arxiv_2412_10249/ImaSk.lean) proves the general convergence theorem with $\max(\|\bar{\mathbf{K}}_1\|^2, \|\bar{\mathbf{K}}_1^{\mathrm{adj}}\|^2)$ and $\max(\|\bar{\mathbf{K}}_2\|^2, \|\bar{\mathbf{K}}_2^{\mathrm{adj}}\|^2)$, and `imaSk_expected_norm_sq_le_of_adjoint_eq` recovers the original operator norms $\|\bar{\mathbf{K}}_1\|^2$ and $\|\bar{\mathbf{K}}_2\|^2$ whenever each $\mathbf{K}_i$ is self-adjoint.

### 2. Swapped Memory Variables in Algorithm 3.2 (`Sec3_Convergence_Analysis.tex`, lines 60, 65 vs. 67–68)

- **Source statement**: Lines 60 and 65 of Algorithm 3.2 initialize and update $\boldsymbol{\phi}_i = \mathbf{A}_i^* \mathbf{y} \in \mathcal{X}$ and $\boldsymbol{\psi}_i = \mathbf{A}_i \mathbf{x} \in \mathcal{Y}$, whereas lines 67–68 subtract $\boldsymbol{\psi}$ inside the primal proximal update on $\mathcal{X}$ and add $\boldsymbol{\phi}$ inside the dual proximal update on $\mathcal{Y}$.
- **Formalization**: Algorithm 3.3 (lines 110 and 114–116) uses the type-consistent assignment $\boldsymbol{\phi}_i = \mathbf{A}_i \mathbf{x} \in \mathcal{Y}$ and $\boldsymbol{\psi}_i = \mathbf{A}_i^* \mathbf{y} \in \mathcal{X}$. Both `sagaSaddleStep` and `normalizedSagaPrimalDualStep` in [`SaddleReformulation.lean`](Papers/arxiv_2412_10249/SaddleReformulation.lean) follow Algorithm 3.3.

### 3. Euclidean Adjoint Scaling of Block Decimation (`Sec4_Simulations_Results.tex`, Section 4.1, lines 11–16)

- **Source statement**: Line 11 defines the $2^i \times 2^i$ block-averaging decimation operator $\mathbf{T}_i : \mathbb{R}^{2^q \times 2^q} \to \mathbb{R}^{2^{q-i} \times 2^{q-i}}$ with normalization factor $2^{-2i}$, while line 14 writes $\mathbf{T}_i^*$ as unweighted piecewise-constant block replication $\mathbf{U}_i$.
- **Note**: Under the standard unweighted Euclidean inner products on $\mathbb{R}^{2^q \times 2^q}$ and $\mathbb{R}^{2^{q-i} \times 2^{q-i}}$, unweighted block replication satisfies
  $$2^{2i}\langle \mathbf{T}_i \mathbf{x}, \mathbf{u}\rangle = \langle \mathbf{x}, \mathbf{U}_i \mathbf{u}\rangle,$$
  so the unweighted Euclidean adjoint is $\mathbf{T}_i^\dagger = 2^{-2i}\mathbf{U}_i$ rather than $\mathbf{U}_i$.
- **Formal counterexample and repair**:
  - `inner_decimateOp_ne_inner_replicateUpsampleOp` and `adjoint_decimateOp_ne_replicateUpsampleOp` in [`Multiresolution.lean`](Papers/arxiv_2412_10249/Multiresolution.lean) verify at $q = 2, i = 1$ ($4 \times 4 \to 2 \times 2$) that $\langle \mathbf{T}_1 \mathbf{x}, \mathbf{u}\rangle \neq \langle \mathbf{x}, \mathbf{U}_1 \mathbf{u}\rangle$ and $\mathbf{T}_1^\dagger \neq \mathbf{U}_1$.
  - `adjoint_decimateOp` and `lowResSketchOp_eq_smul_blockAvgProjOp` in [`Multiresolution.lean`](Papers/arxiv_2412_10249/Multiresolution.lean) prove $\mathbf{T}_i^\dagger = 2^{-2i}\mathbf{U}_i$ and $\mathbf{S}_i = \mathbf{T}_i^\dagger \mathbf{T}_i = 2^{-2i}\mathbf{P}_i$, matching line 16 of `Sec4_Simulations_Results.tex`.

## Source & Attribution

- **Title**: *Stochastic Multiresolution Image Sketching for Inverse Imaging Problems*
- **Author(s)**: Alessandro Perelli, Carola-Bibiane Schönlieb, Matthias J. Ehrhardt
- **Copyright**: Copyright © 2024 Alessandro Perelli, Carola-Bibiane Schönlieb, Matthias J. Ehrhardt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10249 (`arXiv:2412.10249v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces `ImaSk`, a randomized primal-dual proximal splitting algorithm for large-scale linear inverse imaging problems

$$\min_{x \in \mathcal{X}} \frac{1}{2}\|Kx - b\|^2 + R(x),$$

where $K$ is decomposed into an unbiased randomized family of image-domain multiresolution sketches $K_i = K S_i$ satisfying $\sum_{i=1}^r p_i S_i = I$. By reformulating the problem as a saddle-point problem over a finite sum of linear operators and normalizing a $\mu$-strongly convex regularizer $R$ to $1$-strong convexity, `ImaSk` reduces to normalized primal-dual SAGA on the product Hilbert space $\mathcal{X} \times \mathcal{Y}$, achieving linear convergence $\mathbb{E}\|x^K - x^*\|^2 \le \theta^K C$ with explicit admissible step-size intervals and closed-form optimal step sizes.

All declarations are contained in `namespace Papers.arxiv_2412_10249` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2412_10249.lean`](Papers/arxiv_2412_10249/): Umbrella export importing all modules below.
- [`StronglyConvex.lean`](Papers/arxiv_2412_10249/StronglyConvex.lean): Extended-real $\mu$-strong convexity (`IsStronglyConvex`), subdifferential strong monotonicity (`mul_norm_sub_sq_le_inner_of_mem_subdifferential`), and $(1 + \tau\mu)^{-1}$-Lipschitz proximal contraction (`norm_proximalMap_sub_le_of_isStronglyConvex`).
- [`SaddleReformulation.lean`](Papers/arxiv_2412_10249/SaddleReformulation.lean): Composite primal objective (`primalObjective`), Fenchel–Moreau minimax reformulation (`iSup_sub_fenchelConjugate_add_eq_primalObjective`), KKT saddle points (`IsSaddlePoint`), primal and primal-dual SAGA steps (`sagaPrimalStep`, `sagaSaddleStep`), and strong-convexity rescaling (`rescaleFunc`, `rescaleOp`, `normalizedSagaPrimalDualStep`).
- [`SaddleOperator.lean`](Papers/arxiv_2412_10249/SaddleOperator.lean): Separable joint penalty on `WithLp 2 (X × Y)` (`jointPenalty`, `proximalMap_jointPenalty`), skew-adjoint block saddle operator `B` (`saddleBlockOp`, `norm_saddleBlockOp`, `inner_saddleBlockOp_self`), correlation operators `B̄` and `B̄_p` (`saddleCorrOp`, `saddleWeightedCorrOp`), unique saddle-point existence via Banach contraction (`existsUnique_isSaddlePoint_of_isStronglyConvex`), and trajectory conjugation (`sagaPrimalDualJointEquiv_normalizedSagaPrimalDualTrajectory`).
- [`StepSizeRange.lean`](Papers/arxiv_2412_10249/StepSizeRange.lean): Step-size reparameterizations `η = σ / (1 + σ)` (`stepEta`, `stepSigma`), $(a, b)$ and $(c, \rho)$ convergence-factor branches (`convPhiAB`, `convPsiAB`, `convThetaAB`, `convPhiCRho`, `convPsiCRho`, `convThetaCRho`), necessary condition $b\bar{L}^2 < c$ (`exists_convPhiAB_lt_one_iff`), and exact open admissible step-size range (`convPhiCRho_lt_one_iff`, `convPsiCRho_lt_one_iff`, `convThetaCRho_lt_one_iff`).
- [`OptimalStepSize.lean`](Papers/arxiv_2412_10249/OptimalStepSize.lean): Global uniqueness and piecewise closed-form formula for the optimal step size $\eta^* \in (0, c]$ (`optimalStepCond`, `optimalStepEta`, `existsUnique_isMinOn_convThetaCRho_Ioc`, `convThetaCRho_optimalStepEta_of_cond`, `convThetaCRho_optimalStepEta_of_not_cond`), existence of strictly contractive step sizes (`exists_strict_contraction_step`), and the Balamurugan–Bach baseline step size (`balamuruganStepSize`).
- [`Convergence.lean`](Papers/arxiv_2412_10249/Convergence.lean): Variance-by-second-moment bound (`finWeightedExpectation_norm_sub_sq_le`, `integral_norm_sub_integral_sq_le`), one-step iterate and gradient-memory contraction bounds (`expected_iterErrorSq_succ_le`, `expected_gradErrorSq_succ_le`), and $K$-step linear convergence of normalized primal-dual SAGA (`normalizedSaga_expected_norm_sq_le`, `normalizedSagaPrimalDual_expected_norm_sq_le`).
- [`Multiresolution.lean`](Papers/arxiv_2412_10249/Multiresolution.lean): Isometric square image reshaping (`imageMatricize`), dyadic $2^i \times 2^i$ block-averaging decimation (`decimateOp`), unweighted block replication (`replicateUpsampleOp`), Euclidean adjoint scaling (`adjoint_decimateOp`), orthogonal projections (`blockAvgProjOp`, `lowResSketchOp`), and unbiased multiresolution sketch families (`residualSketchOp`, `multiresSketchFamily`, `multiresForwardFamily`).
- [`TotalVariation.lean`](Papers/arxiv_2412_10249/TotalVariation.lean): Discrete 2D isotropic total-variation seminorm (`tvSeminorm`) with pixelwise non-negativity constraint (`tvNonnegRegularizer`), properness, convexity, lower semicontinuity, failure of $\mu$-strong convexity for every $\mu > 0$ (`not_convex_epigraph_tvNonnegRegularizer_sub_quad`, `not_strongConvexOn_tvSeminorm`), and optimal PDHG parameter schedule (`pdhgKappa`, `pdhgSigma`, `pdhgTau`, `pdhgTheta`).
- [`ImaSk.lean`](Papers/arxiv_2412_10249/ImaSk.lean): Quadratic $L_2$ data-fit Fenchel conjugate and proximal map (`l2DataFit`, `l2DataFitConj`, `fenchelConjugate_l2DataFit`, `proximalMap_l2DataFitConj`), Algorithm 2.1 (`imaSkStep`, `imaSkTrajectory`), trajectory equivalence with normalized primal-dual SAGA (`imaSkRescaleMap_imaSkTrajectory`), correlation operators (`imaSkCorrOp1`, `imaSkCorrOp2`, `imaSkAdjCorrOp1`, `imaSkAdjCorrOp2`), repaired linear convergence theorem (`imaSk_expected_norm_sq_le`, `imaSk_expected_norm_sq_le_of_adjoint_eq`), $2 \times 2$ multiresolution counterexample (`imaSk_counterexample_corr_norms`), and sequential extrapolated variant `ImaSk-Seq` (`imaSkSeqStep`, `imaSkSeqTrajectory`).

## Source Correspondence

| Paper Reference (`arXiv:2412.10249v1`) | Lean 4 Declaration(s) |
|:--- |:--- |
| Section 2.1, Eq. (2) (`Sec2_ImaSk_Algorithm.tex`) | `sum_multiresProbFamily`, `sum_smul_multiresSketchFamily`, `sum_smul_multiresForwardFamily` |
| Algorithm 2.1 (`Sec2_ImaSk_Algorithm.tex`) | `imaSkStep`, `imaSkTrajectory`, `imaSkRescaleMap_imaSkTrajectory` |
| Theorem 2.1 (`Sec2_ImaSk_Algorithm.tex`) | `imaSkCorrOp1`, `imaSkCorrOp2`, `imaSkAdjCorrOp1`, `imaSkAdjCorrOp2`, `imaSkConvTheta`, `imaSk_expected_norm_sq_le`, `imaSk_expected_norm_sq_le_of_adjoint_eq` |
| Algorithm 3.1 (`Sec3_Convergence_Analysis.tex`) | `sagaPrimalStep` |
| Algorithm 3.2 (`Sec3_Convergence_Analysis.tex`) | `sagaSaddleStep` |
| Algorithms 3.3–3.4 (`Sec3_Convergence_Analysis.tex`) | `rescaleFunc`, `rescaleOp`, `normalizedSagaPrimalDualStep`, `normalizedSagaStep`, `sagaPrimalDualJointEquiv_normalizedSagaPrimalDualTrajectory` |
| Lemma 3.1 (`Sec3_Convergence_Analysis.tex`) | `saddleBlockOp`, `norm_saddleBlockOp`, `adjoint_saddleBlockOp`, `inner_saddleBlockOp_self` |
| Section 3.3 Remark (`Sec3_Convergence_Analysis.tex`) | `norm_saddleBlockOp_sum_const`, `norm_saddleCorrOp_const`, `norm_saddleWeightedCorrOp_const_uniform` |
| Theorem 3.2 (`Sec3_Convergence_Analysis.tex`) | `expected_lyapunovPotential_succ_le`, `normalizedSaga_expected_norm_sq_le`, `normalizedSagaPrimalDual_expected_norm_sq_le` |
| Lemma 3.3 (`Sec3_Convergence_Analysis.tex`) | `finWeightedExpectation_norm_sub_sq_le`, `integral_norm_sub_integral_sq_le` |
| Lemma 3.4 (`Sec3_Convergence_Analysis.tex`) | `expected_iterErrorSq_succ_le` |
| Lemma 3.5 (`Sec3_Convergence_Analysis.tex`) | `expected_gradErrorSq_succ_le` |
| Lemma 3.6 (`Sec3_Convergence_Analysis.tex`) | `one_le_convPhiAB_of_cParam_le`, `exists_convPhiAB_lt_one_iff` |
| Lemma 3.7 (`Sec3_Convergence_Analysis.tex`) | `convPhiCRho_lt_one_iff` |
| Lemma 3.8 (`Sec3_Convergence_Analysis.tex`) | `convPsiCRho_lt_one_iff` |
| Proposition 3.9 (`Sec3_Convergence_Analysis.tex`) | `convThetaCRho_lt_one_iff` |
| Lemma 3.10 (`Sec3_Convergence_Analysis.tex`) | `existsUnique_isMinOn_convThetaCRho_Icc`, `existsUnique_isMinOn_convThetaCRho_univ`, `one_sub_min_le_convThetaCRho_optimalStepEta` |
| Theorem 3.11 (`Sec3_Convergence_Analysis.tex`) | `optimalStepCond`, `optimalStepEta`, `existsUnique_isMinOn_convThetaCRho_Ioc`, `convThetaCRho_optimalStepEta_of_cond`, `convThetaCRho_optimalStepEta_of_not_cond`, `exists_strict_contraction_step` |
| Section 4.1 (`Sec4_Simulations_Results.tex`) | `imageMatricize`, `decimateOp`, `replicateUpsampleOp`, `adjoint_decimateOp`, `blockAvgProjOp`, `lowResSketchOp`, `residualSketchOp`, `multiresSketchFamily`, `multiresForwardFamily` |
| Section 4.2 (`Sec4_Simulations_Results.tex`) | `l2DataFit`, `l2DataFitConj`, `fenchelConjugate_l2DataFit`, `proximalMap_l2DataFitConj` |
| Section 4.5 (`Sec4_Simulations_Results.tex`) | `horizDiffOp`, `vertDiffOp`, `tvSeminorm`, `tvNonnegRegularizer`, `not_convex_epigraph_tvNonnegRegularizer_sub_quad`, `not_strongConvexOn_tvSeminorm` |
| Algorithm 4.1 (`Sec4_Simulations_Results.tex`) | `imaSkSeqStep`, `imaSkSeqTrajectory` |
| Section 5, PDHG optimal parameters (`Sec4_Simulations_Results.tex`) | `pdhgKappa`, `pdhgSigma`, `pdhgTau`, `pdhgTheta`, `pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq` |

## Scope Notes

All mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries in `arXiv:2412.10249v1` are formalized and proved under standard Lean axioms. Empirical CT simulation experiments, PSNR measurements, and ASTRA GPU runtime benchmarks reported in Section 4 (`Sec4_Simulations_Results.tex`) are experimental evaluations rather than mathematical theorems; the underlying mathematical objects, operator identities, regularizer properties, `ImaSk-Seq` algorithm, and PDHG parameter schedule are formalized in [`Multiresolution.lean`](Papers/arxiv_2412_10249/Multiresolution.lean), [`TotalVariation.lean`](Papers/arxiv_2412_10249/TotalVariation.lean), and [`ImaSk.lean`](Papers/arxiv_2412_10249/ImaSk.lean). Three minor formula discrepancies identified in the source preprint are documented with formal counterexamples and repairs in `## Formalization Notes`.
