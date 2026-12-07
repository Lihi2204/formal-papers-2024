# Scalable Nested Optimization for Deep Learning (`arXiv:2407.01526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Jonathan Lorraine's Ph.D. dissertation,
*Scalable Nested Optimization for Deep Learning* (`arXiv:2407.01526v1`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing
Jonathan Lorraine, *Scalable Nested Optimization for Deep Learning* (`arXiv:2407.01526v1`).

### 1. Chapter 5, Section 5.3.2 (averaged-Jacobian Lyapunov identity) and Section 5.4.2 (multi-direction orthogonal sum)

- **Source location**: Chapter 5 (`latex/lyapunovForDiversity/main.tex`), Section 5.3.2
  (lines 418–420, 459, 465–468) and Section 5.4.2 (lines 584–589) in `arXiv:2407.01526v1`.
- **Source statement**: Section 5.3.2 defines the $k$-step truncated Lyapunov exponent along a unit
  perturbation direction $\boldsymbol{d}$ (`‖d‖ = 1`) and its directional maximum by
  $$
  \hat{\lambda}_k(\boldsymbol{\omega}_0, \boldsymbol{d})
    = \frac{1}{k} \sum_{j=1}^{k} \log\!\left(
        \boldsymbol{d}^\top \bigl(\boldsymbol{J}^{j-1}(\boldsymbol{\omega}_0)\bigr)^\top
        \boldsymbol{J}^{j-1}(\boldsymbol{\omega}_0) \boldsymbol{d}\right),
  \qquad
  \hat{\lambda}_k^{\max}(\boldsymbol{\omega}_0)
    = \max_{\|\boldsymbol{d}\| = 1} \hat{\lambda}_k(\boldsymbol{\omega}_0, \boldsymbol{d}).
  $$
  Section 5.3.2 then states that for the averaged Gram matrix
  $$
  \boldsymbol{J}^\dagger = \frac{1}{k} \sum_{j=1}^{k}
    \bigl(\boldsymbol{J}^{j-1}\bigr)^\top \boldsymbol{J}^{j-1},
  $$
  one has the identity
  $$
  \hat{\lambda}_k^{\max}(\boldsymbol{\omega}_0)
    = \max_{\lambda \in \mathrm{Sp}(\boldsymbol{J}^\dagger)} |\lambda|,
  $$
  and Section 5.4.2 (line 589) states that the $n$-direction orthogonal sum objective
  $\mathcal{L}_n^{\mathrm{sum}}(\boldsymbol{\omega}_0)$ is evaluated via the top-$n$ eigenvalues of
  $\boldsymbol{J}^\dagger$.
- **Note**:
  1. *Omitted outer logarithm*: Each term $\gamma_j(\boldsymbol{\omega}_0, \boldsymbol{d})$ carries a
     logarithm, whereas $\max_{\lambda \in \mathrm{Sp}(\boldsymbol{J}^\dagger)} |\lambda|$ is the
     unlogged maximum Rayleigh quotient $\max_{\|\boldsymbol{d}\| = 1} \boldsymbol{d}^\top \boldsymbol{J}^\dagger \boldsymbol{d}$.
     Even for $k = 1$ on the smooth quadratic single-objective loss
     $\mathcal{L}(\omega) = \frac{1}{4}\|\omega\|_2^2$ on $\mathbb{R}$ with step size $\alpha = 1$,
     the fixed-point Jacobian is $J^0 = \frac{1}{2} I_1$, giving
     $\hat{\lambda}_1^{\max}(\omega_0) = \log(1/4) < 0$ while
     $\max_{\lambda \in \mathrm{Sp}(\boldsymbol{J}^\dagger)} |\lambda| = 1/4 > 0$.
  2. *Jensen gap for $k \ge 2$ on non-constant Jacobian trajectories*: Even after restoring the outer
     logarithm $\log\!\bigl(\max_{\lambda \in \mathrm{Sp}(\boldsymbol{J}^\dagger)} |\lambda|\bigr)$,
     strict concavity of $\log$ on $(0, \infty)$ implies
     $$
     \frac{1}{k} \sum_{j=1}^{k} \log\!\bigl(\|\boldsymbol{J}^{j-1} \boldsymbol{d}\|_2^2\bigr)
       \le \log\!\left(\frac{1}{k} \sum_{j=1}^{k} \|\boldsymbol{J}^{j-1} \boldsymbol{d}\|_2^2\right),
     $$
     with a strict inequality whenever $\|\boldsymbol{J}^{j-1} \boldsymbol{d}\|_2$ varies across steps
     along the maximizing unit direction. On the smooth cubic loss $\mathcal{L}(x) = x^3 / 6$ on
     $\mathbb{R}$ initialized at $\omega_0 = 1$ with step size $\alpha = 1/2$ and horizon $k = 2$,
     one has $J^0 = 1/2$ and $J^1 = 5/8$, yielding
     $\hat{\lambda}_2^{\max}(\omega_0) = \frac{1}{2}\log(25/256) < \log(41/128) = \log\lambda_{\max}(\boldsymbol{J}^\dagger)$.
- **Lean counterexamples and sharp amended statements** (`Papers/arxiv-2407.01526/LyapunovDiversity.lean`):
  - Counterexamples on smooth single-objective gradient-descent trajectories:
    `Papers.arxiv_2407_01526.lyapunov_jac_sum_omitted_log_counterexample` ($k = 1$) and
    `Papers.arxiv_2407_01526.lyapunov_jac_sum_jensen_strict_counterexample` ($k = 2$).
  - Repaired variational identities and sharp bounds:
    - `Papers.arxiv_2407_01526.rayleigh_max_avgGramJacobian_eq_top_eigenvalue` and
      `Papers.arxiv_2407_01526.kyFan_rayleigh_sum_avgGramJacobian`: exact Rayleigh and Ky Fan
      variational characterizations of the top eigenvalue and top-$n$ eigenvalue sum of
      $\boldsymbol{J}^\dagger$.
    - `Papers.arxiv_2407_01526.maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue` and
      `Papers.arxiv_2407_01526.maxTruncatedLyapunovExp_const_eq_log_top_eigenvalue`: exact equality
      $\hat{\lambda}_k^{\max}(\boldsymbol{\omega}_0) = \log \lambda_{\max}(\boldsymbol{J}^\dagger)$
      when $k = 1$ or along constant-Jacobian (fixed-point / quadratic) trajectories with nonsingular
      Jacobian.
    - `Papers.arxiv_2407_01526.maxTruncatedLyapunovExp_le_log_top_eigenvalue` and
      `Papers.arxiv_2407_01526.grrStartLossSum_ge_neg_mul_log_avg_top_eigenvalues`: sharp Jensen
      bounds for general $k \ge 1$ on nonsingular step Jacobians, together with asymptotic equality
      as $k \to \infty$ at nonsingular fixed points
      (`Papers.arxiv_2407_01526.tendsto_maxTruncatedLyapunovExp_at_fixedPoint`).

## Source & Attribution

- **Title**: *Scalable Nested Optimization for Deep Learning*
- **Author(s)**: Jonathan Lorraine (`Jonathan Peter Lorraine`)
- **Copyright**: `© Copyright 2023 by Jonathan Peter Lorraine` (dissertation frontmatter;
  `Copyright © 2024 Jonathan Lorraine` on arXiv), retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2407.01526 (`arXiv:2407.01526v1`), Ph.D. dissertation,
  Department of Computer Science, University of Toronto (arXiv `cs.LG`, `cs.AI`, `cs.NE`,
  `math.OC`, `stat.ML`, 2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint.
  Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement
  by or affiliation with the original author or copyright holder is implied.

## Scope

- **Formalized scope**: All mathematical definitions, update recurrences, lemmas, theorems, and
  corollaries in the compiled dissertation (`main.tex` -> `latex/main.tex`, Chapters 1–5 and
  Appendices A–C of `arXiv:2407.01526v1`) are formalized in `namespace Papers.arxiv_2407_01526`
  and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  custom axioms or external megatheorems.
- **Out-of-scope empirical and commented material**: Empirical neural-network experiments, benchmark
  tables, and hyperparameter grid-search plots (MNIST, CIFAR-10/100, Penn Treebank, Boston Housing,
  2D Mixture-of-Gaussians GANs, BigGAN, and Iterated Prisoner's Dilemma trajectories), narrative
  prose summaries (Chapter 6), and `%`-commented or un-`\input`ed draft files (such as the
  commented-out `hypernet_amoritizedExactness` block in Chapter 2 and `latex/2_background.tex`) are
  not part of the mathematical theorem scope.
- **Shared mathematical prerequisite**: Ostrowski's local linear convergence theorem and the
  adapted iterate norm for operators with spectral radius below $1$ are formalized in the
  paper-independent module `PaperLib/Dynamics/FixedPoints/OstrowskiStability.lean`.

## Module Overview & Source Correspondence

1. **`Papers/arxiv-2407.01526/NestedOptimization.lean` (Chapters 1–2, plus shared bilevel and
   game-theoretic foundations)**
   - Bilevel / Stackelberg equilibrium definitions (`bestResponseLoss`, `IsInnerBestResponse`,
     `IsUniqueInnerBestResponse`, `IsStackelbergSolution`) corresponding to the bilevel and
     Stackelberg equilibrium formulations in Chapters 1–4, bridged to canonical zero-sum saddle
     points and strategic-form Nash equilibria (`isStackelbergSolution_of_zeroSum_isSaddlePointOn`,
     `bestResponseLoss_eq_minimaxValue_of_zeroSum_isSaddlePointOn`,
     `isStackelbergSolution_of_zeroSum_isNashEquilibrium`).
   - Direct + indirect hypergradient decomposition (`hypergradientForm`,
     `hasFDerivAt_bestResponseLoss`, `hasFDerivAt_bestResponseLoss_of_partials`) corresponding to
     Chapters 1 and 3, together with pure-response outer objectives (`IsPureResponseLoss`,
     `directOuterStep`, `IsPureResponseLoss.directOuterStep_eq_self`).
   - Hypernetwork best-response surrogates, global and joint hyper-training gradient steps, and
     tangent-hyperplane first-order jet exactness (`hypernetTrainObj`, `hypernetValObj`,
     `hypernetGlobalParamStep`, `hypernetValStep`, `hypernetJointStep`, `affineHypernet`,
     `hasFDerivAt_hypernetValObj_eq_bestResponseLoss_of_firstOrderJet`,
     `hasFDerivAt_affineHypernet_valObj`) corresponding to Chapter 2, instantiated on
     $\exp(\lambda)$-regularized ridge regression (`ridge_bilevel_intended_domain_witness`).

2. **`Papers/arxiv-2407.01526/ImplicitHypergradient.lean` (Chapter 3 & Appendix A)**
   - Cauchy Implicit Function Theorem on Banach spaces and implicit best-response Jacobians
     (`stationary_branch_jacobian`, `implicit_function_theorem_complete`,
     `ift_best_response_jacobian`) corresponding to Chapter 3 and Appendix A Lemma 1.
   - Neumann series inverse-Hessian partial sums, exactness of the matrix-free
     `approxInverseHVP` recurrence, invertibility under $\|I - \alpha H\| < 1$, and geometric
     operator-norm truncation bounds (`neumannPartialSum`, `approxInverseHVP`,
     `approxInverseHVP_eq_comp_neumannPartialSum`, `neumannHypergradient`, `neumannHessianEquiv`,
     `norm_inv_sub_neumannPartialSum_le`, `neumannPartialSum_tendsto_inv`) corresponding to
     Chapter 3.
   - Exact Fréchet differentiation of unrolled and truncated-unrolled SGD via ordered operator
     products (`unrollSGD`, `truncatedUnrollSGD`, `orderedOpProd`, `hasFDerivAt_unrollSGD`,
     `hasFDerivAt_truncatedUnrollSGD`) and the `[Neumann-SGD]` theorem (`neumann_sgd_fderiv_at_stationary`,
     `neumann_sgd_tendsto_ift_of_equiv`, `neumann_sgd_tendsto_ift`) corresponding to Appendix A
     Lemma 2 and the unrolled-to-IFT theorem in Chapter 3, verified on a non-scalar 2D anisotropic
     Hessian (`anisotropic_ift_neumann_sgd_witness`).

3. **`Papers/arxiv-2407.01526/ComplexMomentumDynamics.lean` (Chapter 4 & Appendix B: Dynamics)**
   - Simultaneous and alternating complex momentum (`simComplexMomStep`, `simComplexMomIter`,
     `altComplexMomStep`, `altComplexMomIter`), Polyak heavy-ball recovery for real $(\alpha, \beta)$
     (`simComplexMomIter_snd_eq_heavyBallIter`), AggMo (`aggMoStep`), recurrently linked momentum
     with exact two-buffer isomorphism (`recurrentMomStep`,
     `recurrentMomIter_two_buffer_eq_simComplexMomIter`), extragradient (`extragradientStep`), and
     optimistic gradient (`optimisticGradStep`).
   - Closed-form polar frequency oscillation formulas (`simComplexMomIter_buffer_closed_form`,
     `simComplexMomIter_buffer_re_polar`, `simComplexMomIter_buffer_im_polar`) and Cartesian
     real-valued equivalences (`complex_momentum_cartesian_buffer` for Lemma 1,
     `complex_momentum_cartesian_parameters` for Lemma 2, and
     `simExpandedIter_eq_simComplexMomIter` for the simultaneous expanded algorithm).
   - $3d$-dimensional real augmented fixed-point operator `augFixedPointOp`, block Jacobian
     `augDynamicsMatrix` (`hasFDerivAt_augFixedPointOp`), global linear convergence on quadratic
     games (`complex_momentum_quadratic_global_linear_convergence`), and local linear convergence at
     rate $\rho(\nabla F_{\alpha,\beta}(\omega^*)) + \varepsilon$ on nonlinear differentiable games
     (`complex_momentum_local_linear_convergence`, `simComplexMomIter_local_linear_convergence`).

4. **`Papers/arxiv-2407.01526/ComplexMomentumSpectrum.lean` (Chapter 4 & Appendix B: Spectrum)**
   - $3 \times 3$ eigenspace block `augEigenBlock`, determinant cubic `augEigenDetPoly`, and the
     complete symbolic polynomial specialization hierarchy (`augEigenDetPoly_eq_R_poly` through
     `augEigenDetPoly_imag_propLr_pureImagBeta`) corresponding to Appendix B.
   - Unitary Schur $3d \times 3d$ spectrum factorization (`hasEigenvalue_augDynamicsMatrix_iff`,
     `realMatrixSpectralRadius_augDynamicsMatrix_lt_iff`).
   - Bilinear zero-sum game Hessian `bilinearGameHessian`, equivalence of stationary points with
     global saddle points (`bilinearGameHessian_ker_iff_isSaddlePointOn`), purely imaginary
     eigenvalue theorem (`eigenvalue_bilinearGameHessian_re_eq_zero`), and Gidel-type real-momentum
     non-contractivity $\rho(J(\alpha, \beta)) \ge 1$ for all $\alpha, \beta \in \mathbb{R}$
     whenever $M \ne 0$ (`real_momentum_bilinear_not_contractive`).

5. **`Papers/arxiv-2407.01526/ComplexMomentumBilinear.lean` (Chapter 4 & Appendix B: Bilinear
   Convergence)**
   - Analytic root-perturbation proof that for every skew-symmetric matrix with nonzero spectrum and
     every non-real momentum phase $\theta \in (-\pi, \pi]$ ($\sin \theta \ne 0$), suitable
     $\alpha > 0$ and $|\beta| \in (0, 1)$ achieve $\rho(J(\alpha, \beta)) < 1$
     (`exists_complex_momentum_contractive_of_skewSymmetric`).
   - Nonsingular bilinear zero-sum global linear convergence
     (`exists_complex_momentum_convergent_bilinear_nonsingular`, together with the almost-positive
     $\pi/16$ and almost-negative $\pi - \pi/16$ regimes `complex_momentum_almost_positive_pi_div_16`,
     `complex_momentum_almost_negative_pi_sub_pi_div_16`), rank-free convergence to global saddle
     points and Nash equilibria on general rectangular or singular bilinear games
     (`exists_complex_momentum_convergent_bilinear_general`), and the Dirac-GAN separation witness
     (`dirac_gan_complex_vs_real_witness`).

6. **`Papers/arxiv-2407.01526/LyapunovDiversity.lean` (Chapter 5 & Appendix C)**
   - Simultaneous game-SGD fixed-point operator `simGameSGDOp`, block game Hessian
     `twoPlayerGameHessian`, fixed-point Jacobian `sgdFixedPointJacobian`, Matching Pennies
     barycenter Nash equilibrium (`isNashEquilibrium_matchingPennies_barycenter`), and mixed
     cooperative/adversarial game objectives (`mixedGameLoss`, `mixedGameLoss_hessian_endpoints`
     for Appendix C).
   - $k$-step truncated Lyapunov exponents and Generalized Ridge Rider (GRR) Stiefel objectives
     (`lyapunovTerm`, `truncatedLyapunovExp`, `maxTruncatedLyapunovExp`, `avgGramJacobian`,
     `grrStartLossOne`, `grrStartLossSum`, `grrStartLossMin`).
   - Rayleigh and Ky Fan variational identities (`rayleigh_max_avgGramJacobian_eq_top_eigenvalue`,
     `kyFan_rayleigh_sum_avgGramJacobian`), exact $k = 1$ and constant-Jacobian log-eigenvalue
     identities (`maxTruncatedLyapunovExp_one_eq_log_top_eigenvalue`,
     `maxTruncatedLyapunovExp_const_eq_log_top_eigenvalue`), sharp Jensen inequalities for $k \ge 1$
     (`maxTruncatedLyapunovExp_le_log_top_eigenvalue`,
     `grrStartLossSum_ge_neg_mul_log_avg_top_eigenvalues`), asymptotic equality at nonsingular fixed
     points (`tendsto_maxTruncatedLyapunovExp_at_fixedPoint`), and the single-objective Ridge Rider
     most-negative Hessian eigenvector correspondence (`ridgeRider_sgd_eigenvector_correspondence`).
