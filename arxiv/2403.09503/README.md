# Shrinkage for Extreme Partial Least-Squares (`arXiv:2403.09503v1`)

## Formalization Notes

- **Title**: *Shrinkage for Extreme Partial Least-Squares*
- **Authors**: Julyan Arbel, Stéphane Girard, Hadrien Lorenzo
- **Formalized Version**: `arXiv:2403.09503v1` (https://arxiv.org/abs/2403.09503)

---

### 1. Spherical Normalizing Constant $c_p(0)$ at $\kappa = 0$ in Equation (3) and Lemma 1

- **Source location (`arXiv:2403.09503v1`)**: Subsection 2.3, Equation (3)
  (`content.tex` lines 180–183) and Appendix A, Lemma 1 (`content.tex` lines 708–746).
- **Description**: Equation (3) defines the normalizing constant of the von Mises–Fisher
  distribution $\mathrm{vMF}_{\mathrm{S}}(\mu, \kappa)$ on the unit sphere $S^{p-1} \subset \mathbb{R}^p$
  ($p \ge 2$) as
  $$c_p(\kappa) = \frac{\kappa^{p/2 - 1}}{(2\pi)^{p/2} I_{p/2 - 1}(\kappa)} \quad (\kappa > 0),$$
  and writes $c_p(0) = \frac{\Gamma(p/2)}{(2\pi)^{p/2}}$ for $\kappa = 0$. Since the modified
  Bessel series in Equation (4) (`content.tex` line 188) has leading term
  $I_{p/2 - 1}(\kappa) \sim \frac{1}{\Gamma(p/2)} (\kappa / 2)^{p/2 - 1}$ as $\kappa \to 0^+$,
  the factor $2^{-(p/2 - 1)}$ in $(\kappa / 2)^{p/2 - 1}$ cancels $2^{p/2 - 1}$ from
  $(2\pi)^{p/2} = 2 \cdot 2^{p/2 - 1} \pi^{p/2}$, yielding the right-hand limit and inverse unit
  sphere surface area
  $$\lim_{\kappa \to 0^+} c_p(\kappa) = \frac{\Gamma(p/2)}{2 \pi^{p/2}} = \frac{1}{|S^{p-1}|}.$$
  In the literal printed $\kappa = 0$ formula $c_p^{\mathrm{lit}}(0) = \frac{\Gamma(p/2)}{(2\pi)^{p/2}}$,
  the factor $2$ in the denominator is raised to the power $p/2$, so $c_p(0)$ and
  $c_p^{\mathrm{lit}}(0)$ differ by a factor of $2^{p/2 - 1}$, and the $\kappa = 0$ ball integral
  $\frac{1}{2\pi c_{p+2}(0)} = \frac{\pi^{p/2}}{\Gamma(p/2 + 1)}$ in Lemma 1 differs from
  $\frac{1}{2\pi c_{p+2}^{\mathrm{lit}}(0)}$ by a factor of $2^{p/2}$.
- **Formal counterexample**:
  - `Papers.arxiv_2403_09503.counterexample_vMFB_dist_zero_literal`
    (`Papers/arxiv_2403_09503/VonMisesFisherBall.lean`) proves that for every dimension $p \ge 2$,
    unit vector $\mu \in S^{p-1}$, and radius $r > 0$,
    $$\int_{\|x\|_2 \le r} \frac{1}{r^p} \exp\!\left(\frac{0 \cdot \langle \mu, x \rangle}{r}\right) \mathrm{d}x
      \ne \frac{1}{2\pi c_{p+2}^{\mathrm{lit}}(0)},$$
    with exact ratio $2^{p/2}$ established in
    `Papers.arxiv_2403_09503.inv_two_pi_mul_vmfSphereConstLiteral_zero_eq` and
    `Papers.arxiv_2403_09503.vmfSphereConst_zero_eq_rpow_mul_literal`.
- **Amended formalization**:
  - `Papers.arxiv_2403_09503.vmfSphereConst` defines $c_p(0) = \frac{\Gamma(p/2)}{2 \pi^{p/2}}$.
  - `Papers.arxiv_2403_09503.tendsto_vmfSphereConst_nhdsGT_zero` proves right-continuity
    $\lim_{\kappa \to 0^+} c_p(\kappa) = c_p(0)$ for all $p \ge 2$.
  - `Papers.arxiv_2403_09503.vmfSphereConst_zero_eq_inv_toSphere_univ` proves that $c_p(0)$
    coincides with the inverse surface area of $S^{p-1}$.
  - `Papers.arxiv_2403_09503.vMFB_dist` and
    `Papers.arxiv_2403_09503.integral_vmfBallDensity_eq_one` prove Lemma 1 and unit normalization
    of $f_{\mathrm{vMF}_{\mathrm{B}}}(\cdot \mid \mu, r, \kappa)$ for all $p \ge 2$,
    $\mu \in S^{p-1}$, $r > 0$, and $\kappa \ge 0$.

---

### 2. Mode of Convergence in Appendix A Lemma 2

- **Source location (`arXiv:2403.09503v1`)**: Appendix A, Lemma 2
  (`content.tex` lines 780–812).
- **Description**: Lemma 2 assumes convergence in distribution
  $$\sigma_n^{-1}\left(\frac{B_n}{c_n} - b\right) \stackrel{d}{\longrightarrow} A$$
  as $n \to \infty$ (where $\sigma_n > 0$, $c_n > 0$, $\sigma_n \to 0$, and $b \in S^{p-1}$), and
  writes the conclusion as convergence in probability
  $$\sigma_n^{-1}\left(\frac{B_n}{\|B_n\|_2} - b\right) \stackrel{\mathbb{P}}{\longrightarrow} P_b^\perp(A),$$
  stating in the first sentence of the proof (line 793) that
  $\epsilon_n := \sigma_n^{-1}(B_n / c_n - b) - A$ converges in distribution to a Dirac mass at
  $0$. Under convergence in distribution alone, the joint law of $(B_n, A)$ is not constrained,
  so $\sigma_n^{-1}(B_n / \|B_n\|_2 - b)$ converges to $P_b^\perp(A)$ in distribution; convergence
  in probability holds whenever either (a) the hypothesis is convergence in probability
  $\sigma_n^{-1}(B_n / c_n - b) \stackrel{\mathbb{P}}{\longrightarrow} A$ (as in the applications
  to Propositions 5 and 7), or (b) $P_b^\perp(A) = 0$ almost surely so that the limiting law is a
  deterministic Dirac mass at $0$ (as in the application to Proposition 2 at line 827, where
  $A = \xi \beta$ and $b = \beta$).
- **Formal counterexample**:
  - `Papers.arxiv_2403_09503.counterexample_lem_renormalised_sequence_in_prob`
    (`Papers/arxiv_2403_09503/RenormalizedAsymptotics.lean`) constructs on the uniform two-point
    probability space $(\mathrm{Bool}, P)$ with $p = 2$, $b = (1, 0)^\top \in S^1$, $c_n = 1$,
    $\sigma_n = (n + 1)^{-1} \to 0$, $A(\omega) = (0, \pm 1)^\top$, and
    $B_n(\omega) = b - \sigma_n A(\omega)$ a sequence satisfying
    $\sigma_n^{-1}(c_n^{-1} B_n - b) = -A \stackrel{d}{\longrightarrow} A$ for which
    $\sigma_n^{-1}(\|B_n\|_2^{-1} B_n - b)$ does not converge in probability to
    $P_b^\perp(A) = A$.
- **Amended formalization**:
  - `Papers.arxiv_2403_09503.lem_renormalised_sequence_in_prob` proves Lemma 2 with
    convergence in probability in both hypothesis and conclusion.
  - `Papers.arxiv_2403_09503.lem_renormalised_sequence_in_dist` proves Lemma 2 with
    convergence in distribution in both hypothesis and conclusion.
  - `Papers.arxiv_2403_09503.lem_renormalised_sequence_collinear` and
    `Papers.arxiv_2403_09503.lem_renormalised_sequence_scalar_smul` prove that under convergence
    in distribution $\sigma_n^{-1}(c_n^{-1} B_n - b) \stackrel{d}{\longrightarrow} A$ with
    $P_b^\perp(A) = 0$ almost surely (in particular $A = \xi b$), one has convergence in
    probability $\sigma_n^{-1}(\|B_n\|_2^{-1} B_n - b) \stackrel{\mathbb{P}}{\longrightarrow} 0$.

---

### 3. Positivity Condition $\lambda > 0$ for Null-Coordinate Recovery in Proposition 7

- **Source location (`arXiv:2403.09503v1`)**: Subsection 3.3, Proposition 7
  (`content.tex` lines 393–405 and 942–983).
- **Description**: Subsection 3.3 introduces the Laplace prior concentration parameter in the
  range $\lambda \ge 0$ (line 357), noting at line 385 that $\lambda = 0$ recovers the unshrunk
  EPLS estimator $\hat\beta_{\mathrm{ml}}(y_n)$. In Proposition 7, the first conclusion
  $$\sqrt{n\bar F(y_n)}\left(\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) - \beta_j\right)
    \stackrel{\mathbb{P}}{\longrightarrow} (\lambda / c)\left(\|\beta\|_1 \beta_j - \mathrm{sign}(\beta_j)\right)
    \quad (\beta_j \ne 0)$$
  holds for all $\lambda \ge 0$, whereas the second conclusion
  ($\mathbb{P}(\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) = 0) \to 1$ when $\beta_j = 0$) uses
  $\lambda > 0$ in the proof at line 951 so that $|K_n \hat\beta_{\mathrm{ml},j}(y_n)| \le \lambda$
  with probability tending to $1$ once $K_n \hat\beta_{\mathrm{ml},j}(y_n) \stackrel{\mathbb{P}}{\longrightarrow} 0$.
  At the boundary value $\lambda = 0$, $S_0(x) = x$ and $\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) = \hat\beta_{\mathrm{ml},j}(y_n)$
  can take small non-zero values of order $o(s_n^{-1})$ with probability $1$.
- **Formal counterexample**:
  - `Papers.arxiv_2403_09503.counterexample_prop_asymp_sparse_zero_lambda`
    (`Papers/arxiv_2403_09503/RenormalizedAsymptotics.lean`) shows that for $\lambda = 0$, $p = 2$,
    $\beta = (1, 0)^\top \in S^1$, $s_n = K_n = n + 1$, and
    $\hat\beta_{\mathrm{ml}}(y_n) = \|v_n\|_2^{-1} v_n$ with
    $v_n = (1, (n + 1)^{-2})^\top$, all hypotheses of Proposition 7 hold with $\beta_1 = 0$, yet
    $\mathbb{P}(\hat\beta_{\mathrm{map},1}^{\mathrm{s}}(y_n) = 0) = 0$ for every $n$.
- **Amended formalization**:
  - `Papers.arxiv_2403_09503.prop_asymp_sparse_vec` and
    `Papers.arxiv_2403_09503.prop_asymp_sparse_of_ne_zero` prove the non-zero coordinate
    asymptotic distribution for all $\lambda \ge 0$.
  - `Papers.arxiv_2403_09503.prop_asymp_sparse_of_eq_zero`,
    `Papers.arxiv_2403_09503.prop_asymp_sparse_sample`, and
    `Papers.arxiv_2403_09503.prop_asymp_sparse_of_assumptions` prove null-coordinate recovery
    $\mathbb{P}(\hat\beta_{\mathrm{map},j}^{\mathrm{s}}(y_n) = 0) \to 1$ under the explicit
    positivity hypothesis $0 < \lambda$.

## Source & Attribution

- **Title**: *Shrinkage for Extreme Partial Least-Squares*
- **Author(s)**: Julyan Arbel, Stéphane Girard, Hadrien Lorenzo
- **Copyright**: Copyright © 2024 Julyan Arbel, Stéphane Girard, Hadrien Lorenzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09503 (`arXiv:2403.09503v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

This directory formalizes the mathematical definitions, lemmas, propositions, proof arguments, and
analytical properties of the simulation and diagnostic models from `arXiv:2403.09503v1` in Lean 4
inside `namespace Papers.arxiv_2403_09503`. All theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

- **Section 2 (Extreme Partial Least Squares without shrinkage)**:
  - Subsection 2.1: single-index inverse regression model $(A_0)$ (`IsInverseRegressionModel`),
    Definition 1 (`empSurvival`, `empTailMoment`, `eplsWeight`, `eplsVec`, `eplsEstimator`), and
    unique maximization of $\beta \mapsto \langle \beta, \hat v(y_n) \rangle$ on $S^{p-1}$
    (`inner_le_inner_eplsEstimator`, `inner_eplsVec_eq_norm_iff`).
  - Subsection 2.2: extreme-value assumptions $(A_1)$–$(A_3)$ (`AssumptionA1`, `AssumptionA2`,
    `AssumptionA3`), regular variation of the survival function $\bar F$ of index $-1/\gamma_Y$
    (`AssumptionA1.isRegularlyVarying_survivalFun`), membership in the Fréchet maximum domain of
    attraction (`AssumptionA1.inMaxDomainOfAttraction_frechetMeasure`), finite first-order tail
    moment (`AssumptionA1.integrable_tailMoment_Y`), and Karamata tail-moment asymptotics for $Y$,
    $g(Y)$, $Y g(Y)$, $Y^2$, $g(Y)^2$, and $(Y g(Y))^2$.
  - Subsection 2.3 & Appendix A Lemma 1: modified Bessel series (`hasSum_besselI_eq_besselsum`),
    spherical von Mises–Fisher normalizing constant $c_p(\kappa)$ (`vmfSphereConst`) and density
    (`vmfSphereDensity`), Definition 2 ball von Mises–Fisher distribution (`vmfBallDensity`), and
    Appendix A Lemma 1 (`vMFB_dist`, `integral_vmfBallDensity_eq_one`).
  - Subsection 2.4 & Appendix A Lemma 2: Proposition 1 interpreting the EPLS estimator as a
    conditional and unconditional maximum likelihood estimator under $\mathrm{vMF}_{\mathrm{B}}$
    (`prop_MLE_cond`, `prop_MLE_joint`, `prop_MLE_unique`), Appendix A Lemma 2 on renormalized
    random vectors (`lem_renormalised_sequence_in_prob`, `lem_renormalised_sequence_in_dist`,
    `lem_renormalised_sequence_collinear`, `lem_renormalised_sequence_scalar_smul`), and
    Proposition 2 on EPLS consistency both via Appendix A Lemma 2 from the empirical tail
    cross-covariance CLT (`prop_recall_of_clt`) and unconditionally from $(A_0)$–$(A_3)$
    (`prop_recall`).
- **Section 3 (Shrinkage for Extreme Partial Least Squares)**:
  - Subsection 3.1: Proposition 3 on the SEPaLS posterior distribution (`prop_post`,
    `prop_post_tilted`) and existence of a posterior mode on $S^{p-1}$ for continuous priors
    (`exists_sepals_mode_of_continuousOn`).
  - Subsection 3.2: Proposition 4 on the conjugate $\mathrm{vMF}_{\mathrm{S}}$ posterior and closed-form
    MAP estimator (`prop_conj_density`, `prop_conj_measure`, `prop_conj_isMaxOn`,
    `prop_conj_unique`), its $\kappa_0 = 0$ and $\kappa_0 \to \infty$ limits
    (`conjMapVec_zero_conc`, `tendsto_conjMapVec_atTop`), and Proposition 5 on asymptotic
    consistency (`prop_asymp_conj`, `prop_asymp_conj_of_mu_eq_beta`, `prop_asymp_conj_sample`,
    `prop_asymp_conj_of_assumptions`).
  - Subsection 3.3: Laplace prior on the unit sphere (`laplaceSphereNormConst`,
    `laplaceSphereDensity`), Proposition 6 on the closed-form sparse MAP estimator via the
    soft-thresholding shrinkage operator $S_\lambda$ (`prop_sparse_bound`, `prop_sparse_isMaxOn`,
    `prop_sparse_unique`, `prop_sparse_zero_lambda`), and Proposition 7 on asymptotic consistency
    and null-coordinate sparsity recovery (`prop_asymp_sparse_vec`, `prop_asymp_sparse_of_ne_zero`,
    `prop_asymp_sparse_of_equal_nonzero`, `prop_asymp_sparse_of_eq_zero`,
    `prop_asymp_sparse_sample`, `prop_asymp_sparse_of_assumptions`).
- **Sections 4–5 (Simulation Design and Real-Data Diagnostics)**:
  - Analytical properties of the Section 4.1 Pareto-power simulation model (`simParetoDensity`,
    `assumptionA2_rpow_of_lt`, `simTrueBeta`, `simMismatchedBeta`,
    `inner_simMismatchedBeta_simTrueBeta_sq`), joint intended-domain non-vacuity of all assumptions
    and threshold rate conditions (`exists_sepals_pareto_design_nonvacuity`), the Clayton and
    rotated Clayton copulas and their Kendall's tau (`claytonCopula`, `rotatedClaytonCopula`,
    `claytonKendallTau`, `rotatedClaytonKendallTau`, `claytonKendallTau_simulation_values`), the
    replication similarity measure $R(y) \in [0, 1]$ (`similarityMeasure`,
    `similarityMeasure_mem_Icc`), the Hill estimator (`hillEstimator`, `hillEstimator_nonneg`), and
    conditional tail correlation functionals (`empTailCov`, `empTailVar`, `empTailStd`,
    `empTailCorr`). Numerical Monte Carlo tables and empirical plots on the FADN dataset are not
    formalized.

See `## Formalization Notes` for documented minor source discrepancies and their formal
counterexamples and repairs.

---

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2403.09503v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Intro (asymptotic notation $\stackrel{\mathbb{P}}{\sim}, o_{\mathbb{P}}, \mathcal{O}_{\mathbb{P}}$) | `Papers/arxiv_2403_09503/Defs.lean` | `EquivInProb`, `IsLittleOInProb`, `IsBigOInProb` |
| §2.1 Model $(A_0)$ & Definition 1 (Eqs. (1)–(2)) | `Papers/arxiv_2403_09503/Defs.lean` | `IsInverseRegressionModel`, `empSurvival`, `empTailMoment`, `eplsWeight`, `eplsVec`, `eplsEstimator`, `inner_le_inner_eplsEstimator`, `inner_eplsVec_eq_norm_iff` |
| §2.2 Extreme-value framework $(A_1)$–$(A_3)$ | `Papers/arxiv_2403_09503/ExtremeValueMoments.lean` | `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, `AssumptionA1.isRegularlyVarying_survivalFun`, `AssumptionA1.inMaxDomainOfAttraction_frechetMeasure`, `AssumptionA1.integrable_tailMoment_Y`, `isEquivalent_popSignalTailCov` |
| §2.3 Eqs. (3)–(4) (spherical $\mathrm{vMF}_{\mathrm{S}}$ normalizer & Bessel series) | `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `hasSum_besselI_eq_besselsum`, `vmfSphereConst`, `vmfSphereDensity`, `tendsto_vmfSphereConst_nhdsGT_zero`, `vmfSphereConst_zero_eq_inv_toSphere_univ` |
| §2.3 Definition 2 (ball $\mathrm{vMF}_{\mathrm{B}}$ distribution) | `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `vmfBallDensity` |
| §2.4 Proposition 1 | `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `eplsRadius`, `eplsConc`, `eplsCondLikelihood`, `eplsJointLikelihood`, `prop_MLE_cond`, `prop_MLE_joint`, `prop_MLE_unique` |
| §2.4 Proposition 2 | `Papers/arxiv_2403_09503/ExtremeValueConsistency.lean` | `prop_recall_of_clt`, `prop_recall`, `tendstoInMeasure_signalTailCov_div`, `tendstoInMeasure_noiseTailCov_div` |
| §3.1 Proposition 3 | `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `sepalsUnnormPosterior`, `sepalsPosteriorKernel`, `prop_post`, `prop_post_tilted`, `exists_sepals_mode_of_continuousOn` |
| §3.2 Proposition 4 | `Papers/arxiv_2403_09503/Defs.lean`, `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `sepalsScale`, `conjPostParam`, `conjPostConc`, `conjMapVec`, `conjMapEstimator`, `prop_conj_density`, `prop_conj_measure`, `prop_conj_isMaxOn`, `prop_conj_unique`, `conjMapVec_zero_conc`, `tendsto_conjMapVec_atTop` |
| §3.2 Proposition 5 | `Papers/arxiv_2403_09503/RenormalizedAsymptotics.lean`, `Papers/arxiv_2403_09503/ExtremeValueConsistency.lean` | `orthoProj`, `prop_asymp_conj`, `prop_asymp_conj_of_mu_eq_beta`, `prop_asymp_conj_sample`, `prop_asymp_conj_of_assumptions` |
| §3.3 Eqs. (5)–(6) (Laplace prior on $S^{p-1}$ & sparse posterior) | `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `laplaceSphereNormConst`, `laplaceSphereDensity` |
| §3.3 Proposition 6 | `Papers/arxiv_2403_09503/Defs.lean`, `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `shrinkageOp`, `sparseUnnormVec`, `sparseMapVec`, `sparseMapEstimator`, `prop_sparse_bound`, `prop_sparse_isMaxOn`, `prop_sparse_unique`, `prop_sparse_zero_lambda` |
| §3.3 Proposition 7 | `Papers/arxiv_2403_09503/RenormalizedAsymptotics.lean`, `Papers/arxiv_2403_09503/ExtremeValueConsistency.lean` | `prop_asymp_sparse_vec`, `prop_asymp_sparse_of_ne_zero`, `prop_asymp_sparse_of_equal_nonzero`, `prop_asymp_sparse_of_eq_zero`, `prop_asymp_sparse_sample`, `prop_asymp_sparse_of_assumptions`, `counterexample_prop_asymp_sparse_zero_lambda` |
| Appendix A Lemma 1 | `Papers/arxiv_2403_09503/VonMisesFisherBall.lean` | `vMFB_dist`, `integral_vmfBallDensity_eq_one`, `counterexample_vMFB_dist_zero_literal` |
| Appendix A Lemma 2 | `Papers/arxiv_2403_09503/RenormalizedAsymptotics.lean` | `hasFDerivAt_norm_inv_smul`, `tendstoInMeasure_smul_sub_of_hasFDerivAt`, `lem_renormalised_sequence_norm_sq_expansion`, `lem_renormalised_sequence_in_prob`, `lem_renormalised_sequence_in_dist`, `lem_renormalised_sequence_collinear`, `lem_renormalised_sequence_scalar_smul`, `counterexample_lem_renormalised_sequence_in_prob` |
| §§4–5 Experimental design, similarity measure, Hill estimator, tail correlation | `Papers/arxiv_2403_09503/Defs.lean`, `Papers/arxiv_2403_09503/ExtremeValueMoments.lean`, `Papers/arxiv_2403_09503/ExtremeValueConsistency.lean` | `claytonCopula`, `rotatedClaytonCopula`, `claytonKendallTau`, `rotatedClaytonKendallTau`, `similarityMeasure`, `similarityMeasure_mem_Icc`, `hillEstimator`, `empTailCorr`, `simParetoDensity`, `simTrueBeta`, `simMismatchedBeta`, `inner_simMismatchedBeta_simTrueBeta_sq`, `exists_sepals_pareto_design_nonvacuity` |
