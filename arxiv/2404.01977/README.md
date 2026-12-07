# Least Squares Inference for Data with Network Dependency (`arXiv:2404.01977v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, central limit theorems, variance
estimation consistency, network autoregressive (NAR) correlation decay, linear-contrast inference,
three-column design--covariance alignment analysis, and permutation-calibrated truncation selection
from **Jing Lei, Kehui Chen, and Haeun Moon**, *"Least Squares Inference for Data with Network
Dependency"* (`arXiv:2404.01977v1`).

## Formalization Notes

The notes below record minor statement discrepancies in `arXiv:2404.01977v1` (`OLSnetwork.tex`),
together with machine-checked counterexamples and the amended statements proved in
`Papers/arxiv_2404_01977/`.

### 1. Assumption 2(c) (`\label{ass:decay}`, `OLSnetwork.tex` lines 280--289)

#### Source statement (`arXiv:2404.01977v1`, lines 281--288)

Assumption 2 fixes constants $\rho \in (0, 1)$ and $c > 0$ outside the
universal quantifier over test functions $h$ and constants $t$, and states in clause (c):

> For any $h : \mathbb{R} \mapsto \mathbb{R}$ uniformly bounded with uniformly bounded derivative,
> any constant $t$ and any index sets $U$,
> $|\mathrm{Cov}(\epsilon_i, h(t S_U))| \le c (1 + t |U|) \rho^{d(i, U)}$, where
> $S_U = \sum_{i \in U} \epsilon_i$.

In the proofs of Theorem 2.1(a) (Appendix A.1, lines 764--768) and Proposition 2.2 (Appendix A.3,
lines 915--919), the authors explicitly retain $\|h\|_\infty$ and $\|h'\|_\infty$ on the right-hand
side (`\|h'\|_\infty (n / \sigma) \theta_m` in Appendix A.1, and
`\|\epsilon_i - \tilde{\epsilon}_i\|_1 \|h\|_\infty + \|\tilde{\epsilon}\|_2 t \|S_A - \tilde{S}_A\|_2 \|h'\|_\infty`
in Appendix A.3) before absorbing constants via $\lesssim$. In addition, Appendix A.1 applies
clause (c) to the design-weighted Stein variables $\xi_j = z_j \epsilon_j$ (`OLSnetwork.tex` lines
697--703 and 764--768, where $|z_j| \le c^{3/2} \sqrt{p}$), rather than unweighted sums of
$\epsilon_j$.

#### Three formalization discrepancies in the literal inequality

1. **Omitted test-function scale factor $\|h\|_\infty + \|h'\|_\infty$**: Because $c$ is quantified
   before $h$, replacing $h$ by $M h$ ($M > 0$) scales $|\mathrm{Cov}(\epsilon_i, h(t S_U))|$ by
   $M$ while leaving the literal right-hand side $c (1 + t |U|) \rho^{d(i, U)}$ unchanged. Taking
   $U = \{i\}$, $t = 1$, and $h(x) = M \arctan(x)$ as $M \to \infty$ forces
   $\mathbb{E}[\epsilon_i \arctan(\epsilon_i)] = 0$, hence $\epsilon_i = 0$ almost surely for every
   centered integrable coordinate (incompatible with Assumption 1(c),
   $c^{-1} I \preceq n^{-1} X^{\mathsf{T}} \Sigma X$).
2. **Signed scalar $t \in \mathbb{R}$ without absolute value $|t|$**: Clause (c) quantifies over
   "any constant $t$". When $U \neq \emptyset$, $d(i, U) = 0$, and $t < -|U|^{-1}$, the factor
   $1 + t |U|$ is strictly negative, making $c (1 + t |U|) \rho^{d(i, U)} < 0$, whereas the
   left-hand side $|\mathrm{Cov}(\epsilon_i, h(t S_U))|$ is nonnegative even for $h \equiv 0$.
3. **Weighted partial sums in Appendix A.1**: In Appendix A.1 (lines 697--703, 764--768), the Stein
   sum is $S_{-i} = \sum_{j : d(i, j) > m} z_j \epsilon_j$ with deterministic design weights
   $z = \sqrt{n} X (X^{\mathsf{T}} \Sigma X)^{-1/2} \alpha$ bounded uniformly by
   $|z_j| \le c^{3/2} \sqrt{p}$.

#### Compiling counterexamples (`Assumptions.lean` & `AssumptionErrata.lean`)

- `Papers.arxiv_2404_01977.literalPaperDecay_imp_ae_eq_zero` (`Assumptions.lean`): proves that
  any centered integrable process satisfying the literal statement `IsLiteralPaperDecay` must
  satisfy $\epsilon_{n, i} = 0$ almost surely for every $n$ and $i$.
- `Papers.arxiv_2404_01977.radNoise_fails_isLiteralPaperDecay` (`AssumptionErrata.lean`): proves
  that standard i.i.d. Rademacher errors (`rademacherNoise` under `rademacherProdMeasure`, which
  satisfy Assumptions 1 and 3 on discrete or path networks) fail `IsLiteralPaperDecay` for every
  $\rho, c \in \mathbb{R}$ and every network distance $d$.
- `Papers.arxiv_2404_01977.radNoise_fails_isLiteralPaperDecay_nonneg_t`
  (`AssumptionErrata.lean`): proves that even if $t$ is restricted to $t \ge 0$, i.i.d. Rademacher
  errors still violate the literal bound without $\|h\|_\infty + \|h'\|_\infty$.
- `Papers.arxiv_2404_01977.rademacher_cov_pos_negative_t_fails` (`AssumptionErrata.lean`):
  exhibits a smooth bounded function $h$ on i.i.d. Rademacher errors for which
  $c (1 + t |U|) \rho^{d(i, U)} < |\mathrm{Cov}(\epsilon_i, h(t S_U))|$ whenever $t < -|U|^{-1}$
  and $d(i, U) = 0$.

#### Amended formulation and verification

- `Papers.arxiv_2404_01977.IsUnweightedExpCorrDecay` (`Assumptions.lean`) restores the explicit
  factor $(B_0 + B_1)(1 + |t| |U|)$ for unweighted sums $S_U = \sum_{j \in U} \epsilon_j$, and
  `Papers.arxiv_2404_01977.IsExpCorrDecay` (`Assumptions.lean`) states the weighted form
  $c (B_0 + B_1) (1 + |t| M |U|) \rho^{d(i, U)}$ for $|w_j| \le M$ used in Appendix A.1
  (`IsExpCorrDecay.to_isUnweightedExpCorrDecay` specializes $w \equiv 1, M = 1$).
- Proposition 2.2 (`Papers.arxiv_2404_01977.nar_satisfies_isExpCorrDecay` and
  `Papers.arxiv_2404_01977.nar_satisfies_isUnweightedExpCorrDecay` in
  `NetworkAutoregressive.lean`) proves that every network autoregressive model satisfying
  `\label{eq:cond_nar}` satisfies both `IsExpCorrDecay` and `IsUnweightedExpCorrDecay` with
  $\rho = \tau^{1/2}$, matching the calculation in Appendix A.3 (lines 913--919) and enabling the
  unconditional end-to-end NAR central limit theorems in `AdaptiveVariance.lean` and the connected
  path-graph witness in `ConnectedNarWitness.lean`.

## Source & Attribution

- **Title**: *Least Squares Inference for Data with Network Dependency*
- **Author(s)**: Jing Lei, Kehui Chen, Haeun Moon
- **Copyright**: Copyright © 2024 Jing Lei, Kehui Chen, Haeun Moon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01977 (`arXiv:2404.01977v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Sections 2 and 3 and Appendix A (Subsections A.1--A.3) of
  `arXiv:2404.01977v1`, including Standing Assumptions 1--3, the population and studentized empirical OLS central
  limit theorems (`\label{CLTmixing-reg}` parts (a) and (b)), the truncated sandwich variance
  estimator, the network autoregressive correlation-decay verification, linear-contrast asymptotic normality and variance consistency, the Section 3 three-column Gaussian/Hanson--Wright alignment analysis, and
  the adaptive permutation truncation-radius selector (`\label{mselection}`, scalar and multi-column
  operator-norm forms).
- **Empirical sections outside theorem scope**: Section 4 (`\label{sim}`, Monte Carlo Type I error
  experiments) and Section 5 (`\label{student}`, empirical 2018 Tanzanian public primary-school
  friendship-network grade regressions in Tables `\label{pval}` and `\label{other}`) contain
  numerical simulation studies and applied data analysis without mathematical theorem statements.
- **Statement repair (`## Formalization Notes`)**: In Assumption 2(c) (`\label{ass:decay}`, `OLSnetwork.tex`
  lines 286--287), the displayed inequality omits the test-function norm factor
  $\|h\|_\infty + \|h'\|_\infty$, writes $1 + t |U|$ instead of $1 + |t| |U|$ for arbitrary real
  $t$, and states unweighted partial sums $S_U = \sum_{j \in U} \epsilon_j$ whereas Appendix A.1
  applies the bound to bounded-design weighted sums $\sum_{j \in U} z_j \epsilon_j$. As documented
  with counterexamples in `## Formalization Notes`, `IsExpCorrDecay` incorporates these explicit factors, and
  Proposition 2.2 (`nar_satisfies_isExpCorrDecay` and `nar_satisfies_isUnweightedExpCorrDecay`)
  establishes both the weighted and unweighted amended bounds for NAR models.

## Section-to-Module Mapping

| Source section / label (`OLSnetwork.tex`, `arXiv:2404.01977v1`) | Lean module | Key declarations (`namespace Papers.arxiv_2404_01977`) |
|:--- |:--- |:--- |
| Section 2, network distances & Assumptions 1--3 | `Papers/arxiv_2404_01977/Assumptions.lean` | `graphEdist`, `IsNetworkDistance`, `neighborhoodBall`, `neighborhoodSize`, `setDist`, `pairSetDist`, `decayPow`, `covMatrix`, `IsBoundedDesignAndMoment`, `IsExpCorrDecay`, `IsUnweightedExpCorrDecay`, `IsLiteralPaperDecay`, `IsSubExpNeighborGrowth`, `gramMatrix_posDef_of_isBoundedDesignAndMoment`, `uniform_gram_lower_bound_of_assumptions`, `literalPaperDecay_imp_ae_eq_zero`, `exists_nonvacuous_assumptions_witness` |
| Appendix A.1, Stein's method & Cramér--Wold normal approximation | `Papers/arxiv_2404_01977/SteinNormalCLT.lean` | `c2_taylor_sub_identity`, `tendstoInDistribution_gaussianReal_of_stein`, `tendstoInDistribution_multivariateGaussian_of_unit_inner` |
| Appendix A.2, inverse matrix square-root continuity & Slutsky transfer | `Papers/arxiv_2404_01977/MatrixSquareRootSlutsky.lean` | `cfc_sqrt_smul_pos`, `inv_cfc_sqrt_smul_pos`, `loewnerInterval`, `uniformContinuousOn_inv_cfc_sqrt_loewnerInterval`, `tendstoInMeasure_inv_cfc_sqrt_sub_inv_cfc_sqrt`, `tendstoInDistribution_inv_cfc_sqrt_mul_of_loewner` |
| Section 2 & Appendix A.3, Proposition 2.2 | `Papers/arxiv_2404_01977/NetworkAutoregressive.lean` | `isUnit_det_one_sub_of_rowAbsSum_lt_one`, `one_sub_inv_eq_tsum_pow`, `nar_eq_one_sub_inv_mulVec`, `narTruncNoise`, `indepFun_narTruncNoise_of_two_mul_lt_graphEdist`, `eLpNorm_nar_sub_narTruncNoise_le`, `nar_satisfies_isExpCorrDecay`, `nar_satisfies_isExpCorrDecay_strictAdj`, `nar_satisfies_isUnweightedExpCorrDecay`, `exists_nonvacuous_nar_witness` |
| Section 2 & Appendix A.1, Theorem 2.1(a) (`\label{CLTmixing-reg}`(a)) | `Papers/arxiv_2404_01977/PopulationCLT.lean` | `truncWeightedQuadExpectation`, `sampleTruncWeightedQuad`, `abs_truncWeightedQuadExpectation_sub_le`, `integral_sq_sampleTruncWeightedQuad_sub_le`, `truncRadiusConst`, `truncRadius`, `popOlsPivot`, `tendstoInDistribution_inner_popOlsPivot`, `tendstoInDistribution_popOlsPivot`, `tendstoInDistribution_popOlsPivot_graph` |
| Appendix A.2, OLS estimation rate $\hat{\beta} - \beta = O_P(n^{-1/2})$ | `Papers/arxiv_2404_01977/OlsEstimationRate.lean` | `scaledCovGram_posDef`, `norm_olsEstimate_sub_le_of_popOlsPivot`, `tendsto_measureReal_exp_mul_norm_olsEstimate_sub_ge` |
| Section 2 & Appendix A.2, sandwich estimator | `Papers/arxiv_2404_01977/SandwichConsistency.lean` | `sandwichMatrix`, `sandwichMatrix_isSymm`, `tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub`, `tendsto_measureReal_not_posDef_sandwichMatrix` |
| Section 2 & Appendix A.2, Theorem 2.1(b) (`\label{CLTmixing-reg}`(b)) | `Papers/arxiv_2404_01977/EmpiricalCLT.lean` | `empOlsPivot`, `tendstoInDistribution_empOlsPivot_at_truncRadiusConst`, `tendstoInDistribution_empOlsPivot`, `tendstoInDistribution_empOlsPivot_graph` |
| Section 3, contrast variance & plug-in consistency | `Papers/arxiv_2404_01977/ContrastVariance.lean` | `contrastWeightVec`, `popContrastVar`, `popContrastVar_eq_quadForm`, `empContrastVar`, `empContrastVar_eq_sandwich`, `popContrastVar_pos_bounds`, `tendstoInMeasure_empContrastVar_sub_popContrastVar` |
| Section 3, studentized linear-contrast CLTs | `Papers/arxiv_2404_01977/ContrastInference.lean` | `popContrastPivot`, `empContrastPivot`, `tendstoInDistribution_popContrastPivot`, `tendstoInDistribution_empContrastPivot`, `tendstoInDistribution_contrast_gaussianReal` |
| Section 3, three-column design--covariance alignment & Hanson--Wright concentration | `Papers/arxiv_2404_01977/Section3Alignment.lean` | `section3_aligned_var_eq`, `section3_expected_gram_eq_one`, `section3_col1_scaled_var_eq_one_add_offDiag`, `section3_col2_integral_eq_trace_sq`, `section3_col2_scaled_measureReal_abs_sub_ge_le`, `section3_col3_integral_eq_trace`, `section3_col3_scaled_measureReal_abs_sub_one_ge_le` |
| Section 3, adaptive permutation selector & end-to-end NAR CLTs | `Papers/arxiv_2404_01977/AdaptiveVariance.lean` | `contrastVarInc`, `permContrastVar`, `permContrastVarInc`, `permTailFraction`, `adaptiveTruncOrder`, `adaptiveTruncOrder_spec`, `empMatrixContrastCov`, `empMatrixContrastCov_one_eq_sandwich`, `adaptiveMatrixTruncOrder`, `adaptiveMatrixTruncOrder_finOne_eq`, `nar_tendstoInDistribution_popOlsPivot`, `nar_tendstoInDistribution_empOlsPivot`, `nar_tendstoInDistribution_empContrastPivot` |
| Joint connected-graph NAR + OLS non-vacuity witness | `Papers/arxiv_2404_01977/ConnectedNarWitness.lean` | `exists_nonvacuous_nar_ols_pathGraph_witness` |
| Assumption 2(c) discrepancy counterexamples | `Papers/arxiv_2404_01977/AssumptionErrata.lean` | `rademacherProdMeasure`, `rademacherNoise`, `radNoise_fails_isLiteralPaperDecay`, `radNoise_fails_isLiteralPaperDecay_nonneg_t`, `rademacher_cov_pos_negative_t_fails` |
