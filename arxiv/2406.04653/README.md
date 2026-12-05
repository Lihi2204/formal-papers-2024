# Variational Markov Chain Mixtures with Automatic Component Selection (`arXiv:2406.04653v2`)

## Formalization Notes

### 1. Sign of Dirichlet KL Divergence Brackets in Algorithm 1 Step 6 (`main.tex`, lines 413–419, `arXiv:2406.04653v2`)

In Algorithm 1 (Variational EM Algorithm, `main.tex`, lines 413–419, `arXiv:2406.04653v2`), the variational lower bound $\mathcal{L}$ is printed with $+$ signs in front of the three logarithmic Dirichlet brackets:
$$\mathcal{L}_{\mathrm{printed}} = \sum_{n=1}^N \log C_n + \log\biggl[\frac{B(\bm{1}_k/k)}{B(\hat{\bm{N}})} \prod_{i=1}^k \hat{\mu}_i^{\hat{N}(i)-1/k}\biggr] + \sum_{i=1}^k \log\biggl[\frac{B(\bm{1}_s)}{B(\hat{\bm{N}}_i)} \prod_{\alpha=1}^s \hat{\nu}_i(\alpha)^{\hat{N}_i(\alpha)-1}\biggr] + \sum_{i=1}^k \sum_{\alpha=1}^s \log\biggl[\frac{B(\bm{1}_s)}{B(\hat{\bm{N}}_{i,\alpha})} \prod_{\beta=1}^s \hat{P}_i(\alpha, \beta)^{\hat{N}_{i,\alpha}(\beta)-1}\biggr].$$
Each logarithmic bracket equals $+\mathrm{D}_{\mathrm{KL}}(\mathrm{Dir}(\hat{\bm{N}}) \Vert \mathrm{Dir}(\bm{\alpha}_0)) \ge 0$ (`Papers.arxiv_2406_04653.vemELBOPrinted_eq_emLogLikelihood_add_dirichletKLDiv`), so $\mathcal{L}_{\mathrm{printed}} = \sum_{n=1}^N \log C_n + \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta))$ adds rather than subtracts the parameter KL divergence and therefore violates the evidence lower bound $\mathcal{L} \le \log p(Y)$.

- **Counterexample (`Papers.arxiv_2406_04653.vemELBOPrinted_gt_log_bayesianMarginalLikelihood_counterexample`)**: For $k = 1$, $S = \mathrm{Fin}\,2$, $N = 1$, $T = 0$, $Y^0_0 = 0$, and $\gamma^0(0) = 1$ under the Bayesian generative model in Equation (2) (Section 3.3), the exact Bayesian marginal likelihood is $p(Y) = 1/2$ ($\log p(Y) = -\log 2$), whereas $\mathcal{L}_{\mathrm{printed}} = \log 2 - 1 > -\log 2 = \log p(Y)$.
- **Repair (`Papers.arxiv_2406_04653.vemELBO` and `Papers.arxiv_2406_04653.vemELBO_le_log_bayesianMarginalLikelihood`)**: Replacing the three $+$ signs before the logarithmic Dirichlet brackets with $-$ signs gives
  $$\mathcal{L} = \sum_{n=1}^N \log C_n - \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta)),$$
  which satisfies $\mathcal{L} = -\log 2 = \log p(Y)$ on the counterexample above and $\mathcal{L} \le \log p(Y)$ for every $k \ge 1$, nonempty finite state space $S$, trajectory dataset $Y$, and strictly positive Dirichlet concentration parameters (`Papers.arxiv_2406_04653.vemELBO_le_log_bayesianMarginalLikelihood`).

## Source & Attribution

- **Title**: *Variational Markov chain mixtures with automatic component selection*
- **Author(s)**: Christopher E. Miles, Robert J. Webber
- **Copyright**: Copyright © 2025 Christopher E. Miles, Robert J. Webber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04653 (`arXiv:2406.04653v2`); DOI: https://doi.org/10.1007/s11222-026-10842-8; *Statistics and Computing* (2026) 36:90
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, constructions, algorithms, intermediate lemmas, and main theoretical results of
`arXiv:2406.04653v2` inside `namespace Papers.arxiv_2406_04653`, proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `arXiv:2406.04653v2`, the spectral clustering procedure in Section 2.1 and the classical EM
algorithm in Section 3.1 are summarized in prose rather than written out as full pseudocode
listings; `Papers.arxiv_2406_04653.FiniteStateReduction` and
`Papers.arxiv_2406_04653.MarkovMixtureModel` formalize these constructions in full mathematical
detail beyond `v2`'s abbreviated exposition.

All mathematical statements are formulated on canonical shared carriers from `Mathlib`, `TauCeti`,
and `PaperLib`:
- Finite probability distributions `ProbabilityTheory.IsProbDist` and their equivalence with `PMF`
  (`PaperLib.Probability.ProbabilityMassFunction.Basic`).
- Row-stochastic transition matrices `ProbabilityTheory.IsStochasticMatrix`, stationary measures
  `ProbabilityTheory.IsStationaryMeasure`, and unichain Markov chains `Matrix.IsUnichain`
  (`PaperLib.Probability.MarkovProcess.IntertwiningDuality`,
  `PaperLib.Probability.MarkovChain.Unichain`).
- Generalized Voronoi cells `ProbabilityTheory.genVoronoiCellSet`, nearest-center assignment
  `ProbabilityTheory.genVoronoiAssign`, $k$-means energy `ProbabilityTheory.indexedGenCVTEnergy`,
  and empirical classification accuracy `ProbabilityTheory.classificationAccuracy`
  (`PaperLib.Statistics.Clustering.KMeans`,
  `PaperLib.Statistics.Clustering.GeneralizedVoronoi`).
- Bayes discriminant `ProbabilityTheory.bayesDiscriminant`, marginal density
  `ProbabilityTheory.bayesMarginalDensity`, posterior distribution
  `ProbabilityTheory.bayesPosterior`, and MAP classifier `ProbabilityTheory.mapClassify`
  (`PaperLib.Statistics.Bayesian.NaiveBayes`).
- Measure-theoretic Dirichlet distributions `TauCeti.Probability.dirichletMeasure`, multivariate
  Beta function `ProbabilityTheory.mvBeta`, Dirichlet Kullback–Leibler divergence
  `ProbabilityTheory.dirichletKLDiv`, and real digamma function `Real.digamma`
  (`TauCeti.Probability.Distributions.Dirichlet.Moments`,
  `TauCeti.Probability.Distributions.Dirichlet.MixedMoments`,
  `PaperLib.Probability.Distributions.DirichletDivergence`,
  `TauCeti.Analysis.SpecialFunctions.Gamma.Real`).
- Measure-theoretic Kullback–Leibler divergence `InformationTheory.klDiv`
  (`Mathlib.InformationTheory.KullbackLeibler.Basic`,
  `TauCeti.InformationTheory.KullbackLeibler.Finite`).

In Algorithm 1 Step 6 (Variational EM Algorithm, `main.tex`, lines 413–419),
the printed ELBO formula adds the three logarithmic Dirichlet brackets instead of subtracting them;
see [Formalization Notes](#formalization-notes) and `Papers.arxiv_2406_04653.VariationalELBO` for the
formal counterexample (`vemELBOPrinted_gt_log_bayesianMarginalLikelihood_counterexample`), the
sign-repaired ELBO (`vemELBO`), and the general variational lower bound theorem
(`vemELBO_le_log_bayesianMarginalLikelihood`).

The empirical simulation benchmarks and observational case-study plots in Section 5 (synthetic
sweeps, `Last.fm` listening histories, 2012 IAU ultrarunner championship data, and Gillespie SSA
trajectories for the MISA gene circuit) are numerical experiments; their mathematical evaluation
metrics (Equation (7)) and state-space specifications (Sections 5.3 and 5.4) are formalized in
`Papers.arxiv_2406_04653.VariationalEM`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Voronoi discretization, $k$-means, and spectral clustering details beyond `v2`'s abbreviated exposition) | `Papers.arxiv_2406_04653.FiniteStateReduction` | `distanceVoronoiCell`, `distanceVoronoiCell_eq_genVoronoiCellSet`, `iUnion_distanceVoronoiCell_eq_univ`, `discretizeTrajectory`, `discretizeTrajectory_mem_distanceVoronoiCell`, `kMeansObjective`, `kMeansObjective_eq_indexedGenCVTEnergy`, `gaussianKernel`, `kernelMatrix`, `kernelDegreeVec`, `kernelDegreeMatrix`, `normalizedKernelMatrix`, `degreeInvSqrtMatrix`, `spectralRescaledEigenvectors`, `kernelMatrix_mulVec_degreeInvSqrt_eq`, `spectralEmbedding`, `spectralEmbedding_eval_eq_row`, `spectralCluster`, `iUnion_spectralCluster_eq_univ` |
| Sections 2.2–2.4, Equation (1), Equation (5) | `Papers.arxiv_2406_04653.MarkovMixtureModel` | `trajectoryProb`, `sum_trajectoryProb_eq_one`, `isProbDist_trajectoryProb`, `sum_trajectoryProb_last_eq_vecMul_pow`, `mixtureJointProb`, `isProbDist_mixtureJointProb`, `sum_mixtureJointProb_traj`, `sum_trajectoryProb_init`, `sum_trajectoryProb_prefix`, `condProb_trajectoryProb_succ`, `mixtureMarginalProb`, `isProbDist_mixtureMarginalProb`, `posteriorLabelProb`, `isProbDist_posteriorLabelProb`, `markovMixtureFreeParamCount` |
| Section 3.1 (classical EM updates formalized beyond `v2`'s abbreviated exposition) | `Papers.arxiv_2406_04653.MarkovMixtureModel` | `initCount`, `sum_initCount_eq_one`, `transCount`, `sum_transCount_eq`, `trajectoryProb_eq_prod_initCount_transCount`, `emWeightUpdate`, `isProbDist_emWeightUpdate`, `emInitUpdate`, `isProbDist_emInitUpdate`, `emTransUpdate`, `isStochasticMatrix_emTransUpdate`, `emUnnormResponsibility`, `emResponsibilityNorm`, `emResponsibilityUpdate`, `isProbDist_emResponsibilityUpdate`, `emLogLikelihood` |
| Section 3.3, Equations (2)–(4), Algorithm 1 | `Papers.arxiv_2406_04653.VariationalEM` | `vemPriorComponentAlpha`, `vemPriorStateAlpha`, `vemComponentDirichlet`, `vemInitDirichlet`, `vemTransDirichlet`, `vemComponentDirichlet_eq_one_div_iff`, `sum_vemComponentDirichlet`, `sum_vemInitDirichlet`, `sum_vemTransDirichlet`, `dirichletMean`, `isProbDist_dirichletMean`, `dirichletVariance`, `dirichletVariance_eq_dirichletMean_mul_one_sub_div`, `dirichletVariance_le_one_div_four_mul`, `integral_eval_dirichletMeasure_eq_dirichletMean`, `variance_eval_dirichletMeasure_eq_dirichletVariance`, `integral_eval_dirichletMeasure_vemComponentDirichlet`, `variance_eval_dirichletMeasure_vemComponentDirichlet`, `digamma_eq_deriv_log_Gamma_of_pos`, `vemSubnormWeight`, `vemSubnormInit`, `vemSubnormTrans`, `log_vemSubnormWeight_eq_integral`, `log_vemSubnormInit_eq_integral`, `log_vemSubnormTrans_eq_integral`, `multivariateBeta`, `vemConverged`, `vemAssignLabel`, `le_vemAssignLabel` |
| Section 3.3, Equation (2), Algorithm 1 Step 6 (ELBO) | `Papers.arxiv_2406_04653.VariationalELBO` | `labelCount`, `labelInitCount`, `labelTransCount`, `bayesianCompleteDataProb`, `bayesianCompleteDataProb_eq_mvBeta_ratio`, `bayesianMarginalLikelihood`, `bayesianMarginalLikelihood_pos`, `vemELBOPrinted`, `vemELBO`, `vemELBOPrinted_eq_emLogLikelihood_add_dirichletKLDiv`, `vemELBO_eq_emLogLikelihood_sub_dirichletKLDiv`, `vemELBO_eq_emLogLikelihood_sub_klDiv`, `vemELBOPrinted_gt_log_bayesianMarginalLikelihood_counterexample`, `dirichlet_log_mvBeta_add_div_ge`, `vemELBO_le_log_bayesianMarginalLikelihood` |
| Section 1.1 (Theorem 1), Section 4, Equations (5)–(6) | `Papers.arxiv_2406_04653.MisclassificationBound` | `sum_mul_log_le_log_sum_mul`, `finiteKL`, `klDiv_toPMF_toMeasure_eq_ofReal_finiteKL_of_ac`, `klDiv_toPMF_toMeasure_eq_top_of_not_ac`, `expNegFiniteKL_eq_klDiv`, `trajectoryKL`, `generalMisclassificationProb`, `misclassificationProb`, `generalRandomizedMisclassificationProb`, `randomizedMisclassificationProb`, `map_misclassificationProb_le_randomized`, `half_sum_cond_err_le_generalRandomizedMisclassificationProb`, `half_sum_cond_err_le_misclassificationProb`, `pairwise_ratio_le_one_sub_bayesPosterior`, `exp_neg_finiteKL_div_le_cond_err`, `misclassification_error_lower_bound_general`, `misclassification_error_lower_bound`, `misclassification_error_lower_bound_general_of_pos`, `misclassification_error_lower_bound_of_pos`, `witness_misclassification_error_pos`, `witness_zero_entry_misclassification_error` |
| Section 4 (ergodic KL rate and trajectory doubling) | `Papers.arxiv_2406_04653.TrajectoryKLAsymptotics` | `stateAvgTransitionKL`, `stateAvgTransitionKL_eq_sum_sum`, `trajectoryKL_zero`, `trajectoryKL_succ`, `trajectoryKL_eq_add_sum`, `vecMul_pow_eq_of_isStationaryMeasure`, `trajectoryKL_of_isStationaryMeasure`, `trajectoryKL_of_isStationaryMeasure_same_init`, `trajectoryKL_two_mul_of_isStationaryMeasure_same_init`, `exp_neg_trajectoryKL_two_mul_of_isStationaryMeasure_same_init`, `tendsto_div_trajectoryKL_of_isStationaryMeasure`, `tendsto_div_trajectoryKL_of_tendsto_cesaro`, `tendsto_div_trajectoryKL_of_isUnichain`, `tendsto_div_trajectoryKL_of_existsUnique_stationary`, `witness_unichain_zero_entry_tendsto_div_trajectoryKL` |
| Section 5, Equation (7), Sections 5.3–5.4 | `Papers.arxiv_2406_04653.VariationalEM` | `empiricalAccuracy`, `empiricalAccuracy_eq_classificationAccuracy`, `empiricalAccuracy_eq_one_iff`, `ultrarunnerState`, `MISAState`, `misaProductionRate` |
