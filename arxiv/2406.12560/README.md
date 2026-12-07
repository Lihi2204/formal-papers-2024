# Towards Bayesian Data Selection (`arXiv:2406.12560v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julian Rodemann, *"Towards Bayesian Data Selection"* (`arXiv:2406.12560v2`).

## Formalization Notes

Reference: Julian Rodemann, *"Towards Bayesian Data Selection"*, `arXiv:2406.12560v2` (`sample.tex`).

None.

## Source & Attribution

- **Title**: *Towards Bayesian Data Selection*
- **Author(s)**: Julian Rodemann
- **Copyright**: Copyright © 2024 Julian Rodemann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12560 (`arXiv:2406.12560v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. The formalization covers the mathematical framework and proofs in `sample.tex`:

1. **Canonical Decision Problems & Self-Training (`Papers/arxiv_2406_12560/DecisionProblem.lean`)**:
   - **Definition 1**: `DecisionProblem Action State`, expected utility criterion `DecisionProblem.bayesCriterion` ($\Phi(a, \pi) = \mathbb{E}_\pi[u(a, \theta)]$), monotonicity, positive affine invariance (`DecisionProblem.isBayesOptimal_posAffine_iff`), and existence of Bayes-optimal actions on nonempty finite action spaces (`DecisionProblem.exists_isBayesOptimal`).
   - **Section 3 Unlabeled Action Space**: `unlabeledDatum`, `unlabeledPool`, `UnlabeledAction` ($\mathbb{A}_{\mathcal{U}}$), and one-point sample augmentation `augmentLabeled` ($\mathcal{D} \cup (z, \hat{y}(z))$).
   - **Algorithm 1**: greedy argmax selection `selectArgmaxIdx`, single-step transition `selfTrainingStep`, multi-step iteration `selfTrainingRun`, final fitted model `selfTrainingFittedModel`, greedy selection optimality (`selfTrainingStep_selected_maximizes`), and sample-pool conservation (`selfTrainingStep_lengths`, `selfTrainingRun_total_length`).

2. **Pseudo-Label Likelihood, Pseudo Posterior Predictive & Importance Sampling (`Papers/arxiv_2406_12560/PseudoPosteriorPredictive.lean`)**:
   - **Definition 2**: `pseudoLabelLikelihood` ($u((z, \mathcal{Y}), \theta) = p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \theta, M)$) and `pseudoLabelDecisionProblem`.
   - **Bayesian Predictive Densities & Posterior Updating**: `marginalDensity`, `bayesPosteriorMeasure`, probability measure normalization (`isProbabilityMeasure_bayesPosteriorMeasure`), posterior expectation identity (`integral_bayesPosteriorMeasure`), and bridge to `ProbabilityTheory.priorPredictive` (`priorPredictive_eq_withDensity_marginalDensity`).
   - **Theorem 1 & Appendix A**: prior-predictive evaluation (`pseudoLabelDecisionProblem_bayesCriterion_eq_marginalDensity`), posterior-predictive evaluation under $\pi(\theta) = p(\theta \mid \mathcal{D})$ (`pseudoLabelDecisionProblem_bayesCriterion_posterior`), conditional-likelihood posterior predictive ratio (`pseudoLabelDecisionProblem_bayesCriterion_cond_eq_posteriorPredictive`), conditionally independent observation factorization (`pseudoLabelDecisionProblem_bayesCriterion_iid_eq_posteriorPredictive`), and equivalence of posterior-predictive and prior-predictive Bayes-optimal selection (`isBayesOptimal_posteriorPredictive_iff_jointPriorPredictive`).
   - **Section 3 Extensions & Section 4 Importance Sampling**: Laplace Fisher-information score `laplaceBayesCriterion` ($\ell(\hat{\theta}) - \frac{1}{2}\log |\mathcal{I}(\hat{\theta})|$) and its exponential form (`exp_laplaceBayesCriterion`), optimistic vs. pessimistic superset criteria (`optimisticSupersetCriterion`, `pessimisticSupersetCriterion`, `pessimisticSupersetCriterion_le_optimisticSupersetCriterion`), normalized inclusion probabilities (`selectionInclusionProb`, `sum_selectionInclusionProb`), Horvitz–Thompson inverse probability weighting unbiasedness (`ipwEstimator`, `integral_ipwEstimator_eq_sum`), and a concrete two-state non-vacuity verification (`nonvacuous_binary_pseudoPosteriorPredictive`).

Empirical simulations and experiments on generalized linear models, generalized additive models, and Bayesian neural networks referenced in Section 3 are prose discussions of experimental results rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2406_12560.lean`: root export module importing the paper's formalization leaves.
- `Papers/arxiv_2406_12560/DecisionProblem.lean`: canonical decision problems, Bayes optimality, unlabeled candidate action spaces, dataset augmentation, and iterative self-training.
- `Papers/arxiv_2406_12560/PseudoPosteriorPredictive.lean`: pseudo-label likelihood utility, Bayesian posterior predictive theorems, Laplace and superset criteria, inclusion probabilities, and inverse probability weighting.
