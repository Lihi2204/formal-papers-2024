# Deep Learning Based Superposition Coded Modulation for Hierarchical Semantic Communications over Broadcast Channels

Lean 4 formalization of the mathematical framework, propositions, and derivations in *Deep Learning Based Superposition Coded Modulation for Hierarchical Semantic Communications over Broadcast Channels* (`arXiv:2401.01564v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Deep Learning Based Superposition Coded Modulation for Hierarchical Semantic Communications over Broadcast Channels*
- **Author(s)**: Yufei Bo, Shuo Shao, Meixia Tao
- **Copyright**: Copyright © 2024 Yufei Bo, Shuo Shao, Meixia Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01564 (`arXiv:2401.01564v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, propositions, and derivations in Sections II and III and Appendix A of `arXiv:2401.01564v2` (`scm_journal.tex`) under standard Lean axioms:

1. **Hierarchical Semantic Broadcast Channel & Superposition Modulation (Section II)**:
   - The hierarchical semantic Markov chain $\mathbf{S}_1 \to \mathbf{S}_2 \to \mathbf{X}$ (Eq. (1)) formalized via measure-theoretic conditional independence (`ProbabilityTheory.CondIndepFun`).
   - Superposition-coded constellation sequences $\mathbf{Y} = \sqrt{\alpha}\,\mathbf{Y}_1 + \sqrt{1-\alpha}\,\mathbf{Y}_2 \in \mathbb{C}^n$ (Eq. (4)) with power allocation factor $\alpha \in (0.5, 1)$, average transmit power conservation under orthogonal or zero-mean uncorrelated inner and outer sequences, the general $2P$ upper bound, and the degraded Gaussian broadcast SNR ordering $\mathrm{SNR}_1 < \mathrm{SNR}_2$ when $0 < \sigma_2 < \sigma_1$.
2. **Factorized Probabilistic Modulation & Three-Stage Training Objectives (Sections III-A & III-C)**:
   - Elementwise conditionally independent transition probability factorization $p(\mathbf{y} \mid \mathbf{u}) = \prod_{i=1}^n q_i(y_i)$ and its normalization over finite constellations.
   - Cross-entropy classification loss, mean-squared error image recovery distortion, and the three-stage training losses $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3$.
3. **Differential Entropy Upper Bound for the Successive Refinement Vector (Section III-B, Proposition 1 & Appendix A)**:
   - Complete four-step proof of Proposition 1 (differential entropy upper bound):
     $$h(\mathbf{R}) \le n \log\left(\frac{\pi e}{n}\,\mathbf{E}\big[\|\mathbf{R}\|_2^2\big]\right)$$
     combining multivariate Gaussian maximum-entropy optimality, Hadamard's diagonal determinant inequality for positive-semidefinite matrices, the AM–GM inequality on diagonal variances, and $\mathrm{Var}[R_i] \le \mathbf{E}[R_i^2]$, together with an exact equality witness on the two-dimensional standard Gaussian distribution ($n = 1$).
4. **LMMSE Decorrelator Optimality & Orthogonality Principle (Section III-B)**:
   - Closed-form LMMSE weight $\mathbf{W}^* = \mathrm{Cov}[\mathbf{U}_2, \mathbf{U}_1]\,\mathrm{Var}[\mathbf{U}_1]^{-1}$, bias $\mathbf{b}^* = \mathbf{E}[\mathbf{U}_2] - \mathbf{W}^*\mathbf{E}[\mathbf{U}_1]$, and optimal successive refinement vector $\mathbf{R}^* = \mathbf{U}_2 - \mathbf{W}^*\mathbf{U}_1 - \mathbf{b}^*$.
   - Proof of zero mean $\mathbf{E}[\mathbf{R}^*] = \mathbf{0}$, orthogonality / uncorrelatedness $\mathbf{E}[\mathbf{U}_1 (\mathbf{R}^*)^T] = \mathbf{0}$ and $\mathrm{Cov}[\mathbf{R}^*, \mathbf{U}_1] = \mathbf{0}$, Pythagorean MSE decomposition, global MSE optimality and uniqueness, strict reduction of expected squared norm $\mathbf{E}[\|\mathbf{R}^*\|_2^2] < \mathbf{E}[\|\mathbf{U}_2\|_2^2]$ under nonzero cross-covariance, and strict improvement of the Proposition 1 differential-entropy upper bound.

Section IV of `arXiv:2401.01564v2` reports empirical CIFAR-100 ResNet-101/SpinalNet deep-learning simulation benchmarks rather than mathematical theorems and is outside the scope of this formalization.

## Module Structure

| Source Section (`scm_journal.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II | `Papers/arxiv_2401_01564/Defs.lean` | `IsHierarchicalMarkovChain`, `superposeSignal`, `IsValidPAF`, `avgTransmitPower`, `channelSNR`, `IsDegradedGaussianBroadcast` |
| Section III-A | `Papers/arxiv_2401_01564/Defs.lean` | `factorizedTransitionProb`, `sum_factorizedTransitionProb_eq_one` |
| Section III-B (LMMSE Decorrelator) | `Papers/arxiv_2401_01564/Defs.lean`, `Papers/arxiv_2401_01564/LMMSEDecorrelator.lean` | `lmmseResidual`, `lmmseOptimalWeight`, `lmmseOptimalBias`, `optimalRefinement`, `crossSecondMomentMatrix_U1_optimalRefinement_eq_zero`, `integral_norm_sq_optimalRefinement_le`, `eq_lmmseOptimal_of_integral_norm_sq_eq`, `entropy_upperbound_optimalRefinement_lt_U2` |
| Section III-B, Proposition 1 & Appendix A | `Papers/arxiv_2401_01564/EntropyBound.lean` | `posSemidef_det_le_prod_diag`, `prod_diag_le_trace_div_pow`, `trace_covMatrix_map_le_integral_norm_sq`, `proposition_upperbound_entropy`, `proposition_upperbound_entropy_toReal`, `stdGaussian_fin2_diffEntropy_eq_upperbound` |
| Section III-C (Three-Stage Training Losses) | `Papers/arxiv_2401_01564/Defs.lean` | `crossEntropyLoss`, `mseLoss`, `stageOneLoss`, `stageTwoLoss`, `stageThreeLoss` |
| Root Export | `Papers/arxiv_2401_01564.lean` | Re-exports `Defs`, `EntropyBound`, and `LMMSEDecorrelator` |
