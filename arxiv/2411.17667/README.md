# Rapid Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Curtis McDonald, Andrew R. Barron
- **Journal**: *Math. Stat. Learn.* (2026), DOI `10.4171/MSL/59`
- **Source**: `arXiv:2411.17667v4` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, compiled lines 1–1578)
- **Root module**: [`Papers.arxiv_2411_17667`](Papers/arxiv_2411_17667/)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all analytical and probabilistic definitions, lemmas, theorems,
corollaries, and remarks in Sections 2, 3, and 4 and Appendix Sections 7.1–7.5 of
`arXiv:2411.17667`:

- **Section 2** (Single-hidden-layer neural network model, $\ell_1$-ball priors, and Gibbs posterior)
- **Section 3** (**Theorem 1** on log-concave mixture decomposition of the neural network posterior)
- **Section 4.1** (Log-posterior gradient and Hessian formulas)
- **Section 4.2 & Appendix 7.1–7.2** (**Theorem 2** on unconstrained reverse conditional log-concavity,
  **Lemma 1** on the lower bound for $Z(w) = P(\xi \in B \mid w)$, **Lemma 2** on gradient and
  Hessian bounds for $\log Z(w)$, and **Theorem 3** on constrained reverse conditional log-concavity)
- **Section 4.3** (**Lemma 3** on the marginal score and Hessian covariance identity, and
  **Corollaries 1 & 2** reducing marginal log-concavity to a conditional variance bound)
- **Section 4.4 & Appendix 7.3** (**Lemma 4** on Hölder-conjugate cumulant variance bounds,
  **Appendix Lemma 7** on $\ell_1$-ball directional moments, **Lemma 5** on prior $2\ell$-th moments,
  **Lemma 6** on CGF growth, **Theorem 4** on marginal log-concavity, and **Remark 2** on input
  replication invariance)
- **Appendix 7.4** (Bobkov's bounded-support log-Sobolev inequality and Holley–Stroock perturbation
  LSI for $p(w \mid \xi)$, $p^*(w \mid \xi)$, and $p^*(\xi)$)
- **Appendix 7.5** (Alternative conditional variance comparison for $\mathrm{Var}_{p^*}[f(w) \mid \xi]$)

Sections 5 (*Discussion*) and 6 (*Conclusion and Future Work*) consist of literature review and
open research directions without formal theorems or proofs.

## Module Structure

| Module | Paper Section | Main Formalized Results |
| :--- | :--- | :--- |
| [`ModelOperators.lean`](Papers/arxiv_2411_17667/ModelOperators.lean) | Section 2 | Neuron block extraction, `weightEquivPiLp`, `dataLinearMap`, `neuralNetEval`, `residual`, `sqLoss` |
| [`ModelPriors.lean`](Papers/arxiv_2411_17667/ModelPriors.lean) | Sections 2, 3.1 | Product $\ell_1$-ball `(S^d_1)^K`, continuous uniform prior, and discrete lattice prior |
| [`ModelPosterior.lean`](Papers/arxiv_2411_17667/ModelPosterior.lean) | Sections 2, 3 | Gibbs posterior density/measure/mean, `residualBound`, `rhoBase`, `rhoChoice`, and `2K`-doubling |
| [`ModelDerivatives.lean`](Papers/arxiv_2411_17667/ModelDerivatives.lean) | Section 4.1 | `ContDiff ℝ 2` regularity and first/second Fréchet derivatives of `-β ℓ(w)` and `log p(w)` |
| [`GaussianTail.lean`](Papers/arxiv_2411_17667/GaussianTail.lean) | Section 4.2 / App. 7.1 | Standard normal upper quantile `z_δ`, Mills ratio bounds, and truncated second moments |
| [`CouplingUnconstrained.lean`](Papers/arxiv_2411_17667/CouplingUnconstrained.lean) | Section 4.2 | Unconstrained forward Gaussian coupling and **Theorem 2** (`isLogConcaveDensity_unconstrainedReverseDensity`) |
| [`CouplingNormalizer.lean`](Papers/arxiv_2411_17667/CouplingNormalizer.lean) | Section 4.2 / App. 7.1 | Constraint set `B`, `logCouplingNormConst`, **Lemma 1** (`one_sub_le_couplingNormConst`), mixture identity |
| [`NormalizerFirstDeriv.lean`](Papers/arxiv_2411_17667/NormalizerFirstDeriv.lean) | Section 4.2 / App. 7.1 | Directional variance `dirNoiseVar`, positivity of `Z(w)`, and first derivative of `log Z(w)` |
| [`NormalizerDerivatives.lean`](Papers/arxiv_2411_17667/NormalizerDerivatives.lean) | Section 4.2 / App. 7.1 | `ContDiff ℝ 2` smoothness and Hessian covariance formula for `log Z(w)` |
| [`NormalizerGradBounds.lean`](Papers/arxiv_2411_17667/NormalizerGradBounds.lean) | Section 4.2 / App. 7.1 | **Lemma 2** first-derivative bound (`abs_fderiv_logCouplingNormConst_le`) |
| [`NormalizerSecondDerivBounds.lean`](Papers/arxiv_2411_17667/NormalizerSecondDerivBounds.lean) | Section 4.2 / App. 7.1 | **Lemma 2** Hessian lower/upper bounds (`fderiv_fderiv_logCouplingNormConst_ge`, `_nonpos`) |
| [`ReverseConditional.lean`](Papers/arxiv_2411_17667/ReverseConditional.lean) | Section 4.2 / App. 7.2 | `revH1`, `revH2`, `revH`, `revHStar`, **Theorem 3** (`isLogConcaveDensity_constrainedReverseDensity`) |
| [`ReverseLogSobolev.lean`](Papers/arxiv_2411_17667/ReverseLogSobolev.lean) | Appendix 7.4 | Bobkov and Holley–Stroock LSIs for `p(w \| ξ)` and `p*(w \| ξ)`, and marginal density continuity |
| [`MarginalLSI.lean`](Papers/arxiv_2411_17667/MarginalLSI.lean) | Appendix 7.4 | Constrained marginal probability density normalization, ratio bounds (`eq. 1394`), and marginal LSI |
| [`MarginalHessianLine.lean`](Papers/arxiv_2411_17667/MarginalHessianLine.lean) | Section 4.3 | Marginal tilting potential, `marginalCGF`, and directional second derivative (`deriv2_log_constrainedMarginalDensity_line`) |
| [`MarginalScore.lean`](Papers/arxiv_2411_17667/MarginalScore.lean) | Section 4.3 | **Lemma 3** score and **Corollary 1** (`hasGradientAt_log_constrainedMarginalDensity`, `gradient_log_constrainedMarginalDensity`) |
| [`MarginalCovariance.lean`](Papers/arxiv_2411_17667/MarginalCovariance.lean) | Section 4.3 | **Lemma 3** Hessian and **Corollary 2** (`isLogConcaveDensity_constrainedMarginalDensity_of_variance_le`, strict log-concavity) |
| [`HolderVarianceMoments.lean`](Papers/arxiv_2411_17667/HolderVarianceMoments.lean) | Section 4.4 / App. 7.3 | **Lemma 4** (`variance_le_rpow_moment_mul_exp_revCGF`) and **Appendix Lemma 7** (`moment_inner_uniformUnitLpBall_le`) |
| [`HolderMomentBounds.lean`](Papers/arxiv_2411_17667/HolderMomentBounds.lean) | Section 4.4 / App. 7.3 | Factorial ratio bound (`factorial_ratio_rpow_le`) and **Lemma 5** (`prior_moment_dataLinearMap_le`) |
| [`CumulantOscillation.lean`](Papers/arxiv_2411_17667/CumulantOscillation.lean) | Section 4.4 / App. 7.3 | Constants `constA1`, `constA2`, Jensen bound `revCGF_one_nonneg`, and `revLogWeight_sub_le_general` |
| [`CumulantGrowth.lean`](Papers/arxiv_2411_17667/CumulantGrowth.lean) | Section 4.4 / App. 7.3, 7.5 | **Lemma 6** (`revCGF_diff_le`) and **Appendix 7.5** (`variance_constrainedReverseMeasure_le_div`) |
| [`MainTheorem.lean`](Papers/arxiv_2411_17667/MainTheorem.lean) | Sections 3.2, 4.4 | **Theorem 4** (`logConcaveMarginal_variance_le`, `isLogConcaveDensity_constrainedMarginalDensity`, strict log-concavity) and **Theorem 1** (`logConcaveCoupling_main`) |
| [`ReplicationAndWitnesses.lean`](Papers/arxiv_2411_17667/ReplicationAndWitnesses.lean) | Section 4.4 | **Remark 2** (`replicateInput`, `replicateWeights`, `replicateInput_l1Span_eq`, `replicate_dimension_bound`), `nonvacuity_witness`, and errata witnesses |

## Notes on Formalization

- See [Formalization Notes](#formalization-notes) for the discrepancy between Theorem 1's printed constant $A_3$
  (`eq. 303`, claimed at `line 713` to collect Theorem 4) and Theorem 4's derived constant $A_3$
  (`eq. 702`).
- Lemmas 4 and 6 (`eqs. 628, 666`) are stated with `2 ≤ ℓ` to guard the zero denominator in
  $\ell / (\ell - 1)$ at $\ell = 1$ (matching `line 721`'s $\ell > 1$); Theorems 1 and 4 hold
  unconditionally without requiring $1 < \ell^*$ by selecting $\ell = \lceil \ell^* \rceil$ when
  $1 < \ell^*$ and $\ell = 2$ when $\ell^* \le 1$.

## Source & Attribution

- **Title**: *Rapid Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling*
- **Author(s)**: Curtis McDonald, Andrew R. Barron
- **Copyright**: Copyright © 2026 Curtis McDonald, Andrew R. Barron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17667 (`arXiv:2411.17667`); DOI: https://doi.org/10.4171/MSL/59; Math. Stat. Learn. (2026), published online first
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Curtis McDonald and Andrew R. Barron, *Rapid Bayesian Computation and Estimation for
Neural Networks via Log-Concave Coupling*, *Math. Stat. Learn.* (2026), DOI `10.4171/MSL/59`,
`arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, compiled lines 1–1578).

### 1. Constant $A_3$ in Theorem 1 (`eq. 303`) vs Theorem 4 (`eq. 702`)

- **Source location**: Section 3.2, Theorem 1 (`eq. 303`), Section 4.4,
  Theorem 4 (`eq. 702` and `line 713`), and Lemma 6 (`eq. 662`).
- **Discrepancy**: In Theorem 1 (`eq. 303`), the dimensional threshold constant is stated as
  $$A_3 = 8 \sqrt{e} \, a_2 (C_N V)^{3/2} \bigl[A_1 + A_2 (C_N V)^{1/2}\bigr] \quad \text{with } A_2 = 2\sqrt{a_2},$$
  and `line 713` asserts that Theorem 1 collects the combined conditions of Theorem 3 and
  Theorem 4. However, in Theorem 4 (`eq. 702`, derived via Lemma 6 `eqs. 661–662` and
  `eqs. 732–745`), the proof yields
  $$A_3 = 8 \sqrt{e} \, a_2 C_N V \left[A_1 C_N V + 2 A_2 \sqrt{1.4 \, C_N V} + \frac{1}{\beta N}\right] \quad \text{with } A_2 = 2\sqrt{2 a_2}.$$
  Compared to `eq. (702)`, the expression in `eq. (303)` swaps the $(C_N V)^{3/2}$ and $(C_N V)^2$
  powers, omits the factor $2\sqrt{1.4}$ in the second term, uses $2\sqrt{a_2}$ instead of
  $2\sqrt{2 a_2}$ for $A_2$, and omits the $+1/(\beta N)$ term from $\ell^* + 1$, so Theorem 1's
  printed inequality `constA3Paper * (β N)^2 ≤ K d` does not imply Theorem 4's derived condition
  `constA3 * (β N)^2 ≤ K d`.
- **Lean witness**: `Papers.arxiv_2411_17667.errata_constA3Paper_witness` in
  [`ReplicationAndWitnesses.lean`](Papers/arxiv_2411_17667/ReplicationAndWitnesses.lean) constructs a complete neural
  network instance with $(N, K, d, a_0, a_1, a_2, V, \beta, \delta) = (1, 2, 1000000, 1, 1, 1, 1, 100, 1/20)$,
  $y = 0$, $c_k = 1/2$, $\psi = \tanh$, and $x_0 = e_0$, proving every standing hypothesis of
  Theorem 1 holds and `constA3Paper 1 1 1 1 * (100 * 1)^2 ≤ 2 * 1000000` (`eq. 303`), while
  `2 * 1000000 < constA3 1 1 1 1 100 1 * (100 * 1)^2` (`eq. 702`) — disproving the claim at
  `line 713` that Theorem 1's stated condition (`eq. 303`) captures Theorem 4's condition
  (`eq. 702`).
- **Resolution**: Both Theorem 4 (`logConcaveMarginal_variance_le`,
  `isLogConcaveDensity_constrainedMarginalDensity`, `strictConcaveOn_log_constrainedMarginalDensity`)
  and Theorem 1 (`logConcaveCoupling_main`) are formalized using `constA3` (`eq. 702`).

### 2. Hölder exponent guard in Lemmas 4 and 6 (`eqs. 628, 666`)

- **Source location**: Section 4.4, Lemma 4 (`eq. 628`), Lemma 6 (`eq. 666`), and Theorem 4 (`line 721`).
- **Clarification**: Lemmas 4 and 6 are stated in the source with $\ell \ge 1$ while forming the
  Hölder-conjugate exponent $\ell / (\ell - 1)$, which has a zero denominator at $\ell = 1$ (the
  proof of Theorem 4 at `line 721` notes $\ell > 1$).
- **Resolution**: `variance_le_rpow_moment_mul_exp_revCGF` and `revCGF_diff_le` /
  `revCGF_diff_le_of_rhoDelta` require `2 ≤ ℓ` (matching $\ell > 1$ for integer $\ell$). Both
  Theorem 4 (`logConcaveMarginal_variance_le_ratio`, `logConcaveMarginal_variance_le`) and
  Theorem 1 (`logConcaveCoupling_main`) hold unconditionally for all $\ell^* \ge 0$ by selecting
  $\ell = \lceil \ell^* \rceil$ when $1 < \ell^*$ and $\ell = 2$ when $\ell^* \le 1$.
