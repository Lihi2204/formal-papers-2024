# Stability via Resampling: Statistical Problems Beyond the Real Line (`arXiv:2405.09511`)

## Formalization Notes

1. **Tail constant in quoted vector Hoeffding inequality (Theorem 8, `src/body.tex`, lines 257–265)**
   - **Note**: Theorem 8 cites Hayes (2005, Theorem 1.1) and states that if $\hat{w}_1, \dots, \hat{w}_B \in \mathcal{H}$ are independent random variables in a Hilbert space $\mathcal{H}$ satisfying $\|\hat{w}_b - \mathbb{E}[\hat{w}_b]\|_{\mathcal{H}} \le C$ almost surely, then for every $\delta > 0$,
     $$\mathbb{P}\left\{\left\|\frac{1}{B}\sum_{b=1}^B (\hat{w}_b - \mathbb{E}[\hat{w}_b])\right\|_{\mathcal{H}} \le C\sqrt{\frac{1}{2B}\log\left(\frac{2e^2}{\delta}\right)}\right\} \ge 1 - \delta.$$
     In Hayes (2005, Theorem 1.1), the exponent for unit-bounded increments $\|Y_b\| \le 1$ is $\exp(-a^2 / (2B))$, which gives radius $C\sqrt{\frac{2}{B}\log(\frac{2e^2}{\delta})}$ rather than $C\sqrt{\frac{1}{2B}\log(\frac{2e^2}{\delta})}$ (differing by a factor of $4$ inside the square root). The second-moment bound $\mathbb{E}[\|\frac{1}{B}\sum_{b=1}^B (\hat{w}_b - \mathbb{E}[\hat{w}_b])\|_{\mathcal{H}}^2] \le \frac{C^2 e^2}{B}$ used in Corollary 9 holds as stated.
   - **Formal counterexample**: `Papers.arxiv_2405_09511.thm_hayes_counterexample` (`Papers/arxiv_2405_09511/HilbertStability.lean`) instantiates $B = 10$ i.i.d. symmetric Rademacher variables in $\mathcal{H} = \mathbb{R}$ ($C = 1$, $\delta = 1/100$) and proves that the quoted event has probability at most $1013/1024 < 99/100 = 1 - \delta$.
   - **Formalized statement**: `Papers.arxiv_2405_09511.thm_hayes_repaired` (`Papers/arxiv_2405_09511/HilbertStability.lean`) establishes the valid tail concentration bound with radius $C\sqrt{\frac{8}{B}\log\left(\frac{e^{1/4}}{\delta}\right)}$ for all $\delta \in (0, 1]$ under standard Lean axioms, and `Papers.arxiv_2405_09511.thm_hayes_second_moment` proves the second-moment bound $\frac{C^2 e^2}{B}$ as stated.

2. **Conditional exchangeable Bernstein MGF hypothesis (`BarberExchangeableBernsteinBound`)**
   - **Note**: The Banach-space stability results—Lemma 12 (`lem_Bernoulli_exch`), Theorem 10 (`thm_banach`), Corollary 14 (`cor_banach_tail`), and Corollary 15 (`cor_banach_finite_B`)—are proved under standard Lean axioms conditional on the explicit `Prop` hypothesis `BarberExchangeableBernsteinBound` (`Papers/arxiv_2405_09511/ExchangeableBernoulli.lean`). This hypothesis encodes the exchangeable Bernstein moment-generating-function inequality cited from the external preprint Barber (2024, `arXiv:2404.06457`, Theorem 10).

## Source & Attribution

- **Title**: *Stability via resampling: statistical problems beyond the real line*
- **Author(s)**: Jake A. Soloff, Rina Foygel Barber, Rebecca Willett
- **Copyright**: Copyright © 2024 Jake A. Soloff, Rina Foygel Barber, Rebecca Willett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09511v2 (`arXiv:2405.09511v2`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, assumptions, propositions, lemmas, theorems, corollaries, and examples from Sections 2–5 and Appendices A–B of `arXiv:2405.09511v2` (`arxiv.tex`):

- **Unconditional results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Metric-space randomized algorithms, mean-square stability, tail stability, equivalence (Proposition 3), resampling bags, bagging, derandomized bagging, and valid two-level resampling pairs (Assumption 1) (`Papers/arxiv_2405_09511/Defs.lean`).
  - Verification that both bootstrap (with replacement, for all `m : ℕ`) and subbagging (without replacement, for all `m < n + 2`) satisfy `IsValidResamplingPair` with exact inclusion probabilities $1 - (1 - 1/n)^m$ and $m/n$ (`Papers/arxiv_2405_09511/ResamplingSchemes.lean`).
  - Hilbert-space derandomized stability (Theorem 6), tail stability (Corollary 7), Hayes-type second-moment bound, repaired tail concentration bound and counterexample to the quoted `1 / (2 * B)` constant in Theorem 8, and finite-$B$ Hilbert-space bagging stability (Corollary 9) (`Papers/arxiv_2405_09511/HilbertStability.lean`).
  - Total-variation finite-dimensional linear approximation (Assumption 2) for the discrete probability simplex $\Delta_{K-1}$ and $L$-Lipschitz densities on $[0, 1]$ (`Papers/arxiv_2405_09511/BanachExamples.lean`).
  - Infinite-dimensional $\ell^1(\mathbb{N}) / \Delta_\infty$ total-variation counterexample (Proposition 13) showing failure of mean-square stability without finite-dimensional linear approximation (`Papers/arxiv_2405_09511/BanachCounterexampleAndCorollaries.lean`).
- **Conditional Banach-space results**:
  - The exchangeable Bernoulli supremum bound (Lemma 12), the Banach-space derandomized stability theorem (Theorem 10), the Banach tail-stability corollary (Corollary 14), and the finite-$B$ Banach-space stability corollary (Corollary 15) are proved under standard Lean axioms conditional on the explicit named `Prop` hypothesis `BarberExchangeableBernsteinBound`, which states the exchangeable Bernstein moment-generating-function inequality cited from the preprint Barber (2024, `arXiv:2404.06457`, Theorem 10).
- **Excluded empirical sections**:
  - Section 6 (empirical simulations and benchmark tables in Python/scikit-learn/cvxpy) contains no mathematical theorems and is not formalized.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_09511.lean` | Umbrella export | Re-exports all modules in `Papers.arxiv_2405_09511` |
| `Papers/arxiv_2405_09511/Defs.lean` | Sections 2–3 | `seedMeasure`, `RandomizedAlgorithm`, `leaveOneOut`, `HasMeanSquareStability`, `HasTailStability`, `HasMeanSquareStability.hasTailStability`, `HasTailStability.hasMeanSquareStability`, `Bag`, `derandomizedBaggedEstimate`, `baggedEstimate`, `inclusionProb`, `IsValidResamplingPair` |
| `Papers/arxiv_2405_09511/ResamplingSchemes.lean` | Section 3.1 | `bootstrapResampling`, `subbaggingResampling`, `inclusionProb_bootstrapResampling`, `inclusionProb_subbaggingResampling`, `isValidResamplingPair_bootstrap`, `isValidResamplingPair_subbagging` |
| `Papers/arxiv_2405_09511/HilbertStability.lean` | Section 4 & Appendix A | `setRadius`, `thm_hilbert`, `cor_eps_delta_stability`, `thm_hayes_second_moment`, `thm_hayes_repaired`, `thm_hayes_counterexample`, `cor_hilbert_finite_B` |
| `Papers/arxiv_2405_09511/ExchangeableBernoulli.lean` | Appendix B.1 (Lemma 12) | `etaParam`, `canonicalBinaryVec`, `BarberExchangeableBernsteinBound`, `lem_Bernoulli_exch` |
| `Papers/arxiv_2405_09511/BanachStability.lean` | Section 5.1 & Appendix B.1 | `HasFiniteLinearApprox`, `derandomizedBaggedAlgorithm`, `thm_banach` |
| `Papers/arxiv_2405_09511/BanachExamples.lean` | Section 5.2 | `TVVec`, `stdSimplexTV`, `stdSimplex_hasFiniteLinearApprox`, `TVL1`, `lipschitzDensitySet`, `lipschitzDensity_hasFiniteLinearApprox` |
| `Papers/arxiv_2405_09511/BanachCounterexampleAndCorollaries.lean` | Appendices B.2–B.3 (Proposition 13, Corollary 14) | `TVSeq`, `deltaInfTV`, `prop_banach_counterexample`, `cor_banach_tail` |
| `Papers/arxiv_2405_09511/BanachFiniteBagging.lean` | Appendix B.3 (Corollary 15) | `cor_banach_finite_B` |
