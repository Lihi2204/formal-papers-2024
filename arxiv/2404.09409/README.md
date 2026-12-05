# Disorder Chaos in Short-Range, Diluted, and Lévy Spin Glasses

Lean 4 formalization of Wei-Kuo Chen, Heejune Kim, and Arnab Sen, *"Disorder Chaos in Short-Range, Diluted, and Lévy Spin Glasses"* (`arXiv:2404.09409`, 2024, rev. 2025-04-08).

All declarations live strictly inside `namespace Papers.arxiv_2404_09409` and are re-exported by [`Papers/arxiv-2404.09409.lean`](Papers/arxiv_2404_09409/).

## Formalization Notes

Reference: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, *"Disorder Chaos in Short-Range, Diluted, and Lévy Spin Glasses"*, `arXiv:2404.09409` (2024, rev. 2025-04-08), `output.tex`.

### 1. Proposition A.2 (Appendix A, `output.tex:1548–1551, 1620–1627`)

Proposition A.2 states that if each $\rho_p$ ($2 \le p \le \Delta$) is thrice differentiable with $\max(\|\rho_p'\|_\infty, \|\rho_p''\|_\infty, \|\rho_p'''\|_\infty) < \infty$, then under the continuous perturbation with $t \le |E|^{-5/2-\varepsilon}$ ($\varepsilon > 0$),
$$\mathbb{E}\langle R(\sigma,\tau)^2\rangle_t \ge c\,\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle$$
for a constant $c > 0$ independent of $\beta$. Two steps in the argument and statement require qualification:

1. **Dependence of third-order Gibbs correlation derivatives on $\beta$ (`output.tex:1621`)**:
   - *Source step*: The proof states that bounded derivatives of $\rho_p$ up to order $3$ imply $\sum_{a \in E} \mathbb{E}\|\nabla \partial_{x_a}^2 \phi_{ij}(J)\|^2 \le K |E|^2$ for a constant $K > 0$ independent of $\beta$.
   - *Discrepancy*: Differentiating $\phi_{ij}(J) = \langle \sigma_i \sigma_j \rangle_{\beta, H_J}$ brings down a factor of $\beta$ at each derivative, so third-order derivatives scale polynomially in $\beta$.
   - *Formalized counterexample*: `erratum_propA2_derivative_blowup` in [`AppendixLowerBounds.lean`](Papers/arxiv_2404_09409/AppendixLowerBounds.lean) exhibits $N = 2$, $E = \{\{0, 1\}\}$, and linear disorder $\rho_p(x) = x$ (which satisfies $\|\rho_p'\|_\infty = 1$ and $\|\rho_p''\|_\infty = \|\rho_p'''\|_\infty = 0$) and proves that for every $K \in \mathbb{R}$, there exists $\beta > 0$ such that
     $$\sum_{a, c \in E} \int (\partial_c \partial_a^2 \phi_{01})^2\, d\gamma^E > K |E|^2.$$

2. **Additive error vs. multiplicative overlap bound (`output.tex:1625`)**:
   - *Source step*: Averaging the discrete-to-continuous semigroup comparison over $1 \le i, j \le N$ is written as
     $$\frac{1}{N^2}\sum_{1 \le i, j \le N}\bigl(e^{-1}\mathbb{E}\langle \sigma_i\sigma_j\rangle^2 - o(1)\bigr) = c\,\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle.$$
   - *Discrepancy*: The semigroup comparison (Lemma A.4) gives an *additive* remainder $C(\beta M)^2 |E|^{-\varepsilon} + e^{-|E|^\varepsilon}$ rather than a relative error proportional to $\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle$. When $N$ is large compared to the vertex support of $E$, $\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle$ is $O(1/N)$ and falls strictly below the additive remainder even for arbitrary fixed $|E| \ge 5$ and every $\beta \ge 0$.
   - *Formalized counterexamples*:
     - `erratum_propA2_additive_error_exceeds_overlap_unit` in [`AppendixLowerBounds.lean`](Papers/arxiv_2404_09409/AppendixLowerBounds.lean): for $N \ge 4$, $E = \{\{0, 1\}\}$, any measurable $\rho$, and any $\beta \ge 0$, $e^{-1}\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle - e^{-|E|^\varepsilon} < 0$.
     - `erratum_propA2_additive_error_exceeds_overlap_large_edge` in [`AppendixLowerBounds.lean`](Papers/arxiv_2404_09409/AppendixLowerBounds.lean): for every $\varepsilon \in \mathbb{R}$, there exist $N$ and a five-edge hypergraph $E$ ($5 \le |E|$) such that for all measurable $\rho$ and all $\beta \ge 0$, $e^{-1}\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle - e^{-|E|^\varepsilon} < 0$.

- **Amended statements formalized in Lean**:
  - `abs_coordPartial3_gibbsExpect_le` and `gibbsThirdDerivBound` in [`AppendixLowerBoundsSemigroup.lean`](Papers/arxiv_2404_09409/AppendixLowerBoundsSemigroup.lean) prove explicit finite-$\beta$ bounds on the derivatives up to order $3$ of $\langle f(\sigma)\rangle_{\beta, H_J}$.
  - `contPerturbedOverlapSq_lower_bound_repaired_additive` in [`AppendixLowerBounds.lean`](Papers/arxiv_2404_09409/AppendixLowerBounds.lean) proves for $|E| \ge 5$, $\beta \ge 0$, $\varepsilon > 0$, and $0 \le t \le |E|^{-5/2 - \varepsilon}$ that
    $$\mathbb{E}\langle R(\sigma,\tau)^2\rangle_t \ge e^{-1}\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle - \bigl(4\,\mathrm{gibbsThirdDerivBound}(\beta M)^2 |E|^{-\varepsilon} + e^{-|E|^\varepsilon}\bigr).$$
  - `contPerturbedOverlapSq_lower_bound_repaired_mult` and `exists_threshold_contPerturbedOverlapSq_lower_bound_repaired_mult` in [`AppendixLowerBounds.lean`](Papers/arxiv_2404_09409/AppendixLowerBounds.lean) recover the multiplicative lower bound $(2e)^{-1}\mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle \le \mathbb{E}\langle R(\sigma,\tau)^2\rangle_t$ at fixed $\beta \ge 0$ under an explicit overlap floor $\eta \le \mathbb{E}\langle R(\sigma^1,\sigma^2)^2\rangle$ once $|E|$ exceeds the explicit threshold.

### 2. Proposition A.3 Proof Display Typo (Appendix A, `output.tex:1639–1652`)

Proposition A.3 itself (`output.tex:1553–1558`) is valid as stated and proved in full in [`AppendixGaussianLowerBound.lean`](Papers/arxiv_2404_09409/AppendixGaussianLowerBound.lean) (`contPerturbedOverlapSq_gaussian_ge`, `contPerturbedOverlapSq_gaussian_gt_half`, `propA3_contPerturbedOverlapSq_gaussian`).

In the intermediate displayed derivative lines of the proof (`output.tex:1639–1646, 1650–1651`), the coefficient $-2^{-1} e^{-t/2}$ multiplying $H_J(\sigma^1) - H_J(\sigma^2)$ and $H_J(\tau^1) - H_J(\tau^2)$ (computed on `output.tex:1635`) is misprinted as $-2^{-1} e^{-t}$, producing the integrand $e^{-t}(1 + (1 - e^{-t})^{-1/2})$ and antiderivative $1 - e^{-t} + 2\sqrt{1 - e^{-t}}$ in place of $e^{-t/2} + e^{-t}(1 - e^{-t})^{-1/2}$ and $2(1 - e^{-t/2}) + 2\sqrt{1 - e^{-t}}$. Using the exact coefficient $e^{-t/2} + e^{-t}(1 - e^{-t})^{-1/2}$ gives the bound
$$2^{3/4}\bigl(2(1 - e^{-t/2}) + 2\sqrt{1 - e^{-t}}\bigr) \le 2^{3/4}(\sqrt{2} + 2)\sqrt{t} < 6\sqrt{t},$$
which yields both stated inequalities of Proposition A.3 without modification.

## Source & Attribution

- **Title**: *Disorder Chaos in Short-Range, Diluted, and Lévy Spin Glasses*
- **Author(s)**: Wei-Kuo Chen, Heejune Kim, Arnab Sen
- **Copyright**: Copyright © 2024–2025 Wei-Kuo Chen, Heejune Kim, and Arnab Sen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09409v2 (`arXiv:2404.09409v2`); arXiv math.PR (2024, rev. 2025-04-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalized definition, lemma, proposition, theorem, and counterexample across all 15 modules is proved completely with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — including the background analytic pillars used in the paper (Chatterjee's improved Gaussian Poincaré inequality Eq. (6.3), Nelson's Gaussian hypercontractivity via `PaperLib.Probability.LogSobolev.Hypercontractivity`, Karamata–Potter regular variation via `PaperLib.Analysis.Asymptotics`, and Chen–Panchenko 2014 Theorem 4 on Gaussian Gibbs energy variance).

- **Formalized mathematical scope**:
  - **Short-range mixed even $p$-spin model** (Sections 1.1, 2.1–2.3, 3): finite hypergraph Berge metric balls and hypertrees, multivariate Fourier–Hermite semigroup identities for continuous Ornstein–Uhlenbeck and discrete Bernoulli resampling perturbations, spin-flip vanishing criteria and counterexamples, conditional-expectation vanishing, and short-range disorder chaos (general bound, polynomial growth, exponential growth, and retained-overlap variants) across all inverse temperatures $\beta \in [0, \infty]$, together with non-vacuity witnesses.
  - **Diluted mixed $p$-spin model** (Sections 1.2, 4): independent diluted random hypergraph measure, breadth-first exploration process $(R_t, I_t, S_t, E_t)$, first/second moment and expected ball-volume bounds, logarithmic-depth local hypertree probability bound, local hypertree correlation bound, vertex-permutation invariance, and diluted disorder chaos for $\lambda > 1$ across all $\beta \in [0, \infty]$, with joint non-vacuity witness.
  - **Lévy spin glass** (Sections 1.3, 5): symmetric heavy-tailed disorder laws ($1 < \alpha < 2$), Karamata–Potter asymptotic scaling $a_N = N^{1/\alpha}\ell(N)$, coupled free energy $F_N(t, \lambda)$ and convexity, symmetric Ornstein–Uhlenbeck Hölder log-convexity, Gaussian hypercontractive free-energy interpolation, Hadamard Rademacher gauge-invariance overlap moment bound, and Lévy disorder chaos for $0 \le \beta < \infty$, with explicit quantile-coupled witness.
  - **Appendix A lower bounds**: discrete perturbation lower bound ($t \le |E|^{-1}$), Chatterjee's improved Gaussian Poincaré inequality and discrete-to-continuous semigroup comparison, counterexamples and repaired finite-$\beta$ / dominant-overlap bounds for Proposition A.2 (see `## Formalization Notes`), Chen–Panchenko Gaussian Gibbs energy variance inequality, and Proposition A.3 for linear Gaussian disorder.
- **Unformalized prose / open problems**: Sections 1.4 (*Related Results and Applications*) and 1.5 (*Open Problems*) consist of literature survey prose and open conjectures rather than proved results in the paper.
- **Formalization notes**: Two assumptions needed for Proposition A.2 and a proof-display exponent typo in Proposition A.3 are recorded with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) / Labels | Key Declarations |
|:--- |:--- |:--- |
| [`HypergraphDefs.lean`](Papers/arxiv_2404_09409/HypergraphDefs.lean) | Sec. 2.1 (Hypergraphs) | `toHypergraph`, `ballSet`, `ball`, `ballSubhypergraph`, `edgeSupport`, `oddEdgeSupport`, `edgeInterior`, `edgeBoundary` |
| [`Defs.lean`](Papers/arxiv_2404_09409/Defs.lean) | Sec. 1.1 (Mixed Even p-Spin Model & Perturbations) | `HasPolyBallGrowth`, `HasExpBallGrowth`, `mixedSpinHamiltonian`, `mixedGibbsMeasure`, `twoSpinCorr`, `contPerturb`, `discPerturb`, `contPerturbedOverlapSq`, `discPerturbedOverlapSq`, `exists_nontrivial_mixedSpinGlass_witness` |
| [`HermiteSemigroup.lean`](Papers/arxiv_2404_09409/HermiteSemigroup.lean) | Sec. 2.2 (Lemma 2.1), Sec. 5 (Lemma 5.1) | `hermiteCoeff`, `tsum_hermiteCoeff_sq_eq_integral_sq`, `integral_mul_contPerturb_eq_tsum`, `integral_mul_discPerturb_eq_tsum`, `symmPerturb`, `hasLaw_pair_symmPerturb`, `sum_integral_symmPerturb_le_rpow` |
| [`VanishingCoeffs.lean`](Papers/arxiv_2404_09409/VanishingCoeffs.lean) | Sec. 2.3 (Lemma 2.2, Props. 2.4, 2.5, 2.7) | `spinFlipIndexCoeff`, `hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one`, `lowfrequency_vanish_of_even`, `hypertree_vanish_of_lt_min`, `sevenCounterexampleEdges`, `bridgeCounterexample_props`, `condExp_twoSpinCorr_eq_zero` |
| [`ShortRangeChaos.lean`](Papers/arxiv_2404_09409/ShortRangeChaos.lean) | Sec. 1.1 & Sec. 3 (Theorem 1.3, Remark 1.4(1)) | `contPerturbedOverlapSq_anti`, `discPerturbedOverlapSq_anti`, `contPerturbedOverlapSq_le_general`, `discPerturbedOverlapSq_le_general`, `contPerturbedOverlapSq_le_of_polyGrowth`, `discPerturbedOverlapSq_le_of_polyGrowth`, `contPerturbedOverlapSq_le_of_expGrowth`, `discPerturbedOverlapSq_le_of_expGrowth` |
| [`ExplorationProcess.lean`](Papers/arxiv_2404_09409/ExplorationProcess.lean) | Sec. 4.1 (Prop. 4.1, Lemmas 4.2–4.4) | `dilutedGraphMeasure`, `dilutedLambda`, `explR`, `explI`, `explS`, `explE`, `integral_cond_explStep`, `integral_card_explI_le`, `integral_card_ball_le`, `prob_not_isHypertree_ballSubhypergraph_le` |
| [`DilutedChaos.lean`](Papers/arxiv_2404_09409/DilutedChaos.lean) | Sec. 1.2 & Sec. 4 (Lemma 4.5, Theorem 1.5) | `dilutedContPerturbedOverlapSq`, `dilutedDiscPerturbedOverlapSq`, `lem_upperbound_hypertree_cont`, `lem_upperbound_hypertree_disc`, `dilutedContPerturbedOverlapSq_le`, `dilutedDiscPerturbedOverlapSq_le`, `exists_nontrivial_dilutedChaos_witness` |
| [`LevyFreeEnergy.lean`](Papers/arxiv_2404_09409/LevyFreeEnergy.lean) | Sec. 1.3 & Sec. 5 (Heavy-Tail Scaling, Lemma 5.1) | `HasHeavyTailLaw`, `levyScale`, `exists_slowlyVarying_levyScale`, `exists_potter_lower_bound_levyScale`, `levyCoupledFreeEnergy`, `levyInfCoupledFreeEnergy`, `levyContPerturbedOverlapSq_le_rpow` |
| [`LevyHypercontractive.lean`](Papers/arxiv_2404_09409/LevyHypercontractive.lean) | Sec. 5 (Lemma 5.2) | `levyCoupledFreeEnergy_sub_inf_le` |
| [`LevyChaos.lean`](Papers/arxiv_2404_09409/LevyChaos.lean) | Sec. 1.3 & Sec. 5 (Theorem 1.7) | `integral_exp_levyOverlapSq_le`, `chaosLevy`, `exists_nontrivial_levyChaos_witness` |
| [`AppendixLowerBoundsSemigroup.lean`](Papers/arxiv_2404_09409/AppendixLowerBoundsSemigroup.lean) | Appendix A (Prop. A.1, Lemmas A.4–A.5) | `discPerturbedOverlapSq_ge_exp_neg_one`, `improved_poincare_gaussianPi`, `discSemigroupSum_le_contSemigroupSum`, `abs_coordPartial3_gibbsExpect_le` |
| [`AppendixLowerBounds.lean`](Papers/arxiv_2404_09409/AppendixLowerBounds.lean) | Appendix A (Prop. A.2) | `erratum_propA2_derivative_blowup`, `erratum_propA2_additive_error_exceeds_overlap_unit`, `erratum_propA2_additive_error_exceeds_overlap_large_edge`, `contPerturbedOverlapSq_lower_bound_repaired_additive`, `contPerturbedOverlapSq_lower_bound_repaired_mult`, `exists_threshold_contPerturbedOverlapSq_lower_bound_repaired_mult` |
| [`AppendixGaussianEnergy.lean`](Papers/arxiv_2404_09409/AppendixGaussianEnergy.lean) | Appendix A (Chen–Panchenko 2014 Thm. 4) | `indep_gaussian_energy_var_le`, `chenPanchenko_gaussian_energy_var_le` |
| [`AppendixGaussianSymmVariance.lean`](Papers/arxiv_2404_09409/AppendixGaussianSymmVariance.lean) | Appendix A (Symmetric OU variance bound) | `symmPerturb_gaussian_energy_var_le` |
| [`AppendixGaussianLowerBound.lean`](Papers/arxiv_2404_09409/AppendixGaussianLowerBound.lean) | Appendix A (Prop. A.3) | `contPerturbedOverlapSq_gaussian_ge`, `contPerturbedOverlapSq_gaussian_gt_half`, `propA3_contPerturbedOverlapSq_gaussian`, `exists_nontrivial_propA3_witness` |
