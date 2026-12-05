# Formalization of *Some remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture* (`arXiv:2404.03534v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2404.03534v1`) of Witold Bednorz and Piotr Godlewski, *Some remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture*, together with compiling counterexamples and repaired formalizations.

### 1. Omitted $n \le d$ Regime Hypothesis in Theorem 1 (Spencer's $\ell_2$ Discrepancy Bound, Section 1, `main.tex:130–136`)

- **Compiled source statement**: In Section 1 (`main.tex:130–136`), Theorem 1 (recalling Spencer's $\ell_2$ discrepancy bound) states that for any $v_1, \dots, v_n \in \mathbb{R}^d$ with $\lVert v_i \rVert_2 \le 1$, there exists a sequence of signs $(\varepsilon_i)_{i=1}^n \in \{-1, 1\}^n$ such that
  $$\left\lVert \sum_{i=1}^n \varepsilon_i v_i \right\rVert_2 \le C \sqrt{n}\sqrt{1 + \log\!\left(\frac{d}{n}\right)}$$
  for a universal constant $C$, without assuming $n \le d$.
- **Note**: When $n > d$, the quantity $1 + \log(d / n)$ is non-positive for $n \ge e\,d$; even restricting to the regime $0 < 1 + \log(d / n)$ (i.e. $n < e\,d$), taking $n = \lceil e\,d \rceil - 1$ with $v_1, \dots, v_d$ equal to the standard basis vectors $e_1, \dots, e_d \in \mathbb{R}^d$ and $v_{d+1} = \dots = v_n = 0$ gives $\left\lVert \sum_{i=1}^n \varepsilon_i v_i \right\rVert_2 = \sqrt{d}$ for every $\varepsilon \in \{-1, 1\}^n$, whereas $1 + \log(d / n) \le 1 / n$ and hence $\sqrt{n}\sqrt{1 + \log(d / n)} \le 1$. Thus no universal constant $C$ can bound $\sqrt{d}$ as $d \to \infty$.
- **Counterexample & repair (`Papers/arxiv_2404_03534/DiscrepancyBound.lean`)**:
  - `Papers.arxiv_2404_03534.not_exists_universal_const_spencer_l2_unrestricted` proves that no universal constant $C$ satisfies the inequality across all $1 \le d, n$ with $0 < 1 + \log(d / n)$.
  - `Papers.arxiv_2404_03534.exists_signVector_spencer_l2` proves the bound under the regime hypothesis $1 \le n \le d$.

### 2. Omitted Baseline MGF Factor in Lemma 1 (Section 4, `main.tex:349–354`)

- **Compiled source statement**: In Section 4 (`main.tex:349–354`), Lemma 1 states that for all $x \in [-1, 1]$ and $a, b \in \mathbb{R}$,
  $$\frac{1-x}{2}\exp(-(1+x)(a+b)) + \frac{1+x}{2}\exp((1-x)(a+b)) \le \exp\!\left(|a||b| + \frac{1}{2}|b|^2\right).$$
- **Note**: The right-hand side omits the multiplicative baseline factor $\mathrm{tiltedMgf}(x, a) = \frac{1-x}{2}\exp(-(1+x)a) + \frac{1+x}{2}\exp((1-x)a)$. Evaluating at $x = 0$, $a = 1$, $b = 0$ gives $\cosh 1 > 1$.
- **Counterexample & repair (`Papers/arxiv_2404_03534/LaplaceInequalities.lean`)**:
  - `Papers.arxiv_2404_03534.not_forall_tiltedMgf_add_le_unscaled` disproves the unscaled inequality at $x = 0, a = 1, b = 0$.
  - `Papers.arxiv_2404_03534.tiltedMgf_add_div_le` and `Papers.arxiv_2404_03534.tiltedMgf_add_le` prove the exact ratio bound $L \le \exp(|a||b| + \frac{1}{2}|b|^2)$ used in the authors' proof (`main.tex:356–395`) and backward Bellman induction (equations (7)–(8)).

### 3. Parameter Regime ($\kappa > 16$ and $C = o((\log d)^2)$) in Theorem 4 (Section 2, `main.tex:171–178`, and Section 9, `main.tex:1035–1049`)

- **Compiled source statement**: Theorem 4 (Section 2, `main.tex:171–178`) states the asymptotic smoothed discrepancy bound for $n = \kappa d \log d$, $\varepsilon = \sigma\sqrt{\log d}\,d^{-\kappa/32}$, and $\kappa, \sigma \ge 1$. In the concluding parameter specialization in Section 9 (`main.tex:1040–1049`), the text sets $C = (\log d)^2$ and $\delta = 32 d^{1/2 - \kappa / 32}$.
- **Note**: Consider the concrete $d \times n$ Komlós matrix $M = (\mathrm{Id}_d \mid 0)$ (`paddedIdentityMatrix d n`), whose first $d$ columns are the standard basis vectors and whose remaining $n - d$ columns are zero. Every sign vector $x \in \{\pm 1\}^n$ satisfies $\lVert M x \rVert_2^2 = d$, so the half-variance is $V = d / 2$:
  1. For $1 \le \kappa \le 16$ and $d \ge 2$, $\delta = 32 d^{1/2 - \kappa/32} \ge 32$ (and $\delta \to +\infty$ as $d \to \infty$ when $\kappa < 16$), violating the small-$\delta$ requirement in equation (26) (`main.tex:1001–1006`).
  2. For $0 < \kappa < 16$, the exponential argument $d^2 \varepsilon^2 C V / (\sigma^4 n^2)$ in `main.tex:1017` equals $\frac{C}{2\sigma^2 \kappa^2 \log d} d^{1 - \kappa/16}$, which diverges to $+\infty$ as $d \to \infty$.
  3. Even when $\kappa > 16$, taking $C = (\log d)^2$ makes the third comparison factor $(1 + 32 d C V / (\sigma^2 n^2))^{1/4}$ (`main.tex:997`) equal to the constant $(1 + 16 / (\sigma^2 \kappa^2))^{1/4} > 1$ rather than $1 + o(1)$.
- **Counterexamples & repair (`Papers/arxiv_2404_03534/SmoothedSetup.lean`, `Papers/arxiv_2404_03534/SmoothedAnalysis.lean`)**:
  - `Papers.arxiv_2404_03534.gswHalfVariance_paddedIdentityMatrix`, `section8_delta_ge_thirty_two_of_kappa_le_sixteen`, `tendsto_section8_delta_atTop_of_kappa_lt_sixteen`, `section8_exp_exponent_paddedIdentityMatrix`, `tendsto_section8_exp_exponent_atTop_of_kappa_lt_sixteen`, and `section8_third_factor_paddedIdentityMatrix_at_log_sq` formalize the exact evaluations and divergence results on `paddedIdentityMatrix d n`.
  - `Papers.arxiv_2404_03534.gswSmoothedMeasure`, `smoothed_discrepancy_exact`, `smoothed_discrepancy_ceil`, and `smoothed_discrepancy_ceil_paper` prove Theorem 4 at threshold $\varepsilon = c\sqrt{\log d}\, d^{-\kappa/32}$ ($c > \sigma\sqrt{\pi(\kappa + 1)/2}$, e.g. $c = 2\sigma\sqrt{\kappa + 1}$ as in `main.tex:865`) under $\kappa > 16$ with truncation threshold $C = \max(2, \log d) = o((\log d)^2)$.

## Source & Attribution

- **Title**: *Some remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture*
- **Author(s)**: Witold Bednorz, Piotr Godlewski
- **Copyright**: Copyright © 2024 Witold Bednorz, Piotr Godlewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03534 (`arXiv:2404.03534v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems in Witold Bednorz and Piotr Godlewski, *Some remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture* (`arXiv:2404.03534v1`), placed inside `namespace Papers.arxiv_2404_03534` and exported through [`Papers/arxiv_2404_03534.lean`](Papers/arxiv_2404_03534/).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Compiled-source discrepancies repaired during formalization (the omitted $n \le d$ regime in Theorem 1 / Spencer's $\ell_2$ bound, the omitted baseline MGF factor in Lemma 1, and the $\kappa > 16$, $C = o((\log d)^2)$ regime in Theorem 4) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2404_03534.lean`](Papers/arxiv_2404_03534/): umbrella module re-exporting all formalization modules below.
- [`Papers/arxiv_2404_03534/LaplaceInequalities.lean`](Papers/arxiv_2404_03534/LaplaceInequalities.lean): two-point centered Rademacher MGF (`tiltedMgf`), Lemma 1 counterexample and sharp ratio/product bounds (`tiltedMgf_add_div_le`, `tiltedMgf_add_le`), hyperbolic cosine variance inequalities (equation (13)), and the abstract random-variance sub-Gaussian discrepancy principle (`exists_norm_le_of_subgaussian_proxy`).
- [`Papers/arxiv_2404_03534/GSWAlgorithm.lean`](Papers/arxiv_2404_03534/GSWAlgorithm.lean): Komlós matrix predicate (`IsKomlosMatrix`), exact real-arithmetic Gram-Schmidt random walk (`gswState`, `gswOutput`, `gswPMF`, `gswMeasure`), strict active-set shrinkage, martingale and conditional endpoint laws (equations (9) and (12)), trajectory permutation (`gswPerm`), Gram-Schmidt orthonormal basis (`gswOrthoBasis`), phase coordinate decompositions (`gswPhaseCoords`, `gswActivePhaseCoords`), and adapted projection differences (`gswAdaptedCoeff`).
- [`Papers/arxiv_2404_03534/GaussianComparison.lean`](Papers/arxiv_2404_03534/GaussianComparison.lean): $d \times n$ Gaussian perturbation matrix measure (`gaussianMatrixMeasure`), shifted Gaussian hypercube slab lower and upper bounds (`gaussianMatrixMeasure_norm_le_ge`, `gaussianMatrixMeasure_norm_le_le`), sign-agreement overlap identities (equation (18)), two-dimensional Gaussian comparison inequalities (`gaussianMatrixMeasure_pair_norm_le`, `gaussianMatrixMeasure_pair_norm_le_of_two_mul_le`), and sub-Gaussian quadratic-linear Laplace integral bounds (`integral_exp_linear_add_sq_le_of_subgaussian_tail`, `integral_exp_sq_le_of_subgaussian_tail`).
- [`Papers/arxiv_2404_03534/DiscrepancyBound.lean`](Papers/arxiv_2404_03534/DiscrepancyBound.lean): directional random variance proxies (`gswActiveProxy`, `gswProxy`), rank and running-time bounds on nontrivial phases (`gswNontrivialSteps_le_finrank`, `gswNontrivialSteps_le_min`), single-phase conditional Laplace bound (`condExp_exp_pivot_phase_le_one`, Proposition 1), global GSW Laplace transform bound (`integral_exp_mul_inner_mulVec_gswOutput_sub_proxy_le`, Theorem 5), existential Komlós discrepancy theorem (`exists_signVector_mulVec_norm_le`, Theorem 3 / Theorem 6), Banaszczyk (Theorem 2) and Spencer (Theorem 1) bounds (`exists_signVector_banaszczyk`, `exists_signVector_spencer_l2`), sharpness counterexample, and non-degenerate witnesses.
- [`Papers/arxiv_2404_03534/SmoothedSetup.lean`](Papers/arxiv_2404_03534/SmoothedSetup.lean): augmented $(d + n) \times n$ Komlós matrix (`augmentedMatrix`), augmented GSW measure and half-variance $V$ (`augmentedGSWMeasure`, `gswHalfVariance`), good event $B$ (`gswGoodSet`), tilted sign distribution $Y$ (`gswTiltedMeasure`), first-moment slab bounds (equations (21) and (22)), second-moment overlap decomposition, and Section 9 parameter-specialization counterexamples on `paddedIdentityMatrix`.
- [`Papers/arxiv_2404_03534/SmoothedComparison.lean`](Papers/arxiv_2404_03534/SmoothedComparison.lean): augmented GSW sub-Gaussian and variance properties (equations (14)–(16), `gswHalfVariance_le_dim`), large-overlap (`|\langle X, Y \rangle| > n/2`) second-moment bounds (`large_overlap_double_sum_le_exp_neg_div_sixty_four`), small-overlap (`|\langle X, Y \rangle| \le n/2`) comparison bound (`integral_small_overlap_gswPairComparisonFactor_le`), and finite-$d$ Paley–Zygmund lower bound (`gaussianMatrixMeasure_pos_gswTiltedMeasure_ge`).
- [`Papers/arxiv_2404_03534/SmoothedAnalysis.lean`](Papers/arxiv_2404_03534/SmoothedAnalysis.lean): canonical tilted smoothed measure (`gswSmoothedMeasure`), asymptotic smoothed discrepancy theorems (`smoothed_discrepancy_exact`, `smoothed_discrepancy_ceil`, `smoothed_discrepancy_ceil_paper`, `smoothed_discrepancy_exists_signVector`, Theorem 4), and non-degenerate witnesses (`smoothedWitnessMatrix`).
