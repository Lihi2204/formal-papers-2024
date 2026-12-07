# Auto-Calibration Tests for Discrete Finite Regression Functions (`arXiv:2408.05993v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression Functions* (`arXiv:2408.05993v1`).

## Formalization Notes

Mathematical discrepancies identified in `Manuscript.tex` (`arXiv:2408.05993v1`, Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression Functions*):

1. **Index shift in the discrete formula for the unscaled area between the curves `ABC°` (`Manuscript.tex`, Section 3, line 407)**
   - **Compiled source statement**:
     $$\mathrm{ABC}^\circ := \int_0^1 \mathbb{E}\!\left[(Y - \pi(\mathbf{X})) \mathbf{1}_{\{\pi(\mathbf{X}) \le F_{\pi(\mathbf{X})}^{-1}(\alpha)\}}\right] d\alpha = \sum_{k=1}^{K-1} p_{k+1} T^{(k)}.$$
   - **Mathematical correction**: Because the left-continuous generalized inverse satisfies $F_{\pi(\mathbf{X})}^{-1}(\alpha) = \pi_k$ on each interval $(\alpha_{k-1}, \alpha_k]$ of length $\alpha_k - \alpha_{k-1} = p_k$ (with $\alpha_0 = 0$ and $\alpha_K = 1$), partitioning $(0, 1] = \bigsqcup_{k=1}^K (\alpha_{k-1}, \alpha_k]$ yields
     $$\mathrm{ABC}^\circ = \sum_{k=1}^K p_k T^{(k)}$$
     rather than $\sum_{k=1}^{K-1} p_{k+1} T^{(k)}$. (Under auto-calibration, $T^{(k)} = 0$ for all $k$, so both expressions vanish; outside auto-calibration they differ in general.)
   - **Formalization**:
     - Exact amended identity: `Papers.arxiv_2408_05993.unscaledABC_eq_sum_levelProb_mul_popAggScore` in `Papers/arxiv_2408_05993/CurveArea.lean`.
     - Explicit counterexample under all standing assumptions ($K = 2$, $\pi_1 = 1 < \pi_2 = 2$, $p_1 = 1/3$, $p_2 = 2/3$, $Y > 0$, and unbiasedness $\mathbb{E}[Y] = \mathbb{E}[\pi(\mathbf{X})] = 5/3$, giving $\mathrm{ABC}^\circ = 2/9$ whereas $\sum_{k=1}^{K-1} p_{k+1} T^{(k)} = p_2 T^{(1)} = 4/9$): `Papers.arxiv_2408_05993.erratum_abc_sum_discrepancy` in `Papers/arxiv_2408_05993/CurveArea.lean`.

2. **Typographical upper summation index in the lift-plot identity for $S_n^{(k)}$ (`Manuscript.tex`, Supplementary Example, line 635)**
   - **Compiled source statement**:
     $$S_n^{(k)} = \frac{1}{n} \sum_{i=1}^n (Y_i - \pi(\mathbf{X}_i)) \mathbf{1}_{\{\pi(\mathbf{X}_i) = \pi_k\}} = \frac{\sum_{i=1}^k \mathbf{1}_{\{\pi(\mathbf{X}_i) = \pi_k\}}}{n}(\overline{y}_k - \pi_k).$$
   - **Mathematical correction**: The upper summation limit in the numerator of the empirical level frequency should be the sample size $n$ rather than the level index $k$ (matching the denominator $\sum_{i=1}^n \mathbf{1}_{\{\pi(\mathbf{X}_i) = \pi_k\}}$ of $\overline{y}_k$ on line 625):
     $$S_n^{(k)} = \frac{\sum_{i=1}^n \mathbf{1}_{\{\pi(\mathbf{X}_i) = \pi_k\}}}{n}(\overline{y}_k - \pi_k).$$
   - **Formalization**:
     - Exact amended identity: `Papers.arxiv_2408_05993.empScore_eq_empFreq_mul_empLevelMean_sub` in `Papers/arxiv_2408_05993/GammaExample.lean`.
     - Explicit counterexample ($K = 2$, $(\pi_1, \pi_2) = (10, 11)$, $n = 2$, observations $(X_1, Y_1) = (2, 11)$ and $(X_2, Y_2) = (1, 12)$, giving $S_2^{(1)} = 1$ whereas $\frac{1}{2}\sum_{i=1}^1 \mathbf{1}_{\{\pi(X_i) = \pi_1\}}(\overline{y}_1 - \pi_1) = 0$): `Papers.arxiv_2408_05993.erratum_liftPlot_sum_discrepancy` in `Papers/arxiv_2408_05993/GammaExample.lean`.

## Source & Attribution

- **Title**: *Auto-Calibration Tests for Discrete Finite Regression Functions*
- **Author(s)**: Mario V. Wüthrich
- **Copyright**: Copyright © 2024 Mario V. Wüthrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05993 (`arXiv:2408.05993v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all definitions, equivalences, asymptotic theorems, corollaries, and analytical formulas in Sections 1–3 and the Supplementary Proofs and Gamma Example of `Manuscript.tex` (`arXiv:2408.05993v1`). Numerical Monte Carlo simulation tables and plots (`Table 2`, `Figures 1–4`, empirical simulation means/covariances) are empirical illustrations rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2408_05993.lean`: Root umbrella module re-exporting all formalization submodules.
- `Papers/arxiv_2408_05993/Defs.lean`: Auto-calibration (`IsAutoCalibrated`, Definition 1.1), discrete partition probabilities `p_k`, cumulative probabilities `α_{k-1}`, conditional moments `τ_k^2`, population and empirical partition scores `S^{(k)}`, `S_n^{(k)}`, `𝐒_n`, diagonal covariance matrix `scoreCovMatrix`, aggregated scores `T^{(k)}`, `T_n^{(k)}`, `𝐓_n`, lower-triangular matrix `cumSumMatrix`, random-walk covariance matrix `aggCovMatrix`, mirrored scores `T̃^{(k)}`, `T̃_n^{(k)}`, CC–LC difference `U(α)` and `U^{(k)}`, empirical `U_n^{(k)}`, unscaled area between the curves `ABC°`, empirical `ABĈ_n°`, and quadratic statistics `V_n^2`, `Ṽ_n^2`, and `chiSqTestStat`.
- `Papers/arxiv_2408_05993/AutoCalibration.lean`: Finite-partition equivalence `π_k = 𝔼[Y | π(X) = π_k]`, tower-property vanishing (`S^{(k)} = 0`, `T^{(k)} = 0`, `T̃^{(k)} = 0`), square-integrability and diagonal covariance of the single-observation score vector, partition characteristic-function identity, and Strong Law of Large Numbers `S_n^{(k)} → 0` almost surely.
- `Papers/arxiv_2408_05993/ScoreCLT.lean`: Characteristic-function convergence and Proposition 2.1 (`\ref{lemma 1}`) for `√n 𝐒_n`, supremum-norm asymptotic distributions for Test 1a (`eq. (2.3)`) and normalized Test 1b (`eq. (A.2)`), Corollary 2.2 (`\ref{corollary 2}`) for `√n 𝐓_n`, and the Gaussian random-walk representation (`eq. (2.5)`).
- `Papers/arxiv_2408_05993/CurveArea.lean`: Left-continuous generalized inverse `F_{π(X)}^{-1}(α)` on discrete finite levels, CC–LC evaluation `U(α_k) = U^{(k)}` (`eq. (3.1)`), unbiased scaling `U^{(k)} = (𝔼[Y])⁻¹ T^{(k)}`, decomposition of `√n U_n^{(k)}` (`eq. (3.2)`), exact integral formula `ABC° = ∑_{k=1}^K p_k T^{(k)}`, summation by parts and almost-sure convergence `ABĈ_n° → 0`, Corollary 3.1 (`\ref{corollary 3}`) for `n V_n^2`, and a two-level counterexample (`erratum_abc_sum_discrepancy`) documenting the summation index shift in `Manuscript.tex` line 407.
- `Papers/arxiv_2408_05993/QuadraticTests.lean`: Asymptotic distributions of the unweighted `L²`-norm test `n Ṽ_n^2` (`eq. (A.4)`) and standardized `χ²(K)` test (`eq. (A.5)`).
- `Papers/arxiv_2408_05993/GammaExample.lean`: Exact parameter and moment verification for the `K = 6` Gamma example (`Table 1`), explicit construction of a joint probability space and i.i.d. sequence (`exists_gammaExample_autoCalibrated_clt`) verifying that all hypotheses of Proposition 2.1 hold simultaneously, repaired lift-plot identity (`empScore_eq_empFreq_mul_empLevelMean_sub`), and two-level counterexample (`erratum_liftPlot_sum_discrepancy`) documenting the upper summation limit typo in `Manuscript.tex` line 635.
