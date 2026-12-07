# Formalization: Poisson Regression in one Covariate on Massive Data (`arXiv:2403.18432v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies and boundary adjustments identified during the formalization of Torsten Reuter and Rainer Schwabe, *Poisson Regression in one Covariate on Massive Data* (`arXiv:2403.18432v1`, `ManuskriptPoisson.tex`).

### 1. Missing Factor of $\alpha$ in Section 3 vs. Appendix A Sensitivity Function

- **Location in `arXiv:2403.18432v1`**: Section 3 (Subsampling Design, lines 254–257) vs. Appendix A (Proofs, lines 833–841).
- **Note**: In Section 3, the sensitivity function is defined without the subsampling proportion $\alpha$:
  $$\psi(x, \xi, \beta_1) = \frac{1}{d(\xi, \beta_1)} \exp(\beta_1 x) \bigl(m_0(\xi, \beta_1) x^2 - 2 m_1(\xi, \beta_1) x + m_2(\xi, \beta_1)\bigr).$$
  In Appendix A, the same notation $\psi(x, \xi, \boldsymbol{\beta}) = \mathrm{trace}\bigl(\mathbf{M}(\xi, \boldsymbol{\beta})^{-1} \mathbf{M}(\xi_x, \boldsymbol{\beta})\bigr)$ is defined for the single-point design $\xi_x = \alpha \delta_x$ of mass $\alpha$, which evaluates to
  $$\mathrm{trace}\bigl(\mathbf{M}(\xi, \boldsymbol{\beta})^{-1} \mathbf{M}(\xi_x, \boldsymbol{\beta})\bigr) = \alpha \, \psi(x, \xi, \beta_1).$$
  For every $\alpha \in (0, 1)$, these two quantities differ by the multiplicative factor $\alpha$ and are unequal at every $x \in \mathbb{R}$ because $\psi(x, \xi, \beta_1) > 0$.
- **Formalization & Counterexample**: In `Papers/arxiv_2403_18432/Model.lean`, the two functions are distinguished as `sensitivity` (Section 3 definition) and `traceSensitivity` (Appendix A definition). The exact scaling relation `traceSensitivity_eq_mul_sensitivity` and the strict inequality `traceSensitivity_ne_sensitivity_of_lt_one` for $\alpha \in (0, 1)$ are proved under all standing assumptions.

### 2. Quantile Subscript Typo in Corollary 3.3(ii)

- **Location in `arXiv:2403.18432v1`**: Section 3, Corollary 3.3(ii) (lines 390–393).
- **Note**: For $\beta_1 > 0$, Corollary 3.3(ii) specifies the single-interval support $\mathcal{X}^* = [q_{1 - \alpha}, \infty)$ and writes the threshold inequalities as:
  $$\psi(x, \xi^*, \beta_1) < \psi(q_{1 - \alpha}, \xi^*, \beta_1) \quad \text{for } x < q_\alpha, \qquad \psi(x, \xi^*, \beta_1) > \psi(q_\alpha, \xi^*, \beta_1) \quad \text{for } x > q_\alpha.$$
  Under the sign-reflection $Z = -X$ (`a = -1, b = 0` in Theorem 3.2), the $\alpha$-quantile of $Z$ is $-q_{1 - \alpha}$, so both threshold comparisons in Theorem 3.1(ii) reflect to the single threshold point $q_{1 - \alpha}$ rather than $q_\alpha$. Whenever $\alpha < 1/2$ (so $q_\alpha < q_{1 - \alpha}$), comparing against $q_\alpha$ fails: for a standard uniform covariate $X \sim \mathrm{Unif}(0, 1)$, $\alpha = 1/10$ ($q_\alpha = 1/10$, $q_{1-\alpha} = 9/10$), $\boldsymbol{\beta} = (0, 20)^\top$, and $f_{\xi^*} = f_X \mathbf{1}_{[9/10, \infty)}$, both printed inequalities hold even though $\xi^*$ is not locally $D$-optimal (as $\psi(19/20, \xi^*, 20) < \psi(9/10, \xi^*, 20)$).
- **Formalization & Repair**: In `Papers/arxiv_2403_18432/PositiveSlope.lean`, `unrepaired_posSlope_counterexample_witness` and `not_cor_support_positiveslope_unrepaired` establish this counterexample on `Unif(0, 1)`, and `isLocallyDOptimalSubsampling_iff_posSlope_repaired` proves the corrected equivalence with $q_{1 - \alpha}$ in both inequalities (together with the non-strict boundary repair noted in Section 3 below):
  $$\psi(x, \xi^*, \beta_1) \le \psi(q_{1 - \alpha}, \xi^*, \beta_1) \quad \text{for } x < q_{1 - \alpha}, \qquad \psi(x, \xi^*, \beta_1) \ge \psi(q_{1 - \alpha}, \xi^*, \beta_1) \quad \text{for } x > q_{1 - \alpha}.$$

### 3. Strict vs. Non-Strict Sensitivity Inequalities in Theorem 3.1(ii) and Corollary 3.3(ii)

- **Location in `arXiv:2403.18432v1`**: Section 3, Theorem 3.1(ii) (lines 292–295) and Corollary 3.3(ii) (lines 390–393).
- **Note**: In Theorem 3.1(ii) ($\beta_1 < 0$), the preprint writes strict threshold inequalities $\psi(x, \xi^*, \beta_1) > \psi(q_\alpha, \xi^*, \beta_1)$ for $x < q_\alpha$ and $\psi(x, \xi^*, \beta_1) < \psi(q_\alpha, \xi^*, \beta_1)$ for $x > q_\alpha$ (and analogously for $\beta_1 > 0$ in Corollary 3.3(ii)). At a two-root tangency crossover where $\psi(\cdot, \xi^*, \beta_1) = s^*$ is tangent to the threshold $s^*$ at an interior extremum $r \ne q_\alpha$ (for instance, $r > q_\alpha$ with $\psi(x) < s^*$ for all $x \in (q_\alpha, \infty) \setminus \{r\}$ and $\psi(r) = s^*$, or $r < q_\alpha$ with $\psi(x) > s^*$ for all $x \in (-\infty, q_\alpha) \setminus \{r\}$ and $\psi(r) = s^*$), the design $\xi^*$ remains locally $D$-optimal by Theorem A.1 (up to the Lebesgue-null singleton $\{r\}$), yet equality holds at $x = r$, so the strict inequalities fail in the forward implication. Replacing the strict inequalities $>$ and $<$ by non-strict inequalities $\ge$ and $\le$ yields an exact characterization valid at the tangency boundary as well as in the strict interior.
- **Formalization & Counterexample**: `isLocallyDOptimalSubsampling_iff_negSlope_general` and `isLocallyDOptimalSubsampling_iff_negSlope` (`Papers/arxiv_2403_18432/SupportCharacterization.lean`), and `isLocallyDOptimalSubsampling_iff_posSlope_general` and `isLocallyDOptimalSubsampling_iff_posSlope_repaired` (`Papers/arxiv_2403_18432/PositiveSlope.lean`), formalize scenario (ii) using the sharp non-strict inequalities $\ge$ and $\le$. In `Papers/arxiv_2403_18432/BoundaryCounterexample.lean`, `strict_negSlope_boundary_counterexample_witness`, `not_theo_support_strict_threshold`, and `not_cor_support_positiveslope_strict_threshold` construct an explicit compactly supported covariate density on $[-6, 1]$ with unique $(1/2)$-quantile $q_{1/2} = 0$, $\beta_1 = -1$ (and sign-reflected $\beta_1 = 1$), and locally $D$-optimal design $f_{\xi^*} = f_X \mathbf{1}_{(-\infty, 0]}$ satisfying $\psi(1, \xi^*, -1) = \psi(0, \xi^*, -1)$, refuting the literal strict-inequality versions of Theorem 3.1(ii) and Corollary 3.3(ii).

### 4. Unique-Quantile Hypothesis in Quantile Formulations of Theorem 3.1 and Corollary 3.3

- **Location in `arXiv:2403.18432v1`**: Section 3, Theorem 3.1 (lines 263–299) and Corollary 3.3 (lines 369–395).
- **Note**: Referring to *the* $\alpha$-quantile $q_\alpha$ (respectively $q_{1-\alpha}$) implicitly assumes that $F_X(a) = \alpha$ (respectively $F_X(a) = 1 - \alpha$) has a unique solution, which holds whenever $F_X$ strictly increases immediately to the right of the lower quantile (`∀ x > q_α, α < F_X(x)`). Without this uniqueness condition, $F_X$ may be flat on an interval $[q_\alpha, b]$ where $f_X = 0$, making any endpoint $a_1 \in [q_\alpha, b]$ yield the same design a.e.
- **Formalization**: Both unrestricted general-distribution theorems (`isLocallyDOptimalSubsampling_iff_negSlope_general` and `isLocallyDOptimalSubsampling_iff_posSlope_general`, quantifying over an endpoint with $F_X(a_1) = \alpha$ or $F_X(a_3) = 1 - \alpha$) and explicit unique-quantile theorems (`isLocallyDOptimalSubsampling_iff_negSlope` and `isLocallyDOptimalSubsampling_iff_posSlope_repaired`) are provided.

## Source & Attribution

- **Title**: *Poisson Regression in one Covariate on Massive Data*
- **Author(s)**: Torsten Reuter, Rainer Schwabe
- **Copyright**: Copyright © 2024 Torsten Reuter, Rainer Schwabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18432 (`arXiv:2403.18432v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, optimality characterizations, scale-location equivariance, $D$-efficiency bounds, and closed-form distribution examples of Torsten Reuter and Rainer Schwabe's preprint *Poisson Regression in one Covariate on Massive Data* (`arXiv:2403.18432v1`, `ManuskriptPoisson.tex`). All declarations live inside `namespace Papers.arxiv_2403_18432` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- **`Papers/arxiv_2403_18432/Model.lean`**:
  - Section 2 (Model Specification): regression vector `regVec`, conditional mean `poissonMean`, Markov kernel `poissonRegressionKernel` (mean and variance lemmas), joint covariate-response law `poissonRegressionJointLaw`, covariate density predicate `IsCovariateDensity`, and exponential-tilt second-moment integrability `HasFiniteTiltMoment`.
  - Section 3 (Subsampling Design): continuous subsampling designs `IsSubsamplingDesign`, indicator designs `indicatorDesign`, elemental information `elemInfo`, tilted moments `designMoment`, Fisher information matrix `designInfoMatrix`, standardized determinant `stdDet`, positive definiteness `designInfoMatrix_posDef`, explicit inverse `designInfoMatrix_inv`, local $D$-optimality `IsLocallyDOptimalSubsampling`, intercept invariance `isLocallyDOptimalSubsampling_iff_of_eq_snd` (Remark 3.1), sensitivity function `sensitivity`, and directional derivative `directionalDerivD` (`directionalDerivD_eq_integral`, `hasDerivAt_log_det_designInfoMatrix_segment`).
- **`Papers/arxiv_2403_18432/SupportCharacterization.lean`**:
  - Appendix A: root-count bound `roots_sensitivity_eq_le_three` and `not_four_roots_sensitivity_eq` (Lemma A.2), null-set condition `measure_eq_zero_sensitivity_eq`, and general threshold equivalence theorem `isLocallyDOptimalSubsampling_iff_threshold` (Theorem A.1).
  - Section 3: negative-slope support characterization `isLocallyDOptimalSubsampling_iff_negSlope` and `isLocallyDOptimalSubsampling_iff_negSlope_general` (Theorem 3.1), upper-boundary criterion `isLocallyDOptimalSubsampling_of_upperBound`, information and density uniqueness `designInfoMatrix_eq_of_isLocallyDOptimalSubsampling` / `ae_eq_of_isLocallyDOptimalSubsampling` (Remark 3.2), essential-infimum lower bound `left_endpoint_gt_essInf` (Remark 3.3), and zero-slope characterization `isLocallyDOptimalSubsampling_zeroSlope` (Remark 3.4).
- **`Papers/arxiv_2403_18432/Efficiency.lean`**:
  - Section 3: location-scale density and parameter transformations `affineDensity`, `affineParam`, `affineTransformMatrix`, information congruence `designInfoMatrix_affine`, and scale-location equivariance `isLocallyDOptimalSubsampling_affine` (Theorem 3.2).
  - Section 4 (Efficiency): $D$-efficiency `dEfficiency`, intercept invariance `dEfficiency_eq_stdDet`, affine invariance `dEfficiency_affine`, uniform random subsampling `uniformSubsampling` ($\xi_\alpha$), lower bound `dEfficiency_uniformSubsampling_ge` ($\mathrm{eff}_{D,\alpha}(\xi_\alpha, \boldsymbol{\beta}) \ge \alpha$), and heuristic tail designs `oneSidedDesign` ($\xi_{os}$) and `twoSidedDesign` ($\xi_{ts}$).
- **`Papers/arxiv_2403_18432/PositiveSlope.lean`**:
  - Section 3: positive-slope support characterization `isLocallyDOptimalSubsampling_iff_posSlope_general` and `isLocallyDOptimalSubsampling_iff_posSlope_repaired` (Corollary 3.3), together with the genuine-carrier counterexample `unrepaired_posSlope_counterexample_witness` and `not_cor_support_positiveslope_unrepaired` documenting and repairing the quantile subscript typo in Corollary 3.3(ii) (see `## Formalization Notes`).
- **`Papers/arxiv_2403_18432/BoundaryCounterexample.lean`**:
  - Section 3: explicit compactly supported two-root tangency witness `strict_negSlope_boundary_counterexample_witness`, `not_theo_support_strict_threshold`, and `not_cor_support_positiveslope_strict_threshold`, establishing why non-strict sensitivity inequalities ($\ge, \le$) are necessary in Theorem 3.1(ii) and Corollary 3.3(ii).
- **`Papers/arxiv_2403_18432/Examples.lean`**:
  - Section 3: exponential covariate `expDensity`, closed-form tail moments `expTailMoment` ($g_0, g_1, g_2$), two-interval and one-interval moment formulas, and scale equivariance (Example 3.1); uniform covariate `unifDensity`, closed-form antiderivatives `unifAntiderivMoment`, interval moment formulas, and reflection/affine equivariance (Example 3.2).
- **`Papers/arxiv_2403_18432/ExponentialEfficiency.lean`**:
  - Section 4: exponential scale-rate ratio invariance for $\xi_\alpha, \xi_{os}, \xi_{ts}$ and misspecified designs $\xi^*(\boldsymbol{\beta}')$, plus $\beta_1 \to -\infty$ efficiency limits `tendsto_dEfficiency_exp_uniformSubsampling_atBot` ($\to \alpha$), `tendsto_dEfficiency_exp_oneSidedDesign_atBot` ($\to 1$), and `tendsto_dEfficiency_exp_twoSidedDesign_atBot` ($\to 1$) (Example 4.1), and constructive joint-hypothesis witnesses `exp_joint_hypotheses_witness` and `unif_joint_hypotheses_witness`.

## Scope Notes

- All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical root-finding tables produced by external R software (`nleqslv`) and illustrative plots in Examples 3.1, 3.2, and 4.1 are non-theorem numerical illustrations; the exact analytical moment formulas, equivariance laws, and asymptotic limits underlying those examples are formalized in `Examples.lean` and `ExponentialEfficiency.lean`.
- Discrepancies and boundary adjustments relative to `arXiv:2403.18432v1` are documented with counterexample witnesses and sharp formulations in `## Formalization Notes`.
