# A Correction of Pseudo Log-Likelihood Method (`arXiv:2403.18127v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *A Correction of Pseudo Log-Likelihood Method* by Shi Feng, Nuoya Xiong, Zhijie Zhang, and Wei Chen (`arXiv:2403.18127v1`), exported via `Papers.arxiv_2403_18127`.

## Formalization Notes

All notes below refer to the compiled LaTeX source of *A Correction of Pseudo Log-Likelihood Method* by Shi Feng, Nuoya Xiong, Zhijie Zhang, and Wei Chen (`arXiv:2403.18127v1`). Every item is accompanied by a verified counterexample on genuine Euclidean and real-analytic carriers in `Papers.arxiv_2403_18127.Errata` (`Errata.lean`) and a amended definition or proof across `Defs.lean`, `Conversion.lean`, `Counterexamples.lean`, and `Existence.lean`.

### 1. Lower-Tail Conversion Formula (`Section 3`, equation preceding `Lemma 2`, `main.tex` lines 331–335)

- **Source statement**: For a lower-bounded link `g` and cutoff point `x^{**} \le L - d` with `g'(x^{**}) > 0` and `g''(x^{**}) > 0`, the lower-tail extension for `x < x^{**}` is written as
  $$h(x) = g(x^{**}) - \frac{g'(x^{**})^2}{g''(x^{**})} \ln\!\left(-\frac{g'(x^{**})}{g''(x^{**})}\right) + \frac{g'(x^{**})^2}{g''(x^{**})} \ln\!\left(-x + x^{**} + \frac{g'(x^{**})}{g''(x^{**})}\right).$$
- **Note**: Because `g'(x^{**}) > 0` and `g''(x^{**}) > 0`, the ratio `-g'(x^{**}) / g''(x^{**})` inside the first logarithm is strictly negative, and the `+` sign on the second logarithm makes `h` strictly decreasing on `(-\infty, x^{**})` and diverge to `+\infty` rather than `-\infty` as `x \to -\infty`.
- **Counterexample (`Errata.lean`)**: For the valid link `\mu_1(x) = (2 + 2e^{-x})^{-1}` (`erratum1_link_valid`) and `g = \mathrm{upperTailExtend}\ \mu_1\ 1` at `x^{**} = -1`, the literal formula `rawLowerTailExtend` has `-g'(-1)/g''(-1) < 0` (`erratum1_neg_log_arg`), satisfies `h(-2) < h(-3)` (`erratum1_not_monotone`), and satisfies `\lim_{x \to -\infty} h(x) = +\infty` (`erratum1_tendsto_atTop`).
- **Formalization**: Negate both logarithmic terms to
  $$h(x) = g(x^{**}) + \frac{g'(x^{**})^2}{g''(x^{**})} \ln\!\left(\frac{g'(x^{**})}{g''(x^{**})}\right) - \frac{g'(x^{**})^2}{g''(x^{**})} \ln\!\left(-x + x^{**} + \frac{g'(x^{**})}{g''(x^{**})}\right),$$
  implemented in `lowerTailExtend` (`Defs.lean`), so that `h(x^{**}) = g(x^{**})`, `h'(x) > 0`, `h'(x^{**}) = g'(x^{**})`, `h''(x^{**}) = g''(x^{**})`, and `\lim_{x \to -\infty} h(x) = -\infty` (`lemma2_correctedLink` in `Conversion.lean`).

### 2. Negative-Branch Integration Limits in `m(x)` and `m_h(x)` (`Section 1`, `main.tex` lines 244–249; `Section 3`, `main.tex` lines 364–367)

- **Source statement**: For `x < 0`, the cumulant primitive is written as
  $$m(x) = -\int_{-x}^0 \mu(x')\,\mathrm{d}x'.$$
- **Note**: Because `-\int_{-x}^0 \mu(x')\,\mathrm{d}x' = \int_0^{-x} \mu(x')\,\mathrm{d}x' = m(|x|)` whenever `m` is defined by `\int_0^x \mu` for `x \ge 0`, `m'(x) = -\mu(-x)` on `x < 0` rather than `\mu(x)`. Consequently, `m` fails differentiability at `0` whenever `\mu(0) \neq 0`, can fail convexity on `\mathbb{R}`, and breaks the equivalence between global maximizers of `H(\theta)` and roots of the gradient `\nabla H(\theta) = 0`.
- **Counterexample (`Errata.lean`)**: For the smooth, strictly increasing, unbounded link `h(t) = t + 2` (`erratum2_h_valid`), `rawPaperCumulant h x = x^2/2 + 2|x|` (`erratum2_rawCumulant_eq`), which is non-differentiable at `0` (`erratum2_not_differentiableAt_zero`). On `d = 1, t = 1, x_0 = (1), y_0 = 1`, `H(\theta) = \theta_0 - \theta_0^2/2 - 2|\theta_0|` has unique global maximizer `\hat{\theta} = 0` (`erratum2_unique_isMaxOn`), where the gradient equals `-1 \neq 0` (`erratum2_grad_ne_zero`), whereas the unique gradient root `\theta = (-1)` is not a global maximizer (`erratum2_root_not_isMaxOn`). For `h_2(t) = t - 2`, `rawPaperCumulant h_2 x = x^2/2 - 2|x|`, which is not convex on `\mathbb{R}` (`erratum2_not_convex`).
- **Formalization**: Use `-\int_x^0 \mu(x')\,\mathrm{d}x' = \int_0^x \mu(x')\,\mathrm{d}x'` on `x < 0` (`pseudoCumulant` in `Defs.lean`), so `m'(x) = \mu(x)` everywhere (`hasDerivAt_pseudoCumulant`), `m` is globally convex whenever `\mu` is monotone (`convexOn_univ_pseudoCumulant`), and global maximizers coincide with gradient roots (`isMaxOn_pseudoLogLikelihood_iff`).

### 3. Asymptotic Limit and Gradient Inequality in the Binary Counterexample (`Section 2`, `main.tex` lines 269–274)

- **Source statement**: For `\mu(x) = 1 - e^{-x}` with `\mathbf{x}_i = (1, \ldots, 1)` and `y_i = 1` for `i = 1, \ldots, t`, the gradient satisfies `\frac{\partial H(\theta)}{\partial \theta_j} > \sum_{i=1}^t e^{-\mathbf{x}_i^\intercal \theta} > 0` and `\lim_{\theta_1 \to +\infty, \ldots, \theta_d \to +\infty} H(\theta) = +\infty`.
- **Note**: Because `1 - \mu(z) = e^{-z}` and `x_{j,i} = 1`, the partial derivative is *equal* to `\sum_{i=1}^t e^{-\mathbf{x}_i^\intercal \theta}` rather than strictly greater. Moreover, using the repaired cumulant `m(z) = \int_0^z (1 - e^{-u})\,\mathrm{d}u = z + e^{-z} - 1`, one has `H(\theta) = t - \sum_{i=1}^t e^{-\mathbf{x}_i^\intercal \theta} < t` for all `\theta \in \mathbb{R}^d`. Thus, along the diagonal `\theta = (s, \ldots, s)`, `H(\theta)` converges to the finite supremum `t` as `s \to +\infty`, rather than diverging to `+\infty`.
- **Counterexample (`Errata.lean` & `Counterexamples.lean`)**: For `d = 1, t = 1, x_0 = (1), y_0 = 1`, `erratum3_grad_eq` proves exact equality of the gradient, `erratum3_lt_one` (`binaryLink_pseudoLogLikelihood_lt`) proves `H(\theta) < t`, and `erratum3_tendsto_nhds` (`binaryLink_tendsto_nhds`) proves `\lim_{s \to +\infty} H(s, \ldots, s) = t` (`erratum3_not_tendsto_atTop_and_no_max`). Because `H(\theta)` is strictly bounded above by its asymptotic limit `t`, the paper's main conclusion that no global maximizer exists on `\mathbb{R}^d` remains true (`binaryLink_not_exists_isMaxOn`).

### 4. Direction of the Second-Derivative Inequality in the Proof of Lemma 1 (`Section 3`, proof of `Lemma 1`, `main.tex` line 326)

- **Source statement**: In verifying Assumption 2 after the upper-tail conversion at `x^*`, the proof states that for `x > x^*`, `g''(x) < g''(x^*) = \mu''(x^*) \le M_\mu`.
- **Note**: For `x > x^*`, `\mu'(x^*) > 0` and `\mu''(x^*) < 0` imply that `x - x^* - \mu'(x^*)/\mu''(x^*) > -\mu'(x^*)/\mu''(x^*) > 0`. Squaring increases the positive denominator, while the numerator `\mu'(x^*)^2 / \mu''(x^*)` is strictly negative; hence dividing a negative number by a larger positive number yields a *larger* (less negative) value:
  $$\mu''(x^*) = g''(x^*) < g''(x) < 0.$$
- **Counterexample (`Errata.lean`)**: For `\mu_1(x) = (2 + 2e^{-x})^{-1}` and `x^* = 1`, `erratum4_secondDeriv_gt` proves `\mu_1''(1) < g''(2) < 0`.
- **Formalization**: Because `\mu` is monotone non-decreasing and twice differentiable with `\mu'' \le M_\mu` globally, one necessarily has `0 \le M_\mu` (`nonneg_second_deriv_bound_of_monotone`), so `g''(x) < 0 \le M_\mu` still establishes the upper bound in `lemma1_upperConvert`, and `|g''(x)| < |g''(x^*)| \le M_\mu` establishes two-sided derivative bounds in `twoSidedDerivBounds_upperConvert` (`Conversion.lean`).

### 5. Coordinatewise `-\infty` Limits Do Not Imply Global Maximizer Existence (`Section 3`, proof of `Lemma 3`, `main.tex` lines 377, 389–403)

- **Source statement**: The proof of Lemma 3 asserts that to show a concave function `H_h(\theta)` on `\mathbb{R}^d` attains a global maximum, it suffices to show that for every coordinate `j \in \{1, \ldots, d\}`, either `\lim_{\theta_j \to \pm\infty} H_h(\theta) = -\infty` or `\frac{\partial H_h(\theta)}{\partial \theta_j} \equiv 0`.
- **Note**: Coordinatewise divergence to `-\infty` (with all other coordinates held fixed) is insufficient on `\mathbb{R}^d` for `d \ge 2`, because a concave function can diverge to `-\infty` along every coordinate line while approaching a finite supremum asymptotically along a diagonal or curved ray without attaining a maximum. Even for pseudo log-likelihood objectives `H_h(\theta)`, when the covariates `\mathbf{x}_1, \ldots, \mathbf{x}_t` span a proper subspace `V \subsetneq \mathbb{R}^d` (such as `\mathbf{x}_i = (1, -1)` in `\mathbb{R}^2`), `H_h(\theta)` diverges to `-\infty` along every coordinate axis while remaining constant along orthogonal shifts.
- **Counterexample (`Errata.lean`)**: On `EuclideanSpace ℝ (Fin 2)`, the smooth globally concave function `concaveNoMaxObj(\theta) = -(\theta_0 - \theta_1)^2 - \exp(\theta_0 + \theta_1)` (`erratum5_concaveOn`) diverges to `-\infty` as `t \to +\infty` and as `t \to -\infty` along every coordinate line (`erratum5_coord0_tendsto`, `erratum5_coord1_tendsto`), yet attains no global maximum on `\mathbb{R}^2` (`erratum5_not_exists_isMaxOn`), because `F(s, s) = -e^{2s} < 0` converges to `0` as `s \to -\infty` (`erratum5_diag_tendsto`).
- **Formalization**: Restrict `H_h` to the finite-dimensional linear subspace `V = \mathrm{span}\{\mathbf{x}_1, \ldots, \mathbf{x}_t\}`, establish uniform norm coercivity `\lim_{\|\mathbf{v}\| \to \infty, \, \mathbf{v} \in V} H_h(\mathbf{v}) = -\infty` via compactness of the unit sphere in `V`, obtain a global maximizer `\mathbf{v}_{\max} \in V` via compactness of closed balls in `V`, and pull back arbitrary `\theta \in \mathbb{R}^d` via orthogonal projection onto `V` (`lemma3_exists_isMaxOn_pseudoLogLikelihood` in `Existence.lean`).

### 6. Cutoff Point Existence Under Non-Strict Monotonicity (`Section 3`, `main.tex` line 295)

- **Source statement**: When `\mu` is upper-bounded, the construction asserts the existence of `x^* \ge U + d` (where `U` bounds `\sum_{i=1}^d \max\{0, \theta^*_i\}`) such that `\mu''(x^*) < 0`, arguing that otherwise `\mu(x) \ge \mu(U + d) + \mu'(U + d)(x - (U + d))` for `x \ge U + d` contradicts upper-boundedness.
- **Note**: That contradiction requires `\mu'(U + d) > 0`, which holds if `\mu` is *strictly* increasing on `\mathbb{R}`, but need not hold if `\mu` is merely *monotone non-decreasing* while still satisfying Assumption 1 (`\kappa > 0` on `[0, 1]^d \times B(\theta^*, 1)`) and Assumption 2 (`\mu'` and `\mu''` bounded above).
- **Counterexample (`Errata.lean`)**: Using a smooth bump function `\psi` equal to `1` on `[-3/2, 3/2]` and `0` outside `(-2, 2)`, the link `flatTailLink(x) = \int_0^x \psi(u)\,\mathrm{d}u` is `C^\infty` (`erratum6_contDiff`), monotone non-decreasing (`erratum6_monotone`), bounded above (`erratum6_bddAbove`), and satisfies `\kappa = 1 > 0` at `d = 2, \theta^* = 0` (`erratum6_linkBallInfDeriv_pos`) as well as global derivative bounds (`erratum6_deriv_bounds`). Here `U = 0` and `U + d = 2`, yet `flatTailLink''(x) = 0` for all `x \ge 2` (`erratum6_secondDeriv_eq_zero`), so no `x^* \ge U + d` with `\mu''(x^*) < 0` exists (`erratum6_no_neg_secondDeriv`).
- **Formalization**: When `\mu` is monotone non-decreasing with `\kappa > 0`, `\mu'` is strictly positive at `M_{\mathrm{ball}} = \max_{\mathbf{x} \in [0, 1]^d, \|\theta - \theta^*\| \le 1} \mathbf{x}^\intercal \theta`, yielding a cutoff `x^* > M_{\mathrm{ball}}` with `\mu''(x^*) < 0` and `\mu'(x^*) > 0` (`exists_upperCutPoint` in `Conversion.lean`), which suffices for `upperConvert` to agree with `\mu` on `[-\sum_i \max\{0, -\theta^*_i\}, \sum_i \max\{0, \theta^*_i\}]` and preserve `\kappa` (`lemma1_upperConvert`). When `\mu` is strictly increasing, an arbitrarily large `x^*` with `\mu''(x^*) < 0` exists without needing `\kappa > 0` (`exists_upperCutPoint_ge_of_strictMono`).

## Source & Attribution

- **Title**: *A Correction of Pseudo Log-Likelihood Method*
- **Author(s)**: Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei Chen
- **Copyright**: Copyright © 2024 Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18127 (`arXiv:2403.18127v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes the complete mathematical content of `arXiv:2403.18127v1` (Sections 1–3, Assumptions 1–2, both Section 2 counterexamples on `EuclideanSpace ℝ (Fin d)` and product probability spaces, Lemmas 1–3, and the Main Theorem), together with explicit Lean counterexamples and repairs for six compiled-source discrepancies documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Result (`arXiv:2403.18127v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Problem Description, cumulant primitive `m(x)`, pseudo log-likelihood `H(θ)` & Eq. (1) | `Defs.lean` | `unitCube`, `pseudoCumulant`, `hasDerivAt_pseudoCumulant`, `convexOn_univ_pseudoCumulant`, `pseudoLogLikelihood`, `hasGradientAt_pseudoLogLikelihood`, `concaveOn_univ_pseudoLogLikelihood`, `isMaxOn_pseudoLogLikelihood_iff` |
| Section 2: Continuous counterexample `μ(x) = 1 / (2 + 2e^{-x})` | `Counterexamples.lean` | `continuousLink`, `continuousLink_linkBallInfDeriv_pos`, `continuousLink_abs_deriv_le`, `continuousLink_abs_secondDeriv_le`, `continuousLink_diagonal_partialDeriv_pos`, `continuousLink_tendsto_atTop`, `continuousLink_not_exists_isMaxOn`, `iidContinuousMeasure_noMaxOn_pos` |
| Section 2: Binary counterexample `μ(x) = 1 - e^{-x}` | `Counterexamples.lean` | `binaryLink`, `binaryLink_linkBallInfDeriv_pos`, `binaryLink_deriv_le_of_nonneg`, `binaryLink_secondDeriv_nonpos`, `binaryLink_partialDeriv_pos`, `binaryLink_tendsto_nhds`, `binaryLink_pseudoLogLikelihood_lt`, `binaryLink_not_exists_isMaxOn`, `iidBinaryMeasure_noMaxOn_pos` |
| Section 3: Assumptions 1–2 & two-stage conversion definitions | `Defs.lean` | `linkBallInfDeriv`, `linkBallInfDeriv_pos_iff`, `ballMaxInner`, `ballMinInner`, `upperTailExtend`, `lowerTailExtend`, `upperConvert`, `lowerConvert`, `correctedLink` |
| Section 3: Upper-tail conversion & Lemma 1 | `Conversion.lean` | `lemma1_upperConvert`, `strictMono_upperConvert`, `twoSidedDerivBounds_upperConvert`, `upperConvert_inner_eq_of_mem_unitCube`, `linkBallInfDeriv_upperConvert_pos` |
| Section 3: Lower-tail conversion & Lemma 2 | `Conversion.lean` | `lemma2_correctedLink`, `strictMono_correctedLink`, `twoSidedDerivBounds_correctedLink`, `correctedLink_inner_eq_of_mem_unitCube`, `linkBallInfDeriv_correctedLink_pos` |
| Section 3: Coercivity & Lemma 3 | `Existence.lean` | `lemma3_exists_isMaxOn_pseudoLogLikelihood`, `lemma3_exists_isMaxOn_and_grad_eq_zero` |
| Section 3: Main Theorem (`Theorem [Main Theorem]`) & 2D intended-domain witness | `Existence.lean` | `mainTheorem_correctedPseudoMLE`, `mainTheorem_correctedPseudoMLE_strictMono`, `mainTheorem_correctedPseudoMLE_twoSided`, `intendedDomain_joint_witness` |
| Compiled-source formula and proof discrepancies | `Errata.lean` | `erratum1_*`, `erratum2_*`, `erratum3_*`, `erratum4_*`, `erratum5_*`, `erratum6_*` |

## Building

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_18127'
```
