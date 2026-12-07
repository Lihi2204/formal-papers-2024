# Estimating Sample Paths of Gauss–Markov Processes from Noisy Data (`arXiv:2404.00784v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled source of Benjamin Davies, *"Estimating sample paths of Gauss-Markov processes from noisy data"*, `arXiv:2404.00784v1` (`arXiv:2404.00784v1`) (submitted March 31, 2024; `main.tex` and `proofs/*.tex`).

### 1. Coincident Conditioning Locations in Two-Point Interpolation Formulas

- **Source location**: `arXiv:2404.00784v1` (`arXiv:2404.00784v1`), `main.tex`, Section 2, Lemma 2 (`\label{lem:conditional-12}`, lines 143–165) and `proofs/conditional-12.tex` (lines 8–20); Section 3, Theorem 1(ii) (`\label{thm:moments-arbitrary}`, lines 187, 199–210); Section 4, Corollary 1(ii) (`\label{crly:moments-brownian}`, lines 298, 310–323) and `proofs/moments-brownian.tex` (lines 31–39).
- **Note**: Section 1 (line 37) and Theorem 1 (line 187) assume only that the observation locations `x_i ≥ 0` are non-decreasing (`x_k ≤ x_{k+1}`), and Lemma 2 (line 143) lets `x, x', x'' ≥ 0` be arbitrary. However, the two-point weight vector `w(x, x', x'')` in Lemma 2 and Theorem 1(ii) inverts the `2 × 2` covariance matrix `[[V(x'), C(x', x'')], [C(x', x''), V(x'')]]` via its determinant `V(x') V(x'') - C(x', x'')^2`, and Corollary 1(ii) divides by `x_{k+1} - x_k`. When `x' = x''` (in particular, when `x_k = x_{k+1}` and `x = x_k`), `V(x') V(x'') - C(x', x'')^2 = V(x')^2 - V(x')^2 = 0` and `x_{k+1} - x_k = 0`, so the `2 × 2` covariance matrix is singular even for a non-degenerate Brownian motion.
- **Lean counterexample**: `Papers.arxiv_2404_00784.errata_coincident_sample_points_counterexample` in `Papers/arxiv_2404_00784/Errata.lean` constructs a standard Brownian motion with Gaussian initial value `f(t) = f₀ + W(t)` (`f₀ ~ N(0, 1)`) on `BrownianWitnessSpace`, non-decreasing sample locations `x = ![1, 1]`, target `t = 1`, and noise-free errors `ε = 0`, satisfying every hypothesis of Theorem 1(ii) and Corollary 1(ii), and verifies `V(x_0) V(x_1) - C(x_0, x_1)^2 = 0`, `x_1 - x_0 = 0`, and that `E[f(1) | \mathcal{D}] = f(1)` (which has variance `2`) cannot equal the literal weight expressions.
- **Amended statements**:
  - `Papers.arxiv_2404_00784.lemma_conditional_2` (`GaussMarkov.lean`) and `Papers.arxiv_2404_00784.theorem_moments_arbitrary_mid` (`ArbitraryProcess.lean`) add the explicit non-singularity condition `varFun f P x' * varFun f P x'' - covFun f P x' x'' ^ 2 ≠ 0`, while `Papers.arxiv_2404_00784.lemma_conditional_2_pseudoinv` and `Papers.arxiv_2404_00784.theorem_moments_arbitrary_mid_pseudoinv` hold unconditionally for all `x, x', x'' ≥ 0` via the Moore–Penrose pseudoinverse `Matrix.covariancePseudoInverse`.
  - `Papers.arxiv_2404_00784.corollary_moments_brownian_mid` (`BrownianMotion.lean`) adds strict spacing `x_k < x_{k+1}`, under which Corollary 1(ii) holds for all `σ₀ ≥ 0` and `σ` (including `σ₀ = 0, x_k = 0` and `σ = 0`).

### 2. Subscript in Single-Observation Prose Discussion

- **Source location**: `arXiv:2404.00784v1` (`arXiv:2404.00784v1`), `main.tex`, Section 3, lines 249–250 (prose immediately following the displayed single-observation equation on line 245).
- **Note**: Line 245 derives `\hat{f}_{\mathcal{D}}(x) = m(x) + (C(x_1, x) / (V(x_1) + σ_ε^2))(y_1 - m(x_1))`. The explanatory prose on lines 249–250 writes the regression factor as `C(x_1, x) / (V(x) + σ_ε^2)` and refers to `V(x) + σ_ε^2` as the variance of `y_1`, omitting the subscript `1` on `x_1` in the denominator. Since `y_1 = f(x_1) + ε_1`, `Var(y_1) = V(x_1) + σ_ε^2`.
- **Lean counterexample**: `Papers.arxiv_2404_00784.errata_single_obs_prose_factor_counterexample` in `Papers/arxiv_2404_00784/Errata.lean` instantiates a standard Brownian motion (`f₀ = 0, μ = 0, σ = 1`) observed at `x_1 = 1` with `ε_1 ~ N(0, 1)` and evaluated at `x = 2`: `C(1, 2) / (V(1) + 1) = 1 / 2` whereas `C(1, 2) / (V(2) + 1) = 1 / 3`, and `\hat{f}_{\mathcal{D}}(2)` almost surely disagrees with `m(2) + (C(1, 2) / (V(2) + 1))(y_1 - m(1))`.
- **Formalized statement**: `Papers.arxiv_2404_00784.example_single_observation` (`ArbitraryProcess.lean`) proves the displayed formula on line 245 with `varFun f P x₀ + vε` in the denominator for all `t ≥ 0`.

### 3. Endpoint Shifts in Unknown-Endpoint Brownian Bridge Conditional Variance

- **Source location**: `arXiv:2404.00784v1` (`arXiv:2404.00784v1`), `main.tex`, Section 4, lines 383–399.
- **Note**: For `x_1 ≤ x ≤ x_2` (`x_1 < x_2`), substituting the conditional covariance matrix `Var([f(x_1), f(x_2)]^T | \mathcal{D}) = [[σ₁^2, ρ σ₁ σ₂], [ρ σ₁ σ₂, σ₂^2]]` into Corollary 1(ii) (lines 316–323) multiplies on both sides by `[x_2 - x, x - x_1]^T / (x_2 - x_1)`, giving
  `((x_2 - x)^2 σ₁^2 + 2(x_2 - x)(x - x_1) ρ σ₁ σ₂ + (x - x_1)^2 σ₂^2) / (x_2 - x_1)^2 + σ^2(x_2 - x)(x - x_1) / (x_2 - x_1)`.
  Line 398 instead prints `((1 - x)^2 σ₁^2 + 2x(1 - x) ρ σ₁ σ₂ + x^2 σ₂^2) / (x_2 - x_1)^2` in the first term, which agrees with Corollary 1(ii) on `[x_1, x_2] = [0, 1]` (`x_1 = 0, x_2 = 1`) but omits the shifts `x_2` and `x_1` on general intervals `[x_1, x_2]`. (In addition, in eq. (384), `μ₁ = E[f(x_1) | \mathcal{D}]` and `μ₂ = E[f(x_2) | \mathcal{D}]` are `σ(\mathcal{D})`-measurable random conditional means unless the observations are noiseless.)
- **Lean counterexample**: `Papers.arxiv_2404_00784.errata_unknown_endpoint_bridge_variance_counterexample` in `Papers/arxiv_2404_00784/Errata.lean` evaluates `f(t) = f₀ + W(t)` (`f₀ ~ N(0, 1)`) on `BrownianWitnessSpace` with sample locations `[x_1, x_2] = [1, 3]`, target `t = 2`, and `ε ~ N(0, I₂)`, where `(σ₁^2, ρ σ₁ σ₂, σ₂^2) = (6/11, 2/11, 8/11)`, showing that `Var(f(2) | \mathcal{D}) = 9 / 22 + 1 / 2 = 10 / 11` whereas the unshifted numerator on line 398 evaluates to `15 / 22 + 1 / 2 = 13 / 11 ≠ 10 / 11`.
- **Formalized statement**: `Papers.arxiv_2404_00784.brownianBridge_unknown_endpoints` (`BrownianBridge.lean`) proves both the conditional mean formula (line 393) and the repaired conditional variance formula with `(x_2 - t)` and `(t - x_1)` for general `[x_1, x_2]` and `σ(\mathcal{D})`-measurable conditional means `μ₁, μ₂`.

## Source & Attribution

- **Title**: *Estimating sample paths of Gauss-Markov processes from noisy data*
- **Author(s)**: Benjamin Davies
- **Copyright**: Copyright © 2024 Benjamin Davies (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00784 (`arXiv:2404.00784v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, theorem, corollary, worked examples, and mathematical footnotes of Benjamin Davies, *"Estimating sample paths of Gauss-Markov processes from noisy data"* (`arXiv:2404.00784v1` / `arXiv:2404.00784v1`, submitted March 31, 2024) inside `namespace Papers.arxiv_2404_00784`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or open-conjecture hypotheses.

- **Stochastic carriers**: Processes `{f(x)}_{x ≥ 0}` are modeled as measurable functions `f : ℝ≥0 → Ω → ℝ` on standard Borel probability spaces `(Ω, P)` via `Mathlib`'s `ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.CondIndepFun` (`f x ⟂ᵢ[f x'; P] f x''`), `ProbabilityTheory.condDistrib`, `MeasureTheory.condExp`, `ProbabilityTheory.IsPreBrownianReal`, and `PaperLib`'s `ProbabilityTheory.multivariateGaussian` and `ProbabilityTheory.gluedWienerProcess`.
- **Figure 1 (`figures/brownian.pdf`)**: The graphic file `figures/brownian.pdf` referenced on line 352 of `main.tex` is absent from the arXiv source archive (`preamble.tex`, line 24). Its analytical specification from the Figure 1 caption notes (`(μ₀, μ, σ₀, σ) = (0, 0, 0, 1)`, `x_i = 2^{i-1}`, `n = 4`) is formalized in `figure1_zeroNoise_specialization` together with Corollary 1.
- **Source discrepancies**: Three minor discrepancies in the compiled source (coincident sample points `x_k = x_{k+1}` in two-point interpolation denominators, a subscript typo `V(x) + σ_ε^2` in the single-observation prose on lines 249–250, and omitted endpoint shifts `x_2, x_1` in the unknown-endpoint Brownian bridge variance on line 398) are documented with amended statements and Brownian-motion counterexamples in `## Formalization Notes` and `Papers/arxiv_2404_00784/Errata.lean`.

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: DGP (`eq:dgp`), estimator `\hat{f}_{\mathcal{D}}(x)`, MSE (`eq:mse`), Footnote 1 MMSE optimality | `Papers/arxiv_2404_00784/ArbitraryProcess.lean` | `noisyObs`, `pointwiseEstimate`, `mse_eq_condVar`, `condMse_le_of_measurable`, `mse_le_of_measurable` |
| Section 1 & Section 2: Properties `(G)` and `(M)`, mean/covariance/variance functions `m, C, V` | `Papers/arxiv_2404_00784/GaussMarkov.lean` | `IsGaussMarkov`, `meanFun`, `covFun`, `varFun`, `covFun_three_point` |
| Section 2: Lemma 1 (`lem:conditional-many`, `eq:conditional-many`) & conditional covariance calculus | `Papers/arxiv_2404_00784/GaussianConditioning.lean` | `condCov`, `condVar`, `lemma_conditional_many`, `lemma_conditional_many_finAdd`, `condIndepFun_triple_of_hasLaw_multivariateGaussian_iff`, `indepFun_residual_of_condIndepFun_gaussian` |
| Section 2: Lemma 2 (`lem:conditional-12`, `eq:conditional-mean-1`, `eq:conditional-variance-1`) | `Papers/arxiv_2404_00784/GaussMarkov.lean` | `weightTwo`, `lemma_conditional_1`, `lemma_conditional_2`, `lemma_conditional_2_pseudoinv` |
| Section 3: Theorem 1 (`thm:moments-arbitrary`) & Appendix A proof | `Papers/arxiv_2404_00784/ArbitraryProcess.lean`, `Papers/arxiv_2404_00784/GaussMarkov.lean` | `condIndepFun_target_noisyObs_of_le`, `condIndepFun_target_noisyObs_of_mem_Icc`, `condIndepFun_target_noisyObs_of_le_right`, `theorem_moments_arbitrary_gaussian`, `theorem_moments_arbitrary_left`, `theorem_moments_arbitrary_mid`, `theorem_moments_arbitrary_mid_pseudoinv`, `theorem_moments_arbitrary_right` |
| Section 3: Single-observation (`n = 1`) example (lines 237–250) | `Papers/arxiv_2404_00784/ArbitraryProcess.lean` | `example_single_observation` |
| Section 4: Drifted Brownian motion, `(G)+(M)`, `m(x)`, `C(x, x')`, Corollary 1 (`crly:moments-brownian`) | `Papers/arxiv_2404_00784/BrownianMotion.lean` | `driftedBrownian`, `isGaussMarkov_driftedBrownian`, `meanFun_driftedBrownian`, `covFun_driftedBrownian`, `varFun_driftedBrownian`, `condVar_one_driftedBrownian`, `corollary_moments_brownian_gaussian`, `corollary_moments_brownian_left`, `corollary_moments_brownian_mid`, `corollary_moments_brownian_right` |
| Section 4: Known-initial piecewise-linear estimator & Footnote 5 zero-noise MSE and midpoint maxima | `Papers/arxiv_2404_00784/BrownianMotion.lean` | `knownInitialPiecewiseLinear`, `pointwiseEstimate_knownInitial_eq`, `knownInitialZeroNoiseMse`, `condVar_knownInitial_zeroNoise_eq`, `knownInitialZeroNoiseMse_le_midpoint_left`, `knownInitialZeroNoiseMse_le_midpoint_mid` |
| Section 4: Figure 1 parameters, zero-noise & unknown-endpoint Brownian bridges, non-vacuity witness | `Papers/arxiv_2404_00784/BrownianBridge.lean` | `figure1_zeroNoise_specialization`, `zeroNoise_brownianBridge_moments`, `brownianBridge_unknown_endpoints`, `exists_brownian_noisyData_witness` |
| Source discrepancies & counterexamples | `Papers/arxiv_2404_00784/Errata.lean` | `errata_coincident_sample_points_counterexample`, `errata_single_obs_prose_factor_counterexample`, `errata_unknown_endpoint_bridge_variance_counterexample` |
