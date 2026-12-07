# On the Reducibility of Affine Models with Dependent Lévy Factors (`arXiv:2407.21425`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Barski and Rafał Łochowski, *On the reducibility of affine models with dependent Lévy factors* (`arXiv:2407.21425`, v1, 31 Jul 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical adjustments and clarifications were identified during formalization of `arXiv:2407.21425` (v1, `main.tex` lines 1–1468), with compiling counterexamples and repaired Lean 4 statements.

### 1. Missing State Factor `x` in the Gaussian Term of Remark 2.1

- **Source location**: `arXiv:2407.21425` (v1), Section 2.2, Remark 2.1, equation `(2.16)` (`main.tex` line 393).
- **Statement in source**: The paper writes
  $$J_{Z^{G(x)}}(b) = J_Z(b G(x)) = c b^2 + J_{\nu_{G(0)}}(b) + x J_\mu(b), \quad b \ge 0.$$
- **Adjustment**: By equation `(2.10)` (`main.tex` line 358), the covariance matrix `Q` of the Wiener part satisfies $\frac{1}{2}\langle Q G(x), G(x)\rangle = c x$ for $x \ge 0$. Substituting $z = b G(x)$ into $J_W(z) = \frac{1}{2}\langle Q z, z\rangle$ (`(2.6)`, `main.tex` line 320) yields
  $$J_W(b G(x)) = \frac{1}{2}\langle Q (b G(x)), b G(x)\rangle = b^2 \cdot \frac{1}{2}\langle Q G(x), G(x)\rangle = c x b^2,$$
  so the factor `x` is missing from the Gaussian term `c b^2` whenever $c > 0$ and $x \ne 1$. (Subsequent applications in Example 2.3 and Section 3.3 take $Q = 0$ or deduce $c = 0$, so the main reducibility theorems are unaffected.)
- **Compiling counterexample**: `Papers.arxiv_2407_21425.erratum_remark_laplace_gaussian_factor` in `Papers/arxiv_2407_21425/NonVacuityWitness.lean` instantiates the one-dimensional Brownian Cox–Ingersoll–Ross generating model (`d = 1`, `Q = 1`, `ν = 0`, `F(x) = -x + 1`, `G(x) = √(2 max 0 x)`, `c = 1`, `μ = 0`) and verifies at $x = 2$, $b' = 1$ that $J_Z(1 \cdot G(2)) = 2 \ne 1 = c \cdot 1^2$.
- **Repaired formalization**: `Papers.arxiv_2407_21425.levyMartingaleLaplaceExponent_smul_G_eq` in `Papers/arxiv_2407_21425/AffineGenerating.lean` proves $J_Z(b' G(x)) = c x b'^2 + J_{\nu_{G(0)}}(b') + x J_\mu(b')$.

### 2. Standalone Pre-`(3.12)` Deduction `G(0) = 0` from `(3.7)` and `(3.8)`

- **Source location**: `arXiv:2407.21425` (v1), Section 3 introduction (`main.tex` lines 502–527).
- **Statement in source**: Prior to introducing uniform radial Laplace comparability `(3.12)` (`main.tex` line 552), the paper asserts that for a spherical decomposition $(\lambda, \gamma_\xi)$ satisfying radial non-degeneracy `(3.4)`, $\lambda(\Gamma_\lambda) > 0$ `(3.7)`, and $\operatorname{span}(\Gamma_\lambda) = \mathbb{R}^d$ `(3.8)`, every open neighborhood $U$ of $\xi_1 \in \Gamma_\lambda$ satisfies $\lambda(U \cap \Gamma_\lambda) > 0$, concluding $G(0) = 0$.
- **Adjustment**: Because `(3.4)` and disintegration of $\nu$ only constrain $\gamma_\xi$ up to $\lambda$-null sets, a point $\xi_0 \in \operatorname{supp}(\lambda)$ with $\lambda(\{\xi_0\}) = 0$ can carry infinite radial variation while $\gamma_\xi$ has finite variation for $\lambda$-almost every $\xi$ near $\xi_0$, giving $\lambda(U \cap \Gamma_\lambda) = 0$ and allowing $G(0) \ne 0$. Once `(3.12)` is imposed (as in Theorem 3.1, `main.tex` line 535), comparability of radial Laplace exponents forces every direction in $\operatorname{supp}(\lambda)$ to have infinite variation whenever $\Gamma_\lambda \ne \emptyset$, so $\Gamma_\lambda = \operatorname{supp}(\lambda)$ and $G(0) = 0$ holds automatically without extra hypotheses in Theorem 3.1.
- **Compiling counterexample**: `Papers.arxiv_2407_21425.erratum_infiniteVariation_G_zero_ne_zero` in `Papers/arxiv_2407_21425/NonVacuityWitness.lean` constructs a bivariate (`d = 2`) affine generating Lévy martingale model with spherical decomposition satisfying `(3.4)`, `(3.7)`, and `(3.8)`, yet $G(0) = e_0 \ne 0$.
- **Repaired formalization**: `Papers.arxiv_2407_21425.G_zero_eq_zero_of_infiniteVariation` in `Papers/arxiv_2407_21425/AffineGenerating.lean` proves $G(0) = 0$ under the sharp support condition $\Gamma_\lambda \subseteq \operatorname{supp}(\lambda|_{\Gamma_\lambda})$; `Papers.arxiv_2407_21425.infiniteVariationDirections_eq_support_of_nonempty` in `Papers/arxiv_2407_21425/SphericalApproximation.lean` proves $\Gamma_\lambda = \operatorname{supp}(\lambda)$ under `(3.12)` whenever $\Gamma_\lambda \ne \emptyset$, discharging $G(0) = 0$ unconditionally in `Papers.arxiv_2407_21425.reducibility_of_spherical_infiniteVariation` (`Papers/arxiv_2407_21425/Reducibility.lean`).

### 3. Polar Jacobian Vanishing at Poles in `d ≥ 3` and Full-Sphere Envelope Vacuity in Theorem 3.7

- **Source location**: `arXiv:2407.21425` (v1), Section 3.1.1 and Theorem 3.7 (`main.tex` lines 827, 835–869).
- **Statement in source**: Using hyperspherical coordinates with polar Jacobian factor $w(\xi) = \prod_{k=0}^{d-3}\sqrt{1 - (\xi_1^2 + \dots + \xi_{k+1}^2)}$, the paper asserts at `main.tex` line 827 that $\int_0^1 r\,\gamma_\xi(\mathrm{d}r) = +\infty \iff \int_0^1 r^d g(r\xi)\,\mathrm{d}r = +\infty$ for all $\xi \in \operatorname{supp}(\lambda)$, defines $\underline{g}(r) := \inf_{|x| = r} g(x)\,w(x/|x|)$ (`(3.26)`, `main.tex` line 838), and requires $0 < \int_0^\infty (r^d \wedge r^{d+1})\,\underline{g}(r)\,\mathrm{d}r$ (`(3.28)`, `main.tex` line 861) in Theorem 3.7.
- **Adjustment**: Two distinct issues make the literal inequality $0 < \int_0^\infty (r^d \wedge r^{d+1})\,\underline{g}(r)\,\mathrm{d}r$ vacuous:
  1. For every $d \ge 3$, $w(\pm e_0) = 0$ at the north and south poles, so $\gamma_{\pm e_0} = 0$ identically (refuting the equivalence at `main.tex` line 827 at polar points) and $\underline{g}(r) = \inf_{|x|=r} g(x)\,w(x/|x|) = 0$ identically for all $g \ge 0$ and $r > 0$.
  2. Even for $d = 2$ (where $w \equiv 1$), any affine generating model with continuous $G$ and unit directional limit $G_0 = \lim_{x \to 0^+} G(x)/\|G(x)\|$ has $G(x_0) \ne 0$ for small $x_0 > 0$, and non-negativity of projected jumps forces $g = 0$ almost everywhere on the open half-space $\{y : \langle G(x_0), y\rangle < 0\}$. Taking the infimum over the entire sphere $|x| = r$ rather than over the directional support $\mathcal{G}$ therefore forces $\int_0^\infty (r^d \wedge r^{d+1})\,\underline{g}(r)\,\mathrm{d}r = 0$ for every $d \ge 2$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2407_21425.erratum_polar_weight_vanishing_at_pole` (`Papers/arxiv_2407_21425/NonVacuityWitness.lean`): in $d = 3$ at $\xi = e_0$ with $g(x) = \|x\|^{-4}$, $\int_{(0, 1]} r^3 g(r e_0)\,\mathrm{d}r = +\infty$ while $\int_{(0, 1]} r\,\gamma_{e_0}(\mathrm{d}r) = 0$.
  - `Papers.arxiv_2407_21425.erratum_lowerRadialEnvelope_eq_zero_of_three_le` and `Papers.arxiv_2407_21425.erratum_lowerRadialEnvelope_integral_eq_zero_of_three_le` (`Papers/arxiv_2407_21425/DensityReducibility.lean`): for all $d \ge 3$, $g \ge 0$, and $r > 0$, `lowerRadialEnvelope g r = 0` and $\int_{(0, \infty)} (r^d \wedge r^{d+1})\,\underline{g}(r)\,\mathrm{d}r = 0$.
  - `Papers.arxiv_2407_21425.erratum_lowerRadialEnvelope_integral_eq_zero_of_affineGenerating` (`Papers/arxiv_2407_21425/DensityReducibility.lean`): for all $d \ge 2$, under `IsAffineGeneratingModel` with unit directional limit $G_0$, $\int_{(0, \infty)} (r^d \wedge r^{d+1})\,\underline{g}(r)\,\mathrm{d}r = 0$.
- **Repaired formalization**: `Papers.arxiv_2407_21425.sphericalSurfaceMeasure` and `Papers.arxiv_2407_21425.surfaceRadialMeasure` (`Papers/arxiv_2407_21425/SphericalDisintegration.lean`) absorb the coordinate Jacobian $w(\xi)$ into the rotation-invariant surface measure $\sigma(\mathrm{d}\xi) = w(\xi)\,\mathrm{d}_{\text{polar}}\xi$ so that $\gamma_\xi(\mathrm{d}r) = g(r\xi)\,r^{d-1}\,\mathrm{d}r$ is singularity-free on all of $\mathbb{S}^{d-1}$ (`setLIntegral_Ioc_surfaceRadialMeasure_eq_top_iff`). Theorem 3.7 (`Papers.arxiv_2407_21425.reducibility_of_jump_density` in `Papers/arxiv_2407_21425/DensityReducibility.lean`) takes the radial envelopes `lowerDirectionalEnvelope` and `upperDirectionalEnvelope` over the directional support $\mathcal{G} = \text{surfaceDirectionSet } g$ (restoring condition `b)` $\operatorname{span}(\mathcal{G}) = \mathbb{R}^d$, `main.tex` line 850), and `Papers.arxiv_2407_21425.witnessThree_satisfies_density_reducibility` (`Papers/arxiv_2407_21425/DensityWitness.lean`) verifies joint satisfiability of all hypotheses in $d = 3$.

### 4. Topological Support Identity `supp(λ) = 𝒢` Without Regular-Closedness

- **Source location**: `arXiv:2407.21425` (v1), Section 3.1.1 (`main.tex` line 817).
- **Statement in source**: Setting $\mathcal{G} := \{\xi \in \mathbb{S}^{d-1} : \gamma_\xi((0, \infty)) > 0\}$ (`(3.24)`, `main.tex` line 813) and $\lambda := \sigma|_{\mathcal{G}}$, the paper writes $\operatorname{supp}(\lambda) = \mathcal{G}$.
- **Adjustment**: Because the topological support $\operatorname{supp}(\sigma|_{\mathcal{G}})$ is always closed, $\operatorname{supp}(\sigma|_{\mathcal{G}}) = \mathcal{G}$ fails whenever $\mathcal{G}$ is not closed (for example, an open hemisphere has boundary points in $\operatorname{supp}(\sigma|_{\mathcal{G}}) \setminus \mathcal{G}$) or contains isolated $\sigma$-null rays. Imposing regular-closedness $\overline{\operatorname{int}(\mathcal{G})} = \mathcal{G}$ (which holds for $\mathbb{S}^{d-1}$, the closed positive orthant $\mathbb{S}^{d-1}_+$, and any regular-closed cone base) ensures $\operatorname{supp}(\sigma|_{\mathcal{G}}) = \mathcal{G}$.
- **Compiling counterexample**: `Papers.arxiv_2407_21425.erratum_surfaceDirectionSet_support_ne` in `Papers/arxiv_2407_21425/NonVacuityWitness.lean` takes $d = 2$ and $g(x) = \mathbf{1}_{\{x_2 > 0\}}$, where $\mathcal{G} = \{\xi \in \mathbb{S}^1 : \xi_2 > 0\}$ is open and $e_0 = (1, 0) \in \operatorname{supp}(\sigma|_{\mathcal{G}}) \setminus \mathcal{G}$.
- **Repaired formalization**: `Papers.arxiv_2407_21425.support_restrict_sphericalSurfaceMeasure_eq_of_regularClosed` in `Papers/arxiv_2407_21425/SphericalDisintegration.lean` proves $\operatorname{supp}(\sigma|_{\mathcal{G}}) = \mathcal{G}$ whenever `closure (interior 𝒢) = 𝒢`, used in `Papers.arxiv_2407_21425.reducibility_of_jump_density`.

## Source & Attribution

- **Title**: *On the reducibility of affine models with dependent Lévy factors*
- **Author(s)**: Michał Barski, Rafał Łochowski
- **Copyright**: Copyright © 2024 Michał Barski, Rafał Łochowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21425 (`arXiv:2407.21425v1`, v1); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, corollary, and worked example in the compiled text of `arXiv:2407.21425` (v1, `main.tex` lines 1–1468, up to `\end{document}`) is formalized and proved without `sorry`, including self-contained proofs of Feller's Laplace transform uniqueness on `[0, ∞)` and the exact compensated Laplace exponent of one-dimensional `α`-stable Lévy measures (`α ∈ (1, 2)`).
- The formalization starts from the paper's Markovian generator characterization (`IsAffineGeneratingModel`, equations `(2.9)`–`(2.14)` of Section 2.2) rather than constructing weak solutions of jump-driven stochastic differential equations on filtered probability spaces.
- Four mathematical adjustments in `arXiv:2407.21425` (v1) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes), accompanied by explicit non-vacuity witnesses in dimensions `d = 2` (`witnessTwo_satisfies_reducibility`) and `d = 3` (`witnessThree_satisfies_density_reducibility`).

## Module Map

| Source section / item | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 2.1 (eqs. `(2.2)`, `(2.5)`, `(2.6)`) | `Papers/arxiv_2407_21425/AffineGenerating.lean` | `IsLevyMartingaleMeasure`, `jumpLaplaceExponent`, `levyMartingaleLaplaceExponent` |
| Section 2.2 (eqs. `(2.9)`–`(2.14)`, Remark 2.1, Remark 2.2, Example 2.3) | `Papers/arxiv_2407_21425/AffineGenerating.lean` | `projectedJumpMeasure`, `IsAffineGeneratingModel`, `jumpLaplaceExponent_smul_G_eq`, `levyMartingaleLaplaceExponent_smul_G_eq`, `alphaStable_affineGenerating_iff` |
| Section 3 intro (eqs. `(3.3)`–`(3.11)`) | `Papers/arxiv_2407_21425/AffineGenerating.lean` | `HasSphericalDecomposition`, `infiniteVariationDirections`, `G_zero_eq_zero_of_infiniteVariation`, `span_support_eq_top_of_infiniteVariation` |
| Section 3.1 (Proposition 3.5, Example 3.6) | `Papers/arxiv_2407_21425/DensityReducibility.lean` | `radialLaplace_comparability_of_envelope_measures`, `radialLaplace_comparability_of_balanced` |
| Section 3.1.1 (Polar coordinates & Jacobian weights) | `Papers/arxiv_2407_21425/PolarCoordinates.lean` | `polarAngleBox`, `hypersphericalToEuclidean`, `hypersphericalMap`, `surjective_hypersphericalMap`, `polarSineWeight`, `spherePolarWeight`, `polarSineWeight_eq_spherePolarWeight` |
| Section 3.1.1 (Spherical disintegration & `(0, 1]` divergence) | `Papers/arxiv_2407_21425/SphericalDisintegration.lean` | `lintegral_euclidean_polar`, `polarSphereMeasure`, `polarRadialMeasure`, `sphericalSurfaceMeasure`, `surfaceRadialMeasure`, `support_restrict_sphericalSurfaceMeasure_eq_of_regularClosed`, `lintegral_withDensity_sphericalSurfaceMeasure`, `setLIntegral_Ioc_surfaceRadialMeasure_eq_top_iff` |
| Section 3.1.1 (Theorem 3.7 & Remark 3.8 `d = 2`) | `Papers/arxiv_2407_21425/DensityReducibility.lean` | `surfaceDirectionSet`, `lowerDirectionalEnvelope`, `upperDirectionalEnvelope`, `lowerDirectionalEnvelope_univ_two_eq`, `upperDirectionalEnvelope_univ_two_eq`, `reducibility_of_jump_density`, `erratum_lowerRadialEnvelope_eq_zero_of_three_le`, `erratum_lowerRadialEnvelope_integral_eq_zero_of_affineGenerating` |
| Section 3.2 (Lemma 3.9, Corollary 3.10, Lemma 3.13) & Section 3.3 (Feller uniqueness) | `Papers/arxiv_2407_21425/LaplaceExponent.lean` | `laplaceJumpKernel`, `laplaceJumpKernel_mul_bounds`, `radialLaplaceExponent`, `radialLaplaceExponent_mul_bounds`, `power_law_of_two_incommensurable_scalings`, `eq_of_radialLaplaceExponent_eq`, `eq_alphaStableLevyMeasure_of_radialLaplaceExponent_eq` |
| Section 3.2 (Lemma 3.14) | `Papers/arxiv_2407_21425/LatticeCone.lean` | `posLatticeCone`, `intLinearSpanPair`, `exists_threshold_posLatticeCone_approx`, `dense_intLinearSpanPair`, `dense_intLinearSpanPair_iff` |
| Section 3.2 (Proposition 3.11 & Proposition 3.12) | `Papers/arxiv_2407_21425/SphericalApproximation.lean` | `irrational_log_two_div_log_three`, `nu_inner_lt_zero_eq_zero_of_clusterPoint`, `HasUniformRadialLaplaceComparability`, `infiniteVariationDirections_eq_support_of_nonempty`, `exists_delta_directional_jumpLaplaceExponent_approx`, `exists_delta_jumpLaplaceExponent_approx` |
| Section 3.1 & 3.3 (Theorem 3.1, Corollary 3.2, Corollary 3.3) | `Papers/arxiv_2407_21425/Reducibility.lean` | `mu_Ioi_ne_zero_of_spherical`, `reducibility_alphaStable_mu`, `wiener_part_vanishes_of_reducibility`, `generator_reducibility_of_spherical`, `reducibility_of_spherical_infiniteVariation` |
| 3D jump-density non-vacuity witness (Theorem 3.7) | `Papers/arxiv_2407_21425/DensityWitness.lean` | `witnessDensityThree`, `witnessThree_satisfies_density_reducibility`, `witnessThree_reducibility_applies` |
| Bivariate non-vacuity witness & counterexamples | `Papers/arxiv_2407_21425/NonVacuityWitness.lean` | `witnessTwo_satisfies_reducibility`, `witnessTwo_reducibility_applies`, `erratum_remark_laplace_gaussian_factor`, `erratum_infiniteVariation_G_zero_ne_zero`, `erratum_polar_weight_vanishing_at_pole`, `erratum_surfaceDirectionSet_support_ne` |
