# Formalization of `arXiv:2407.00240v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every discrepancy recorded below was identified in the compiled LaTeX source `paper.tex` (`arXiv:2407.00240v1`) during formalization. Each entry gives the exact source location, a concise explanation, a compiling Lean 4 `≠` counterexample theorem on canonical carriers (`Papers.arxiv_2407_00240`), and a reference to the amended theorem proved in the formalization.

---

### 1. Section 4.1.1, Example `\ref{ex:char-x}` (Eq. (17) and lines 667, 670; also Table `\ref{tab:t}` Row 13, lines 837–838, and Table `\ref{tab:tvn}` Row 13, lines 874–875)

- **Source statement (`arXiv:2407.00240v1`, lines 667 and 670)**: For $f(x) = x \cdot \chi_{[-1,1]}(x)$ and $\sigma_{ii} = \sigma_{jj} = 1$, Eq. (17) writes
  $$(-1)^{k+1} 2^{-k+1}\sqrt{\frac{2\pi}{e}}(2k-1)H_{2k-2}(1/\sqrt{2})$$
  for $\int_{-\infty}^\infty (\sin y - y \cos y) y^{2k-1} e^{-y^2/2}\,dy$, and line 670 sums from $k = 2$ with $H_{2k-2}(1/\sqrt{2})^2$.
- **Note**: Because $H_2(x) = 4x^2 - 2$ vanishes at $x = 1/\sqrt{2}$, the printed expression at $k = 2$ evaluates to $0$, whereas the true integral at $k = 2$ is
  $$\int_{-\infty}^\infty (\sin y - y \cos y) y^3 e^{-y^2/2}\,dy = 4\sqrt{\frac{2\pi}{e}} \neq 0.$$
  Furthermore, the $k = 1$ term ($y^{2k+1} = y^3$, corresponding to $\sigma_{ij}^3$) is omitted when starting the sum at $k = 2$; on `section7Cov` ($\sigma_{00} = \sigma_{11} = 1$, $\sigma_{01} = 1/4$), the true covariance strictly exceeds the printed $k \ge 2$ series. Using the Hermite identity $H_{2k+1}(x) = 2x H_{2k}(x) - 4k H_{2k-1}(x)$, the exact integral for every $k \ge 1$ is
  $$(-1)^{k-1} 2^{-k} \sqrt{\frac{\pi}{e}} \bigl(2 H_{2k-1}(1/\sqrt{2}) + \sqrt{2} H_{2k}(1/\sqrt{2})\bigr),$$
  and the covariance series sums over all $k \ge 1$ (equivalently `k + 1` for `k : ℕ` in 0-indexed Lean).
- **Compiled Lean counterexamples (`FourierIdIndicatorExample.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open Polynomial Papers.arxiv_2407_00240

  example :
      (∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ (2 * 2 - 1) * Real.exp (-(y ^ 2 / 2))) ≠
        (-1 : ℝ) ^ (2 + 1) * (2 : ℝ) ^ (-(2 : ℤ) + 1) *
          Real.sqrt (2 * Real.pi / Real.exp 1) * (2 * 2 - 1) *
          aeval (1 / Real.sqrt 2) (physicistsHermite (2 * 2 - 2)) :=
    integral_sin_sub_id_mul_cos_eq17_ne_printed

  example :
      transformedCovPair section7Cov 0 1
          (Set.indicator (Set.Icc (-1 : ℝ) 1) id)
          (Set.indicator (Set.Icc (-1 : ℝ) 1) id) ≠
        1 / Real.pi ^ 2 *
            (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) -
              Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2 * section7Cov 0 1 +
          2 / (Real.pi * Real.exp 1) * ∑' n : ℕ,
            section7Cov 0 1 ^ (2 * (n + 2) + 1) * ((2 * (n + 2) - 1 : ℕ) : ℝ) ^ 2 /
              (((2 * (n + 2) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (n + 2) - 2)) *
              (aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (n + 2) - 2))) ^ 2 :=
    transformedCovPair_id_mul_indicator_Icc_ne_printed_series
  ```
- **Amended theorems**: `Papers.arxiv_2407_00240.integral_sin_sub_id_mul_cos_mul_pow_hermite` and `Papers.arxiv_2407_00240.transformedCovPair_id_mul_indicator_Icc_series` (`Papers/arxiv_2407_00240/FourierIdIndicatorExample.lean`).

---

### 2. Section 4.1.1, Example `\ref{ex:uni}` (lines 687–688)

- **Source statement (`arXiv:2407.00240v1`, lines 687–688)**: When transforming standard normal marginals ($\sigma_{ii} = \sigma_{jj} = 1$) to uniform on $[-1, 1]$ via $f(x) = 2\Phi(x) - 1$, the paper writes $\tau_{ij} = \frac{1}{\pi}\arcsin\frac{\sigma_{ij}}{2}$ and $\tau_{ii} = 1/6$.
- **Note**: Scaling $\Phi$ by $2$ multiplies covariances and variances by $2^2 = 4$, giving $\tau_{ij} = 4 \cdot \frac{1}{2\pi}\arcsin\frac{\sigma_{ij}}{2} = \frac{2}{\pi}\arcsin\frac{\sigma_{ij}}{2}$ and $\tau_{ii} = 4 \cdot \frac{1}{12} = \frac{1}{3}$. Their ratio $\rho'_{ij} = \tau_{ij}/\sqrt{\tau_{ii}\tau_{jj}} = \frac{6}{\pi}\arcsin\frac{\rho_{ij}}{2}$ (line 689) is unaffected because the factor of $4$ cancels.
- **Compiled Lean counterexample (`FourierCharAndUniformExamples.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open ProbabilityTheory Papers.arxiv_2407_00240

  example :
      let f : ℝ → ℝ := fun x ↦ 2 * cdf (gaussianReal 0 1) x - 1
      transformedCovPair section7Cov 0 1 f f ≠
          (1 / Real.pi) * Real.arcsin (section7Cov 0 1 / 2) ∧
        transformedCovPair section7Cov 0 0 f f ≠ 1 / 6 :=
    transformedCovPair_uniform_symm_ne_printed
  ```
- **Amended theorems**: `Papers.arxiv_2407_00240.transformedCovPair_uniform_symm` and `Papers.arxiv_2407_00240.kruskal_correlation_formula` (`Papers/arxiv_2407_00240/FourierCharAndUniformExamples.lean`).

---

### 3. Section 4.2, Fourier Series Theorem and Example (lines 700 and 708)

- **Source statement (`arXiv:2407.00240v1`, lines 700 and 708)**: For $f_i(x) = \sum_n a_n^i e^{i n x}$, the theorem writes
  $$\tau_{ij} = \sum_n \sum_m a_n^i a_m^j (e^{-n m \sigma_{ij}} - 1) e^{-\frac{1}{2}(n^2 \sigma_{ii}^2 + m^2 \sigma_{jj}^2)},$$
  and the example $f_i = f_j = \sin x + \sin 2x$ writes $\sigma_{ii}^2, \sigma_{jj}^2$ in the exponents.
- **Note**: Throughout the paper (Section 2, line 251), $\sigma_{ii}$ and $\sigma_{jj}$ denote the marginal variances (so $\mathbb{E}[e^{i n X_i}] = e^{-n^2 \sigma_{ii}/2}$). The exponents therefore contain linear variances $\sigma_{ii}, \sigma_{jj}$ rather than $\sigma_{ii}^2, \sigma_{jj}^2$.
- **Compiled Lean counterexamples (`SeriesAndLaplace.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open Papers.arxiv_2407_00240

  example :
      let S := bivariateCovMatrix 2 2 1
      let s : Finset ℤ := {-1, 1}
      let a : ℤ → ℂ := fun _ ↦ (1 / 2 : ℂ)
      (transformedCovPair S 0 1 Real.cos Real.cos : ℂ) ≠
        ∑ n ∈ s, ∑ m ∈ s, a n * a m *
          (Complex.exp (-((n : ℂ) * (m : ℂ) * (S 0 1 : ℂ))) - 1) *
          Complex.exp (-(((n : ℂ) ^ 2 * (S 0 0 : ℂ) ^ 2 + (m : ℂ) ^ 2 * (S 1 1 : ℂ) ^ 2) / 2)) :=
    transformedCovPair_fourierSeries_ne_printed_sq

  example :
      let S := bivariateCovMatrix 2 2 1
      let f : ℝ → ℝ := fun x ↦ Real.sin x + Real.sin (2 * x)
      transformedCovPair S 0 1 f f ≠
        Real.sinh (4 * S 0 1) * Real.exp (-2 * (S 0 0 ^ 2 + S 1 1 ^ 2)) +
          Real.sinh (2 * S 0 1) * Real.exp (-(2 * S 0 0 ^ 2 + S 1 1 ^ 2 / 2)) +
          Real.sinh (2 * S 0 1) * Real.exp (-(S 0 0 ^ 2 / 2 + 2 * S 1 1 ^ 2)) +
          Real.sinh (S 0 1) * Real.exp (-((S 0 0 ^ 2 + S 1 1 ^ 2) / 2)) :=
    transformedCovPair_sin_add_sin_two_mul_ne_printed_sq
  ```
- **Amended theorems**: `Papers.arxiv_2407_00240.transformedCovPair_fourierSeries` and `Papers.arxiv_2407_00240.transformedCovPair_sin_add_sin_two_mul` (`Papers/arxiv_2407_00240/SeriesAndLaplace.lean`).

---

### 4. Section 4.3, Laplace Transform Theorem (line 717)

- **Source statement (`arXiv:2407.00240v1`, line 717)**: For compactly supported $g_i \in L^1((0, \infty))$ and $f_i(x) = \int_0^\infty g_i(t) e^{-x t}\,dt$, the theorem writes
  $$\tau_{ij} = \int_0^\infty \int_0^\infty g_i(t_1) g_j(t_2) (e^{-t_1 t_2 \sigma_{ij}} - 1) e^{-(t_1 \sigma_{ii} + t_2 \sigma_{jj})/2}\,dt_1\,dt_2.$$
- **Note**: Since $(X_i, X_j)$ is centered Gaussian with covariance $\bigl(\begin{smallmatrix} \sigma_{ii} & \sigma_{ij} \\ \sigma_{ij} & \sigma_{jj} \end{smallmatrix}\bigr)$, the real moment generating function is $\mathbb{E}[e^{-t_1 X_i - t_2 X_j}] = e^{+(t_1^2 \sigma_{ii} + 2 t_1 t_2 \sigma_{ij} + t_2^2 \sigma_{jj})/2}$, so
  $$\operatorname{Cov}(e^{-t_1 X_i}, e^{-t_2 X_j}) = (e^{+t_1 t_2 \sigma_{ij}} - 1) e^{+(t_1^2 \sigma_{ii} + t_2^2 \sigma_{jj})/2}$$
  with positive signs and quadratic $t_1^2, t_2^2$. In particular, for the compactly supported indicator $g_1 = g_2 = \chi_{(0,1]}$ on `section7Cov` ($\sigma_{00} = \sigma_{11} = 1$, $\sigma_{01} = 1/4$), the true covariance is strictly positive whereas the printed integral is nonpositive.
- **Compiled Lean counterexample (`SeriesAndLaplace.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open MeasureTheory Papers.arxiv_2407_00240

  example :
      let g : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) 1
      let f : ℝ → ℝ := fun x ↦ ∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-x * t)
      transformedCovPair section7Cov 0 1 f f ≠
        ∫ p : ℝ × ℝ in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)),
          g p.1 * g p.2 * (Real.exp (-(p.1 * p.2 * section7Cov 0 1)) - 1) *
            Real.exp (-((p.1 * section7Cov 0 0 + p.2 * section7Cov 1 1) / 2)) :=
    transformedCovPair_laplaceTransform_indicator_Ioc_ne_printed
  ```
- **Formalized statement**: `Papers.arxiv_2407_00240.transformedCovPair_laplaceTransform` (`Papers/arxiv_2407_00240/SeriesAndLaplace.lean`).

---

### 5. Section 5, Cauchy Transform Example (lines 780–782)

- **Source statement (`arXiv:2407.00240v1`, lines 780–782)**: For $f(x) = (1 + x^2)^{-1}$, the paper writes $G^*_{2ij} = A(\sigma_{ii}) A(\sigma_{jj})$ with
  $$A(z) = \frac{1}{z}\left(1 - \frac{\pi(1 + z)}{\sqrt{2z}} e^{1/2} [1 - \Phi(1/\sqrt{2z})]\right).$$
- **Note**: Integrating $F^*_2(x) = -\int_0^\infty y^2 e^{-y - x y^2}\,dy$ twice by parts at $x = z/2$ gives
  $$F^*_2(z/2) = \frac{1}{z^2}\left(1 - (1 + z)\sqrt{\frac{\pi}{2z}} e^{1/(2z)} [1 - \operatorname{erf}(1/\sqrt{2z})]\right),$$
  so the prefactor is $z^{-2}$ (rather than $z^{-1}$), the radical factor is $\sqrt{\pi/(2z)}$ (rather than $\pi/\sqrt{2z}$), and the exponential factor is $e^{1/(2z)}$ (rather than $e^{1/2}$). At $z = \sigma_{ii} = \sigma_{jj} = 1$, both $F^*_2(1/2)$ and $G^*_{2ij}(1/2)$ strictly disagree with the printed formula.
- **Compiled Lean counterexample (`EstimatesAndGlossary.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open Papers.arxiv_2407_00240

  example :
      let g : ℝ → ℂ := fun y ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)
      let A_printed : ℝ → ℝ := fun z ↦
        1 / z * (1 - Real.pi * (1 + z) / Real.sqrt (2 * z) * Real.exp (1 / 2) *
          (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))))
      fourierFStar 2 g (1 / 2) ≠ ((A_printed 1 : ℝ) : ℂ) ∧
        fourierGStar 2 g g 1 1 (1 / 2) ≠ ((A_printed 1 * A_printed 1 : ℝ) : ℂ) :=
    fourierGStar_cauchy_two_ne_printed
  ```
- **Amended theorems**: `Papers.arxiv_2407_00240.transformedCovPair_cauchy_eq_integral`, `Papers.arxiv_2407_00240.fourierFStar_cauchy_two`, and `Papers.arxiv_2407_00240.transformedCovPair_cauchy_quadratic_approx` (`Papers/arxiv_2407_00240/EstimatesAndGlossary.lean`).

---

### 6. Section 6, Table `\ref{tab:t}` Row 11 (line 834; also Table `\ref{tab:tvn}` Row 11, line 870)

- **Source statement (`arXiv:2407.00240v1`, line 834)**: In the table for $f_i = f_j$, Row 11 lists $f_i(x) = \frac{1}{2\pi a} e^{-x^2/(2a)}$ and $\tau_{ij} = \frac{1}{2\pi}(((a+\sigma_{ii})(b+\sigma_{jj}) - \sigma_{ij}^2)^{-1/2} - ((a+\sigma_{ii})(b+\sigma_{jj}))^{-1/2})$.
- **Note**: In Example `\ref{ex:gauss}` (line 622), the normalized Gaussian density is $f_i(x) = (2\pi a)^{-1/2} e^{-x^2/(2a)}$ (missing the square root on $2\pi a$ in the table), and since Table `\ref{tab:t}` specifies $f_i = f_j$, the second parameter $b$ equals $a$. Evaluating the literally printed unrooted function $(2\pi a)^{-1} e^{-x^2/(2a)}$ introduces an extra factor of $(2\pi a)^{-1}$ relative to the Table 1 Row 11 right-hand side. (Note that the numerical value `0.0006` at $a = 1, \sigma_{ii} = \sigma_{jj} = 1, \sigma_{ij} = 1/4$ in Table `\ref{tab:tvn}` line 870 matches $(2\pi)^{-1}((63/16)^{-1/2} - 2^{-1}) \approx 0.000626$, confirming that the intended formula uses $(2\pi a)^{-1/2}$ and $b = a$.)
- **Compiled Lean counterexample (`Glossary.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open Papers.arxiv_2407_00240

  example :
      transformedCovPair section7Cov 0 1
          (fun x : ℝ ↦ (2 * Real.pi * 1)⁻¹ * Real.exp (-(x ^ 2 / (2 * 1))))
          (fun x : ℝ ↦ (2 * Real.pi * 1)⁻¹ * Real.exp (-(x ^ 2 / (2 * 1)))) ≠
        (2 * Real.pi)⁻¹ *
          (((1 + section7Cov 0 0) * (1 + section7Cov 1 1) - section7Cov 0 1 ^ 2) ^
              (-(1 / 2 : ℝ)) -
            ((1 + section7Cov 0 0) * (1 + section7Cov 1 1)) ^ (-(1 / 2 : ℝ))) :=
    table1_row11_unrooted_gaussian_ne_printed
  ```
- **Amended theorems**: `Papers.arxiv_2407_00240.table1_row11_gaussian_pdf` (`Papers/arxiv_2407_00240/Glossary.lean`) and `Papers.arxiv_2407_00240.table2_row11_gaussian_pdf` (`Papers/arxiv_2407_00240/NumericalEvaluations.lean`).

---

### 7. Section 4.1.1, Example `\ref{ex:char}` (line 644)

- **Source statement (`arXiv:2407.00240v1`, line 644)**: For $k \ge 1$, after writing $F_{2k,j}(1/2) = \frac{(-1)^k}{2\pi}\int_{-\infty}^\infty \sin y\, y^{2k-1} e^{-y^2/2}\,dy$, the text states that the integral equals $\sqrt{\pi}\,H_{2k-1}(1/\sqrt{2})/(\sqrt{e}\,2^{k-1})$.
- **Note**: For odd orders $2k-1$, $\int_{-\infty}^\infty \sin y\, y^{2k-1} e^{-y^2/2}\,dy = (-1)^{k-1}\sqrt{\pi}\,H_{2k-1}(1/\sqrt{2})/(\sqrt{e}\,2^{k-1})$, so $F_{2k,j}(1/2) = -\sqrt{\pi}\,H_{2k-1}(1/\sqrt{2})/(2\pi\sqrt{e}\,2^{k-1})$ has a constant minus sign (for instance, at $k = 2$, $H_3(1/\sqrt{2}) = -4\sqrt{2} < 0$, so $\int_{-\infty}^\infty \sin y\, y^3 e^{-y^2/2}\,dy = -\frac{\sqrt{\pi}}{2\sqrt{e}}H_3(1/\sqrt{2}) = 2\sqrt{\frac{2\pi}{e}} > 0$, whereas the printed expression without $(-1)^{k-1}$ equals $-2\sqrt{\frac{2\pi}{e}} < 0$). Because $F_{2k,j}(1/2)$ is squared in the covariance series on line 646, the resulting series for $\tau_{ij}$ is unaffected.
- **Compiled Lean counterexample (`FourierCharAndUniformExamples.lean`)**:
  ```lean
  import Papers.arxiv_2407_00240

  open Polynomial Papers.arxiv_2407_00240

  example :
      (∫ y : ℝ, Real.sin y * y ^ (2 * 2 - 1) * Real.exp (-(y ^ 2 / 2))) ≠
        Real.sqrt Real.pi *
          aeval (1 / Real.sqrt 2) (physicistsHermite (2 * 2 - 1)) /
          (Real.sqrt (Real.exp 1) * (2 : ℝ) ^ (2 - 1)) :=
    integral_sin_mul_pow_three_ne_printed
  ```
- **Amended theorems**: `Papers.arxiv_2407_00240.integral_sin_mul_pow_physicistsHermite` (`Papers/arxiv_2407_00240/GaussianHermiteTransform.lean`), `Papers.arxiv_2407_00240.integral_sin_mul_pow_three_eq`, and `Papers.arxiv_2407_00240.fourierFStar_sinc_even_eq` (`Papers/arxiv_2407_00240/FourierCharAndUniformExamples.lean`).

## Source & Attribution

- **Title**: *Exact mean and covariance formulas after diagonal transformations of a multivariate normal*
- **Author(s)**: Rebecca Morrison, Estelle Basor
- **Copyright**: Copyright © 2024 Rebecca Morrison, Estelle Basor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00240 (`arXiv:2407.00240v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, corollaries, examples, glossary identities, and symbolic benchmark table evaluations of Rebecca Morrison and Estelle Basor, *Exact mean and covariance formulas after diagonal transformations of a multivariate normal* (`arXiv:2407.00240v1`), in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All transformed means and covariances are formalized directly on Mathlib's `ProbabilityTheory.multivariateGaussian 0 S`, `ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.covariance`, paired with physicists' Hermite polynomials `Polynomial.physicistsHermite` and `TauCeti.Real.erf`.

Note on scope: Section 7 (`\ref{sec:num}`) also reports Monte Carlo sample averages from an external Python script (`10^6` pseudo-random draws); those empirical simulation numbers are outside the scope of deductive proof, while every symbolic formula in Tables `\ref{tab:tvn}` and `\ref{tab:bad}` is proved exactly in `NumericalEvaluations.lean`. Seven minor algebraic/typographical discrepancies in the source preprint are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`paper.tex`) | Lean Module | Key Formalized Declarations |
| --- | --- | --- |
| Standing Definitions (Secs. 2–4) | `Papers/arxiv_2407_00240/Defs.lean` | `HasGaussianIntegrability`, `HasDerivativeGrowth`, `HasSmoothTaylor`, `transformedMean`, `transformedCovPair`, `transformedCov`, `smoothF`, `smoothG`, `fourierFStar`, `fourierGStar`, `oddPart`, `evenPart`, `section7Cov`, `section7CovMatrix_posDef` |
| Hermite–Gaussian Integrals (Sec. 4.1.1) | `Papers/arxiv_2407_00240/GaussianHermiteTransform.lean` | `integral_cos_mul_pow_physicistsHermite`, `integral_sin_mul_pow_physicistsHermite`, `integral_exp_neg_sq_mul_cos_mul_pow_physicistsHermite` |
| Section 2 (General Formulas) | `Papers/arxiv_2407_00240/IntegralFormulas.lean` | `transformedMean_eq_integral_gaussian`, `transformedCovPair_eq_integral`, `transformedCovPair_eq_iterated_integral`, `transformedCovPair_self_eq_integral`, `tendsto_bivariateGaussian_integral_heat_kernel`, `transformedCovPair_oddPart_add_evenPart` |
| Section 3.1–3.2 (Moments & Convergence) | `Papers/arxiv_2407_00240/SmoothMoments.lean` | `integral_pow_gaussianReal_eq`, `integral_eval_pow_multivariateGaussian`, `summable_smoothF`, `transformedMean_eq_smoothF_zero`, `transformedMean_mul_eq_smoothG_zero`, `summable_double_taylor_moment` |
| Section 3.3–3.4 (Theorem `\ref{main.th}`) | `Papers/arxiv_2407_00240/SmoothSeries.lean` | `integral_pow_mul_pow_multivariateGaussian_eq_wicks`, `transformedCovPair_eq_tsum_smoothG`, `transformedCovPair_cos_eq`, `transformedCovPair_cubicFn` |
| Section 4.1 (`L²` Plancherel Integral) | `Papers/arxiv_2407_00240/FourierL2.lean` | `transformedCovPair_eq_fourier_integral`, `angularFourierL2_of_integrable_of_norm_le`, `angularFourierL2_of_integrable_of_angularInvFourier_ae`, `fourierFStar_im_eq_zero_of_pos` |
| Section 4.1 (Theorem `\ref{thm.trans}` & Paley–Wiener) | `Papers/arxiv_2407_00240/FourierTransform.lean` | `transformedCovPair_eq_fourier_integral_of_integrable`, `transformedCovPair_eq_tsum_fourierGStar`, `fourierFStar_im_eq_zero_of_compactSupport`, `fourierFStar_eq_smoothF_of_compactSupport`, `fourierGStar_eq_smoothG_of_compactSupport`, `paleyWiener_compactSupport_iff_entire_exp_bound` |
| Section 4.1.1 (`\ref{ex:gauss}` & Parseval bridge) | `Papers/arxiv_2407_00240/FourierExamples.lean` | `angularFourierScaled_gaussian_eq`, `transformedCovPair_gaussian_pdf`, `integral_mul_gaussian_pdf_eq_fourier`, `transformedCovPair_eq_fourier_of_bdd_ae` |
| Section 4.1.1 (`\ref{ex:char}`, `\ref{ex:uni}`) | `Papers/arxiv_2407_00240/FourierCharAndUniformExamples.lean` | `indicator_Icc_angularFourierL2`, `transformedCovPair_indicator_Icc_series`, `transformedCovPair_stdNormalCDF`, `transformedCovPair_uniform_symm`, `kruskal_correlation_formula`, `transformedCovPair_uniform_symm_ne_printed`, `integral_sin_mul_pow_three_ne_printed` |
| Section 4.1.1 (`\ref{ex:char-x}`) | `Papers/arxiv_2407_00240/FourierIdIndicatorExample.lean` | `id_mul_indicator_Icc_angularFourierL2`, `transformedCovPair_self_id_mul_indicator_Icc`, `transformedCovPair_id_mul_indicator_Icc_series`, `integral_sin_sub_id_mul_cos_eq17_ne_printed`, `transformedCovPair_id_mul_indicator_Icc_ne_printed_series` |
| Sections 4.2 & 4.3 (Fourier Series & Laplace) | `Papers/arxiv_2407_00240/SeriesAndLaplace.lean` | `exp_character_cov_multivariateGaussian`, `transformedCovPair_fourierSeries`, `transformedCovPair_sin_add_sin_two_mul`, `transformedCovPair_laplaceTransform`, `transformedCovPair_sin_add_sin_two_mul_ne_printed_sq`, `transformedCovPair_fourierSeries_ne_printed_sq`, `transformedCovPair_laplaceTransform_indicator_Ioc_ne_printed` |
| Section 5 (Remainder Bounds & Cauchy Example) | `Papers/arxiv_2407_00240/EstimatesAndGlossary.lean` | `transformedCovPair_smooth_taylor_remainder_bound`, `transformedCovPair_fourier_remainder_bound`, `transformedCovPair_cauchy_eq_integral`, `fourierFStar_cauchy_two`, `transformedCovPair_cauchy_quadratic_approx`, `fourierGStar_cauchy_two_ne_printed` |
| Section 6 (Glossary & Table `\ref{tab:t}`) | `Papers/arxiv_2407_00240/Glossary.lean` | `glossary_item1_mean` .. `glossary_item8_fourier`, `table1_row1_sin` .. `table1_row14_stdNormalCDF`, `table1_row11_unrooted_gaussian_ne_printed` |
| Section 7 (Tables `\ref{tab:tvn}` & `\ref{tab:bad}`) | `Papers/arxiv_2407_00240/NumericalEvaluations.lean` | `table2_row1_sin` .. `table2_row14_stdNormalCDF`, `table3_row3_sin_three`, `table3_row6_cosh_five_halves`, `table3_row8_exp_two` |
