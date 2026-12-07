# Formalization of `arXiv:2407.19223`: On a Generalization of Watson's Trigonometric Sum (Dowker's Sum of Order One Half)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two statements in `article.tex` (`arXiv:2407.19223`) require explicit boundary or convergence refinements under the paper's standing conventions. Each discrepancy is documented below with a compiling Lean counterexample on the paper's canonical objects and the corresponding sharp amended theorem.

### 1. Boundary Equality $C_2 = S_2$ in Eq. `\eqref{98743cb38}`

- **Source location**: `article.tex`, line 548 (Section II, Eq. `\eqref{98743cb38}`, `arXiv:2407.19223`).
- **Note**: Section I.2 (`article.tex`, line 421) defines $\mathbb{N} = \{1, 2, 3, \dots\}$ without $0$. Equation `\eqref{98743cb38}` states $0 < C_{2n} < S_{2n}$ alongside $-C_{2n} \le C_{2n}(\nu)$ and $C_n(\nu) \le S_n$, without excluding $n = 1$. At $n = 1$,
  $$C_2 = \sum_{l=1}^{1} (-1)^{l+1} \csc\frac{\pi l}{2} = \csc\frac{\pi}{2} = 1 = S_2,$$
  so the strict inequality $C_{2n} < S_{2n}$ does not hold at $n = 1$. More generally, by the dyadic splitting identity $S_{2n} - C_{2n} = 2 S_n$, strict inequality $C_{2n} < S_{2n}$ holds precisely for $n \ge 2$ (where $S_n > 0$), while at $n = 1$ one has $S_1 = 0$ and hence $C_2 = S_2$.
- **Lean counterexample**:
  - `Papers.arxiv_2407_19223.altWatsonSum_two_eq_watsonSum_two` ([BasicProperties.lean](Papers/arxiv_2407_19223/BasicProperties.lean)): proves `altWatsonSum 2 = watsonSum 2` (both equal to `1`).
  - `Papers.arxiv_2407_19223.not_altWatsonSum_two_mul_lt_watsonSum_all` ([BasicProperties.lean](Papers/arxiv_2407_19223/BasicProperties.lean)): proves `¬ ∀ n : ℕ, 1 ≤ n → altWatsonSum (2 * n) < watsonSum (2 * n)`.
- **Amended theorems**:
  - `Papers.arxiv_2407_19223.altWatsonSum_two_mul_pos` ([BasicProperties.lean](Papers/arxiv_2407_19223/BasicProperties.lean)): proves `0 < altWatsonSum (2 * n)` for all `n ≥ 1`.
  - `Papers.arxiv_2407_19223.altWatsonSum_two_mul_le_watsonSum` ([BasicProperties.lean](Papers/arxiv_2407_19223/BasicProperties.lean)): proves the non-strict bound `altWatsonSum (2 * n) ≤ watsonSum (2 * n)` for all `n : ℕ`.
  - `Papers.arxiv_2407_19223.altWatsonSum_two_mul_lt_watsonSum` ([BasicProperties.lean](Papers/arxiv_2407_19223/BasicProperties.lean)): proves the sharp strict bound `altWatsonSum (2 * n) < watsonSum (2 * n)` for all `n ≥ 2`.

### 2. Omitted Convergence Hypotheses in Lemma 1

- **Source location**: `article.tex`, lines 925–937 (Section IV, Lemma 1, `arXiv:2407.19223`).
- **Note**: Lemma 1 asserts that under the sole hypothesis $\Re(\alpha + b - \beta) > 0$, the improper integral
  $$\int_0^\infty e^{-\alpha x}\,\frac{\cosh(\beta x)}{\cosh(b x)}\,dx$$
  converges and equals
  $$\frac{1}{4b}\left\{\Psi\!\left(\frac{3}{4}+\frac{\alpha+\beta}{4b}\right)-\Psi\!\left(\frac{1}{4}+\frac{\alpha-\beta}{4b}\right)+\Psi\!\left(\frac{3}{4}+\frac{\alpha-\beta}{4b}\right)-\Psi\!\left(\frac{1}{4}+\frac{\alpha+\beta}{4b}\right)\right\}.$$
  Because $\cosh(\beta x) = \frac{1}{2}(e^{\beta x} + e^{-\beta x})$, convergence of the improper integral as $x \to +\infty$ with $\Re(b) > 0$ requires exponential decay of both $e^{(-\alpha + \beta - b)x}$ and $e^{(-\alpha - \beta - b)x}$, i.e. both $\Re(\alpha + b - \beta) > 0$ and the symmetric condition $\Re(\alpha + b + \beta) > 0$ (as well as $\Re(b) > 0$ for the quotient and digamma argument sign in the cited Gradshteyn–Ryzhik formula 3.541.2 applied at $m = 2b$ and $\mu = b \pm \beta$ on lines 953–962). When $\Re(\alpha + b - \beta) > 0$ holds while $\Re(\alpha + b + \beta) \le 0$ (for example at $(\alpha, b, \beta) = (0, 1, -2)$, where $\alpha + b - \beta = 3 > 0$ and $b = 1 > 0$), the integrand satisfies $\cosh(-2x)/\cosh(x) = (2\cosh^2 x - 1)/\cosh x \ge 1$ on $[0, \infty)$, is not Lebesgue integrable on $(0, \infty)$, and its truncated integrals $\int_0^R e^{-\alpha x}\frac{\cosh(\beta x)}{\cosh(b x)}\,dx$ diverge to $+\infty$ as $R \to +\infty$.
- **Lean counterexample**:
  - `Papers.arxiv_2407_19223.lemma1_counterexample_not_integrable` ([FiniteSeriesAndLaplace.lean](Papers/arxiv_2407_19223/FiniteSeriesAndLaplace.lean)): proves `(0 : ℝ) < 0 + 1 - (-2) ∧ ¬ IntegrableOn (fun x ↦ Real.exp (-0 * x) * (Real.cosh (-2 * x) / Real.cosh (1 * x))) (Set.Ioi 0)`.
  - `Papers.arxiv_2407_19223.lemma1_counterexample_tendsto_atTop` ([FiniteSeriesAndLaplace.lean](Papers/arxiv_2407_19223/FiniteSeriesAndLaplace.lean)): proves `Filter.Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, Real.exp (-0 * x) * (Real.cosh (-2 * x) / Real.cosh (1 * x))) Filter.atTop Filter.atTop`.
- **Amended theorems**:
  - `Papers.arxiv_2407_19223.integral_exp_neg_mul_cosh_div_cosh_complex` ([FiniteSeriesAndLaplace.lean](Papers/arxiv_2407_19223/FiniteSeriesAndLaplace.lean)): proves the four-digamma evaluation over `ℂ` under `0 < b.re`, `0 < (α + b - β).re`, and `0 < (α + b + β).re`.
  - `Papers.arxiv_2407_19223.integral_exp_neg_mul_cosh_div_cosh_real` ([FiniteSeriesAndLaplace.lean](Papers/arxiv_2407_19223/FiniteSeriesAndLaplace.lean)): proves the corresponding four-digamma evaluation over `ℝ` under `0 < b`, `0 < α + b - β`, and `0 < α + b + β`.

## Source & Attribution

- **Title**: *On a generalization of Watson's trigonometric sum (on Dowker's sum of order one half)*
- **Author(s)**: Iaroslav V. Blagouchine
- **Copyright**: Copyright © 2024 Iaroslav V. Blagouchine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19223 (`arXiv:2407.19223v3`); DOI: https://doi.org/10.5281/zenodo.15091086; Integers (Electronic Journal of Combinatorial Number Theory), vol. 25, art. #A30, pp. 1-33, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: Formalization of all mathematical definitions, identities, inequalities, integral and series representations, enveloping asymptotic expansions, and approximation theorems (Theorems 1–8, Corollaries 1–4, Lemma 1, and Remark 1) from `article.tex` (`arXiv:2407.19223`). Six numerical plots referenced in the source (`Figs. 1–6`, `.pdf` figure files absent from the source distribution) are not formalized.
- **Repaired source statements**: Two source claims require boundary/convergence refinements documented with compiling counterexamples and amended theorems in `## Formalization Notes` (`Eq. (98743cb38)` at $n = 1$ and `Lemma 1` convergence hypotheses).
- **Stronger asymptotic error orders in Section VI**: Theorems 7 and 8 (`genWatsonSum_asymptotics_accurate_isBigO`, `genWatsonSum_asymptotics_cosecant_free_isBigO`) are proved directly to $O(n^{-5})$ via the $O(n^{-5})$ expansion of Watson's sum $S_n$ and elementary Taylor bounds on $\sin$, $\cos$, $\cot$, and $\log$, yielding the paper's $o(n^{-3})$ statements (`genWatsonSum_asymptotics_accurate`, `genWatsonSum_asymptotics_cosecant_free`) as immediate corollaries.

## Shared Mathematical Carriers

All declarations in `Papers/arxiv_2407_19223/` live inside `namespace Papers.arxiv_2407_19223` and build directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **`Mathlib`**: `Real.sin`, `Real.cos`, `Real.cot`, `Real.log`, `Real.cosh`, `Real.sinh`, `Real.Gamma`, `Real.eulerMascheroniConstant`, `harmonic`, `bernoulli`, `Polynomial.bernoulli`, `iteratedDeriv`, `riemannZeta`, `Asymptotics.IsEquivalent`, `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`, `HasSum`, `Summable`, `MeasureTheory.IntegrableOn`.
- **`TauCeti`**: `Real.digamma`, `Complex.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`), `TauCeti.integral_rpow_div_add` (`TauCeti.Analysis.SpecialFunctions.Beta`), `Real.integral_rpow_mul_exp_neg_mul_Ioi` (`TauCeti.MeasureTheory.Integral.RpowLaplace`).
- **`PaperLib`**:
  - `PaperLib.Analysis.SpecialFunctions.FermiDiracMoments`: Bose–Einstein/Fermi–Dirac half-line odd moments, Mittag–Leffler remainder for $\sinh t / (\cosh t - \cos\theta)$, higher-order cotangent–polygamma reflection, discrete Bernoulli-polynomial cosine sums, and the enveloping Fermi–Dirac hyperbolic-Poisson expansion.
  - `PaperLib.Analysis.SpecialFunctions.GaussDigamma`: boundary Abel log-sine Fourier series, discrete root-of-unity trigonometric orthogonality, Gauss's digamma theorem, Malmsten's log-Gamma identity, and hyperbolic ratio Laplace integrals.
  - `PaperLib.Analysis.SpecialFunctions.StirlingBinet`, `PaperLib.Analysis.SpecialFunctions.Polygamma`, and `PaperLib.NumberTheory.GaussSum.CotangentSum`.

## Section-to-Module Map

| Paper Section / Result | Module | Key Declarations |
| --- | --- | --- |
| Sec. I (`S_n`, `C_n(ν)`, `C_n`, `f(n,k)`, `\eqref{9348yb394y}`, `\eqref{39ufif}`), Sec. V–VI defs (`\label{93402s}`, `\label{lk7d3mf4}`–`\label{lk7d3mf5v2}`) | [Defs.lean](Papers/arxiv_2407_19223/Defs.lean) | `watsonSum`, `genWatsonSum`, `altWatsonSum`, `polyaVinogradovTrigSum`, `cotOddDeriv`, `lowerBoundTermA`, `upperBoundTermB`, `simpleApprox`, `errApproxF`, `errApproxG`, `genWatsonSum_emod`, `genWatsonSum_nat_sub`, `altWatsonSum_odd_eq_zero`, `genWatsonSum_two_mul_half`, `watsonSum_two_mul_sub_two_mul`, `polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin` |
| Sec. I–II (`\eqref{89ybwetv3}`, `\eqref{89ybwetv3b}`, `\eqref{08undx3409}`, `\eqref{98743cb38}`, `\eqref{3984ycbf34y}`–`\eqref{i56vg23543}`, Thm. 2 Eq. 1) | [BasicProperties.lean](Papers/arxiv_2407_19223/BasicProperties.lean) | `sum_csc_sq_add_pi_mul_div`, `sum_csc_sq_pi_mul_div`, `hasSum_polyaVinogradovTrigSum`, `genWatsonSum_add_one`, `genWatsonSum_eq_watsonSum_sub_two_sum_cot`, `altWatsonSum_two_mul_pos`, `altWatsonSum_two_mul_le_watsonSum`, `altWatsonSum_two_mul_lt_watsonSum`, `sum_genWatsonSum_sq_Icc`, `sum_genWatsonSum_mul_log_sin`, `sum_genWatsonSum_mul_log_Gamma`, `sum_genWatsonSum_mul_digamma` |
| Sec. III (Theorem 1 `\label{jh97yb876vb}`, `\eqref{hd2893dh2}`, `\eqref{9034dyh3y4r}`, `\eqref{08u4nvc38}`, Fermi–Dirac decomposition) | [IntegralRepresentations.lean](Papers/arxiv_2407_19223/IntegralRepresentations.lean) | `genWatsonSum_eq_integral_unit`, `genWatsonSum_eq_integral_cosh_sub`, `genWatsonSum_eq_cot_sub_integral_cosh`, `altWatsonSum_two_mul_eq_integral_cosh`, `genWatsonSum_eq_neg_log_sub_fermiDirac` |
| Sec. IV–V (Theorem 2 Eqs. 2–4 `\label{iuo4ycn39}`, Lemma 1 `\label{8743ctb23478}` + counterexample, Cesàro limits, `\eqref{675v67v}`, `\eqref{9834yc20398}`, `\label{iuoyh9}` convergence rate) | [FiniteSeriesAndLaplace.lean](Papers/arxiv_2407_19223/FiniteSeriesAndLaplace.lean) | `genWatsonSum_eq_watsonSum_sub_two_sum_sin_sq`, `genWatsonSum_eq_neg_watsonSum_add_two_sum_cos_sq`, `genWatsonSum_eq_watsonSum_sub_cot_sum`, `integral_exp_neg_mul_cosh_div_cosh_complex`, `lemma1_counterexample_not_integrable`, `tendsto_cesaro_cos`, `tendsto_cesaro_sin`, `tendsto_sum_sin_div_sub_one`, `hasSum_sin_div_sq_sub_one`, `digammaDiffTerm_isEquivalent` |
| Sec. IV (Theorem 3 `\label{iuoyh9}`, Poisson-sine expansion) | [InfiniteSeries.lean](Papers/arxiv_2407_19223/InfiniteSeries.lean) | `sum_exp_neg_mul_sin_eq`, `hasSum_exp_neg_mul_sin`, `summable_norm_genWatsonSum_digamma_series`, `genWatsonSum_digamma_coeff_isEquivalent`, `hasSum_genWatsonSum_digamma_series`, `genWatsonSum_eq_tsum_digamma` |
| Sec. V Remark 1 (`\label{9843yndc3894}` for $S_n$) & Sec. VI `errApproxF` enveloping bounds (`\eqref{98432fny89}`, `\eqref{894cb937832x}`) | [WatsonAsymptotics.lean](Papers/arxiv_2407_19223/WatsonAsymptotics.lean) | `watsonSum_eq_integral_unit`, `watsonSum_eq_log_euler_sub_binet_fermiDirac`, `exists_watsonSum_expansion`, `watsonSum_asymptotics`, `watsonSum_asymptotics_order_five`, `exists_errApproxF_enveloping`, `errApproxF_pos`, `errApproxF_lt`, `errApproxF_gt_two_term` |
| Sec. V–VI (Theorem 4 `\label{ejbhw08}`, Theorem 5 `\label{ejbhw082}`, Corollaries 1–4 `\label{ejbhw08v2}`) | [Asymptotics.lean](Papers/arxiv_2407_19223/Asymptotics.lean) | `cotOddDeriv_eq_polygamma`, `cotOddDeriv_eq_bernoulli_sum`, `cotOddDeriv_neg`, `exists_genWatsonSum_expansion`, `exists_genWatsonSum_expansion_zeta`, `sign_expansion_term`, `genWatsonSum_bounds`, `altWatsonSum_two_mul_bounds`, `genWatsonSum_isEquivalent_seq`, `genWatsonSum_isEquivalent_fixed`, `altWatsonSum_two_mul_asymptotics`, `altWatsonSum_two_mul_asymptotics_four_terms`, `tendsto_genWatsonSum_six_mul_left`, `tendsto_genWatsonSum_six_mul_right` |
| Sec. VI (`\eqref{68v76ugi}`, `\eqref{8uyb098yb}`, Theorems 6–8 `\label{lk7d3mf4}`, concrete witnesses) | [Approximations.lean](Papers/arxiv_2407_19223/Approximations.lean) | `exists_genWatsonSum_three_term_expansion`, `upperBoundTermB_gap_asymptotics`, `genWatsonSum_asymptotics_cosecant_free_isBigO`, `genWatsonSum_asymptotics_cosecant_free`, `genWatsonSum_asymptotics_accurate_isBigO`, `genWatsonSum_asymptotics_accurate`, `simpleApprox_isEquivalent`, `genWatsonSum_sub_simpleApprox_isEquivalent`, `tendsto_abs_genWatsonSum_sub_simpleApprox_atTop`, `not_tendsto_genWatsonSum_sub_simpleApprox_zero` |
| Root package re-export | [../arxiv-2407.19223.lean](Papers/arxiv_2407_19223/) | Public re-export of all 8 modules |
