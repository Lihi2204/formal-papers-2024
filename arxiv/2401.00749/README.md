# Properties of the Generalized Inverse Gaussian with Applications to Monte Carlo Simulation and Distribution Function Evaluation (`arXiv:2401.00749v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Víctor Peña and Michael Jauch's paper on continuous inverse Gaussian scale-location mixtures, data-augmented Gibbs sampling, half-integer order recursions, and exact distribution function evaluation for the generalized inverse Gaussian ($\mathrm{GIG}$) distribution.

- **Status & Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero custom axioms and zero `sorry`s.
- **Scope**: Formalizes all mathematical definitions, propositions (`prop:mixt1`, `prop:cond`, `prop:geo`, `prop:mixt2`, `prop:CDF`), algorithms (`alg:gibbs`, `alg:rgig.half`, `alg:CDF`), and appendix derivations (Appendices A.1–A.2 and B.1–B.3, corresponding to Sections 1–4 in the authors' appendix roadmap) in `arXiv:2401.00749v3`, together with compiling counterexamples for five source discrepancies in `## Formalization Notes`. Numerical simulation experiments and runtime comparison tables/figures (Section 3 and Appendix B.4, Section 5 in the authors' appendix roadmap) are empirical benchmarks and are not formalized.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`output.tex`, `arXiv:2401.00749v3`) of Víctor Peña and Michael Jauch, *Properties of the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution function evaluation*, together with the adjusted formulations used in the formalization and compiling counterexamples in `Papers/arxiv_2401_00749/ErrataWitnesses.lean`.

### 1. Foster–Lyapunov Drift Proof in Proposition 3 (`prop:geo`, Appendix A.1, lines 415–508)

Four related issues occur in the proof of geometric ergodicity in Appendix A.1:

- **1a. Omitted parameter interval $(-1/2, 1/2]$ (line 419)**: The proof states that it considers $p < -1/2$ and $p > 1/2$ separately (in addition to noting $p = -1/2$ gives exact independent draws), omitting the nonempty interval $p \in (-1/2, 1/2]$. The linear drift proof for $p > -1/2$ applies uniformly for all $p > -1/2$, including $p \in (-1/2, 1/2]$.
  - *Counterexample*: `erratum_1a_geo_omitted_interval` (witnessed by $p = 0$).
- **1b. Missing factor of $9$ and $b^2$ in the $p < -1/2$ drift constants (lines 456 and 469)**: For $Y \mid X = x \sim \mathrm{Gamma}(-(p + 1/2), x)$ with $g(y) = 1 + \beta (y - \mu)^2$ and $\mu = 3(1/2 - p)/(2b)$, completing the square yields
  $$\mathbb{E}[g(Y) \mid X = x] = 1 + \frac{9\beta(1/2 - p)}{4b^2} + \beta(p^2 - 1/4)\left(\frac{1}{x} - \frac{3}{2b}\right)^2,$$
  whereas line 456 omits the factor $9$ in the constant term. Furthermore, requiring $\beta(p^2 - 1/4)/\alpha < 1$ and $\alpha^2 / (b^2 \beta) < 1$ (since the $X$-step quadratic factor is $\alpha/b^2$, not $\alpha/b$) restricts $\beta$ to $(\alpha^2 / b^2, \alpha / (p^2 - 1/4))$, which is nonempty whenever $0 < \alpha < b^2 / (p^2 - 1/4)$. Line 469 writes $(\alpha^2 / b, \alpha / (p^2 - 1/4))$, which can be empty under all standing assumptions (for example, $p = -3/2$, $b = 2$, $\alpha = 1$ gives $(1/2, 1/2) = \emptyset$, whereas the corrected interval is $(1/4, 1/2)$).
  - *Counterexamples*: `erratum_1b_geo_neg_interval_empty` and `erratum_1b_geo_neg_missing_factor_nine`.
- **1c. Missing square on $a$ in the $p > -1/2$ condition (lines 477 and 484–486)**: For $X \mid Y = y \sim \mathrm{InvGauss}(\sqrt{(b + 2y)/a}, b + 2y)$ with $f(x) = 1 + \alpha(x - 1/(2a))^2$ and $g(y) = 1 + \beta(y - \mu)^2$, bounding $2\alpha(y - \mu)/a \le \gamma g(y)$ in the drift step requires $\beta > \alpha^2 / (\gamma^2 a^2)$ (as used on line 486), whereas line 477 omits the square on $a$ and writes $\beta > \max[\alpha^2 / (\gamma^2 a), \alpha / (p + 1/2)^2]$. When $0 < a < 1$, the printed line-477 hypothesis does not imply the line-484 drift inequality (witnessed by $a = 1/2, b = 1, \gamma = 1/2, \alpha = 1, p = 1/2, \beta = 10, y = 7/5$).
  - *Counterexamples*: `erratum_1c_geo_pos_a_squared_omitted` and `erratum_1c_geo_pos_drift_failure`.
- **1d. Unboundedness of the $p > -1/2$ quadratic Lyapunov function (lines 497–500)**: In the $p > -1/2$ case, the proof asserts that
  $$Q(x) = \beta(p + 1/2) x^2 + \bigl[\beta(p + 1/2)^2 - \alpha\bigr]\left(x - \frac{1}{2a}\right)^2$$
  is bounded above by a constant $c_0 > 0$ when $\beta > \alpha / (p + 1/2)^2$. Because $\beta(p + 1/2) > 0$ and $\beta(p + 1/2)^2 - \alpha > 0$, both quadratic coefficients are strictly positive, so $Q(x) \to +\infty$ as $x \to +\infty$ for every valid parameter tuple. The formalization repairs the $p > -1/2$ drift proof (`satisfiesUnivariateDrift_gibbsPosYKernel`) using the linear Lyapunov function $V(y) = 1 + y$.
  - *Counterexamples*: `posCase_quad_unbounded` and `erratum_1d_geo_pos_quadratic_unbounded`.

### 2. Swapped Shape Parameter at $p = -1/2$ in Algorithm 1 (`alg:gibbs`, Appendix A.2, line 611)

At $p = -1/2$, Algorithm 1 specifies drawing $X \sim \mathrm{InvGauss}(\sqrt{b/a}, a)$, whereas $\mathrm{GIG}(-1/2, a, b) = \mathrm{InvGauss}(\sqrt{b/a}, b)$ (Section 1, line 53, and Section 2, line 123). Under the printed parameter $a$ instead of $b$, the resulting variance is $b^{3/2} / a^{5/2}$ rather than $\sqrt{b / a^3}$; the two laws coincide if and only if $a = b$. The formalization uses $\mathrm{InvGauss}(\sqrt{b/a}, b)$ in `algGibbsLaw`.

- *Counterexamples*: `algGibbs_neg_one_half_erratum`, `erratum_2_alg1_neg_one_half_shape`, and `erratum_2_alg1_neg_one_half_iff`.

### 3. Swapped Shape Parameter at $p = 1/2$ in Algorithm 3 (`alg:CDF`, Appendix A.2, line 659)

At $p = 1/2$, Algorithm 3 states the base case $F_{\mathrm{GIG}}(x \mid 1/2, a, b) = 1 - F_{\mathrm{IG}}(1/x \mid \sqrt{a/b}, b)$. By reciprocity ($X \sim \mathrm{GIG}(1/2, a, b) \iff X^{-1} \sim \mathrm{GIG}(-1/2, b, a) = \mathrm{InvGauss}(\sqrt{a/b}, a)$), the second parameter of the inverse Gaussian must be $a$, not $b$. The formalization uses `inverseGaussianMeasure (Real.sqrt (a / b)) a` in `pgigHalf` and `cdf_gigMeasure_one_half`.

- *Counterexamples*: `erratum_3_alg3_one_half_shape` and `erratum_3_alg3_one_half_cdf_exists`.

### 4. Missing Factor of $\eta^2$ in the $(\omega, \eta)$ Mixture Mean for $p < -1/2$ (Appendix B.2, lines 747 and 783; Section 3.2 in the authors' appendix roadmap)

Under the reparametrization $\omega = \sqrt{ab}$, $\eta = \sqrt{b/a}$ (so $a = \omega / \eta$ and $b = \omega \eta$), the inverse Gaussian conditional mean $\sqrt{b / (a + 2y)}$ for $p < -1/2$ evaluates to
$$\sqrt{\frac{\omega \eta}{\omega / \eta + 2y}} = \sqrt{\frac{\omega \eta^2}{\omega + 2 \eta y}}.$$
Appendix B.2 (lines 747 and 783) omits the square on $\eta$ in the numerator, writing $\sqrt{\omega \eta / (\omega + 2 \eta y)}$. For $(p, \omega, \eta) = (-3/2, 1, 4)$, the printed mixture has expectation strictly less than $2$, whereas $\mathrm{GIG}(-3/2, 1/4, 4)$ has expectation $2$. The formalization uses $\sqrt{\omega \eta^2 / (\omega + 2 \eta y)}$ in `gigAltPDFReal_eq_integral_invGauss_neg` and `mixtAltNegCondXKernel`.

- *Counterexamples*: `erratum_4_reparam_missing_eta_square_mean` and `erratum_4_reparam_missing_eta_square_mixture`.

### 5. Swapped Parameters $a$ and $b$ in the Zhang–Reiter (2022) Joint Density and Conditionals (Appendix B.3, lines 843–866; Section 4 in the authors' appendix roadmap)

In Appendix B.3, the joint density proportional to $\exp(-b y / 2) \, x^{p - 1} \exp(-a / (2x)) \mathbf{1}_{\{0 < x < y\}}$ (line 843) and the corresponding full conditionals $X \mid Y = y \sim \mathrm{TInvGamma}(-p, a/2, 0, y)$ (line 857) and $Y \mid X = x \sim \mathrm{TExp}(b/2, x, \infty)$ (line 865) have $a$ and $b$ transposed relative to $\mathrm{GIG}(p, a, b) \propto x^{p - 1} \exp(-(a x + b / x) / 2)$: integrating out $y > x$ in the printed formula gives marginal $\mathrm{GIG}(p, b, a)$ instead of $\mathrm{GIG}(p, a, b)$. The aligned joint density proportional to $\exp(-a y / 2) \, x^{p - 1} \exp(-b / (2x)) \mathbf{1}_{\{0 < x < y\}}$ yields $Y \mid X = x \sim \mathrm{TExp}(a/2, x, \infty)$ and $X \mid Y = y \sim \mathrm{TInvGamma}(-p, b/2, 0, y)$ with marginal $X \sim \mathrm{GIG}(p, a, b)$ (`zrJointMeasure`, `zrCondY_ae_eq`, `zrCondX_ae_eq`).

- *Counterexamples*: `zrPaperJointMeasure_marginal_fst`, `erratum_5_zr_swapped_parameters`, and `erratum_5_zr_swapped_conditionals`.

## Source & Attribution

- **Title**: *Properties of the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution function evaluation*
- **Author(s)**: Victor Peña, Michael Jauch
- **Copyright**: Copyright © 2024 Victor Peña, Michael Jauch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00749 (`arXiv:2401.00749v3`); arXiv stat.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2401_00749.lean`: Root module re-exporting all ten modules in `namespace Papers.arxiv_2401_00749`.
- `Papers/arxiv_2401_00749/Basic.lean`: $\mathrm{GIG}$ boundary families ($b = 0$ Gamma, $a = 0$ inverse gamma, $p = \pm 1/2$ inverse Gaussian), reciprocity $X^{-1} \sim \mathrm{GIG}(-p, b, a)$, half-integer modified Bessel identities, and the $(\omega, \eta)$ scale-shape reparametrization (Sections 1, 1.1, 3, and Appendix B.1 / roadmap Section 3.1).
- `Papers/arxiv_2401_00749/InverseGaussianMixture.lean`: Continuous inverse Gaussian mixture representations for $p < -1/2$ and $p > -1/2$ (Proposition 1), Gamma full conditionals and kernel disintegration (Proposition 2), and the 2-block and 3-block Normal–$\mathrm{GIG}$ posterior example (Section 2).
- `Papers/arxiv_2401_00749/HalfIntegerRecursion.lean`: Additive exponential decomposition $X \stackrel{d}{=} Y + E$ for $p > 1$ (Proposition 4), upper-incomplete-gamma $\mathrm{CDF}$ recurrence (Proposition 5), exact half-integer sampler `rgigHalfMeasure` (Algorithm 2), and exact bottom-up dynamic-programming $\mathrm{CDF}$ evaluator `pgigHalf` (Section 3 and Appendix A.2, Algorithms 2–3).
- `Papers/arxiv_2401_00749/GibbsSampler.lean`: Positive half-line Markov kernels for the two-component data-augmented Gibbs sampler, invariant distributions, and Algorithm 1 (`algGibbsLaw`, Section 2 and Appendix A.2).
- `Papers/arxiv_2401_00749/GibbsDriftMinorization.lean`: Inverse Gaussian reciprocal moments, Foster–Lyapunov drift inequalities for $p < -1/2$ (quadratic) and $p > -1/2$ (repaired linear Lyapunov function), unboundedness of the paper's $p > -1/2$ quadratic (`posCase_quad_unbounded`), and one-step Doeblin minorization on bounded sublevel sets (Appendix A.1).
- `Papers/arxiv_2401_00749/GibbsConvergence.lean`: Quantitative geometric total-variation convergence rates via Rosenthal's coupling theorem for the $Y$-marginal, $X$-marginal, joint $(X, Y)$ chain, and Algorithm 1 sampler (Proposition 3 and Appendix A.1).
- `Papers/arxiv_2401_00749/ReparamPropositions.lean`: Reparametrized $(\omega, \eta)$ versions of Propositions 1, 2, 4, and 5 with the repaired $p < -1/2$ inverse Gaussian mean $\sqrt{\omega \eta^2 / (\omega + 2 \eta y)}$ (Appendix B.2 / roadmap Section 3.2).
- `Papers/arxiv_2401_00749/TruncatedDistributions.lean`: Right-truncated inverse gamma ($\mathrm{TInvGamma}$) and left-truncated exponential ($\mathrm{TExp}$) densities, normalizing constants, and probability measures (Appendix B.3 / roadmap Section 4).
- `Papers/arxiv_2401_00749/ZhangReiterGibbs.lean`: Joint distribution, full conditionals, and $p > 0$ inversion property of the Zhang–Reiter (2022) data-augmented Gibbs sampler, together with marginal analysis of the printed swapped-parameter formula (Appendix B.3 / roadmap Section 4).
- `Papers/arxiv_2401_00749/ErrataWitnesses.lean`: Compiling genuine-carrier counterexamples and sharp characterizations for all five formalization notes documented in `## Formalization Notes`.

## Paper-to-Lean Correspondence

| Source Location (`arXiv:2401.00749v3`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 & 1.1: $\mathrm{GIG}$ density, Gamma / InvGamma limits, $p = \pm 1/2$, reciprocity | `gigPDFReal_eq_rpow_div`, `gigKernel_zero_right_eq_mul_gammaPDFReal`, `gigKernel_zero_left_eq_mul_inverseGammaPDFReal`, `gigMeasure_neg_one_half`, `gigMeasure_one_half`, `hasLaw_inv_gigMeasure` |
| Section 2, Proposition 1 (`prop:mixt1`) | `gigPDFReal_eq_integral_invGauss_neg`, `isProbabilityMeasure_mixtNegMeasure`, `gibbsNegXCondY_comp_mixtNegIoi`, `gigPDFReal_eq_integral_invGauss_pos`, `isProbabilityMeasure_mixtPosMeasure`, `gibbsPosXCondY_comp_mixtPosIoi` |
| Section 2, Proposition 2 (`prop:cond`) | `condKernel_mixtNeg_ae_eq`, `condKernel_mixtPos_ae_eq`, `mixtNeg_compProd_swap_eq`, `mixtPos_compProd_swap_eq` |
| Section 2: Normal–$\mathrm{GIG}$ posterior conditionals | `normalGig_cond_mu_ae_eq`, `normalGig_cond_sigmaSq_ae_eq`, `normalGigAugNeg_marginal_eq`, `normalGigAugPos_marginal_eq` |
| Section 2 & Appendix A.1, Proposition 3 (`prop:geo`) | `gibbsNegYKernel_tvDist_le`, `gibbsNegXKernel_tvDist_le`, `gibbsNegJointKernel_tvDist_le`, `gibbsPosYKernel_tvDist_le`, `gibbsPosXKernel_tvDist_le`, `gibbsPosJointKernel_tvDist_le` |
| Appendix A.2, Algorithm 1 (`alg:gibbs`) | `algGibbsLaw`, `algGibbsLaw_tvDist_le`, `tendsto_tvDist_algGibbsLaw` |
| Section 3, Proposition 4 (`prop:mixt2`) | `gigPDFReal_eq_integral_truncExp`, `gigMeasure_eq_map_add_expMeasure`, `hasLaw_add_exp_of_gigMix` |
| Appendix A.2, Algorithm 2 (`alg:rgig.half`) | `rgigHalfMeasure`, `rgigHalfMeasure_eq_gigMeasure` |
| Section 3, Proposition 5 (`prop:CDF`) | `cdf_gigMeasure_recurrence`, `cdf_gigMeasure_halfInt_recurrence` |
| Appendix A.2, Algorithm 3 (`alg:CDF`) | `pgigHalf`, `pgigHalf_eq_cdf` |
| Appendix B.1 (roadmap Section 3.1): $(\omega, \eta)$ reparametrization & scale invariance | `gigOmega`, `gigEta`, `gigParamA`, `gigParamB`, `gigAltMeasure_eq_map_mul`, `hasLaw_gigMeasure_of_scale` |
| Appendix B.2 (roadmap Section 3.2): $(\omega, \eta)$ Propositions 1, 2, 4, 5 | `gigAltPDFReal_eq_integral_invGauss_neg`, `gigAltPDFReal_eq_integral_invGauss_pos`, `condKernel_mixtAltNeg_ae_eq`, `condKernel_mixtAltPos_ae_eq`, `gigAltMeasure_eq_map_add_expMeasure`, `cdf_gigAltMeasure_recurrence` |
| Appendix B.3 (roadmap Section 4): Zhang–Reiter (2022) Gibbs sampler | `tInvGammaMeasure`, `tExpMeasure`, `zrJointMeasure`, `zrCondY_ae_eq`, `zrCondX_ae_eq`, `hasLaw_inv_fst_zrJointMeasure` |
