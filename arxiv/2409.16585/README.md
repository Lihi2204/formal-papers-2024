# Is Speckle Noise More Challenging to Mitigate Than Additive Noise? (`arXiv:2409.16585`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the nonparametric minimax rates, three-regime speckle-vs-additive risk comparisons, and proof infrastructure of Reihaneh Malekian, Hao Xing, and Arian Maleki, *"Is Speckle Noise More Challenging to Mitigate Than Additive Noise?"* (`arXiv:2409.16585`, *IEEE Transactions on Information Theory*, 2025).

## Source & Attribution

- **Title**: *Is speckle noise more challenging to mitigate than additive noise?*
- **Author(s)**: Reihaneh Malekian, Hao Xing, Arian Maleki
- **Copyright**: Copyright © 2025 Reihaneh Malekian, Hao Xing, Arian Maleki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16585 (`arxiv:2409.16585v2`); DOI: https://doi.org/10.1109/tit.2025.3578430; IEEE Transactions on Information Theory (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article (`ex_article_ReviewPhase2.tex` and `ex_shared.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv_2409_16585/`, `namespace Papers.arxiv_2409_16585`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_16585.lean` | Root umbrella re-exporting all 10 paper submodules. |
| `Papers/arxiv_2409_16585/Model.lean` | Equispaced design points `gridPoint`, Hölder classes `holderClass` and `boundedHolderClass`, Gaussian speckle and additive product measures `speckleSampleMeasure` and `additiveSampleMeasure`, Radon–Nikodym likelihood ratios `rnDeriv_speckleSampleMeasure_ae` and `rnDeriv_speckleSampleMeasure_const_one_ae`, minimax risks `speckleMinimaxRiskL2`, `speckleMinimaxRiskLInf`, `additiveMinimaxRiskL2`, and `additiveMinimaxRiskLInf`, noise monotonicity (`\label{lem:risk:monotonicity}` for all four risks), Orlicz norm identities, and non-i.i.d. Berry–Esseen bridges. |
| `Papers/arxiv_2409_16585/BumpAndHypotheses.lean` | Smooth bump predicate `IsBasicFunction` and explicit `C^\infty` bump `basicBump`, rescaled bump regularity `rescaledBump_mem_holderClass`, Gilbert–Varshamov hypercube family `hypercubePerturbedFn` and `hypercubePerturbedFn_mem_boundedHolderClass`, single-bump hypotheses `singleBumpHypothesis`, core-average reductions, and Riemann-sum moment bounds. |
| `Papers/arxiv_2409_16585/SpeckleLowerL2.lean` | Speckle `L^2` likelihood-ratio lower-tail bound `likelihoodRatio_speckle_l2_prob_gt` and uniform `L^2` minimax lower bounds `speckleMinimaxRiskL2_lower_uniform`, `speckleMinimaxRiskL2_toReal_lower_uniform`, and `speckleMinimaxRiskL2_lower_atTop`. |
| `Papers/arxiv_2409_16585/SpeckleUpperL2.lean` | Clamped local-polynomial estimator `speckleLpeEstimator`, `L^2` upper bound `speckleMinimaxRiskL2_upper_uniform`, variance-rescaling pushforward `map_div_generalSpeckleGenerator_eq_speckleSampleMeasure`, combined two-sided minimax rate `speckleMinimaxRiskL2_isTheta`, `[0, 1]` `holderClass` derivative and product closure, supremum Berry–Esseen `sSup_berryEsseen_non_iid_kappa_fin`, and heterogeneous sub-exponential Bernstein `bernstein_orliczPsi1_heterogeneous_tail`. |
| `Papers/arxiv_2409_16585/SpeckleUpperLInfty.lean` | Sub-exponential residual norm bounds `speckle_subexp_three_terms` and `speckle_subexp_terms_of_boundedHolder`, clamped estimator `speckleLpeEstimatorLInf`, micro-grid score discretization, Bernstein tail integration, and asymptotic `L^\infty` upper bound `speckleMinimaxRiskLInf_upper_of_isLittleO`. |
| `Papers/arxiv_2409_16585/SpeckleLowerLInfty.lean` | Bandwidth `speckleDeltaLInf`, `L^\infty` likelihood-ratio lower-tail bound `likelihoodRatio_speckle_linf_prob_gt`, `L^\infty` minimax lower bounds, and combined two-sided minimax rate `speckleMinimaxRiskLInf_isTheta`. |
| `Papers/arxiv_2409_16585/ClassicalAdditive.lean` | Additive local-polynomial estimator `additiveLpeEstimator`, uniform bias and variance bounds `additiveLpe_bias_var_bounds`, and uniform/asymptotic `L^2` minimax bounds `additiveMinimaxRiskL2_uniform_bounds`, `additiveMinimaxRiskL2_bounds`, and `additiveMinimaxRiskL2_isTheta` (`\label{mimimax error for the classical additive noise model}`, `L^2` part). |
| `Papers/arxiv_2409_16585/ClassicalAdditiveLInfty.lean` | Additive `L^\infty` multi-bump Fano lower bound, Gaussian score concentration upper bound, and repaired two-sided minimax rate `additiveMinimaxRiskLInf_bounds` and `additiveMinimaxRiskLInf_isTheta` (`\label{mimimax error for the classical additive noise model}` / `\label{eq:addtive:minimax:2}`, `L^\infty` part). |
| `Papers/arxiv_2409_16585/RegimeComparison.lean` | Strong, medium, and weak additive noise regime comparisons between `R_2` / `R_\infty` and `\tilde{R}_2` / `\tilde{R}_\infty` (`L88`, `L258–273`, `L302`), general speckle variance-scaling minimax equivalences `generalSpeckleMinimaxRiskL2_eq_speckleMinimaxRiskL2` and `generalSpeckleMinimaxRiskLInf_eq_speckleMinimaxRiskLInf`, Appendix A sign/modulus non-identifiability, and paper-namespace bridges. |
| `Papers/arxiv_2409_16585/Counterexamples.lean` | Public `0`-`sorry` counterexamples (`namespace Papers.arxiv_2409_16585.Counterexamples`) on the shared paper carriers for all 10 items in `## Formalization Notes`. |

### Companion `PaperLib/` Modules

- `PaperLib/Analysis/Holder/IntervalHolder.lean`: interval `\beta`-Hölder predicate `Real.IsBetaHolderOn`, uniform intermediate derivative bounds, Leibniz product closure, affine bump rescaling, and smooth compactly supported bump `Real.normalizedSmoothBump`.
- `PaperLib/InformationTheory/Coding/BinaryGilbertVarshamov.lean`: binary Gilbert–Varshamov hypercube packing for `\label{GV}`.
- `PaperLib/Probability/GaussianTail/WeightedChiSquared.lean`: Laurent–Massart weighted chi-squared upper and lower exponential tail inequalities for `\label{lM}`.
- `PaperLib/Statistics/HighDimensional/LikelihoodFano.lean`: Tsybakov Theorem 2.5(iii) likelihood-ratio multi-hypothesis minimax lower bound for `\label{thm1}`.
- `PaperLib/Statistics/Nonparametric/LocalPolynomial.lean`: normalized 1D boxcar local-polynomial Gram matrix `ProbabilityTheory.equispacedRectGramMatrix`, weights `ProbabilityTheory.equispacedRectWeight`, and uniform Taylor–Hölder bias bound.

## Source-to-Lean Theorem Correspondence

| Source Item (`ex_article_ReviewPhase2.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Remark (`\label{remark: scaling}`, `L130–137`) | `Papers.arxiv_2409_16585.generalSpeckleMinimaxRiskL2_eq_speckleMinimaxRiskL2`, `Papers.arxiv_2409_16585.generalSpeckleMinimaxRiskLInf_eq_speckleMinimaxRiskLInf`, `Papers.arxiv_2409_16585.map_div_generalSpeckleGenerator_eq_speckleSampleMeasure` |
| Theorem (`\label{mimimax error for the classical additive noise model}` / `\label{eq:addtive:minimax:2}`, `L177–194`) | `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_bounds`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isTheta`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_bounds`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isTheta` |
| Theorem (`\label{l_2}` / `\label{current bounds}`, `L249–254`) | `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_uniform_bounds`, `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_bounds`, `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta` |
| Section 2.1 Regime Comparisons (`L88`, `L258–273`) | `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta_of_strong_noise`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isTheta_of_strong_noise`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_strong_noise`, `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta_additiveMinimaxRiskL2_of_medium_noise`, `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta_of_weak_noise`, `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta_zero_of_weak_noise`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_weak_noise` |
| Theorem (`\label{l_infty}`, `L294–300`) | `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_bounds`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta` |
| Section 2.2 Regime Comparisons (`L302`) | `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta_of_strong_noise`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isTheta_of_strong_noise`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_strong_noise`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta_additiveMinimaxRiskLInf_of_medium_noise`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta_of_weak_noise`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta_zero_of_weak_noise`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_weak_noise` |
| Lemma (`\label{lem:risk:monotonicity}`, `L322–324`) | `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_mono`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_mono`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_mono`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_mono` |
| Lemma (`\label{basic properties of subgau and subexp}`, `L375–384`) | `Papers.arxiv_2409_16585.standardNormal_orliczPsi2_bound`, `Papers.arxiv_2409_16585.orliczPsiNorm_one_sq_eq`, `Papers.arxiv_2409_16585.orliczPsiNorm_one_mul_le_of_finite`, `Papers.arxiv_2409_16585.orliczPsiNorm_one_sub_integral_le`, `Papers.arxiv_2409_16585.orliczPsiNorm_two_sub_integral_le` |
| Lemma (`\label{lM}`, `L392–399`) | `Papers.arxiv_2409_16585.laurentMassart_chiSq_strict_tails`, `Papers.arxiv_2409_16585.laurentMassart_chiSq_weak_tails` |
| Lemma (`\label{berstein's inequality for sub-exponential distribution}`, `L401–408`) | `Papers.arxiv_2409_16585.bernstein_orliczPsi1_heterogeneous_tail`, `Papers.arxiv_2409_16585.bernstein_orliczPsi1_centered_tail` |
| Lemma (`\label{BE}`, `L412–417`) | `Papers.arxiv_2409_16585.sSup_berryEsseen_non_iid_kappa_fin`, `Papers.arxiv_2409_16585.berryEsseen_non_iid_kappa_fin` |
| Lemma (`\label{GV}`, `L424–428`) | `Papers.arxiv_2409_16585.exists_gv_hypercube_family_eighth`, `Papers.arxiv_2409_16585.exists_gv_hypercube_family` |
| Lemma (`\label{lem: all derivatives}`, `L447–449`) | `Papers.arxiv_2409_16585.exists_holderClass_iteratedDerivWithin_bound` |
| Lemma (`\label{lem: product is holder}`, `L518–520`) | `Papers.arxiv_2409_16585.exists_holderClass_mul` |
| Definition (`\label{def:basicfunction}`, `L557–567`) | `Papers.arxiv_2409_16585.IsBasicFunction`, `Papers.arxiv_2409_16585.basicBump`, `Papers.arxiv_2409_16585.isBasicFunction_basicBump` |
| Lemma (`\label{thm1}`, `L601–608`) | `Papers.arxiv_2409_16585.tsybakov_fano_likelihoodRatio_lower` |
| Lemma (`\label{f and f^2 holder}`, `L624–626`) | `Papers.arxiv_2409_16585.rescaledBump_mem_holderClass`, `Papers.arxiv_2409_16585.rescaledBump_sq_mem_holderClass` |
| Lemma (`\label{belonging}`, `L649–651`) | `Papers.arxiv_2409_16585.hypercubePerturbedFn_mem_boundedHolderClass`, `Papers.arxiv_2409_16585.singleBumpHypothesis_mem_boundedHolderClass` |
| Lemma (`\label{lem:likelihoodratio}`, `L668–678`) | `Papers.arxiv_2409_16585.likelihoodRatio_speckle_l2_prob_gt` |
| Proposition (`\label{basic properties of W}`, `L1026–1036`) | `Papers.arxiv_2409_16585.localPolynomial_rectWeight_properties` |
| Lemma (`\label{lem:likelihoodratio2}`, `L1145–1149`) | `Papers.arxiv_2409_16585.likelihoodRatio_speckle_linf_prob_gt` |
| Lemma (`\label{lem:proof:subexp}`, `L1445–1447`) | `Papers.arxiv_2409_16585.speckle_subexp_three_terms`, `Papers.arxiv_2409_16585.speckle_subexp_terms_of_boundedHolder` |
| Appendix A (`\label{app:model_justification}`, `L1573–1598`) | `Papers.arxiv_2409_16585.speckleSampleMeasure_neg`, `Papers.arxiv_2409_16585.sub_half_mem_holderClass_of_one_lt`, `Papers.arxiv_2409_16585.abs_sub_half_notMem_holderClass_of_one_lt`, `Papers.arxiv_2409_16585.speckleSampleMeasure_sub_half_eq_abs_sub_half`, `Papers.arxiv_2409_16585.speckle_nonidentifiability_sub_half_l2_lower` |
| Lemma (`\label{lem:tsybakov:result}`, `L1728–1736`) | `Papers.arxiv_2409_16585.additiveLpe_bias_var_bounds`, `Papers.arxiv_2409_16585.additiveLpe_bias_sq_le`, `Papers.arxiv_2409_16585.additiveLpe_variance_le` |

## Formalization Notes

Every item below records a mathematical discrepancy in `ex_article_ReviewPhase2.tex` under the paper's standing assumptions, pairs it with a compiled public `0`-`sorry` counterexample on the shared paper carriers in `Papers/arxiv_2409_16585/Counterexamples.lean`, and points to the repaired theorem proved under standard Lean axioms. (In addition, the repeated `\tilde{R}_\infty` typo in Lemma `\label{lem:risk:monotonicity}` at `ex_article_ReviewPhase2.tex:323`—proved for `\tilde{R}_2` at `ex_article_ReviewPhase2.tex:364`—is covered by proving all four monotonicity theorems `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_mono`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_mono`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_mono`, and `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_mono`.)

### 1. Upper Bound `\mathfrak{h} < 1` in `\Sigma_{\mathfrak{h}}(\beta, L)` (`ex_article_ReviewPhase2.tex:152`, `ex_article_ReviewPhase2.tex:177`, `ex_article_ReviewPhase2.tex:252`, `ex_article_ReviewPhase2.tex:295`)

- **Compiled statement**: Line `ex_article_ReviewPhase2.tex:152` defines `\Sigma_{\mathfrak{h}}(\beta, L) = \{f \in \Sigma(\beta, L) : \mathfrak{h} \le f(x) \le 1\}` assuming `\mathfrak{h} > 0`, `\beta > 0`, and `L > 0`, without requiring `\mathfrak{h} < 1`. Theorems `\label{mimimax error for the classical additive noise model}` (`ex_article_ReviewPhase2.tex:177`), `\label{l_2}` (`ex_article_ReviewPhase2.tex:252`), and `\label{l_infty}` (`ex_article_ReviewPhase2.tex:295`) state strictly positive `\Theta(\cdot)` minimax rates over `\Sigma_{\mathfrak{h}}(\beta, L)` without excluding `\mathfrak{h} \ge 1`.
- **Discrepancy**: At `\mathfrak{h} = 1` (which satisfies `\mathfrak{h} > 0`), the pointwise constraint `1 \le f(x) \le 1` collapses `\Sigma_1(\beta, L)` on `[0, 1]` to the constant function `1`. The constant estimator `\hat\nu \equiv 1` achieves zero `L^2` and `L^\infty` risk identically for all `n` and `\sigma_n`, contradicting positive minimax lower bounds.
- **Counterexamples**: `Papers.arxiv_2409_16585.Counterexamples.mem_boundedHolderClass_one_iff`, `Papers.arxiv_2409_16585.Counterexamples.speckleMinimaxRiskL2_h_low_one_eq_zero`, `Papers.arxiv_2409_16585.Counterexamples.speckleMinimaxRiskLInf_h_low_one_eq_zero`, `Papers.arxiv_2409_16585.Counterexamples.additiveMinimaxRiskL2_h_low_one_eq_zero`, and `Papers.arxiv_2409_16585.Counterexamples.additiveMinimaxRiskLInf_h_low_one_eq_zero`.
- **Repair**: Minimax lower bounds and two-sided `\Theta` theorems include `h_low < 1` (`0 < h_low < 1`) explicitly (`Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta`, `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta`, `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isTheta`, `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isTheta`), while minimax upper bounds hold for all `h_low > 0`.

### 2. Low-Noise Exponent `n^{-2\beta}` vs. `n^{-\beta}` in Classical Additive `L^\infty` Minimax Risk (`ex_article_ReviewPhase2.tex:190`)

- **Compiled statement**: Whereas `\tilde{R}_2` (`ex_article_ReviewPhase2.tex:165`) is the squared `L^2` minimax risk, `\tilde{R}_\infty` (`ex_article_ReviewPhase2.tex:166`) is the unsquared `L^\infty` minimax risk `\inf_{\hat\nu} \sup_f \mathbb{E}\|\hat\nu - f\|_\infty`. Display `\label{eq:addtive:minimax:2}` (`ex_article_ReviewPhase2.tex:190`) bounds `\tilde{R}_\infty` above and below by `\max\{n^{-2\beta}, (\sigma_n^2 \log n / n)^{\beta/(2\beta+1)}\}` whenever `\sigma_n^2 = O(n^{1-\eta})`.
- **Discrepancy**: At `\sigma_n = 0`, `\label{eq:addtive:minimax:2}` asserts `\tilde{R}_\infty(\Sigma_{\mathfrak{h}}(\beta, L), 0) = O(n^{-2\beta})`. Because `\tilde{R}_\infty` is unsquared, deterministic recovery from `n` equispaced grid points has minimax rate `\Theta(n^{-\beta})` rather than `O(n^{-2\beta})` (consistent with the appendix proof at `ex_article_ReviewPhase2.tex:1811`, which proves `\tilde{R}_\infty \gtrsim n^{-\beta}`).
- **Counterexamples**: `Papers.arxiv_2409_16585.Counterexamples.additiveMinimaxRiskLInf_zero_ge_inv_n` and `Papers.arxiv_2409_16585.Counterexamples.not_additiveMinimaxRiskLInf_zero_isBigO_rpow_neg_two`.
- **Repair**: `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_bounds` and `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isTheta` establish the sharp two-sided rate `\max(n^{-\beta}, (\sigma_n^2 \log n / n)^{\beta/(2\beta+1)})`.

### 3. Missing `(n h_n)^{-1}` Normalization in the Local-Polynomial Gram Matrix `\mathcal{B}_{nx}` (`ex_article_ReviewPhase2.tex:990`, `ex_article_ReviewPhase2.tex:994`)

- **Compiled statement**: Display `\label{eq:W*def}` (`ex_article_ReviewPhase2.tex:990`) defines `W_{ni}^*(x) = \frac{1}{n h_n} U^T(0) \mathcal{B}_{nx}^{-1} U((i/n - x)/h_n) K((i/n - x)/h_n)`, while `ex_article_ReviewPhase2.tex:994` omits the `(n h_n)^{-1}` factor in `\mathcal{B}_{nx}`.
- **Discrepancy**: Substituting the unnormalized matrix literally into `ex_article_ReviewPhase2.tex:990` yields `\sum_{i=1}^n W_{ni}^*(x) = (n h_n)^{-1} \ne 1` whenever `\mathcal{B}_{nx}` is invertible and `n h_n \ne 1`, contradicting `ex_article_ReviewPhase2.tex:1028`.
- **Counterexample**: `Papers.arxiv_2409_16585.Counterexamples.unnormalizedRectWeight_sum_ne_one_counterexample`.
- **Repair**: `ProbabilityTheory.equispacedRectGramMatrix` and `Papers.arxiv_2409_16585.localPolynomial_rectWeight_properties` include `(n * h)⁻¹`, giving `\sum_i W_{ni}^*(x) = 1`.

### 4. Bandwidth Hypotheses and Moment Sum in `\label{basic properties of W}` (`ex_article_ReviewPhase2.tex:1026`, `ex_article_ReviewPhase2.tex:1029`)

- **Compiled statement**: Proposition `\label{basic properties of W}` (`ex_article_ReviewPhase2.tex:1026`) asserts nonsingularity, `\sum_{i=1}^n W_{ni}^*(x) = 1`, and `\sum_{i=1}^k (i/n - x)^k W_{ni}^*(x) = 0` (`ex_article_ReviewPhase2.tex:1029`) without stating `h_n \le 1/2` and `n h_n \ge c_k`, and with upper summation index `k` and fixed power `k` at `ex_article_ReviewPhase2.tex:1029`.
- **Discrepancy**: Without `n h_n \ge c_k` and `h_n \le 1/2`, fewer than `k + 1` grid points can fall in `[x - h_n, x + h_n]`, making `\mathcal{B}_{nx}` singular; moreover, polynomial reproduction sums over all `i = 1, \dots, n` for each `1 \le r \le k`, whereas truncating the sum to `i = 1, \dots, k` is non-zero even when `\mathcal{B}_{nx}` is nonsingular.
- **Counterexamples**: `Papers.arxiv_2409_16585.Counterexamples.rectLpeSingularity_counterexample` and `Papers.arxiv_2409_16585.Counterexamples.literal_partial_moment_sum_ne_zero_counterexample`.
- **Repair**: `Papers.arxiv_2409_16585.localPolynomial_rectWeight_properties` proves all four properties under `0 < h \le 1/2` and `c_k \le n * h` for all `1 \le r \le k` summed over `i : Fin n`.

### 5. Orlicz Norm Displays and Squaring Identity in `\label{basic properties of subgau and subexp}` (`ex_article_ReviewPhase2.tex:368`, `ex_article_ReviewPhase2.tex:372`, `ex_article_ReviewPhase2.tex:379`)

- **Compiled statement**: Lines `ex_article_ReviewPhase2.tex:368` and `ex_article_ReviewPhase2.tex:372` omit `\exp` inside the sub-Gaussian and sub-exponential Luxemburg infima, and `ex_article_ReviewPhase2.tex:379` writes `\|X^2\|_{\mathrm{subexp}} = \|X\|_{\mathrm{subgau}}` without squaring the right-hand side.
- **Discrepancy**: Under the canonical Orlicz norms `\|\cdot\|_{\psi_2}` and `\|\cdot\|_{\psi_1}`, `\|X^2\|_{\psi_1} = \|X\|_{\psi_2}^2 \ne \|X\|_{\psi_2}` whenever `\|X\|_{\psi_2} \notin \{0, 1\}`, and the exponential-free displays differ from `\|\cdot\|_{\psi_2}` and `\|\cdot\|_{\psi_1}` on `N(0, 1)`.
- **Counterexamples**: `Papers.arxiv_2409_16585.Counterexamples.orliczPsiNorm_two_id_gaussianReal`, `Papers.arxiv_2409_16585.Counterexamples.orliczPsiNorm_one_sq_ne_self_counterexample`, `Papers.arxiv_2409_16585.Counterexamples.naiveSubgauFormula_ne_orliczPsiNorm_counterexample`, and `Papers.arxiv_2409_16585.Counterexamples.naiveSubexpFormula_ne_orliczPsiNorm_counterexample`.
- **Repair**: `Papers.arxiv_2409_16585.eLuxemburgNorm_expPowerYoung_one_sq` and `Papers.arxiv_2409_16585.orliczPsiNorm_one_sq_eq` prove `orliczPsiNorm 1 (fun ω ↦ X ω ^ 2) μ = orliczPsiNorm 2 X μ ^ 2`.

### 6. Prefactor `2` in the Two-Sided Sub-Exponential Bernstein Inequality (`ex_article_ReviewPhase2.tex:404`)

- **Compiled statement**: Lemma `\label{berstein's inequality for sub-exponential distribution}` (`ex_article_ReviewPhase2.tex:404`) states the two-sided sub-exponential Bernstein bound without the factor `2` in front of `\exp(\cdots)`.
- **Discrepancy**: For a single centered symmetric Rademacher variable `Z_1 \in \{-1, +1\}` and `t = 1/2`, `\mathbb{P}(|Z_1| \ge 1/2) = 1 > \exp(-c \min(\dots))` for every `c > 0`.
- **Counterexample**: `Papers.arxiv_2409_16585.Counterexamples.not_subexp_bernstein_without_two_factor`.
- **Repair**: `Papers.arxiv_2409_16585.bernstein_orliczPsi1_heterogeneous_tail` (for all `t \ge 0` without positivity restrictions on `\sum_j \|Z_j\|_{\psi_1}^2`) and `Papers.arxiv_2409_16585.bernstein_orliczPsi1_centered_tail` prove the two-sided bound with prefactor `2`.

### 7. Quantifier `"whenever \lambda_j < \lambda"` in `\label{lem:likelihoodratio2}` (`ex_article_ReviewPhase2.tex:1148`)

- **Compiled statement**: Lemma `\label{lem:likelihoodratio2}` (`ex_article_ReviewPhase2.tex:1148`) asserts `\mathbb{P}_{\nu_j}(\Lambda(\nu_0, \nu_j) > m^{-\lambda_j}) > p^*` `"whenever \lambda_j < \lambda"`.
- **Discrepancy**: For `m \ge 2`, sending `\lambda_j \to -\infty` sends `m^{-\lambda_j} \to +\infty`, so `\mathbb{P}_{\nu_j}(\Lambda(\nu_0, \nu_j) > m^{-\lambda_j}) \to 0` and cannot exceed `p^* > 0` for all `\lambda_j < \lambda`.
- **Counterexample**: `Papers.arxiv_2409_16585.Counterexamples.not_likelihoodRatio_gt_forall_lt_lam`.
- **Repair**: `Papers.arxiv_2409_16585.likelihoodRatio_speckle_linf_prob_gt` proves the lower-tail bound with `\lambda = 3/4 < 1` for all `\lambda_r \ge 1/2` (in particular `\lambda_r = 1/2 < \lambda`).

### 8. Proof-Display Exponents and Constants (`ex_article_ReviewPhase2.tex:1101`, `ex_article_ReviewPhase2.tex:1526`, `ex_article_ReviewPhase2.tex:1549`)

- **Compiled displays**: Display `\label{passing from square to no square}` (`ex_article_ReviewPhase2.tex:1101`) writes `\mathfrak{h}^2` instead of `\mathfrak{h}^{-2}`; `ex_article_ReviewPhase2.tex:1526` omits the factor `2` in `\int_A^\infty \exp(-\lambda\sqrt{s})\,ds`; and `ex_article_ReviewPhase2.tex:1549` writes `h_n^{-\beta}` before substituting `h_n^\beta` at `ex_article_ReviewPhase2.tex:1553`.
- **Counterexamples**: `Papers.arxiv_2409_16585.Counterexamples.not_sq_sqrt_sub_le_h_low_sq`, `Papers.arxiv_2409_16585.Counterexamples.integral_Ioi_exp_neg_sqrt_at_zero_ne_one`, `Papers.arxiv_2409_16585.Counterexamples.rpow_neg_beta_gt_rpow_beta_of_lt_one`, and `Papers.arxiv_2409_16585.Counterexamples.tendsto_rpow_neg_beta_atTop_of_tendsto_zero`.
- **Repairs**: `Papers.arxiv_2409_16585.sq_sqrt_max_zero_sub_le`, `Papers.arxiv_2409_16585.abs_sqrt_max_zero_sub_le`, and `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_upper_nonasymptotic`.

### 9. Reversed Weak-Noise Inequality and Unclamped Strong-Noise Display in Section 2.1 (`ex_article_ReviewPhase2.tex:260`, `ex_article_ReviewPhase2.tex:266`)

- **Compiled statement**: In the Section 2.1 regime discussion following Theorem `\label{l_2}`, `ex_article_ReviewPhase2.tex:260` writes `R_2(\Sigma_{\mathfrak{h}}(\beta, L), \sigma_n) = \Theta((\sigma_n^4 / n)^{2\beta/(2\beta+1)})` for `\sigma_n \gg 1` without assuming `\sigma_n^4 = O(n)`, and `ex_article_ReviewPhase2.tex:266` writes `R_2(\Sigma_{\mathfrak{h}}(\beta, L), \sigma_n) \ll \tilde{R}_2(\Sigma_{\mathfrak{h}}(\beta, L), \sigma_n)` for `\sigma_n \ll 1`.
- **Discrepancy**: (a) At `\sigma_n = n` (`1 = o(\sigma_n)`), `(n^4 / n)^{2\beta/(2\beta+1)} \to +\infty` whereas `R_2 \le 1` (`\min\{1, \dots\}` in `\label{current bounds}` clamps the risk at `1`). (b) Under weak additive noise `\sigma_n = o(1)`, multiplicative speckle noise creates an `n^{-2\beta/(2\beta+1)}` risk floor while `\tilde{R}_2 = \Theta(\max\{n^{-2\beta}, (\sigma_n^2 / n)^{2\beta/(2\beta+1)}\}) = o(n^{-2\beta/(2\beta+1)})`, so `\tilde{R}_2 \ll R_2` holds and `R_2 \ll \tilde{R}_2` is false.
- **Counterexamples**: `Papers.arxiv_2409_16585.Counterexamples.not_speckleMinimaxRiskL2_isTheta_unclamped_at_sigma_natCast`, `Papers.arxiv_2409_16585.Counterexamples.not_speckleMinimaxRiskL2_isBigO_additiveMinimaxRiskL2_of_weak_noise`, and `Papers.arxiv_2409_16585.Counterexamples.not_speckleMinimaxRiskL2_isLittleO_additiveMinimaxRiskL2_of_weak_noise`.
- **Repairs**: `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_isTheta_of_strong_noise` (under `\sigma_n^4 = O(n)`), `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_strong_noise` (for all `1 = o(\sigma_n)` with `\sigma_n^2 = o(n)`, without requiring `\sigma_n^4 = O(n)`), and `Papers.arxiv_2409_16585.additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_weak_noise`.

### 10. Zero-Weight Boundary in `\label{lM}` (`ex_article_ReviewPhase2.tex:395`, `ex_article_ReviewPhase2.tex:398`)

- **Compiled statement**: Lemma `\label{lM}` (`ex_article_ReviewPhase2.tex:392`) states weak (`\ge` and `\le`) tail bounds `\le e^{-t}` (`ex_article_ReviewPhase2.tex:395` and `ex_article_ReviewPhase2.tex:398`) for all `a \in \mathbb{R}^n_{\ge 0}` and `t \ge 0`.
- **Discrepancy**: At `a = 0 \in \mathbb{R}^n_{\ge 0}` and `t = 1 \ge 0`, both weak inequalities compare `0` with `0` and hold with probability `1 > e^{-1}`.
- **Counterexample**: `Papers.arxiv_2409_16585.Counterexamples.laurentMassart_weak_tail_zero_weights_counterexample`.
- **Repairs**: `Papers.arxiv_2409_16585.laurentMassart_chiSq_strict_tails` holds unconditionally for all `a \ge 0` and `t \ge 0` with strict inequalities (`>` and `<`), and `Papers.arxiv_2409_16585.laurentMassart_chiSq_weak_tails` proves the weak inequalities whenever `0 < \sum_i a_i^2`.
