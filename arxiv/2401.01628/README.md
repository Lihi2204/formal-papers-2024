# Formalization of `arXiv:2401.01628`: M-Quantiles and Outlier Detection in Multivariate Data

## Source & Attribution

- **Title**: *On the use of the M-quantiles for outlier detection in multivariate data*
- **Author(s)**: Sajal Chakroborty, Ram Iyer, A. Alexandre Trindade
- **Copyright**: Copyright © 2024 Sajal Chakroborty, Ram Iyer, A. Alexandre Trindade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01628 (`arXiv:2401.01628`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All compiled analytical definitions, lemmas, theorems, and corollaries from `Main.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`, `ProbabilityTheory.cdf`, `ProbabilityTheory.genInvCdf`, `MeasureTheory.Measure.quantile`, `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.Probability.weightedGaussianMixtureReal`, `Laplacian.laplacian`, and `TauCeti.newtonianKernel`).
- **Statement discrepancies and repairs**: Theorem 3.6 (`Main.tex:684`, and its displays at `Main.tex:712, 716`) and Corollary 1 (`Main.tex:690–699`, eq. (17); numbered independently of `theorem` via `\newtheorem{corollary}{corollary}` at `Main.tex:48`) have scalar-constant discrepancies in their literal statements. Both are repaired sharply in `Papers/arxiv_2401_01628/PolyLaplacian.lean`—including the unconditional almost-everywhere identity `ae_polyLaplacian_succ_top` for all `IsBoundedPdf d ρ`—accompanied by explicit refutations and smooth compactly supported PDF counterexamples under standard Lean axioms; see [Formalization Notes](#formalization-notes).
- **Empirical/numerical simulation plots**: Figures 1–4 (`Main.tex:495–507, 794–830`) display empirical sample clouds and numerical contour plots (bivariate Gaussian, banana, spiral, and square examples). The underlying numerical simulations are outside scope, while the exact benchmark densities (`unitDiskUniformDensity`, `bananaDensity`, and general positive-definite `TauCeti.Probability.multivariateGaussianPDFReal` via `isBoundedPdf_multivariateGaussianPDFReal`) and the Appendix A MM algorithm are formally proved.

## Module Map

- [Papers/arxiv_2401_01628.lean](Papers/arxiv_2401_01628/): Root umbrella re-exporting all six modules.
- [Defs.lean](Papers/arxiv_2401_01628/Defs.lean): Core definitions (`signedCdf`, `symmetricQuantile` via `ProbabilityTheory.genInvCdf`, `kFunction`, `kTransform`, `kConjugate` in `EReal` via `TauCeti.fenchelConjugate`, `geomQuantileObj`, `empiricalGeomQuantileObj`, `IsBoundedPdf`, `pdfMeasure`, `singularKernelIntegral`, `polyLaplacian`, `polyLaplacianCoeff`, `truePolyLaplacianCoeff`, `paperAlphaCoeff`, `trueAlphaCoeff`, `mmSurrogate`, `mmUpdate`, `unitDiskUniformDensity`, `bananaDensity` via `TauCeti.Probability.weightedGaussianMixtureReal`) and algebraic/majorization identities.
- [LeibnizRule.lean](Papers/arxiv_2401_01628/LeibnizRule.lean): Theorem 2.1 (Lebesgue Measure Leibniz Rule, including the Lipschitz-on-compact-interval formulation `lebesgue_leibniz_rule_lipschitzOn` and set-integral form).
- [UnivariateKTransform.lean](Papers/arxiv_2401_01628/UnivariateKTransform.lean): Univariate (`d = 1`) K-function `kFunction1D`, isometric equivalence with `kFunction` on `EuclideanSpace ℝ (Fin 1)`, everywhere first derivative (`deriv_kFunction1D`), and Lemma 3.5 (`ae_deriv_deriv_kFunction1D` and continuous-density pointwise variant `deriv_deriv_kFunction1D_of_continuousAt`).
- [SingularKernels.lean](Papers/arxiv_2401_01628/SingularKernels.lean): Remark 3.1 (`hasFDerivAt_kFunction`, `gradient_kFunction`, `laplacian_kFunction`), Lemma 3.2 (`integrable_singularKernel`), Lemma 3.3 (`hasFDerivAt_singularKernelIntegral`, `gradient_singularKernelIntegral`), and Lemma 3.4 (`hasFDerivAt_fderiv_singularKernelIntegral`, `laplacian_singularKernelIntegral`).
- [PolyLaplacian.lean](Papers/arxiv_2401_01628/PolyLaplacian.lean): Theorem 3.6 (`polyLaplacian_kFunction`, `polyLaplacian_kFunction_top`, agreement for `j ≤ 2`, and `d = 7` counterexample `theorem_three_six_counterexample_dim_seven`) and Corollary 1 (eq. (17): Newtonian potential formula `polyLaplacian_top_eq_newtonianKernel_integral`, global weak repair `integral_polyLaplacian_mul_laplacian`, unconditional almost-everywhere repair `ae_polyLaplacian_succ_top` / `ae_differentiableAt_fderiv_and_polyLaplacian_succ_top`, pointwise `C²` repairs `polyLaplacian_succ_top_of_contDiffAt` / `polyLaplacian_succ_top_of_contDiff`, general refutation `not_ae_polyLaplacian_succ_top_paper`, and odd-dimension smooth counterexamples `corollary_three_seven_counterexample_of_odd`).
- [QuantileProperties.lean](Papers/arxiv_2401_01628/QuantileProperties.lean): Univariate quantile/CDF Galois connections and bridges (`symmetricQuantile_eq_genInvCdf`, `symmetricQuantile_cdf_eq`, `symmetricQuantile_le_iff`, `monotoneOn_symmetricQuantile`, `isMinOn_kFunction1D_iff`, `quantile_half_isMinOn_kFunction1D`), rotational and translation equivariance and existence (`isMinOn_geomQuantileObj_map_linearIsometryEquiv`, `isMinOn_geomQuantileObj_map_add_right`, `isMinOn_empiricalGeomQuantileObj_linearIsometryEquiv`, `isMinOn_empiricalGeomQuantileObj_add_right`, `exists_isMinOn_empiricalGeomQuantileObj`), coercivity (`tendsto_geomQuantileObj_cocompact`), unique minimizers (`existsUnique_isMinOn_geomQuantileObj`), Fenchel–Moreau biconjugation and `TauCeti.subdifferential` duality (`kConjugate_ne_top_of_norm_lt_one`, `kConjugate_eq_top_of_one_lt_norm`, `fenchelConjugate_kConjugate_eq`, `kConjugate_eq_of_kTransform_eq`, `mem_subdifferential_kFunction_iff`, `subdifferential_kConjugate_iff_kTransform_eq`, `subdifferential_kConjugate_iff_forall_toReal_le`), open unit ball bijection (`bijOn_kTransform`), `d = 1` signed CDF identity (`kTransform_one_eq_signedCdf_cdf`), Hessian symmetry and positive definiteness (`hessianOpKFunction_symm`, `hessianOpKFunction_pos_definite`), Section 4 PDF proofs (`isBoundedPdf_multivariateGaussianPDFReal`, `isBoundedPdf_bananaDensity`, `gradient_kFunction_unitDiskUniformDensity`), and Appendix A MM optimality and monotone descent (`gradient_mmSurrogate_mmUpdate`, `isMinOn_mmSurrogate_mmUpdate`, `geomQuantileObj_mmUpdate_le_pdf`).
- [Formalization Notes](#formalization-notes): Detailed account of the Theorem 3.6 and Corollary 1 constant discrepancies, counterexamples, and repairs.

## Formalization Notes

This note records mathematical statement discrepancies identified while formalizing Sajal Chakroborty, Ram Iyer, and A. Alexandre Trindade, *On the use of the M-quantiles for outlier detection in multivariate data* (`arXiv:2401.01628`, `Main.tex`), together with the repaired theorems and counterexamples proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 3.6 (`Main.tex:684`, eq. (16))

- **Literal statement (`Main.tex:684`)**:
  $$\Delta^j f_\mu(s) = (-1)^{j+1}(d-1)(d-3)\cdots(d-2j+1)\,\mathbb{E}\!\left(\|s-X\|_2^{-(2j-1)}\right)$$
  for $1 \le j \le N = (d-1)/2$ and odd $d \ge 3$ (`Papers.arxiv_2401_01628.polyLaplacianCoeff d j`).
- **Source of discrepancy**:
  In the proof (`Main.tex:1238`), the paper correctly obtains
  $$\Delta_s \mathbb{E}\!\left(\|s-X\|_2^{-k}\right) = -k(d-k-2)\,\mathbb{E}\!\left(\|s-X\|_2^{-(k+2)}\right).$$
  Substituting $k = 2j - 1$ multiplies the induction step by $-(2j - 1)(d - 2j - 1)$, introducing an extra factor of $2j - 1$ when advancing from $j$ to $j + 1$.
- **Sharp repair**:
  The exact identity (proved in `Papers.arxiv_2401_01628.polyLaplacian_kFunction`, with top order $j = (d-1)/2$ in `Papers.arxiv_2401_01628.polyLaplacian_kFunction_top`) includes the double factorial $(2j - 3)!! = \prod_{m=1}^{j-1} (2m - 1)$:
  $$\Delta^j f_\mu(s) = (-1)^{j+1} (2j - 3)!! \prod_{m=1}^{j} (d - 2m + 1)\,\mathbb{E}\!\left(\|s-X\|_2^{-(2j-1)}\right)$$
  (`Papers.arxiv_2401_01628.truePolyLaplacianCoeff d j`).
  - For $j \in \{1, 2\}$ (covering all $1 \le j \le (d-1)/2$ in dimensions $d \in \{3, 5\}$), $(2j-3)!! = 1$, so the literal statement holds (`Papers.arxiv_2401_01628.polyLaplacian_kFunction_literal_of_le_two`).
  - For every $j \ge 3$ (hence every odd $d \ge 7$), $(2j-3)!! \ge 3 > 1$, so the literal formula fails at every $s \in \mathbb{R}^d$ for every bounded PDF $\rho$ (`Papers.arxiv_2401_01628.polyLaplacian_kFunction_ne_paper_of_ge_three`).
  - The companion displays for $\Delta_s^3 f_\mu(s)$ (`Main.tex:712`) and the final polyharmonic $\Delta_s^N f_\mu(s)$ (`Main.tex:716`, eq. (18)) repeat this same omitted $(2j - 3)!!$ factor (missing $3 = 3!!$ at $j = 3$ and $(d - 4)!!$ at $j = N$).
- **Explicit counterexample**:
  `Papers.arxiv_2401_01628.theorem_three_six_counterexample_dim_seven` constructs a smooth, compactly supported, essentially bounded PDF $\rho$ on $\mathbb{R}^7$ for which $\Delta^3 f_\mu(s) = 144\,G_5(\rho, s) \neq 48\,G_5(\rho, s)$ for all $s \in \mathbb{R}^7$.

### 2. Corollary 1 (`Main.tex:690–699`, eq. (17))

*(Note: `Main.tex:48` declares `\newtheorem{corollary}{corollary}` on an independent counter rather than `[theorem]`, so the corollary at `Main.tex:690–699` compiles as Corollary 1; the Lean counterexample declarations `corollary_three_seven_counterexample_*` in `PolyLaplacian.lean` refer to this same Corollary 1.)*

- **Literal statement (`Main.tex:695–698`)**:
  For any odd $d \ge 3$ and almost every $s \in \mathbb{R}^d$, $\Delta^{N+1} f_\mu(s) = \alpha\,\rho(s)$ where $N = (d-1)/2$ and
  $$\alpha = (-1)^{N-1}(d-1)\cdots(2)\,d(d-2)\frac{\pi^{d/2}}{\Gamma(d/2 + 1)}$$
  (`Papers.arxiv_2401_01628.paperAlphaCoeff d`).
- **Sources of discrepancy**:
  1. **Sign inversion (`Main.tex:1256–1272`)**: Using the positive Newtonian potential kernel $G_d(z) = \bigl(d(d-2)\omega_d\bigr)^{-1}\|z\|_2^{2-d}$ (`TauCeti.newtonianKernel d`), the distributional, $W^{2,p}_{\mathrm{loc}}$, and classical Poisson relation is $\Delta(G_d \star \rho) = -\rho$, not $+\rho$ (`TauCeti.laplacian_newtonianKernel_convolution`, `TauCeti.integral_laplacian_mul_newtonianKernel_sub`, `PaperLib.PDE.ae_laplacian_newtonianKernel_integral`). Combined with $(-1)^{N-1}$ from $\Delta^N f_\mu$, the true leading sign is $(-1)^N$ rather than $(-1)^{N-1}$.
  2. **Omitted double factorial for $d \ge 7$**: Inherited from Theorem 3.6 at $j = N = (d-1)/2$, the true coefficient (`Papers.arxiv_2401_01628.trueAlphaCoeff d`) includes the factor $(d - 4)!! = \prod_{m=1}^{N-1} (2m - 1)$, giving `trueAlphaCoeff d = -((d - 4)!!) * paperAlphaCoeff d` (`Papers.arxiv_2401_01628.trueAlphaCoeff_eq_neg_mul_paperAlphaCoeff`). Thus `trueAlphaCoeff d ≠ paperAlphaCoeff d` for every odd $d \ge 3$ (`Papers.arxiv_2401_01628.trueAlphaCoeff_ne_paperAlphaCoeff`), e.g. $-8\pi$ vs $8\pi$ in $d = 3$ (`trueAlphaCoeff_three`, `paperAlphaCoeff_three`).
- **Sharp repairs**:
  - **Newtonian potential representation** (`Papers.arxiv_2401_01628.polyLaplacian_top_eq_newtonianKernel_integral`): for every odd $d \ge 3$ and every `IsBoundedPdf d ρ`, $\Delta^N f_\mu(s) = -\alpha_{\mathrm{true}}\,(G_d \star \rho)(s)$ everywhere.
  - **Unconditional almost-everywhere classical identity** (`Papers.arxiv_2401_01628.ae_polyLaplacian_succ_top`, `Papers.arxiv_2401_01628.ae_differentiableAt_fderiv_and_polyLaplacian_succ_top`): for every odd $d \ge 3$ and **every** `IsBoundedPdf d ρ` (with zero smoothness assumptions on $\rho$), $D(\Delta^N f_\mu)$ is Fréchet differentiable almost everywhere and $\Delta^{N+1} f_\mu(s) = \alpha_{\mathrm{true}}\,\rho(s)$ almost everywhere on $\mathbb{R}^d$, proved via Calderón–Zygmund $W^{2,p}_{\mathrm{loc}}$ regularity ($p > d$) and Calderón's differentiability theorem (`PaperLib/Analysis/PDE/NewtonianPotentialPoisson.lean`, `PaperLib/Analysis/PDE/NewtonianPotentialW2p.lean`, `PaperLib/Analysis/Sobolev/CalderonDifferentiability.lean`).
  - **Global weak/distributional identity** (`Papers.arxiv_2401_01628.integral_polyLaplacian_mul_laplacian`): for every odd $d \ge 3$, every `IsBoundedPdf d ρ`, and every $\varphi \in C^2_c(\mathbb{R}^d)$,
    $$\int_{\mathbb{R}^d} \Delta^N f_\mu(s)\,\Delta\varphi(s)\,ds = \alpha_{\mathrm{true}} \int_{\mathbb{R}^d} \rho(x)\,\varphi(x)\,dx.$$
  - **Pointwise classical identity at $C^2$ points** (`Papers.arxiv_2401_01628.polyLaplacian_succ_top_of_contDiffAt`, `polyLaplacian_succ_top_of_contDiff`): $\Delta^{N+1} f_\mu(s) = \alpha_{\mathrm{true}}\,\rho(s)$ at every point where $\rho$ is `ContDiffAt ℝ 2 ρ s`.
- **Refutations and explicit counterexamples**:
  For every odd $d \ge 3$ and every `IsBoundedPdf d ρ`, `Papers.arxiv_2401_01628.not_ae_polyLaplacian_succ_top_paper` shows the literal equation $\Delta^{N+1} f_\mu(s) = \alpha\,\rho(s)$ fails almost everywhere. Moreover, `Papers.arxiv_2401_01628.corollary_three_seven_counterexample_of_odd` (and `corollary_three_seven_counterexample_dim_three` for $d = 3$) constructs an explicit smooth, compactly supported bounded PDF $\rho$ for which it fails on a ball of positive Lebesgue measure (`polyLaplacian_succ_top_ne_paper_of_contDiffAt_pos`).
