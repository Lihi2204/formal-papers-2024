# Continuous Gaussian mixture solution for linear Bayesian inversion with application to Laplace priors (`arXiv:2408.16594v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical results and algorithms in R. Flock, Y. Dong,
F. Uribe, and O. Zahm, *Continuous Gaussian mixture solution for linear Bayesian inversion with
application to Laplace priors* (`arXiv:2408.16594v1`, *Inverse Problems*, DOI
`10.1088/1361-6420/add6cf`).

## Formalization Notes

All references below are to the compiled LaTeX source
`manuscript_7.tex` of `arXiv:2408.16594v1` (published in *Inverse
Problems*, DOI `10.1088/1361-6420/add6cf`). Each item documents a minor formula discrepancy
identified during formalization, gives a machine-checked counterexample on canonical carriers, and
records the exact amended statement proved in Lean 4.

1. **Missing dimension exponent `d` in Example 1 (Section 2.2, `manuscript_7.tex`, line 381)**:
   - *Printed expression*: For a finite Gaussian mixture in $\mathbb{R}^d$, line 381 writes
     $\pi(x) = \sum_{i=1}^N \frac{1}{\sqrt{2\pi \det \Sigma_i}} \exp\!\left(-\frac{1}{2}
     \|x - \mu_i\|_{\Sigma_i^{-1}}^2\right) p_i$, omitting the exponent $d$ on $2\pi$ inside the
     normalization factor $((2\pi)^d \det \Sigma_i)^{-1/2}$.
   - *Counterexample*: `Papers.arxiv_2408_16594.fin_two_gmmPrintedFormula_integral_ne_one`
     (`Papers/arxiv-2408.16594/PosteriorMixture.lean`) constructs a two-component standard normal
     mixture on `EuclideanSpace ℝ (Fin 2)` whose printed expression `gmmPrintedFormula` integrates to
     $\sqrt{2\pi} \neq 1$, whereas `gaussianMixtureDensity` integrates to `1`.
   - *Repaired formalization*: `finiteGMMDensity_eq_multivariateGaussianMixturePDFReal` proves the
     exact identity against `TauCeti.Probability.multivariateGaussianMixturePDFReal` with the
     $((2\pi)^d \det \Sigma_i)^{-1/2}$ normalization.

2. **Exponential mixing density exponent and noise variance exponent in Section 3.3
   (Equation (29), `manuscript_7.tex`, lines 703 and 707)**:
   - *Printed expressions*:
     (a) Line 703 writes the mixing factor as
     $\frac{\delta^2}{2}\exp\!\left(-\frac{\delta^2 w_i^2}{2}\right)$ with $w_i^2$ instead of
     $w_i$.
     (b) Line 707 writes the conditional posterior precision as
     $\Sigma(w)^{-1} = \sigma^{-1}[A^\top A + \Lambda_w^{-1}]$ with $\sigma^{-1}$ instead of
     $\sigma^{-2}$.
   - *Counterexample*: `Papers.arxiv_2408_16594.exists_bayesianLasso_precision_and_rate_counterexample`
     (`Papers/arxiv-2408.16594/MAPReductions.lean`) evaluates $\sigma = 2$, $\delta_0 = 1$,
     $A = I_1$, and $w = [2]$ ($> 0$), showing $\frac{3}{4} \neq \frac{3}{8}$ for the precision
     factor and $\frac{1}{2}e^{-2} \neq \frac{1}{2}e^{-1}$ for the mixing density factor.
   - *Repaired formalization*: `bayesianLasso_posterior_equivalence` proves the exact identity
     $A^\top (\sigma^2 I_m)^{-1} A + (\sigma^2 \Lambda_w)^{-1} = \sigma^{-2}(A^\top A +
     \Lambda_w^{-1})$ and verifies `expMixingRate (fun _ ↦ δ₀) i = δ₀ ^ 2 / 2`.

3. **Omitted $+ I_r$ and row selector $P_{\mathcal{I}}$ in Appendix C.2
   (`manuscript_7.tex`, line 1242)**:
   - *Printed expression*: In the block decomposition of
     $P(\Lambda_w^{1/2}\hat{A}\Lambda_w^{1/2} + I_d)P^\top$, line 1242 writes the active
     $r \times r$ block as $B = P \Lambda_{w_{\mathcal{I}}}^{1/2} \hat{A}
     \Lambda_{w_{\mathcal{I}}}^{1/2} P^\top$ rather than
     $B_{\mathrm{sparse}} = P_{\mathcal{I}} \Lambda_w^{1/2} \hat{A} \Lambda_w^{1/2}
     P_{\mathcal{I}}^\top + I_r$.
   - *Counterexample*: `Papers.arxiv_2408_16594.exists_sparse_block_erratum_counterexample`
     (`Papers/arxiv-2408.16594/MAPReductions.lean`) takes $d = \mathrm{Fin}\,2$, $\mathcal{I} =
     \{0\}$, $A = \Sigma_{\mathrm{obs}} = I_2$, and $w = [1, 0]^\top$, where $\det(W(w)) =
     \det(B_{\mathrm{sparse}}) = 2$ while $\det(P_{\mathcal{I}} \Lambda_w^{1/2} \hat{A}
     \Lambda_w^{1/2} P_{\mathcal{I}}^\top) = 1 \neq 2$.
   - *Repaired formalization*: `coordSplitPerm_whitenedGram_conj`,
     `det_whitenedGram_eq_det_activeBlock`, and `inv_whitenedGram_eq_activeBlock` establish the
     exact block permutation, determinant, and inverse reductions using `activeWhitenedGram`
     (with $+ I_r$ and `selectRows I`).

4. **Square-root denominator instead of $3/2$-power in Section 4.2.2
   (`manuscript_7.tex`, line 957)**:
   - *Printed expression*: For the corner-rounded Laplace potential $\phi_{\delta,\gamma}(x) =
     \delta\sqrt{x^2 + \gamma}$, line 957 writes the diagonal Hessian entry as
     $z = \delta \gamma / \sqrt{(x^{\mathrm{MAP}})^2 + \gamma}$ instead of
     $\delta \gamma / ((x^{\mathrm{MAP}})^2 + \gamma)^{3/2}$.
   - *Counterexample*: `Papers.arxiv_2408_16594.exists_smoothedLaplace_hessian_counterexample`
     (`Papers/arxiv-2408.16594/MAPReductions.lean`) evaluates at $\delta = 1$, $\gamma = 4$,
     $x = 0$, giving exact second derivative $1/2 \neq 2$.
   - *Repaired formalization*: `hasDerivAt_smoothedLaplacePotential` and
     `smoothedLaplaceHessian_hasDerivAt` prove the exact first and second derivatives for all
     $\gamma > 0$ and $x \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Continuous Gaussian mixture solution for linear Bayesian inversion with application to Laplace priors*
- **Author(s)**: R Flock, Y Dong, F Uribe, O Zahm
- **Copyright**: Copyright © 2025 R Flock, Y Dong, F Uribe, O Zahm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16594 (`arXiv:2408.16594v1`, compiled source `manuscript_7.tex`); DOI: https://doi.org/10.1088/1361-6420/add6cf; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.arxiv_2408_16594` and the supporting paper-independent `PaperLib`
modules are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero extra `axiom` or `megatheorem` declarations.

The formalization covers all mathematical definitions, propositions, algorithmic constructions, and
appendix derivations in `manuscript_7.tex` (Sections 2.1–2.3, Sections 3.1–3.3, the mathematical
rate and corner-rounded Hessian formulas of Section 4, and Appendices A–C). Empirical sampling runs,
timing comparisons, and L-BFGS-B/minimax-tilting numerical experiments reported in Section 4 (including
Figures 1–7 and Table 1) are outside the scope of formal mathematical proof, while the minor printed
formula discrepancies in Example 1, Section 3.3, Section 4.2.2, and Appendix C.2 are documented with
machine-checked counterexamples in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2408_16594`)

- `Papers/arxiv-2408.16594.lean`: Top-level umbrella re-exporting all five paper modules.
- `Papers/arxiv-2408.16594/PosteriorMixture.lean`: Conditional independence assumption
  (`Assumption 1`), mixture and Gaussian mixture definitions (`Definitions 1–2`), general posterior
  mixture decomposition (`Proposition 1`, `Appendix A.1`), certified Hellinger contraction
  (`Proposition 2`, `Appendix A.2`), finite GMM, Laplace, and Student-$t$ examples (`Examples 1–3`),
  and linear-Gaussian posterior component and mixing formulas (`Proposition 3`, `Appendix A.3`).
- `Papers/arxiv-2408.16594/LinearRTO.lean`: Two-step ancestral sampling marginals and densities
  (`Section 2.3`, `Algorithm 1`), exact Gaussian law of the linear RTO perturbation and sample,
  normal equations, Pythagorean decomposition, and global least-squares optimality (`Appendix B`),
  plus a non-degenerate 2D witness.
- `Papers/arxiv-2408.16594/LaplaceCalculus.lean`: Product-form Laplace prior and exponential mixing
  densities (`Section 3.1`), whitened Gram log posterior mixing density (`Appendix C.1`),
  equivalence between the precision, whitened Gram, and capacitance formulations, and exact first and
  second coordinate derivatives in both the full-rank covariance and general forward-operator
  settings.
- `Papers/arxiv-2408.16594/DimensionReduction.lean`: Coordinate-splitting permutation operators
  (`Section 3.2.1`), optimal reduced likelihood, CCS approximate mixing/posterior densities,
  diagnostics, and certified Hellinger error bounds (`Algorithm 2`), plus the logarithmic-coordinate
  transform and $r \times r$ Schur complement determinant and inverse reductions (`Appendix C.3`).
- `Papers/arxiv-2408.16594/MAPReductions.lean`: MAP active support and truncated-Gaussian mixing
  density (`Section 3.2.2`, `Algorithm 3`), sparse active-block and Woodbury capacitance reductions
  (`Appendix C.2`), Bayesian LASSO comparison (`Section 3.3`), Besov wavelet rates and
  corner-rounded Laplace derivatives (`Section 4`), formalization notes counterexamples, and a joint
  non-degenerate inverse-problem witness.

### Supporting Paper-Independent `PaperLib` Modules

- `PaperLib/Statistics/Bayesian/MixtureHellinger.lean`: Hellinger contraction inequalities for
  kernel mixtures and Giry monad pushforwards (`densityHellingerSq_mixture_le`,
  `InformationTheory.hellingerSq_bind_le`).
- `PaperLib/Probability/Distributions/GaussianMixture/Laplace.lean`: Gaussian exponential scale
  mixture representation of the Laplace distribution (`laplaceMeasure_eq_gaussianScaleMixture`,
  `isGaussianMixture_laplaceMeasure`).
- `PaperLib/Probability/Concentration/ExponentialPoincare.lean`: Univariate and product-measure
  Poincaré inequality for exponential distributions (`poincareInequality_expMeasure`,
  `variance_pi_expMeasure_le`).
