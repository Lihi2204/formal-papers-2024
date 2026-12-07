# Formalization of `arXiv:2410.11546v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Hubert Woszczek, Agnieszka Wyłomańska, and Aleksei Chechkin, *Riemann-Liouville fractional Brownian motion with random Hurst exponent* (`arXiv:2410.11546v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

## Formalization Notes

The notes below record verified mathematical discrepancies and formalization domain clarifications for `arXiv:2410.11546v1` (*Riemann-Liouville fractional Brownian motion with random Hurst exponent* by Hubert Woszczek, Agnieszka Wyłomańska, and Aleksei Chechkin), together with formalized counterexamples and amended statements in `Papers.arxiv_2410_11546`.

### 1. Missing normalization prefactors in two-point RL FBMRE autocovariance (Section V.B, Equation (50))

- **Source location**: Section V.B (Autocovariance function of the process), Equation (50) (`arXiv:2410.11546v1`).
- **Note**: Evaluating Proposition IV.6 (Equation (39)),
  $$\mathrm{Cov}(B_{\mathcal{H}}^*(t), B_{\mathcal{H}}^*(t+\tau)) = \sqrt{\frac{t}{t+\tau}} \int_0^1 \frac{2h (t(t+\tau))^h}{h + 1/2} \, {}_2F_1\!\left(\frac{1}{2} - h, 1;\, \frac{3}{2} + h;\, \frac{t}{t+\tau}\right) f_{\mathcal{H}}(h)\,dh,$$
  at the two-point Hurst density $f_{\mathcal{H}}(h) = p\,\delta(h - H_1) + (1-p)\,\delta(h - H_2)$ (Section V, Equation (45)) produces the factor $\frac{2 H_i}{H_i + 1/2}$ on each term $i \in \{1, 2\}$. In Equation (50), those prefactors $\frac{2 H_1}{H_1 + 1/2}$ and $\frac{2 H_2}{H_2 + 1/2}$ are omitted from both summands, giving
  $$\sqrt{\frac{t}{t+\tau}}\left[p\left(t(t+\tau)\right)^{H_1}{}_2F_1\!\left(\frac{1}{2}-H_1, 1;\, \frac{3}{2}+H_1;\, \frac{t}{t+\tau}\right) + (1-p)\left(t(t+\tau)\right)^{H_2}{}_2F_1\!\left(\frac{1}{2}-H_2, 1;\, \frac{3}{2}+H_2;\, \frac{t}{t+\tau}\right)\right].$$
  Notice that for $H_i \in (0, 1)$, $\frac{2 H_i}{H_i + 1/2} \neq 1$ unless $H_i = 1/2$ (and strictly $< 1$ whenever $0 < H_i < 1/2$). Proposition III.2 (Equation (8)), Proposition IV.6 (Equation (39)), and the short-time asymptotic expansion (Equation (52)) all retain the $\frac{2 H_i}{H_i + 1/2}$ factors.
- **Concrete counterexample**: `Papers.arxiv_2410_11546.coviitp_printed_eq_false_counterexample` in `Papers/arxiv_2410_11546/TwoPointDistribution.lean` constructs the explicit probability space `(TwoPointSpace, twoPointMeasure (1 / 4) (1 / 3) (1 / 2))` carrying a pre-Brownian motion `twoPointB₁` and an independent `(0, 1)`-valued random Hurst exponent `twoPointH (1 / 4)` with law `twoPointLaw (1 / 4) (1 / 3) (1 / 2)` (satisfying all standing assumptions $0 < H_1 < H_2 < 1$ and $0 < p < 1$), and proves at $t = 1$, $\tau = 1$ that the true covariance `cov[rlFbmRE B H 1, rlFbmRE B H (1 + 1); P]` is strictly less than the value printed in Equation (50).
- **Amended formalization**: `Papers.arxiv_2410_11546.covariance_rlFbmRE_twoPoint` and `Papers.arxiv_2410_11546.covariance_rlFbmRE_twoPoint_eq_sqrt` in `Papers/arxiv_2410_11546/TwoPointDistribution.lean` restore the exact factors `2 * H₁ / (H₁ + 1 / 2)` and `2 * H₂ / (H₂ + 1 / 2)` on both terms and derive the Section V short-time and long-time asymptotics from the amended formula.

### 2. Positivity domain conditions for `momentGenFun` logarithmic formulas (Section IV, Propositions IV.2–IV.5 and IV.7)

- **Source location**: Section IV, Propositions IV.2 (Equation (27)), IV.3 (Equation (28)), IV.4 (Equation (30)), IV.5 (Equation (33)), and IV.7 (Equation (40)).
- **Note**: Expressing $\mathbb{E}[t^{q\mathcal{H}}]$ and $\mathbb{E}[\tau^{2\mathcal{H}}]$ via the moment generating function $M_{\mathcal{H}}(q \log t)$ or $M_{\mathcal{H}}(2 \log \tau)$ requires strictly positive time/lag arguments ($t > 0$ or $\tau > 0$) so that the real logarithm is well-defined. In the Lean formalization, the `momentGenFun` variants (`integral_abs_rpow_fbmRE_mgf`, `covariance_fbmRE_mgf`, `integral_tamsd_fbmRE`, `integral_increment_sq_fbmRE_mgf`, `integral_tamsd_rlFbmRE`) explicitly record these positivity hypotheses (`0 < t`, `0 < τ`), while companion power-function statements (`integral_abs_rpow_fbmRE`, `covariance_fbmRE`, `integral_tamsd_fbmRE_eq`, `integral_increment_sq_fbmRE`, `integral_tamsd_rlFbmRE_eq_expectation_formula`) hold on the full nonnegative domain $t \ge 0$, $\tau \ge 0$.

## Source & Attribution

- **Title**: *Riemann-Liouville fractional Brownian motion with random Hurst exponent*
- **Author(s)**: Hubert Woszczek, Agnieszka Wyłomańska, Aleksei Chechkin
- **Copyright**: Copyright © 2024 Hubert Woszczek, Agnieszka Wyłomańska, Aleksei Chechkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11546 (`arXiv:2410.11546v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom foundation**: All declarations in `Papers.arxiv_2410_11546` and the supporting `PaperLib` modules depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered source content**: Every formalizable mathematical definition, proposition, theorem, remark, asymptotic equivalence, and Appendix A proof in `arXiv:2410.11546v1` (Sections II–V and Appendix A) is formalized faithfully inside `namespace Papers.arxiv_2410_11546`.
- **Non-theorem boundary**: The four numerical comparison figures referenced in Section V (`covshort.png`, `covlong.png`, `eatamsdshort.png`, `eatamsdlong.png`, not bundled in the arXiv source archive) are numerical illustrations of the analytical formulas and asymptotics rather than mathematical theorems.
- **Note**: Printed Equation (50) in Section V.B omits the prefactor `2 * Hᵢ / (Hᵢ + 1 / 2)` on both terms; see `## Formalization Notes` for the concrete counterexample and amended identity.

## Module Map

### Export Umbrella

- `Papers/arxiv_2410_11546.lean` — exports all modules in `Papers/arxiv_2410_11546/`.

### Paper Modules (`Papers.arxiv_2410_11546`)

- `Papers/arxiv_2410_11546/Defs.lean` — half-line Lebesgue measure bridge (`halfLineMeasure`), continuous and discrete increments (`processIncrement`, `unitIncrementSeq`), TAMSD (`tamsd`), normalization and asymptotic constants (`momentGenFun`, `absMomentConst`, `mvnNormConst`, `rlAsymptoticConst`), hypergeometric increment integral (`rlIncrementIntegral`), Volterra kernels (`rlFbmKernel`, `mvnPosKernel`, `mvnNegKernel`), marginal Gaussian density (`gaussianDensity`), and two-point Hurst exponent measure (`twoPointLaw`).
- `Papers/arxiv_2410_11546/Preliminaries.lean` — Section II foundations (Definition II.1, Theorem II.1 Parzen's ergodicity criterion, Theorem II.2 Jensen's inequality in Equations (2)–(3), Theorem II.3 Kolmogorov continuity theorem with simultaneous `κ < H₁` Hölder modification), centered Gaussian absolute moments, and asymptotic equivalence helpers.
- `Papers/arxiv_2410_11546/RLKernel.lean` — $L^2$ inner-product and norm identities (`integral_rlFbmKernel_mul_hypergeometricAnalytic`) and uniform $[0, 1]$ increment bounds for the Riemann–Liouville kernel.
- `Papers/arxiv_2410_11546/MandelbrotIntegral.lean` — Beta/Gamma evaluations of the Mandelbrot–van Ness integral, Proposition A.1, and $L^2$ properties of `mvnPosKernel`/`mvnNegKernel`.
- `Papers/arxiv_2410_11546/HypergeometricAsymptotics.lean` — deterministic hypergeometric formulas (`rlCovFormula`, `rlIncrementVarFormula`, `rlTamsdFormula`), closed-form TAMSD integral (Proposition III.5, Equation (16), and its Appendix A derivation), two-variable ratio filters (`shortRatioFilter`, `longRatioFilter`), Taylor/hypergeometric remainder bounds, and continuous Cesàro limit bridges.
- `Papers/arxiv_2410_11546/WienerHalfLine.lean` — half-line Wiener integrals (`wienerIntegralHalfLine`), Gaussian process laws, two-Brownian independence on `ℝ`, dyadic path extraction (`dyadicSample`), and Tonelli/Fubini disintegration lemmas.
- `Papers/arxiv_2410_11546/WienerConstruction.lean` — three-scale dyadic step approximants and pathwise measurable constructions of `rlFbm`, `mvnFbm`, `rlFbmRE`, and `fbmRE` agreeing almost surely with Wiener integrals.
- `Papers/arxiv_2410_11546/RiemannLiouvilleFBM.lean` — Section III and Appendix A proofs for fixed-exponent RL FBM and standard MVN FBM (Gaussianity, moments, PDFs, hypergeometric autocovariance, TAMSD, increment second moments, and asymptotics).
- `Papers/arxiv_2410_11546/RandomExponentFBM.lean` — Section IV.A results for FBMRE (mixture PDF, $q$-th absolute moments, autocovariance, TAMSD, increment second moment, unit-increment ergodicity dichotomy via Parzen's criterion, and simultaneous `κ < H₁` Hölder continuity).
- `Papers/arxiv_2410_11546/RandomExponentRLFBM.lean` — Section IV.B results for RL FBMRE (mixture PDF, $q$-th absolute moments, hypergeometric autocovariance, TAMSD, increment second moment, non-stationarity and non-ergodicity of unit increments, and trajectory Hölder continuity).
- `Papers/arxiv_2410_11546/TwoPointDistribution.lean` — Section V results under the two-point Hurst law `p • δ_{H₁} + (1 - p) • δ_{H₂}`, joint non-vacuity witness `TwoPointSpace`, and the counterexample and repair for Equation (50).

### Supporting Reusable `PaperLib` Modules

- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/AnalyticContinuation.lean` — real analytic continuation `Real.hypergeometricAnalytic` of `₂F₁(a, b; c; x)` to `(-∞, 1)` via Pfaff's transformation, joint continuity, global measurability, Euler's Beta integral, and power-weighted differentiation.
- `PaperLib/Probability/Ergodic/ParzenCriterion.lean` — Parzen's multidimensional characteristic-function ergodicity criterion (`ProbabilityTheory.isErgodicProcess_iff_parzen_shift`) for strictly stationary processes and ergodicity of fractional Gaussian noise (`ProbabilityTheory.isErgodicProcess_eval_fbmIncrementLaw`).
