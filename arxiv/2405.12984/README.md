# Approximation of the Gompertz Function with a Multilogistic Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximation of the Gompertz function with a multilogistic function*
- **Author(s)**: Grzegorz Rzadkowski
- **Copyright**: Copyright © 2024 Grzegorz Rzadkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12984 (`arXiv:2405.12984v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization proves the mathematical results of `arXiv:2405.12984` in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with reusable one-dimensional continuous wavelet infrastructure in [`PaperLib.Analysis.Fourier.ContinuousWavelet.Admissibility`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ContinuousWavelet/Admissibility.lean) and [`PaperLib.Analysis.Fourier.ContinuousWavelet.Transform`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ContinuousWavelet/Transform.lean):

- **Gompertz and logistic ODEs (Section 1)**: explicit closed-form solutions, initial-condition inflection-time relations, global uniqueness of solutions, monotonicity, asymptotic limits, and second-derivative inflection-point characterizations (supporting both positive and negative saturation levels for the logistic curve).
- **Continuous wavelet transform, admissibility, and second-order logistic wavelets (Section 2)**: general $L^1 \cap L^2$ wavelet admissibility necessity and Daubechies sufficiency, $L^2$-norm invariance under dilation and translation, CWT Cauchy–Schwarz bound and extremality/uniqueness, and for $\psi_2(t) = \sqrt{30}(e^{-2t} - e^{-t})/(1 + e^{-t})^3$ its equivalence to $\sqrt{30}\,\sigma''(t)$, admissibility, vanishing integral, and unit $L^2$-normalization.
- **Wavelet extremality lemma and saturation recovery (Section 3)**: identity $y''(t) = (y_{\mathrm{sat}} / (\sqrt{30}\,a^{3/2})) \psi_2^{a,b}(t)$, proof that $(T^{\mathrm{wav}} y'')(c,d)$ attains its strict global maximum ($y_{\mathrm{sat}} > 0$) or strict global minimum ($y_{\mathrm{sat}} < 0$) uniquely at $(c, d) = (a, b)$, and exact saturation-level recovery $y_{\mathrm{sat}} = \sqrt{30}\,a^{3/2} (T^{\mathrm{wav}} y'')(a, b)$.
- **Multilogistic approximation, verified finite-sample bounds, and affine rescaling (Sections 3–4)**: central first and second differences, asymptotic saturation limits, kernel-verified outward-rounded interval enclosures on `n = 0, \dots, 201` confirming the initial and optimized three-wave error bounds (`maxAbsError`, `sampleRMSE`, coefficient of determination `varianceAccountedFor`, and squared Pearson correlation `empiricalCorrelation ^ 2`), a global uniform error bound `≤ 526` on all of `ℝ` for the optimized three-wave fit, and the affine-rescaling theorem giving the uniform relative bound `|xSat| * (526 / 100000)` for arbitrary Gompertz parameters.

Interactive MATLAB Wavelet Toolbox scalogram plotting and numerical optimization runs (producing Figures 1–6 and candidate parameter values) are computational tooling rather than formal theorems and are outside the deductive scope; the stated parameter fits and error bounds themselves are formally proved. For the initial three-wave fit, the formal bounds distinguish the coefficient of determination (`1 - SS_res / SS_tot ∈ (0.9994, 0.9995)`) from the squared Pearson correlation (`r^2 ∈ (0.99975, 0.99985)`, matching the reported `R^2 = 0.9998`), and establish exact integer brackets around the rounded summary figures (`max ∈ (1808, 1809)`, `RMSE ∈ (968, 969)` for the initial fit; `max ∈ (525, 526)`, `RMSE ∈ (160, 161)`, `R^2 ∈ (0.9999845, 0.9999855)` for the optimized fit).

## Section-to-Module Mapping

| Source location | Formalized modules |
|:--- |:--- |
| Section 1 (`\section{Introduction}`, Eqs. (1a)–(1d)) | [`Papers.arxiv_2405_12984.GrowthCurves`](Papers/arxiv_2405_12984/GrowthCurves.lean) |
| Section 2 (`\section{Logistic wavelets}`, Eqs. (3a)–(3c)) | [`PaperLib.Analysis.Fourier.ContinuousWavelet.Admissibility`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ContinuousWavelet/Admissibility.lean), [`PaperLib.Analysis.Fourier.ContinuousWavelet.Transform`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ContinuousWavelet/Transform.lean), [`Papers.arxiv_2405_12984.LogisticWavelet`](Papers/arxiv_2405_12984/LogisticWavelet.lean) |
| Section 3 (`\section{Applications}`, `lemma*`, Eqs. (4a)–(4b), (5a)–(5c)) | [`Papers.arxiv_2405_12984.LogisticWavelet`](Papers/arxiv_2405_12984/LogisticWavelet.lean), [`Papers.arxiv_2405_12984.NumericalBounds`](Papers/arxiv_2405_12984/NumericalBounds.lean), [`Papers.arxiv_2405_12984.MultilogisticApprox`](Papers/arxiv_2405_12984/MultilogisticApprox.lean) |
| Section 4 (`\section{Conclusions}`, affine rescaling) | [`Papers.arxiv_2405_12984.MultilogisticApprox`](Papers/arxiv_2405_12984/MultilogisticApprox.lean) |
| Umbrella module | [`Papers.arxiv_2405_12984`](Papers/arxiv_2405_12984/) |
