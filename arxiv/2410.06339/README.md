# Filtered Randomized Smoothing: A New Defense for Robust Modulation Classification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wenhan Zhang, Meiyu Zhong, Ravi Tandon, and Marwan Krunz, *Filtered Randomized Smoothing: A New Defense for Robust Modulation Classification* (`arXiv:2410.06339v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

- **Formalized results (100% of mathematical definitions, constructions, theorems, and remarks)**:
  - **Problem formulation & certified robustness (Section II)**: I/Q signal space `IQWindow W` (`ℝ^{2 × W}`), signal energy `E(x) = ‖x‖₂²`, Signal-to-Perturbation Ratio `SPR(x, δ) = E(x) / E(δ)`, adversarial training objective (Equation (1)), `(ε, α)`-certified robustness (`IsCertifiedRobust`, Definition 1), and randomized smoothing classifier `g(x) = argmax_{c ∈ 𝒴} ℙ(f(x + δ) = c)` (Equation (2)).
  - **Spectral analysis & Butterworth low-pass filter (Section III)**: `N`-point Discrete Fourier Transform (`dft`, `idft`), root-of-unity orthogonality, inversion, Parseval's identity, Butterworth low-pass squared magnitude response `G²(ω) = G₀² / (1 + (ω / ω_c)^{2m})`, DC gain, `-3 dB` cut-off value, frequency monotonicity, order sharpness, `ℓ₂` operator Lipschitz bound `L_lip ≤ |G₀|`, passband power ratio `η`, and SPR improvement under spectral heterogeneity.
  - **Randomized smoothing certified radius (Section IV, Theorem 1)**: Complete, self-contained proof of the Cohen–Rosenfeld–Kolter certified radius theorem under standard Lean axioms via Gaussian Lebesgue densities, likelihood ratios, 1D projections, and Neyman–Pearson half-space dominance, yielding `R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` for `pA_lo, pB_hi ∈ [0, 1]` in `EReal` (`post_smoothing_filtering_certified_radius`, `postFRSCertifiedRadiusEReal`, with `(0, 1)` real-valued specializations `*_Ioo`), the binary/abstain specialization `R = σ * Φ⁻¹(pA_lo)`, and Remark 1 monotonicity properties.
  - **Pre-smoothing filtering certified radius (Section IV, Theorem 2)**: Proof of `R_{Pre-FRS} = R_{rs} / L_{lip}` (`pre_smoothing_filtering_certified_radius`) for composing an `L_{lip}`-Lipschitz filter with an `(R_{rs}, α)`-certified robust randomized smoothing classifier, together with pointwise randomized/deterministic and Butterworth filter instantiations, Remark 2 anti-monotonicity/contraction amplification, and a concrete joint non-vacuity witness on `IQWindow 4` discharging all Theorem 1 and Theorem 2 hypotheses.
- **Empirical evaluation boundary**: Section V reports experimental simulation plots and tables on the RadioML `RML2016.10a` dataset with a `VT-CNN2` neural network classifier under FGSM and PGD attacks; those empirical plots do not state mathematical theorems.

## Module Map

- `Papers/arxiv_2410_06339/Defs.lean`: Signal space, energy, SPR, adversarial training loss, Definition 1 certified robustness (`IsCertifiedRobust`, `IsCertifiedRobustAt`, pointwise `IsDetCertifiedRobust` / `IsStrictDetCertifiedRobust`), randomized smoothing, Pre-FRS/Post-FRS definitions, and standard normal CDF `Φ` and quantile inverse `Φ⁻¹` (`stdGaussianCDFInv` on `(0, 1)` and `stdGaussianCDFInvEReal` on `[0, 1]`).
- `Papers/arxiv_2410_06339/SpectralFilter.lean`: Discrete Fourier Transform, Parseval's identity, Butterworth low-pass filter properties, `ℓ₂` Lipschitz bound, passband power ratio `η`, and SPR improvement.
- `Papers/arxiv_2410_06339/GaussianSmoothing.lean`: Gaussian densities, likelihood ratio identity, 1D inner-product projections, Neyman–Pearson half-space dominance, and proof of the randomized smoothing certified radius theorem on `[0, 1]` (and `(0, 1)` specializations) under standard Lean axioms.
- `Papers/arxiv_2410_06339/FilteredRS.lean`: Theorem 1 (Post-FRS on `[0, 1]` and `(0, 1)`), Theorem 2 (Pre-FRS and pointwise deterministic/Butterworth specializations), Remarks 1 and 2, and a verified joint non-vacuity witness on `IQWindow 4`.

## Formalization Notes

- **Extended-real quantile inverse on `[0, 1]`**: Theorem 1 in the paper states `pA_lo, pB_hi ∈ [0, 1]` with `R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))`. We formalize the full `[0, 1]` domain in `EReal` via `stdGaussianCDFInvEReal` (`0 ↦ -∞`, `1 ↦ +∞`), proving `R = +∞` in the non-indeterminate boundary cases (`pB_hi = 0 < pA_lo` or `pB_hi < 1 = pA_lo`) while mapping the indeterminate `(0, 0)` and `(1, 1)` cases to `⊥` (empty ball), and provide real-valued `(0, 1)` specializations (`*_Ioo`).
- **Pointwise deterministic Theorem 2 helpers**: While Definition 1 (`IsCertifiedRobust`) and randomized Theorem 2 quantify uniformly over `x` as in the paper, the auxiliary deterministic Theorem 2 specializations (`IsDetCertifiedRobust`, `IsStrictDetCertifiedRobust`) are stated pointwise at `x` / `f_filter x` so they compose directly with pointwise Theorem 1 without forcing deterministic classifiers to be constant on connected normed spaces.
- **Source equation cross-reference**: In Section IV, Theorem 1 refers to "Equation (1)" for the randomized smoothing definition `g(x)`, which appears as Equation `(2)` in the compiled manuscript; all mathematical statements and proofs in `arXiv:2410.06339v1` are sound.

## Source & Attribution

- **Title**: *Filtered Randomized Smoothing: A New Defense for Robust Modulation Classification*
- **Author(s)**: Wenhan Zhang, Meiyu Zhong, Ravi Tandon, Marwan Krunz
- **Copyright**: Copyright © 2024 Wenhan Zhang, Meiyu Zhong, Ravi Tandon, Marwan Krunz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06339 (`arXiv:2410.06339v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
