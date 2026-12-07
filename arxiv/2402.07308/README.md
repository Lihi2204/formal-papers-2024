# The Aubin–Lions–Dubinskiĭ Theorems on Compactness in Bochner Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harald Hanche-Olsen and Helge Holden, *"The Aubin–Lions–Dubinskiĭ theorems on compactness in Bochner spaces"* (`arXiv:2402.07308v2`).

## Formalization Notes

### 1. Exponent Range in the Dubinskiĭ–Barrett–Süli Compactness Theorem (`Section 1`, line 239)

- **Source location**: `main.tex` (`arXiv:2402.07308v2`), Section 1, line 239, inside `\begin{theorem*}[{\cite[Thm.~1, p.\ 229]{dubinskii-1965}, \cite[Thm.\ 2.1]{barrett-suli-2012}}]`.
- **Printed statement**: The theorem hypothesis is printed as
  `p, p₁ ∈ [0, ∞]` with `(p, p₁) ≠ (∞, 1)`.
- **Note**: In Barrett and Süli (2012, Theorem 2.1), the sharp exponent range is `p, p₁ ∈ [1, ∞]` with `(p, p₁) ≠ (∞, 1)`. When `p₁ ∈ [0, 1)`, control of `∫₀ᵀ ‖u_t(t)‖_{A₁}^{p₁} dt` does not control time increments `‖u(t + h) - u(t)‖_{A₁}` in `L¹` or `Lᵖ`. Specifically, taking `T = 1`, `M = A₀ = A₁ = ℝ`, `p = 1`, and `p₁ = 1/2`, let `wₙ(t) = φₙ(2ⁿ t)` be the continuous piecewise-linear regularization of the `n`-th Rademacher function obtained by replacing each jump at `m / 2ⁿ` (`1 ≤ m < 2ⁿ`) with an affine ramp of half-width `2^{-(4n + 2)}` in `t`. Then:
  1. `|wₙ(t)| ≤ 1` everywhere, so `‖wₙ‖_{L¹(0, 1)} ≤ 1`;
  2. `wₙ(t) = wₙ(0) + ∫₀ᵗ gₙ(s) ds` for all `t ∈ [0, 1]`, where `|gₙ(t)| = 2^{4n + 2}` on `2ⁿ - 1` intervals of length `2^{-(4n + 1)}` and `0` elsewhere, so
     `∫₀¹ |gₙ(t)|^{1/2} dt = (2ⁿ - 1) · 2^{-(4n + 1)} · 2^{2n + 1} ≤ 2⁻ⁿ ≤ 1`;
  3. yet `‖wₘ - wₙ‖_{L¹(0, 1)} ≥ 1 / 2` for all distinct `m, n ≥ 1`, so `(wₙ)` has no convergent subsequence in `L¹(0, 1; ℝ)`.
- **Lean counterexample**: `Papers.arxiv_2402_07308.dubinskii_barrett_suli_zero_exponent_counterexample` in [`ErrataCounterexample.lean`](Papers/arxiv_2402_07308/ErrataCounterexample.lean).
- **Sharp amended theorem**: `Papers.arxiv_2402_07308.dubinskii_barrett_suli_compactness` in [`Introduction.lean`](Papers/arxiv_2402_07308/Introduction.lean), stated and proved for `p, p₁ ∈ [1, ∞]` with `(p, p₁) ≠ (∞, 1)`.

## Source & Attribution

- **Title**: *The Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces*
- **Author(s)**: Harald Hanche-Olsen, Helge Holden
- **Copyright**: Copyright © 2024 Harald Hanche-Olsen, Helge Holden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07308 (`arXiv:2402.07308v2`); Published in *Pure and Applied Functional Analysis*, Volume 9, No. 5, pp. 1133–1144 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, and theorems across Sections 1–3 of `arXiv:2402.07308v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Section 1 surveys classical interpolation inequalities (Aubin–Lions, Aubin–Lions–Dubinskiĭ, and the Chen–Jüngel–Liu nonlinear Ehrling lemma), the Chen–Jüngel–Liu compactness theorem on `(0, T)` for `p ∈ [1, ∞]`, and the Dubinskiĭ–Barrett–Süli compactness theorem for weak time derivatives. In `main.tex` line 239, the exponent range in the Dubinskiĭ–Barrett–Süli theorem is printed as `p, p₁ ∈ [0, ∞]` with `(p, p₁) ≠ (∞, 1)`; we formalize the sharp amended theorem on `p, p₁ ∈ [1, ∞]` with `(p, p₁) ≠ (∞, 1)` (Barrett and Süli 2012, Theorem 2.1) and provide a compiling counterexample at `p = 1`, `p₁ = 1/2` in `## Formalization Notes` and `ErrataCounterexample.lean`.
- Section 2 develops Bochner measurability and Kolmogorov–Riesz–Aubin–Simon compactness on `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`), compactly gauged cones, uniform `Lᵖ`-integrability, compactness of bounded cone-valued subsets in `Lᵖ(ℝᵈ; B)`, and the Chen–Jüngel–Liu theorem on `ℝᵈ` (`1 ≤ p < ∞`).
- Section 3 deduces the bounded-interval compactness theorems on `(0, T)` (`1 ≤ p < ∞`) from the Euclidean results via zero-extension from `(0, T)` to `ℝ`.

## Module Map

### Paper Modules (`Papers/arxiv_2402_07308/`)

| Paper Section / Result | Module | Key Declarations (`Papers.arxiv_2402_07308.*`) |
| --- | --- | --- |
| Sec. 1: Aubin–Lions, Aubin–Lions–Dubinskiĭ & CJL (`p ∈ [1, ∞]`) | [`AubinLions.lean`](Papers/arxiv_2402_07308/AubinLions.lean) | `aubinLions_inequality`, `aubinLionsDubinskii_inequality`, `chenJungelLiu_nonlinear_ehrling`, `totallyBounded_interval_cjl_of_lt_top`, `totallyBounded_interval_cjl_top` |
| Sec. 1: Dubinskiĭ–Barrett–Süli compactness (`p, p₁ ∈ [1, ∞]`) | [`Introduction.lean`](Papers/arxiv_2402_07308/Introduction.lean) | `dubinskii_barrett_suli_compactness` |
| Sec. 1 (line 239): Zero-exponent counterexample (`p = 1, p₁ = 1/2`) | [`ErrataCounterexample.lean`](Papers/arxiv_2402_07308/ErrataCounterexample.lean) | `smoothedRademacher`, `smoothedRademacherDeriv`, `dubinskii_barrett_suli_zero_exponent_counterexample` |
| Sec. 2: Bochner compactness on `ℝᵈ` (`1 ≤ p < ∞`) | [`EuclideanBochner.lean`](Papers/arxiv_2402_07308/EuclideanBochner.lean) | `totallyBounded_bochner_euclidean_iff`, `GaugedCone.isCompact_closure_sublevel_iff_of_pos`, `GaugedCone.IsCompactlyGauged.exists_unitRescaledCone`, `exists_upperHalfPlane_nonMeasurable_gauge`, `totallyBounded_euclidean_of_compactlyGaugedCone`, `totallyBounded_euclidean_cjl`, `exists_nontrivial_euclidean_cjl_witness` |
| Sec. 3: Bounded-interval Bochner compactness (`1 ≤ p < ∞`) | [`BoundedInterval.lean`](Papers/arxiv_2402_07308/BoundedInterval.lean) | `isIntervalLpEquicontinuous_bochner_iff`, `isLpEquivanishing_extendByZeroEuclideanIoo`, `isLpEquicontinuous_extendByZeroEuclideanIoo_of_isBounded`, `totallyBounded_interval_of_compactlyGaugedCone`, `totallyBounded_interval_cjl`, `exists_nontrivial_interval_cjl_witness` |

### Supporting General Theory (`PaperLib/Analysis/BochnerCompactness/`)

- `PaperLib.Analysis.BochnerCompactness.GaugedCone`: compactly gauged cones (`MeasureTheory.GaugedCone`), sublevel compactness, linear-operator cone constructor, and abstract Ehrling-type inequalities.
- `PaperLib.Analysis.BochnerCompactness.KolmogorovRiesz`: metric resolution compactness criterion (`Metric.totallyBounded_of_approx`) and Kolmogorov–Riesz–Aubin–Simon compactness in Bochner `Lᵖ` spaces.
- `PaperLib.Analysis.BochnerCompactness.ConeCompactness`: `Lᵖ`-gauge norms (`MeasureTheory.lpGaugeNorm`), uniform `Lᵖ`-integrability for compactly gauged cones, and general measure-space cone compactness.
- `PaperLib.Analysis.BochnerCompactness.IntervalEquicontinuity`: bounded-interval `Lᵖ`-equicontinuity (`MeasureTheory.IsIntervalLpEquicontinuous`) and zero-extension from `(0, T)` to `ℝ`.
