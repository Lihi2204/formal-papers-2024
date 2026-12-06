module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.ZetaExtremeMeasure

import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Classical-RH Headline Bounds for `-ζ'/ζ` Near the `1`-Line

This module specializes the conditional Riemann-hypothesis bounds for $\zeta(s)$ from `Defs` and
`ZetaExtremeMeasure` via `PaperLib.RiemannZeta.riemannHypothesis` (backed by the registered
canonical classical `RH` megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`), isolating the
classical `RH` pillar from `GeneralizedRiemannHypothesis` and from the $0$-axiom
`*_of_riemannHypothesis` lemmas.

## Main declarations

- `isZeroFreeRectZeta`: zero-free rectangle $(\sigma_0, 1] \times [t - Y - 2, t + Y + 2]$ for
  $\zeta(s)$ when $\sigma_0 \ge 1 / 2$ and $t \ge Y + 3$.
- `volume_largeLogDerivSet_ge`: **Theorem 1.2 (`\label{thm2}`, classical-RH headline)** —
  for every `A > 0`, `β ∈ (0, 1)`, `x > 0`, and `ε > 0`, for all sufficiently large `T`,
  `volume (largeLogDerivSet A β T x) ≥ ENNReal.ofReal (T ^ (1 - (1 - β) * exp (-x) - ε))`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`):
  - Theorem 1.2 (`\label{thm2}`, lines 197–203: `"Assuming RH."`) and Section 4
    (`\label{proofthm2}`, line 478: `"Assuming RH, we can neglect the contribution from ..."`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the Section 3 resonator weight
erratum inherited through `ZetaExtremeMeasure`).
-/

public section

open Complex Real Filter Set MeasureTheory

namespace Papers.arxiv_2404_17250

/-- Classical-RH specialization of `isZeroFreeRectZeta_of_riemannHypothesis`: every rectangle
$(\sigma_0, 1] \times [t - Y - 2, t + Y + 2]$ with $\sigma_0 \ge 1 / 2$ and $t \ge Y + 3$ (which
avoids the pole at $s = 1$) is zero-free for $\zeta(s)$.

Specializes `isZeroFreeRectZeta_of_riemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`
(backed by the registered canonical classical `RH` megatheorem
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`).
-/
theorem isZeroFreeRectZeta {σ₀ t Y : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) (ht : Y + 3 ≤ t) :
    IsZeroFreeRectZeta σ₀ t Y :=
  isZeroFreeRectZeta_of_riemannHypothesis PaperLib.RiemannZeta.riemannHypothesis hσ₀ ht

/-- **Theorem 1.2 (`\label{thm2}`, classical-RH headline)**: for every `A > 0`, `β ∈ (0, 1)`,
`x > 0`, and `ε > 0`, for all sufficiently large `T`,
`volume (largeLogDerivSet A β T x) ≥ ENNReal.ofReal (T ^ (1 - (1 - β) * exp (-x) - ε))`.

Specializes `volume_largeLogDerivSet_ge_of_riemannHypothesis` via
`PaperLib.RiemannZeta.riemannHypothesis` (backed by the registered canonical classical `RH`
megatheorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`).
-/
theorem volume_largeLogDerivSet_ge {A β x ε : ℝ}
    (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (T ^ (1 - (1 - β) * Real.exp (-x) - ε)) ≤
          MeasureTheory.volume (largeLogDerivSet A β T x) :=
  volume_largeLogDerivSet_ge_of_riemannHypothesis
    PaperLib.RiemannZeta.riemannHypothesis hA hβ0 hβ1 hx hε

end Papers.arxiv_2404_17250

end
