module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskGrowth.Defs
public import Mathlib.MeasureTheory.Integral.CircleAverage

import PaperLib.Analysis.Complex.DiskGrowth.TangentCircleAverage

/-!
# Tangent-Circle Average and Chord-Distance Bounds

This module formalizes the tangent-circle average bound and lower- and upper-semicircle
chord-distance bounds (Lemmas 4.7, 4.10, and 4.11 of Tamás Erdélyi, *The number of real zeros of
polynomials with constrained coefficients*, `arXiv:2409.09553`), completely under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_09553.lemma_4_7`, `Papers.arxiv_2409_09553.lemma_4_7_circleAverage`:
  tangent-circle average upper bound in `𝒮_1` on internally tangent subdisks of radius
  `r ∈ [3 / 4, 1)`.
* `Papers.arxiv_2409_09553.lemma_4_10`, `Papers.arxiv_2409_09553.lemma_4_11`:
  lower- and upper-semicircle chord-distance bounds for internally tangent disks of radius
  `r ∈ (0, 1)`.

## Source correspondence

* `main.tex`:
  - Section 4 lines 243–252: `lemma_4_7`.
  - Section 4 lines 308–337: `lemma_4_10`, `lemma_4_11`.
-/

public section

open Metric Set

namespace Papers.arxiv_2409_09553

/-- Tangent-circle average upper bound for functions in `𝒮_1` on any internally tangent subdisk
`Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1` with `r ∈ [3 / 4, 1)`. -/
theorem lemma_4_7 {r : ℝ} (hr : r ∈ Set.Ico (3 / 4 : ℝ) 1) :
    ∃ cr > 0, ∀ {f : ℂ → ℂ}, Complex.IsDiskGrowth 1 f →
      ∀ {z₀ : ℂ}, Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1 →
      (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty →
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ cr :=
  ⟨Complex.tangentCircleAverageBound r, Complex.tangentCircleAverageBound_pos hr,
    fun {_} hf {z₀} hsub htan ↦
      Complex.IsDiskGrowth.integral_log_norm_circle_le_of_tangent (z₀ := z₀) hf hr hsub htan⟩

/-- `Real.circleAverage` formulation of Lemma 4.7 for `𝒮_1` functions on internally tangent
subdisks of radius `r ∈ [3 / 4, 1)`. -/
lemma lemma_4_7_circleAverage {r : ℝ} (hr : r ∈ Set.Ico (3 / 4 : ℝ) 1) :
    ∃ cr > 0, ∀ {f : ℂ → ℂ}, Complex.IsDiskGrowth 1 f →
      ∀ {z₀ : ℂ}, Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1 →
      (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty →
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) z₀ r ≤ cr :=
  ⟨Complex.tangentCircleAverageBound r, Complex.tangentCircleAverageBound_pos hr,
    fun {_} hf {_} hsub htan ↦
      Complex.IsDiskGrowth.circleAverage_log_norm_le_of_tangent hf hr hsub htan⟩

/-- Lower-semicircle chord-distance bound for internally tangent disks of radius `r ∈ (0, 1)`,
with explicit constant `c(r) = (1 - r) / (2 * r) > 0`. -/
theorem lemma_4_10 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (1 - r) / (2 * r) ∧ ∀ {x : ℝ}, x ∈ Set.Icc (-r) r →
      ((1 - r) / (2 * r)) * x ^ 2 ≤
        1 - Real.sqrt (x ^ 2 + (1 - r + Real.sqrt (r ^ 2 - x ^ 2)) ^ 2) :=
  ⟨div_pos (sub_pos.mpr hr.2) (by linarith [hr.1]),
    fun hx ↦ Real.one_sub_dist_tangent_lower_ge hr hx⟩

/-- Upper-semicircle chord-distance bound for internally tangent disks of radius `r ∈ (0, 1)`,
with explicit constant `c(r) = r * (1 - r) > 0`. -/
theorem lemma_4_11 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < r * (1 - r) ∧ ∀ {x : ℝ}, x ∈ Set.Icc (-r) r →
      r * (1 - r) ≤
        1 - Real.sqrt (x ^ 2 + (1 - r - Real.sqrt (r ^ 2 - x ^ 2)) ^ 2) :=
  ⟨mul_pos hr.1 (sub_pos.mpr hr.2),
    fun hx ↦ Real.one_sub_dist_tangent_upper_ge hr hx⟩

end Papers.arxiv_2409_09553
