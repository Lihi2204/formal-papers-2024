module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Marie George, "Hypergeometric
   Distribution Revisited: Tail Inequalities, Confidence Bounds and Sample Sizes",
   arXiv:2405.06722, https://arxiv.org/abs/2405.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06722.TailInequalities
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Confidence Intervals, Necessary Sample Sizes, and Extended Scandinavian Example

Formalization of Sections 4, 5, and 6 of Anne-Marie George, *Hypergeometric Distribution
Revisited: Tail Inequalities, Confidence Bounds and Sample Sizes* (`arXiv:2405.06722`, 2024).

## Main declarations

- `Papers.arxiv_2405_06722.confRadiusC1`, `confRadiusC2`, `confRadius`, and
  `confidence_interval_given_delta_C1`, `confidence_interval_given_delta_C2`,
  `confidence_interval_given_delta`: confidence interval half-widths `(C1)`–`(C2)` for a given
  confidence level `1 - δ`.
- `Papers.arxiv_2405_06722.confTailProbD1`, `confTailProbD2`, `confTailProb`, and
  `confidence_interval_given_bound_D1`, `confidence_interval_given_bound_D2`,
  `confidence_interval_given_bound`: confidence error levels `(D1)`–`(D2)` for a given
  approximation bound `c`.
- `Papers.arxiv_2405_06722.sampleSizeBoundS1`, `sampleSizeBoundS2`,
  `sampleSizeSimpleBoundS2`, and `sample_size_S1`, `sample_size_S2`,
  `sampleSizeSimpleBoundS2_lt_sampleSizeBoundS2`,
  `sampleSizeBoundS1_le_sampleSizeBoundS2_iff`: necessary sample sizes `(S1)`–`(S2)` and regime
  threshold `N ≤ c ^ 2 / y - 2`.
- `Papers.arxiv_2405_06722.scand_sample_fraction`, `scand_estimated_total`,
  `scand_confRadius_C1_lt_B1`, `scand_confRadius_C1_bounds`, `scand_confTailProb_D1_lt_B1`,
  `scand_confTailProb_D1_bounds`, `scand_sampleSize_regime_and_bounds`: worked Scandinavian
  health study example.

## Source correspondence

- `main.tex` (`arXiv:2405.06722`):
  - Section 4, Lemma 7,
    Corollary 5.
  - Section 5, Lemma 8.
  - Section 6.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_06722

private lemma sampleSize_params_pos {N : ℕ} (hN : 1 ≤ N) {c δ : ℝ} (hc : 0 < c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < (N : ℝ) ∧ 0 < -(1 / 2 : ℝ) * Real.log (δ / 2) ∧
      0 < ((N : ℝ) / c) ^ 2 ∧
      0 < (N : ℝ) + ((N : ℝ) / c) ^ 2 * (-(1 / 2 : ℝ) * Real.log (δ / 2)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hy_pos : 0 < -(1 / 2 : ℝ) * Real.log (δ / 2) := by
    have : Real.log (δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hx_pos : 0 < ((N : ℝ) / c) ^ 2 := by positivity
  exact ⟨hN_pos, hy_pos, hx_pos, by positivity⟩

private lemma prob_mem_Icc_estimate_of_concentration {N M n : ℕ} (hM : M ≤ N) (hn0 : 0 < n)
    (hn : n ≤ N) {c B : ℝ}
    (hconc : (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (c / (N : ℝ)) * (n : ℝ) ≤ |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|} ≤ B) :
    1 - B ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
  have _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hM hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hn0.trans_le hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let sGood : Set ℕ := {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
    (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)}
  let sBad : Set ℕ := {i : ℕ | (c / (N : ℝ)) * (n : ℝ) ≤
    |(i : ℝ) - (n : ℝ) * ((M : ℝ) / (N : ℝ))|}
  have hcompl : sGoodᶜ ⊆ sBad := by
    intro i hi
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le,
      sGood, sBad, le_abs] at hi ⊢
    rcases hi with hlt | hgt
    · left
      have h1 : (n : ℝ) * ((M : ℝ) / (N : ℝ)) < (i : ℝ) - c * (n : ℝ) / (N : ℝ) := by
        rw [lt_sub_iff_add_lt] at hlt
        have hmul := mul_lt_mul_of_pos_right hlt hn_pos
        have hdiv2 : (i : ℝ) / (n : ℝ) * (N : ℝ) * (n : ℝ) = (i : ℝ) * (N : ℝ) := by
          field_simp [hn_pos.ne']
        have hN_lt : (n : ℝ) * (M : ℝ) + c * (n : ℝ) < (i : ℝ) * (N : ℝ) := by linarith
        have hN_div : ((n : ℝ) * (M : ℝ) + c * (n : ℝ)) / (N : ℝ) < (i : ℝ) :=
          (div_lt_iff₀ hN_pos).mpr hN_lt
        linarith [show ((n : ℝ) * (M : ℝ) + c * (n : ℝ)) / (N : ℝ) =
          (n : ℝ) * ((M : ℝ) / (N : ℝ)) + c * (n : ℝ) / (N : ℝ) by ring]
      rw [div_mul_eq_mul_div]
      linarith
    · right
      have h1 : (i : ℝ) + c * (n : ℝ) / (N : ℝ) < (n : ℝ) * ((M : ℝ) / (N : ℝ)) := by
        have hmul := mul_lt_mul_of_pos_right hgt hn_pos
        have hdiv2 : (i : ℝ) / (n : ℝ) * (N : ℝ) * (n : ℝ) = (i : ℝ) * (N : ℝ) := by
          field_simp [hn_pos.ne']
        have hN_div : (i : ℝ) < ((M : ℝ) * (n : ℝ) - c * (n : ℝ)) / (N : ℝ) :=
          (lt_div_iff₀ hN_pos).mpr (by linarith)
        linarith [show ((M : ℝ) * (n : ℝ) - c * (n : ℝ)) / (N : ℝ) =
          (n : ℝ) * ((M : ℝ) / (N : ℝ)) - c * (n : ℝ) / (N : ℝ) by ring]
      rw [div_mul_eq_mul_div]
      linarith
  have hprob_add : (TauCeti.Probability.hypergeometricMeasure N M n).real sGood +
      (TauCeti.Probability.hypergeometricMeasure N M n).real sGoodᶜ = 1 :=
    probReal_add_probReal_compl MeasurableSet.of_discrete
  have hbad_le : (TauCeti.Probability.hypergeometricMeasure N M n).real sGoodᶜ ≤ B :=
    (measureReal_mono hcompl).trans hconc
  linarith

/-! ### Section 4: Confidence Intervals (Lemma 7 and Corollary 5) -/

/-- Confidence interval half-width `(C1)` from Lemma 7:
`N * sqrt (-((N - n + 1) / (2 * n * N)) * log (δ / 2))`. -/
noncomputable def confRadiusC1 (N n : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ) * Real.sqrt (-(((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ))) * Real.log (δ / 2))

/-- Confidence interval half-width `(C2)` from Lemma 7:
`N * sqrt (-(((N - n) * (n + 1)) / (2 * n ^ 2 * N)) * log (δ / 2))`. -/
noncomputable def confRadiusC2 (N n : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ) * Real.sqrt (-((((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) /
    (2 * (n : ℝ) ^ 2 * (N : ℝ))) * Real.log (δ / 2))

/-- Piecewise confidence interval half-width from Lemma 7,
using `(C1)` for `n ≤ N / 2` and `(C2)` for `n > N / 2`. -/
noncomputable def confRadius (N n : ℕ) (δ : ℝ) : ℝ :=
  if (n : ℝ) ≤ (N : ℝ) / 2 then confRadiusC1 N n δ else confRadiusC2 N n δ

/-- Lemma 7 `(C1)`: for `M ≤ N`, `1 ≤ n ≤ N`, and
`0 < δ < 2`, `M ∈ [(i / n) * N - c, (i / n) * N + c]` with probability at least `1 - δ` for
`c = confRadiusC1 N n δ`. -/
theorem confidence_interval_given_delta_C1 {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    1 - δ ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - confRadiusC1 N n δ)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + confRadiusC1 N n δ)} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hn1 hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnN_cast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
  have hnum_pos : 0 < (N : ℝ) - (n : ℝ) + 1 := by linarith
  have hden_pos : 0 < 2 * (n : ℝ) * (N : ℝ) := by positivity
  have hlog_neg : Real.log (δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
  have hrad_pos : 0 < -(((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ))) * Real.log (δ / 2) := by
    have : 0 < ((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ)) := div_pos hnum_pos hden_pos
    nlinarith
  have hc_pos : 0 < confRadiusC1 N n δ := mul_pos hN_pos (Real.sqrt_pos.mpr hrad_pos)
  set t : ℝ := confRadiusC1 N n δ / (N : ℝ)
  have ht_pos : 0 < t := div_pos hc_pos hN_pos
  refine prob_mem_Icc_estimate_of_concentration hM hn1 hnN ?_
  refine (concentration_bound_B2 hM hn1 hnN ht_pos).trans_eq ?_
  rw [concentrationBoundB2_def]
  dsimp [t, confRadiusC1]
  rw [mul_div_cancel_left₀ _ hN_pos.ne', Real.sq_sqrt hrad_pos.le]
  have hexp_eq : -2 * (-(((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ))) * Real.log (δ / 2)) *
      (n : ℝ) * ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1)) = Real.log (δ / 2) := by
    field_simp [hN_pos.ne', hn_pos.ne', hnum_pos.ne']
  rw [hexp_eq, Real.exp_log (by linarith)]
  ring

/-- Lemma 7 `(C2)`: for `M ≤ N`, `1 ≤ n < N`, and
`0 < δ < 2`, `M ∈ [(i / n) * N - c, (i / n) * N + c]` with probability at least `1 - δ` for
`c = confRadiusC2 N n δ`. -/
theorem confidence_interval_given_delta_C2 {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    1 - δ ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - confRadiusC2 N n δ)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + confRadiusC2 N n δ)} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnN_cast : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hnN
  have hsub_pos : 0 < (N : ℝ) - (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
  have hden_pos : 0 < 2 * (n : ℝ) ^ 2 * (N : ℝ) := by positivity
  have hlog_neg : Real.log (δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
  have hrad_pos : 0 < -((((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) /
      (2 * (n : ℝ) ^ 2 * (N : ℝ))) * Real.log (δ / 2) := by
    have : 0 < (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2 * (N : ℝ)) :=
      div_pos (mul_pos hsub_pos hn1_pos) hden_pos
    nlinarith
  have hc_pos : 0 < confRadiusC2 N n δ := mul_pos hN_pos (Real.sqrt_pos.mpr hrad_pos)
  set t : ℝ := confRadiusC2 N n δ / (N : ℝ)
  have ht_pos : 0 < t := div_pos hc_pos hN_pos
  refine prob_mem_Icc_estimate_of_concentration hM hn1 hnN.le ?_
  refine (concentration_bound_B4 hM hn1 hnN ht_pos).trans_eq ?_
  rw [concentrationBoundB4_def]
  dsimp [t, confRadiusC2]
  rw [mul_div_cancel_left₀ _ hN_pos.ne', Real.sq_sqrt hrad_pos.le]
  have hexp_eq : -2 * (-((((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) /
      (2 * (n : ℝ) ^ 2 * (N : ℝ))) * Real.log (δ / 2)) * (n : ℝ) *
      (((n : ℝ) * (N : ℝ)) / (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1))) = Real.log (δ / 2) := by
    field_simp [hN_pos.ne', hn_pos.ne', hsub_pos.ne', hn1_pos.ne']
  rw [hexp_eq, Real.exp_log (by linarith)]
  ring

/-- Lemma 7 (`\label{le:confidence-intervals-c}`, combined piecewise statement): for `M ≤ N`,
`1 ≤ n < N`, and `0 < δ < 2`, `M ∈ [(i / n) * N - confRadius N n δ, (i / n) * N + confRadius N n δ]`
with probability at least `1 - δ`. -/
theorem confidence_interval_given_delta {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    1 - δ ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - confRadius N n δ)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + confRadius N n δ)} := by
  dsimp [confRadius]
  split_ifs
  · exact confidence_interval_given_delta_C1 hM hn1 hnN.le hδ0 hδ2
  · exact confidence_interval_given_delta_C2 hM hn1 hnN hδ0 hδ2

/-- Error probability bound `(D1)` from Corollary 5:
`2 * exp (-2 * c ^ 2 * n / (N * (N - n + 1)))`. -/
noncomputable def confTailProbD1 (N n : ℕ) (c : ℝ) : ℝ :=
  2 * Real.exp (-2 * c ^ 2 * ((n : ℝ) / ((N : ℝ) * ((N : ℝ) - (n : ℝ) + 1))))

/-- Error probability bound `(D2)` from Corollary 5:
`2 * exp (-2 * c ^ 2 * n ^ 2 / (N * (N - n) * (n + 1)))`. -/
noncomputable def confTailProbD2 (N n : ℕ) (c : ℝ) : ℝ :=
  2 * Real.exp (-2 * c ^ 2 * ((n : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1))))

/-- Piecewise error probability bound from Corollary 5,
using `(D1)` for `n ≤ N / 2` and `(D2)` for `n > N / 2`. -/
noncomputable def confTailProb (N n : ℕ) (c : ℝ) : ℝ :=
  if (n : ℝ) ≤ (N : ℝ) / 2 then confTailProbD1 N n c else confTailProbD2 N n c

/-- Corollary 5 `(D1)`: for `M ≤ N`, `1 ≤ n ≤ N`, and
`0 < c`, `M ∈ [(i / n) * N - c, (i / n) * N + c]` with probability at least
`1 - confTailProbD1 N n c`. -/
theorem confidence_interval_given_bound_D1 {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {c : ℝ} (hc : 0 < c) :
    1 - confTailProbD1 N n c ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hn1 hnN)
  have hnN_cast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
  have hnum_pos : 0 < (N : ℝ) - (n : ℝ) + 1 := by linarith
  have ht_pos : 0 < c / (N : ℝ) := div_pos hc hN_pos
  refine prob_mem_Icc_estimate_of_concentration hM hn1 hnN ?_
  refine (concentration_bound_B2 hM hn1 hnN ht_pos).trans_eq ?_
  rw [concentrationBoundB2_def]
  dsimp [confTailProbD1]
  congr 2
  field_simp [hN_pos.ne', hnum_pos.ne']

/-- Corollary 5 `(D2)`: for `M ≤ N`, `1 ≤ n < N`, and
`0 < c`, `M ∈ [(i / n) * N - c, (i / n) * N + c]` with probability at least
`1 - confTailProbD2 N n c`. -/
theorem confidence_interval_given_bound_D2 {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n < N)
    {c : ℝ} (hc : 0 < c) :
    1 - confTailProbD2 N n c ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnN_cast : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hnN
  have hsub_pos : 0 < (N : ℝ) - (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
  have ht_pos : 0 < c / (N : ℝ) := div_pos hc hN_pos
  refine prob_mem_Icc_estimate_of_concentration hM hn1 hnN.le ?_
  refine (concentration_bound_B4 hM hn1 hnN ht_pos).trans_eq ?_
  rw [concentrationBoundB4_def]
  dsimp [confTailProbD2]
  congr 2
  field_simp [hN_pos.ne', hsub_pos.ne', hn1_pos.ne']

/-- Corollary 5 (`\label{le:confidence-intervals-d}`, combined piecewise statement): for `M ≤ N`,
`1 ≤ n < N`, and `0 < c`, `M ∈ [(i / n) * N - c, (i / n) * N + c]` with probability at least
`1 - confTailProb N n c`. -/
theorem confidence_interval_given_bound {N M n : ℕ} (hM : M ≤ N) (hn1 : 1 ≤ n) (hnN : n < N)
    {c : ℝ} (hc : 0 < c) :
    1 - confTailProb N n c ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
  dsimp [confTailProb]
  split_ifs
  · exact confidence_interval_given_bound_D1 hM hn1 hnN.le hc
  · exact confidence_interval_given_bound_D2 hM hn1 hnN hc

/-! ### Section 5: Necessary Sample Sizes (Lemma 8) -/

/-- Sample-size threshold `(S1)` from Lemma 8:
`((N + 1) * x * y) / (N + x * y)` where `x = (N / c) ^ 2` and `y = -(1 / 2) * log (δ / 2)`. -/
noncomputable def sampleSizeBoundS1 (N : ℕ) (c δ : ℝ) : ℝ :=
  let x : ℝ := ((N : ℝ) / c) ^ 2
  let y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  ((N : ℝ) + 1) * x * y / ((N : ℝ) + x * y)

/-- Sample-size threshold `(S2)` from Lemma 8:
`((N - 1) * x * y) / (2 * (N + x * y)) + sqrt ((((N - 1) * x * y) / (2 * (N + x * y))) ^ 2 +
N * x * y / (N + x * y))` where `x = (N / c) ^ 2` and `y = -(1 / 2) * log (δ / 2)`. -/
noncomputable def sampleSizeBoundS2 (N : ℕ) (c δ : ℝ) : ℝ :=
  let x : ℝ := ((N : ℝ) / c) ^ 2
  let y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  let b : ℝ := ((N : ℝ) - 1) * x * y / (2 * ((N : ℝ) + x * y))
  b + Real.sqrt (b ^ 2 + (N : ℝ) * x * y / ((N : ℝ) + x * y))

/-- Simpler conservative lower bound on `(S2)` from Lemma 8:
`N * x * y / (N + x * y)`. -/
noncomputable def sampleSizeSimpleBoundS2 (N : ℕ) (c δ : ℝ) : ℝ :=
  let x : ℝ := ((N : ℝ) / c) ^ 2
  let y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  (N : ℝ) * x * y / ((N : ℝ) + x * y)

/-- Lemma 8 `(S1)`: for `1 ≤ N`, `M ≤ N`, `n ≤ N`, `0 < c`, and
`0 < δ < 1`, if `sampleSizeBoundS1 N c δ ≤ n`, then `M ∈ [(i / n) * N - c, (i / n) * N + c]` with
probability at least `1 - δ`. -/
theorem sample_size_S1 {N M n : ℕ} (hN : 1 ≤ N) (hM : M ≤ N) (hnN : n ≤ N) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn_ge : sampleSizeBoundS1 N c δ ≤ (n : ℝ)) :
    1 - δ ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
  obtain ⟨hN_pos, hy_pos, hx_pos, hden_pos⟩ := sampleSize_params_pos hN hc hδ0 hδ1
  set x : ℝ := ((N : ℝ) / c) ^ 2
  set y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  have hnum_pos : 0 < ((N : ℝ) + 1) * x * y := by positivity
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (div_pos hnum_pos hden_pos) hn_ge
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by
    intro hn0
    rw [hn0, Nat.cast_zero] at hn_pos_real
    exact lt_irrefl 0 hn_pos_real)
  have hrad_le : confRadiusC1 N n δ ≤ c := by
    dsimp [confRadiusC1]
    rw [mul_comm (N : ℝ), ← le_div_iff₀ hN_pos]
    have hnn : 0 ≤ (N : ℝ) - (n : ℝ) + 1 := by
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
      linarith
    have harg_nonneg :
        0 ≤ -(((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ))) * Real.log (δ / 2) := by
      have : Real.log (δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
      have : 0 ≤ ((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ)) := by positivity
      nlinarith
    rw [← Real.sqrt_sq (div_nonneg hc.le hN_pos.le), Real.sqrt_le_sqrt_iff (by positivity)]
    have hmul : ((N : ℝ) + 1) * x * y ≤ (n : ℝ) * ((N : ℝ) + x * y) := by
      dsimp [sampleSizeBoundS1] at hn_ge
      exact (div_le_iff₀ hden_pos).mp hn_ge
    have halg : (((N : ℝ) - (n : ℝ) + 1) / ((n : ℝ) * (N : ℝ))) * (x * y) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (mul_pos hn_pos_real hN_pos)]
      nlinarith
    have hleft : -(((N : ℝ) - (n : ℝ) + 1) / (2 * (n : ℝ) * (N : ℝ))) * Real.log (δ / 2) =
        (((N : ℝ) - (n : ℝ) + 1) / ((n : ℝ) * (N : ℝ))) * (x * y) * (c / (N : ℝ)) ^ 2 := by
      dsimp [x, y]
      field_simp [hN_pos.ne', hn_pos_real.ne', hc.ne']
    rw [hleft]
    nlinarith [sq_nonneg (c / (N : ℝ))]
  have hmono : {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - confRadiusC1 N n δ)
      (((i : ℝ) / (n : ℝ)) * (N : ℝ) + confRadiusC1 N n δ)} ⊆
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
    intro i hi
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hi ⊢
    constructor <;> linarith
  have _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hM hnN
  exact (confidence_interval_given_delta_C1 hM hn1 hnN hδ0 (by linarith)).trans
    (measureReal_mono hmono)

/-- Lemma 8 `(S2)` lower estimate: for `1 ≤ N`, `0 < c`, and `0 < δ < 1`,
`sampleSizeSimpleBoundS2 N c δ < sampleSizeBoundS2 N c δ`. -/
theorem sampleSizeSimpleBoundS2_lt_sampleSizeBoundS2 {N : ℕ} (hN : 1 ≤ N) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sampleSizeSimpleBoundS2 N c δ < sampleSizeBoundS2 N c δ := by
  obtain ⟨hN_pos, hy_pos, hx_pos, hden_pos⟩ := sampleSize_params_pos hN hc hδ0 hδ1
  dsimp [sampleSizeSimpleBoundS2, sampleSizeBoundS2]
  set x : ℝ := ((N : ℝ) / c) ^ 2
  set y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  set u : ℝ := (N : ℝ) * x * y / ((N : ℝ) + x * y)
  set v : ℝ := x * y / ((N : ℝ) + x * y)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hv_lt1 : v < 1 := by
    dsimp [v]
    rw [div_lt_one hden_pos]
    linarith
  have hb_eq : ((N : ℝ) - 1) * x * y / (2 * ((N : ℝ) + x * y)) = (u - v) / 2 := by
    dsimp [u, v]
    field_simp [hden_pos.ne']
  rw [hb_eq, ← sub_lt_iff_lt_add']
  have hdiff_eq : u - (u - v) / 2 = (u + v) / 2 := by ring
  rw [hdiff_eq, ← Real.sqrt_sq (by linarith : 0 ≤ (u + v) / 2),
    Real.sqrt_lt_sqrt_iff (by positivity)]
  nlinarith

/-- Lemma 8 `(S2)`: for `1 ≤ N`, `M ≤ N`, `n < N`, `0 < c`, and
`0 < δ < 1`, if `sampleSizeBoundS2 N c δ ≤ n`, then `M ∈ [(i / n) * N - c, (i / n) * N + c]` with
probability at least `1 - δ`. -/
theorem sample_size_S2 {N M n : ℕ} (hN : 1 ≤ N) (hM : M ≤ N) (hnN : n < N) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn_ge : sampleSizeBoundS2 N c δ ≤ (n : ℝ)) :
    1 - δ ≤ (TauCeti.Probability.hypergeometricMeasure N M n).real
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
  obtain ⟨hN_pos, hy_pos, hx_pos, hden_pos⟩ := sampleSize_params_pos hN hc hδ0 hδ1
  set x : ℝ := ((N : ℝ) / c) ^ 2
  set y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  have hsimple_pos : 0 < sampleSizeSimpleBoundS2 N c δ := by
    dsimp [sampleSizeSimpleBoundS2]
    positivity
  have hn_pos_real : (0 : ℝ) < (n : ℝ) :=
    hsimple_pos.trans ((sampleSizeSimpleBoundS2_lt_sampleSizeBoundS2 hN hc hδ0 hδ1).trans_le hn_ge)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by
    intro hn0
    rw [hn0, Nat.cast_zero] at hn_pos_real
    exact lt_irrefl 0 hn_pos_real)
  have hrad_le : confRadiusC2 N n δ ≤ c := by
    dsimp [confRadiusC2]
    rw [mul_comm (N : ℝ), ← le_div_iff₀ hN_pos]
    have hsub_pos : 0 < (N : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hnN
      linarith
    have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
    have harg_nonneg : 0 ≤ -((((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) /
        (2 * (n : ℝ) ^ 2 * (N : ℝ))) * Real.log (δ / 2) := by
      have : Real.log (δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
      have : 0 ≤ (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) / (2 * (n : ℝ) ^ 2 * (N : ℝ)) := by
        positivity
      nlinarith
    rw [← Real.sqrt_sq (div_nonneg hc.le hN_pos.le), Real.sqrt_le_sqrt_iff (by positivity)]
    set b : ℝ := ((N : ℝ) - 1) * x * y / (2 * ((N : ℝ) + x * y))
    have hb_le : Real.sqrt (b ^ 2 + (N : ℝ) * x * y / ((N : ℝ) + x * y)) ≤ (n : ℝ) - b := by
      dsimp [sampleSizeBoundS2] at hn_ge
      linarith
    have hnb_nonneg : 0 ≤ (n : ℝ) - b :=
      (Real.sqrt_nonneg _).trans hb_le
    have hsq : b ^ 2 + (N : ℝ) * x * y / ((N : ℝ) + x * y) ≤ ((n : ℝ) - b) ^ 2 := by
      rw [← Real.sqrt_sq hnb_nonneg] at hb_le
      exact (Real.sqrt_le_sqrt_iff (by positivity)).mp hb_le
    have hquad : 0 ≤ ((N : ℝ) + x * y) * (n : ℝ) ^ 2 - ((N : ℝ) - 1) * x * y * (n : ℝ) -
        (N : ℝ) * x * y := by
      have hquad_div : 0 ≤ (n : ℝ) ^ 2 - 2 * b * (n : ℝ) - (N : ℝ) * x * y / ((N : ℝ) + x * y) := by
        nlinarith
      have hmul := mul_nonneg hden_pos.le hquad_div
      have h2b : ((N : ℝ) + x * y) * (2 * b) = ((N : ℝ) - 1) * x * y := by
        dsimp [b]
        field_simp [hden_pos.ne']
      have hlast : ((N : ℝ) + x * y) * ((N : ℝ) * x * y / ((N : ℝ) + x * y)) = (N : ℝ) * x * y :=
        mul_div_cancel₀ _ hden_pos.ne'
      have hdist : ((N : ℝ) + x * y) * ((n : ℝ) ^ 2 - 2 * b * (n : ℝ) -
          (N : ℝ) * x * y / ((N : ℝ) + x * y)) =
          ((N : ℝ) + x * y) * (n : ℝ) ^ 2 - ((N : ℝ) + x * y) * (2 * b) * (n : ℝ) -
          ((N : ℝ) + x * y) * ((N : ℝ) * x * y / ((N : ℝ) + x * y)) := by ring
      rw [hdist, h2b, hlast] at hmul
      exact hmul
    have halg : (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) / ((n : ℝ) ^ 2 * (N : ℝ)) * (x * y) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (mul_pos (sq_pos_of_pos hn_pos_real) hN_pos)]
      nlinarith
    have hleft : -((((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) /
        (2 * (n : ℝ) ^ 2 * (N : ℝ))) * Real.log (δ / 2) =
        (((N : ℝ) - (n : ℝ)) * ((n : ℝ) + 1)) / ((n : ℝ) ^ 2 * (N : ℝ)) * (x * y) *
          (c / (N : ℝ)) ^ 2 := by
      dsimp [x, y]
      field_simp [hN_pos.ne', hn_pos_real.ne', hc.ne']
    rw [hleft]
    nlinarith [sq_nonneg (c / (N : ℝ))]
  have hmono : {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - confRadiusC2 N n δ)
      (((i : ℝ) / (n : ℝ)) * (N : ℝ) + confRadiusC2 N n δ)} ⊆
      {i : ℕ | (M : ℝ) ∈ Set.Icc (((i : ℝ) / (n : ℝ)) * (N : ℝ) - c)
        (((i : ℝ) / (n : ℝ)) * (N : ℝ) + c)} := by
    intro i hi
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hi ⊢
    constructor <;> linarith
  have _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hM hnN.le
  exact (confidence_interval_given_delta_C2 hM hn1 hnN hδ0 (by linarith)).trans
    (measureReal_mono hmono)

/-- Lemma 8 regime comparison: for `1 ≤ N`, `0 < c`, and `0 < δ < 1`,
`(S1)` requires a smaller (or equal) sample size than `(S2)` if and only if
`N ≤ c ^ 2 / (-(1 / 2) * log (δ / 2)) - 2`. -/
theorem sampleSizeBoundS1_le_sampleSizeBoundS2_iff {N : ℕ} (hN : 1 ≤ N) {c δ : ℝ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sampleSizeBoundS1 N c δ ≤ sampleSizeBoundS2 N c δ ↔
      (N : ℝ) ≤ c ^ 2 / (-(1 / 2 : ℝ) * Real.log (δ / 2)) - 2 := by
  obtain ⟨hN_pos, hy_pos, hx_pos, hden_pos⟩ := sampleSize_params_pos hN hc hδ0 hδ1
  dsimp [sampleSizeBoundS1, sampleSizeBoundS2]
  set x : ℝ := ((N : ℝ) / c) ^ 2
  set y : ℝ := -(1 / 2 : ℝ) * Real.log (δ / 2)
  set b : ℝ := ((N : ℝ) - 1) * x * y / (2 * ((N : ℝ) + x * y))
  have hsub_eq : ((N : ℝ) + 1) * x * y / ((N : ℝ) + x * y) - b =
      ((N : ℝ) + 3) * x * y / (2 * ((N : ℝ) + x * y)) := by
    dsimp [b]
    field_simp [hden_pos.ne']
    ring
  have hsub_pos : 0 < ((N : ℝ) + 3) * x * y / (2 * ((N : ℝ) + x * y)) := by positivity
  rw [← sub_le_iff_le_add', hsub_eq,
    ← Real.sqrt_sq hsub_pos.le, Real.sqrt_le_sqrt_iff (by positivity)]
  have hsq_iff : (((N : ℝ) + 3) * x * y / (2 * ((N : ℝ) + x * y))) ^ 2 ≤
      b ^ 2 + (N : ℝ) * x * y / ((N : ℝ) + x * y) ↔
      ((N : ℝ) + 2) * (x * y) ≤ (N : ℝ) ^ 2 := by
    have hidentity : (b ^ 2 + (N : ℝ) * x * y / ((N : ℝ) + x * y)) -
        (((N : ℝ) + 3) * x * y / (2 * ((N : ℝ) + x * y))) ^ 2 =
        (x * y / ((N : ℝ) + x * y) ^ 2) * ((N : ℝ) ^ 2 - ((N : ℝ) + 2) * (x * y)) := by
      dsimp [b]
      field_simp [hden_pos.ne']
      ring
    have hfac_pos : 0 < x * y / ((N : ℝ) + x * y) ^ 2 := by positivity
    constructor
    · intro hle
      have hprod : 0 ≤ (x * y / ((N : ℝ) + x * y) ^ 2) *
          ((N : ℝ) ^ 2 - ((N : ℝ) + 2) * (x * y)) := by linarith
      have := nonneg_of_mul_nonneg_right hprod hfac_pos
      linarith
    · intro hle
      have hprod : 0 ≤ (x * y / ((N : ℝ) + x * y) ^ 2) *
          ((N : ℝ) ^ 2 - ((N : ℝ) + 2) * (x * y)) :=
        mul_nonneg hfac_pos.le (by linarith)
      linarith
  rw [hsq_iff]
  have hxy_val : ((N : ℝ) + 2) * (x * y) =
      (((N : ℝ) + 2) * y / c ^ 2) * (N : ℝ) ^ 2 := by
    dsimp [x]
    field_simp [hc.ne']
  rw [hxy_val]
  have hN2_pos : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  constructor
  · intro hle
    have h1 : ((N : ℝ) + 2) * y / c ^ 2 ≤ 1 := by nlinarith
    rw [div_le_one (sq_pos_of_pos hc)] at h1
    rw [le_sub_iff_add_le, le_div_iff₀ hy_pos]
    linarith
  · intro hle
    rw [le_sub_iff_add_le, le_div_iff₀ hy_pos] at hle
    have h1 : ((N : ℝ) + 2) * y / c ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hc)]
      linarith
    nlinarith

/-! ### Section 6: Extended Example (Scandinavian Health Survey) -/

private lemma log_forty_bounds : (3.688 : ℝ) < Real.log 40 ∧ Real.log 40 < (3.696 : ℝ) := by
  have hexp_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  constructor
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 40)]
    have hpow_eq : Real.exp 3.688 ^ 125 = Real.exp 1 ^ 461 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    have hnum_lt : (2.7182818286 : ℝ) ^ 461 < (40 : ℝ) ^ 125 := by
      have h1 : (2.7182818286 : ℝ) ^ 6 < 403.4288 := by norm_num
      have h2 : (403.4288 : ℝ) ^ 7 < 1739277 * (10 : ℝ) ^ 12 := by norm_num
      have h3 : (1739277 * (10 : ℝ) ^ 12) ^ 11 < (40 : ℝ) ^ 125 * 2.7182818286 := by norm_num
      have hpow_alg : ∀ x : ℝ, x ^ 461 * x = ((x ^ 6) ^ 7) ^ 11 := fun x => by ring
      have hstep1 : ((2.7182818286 : ℝ) ^ 6) ^ 7 < 1739277 * (10 : ℝ) ^ 12 :=
        (pow_lt_pow_left₀ h1 (by norm_num) (by decide)).trans h2
      have hstep2 : (((2.7182818286 : ℝ) ^ 6) ^ 7) ^ 11 < (40 : ℝ) ^ 125 * 2.7182818286 :=
        (pow_lt_pow_left₀ hstep1 (by norm_num) (by decide)).trans h3
      rw [← hpow_alg] at hstep2
      exact lt_of_mul_lt_mul_right hstep2 (by norm_num)
    have hlt_pow : Real.exp 3.688 ^ 125 < (40 : ℝ) ^ 125 := by
      rw [hpow_eq]
      exact (pow_lt_pow_left₀ hexp_hi (Real.exp_nonneg 1) (by decide)).trans hnum_lt
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hnot 125) hlt_pow
  · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 40)]
    have hpow_eq : Real.exp 3.696 ^ 125 = Real.exp 1 ^ 462 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    have hnum_gt : (40 : ℝ) ^ 125 < (2.7182818283 : ℝ) ^ 462 := by
      have h1 : (403.4287 : ℝ) < (2.7182818283 : ℝ) ^ 6 := by norm_num
      have h2 : 1739272 * (10 : ℝ) ^ 12 < (403.4287 : ℝ) ^ 7 := by norm_num
      have h3 : (40 : ℝ) ^ 125 < (1739272 * (10 : ℝ) ^ 12) ^ 11 := by norm_num
      have hpow_alg : ∀ x : ℝ, x ^ 462 = ((x ^ 6) ^ 7) ^ 11 := fun x => by ring
      have hstep1 : 1739272 * (10 : ℝ) ^ 12 < ((2.7182818283 : ℝ) ^ 6) ^ 7 :=
        h2.trans (pow_lt_pow_left₀ h1 (by norm_num) (by decide))
      have hstep2 : (40 : ℝ) ^ 125 < (((2.7182818283 : ℝ) ^ 6) ^ 7) ^ 11 :=
        h3.trans (pow_lt_pow_left₀ hstep1 (by norm_num) (by decide))
      rwa [hpow_alg]
    have hgt_pow : (40 : ℝ) ^ 125 < Real.exp 3.696 ^ 125 := by
      rw [hpow_eq]
      exact hnum_gt.trans (pow_lt_pow_left₀ hexp_lo (by norm_num) (by decide))
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_nonneg 3.696) hnot 125) hgt_pow

/-- Extended Example: sample fraction `5720 / 100000 = 0.0572`. -/
theorem scand_sample_fraction : (5720 : ℝ) / 100000 = 0.0572 := by norm_num

/-- Extended Example: estimated total positive count
`(5720 / 100000) * 17793691 = 1017799.1252`. -/
theorem scand_estimated_total : ((5720 : ℝ) / 100000) * 17793691 = 1017799.1252 := by norm_num

/-- Extended Example (`\label{sec:extended-example}`, given confidence level `1 - δ = 0.95`):
the `(C1)` radius is strictly smaller than the `(B1)` Hoeffding radius. -/
theorem scand_confRadius_C1_lt_B1 :
    confRadiusC1 17793691 100000 0.05 <
      (17793691 : ℝ) * Real.sqrt (-(1 / (2 * (100000 : ℝ))) * Real.log (0.05 / 2)) := by
  dsimp [confRadiusC1]
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) (by norm_num)
  · have hlog : Real.log (0.05 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  · have hlog : Real.log (0.05 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith

/-- Extended Example (`\label{sec:extended-example}`, given confidence level `1 - δ = 0.95`):
numerical enclosure `76150 < confRadiusC1 17793691 100000 0.05 < 76300`. -/
theorem scand_confRadius_C1_bounds :
    (76150 : ℝ) < confRadiusC1 17793691 100000 0.05 ∧
      confRadiusC1 17793691 100000 0.05 < (76300 : ℝ) := by
  obtain ⟨hlog_lo, hlog_hi⟩ := log_forty_bounds
  have hlog_eq : -Real.log (0.05 / 2) = Real.log 40 := by
    have : (0.05 : ℝ) / 2 = (40 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv, neg_neg]
  dsimp [confRadiusC1]
  rw [neg_mul_comm, hlog_eq]
  constructor
  · rw [mul_comm (17793691 : ℝ), ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 17793691),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 76150 / 17793691)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num at *; nlinarith)
  · rw [mul_comm (17793691 : ℝ), ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 17793691),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 76300 / 17793691)]
    exact Real.sqrt_lt_sqrt (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 40); positivity)
      (by norm_num at *; nlinarith)

/-- Extended Example (`\label{sec:extended-example}`, given approximation bound `c = 62278`):
the `(D1)` tail probability bound is strictly smaller than the `(B1)` tail probability bound. -/
theorem scand_confTailProb_D1_lt_B1 :
    confTailProbD1 17793691 100000 62278 <
      concentrationBoundB1 100000 ((62278 : ℝ) / 17793691) := by
  rw [concentrationBoundB1_def]
  dsimp [confTailProbD1]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  norm_num

/-- Extended Example (`\label{sec:extended-example}`, given approximation bound `c = 62278`):
numerical enclosure `0.168 < confTailProbD1 17793691 100000 62278 < 0.172`, giving confidence
`1 - δ ∈ (0.828, 0.832)`. -/
theorem scand_confTailProb_D1_bounds :
    (0.168 : ℝ) < confTailProbD1 17793691 100000 62278 ∧
      confTailProbD1 17793691 100000 62278 < (0.172 : ℝ) := by
  dsimp [confTailProbD1]
  have hexp_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have harg_lo : -((37 : ℝ) / 15) <
      -2 * (62278 : ℝ) ^ 2 *
        (((100000 : ℕ) : ℝ) / (((17793691 : ℕ) : ℝ) *
          (((17793691 : ℕ) : ℝ) - ((100000 : ℕ) : ℝ) + 1))) := by norm_num
  have harg_hi : -2 * (62278 : ℝ) ^ 2 *
      (((100000 : ℕ) : ℝ) / (((17793691 : ℕ) : ℝ) *
        (((17793691 : ℕ) : ℝ) - ((100000 : ℕ) : ℝ) + 1))) < -((32 : ℝ) / 13) := by norm_num
  constructor
  · have h1 : (0.084 : ℝ) < Real.exp (-((37 : ℝ) / 15)) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have hpow : Real.exp ((37 : ℝ) / 15) ^ 15 = Real.exp 1 ^ 37 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      have hnum : (2.7182818286 : ℝ) ^ 37 < (0.084 : ℝ)⁻¹ ^ 15 := by norm_num
      by_contra hnot
      push Not at hnot
      have hge := pow_le_pow_left₀ (by norm_num) hnot 15
      rw [hpow] at hge
      exact not_lt_of_ge hge ((pow_lt_pow_left₀ hexp_hi (Real.exp_nonneg 1) (by decide)).trans hnum)
    linarith [Real.exp_lt_exp.mpr harg_lo]
  · have h2 : Real.exp (-((32 : ℝ) / 13)) < (0.086 : ℝ) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have hpow : Real.exp ((32 : ℝ) / 13) ^ 13 = Real.exp 1 ^ 32 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      have hnum : (0.086 : ℝ)⁻¹ ^ 13 < (2.7182818283 : ℝ) ^ 32 := by norm_num
      by_contra hnot
      push Not at hnot
      have hle := pow_le_pow_left₀ (Real.exp_nonneg _) hnot 13
      rw [hpow] at hle
      exact not_lt_of_ge hle (hnum.trans (pow_lt_pow_left₀ hexp_lo (by norm_num) (by decide)))
    linarith [Real.exp_lt_exp.mpr harg_hi]

/-- Extended Example (`\label{sec:extended-example}`, sample size planning at `δ = 0.05` and
`c = 44484`): the small-population regime `N ≤ c ^ 2 / y - 2` holds, `(S1)` gives a smaller
threshold than `(S2)`, and `290200 < sampleSizeBoundS1 17793691 44484 0.05 < 290900`. -/
theorem scand_sampleSize_regime_and_bounds :
    let y : ℝ := -(1 / 2 : ℝ) * Real.log (0.05 / 2)
    ((17793691 : ℕ) : ℝ) ≤ (44484 : ℝ) ^ 2 / y - 2 ∧
      sampleSizeBoundS1 17793691 44484 0.05 ≤ sampleSizeBoundS2 17793691 44484 0.05 ∧
      (290200 : ℝ) < sampleSizeBoundS1 17793691 44484 0.05 ∧
      sampleSizeBoundS1 17793691 44484 0.05 < (290900 : ℝ) := by
  intro y
  obtain ⟨hlog_lo, hlog_hi⟩ := log_forty_bounds
  have hy_eq : y = Real.log 40 / 2 := by
    dsimp [y]
    have : (0.05 : ℝ) / 2 = (40 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv]
    ring
  have hy_lo : (1.844 : ℝ) < y := by linarith
  have hy_hi : y < (1.848 : ℝ) := by linarith
  have hreg : ((17793691 : ℕ) : ℝ) ≤ (44484 : ℝ) ^ 2 / y - 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    norm_num
    linarith
  refine ⟨hreg,
    (sampleSizeBoundS1_le_sampleSizeBoundS2_iff (by omega) (by norm_num) (by norm_num)
      (by norm_num)).mpr hreg, ?_, ?_⟩
  · dsimp [sampleSizeBoundS1]
    set x : ℝ := ((17793691 : ℝ) / (44484 : ℝ)) ^ 2
    have hx_bounds : (160001 : ℝ) < x ∧ x < (160002 : ℝ) := by
      dsimp [x]; constructor <;> norm_num
    have hden_pos : 0 < (17793691 : ℝ) + x * y := by
      nlinarith
    change (290200 : ℝ) < ((17793691 : ℝ) + 1) * x * y / ((17793691 : ℝ) + x * y)
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  · dsimp [sampleSizeBoundS1]
    set x : ℝ := ((17793691 : ℝ) / (44484 : ℝ)) ^ 2
    have hx_bounds : (160001 : ℝ) < x ∧ x < (160002 : ℝ) := by
      dsimp [x]; constructor <;> norm_num
    have hden_pos : 0 < (17793691 : ℝ) + x * y := by
      nlinarith
    change ((17793691 : ℝ) + 1) * x * y / ((17793691 : ℝ) + x * y) < (290900 : ℝ)
    rw [div_lt_iff₀ hden_pos]
    nlinarith

end Papers.arxiv_2405_06722
