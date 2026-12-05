module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kayid, "Stochastic comparisons of
   record values based on their relative aging", arXiv:2406.15196,
   https://arxiv.org/abs/2406.15196. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2406_15196.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative Aging Comparisons of Lower Record Values

This module formalizes Section 4, the lower-record conclusions of Section 5, and the two
lower-record errata of Mohamed Kayid, "Stochastic comparisons of record values based on their
relative aging" (arXiv:2406.15196) under standard Lean axioms:

1. **Lower-record reversed hazard rate identity**:
   `reversedHazardRate_lowerRecordLaw` proves the representation
   `r_{X_{L_m}}(t) = r_X(t) / xi m (F_X(t))`.
2. **Preservation under stochastic dominance**:
   `relReversedHazardRateOrder_lowerRecord_same`,
   `relReversedHazardRateOrder_lowerRecord_same_index`, and `thm3` prove that `X ⪯_st Y`,
   `X ⪯_b Y`, and `1 ≤ n ≤ m` imply `X_{L_m} ⪯_b Y_{L_n}`, illustrated by `exa777` on
   shape-`2` inverse Weibull distributions.
3. **Preservation via extremal reversed-hazard ratios**:
   `thm4` replaces `X ⪯_st Y` by the supremum bound `psi n (u ^ c₀*⁻¹) ≤ c₁* * psi m u`,
   `eq_distrib_lowerRecords` recovers the equal-distribution case, and `exa7777` applies `thm4`
   to shape-`4` inverse Weibull distributions where `X ⪯_st Y` fails.
4. **DRHR inheritance and Section 5 lower-record errata**:
   `isDRHR_lowerRecordLaw_of_relReversedHazardRateOrder` proves DRHR inheritance for lower
   records; `errata_exa7777_rX_L3_ne_printed` and `errata_exa7777_rY_L2_ne_printed` refute the
   printed closed-form expressions in Example 4.2; and `errata_line608_counterexample` together
   with `errata_line608_infinitesimal_repair` refute the finite-step conditional-probability
   inequality in Section 5 while establishing its infinitesimal `δ → 0+` repair.

## Main declarations

* `Papers.arxiv_2406_15196.reversedHazardRate_lowerRecordLaw`: lower-record reversed hazard
  rate representation.
* `Papers.arxiv_2406_15196.relReversedHazardRateOrder_lowerRecord_same`,
  `Papers.arxiv_2406_15196.relReversedHazardRateOrder_lowerRecord_same_index`,
  `Papers.arxiv_2406_15196.thm3`: lower-record preservation under stochastic dominance.
* `Papers.arxiv_2406_15196.invPowExpPDF`, `Papers.arxiv_2406_15196.invPowExpMeasure`,
  `Papers.arxiv_2406_15196.exa777`: shape-`2` inverse Weibull example.
* `Papers.arxiv_2406_15196.thm4`, `Papers.arxiv_2406_15196.eq_distrib_lowerRecords`,
  `Papers.arxiv_2406_15196.exa7777`: extremal-ratio preservation and shape-`4` inverse Weibull
  example.
* `Papers.arxiv_2406_15196.errata_exa7777_rX_L3_ne_printed`,
  `Papers.arxiv_2406_15196.errata_exa7777_rY_L2_ne_printed`: compiling disproofs of the
  printed Example 4.2 formulas.
* `Papers.arxiv_2406_15196.isDRHR_lowerRecordLaw_of_relReversedHazardRateOrder`,
  `Papers.arxiv_2406_15196.errata_line608_counterexample`,
  `Papers.arxiv_2406_15196.errata_line608_infinitesimal_repair`: DRHR inheritance and Section 5
  finite-`δ` counterexample and infinitesimal repair.

## Source correspondence

Read against `a20243.tex`:

* `\label{rhrlwr1}`, `\label{rhrlwr2}`: `reversedHazardRate_lowerRecordLaw`.
* `\label{thm3}`: `relReversedHazardRateOrder_lowerRecord_same`,
  `relReversedHazardRateOrder_lowerRecord_same_index`, `thm3`.
* `\label{exa777}`: `exa777`.
* `\label{thm4}` and post-`\label{thm4}` equal-distribution remark: `thm4`,
  `eq_distrib_lowerRecords`.
* `\label{exa7777}`: `exa7777`, `errata_exa7777_rX_L3_ne_printed`,
  `errata_exa7777_rY_L2_ne_printed`.
* `\label{sec:5}` (lower-record conclusions):
  `isDRHR_lowerRecordLaw_of_relReversedHazardRateOrder`, `errata_line608_counterexample`,
  `errata_line608_infinitesimal_repair`.

## Formalization Notes

1. In Example 4.2 (`\label{exa7777}`, lines 578 and 580 of `a20243.tex`), the denominator of
   `r_{X_{L_3}}(t)` prints `t^4` instead of `t^5`, and `r_{Y_{L_2}}(t)` prints
   `16(t^4 + 2) / (16 + 8t^4 + 2t^8)` instead of `16 / (t^5 (t^4 + 2))`. Formal disproofs at
   `t = 2` and `t = 1` are in `errata_exa7777_rX_L3_ne_printed` and
   `errata_exa7777_rY_L2_ne_printed`.
2. In Section 5 (`\label{sec:5}`, line 608 of `a20243.tex`), the finite-`δ` implication
   asserts that `X_{L_m} ⪯_b Y_{L_n}` makes
   `P(X_{L_m} > t - δ | X_{L_m} ≤ t) / P(Y_{L_n} > t - δ | Y_{L_n} ≤ t)` decreasing in `t > 0`
   for small `δ > 0`. On inverse exponential laws with `F_X(t) = exp(-2/t)` and
   `F_Y(t) = exp(-1/t)` (`m = n = 1`), `X_{L_1} ⪯_b Y_{L_1}` holds, while for every `δ > 0` and
   `t > δ` the ratio equals `1 + exp (-δ / (t * (t - δ)))` and strictly increases for all
   `δ < t₁ < t₂` (in particular at `t₁ = 1 < t₂ = 2` for every `0 < δ < 1`, and at
   `t₁ = 2 * δ < t₂ = 3 * δ` for every `δ > 0`; `errata_line608_counterexample`). The true
   statement is the `δ → 0+` infinitesimal limit (`errata_line608_infinitesimal_repair`).
-/

public section

open Filter Finset Function MeasureTheory PaperLib.InformationTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2406_15196

/-! ### 1. Reversed Hazard Rate Formula for Lower Records -/

section ReversedHazardFormula

private lemma cdf_lowerRecordLaw_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < cdf μ t) :
    0 < cdf (lowerRecordLaw μ m) t := by
  rw [cdf_lowerRecordLaw hcont hm t]
  have hlog : 0 ≤ -Real.log (cdf μ t) :=
    neg_nonneg.mpr (Real.log_nonpos ht.le (cdf_le_one μ t))
  have hsum : 0 < ∑ k ∈ Finset.range m, (-Real.log (cdf μ t)) ^ k / (k.factorial : ℝ) :=
    Finset.sum_pos' (fun k _ ↦ div_nonneg (pow_nonneg hlog k) (Nat.cast_nonneg _))
      ⟨0, Finset.mem_range.mpr hm, by norm_num⟩
  exact mul_pos ht hsum

/-- Reversed hazard rate of the 1-based `m`-th lower record law under continuous marginal CDF. -/
theorem reversedHazardRate_lowerRecordLaw_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < cdf μ t) (ht1 : cdf μ t < 1) :
    reversedHazardRate (lowerRecordLaw μ m) (lowerRecordPDF μ f m) t =
      reversedHazardRate μ f t / xi m (cdf μ t) := by
  have hlog_pos : 0 < -Real.log (cdf μ t) := neg_pos.mpr (Real.log_neg ht0 ht1)
  have hsum_pos :
      0 < ∑ k ∈ Finset.range m, (-Real.log (cdf μ t)) ^ k / (k.factorial : ℝ) :=
    Finset.sum_pos' (fun k _ ↦ div_nonneg (pow_nonneg hlog_pos.le k) (Nat.cast_nonneg _))
      ⟨0, Finset.mem_range.mpr hm, by norm_num⟩
  have hfac_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : (-Real.log (cdf μ t)) ^ (m - 1) ≠ 0 := pow_ne_zero _ hlog_pos.ne'
  rw [reversedHazardRate_def, lowerRecordPDF_def, cdf_lowerRecordLaw hcont hm t,
    reversedHazardRate_def, xi_eq_div hm ⟨ht0, ht1⟩]
  field_simp [ht0.ne', hsum_pos.ne', hfac_ne, hpow_ne]

/-- Reversed hazard rate of the 1-based `m`-th lower record law for an absolutely continuous
distribution `μ = volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem reversedHazardRate_lowerRecordLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < cdf μ t) (ht1 : cdf μ t < 1) :
    reversedHazardRate (lowerRecordLaw μ m) (lowerRecordPDF μ f m) t =
      reversedHazardRate μ f t / xi m (cdf μ t) := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  exact reversedHazardRate_lowerRecordLaw_of_continuous (Measure.continuous_cdf_of_noAtoms μ)
    hm ht0 ht1

end ReversedHazardFormula

/-! ### 2. Theorem 4.1: Preservation under Stochastic Dominance -/

section TheoremFourOne

/-- Comparison of two lower-record indices from the same continuous distribution: for `1 ≤ n ≤ m`,
the `m`-th lower record ages faster in reversed hazard rate than the `n`-th lower record. -/
theorem relReversedHazardRateOrder_lowerRecord_same {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hcont : Continuous (cdf μ))
    (hpos : ∀ t > 0, 0 < cdf μ t ∧ cdf μ t < 1)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    relReversedHazardRateOrder (lowerRecordLaw μ m) (lowerRecordLaw μ n)
      (lowerRecordPDF μ f m) (lowerRecordPDF μ f n) := by
  have hm : 1 ≤ m := hn.trans hnm
  rw [relReversedHazardRateOrder_def, relReversedHazardRateLe_def]
  intro s hs t ht hst
  dsimp only
  have hs0 := (hpos s hs.1).1
  have hs1 := (hpos s hs.1).2
  have ht0 := (hpos t ht.1).1
  have ht1 := (hpos t ht.1).2
  have hrs := hs.2.2
  have hrt := ht.2.2
  rw [reversedHazardRate_lowerRecordLaw_of_continuous hcont hm hs0 hs1,
    reversedHazardRate_lowerRecordLaw_of_continuous hcont hn hs0 hs1,
    reversedHazardRate_lowerRecordLaw_of_continuous hcont hm ht0 ht1,
    reversedHazardRate_lowerRecordLaw_of_continuous hcont hn ht0 ht1]
  rw [reversedHazardRate_lowerRecordLaw_of_continuous hcont hn hs0 hs1] at hrs
  rw [reversedHazardRate_lowerRecordLaw_of_continuous hcont hn ht0 ht1] at hrt
  have hrμ_s_ne : reversedHazardRate μ f s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hrs; exact lt_irrefl 0 hrs
  have hrμ_t_ne : reversedHazardRate μ f t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hrt; exact lt_irrefl 0 hrt
  have hrat_s :
      (reversedHazardRate μ f s / xi m (cdf μ s)) /
          (reversedHazardRate μ f s / xi n (cdf μ s)) =
        xi n (cdf μ s) / xi m (cdf μ s) := by
    field_simp [hrμ_s_ne, (xi_pos hm ⟨hs0, hs1⟩).ne', (xi_pos hn ⟨hs0, hs1⟩).ne']
  have hrat_t :
      (reversedHazardRate μ f t / xi m (cdf μ t)) /
          (reversedHazardRate μ f t / xi n (cdf μ t)) =
        xi n (cdf μ t) / xi m (cdf μ t) := by
    field_simp [hrμ_t_ne, (xi_pos hm ⟨ht0, ht1⟩).ne', (xi_pos hn ⟨ht0, ht1⟩).ne']
  rw [hrat_s, hrat_t,
    xi_div_xi_eq_recordRatioKernel hn hnm (cdf μ s) ⟨hs0, hs1⟩,
    xi_div_xi_eq_recordRatioKernel hn hnm (cdf μ t) ⟨ht0, ht1⟩]
  have hlog_s : 0 < -Real.log (cdf μ s) := neg_pos.mpr (Real.log_neg hs0 hs1)
  have hlog_t : 0 < -Real.log (cdf μ t) := neg_pos.mpr (Real.log_neg ht0 ht1)
  have hlog_le : -Real.log (cdf μ t) ≤ -Real.log (cdf μ s) :=
    neg_le_neg (Real.log_le_log hs0 (monotone_cdf μ hst))
  exact mul_le_mul_of_nonneg_left (monotoneOn_recordRatioKernel hn hnm hlog_t hlog_s hlog_le)
    (by positivity)

/-- Comparison of lower records at a common index `n ≥ 1` under stochastic and relative reversed
hazard rate ordering of the parent distributions. -/
theorem relReversedHazardRateOrder_lowerRecord_same_index {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hμ_pos : ∀ t > 0, 0 < cdf μ t ∧ cdf μ t < 1 ∧ 0 < reversedHazardRate μ f t)
    (hν_pos : ∀ t > 0, 0 < cdf ν t ∧ cdf ν t < 1 ∧ 0 < reversedHazardRate ν g t)
    (hst : stochOrder μ ν) (hrel : relReversedHazardRateOrder μ ν f g)
    {n : ℕ} (hn : 1 ≤ n) :
    relReversedHazardRateOrder (lowerRecordLaw μ n) (lowerRecordLaw ν n)
      (lowerRecordPDF μ f n) (lowerRecordPDF ν g n) := by
  let A : ℝ → ℝ := fun t ↦ -Real.log (cdf μ t)
  let B : ℝ → ℝ := fun t ↦ -Real.log (cdf ν t)
  let q : ℝ → ℝ := fun t ↦ B t / A t
  let p : ℕ → ℝ → ℝ := fun i t ↦ A t ^ i / (i.factorial : ℝ)
  have hA_pos : ∀ t > 0, 0 < A t := fun t ht ↦
    neg_pos.mpr (Real.log_neg (hμ_pos t ht).1 (hμ_pos t ht).2.1)
  have hA_anti : AntitoneOn A (Set.Ioi 0) := fun s hs t _ hst' ↦
    neg_le_neg (Real.log_le_log (hμ_pos s hs).1 (monotone_cdf μ hst'))
  have hq_ge_one : ∀ t > 0, 1 ≤ q t := fun t ht ↦ by
    have hcdf : cdf ν t ≤ cdf μ t := (stochOrderLe_iff_cdf_le.mp (stochOrder_def.mp hst)) t
    exact (one_le_div (hA_pos t ht)).mpr (neg_le_neg (Real.log_le_log (hν_pos t ht).1 hcdf))
  have hq_mono : MonotoneOn q (Set.Ioi 0) := fun s hs t ht hst' ↦ by
    have hpos : ∀ u ∈ Set.Ioi s, 0 < cdf μ u ∧ 0 < cdf ν u ∧ 0 < reversedHazardRate ν g u :=
      fun u hu ↦ ⟨(hμ_pos u (hs.trans hu)).1, (hν_pos u (hs.trans hu)).1,
        (hν_pos u (hs.trans hu)).2.2⟩
    exact monotoneOn_neg_log_cdf_div_of_relReversedHazardRateLe hμ hfm hnn_f hν hgm hnn_g
      (relReversedHazardRateOrder_def.mp hrel) hs hst'
      ⟨(hμ_pos s hs).1, (hν_pos s hs).1⟩ hpos (hμ_pos t ht).2.1
  have hp_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < ∑ i ∈ Finset.range n, p i t := fun t ht ↦
    Finset.sum_pos' (fun i _ ↦ div_nonneg (pow_nonneg (hA_pos t ht).le i) (Nat.cast_nonneg _))
      ⟨0, Finset.mem_range.mpr hn, by simp [p]⟩
  have hp_rr2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃t₁ t₂⦄, t₁ ∈ Set.Ioi (0 : ℝ) → t₂ ∈ Set.Ioi (0 : ℝ) → t₁ ≤ t₂ →
        p i₁ t₁ * p i₂ t₂ ≤ p i₁ t₂ * p i₂ t₁ := by
    intro i₁ i₂ _ _ hij t₁ t₂ ht₁ ht₂ ht
    have htp := Convex.nat_pow_tp2 hij (hA_pos t₂ ht₂).le (hA_anti ht₁ ht₂ ht)
    have hfac : (0 : ℝ) < (i₁.factorial : ℝ) * (i₂.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    dsimp only [p]
    calc (A t₁ ^ i₁ / (i₁.factorial : ℝ)) * (A t₂ ^ i₂ / (i₂.factorial : ℝ))
        = (A t₂ ^ i₂ * A t₁ ^ i₁) / ((i₁.factorial : ℝ) * (i₂.factorial : ℝ)) := by ring
      _ ≤ (A t₂ ^ i₁ * A t₁ ^ i₂) / ((i₁.factorial : ℝ) * (i₂.factorial : ℝ)) :=
          div_le_div_of_nonneg_right htp hfac.le
      _ = (A t₁ ^ i₂ / (i₂.factorial : ℝ)) * (A t₂ ^ i₁ / (i₁.factorial : ℝ)) := by ring
      _ = (A t₂ ^ i₁ / (i₁.factorial : ℝ)) * (A t₁ ^ i₂ / (i₂.factorial : ℝ)) := mul_comm _ _
  have hPhi_anti : AntitoneOn (fun t ↦ xi n (cdf ν t) / xi n (cdf μ t)) (Set.Ioi 0) := by
    have hxi_eq : ∀ t > 0, xi n (cdf ν t) / xi n (cdf μ t) =
        (∑ i ∈ Finset.range n, p i t * q t ^ ((i : ℤ) - (n : ℤ) + 1)) /
          (∑ i ∈ Finset.range n, p i t) := by
      intro t ht
      have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hAp_ne : A t ^ (n - 1) ≠ 0 := pow_ne_zero _ (hA_pos t ht).ne'
      have hB_eq : B t = q t * A t := by dsimp only [q]; field_simp [(hA_pos t ht).ne']
      have hnum_eq :
          A t ^ (n - 1) * ∑ i ∈ Finset.range n, B t ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) =
            ∑ i ∈ Finset.range n, p i t * q t ^ ((i : ℤ) - (n : ℤ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        have hexp : ((i : ℤ) - (n : ℤ) + 1) + ((n - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
        dsimp only [p]
        calc A t ^ (n - 1) * (B t ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ))
            = (A t ^ ((i : ℤ) - (n : ℤ) + 1) * A t ^ ((n - 1 : ℕ) : ℤ) / (i.factorial : ℝ)) *
                q t ^ ((i : ℤ) - (n : ℤ) + 1) := by
              rw [hB_eq, mul_zpow, zpow_natCast]; ring
          _ = (A t ^ i / (i.factorial : ℝ)) * q t ^ ((i : ℤ) - (n : ℤ) + 1) := by
              rw [← zpow_add₀ (hA_pos t ht).ne', hexp, zpow_natCast]
      have hden_eq :
          A t ^ (n - 1) * ∑ i ∈ Finset.range n, A t ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) =
            ∑ i ∈ Finset.range n, p i t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        have hexp : ((i : ℤ) - (n : ℤ) + 1) + ((n - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
        dsimp only [p]
        calc A t ^ (n - 1) * (A t ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ))
            = A t ^ ((i : ℤ) - (n : ℤ) + 1) * A t ^ ((n - 1 : ℕ) : ℤ) / (i.factorial : ℝ) := by
              rw [zpow_natCast]; ring
          _ = A t ^ i / (i.factorial : ℝ) := by
              rw [← zpow_add₀ (hA_pos t ht).ne', hexp, zpow_natCast]
      rw [xi_def, xi_def, mul_div_mul_left _ _ hfac_ne, ← mul_div_mul_left _ _ hAp_ne,
        hnum_eq, hden_eq]
    intro s hs t ht hst'
    dsimp only
    rw [hxi_eq s hs, hxi_eq t ht]
    let Φ : ℝ → ℕ → ℝ := fun u i ↦ q u ^ ((i : ℤ) - (n : ℤ) + 1)
    have hΦ_mono : MonotoneOn (Φ t) (Set.Iio n) := by
      intro i₁ _ i₂ _ hij
      dsimp only [Φ]
      have hpow_le : (i₁ : ℤ) - (n : ℤ) + 1 ≤ (i₂ : ℤ) - (n : ℤ) + 1 := by omega
      obtain ⟨k, hk⟩ := Int.exists_add_of_le hpow_le
      conv_rhs => rw [hk, zpow_add₀ (by linarith [hq_ge_one t ht] : q t ≠ 0), zpow_natCast]
      exact le_mul_of_one_le_right (zpow_nonneg (by linarith [hq_ge_one t ht]) _)
        (one_le_pow₀ (hq_ge_one t ht))
    have hstep1 := Convex.antitoneOn_sum_mul_div_of_rr2_monotone n p (Φ t) (Set.Ioi 0)
      hp_pos hp_rr2 hΦ_mono hs ht hst'
    have hstep2 :
        (∑ i ∈ Finset.range n, p i s * Φ t i) / (∑ i ∈ Finset.range n, p i s) ≤
          (∑ i ∈ Finset.range n, p i s * Φ s i) / (∑ i ∈ Finset.range n, p i s) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) (hp_pos s hs).le
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (pow_nonneg (hA_pos s hs).le i) (Nat.cast_nonneg _))
      dsimp only [Φ]
      have hin : i < n := Finset.mem_range.mp hi
      let k : ℕ := n - 1 - i
      have hexp : (i : ℤ) - (n : ℤ) + 1 = -(k : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hqs : 0 < q s := lt_of_lt_of_le zero_lt_one (hq_ge_one s hs)
      exact inv_anti₀ (pow_pos hqs k) (pow_le_pow_left₀ hqs.le (hq_mono hs ht hst') k)
    exact hstep1.trans hstep2
  rw [relReversedHazardRateOrder_def, relReversedHazardRateLe_def]
  intro s hs t ht hst'
  dsimp only
  have hs0 := (hμ_pos s hs.1).1; have hs1 := (hμ_pos s hs.1).2.1
  have ht0 := (hμ_pos t ht.1).1; have ht1 := (hμ_pos t ht.1).2.1
  have hsν0 := (hν_pos s hs.1).1; have hsν1 := (hν_pos s hs.1).2.1
  have htν0 := (hν_pos t ht.1).1; have htν1 := (hν_pos t ht.1).2.1
  rw [reversedHazardRate_lowerRecordLaw hμ hn hs0 hs1,
    reversedHazardRate_lowerRecordLaw hν hn hsν0 hsν1,
    reversedHazardRate_lowerRecordLaw hμ hn ht0 ht1,
    reversedHazardRate_lowerRecordLaw hν hn htν0 htν1]
  have hprod : ∀ u > 0, (0 < cdf μ u ∧ cdf μ u < 1) → (0 < cdf ν u ∧ cdf ν u < 1) →
      0 < reversedHazardRate ν g u →
      (reversedHazardRate μ f u / xi n (cdf μ u)) /
          (reversedHazardRate ν g u / xi n (cdf ν u)) =
        (reversedHazardRate μ f u / reversedHazardRate ν g u) *
          (xi n (cdf ν u) / xi n (cdf μ u)) := fun u _ hμu hνu hru ↦ by
    field_simp [(xi_pos hn hμu).ne', (xi_pos hn hνu).ne', hru.ne']
  rw [hprod s hs.1 ⟨hs0, hs1⟩ ⟨hsν0, hsν1⟩ (hν_pos s hs.1).2.2,
    hprod t ht.1 ⟨ht0, ht1⟩ ⟨htν0, htν1⟩ (hν_pos t ht.1).2.2]
  have hr_anti := (relReversedHazardRateLe_def.mp (relReversedHazardRateOrder_def.mp hrel))
    ⟨hs.1, hs0, (hν_pos s hs.1).2.2⟩ ⟨ht.1, ht0, (hν_pos t ht.1).2.2⟩ hst'
  exact mul_le_mul hr_anti (hPhi_anti hs.1 ht.1 hst')
    (div_nonneg (xi_pos hn ⟨htν0, htν1⟩).le (xi_pos hn ⟨ht0, ht1⟩).le)
    ((div_nonneg (hμ_pos t ht.1).2.2.le (hν_pos t ht.1).2.2.le).trans hr_anti)

/-- Preservation of the relative reversed hazard rate order under lower record values when
`X ⪯_st Y`, `X ⪯_b Y`, and `1 ≤ n ≤ m`. -/
theorem thm3 {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hμ_pos : ∀ t > 0, 0 < cdf μ t ∧ cdf μ t < 1 ∧ 0 < reversedHazardRate μ f t)
    (hν_pos : ∀ t > 0, 0 < cdf ν t ∧ cdf ν t < 1 ∧ 0 < reversedHazardRate ν g t)
    (hst : stochOrder μ ν) (hrel : relReversedHazardRateOrder μ ν f g)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    relReversedHazardRateOrder (lowerRecordLaw μ m) (lowerRecordLaw ν n)
      (lowerRecordPDF μ f m) (lowerRecordPDF ν g n) := by
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcont_μ : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have h1 := relReversedHazardRateOrder_lowerRecord_same f hcont_μ
    (fun t ht ↦ ⟨(hμ_pos t ht).1, (hμ_pos t ht).2.1⟩) hn hnm
  have h2 := relReversedHazardRateOrder_lowerRecord_same_index hμ hfm hnn_f hν hgm hnn_g
    hμ_pos hν_pos hst hrel hn
  rw [relReversedHazardRateOrder_def] at h1 h2 ⊢
  refine relReversedHazardRateLe_trans h1 h2
    (fun t ht _ ↦ cdf_lowerRecordLaw_pos hcont_μ hn (hμ_pos t ht).1) ?_ ?_
  · intro t ht _ _
    rw [reversedHazardRate_lowerRecordLaw hμ hn (hμ_pos t ht).1 (hμ_pos t ht).2.1]
    exact div_pos (hμ_pos t ht).2.2 (xi_pos hn ⟨(hμ_pos t ht).1, (hμ_pos t ht).2.1⟩)
  · intro t ht
    have hpos := (hμ_pos t ht).2.2
    rw [reversedHazardRate_def] at hpos
    exact lowerRecordPDF_nonneg ((div_pos_iff.mp hpos).elim (fun h ↦ h.1.le)
      fun h ↦ absurd h.2 (not_lt.mpr (hμ_pos t ht).1.le))

end TheoremFourOne

/-! ### 3. Inverse Power-Exponential Family and Example 4.1 -/

section InverseWeibullAndExampleFourOne

/-- Lebesgue density of the inverse power-exponential (inverse Weibull) distribution with scale
`a > 0` and integer shape `n ≥ 1`: `(n * a / t ^ (n + 1)) * exp (-a / t ^ n)` for `t > 0`. -/
noncomputable def invPowExpPDF (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then (n : ℝ) * a / t ^ (n + 1) * Real.exp (-a / t ^ n) else 0

/-- Definitional unfolding of `invPowExpPDF`. -/
theorem invPowExpPDF_def (a : ℝ) (n : ℕ) (t : ℝ) :
    invPowExpPDF a n t =
      if 0 < t then (n : ℝ) * a / t ^ (n + 1) * Real.exp (-a / t ^ n) else 0 := by
  rfl

/-- Inverse power-exponential measure on `ℝ` with scale `a > 0` and integer shape `n ≥ 1`. -/
noncomputable def invPowExpMeasure (a : ℝ) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (invPowExpPDF a n t)

/-- Definitional unfolding of `invPowExpMeasure`. -/
theorem invPowExpMeasure_def (a : ℝ) (n : ℕ) :
    invPowExpMeasure a n = volume.withDensity fun t ↦ ENNReal.ofReal (invPowExpPDF a n t) := by
  rfl

/-- `invPowExpPDF a n` is nonnegative for `0 ≤ a`. -/
theorem invPowExpPDF_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (t : ℝ) : 0 ≤ invPowExpPDF a n t := by
  rw [invPowExpPDF_def]; split_ifs <;> positivity

/-- `invPowExpPDF a n` is measurable. -/
@[fun_prop]
theorem measurable_invPowExpPDF (a : ℝ) (n : ℕ) : Measurable (invPowExpPDF a n) := by
  change Measurable fun t ↦
    if 0 < t then (n : ℝ) * a / t ^ (n + 1) * Real.exp (-a / t ^ n) else 0
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma hasDerivAt_exp_neg_div_pow (a : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-a / x ^ n))
      ((n : ℝ) * a / t ^ (n + 1) * Real.exp (-a / t ^ n)) t := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ -a / x ^ n)
      ((0 * t ^ n - (-a) * ((n : ℝ) * t ^ (n - 1))) / (t ^ n) ^ 2) t :=
    (hasDerivAt_const t (-a)).div (hasDerivAt_pow n t) (pow_ne_zero n ht.ne')
  refine hdiv.exp.congr_deriv ?_
  have hpow_sq : (t ^ n) ^ 2 = t ^ (n - 1) * t ^ (n + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow_sq]
  field_simp [pow_ne_zero (n - 1) ht.ne', pow_ne_zero (n + 1) ht.ne']
  ring

private lemma tendsto_exp_neg_div_pow_atTop (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a / t ^ n)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun t : ℝ ↦ -a / t ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : n ≠ 0))
  simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hdiv)

private lemma tendsto_exp_neg_div_pow_nhdsGT_zero {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a / t ^ n)) (𝓝[>] 0) (𝓝 0) := by
  have hpow_nhds : Tendsto (fun t : ℝ ↦ t ^ n) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [zero_pow (by omega : n ≠ 0)] using
        (((continuous_pow n : Continuous fun t : ℝ ↦ t ^ n).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact pow_pos ht n
  have hneg : Tendsto (fun t : ℝ ↦ -a / t ^ n) (𝓝[>] 0) atBot := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hpow_nhds).const_mul_atTop_of_neg (neg_neg_of_pos ha)
  exact Real.tendsto_exp_atBot.comp hneg

private lemma invPowExpMeasure_Ioc {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    invPowExpMeasure a n (Set.Ioc c d) =
      ENNReal.ofReal (Real.exp (-a / d ^ n) - Real.exp (-a / c ^ n)) := by
  have hcont : ContinuousOn (invPowExpPDF a n) (Set.Icc c d) := by
    refine ContinuousOn.congr ?_ fun t ht ↦ by rw [invPowExpPDF_def, ite_eq_left (hc.trans_le ht.1)]
    refine ContinuousOn.mul
      (ContinuousOn.div continuousOn_const (continuous_pow (n + 1)).continuousOn
        fun t ht ↦ pow_ne_zero _ (hc.trans_le ht.1).ne')
      (Real.continuous_exp.comp_continuousOn (ContinuousOn.div continuousOn_const
        (continuous_pow n).continuousOn fun t ht ↦ pow_ne_zero _ (hc.trans_le ht.1).ne'))
  have hint : IntegrableOn (invPowExpPDF a n) (Set.Ioc c d) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [invPowExpMeasure_def, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t ↦ invPowExpPDF_nonneg ha.le n t),
    ← intervalIntegral.integral_of_le hcd]
  have hderiv : ∀ x ∈ Set.uIcc c d,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-a / t ^ n)) (invPowExpPDF a n x) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hcd] at hx
    rw [invPowExpPDF_def, ite_eq_left (hc.trans_le hx.1)]
    exact hasDerivAt_exp_neg_div_pow a hn (hc.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr hint)]

private lemma invPowExpMeasure_Iic_zero (a : ℝ) (n : ℕ) :
    invPowExpMeasure a n (Set.Iic 0) = 0 := by
  rw [invPowExpMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ 0)
  rw [Pi.zero_apply, invPowExpPDF_def, ite_eq_right (not_lt.mpr hx), ENNReal.ofReal_zero]

/-- For `a > 0` and `n ≥ 1`, `invPowExpMeasure a n` is a probability measure. -/
theorem isProbabilityMeasure_invPowExpMeasure {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (invPowExpMeasure a n) := by
  refine ⟨?_⟩
  let A : ℕ → Set ℝ := fun k ↦ Set.Ioc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)
  have hA_mono : Monotone A := fun k₁ k₂ hk ↦ Set.Ioc_subset_Ioc
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)) (by gcongr)
  have hA_union : (⋃ k : ℕ, A k) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi, A]
    refine ⟨fun ⟨k, h1, _⟩ ↦ lt_of_le_of_lt (by positivity) h1, fun hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / x) x)
    have hk1 : 1 / x < (k : ℝ) + 1 := (le_max_left _ _).trans_lt (hk.trans (by linarith))
    rw [div_lt_iff₀ hx] at hk1
    refine ⟨k, (div_lt_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hk1,
      (le_max_right _ _).trans (hk.le.trans (by linarith))⟩
  have hlo : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun k ↦ show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have hhi : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_val : Tendsto (fun k : ℕ ↦ invPowExpMeasure a n (A k)) atTop (𝓝 1) := by
    have heq : ∀ k : ℕ, invPowExpMeasure a n (A k) =
        ENNReal.ofReal (Real.exp (-a / ((k : ℝ) + 1) ^ n) -
          Real.exp (-a / (1 / ((k : ℝ) + 1)) ^ n)) := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact invPowExpMeasure_Ioc ha hn (by positivity)
        (((div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hk1).trans hk1)
    simp_rw [heq]
    simpa using ENNReal.tendsto_ofReal (((tendsto_exp_neg_div_pow_atTop a hn).comp hhi).sub
      ((tendsto_exp_neg_div_pow_nhdsGT_zero ha hn).comp hlo))
  have hIoi : invPowExpMeasure a n (Set.Ioi 0) = 1 :=
    tendsto_nhds_unique (by simpa [Function.comp_def, hA_union] using
      tendsto_measure_iUnion_atTop (μ := invPowExpMeasure a n) hA_mono) htend_val
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by ext x; simp
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1
  rw [huniv, measure_union hdisj measurableSet_Ioi, invPowExpMeasure_Iic_zero, hIoi, zero_add]

/-- Exact CDF of `invPowExpMeasure a n`: `exp (-a / t ^ n)` for `t > 0` and `0` for `t ≤ 0`. -/
theorem cdf_invPowExpMeasure {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    cdf (invPowExpMeasure a n) t = if 0 < t then Real.exp (-a / t ^ n) else 0 := by
  let _ : IsProbabilityMeasure (invPowExpMeasure a n) := isProbabilityMeasure_invPowExpMeasure ha hn
  rw [cdf_eq_real, measureReal_def]
  by_cases ht : 0 < t
  · rw [ite_eq_left ht]
    let B : ℕ → Set ℝ := fun k ↦ Set.Ioc (t / ((k : ℝ) + 2)) t
    have hB_mono : Monotone B := fun k₁ k₂ hk ↦ Set.Ioc_subset_Ioc
      (div_le_div_of_nonneg_left ht.le (by positivity) (by gcongr)) le_rfl
    have hB_union : (⋃ k : ℕ, B k) = Set.Ioc 0 t := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioc, B]
      refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨lt_of_le_of_lt (by positivity) h1, h2⟩, fun ⟨hx0, hxt⟩ ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (t / x)
      have hk2 : t / x < (k : ℝ) + 2 := hk.trans (by linarith)
      rw [div_lt_iff₀ hx0] at hk2
      exact ⟨k, (div_lt_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr hk2, hxt⟩
    have hlo : Tendsto (fun k : ℕ ↦ t / ((k : ℝ) + 2)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ show (0 : ℝ) < t / ((k : ℝ) + 2) by positivity)
    have htend_val :
        Tendsto (fun k : ℕ ↦ invPowExpMeasure a n (B k)) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-a / t ^ n)))) := by
      have heq : ∀ k : ℕ, invPowExpMeasure a n (B k) =
          ENNReal.ofReal (Real.exp (-a / t ^ n) - Real.exp (-a / (t / ((k : ℝ) + 2)) ^ n)) :=
        fun k ↦ invPowExpMeasure_Ioc ha hn (by positivity)
          ((div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
            (le_mul_of_one_le_right ht.le (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      simp_rw [heq]
      simpa using ENNReal.tendsto_ofReal
        (tendsto_const_nhds.sub ((tendsto_exp_neg_div_pow_nhdsGT_zero ha hn).comp hlo))
    have hIoc : invPowExpMeasure a n (Set.Ioc 0 t) = ENNReal.ofReal (Real.exp (-a / t ^ n)) :=
      tendsto_nhds_unique (by simpa [Function.comp_def, hB_union] using
        tendsto_measure_iUnion_atTop (μ := invPowExpMeasure a n) hB_mono) htend_val
    have hsplit : Set.Iic t = Set.Iic 0 ∪ Set.Ioc 0 t := (Set.Iic_union_Ioc_eq_Iic ht.le).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
    rw [hsplit, measure_union hdisj measurableSet_Ioc, invPowExpMeasure_Iic_zero, zero_add, hIoc,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [ite_eq_right ht, measure_mono_null (Set.Iic_subset_Iic.mpr (not_lt.mp ht))
      (invPowExpMeasure_Iic_zero a n), ENNReal.toReal_zero]

private lemma cdf_invPowExpMeasure_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) : 0 < cdf (invPowExpMeasure a n) t := by
  rw [cdf_invPowExpMeasure ha hn t, ite_eq_left ht]; exact Real.exp_pos _

private lemma cdf_invPowExpMeasure_lt_one {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) : cdf (invPowExpMeasure a n) t < 1 := by
  rw [cdf_invPowExpMeasure ha hn t, ite_eq_left ht, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) (pow_pos ht n)

private lemma reversedHazardRate_invPowExpMeasure {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    reversedHazardRate (invPowExpMeasure a n) (invPowExpPDF a n) t = (n : ℝ) * a / t ^ (n + 1) := by
  rw [reversedHazardRate_def, invPowExpPDF_def, cdf_invPowExpMeasure ha hn t, ite_eq_left ht,
    ite_eq_left ht, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

private lemma invPowExp_pos_triple {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    ∀ t > 0, 0 < cdf (invPowExpMeasure a n) t ∧ cdf (invPowExpMeasure a n) t < 1 ∧
      0 < reversedHazardRate (invPowExpMeasure a n) (invPowExpPDF a n) t := fun t ht ↦ by
  refine ⟨cdf_invPowExpMeasure_pos ha hn ht, cdf_invPowExpMeasure_lt_one ha hn ht, ?_⟩
  rw [reversedHazardRate_invPowExpMeasure ha hn ht]; positivity

private lemma hasDerivAt_cdf_invPowExpMeasure {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (invPowExpMeasure a n)) (invPowExpPDF a n t) t := by
  rw [invPowExpPDF_def, ite_eq_left ht]
  refine (hasDerivAt_exp_neg_div_pow a hn ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x (hx : 0 < x)
  rw [cdf_invPowExpMeasure ha hn x, ite_eq_left hx]

private lemma relReversedHazardRateOrder_invPowExpMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hn : 1 ≤ n) :
    relReversedHazardRateOrder (invPowExpMeasure a n) (invPowExpMeasure b n)
      (invPowExpPDF a n) (invPowExpPDF b n) := by
  rw [relReversedHazardRateOrder_def, relReversedHazardRateLe_def]
  intro s hs t ht _
  dsimp only
  rw [reversedHazardRate_invPowExpMeasure ha hn hs.1,
    reversedHazardRate_invPowExpMeasure hb hn hs.1,
    reversedHazardRate_invPowExpMeasure ha hn ht.1,
    reversedHazardRate_invPowExpMeasure hb hn ht.1]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [pow_ne_zero (n + 1) hs.1.ne', pow_ne_zero (n + 1) ht.1.ne', hn_ne, hb.ne']
  exact le_rfl

private lemma stochOrder_invPowExpMeasure_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hn : 1 ≤ n) :
    stochOrder (invPowExpMeasure a n) (invPowExpMeasure b n) ↔ a ≤ b := by
  rw [stochOrder_def, stochOrderLe_iff_cdf_le]
  refine ⟨fun h ↦ ?_, fun hab t ↦ ?_⟩
  · have h1 := h 1
    rw [cdf_invPowExpMeasure hb hn 1, cdf_invPowExpMeasure ha hn 1,
      ite_eq_left zero_lt_one, ite_eq_left zero_lt_one, Real.exp_le_exp] at h1
    simpa using h1
  · rw [cdf_invPowExpMeasure hb hn t, cdf_invPowExpMeasure ha hn t]
    split_ifs with ht
    · rw [Real.exp_le_exp]; exact div_le_div_of_nonneg_right (neg_le_neg hab) (pow_nonneg ht.le n)
    · exact le_rfl

private lemma xi_two_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    xi 2 u = (-Real.log u)⁻¹ + 1 := by
  have hlog : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  rw [xi_def]
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  simp

private lemma xi_three_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    xi 3 u = 2 * ((-Real.log u) ^ 2)⁻¹ + 2 * (-Real.log u)⁻¹ + 1 := by
  have hlog : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  rw [xi_def]
  simp only [Nat.reduceSub, Nat.factorial_two, Nat.cast_ofNat, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [zpow_neg, zpow_two, zpow_neg_one, hlog]
  ring

/-- Shape-`2` inverse Weibull distributions with scales `4` and `5` satisfy `X ⪯_b Y` and
`X ⪯_st Y`, yielding `X_{L_3} ⪯_b Y_{L_2}` via `thm3`, with the exact explicit lower-record
reversed hazard rate formulas. -/
theorem exa777 :
    IsProbabilityMeasure (invPowExpMeasure 4 2) ∧
    IsProbabilityMeasure (invPowExpMeasure 5 2) ∧
    relReversedHazardRateOrder (invPowExpMeasure 4 2) (invPowExpMeasure 5 2)
      (invPowExpPDF 4 2) (invPowExpPDF 5 2) ∧
    stochOrder (invPowExpMeasure 4 2) (invPowExpMeasure 5 2) ∧
    (∀ t > 0, reversedHazardRate (lowerRecordLaw (invPowExpMeasure 4 2) 3)
        (lowerRecordPDF (invPowExpMeasure 4 2) (invPowExpPDF 4 2) 3) t =
      64 / (t ^ 3 * (t ^ 4 + 4 * t ^ 2 + 8))) ∧
    (∀ t > 0, reversedHazardRate (lowerRecordLaw (invPowExpMeasure 5 2) 2)
        (lowerRecordPDF (invPowExpMeasure 5 2) (invPowExpPDF 5 2) 2) t =
      50 / (t ^ 3 * (t ^ 2 + 5))) ∧
    relReversedHazardRateOrder
      (lowerRecordLaw (invPowExpMeasure 4 2) 3) (lowerRecordLaw (invPowExpMeasure 5 2) 2)
      (lowerRecordPDF (invPowExpMeasure 4 2) (invPowExpPDF 4 2) 3)
      (lowerRecordPDF (invPowExpMeasure 5 2) (invPowExpPDF 5 2) 2) := by
  let μ := invPowExpMeasure 4 2; let ν := invPowExpMeasure 5 2
  let f := invPowExpPDF 4 2; let g := invPowExpPDF 5 2
  have hPμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_invPowExpMeasure (by norm_num) (by omega)
  have hPν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_invPowExpMeasure (by norm_num) (by omega)
  have hrel := relReversedHazardRateOrder_invPowExpMeasure (a := 4) (b := 5)
    (by norm_num) (by norm_num) (n := 2) (by omega)
  have hst : stochOrder μ ν :=
    (stochOrder_invPowExpMeasure_iff (a := 4) (b := 5) (by norm_num) (by norm_num)
      (n := 2) (by omega)).mpr (by norm_num)
  have hrX : ∀ t > 0, reversedHazardRate (lowerRecordLaw μ 3) (lowerRecordPDF μ f 3) t =
      64 / (t ^ 3 * (t ^ 4 + 4 * t ^ 2 + 8)) := fun t ht ↦ by
    have ht0 := cdf_invPowExpMeasure_pos (a := 4) (by norm_num) (n := 2) (by omega) ht
    have ht1 := cdf_invPowExpMeasure_lt_one (a := 4) (by norm_num) (n := 2) (by omega) ht
    have hlog : -Real.log (cdf μ t) = 4 / t ^ 2 := by
      rw [cdf_invPowExpMeasure (by norm_num) (by omega) t, ite_eq_left ht, Real.log_exp]; ring
    rw [reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 4 2) (by omega) ht0 ht1,
      reversedHazardRate_invPowExpMeasure (by norm_num) (by omega) ht,
      xi_three_eq ⟨ht0, ht1⟩, hlog]
    field_simp [ht.ne', (by positivity : t ^ 4 + 4 * t ^ 2 + 8 ≠ 0)]; ring
  have hrY : ∀ t > 0, reversedHazardRate (lowerRecordLaw ν 2) (lowerRecordPDF ν g 2) t =
      50 / (t ^ 3 * (t ^ 2 + 5)) := fun t ht ↦ by
    have ht0 := cdf_invPowExpMeasure_pos (a := 5) (by norm_num) (n := 2) (by omega) ht
    have ht1 := cdf_invPowExpMeasure_lt_one (a := 5) (by norm_num) (n := 2) (by omega) ht
    have hlog : -Real.log (cdf ν t) = 5 / t ^ 2 := by
      rw [cdf_invPowExpMeasure (by norm_num) (by omega) t, ite_eq_left ht, Real.log_exp]; ring
    rw [reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 5 2) (by omega) ht0 ht1,
      reversedHazardRate_invPowExpMeasure (by norm_num) (by omega) ht,
      xi_two_eq ⟨ht0, ht1⟩, hlog]
    field_simp [ht.ne', (by positivity : t ^ 2 + 5 ≠ 0)]; ring
  have hrec := thm3 (invPowExpMeasure_def 4 2) (measurable_invPowExpPDF 4 2).aemeasurable
    (ae_of_all _ (invPowExpPDF_nonneg (by norm_num) 2))
    (invPowExpMeasure_def 5 2) (measurable_invPowExpPDF 5 2).aemeasurable
    (ae_of_all _ (invPowExpPDF_nonneg (by norm_num) 2))
    (invPowExp_pos_triple (by norm_num) (by omega))
    (invPowExp_pos_triple (by norm_num) (by omega)) hst hrel (n := 2) (m := 3) (by omega) (by omega)
  exact ⟨hPμ, hPν, hrel, hst, hrX, hrY, hrec⟩

end InverseWeibullAndExampleFourOne

/-! ### 4. Theorem 4.2, Equal-Distribution Remark, Example 4.2, and Erratum 1 -/

section TheoremFourTwoAndExampleFourTwo

/-- Preservation of the relative reversed hazard rate order under lower record values without
stochastic dominance, via the extremal reversed-hazard ratio condition
`psi n (u ^ c₀*⁻¹) ≤ c₁* * psi m u` on `(0, 1)`. -/
theorem thm4 {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hf_deriv : ∀ t > 0, HasDerivAt (cdf μ) (f t) t)
    (hg_deriv : ∀ t > 0, HasDerivAt (cdf ν) (g t) t)
    (hμ_pos : ∀ t > 0, 0 < cdf μ t ∧ cdf μ t < 1 ∧ 0 < reversedHazardRate μ f t)
    (hν_pos : ∀ t > 0, 0 < cdf ν t ∧ cdf ν t < 1 ∧ 0 < reversedHazardRate ν g t)
    (hrel : relReversedHazardRateOrder μ ν f g)
    {c₀star c₁star : ℝ} (hc₀ : 0 < c₀star) (hc₁ : 0 < c₁star)
    (htend₀ : Tendsto (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
      (𝓝[>] 0) (𝓝 c₀star))
    (htend₁ : Tendsto (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
      atTop (𝓝 c₁star))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hpsi : ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi n (u ^ c₀star⁻¹) ≤ c₁star * psi m u) :
    relReversedHazardRateOrder (lowerRecordLaw μ m) (lowerRecordLaw ν n)
      (lowerRecordPDF μ f m) (lowerRecordPDF ν g n) := by
  have hr_anti :
      AntitoneOn (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t) (Set.Ioi 0) :=
    fun s hs t ht hst ↦ (relReversedHazardRateLe_def.mp (relReversedHazardRateOrder_def.mp hrel))
      ⟨hs, (hμ_pos s hs).1, (hν_pos s hs).2.2⟩ ⟨ht, (hμ_pos t ht).1, (hν_pos t ht).2.2⟩ hst
  have hr_le_c₀ :
      ∀ t > 0, reversedHazardRate μ f t ≤ c₀star * reversedHazardRate ν g t := fun t ht ↦
    (div_le_iff₀ (hν_pos t ht).2.2).mp (ge_of_tendsto htend₀
      (by filter_upwards [Ioo_mem_nhdsGT ht] with s hs; exact hr_anti hs.1 ht hs.2.le))
  have hc₁_le_r :
      ∀ t > 0, reversedHazardRate ν g t ≤ c₁star⁻¹ * reversedHazardRate μ f t := fun t ht ↦
    (le_inv_mul_iff₀ hc₁).mpr ((le_div_iff₀ (hν_pos t ht).2.2).mp
      (le_of_tendsto htend₁ (by
        filter_upwards [Ici_mem_atTop t] with s (hs : t ≤ s)
        exact hr_anti ht (ht.trans_le hs) hs)))
  have hcdf_pow : ∀ t > 0, cdf ν t ≤ (cdf μ t) ^ c₀star⁻¹ := fun t ht ↦ by
    have hi_μ := integrableOn_reversedHazardRate_Ioi hμ hfm hnn_f (hμ_pos t ht).1
    have hi_ν := integrableOn_reversedHazardRate_Ioi hν hgm hnn_g (hν_pos t ht).1
    have hmono_int := setIntegral_mono_on hi_μ (hi_ν.const_mul c₀star) measurableSet_Ioi
      fun u hu ↦ hr_le_c₀ u (ht.trans hu)
    rw [integral_reversedHazardRate_Ioi hμ hfm hnn_f (hμ_pos t ht).1, integral_const_mul,
      integral_reversedHazardRate_Ioi hν hgm hnn_g (hν_pos t ht).1] at hmono_int
    have hlog_le : Real.log (cdf ν t) ≤ c₀star⁻¹ * Real.log (cdf μ t) := by
      have hmul := mul_le_mul_of_nonneg_left hmono_int (inv_pos.mpr hc₀).le
      rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at hmul
      linarith
    rw [← Real.log_rpow (hμ_pos t ht).1] at hlog_le
    exact (Real.log_le_log_iff (hν_pos t ht).1 (Real.rpow_pos_of_pos (hμ_pos t ht).1 _)).mp hlog_le
  let φ : ℝ → ℝ := fun t ↦ Real.log (xi n (cdf ν t)) - Real.log (xi m (cdf μ t))
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ
        (reversedHazardRate ν g t * psi n (cdf ν t) - reversedHazardRate μ f t * psi m (cdf μ t))
        t := fun t (ht : 0 < t) ↦ by
    have hμt : cdf μ t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hμ_pos t ht).1, (hμ_pos t ht).2.1⟩
    have hνt : cdf ν t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hν_pos t ht).1, (hν_pos t ht).2.1⟩
    refine (((hasDerivAt_xi hn (cdf ν t) hνt).comp t (hg_deriv t ht)).log
      (xi_pos hn hνt).ne').sub
      (((hasDerivAt_xi hm (cdf μ t) hμt).comp t (hf_deriv t ht)).log
        (xi_pos hm hμt).ne') |>.congr_deriv ?_
    dsimp only [Function.comp_def]
    rw [reversedHazardRate_def, reversedHazardRate_def, psi_def, psi_def]
    field_simp [(hμ_pos t ht).1.ne', (hν_pos t ht).1.ne',
      (xi_pos hm hμt).ne', (xi_pos hn hνt).ne']
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (f' := fun t ↦ reversedHazardRate ν g t * psi n (cdf ν t) -
        reversedHazardRate μ f t * psi m (cdf μ t))
      (continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨t, ht⟩ ↦
        ((hφ_deriv t ht).continuousAt).comp continuousAt_subtype_val)) ?_ ?_
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hφ_deriv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hμt : cdf μ t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hμ_pos t ht).1, (hμ_pos t ht).2.1⟩
      have hνt : cdf ν t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hν_pos t ht).1, (hν_pos t ht).2.1⟩
      have hpow_mem : (cdf μ t) ^ c₀star⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hμt.1 _, Real.rpow_lt_one hμt.1.le hμt.2 (inv_pos.mpr hc₀)⟩
      have hpsi_le : psi n (cdf ν t) ≤ c₁star * psi m (cdf μ t) :=
        (monotoneOn_psi hn hνt hpow_mem (hcdf_pow t ht)).trans (hpsi (cdf μ t) hμt)
      have h1 := mul_le_mul_of_nonneg_left hpsi_le (hν_pos t ht).2.2.le
      have h2 := mul_le_mul_of_nonneg_right (hc₁_le_r t ht)
        (mul_nonneg hc₁.le (psi_nonneg hm hμt))
      have h3 : (c₁star⁻¹ * reversedHazardRate μ f t) * (c₁star * psi m (cdf μ t)) =
          reversedHazardRate μ f t * psi m (cdf μ t) := by field_simp [hc₁.ne']
      linarith
  have hxi_anti : AntitoneOn (fun t ↦ xi n (cdf ν t) / xi m (cdf μ t)) (Set.Ioi 0) := by
    intro s hs t ht hst
    have hμs : cdf μ s ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hμ_pos s hs).1, (hμ_pos s hs).2.1⟩
    have hνs : cdf ν s ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hν_pos s hs).1, (hν_pos s hs).2.1⟩
    have hμt : cdf μ t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hμ_pos t ht).1, (hμ_pos t ht).2.1⟩
    have hνt : cdf ν t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hν_pos t ht).1, (hν_pos t ht).2.1⟩
    have hlog_anti := hφ_anti hs ht hst
    dsimp only [φ] at hlog_anti
    rwa [← Real.log_div (xi_pos hn hνt).ne' (xi_pos hm hμt).ne',
      ← Real.log_div (xi_pos hn hνs).ne' (xi_pos hm hμs).ne',
      Real.log_le_log_iff (div_pos (xi_pos hn hνt) (xi_pos hm hμt))
        (div_pos (xi_pos hn hνs) (xi_pos hm hμs))] at hlog_anti
  rw [relReversedHazardRateOrder_def, relReversedHazardRateLe_def]
  intro s hs t ht hst
  dsimp only
  have hs0 := (hμ_pos s hs.1).1; have hs1 := (hμ_pos s hs.1).2.1
  have ht0 := (hμ_pos t ht.1).1; have ht1 := (hμ_pos t ht.1).2.1
  have hsν0 := (hν_pos s hs.1).1; have hsν1 := (hν_pos s hs.1).2.1
  have htν0 := (hν_pos t ht.1).1; have htν1 := (hν_pos t ht.1).2.1
  rw [reversedHazardRate_lowerRecordLaw hμ hm hs0 hs1,
    reversedHazardRate_lowerRecordLaw hν hn hsν0 hsν1,
    reversedHazardRate_lowerRecordLaw hμ hm ht0 ht1,
    reversedHazardRate_lowerRecordLaw hν hn htν0 htν1]
  have hprod : ∀ u > 0, (0 < cdf μ u ∧ cdf μ u < 1) → (0 < cdf ν u ∧ cdf ν u < 1) →
      0 < reversedHazardRate ν g u →
      (reversedHazardRate μ f u / xi m (cdf μ u)) /
          (reversedHazardRate ν g u / xi n (cdf ν u)) =
        (reversedHazardRate μ f u / reversedHazardRate ν g u) *
          (xi n (cdf ν u) / xi m (cdf μ u)) := fun u _ hμu hνu hru ↦ by
    field_simp [(xi_pos hm hμu).ne', (xi_pos hn hνu).ne', hru.ne']
  rw [hprod s hs.1 ⟨hs0, hs1⟩ ⟨hsν0, hsν1⟩ (hν_pos s hs.1).2.2,
    hprod t ht.1 ⟨ht0, ht1⟩ ⟨htν0, htν1⟩ (hν_pos t ht.1).2.2]
  have hr_le := hr_anti hs.1 ht.1 hst
  exact mul_le_mul hr_le (hxi_anti hs.1 ht.1 hst)
    (div_nonneg (xi_pos hn ⟨htν0, htν1⟩).le (xi_pos hm ⟨ht0, ht1⟩).le)
    ((div_nonneg (hμ_pos t ht.1).2.2.le (hν_pos t ht.1).2.2.le).trans hr_le)

/-- Equal-distribution specialization of `thm4`: when `μ = ν` and `f = g`, `c₀* = c₁* = 1` and
`1 ≤ n ≤ m` satisfy `thm4`'s hypothesis via `sup_psi_div_le_one_of_le`, recovering
`X_{L_m} ⪯_b X_{L_n}`. -/
theorem eq_distrib_lowerRecords {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hf_deriv : ∀ t > 0, HasDerivAt (cdf μ) (f t) t)
    (hμ_pos : ∀ t > 0, 0 < cdf μ t ∧ cdf μ t < 1 ∧ 0 < reversedHazardRate μ f t)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    relReversedHazardRateOrder (lowerRecordLaw μ m) (lowerRecordLaw μ n)
      (lowerRecordPDF μ f m) (lowerRecordPDF μ f n) := by
  have htend_one : ∀ {l : Filter ℝ}, l ≤ 𝓟 (Set.Ioi (0 : ℝ)) →
      Tendsto (fun t ↦ reversedHazardRate μ f t / reversedHazardRate μ f t) l (𝓝 1) := by
    intro l hl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl (mem_principal_self _)] with t (ht : 0 < t)
    exact (div_self (hμ_pos t ht).2.2.ne').symm
  have hrel : relReversedHazardRateOrder μ μ f f := by
    rw [relReversedHazardRateOrder_def]; exact relReversedHazardRateLe_refl μ f
  have hpsi : ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi n (u ^ (1 : ℝ)⁻¹) ≤ 1 * psi m u := fun u hu ↦ by
    rw [inv_one, Real.rpow_one]; exact sup_psi_div_le_one_of_le hn hnm u hu
  exact thm4 hμ hfm hnn_f hμ hfm hnn_f hf_deriv hf_deriv hμ_pos hμ_pos hrel one_pos one_pos
    (htend_one inf_le_right) (htend_one (le_principal_iff.mpr (Ioi_mem_atTop 0)))
    (hn.trans hnm) hn hpsi

private lemma psi_two_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    psi 2 u = 1 / ((-Real.log u) * (-Real.log u + 1)) := by
  have hw : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  rw [psi_eq_sum_div (by omega) hu]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  generalize -Real.log u = w at hw ⊢
  norm_num [zpow_neg, zpow_two]
  field_simp [hw]
  ring

private lemma psi_three_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    psi 3 u = (2 * (-Real.log u) + 4) /
      ((-Real.log u) * ((-Real.log u) ^ 2 + 2 * (-Real.log u) + 2)) := by
  have hw : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  rw [psi_eq_sum_div (by omega) hu]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  generalize -Real.log u = w at hw ⊢
  norm_num [zpow_neg, zpow_two]
  field_simp [hw]
  ring

/-- Shape-`4` inverse Weibull distributions with scales `4` and `2` satisfy `X ⪯_b Y` with
`c₀* = c₁* = 2` while `¬ (X ⪯_st Y)`, so stochastic-dominance hypotheses fail, yet `thm4`
yields `X_{L_3} ⪯_b Y_{L_2}` together with the true lower-record reversed hazard rate formulas. -/
theorem exa7777 :
    IsProbabilityMeasure (invPowExpMeasure 4 4) ∧
    IsProbabilityMeasure (invPowExpMeasure 2 4) ∧
    relReversedHazardRateOrder (invPowExpMeasure 4 4) (invPowExpMeasure 2 4)
      (invPowExpPDF 4 4) (invPowExpPDF 2 4) ∧
    ¬ stochOrder (invPowExpMeasure 4 4) (invPowExpMeasure 2 4) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, psi 2 (u ^ (2 : ℝ)⁻¹) ≤ 2 * psi 3 u) ∧
    (∀ t > 0, reversedHazardRate (lowerRecordLaw (invPowExpMeasure 4 4) 3)
        (lowerRecordPDF (invPowExpMeasure 4 4) (invPowExpPDF 4 4) 3) t =
      256 / (t ^ 5 * (16 + 8 * t ^ 4 + 2 * t ^ 8))) ∧
    (∀ t > 0, reversedHazardRate (lowerRecordLaw (invPowExpMeasure 2 4) 2)
        (lowerRecordPDF (invPowExpMeasure 2 4) (invPowExpPDF 2 4) 2) t =
      16 / (t ^ 5 * (t ^ 4 + 2))) ∧
    relReversedHazardRateOrder
      (lowerRecordLaw (invPowExpMeasure 4 4) 3) (lowerRecordLaw (invPowExpMeasure 2 4) 2)
      (lowerRecordPDF (invPowExpMeasure 4 4) (invPowExpPDF 4 4) 3)
      (lowerRecordPDF (invPowExpMeasure 2 4) (invPowExpPDF 2 4) 2) := by
  let μ := invPowExpMeasure 4 4; let ν := invPowExpMeasure 2 4
  let f := invPowExpPDF 4 4; let g := invPowExpPDF 2 4
  have hPμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_invPowExpMeasure (by norm_num) (by omega)
  have hPν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_invPowExpMeasure (by norm_num) (by omega)
  have hrel := relReversedHazardRateOrder_invPowExpMeasure (a := 4) (b := 2)
    (by norm_num) (by norm_num) (n := 4) (by omega)
  have hnot_st : ¬ stochOrder μ ν := by
    rw [stochOrder_invPowExpMeasure_iff (a := 4) (b := 2) (by norm_num) (by norm_num)
      (n := 4) (by omega)]; norm_num
  have hpsi : ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi 2 (u ^ (2 : ℝ)⁻¹) ≤ 2 * psi 3 u := fun u hu ↦ by
    have hu_pow : u ^ (2 : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩
    have hw : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    have hlog_pow : -Real.log (u ^ (2 : ℝ)⁻¹) = (-Real.log u) / 2 := by
      rw [Real.log_rpow hu.1]; ring
    rw [psi_two_eq hu_pow, psi_three_eq hu, hlog_pow]
    set w : ℝ := -Real.log u
    rw [show 2 * ((2 * w + 4) / (w * (w ^ 2 + 2 * w + 2))) =
        (2 * (2 * w + 4)) / (w * (w ^ 2 + 2 * w + 2)) by ring,
      div_le_div_iff₀ (by positivity : 0 < w / 2 * (w / 2 + 1))
        (by positivity : 0 < w * (w ^ 2 + 2 * w + 2))]
    nlinarith
  have hr_ratio : ∀ t > 0, reversedHazardRate μ f t / reversedHazardRate ν g t = 2 := fun t ht ↦ by
    rw [reversedHazardRate_invPowExpMeasure (by norm_num) (by omega) ht,
      reversedHazardRate_invPowExpMeasure (by norm_num) (by omega) ht]
    field_simp [pow_ne_zero 5 ht.ne']; norm_num
  have htend₀ : Tendsto (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
      (𝓝[>] 0) (𝓝 2) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact (hr_ratio t ht).symm)
  have htend₁ : Tendsto (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
      atTop (𝓝 2) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioi_mem_atTop 0] with t (ht : 0 < t); exact (hr_ratio t ht).symm)
  have hrX : ∀ t > 0, reversedHazardRate (lowerRecordLaw μ 3) (lowerRecordPDF μ f 3) t =
      256 / (t ^ 5 * (16 + 8 * t ^ 4 + 2 * t ^ 8)) := fun t ht ↦ by
    have ht0 := cdf_invPowExpMeasure_pos (a := 4) (by norm_num) (n := 4) (by omega) ht
    have ht1 := cdf_invPowExpMeasure_lt_one (a := 4) (by norm_num) (n := 4) (by omega) ht
    have hlog : -Real.log (cdf μ t) = 4 / t ^ 4 := by
      rw [cdf_invPowExpMeasure (by norm_num) (by omega) t, ite_eq_left ht, Real.log_exp]; ring
    rw [reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 4 4) (by omega) ht0 ht1,
      reversedHazardRate_invPowExpMeasure (by norm_num) (by omega) ht,
      xi_three_eq ⟨ht0, ht1⟩, hlog]
    field_simp [ht.ne', (by positivity : 16 + 8 * t ^ 4 + 2 * t ^ 8 ≠ 0)]; ring
  have hrY : ∀ t > 0, reversedHazardRate (lowerRecordLaw ν 2) (lowerRecordPDF ν g 2) t =
      16 / (t ^ 5 * (t ^ 4 + 2)) := fun t ht ↦ by
    have ht0 := cdf_invPowExpMeasure_pos (a := 2) (by norm_num) (n := 4) (by omega) ht
    have ht1 := cdf_invPowExpMeasure_lt_one (a := 2) (by norm_num) (n := 4) (by omega) ht
    have hlog : -Real.log (cdf ν t) = 2 / t ^ 4 := by
      rw [cdf_invPowExpMeasure (by norm_num) (by omega) t, ite_eq_left ht, Real.log_exp]; ring
    rw [reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 2 4) (by omega) ht0 ht1,
      reversedHazardRate_invPowExpMeasure (by norm_num) (by omega) ht,
      xi_two_eq ⟨ht0, ht1⟩, hlog]
    field_simp [ht.ne', (by positivity : t ^ 4 + 2 ≠ 0)]; ring
  have hrec := thm4 (invPowExpMeasure_def 4 4) (measurable_invPowExpPDF 4 4).aemeasurable
    (ae_of_all _ (invPowExpPDF_nonneg (by norm_num) 4))
    (invPowExpMeasure_def 2 4) (measurable_invPowExpPDF 2 4).aemeasurable
    (ae_of_all _ (invPowExpPDF_nonneg (by norm_num) 4))
    (fun t ht ↦ hasDerivAt_cdf_invPowExpMeasure (by norm_num) (by omega) ht)
    (fun t ht ↦ hasDerivAt_cdf_invPowExpMeasure (by norm_num) (by omega) ht)
    (invPowExp_pos_triple (by norm_num) (by omega))
    (invPowExp_pos_triple (by norm_num) (by omega))
    hrel two_pos two_pos htend₀ htend₁ (m := 3) (n := 2) (by omega) (by omega) hpsi
  exact ⟨hPμ, hPν, hrel, hnot_st, hpsi, hrX, hrY, hrec⟩

/-- At `t = 2`, the true value of `r_{X_{L_3}}(2)` for the shape-`4`, scale-`4` inverse Weibull
lower record is `1 / 82`, refuting the printed denominator `t ^ 4` in place of `t ^ 5` (which
yields `1 / 41`). -/
theorem errata_exa7777_rX_L3_ne_printed :
    reversedHazardRate (lowerRecordLaw (invPowExpMeasure 4 4) 3)
        (lowerRecordPDF (invPowExpMeasure 4 4) (invPowExpPDF 4 4) 3) 2 = 1 / 82 ∧
      (256 : ℝ) / ((2 : ℝ) ^ 4 * (16 + 8 * (2 : ℝ) ^ 4 + 2 * (2 : ℝ) ^ 8)) = 1 / 41 ∧
      (256 : ℝ) / ((2 : ℝ) ^ 4 * (16 + 8 * (2 : ℝ) ^ 4 + 2 * (2 : ℝ) ^ 8)) ≠
        reversedHazardRate (lowerRecordLaw (invPowExpMeasure 4 4) 3)
          (lowerRecordPDF (invPowExpMeasure 4 4) (invPowExpPDF 4 4) 3) 2 := by
  have hr := exa7777.2.2.2.2.2.1 2 two_pos
  norm_num at hr
  refine ⟨hr, by norm_num, ?_⟩
  rw [hr]; norm_num

/-- At `t = 1`, the true value of `r_{Y_{L_2}}(1)` for the shape-`4`, scale-`2` inverse Weibull
lower record is `16 / 3`, refuting the printed formula `16(t ^ 4 + 2) / (16 + 8t ^ 4 + 2t ^ 8)`
(which yields `24 / 13`). -/
theorem errata_exa7777_rY_L2_ne_printed :
    reversedHazardRate (lowerRecordLaw (invPowExpMeasure 2 4) 2)
        (lowerRecordPDF (invPowExpMeasure 2 4) (invPowExpPDF 2 4) 2) 1 = 16 / 3 ∧
      16 * ((1 : ℝ) ^ 4 + 2) / (16 + 8 * (1 : ℝ) ^ 4 + 2 * (1 : ℝ) ^ 8) = 24 / 13 ∧
      16 * ((1 : ℝ) ^ 4 + 2) / (16 + 8 * (1 : ℝ) ^ 4 + 2 * (1 : ℝ) ^ 8) ≠
        reversedHazardRate (lowerRecordLaw (invPowExpMeasure 2 4) 2)
          (lowerRecordPDF (invPowExpMeasure 2 4) (invPowExpPDF 2 4) 2) 1 := by
  have hr := exa7777.2.2.2.2.2.2.1 1 one_pos
  norm_num at hr
  refine ⟨hr, by norm_num, ?_⟩
  rw [hr]; norm_num

end TheoremFourTwoAndExampleFourTwo

/-! ### 5. Section 5 Lower-Record DRHR Inheritance and Erratum 2b -/

section SectionFiveLowerRecords

private lemma sum_telescope_neg_log (k : ℕ) (w : ℝ) :
    (∑ i ∈ Finset.range (k + 1),
      if i = 0 then (1 : ℝ)
      else w ^ i / (i.factorial : ℝ) - w ^ (i - 1) / ((i - 1).factorial : ℝ)) =
      w ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma hasDerivAt_cdf_lowerRecordLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < cdf μ t) (hderiv : HasDerivAt (cdf μ) (f t) t) :
    HasDerivAt (cdf (lowerRecordLaw μ m)) (lowerRecordPDF μ f m t) t := by
  have hcdf_fun : (cdf (lowerRecordLaw μ m) : ℝ → ℝ) = fun x ↦
      cdf μ x * ∑ k ∈ Finset.range m, (-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ) := by
    funext x; exact cdf_lowerRecordLaw hcont hm x
  have hterm : ∀ k ∈ Finset.range m,
      HasDerivAt (fun x ↦ cdf μ x * ((-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ)))
        ((if k = 0 then (1 : ℝ)
          else (-Real.log (cdf μ t)) ^ k / (k.factorial : ℝ) -
            (-Real.log (cdf μ t)) ^ (k - 1) / ((k - 1).factorial : ℝ)) * f t) t := by
    intro k _
    cases k with
    | zero => simpa using hderiv
    | succ k =>
      have hlog : HasDerivAt (fun x ↦ -Real.log (cdf μ x)) (-(f t / cdf μ t)) t := by
        simpa [neg_div] using (hderiv.log ht0.ne').fun_neg
      have hpow := (hlog.pow (k + 1)).div_const ((k + 1).factorial : ℝ)
      refine (hderiv.mul hpow).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkfac, ht0.ne']
      ring
  have hsum := HasDerivAt.fun_sum hterm
  have hsum_eq :
      (∑ k ∈ Finset.range m,
        (if k = 0 then (1 : ℝ)
          else (-Real.log (cdf μ t)) ^ k / (k.factorial : ℝ) -
            (-Real.log (cdf μ t)) ^ (k - 1) / ((k - 1).factorial : ℝ)) * f t) =
      lowerRecordPDF μ f m t := by
    rw [← Finset.sum_mul, lowerRecordPDF_def]
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
    exact sum_telescope_neg_log k (-Real.log (cdf μ t))
  have hfn_eq : (fun x ↦ ∑ k ∈ Finset.range m,
      cdf μ x * ((-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ))) =
      cdf (lowerRecordLaw μ m) := by
    funext x; rw [hcdf_fun]; dsimp only; rw [Finset.mul_sum]
  rwa [hfn_eq, hsum_eq] at hsum

/-- DRHR inheritance for lower records of nonnegative lifetimes (`μ (Set.Iio 0) = 0`): if
`Y_{L_n}` is DRHR and `X_{L_m} ⪯_b Y_{L_n}`, then `X_{L_m}` is DRHR. -/
theorem isDRHR_lowerRecordLaw_of_relReversedHazardRateOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hcont_μ : Continuous (cdf μ)) (hcont_ν : Continuous (cdf ν))
    (hμ0 : μ (Set.Iio 0) = 0)
    (hf_deriv : ∀ t > 0, HasDerivAt (cdf μ) (f t) t)
    (hg_deriv : ∀ t > 0, HasDerivAt (cdf ν) (g t) t)
    (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hμ_pos : ∀ t > 0, 0 < cdf μ t)
    (hν_pos : ∀ t > 0, 0 < cdf ν t ∧ cdf ν t < 1 ∧ 0 < reversedHazardRate ν g t)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hDRHR : isDRHR (lowerRecordLaw ν n))
    (hrel : relReversedHazardRateOrder (lowerRecordLaw μ m) (lowerRecordLaw ν n)
      (lowerRecordPDF μ f m) (lowerRecordPDF ν g n)) :
    isDRHR (lowerRecordLaw μ m) := by
  have hcdfμ0 : cdf μ 0 = 0 := by
    have hIio : ∀ x < 0, cdf μ x = 0 := fun x hx ↦ by
      rw [cdf_eq_real, measureReal_def,
        measure_mono_null (Set.Iic_subset_Iio.mpr hx) hμ0, ENNReal.toReal_zero]
    exact tendsto_nhds_unique
      (hcont_μ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hIio x hx).symm))
  have hrec0 : cdf (lowerRecordLaw μ m) 0 = 0 := by
    rw [cdf_lowerRecordLaw hcont_μ hm 0, hcdfμ0, zero_mul]
  have hderiv_μ : ∀ t, 0 < t → 0 < cdf (lowerRecordLaw μ m) t →
      HasDerivAt (cdf (lowerRecordLaw μ m)) (lowerRecordPDF μ f m t) t := fun t ht _ ↦
    hasDerivAt_cdf_lowerRecordLaw hcont_μ hm (hμ_pos t ht) (hf_deriv t ht)
  have hderiv_ν : ∀ t, 0 < t → 0 < cdf (lowerRecordLaw ν n) t →
      HasDerivAt (cdf (lowerRecordLaw ν n)) (lowerRecordPDF ν g n t) t := fun t ht _ ↦
    hasDerivAt_cdf_lowerRecordLaw hcont_ν hn (hν_pos t ht).1 (hg_deriv t ht)
  have hcont_m : ContinuousOn (cdf (lowerRecordLaw μ m)) (Set.Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨t, ht⟩ ↦
      (hasDerivAt_cdf_lowerRecordLaw hcont_μ hm (hμ_pos t ht) (hf_deriv t ht)).continuousAt.comp
        continuousAt_subtype_val)
  have hg_n_pos : ∀ t > 0, 0 < cdf (lowerRecordLaw μ m) t →
      0 < reversedHazardRate (lowerRecordLaw ν n) (lowerRecordPDF ν g n) t := fun t ht _ ↦ by
    rw [reversedHazardRate_lowerRecordLaw_of_continuous hcont_ν hn (hν_pos t ht).1
      (hν_pos t ht).2.1]
    exact div_pos (hν_pos t ht).2.2 (xi_pos hn ⟨(hν_pos t ht).1, (hν_pos t ht).2.1⟩)
  rw [isDRHR_def]
  exact isDRHR_of_relReversedHazardRateLe (isDRHR_def.mp hDRHR)
    (relReversedHazardRateOrder_def.mp hrel) hrec0
    (fun t ht ↦ lowerRecordPDF_nonneg (hf_nn t ht)) hg_n_pos
    (fun t ht _ ↦ cdf_lowerRecordLaw_pos hcont_ν hn (hν_pos t ht).1)
    hcont_m hderiv_μ hderiv_ν

/-- Conditional past-interval probability identity for `Iic t` and `Ioi (t - δ)`:
`P(Z > t - δ | Z ≤ t) = (F(t) - F(t - δ)) / F(t)`. -/
theorem cond_Iic_measureReal_Ioi_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {t δ : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 < cdf ρ t) :
    (ProbabilityTheory.cond ρ (Set.Iic t)).real (Set.Ioi (t - δ)) =
      (cdf ρ t - cdf ρ (t - δ)) / cdf ρ t := by
  have ht_meas : ρ (Set.Iic t) ≠ 0 := by
    rw [cdf_eq_real, measureReal_def] at ht
    exact (ENNReal.toReal_pos_iff.mp ht).1.ne'
  rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← cdf_eq_real,
    show Set.Iic t ∩ Set.Ioi (t - δ) = Set.Ioc (t - δ) t by ext x; simp [and_comm],
    Measure.measureReal_Ioc_eq_cdf_sub ρ (by linarith), div_eq_inv_mul]

/-- Counterexample to the finite-`δ` past-interval ratio inequality for every `δ > 0`: on
inverse exponential laws `F_X(t) = exp (-2 / t)` and `F_Y(t) = exp (-1 / t)` with `m = n = 1`,
`X_{L_1} ⪯_b Y_{L_1}` holds, yet for every `δ > 0` and `t > δ` the finite-`δ` conditional
probability ratio `P(X_{L_1} > t - δ | X_{L_1} ≤ t) / P(Y_{L_1} > t - δ | Y_{L_1} ≤ t)` equals
`1 + exp (-δ / (t * (t - δ)))` and strictly increases for all `δ < t₁ < t₂` (in particular at
`t₁ = 1 < t₂ = 2` for every `0 < δ < 1`, and at `t₁ = 2 * δ < t₂ = 3 * δ` for every `δ > 0`). -/
theorem errata_line608_counterexample :
    let μ := invPowExpMeasure 2 1
    let ν := invPowExpMeasure 1 1
    let f := invPowExpPDF 2 1
    let g := invPowExpPDF 1 1
    let condRatio : ℝ → ℝ → ℝ := fun t δ ↦
      (ProbabilityTheory.cond (lowerRecordLaw μ 1) (Set.Iic t)).real (Set.Ioi (t - δ)) /
        (ProbabilityTheory.cond (lowerRecordLaw ν 1) (Set.Iic t)).real (Set.Ioi (t - δ))
    IsProbabilityMeasure μ ∧
    IsProbabilityMeasure ν ∧
    μ (Set.Iio 0) = 0 ∧
    ν (Set.Iio 0) = 0 ∧
    relReversedHazardRateOrder (lowerRecordLaw μ 1) (lowerRecordLaw ν 1)
      (lowerRecordPDF μ f 1) (lowerRecordPDF ν g 1) ∧
    (∀ ⦃t δ : ℝ⦄, 0 < δ → δ < t →
      condRatio t δ = 1 + Real.exp (-δ / (t * (t - δ)))) ∧
    (∀ ⦃δ t₁ t₂ : ℝ⦄, 0 < δ → δ < t₁ → t₁ < t₂ →
      condRatio t₁ δ < condRatio t₂ δ) ∧
    (∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → condRatio 1 δ < condRatio 2 δ) ∧
    (∀ ⦃δ : ℝ⦄, 0 < δ → condRatio (2 * δ) δ < condRatio (3 * δ) δ) := by
  intro μ ν f g condRatio
  have hPμ : IsProbabilityMeasure μ := isProbabilityMeasure_invPowExpMeasure (by norm_num) le_rfl
  have hPν : IsProbabilityMeasure ν := isProbabilityMeasure_invPowExpMeasure one_pos le_rfl
  have hIioμ : μ (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (invPowExpMeasure_Iic_zero 2 1)
  have hIioν : ν (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (invPowExpMeasure_Iic_zero 1 1)
  have hrel_base := relReversedHazardRateOrder_invPowExpMeasure (a := 2) (b := 1)
    (by norm_num) one_pos (n := 1) le_rfl
  have hcdf1_μ : ∀ x : ℝ, cdf (lowerRecordLaw μ 1) x = cdf μ x := fun x ↦ by
    have _ : NullSingletonClass μ := by dsimp only [μ]; rw [invPowExpMeasure_def]; infer_instance
    simp [cdf_lowerRecordLaw (Measure.continuous_cdf_of_noAtoms μ) le_rfl x]
  have hcdf1_ν : ∀ x : ℝ, cdf (lowerRecordLaw ν 1) x = cdf ν x := fun x ↦ by
    have _ : NullSingletonClass ν := by dsimp only [ν]; rw [invPowExpMeasure_def]; infer_instance
    simp [cdf_lowerRecordLaw (Measure.continuous_cdf_of_noAtoms ν) le_rfl x]
  have hrec_rel : relReversedHazardRateOrder (lowerRecordLaw μ 1) (lowerRecordLaw ν 1)
      (lowerRecordPDF μ f 1) (lowerRecordPDF ν g 1) := by
    rw [relReversedHazardRateOrder_def, relReversedHazardRateLe_def]
    intro s hs t ht hst
    have hμs := invPowExp_pos_triple (a := 2) (by norm_num) (n := 1) le_rfl s hs.1
    have hμt := invPowExp_pos_triple (a := 2) (by norm_num) (n := 1) le_rfl t ht.1
    have hνs := invPowExp_pos_triple (a := 1) one_pos (n := 1) le_rfl s hs.1
    have hνt := invPowExp_pos_triple (a := 1) one_pos (n := 1) le_rfl t ht.1
    dsimp only
    rw [reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 2 1) le_rfl hμs.1 hμs.2.1,
      reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 1 1) le_rfl hνs.1 hνs.2.1,
      reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 2 1) le_rfl hμt.1 hμt.2.1,
      reversedHazardRate_lowerRecordLaw (invPowExpMeasure_def 1 1) le_rfl hνt.1 hνt.2.1,
      xi_one, xi_one, xi_one, xi_one, div_one, div_one, div_one, div_one]
    exact (relReversedHazardRateLe_def.mp (relReversedHazardRateOrder_def.mp hrel_base))
      ⟨hs.1, hμs.1, hνs.2.2⟩ ⟨ht.1, hμt.1, hνt.2.2⟩ hst
  have hratio_eq : ∀ ⦃t δ : ℝ⦄, 0 < δ → δ < t →
      condRatio t δ = 1 + Real.exp (-δ / (t * (t - δ))) := fun {t δ} hδ hδt ↦ by
    have ht_pos : 0 < t := hδ.trans hδt
    have htd_pos : 0 < t - δ := sub_pos.mpr hδt
    dsimp only [condRatio]
    rw [cond_Iic_measureReal_Ioi_eq hδ.le
        (hcdf1_μ t ▸ cdf_invPowExpMeasure_pos (by norm_num) le_rfl ht_pos),
      cond_Iic_measureReal_Ioi_eq hδ.le
        (hcdf1_ν t ▸ cdf_invPowExpMeasure_pos one_pos le_rfl ht_pos),
      hcdf1_μ t, hcdf1_μ (t - δ), hcdf1_ν t, hcdf1_ν (t - δ),
      cdf_invPowExpMeasure (by norm_num) le_rfl t,
      cdf_invPowExpMeasure (by norm_num) le_rfl (t - δ),
      cdf_invPowExpMeasure one_pos le_rfl t,
      cdf_invPowExpMeasure one_pos le_rfl (t - δ)]
    simp only [ht_pos, htd_pos, ↓reduceIte, pow_one]
    set e : ℝ := Real.exp (-(1 : ℝ) / t)
    set u : ℝ := Real.exp (-δ / (t * (t - δ)))
    have he_pos : 0 < e := Real.exp_pos _
    have hu_lt_one : u < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) (mul_pos ht_pos htd_pos))
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu_lt_one).ne'
    have h1 : Real.exp (-(2 : ℝ) / t) = e ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-(1 : ℝ) / (t - δ)) = e * u := by
      rw [← Real.exp_add]; congr 1; field_simp [ht_pos.ne', htd_pos.ne']; ring
    have h2 : Real.exp (-(2 : ℝ) / (t - δ)) = (e * u) ^ 2 := by
      rw [← h3, ← Real.exp_nat_mul]; congr 1; ring
    rw [h1, h2, h3]
    field_simp [he_pos.ne', h1u]; ring
  have hlt : ∀ ⦃δ t₁ t₂ : ℝ⦄, 0 < δ → δ < t₁ → t₁ < t₂ →
      condRatio t₁ δ < condRatio t₂ δ := fun {δ t₁ t₂} hδ hδt₁ ht₁₂ ↦ by
    have hδt₂ : δ < t₂ := hδt₁.trans ht₁₂
    rw [hratio_eq hδ hδt₁, hratio_eq hδ hδt₂]
    have ht₁_pos : 0 < t₁ := hδ.trans hδt₁
    have htd₁_pos : 0 < t₁ - δ := sub_pos.mpr hδt₁
    have hprod_lt : t₁ * (t₁ - δ) < t₂ * (t₂ - δ) := by nlinarith
    have hdiv_lt : δ / (t₂ * (t₂ - δ)) < δ / (t₁ * (t₁ - δ)) :=
      div_lt_div_of_pos_left hδ (mul_pos ht₁_pos htd₁_pos) hprod_lt
    have hexp_lt : Real.exp (-δ / (t₁ * (t₁ - δ))) < Real.exp (-δ / (t₂ * (t₂ - δ))) := by
      rw [Real.exp_lt_exp]
      linarith [show -δ / (t₁ * (t₁ - δ)) = -(δ / (t₁ * (t₁ - δ))) by ring,
        show -δ / (t₂ * (t₂ - δ)) = -(δ / (t₂ * (t₂ - δ))) by ring]
    linarith
  refine ⟨hPμ, hPν, hIioμ, hIioν, hrec_rel, hratio_eq, hlt,
    fun {δ} hδ hδ1 ↦ hlt hδ hδ1 one_lt_two,
    fun {δ} hδ ↦ hlt hδ (by linarith) (by linarith)⟩

/-- Infinitesimal `δ → 0+` limit of the conditional past-probability ratio of two lower record
laws equals the ratio of their reversed hazard rates. -/
theorem tendsto_cond_past_ratio_lowerRecordLaw {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hcont_μ : Continuous (cdf μ)) (hcont_ν : Continuous (cdf ν))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ}
    (htμ : 0 < cdf μ t) (htν : 0 < cdf ν t)
    (hf_deriv : HasDerivAt (cdf μ) (f t) t) (hg_deriv : HasDerivAt (cdf ν) (g t) t)
    (hrν : 0 < reversedHazardRate (lowerRecordLaw ν n) (lowerRecordPDF ν g n) t) :
    Tendsto (fun δ : ℝ ↦
        ((cdf (lowerRecordLaw μ m) t - cdf (lowerRecordLaw μ m) (t - δ)) /
            cdf (lowerRecordLaw μ m) t) /
          ((cdf (lowerRecordLaw ν n) t - cdf (lowerRecordLaw ν n) (t - δ)) /
            cdf (lowerRecordLaw ν n) t))
      (𝓝[>] 0)
      (𝓝 (reversedHazardRate (lowerRecordLaw μ m) (lowerRecordPDF μ f m) t /
        reversedHazardRate (lowerRecordLaw ν n) (lowerRecordPDF ν g n) t)) := by
  have hd_μ := hasDerivAt_cdf_lowerRecordLaw hcont_μ hm htμ hf_deriv
  have hd_ν := hasDerivAt_cdf_lowerRecordLaw hcont_ν hn htν hg_deriv
  have hF_μ : 0 < cdf (lowerRecordLaw μ m) t := cdf_lowerRecordLaw_pos hcont_μ hm htμ
  have hF_ν : 0 < cdf (lowerRecordLaw ν n) t := cdf_lowerRecordLaw_pos hcont_ν hn htν
  have hsub_tend : Tendsto (fun δ : ℝ ↦ t - δ) (𝓝[>] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := t)).sub
        ((continuousAt_id : ContinuousAt id (0 : ℝ)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      intro heq; simp only [Set.mem_singleton_iff] at heq; linarith
  have hslope_eq : ∀ (F : ℝ → ℝ) (δ : ℝ), δ ≠ 0 →
      (F t - F (t - δ)) / δ = slope F t (t - δ) := fun F δ hδ ↦ by
    rw [slope_def_field, sub_sub_cancel_left]; field_simp [hδ]; ring
  have hslope_μ :
      Tendsto (fun δ : ℝ ↦ (cdf (lowerRecordLaw μ m) t - cdf (lowerRecordLaw μ m) (t - δ)) / δ)
        (𝓝[>] 0) (𝓝 (lowerRecordPDF μ f m t)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd_μ).comp hsub_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (hslope_eq _ δ hδ.ne').symm
  have hslope_ν :
      Tendsto (fun δ : ℝ ↦ (cdf (lowerRecordLaw ν n) t - cdf (lowerRecordLaw ν n) (t - δ)) / δ)
        (𝓝[>] 0) (𝓝 (lowerRecordPDF ν g n t)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd_ν).comp hsub_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (hslope_eq _ δ hδ.ne').symm
  simp only [reversedHazardRate_def] at hrν ⊢
  have hlim_div := (hslope_μ.div_const (cdf (lowerRecordLaw μ m) t)).div
    (hslope_ν.div_const (cdf (lowerRecordLaw ν n) t)) hrν.ne'
  refine hlim_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  dsimp only [Pi.div_apply]
  field_simp [hδ.ne', hF_μ.ne', hF_ν.ne']

/-- Infinitesimal repair of the past-interval ratio inequality: under `X_{L_m} ⪯_b Y_{L_n}`, the
`δ → 0+` limit of `P(X_{L_m} > t - δ | X_{L_m} ≤ t) / P(Y_{L_n} > t - δ | Y_{L_n} ≤ t)` equals
`r_{X_{L_m}}(t) / r_{Y_{L_n}}(t)` and is antitone on `{t > 0 | 0 < F_X(t) ∧ 0 < F_Y(t) ∧
0 < r_{Y_{L_n}}(t)}`. -/
theorem errata_line608_infinitesimal_repair {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hcont_μ : Continuous (cdf μ)) (hcont_ν : Continuous (cdf ν))
    (hf_deriv : ∀ t > 0, HasDerivAt (cdf μ) (f t) t)
    (hg_deriv : ∀ t > 0, HasDerivAt (cdf ν) (g t) t)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hrel : relReversedHazardRateOrder (lowerRecordLaw μ m) (lowerRecordLaw ν n)
      (lowerRecordPDF μ f m) (lowerRecordPDF ν g n))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (htμ : 0 < cdf μ t₁) (htν : 0 < cdf ν t₁)
    (hr₁ : 0 < reversedHazardRate (lowerRecordLaw ν n) (lowerRecordPDF ν g n) t₁)
    (hr₂ : 0 < reversedHazardRate (lowerRecordLaw ν n) (lowerRecordPDF ν g n) t₂) :
    let L : ℝ → ℝ := fun t ↦
      reversedHazardRate (lowerRecordLaw μ m) (lowerRecordPDF μ f m) t /
        reversedHazardRate (lowerRecordLaw ν n) (lowerRecordPDF ν g n) t
    Tendsto (fun δ : ℝ ↦
        ((cdf (lowerRecordLaw μ m) t₁ - cdf (lowerRecordLaw μ m) (t₁ - δ)) /
            cdf (lowerRecordLaw μ m) t₁) /
          ((cdf (lowerRecordLaw ν n) t₁ - cdf (lowerRecordLaw ν n) (t₁ - δ)) /
            cdf (lowerRecordLaw ν n) t₁))
      (𝓝[>] 0) (𝓝 (L t₁)) ∧
    Tendsto (fun δ : ℝ ↦
        ((cdf (lowerRecordLaw μ m) t₂ - cdf (lowerRecordLaw μ m) (t₂ - δ)) /
            cdf (lowerRecordLaw μ m) t₂) /
          ((cdf (lowerRecordLaw ν n) t₂ - cdf (lowerRecordLaw ν n) (t₂ - δ)) /
            cdf (lowerRecordLaw ν n) t₂))
      (𝓝[>] 0) (𝓝 (L t₂)) ∧
    L t₂ ≤ L t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le ht₁₂
  have htμ₂ : 0 < cdf μ t₂ := htμ.trans_le (monotone_cdf μ ht₁₂)
  have htν₂ : 0 < cdf ν t₂ := htν.trans_le (monotone_cdf ν ht₁₂)
  refine ⟨tendsto_cond_past_ratio_lowerRecordLaw hcont_μ hcont_ν hm hn htμ htν
      (hf_deriv t₁ ht₁) (hg_deriv t₁ ht₁) hr₁,
    tendsto_cond_past_ratio_lowerRecordLaw hcont_μ hcont_ν hm hn htμ₂ htν₂
      (hf_deriv t₂ ht₂) (hg_deriv t₂ ht₂) hr₂, ?_⟩
  exact (relReversedHazardRateLe_def.mp (relReversedHazardRateOrder_def.mp hrel))
    ⟨ht₁, cdf_lowerRecordLaw_pos hcont_μ hm htμ, hr₁⟩
    ⟨ht₂, cdf_lowerRecordLaw_pos hcont_μ hm htμ₂, hr₂⟩ ht₁₂

end SectionFiveLowerRecords

end Papers.arxiv_2406_15196
