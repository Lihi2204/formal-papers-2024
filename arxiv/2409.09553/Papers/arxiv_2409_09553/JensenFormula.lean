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

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Papers.arxiv_2409_09553.Defs

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Shifted Jensen Formula for Analytic Functions and Polynomials

This module formalizes the shifted Jensen formula (Lemma 4.1 of Tamás Erdélyi,
*The number of real zeros of polynomials with constrained coefficients*, `arXiv:2409.09553`),
together with its polynomial specialization and closed-disk zero-count circle-average bound,
completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_09553.zeroCountIn_closedBall_mul_log_div_le_circleAverage`:
  Jensen lower bound relating `zeroCountIn P (Metric.closedBall z₀ r₁)` and
  `Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖) z₀ r₂` for `0 < r₁ < r₂`.
* `Papers.arxiv_2409_09553.lemma_4_1`, `Papers.arxiv_2409_09553.lemma_4_1_polynomial`:
  Jensen's formula for analytic functions and nonzero complex polynomials on closed disks,
  accounting for a zero of multiplicity `h` at the disk center `z₀`.

## Source correspondence

* `main.tex`:
  - Section 4 lines 132–140: `lemma_4_1`, `lemma_4_1_polynomial`.
  - Benign normalizations (`lemma_4_1`): see `Papers/arxiv_2409_09553/README.md`
    (`## Formalization Notes`).
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-- Jensen lower bound relating the root count `zeroCountIn P (Metric.closedBall z₀ r₁)` to the
circle average `Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖) z₀ r₂` when `0 < r₁ < r₂` and
`P.eval z₀ ≠ 0`. -/
lemma zeroCountIn_closedBall_mul_log_div_le_circleAverage {P : ℂ[X]} (hP : P ≠ 0)
    {z₀ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hz₀ : P.eval z₀ ≠ 0) :
    (zeroCountIn P (Metric.closedBall z₀ r₁) : ℝ) * Real.log (r₂ / r₁) + Real.log ‖P.eval z₀‖ ≤
      Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖) z₀ r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have han : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (Metric.closedBall z₀ r₂) :=
    (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
  have hjensen :=
    (by rw [abs_of_pos hr₂]; exact han :
      AnalyticOnNhd ℂ (fun z ↦ P.eval z) (Metric.closedBall z₀ |r₂|)).circleAverage_log_norm hz₀
  rw [abs_of_pos hr₂] at hjensen
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  rw [zeroCountIn_closedBall_eq_finsum_divisor hP z₀ r₁, finsum_mul]
  have hsupp₁ :
      (fun u ↦ (MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ r₁) u : ℝ) *
        Real.log (r₂ / r₁)).HasFiniteSupport :=
    ((MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ r₁)).finiteSupport
      (isCompact_closedBall z₀ r₁)).subset fun u hu ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero] at hu ⊢
        intro h0
        exact hu (Or.inl h0)
  have hsupp₂ :
      (fun u ↦ (MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ r₂) u : ℝ) *
        Real.log (r₂ * ‖z₀ - u‖⁻¹)).HasFiniteSupport :=
    ((MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ r₂)).finiteSupport
      (isCompact_closedBall z₀ r₂)).subset fun u hu ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero] at hu ⊢
        intro h0
        exact hu (Or.inl h0)
  have hsum_le :
      (∑ᶠ u, (MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ r₁) u : ℝ) *
        Real.log (r₂ / r₁)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ r₂) u : ℝ) *
        Real.log (r₂ * ‖z₀ - u‖⁻¹) := by
    refine finsum_le_finsum hsupp₁ hsupp₂ fun u ↦ ?_
    by_cases hu₂ : u ∈ Metric.closedBall z₀ r₂
    · by_cases hu₁ : u ∈ Metric.closedBall z₀ r₁
      · by_cases huz₀ : u = z₀
        · subst huz₀
          have han₁ : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (Metric.closedBall u r₁) :=
            (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han₁ hu₁,
            (han₁ u hu₁).analyticOrderAt_eq_zero.mpr hz₀]
          simp
        · have han₁ : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (Metric.closedBall z₀ r₁) :=
            (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
          have hdiv_nn : 0 ≤ (MeromorphicOn.divisor (fun z ↦ P.eval z)
              (Metric.closedBall z₀ r₁) u : ℝ) := by
            exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han₁ u
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han₁ hu₁] at hdiv_nn
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han₁ hu₁,
            MeromorphicOn.AnalyticOnNhd.divisor_apply han hu₂]
          refine mul_le_mul_of_nonneg_left ?_ hdiv_nn
          have hdist_pos : 0 < ‖z₀ - u‖ := norm_sub_pos_iff.mpr (Ne.symm huz₀)
          have hdist_le : ‖z₀ - u‖ ≤ r₁ := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hu₁
            exact hu₁
          refine Real.log_le_log (div_pos hr₂ hr₁) ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hdist_pos hdist_le) hr₂.le
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu₁, Int.cast_zero, zero_mul]
        have hdiv_nn : 0 ≤ (MeromorphicOn.divisor (fun z ↦ P.eval z)
            (Metric.closedBall z₀ r₂) u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u
        refine mul_nonneg hdiv_nn (Real.log_nonneg ?_)
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hu₂
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hu₁
        have hdist_pos : 0 < ‖z₀ - u‖ := hr₁.trans hu₁
        rw [← div_eq_mul_inv, one_le_div hdist_pos]
        exact hu₂
    · have hu₁ : u ∉ Metric.closedBall z₀ r₁ := fun h ↦
        hu₂ (Metric.closedBall_subset_closedBall hr₁₂.le h)
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu₁,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu₂]
      simp
  linarith

/-- Jensen's formula for an analytic function `f` on `Metric.closedBall z₀ R` (`0 < R`) having
a zero of multiplicity `h` at `z₀` with leading coefficient `a_h ≠ 0` (normalizing the
source paper's `|z_j|`/`f (R e^{iθ})`/upper-index `m` typographical slips in Lemma 4.1 to
the standard shifted Jensen formula used throughout the paper). -/
theorem lemma_4_1 {f : ℂ → ℂ} {z₀ a_h : ℂ} {R : ℝ} {h : ℕ} (hR : 0 < R) (ha_h : a_h ≠ 0)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ R))
    (hlocal : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = a_h ∧
      f =ᶠ[nhds z₀] fun z ↦ (z - z₀) ^ h * g z) :
    Real.log ‖a_h‖ + (h : ℝ) * Real.log R +
        ∑ᶠ u ∈ Metric.closedBall z₀ R \ {z₀},
          (MeromorphicOn.divisor f (Metric.closedBall z₀ R) u : ℝ) * Real.log (R / ‖u - z₀‖) =
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) z₀ R := by
  rcases hlocal with ⟨g, hg_an, hg_val, hf_eq⟩
  have hfz₀ : AnalyticAt ℂ f z₀ := hf z₀ (Metric.mem_closedBall_self hR.le)
  have hord : analyticOrderAt f z₀ = (h : ℕ∞) :=
    hfz₀.analyticOrderAt_eq_natCast.mpr ⟨g, hg_an, hg_val.symm ▸ ha_h, hf_eq⟩
  have hmord : meromorphicOrderAt f z₀ = (h : ℤ) := by
    rw [hfz₀.meromorphicOrderAt_eq, hord]
    rfl
  have hdiv_z₀ : MeromorphicOn.divisor f (Metric.closedBall z₀ R) z₀ = (h : ℤ) := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf (Metric.mem_closedBall_self hR.le), hord]
    rfl
  have htrail : meromorphicTrailingCoeffAt f z₀ = a_h := by
    rw [← hg_val]
    refine hg_an.meromorphicTrailingCoeffAt_of_eq_nhdsNE ?_
    rw [hmord]
    filter_upwards [hf_eq.filter_mono nhdsWithin_le_nhds] with z hz
    simpa [smul_eq_mul] using hz
  have hjensen :=
    (by rw [abs_of_pos hR]; exact hf.meromorphicOn :
      MeromorphicOn f (Metric.closedBall z₀ |R|)).circleAverage_log_norm hR.ne'
  rw [abs_of_pos hR, hdiv_z₀, htrail] at hjensen
  have hsum_eq :
      (∑ᶠ u ∈ Metric.closedBall z₀ R \ {z₀},
        (MeromorphicOn.divisor f (Metric.closedBall z₀ R) u : ℝ) * Real.log (R / ‖u - z₀‖)) =
      ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall z₀ R) u : ℝ) *
        Real.log (R * ‖z₀ - u‖⁻¹) := by
    refine finsum_congr fun u ↦ ?_
    by_cases hu_mem : u ∈ Metric.closedBall z₀ R \ {z₀}
    · simp [hu_mem, norm_sub_rev, div_eq_mul_inv]
    · simp only [hu_mem, finsum_false]
      by_cases huz₀ : u = z₀
      · subst huz₀
        simp
      · have hu_not_ball : u ∉ Metric.closedBall z₀ R := fun h ↦ hu_mem ⟨h, huz₀⟩
        rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu_not_ball]
        simp
  rw [hsum_eq, hjensen]
  push_cast
  ring

/-- Polynomial specialization of Jensen's formula on `Metric.closedBall z₀ R` (`0 < R`) for any
nonzero polynomial `P : ℂ[X]` with root multiplicity `h = P.rootMultiplicity z₀` at `z₀`. -/
theorem lemma_4_1_polynomial {P : ℂ[X]} (hP : P ≠ 0) (z₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    let h := P.rootMultiplicity z₀
    let a_h := (P /ₘ (X - C z₀) ^ h).eval z₀
    Real.log ‖a_h‖ + (h : ℝ) * Real.log R +
        ∑ᶠ u ∈ Metric.closedBall z₀ R \ {z₀},
          (P.rootMultiplicity u : ℝ) * Real.log (R / ‖u - z₀‖) =
      Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖) z₀ R := by
  intro h a_h
  obtain ⟨Q, hQ_eq, hQ_not_dvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z₀
  have hmonic : ((X - C z₀) ^ h).Monic := (monic_X_sub_C z₀).pow h
  have hQ_div : P /ₘ (X - C z₀) ^ h = Q := by
    rw [hQ_eq, Polynomial.mul_divByMonic_cancel_left Q hmonic]
  have ha_h_eq : a_h = Q.eval z₀ := by
    dsimp [a_h]
    rw [hQ_div]
  have ha_h_ne : a_h ≠ 0 := by
    rw [ha_h_eq]
    exact fun h0 ↦ hQ_not_dvd (dvd_iff_isRoot.mpr h0)
  have hf : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (Metric.closedBall z₀ R) :=
    (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
  have hlocal : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = a_h ∧
      (fun z ↦ P.eval z) =ᶠ[nhds z₀] fun z ↦ (z - z₀) ^ h * g z := by
    refine ⟨fun z ↦ Q.eval z, AnalyticOnNhd.eval_polynomial Q z₀ (Set.mem_univ z₀),
      ha_h_eq.symm, Filter.Eventually.of_forall fun z ↦ ?_⟩
    have hval := congrArg (fun r : ℂ[X] ↦ r.eval z) hQ_eq
    simpa [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using hval
  have hbase := lemma_4_1 hR ha_h_ne hf hlocal
  have hsum_eq :
      (∑ᶠ u ∈ Metric.closedBall z₀ R \ {z₀},
        (MeromorphicOn.divisor (fun z ↦ P.eval z) (Metric.closedBall z₀ R) u : ℝ) *
          Real.log (R / ‖u - z₀‖)) =
      ∑ᶠ u ∈ Metric.closedBall z₀ R \ {z₀},
        (P.rootMultiplicity u : ℝ) * Real.log (R / ‖u - z₀‖) := by
    refine finsum_congr fun u ↦ ?_
    by_cases hu : u ∈ Metric.closedBall z₀ R \ {z₀}
    · simp only [hu, finsum_true]
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu.1]
      obtain ⟨R₀, hR₀_eq, hR₀_not_dvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP u
      have hR₀u : R₀.eval u ≠ 0 := fun h0 ↦ hR₀_not_dvd (dvd_iff_isRoot.mpr h0)
      have hord : analyticOrderAt (fun z ↦ P.eval z) u = (P.rootMultiplicity u : ℕ∞) := by
        refine (hf u hu.1).analyticOrderAt_eq_natCast.mpr ⟨fun z ↦ R₀.eval z,
          AnalyticOnNhd.eval_polynomial R₀ u (Set.mem_univ u), hR₀u,
          Filter.Eventually.of_forall fun z ↦ ?_⟩
        have hval := congrArg (fun r : ℂ[X] ↦ r.eval z) hR₀_eq
        simpa [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using hval
      rw [hord]
      rfl
    · simp [hu]
  rw [hsum_eq] at hbase
  exact hbase

end Papers.arxiv_2409_09553
