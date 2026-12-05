/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06903.Basic

import Papers.arxiv_2407_06903.HittingRecurrence
import Papers.arxiv_2407_06903.ParitySplitting

/-!
# Parity Relations for Skip-Free Left-Continuous Random Walks (`arXiv:2407.06903`)

Formalization of the odd hitting-time and odd return-time probability relations from Section 3 of
Timo Vilkas, *Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, lines 221–274, `arXiv:2407.06903`):

* Upper bound `tauProb < 1` and denominator positivity `0 < 1 - tauProb * (1 - tauOddProb)`;
* First-step conditioning expansions for `rhoProb * rhoOddProb` and `rhoOddProb`;
* Lower bound `1 / 2 < rhoOddProb` and the generating-function identity
  `stepGenFun P (X 0) (rhoProb * (1 - 2 * rhoOddProb)) = -1`;
* Closed-form formula for `tauOddProb` and the bundled `theorem_skipfree`.

## Main declarations

* `tauProb_lt_one`, `one_sub_tauProb_mul_one_sub_tauOddProb_pos`
* `rhoProb_mul_rhoOddProb_eq_tsum`, `rhoOddProb_eq_tsum`
* `rhoOddProb_gt_half`, `stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one`
* `tauOddProb_eq`, `theorem_skipfree`

## Source correspondence

* Theorem `\label{skipfree}` (`left-continuous_RW.tex`, lines 221–274):
  `rhoOddProb_eq_tsum`, `rhoOddProb_gt_half`,
  `stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one`, `tauOddProb_eq`, `theorem_skipfree`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal ProbabilityTheory

section Helpers

private lemma walkLaw_data_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    IsProbabilityMeasure (P.map (X 0)) ∧
      (∀ n, HasLaw (X n) (P.map (X 0)) P) ∧
      (∀ᵐ m ∂P.map (X 0), (-1 : ℤ) ≤ m) := by
  have hprobP := hindep.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 hprobP
  have hlaw : ∀ n, HasLaw (X n) (P.map (X 0)) P :=
    fun n ↦ ⟨(hXm n).aemeasurable, (hident n).map_eq⟩
  have hμ_lc : ∀ᵐ m ∂P.map (X 0), (-1 : ℤ) ≤ m := by
    rw [ae_iff, Measure.map_apply (hXm 0) MeasurableSet.of_discrete]
    exact ae_iff.1 hlc
  exact ⟨hμ_prob, hlaw, hμ_lc⟩

private lemma withTop_some_eq_natCast (n : ℕ) :
    (WithTop.some n : WithTop ℕ) = (n : WithTop ℕ) := rfl

private lemma measurableSet_withTop_isEvenTime : MeasurableSet {t : WithTop ℕ | IsEvenTime t} :=
  MeasurableSet.of_discrete

private lemma measurableSet_withTop_isOddTime : MeasurableSet {t : WithTop ℕ | IsOddTime t} :=
  MeasurableSet.of_discrete

private lemma measurableSet_coord_hittingNegOne_ne_top :
    MeasurableSet {w : ℕ → ℤ | hittingNegOne (fun n x ↦ x n) w ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma measurableSet_coord_isEvenTime_hittingNegOne :
    MeasurableSet {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} :=
  measurableSet_withTop_isEvenTime.preimage
    (measurable_hittingNegOne fun n ↦ measurable_pi_apply n)

private lemma measurableSet_coord_returnZeroPos_lt_hittingNegOne :
    MeasurableSet {w : ℕ → ℤ |
      returnZeroPos (fun n x ↦ x n) w < hittingNegOne (fun n x ↦ x n) w} := by
  have hlt : MeasurableSet {p : WithTop ℕ × WithTop ℕ | p.1 < p.2} :=
    MeasurableSet.of_discrete
  exact hlt.preimage
    ((measurable_returnZeroPos fun n ↦ measurable_pi_apply n).prodMk
      (measurable_hittingNegOne fun n ↦ measurable_pi_apply n))

private lemma cond_real_mul_measureReal {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {A B : Set α} (hA : MeasurableSet A) :
    ν.real A * (ν[|A]).real B = ν.real (A ∩ B) := by
  have hmul := ProbabilityTheory.cond_mul_eq_inter' hA (measure_ne_top ν A) B
  have hto := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_mul, mul_comm] at hto
  simpa only [measureReal_def] using hto

private lemma isOddTime_subset_ne_top {α : Type*} (f : α → WithTop ℕ) :
    {x | IsOddTime (f x)} ⊆ {x | f x ≠ ⊤} := by
  intro x hx htop
  simp only [Set.mem_ofPred_eq] at hx htop
  rw [htop, isOddTime_top] at hx
  exact hx

private lemma isEvenTime_ne_top {t : WithTop ℕ} (ht : IsEvenTime t) : t ≠ ⊤ := by
  intro htop
  rw [htop, isEvenTime_top] at ht
  exact ht

private lemma hittingNegOne_coord_eq_one_add_shift {w : ℕ → ℤ} (hw0 : w 0 ≠ -1) :
    hittingNegOne (fun n x ↦ x n) w =
      (1 : WithTop ℕ) + hittingNegOne (fun n x ↦ x n) (shift ℤ w) := by
  rw [hittingNegOne_def]
  cases hu : hittingAfter (fun n x ↦ x n) {(-1 : ℤ)} 0 (shift ℤ w) with
  | top =>
    rw [WithTop.add_top, hittingAfter_eq_top_iff]
    intro j _
    cases j with
    | zero => simpa using hw0
    | succ m =>
      have htop := hittingAfter_eq_top_iff.1 hu m (Nat.zero_le m)
      simpa [shift_apply] using htop
  | coe m =>
    have hwm : w (m + 1) = -1 := by
      have hmem := hittingAfter_mem_set_of_ne_top (hu ▸ WithTop.coe_ne_top)
      have huntop : (WithTop.some m : WithTop ℕ).untopA = m := rfl
      rw [hu, huntop] at hmem
      simpa [shift_apply] using hmem
    have hle : hittingAfter (fun n x ↦ x n) {(-1 : ℤ)} 0 w ≤ ((1 + m : ℕ) : WithTop ℕ) := by
      rw [← withTop_some_eq_natCast]
      exact hittingAfter_le_of_mem (Nat.zero_le _) (by simpa [Nat.add_comm] using hwm)
    have hsum : (1 : WithTop ℕ) + (WithTop.some m : WithTop ℕ) = ((1 + m : ℕ) : WithTop ℕ) := by
      rw [withTop_some_eq_natCast]
      norm_cast
    rw [hsum]
    refine le_antisymm hle ?_
    rw [← not_lt]
    intro hlt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    have hwr : w r = -1 := by
      have hmem := hittingAfter_mem_set_of_ne_top (ne_top_of_lt hlt)
      rw [← hr] at hmem
      change w r ∈ ({(-1 : ℤ)} : Set ℤ) at hmem
      simpa using hmem
    have hr_lt : r < 1 + m := Nat.cast_lt.1 (hr ▸ hlt)
    cases r with
    | zero => exact hw0 hwr
    | succ j =>
      have hle_j : hittingAfter (fun n x ↦ x n) {(-1 : ℤ)} 0 (shift ℤ w) ≤ (j : WithTop ℕ) := by
        rw [← withTop_some_eq_natCast]
        exact hittingAfter_le_of_mem (Nat.zero_le j) (by simpa [shift_apply] using hwr)
      rw [hu] at hle_j
      have hmj : m ≤ j := Nat.cast_le.1 hle_j
      omega

private lemma walkLaw_sub_one_isEvenTime_hittingNegOne (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, (-1 : ℤ) ≤ x) (k : ℕ) :
    (walkLaw μ ((k : ℤ) - 1)).real
        {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} =
      (rhoProb (walkLaw μ 0) (fun n x ↦ x n) ^ k / 2) *
        (1 + (1 - 2 * rhoOddProb (walkLaw μ 0) (fun n x ↦ x n)) ^ k) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, pow_zero, walkLaw_neg_one_isEvenTime_hittingNegOne]
    ring
  | succ m =>
    have heq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [heq]
    exact walkLaw_isEvenTime_hittingNegOne hμ m

private lemma summable_stepProb_mul_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℤ} (hY : Measurable Y) {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : |x| ≤ 1) :
    Summable (fun k : ℕ ↦ stepProb P Y k * x ^ k) := by
  have hs := (summable_stepProb_mul_zpow (P := P) hY hx0 hx1).comp_injective Nat.succ_injective
  refine hs.congr fun k ↦ ?_
  simp [Function.comp_apply, zpow_natCast]

private lemma tsum_stepProb_mul_pow_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℤ} (hY : Measurable Y) {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : |x| ≤ 1) :
    ∑' k : ℕ, stepProb P Y k * x ^ k = stepGenFun P Y x - stepProb P Y (-1) / x := by
  linarith [stepGenFun_eq_div_add_tsum (P := P) hY hx0 hx1]

end Helpers

section BoundsAndConditioning

/-- For a left-continuous, non-monotonic random walk with positive drift, `τ = P(T₀⁺ < T₋₁) < 1`.
-/
theorem tauProb_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    tauProb P (walkSum X) < 1 := by
  have hprob := hindep.isProbabilityMeasure
  have hp : 0 < stepProb P (X 0) (-1) := (stepProb_neg_one_pos_iff (hXm 0) hlc).2 hnm
  have hrho_pos : 0 < rhoProb P (walkSum X) :=
    (lemma_rhorec hXm hindep hident hlc hnm hdrift).1
  have htau := (lemma_calc_b hXm hindep hident hlc hnm hdrift).2
  have hdiv_pos : 0 < stepProb P (X 0) (-1) / rhoProb P (walkSum X) := div_pos hp hrho_pos
  linarith

/-- For a left-continuous, non-monotonic random walk with positive drift, the denominator
`1 - τ * (1 - τ_odd)` is strictly positive. -/
theorem one_sub_tauProb_mul_one_sub_tauOddProb_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    0 < 1 - tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) := by
  have htau_nn : 0 ≤ tauProb P (walkSum X) := tauProb_nonneg P (walkSum X)
  have htau_lt : tauProb P (walkSum X) < 1 := tauProb_lt_one hXm hindep hident hlc hnm hdrift
  have hodd_nn : 0 ≤ tauOddProb P (walkSum X) := tauOddProb_nonneg P (walkSum X)
  have hmul : tauProb P (walkSum X) * (1 - tauOddProb P (walkSum X)) ≤
      tauProb P (walkSum X) :=
    mul_le_of_le_one_right htau_nn (by linarith)
  linarith

/-- First-step conditioning expansion for `ρ * ρ_odd` for any left-continuous i.i.d. random walk.
-/
theorem rhoProb_mul_rhoOddProb_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    rhoProb P (walkSum X) * rhoOddProb P (walkSum X) =
      ∑' k : ℕ, stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ k *
        ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2) := by
  have hprob := hindep.isProbabilityMeasure
  obtain ⟨hμ_prob, hlaw, hμ_lc⟩ := walkLaw_data_of_iid hXm hindep hident hlc
  let μ := P.map (X 0)
  let coord : ℕ → (ℕ → ℤ) → ℤ := fun n x ↦ x n
  let F : Set (ℕ → ℤ) := {w | hittingNegOne coord w ≠ ⊤}
  let E : Set (ℕ → ℤ) := {w | IsEvenTime (hittingNegOne coord w)}
  let O : Set (ℕ → ℤ) := {w | IsOddTime (hittingNegOne coord w)}
  have hsum_law := walkSum_hasLaw_walkLaw hXm hindep hlaw
  have hrho_eq : rhoProb P (walkSum X) = rhoProb (walkLaw μ 0) coord :=
    rhoProb_eq_of_hasLaw hsum_law
  have hrho_odd_eq : rhoOddProb P (walkSum X) = rhoOddProb (walkLaw μ 0) coord :=
    rhoOddProb_eq_of_hasLaw hsum_law
  have hmul := cond_real_mul_measureReal (walkLaw μ 0) (B := O)
    measurableSet_coord_hittingNegOne_ne_top
  have hFO : F ∩ O = O := Set.inter_eq_right.2 (isOddTime_subset_ne_top _)
  rw [hFO, ← rhoProb_def, ← rhoOddProb_def] at hmul
  have hae : O =ᵐ[walkLaw μ 0] shift ℤ ⁻¹' E := by
    filter_upwards [walkLaw_ae_apply_zero μ 0] with w hw0
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, O, E]
    have hhw : hittingNegOne coord w =
        (1 : WithTop ℕ) + hittingNegOne coord (shift ℤ w) :=
      hittingNegOne_coord_eq_one_add_shift (by omega : w 0 ≠ -1)
    rw [hhw, ← Nat.cast_one (R := WithTop ℕ), isOddTime_coe_add]
    have hodd1 : Odd (1 : ℕ) := by decide
    have heven1 : ¬ Even (1 : ℕ) := by decide
    simp [hodd1, heven1]
  have htsum := walkLaw_shift_preimage_eq_tsum_nat μ hμ_lc 0
    measurableSet_coord_isEvenTime_hittingNegOne
  simp only [zero_add] at htsum
  rw [hrho_eq, hrho_odd_eq, hmul, measureReal_congr hae, htsum]
  refine tsum_congr fun k ↦ ?_
  rw [stepProb_eq_measureReal_map (hXm 0).aemeasurable,
    walkLaw_sub_one_isEvenTime_hittingNegOne μ hμ_lc k]
  ring

private lemma summable_rhoOddProb_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    Summable (fun k : ℕ ↦ stepProb P (X 0) ((k : ℤ) - 1) *
      rhoProb P (walkSum X) ^ ((k : ℤ) - 1) *
      ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2)) := by
  have hprob := hindep.isProbabilityMeasure
  obtain ⟨hpos, hlt, _, _⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have hs := summable_stepProb_mul_zpow (P := P) (hXm 0) hpos.ne'
    (abs_le.2 ⟨by linarith, hlt.le⟩)
  have hodd_nn : 0 ≤ rhoOddProb P (walkSum X) := rhoOddProb_nonneg P (walkSum X)
  have hodd_le : rhoOddProb P (walkSum X) ≤ 1 := rhoOddProb_le_one P (walkSum X)
  have hq_abs : |1 - 2 * rhoOddProb P (walkSum X)| ≤ 1 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  refine hs.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · have hpk_nn : 0 ≤ stepProb P (X 0) ((k : ℤ) - 1) *
        rhoProb P (walkSum X) ^ ((k : ℤ) - 1) :=
      mul_nonneg (stepProb_nonneg P (X 0) _) (zpow_nonneg hpos.le _)
    have hpow_abs : |(1 - 2 * rhoOddProb P (walkSum X)) ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hq_abs
    have hpow_lb : -1 ≤ (1 - 2 * rhoOddProb P (walkSum X)) ^ k := (abs_le.1 hpow_abs).1
    exact mul_nonneg hpk_nn (by linarith)
  · have hpk_nn : 0 ≤ stepProb P (X 0) ((k : ℤ) - 1) *
        rhoProb P (walkSum X) ^ ((k : ℤ) - 1) :=
      mul_nonneg (stepProb_nonneg P (X 0) _) (zpow_nonneg hpos.le _)
    have hpow_abs : |(1 - 2 * rhoOddProb P (walkSum X)) ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hq_abs
    have hpow_ub : (1 - 2 * rhoOddProb P (walkSum X)) ^ k ≤ 1 := (abs_le.1 hpow_abs).2
    exact mul_le_of_le_one_right hpk_nn (by linarith)

/-- First-step conditioning formula for `ρ_odd` for a left-continuous, non-monotonic random walk
with positive drift. -/
theorem rhoOddProb_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    rhoOddProb P (walkSum X) =
      ∑' k : ℕ, stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1) *
        ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2) := by
  have hpos := (lemma_rhorec hXm hindep hident hlc hnm hdrift).1
  have hne := hpos.ne'
  have hs := summable_rhoOddProb_tsum hXm hindep hident hlc hnm hdrift
  have hmul := rhoProb_mul_rhoOddProb_eq_tsum hXm hindep hident hlc
  have hpull : rhoProb P (walkSum X) * ∑' k : ℕ,
        stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1) *
          ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2) =
      rhoProb P (walkSum X) * rhoOddProb P (walkSum X) := by
    rw [← hs.tsum_mul_left, hmul]
    refine tsum_congr fun k ↦ ?_
    have hpow : rhoProb P (walkSum X) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1) =
        rhoProb P (walkSum X) ^ k := by
      nth_rw 1 [← zpow_one (rhoProb P (walkSum X))]
      rw [← zpow_add₀ hne]
      simp [zpow_natCast]
    calc
      rhoProb P (walkSum X) * (stepProb P (X 0) ((k : ℤ) - 1) *
          rhoProb P (walkSum X) ^ ((k : ℤ) - 1) *
          ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2))
        = stepProb P (X 0) ((k : ℤ) - 1) *
            (rhoProb P (walkSum X) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1)) *
            ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2) := by ring
      _ = stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ k *
            ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ k) / 2) := by rw [hpow]
  exact (mul_left_cancel₀ hne hpull).symm

end BoundsAndConditioning

section SkipFreeTheorem

/-- Strict lower bound `1 / 2 < ρ_odd` for a left-continuous, non-monotonic random walk with
positive drift. -/
theorem rhoOddProb_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    1 / 2 < rhoOddProb P (walkSum X) := by
  have hprob := hindep.isProbabilityMeasure
  by_contra hle
  rw [not_lt] at hle
  have hq_nn : 0 ≤ 1 - 2 * rhoOddProb P (walkSum X) := by linarith
  obtain ⟨hpos, hlt, _, hgrho⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have hp : 0 < stepProb P (X 0) (-1) := (stepProb_neg_one_pos_iff (hXm 0) hlc).2 hnm
  have hs_f := summable_rhoOddProb_tsum hXm hindep hident hlc hnm hdrift
  have hs_g : Summable (fun k : ℕ ↦
      stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1) / 2) :=
    (summable_stepProb_mul_zpow (P := P) (hXm 0) hpos.ne'
      (abs_le.2 ⟨by linarith, hlt.le⟩)).div_const 2
  have hg_sum : ∑' k : ℕ,
      stepProb P (X 0) ((k : ℤ) - 1) * rhoProb P (walkSum X) ^ ((k : ℤ) - 1) / 2 = 1 / 2 := by
    rw [tsum_div_const, ← stepGenFun_def, hgrho]
  have hf_split := hs_f.tsum_eq_zero_add
  have hg_split := hs_g.tsum_eq_zero_add
  have htail : ∑' m : ℕ, stepProb P (X 0) (((m + 1 : ℕ) : ℤ) - 1) *
        rhoProb P (walkSum X) ^ (((m + 1 : ℕ) : ℤ) - 1) / 2 ≤
      ∑' m : ℕ, stepProb P (X 0) (((m + 1 : ℕ) : ℤ) - 1) *
        rhoProb P (walkSum X) ^ (((m + 1 : ℕ) : ℤ) - 1) *
        ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (m + 1)) / 2) := by
    refine (hs_g.comp_injective Nat.succ_injective).tsum_le_tsum (fun m ↦ ?_)
      (hs_f.comp_injective Nat.succ_injective)
    have hpk_nn : 0 ≤ stepProb P (X 0) (((m + 1 : ℕ) : ℤ) - 1) *
        rhoProb P (walkSum X) ^ (((m + 1 : ℕ) : ℤ) - 1) :=
      mul_nonneg (stepProb_nonneg P (X 0) _) (zpow_nonneg hpos.le _)
    have hpow_nn : 0 ≤ (1 - 2 * rhoOddProb P (walkSum X)) ^ (m + 1) := pow_nonneg hq_nn _
    have hhalf : 1 / 2 ≤ (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (m + 1)) / 2 := by linarith
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hhalf hpk_nn
  have heq_f : rhoOddProb P (walkSum X) = stepProb P (X 0) (-1) / rhoProb P (walkSum X) +
      ∑' m : ℕ, stepProb P (X 0) (((m + 1 : ℕ) : ℤ) - 1) *
        rhoProb P (walkSum X) ^ (((m + 1 : ℕ) : ℤ) - 1) *
        ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (m + 1)) / 2) := by
    have hts := rhoOddProb_eq_tsum hXm hindep hident hlc hnm hdrift
    rw [hf_split] at hts
    have h0 : stepProb P (X 0) (((0 : ℕ) : ℤ) - 1) *
        rhoProb P (walkSum X) ^ (((0 : ℕ) : ℤ) - 1) *
        ((1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ 0) / 2) =
        stepProb P (X 0) (-1) / rhoProb P (walkSum X) := by
      simp only [Nat.cast_zero, zero_sub, zpow_neg_one, pow_zero, div_eq_mul_inv]
      ring_nf
    rwa [h0] at hts
  have heq_g : 1 / 2 = stepProb P (X 0) (-1) / (2 * rhoProb P (walkSum X)) +
      ∑' m : ℕ, stepProb P (X 0) (((m + 1 : ℕ) : ℤ) - 1) *
        rhoProb P (walkSum X) ^ (((m + 1 : ℕ) : ℤ) - 1) / 2 := by
    rw [← hg_sum, hg_split]
    simp [div_eq_mul_inv]
    ring
  have hdouble : stepProb P (X 0) (-1) / rhoProb P (walkSum X) =
      2 * (stepProb P (X 0) (-1) / (2 * rhoProb P (walkSum X))) := by ring
  have hpos_term : 0 < stepProb P (X 0) (-1) / (2 * rhoProb P (walkSum X)) :=
    div_pos hp (by positivity)
  linarith

/-- Evaluating the step generating function at `ρ * (1 - 2 * ρ_odd)` gives `-1`. -/
theorem stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    stepGenFun P (X 0) (rhoProb P (walkSum X) * (1 - 2 * rhoOddProb P (walkSum X))) = -1 := by
  have hprob := hindep.isProbabilityMeasure
  obtain ⟨hpos, hlt, _, hgrho⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have hgt := rhoOddProb_gt_half hXm hindep hident hlc hnm hdrift
  have hle1 := rhoOddProb_le_one P (walkSum X)
  let ρ := rhoProb P (walkSum X)
  let q := 1 - 2 * rhoOddProb P (walkSum X)
  let x := ρ * q
  have hq_neg : q < 0 := by dsimp [q]; linarith
  have hq_ne : q ≠ 0 := hq_neg.ne
  have hq_abs : |q| ≤ 1 := abs_le.2 ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hρ_abs : |ρ| ≤ 1 := abs_le.2 ⟨by dsimp [ρ]; linarith, hlt.le⟩
  have hx_ne : x ≠ 0 := mul_ne_zero hpos.ne' hq_ne
  have hx_abs : |x| ≤ 1 := by
    dsimp [x]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hρ_abs (abs_nonneg q)).trans (by simpa using hq_abs)
  have hs1 := (summable_stepProb_mul_zpow (P := P) (hXm 0) hpos.ne' hρ_abs).div_const 2
  have hs2 := (summable_stepProb_mul_zpow (P := P) (hXm 0) hx_ne hx_abs).mul_left (q / 2)
  have hcond := rhoOddProb_eq_tsum hXm hindep hident hlc hnm hdrift
  have hsplit : ∑' k : ℕ, stepProb P (X 0) ((k : ℤ) - 1) * ρ ^ ((k : ℤ) - 1) *
        ((1 + q ^ k) / 2) =
      stepGenFun P (X 0) ρ / 2 + (q / 2) * stepGenFun P (X 0) x := by
    have hcongr : (fun k : ℕ ↦ stepProb P (X 0) ((k : ℤ) - 1) * ρ ^ ((k : ℤ) - 1) *
          ((1 + q ^ k) / 2)) =
        fun k : ℕ ↦ stepProb P (X 0) ((k : ℤ) - 1) * ρ ^ ((k : ℤ) - 1) / 2 +
          (q / 2) * (stepProb P (X 0) ((k : ℤ) - 1) * x ^ ((k : ℤ) - 1)) := by
      funext k
      have hqk : q ^ k = q * q ^ ((k : ℤ) - 1) := by
        nth_rw 2 [← zpow_one q]
        rw [← zpow_add₀ hq_ne]
        simp [zpow_natCast]
      have hxz : x ^ ((k : ℤ) - 1) = ρ ^ ((k : ℤ) - 1) * q ^ ((k : ℤ) - 1) :=
        mul_zpow ρ q ((k : ℤ) - 1)
      rw [hqk, hxz]
      ring
    rw [hcongr, hs1.tsum_add hs2, tsum_div_const, tsum_mul_left, ← stepGenFun_def,
      ← stepGenFun_def]
  change rhoOddProb P (walkSum X) =
    ∑' k : ℕ, stepProb P (X 0) ((k : ℤ) - 1) * ρ ^ ((k : ℤ) - 1) * ((1 + q ^ k) / 2) at hcond
  rw [hsplit, hgrho] at hcond
  have hmul_eq : q * stepGenFun P (X 0) x = q * (-1) := by
    have h2 : 2 * rhoOddProb P (walkSum X) - 1 = q * stepGenFun P (X 0) x := by linarith
    dsimp [q] at h2 ⊢
    linarith
  exact mul_left_cancel₀ hq_ne hmul_eq

private lemma walkLaw_isEvenTime_hittingAfter_zero_eq (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (m : ℕ) :
    (walkLaw μ (m : ℤ)).real
        {u : ℕ → ℤ | IsEvenTime (hittingAfter (fun n x ↦ x n) {(0 : ℤ)} 0 u)} =
      (walkLaw μ ((m : ℤ) - 1)).real
        {w : ℕ → ℤ | IsEvenTime (hittingNegOne (fun n x ↦ x n) w)} := by
  let coord : ℕ → (ℕ → ℤ) → ℤ := fun n x ↦ x n
  let φ : (ℕ → ℤ) → (ℕ → ℤ) := fun w n ↦ w n + 1
  have hφ : Measurable φ := Measurable.of_eval fun n ↦ (measurable_pi_apply n).add_const 1
  have hmap : (walkLaw μ ((m : ℤ) - 1)).map φ = walkLaw μ (m : ℤ) := by
    simpa [φ] using walkLaw_map_add μ ((m : ℤ) - 1) 1
  have hE0 : MeasurableSet {u : ℕ → ℤ | IsEvenTime (hittingAfter coord {(0 : ℤ)} 0 u)} :=
    measurableSet_withTop_isEvenTime.preimage
      (isStoppingTime_hittingAfter_singleton_piLE (0 : ℤ) 0).measurable'
  have hpre : φ ⁻¹' {u | IsEvenTime (hittingAfter coord {(0 : ℤ)} 0 u)} =
      {w | IsEvenTime (hittingNegOne coord w)} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hshift := hittingAfter_add_const_singleton coord (-1 : ℤ) 1 0 w
    have h0 : (-1 : ℤ) + 1 = 0 := by omega
    rw [h0] at hshift
    change IsEvenTime (hittingAfter (fun n x ↦ x n + 1) {(0 : ℤ)} 0 w) ↔
      IsEvenTime (hittingNegOne coord w)
    rw [hshift, hittingNegOne_def]
  rw [← hmap, map_measureReal_apply hφ hE0, hpre]

private lemma tauProb_mul_tauOddProb_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω) :
    tauProb P (walkSum X) * tauOddProb P (walkSum X) =
      ∑' m : ℕ, stepProb P (X 0) (m : ℤ) *
        ((rhoProb P (walkSum X) ^ m / 2) *
          (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ m)) := by
  have hprob := hindep.isProbabilityMeasure
  obtain ⟨hμ_prob, hlaw, hμ_lc⟩ := walkLaw_data_of_iid hXm hindep hident hlc
  let μ := P.map (X 0)
  let coord : ℕ → (ℕ → ℤ) → ℤ := fun n x ↦ x n
  let F : Set (ℕ → ℤ) := {w | returnZeroPos coord w < hittingNegOne coord w}
  let O : Set (ℕ → ℤ) := {w | IsOddTime (returnZeroPos coord w)}
  let B : Set (ℕ → ℤ) :=
    {u | (0 : ℤ) ≤ u 0 ∧ IsEvenTime (hittingAfter coord {(0 : ℤ)} 0 u)}
  have hB : MeasurableSet B :=
    (measurableSet_Ici.preimage (measurable_pi_apply 0)).inter
      (measurableSet_withTop_isEvenTime.preimage
        (isStoppingTime_hittingAfter_singleton_piLE (0 : ℤ) 0).measurable')
  have hsum_law := walkSum_hasLaw_walkLaw hXm hindep hlaw
  have hrho_eq : rhoProb P (walkSum X) = rhoProb (walkLaw μ 0) coord :=
    rhoProb_eq_of_hasLaw hsum_law
  have hrho_odd_eq : rhoOddProb P (walkSum X) = rhoOddProb (walkLaw μ 0) coord :=
    rhoOddProb_eq_of_hasLaw hsum_law
  have htau_eq : tauProb P (walkSum X) = tauProb (walkLaw μ 0) coord :=
    tauProb_eq_of_hasLaw hsum_law
  have htau_odd_eq : tauOddProb P (walkSum X) = tauOddProb (walkLaw μ 0) coord :=
    tauOddProb_eq_of_hasLaw hsum_law
  have hmul := cond_real_mul_measureReal (walkLaw μ 0) (B := O)
    measurableSet_coord_returnZeroPos_lt_hittingNegOne
  rw [← tauProb_def, ← tauOddProb_def] at hmul
  have hae : F ∩ O =ᵐ[walkLaw μ 0] shift ℤ ⁻¹' B := by
    filter_upwards [walkLaw_ae_apply_zero μ 0, walkLaw_ae_neg_one_le_step hμ_lc 0] with
      w hw0 hstep
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, shift_apply, F, O, B]
    have hret_u : returnZeroPos coord w = returnZeroPos (fun n (_ : Unit) ↦ w n) () := by
      rw [returnZeroPos_def, returnZeroPos_def]
      exact (hittingAfter_const_eq_hittingAfter coord _ _ _).symm
    have hhit_u : hittingNegOne coord w = hittingNegOne (fun n (_ : Unit) ↦ w n) () := by
      rw [hittingNegOne_def, hittingNegOne_def]
      exact (hittingAfter_const_eq_hittingAfter coord _ _ _).symm
    have hshift_u : hittingAfter coord {(0 : ℤ)} 0 (shift ℤ w) =
        hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () := by
      calc
        hittingAfter coord {(0 : ℤ)} 0 (shift ℤ w)
          = hittingAfter (fun n (_ : Unit) ↦ shift ℤ w n) {(0 : ℤ)} 0 () :=
            (hittingAfter_const_eq_hittingAfter coord _ _ _).symm
        _ = hittingAfter (fun n (_ : Unit) ↦ w (n + 1)) {(0 : ℤ)} 0 () := by
            simp only [shift_apply]
    have hodd_iff : IsOddTime (returnZeroPos coord w) ↔
        IsEvenTime (hittingAfter coord {(0 : ℤ)} 0 (shift ℤ w)) := by
      rw [hret_u, returnZeroPos_eq_one_add_hittingAfter_shift w, ← hshift_u,
        ← Nat.cast_one (R := WithTop ℕ), isOddTime_coe_add]
      have hodd1 : Odd (1 : ℕ) := by decide
      have heven1 : ¬ Even (1 : ℕ) := by decide
      simp [hodd1, heven1]
    have hlt_iff : returnZeroPos coord w < hittingNegOne coord w ↔
        0 ≤ w 1 ∧ hittingAfter coord {(0 : ℤ)} 0 (shift ℤ w) ≠ ⊤ := by
      rw [hret_u, hhit_u, returnZeroPos_lt_hittingNegOne_iff_shift hstep hw0, ← hshift_u]
    constructor
    · rintro ⟨hlt_w, hodd_w⟩
      exact ⟨(hlt_iff.1 hlt_w).1, hodd_iff.1 hodd_w⟩
    · rintro ⟨hw1, heven⟩
      exact ⟨hlt_iff.2 ⟨hw1, isEvenTime_ne_top heven⟩, hodd_iff.2 heven⟩
  have hhasSum := hasSum_walkLaw_shift_preimage_nat μ hμ_lc 0 hB
  simp only [zero_add] at hhasSum
  have hterm : ∀ k : ℕ, μ.real {(k : ℤ) - 1} * (walkLaw μ ((k : ℤ) - 1)).real B =
      if k = 0 then 0 else stepProb P (X 0) ((k : ℤ) - 1) *
        ((rhoProb P (walkSum X) ^ (k - 1) / 2) *
          (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k - 1))) := by
    intro k
    cases k with
    | zero =>
      simp only [↓reduceIte]
      have hae_neg : ∀ᵐ u ∂walkLaw μ (-1), u ∉ B := by
        filter_upwards [walkLaw_ae_apply_zero μ (-1)] with u hu0
        simp only [Set.mem_ofPred_eq, not_and, B]
        intro h0
        omega
      have hB0 : walkLaw μ (-1) B = 0 := by
        have hc : B = {u | ¬ u ∉ B} := by ext u; simp
        rw [hc]
        exact ae_iff.1 hae_neg
      simp only [Nat.cast_zero, zero_sub, measureReal_def, hB0, ENNReal.toReal_zero, mul_zero]
    | succ m =>
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hexp]
      have hae_B : B =ᵐ[walkLaw μ (m : ℤ)]
          {u | IsEvenTime (hittingAfter coord {(0 : ℤ)} 0 u)} := by
        filter_upwards [walkLaw_ae_apply_zero μ (m : ℤ)] with u hu0
        simp only [Set.mem_ofPred_eq, B]
        exact and_iff_right (hu0 ▸ Int.natCast_nonneg m)
      have hB_eq : (walkLaw μ (m : ℤ)).real B =
          (walkLaw μ (m : ℤ)).real {u | IsEvenTime (hittingAfter coord {(0 : ℤ)} 0 u)} :=
        congrArg ENNReal.toReal (measure_congr hae_B)
      rw [hB_eq, walkLaw_isEvenTime_hittingAfter_zero_eq μ m,
        walkLaw_sub_one_isEvenTime_hittingNegOne μ hμ_lc m,
        ← hrho_eq, ← hrho_odd_eq, ← stepProb_eq_measureReal_map (hXm 0).aemeasurable]
  have hs_if : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else stepProb P (X 0) ((k : ℤ) - 1) *
        ((rhoProb P (walkSum X) ^ (k - 1) / 2) *
          (1 + (1 - 2 * rhoOddProb P (walkSum X)) ^ (k - 1)))) :=
    hhasSum.summable.congr hterm
  rw [htau_eq, htau_odd_eq, hmul, measureReal_congr hae, ← hhasSum.tsum_eq, tsum_congr hterm,
    hs_if.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
  rw [ite_eq_right (Nat.succ_ne_zero m), hexp, Nat.add_sub_cancel]

/-- Closed-form formula for `τ_odd = P(T₀⁺ is odd ∣ T₀⁺ < T₋₁)` for a left-continuous,
non-monotonic random walk with positive drift. -/
theorem tauOddProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    tauOddProb P (walkSum X) =
      (stepProb P (X 0) (-1) * (1 - rhoOddProb P (walkSum X))) /
        (rhoProb P (walkSum X) * tauProb P (walkSum X) *
          (2 * rhoOddProb P (walkSum X) - 1)) := by
  have hprob := hindep.isProbabilityMeasure
  have hprod_tsum := tauProb_mul_tauOddProb_eq_tsum hXm hindep hident hlc
  obtain ⟨hpos, hlt, _, hgrho⟩ := lemma_rhorec hXm hindep hident hlc hnm hdrift
  have hgt := rhoOddProb_gt_half hXm hindep hident hlc hnm hdrift
  have hle1 := rhoOddProb_le_one P (walkSum X)
  let ρ := rhoProb P (walkSum X)
  let q := 1 - 2 * rhoOddProb P (walkSum X)
  let x := ρ * q
  have hq_neg : q < 0 := by dsimp [q]; linarith
  have hq_ne : q ≠ 0 := hq_neg.ne
  have hq_abs : |q| ≤ 1 := abs_le.2 ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hρ_abs : |ρ| ≤ 1 := abs_le.2 ⟨by dsimp [ρ]; linarith, hlt.le⟩
  have hx_ne : x ≠ 0 := mul_ne_zero hpos.ne' hq_ne
  have hx_abs : |x| ≤ 1 := by
    dsimp [x]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hρ_abs (abs_nonneg q)).trans (by simpa using hq_abs)
  have hs1 := (summable_stepProb_mul_pow (P := P) (hXm 0) hpos.ne' hρ_abs).mul_left (1 / 2 : ℝ)
  have hs2 := (summable_stepProb_mul_pow (P := P) (hXm 0) hx_ne hx_abs).mul_left (1 / 2 : ℝ)
  have hcongr : (fun m : ℕ ↦ stepProb P (X 0) (m : ℤ) * ((ρ ^ m / 2) * (1 + q ^ m))) =
      fun m : ℕ ↦ (1 / 2 : ℝ) * (stepProb P (X 0) (m : ℤ) * ρ ^ m) +
        (1 / 2 : ℝ) * (stepProb P (X 0) (m : ℤ) * x ^ m) := by
    funext m
    have hxm : x ^ m = ρ ^ m * q ^ m := mul_pow ρ q m
    rw [hxm]
    ring
  have hgx := stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one hXm hindep hident hlc hnm hdrift
  have hprod_eval : tauProb P (walkSum X) * tauOddProb P (walkSum X) =
      (1 / 2 : ℝ) * (1 - stepProb P (X 0) (-1) / ρ) +
        (1 / 2 : ℝ) * (-1 - stepProb P (X 0) (-1) / x) := by
    change tauProb P (walkSum X) * tauOddProb P (walkSum X) =
      ∑' m : ℕ, stepProb P (X 0) (m : ℤ) * ((ρ ^ m / 2) * (1 + q ^ m)) at hprod_tsum
    rw [hprod_tsum, hcongr, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
      tsum_stepProb_mul_pow_eq (hXm 0) hpos.ne' hρ_abs,
      tsum_stepProb_mul_pow_eq (hXm 0) hx_ne hx_abs, hgrho]
    change (1 / 2 : ℝ) * (1 - stepProb P (X 0) (-1) / ρ) +
        (1 / 2 : ℝ) * (stepGenFun P (X 0) x - stepProb P (X 0) (-1) / x) =
      (1 / 2 : ℝ) * (1 - stepProb P (X 0) (-1) / ρ) +
        (1 / 2 : ℝ) * (-1 - stepProb P (X 0) (-1) / x)
    rw [hgx]
  have htau_pos := tauProb_pos hXm hindep hident hlc hnm hdrift
  have htau_ne : tauProb P (walkSum X) ≠ 0 := htau_pos.ne'
  have h2q_ne : 2 * rhoOddProb P (walkSum X) - 1 ≠ 0 := by linarith
  have hρ_ne : ρ ≠ 0 := hpos.ne'
  refine eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hρ_ne htau_ne) h2q_ne) ?_
  have hprod_alg : tauProb P (walkSum X) * tauOddProb P (walkSum X) *
        (ρ * (2 * rhoOddProb P (walkSum X) - 1)) =
      stepProb P (X 0) (-1) * (1 - rhoOddProb P (walkSum X)) := by
    have h2q : 2 * rhoOddProb P (walkSum X) - 1 = -q := by dsimp [q]; ring
    have h1q : 1 - rhoOddProb P (walkSum X) = (1 + q) / 2 := by dsimp [q]; ring
    rw [hprod_eval, show x = ρ * q from rfl, h2q, h1q]
    field_simp [hρ_ne, hq_ne]
    ring
  calc
    tauOddProb P (walkSum X) * (ρ * tauProb P (walkSum X) *
        (2 * rhoOddProb P (walkSum X) - 1))
      = tauProb P (walkSum X) * tauOddProb P (walkSum X) *
          (ρ * (2 * rhoOddProb P (walkSum X) - 1)) := by ring
    _ = stepProb P (X 0) (-1) * (1 - rhoOddProb P (walkSum X)) := hprod_alg

/-- Characterization of the odd hitting-time probability `ρ_odd` and odd return-time probability
`τ_odd` for a left-continuous, non-monotonic random walk with positive drift. -/
theorem theorem_skipfree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (hlc : ∀ᵐ ω ∂P, (-1 : ℤ) ≤ X 0 ω)
    (hnm : P {ω | (0 : ℤ) ≤ X 0 ω} < 1) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P) :
    1 / 2 < rhoOddProb P (walkSum X) ∧
      stepGenFun P (X 0) (rhoProb P (walkSum X) * (1 - 2 * rhoOddProb P (walkSum X))) = -1 ∧
      tauOddProb P (walkSum X) =
        (stepProb P (X 0) (-1) * (1 - rhoOddProb P (walkSum X))) /
          (rhoProb P (walkSum X) * tauProb P (walkSum X) *
            (2 * rhoOddProb P (walkSum X) - 1)) :=
  ⟨rhoOddProb_gt_half hXm hindep hident hlc hnm hdrift,
    stepGenFun_rho_mul_one_sub_two_rhoOddProb_eq_neg_one hXm hindep hident hlc hnm hdrift,
    tauOddProb_eq hXm hindep hident hlc hnm hdrift⟩

end SkipFreeTheorem

end Papers.arxiv_2407_06903
