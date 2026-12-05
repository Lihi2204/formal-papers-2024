module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06068.DiskUnionAreaProof

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Wedge Lower Bound for Sniping Configurations

Proves the pairwise wedge area lower bound
`(π / 3 + √3 / 2) * ∑ i, ‖r i‖ ^ 2 ≤ diskUnionVol r` for any `n`-point sniping configuration
`r : Fin n → ℝ²` (`∀ i, 0 < ‖r i‖` and `max ‖r i‖ ‖r j‖ < dist (r i) (r j)` for `i ≠ j`), along
with its `n = 5` specialization for the five-snipers problem.

## Main declarations

* `Papers.«arxiv-2409.06068».sum_mul_le_diskUnionVol_of_sniping`.
* `Papers.«arxiv-2409.06068».five_snipers_area_lower_bound`.

## Source correspondence

* `main.tex`, Section 4 and Table 3 (pairwise angular-wedge lower
  bound used to separate `\smallint(\mathsf{I},\mathsf{I},\mathsf{I},\mathsf{I},\mathsf{II})`
  from `c_5`).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open EuclideanGeometry MeasureTheory Metric Set
open scoped Real InnerProductSpace

section WedgeLowerBound

private lemma exists_unitDir_angle (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ ψ : ℝ, v = ‖v‖ • unitDir ψ := by
  refine ⟨Real.arctan2 (v 1) (v 0), ?_⟩
  have hnorm : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [sq]
  ext i
  fin_cases i
  · change v.ofLp 0 = (‖v‖ • unitDir (Real.arctan2 (v 1) (v 0))).ofLp 0
    rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, hnorm, Real.norm_mul_cos_arctan2]
  · change v.ofLp 1 = (‖v‖ • unitDir (Real.arctan2 (v 1) (v 0))).ofLp 1
    rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, hnorm, Real.norm_mul_sin_arctan2]

private lemma intervalIntegrable_ite_cos (R ψ a b : ℝ) :
    IntervalIntegrable
      (fun φ : ℝ ↦ if Real.cos (Real.pi / 6) < Real.cos (φ - ψ) then
        2 * R ^ 2 * Real.cos (φ - ψ) ^ 2 else 0)
      volume a b := by
  let g : ℝ → ℝ := fun φ ↦
    if Real.cos (Real.pi / 6) < Real.cos (φ - ψ) then 2 * R ^ 2 * Real.cos (φ - ψ) ^ 2 else 0
  have hmeas : AEStronglyMeasurable g volume := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable
    · exact measurable_const.mul
        ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable.pow_const 2)
  have hbd : ∀ φ : ℝ, ‖g φ‖ ≤ 2 * R ^ 2 := fun φ ↦ by
    dsimp only [g]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg R, Real.cos_sq_le_one (φ - ψ)]
    · simp [mul_nonneg zero_le_two (sq_nonneg R)]
  have hIoc : ∀ x y : ℝ, IntegrableOn g (Set.Ioc x y) volume := fun x y ↦
    ((continuous_const (y := 2 * R ^ 2)).integrableOn_Ioc).mono' hmeas.restrict
      (ae_of_all _ fun φ ↦ hbd φ)
  exact ⟨hIoc a b, hIoc b a⟩

private lemma integral_ite_cos_wedge (R ψ : ℝ) :
    ∫ φ in (ψ - Real.pi)..(ψ + Real.pi),
      (if Real.cos (Real.pi / 6) < Real.cos (φ - ψ) then
        2 * R ^ 2 * Real.cos (φ - ψ) ^ 2 else 0) =
      (Real.pi / 3 + Real.sqrt 3 / 2) * R ^ 2 := by
  let g : ℝ → ℝ := fun φ ↦
    if Real.cos (Real.pi / 6) < Real.cos (φ - ψ) then 2 * R ^ 2 * Real.cos (φ - ψ) ^ 2 else 0
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := intervalIntegrable_ite_cos R ψ
  have hsplit1 : ∫ φ in (ψ - Real.pi)..(ψ + Real.pi), g φ =
      (∫ φ in (ψ - Real.pi)..(ψ - Real.pi / 6), g φ) +
        ∫ φ in (ψ - Real.pi / 6)..(ψ + Real.pi), g φ :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hsplit2 : ∫ φ in (ψ - Real.pi / 6)..(ψ + Real.pi), g φ =
      (∫ φ in (ψ - Real.pi / 6)..(ψ + Real.pi / 6), g φ) +
        ∫ φ in (ψ + Real.pi / 6)..(ψ + Real.pi), g φ :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hleft : ∫ φ in (ψ - Real.pi)..(ψ - Real.pi / 6), g φ = 0 := by
    have hcongr : ∫ φ in (ψ - Real.pi)..(ψ - Real.pi / 6), g φ =
        ∫ φ in (ψ - Real.pi)..(ψ - Real.pi / 6), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.mem_Icc] at hφ
      have hle : Real.cos (φ - ψ) ≤ Real.cos (Real.pi / 6) := by
        rw [← Real.cos_neg (φ - ψ)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ (by linarith [hφ.2])
      dsimp only [g]
      simp only [not_lt.mpr hle, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ φ in (ψ + Real.pi / 6)..(ψ + Real.pi), g φ = 0 := by
    have hcongr : ∫ φ in (ψ + Real.pi / 6)..(ψ + Real.pi), g φ =
        ∫ φ in (ψ + Real.pi / 6)..(ψ + Real.pi), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.mem_Icc] at hφ
      have hle : Real.cos (φ - ψ) ≤ Real.cos (Real.pi / 6) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ (by linarith [hφ.1])
      dsimp only [g]
      simp only [not_lt.mpr hle, ↓reduceIte]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : ∫ φ in (ψ - Real.pi / 6)..(ψ + Real.pi / 6), g φ =
      ∫ φ in (ψ - Real.pi / 6)..(ψ + Real.pi / 6), 2 * R ^ 2 * Real.cos (φ - ψ) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ φ ∂volume, φ ≠ ψ + Real.pi / 6 :=
      ae_iff.mpr (by simp)
    filter_upwards [hne] with φ hφne hφ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos]), Set.mem_Ioc] at hφ
    have hφ_lt : φ < ψ + Real.pi / 6 := lt_of_le_of_ne hφ.2 hφne
    have habs : |φ - ψ| < Real.pi / 6 := abs_lt.mpr ⟨by linarith [hφ.1], by linarith⟩
    have hcos_gt : Real.cos (Real.pi / 6) < Real.cos (φ - ψ) := by
      rw [← Real.cos_abs (φ - ψ)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
    dsimp only [g]
    simp only [hcos_gt, ↓reduceIte]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun φ ↦ 2 * R ^ 2 * Real.cos φ ^ 2) ψ (a := ψ - Real.pi / 6) (b := ψ + Real.pi / 6)
  have ha_eq : (ψ - Real.pi / 6) - ψ = -Real.pi / 6 := by ring
  have hb_eq : (ψ + Real.pi / 6) - ψ = Real.pi / 6 := by ring
  rw [ha_eq, hb_eq] at hshift
  have hfun : (fun φ : ℝ ↦ 2 * R ^ 2 * Real.cos φ ^ 2) =
      fun φ ↦ R ^ 2 * (1 + Real.cos (2 * φ)) := by
    ext φ
    rw [Real.cos_two_mul]
    have h := Real.cos_sq_add_sin_sq φ
    nlinarith
  have hadd : ∫ φ in (-Real.pi / 6)..(Real.pi / 6), (1 + Real.cos (2 * φ)) =
      (∫ φ in (-Real.pi / 6)..(Real.pi / 6), (1 : ℝ)) +
        ∫ φ in (-Real.pi / 6)..(Real.pi / 6), Real.cos (2 * φ) :=
    intervalIntegral.integral_add intervalIntegrable_const
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hcomp : ∫ φ in (-Real.pi / 6)..(Real.pi / 6), Real.cos (2 * φ) =
      (Real.sin (Real.pi / 3) - Real.sin (-(Real.pi / 3))) / 2 := by
    have h := intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) two_ne_zero
      (a := -Real.pi / 6) (b := Real.pi / 6)
    rw [integral_cos, smul_eq_mul] at h
    have h1 : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
    have h2 : 2 * (-Real.pi / 6) = -(Real.pi / 3) := by ring
    rw [h1, h2] at h
    linarith
  rw [hsplit1, hsplit2, hleft, hright, zero_add, add_zero, hmid, hshift, hfun,
    intervalIntegral.integral_const_mul, hadd, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, hcomp, Real.sin_neg, Real.sin_pi_div_three]
  ring

/-- General wedge lower bound for any `n`-point sniping configuration `r : Fin n → ℝ²`
(`∀ i, 0 < ‖r i‖` and pairwise `max ‖r i‖ ‖r j‖ < dist (r i) (r j)`):
`(π / 3 + √3 / 2) * ∑ i, ‖r i‖ ^ 2 ≤ diskUnionVol r`. -/
theorem sum_mul_le_diskUnionVol_of_sniping {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2))
    (hr : ∀ i, 0 < ‖r i‖)
    (hsnipe : ∀ i j : Fin n, i ≠ j → max ‖r i‖ ‖r j‖ < dist (r i) (r j)) :
    (Real.pi / 3 + Real.sqrt 3 / 2) * ∑ i : Fin n, ‖r i‖ ^ 2 ≤ diskUnionVol r := by
  choose ψ hψ using fun i ↦ exists_unitDir_angle (r i)
  have hcos_lt : ∀ i j : Fin n, i ≠ j → Real.cos (ψ i - ψ j) < 1 / 2 := fun i j hij ↦
    cos_sub_lt_half_of_sniping (hr i) (hr j) (hψ i) (hψ j) (hsnipe i j hij)
  let g : Fin n → ℝ → ℝ := fun i φ ↦
    if Real.cos (Real.pi / 6) < Real.cos (φ - ψ i) then
      2 * ‖r i‖ ^ 2 * Real.cos (φ - ψ i) ^ 2
    else 0
  have hdisj : ∀ i j : Fin n, i ≠ j → ∀ φ : ℝ,
      ¬ (Real.cos (Real.pi / 6) < Real.cos (φ - ψ i) ∧
        Real.cos (Real.pi / 6) < Real.cos (φ - ψ j)) := by
    intro i j hij φ ⟨hi, hj⟩
    rw [Real.cos_pi_div_six] at hi hj
    have hsi : Real.sin (φ - ψ i) ^ 2 < 1 / 4 := by
      have hsq := Real.cos_sq_add_sin_sq (φ - ψ i)
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hsj : Real.sin (φ - ψ j) ^ 2 < 1 / 4 := by
      have hsq := Real.cos_sq_add_sin_sq (φ - ψ j)
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hprod_sin : -(1 / 4 : ℝ) < Real.sin (φ - ψ i) * Real.sin (φ - ψ j) := by
      have habs : |Real.sin (φ - ψ i) * Real.sin (φ - ψ j)| < 1 / 4 := by
        rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs, mul_pow]
        nlinarith [sq_nonneg (Real.sin (φ - ψ i)), sq_nonneg (Real.sin (φ - ψ j))]
      exact (abs_lt.mp habs).1
    have hcos_prod : 3 / 4 < Real.cos (φ - ψ i) * Real.cos (φ - ψ j) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hcos_ij : 1 / 2 < Real.cos (ψ i - ψ j) := by
      rw [show ψ i - ψ j = (φ - ψ j) - (φ - ψ i) by ring, Real.cos_sub]
      linarith
    linarith [hcos_lt i j hij]
  have hpt : ∀ φ : ℝ, ∑ i : Fin n, g i φ ≤ (maxRayBound r φ) ^ 2 / 2 := by
    intro φ
    by_cases hex : ∃ i : Fin n, Real.cos (Real.pi / 6) < Real.cos (φ - ψ i)
    · rcases hex with ⟨i, hi⟩
      have hsum_eq : ∑ j : Fin n, g j φ = g i φ := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)
        have hnot : ¬ Real.cos (Real.pi / 6) < Real.cos (φ - ψ j) := fun hj ↦
          hdisj i j hji.symm φ ⟨hi, hj⟩
        dsimp only [g]
        simp only [hnot, ↓reduceIte]
      rw [hsum_eq]
      dsimp only [g]
      simp only [hi, ↓reduceIte]
      have hcos_pos : 0 < Real.cos (φ - ψ i) :=
        lt_trans
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hi
      have hbd : 2 * ‖r i‖ * Real.cos (φ - ψ i) ≤ maxRayBound r φ := by
        have h1 := two_mul_inner_le_maxRayBound r φ i
        have h2 : 2 * ⟪unitDir φ, r i⟫_ℝ = 2 * ‖r i‖ * Real.cos (φ - ψ i) := by
          conv_lhs => rw [hψ i]
          rw [inner_smul_right, inner_unitDir_unitDir]
          ring
        linarith
      have hsq : (2 * ‖r i‖ * Real.cos (φ - ψ i)) ^ 2 ≤ (maxRayBound r φ) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (mul_nonneg zero_le_two (hr i).le) hcos_pos.le)
          (maxRayBound_nonneg r φ)).mpr hbd
      linarith
    · push Not at hex
      have hzero : ∑ i : Fin n, g i φ = 0 := Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [g]
        simp only [not_lt.mpr (hex i), ↓reduceIte]
      rw [hzero]
      positivity
  have hg_int : ∀ i : Fin n, IntervalIntegrable (g i) volume (-Real.pi) Real.pi := fun i ↦
    intervalIntegrable_ite_cos ‖r i‖ (ψ i) (-Real.pi) Real.pi
  have hf_int : IntervalIntegrable (fun φ ↦ (maxRayBound r φ) ^ 2 / 2)
      volume (-Real.pi) Real.pi :=
    (((continuous_maxRayBound r).pow 2).div_const 2).intervalIntegrable _ _
  have hsum_int : ∀ s : Finset (Fin n),
      IntervalIntegrable (fun φ ↦ ∑ i ∈ s, g i φ) volume (-Real.pi) Real.pi ∧
        ∫ φ in -Real.pi..Real.pi, ∑ i ∈ s, g i φ =
          ∑ i ∈ s, ∫ φ in -Real.pi..Real.pi, g i φ := by
    intro s
    refine Finset.induction_on s ⟨by simp, by simp⟩ ?_
    intro a s ha ⟨ih_int, ih_eq⟩
    have hins : (fun φ ↦ ∑ i ∈ insert a s, g i φ) = fun φ ↦ g a φ + ∑ i ∈ s, g i φ := by
      ext φ; exact Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [hins]
      exact (hg_int a).add ih_int
    · rw [hins, intervalIntegral.integral_add (hg_int a) ih_int, ih_eq, Finset.sum_insert ha]
  have hmono : ∑ i : Fin n, ∫ φ in -Real.pi..Real.pi, g i φ ≤ diskUnionVol r := by
    rw [← (hsum_int Finset.univ).2, diskUnionVol_eq_integral]
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hsum_int Finset.univ).1 hf_int fun φ _ ↦ hpt φ
  have hterm : ∀ i : Fin n, ∫ φ in -Real.pi..Real.pi, g i φ =
      (Real.pi / 3 + Real.sqrt 3 / 2) * ‖r i‖ ^ 2 := by
    intro i
    have hper : Function.Periodic (g i) (2 * Real.pi) := fun φ ↦ by
      dsimp only [g]
      simp [show φ + 2 * Real.pi - ψ i = (φ - ψ i) + 2 * Real.pi by ring]
    have hsh := hper.intervalIntegral_add_eq (-Real.pi) (ψ i - Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show ψ i - Real.pi + 2 * Real.pi = ψ i + Real.pi by ring] at hsh
    rw [hsh]
    exact integral_ite_cos_wedge ‖r i‖ (ψ i)
  calc (Real.pi / 3 + Real.sqrt 3 / 2) * ∑ i : Fin n, ‖r i‖ ^ 2
      = ∑ i : Fin n, (Real.pi / 3 + Real.sqrt 3 / 2) * ‖r i‖ ^ 2 := Finset.mul_sum _ _ _
    _ = ∑ i : Fin n, ∫ φ in -Real.pi..Real.pi, g i φ :=
        Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
    _ ≤ diskUnionVol r := hmono

/-- Five-sniper specialization of `sum_mul_le_diskUnionVol_of_sniping`. -/
theorem five_snipers_area_lower_bound (r : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hr : ∀ i, 0 < ‖r i‖)
    (hsnipe : ∀ i j : Fin 5, i ≠ j → max ‖r i‖ ‖r j‖ < dist (r i) (r j)) :
    (Real.pi / 3 + Real.sqrt 3 / 2) * ∑ i : Fin 5, ‖r i‖ ^ 2 ≤ diskUnionVol r :=
  sum_mul_le_diskUnionVol_of_sniping r hr hsnipe

end WedgeLowerBound

end Papers.arxiv_2409_06068
