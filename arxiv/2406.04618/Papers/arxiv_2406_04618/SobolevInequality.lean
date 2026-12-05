module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Thompson, "Density estimates and the
   fractional Sobolev inequality for sets of zero $s$-mean curvature", arXiv:2406.04618v2,
   https://arxiv.org/abs/2406.04618, DOI: https://doi.org/10.1007/s00526-025-03137-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
public import PaperLib.Analysis.FractionalSobolev.NonlocalMeanCurvature
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Papers.arxiv_2406_04618.Defs

import PaperLib.Analysis.FractionalSobolev.HypersurfaceLemma
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

/-!
# Fractional Sobolev Inequality on Hypersurfaces with Lower Surface Density Estimates

This module establishes under standard Lean axioms the fractional Sobolev inequality on
Borel-measurable hypersurfaces `M ⊆ EuclideanSpace ℝ (Fin (n + 1))` satisfying a uniform lower
`n`-dimensional Euclidean Hausdorff density bound, and specializes it to reduced boundaries of
sets of locally finite perimeter satisfying a uniform lower perimeter density bound.

## Main declarations (in `namespace Papers.arxiv_2406_04618`)

* `Papers.arxiv_2406_04618.exists_eLpNorm_le_gagliardoSeminorm_of_lowerDensity`: general
  hypersurface fractional Sobolev inequality from local finiteness and a uniform lower `μHE[n]`
  density bound (via Brezis's dyadic level-set decomposition and the discrete Hölder inequality).
* `Papers.arxiv_2406_04618.euclideanHausdorffMeasure_reducedBoundary_inter_ball_eq_perimeter`:
  exact identification `μHE[n] (∂* E ∩ ball x R) = perimeter volume (ball x R) E` for sets of
  locally finite perimeter in `EuclideanSpace ℝ (Fin (n + 1))`.
* `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density` (in
  `Papers.arxiv_2406_04618`): fractional Sobolev inequality on
  `TauCeti.reducedBoundary volume ⊤ E` for essentially bounded a.e.-measurable functions with
  bounded support on `∂* E`.
* `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density_smooth` (in
  `Papers.arxiv_2406_04618`): specialization to `C^∞` compactly supported functions on
  `EuclideanSpace ℝ (Fin (n + 1))`.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`, Section 1, lines 218–238):
  * Fractional Sobolev inequality from lower surface density estimates (with independent fractional
    exponent `s` here corresponding to `α ∈ (0, 1)` in Corollary 1.2):
    `Papers.arxiv_2406_04618.exists_eLpNorm_le_gagliardoSeminorm_of_lowerDensity`,
    `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density`,
    `exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density_smooth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open PaperLib PaperLib.MeasureTheory
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Fractional Sobolev inequality from lower surface density estimates -/

section LowerDensitySobolev

private lemma ofReal_two_zpow_mul (p : ℝ) (k : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) = (2 : ℝ≥0∞) ^ (p * (k : ℝ)) := by
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma two_rpow_neg_tsum_ne_top {p : ℝ} (hp : 0 < p) :
    (∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  exact (tsub_pos_of_lt ((ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top
    (neg_lt_zero.mpr hp)).trans_eq ENNReal.rpow_zero)).ne'

private lemma sum_two_rpow_le_ge (p : ℝ) (k : ℤ) :
    (∑' i : ℤ, if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) =
      ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ k - (m.1 : ℤ))
    (fun _ _ h ↦ Subtype.ext (by dsimp only at h; omega)) (fun i hi ↦ ?_) (fun m ↦ ?_)
  · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    refine ⟨⟨(k - i).toNat, ?_⟩, by dsimp only; omega⟩
    simp only [Function.mem_support, ne_eq]
    exact pow_ne_zero _ (ENNReal.rpow_pos (by positivity) ENNReal.ofNat_ne_top).ne'
  · have hle : k - (m.1 : ℤ) ≤ k := by omega
    simp only [hle, ↓reduceIte, sub_sub_cancel, Int.cast_natCast]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

private lemma exists_measurable_ae_dyadicLayer {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEMeasurable v (μHE[n].restrict M)) :
    ∃ v' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Measurable v' ∧
      μHE[n] {x ∈ M | v x ≠ v' x} = 0 ∧
      (∀ k : ℤ, dyadicLayer M v k =ᵐ[μHE[n]] dyadicLayer M v' k) ∧
      (∀ k : ℤ, MeasurableSet (dyadicLayer M v' k)) ∧
      (∀ i : ℤ, NullMeasurableSet (dyadicSuperlevel M v i) μHE[n]) := by
  obtain ⟨v', hv'_meas, hv_ae⟩ := hv
  have hnull : μHE[n] {x ∈ M | v x ≠ v' x} = 0 := by
    rw [EventuallyEq, ae_iff] at hv_ae
    have heq : {x ∈ M | v x ≠ v' x} = {x | ¬ v x = v' x} ∩ M := by ext x; simp [and_comm]
    rwa [heq, ← Measure.restrict_apply' hM]
  refine ⟨v', hv'_meas, hnull, fun k ↦ ae_eq_set.mpr ⟨?_, ?_⟩, fun k ↦ ?_, fun i ↦ ?_⟩
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
    rw [mem_dyadicLayer] at hx1 hx2; exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
    rw [mem_dyadicLayer] at hx1 hx2; exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩
  · rw [dyadicLayer_def]
    exact hM.inter ((hv'_meas measurableSet_Ioi).inter (hv'_meas measurableSet_Iic))
  · have hS' : MeasurableSet (dyadicSuperlevel M v' i) := by
      rw [dyadicSuperlevel_def]; exact hM.inter (hv'_meas measurableSet_Ioi)
    refine hS'.nullMeasurableSet.congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
      rw [mem_dyadicSuperlevel] at hx1 hx2; exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
      rw [mem_dyadicSuperlevel] at hx1 hx2; exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩

private noncomputable def densityConst (n : ℕ) (s p c₀ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (-p) * (ENNReal.ofReal (2 / c₀)) ^ (-(((n : ℝ) + s * p) / (n : ℝ)))

private lemma densityConst_pos_ne_top {n : ℕ} {s p c₀ : ℝ} (hc₀ : 0 < c₀) :
    0 < densityConst n s p c₀ ∧ densityConst n s p c₀ ≠ ⊤ := by
  have h1 : ENNReal.ofReal (2 / c₀) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact ⟨ENNReal.mul_pos (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h1) ENNReal.ofReal_ne_top).ne',
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
      (ENNReal.rpow_ne_top_of_ne_zero h1 ENNReal.ofReal_ne_top)⟩

private lemma pointwise_lowerDensity_dyadic_bound {n : ℕ} (hn : 0 < n) {s p c₀ : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hc₀ : 0 < c₀)
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    (hdens : ∀ x ∈ M, ∀ R > 0, ENNReal.ofReal (c₀ * R ^ n) ≤ μHE[n] (M ∩ Metric.ball x R))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {k i : ℤ} (hik : i ≤ k) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ dyadicLayer M v k)
    (hS_null : NullMeasurableSet (dyadicSuperlevel M v (i - 1)) μHE[n])
    (ha_ne : dyadicSuperlevelMeasure n M v (i - 1) ≠ 0)
    (ha_lt : dyadicSuperlevelMeasure n M v (i - 1) < ⊤) :
    ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
        (dyadicSuperlevelMeasure n M v (i - 1)) ^ (-(s * p) / (n : ℝ)) ≤
      (densityConst n s p c₀)⁻¹ * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) *
        ∫⁻ y in M, (ENNReal.ofReal |v x - v y|) ^ p /
          (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n] := by
  set a : ℤ → ℝ≥0∞ := dyadicSuperlevelMeasure n M v
  set c₁ : ℝ≥0∞ := densityConst n s p c₀
  obtain ⟨hc1_pos, hc1_top⟩ := densityConst_pos_ne_top (n := n) (s := s) (p := p) hc₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha_pos : 0 < (a (i - 1)).toReal := ENNReal.toReal_pos ha_ne ha_lt.ne
  have ha_eq : ENNReal.ofReal (a (i - 1)).toReal = a (i - 1) := ENNReal.ofReal_toReal ha_lt.ne
  set r : ℝ := (2 * (a (i - 1)).toReal / c₀) ^ (1 / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_rpow (t : ℝ) : (ENNReal.ofReal r) ^ t =
      (ENNReal.ofReal (2 / c₀)) ^ (t / (n : ℝ)) * (a (i - 1)) ^ (t / (n : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hr_pos]; dsimp only [r]
    rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      show 2 * (a (i - 1)).toReal / c₀ = (2 / c₀) * (a (i - 1)).toReal by ring,
      Real.mul_rpow (by positivity) ha_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_pos ha_pos, ha_eq]
  have hcrn : ENNReal.ofReal (c₀ * r ^ n) = 2 * a (i - 1) := by
    have hrn : r ^ n = 2 * (a (i - 1)).toReal / c₀ := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    rw [hrn, mul_div_cancel₀ _ hc₀.ne', ENNReal.ofReal_mul (by positivity), ha_eq]; norm_num
  rw [mem_dyadicLayer] at hx
  set T : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (M \ dyadicSuperlevel M v (i - 1)) ∩ Metric.ball x r
  have hT_ge : a (i - 1) ≤ μHE[n] T := by
    have hcov : M ∩ Metric.ball x r ⊆ T ∪ dyadicSuperlevel M v (i - 1) := fun y hy ↦ by
      by_cases hyA : y ∈ dyadicSuperlevel M v (i - 1)
      · exact Or.inr hyA
      · exact Or.inl ⟨⟨hy.1, hyA⟩, hy.2⟩
    refine (ENNReal.add_le_add_iff_right ha_lt.ne).mp ?_
    calc a (i - 1) + a (i - 1) = 2 * a (i - 1) := (two_mul _).symm
      _ ≤ μHE[n] (M ∩ Metric.ball x r) := hcrn ▸ hdens x hx.1 r hr_pos
      _ ≤ μHE[n] (T ∪ dyadicSuperlevel M v (i - 1)) := measure_mono hcov
      _ ≤ μHE[n] T + μHE[n] (dyadicSuperlevel M v (i - 1)) := measure_union_le _ _
      _ = μHE[n] T + a (i - 1) := by rw [← dyadicSuperlevelMeasure_def]
  have hT_null : NullMeasurableSet T μHE[n] :=
    (hM.nullMeasurableSet.diff hS_null).inter measurableSet_ball.nullMeasurableSet
  set B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
    (ENNReal.ofReal r) ^ (-((n : ℝ) + s * p))
  have hpt_T : ∀ y ∈ T, B ≤ (ENNReal.ofReal |v x - v y|) ^ p /
      (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) := fun y hy ↦ by
    have hy_le : v y ≤ (2 : ℝ) ^ (i - 1) := by
      have hyA := hy.1.2; rw [mem_dyadicSuperlevel] at hyA; push Not at hyA; exact hyA hy.1.1
    have hi1_le : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ (k - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
    have h2k1 : (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
      rw [← two_mul]; conv_lhs => arg 1; rw [← zpow_one (2 : ℝ)]
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    have hdiff : (2 : ℝ) ^ (k - 1) ≤ |v x - v y| :=
      (show (2 : ℝ) ^ (k - 1) ≤ v x - v y by linarith [hx.2.1, hy_le, hi1_le]).trans (le_abs_self _)
    have hpow_eq : (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) =
        (ENNReal.ofReal ((2 : ℝ) ^ (k - 1))) ^ p := by
      rw [ofReal_two_zpow_mul, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast (2 : ℝ) (k - 1),
        ← Real.rpow_mul zero_le_two, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
      congr 1; push_cast; ring
    have hdist : ‖x - y‖ ≤ r := by
      have hball := hy.2; rw [mem_ball, dist_comm, dist_eq_norm] at hball; exact hball.le
    dsimp only [B]; rw [div_eq_mul_inv, hpow_eq, ENNReal.rpow_neg]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiff) hp.le)
      (ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist)
        (by positivity)))
  let F_x := ∫⁻ y in M,
    (ENNReal.ofReal |v x - v y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n]
  have hint_ge : B * a (i - 1) ≤ F_x :=
    calc B * a (i - 1) ≤ B * μHE[n] T := by gcongr
      _ = ∫⁻ _ in T, B ∂μHE[n] := (setLIntegral_const T B).symm
      _ ≤ ∫⁻ y in T, (ENNReal.ofReal |v x - v y|) ^ p /
            (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n] :=
          lintegral_mono_ae ((ae_restrict_mem₀ hT_null).mono hpt_T)
      _ ≤ F_x := lintegral_mono_set fun _ hy ↦ hy.1.1
  have ha_comb : (a (i - 1)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) * a (i - 1) =
      (a (i - 1)) ^ (-(s * p) / (n : ℝ)) := by
    conv_lhs => rhs; rw [← ENNReal.rpow_one (a (i - 1))]
    rw [← ENNReal.rpow_add _ _ ha_ne ha_lt.ne]; congr 1; field_simp [hn_pos.ne']; ring
  have hBa : B * a (i - 1) = c₁ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
      (a (i - 1)) ^ (-(s * p) / (n : ℝ))) := by
    dsimp only [B, c₁, densityConst]
    rw [hr_rpow (-((n : ℝ) + s * p)),
      show -((n : ℝ) + s * p) / (n : ℝ) = -(((n : ℝ) + s * p) / (n : ℝ)) by ring]
    calc _ = (2 : ℝ≥0∞) ^ (-p) * (ENNReal.ofReal (2 / c₀)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
            ((a (i - 1)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) * a (i - 1))) := by ring
      _ = _ := by rw [ha_comb]
  rw [hBa] at hint_ge
  have hk_bound : ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) ≤
      c₁⁻¹ * F_x := by
    calc _ = c₁⁻¹ * (c₁ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
              (a (i - 1)) ^ (-(s * p) / (n : ℝ)))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc1_pos.ne' hc1_top, one_mul]
      _ ≤ c₁⁻¹ * F_x := by gcongr
  have hsplit : (2 : ℝ≥0∞) ^ (p * (i : ℝ)) =
      (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (2 : ℝ≥0∞) ^ (p * (k : ℝ)) := by
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]; congr 1; push_cast; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
      = (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))) := by
        rw [ofReal_two_zpow_mul, hsplit, mul_assoc, ofReal_two_zpow_mul]
    _ ≤ (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (c₁⁻¹ * F_x) := by gcongr
    _ = c₁⁻¹ * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * F_x := by ring

private lemma tsum_dyadic_le_gagliardoEnergy_of_lowerDensity {n : ℕ} (hn : 0 < n) {s p c₀ : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hc₀ : 0 < c₀)
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    (hfin : ∀ R : ℝ, μHE[n] (M ∩ Metric.ball 0 R) < ⊤)
    (hdens : ∀ x ∈ M, ∀ R > 0, ENNReal.ofReal (c₀ * R ^ n) ≤ μHE[n] (M ∩ Metric.ball x R))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : AEMeasurable v (μHE[n].restrict M))
    (hsupp : Bornology.IsBounded (M ∩ {x | 0 < v x})) :
    let a := dyadicSuperlevelMeasure n M v
    let S : ℝ≥0∞ := ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m
    (∑' i : ℤ, if a (i - 1) ≠ 0 then
        ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
      else 0) ≤
      (densityConst n s p c₀)⁻¹ * S * gagliardoEnergy n M s p v := by
  intro a S
  obtain ⟨hc1_pos, _⟩ := densityConst_pos_ne_top (n := n) (s := s) (p := p) hc₀
  have hC_top : (densityConst n s p c₀)⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr hc1_pos).ne
  have hS_top : S ≠ ⊤ := two_rpow_neg_tsum_ne_top hp
  set d : ℤ → ℝ≥0∞ := dyadicLayerMeasure n M v
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x ↦
    ∫⁻ y in M, (ENNReal.ofReal |v x - v y|) ^ p /
      (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n]
  obtain ⟨v', _, _, hD_ae, hD'_meas, hS_null⟩ := exists_measurable_ae_dyadicLayer hM hv
  obtain ⟨R₀, hR₀⟩ := hsupp.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have ha_lt (i : ℤ) : a i < ⊤ := by
    dsimp only [a]; rw [dyadicSuperlevelMeasure_def]
    refine (measure_mono fun x hx ↦ ?_).trans_lt (hfin R₀)
    rw [mem_dyadicSuperlevel] at hx; exact ⟨hx.1, hR₀ ⟨hx.1, (zpow_pos two_pos i).trans hx.2⟩⟩
  have hlayer (k : ℤ) :
      d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        else 0) ≤
        (densityConst n s p c₀)⁻¹ * S * ∫⁻ x in dyadicLayer M v k, F x ∂μHE[n] := by
    have hpt_sum : ∀ x ∈ dyadicLayer M v k,
        (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ≤ (densityConst n s p c₀)⁻¹ * S * F x := fun x hx ↦ by
      have hterm (i : ℤ) :
          (if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ≤ (if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
            ((densityConst n s p c₀)⁻¹ * F x) := by
        by_cases hik : i ≤ k
        · by_cases ha_ne : a (i - 1) ≠ 0
          · simp only [hik, eq_true ha_ne, and_self, ite_true]
            exact (pointwise_lowerDensity_dyadic_bound hn hs hp hc₀ hM hdens hik hx
              (hS_null (i - 1)) ha_ne (ha_lt (i - 1))).trans_eq
              (by rw [mul_comm (densityConst n s p c₀)⁻¹, mul_assoc])
          · simp [hik, ha_ne]
        · simp [hik]
      calc _ ≤ ∑' i : ℤ, (if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
              ((densityConst n s p c₀)⁻¹ * F x) := tsum_le_tsum hterm
        _ = (∑' i : ℤ, if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
              ((densityConst n s p c₀)⁻¹ * F x) := ENNReal.tsum_mul_right
        _ = (densityConst n s p c₀)⁻¹ * S * F x := by
            rw [sum_two_rpow_le_ge p k]; change S * ((densityConst n s p c₀)⁻¹ * F x) = _; ring
    have hDk_null : NullMeasurableSet (dyadicLayer M v k) μHE[n] :=
      (hD'_meas k).nullMeasurableSet.congr (hD_ae k).symm
    have hint : ∫⁻ _ in dyadicLayer M v k,
        (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ∂μHE[n] ≤
        ∫⁻ x in dyadicLayer M v k, (densityConst n s p c₀)⁻¹ * S * F x ∂μHE[n] :=
      lintegral_mono_ae ((ae_restrict_mem₀ hDk_null).mono hpt_sum)
    rwa [setLIntegral_const, ← dyadicLayerMeasure_def, mul_comm _ (d k),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC_top hS_top)] at hint
  have hlhs_eq :
      (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0) =
      ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        else 0) := by
    calc _ = ∑' i : ℤ, ∑' k : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            d k * (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
          else 0 := tsum_congr fun i ↦ by
          by_cases ha_ne : a (i - 1) ≠ 0
          · simp only [eq_true ha_ne, ite_true, and_true]
            have ha_tsum := dyadicSuperlevelMeasure_eq_tsum_dyadicLayerMeasure hM hv i
            change a i = ∑' k : ℤ, if i ≤ k then d k else 0 at ha_tsum
            rw [ha_tsum, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun k ↦ by by_cases hik : i ≤ k <;> simp [hik, mul_comm]
          · simp [ha_ne]
      _ = ∑' k : ℤ, ∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            d k * (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
          else 0 := tsum_comm
      _ = _ := tsum_congr fun k ↦ by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun i ↦ by split_ifs <;> [rfl; exact (mul_zero _).symm]
  have hsum_F : (∑' k : ℤ, ∫⁻ x in dyadicLayer M v k, F x ∂μHE[n]) ≤
      gagliardoEnergy n M s p v := by
    calc _ = ∑' k : ℤ, ∫⁻ x in dyadicLayer M v' k, F x ∂μHE[n] :=
            tsum_congr fun k ↦ setLIntegral_congr (hD_ae k)
      _ = ∫⁻ x in ⋃ k : ℤ, dyadicLayer M v' k, F x ∂μHE[n] :=
            (lintegral_iUnion hD'_meas (dyadicLayer_pairwiseDisjoint _ _) F).symm
      _ ≤ ∫⁻ x in M, F x ∂μHE[n] :=
            lintegral_mono_set (iUnion_subset fun k ↦ dyadicLayer_subset _ _ k)
      _ = gagliardoEnergy n M s p v := (gagliardoEnergy_def _ _ _ _ _).symm
  calc _ = ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) := hlhs_eq
    _ ≤ ∑' k : ℤ, (densityConst n s p c₀)⁻¹ * S * ∫⁻ x in dyadicLayer M v k, F x ∂μHE[n] :=
        tsum_le_tsum hlayer
    _ = (densityConst n s p c₀)⁻¹ * S * ∑' k : ℤ, ∫⁻ x in dyadicLayer M v k, F x ∂μHE[n] :=
        ENNReal.tsum_mul_left
    _ ≤ (densityConst n s p c₀)⁻¹ * S * gagliardoEnergy n M s p v := by gcongr

/-- **Fractional Sobolev inequality on hypersurfaces with a lower surface density bound.**
For `s > 0`, `p > 0`, `s * p < n`, and `c₀ > 0`, there exists a constant `C > 0` depending only on
`n`, `s`, `p`, and `c₀` such that for every Borel-measurable hypersurface
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))` whose `n`-dimensional Euclidean Hausdorff measure `μHE[n]` is
locally finite and satisfies the uniform lower density bound
`ENNReal.ofReal (c₀ * R ^ n) ≤ μHE[n] (M ∩ Metric.ball x R)` for all `x ∈ M` and `R > 0`, and
every `μHE[n].restrict M`-a.e. measurable, essentially bounded function `u` with bounded support on
`M`, the critical `L^{p^*}` norm with `p^* = Real.fractionalSobolevExp n s p` is controlled by
`ENNReal.ofReal C * gagliardoSeminorm n M s p u`. -/
theorem exists_eLpNorm_le_gagliardoSeminorm_of_lowerDensity {n : ℕ} {s p c₀ : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        MeasurableSet M →
        (∀ R : ℝ, μHE[n] (M ∩ Metric.ball 0 R) < ⊤) →
        (∀ x ∈ M, ∀ R > 0, ENNReal.ofReal (c₀ * R ^ n) ≤ μHE[n] (M ∩ Metric.ball x R)) →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          AEMeasurable u (μHE[n].restrict M) →
          (∃ K : ℝ, ∀ᵐ x ∂(μHE[n].restrict M), |u x| ≤ K) →
          Bornology.IsBounded (M ∩ Function.support u) →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p)) (μHE[n].restrict M) ≤
            ENNReal.ofReal C * gagliardoSeminorm n M s p u := by
  have hn : 0 < n := Nat.cast_pos.mp ((mul_pos hs hp).trans hsp)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set pStar : ℝ := Real.fractionalSobolevExp n s p
  have hpStar_pos : 0 < pStar := Real.fractionalSobolevExp_pos hn hp hsp
  set θ : ℝ := pStar / p
  have hθ_eq : θ = (n : ℝ) / ((n : ℝ) - s * p) := by
    dsimp only [θ, pStar]; rw [Real.fractionalSobolevExp_def]; field_simp [hp.ne']
  have hθ_ge1 : 1 ≤ θ := by
    rw [hθ_eq, one_le_div (sub_pos.mpr hsp)]; linarith [mul_pos hs hp]
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ_ge1
  obtain ⟨hc1_pos, hc1_top⟩ := densityConst_pos_ne_top (n := n) (s := s) (p := p) hc₀
  let S : ℝ≥0∞ := ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one
    ((pow_zero _).symm.trans_le (le_tsum (fun m : ℕ ↦ ((2 : ℝ≥0∞) ^ (-p)) ^ m) 0))
  have hS_top : S ≠ ⊤ := two_rpow_neg_tsum_ne_top hp
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (pStar - p))
  have hB_pos : 0 < B := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  have hB_top : B ≠ ⊤ := ENNReal.ofReal_ne_top
  let K_enn : ℝ≥0∞ :=
    ((2 : ℝ≥0∞) ^ pStar * (B * ((densityConst n s p c₀)⁻¹ * S)) ^ θ) ^ (1 / pStar)
  have hK_top : K_enn ≠ ⊤ := by
    have : (densityConst n s p c₀)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc1_pos.ne'
    dsimp only [K_enn]; finiteness
  have hK_pos : 0 < K_enn := by
    have : (densityConst n s p c₀)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc1_pos.ne'
    refine ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      (ENNReal.rpow_pos (ENNReal.mul_pos hB_pos.ne' (ENNReal.mul_pos
        (ENNReal.inv_pos.mpr hc1_top).ne' hS_pos.ne').ne') (by finiteness)).ne') (by finiteness)
  refine ⟨K_enn.toReal, ENNReal.toReal_pos hK_pos.ne' hK_top, ?_⟩
  rw [ENNReal.ofReal_toReal hK_top]
  intro M hM hfin hdens u hu ⟨K, hK⟩ hsupp
  set v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ |u x|
  have hv_meas : AEMeasurable v (μHE[n].restrict M) := hu.norm
  have hsupp_v : Bornology.IsBounded (M ∩ {x | 0 < v x}) :=
    hsupp.subset fun x hx ↦ ⟨hx.1, by simpa [v, Function.mem_support] using hx.2⟩
  set a : ℤ → ℝ≥0∞ := dyadicSuperlevelMeasure n M v
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (max K 1) one_lt_two
  have hK_le : ∀ᵐ x ∂(μHE[n].restrict M), v x ≤ (2 : ℝ) ^ (N₀ : ℤ) :=
    hK.mono fun _ hx ↦ hx.trans ((le_max_left K 1).trans (hN₀.le.trans_eq (zpow_natCast _ _).symm))
  have hzero : ∀ i ≥ (N₀ : ℤ), a i = 0 := fun i hi ↦
    dyadicSuperlevelMeasure_eq_zero_of_le hM hK_le hi
  obtain ⟨R₀, hR₀⟩ := hsupp_v.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hbound_a : ∃ M₀ < ⊤, ∀ i : ℤ, a i ≤ M₀ := ⟨μHE[n] (M ∩ Metric.ball 0 R₀), hfin R₀, fun i ↦ by
    dsimp only [a]; rw [dyadicSuperlevelMeasure_def]
    refine measure_mono fun x hx ↦ ?_
    rw [mem_dyadicSuperlevel] at hx; exact ⟨hx.1, hR₀ ⟨hx.1, (zpow_pos two_pos i).trans hx.2⟩⟩⟩
  have hstep1 := tsum_dyadic_le_gagliardoEnergy_of_lowerDensity hn hs hp hc₀ hM hfin hdens hv_meas
    hsupp_v
  have hstep2 :
      (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
          (a i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ≤
        B * ((densityConst n s p c₀)⁻¹ * S) * gagliardoEnergy n M s p v := by
    calc _ ≤ B * (∑' i : ℤ, if a (i - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
                (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
            else 0) :=
          ENNReal.tsum_two_pow_mul_rpow_le_prev hs hp hsp hbound_a
            (dyadicSuperlevelMeasure_antitone n M v) hzero
      _ ≤ B * ((densityConst n s p c₀)⁻¹ * S * gagliardoEnergy n M s p v) := by gcongr
      _ = B * ((densityConst n s p c₀)⁻¹ * S) * gagliardoEnergy n M s p v := by ring
  obtain ⟨v', hv'_meas, hnull_v, hD_ae, hD'_meas, _⟩ := exists_measurable_ae_dyadicLayer hM hv_meas
  have hlint_eq : ∫⁻ x in M, ‖v x‖ₑ ^ pStar ∂μHE[n] = ∫⁻ x in M, ‖v' x‖ₑ ^ pStar ∂μHE[n] := by
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hM]
    exact measure_mono_null (t := {x ∈ M | v x ≠ v' x})
      (fun x hx ↦ ⟨hx.2, fun heq ↦ hx.1 (by simp [heq])⟩) hnull_v
  have hlint_pos : ∫⁻ x in M, ‖v' x‖ₑ ^ pStar ∂μHE[n] =
      ∫⁻ x in ⋃ k : ℤ, dyadicLayer M v' k, ‖v' x‖ₑ ^ pStar ∂μHE[n] := by
    have hpos_meas : MeasurableSet {x ∈ M | 0 < v' x} := hM.inter (hv'_meas measurableSet_Ioi)
    rw [iUnion_dyadicLayer_eq_pos, ← lintegral_indicator hM, ← lintegral_indicator hpos_meas]
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := {x ∈ M | v x ≠ v' x}) (fun x hx ↦ ?_) hnull_v
    by_contra hnot; apply hx
    by_cases hxM : x ∈ M
    · have hveq : v' x = |u x| := by
        have h : ¬ (x ∈ M ∧ v x ≠ v' x) := hnot; push Not at h; exact (h hxM).symm
      by_cases hx0 : 0 < v' x
      · simp [hxM, hx0]
      · have hv0 : v' x = 0 := le_antisymm (not_lt.mp hx0) (hveq ▸ abs_nonneg _)
        simp [hxM, hv0, ENNReal.zero_rpow_of_pos hpStar_pos]
    · simp [hxM]
  have hlint_le : ∫⁻ x in M, ‖v x‖ₑ ^ pStar ∂μHE[n] ≤
      (2 : ℝ≥0∞) ^ pStar *
        (B * ((densityConst n s p c₀)⁻¹ * S) * gagliardoEnergy n M s p v) ^ θ := by
    calc ∫⁻ x in M, ‖v x‖ₑ ^ pStar ∂μHE[n]
        = ∑' k : ℤ, ∫⁻ x in dyadicLayer M v' k, ‖v' x‖ₑ ^ pStar ∂μHE[n] := by
          rw [hlint_eq, hlint_pos, lintegral_iUnion hD'_meas (dyadicLayer_pairwiseDisjoint _ _)]
      _ ≤ ∑' k : ℤ, (2 : ℝ≥0∞) ^ pStar *
            (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
              (a k) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^ θ := by
          refine tsum_le_tsum fun k ↦ ?_
          have hpt_k : ∀ x ∈ dyadicLayer M v' k,
              ‖v' x‖ₑ ^ pStar ≤ (2 : ℝ≥0∞) ^ pStar * (2 : ℝ≥0∞) ^ (pStar * (k : ℝ)) := fun x hx ↦ by
            rw [mem_dyadicLayer] at hx
            rw [Real.eNorm_eq_ofReal ((zpow_pos two_pos k).trans hx.2.1).le]
            refine (ENNReal.rpow_le_rpow
              (ENNReal.ofReal_le_ofReal hx.2.2) hpStar_pos.le).trans_eq ?_
            rw [ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _),
              ← Real.rpow_intCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two,
              ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat,
              ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
            congr 1; push_cast; ring
          have hmeas_k : μHE[n] (dyadicLayer M v' k) ≤ a k := by
            rw [← measure_congr (hD_ae k), ← dyadicLayerMeasure_def]
            exact dyadicLayerMeasure_le_dyadicSuperlevelMeasure n M v k
          have hpow_k : (2 : ℝ≥0∞) ^ (pStar * (k : ℝ)) * a k =
              (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
                (a k) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^ θ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ofReal_two_zpow_mul,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show p * (k : ℝ) * θ = pStar * (k : ℝ) by dsimp only [θ]; field_simp [hp.ne'],
              show ((n : ℝ) - s * p) / (n : ℝ) * θ = 1 by
                rw [hθ_eq]; field_simp [hn_pos.ne', (sub_pos.mpr hsp).ne'], ENNReal.rpow_one]
          calc ∫⁻ x in dyadicLayer M v' k, ‖v' x‖ₑ ^ pStar ∂μHE[n]
              ≤ ∫⁻ _ in dyadicLayer M v' k,
                  (2 : ℝ≥0∞) ^ pStar * (2 : ℝ≥0∞) ^ (pStar * (k : ℝ)) ∂μHE[n] :=
                lintegral_mono_ae ((ae_restrict_mem (hD'_meas k)).mono hpt_k)
            _ = (2 : ℝ≥0∞) ^ pStar * (2 : ℝ≥0∞) ^ (pStar * (k : ℝ)) *
                  μHE[n] (dyadicLayer M v' k) := setLIntegral_const _ _
            _ ≤ (2 : ℝ≥0∞) ^ pStar * (2 : ℝ≥0∞) ^ (pStar * (k : ℝ)) * a k := by gcongr
            _ = _ := by rw [mul_assoc, hpow_k]
      _ = (2 : ℝ≥0∞) ^ pStar *
            ∑' k : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
              (a k) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^ θ := ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞) ^ pStar *
            (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
              (a k) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^ θ := by
          gcongr; exact ENNReal.tsum_rpow_le_rpow_tsum _ hθ_ge1
      _ ≤ _ := by gcongr
  rw [eLpNorm_congr_norm_ae hu.aestronglyMeasurable hv_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [v]),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
      ENNReal.ofReal_ne_top hv_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpStar_pos.le]
  have hθpStar : θ * (1 / pStar) = 1 / p := by
    dsimp only [θ]; field_simp [hpStar_pos.ne', hp.ne']
  calc (∫⁻ x in M, ‖v x‖ₑ ^ pStar ∂μHE[n]) ^ (1 / pStar)
      ≤ ((2 : ℝ≥0∞) ^ pStar *
          (B * ((densityConst n s p c₀)⁻¹ * S) * gagliardoEnergy n M s p v) ^ θ) ^
            (1 / pStar) := ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ((2 : ℝ≥0∞) ^ pStar * (B * ((densityConst n s p c₀)⁻¹ * S)) ^ θ *
          (gagliardoEnergy n M s p v) ^ θ) ^ (1 / pStar) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, mul_assoc]
    _ = K_enn * ((gagliardoEnergy n M s p v) ^ θ) ^ (1 / pStar) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = K_enn * gagliardoSeminorm n M s p v := by
        rw [← ENNReal.rpow_mul, hθpStar, gagliardoSeminorm_def]
    _ ≤ K_enn * gagliardoSeminorm n M s p u := by
        gcongr; rw [gagliardoSeminorm_def, gagliardoSeminorm_def]
        exact ENNReal.rpow_le_rpow (gagliardoEnergy_abs_le hp.le u) (by positivity)

/-! ### 2. Specialization to reduced boundaries of sets of locally finite perimeter -/

/-- On `EuclideanSpace ℝ (Fin (n + 1))`, for any set `E` of locally finite perimeter on `⊤`, the
`n`-dimensional Euclidean Hausdorff measure of `∂* E ∩ Metric.ball x R` equals the perimeter of `E`
in `Metric.ball x R`. -/
theorem euclideanHausdorffMeasure_reducedBoundary_inter_ball_eq_perimeter {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : TauCeti.HasLocallyFinitePerimeterOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) :
    μHE[n] (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E ∩
        Metric.ball x R) =
      TauCeti.perimeter volume ⟨Metric.ball x R, Metric.isOpen_ball⟩ E := by
  have hmap := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (n + 1))) ↦ ν (Metric.ball x R))
    (TauCeti.map_variationMeasure_eq_restrict_reducedBoundary
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel,
    Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm (Metric.ball x R)]
    at hmap
  rw [← hmap, TauCeti.perimeter_def]
  exact TauCeti.variationMeasure_preimage_coe hE.locallyIntegrableOn
    (fun _ ↦ hE.exists_opens_totalVariationOn_ne_top)
    (U := ⟨Metric.ball x R, Metric.isOpen_ball⟩) le_top

/-- **Fractional Sobolev inequality on reduced boundaries with a lower perimeter density bound.**
For `s > 0`, `p > 0`, `s * p < n`, and `c₀ > 0`, there exists `C > 0` depending only on `n`, `s`,
`p`, and `c₀` such that for every set `E ⊆ EuclideanSpace ℝ (Fin (n + 1))` of locally finite
perimeter on `⊤` satisfying
`ENNReal.ofReal (c₀ * R ^ n) ≤ TauCeti.perimeter volume ⟨Metric.ball x R, isOpen_ball⟩ E` for all
`x ∈ TauCeti.reducedBoundary volume ⊤ E` and `R > 0`, the fractional Sobolev inequality holds on
`∂* E` for all essentially bounded a.e.-measurable functions with bounded support on `∂* E`. -/
theorem exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density {n : ℕ}
    {s p c₀ : ℝ} (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        TauCeti.HasLocallyFinitePerimeterOn volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E →
        (∀ x ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E,
          ∀ R > 0, ENNReal.ofReal (c₀ * R ^ n) ≤
            TauCeti.perimeter volume ⟨Metric.ball x R, Metric.isOpen_ball⟩ E) →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          AEMeasurable u (μHE[n].restrict
            (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)) →
          (∃ K : ℝ, ∀ᵐ x ∂(μHE[n].restrict
            (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)),
              |u x| ≤ K) →
          Bornology.IsBounded
            (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E ∩
              Function.support u) →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p))
              (μHE[n].restrict (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)) ≤
            ENNReal.ofReal C * gagliardoSeminorm n
              (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)
              s p u := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_le_gagliardoSeminorm_of_lowerDensity hs hp hsp hc₀
  refine ⟨C, hC_pos, fun E hE hdens u hu hK hsupp ↦ ?_⟩
  refine hC _ TauCeti.measurableSet_reducedBoundary (fun R ↦ ?_) (fun x hx R hR ↦ ?_) u hu hK hsupp
  · refine (measure_mono (Set.inter_subset_inter_right _
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        (le_max_left R 0))))).trans_lt ?_
    simpa [finrank_euclideanSpace_fin] using
      TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top
        (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) E
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (max R 0)) (Set.subset_univ _)
  · rw [euclideanHausdorffMeasure_reducedBoundary_inter_ball_eq_perimeter hE x R]
    exact hdens x hx R hR

/-- Smooth compactly supported specialization of
`exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density`: under the same lower
perimeter density hypothesis on `E ⊆ EuclideanSpace ℝ (Fin (n + 1))`, the fractional Sobolev
inequality on `TauCeti.reducedBoundary volume ⊤ E` holds for every `u ∈ C_0^∞`. -/
theorem exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density_smooth {n : ℕ}
    {s p c₀ : ℝ} (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        TauCeti.HasLocallyFinitePerimeterOn volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E →
        (∀ x ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E,
          ∀ R > 0, ENNReal.ofReal (c₀ * R ^ n) ≤
            TauCeti.perimeter volume ⟨Metric.ball x R, Metric.isOpen_ball⟩ E) →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          ContDiff ℝ ∞ u → HasCompactSupport u →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p))
              (μHE[n].restrict (TauCeti.reducedBoundary volume
                (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)) ≤
            ENNReal.ofReal C * gagliardoSeminorm n
              (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) E)
              s p u := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_reducedBoundary_le_gagliardoSeminorm_of_perimeter_density hs hp hsp hc₀
  refine ⟨C, hC_pos, fun E hE hdens u hu_cd hu_hc ↦ ?_⟩
  obtain ⟨K, hK⟩ := hu_hc.exists_bound_of_continuous hu_cd.continuous
  exact hC E hE hdens u hu_cd.continuous.measurable.aemeasurable
    ⟨K, Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hK x⟩
    (hu_hc.isBounded.subset fun _ hx ↦ subset_tsupport u hx.2)

end LowerDensitySobolev

end Papers.arxiv_2406_04618

end
