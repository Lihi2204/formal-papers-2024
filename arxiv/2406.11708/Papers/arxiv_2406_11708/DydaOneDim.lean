module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11708.DydaOneDimCore

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# One-Dimensional Dyda (2012) Fractional Laplacian Identities on `(-1, 1)`

Proves the four 1D directional radial hypersingular integral identities for `(1 - t²)_+^{α / 2}`,
`(1 - t²)_+^{α / 2} t`, `(1 - t²)_+^{1 + α / 2}`, and `(1 - t²)_+^{1 + α / 2} t` at every
interior point `t₀ ∈ (-1, 1)` and `0 < α < 2`:

* `Papers.arxiv_2406_11708.integral_Ioi_secondDiff_dyda1D₀`
* `Papers.arxiv_2406_11708.integral_Ioi_secondDiff_dyda1D₁`
* `Papers.arxiv_2406_11708.integral_Ioi_secondDiff_dyda1D₂`
* `Papers.arxiv_2406_11708.integral_Ioi_secondDiff_dyda1D₃`
-/

public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

section DydaOneDim

/-! ### 1. Shared Punctured-Interval and Möbius Splitting Helpers -/

private lemma yNeg_yPos_props {t₀ ε : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hε0 : 0 < ε)
    (hε1 : ε < min (1 + t₀) (1 - t₀)) :
    let c := 1 - t₀ ^ 2
    0 < c ∧ 0 < c + t₀ * ε ∧ 0 < c - t₀ * ε ∧
      ε / (c + t₀ * ε) ∈ Ioo (0 : ℝ) 1 ∧ ε / (c - t₀ * ε) ∈ Ioo (0 : ℝ) 1 ∧
      mobiusInv t₀ (t₀ - ε) = -(ε / (c + t₀ * ε)) ∧
      mobiusInv t₀ (t₀ + ε) = ε / (c - t₀ * ε) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  have ht0l : -1 < t₀ - ε := by linarith [hε1.trans_le (min_le_left _ _)]
  have ht0r : t₀ + ε < 1 := by linarith [hε1.trans_le (min_le_right _ _)]
  have hdn : 0 < c + t₀ * ε := by
    have : 1 - t₀ * (t₀ - ε) = c + t₀ * ε := by simp [c]; ring
    linarith [one_sub_mul_pos_of_mem_Icc ht₀ ⟨ht0l.le, by linarith [ht₀.2]⟩]
  have hdp : 0 < c - t₀ * ε := by
    have : 1 - t₀ * (t₀ + ε) = c - t₀ * ε := by simp [c]; ring
    linarith [one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith [ht₀.1], ht0r.le⟩]
  have hmi_l : mobiusInv t₀ (t₀ - ε) = -(ε / (c + t₀ * ε)) := by
    rw [mobiusInv_def]; simp only [c]; ring
  have hmi_r : mobiusInv t₀ (t₀ + ε) = ε / (c - t₀ * ε) := by
    rw [mobiusInv_def]; simp only [c]; ring
  have hyN1 : ε / (c + t₀ * ε) < 1 := by
    have := mobiusInv_strictMonoOn ht₀ ⟨le_rfl, by linarith [ht₀.2]⟩
      ⟨ht0l.le, by linarith [ht₀.2]⟩ ht0l
    rw [mobiusInv_neg_one ht₀, hmi_l] at this
    linarith
  have hyP1 : ε / (c - t₀ * ε) < 1 := by
    have := mobiusInv_strictMonoOn ht₀ ⟨by linarith [ht₀.1], ht0r.le⟩
      ⟨by linarith [ht₀.1], le_rfl⟩ ht0r
    rw [mobiusInv_one ht₀, hmi_r] at this
    linarith
  exact ⟨hc, hdn, hdp, ⟨div_pos hε0 hdn, hyN1⟩, ⟨div_pos hε0 hdp, hyP1⟩, hmi_l, hmi_r⟩

private lemma integral_punctured_of_support_Ioo {t₀ α ε : ℝ} (hα0 : 0 < α) (hε0 : 0 < ε)
    (ht0l : -1 < t₀ - ε) (ht0r : t₀ + ε < 1) {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_supp : ∀ t ∉ Ioo (-1 : ℝ) 1, F t = 0)
    {M : ℝ} (hF_bdd : ∀ t : ℝ, |F t| ≤ M) :
    IntegrableOn (fun t : ℝ ↦ F t / |t₀ - t| ^ (1 + α)) {t : ℝ | ε < |t₀ - t|} ∧
      ∫ t in {t : ℝ | ε < |t₀ - t|}, F t / |t₀ - t| ^ (1 + α) =
        (∫ t in Ioo (-1 : ℝ) (t₀ - ε), F t / |t₀ - t| ^ (1 + α)) +
          (∫ t in Ioo (t₀ + ε) 1, F t / |t₀ - t| ^ (1 + α)) := by
  have hm_lt : MeasurableSet {t : ℝ | ε < |t₀ - t|} :=
    measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
  have hcov_rpow := integral_compl_ball_rpow_real (t₀ := t₀) hα0 hε0
  have hint : IntegrableOn (fun t : ℝ ↦ F t / |t₀ - t| ^ (1 + α)) {t : ℝ | ε < |t₀ - t|} := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ F t / |t₀ - t| ^ (1 + α)) volume :=
      (hF_cont.measurable.div
        (((continuous_const.sub continuous_id).abs.rpow_const
          (fun _ ↦ Or.inr (by linarith))).measurable)).aestronglyMeasurable
    refine (hcov_rpow.1.const_mul (max M 0)).mono' hmeas.restrict ?_
    refine ae_restrict_of_forall_mem hm_lt fun t ht ↦ ?_
    have hpos_abs : 0 < |t₀ - t| := hε0.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos_abs _),
      div_eq_mul_inv, ← Real.rpow_neg hpos_abs.le]
    exact mul_le_mul_of_nonneg_right ((hF_bdd t).trans (le_max_left M 0))
      (Real.rpow_nonneg hpos_abs.le _)
  refine ⟨hint, ?_⟩
  have hset : {t : ℝ | ε < |t₀ - t|} ∩ Ioo (-1 : ℝ) 1 =
      Ioo (-1 : ℝ) (t₀ - ε) ∪ Ioo (t₀ + ε) 1 := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, lt_abs]
    constructor
    · rintro ⟨(h | h), ht1, ht2⟩
      · exact Or.inl ⟨ht1, by linarith⟩
      · exact Or.inr ⟨by linarith, ht2⟩
    · rintro (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩)
      · exact ⟨Or.inl (by linarith), ht1, by linarith⟩
      · exact ⟨Or.inr (by linarith), by linarith, ht2⟩
  have hinter_eq : ∫ t in {t : ℝ | ε < |t₀ - t|}, F t / |t₀ - t| ^ (1 + α) =
      ∫ t in ({t : ℝ | ε < |t₀ - t|} ∩ Ioo (-1 : ℝ) 1), F t / |t₀ - t| ^ (1 + α) := by
    have hsplit_set : {t : ℝ | ε < |t₀ - t|} =
        ({t : ℝ | ε < |t₀ - t|} ∩ Ioo (-1 : ℝ) 1) ∪
          ({t : ℝ | ε < |t₀ - t|} \ Ioo (-1 : ℝ) 1) := by
      ext t; by_cases h : t ∈ Ioo (-1 : ℝ) 1 <;> simp
    have hdiff_zero : ∫ t in ({t : ℝ | ε < |t₀ - t|} \ Ioo (-1 : ℝ) 1),
        F t / |t₀ - t| ^ (1 + α) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hF_supp t ht.2]
    conv_lhs => rw [hsplit_set]
    rw [setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hm_lt.diff measurableSet_Ioo) (hint.mono_set inter_subset_left)
        (hint.mono_set Set.sdiff_subset),
      hdiff_zero, add_zero]
  have hdisj : Disjoint (Ioo (-1 : ℝ) (t₀ - ε)) (Ioo (t₀ + ε) 1) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
  have hint_a : IntegrableOn (fun t : ℝ ↦ F t / |t₀ - t| ^ (1 + α)) (Ioo (-1 : ℝ) (t₀ - ε)) :=
    hint.mono_set (fun t ht ↦ mem_ofPred_eq.mpr (lt_abs.mpr (Or.inl (by linarith [ht.2]))))
  have hint_b : IntegrableOn (fun t : ℝ ↦ F t / |t₀ - t| ^ (1 + α)) (Ioo (t₀ + ε) 1) :=
    hint.mono_set (fun t ht ↦ mem_ofPred_eq.mpr (lt_abs.mpr (Or.inr (by linarith [ht.1]))))
  rw [hinter_eq, hset, setIntegral_union hdisj measurableSet_Ioo hint_a hint_b]

private lemma mobius_dyda0_integrand {α t₀ y : ℝ} (_hα0 : 0 < α) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) (_hy0 : y ≠ 0) :
    ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) * (dyda1D₀ α (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α)) =
      (1 - t₀ ^ 2) ^ (-(α / 2)) *
        ((1 - y ^ 2) ^ (α / 2) / (|y| ^ (1 + α) * (1 + t₀ * y))) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  have h1ty : 0 < 1 + t₀ * y := one_add_mul_pos_of_mem_Icc ht₀ ⟨hy.1.le, hy.2.le⟩
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1m : 1 - (mobius t₀ y) ^ 2 = c * (1 - y ^ 2) / (1 + t₀ * y) ^ 2 := by
    simpa [c] using one_sub_mobius_sq h1ty.ne'
  have hsm : t₀ - mobius t₀ y = -(c * y / (1 + t₀ * y)) := by
    have := mobius_sub h1ty.ne'; simp only [c]; linarith
  have hdyda : dyda1D₀ α (mobius t₀ y) =
      c ^ (α / 2) * (1 - y ^ 2) ^ (α / 2) / (1 + t₀ * y) ^ α := by
    rw [dyda1D₀_def, h1m, max_eq_right (div_nonneg (mul_nonneg hc.le hy2.le) (sq_nonneg _)),
      Real.div_rpow (mul_nonneg hc.le hy2.le) (sq_nonneg _), Real.mul_rpow hc.le hy2.le,
      ← Real.rpow_natCast (1 + t₀ * y) 2, ← Real.rpow_mul h1ty.le,
      show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring]
  have habsm : |t₀ - mobius t₀ y| ^ (1 + α) =
      c ^ (1 + α) * |y| ^ (1 + α) / (1 + t₀ * y) ^ (1 + α) := by
    rw [hsm, abs_neg, abs_div, abs_mul, abs_of_pos hc, abs_of_pos h1ty,
      Real.div_rpow (mul_nonneg hc.le (abs_nonneg y)) h1ty.le,
      Real.mul_rpow hc.le (abs_nonneg y)]
  rw [hdyda, habsm]
  have hc_pow : c ^ (α / 2) * c / c ^ (1 + α) = c ^ (-(α / 2)) := by
    nth_rw 2 [← Real.rpow_one c]
    rw [← Real.rpow_add hc, ← Real.rpow_sub hc]
    congr 1; ring
  have hty_pow : (1 + t₀ * y) ^ (1 + α) / ((1 + t₀ * y) ^ 2 * (1 + t₀ * y) ^ α) =
      (1 + t₀ * y)⁻¹ := by
    have h1 : (1 + t₀ * y) ^ (1 + α) = (1 + t₀ * y) ^ (1 : ℝ) * (1 + t₀ * y) ^ α := by
      rw [← Real.rpow_add h1ty]
    have h2 : (1 + t₀ * y) ^ 2 = (1 + t₀ * y) * (1 + t₀ * y) := sq _
    rw [h1, Real.rpow_one, h2]
    have hne1 : (1 + t₀ * y) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1ty α).ne'
    field_simp [h1ty.ne', hne1]
  have hc_div : (c / (1 + t₀ * y) ^ 2) *
      (c ^ (α / 2) * (1 - y ^ 2) ^ (α / 2) / (1 + t₀ * y) ^ α /
        (c ^ (1 + α) * |y| ^ (1 + α) / (1 + t₀ * y) ^ (1 + α))) =
      (c ^ (α / 2) * c / c ^ (1 + α)) *
        (((1 + t₀ * y) ^ (1 + α) / ((1 + t₀ * y) ^ 2 * (1 + t₀ * y) ^ α)) *
          ((1 - y ^ 2) ^ (α / 2) / |y| ^ (1 + α))) := by
    have hne_c : c ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hne_a : (1 + t₀ * y) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1ty _).ne'
    have hne_1a : (1 + t₀ * y) ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos h1ty _).ne'
    field_simp [h1ty.ne', hne_c, hne_a, hne_1a]
  rw [hc_div, hc_pow, hty_pow]
  have hne_y : |y| ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr _hy0) _).ne'
  field_simp [h1ty.ne', hne_y]

/-! ### 2. Exact 1D Evaluation of `dyda1D₀` at `t₀ ∈ (-1, 1)` -/

private lemma continuousOn_h_even_dyda0 {α t₀ η : ℝ} (hα0 : 0 < α) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hη0 : 0 < η) :
    ContinuousOn
      (fun y : ℝ ↦ (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2)))
      (Icc η 1) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      (fun _ ↦ Or.inr (by linarith))).continuousOn
  · refine (continuousOn_id.rpow_const fun y (hy : y ∈ Icc η 1) ↦
        Or.inl (hη0.trans_le hy.1).ne').mul ?_
    exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · intro y hy
    have hy0 : 0 < y := hη0.trans_le hy.1
    have hc_den : 0 < 1 - t₀ ^ 2 * y ^ 2 := by
      have : t₀ ^ 2 < 1 := by nlinarith [ht₀.1, ht₀.2]
      have : y ^ 2 ≤ 1 := by nlinarith [hy.2]
      nlinarith [sq_nonneg t₀, sq_nonneg y]
    exact mul_ne_zero (Real.rpow_pos_of_pos hy0 _).ne' hc_den.ne'

private lemma continuousOn_h_odd_dyda0 {α t₀ η : ℝ} (hα0 : 0 < α) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hη0 : 0 < η) :
    ContinuousOn
      (fun y : ℝ ↦ t₀ * y * (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2)))
      (Icc η 1) := by
  have hcont := ((continuousOn_const (c := t₀)).mul continuousOn_id).mul
    (continuousOn_h_even_dyda0 hα0 ht₀ hη0)
  refine hcont.congr fun y _ ↦ by dsimp only [Pi.mul_apply, id_eq]; ring

private lemma integral_h_even_dyda0_eq {α t₀ η : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ∫ y in Ioo η 1, (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2)) =
      (1 / 2 : ℝ) * ((2 / α) * (η ^ (-2 : ℝ) - 1) ^ (α / 2) -
        (1 - t₀ ^ 2) * ∫ z in Ioo 0 (η ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + (1 - t₀ ^ 2))) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  set Z := η ^ (-2 : ℝ) - 1
  have h1_eta : 1 < η ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη0.le, Real.rpow_natCast]
    exact one_lt_inv₀ (sq_pos_of_pos hη0) |>.mpr (by nlinarith)
  have hZ_pos : 0 < Z := by linarith
  rw [integral_Ioo_eq_integral_Ioo_inv_sqrt hη0 hη1]
  have hcongr : ∀ z ∈ Ioo 0 Z,
      (1 + z) ^ (-(3 / 2 : ℝ)) *
        ((1 - ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2) ^ (α / 2) /
          (((1 + z) ^ (-(1 / 2 : ℝ))) ^ (1 + α) *
            (1 - t₀ ^ 2 * ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2))) =
        z ^ (α / 2 - 1) - c * (z ^ (α / 2 - 1) / (z + c)) := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have h1z : 0 < 1 + z := by linarith
    have hsq : ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + z)⁻¹ := inv_sqrt_sq (by linarith)
    rw [hsq]
    have h1y : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    have hden : 1 - t₀ ^ 2 * (1 + z)⁻¹ = (z + c) / (1 + z) := by
      simp only [c]; field_simp; ring
    rw [h1y, hden, Real.div_rpow hz0.le h1z.le,
      ← Real.rpow_mul h1z.le, show -(1 / 2 : ℝ) * (1 + α) = -(1 / 2) - α / 2 by ring]
    have hpow_1z : (1 + z) ^ (-(3 / 2 : ℝ)) *
        ((1 + z) ^ (α / 2))⁻¹ * ((1 + z) ^ (-(1 / 2 : ℝ) - α / 2))⁻¹ * (1 + z) = 1 := by
      have h1 : (1 + z) = (1 + z) ^ (1 : ℝ) := (Real.rpow_one (1 + z)).symm
      rw [← Real.rpow_neg h1z.le, ← Real.rpow_neg h1z.le]
      nth_rw 4 [h1]
      rw [← Real.rpow_add h1z, ← Real.rpow_add h1z, ← Real.rpow_add h1z]
      norm_num
    have hzc : z + c ≠ 0 := by linarith
    have hnum_split :
        z ^ (α / 2) / (z + c) = z ^ (α / 2 - 1) - c * (z ^ (α / 2 - 1) / (z + c)) := by
      have hz_eq : z ^ (α / 2) = z * z ^ (α / 2 - 1) := by
        nth_rw 2 [← Real.rpow_one z]
        rw [← Real.rpow_add hz0]
        congr 1; ring
      rw [hz_eq]
      field_simp [hzc]
      ring
    have h_alg : (1 + z) ^ (-(3 / 2 : ℝ)) *
        (z ^ (α / 2) / (1 + z) ^ (α / 2) /
          ((1 + z) ^ (-(1 / 2 : ℝ) - α / 2) * ((z + c) / (1 + z)))) =
        ((1 + z) ^ (-(3 / 2 : ℝ)) *
          ((1 + z) ^ (α / 2))⁻¹ * ((1 + z) ^ (-(1 / 2 : ℝ) - α / 2))⁻¹ * (1 + z)) *
          (z ^ (α / 2) / (z + c)) := by
      have ha : (1 + z) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
      have hb : (1 + z) ^ (-(1 / 2 : ℝ) - α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
      field_simp [h1z.ne', hzc, ha, hb]
    rw [h_alg, hpow_1z, one_mul, hnum_split]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint1 : IntegrableOn (fun z : ℝ ↦ z ^ (α / 2 - 1)) (Ioo 0 Z) := by
    have hi : IntervalIntegrable (fun z : ℝ ↦ z ^ (α / 2 - 1)) volume 0 Z :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact hi.1.mono_set Ioo_subset_Ioc_self
  have hint2 : IntegrableOn (fun z : ℝ ↦ c * (z ^ (α / 2 - 1) / (z + c))) (Ioo 0 Z) := by
    have h1 := ((integral_Ioi_rpow_div_add_pow (k := 1) le_rfl (by linarith : 0 < α / 2 - 1 + 1)
      (by norm_num; linarith) hc).1.mono_set (fun _ (hz : _ ∈ Ioo 0 Z) ↦ hz.1)).const_mul c
    exact IntegrableOn.congr_fun h1 (fun z _ ↦ by simp) measurableSet_Ioo
  rw [integral_sub hint1 hint2, integral_const_mul]
  have hval1 : ∫ z in Ioo 0 Z, z ^ (α / 2 - 1) = (2 / α) * Z ^ (α / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hZ_pos.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α / 2 - 1))]
    rw [Real.zero_rpow (by linarith), sub_zero, show α / 2 - 1 + 1 = α / 2 by ring]
    ring
  rw [hval1]

private lemma dyda1D₀_Z_rpow_eq {α t₀ ε s : ℝ} (hε0 : 0 < ε) (hc : 0 < 1 - t₀ ^ 2)
    (hs : s = 1 ∨ s = -1) (hd : 0 < (1 - t₀ ^ 2) + s * (t₀ * ε))
    (hy1 : ε / ((1 - t₀ ^ 2) + s * (t₀ * ε)) < 1) :
    ((ε / ((1 - t₀ ^ 2) + s * (t₀ * ε))) ^ (-2 : ℝ) - 1) ^ (α / 2) =
      (1 - t₀ ^ 2) ^ α * ε ^ (-α) *
        (1 + s * (2 * t₀ / (1 - t₀ ^ 2)) * ε - (1 / (1 - t₀ ^ 2)) * ε ^ 2) ^ (α / 2) := by
  set c := 1 - t₀ ^ 2
  set y := ε / (c + s * (t₀ * ε))
  have hy0 : 0 < y := div_pos hε0 hd
  have h_id : y ^ (-2 : ℝ) - 1 =
      (c / ε) ^ 2 * (1 + s * (2 * t₀ / c) * ε - (1 / c) * ε ^ 2) := by
    simp only [y]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le,
      Real.rpow_natCast, div_pow, inv_div]
    have hsq_s : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hc_eq : t₀ ^ 2 = 1 - c := by simp [c]
    field_simp [hε0.ne', hc.ne']
    calc (c + s * t₀ * ε) ^ 2 - ε ^ 2
        = c ^ 2 + 2 * c * s * t₀ * ε + s ^ 2 * t₀ ^ 2 * ε ^ 2 - ε ^ 2 := by ring
      _ = c ^ 2 + 2 * c * s * t₀ * ε + 1 * (1 - c) * ε ^ 2 - ε ^ 2 := by
            rw [hsq_s, hc_eq]
      _ = c * (c + s * t₀ * ε * 2 - ε ^ 2) := by ring
  have hpos_z : 0 < y ^ (-2 : ℝ) - 1 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
    have : y ^ 2 < 1 := by nlinarith
    linarith [one_lt_inv₀ (sq_pos_of_pos hy0) |>.mpr this]
  have hfac_nonneg : 0 ≤ 1 + s * (2 * t₀ / c) * ε - (1 / c) * ε ^ 2 := by
    rw [h_id] at hpos_z
    exact ((pos_iff_pos_of_mul_pos hpos_z).mp (sq_pos_of_pos (div_pos hc hε0))).le
  rw [h_id, Real.mul_rpow (sq_nonneg _) hfac_nonneg]
  have hpow_sq : ((c / ε) ^ (2 : ℕ)) ^ (α / 2) = c ^ α * ε ^ (-α) := by
    rw [← Real.rpow_natCast (c / ε) 2, ← Real.rpow_mul (div_pos hc hε0).le,
      Nat.cast_two, show (2 : ℝ) * (α / 2) = α by ring, Real.div_rpow hc.le hε0.le,
      div_eq_mul_inv, Real.rpow_neg hε0.le]
  rw [hpow_sq]

private lemma eventually_mem_Ioo_min {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (min (1 + t₀) (1 - t₀)) := by
  have hδ : 0 < min (1 + t₀) (1 - t₀) := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
  exact eventually_nhdsWithin_iff.mpr <|
    Filter.Eventually.mono (Iio_mem_nhds hδ) fun ε (hε : ε < min (1 + t₀) (1 - t₀))
      (hpos : ε ∈ Ioi (0 : ℝ)) ↦ ⟨mem_Ioi.mp hpos, hε⟩

private lemma dyda1D₀_trunc_eq {α t₀ ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < min (1 + t₀) (1 - t₀)) :
    let c := 1 - t₀ ^ 2
    let yNeg := ε / (c + t₀ * ε)
    let yPos := ε / (c - t₀ * ε)
    let h_odd : ℝ → ℝ := fun y ↦
      t₀ * y * (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2))
    ∫ t in {t : ℝ | ε < |t₀ - t|}, (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α) =
      (c ^ (α / 2) / α) * (ε ^ (-α) *
        (2 - (1 + (2 * t₀ / c) * ε - (1 / c) * ε ^ 2) ^ (α / 2) -
             (1 - (2 * t₀ / c) * ε - (1 / c) * ε ^ 2) ^ (α / 2))) +
      (1 / 2 : ℝ) * c ^ (1 - α / 2) *
        (∫ z in Ioo 0 (yNeg ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + c)) +
      (1 / 2 : ℝ) * c ^ (1 - α / 2) *
        (∫ z in Ioo 0 (yPos ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + c)) -
      c ^ (-(α / 2)) *
        ((∫ y in Ioo yNeg 1, h_odd y) - (∫ y in Ioo yPos 1, h_odd y)) := by
  dsimp only
  set c := 1 - t₀ ^ 2
  set yNeg := ε / (c + t₀ * ε)
  set yPos := ε / (c - t₀ * ε)
  let h_even : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2))
  let h_odd : ℝ → ℝ := fun y ↦
    t₀ * y * (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2))
  rcases yNeg_yPos_props ht₀ hε0 hε1 with ⟨hc, hdn, hdp, hyN, hyP, hmi_l, hmi_r⟩
  have ht0l : -1 < t₀ - ε := by linarith [hε1.trans_le (min_le_left _ _)]
  have ht0r : t₀ + ε < 1 := by linarith [hε1.trans_le (min_le_right _ _)]
  have hcov_rpow := integral_compl_ball_rpow_real (t₀ := t₀) hα0 hε0
  have hint1 : IntegrableOn (fun t : ℝ ↦ dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α))
      {t : ℝ | ε < |t₀ - t|} :=
    IntegrableOn.congr_fun (hcov_rpow.1.const_mul (dyda1D₀ α t₀))
      (fun t _ ↦ by rw [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv])
      (measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable)
  have hpunct := integral_punctured_of_support_Ioo hα0 hε0 ht0l ht0r
    (continuous_dyda1D₀ hα0) (fun _ ht ↦ dyda1D₀_eq_zero_of_notMem hα0 ht)
    (fun t ↦ by have h0 := dyda1D₀_mem_Icc hα0 t; rw [abs_of_nonneg h0.1]; exact h0.2)
  have hsub : ∫ t in {t : ℝ | ε < |t₀ - t|},
      (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α) =
      (∫ t in {t : ℝ | ε < |t₀ - t|}, dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α)) -
        ∫ t in {t : ℝ | ε < |t₀ - t|}, dyda1D₀ α t / |t₀ - t| ^ (1 + α) := by
    have heq_f : ∀ t : ℝ, (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α) =
        dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α) - dyda1D₀ α t / |t₀ - t| ^ (1 + α) := fun _ ↦
      sub_div _ _ _
    simp_rw [heq_f]
    exact integral_sub hint1 hpunct.1
  have hval1 : ∫ t in {t : ℝ | ε < |t₀ - t|}, dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α) =
      c ^ (α / 2) * (2 / α) * ε ^ (-α) := by
    have hd_eq : dyda1D₀ α t₀ = c ^ (α / 2) := by
      rw [dyda1D₀_def, max_eq_right hc.le]
    calc ∫ t in {t : ℝ | ε < |t₀ - t|}, dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α)
        = dyda1D₀ α t₀ * ∫ t in {t : ℝ | ε < |t₀ - t|}, |t₀ - t| ^ (-(1 + α)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun
              (measurableSet_lt measurable_const
                (continuous_const.sub continuous_id).abs.measurable)
              fun t _ ↦ by rw [div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg _)]
      _ = c ^ (α / 2) * (2 / α) * ε ^ (-α) := by rw [hd_eq, hcov_rpow.2]; ring
  have hmob_l := integral_Ioo_mobius ht₀ le_rfl (by linarith [ht₀.2]) ht0l
    (fun t ↦ dyda1D₀ α t / |t₀ - t| ^ (1 + α))
  rw [mobiusInv_neg_one ht₀, hmi_l] at hmob_l
  have hmob_r := integral_Ioo_mobius ht₀ (by linarith [ht₀.1]) le_rfl ht0r
    (fun t ↦ dyda1D₀ α t / |t₀ - t| ^ (1 + α))
  rw [mobiusInv_one ht₀, hmi_r] at hmob_r
  have heval_r : ∫ t in Ioo (t₀ + ε) 1, dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
      c ^ (-(α / 2)) * (∫ y in Ioo yPos 1, h_even y) -
        c ^ (-(α / 2)) * (∫ y in Ioo yPos 1, h_odd y) := by
    rw [hmob_r]
    have hcongr_r : ∫ y in Ioo yPos 1,
          ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
            (dyda1D₀ α (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α)) =
        ∫ y in Ioo yPos 1, c ^ (-(α / 2)) * h_even y - c ^ (-(α / 2)) * h_odd y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := hyP.1.trans hy.1
      rw [mobius_dyda0_integrand hα0 ht₀ ⟨by linarith, hy.2⟩ hy0.ne', abs_of_pos hy0]
      have hden1 : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hden1n : 1 - t₀ * y ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hfac : 1 - t₀ ^ 2 * y ^ 2 = (1 + t₀ * y) * (1 - t₀ * y) := by ring
      have hpow_ne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      simp only [h_even, h_odd, c]; rw [hfac]; field_simp
    have he_int : IntegrableOn h_even (Ioo yPos 1) :=
      (continuousOn_h_even_dyda0 hα0 ht₀ hyP.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have ho_int : IntegrableOn h_odd (Ioo yPos 1) :=
      (continuousOn_h_odd_dyda0 hα0 ht₀ hyP.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hcongr_r, integral_sub (he_int.const_mul _) (ho_int.const_mul _),
      integral_const_mul, integral_const_mul]
  have heval_l : ∫ t in Ioo (-1 : ℝ) (t₀ - ε), dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
      c ^ (-(α / 2)) * (∫ y in Ioo yNeg 1, h_even y) +
        c ^ (-(α / 2)) * (∫ y in Ioo yNeg 1, h_odd y) := by
    rw [hmob_l]
    have himg_neg : (fun y : ℝ ↦ -y) '' Ioo yNeg 1 = Ioo (-1 : ℝ) (-yNeg) := by
      ext y; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨u, ⟨hu1, hu2⟩, hEq⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
    have hderiv_neg : ∀ y ∈ Ioo yNeg 1, HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Ioo yNeg 1) y :=
      fun y _ ↦ (hasDerivAt_id y).neg.hasDerivWithinAt
    have hinj_neg : InjOn (fun y : ℝ ↦ -y) (Ioo yNeg 1) := fun _ _ _ _ h ↦ neg_inj.mp h
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_neg hinj_neg
      (fun y : ℝ ↦ ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
        (dyda1D₀ α (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α)))
    rw [himg_neg] at hcov
    have hcongr_l : ∫ y in Ioo yNeg 1, |(-1 : ℝ)| • (((1 - t₀ ^ 2) / (1 + t₀ * (-y)) ^ 2) *
          (dyda1D₀ α (mobius t₀ (-y)) / |t₀ - mobius t₀ (-y)| ^ (1 + α))) =
        ∫ y in Ioo yNeg 1, c ^ (-(α / 2)) * h_even y + c ^ (-(α / 2)) * h_odd y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := hyN.1.trans hy.1
      rw [abs_neg, abs_one, one_smul,
        mobius_dyda0_integrand hα0 ht₀ ⟨by linarith [hy.2], by linarith⟩
          (neg_ne_zero.mpr hy0.ne'),
        abs_neg, abs_of_pos hy0, neg_sq]
      have h1p : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hden1 : 1 - t₀ * y ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hsub : 1 + t₀ * (-y) = 1 - t₀ * y := by ring
      have hden1' : 1 + t₀ * (-y) ≠ 0 := by rw [hsub]; exact hden1
      have hfac : 1 - t₀ ^ 2 * y ^ 2 = (1 + t₀ * y) * (1 - t₀ * y) := by ring
      have hpow_ne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      simp only [h_even, h_odd, c]; rw [hfac, hsub]; field_simp
    have he_int : IntegrableOn h_even (Ioo yNeg 1) :=
      (continuousOn_h_even_dyda0 hα0 ht₀ hyN.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have ho_int : IntegrableOn h_odd (Ioo yNeg 1) :=
      (continuousOn_h_odd_dyda0 hα0 ht₀ hyN.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hcov, hcongr_l, integral_add (he_int.const_mul _) (ho_int.const_mul _),
      integral_const_mul, integral_const_mul]
  have hZn := dyda1D₀_Z_rpow_eq (α := α) hε0 hc (Or.inl rfl) (by simpa using hdn)
    (by simpa using hyN.2)
  have hZp := dyda1D₀_Z_rpow_eq (α := α) hε0 hc (Or.inr rfl)
    (by simpa [sub_eq_add_neg, neg_mul] using hdp)
    (by simpa [sub_eq_add_neg, neg_mul] using hyP.2)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hZn hZp
  have he_n := integral_h_even_dyda0_eq hα0 hα2 ht₀ hyN.1 hyN.2
  have he_p := integral_h_even_dyda0_eq hα0 hα2 ht₀ hyP.1 hyP.2
  have hc_comb1 : c ^ (-(α / 2)) * c ^ α = c ^ (α / 2) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have hc_comb2 : c ^ (-(α / 2)) * c = c ^ (1 - α / 2) := by
    nth_rw 2 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; congr 1; ring
  rw [hsub, hval1, hpunct.2, heval_l, heval_r, he_n, he_p, hZn, hZp]
  dsimp only [c]
  rw [← hc_comb1, ← hc_comb2]; ring

private lemma tendsto_yFrac_nhdsGT_zero {c s : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε / (c + s * ε)) (𝓝[>] 0) (𝓝 0) := by
  have hc_at : ContinuousAt (fun ε : ℝ ↦ ε / (c + s * ε)) 0 :=
    continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by simp [hc.ne'])
  simpa using hc_at.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_yFrac_pos {c s : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε / (c + s * ε) := by
  have hδs : 0 < c / (|s| + 1) := div_pos hc (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδs)] with
    ε (hpos : 0 < ε) (hε : ε < c / (|s| + 1))
  have hden : 0 < c + s * ε := by
    have h1 : |s * ε| ≤ |s| * (c / (|s| + 1)) := by
      rw [abs_mul, abs_of_pos hpos]; exact mul_le_mul_of_nonneg_left hε.le (abs_nonneg s)
    have h2 : |s| * (c / (|s| + 1)) < c := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hc, abs_nonneg s]
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
  exact div_pos hpos hden

private lemma tendsto_Z_atTop {c s : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ (ε / (c + s * ε)) ^ (-2 : ℝ) - 1) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun ε : ℝ ↦ ε / (c + s * ε)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_yFrac_nhdsGT_zero hc, tendsto_yFrac_pos hc⟩
  have hinv : Tendsto (fun y : ℝ ↦ y ^ (-2 : ℝ) - 1) (𝓝[>] 0) atTop := by
    have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc2 : ContinuousAt (fun y : ℝ ↦ y ^ 2) 0 :=
          (continuous_id.pow 2 : Continuous (fun y : ℝ ↦ y ^ 2)).continuousAt
        simpa using hc2.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun y hy ↦ sq_pos_of_pos (mem_Ioi.mp hy)
    have hinv0 := (tendsto_inv_nhdsGT_zero.comp hsq).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))
    refine hinv0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp [Real.rpow_neg hy.le, sub_eq_add_neg]
  exact hinv.comp h0

private lemma tendsto_collar_diff_zero {α t₀ K : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hK : 0 ≤ K) (h : ℝ → ℝ)
    (hcont : ∀ {η : ℝ}, 0 < η → ContinuousOn h (Icc η 1))
    (hbound : ∀ y ∈ Ioo (0 : ℝ) 1, ‖h y‖ ≤ K * y ^ (-α)) :
    Tendsto (fun ε : ℝ ↦
      (∫ y in Ioo (ε / ((1 - t₀ ^ 2) + t₀ * ε)) 1, h y) -
        (∫ y in Ioo (ε / ((1 - t₀ ^ 2) - t₀ * ε)) 1, h y))
      (𝓝[>] 0) (𝓝 0) := by
  set c := 1 - t₀ ^ 2
  let yNeg : ℝ → ℝ := fun ε ↦ ε / (c + t₀ * ε)
  let yPos : ℝ → ℝ := fun ε ↦ ε / (c - t₀ * ε)
  have hcont01 : ContinuousOn h (Ioo (0 : ℝ) 1) := fun y hy ↦
    ((hcont (half_pos hy.1)).continuousWithinAt
      ⟨by linarith [hy.1], hy.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hy.1]) hy.2))
  have hcol := tendsto_collar_integral hα0 hα2 ht₀ hK h hcont01 hbound
  have hnorm_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(∫ y in Ioo (yNeg ε) 1, h y) - ∫ y in Ioo (yPos ε) 1, h y‖ ≤
        ‖∫ y in Ioo (min (yNeg ε) (yPos ε)) (max (yNeg ε) (yPos ε)), h y‖ := by
    filter_upwards [eventually_mem_Ioo_min ht₀] with ε hε
    rcases yNeg_yPos_props ht₀ hε.1 hε.2 with ⟨_, _, _, hyN, hyP, _, _⟩
    have hint_sub : ∀ {a : ℝ}, 0 < a → a ≤ 1 → IntervalIntegrable h volume a 1 := fun {a} ha ha1 ↦
      (hcont ha).intervalIntegrable_of_Icc ha1
    have heq_int : (∫ y in Ioo (yNeg ε) 1, h y) - ∫ y in Ioo (yPos ε) 1, h y =
        ∫ y in (yNeg ε)..(yPos ε), h y := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hyN.2.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hyP.2.le]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hint_sub hyN.1 hyN.2.le).trans (hint_sub hyP.1 hyP.2.le).symm)
        (hint_sub hyP.1 hyP.2.le)
      linarith
    rw [heq_int]
    rcases le_total (yNeg ε) (yPos ε) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle]
    · rw [min_eq_right hle, max_eq_left hle, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_symm, norm_neg]
  refine squeeze_zero_norm' hnorm_eq ?_
  simpa only [yNeg, yPos, c, norm_zero] using hcol.norm

private lemma tendsto_dyda1D₀_trunc {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    Tendsto
      (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|},
        (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α))
      (𝓝[>] 0)
      (𝓝 (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2))) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  let yNeg : ℝ → ℝ := fun ε ↦ ε / (c + t₀ * ε)
  let yPos : ℝ → ℝ := fun ε ↦ ε / (c - t₀ * ε)
  let h_odd : ℝ → ℝ := fun y ↦
    t₀ * y * (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in {t : ℝ | ε < |t₀ - t|}, (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α) =
        (c ^ (α / 2) / α) * (ε ^ (-α) *
          (2 - (1 + (2 * t₀ / c) * ε - (1 / c) * ε ^ 2) ^ (α / 2) -
               (1 - (2 * t₀ / c) * ε - (1 / c) * ε ^ 2) ^ (α / 2))) +
        (1 / 2 : ℝ) * c ^ (1 - α / 2) *
          (∫ z in Ioo 0 (yNeg ε ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + c)) +
        (1 / 2 : ℝ) * c ^ (1 - α / 2) *
          (∫ z in Ioo 0 (yPos ε ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + c)) -
        c ^ (-(α / 2)) * ((∫ y in Ioo (yNeg ε) 1, h_odd y) - (∫ y in Ioo (yPos ε) 1, h_odd y)) :=
    (eventually_mem_Ioo_min ht₀).mono fun ε hε ↦ dyda1D₀_trunc_eq hα0 hα2 ht₀ hε.1 hε.2
  have hz_eval0 := integral_Ioi_rpow_div_add_pow (k := 1) le_rfl
    (by linarith : 0 < α / 2 - 1 + 1) (by norm_num; linarith) hc
  have hz_int : IntegrableOn (fun z : ℝ ↦ z ^ (α / 2 - 1) / (z + c)) (Ioi 0) := by
    simpa [pow_one] using hz_eval0.1
  have hz_val : ∫ z in Ioi (0 : ℝ), z ^ (α / 2 - 1) / (z + c) = c ^ (α / 2 - 1) * G₀ := by
    have h2 := hz_eval0.2
    simp only [pow_one, Nat.cast_one] at h2
    rw [h2, show α / 2 - 1 + 1 = α / 2 by ring, show 1 - (α / 2 - 1) - 1 = 1 - α / 2 by ring,
      ProbabilityTheory.beta, show α / 2 + (1 - α / 2) = 1 by ring, Real.Gamma_one, div_one]
  have hc_pow : c ^ (1 - α / 2) * c ^ (α / 2 - 1) = 1 := by
    rw [← Real.rpow_add hc, show (1 - α / 2) + (α / 2 - 1) = 0 by ring, Real.rpow_zero]
  have hz_lim_eq : (1 / 2 : ℝ) * c ^ (1 - α / 2) *
      (∫ z in Ioi (0 : ℝ), z ^ (α / 2 - 1) / (z + c)) = (1 / 2 : ℝ) * G₀ := by
    rw [hz_val]; calc (1 / 2 : ℝ) * c ^ (1 - α / 2) * (c ^ (α / 2 - 1) * G₀)
        = (1 / 2 : ℝ) * (c ^ (1 - α / 2) * c ^ (α / 2 - 1)) * G₀ := by ring
      _ = (1 / 2 : ℝ) * G₀ := by rw [hc_pow, mul_one]
  have hZneg_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < yNeg ε ^ (-2 : ℝ) - 1 :=
    (tendsto_Z_atTop (s := t₀) hc).eventually (eventually_gt_atTop 0)
  have hZpos_lim : Tendsto (fun ε : ℝ ↦ yPos ε ^ (-2 : ℝ) - 1) (𝓝[>] 0) atTop := by
    simpa only [yPos, sub_eq_add_neg, neg_mul] using tendsto_Z_atTop (s := -t₀) hc
  have hZpos_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < yPos ε ^ (-2 : ℝ) - 1 :=
    hZpos_lim.eventually (eventually_gt_atTop 0)
  have hlim_zneg : Tendsto
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * c ^ (1 - α / 2) *
        ∫ z in Ioo 0 (yNeg ε ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + c))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * G₀)) := by
    have ht1 := (tendsto_setIntegral_Ioo_atTop hz_int hZneg_pos
      (tendsto_Z_atTop (s := t₀) hc)).const_mul ((1 / 2 : ℝ) * c ^ (1 - α / 2))
    rwa [hz_lim_eq] at ht1
  have hlim_zpos : Tendsto
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * c ^ (1 - α / 2) *
        ∫ z in Ioo 0 (yPos ε ^ (-2 : ℝ) - 1), z ^ (α / 2 - 1) / (z + c))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * G₀)) := by
    have ht1 := (tendsto_setIntegral_Ioo_atTop hz_int hZpos_pos hZpos_lim).const_mul
      ((1 / 2 : ℝ) * c ^ (1 - α / 2))
    rwa [hz_lim_eq] at ht1
  have hbound_o : ∀ y ∈ Ioo (0 : ℝ) 1, ‖h_odd y‖ ≤ (|t₀| / c) * y ^ (-α) := by
    intro y hy
    have hy2_nonneg : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hpow_le : (1 - y ^ 2) ^ (α / 2) ≤ 1 :=
      Real.rpow_le_one hy2_nonneg (by nlinarith [sq_nonneg y]) (by linarith)
    have hden_ge : c ≤ 1 - t₀ ^ 2 * y ^ 2 := by
      have : t₀ ^ 2 ≥ 0 := sq_nonneg t₀; nlinarith [hy.1, hy.2]
    have h1 : y / y ^ (1 + α) = y ^ (-α) := by
      nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_sub hy.1]; congr 1; ring
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hy.1,
      abs_of_nonneg (Real.rpow_nonneg hy2_nonneg _),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hy.1 _) (hc.trans_le hden_ge))]
    calc |t₀| * y * (1 - y ^ 2) ^ (α / 2) / (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2))
        ≤ |t₀| * y * 1 / (y ^ (1 + α) * c) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (abs_nonneg t₀) hy.1.le) zero_le_one)
            (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (abs_nonneg t₀) hy.1.le))
            (mul_pos (Real.rpow_pos_of_pos hy.1 _) hc)
            (mul_le_mul_of_nonneg_left hden_ge (Real.rpow_pos_of_pos hy.1 _).le)
      _ = (|t₀| / c) * (y / y ^ (1 + α)) := by
            field_simp [(Real.rpow_pos_of_pos hy.1 _).ne', hc.ne']
      _ = (|t₀| / c) * y ^ (-α) := by rw [h1]
  have hlim_odd := (tendsto_collar_diff_zero hα0 hα2 ht₀ (div_nonneg (abs_nonneg t₀) hc.le)
    h_odd (fun {η} hη ↦ continuousOn_h_odd_dyda0 hα0 ht₀ hη) hbound_o).const_mul (c ^ (-(α / 2)))
  have hlim_sym := (tendsto_eps_neg_rpow_mul_sym_sub hα0 hα2 (2 * t₀ / c) (1 / c)).const_mul
    (c ^ (α / 2) / α)
  have htot := ((hlim_sym.add hlim_zneg).add hlim_zpos).sub hlim_odd
  rw [show c ^ (α / 2) / α * 0 + 1 / 2 * G₀ + 1 / 2 * G₀ - c ^ (-(α / 2)) * 0 = G₀ by ring]
    at htot
  exact htot.congr' (hev.mono fun ε hε ↦ hε.symm)

private lemma tendsto_trunc_eq_integral_Ioi_secondDiff {g : ℝ → ℝ} {t₀ α L : ℝ}
    (hg_diff : ContDiffAt ℝ 2 g t₀) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : Bornology.IsBounded (Set.range g)) (hα0 : 0 < α) (hα2 : α < 2)
    (htrunc : Tendsto (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|},
      (g t₀ - g t) / |t₀ - t| ^ (1 + α)) (𝓝[>] 0) (𝓝 L)) :
    ∫ r in Ioi (0 : ℝ), secondDiff g t₀ r * r ^ (-(1 + α)) = L := by
  have hpv := tendsto_principalValue_tempered (E := ℝ) (lam := 0) (α := α)
    hg_diff hg_meas hg_bdd hα0 hα2 le_rfl
  rw [temperedSingularIntegral_real_eq_integral_Ioi hg_diff hg_meas hg_bdd hα0 hα2] at hpv
  have hpv' : Tendsto
      (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|}, (g t₀ - g t) / |t₀ - t| ^ (1 + α))
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), secondDiff g t₀ r * r ^ (-(1 + α)))) := by
    refine hpv.congr fun ε ↦ ?_
    refine setIntegral_congr_fun
      (measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable)
      fun t _ ↦ ?_
    simp [Real.norm_eq_abs, Module.finrank_self]
  exact tendsto_nhds_unique hpv' htrunc

/-- First 1D Dyda identity: for `0 < α < 2` and `t₀ ∈ (-1, 1)`,
`∫_{r > 0} secondDiff (dyda1D₀ α) t₀ r * r ^ (-(1 + α)) dr = Γ(α / 2) * Γ(1 - α / 2)`. -/
theorem integral_Ioi_secondDiff_dyda1D₀ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ), secondDiff (dyda1D₀ α) t₀ r * r ^ (-(1 + α)) =
      Real.Gamma (α / 2) * Real.Gamma (1 - α / 2) :=
  tendsto_trunc_eq_integral_Ioi_secondDiff (contDiffAt_dyda1D₀ ht₀)
    (continuous_dyda1D₀ hα0).aestronglyMeasurable (isBounded_range_dyda1D₀ hα0) hα0 hα2
    (tendsto_dyda1D₀_trunc hα0 hα2 ht₀)

/-! ### 3. Remainder Moments `rem₁`, `rem₂`, `rem₃` -/

private lemma continuousOn_h_odd_rem1 {α t₀ η : ℝ} (hα0 : 0 < α) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hη0 : 0 < η) :
    ContinuousOn
      (fun y : ℝ ↦ y * (1 - y ^ 2) ^ (α / 2) * (1 + t₀ ^ 2 * y ^ 2) /
        (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2) ^ 2))
      (Icc η 1) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((continuousOn_id.mul ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      (fun _ ↦ Or.inr (by linarith))).continuousOn).mul
      ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).continuousOn))
  · refine (continuousOn_id.rpow_const fun y (hy : y ∈ Icc η 1) ↦
        Or.inl (hη0.trans_le hy.1).ne').mul ?_
    exact (((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).continuousOn)
  · intro y hy
    have hy0 : 0 < y := hη0.trans_le hy.1
    have hc_den : 0 < 1 - t₀ ^ 2 * y ^ 2 := by
      have : t₀ ^ 2 < 1 := by nlinarith [ht₀.1, ht₀.2]
      have : y ^ 2 ≤ 1 := by nlinarith [hy.2]
      nlinarith [sq_nonneg t₀, sq_nonneg y]
    exact mul_ne_zero (Real.rpow_pos_of_pos hy0 _).ne' (pow_ne_zero 2 hc_den.ne')

private lemma integral_h_even_rem1 {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn
      (fun y : ℝ ↦ 2 * t₀ * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2)
      (Ioo (0 : ℝ) 1) ∧
    ∫ y in Ioo (0 : ℝ) 1,
      2 * t₀ * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2 =
      (1 / 2 : ℝ) * (1 - t₀ ^ 2) ^ (α / 2 - 1) * α * t₀ *
        (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  let f : ℝ → ℝ := fun y ↦
    2 * t₀ * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2
  have hmeas : Measurable f :=
    ((measurable_const.mul (measurable_id.pow_const (1 - α))).mul
      ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const (α / 2))).div
      ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).measurable
  have hint : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    refine ((integrableOn_rpow_Ioo_zero_one (by linarith : (-1 : ℝ) < 1 - α)).const_mul
      (2 * |t₀| / c ^ 2)).mono' hmeas.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hpow_le : (1 - y ^ 2) ^ (α / 2) ≤ 1 :=
      Real.rpow_le_one hy2 (by nlinarith [sq_nonneg y]) (by linarith)
    have hden_ge : c ≤ 1 - t₀ ^ 2 * y ^ 2 := by
      have : t₀ ^ 2 ≥ 0 := sq_nonneg t₀; nlinarith [hy.1, hy.2]
    have hden_sq : c ^ 2 ≤ (1 - t₀ ^ 2 * y ^ 2) ^ 2 :=
      pow_le_pow_left₀ hc.le hden_ge 2
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.rpow_pos_of_pos hy0 _),
      abs_of_nonneg (Real.rpow_nonneg hy2 _),
      abs_of_pos (pow_pos (hc.trans_le hden_ge) 2)]
    calc 2 * |t₀| * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2
        ≤ 2 * |t₀| * y ^ (1 - α) * 1 / c ^ 2 :=
          div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg t₀))
              (Real.rpow_nonneg hy0.le _)) zero_le_one)
            (mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg t₀))
                (Real.rpow_nonneg hy0.le _)))
            (sq_pos_of_pos hc) hden_sq
      _ = (2 * |t₀| / c ^ 2) * y ^ (1 - α) := by ring
  refine ⟨hint, ?_⟩
  rw [integral_Ioo_zero_one_eq_integral_Ioi_inv_sqrt f]
  have hcongr : ∫ z in Ioi (0 : ℝ), (1 + z) ^ (-(3 / 2 : ℝ)) * f ((1 + z) ^ (-(1 / 2 : ℝ))) =
      2 * t₀ * ∫ z in Ioi (0 : ℝ), z ^ (α / 2) / (z + c) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have h1z : 0 < 1 + z := by linarith
    have hsq : ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + z)⁻¹ := inv_sqrt_sq (by linarith)
    dsimp only [f]
    rw [hsq, ← Real.rpow_mul h1z.le, show -(1 / 2 : ℝ) * (1 - α) = α / 2 - 1 / 2 by ring]
    have h1y : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    have hden : 1 - t₀ ^ 2 * (1 + z)⁻¹ = (z + c) / (1 + z) := by
      simp only [c]; field_simp; ring
    rw [h1y, hden, Real.div_rpow hz.le h1z.le, div_pow]
    have hpow_1z : (1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - 1 / 2) *
        ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ 2 = 1 := by
      rw [← Real.rpow_neg h1z.le, ← Real.rpow_natCast (1 + z) 2,
        ← Real.rpow_add h1z, ← Real.rpow_add h1z, ← Real.rpow_add h1z,
        show -(3 / 2 : ℝ) + (α / 2 - 1 / 2) + -(α / 2) + (2 : ℕ) = 0 by norm_num; ring,
        Real.rpow_zero]
    have ha : (1 + z) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
    have hzc : z + c ≠ 0 := by linarith
    calc (1 + z) ^ (-(3 / 2 : ℝ)) *
          (2 * t₀ * (1 + z) ^ (α / 2 - 1 / 2) * (z ^ (α / 2) / (1 + z) ^ (α / 2)) /
            ((z + c) ^ 2 / (1 + z) ^ 2))
        = 2 * t₀ * ((1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - 1 / 2) *
            ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ 2) * (z ^ (α / 2) / (z + c) ^ 2) := by
              field_simp [h1z.ne', ha, hzc]
      _ = 2 * t₀ * (z ^ (α / 2) / (z + c) ^ 2) := by rw [hpow_1z, mul_one]
  have hev := integral_Ioi_rpow_div_add_pow (k := 2) (by norm_num)
    (by linarith : 0 < α / 2 + 1) (by norm_num; linarith) hc
  rw [hcongr, hev.2, Nat.cast_two, show α / 2 + 1 - 2 = α / 2 - 1 by ring,
    show 2 - α / 2 - 1 = 1 - α / 2 by ring, beta_half_add_one_one_sub_half hα0]
  ring

private lemma dyda1D_rem₁_trunc_eq {α t₀ ε : ℝ} (hα0 : 0 < α) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hε0 : 0 < ε) (hε1 : ε < min (1 + t₀) (1 - t₀)) :
    let c := 1 - t₀ ^ 2
    let yNeg := ε / (c + t₀ * ε)
    let yPos := ε / (c - t₀ * ε)
    let h₁_even : ℝ → ℝ := fun y ↦
      2 * t₀ * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2
    let h₁_odd : ℝ → ℝ := fun y ↦
      y * (1 - y ^ 2) ^ (α / 2) * (1 + t₀ ^ 2 * y ^ 2) /
        (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2) ^ 2)
    ∫ t in {t : ℝ | ε < |t₀ - t|}, -(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
      c ^ (1 - α / 2) *
        ((∫ y in Ioo yNeg 1, h₁_even y) + (∫ y in Ioo yPos 1, h₁_even y) +
          ((∫ y in Ioo yNeg 1, h₁_odd y) - (∫ y in Ioo yPos 1, h₁_odd y))) := by
  dsimp only
  set c := 1 - t₀ ^ 2
  set yNeg := ε / (c + t₀ * ε)
  set yPos := ε / (c - t₀ * ε)
  let h₁_even : ℝ → ℝ := fun y ↦
    2 * t₀ * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2
  let h₁_odd : ℝ → ℝ := fun y ↦
    y * (1 - y ^ 2) ^ (α / 2) * (1 + t₀ ^ 2 * y ^ 2) /
      (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2) ^ 2)
  rcases yNeg_yPos_props ht₀ hε0 hε1 with ⟨hc, _, _, hyN, hyP, hmi_l, hmi_r⟩
  have ht0l : -1 < t₀ - ε := by linarith [hε1.trans_le (min_le_left _ _)]
  have ht0r : t₀ + ε < 1 := by linarith [hε1.trans_le (min_le_right _ _)]
  let F₁ : ℝ → ℝ := fun t ↦ -(t - t₀) * dyda1D₀ α t
  have hF₁_cont : Continuous F₁ :=
    (continuous_id.sub continuous_const).neg.mul (continuous_dyda1D₀ hα0)
  have hF₁_supp : ∀ t ∉ Ioo (-1 : ℝ) 1, F₁ t = 0 := fun t ht ↦ by
    simp [F₁, dyda1D₀_eq_zero_of_notMem hα0 ht]
  have hF₁_bdd : ∀ t : ℝ, |F₁ t| ≤ 2 := fun t ↦ by
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have h0 := dyda1D₀_mem_Icc hα0 t
      have hsub : |-(t - t₀)| ≤ 2 := by
        rw [abs_neg, abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
      rw [abs_mul, abs_of_nonneg h0.1]
      exact (mul_le_mul hsub h0.2 h0.1 (by norm_num)).trans (by norm_num)
    · rw [hF₁_supp t ht, abs_zero]; norm_num
  have hpunct := integral_punctured_of_support_Ioo hα0 hε0 ht0l ht0r hF₁_cont hF₁_supp hF₁_bdd
  have hmob_l := integral_Ioo_mobius ht₀ le_rfl (by linarith [ht₀.2]) ht0l
    (fun t ↦ F₁ t / |t₀ - t| ^ (1 + α))
  rw [mobiusInv_neg_one ht₀, hmi_l] at hmob_l
  have hmob_r := integral_Ioo_mobius ht₀ (by linarith [ht₀.1]) le_rfl ht0r
    (fun t ↦ F₁ t / |t₀ - t| ^ (1 + α))
  rw [mobiusInv_one ht₀, hmi_r] at hmob_r
  have hc_pow : c * c ^ (-(α / 2)) = c ^ (1 - α / 2) := by
    nth_rw 1 [← Real.rpow_one c]
    rw [← Real.rpow_add hc]; rfl
  have hcont_even : ∀ {η : ℝ}, 0 < η → ContinuousOn h₁_even (Icc η 1) := by
    intro η hη0
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun y (hy : y ∈ Icc η 1) ↦
          Or.inl (hη0.trans_le hy.1).ne')).mul
        ((continuous_const.sub (continuous_id.pow 2)).rpow_const
          fun _ ↦ Or.inr (by linarith)).continuousOn)
    · exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow
        2).continuousOn
    · intro y hy
      have hden : 0 < 1 - t₀ ^ 2 * y ^ 2 := by
        have : t₀ ^ 2 < 1 := by nlinarith [ht₀.1, ht₀.2]
        have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2, hη0]
        nlinarith [sq_nonneg t₀, sq_nonneg y]
      exact pow_ne_zero 2 hden.ne'
  have hcont_even_n : IntegrableOn h₁_even (Ioo yNeg 1) :=
    (hcont_even hyN.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcont_even_p : IntegrableOn h₁_even (Ioo yPos 1) :=
    (hcont_even hyP.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hodd_n : IntegrableOn h₁_odd (Ioo yNeg 1) :=
    (continuousOn_h_odd_rem1 hα0 ht₀ hyN.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hodd_p : IntegrableOn h₁_odd (Ioo yPos 1) :=
    (continuousOn_h_odd_rem1 hα0 ht₀ hyP.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have heval_r : ∫ t in Ioo (t₀ + ε) 1, F₁ t / |t₀ - t| ^ (1 + α) =
      c ^ (1 - α / 2) * ((∫ y in Ioo yPos 1, h₁_even y) - ∫ y in Ioo yPos 1, h₁_odd y) := by
    rw [hmob_r]
    have hcongr_r : ∫ y in Ioo yPos 1,
          ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
            (F₁ (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α)) =
        ∫ y in Ioo yPos 1, c ^ (1 - α / 2) * h₁_even y - c ^ (1 - α / 2) * h₁_odd y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := hyP.1.trans hy.1
      have h1ty : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have h1ny : 1 - t₀ * y ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hmob := mobius_dyda0_integrand hα0 ht₀ ⟨by linarith, hy.2⟩ hy0.ne'
      have hsub := mobius_sub h1ty
      have heq_f : ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
            (F₁ (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α)) =
          -(mobius t₀ y - t₀) *
            (((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
              (dyda1D₀ α (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α))) := by
        dsimp only [F₁]; ring
      rw [heq_f, hmob, hsub, abs_of_pos hy0]
      have hy1a : y ^ (1 - α) = y ^ 2 / y ^ (1 + α) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]; congr 1; norm_num; ring
      have hfac : 1 - t₀ ^ 2 * y ^ 2 = (1 + t₀ * y) * (1 - t₀ * y) := by ring
      have hden2 : 1 - t₀ ^ 2 * y ^ 2 ≠ 0 := by nlinarith [ht₀.1, ht₀.2, hy0, hy.2]
      have hpow_ne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      rw [← hc_pow]
      dsimp only [h₁_even, h₁_odd, c]
      rw [hy1a, hfac]
      field_simp
      ring
    rw [hcongr_r, integral_sub (hcont_even_p.const_mul _) (hodd_p.const_mul _),
      integral_const_mul, integral_const_mul, ← mul_sub]
  have heval_l : ∫ t in Ioo (-1 : ℝ) (t₀ - ε), F₁ t / |t₀ - t| ^ (1 + α) =
      c ^ (1 - α / 2) * ((∫ y in Ioo yNeg 1, h₁_even y) + ∫ y in Ioo yNeg 1, h₁_odd y) := by
    rw [hmob_l]
    have himg_neg : (fun y : ℝ ↦ -y) '' Ioo yNeg 1 = Ioo (-1 : ℝ) (-yNeg) := by
      ext y; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨u, ⟨hu1, hu2⟩, hEq⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
    have hderiv_neg : ∀ y ∈ Ioo yNeg 1, HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Ioo yNeg 1) y :=
      fun y _ ↦ (hasDerivAt_id y).neg.hasDerivWithinAt
    have hinj_neg : InjOn (fun y : ℝ ↦ -y) (Ioo yNeg 1) := fun _ _ _ _ h ↦ neg_inj.mp h
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_neg hinj_neg
      (fun y : ℝ ↦ ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
        (F₁ (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α)))
    rw [himg_neg] at hcov
    rw [hcov]
    trans ∫ y in Ioo yNeg 1, c ^ (1 - α / 2) * h₁_even y + c ^ (1 - α / 2) * h₁_odd y
    · refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := hyN.1.trans hy.1
      have h1p : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hden1 : 1 - t₀ * y ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
      have hsub_ty : 1 + t₀ * (-y) = 1 - t₀ * y := by ring
      have h1ty : 1 + t₀ * (-y) ≠ 0 := by rw [hsub_ty]; exact hden1
      have hmob := mobius_dyda0_integrand hα0 ht₀ ⟨by linarith [hy.2], by linarith⟩
        (neg_ne_zero.mpr hy0.ne')
      have hsub := mobius_sub h1ty
      rw [abs_neg, abs_one, one_smul]
      have heq_f : ((1 - t₀ ^ 2) / (1 + t₀ * (-y)) ^ 2) *
            (F₁ (mobius t₀ (-y)) / |t₀ - mobius t₀ (-y)| ^ (1 + α)) =
          -(mobius t₀ (-y) - t₀) *
            (((1 - t₀ ^ 2) / (1 + t₀ * (-y)) ^ 2) *
              (dyda1D₀ α (mobius t₀ (-y)) / |t₀ - mobius t₀ (-y)| ^ (1 + α))) := by
        dsimp only [F₁]; ring
      rw [heq_f, hmob, hsub, abs_neg, abs_of_pos hy0, neg_sq]
      have hy1a : y ^ (1 - α) = y ^ 2 / y ^ (1 + α) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]; congr 1; norm_num; ring
      have hfac : 1 - t₀ ^ 2 * y ^ 2 = (1 + t₀ * y) * (1 - t₀ * y) := by ring
      have hpow_ne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      rw [← hc_pow]; dsimp only [h₁_even, h₁_odd, c]; rw [hy1a, hsub_ty, hfac]; field_simp; ring
    · rw [integral_add (hcont_even_n.const_mul _) (hodd_n.const_mul _),
        integral_const_mul, integral_const_mul, ← mul_add]
  change ∫ t in {t : ℝ | ε < |t₀ - t|}, F₁ t / |t₀ - t| ^ (1 + α) = _
  rw [hpunct.2, heval_l, heval_r]; ring

private lemma tendsto_dyda1D_rem₁ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    Tendsto
      (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|},
        -(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
      (𝓝[>] 0)
      (𝓝 (α * t₀ * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)))) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  let yNeg : ℝ → ℝ := fun ε ↦ ε / (c + t₀ * ε)
  let yPos : ℝ → ℝ := fun ε ↦ ε / (c - t₀ * ε)
  let h₁_even : ℝ → ℝ := fun y ↦
    2 * t₀ * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) / (1 - t₀ ^ 2 * y ^ 2) ^ 2
  let h₁_odd : ℝ → ℝ := fun y ↦
    y * (1 - y ^ 2) ^ (α / 2) * (1 + t₀ ^ 2 * y ^ 2) /
      (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2) ^ 2)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in {t : ℝ | ε < |t₀ - t|}, -(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
        c ^ (1 - α / 2) *
          ((∫ y in Ioo (yNeg ε) 1, h₁_even y) + (∫ y in Ioo (yPos ε) 1, h₁_even y) +
            ((∫ y in Ioo (yNeg ε) 1, h₁_odd y) - (∫ y in Ioo (yPos ε) 1, h₁_odd y))) :=
    (eventually_mem_Ioo_min ht₀).mono fun ε hε ↦ dyda1D_rem₁_trunc_eq hα0 ht₀ hε.1 hε.2
  have heven := integral_h_even_rem1 hα0 hα2 ht₀
  have hyN_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < yNeg ε := tendsto_yFrac_pos (s := t₀) hc
  have hyP_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < yPos ε := by
    simpa only [yPos, sub_eq_add_neg, neg_mul] using tendsto_yFrac_pos (s := -t₀) hc
  have hyN_lim : Tendsto yNeg (𝓝[>] 0) (𝓝 0) := tendsto_yFrac_nhdsGT_zero (s := t₀) hc
  have hyP_lim : Tendsto yPos (𝓝[>] 0) (𝓝 0) := by
    simpa only [yPos, sub_eq_add_neg, neg_mul] using tendsto_yFrac_nhdsGT_zero (s := -t₀) hc
  have hlim_en : Tendsto (fun ε : ℝ ↦ ∫ y in Ioo (yNeg ε) 1, h₁_even y) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * c ^ (α / 2 - 1) * α * t₀ * G₀)) := by
    have h := tendsto_setIntegral_Ioo_zero_one heven.1 hyN_pos hyN_lim
    rwa [heven.2] at h
  have hlim_ep : Tendsto (fun ε : ℝ ↦ ∫ y in Ioo (yPos ε) 1, h₁_even y) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * c ^ (α / 2 - 1) * α * t₀ * G₀)) := by
    have h := tendsto_setIntegral_Ioo_zero_one heven.1 hyP_pos hyP_lim
    rwa [heven.2] at h
  have hbound_o : ∀ y ∈ Ioo (0 : ℝ) 1, ‖h₁_odd y‖ ≤ ((1 + t₀ ^ 2) / c ^ 2) * y ^ (-α) := by
    intro y hy
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hpow_le : (1 - y ^ 2) ^ (α / 2) ≤ 1 :=
      Real.rpow_le_one hy2 (by nlinarith [sq_nonneg y]) (by linarith)
    have hnum_le : 1 + t₀ ^ 2 * y ^ 2 ≤ 1 + t₀ ^ 2 := by
      have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      nlinarith [sq_nonneg t₀]
    have hden_ge : c ≤ 1 - t₀ ^ 2 * y ^ 2 := by
      have : t₀ ^ 2 ≥ 0 := sq_nonneg t₀; nlinarith [hy.1, hy.2]
    have hden_sq : c ^ 2 ≤ (1 - t₀ ^ 2 * y ^ 2) ^ 2 := pow_le_pow_left₀ hc.le hden_ge 2
    have h1 : y / y ^ (1 + α) = y ^ (-α) := by
      nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_sub hy.1]; congr 1; ring
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hy.1,
      abs_of_nonneg (Real.rpow_nonneg hy2 _),
      abs_of_nonneg (by positivity : 0 ≤ 1 + t₀ ^ 2 * y ^ 2),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hy.1 _) (pow_pos (hc.trans_le hden_ge) 2))]
    calc y * (1 - y ^ 2) ^ (α / 2) * (1 + t₀ ^ 2 * y ^ 2) /
            (y ^ (1 + α) * (1 - t₀ ^ 2 * y ^ 2) ^ 2)
        ≤ y * 1 * (1 + t₀ ^ 2) / (y ^ (1 + α) * c ^ 2) :=
          div_le_div₀ (mul_nonneg (mul_nonneg hy.1.le zero_le_one) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hy.1.le) hnum_le
              (by positivity) (mul_nonneg hy.1.le zero_le_one))
            (mul_pos (Real.rpow_pos_of_pos hy.1 _) (sq_pos_of_pos hc))
            (mul_le_mul_of_nonneg_left hden_sq (Real.rpow_pos_of_pos hy.1 _).le)
      _ = ((1 + t₀ ^ 2) / c ^ 2) * (y / y ^ (1 + α)) := by
            field_simp [(Real.rpow_pos_of_pos hy.1 _).ne', hc.ne']
      _ = ((1 + t₀ ^ 2) / c ^ 2) * y ^ (-α) := by rw [h1]
  have hlim_odd := tendsto_collar_diff_zero hα0 hα2 ht₀ (by positivity) h₁_odd
    (fun {η} hη ↦ continuousOn_h_odd_rem1 hα0 ht₀ hη) hbound_o
  have htot := ((hlim_en.add hlim_ep).add hlim_odd).const_mul (c ^ (1 - α / 2))
  have hc_pow : c ^ (1 - α / 2) * c ^ (α / 2 - 1) = 1 := by
    rw [← Real.rpow_add hc, show (1 - α / 2) + (α / 2 - 1) = 0 by ring, Real.rpow_zero]
  have hlim_eq : c ^ (1 - α / 2) *
      ((1 / 2 * c ^ (α / 2 - 1) * α * t₀ * G₀) +
        (1 / 2 * c ^ (α / 2 - 1) * α * t₀ * G₀) + 0) = α * t₀ * G₀ := by
    calc c ^ (1 - α / 2) *
          ((1 / 2 * c ^ (α / 2 - 1) * α * t₀ * G₀) +
            (1 / 2 * c ^ (α / 2 - 1) * α * t₀ * G₀) + 0)
        = (c ^ (1 - α / 2) * c ^ (α / 2 - 1)) * (α * t₀ * G₀) := by ring
      _ = α * t₀ * G₀ := by rw [hc_pow, one_mul]
  rw [hlim_eq] at htot
  exact htot.congr' (hev.mono fun ε hε ↦ hε.symm)

private lemma integrableOn_abs_sub_rpow_Ioo (t₀ p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ |t - t₀| ^ p) (Ioo (-1 : ℝ) 1) := by
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (1 - t₀) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (t₀ + 1) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hright : IntegrableOn (fun t : ℝ ↦ |t - t₀| ^ p) (Ioc t₀ 1) := by
    have h1 := (hi1.comp_sub_right t₀).1
    rw [zero_add, sub_add_cancel] at h1
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_of_nonneg (by linarith [ht.1])]
  have hleft : IntegrableOn (fun t : ℝ ↦ |t - t₀| ^ p) (Ioc (-1 : ℝ) t₀) := by
    have h2 := (hi2.comp_sub_left t₀).2
    rw [sub_zero, show t₀ - (t₀ + 1) = -1 by ring] at h2
    refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  exact (hleft.union hright).mono_set fun t ht ↦ by
    rcases le_or_gt t t₀ with hle | hlt
    · exact Or.inl ⟨ht.1, hle⟩
    · exact Or.inr ⟨hlt, ht.2.le⟩

private lemma integrable_remPow {α t₀ : ℝ} (hα0 : 0 < α)
    (k : ℕ) (hkα : -1 < ((k : ℝ) - 1) - α) :
    let F : ℝ → ℝ := fun t ↦ (t - t₀) ^ k * dyda1D₀ α t / |t₀ - t| ^ (1 + α)
    Integrable F volume ∧ ∫ t : ℝ, F t = ∫ t in Ioo (-1 : ℝ) 1, F t := by
  let F : ℝ → ℝ := fun t ↦ (t - t₀) ^ k * dyda1D₀ α t / |t₀ - t| ^ (1 + α)
  have hF_meas : Measurable F :=
    (((continuous_id.sub continuous_const).pow k).measurable.mul
      (continuous_dyda1D₀ hα0).measurable).div
      ((continuous_const.sub continuous_id).abs.measurable.pow_const (1 + α))
  have hF_supp : ∀ t ∉ Ioo (-1 : ℝ) 1, F t = 0 := fun t ht ↦ by
    simp [F, dyda1D₀_eq_zero_of_notMem hα0 ht]
  have hint_Ioo : IntegrableOn F (Ioo (-1 : ℝ) 1) := by
    refine (integrableOn_abs_sub_rpow_Ioo t₀ _ hkα).mono'
      hF_meas.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_
    have h0 := dyda1D₀_mem_Icc hα0 t
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg h0.1,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_sub_comm t₀ t]
    by_cases hne : t - t₀ = 0
    · rcases k with _ | k'
      · simp [hne, Real.zero_rpow (by linarith : (1 + α : ℝ) ≠ 0), Real.rpow_nonneg]
      · simp [hne, Real.rpow_nonneg]
    · have hpos : 0 < |t - t₀| := abs_pos.mpr hne
      have hpow : |t - t₀| ^ k / |t - t₀| ^ (1 + α) = |t - t₀| ^ (((k : ℝ) - 1) - α) := by
        rw [← Real.rpow_natCast |t - t₀| k, ← Real.rpow_sub hpos]; congr 1; ring
      calc |t - t₀| ^ k * dyda1D₀ α t / |t - t₀| ^ (1 + α)
          ≤ |t - t₀| ^ k * 1 / |t - t₀| ^ (1 + α) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h0.2 (pow_nonneg hpos.le k))
              (Real.rpow_nonneg hpos.le _)
        _ = |t - t₀| ^ (((k : ℝ) - 1) - α) := by rw [mul_one, hpow]
  have hind : F = (Ioo (-1 : ℝ) 1).indicator F := by
    ext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 1 <;> simp [ht, hF_supp]
  refine ⟨?_, ?_⟩
  · change Integrable F volume
    rw [hind]; exact (integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo
  · change ∫ t : ℝ, F t = _
    conv_lhs => rw [hind, integral_indicator measurableSet_Ioo]

private lemma integral_remPow_eq_Ioo_pos {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    let c := 1 - t₀ ^ 2
    let g : ℝ → ℝ := fun y ↦
      c ^ ((k : ℝ) - α / 2) *
        (y ^ k * (1 - y ^ 2) ^ (α / 2) / (|y| ^ (1 + α) * (1 + t₀ * y) ^ (k + 1)))
    Integrable (fun t : ℝ ↦ (t - t₀) ^ k * dyda1D₀ α t / |t₀ - t| ^ (1 + α)) volume ∧
      ∫ t : ℝ, (t - t₀) ^ k * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
        ∫ y in Ioo (0 : ℝ) 1, (g y + g (-y)) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  have hkα : -1 < ((k : ℝ) - 1) - α := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbase := integrable_remPow (t₀ := t₀) hα0 k hkα
  refine ⟨hbase.1, ?_⟩
  let F : ℝ → ℝ := fun t ↦ (t - t₀) ^ k * dyda1D₀ α t / |t₀ - t| ^ (1 + α)
  have hmob := integral_Ioo_mobius ht₀ le_rfl le_rfl (by norm_num : (-1 : ℝ) < 1) F
  rw [mobiusInv_neg_one ht₀, mobiusInv_one ht₀] at hmob
  let g : ℝ → ℝ := fun y ↦
    c ^ ((k : ℝ) - α / 2) *
      (y ^ k * (1 - y ^ 2) ^ (α / 2) / (|y| ^ (1 + α) * (1 + t₀ * y) ^ (k + 1)))
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) := by
    have hg_meas : Measurable g :=
      measurable_const.mul
        (((continuous_id.pow k).measurable.mul
          ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const (α / 2))).div
          ((continuous_abs.measurable.pow_const (1 + α)).mul
            ((continuous_const.add (continuous_const.mul continuous_id)).pow (k + 1)).measurable))
    have h1t_lb : 0 < 1 - |t₀| := by linarith [abs_lt.mpr ht₀]
    refine ((integrableOn_abs_rpow_Ioo (by linarith : (-1 : ℝ) < ((k : ℝ) - 1) - α)).const_mul
      (c ^ ((k : ℝ) - α / 2) / (1 - |t₀|) ^ (k + 1))).mono'
      hg_meas.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hpow_le : (1 - y ^ 2) ^ (α / 2) ≤ 1 :=
      Real.rpow_le_one hy2 (by nlinarith [sq_nonneg y]) (by linarith)
    have h1ty : 1 - |t₀| ≤ 1 + t₀ * y := by
      have h1 : |t₀ * y| ≤ |t₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t₀) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      linarith [(abs_le.mp h1).1]
    have hden : (1 - |t₀|) ^ (k + 1) ≤ (1 + t₀ * y) ^ (k + 1) :=
      pow_le_pow_left₀ h1t_lb.le h1ty (k + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc _),
      abs_div, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hy2 _),
      abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
      abs_of_pos (pow_pos (h1t_lb.trans_le h1ty) (k + 1))]
    by_cases hy0 : y = 0
    · simp only [hy0, abs_zero, zero_pow (by omega : k ≠ 0), zero_mul, zero_div, mul_zero]
      exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hc _).le (pow_nonneg h1t_lb.le _))
        (Real.rpow_nonneg le_rfl _)
    · have hya : 0 < |y| := abs_pos.mpr hy0
      have hpy : |y| ^ k / |y| ^ (1 + α) = |y| ^ (((k : ℝ) - 1) - α) := by
        rw [← Real.rpow_natCast |y| k, ← Real.rpow_sub hya]; congr 1; ring
      calc c ^ ((k : ℝ) - α / 2) *
            (|y| ^ k * (1 - y ^ 2) ^ (α / 2) / (|y| ^ (1 + α) * (1 + t₀ * y) ^ (k + 1)))
          ≤ c ^ ((k : ℝ) - α / 2) * (|y| ^ k * 1 / (|y| ^ (1 + α) * (1 - |t₀|) ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (mul_nonneg (pow_nonneg hya.le k) zero_le_one)
                (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hya.le k))
                (mul_pos (Real.rpow_pos_of_pos hya _) (pow_pos h1t_lb (k + 1)))
                (mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hya.le _)))
              (Real.rpow_pos_of_pos hc _).le
        _ = (c ^ ((k : ℝ) - α / 2) / (1 - |t₀|) ^ (k + 1)) * (|y| ^ k / |y| ^ (1 + α)) := by
              field_simp [(Real.rpow_pos_of_pos hya _).ne', (pow_pos h1t_lb (k + 1)).ne']
        _ = (c ^ ((k : ℝ) - α / 2) / (1 - |t₀|) ^ (k + 1)) * |y| ^ (((k : ℝ) - 1) - α) := by
              rw [hpy]
  have hcongr : ∀ᵐ y ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
      ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) * F (mobius t₀ y) = g y := by
    have hne0 : ∀ᵐ y : ℝ ∂(volume.restrict (Ioo (-1 : ℝ) 1)), y ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    refine (ae_restrict_mem measurableSet_Ioo).mp (hne0.mono fun y hy0 hy ↦ ?_)
    have h1ty : 0 < 1 + t₀ * y := one_add_mul_pos_of_mem_Icc ht₀ ⟨hy.1.le, hy.2.le⟩
    have hmob := mobius_dyda0_integrand hα0 ht₀ hy hy0
    have hsub := mobius_sub h1ty.ne'
    have heq_f : ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) * F (mobius t₀ y) =
        (mobius t₀ y - t₀) ^ k *
          (((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) *
            (dyda1D₀ α (mobius t₀ y) / |t₀ - mobius t₀ y| ^ (1 + α))) := by
      dsimp only [F]; ring
    rw [heq_f, hmob, hsub]
    have hc_pow : c ^ k * c ^ (-(α / 2)) = c ^ ((k : ℝ) - α / 2) := by
      rw [← Real.rpow_natCast c k, ← Real.rpow_add hc]; rfl
    have hpow_ne : |y| ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hy0) _).ne'
    rw [div_pow, mul_pow, pow_succ]; dsimp only [g]; rw [← hc_pow]; dsimp only [c]
    field_simp [h1ty.ne', hpow_ne]; ring
  rw [hbase.2, hmob, integral_congr_ae hcongr, integral_Ioo_neg_one_one_split hg_int]

private lemma inv_sqrt_pow_cancel {z α : ℝ} (hz : 0 < z) (m : ℕ) :
    (1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - ((m : ℝ) - 3 / 2)) *
      ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ m = 1 := by
  have h1z : 0 < 1 + z := by linarith
  rw [← Real.rpow_neg h1z.le, ← Real.rpow_natCast (1 + z) m,
    ← Real.rpow_add h1z, ← Real.rpow_add h1z, ← Real.rpow_add h1z,
    show -(3 / 2 : ℝ) + (α / 2 - ((m : ℝ) - 3 / 2)) + -(α / 2) + (m : ℝ) = 0 by ring,
    Real.rpow_zero]

private lemma integral_dyda1D_rem₂ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α)) volume ∧
      ∫ t : ℝ, (t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
        (α / 2 + (α / 2) * (1 - α) * t₀ ^ 2) *
          (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  have hbase := integral_remPow_eq_Ioo_pos hα0 hα2 ht₀ (k := 2) le_rfl
  refine ⟨hbase.1, ?_⟩
  let φ : ℝ → ℝ := fun y ↦
    2 * y ^ (1 - α) * (1 - y ^ 2) ^ (α / 2) * (1 + 3 * t₀ ^ 2 * y ^ 2) /
      (1 - t₀ ^ 2 * y ^ 2) ^ 3
  have hsplit : ∫ t : ℝ, (t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
      c ^ (2 - α / 2) * ∫ y in Ioo (0 : ℝ) 1, φ y := by
    rw [hbase.2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have h1p : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
    have h1n : 1 - t₀ * y ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
    have hsub : 1 + t₀ * (-y) = 1 - t₀ * y := by ring
    have hfac : 1 - t₀ ^ 2 * y ^ 2 = (1 + t₀ * y) * (1 - t₀ * y) := by ring
    have hy1a : y ^ (1 - α) = y ^ 2 / y ^ (1 + α) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]; congr 1; norm_num; ring
    have hpow_ne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    dsimp only [φ]; rw [abs_neg, abs_of_pos hy0, neg_sq, hsub, hfac, hy1a]
    simp only [Nat.cast_ofNat]; field_simp [h1p, h1n, hpow_ne]; ring
  rw [hsplit, integral_Ioo_zero_one_eq_integral_Ioi_inv_sqrt φ]
  have hev2 := integral_Ioi_rpow_div_add_pow (k := 2) (by norm_num)
    (by linarith : 0 < α / 2 + 1) (by norm_num; linarith) hc
  have hev3 := integral_Ioi_rpow_div_add_pow (k := 3) (by norm_num)
    (by linarith : 0 < α / 2 + 1) (by norm_num; linarith) hc
  have hcongr_z : ∫ z in Ioi (0 : ℝ), (1 + z) ^ (-(3 / 2 : ℝ)) * φ ((1 + z) ^ (-(1 / 2 : ℝ))) =
      2 * ((∫ z in Ioi (0 : ℝ), z ^ (α / 2) / (z + c) ^ 2) +
        4 * t₀ ^ 2 * (∫ z in Ioi (0 : ℝ), z ^ (α / 2) / (z + c) ^ 3)) := by
    rw [← integral_const_mul (4 * t₀ ^ 2), ← integral_add hev2.1 (hev3.1.const_mul _),
      ← integral_const_mul 2]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have h1z : 0 < 1 + z := by linarith
    have hsq : ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + z)⁻¹ := inv_sqrt_sq (by linarith)
    dsimp only [φ]
    rw [hsq, ← Real.rpow_mul h1z.le, show -(1 / 2 : ℝ) * (1 - α) = α / 2 - 1 / 2 by ring]
    have h1y : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    have hnum : 1 + 3 * t₀ ^ 2 * (1 + z)⁻¹ = (z + c + 4 * t₀ ^ 2) / (1 + z) := by
      simp only [c]; field_simp; ring
    have hden : 1 - t₀ ^ 2 * (1 + z)⁻¹ = (z + c) / (1 + z) := by
      simp only [c]; field_simp; ring
    rw [h1y, hnum, hden, Real.div_rpow hz.le h1z.le, div_pow]
    have hpow_1z : (1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - 1 / 2) *
        ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ 2 = 1 := by
      have h := inv_sqrt_pow_cancel (α := α) hz 2; norm_num at h; exact h
    have ha : (1 + z) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
    have hzc : z + c ≠ 0 := by linarith
    calc (1 + z) ^ (-(3 / 2 : ℝ)) *
          (2 * (1 + z) ^ (α / 2 - 1 / 2) * (z ^ (α / 2) / (1 + z) ^ (α / 2)) *
            ((z + c + 4 * t₀ ^ 2) / (1 + z)) / ((z + c) ^ 3 / (1 + z) ^ 3))
        = 2 * ((1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - 1 / 2) *
            ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ 2) *
            (z ^ (α / 2) * (z + c + 4 * t₀ ^ 2) / (z + c) ^ 3) := by field_simp [h1z.ne', ha, hzc]
      _ = 2 * (z ^ (α / 2) / (z + c) ^ 2 + 4 * t₀ ^ 2 * (z ^ (α / 2) / (z + c) ^ 3)) := by
            rw [hpow_1z, mul_one]; field_simp [hzc]
  rw [hcongr_z, hev2.2, hev3.2]
  simp only [Nat.cast_ofNat]
  rw [show α / 2 + 1 - 2 = α / 2 - 1 by ring, show 2 - α / 2 - 1 = 1 - α / 2 by ring,
    show α / 2 + 1 - 3 = α / 2 - 2 by ring, show 3 - α / 2 - 1 = 2 - α / 2 by ring,
    beta_half_add_one_one_sub_half hα0, beta_half_add_one_two_sub_half hα0 hα2]
  have hc1 : c ^ (2 - α / 2) * c ^ (α / 2 - 1) = c := by
    rw [← Real.rpow_add hc, show (2 - α / 2) + (α / 2 - 1) = 1 by ring, Real.rpow_one]
  have hc2 : c ^ (2 - α / 2) * c ^ (α / 2 - 2) = 1 := by
    rw [← Real.rpow_add hc, show (2 - α / 2) + (α / 2 - 2) = 0 by ring, Real.rpow_zero]
  calc c ^ (2 - α / 2) * (1 / 2 * (2 * (c ^ (α / 2 - 1) * (α / 2 * G₀) +
          4 * t₀ ^ 2 * (c ^ (α / 2 - 2) * (α / 4 * (1 - α / 2) * G₀)))))
      = (c ^ (2 - α / 2) * c ^ (α / 2 - 1)) * (α / 2 * G₀) +
          (c ^ (2 - α / 2) * c ^ (α / 2 - 2)) * (α * (1 - α / 2) * t₀ ^ 2 * G₀) := by ring
    _ = (α / 2 + α / 2 * (1 - α) * t₀ ^ 2) * G₀ := by
          rw [hc1, hc2]; dsimp only [c]; ring

private lemma integral_dyda1D_rem₃ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ (t - t₀) ^ 3 * dyda1D₀ α t / |t₀ - t| ^ (1 + α)) volume ∧
      ∫ t : ℝ, (t - t₀) ^ 3 * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
        (-α * (1 - α / 2) * t₀ * (1 - t₀ ^ 2) -
          (4 * α / 3) * (1 - α / 2) * (1 - α / 4) * t₀ ^ 3) *
          (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  have hbase := integral_remPow_eq_Ioo_pos hα0 hα2 ht₀ (k := 3) (by norm_num)
  refine ⟨hbase.1, ?_⟩
  let φ : ℝ → ℝ := fun y ↦
    (-8 * t₀) * y ^ (3 - α) * (1 - y ^ 2) ^ (α / 2) * (1 + t₀ ^ 2 * y ^ 2) /
      (1 - t₀ ^ 2 * y ^ 2) ^ 4
  have hsplit : ∫ t : ℝ, (t - t₀) ^ 3 * dyda1D₀ α t / |t₀ - t| ^ (1 + α) =
      c ^ (3 - α / 2) * ∫ y in Ioo (0 : ℝ) 1, φ y := by
    rw [hbase.2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have h1p : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
    have h1n : 1 - t₀ * y ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ⟨by linarith, hy.2.le⟩).ne'
    have hsub : 1 + t₀ * (-y) = 1 - t₀ * y := by ring
    have hfac : 1 - t₀ ^ 2 * y ^ 2 = (1 + t₀ * y) * (1 - t₀ * y) := by ring
    have hy3a : y ^ (3 - α) = y ^ 4 / y ^ (1 + α) := by
      rw [← Real.rpow_natCast y 4, ← Real.rpow_sub hy0]; congr 1; norm_num; ring
    have hpow_ne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    dsimp only [φ]; rw [abs_neg, abs_of_pos hy0, neg_sq, hsub, hfac, hy3a]
    simp only [Nat.cast_ofNat]; field_simp [h1p, h1n, hpow_ne]; ring
  rw [hsplit, integral_Ioo_zero_one_eq_integral_Ioi_inv_sqrt φ]
  have hev3 := integral_Ioi_rpow_div_add_pow (k := 3) (by norm_num)
    (by linarith : 0 < α / 2 + 1) (by norm_num; linarith) hc
  have hev4 := integral_Ioi_rpow_div_add_pow (k := 4) (by norm_num)
    (by linarith : 0 < α / 2 + 1) (by norm_num; linarith) hc
  have hcongr_z : ∫ z in Ioi (0 : ℝ), (1 + z) ^ (-(3 / 2 : ℝ)) * φ ((1 + z) ^ (-(1 / 2 : ℝ))) =
      (-8 * t₀) * ((∫ z in Ioi (0 : ℝ), z ^ (α / 2) / (z + c) ^ 3) +
        2 * t₀ ^ 2 * (∫ z in Ioi (0 : ℝ), z ^ (α / 2) / (z + c) ^ 4)) := by
    rw [← integral_const_mul (2 * t₀ ^ 2), ← integral_add hev3.1 (hev4.1.const_mul _),
      ← integral_const_mul (-8 * t₀)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have h1z : 0 < 1 + z := by linarith
    have hsq : ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + z)⁻¹ := inv_sqrt_sq (by linarith)
    dsimp only [φ]
    rw [hsq, ← Real.rpow_mul h1z.le, show -(1 / 2 : ℝ) * (3 - α) = α / 2 - 3 / 2 by ring]
    have h1y : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    have hnum : 1 + t₀ ^ 2 * (1 + z)⁻¹ = (z + c + 2 * t₀ ^ 2) / (1 + z) := by
      simp only [c]; field_simp; ring
    have hden : 1 - t₀ ^ 2 * (1 + z)⁻¹ = (z + c) / (1 + z) := by
      simp only [c]; field_simp; ring
    rw [h1y, hnum, hden, Real.div_rpow hz.le h1z.le, div_pow]
    have hpow_1z : (1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - 3 / 2) *
        ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ 3 = 1 := by
      have h := inv_sqrt_pow_cancel (α := α) hz 3; norm_num at h; exact h
    have ha : (1 + z) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z _).ne'
    have hzc : z + c ≠ 0 := by linarith
    calc (1 + z) ^ (-(3 / 2 : ℝ)) *
          ((-8 * t₀) * (1 + z) ^ (α / 2 - 3 / 2) * (z ^ (α / 2) / (1 + z) ^ (α / 2)) *
            ((z + c + 2 * t₀ ^ 2) / (1 + z)) / ((z + c) ^ 4 / (1 + z) ^ 4))
        = (-8 * t₀) * ((1 + z) ^ (-(3 / 2 : ℝ)) * (1 + z) ^ (α / 2 - 3 / 2) *
            ((1 + z) ^ (α / 2))⁻¹ * (1 + z) ^ 3) *
            (z ^ (α / 2) * (z + c + 2 * t₀ ^ 2) / (z + c) ^ 4) := by field_simp [h1z.ne', ha, hzc]
      _ = (-8 * t₀) * (z ^ (α / 2) / (z + c) ^ 3 + 2 * t₀ ^ 2 * (z ^ (α / 2) / (z + c) ^ 4)) := by
            rw [hpow_1z, mul_one]; field_simp [hzc]
  rw [hcongr_z, hev3.2, hev4.2]
  simp only [Nat.cast_ofNat]
  rw [show α / 2 + 1 - 3 = α / 2 - 2 by ring, show 3 - α / 2 - 1 = 2 - α / 2 by ring,
    show α / 2 + 1 - 4 = α / 2 - 3 by ring, show 4 - α / 2 - 1 = 3 - α / 2 by ring,
    beta_half_add_one_two_sub_half hα0 hα2, beta_half_add_one_three_sub_half hα0 hα2]
  have hc2 : c ^ (3 - α / 2) * c ^ (α / 2 - 2) = c := by
    rw [← Real.rpow_add hc, show (3 - α / 2) + (α / 2 - 2) = 1 by ring, Real.rpow_one]
  have hc3 : c ^ (3 - α / 2) * c ^ (α / 2 - 3) = 1 := by
    rw [← Real.rpow_add hc, show (3 - α / 2) + (α / 2 - 3) = 0 by ring, Real.rpow_zero]
  calc c ^ (3 - α / 2) * (1 / 2 * (-8 * t₀ * (c ^ (α / 2 - 2) * (α / 4 * (1 - α / 2) * G₀) +
          2 * t₀ ^ 2 * (c ^ (α / 2 - 3) * (α / 6 * (1 - α / 2) * (1 - α / 4) * G₀)))))
      = -4 * t₀ * (c ^ (3 - α / 2) * c ^ (α / 2 - 2)) * (α / 4 * (1 - α / 2) * G₀) -
          8 * t₀ ^ 3 * (c ^ (3 - α / 2) * c ^ (α / 2 - 3)) *
            (α / 6 * (1 - α / 2) * (1 - α / 4) * G₀) := by ring
    _ = (-α * (1 - α / 2) * t₀ * (1 - t₀ ^ 2) -
          4 * α / 3 * (1 - α / 2) * (1 - α / 4) * t₀ ^ 3) * G₀ := by
          rw [hc2, hc3]; dsimp only [c]; ring

/-! ### 4. Second, Third, and Fourth 1D Dyda Identities -/

private lemma punctured_integrable_rem0_rem1 {α t₀ ε : ℝ} (hα0 : 0 < α)
    (_ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < min (1 + t₀) (1 - t₀)) :
    IntegrableOn (fun t : ℝ ↦ (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α))
        {t : ℝ | ε < |t₀ - t|} ∧
      IntegrableOn (fun t : ℝ ↦ -(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
        {t : ℝ | ε < |t₀ - t|} := by
  have ht0l : -1 < t₀ - ε := by linarith [hε1.trans_le (min_le_left _ _)]
  have ht0r : t₀ + ε < 1 := by linarith [hε1.trans_le (min_le_right _ _)]
  have hcov := integral_compl_ball_rpow_real (t₀ := t₀) hα0 hε0
  have hmeas_set : MeasurableSet {t : ℝ | ε < |t₀ - t|} :=
    measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
  have hi0 := integral_punctured_of_support_Ioo hα0 hε0 ht0l ht0r
    (continuous_dyda1D₀ hα0) (fun _ ht ↦ dyda1D₀_eq_zero_of_notMem hα0 ht)
    (fun t ↦ by have h0 := dyda1D₀_mem_Icc hα0 t; rw [abs_of_nonneg h0.1]; exact h0.2)
  have hic : IntegrableOn (fun t : ℝ ↦ dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α))
      {t : ℝ | ε < |t₀ - t|} :=
    IntegrableOn.congr_fun (hcov.1.const_mul (dyda1D₀ α t₀))
      (fun t _ ↦ by rw [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv])
      hmeas_set
  have hia : IntegrableOn (fun t : ℝ ↦ (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α))
      {t : ℝ | ε < |t₀ - t|} := by
    have heq : (fun t : ℝ ↦ (dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α)) =
        fun t ↦ dyda1D₀ α t₀ / |t₀ - t| ^ (1 + α) - dyda1D₀ α t / |t₀ - t| ^ (1 + α) :=
      funext fun _ ↦ sub_div _ _ _
    rw [heq]; exact hic.sub hi0.1
  have hib : IntegrableOn (fun t : ℝ ↦ -(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
      {t : ℝ | ε < |t₀ - t|} :=
    (integral_punctured_of_support_Ioo (M := 2) hα0 hε0 ht0l ht0r
      (F := fun t : ℝ ↦ -(t - t₀) * dyda1D₀ α t)
      ((continuous_id.sub continuous_const).neg.mul (continuous_dyda1D₀ hα0))
      (fun t ht ↦ by simp [dyda1D₀_eq_zero_of_notMem hα0 ht])
      (fun t ↦ by
        by_cases ht : t ∈ Ioo (-1 : ℝ) 1
        · have h0 := dyda1D₀_mem_Icc hα0 t
          have hs : |-(t - t₀)| ≤ 2 := by
            rw [abs_neg, abs_le]; constructor <;> linarith [ht.1, ht.2, _ht₀.1, _ht₀.2]
          rw [abs_mul, abs_of_nonneg h0.1]
          exact (mul_le_mul hs h0.2 h0.1 (by norm_num)).trans (by norm_num)
        · simp [dyda1D₀_eq_zero_of_notMem hα0 ht])).1
  exact ⟨hia, hib⟩

private lemma dyda1D₂_eq_mul_dyda1D₀ {α : ℝ} (hα0 : 0 < α) (u : ℝ) :
    dyda1D₂ α u = (1 - u ^ 2) * dyda1D₀ α u := by
  rw [dyda1D₀_def, dyda1D₂_def]
  by_cases hu : 0 ≤ 1 - u ^ 2
  · rw [max_eq_right hu, show 1 + α / 2 = 1 + (α / 2) by ring,
      Real.rpow_add' hu (by linarith : (1 : ℝ) + α / 2 ≠ 0), Real.rpow_one]
  · have hlt : 1 - u ^ 2 < 0 := lt_of_not_ge hu
    rw [max_eq_left hlt.le, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]

/-- Second 1D Dyda identity: for `0 < α < 2` and `t₀ ∈ (-1, 1)`,
`∫_{r > 0} secondDiff (dyda1D₁ α) t₀ r * r ^ (-(1 + α)) dr =`
`(α + 1) * t₀ * Γ(α / 2) * Γ(1 - α / 2)`. -/
theorem integral_Ioi_secondDiff_dyda1D₁ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ), secondDiff (dyda1D₁ α) t₀ r * r ^ (-(1 + α)) =
      (α + 1) * t₀ * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  have hlim0 := (tendsto_dyda1D₀_trunc hα0 hα2 ht₀).const_mul t₀
  have hlim1 := tendsto_dyda1D_rem₁ hα0 hα2 ht₀
  have htrunc : Tendsto (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|},
      (dyda1D₁ α t₀ - dyda1D₁ α t) / |t₀ - t| ^ (1 + α))
      (𝓝[>] 0) (𝓝 ((α + 1) * t₀ * G₀)) := by
    have hlim_eq : t₀ * G₀ + α * t₀ * G₀ = (α + 1) * t₀ * G₀ := by ring
    rw [← hlim_eq]
    refine (hlim0.add hlim1).congr' ?_
    filter_upwards [eventually_mem_Ioo_min ht₀] with ε hε
    rcases punctured_integrable_rem0_rem1 hα0 ht₀ hε.1 hε.2 with ⟨hia, hib⟩
    have hmeas_set : MeasurableSet {t : ℝ | ε < |t₀ - t|} :=
      measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
    rw [← integral_const_mul, ← integral_add (hia.const_mul t₀) hib]
    refine setIntegral_congr_fun hmeas_set fun t _ ↦ ?_
    rw [dyda1D₁_def, dyda1D₁_def]; ring
  exact tendsto_trunc_eq_integral_Ioi_secondDiff (contDiffAt_dyda1D₁ ht₀)
    (continuous_dyda1D₁ hα0).aestronglyMeasurable (isBounded_range_dyda1D₁ hα0) hα0 hα2 htrunc

/-- Third 1D Dyda identity: for `0 < α < 2` and `t₀ ∈ (-1, 1)`,
`∫_{r > 0} secondDiff (dyda1D₂ α) t₀ r * r ^ (-(1 + α)) dr =`
`(1 + α / 2) * (1 - (1 + α) * t₀²) * Γ(α / 2) * Γ(1 - α / 2)`. -/
theorem integral_Ioi_secondDiff_dyda1D₂ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ), secondDiff (dyda1D₂ α) t₀ r * r ^ (-(1 + α)) =
      (1 + α / 2) * (1 - (1 + α) * t₀ ^ 2) * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  set c := 1 - t₀ ^ 2
  have hlim0 := (tendsto_dyda1D₀_trunc hα0 hα2 ht₀).const_mul c
  have hlim1 := (tendsto_dyda1D_rem₁ hα0 hα2 ht₀).const_mul (2 * t₀)
  have hrem2 := integral_dyda1D_rem₂ hα0 hα2 ht₀
  have hlim2 := tendsto_setIntegral_punctured_of_integrable (t₀ := t₀) hrem2.1
  rw [hrem2.2] at hlim2
  have hlim_eq : c * G₀ - 2 * t₀ * (α * t₀ * G₀) +
      (α / 2 + α / 2 * (1 - α) * t₀ ^ 2) * G₀ =
      (1 + α / 2) * (1 - (1 + α) * t₀ ^ 2) * G₀ := by
    dsimp only [c]; ring
  have htrunc : Tendsto (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|},
      (dyda1D₂ α t₀ - dyda1D₂ α t) / |t₀ - t| ^ (1 + α))
      (𝓝[>] 0) (𝓝 ((1 + α / 2) * (1 - (1 + α) * t₀ ^ 2) * G₀)) := by
    rw [← hlim_eq]
    refine ((hlim0.sub hlim1).add hlim2).congr' ?_
    filter_upwards [eventually_mem_Ioo_min ht₀] with ε hε
    rcases punctured_integrable_rem0_rem1 hα0 ht₀ hε.1 hε.2 with ⟨hia, hib⟩
    have hid : IntegrableOn (fun t : ℝ ↦ (t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
        {t : ℝ | ε < |t₀ - t|} := hrem2.1.integrableOn
    have hmeas_set : MeasurableSet {t : ℝ | ε < |t₀ - t|} :=
      measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hia.const_mul c) (hib.const_mul (2 * t₀))]
    trans ∫ t in {t : ℝ | ε < |t₀ - t|},
        (c * ((dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α)) -
          2 * t₀ * (-(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α))) +
          ((t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
    · exact (integral_add ((hia.const_mul c).sub (hib.const_mul (2 * t₀))) hid).symm
    refine setIntegral_congr_fun hmeas_set fun t _ ↦ ?_
    rw [dyda1D₂_eq_mul_dyda1D₀ hα0 t₀, dyda1D₂_eq_mul_dyda1D₀ hα0 t]; dsimp only [c]; ring
  exact tendsto_trunc_eq_integral_Ioi_secondDiff (contDiffAt_dyda1D₂ ht₀)
    (continuous_dyda1D₂ hα0).aestronglyMeasurable (isBounded_range_dyda1D₂ hα0) hα0 hα2 htrunc

/-- Fourth 1D Dyda identity: for `0 < α < 2` and `t₀ ∈ (-1, 1)`,
`∫_{r > 0} secondDiff (dyda1D₃ α) t₀ r * r ^ (-(1 + α)) dr =`
`(α + 1) * (1 + α / 2) * t₀ * (1 - (1 + α / 3) * t₀²) * Γ(α / 2) * Γ(1 - α / 2)`. -/
theorem integral_Ioi_secondDiff_dyda1D₃ {α t₀ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ), secondDiff (dyda1D₃ α) t₀ r * r ^ (-(1 + α)) =
      (α + 1) * (1 + α / 2) * t₀ * (1 - (1 + α / 3) * t₀ ^ 2) *
        (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  set c := 1 - t₀ ^ 2
  have hlim0 := (tendsto_dyda1D₀_trunc hα0 hα2 ht₀).const_mul (c * t₀)
  have hlim1 := (tendsto_dyda1D_rem₁ hα0 hα2 ht₀).const_mul (1 - 3 * t₀ ^ 2)
  have hrem2 := integral_dyda1D_rem₂ hα0 hα2 ht₀
  have hlim2 :=
    (tendsto_setIntegral_punctured_of_integrable (t₀ := t₀) hrem2.1).const_mul (3 * t₀)
  rw [hrem2.2] at hlim2
  have hrem3 := integral_dyda1D_rem₃ hα0 hα2 ht₀
  have hlim3 := tendsto_setIntegral_punctured_of_integrable (t₀ := t₀) hrem3.1
  rw [hrem3.2] at hlim3
  have hlim_eq : c * t₀ * G₀ + (1 - 3 * t₀ ^ 2) * (α * t₀ * G₀) +
      3 * t₀ * ((α / 2 + α / 2 * (1 - α) * t₀ ^ 2) * G₀) +
      (-α * (1 - α / 2) * t₀ * (1 - t₀ ^ 2) -
        4 * α / 3 * (1 - α / 2) * (1 - α / 4) * t₀ ^ 3) * G₀ =
      (α + 1) * (1 + α / 2) * t₀ * (1 - (1 + α / 3) * t₀ ^ 2) * G₀ := by
    dsimp only [c]; ring
  have htrunc : Tendsto (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|},
      (dyda1D₃ α t₀ - dyda1D₃ α t) / |t₀ - t| ^ (1 + α))
      (𝓝[>] 0) (𝓝 ((α + 1) * (1 + α / 2) * t₀ * (1 - (1 + α / 3) * t₀ ^ 2) * G₀)) := by
    rw [← hlim_eq]
    refine (((hlim0.add hlim1).add hlim2).add hlim3).congr' ?_
    filter_upwards [eventually_mem_Ioo_min ht₀] with ε hε
    rcases punctured_integrable_rem0_rem1 hα0 ht₀ hε.1 hε.2 with ⟨hia, hib⟩
    have hid : IntegrableOn (fun t : ℝ ↦ (t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
        {t : ℝ | ε < |t₀ - t|} := hrem2.1.integrableOn
    have hie : IntegrableOn (fun t : ℝ ↦ (t - t₀) ^ 3 * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
        {t : ℝ | ε < |t₀ - t|} := hrem3.1.integrableOn
    have hmeas_set : MeasurableSet {t : ℝ | ε < |t₀ - t|} :=
      measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hia.const_mul (c * t₀)) (hib.const_mul (1 - 3 * t₀ ^ 2))]
    trans ∫ t in {t : ℝ | ε < |t₀ - t|},
        (c * t₀ * ((dyda1D₀ α t₀ - dyda1D₀ α t) / |t₀ - t| ^ (1 + α)) +
          (1 - 3 * t₀ ^ 2) * (-(t - t₀) * dyda1D₀ α t / |t₀ - t| ^ (1 + α)) +
          3 * t₀ * ((t - t₀) ^ 2 * dyda1D₀ α t / |t₀ - t| ^ (1 + α))) +
          ((t - t₀) ^ 3 * dyda1D₀ α t / |t₀ - t| ^ (1 + α))
    · refine Eq.trans (congrArg (· + _) (integral_add ((hia.const_mul (c * t₀)).add
          (hib.const_mul (1 - 3 * t₀ ^ 2))) (hid.const_mul (3 * t₀))).symm) ?_
      exact (integral_add (((hia.const_mul (c * t₀)).add (hib.const_mul (1 - 3 * t₀ ^ 2))).add
        (hid.const_mul (3 * t₀))) hie).symm
    refine setIntegral_congr_fun hmeas_set fun t _ ↦ ?_
    rw [dyda1D₃_def, dyda1D₃_def, dyda1D₂_eq_mul_dyda1D₀ hα0 t₀, dyda1D₂_eq_mul_dyda1D₀ hα0 t]
    dsimp only [c]; ring
  exact tendsto_trunc_eq_integral_Ioi_secondDiff (contDiffAt_dyda1D₃ ht₀)
    (continuous_dyda1D₃ hα0).aestronglyMeasurable (isBounded_range_dyda1D₃ hα0) hα0 hα2 htrunc

end DydaOneDim

end Papers.arxiv_2406_11708
