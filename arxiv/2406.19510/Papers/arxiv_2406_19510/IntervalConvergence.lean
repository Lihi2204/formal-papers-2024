module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Papers.arxiv_2406_19510.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Convergence of Averaging Laplacians on the Interval

Convergence theory for averaging Laplacians and compactly supported even metric-kernel averaging
Laplacians on `[-1, 1]` from Section 4.2 of Akwei et al.,
*Convergence, optimization and stability of singular eigenmaps* (`arXiv:2406.19510v2`),
isolated in `namespace Papers.arxiv_2406_19510`, proved under standard Lean axioms.

## Main results

- **Section 4.2**: `interval_taylor_integral_remainder`,
  `intervalAveragingLaplacian_interior_eq`, `intervalAveragingLaplacian_leftEndpoint_eq`,
  `intervalAveragingLaplacian_rightEndpoint_eq`,
  `abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_interior`,
  `ae_tendsto_inv_sq_mul_intervalAveragingLaplacian`,
  `abs_inv_sq_mul_averagingLaplacianMetricKernel_sub_le`,
  `tendsto_inv_sq_mul_averagingLaplacianMetricKernel_of_continuousOn`,
  `tendsto_inv_sq_mul_intervalAveragingLaplacian_of_continuousOn`,
  `abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_holder`,
  `exists_bound_inv_sq_mul_intervalAveragingLaplacian_of_holder_compact`,
  `boundaryLayerCounterexample_intervalAveragingLaplacian_eq`, and
  `not_uniform_holder_bound_intervalAveragingLaplacian`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Taylor Integral Remainder and Averaging Laplacian Convergence on `[-1, 1]` -/

section AveragingLaplacianInterval

open Filter MeasureTheory Set
open scoped Topology

private lemma integral_eq_sub_of_continuousOn_hasDerivAt {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1) 1))
    (hg_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc (-1) 1)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, g y - g x = ∫ t in x..y, g' t := by
  have hle : ∀ {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      g b - g a = ∫ t in a..b, g' t := fun {a b} ha hb hab ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hg_cont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ hg_deriv t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
      ((hg'_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)).symm
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hle hx hy hxy
  · rw [intervalIntegral.integral_symm, ← hle hy hx hyx]; ring

private lemma continuousOn_of_integral_eq_sub {g g' : ℝ → ℝ}
    (hg_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, g y - g x = ∫ t in x..y, g' t)
    (hg'_int : IntervalIntegrable g' volume (-1) 1) : ContinuousOn g (Icc (-1) 1) := by
  have hac := hg'_int.absolutelyContinuousOnInterval_intervalIntegral (c := (-1 : ℝ)) (by simp)
  have hsum : ContinuousOn (fun x ↦ g (-1) + ∫ v in (-1 : ℝ)..x, g' v) (Icc (-1) 1) :=
    continuousOn_const.add (hac.continuousOn.mono (by rw [uIcc_of_le (by norm_num)]))
  exact hsum.congr fun u hu ↦ by dsimp only; linarith [hg_int (-1) (by simp) u hu]

private lemma neg_comp_integral_hypotheses {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1) :
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f (-y) - f (-x) = ∫ t in x..y, -f' (-t)) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, -f' (-y) - -f' (-x) = ∫ t in x..y, f'' (-t)) ∧
    IntervalIntegrable (fun u ↦ f'' (-u)) volume (-1) 1 := by
  have hnm : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → -u ∈ Icc (-1 : ℝ) 1 :=
    fun hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_, by simpa using (hf''_int.comp_sub_left 0).symm⟩
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
      ← hf_int (-b) (hnm hb) (-a) (hnm ha)]; ring
  · rw [intervalIntegral.integral_comp_neg, ← hf'_int (-b) (hnm hb) (-a) (hnm ha)]; ring

private lemma intervalIntegrable_comp_add_left_Icc {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) {x a b : ℝ}
    (ha : x + a ∈ Icc (-1 : ℝ) 1) (hb : x + b ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ g (x + t)) volume a b := by
  have hsub : uIcc (a + x) (b + x) ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), add_comm a x, add_comm b x]
    exact uIcc_subset_Icc ha hb
  simpa [add_comm] using (hg.mono_set hsub).comp_add_right x

private lemma continuousOn_of_holder {g : ℝ → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |g y - g z| ≤ C * |y - z| ^ α) :
    ContinuousOn g (Icc (-1) 1) := by
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let δ : ℝ := (ε / (C + 1)) ^ α⁻¹
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by linarith)) _, fun y hy hyd ↦ ?_⟩
  rw [Real.dist_eq] at hyd ⊢
  have hδ_pow : δ ^ α = ε / (C + 1) := by
    rw [← Real.rpow_mul (div_nonneg hε.le (by linarith)), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc |g y - g x| ≤ C * |y - x| ^ α := hhold y hy x hx
    _ ≤ (C + 1) * |y - x| ^ α := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (C + 1) * δ ^ α :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hyd hα) (by linarith)
    _ = ε := by rw [hδ_pow]; field_simp [show C + 1 ≠ 0 by linarith]

private lemma tendsto_of_bound_interior_and_endpoints {F : ℝ → ℝ → ℝ} {f'' : ℝ → ℝ} {M : ℝ}
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1)) (hM : 0 ≤ M)
    (hbound : ∀ x ε B : ℝ, 0 < ε → ε ≤ 2 → 0 ≤ B →
      x ∈ Icc (-1 + ε) (1 - ε) ∪ ({-1, 1} : Set ℝ) →
      (∀ t ∈ Icc (-1 : ℝ) 1, |t - x| ≤ ε → |f'' t - f'' x| ≤ B) →
      |F ε x - M * f'' x| ≤ M * B) :
    ∀ x ∈ Icc (-1 : ℝ) 1, Tendsto (fun ε : ℝ ↦ F ε x) (𝓝[>] 0) (𝓝 (M * f'' x)) := by
  intro x hx; rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  let B : ℝ := η / (M + 1)
  have hB_pos : 0 < B := div_pos hη (by linarith)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hf''_cont x hx) B hB_pos
  have hfin : ∀ {ε : ℝ}, 0 < ε → ε ≤ 2 → ε < δ₁ →
      x ∈ Icc (-1 + ε) (1 - ε) ∪ ({-1, 1} : Set ℝ) → dist (F ε x) (M * f'' x) < η :=
    fun {ε} hε hε2 hεδ hdom ↦ by
      rw [Real.dist_eq]
      calc |F ε x - M * f'' x| ≤ M * B := hbound x ε B hε hε2 hB_pos.le hdom fun t ht htx ↦ by
            simpa [Real.dist_eq] using
              (hδ₁ ht (by rw [Real.dist_eq]; exact htx.trans_lt hεδ)).le
        _ < (M + 1) * B := mul_lt_mul_of_pos_right (by linarith) hB_pos
        _ = η := by simp only [B]; field_simp [show M + 1 ≠ 0 by linarith]
  by_cases hbd : x = -1 ∨ x = 1
  · refine ⟨min δ₁ 2, lt_min hδ₁_pos (by norm_num), fun ε (hε : 0 < ε) hd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd
    exact hfin hε (hd.trans_le (min_le_right _ _)).le (hd.trans_le (min_le_left _ _)) (Or.inr hbd)
  · have hx1 : -1 < x := lt_of_le_of_ne hx.1 fun h ↦ hbd (Or.inl h.symm)
    have hx2 : x < 1 := lt_of_le_of_ne hx.2 fun h ↦ hbd (Or.inr h)
    refine ⟨min δ₁ (min (x + 1) (1 - x)), lt_min hδ₁_pos (lt_min (by linarith) (by linarith)),
      fun ε (hε : 0 < ε) hd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd
    have h1 : ε < x + 1 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε < 1 - x := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hfin hε (by linarith) (hd.trans_le (min_le_left _ _))
      (Or.inl ⟨by linarith, by linarith⟩)

private lemma integral_integral_triangle_Ioc {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc a b) volume)
    {h : ℝ → ℝ → ℝ} (hh : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2) :
    (IntegrableOn (fun y ↦ ∫ t in a..y, g t * h y t) (Ioc a b) volume) ∧
    (∫ y in a..b, ∫ t in a..y, g t * h y t) = ∫ t in a..b, g t * ∫ y in t..b, h y t := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hab).prod (nonempty_Icc.mpr hab))
    (hh.abs.continuousOn : ContinuousOn (fun p : ℝ × ℝ ↦ |h p.1 p.2|) (Icc a b ×ˢ Icc a b))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let G : ℝ → ℝ → ℝ := fun y t ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2 * h p.1 p.2) (y, t)
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine (Integrable.mono' ((hg.comp_snd μ).norm.const_mul |h p₀.1 p₀.2|)
      ((hg.comp_snd μ).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Icc a b ×ˢ Icc a b :=
      (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ ↦ p ∈ Icc a b ×ˢ Icc a b)
        (measurableSet_Icc.prod measurableSet_Icc)).mpr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ⟨Ioc_subset_Icc_self hy, Ioc_subset_Icc_self ht⟩
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Real.norm_eq_abs, mul_comm |h p₀.1 p₀.2|]
    exact mul_le_mul_of_nonneg_left (hp₀ hp) (abs_nonneg _)
  have hleft : ∀ y ∈ Ioc a b, (∫ t in a..y, g t * h y t) = ∫ t, G y t ∂μ := fun y hy ↦ by
    rw [show (fun t ↦ G y t) = (Iic y).indicator (fun t ↦ g t * h y t) by
        ext t; by_cases hle : t ≤ y <;> simp [G, S, hle],
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Iic y ∩ Ioc a b = Ioc a y by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨ht, h1, _⟩ ↦ ⟨h1, ht⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hy.2⟩⟩,
      intervalIntegral.integral_of_le hy.1.le]
  have hright : ∀ t ∈ Ioc a b, (∫ y, G y t ∂μ) = g t * ∫ y in t..b, h y t := fun t ht ↦ by
    rw [show (fun y ↦ G y t) = (Ici t).indicator (fun y ↦ g t * h y t) by
        ext y; by_cases hle : t ≤ y <;> simp [G, S, hle],
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici t ∩ Ioc a b = Icc t b by
        ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans_le h1, h2⟩⟩,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_const_mul]
  refine ⟨hG_int.integral_prod_left.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using (hleft y hy).symm), ?_⟩
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hleft,
    MeasureTheory.integral_integral_swap hG_int, setIntegral_congr_fun measurableSet_Ioc hright,
    ← intervalIntegral.integral_of_le hab]

private lemma interval_taylor_integral_remainder_of_le {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (hxy : x ≤ y) :
    f y - f x = f' x * (y - x) + ∫ t in x..y, f'' t * (y - t) := by
  have htri := (integral_integral_triangle_Ioc hxy
    (hf''_int.1.mono_set (Ioc_subset_Ioc hx.1 hy.2)) (h := fun _ _ ↦ (1 : ℝ)) continuous_const).2
  rw [intervalIntegral.integral_congr (g := fun u ↦ f' u - f' x) (fun u hu ↦ by
      rw [uIcc_of_le hxy] at hu; simp only [mul_one]
      exact (hf'_int x hx u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩).symm),
    intervalIntegral.integral_sub (((continuousOn_of_integral_eq_sub hf'_int hf''_int).mono
      (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy) intervalIntegrable_const,
    ← hf_int x hx y hy, intervalIntegral.integral_const, smul_eq_mul, mul_comm,
    intervalIntegral.integral_congr (g := fun t ↦ f'' t * (y - t)) fun t _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]] at htri
  linarith

/-- **Taylor's theorem with integral remainder on `[-1, 1]`**: if `f` and `f'` are indefinite
integrals of `f'` and `f'' ∈ L¹([-1, 1])`, then
`f y - f x = f' x * (y - x) + ∫ t in x..y, f'' t * (y - t)` for all `x, y ∈ [-1, 1]`. -/
theorem interval_taylor_integral_remainder {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    f y - f x = f' x * (y - x) + ∫ t in x..y, f'' t * (y - t) := by
  rcases le_total x y with hxy | hyx
  · exact interval_taylor_integral_remainder_of_le hf_int hf'_int hf''_int hx hy hxy
  · obtain ⟨hg_int, hg'_int, hg''_int⟩ := neg_comp_integral_hypotheses hf_int hf'_int hf''_int
    have h := interval_taylor_integral_remainder_of_le hg_int hg'_int hg''_int
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (neg_le_neg hyx)
    simp only [neg_neg] at h
    rw [show (∫ t in (-x)..(-y), f'' (-t) * (-y - t)) = ∫ t in x..y, f'' t * (y - t) by
      rw [show (fun t : ℝ ↦ f'' (-t) * (-y - t)) = fun t ↦ -(f'' (-t) * (y - (-t))) by ext t; ring,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_neg (f := fun u ↦ f'' u * (y - u)), neg_neg, neg_neg,
        intervalIntegral.integral_symm, neg_neg]] at h; linarith

private lemma interval_rightHalf_integral_eq {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {a δ : ℝ} (hδ : 0 ≤ δ) (ha : a ∈ Icc (-1 : ℝ) 1) (haδ : a + δ ∈ Icc (-1 : ℝ) 1) :
    ∫ y in a..(a + δ), (f y - f a) =
      (1 / 2 : ℝ) * δ ^ 2 * f' a +
        (1 / 2 : ℝ) * ∫ t in a..(a + δ), f'' t * (a + δ - t) ^ 2 := by
  have hle : a ≤ a + δ := le_add_of_nonneg_right hδ
  obtain ⟨hrem_int, hswap⟩ := integral_integral_triangle_Ioc hle
    (hf''_int.1.mono_set (Ioc_subset_Ioc ha.1 haδ.2))
    (h := fun y t ↦ y - t) (continuous_fst.sub continuous_snd)
  rw [intervalIntegral.integral_congr
      (g := fun y ↦ f' a * (y - a) + ∫ t in a..y, f'' t * (y - t)) (fun y hy ↦ by
        rw [uIcc_of_le hle] at hy
        exact interval_taylor_integral_remainder hf_int hf'_int hf''_int ha
          ((Icc_subset_Icc ha.1 haδ.2) hy)),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun y : ℝ ↦
      f' a * (y - a)).intervalIntegrable _ _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hrem_int),
    show (∫ y in a..(a + δ), f' a * (y - a)) = (1 / 2 : ℝ) * δ ^ 2 * f' a by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) a, sub_self, add_sub_cancel_left,
        integral_id]; ring,
    hswap, ← intervalIntegral.integral_const_mul]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) t, sub_self, integral_id]; ring

private lemma interval_leftHalf_integral_eq {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {b δ : ℝ} (hδ : 0 ≤ δ) (hb : b ∈ Icc (-1 : ℝ) 1) (hbδ : b - δ ∈ Icc (-1 : ℝ) 1) :
    ∫ y in (b - δ)..b, (f y - f b) =
      -(1 / 2 : ℝ) * δ ^ 2 * f' b +
        (1 / 2 : ℝ) * ∫ t in (b - δ)..b, f'' t * (t - (b - δ)) ^ 2 := by
  obtain ⟨hg_int, hg'_int, hg''_int⟩ := neg_comp_integral_hypotheses hf_int hf'_int hf''_int
  have h := interval_rightHalf_integral_eq hg_int hg'_int hg''_int (a := -b) (δ := δ) hδ
    ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [hbδ.2], by linarith [hbδ.1]⟩
  simp only [neg_neg] at h
  rw [show (∫ y in (-b)..(-b + δ), (f (-y) - f b)) = ∫ y in (b - δ)..b, (f y - f b) by
        rw [intervalIntegral.integral_comp_neg (f := fun u ↦ f u - f b)]; congr 1 <;> ring,
      show (∫ t in (-b)..(-b + δ), f'' (-t) * (-b + δ - t) ^ 2) =
          ∫ t in (b - δ)..b, f'' t * (t - (b - δ)) ^ 2 by
        rw [show (fun t : ℝ ↦ f'' (-t) * (-b + δ - t) ^ 2) =
            fun t ↦ f'' (-t) * ((-t) - (b - δ)) ^ 2 by ext t; ring,
          intervalIntegral.integral_comp_neg (f := fun u ↦ f'' u * (u - (b - δ)) ^ 2)]
        congr 1 <;> ring] at h; linarith

/-- **Interior integral identity**: for `0 < ε` and `x ∈ [-1 + ε, 1 - ε]`, the linear term cancels
by symmetry and `∫_{x-ε}^{x+ε} (f(y) - f(x)) dy` equals
`(1/2) ∫_{-ε}^0 f''(x+t)(ε+t)² dt + (1/2) ∫_0^ε f''(x+t)(ε-t)² dt`. -/
theorem intervalAveragingLaplacian_interior_eq {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    ∫ y in (x - ε)..(x + ε), (f y - f x) =
      (1 / 2 : ℝ) * (∫ t in (-ε)..0, f'' (x + t) * (ε + t) ^ 2) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..ε, f'' (x + t) * (ε - t) ^ 2) := by
  have hx_m : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxm : x - ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxp : x + ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf_cont : ContinuousOn f (Icc (-1) 1) := continuousOn_of_integral_eq_sub hf_int
    ((continuousOn_of_integral_eq_sub hf'_int hf''_int).intervalIntegrable_of_Icc (by norm_num))
  have hint : ∀ {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      IntervalIntegrable (fun y ↦ f y - f x) volume a b := fun ha hb hab ↦
    ((hf_cont.mono (Icc_subset_Icc ha.1 hb.2)).sub continuousOn_const).intervalIntegrable_of_Icc
      hab
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint hxm hx_m (by linarith)) (hint hx_m hxp (by linarith)),
    interval_leftHalf_integral_eq hf_int hf'_int hf''_int hε.le hx_m hxm,
    interval_rightHalf_integral_eq hf_int hf'_int hf''_int hε.le hx_m hxp,
    show (∫ t in (x - ε)..x, f'' t * (t - (x - ε)) ^ 2) =
        ∫ t in (-ε)..0, f'' (x + t) * (ε + t) ^ 2 by
      rw [show (fun t : ℝ ↦ f'' (x + t) * (ε + t) ^ 2) =
          fun t ↦ f'' (x + t) * ((x + t) - (x - ε)) ^ 2 by ext t; ring,
        intervalIntegral.integral_comp_add_left (f := fun u ↦ f'' u * (u - (x - ε)) ^ 2),
        add_zero, sub_eq_add_neg],
    show (∫ t in x..(x + ε), f'' t * (x + ε - t) ^ 2) =
        ∫ t in (0 : ℝ)..ε, f'' (x + t) * (ε - t) ^ 2 by
      rw [show (fun t : ℝ ↦ f'' (x + t) * (ε - t) ^ 2) =
          fun t ↦ f'' (x + t) * (x + ε - (x + t)) ^ 2 by ext t; ring,
        intervalIntegral.integral_comp_add_left (f := fun u ↦ f'' u * (x + ε - u) ^ 2), add_zero]]
  ring

/-- **Left-endpoint integral identity at `x = -1`**: for `0 < ε ≤ 2`,
`∫_{-1}^{-1+ε} (f(y) - f(-1)) dy = (1/2) ε² f'(-1) + (1/2) ∫_0^ε f''(-1 + t)(ε - t)² dt`. -/
theorem intervalAveragingLaplacian_leftEndpoint_eq {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∫ y in (-1 : ℝ)..(-1 + ε), (f y - f (-1)) =
      (1 / 2 : ℝ) * ε ^ 2 * f' (-1) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..ε, f'' (-1 + t) * (ε - t) ^ 2 := by
  rw [interval_rightHalf_integral_eq hf_int hf'_int hf''_int hε.le (by simp)
    ⟨by linarith, by linarith⟩,
    show (fun t : ℝ ↦ f'' (-1 + t) * (ε - t) ^ 2) =
      fun t ↦ f'' (-1 + t) * (-1 + ε - (-1 + t)) ^ 2 by ext t; ring,
    intervalIntegral.integral_comp_add_left (f := fun u ↦ f'' u * (-1 + ε - u) ^ 2), add_zero]

/-- **Right-endpoint integral identity at `x = 1`**: for `0 < ε ≤ 2`,
`∫_{1-ε}^1 (f(y) - f(1)) dy = -(1/2) ε² f'(1) + (1/2) ∫_{-ε}^0 f''(1 + t)(ε + t)² dt`. -/
theorem intervalAveragingLaplacian_rightEndpoint_eq {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∫ y in (1 - ε)..(1 : ℝ), (f y - f 1) =
      -(1 / 2 : ℝ) * ε ^ 2 * f' 1 +
        (1 / 2 : ℝ) * ∫ t in (-ε)..0, f'' (1 + t) * (ε + t) ^ 2 := by
  rw [interval_leftHalf_integral_eq hf_int hf'_int hf''_int hε.le (by simp)
    ⟨by linarith, by linarith⟩,
    show (fun t : ℝ ↦ f'' (1 + t) * (ε + t) ^ 2) =
      fun t ↦ f'' (1 + t) * ((1 + t) - (1 - ε)) ^ 2 by ext t; ring,
    intervalIntegral.integral_comp_add_left (f := fun u ↦ f'' u * (u - (1 - ε)) ^ 2),
    add_zero, sub_eq_add_neg]

/-- **Interior `L¹` error estimate**: for `0 < ε` and `x ∈ [-1 + ε, 1 - ε]`,
`|ε⁻² L_ε f(x) - (1 / 6) f''(x)| ≤ (4 ε)⁻¹ ∫_{x-ε}^{x+ε} |f''(y) - f''(x)| dy`. -/
theorem abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_interior {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x| ≤
      (4 * ε)⁻¹ * ∫ y in (x - ε)..(x + ε), |f'' y - f'' x| := by
  have h1 := intervalIntegrable_comp_add_left_Icc hf''_int (x := x) (a := -ε) (b := 0)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := intervalIntegrable_comp_add_left_Icc hf''_int (x := x) (a := 0) (b := ε)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : ∀ {a b : ℝ} {w : ℝ → ℝ}, IntervalIntegrable (fun t ↦ f'' (x + t)) volume a b →
      Continuous w → (∫ t in a..b, w t) = ε ^ 3 / 3 →
      (∫ t in a..b, (f'' (x + t) - f'' x) * w t) =
        (∫ t in a..b, f'' (x + t) * w t) - f'' x * (ε ^ 3 / 3) := fun {a b w} hi hw hint ↦ by
    rw [show (fun t ↦ (f'' (x + t) - f'' x) * w t) = fun t ↦ f'' (x + t) * w t - f'' x * w t by
        ext t; ring,
      intervalIntegral.integral_sub (hi.mul_continuousOn hw.continuousOn)
        ((hw.intervalIntegrable _ _).const_mul (f'' x)),
      intervalIntegral.integral_const_mul, hint]
  have hdiff : (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x =
      (4 * ε ^ 3)⁻¹ * ((∫ t in (-ε)..(0 : ℝ), (f'' (x + t) - f'' x) * (ε + t) ^ 2) +
        (∫ t in (0 : ℝ)..ε, (f'' (x + t) - f'' x) * (ε - t) ^ 2)) := by
    rw [intervalAveragingLaplacian_apply, intervalTruncBall_eq_ball_of_mem_Icc hx,
      Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo, show (x + ε) - (x - ε) = 2 * ε by ring,
      ENNReal.toReal_ofReal (by linarith), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalAveragingLaplacian_interior_eq hf_int hf'_int hf''_int hε hx,
      hsub h1 (by fun_prop : Continuous fun t : ℝ ↦ (ε + t) ^ 2) (by
        rw [intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ 2) ε, add_neg_cancel,
          add_zero, integral_pow]; ring),
      hsub h2 (by fun_prop : Continuous fun t : ℝ ↦ (ε - t) ^ 2) (by
        rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) ε, sub_self, sub_zero,
          integral_pow]; ring)]
    field_simp [hε.ne']; ring
  have hbd : ∀ {a b : ℝ} {w : ℝ → ℝ}, a ≤ b →
      IntervalIntegrable (fun t ↦ f'' (x + t)) volume a b → Continuous w →
      (∀ t ∈ Icc a b, 0 ≤ w t ∧ w t ≤ ε ^ 2) →
      |∫ t in a..b, (f'' (x + t) - f'' x) * w t| ≤
        ε ^ 2 * ∫ t in a..b, |f'' (x + t) - f'' x| := fun hab hi hw hwb ↦ by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((hi.sub intervalIntegrable_const).mul_continuousOn hw.continuousOn).abs
      ((hi.sub intervalIntegrable_const).abs.const_mul _) fun t ht ↦ ?_
    rw [abs_mul, abs_of_nonneg (hwb t ht).1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hwb t ht).2 (abs_nonneg _)
  have hb1 := hbd (by linarith) h1 (by fun_prop : Continuous fun t : ℝ ↦ (ε + t) ^ 2)
    fun t ht ↦ ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
  have hb2 := hbd hε.le h2 (by fun_prop : Continuous fun t : ℝ ↦ (ε - t) ^ 2)
    fun t ht ↦ ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2))
    (by positivity : (0 : ℝ) ≤ (4 * ε ^ 3)⁻¹)).trans_eq ?_
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (h1.sub intervalIntegrable_const).abs (h2.sub intervalIntegrable_const).abs,
    intervalIntegral.integral_comp_add_left (f := fun u ↦ |f'' u - f'' x|), sub_eq_add_neg]
  field_simp [hε.ne']

/-- **Almost-everywhere convergence of rescaled averaging Laplacians for `f' ∈ AC[-1, 1]`**:
if `f` is continuous on `[-1, 1]` with derivative `f'` on `(-1, 1)` and `f'` is absolutely
continuous on `[-1, 1]`, then `ε⁻² L_ε f(x) → (1 / 6) (deriv f')(x)` as `ε → 0⁺` for
Lebesgue-almost every `x ∈ [-1, 1]`. -/
theorem ae_tendsto_inv_sq_mul_intervalAveragingLaplacian {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_ac : AbsolutelyContinuousOnInterval f' (-1) 1) :
    ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x)
        (𝓝[>] 0) (𝓝 ((1 / 6 : ℝ) * deriv f' x)) := by
  have hf'_cont : ContinuousOn f' (Icc (-1) 1) := by
    simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hf'_ac.continuousOn
  have hf_int := integral_eq_sub_of_continuousOn_hasDerivAt hf_cont hf_deriv hf'_cont
  have hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      f' y - f' x = ∫ t in x..y, deriv f' t := fun x hx y hy ↦
    (hf'_ac.mono (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
                     exact uIcc_subset_Icc hx hy)).integral_deriv_eq_sub.symm
  have hf''_int : IntervalIntegrable (deriv f') volume (-1) 1 := hf'_ac.intervalIntegrable_deriv
  let g : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (deriv f')
  have hg_loc : LocallyIntegrable g volume :=
    (show Integrable g volume by
      rw [integrable_indicator_iff measurableSet_Icc, IntegrableOn,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact hf''_int.1).locallyIntegrable
  have hae_oo : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), x ∈ Ioo (-1 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ -1 by simp [ae_iff],
      show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by simp [ae_iff]] with x hx1 hx2 hx_cc
    exact ⟨lt_of_le_of_ne hx_cc.1 hx1.symm, lt_of_le_of_ne hx_cc.2 hx2⟩
  filter_upwards [ae_restrict_of_ae
    (IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub (μ := volume) hg_loc),
    hae_oo] with x hx_ldt hx_oo
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hx_ldt.const_mul (1 / 2 : ℝ))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (lt_min (show (0 : ℝ) < x + 1 by linarith [hx_oo.1])
      (show (0 : ℝ) < 1 - x by linarith [hx_oo.2])))] with
    ε (hε : 0 < ε) hε_lt
  have hx_in : x ∈ Icc (-1 + ε) (1 - ε) :=
    ⟨by linarith [hε_lt.trans_le (min_le_left _ _)],
     by linarith [hε_lt.trans_le (min_le_right _ _)]⟩
  rw [Real.norm_eq_abs]
  refine (abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_interior hf_int hf'_int hf''_int
    hε hx_in).trans_eq ?_
  rw [show (∫ y in (x - ε)..(x + ε), |deriv f' y - deriv f' x|) =
        ∫ y in Metric.closedBall x ε, ‖g y - g x‖ ∂volume by
      rw [Real.closedBall_eq_Icc, intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        have hy_cc : y ∈ Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hy.1, hx_in.1], by linarith [hy.2, hx_in.2]⟩
        simp [g, hy_cc, Ioo_subset_Icc_self hx_oo, Real.norm_eq_abs],
    setAverage_eq, smul_eq_mul, show volume.real (Metric.closedBall x ε) = 2 * ε by
      rw [Real.closedBall_eq_Icc, Measure.real, Real.volume_Icc,
        show x + ε - (x - ε) = 2 * ε by ring, ENNReal.toReal_ofReal (by linarith)]]; ring

/-! ### 2. Compactly Supported Even Metric Kernels and Consequences for `L_ε` -/

private lemma integral_even_half {g : ℝ → ℝ} (hg_even : ∀ s, g (-s) = g s)
    (hg_int : IntervalIntegrable g volume (-1) 1) :
    (∫ s in (0 : ℝ)..1, g s) = (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, g s := by
  have h1 := hg_int.mono_set (uIcc_subset_uIcc (a₁ := -1) (b₁ := 0) (by simp) (by simp))
  have h2 := hg_int.mono_set (uIcc_subset_uIcc (a₁ := 0) (b₁ := 1) (by simp) (by simp))
  have hneg : (∫ s in (-1 : ℝ)..0, g s) = ∫ s in (0 : ℝ)..1, g s := by
    rw [← intervalIntegral.integral_congr fun s _ ↦ hg_even s, intervalIntegral.integral_comp_neg]
    simp
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma abs_taylor_rem_sub_le {f'' : ℝ → ℝ}
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {x y B : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hosc : ∀ t ∈ uIcc x y, |f'' t - f'' x| ≤ B) :
    |∫ t in x..y, (f'' t - f'' x) * (y - t)| ≤ B * (y - x) ^ 2 / 2 := by
  have hf''_xy : IntervalIntegrable f'' volume x y := hf''_int.mono_set
    (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact uIcc_subset_Icc hx hy)
  rcases le_total x y with hxy | hyx
  · refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      ((intervalIntegral.integral_mono_on hxy
        ((hf''_xy.sub intervalIntegrable_const).mul_continuousOn (by fun_prop)).abs
        ((by fun_prop : Continuous fun t : ℝ ↦ B * (y - t)).intervalIntegrable _ _) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          exact mul_le_mul_of_nonneg_right
            (hosc t (by rwa [uIcc_of_le hxy])) (sub_nonneg.mpr ht.2)).trans_eq (by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) y, sub_self, integral_id]; ring))
  · rw [show (∫ t in x..y, (f'' t - f'' x) * (y - t)) = ∫ t in y..x, (f'' t - f'' x) * (t - y) by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
    refine (intervalIntegral.abs_integral_le_integral_abs hyx).trans
      ((intervalIntegral.integral_mono_on hyx
        ((hf''_xy.symm.sub intervalIntegrable_const).mul_continuousOn (by fun_prop)).abs
        ((by fun_prop : Continuous fun t : ℝ ↦ B * (t - y)).intervalIntegrable _ _) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact mul_le_mul_of_nonneg_right
            (hosc t (by rw [uIcc_comm, uIcc_of_le hyx]; exact ht)) (sub_nonneg.mpr ht.1)).trans_eq
        (by rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) y, sub_self, integral_id]; ring))

private lemma kernel_taylor_weighted_bound {f f' f'' w : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    {x a b B : ℝ} (hab : a ≤ b) (hxab : x ∈ Icc a b) (hsub : Icc a b ⊆ Icc (-1 : ℝ) 1)
    (hw_nn : ∀ y, 0 ≤ w y) (hw_int : IntervalIntegrable w volume a b)
    (hosc : ∀ t ∈ Icc a b, |f'' t - f'' x| ≤ B) :
    |(∫ y in a..b, w y * (f y - f x)) - f' x * (∫ y in a..b, w y * (y - x)) -
        (1 / 2 : ℝ) * f'' x * (∫ y in a..b, w y * (y - x) ^ 2)| ≤
      (B / 2) * ∫ y in a..b, w y * (y - x) ^ 2 := by
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := hsub hxab
  have hf_cont : ContinuousOn f (Icc (-1) 1) := continuousOn_of_integral_eq_sub hf_int
    ((continuousOn_of_integral_eq_sub hf'_int hf''_int).intervalIntegrable_of_Icc (by norm_num))
  have hrem_eq : ∀ y ∈ Icc a b, (∫ t in x..y, (f'' t - f'' x) * (y - t)) =
      (f y - f x) - f' x * (y - x) - (1 / 2 : ℝ) * f'' x * (y - x) ^ 2 := fun y hy ↦ by
    have htay := interval_taylor_integral_remainder hf_int hf'_int hf''_int hx_cc (hsub hy)
    have hf''_xy : IntervalIntegrable f'' volume x y := hf''_int.mono_set
      (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact uIcc_subset_Icc hx_cc (hsub hy))
    rw [show (fun t : ℝ ↦ (f'' t - f'' x) * (y - t)) = fun t ↦ f'' t * (y - t) - f'' x * (y - t)
          by ext t; ring,
      intervalIntegral.integral_sub (hf''_xy.mul_continuousOn (by fun_prop))
        ((by fun_prop : Continuous fun t : ℝ ↦ f'' x * (y - t)).intervalIntegrable _ _),
      show (∫ t in x..y, f'' x * (y - t)) = (1 / 2 : ℝ) * f'' x * (y - x) ^ 2 by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) y, sub_self, integral_id]; ring]
    linarith
  have hrem_cont : ContinuousOn (fun y ↦ ∫ t in x..y, (f'' t - f'' x) * (y - t)) (Icc a b) :=
    ContinuousOn.congr ((((hf_cont.mono hsub).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))) hrem_eq
  have hint_rem : IntervalIntegrable
      (fun y ↦ w y * ∫ t in x..y, (f'' t - f'' x) * (y - t)) volume a b :=
    hw_int.mul_continuousOn (by rwa [uIcc_of_le hab])
  rw [show (∫ y in a..b, w y * (f y - f x)) - f' x * (∫ y in a..b, w y * (y - x)) -
        (1 / 2 : ℝ) * f'' x * (∫ y in a..b, w y * (y - x) ^ 2) =
      ∫ y in a..b, w y * ∫ t in x..y, (f'' t - f'' x) * (y - t) by
    have h1 : IntervalIntegrable (fun y ↦ f' x * (w y * (y - x))) volume a b :=
      (hw_int.mul_continuousOn (by fun_prop)).const_mul _
    have h2 : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * f'' x * (w y * (y - x) ^ 2)) volume a b :=
      (hw_int.mul_continuousOn (by fun_prop)).const_mul _
    rw [intervalIntegral.integral_congr (g := fun y ↦ f' x * (w y * (y - x)) +
          (1 / 2 : ℝ) * f'' x * (w y * (y - x) ^ 2) +
          w y * ∫ t in x..y, (f'' t - f'' x) * (y - t))
        (fun y hy ↦ by rw [uIcc_of_le hab] at hy; dsimp only; rw [hrem_eq y hy]; ring),
      intervalIntegral.integral_add (h1.add h2) hint_rem, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab hint_rem.abs
    ((hw_int.mul_continuousOn (by fun_prop)).const_mul _) fun y hy ↦ ?_
  rw [abs_mul, abs_of_nonneg (hw_nn y)]
  linarith [mul_le_mul_of_nonneg_left (abs_taylor_rem_sub_le hf''_int hx_cc (hsub hy) fun t ht ↦
    hosc t ((uIcc_subset_Icc hxab hy) ht)) (hw_nn y)]

private lemma kernel_setIntegral_restrict {k g : ℝ → ℝ} {a b x ε : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (-1 : ℝ) 1) (hk_even : ∀ s, k (-s) = k s)
    (hout : ∀ y ∈ Icc (-1 : ℝ) 1, y ∉ Icc a b → k (ε⁻¹ * (y - x)) = 0) :
    (∫ y in Icc (-1 : ℝ) 1, k (ε⁻¹ * dist x y) * g y ∂volume) =
      ∫ y in a..b, k (ε⁻¹ * (y - x)) * g y := by
  have hk_abs : ∀ y : ℝ, k (ε⁻¹ * dist x y) = k (ε⁻¹ * (y - x)) := fun y ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    rcases le_or_gt 0 (y - x) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, hk_even]
  rw [setIntegral_congr_fun measurableSet_Icc (g := (Icc a b).indicator fun y ↦
        k (ε⁻¹ * (y - x)) * g y) (fun y hy ↦ by
      rw [hk_abs y]; by_cases hm : y ∈ Icc a b <;> simp [hm, hout y hy]),
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma kernel_moment_scale {k : ℝ → ℝ} {x ε c d : ℝ} (hε : 0 < ε) (p : ℕ) :
    (∫ y in (x + c * ε)..(x + d * ε), k (ε⁻¹ * (y - x)) * (y - x) ^ p) =
      ε ^ (p + 1) * ∫ s in c..d, k s * s ^ p := by
  rw [show (fun y : ℝ ↦ k (ε⁻¹ * (y - x)) * (y - x) ^ p) =
        fun y ↦ ε ^ p * (fun s ↦ k s * s ^ p) (ε⁻¹ * y - ε⁻¹ * x) by
      ext y; dsimp only; rw [show ε⁻¹ * y - ε⁻¹ * x = ε⁻¹ * (y - x) by ring, mul_pow, inv_pow]
      field_simp [hε.ne'],
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun s ↦ k s * s ^ p) (inv_ne_zero hε.ne') _,
    smul_eq_mul, inv_inv, show ε⁻¹ * (x + c * ε) - ε⁻¹ * x = c by field_simp [hε.ne']; ring,
    show ε⁻¹ * (x + d * ε) - ε⁻¹ * x = d by field_simp [hε.ne']; ring]; ring

/-- **Compactly supported even kernel estimate on `[-1 + ε, 1 - ε] ∪ {-1, 1}`**: for an even
nonnegative normalized kernel `k` supported on `[-1, 1]` with second moment
`M = (1 / 2) ∫_{-1}^1 k(s) s² ds`, if `f'(-1) = f'(1) = 0` and `|f''(t) - f''(x)| ≤ B` on
`[x - ε, x + ε] ∩ [-1, 1]`, then `|ε⁻² L_{K,ε} f(x) - M f''(x)| ≤ M B`. -/
theorem abs_inv_sq_mul_averagingLaplacianMetricKernel_sub_le {f f' f'' k : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0)
    (hk_even : ∀ s, k (-s) = k s) (hk_nonneg : ∀ s, 0 ≤ k s)
    (hk_supp : ∀ s, 1 < |s| → k s = 0)
    (hk_int : IntervalIntegrable k volume (-1) 1) (hk_norm : ∫ s in (-1 : ℝ)..1, k s = 1)
    {x ε B : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hx : x ∈ Icc (-1 + ε) (1 - ε) ∪ ({-1, 1} : Set ℝ))
    (hosc : ∀ t ∈ Icc (-1 : ℝ) 1, |t - x| ≤ ε → |f'' t - f'' x| ≤ B) :
    |(ε ^ 2)⁻¹ * averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε f x -
        ((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, k s * s ^ 2) * f'' x| ≤
      ((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, k s * s ^ 2) * B := by
  let M₂ : ℝ := ∫ s in (-1 : ℝ)..1, k s * s ^ 2
  have hcore : ∀ {g g' g'' : ℝ → ℝ} {y₀ c d ρ : ℝ},
      (∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, g b - g a = ∫ t in a..b, g' t) →
      (∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, g' b - g' a = ∫ t in a..b, g'' t) →
      IntervalIntegrable g'' volume (-1) 1 → c ∈ Icc (-1 : ℝ) 1 → d ∈ Icc (-1 : ℝ) 1 → c ≤ d →
      0 < ρ → y₀ ∈ Icc (y₀ + c * ε) (y₀ + d * ε) → Icc (y₀ + c * ε) (y₀ + d * ε) ⊆ Icc (-1) 1 →
      (∀ y ∈ Icc (-1 : ℝ) 1, y ∉ Icc (y₀ + c * ε) (y₀ + d * ε) → k (ε⁻¹ * (y - y₀)) = 0) →
      (∫ s in c..d, k s) = ρ → (∫ s in c..d, k s * s ^ 2) = ρ * M₂ →
      g' y₀ * (∫ y in (y₀ + c * ε)..(y₀ + d * ε), k (ε⁻¹ * (y - y₀)) * (y - y₀)) = 0 →
      (∀ t ∈ Icc (y₀ + c * ε) (y₀ + d * ε), |g'' t - g'' y₀| ≤ B) →
      |(ε ^ 2)⁻¹ * averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε g y₀ -
          ((1 / 2 : ℝ) * M₂) * g'' y₀| ≤ ((1 / 2 : ℝ) * M₂) * B := by
    intro g g' g'' y₀ c d ρ
      hg_int hg'_int hg''_int hc hd hcd hρ hy0 hsub hout hncd hmcd hlin hosc'
    have hle : y₀ + c * ε ≤ y₀ + d * ε := by nlinarith
    have hden : (∫ z in Icc (-1 : ℝ) 1, k (ε⁻¹ * dist y₀ z) ∂volume) = ε * ρ := by
      have h1 := kernel_setIntegral_restrict (g := fun _ ↦ (1 : ℝ)) hle hsub hk_even hout
      have h2 := kernel_moment_scale (k := k) (x := y₀) (c := c) (d := d) hε 0
      simp only [pow_zero, mul_one, zero_add, pow_one] at h1 h2; rw [h1, h2, hncd]
    have hmom : (∫ y in (y₀ + c * ε)..(y₀ + d * ε), k (ε⁻¹ * (y - y₀)) * (y - y₀) ^ 2) =
        ε ^ 3 * (ρ * M₂) := by rw [kernel_moment_scale (k := k) hε 2, hmcd]
    have hnum : averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε g y₀ =
        (ε * ρ)⁻¹ * ∫ y in (y₀ + c * ε)..(y₀ + d * ε), k (ε⁻¹ * (y - y₀)) * (g y - g y₀) := by
      rw [averagingLaplacianMetricKernel_apply, hden,
        setIntegral_congr_fun measurableSet_Icc (g := fun y ↦ (ε * ρ)⁻¹ *
          (k (ε⁻¹ * dist y₀ y) * (g y - g y₀))) (fun _ _ ↦ by ring),
        integral_const_mul, kernel_setIntegral_restrict hle hsub hk_even hout]
    have hw_int : IntervalIntegrable (fun y ↦ k (ε⁻¹ * (y - y₀))) volume
        (y₀ + c * ε) (y₀ + d * ε) := by
      have hk_cd : IntervalIntegrable k volume c d := hk_int.mono_set (by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact uIcc_subset_Icc hc hd)
      have hcomp := (hk_cd.comp_sub_right (ε⁻¹ * y₀)).comp_mul_left (c := ε⁻¹)
      rw [show (c + ε⁻¹ * y₀) / ε⁻¹ = y₀ + c * ε by field_simp [hε.ne']; ring,
        show (d + ε⁻¹ * y₀) / ε⁻¹ = y₀ + d * ε by field_simp [hε.ne']; ring] at hcomp
      simpa only [show ∀ y : ℝ, ε⁻¹ * (y - y₀) = ε⁻¹ * y - ε⁻¹ * y₀ by intro y; ring] using hcomp
    have htw := kernel_taylor_weighted_bound hg_int hg'_int hg''_int hle hy0 hsub
      (fun _ ↦ hk_nonneg _) hw_int hosc'
    rw [hlin, sub_zero, hmom] at htw
    rw [show (ε ^ 2)⁻¹ *
          averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε g y₀ -
          ((1 / 2 : ℝ) * M₂) * g'' y₀ = (ε ^ 3 * ρ)⁻¹ *
          ((∫ y in (y₀ + c * ε)..(y₀ + d * ε), k (ε⁻¹ * (y - y₀)) * (g y - g y₀)) -
            (1 / 2 : ℝ) * g'' y₀ * (ε ^ 3 * (ρ * M₂))) by rw [hnum]; field_simp [hε.ne', hρ.ne'],
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left htw (by positivity)).trans_eq (by field_simp [hε.ne', hρ.ne'])
  have hleft_case : ∀ {g g' g'' : ℝ → ℝ},
      (∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, g b - g a = ∫ t in a..b, g' t) →
      (∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, g' b - g' a = ∫ t in a..b, g'' t) →
      IntervalIntegrable g'' volume (-1) 1 → g' (-1) = 0 →
      (∀ t ∈ Icc (-1 : ℝ) 1, |t - (-1)| ≤ ε → |g'' t - g'' (-1)| ≤ B) →
      |(ε ^ 2)⁻¹ * averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε g (-1) -
          ((1 / 2 : ℝ) * M₂) * g'' (-1)| ≤ ((1 / 2 : ℝ) * M₂) * B :=
    fun hg_int hg'_int hg''_int hg'_neg1 hosc_g ↦
      hcore hg_int hg'_int hg''_int (c := 0) (d := 1) (ρ := 1 / 2) (by simp) (by simp) zero_le_one
        (by norm_num) ⟨by linarith, by linarith⟩ (Icc_subset_Icc (by linarith) (by linarith))
        (fun y hy hm ↦ hk_supp _ (by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε), abs_of_nonneg (by linarith [hy.1]),
            ← div_eq_inv_mul, one_lt_div hε]
          simp only [mem_Icc, zero_mul, add_zero, one_mul, hy.1, true_and, not_le] at hm
          linarith))
        (by rw [integral_even_half hk_even hk_int, hk_norm, mul_one])
        (integral_even_half (fun s ↦ by rw [hk_even s]; ring)
          (hk_int.mul_continuousOn (by fun_prop)))
        (by rw [hg'_neg1, zero_mul]) (fun t ht ↦ hosc_g t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  rcases hx with hx_in | (rfl | rfl)
  · have hodd : (∫ s in (-1 : ℝ)..1, k s * s) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (f := fun s : ℝ ↦ k s * s)
      rw [show (fun s : ℝ ↦ k (-s) * (-s)) = fun s ↦ -(k s * s) by ext s; rw [hk_even s]; ring,
        intervalIntegral.integral_neg, neg_neg] at hneg; linarith
    refine hcore hf_int hf'_int hf''_int (c := -1) (d := 1) (ρ := 1) (by simp) (by simp)
      (by norm_num) zero_lt_one ⟨by linarith, by linarith⟩
      (Icc_subset_Icc (by linarith [hx_in.1]) (by linarith [hx_in.2])) (fun y _ hm ↦ hk_supp _ (by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul, one_lt_div hε, lt_abs]
        simp only [mem_Icc, neg_one_mul, one_mul, not_and_or, not_le] at hm
        exact hm.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))))
      hk_norm (by simp [M₂]) (by
        have h1 := kernel_moment_scale (k := k) (x := x) (c := -1) (d := 1) hε 1
        simp only [pow_one, one_add_one_eq_two] at h1; rw [h1, hodd]; ring)
      (fun t ht ↦ hosc t ⟨by linarith [ht.1, hx_in.1], by linarith [ht.2, hx_in.2]⟩
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  · exact hleft_case hf_int hf'_int hf''_int hf'_neg1 hosc
  · obtain ⟨hg_int, hg'_int, hg''_int⟩ := neg_comp_integral_hypotheses hf_int hf'_int hf''_int
    have hsymm : averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε f 1 =
        averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε
          (fun u ↦ f (-u)) (-1) := by
      simp only [averagingLaplacianMetricKernel_apply]
      have hIcc_neg : ∀ φ : ℝ → ℝ, (∫ y in Icc (-1 : ℝ) 1, φ y ∂volume) =
          ∫ y in Icc (-1 : ℝ) 1, φ (-y) ∂volume := fun φ ↦ by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_comp_neg]; simp
      have hdist : ∀ y : ℝ, dist (1 : ℝ) (-y) = dist (-1 : ℝ) y := fun y ↦ by
        rw [Real.dist_eq, Real.dist_eq, show (1 : ℝ) - -y = -(-1 - y) by ring, abs_neg]
      rw [show (∫ z in Icc (-1 : ℝ) 1, k (ε⁻¹ * dist (1 : ℝ) z) ∂volume) =
          ∫ z in Icc (-1 : ℝ) 1, k (ε⁻¹ * dist (-1 : ℝ) z) ∂volume by
        rw [hIcc_neg]; exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by rw [hdist],
        hIcc_neg (fun y ↦ (k (ε⁻¹ * dist (1 : ℝ) y) /
          ∫ z in Icc (-1 : ℝ) 1, k (ε⁻¹ * dist (-1 : ℝ) z) ∂volume) * (f y - f 1))]
      exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [hdist, neg_neg]
    rw [hsymm]
    simpa [neg_neg] using hleft_case hg_int hg'_int hg''_int (by simp [hf'_pos1])
      fun t ht _ ↦ by
        simpa [neg_neg] using hosc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (by rwa [show -t - 1 = -(t - (-1)) by ring, abs_neg])

/-- **Pointwise convergence for compactly supported even kernels**: if `f''` is continuous on
`[-1, 1]` and `f'(-1) = f'(1) = 0`, then for an even nonnegative normalized kernel `k` supported
on `[-1, 1]`, `ε⁻² L_{K,ε} f(x) → M f''(x)` at every `x ∈ [-1, 1]`, where
`M = (1 / 2) ∫_{-1}^1 k(s) s² ds`. -/
theorem tendsto_inv_sq_mul_averagingLaplacianMetricKernel_of_continuousOn {f f' f'' k : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0)
    (hk_even : ∀ s, k (-s) = k s) (hk_nonneg : ∀ s, 0 ≤ k s)
    (hk_supp : ∀ s, 1 < |s| → k s = 0)
    (hk_int : IntervalIntegrable k volume (-1) 1) (hk_norm : ∫ s in (-1 : ℝ)..1, k s = 1) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun ε : ℝ ↦
          (ε ^ 2)⁻¹ * averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε f x)
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, k s * s ^ 2) * f'' x)) :=
  tendsto_of_bound_interior_and_endpoints hf''_cont
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦
      mul_nonneg (hk_nonneg s) (sq_nonneg s)))
    fun x ε B hε hε2 _ hx hosc ↦
      abs_inv_sq_mul_averagingLaplacianMetricKernel_sub_le
        (integral_eq_sub_of_continuousOn_hasDerivAt hf_cont hf_deriv hf'_cont)
        (integral_eq_sub_of_continuousOn_hasDerivAt hf'_cont hf'_deriv hf''_cont)
        (hf''_cont.intervalIntegrable_of_Icc (by norm_num)) hf'_neg1 hf'_pos1
        hk_even hk_nonneg hk_supp hk_int hk_norm hε hε2 hx hosc

private lemma abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_bound {f f' f'' : ℝ → ℝ}
    (hf_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f y - f x = ∫ t in x..y, f' t)
    (hf'_int : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, f' y - f' x = ∫ t in x..y, f'' t)
    (hf''_int : IntervalIntegrable f'' volume (-1) 1)
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0)
    {x ε B : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hx : x ∈ Icc (-1 + ε) (1 - ε) ∪ ({-1, 1} : Set ℝ))
    (hosc : ∀ t ∈ Icc (-1 : ℝ) 1, |t - x| ≤ ε → |f'' t - f'' x| ≤ B) :
    |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x| ≤ (1 / 6 : ℝ) * B := by
  let k : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  have hav_eq : intervalAveragingLaplacian ε f x =
      averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1)) k ε f x := by
    rw [show intervalAveragingLaplacian ε f x =
        averagingLaplacianMetricKernel (volume.restrict (Icc (-1 : ℝ) 1))
          ((Iio (1 : ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ))) ε f x by
        rw [averagingLaplacianMetricKernel_ball_const_eq_averagingLaplacianSet
            (volume.restrict (Icc (-1 : ℝ) 1)) (c := (1 / 2 : ℝ)) (by norm_num) hε f x,
          intervalAveragingLaplacian_apply, averagingLaplacianSet_apply, Measure.real, Measure.real,
          Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet, intervalTruncBall_def],
      averagingLaplacianMetricKernel_apply, averagingLaplacianMetricKernel_apply]
    simp_rw [show ∀ y : ℝ, k (ε⁻¹ * dist x y) =
        (Iio (1 : ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ε⁻¹ * dist x y) from fun y ↦ by
      have hnn : 0 ≤ ε⁻¹ * dist x y := mul_nonneg (inv_nonneg.mpr hε.le) dist_nonneg
      by_cases hlt : ε⁻¹ * dist x y < 1
      · simp [k, mem_Ioo, mem_Iio, hlt, show (-1 : ℝ) < ε⁻¹ * dist x y by linarith]
      · simp [k, mem_Ioo, mem_Iio, hlt]]
  have hk_int : IntervalIntegrable k volume (-1) 1 := by
    refine (intervalIntegrable_const (c := (1 / 2 : ℝ))).congr_ae ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), (1 / 2 : ℝ) = k t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 1 by simp [ae_iff]] with t ht1 ht
    simp [k, mem_Ioo, ht.1, lt_of_le_of_ne ht.2 ht1]
  have hk_norm : ∫ s in (-1 : ℝ)..1, k s = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 / 2 : ℝ))
        (fun s hs ↦ by simp [k, hs]), setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hk_mom : (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, k s * s ^ 2 = 1 / 6 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun s ↦ (1 / 2 : ℝ) * s ^ 2)
        (fun s hs ↦ by simp [k, hs]), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul, integral_pow]; norm_num
  rw [hav_eq, ← hk_mom]
  exact abs_inv_sq_mul_averagingLaplacianMetricKernel_sub_le hf_int hf'_int hf''_int hf'_neg1
    hf'_pos1 (fun s ↦ by
      simp [k, Set.indicator, show -s ∈ Ioo (-1 : ℝ) 1 ↔ s ∈ Ioo (-1 : ℝ) 1 from
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩])
    (fun s ↦ by by_cases h : s ∈ Ioo (-1 : ℝ) 1 <;> simp [k, h])
    (fun s hs ↦ by simp [k, show s ∉ Ioo (-1 : ℝ) 1 from fun hm ↦ by linarith [abs_lt.mpr hm]])
    hk_int hk_norm hε hε2 hx hosc

/-- **Everywhere pointwise convergence for continuous `f''`**: if `f''` is continuous on `[-1, 1]`
and `f'(-1) = f'(1) = 0`, then `ε⁻² L_ε f(x) → (1 / 6) f''(x)` as `ε → 0⁺` for every
`x ∈ [-1, 1]`. -/
theorem tendsto_inv_sq_mul_intervalAveragingLaplacian_of_continuousOn {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x)
        (𝓝[>] 0) (𝓝 ((1 / 6 : ℝ) * f'' x)) :=
  tendsto_of_bound_interior_and_endpoints hf''_cont (by norm_num) fun x ε B hε hε2 _ hx ho ↦
    abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_bound
      (integral_eq_sub_of_continuousOn_hasDerivAt hf_cont hf_deriv hf'_cont)
      (integral_eq_sub_of_continuousOn_hasDerivAt hf'_cont hf'_deriv hf''_cont)
      (hf''_cont.intervalIntegrable_of_Icc (by norm_num)) hf'_neg1 hf'_pos1 hε hε2 hx ho

/-- **Quantitative Hölder error bound on `[-1 + ε, 1 - ε] ∪ {-1, 1}`**: if `f'(-1) = f'(1) = 0`
and `f''` is `α`-Hölder on `[-1, 1]` with constant `C`, then for `0 < ε ≤ 2` and every
`x ∈ [-1 + ε, 1 - ε] ∪ {-1, 1}`, `|ε⁻² L_ε f(x) - (1 / 6) f''(x)| ≤ (C / 6) ε^α`. -/
theorem abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_holder {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C * |y - z| ^ α)
    {x ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hx : x ∈ Icc (-1 + ε) (1 - ε) ∪ ({-1, 1} : Set ℝ)) :
    |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x| ≤
      (C / 6) * ε ^ α := by
  have hf''_cont := continuousOn_of_holder hC hα hhold
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := hx.elim
    (fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩) fun h ↦ by rcases h with rfl | rfl <;> simp
  linarith [abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_bound
    (integral_eq_sub_of_continuousOn_hasDerivAt hf_cont hf_deriv hf'_cont)
    (integral_eq_sub_of_continuousOn_hasDerivAt hf'_cont hf'_deriv hf''_cont)
    (hf''_cont.intervalIntegrable_of_Icc (by norm_num)) hf'_neg1 hf'_pos1 hε hε2 hx fun t ht htx ↦
      (hhold t ht x hx_cc).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) htx hα.le) hC)]

/-- **Uniform Hölder convergence on compact interior subsets together with the endpoints**:
for any compact `K ⊆ (-1, 1)`, there is `ε₀ > 0` such that
`|ε⁻² L_ε f(x) - (1 / 6) f''(x)| ≤ (C / 6) ε^α` holds uniformly for all `0 < ε ≤ ε₀` and all
`x ∈ K ∪ {-1, 1}`. -/
theorem exists_bound_inv_sq_mul_intervalAveragingLaplacian_of_holder_compact {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf'_neg1 : f' (-1) = 0) (hf'_pos1 : f' 1 = 0)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C * |y - z| ^ α)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_sub : K ⊆ Ioo (-1 : ℝ) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ x ∈ K ∪ ({-1, 1} : Set ℝ),
        |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x| ≤
          (C / 6) * ε ^ α := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨2, by norm_num, fun ε hε hε2 x hx ↦
      abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_holder hf_cont hf_deriv hf'_cont
        hf'_deriv hf'_neg1 hf'_pos1 hC hα hhold hε hε2 (Or.inr (by simpa using hx))⟩
  · obtain ⟨a, haK, hamin⟩ := hK_comp.exists_isMinOn hKne continuousOn_id
    obtain ⟨b, hbK, hbmax⟩ := hK_comp.exists_isMaxOn hKne continuousOn_id
    let ε₀ : ℝ := min (a + 1) (1 - b)
    have hε₀_le2 : ε₀ ≤ 2 := by
      linarith [min_le_left (a + 1) (1 - b), min_le_right (a + 1) (1 - b),
        (hK_sub haK).2, (hK_sub hbK).1]
    refine ⟨ε₀, lt_min (by linarith [(hK_sub haK).1]) (by linarith [(hK_sub hbK).2]),
      fun ε hε hε0 x hx ↦ abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_of_holder hf_cont
        hf_deriv hf'_cont hf'_deriv hf'_neg1 hf'_pos1 hC hα hhold hε (hε0.trans hε₀_le2)
        (hx.elim (fun hxK ↦ Or.inl ⟨by
            have hax : a ≤ x := hamin hxK
            have hεa : ε ≤ a + 1 := hε0.trans (min_le_left _ _)
            linarith,
          by
            have hxb : x ≤ b := hbmax hxK
            have hεb : ε ≤ 1 - b := hε0.trans (min_le_right _ _)
            linarith⟩) Or.inr)⟩

/-- **Exact boundary-layer formula for `f(y) = (1 - y²)²`**: for `0 < ε ≤ 1`, evaluating at
`x = -1 + ε / 2` gives
`ε⁻² L_ε f(-1 + ε / 2) - (1 / 6) f''(-1 + ε / 2) = 2 / 3 - (7 / 8) ε + (9 / 20) ε²`. -/
theorem boundaryLayerCounterexample_intervalAveragingLaplacian_eq {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) (-1 + ε / 2) -
        (1 / 6 : ℝ) * (12 * (-1 + ε / 2) ^ 2 - 4) =
      2 / 3 - (7 / 8 : ℝ) * ε + (9 / 20 : ℝ) * ε ^ 2 := by
  let x : ℝ := -1 + ε / 2; let f : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
  have hball : intervalTruncBall x ε = Ico (-1) (-1 + 3 * ε / 2) := by
    rw [intervalTruncBall_eq_Ioo_inter_Icc]; ext y
    simp only [x, mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
    exact ⟨fun ⟨⟨_, hy2⟩, hy3, _⟩ ↦ ⟨hy3, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hy1, by linarith⟩⟩
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ t - (2 / 3 : ℝ) * t ^ 3 + (1 / 5 : ℝ) * t ^ 5 - f x * t)
        (f y - f x) y := fun y ↦
    ((((hasDerivAt_id y).fun_sub ((hasDerivAt_pow 3 y).const_mul (2 / 3 : ℝ))).fun_add
      ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ))).fun_sub
      ((hasDerivAt_id y).const_mul (f x))).congr_deriv (by simp only [f]; norm_num; ring)
  rw [intervalAveragingLaplacian_apply, hball, Measure.real, Real.volume_Ico,
    show -1 + 3 * ε / 2 - -1 = 3 * ε / 2 by ring, ENNReal.toReal_ofReal (by linarith),
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      ((by fun_prop : Continuous fun y : ℝ ↦ f y - f x).intervalIntegrable _ _)]
  simp only [f, x]; field_simp [hε.ne']; ring

/-- **Verified counterexample to global uniform Hölder convergence on `[-1, 1]`**: the smooth
function `f(y) = (1 - y²)²` satisfies `f'(-1) = f'(1) = 0` and has Lipschitz (hence `α`-Hölder for
every `α ∈ (0, 1]`) second derivative `f''(y) = 12 y² - 4`, yet for every `α > 0` and every
`C : ℝ` there exist `ε ∈ (0, 1)` and `x ∈ [-1, 1]` with
`C ε^α < |ε⁻² L_ε f(x) - (1 / 6) f''(x)|`. -/
theorem not_uniform_holder_bound_intervalAveragingLaplacian :
    let f : ℝ → ℝ := fun y ↦ (1 - y ^ 2) ^ 2
    let f' : ℝ → ℝ := fun y ↦ 4 * y ^ 3 - 4 * y
    let f'' : ℝ → ℝ := fun y ↦ 12 * y ^ 2 - 4
    (∀ t : ℝ, HasDerivAt f (f' t) t) ∧
    (∀ t : ℝ, HasDerivAt f' (f'' t) t) ∧
    f' (-1) = 0 ∧ f' 1 = 0 ∧
    (∀ α ∈ Ioc (0 : ℝ) 1, ∃ C_h ≥ (0 : ℝ),
      ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C_h * |y - z| ^ α) ∧
    Tendsto (fun ε : ℝ ↦
        (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f (-1 + ε / 2) - (1 / 6 : ℝ) * f'' (-1 + ε / 2))
      (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) ∧
    (∀ (α : ℝ), 0 < α → ∀ C : ℝ,
      ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Icc (-1 : ℝ) 1,
        C * ε ^ α < |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x|) := by
  intro f f' f''
  have hhold : ∀ α ∈ Ioc (0 : ℝ) 1, ∃ C_h ≥ (0 : ℝ),
      ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C_h * |y - z| ^ α := by
    intro α ⟨hα0, hα1⟩; refine ⟨48, by norm_num, fun y hy z hz ↦ ?_⟩
    have hsum : |y + z| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
    have hsub : |y - z| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
    have hpow : |y - z| ≤ 2 * |y - z| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg (y - z)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
      · have h1 : |y - z| ^ (1 - α) ≤ 2 :=
          calc |y - z| ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) := Real.rpow_le_rpow hpos.le hsub (by linarith)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        calc |y - z| = |y - z| ^ (1 - α) * |y - z| ^ α := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          _ ≤ 2 * |y - z| ^ α := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le α)
    rw [show f'' y - f'' z = 12 * (y + z) * (y - z) by simp only [f'']; ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    have hmul : 12 * |y + z| ≤ 24 := by linarith
    linarith [mul_le_mul hmul hpow (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 24)]
  have hev01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with ε h0 h1 using ⟨h0, h1⟩
  have htend : Tendsto (fun ε : ℝ ↦
      (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f (-1 + ε / 2) - (1 / 6 : ℝ) * f'' (-1 + ε / 2))
      (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) :=
    (show Tendsto (fun ε : ℝ ↦ (2 / 3 : ℝ) - (7 / 8 : ℝ) * ε + (9 / 20 : ℝ) * ε ^ 2)
        (𝓝[>] 0) (𝓝 (2 / 3 : ℝ)) by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        (2 / 3 : ℝ) - (7 / 8 : ℝ) * ε + (9 / 20 : ℝ) * ε ^ 2).continuousAt (x := 0)).tendsto
        |>.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [hev01] with ε hε
      exact (boundaryLayerCounterexample_intervalAveragingLaplacian_eq hε.1 hε.2.le).symm)
  refine ⟨fun t ↦ (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).pow 2).congr_deriv
      (by simp only [f']; norm_num; ring),
    fun t ↦ (((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).fun_sub
      ((hasDerivAt_id t).const_mul (4 : ℝ))).congr_deriv (by simp only [f'']; norm_num; ring),
    by norm_num [f'], by norm_num [f'], hhold, htend, fun α hα C ↦ ?_⟩
  have hC_lim : Tendsto (fun ε : ℝ ↦ C * ε ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (((Real.continuous_rpow_const hα.le).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C
  obtain ⟨ε, hε1, hε2, hε3⟩ := (((tendsto_order.mp htend.abs).1 (1 / 2) (by norm_num)).and
    (((tendsto_order.mp hC_lim).2 (1 / 2) (by norm_num)).and hev01)).exists
  exact ⟨ε, hε3, -1 + ε / 2, ⟨by linarith [hε3.1], by linarith [hε3.2]⟩, hε2.trans hε1⟩

end AveragingLaplacianInterval

end Papers.arxiv_2406_19510

end
