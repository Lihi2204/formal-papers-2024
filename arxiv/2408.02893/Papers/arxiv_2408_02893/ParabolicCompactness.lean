/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02893.Defs
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Parabolic Compactness and Duhamel Estimates for `arxiv-2408.02893`

This module provides the parabolic compactness theorem used in Section 4 of Liang--Zhang
(`arXiv:2408.02893v1`) without introducing parabolic Sobolev spaces `W^{2,1;r}_{loc}`.
It proves:

1. `duhamel_representation_of_compactSupport`: Duhamel representation for spatially compactly
   supported classical `C^{2,1}` functions, requiring no Hölder regularity on `∂_t w - Δ w`.
2. `heatCauchyPotential_isClassicalC21On`, `exists_cauchy_holder_bounds`,
   `exists_duhamel_holder_bounds`: uniform spatial and temporal `C^{1/2, 1/4}` bounds for
   `w` and `∇_x w` from bounded data alone.
3. `cutoff_isClassicalC21On` and `compactness_blowup_limit`: spatial cutoff localization,
   diagonal Arzelà–Ascoli extraction, and classical `C^{2,1}` PDE limit upgrade for blow-up
   sequences.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Convolution Gradient Interval NNReal

namespace Papers.arxiv_2408_02893

section DuhamelRepresentation

private lemma heatKernel_convolution_eq_integral_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K g : E → ℝ) (x : E) :
    (K ⋆ g) x = ∫ y : E, K (x - y) * g y := by
  rw [MeasureTheory.convolution_def]
  have heq := MeasureTheory.integral_sub_left_eq_self
    (fun z : E ↦ ContinuousLinearMap.lsmul ℝ ℝ (K z) (g (x - z))) (volume : Measure E) x
  simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using heq.symm

private lemma laplacian_eq_zero_of_outside_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {R : ℝ} (hg : ∀ y : E, R ≤ ‖y‖ → g y = 0) {y : E} (hy : R < ‖y‖) :
    Δ g y = 0 := by
  have hev : g =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact hg z hz.le
  have hf1 : fderiv ℝ g =ᶠ[𝓝 y] 0 :=
    hev.eventuallyEq_nhds.mono fun z hz ↦ by rw [hz.fderiv_eq]; simp
  rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]; simp

private lemma exists_bound_on_compact_slab
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ → ℝ} {t₀ t₁ R : ℝ}
    (hf_cont : ContinuousOn (fun z : E × ℝ ↦ f z.1 z.2) (Set.univ ×ˢ Set.Icc t₀ t₁))
    (hf_supp : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : E, R ≤ ‖y‖ → f y t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ t₁, ∀ y : E, |f y t| ≤ M := by
  rcases Set.eq_empty_or_nonempty (Set.Icc t₀ t₁) with hI | hI
  · exact ⟨0, le_rfl, fun t ht ↦ (Set.eq_empty_iff_forall_notMem.mp hI t ht).elim⟩
  · have hcpt := (isCompact_closedBall (0 : E) (max R 1)).prod
      (isCompact_Icc : IsCompact (Set.Icc t₀ t₁))
    have hne : (Metric.closedBall (0 : E) (max R 1) ×ˢ Set.Icc t₀ t₁).Nonempty :=
      ⟨(0, hI.some), Metric.mem_closedBall_self (by positivity), hI.some_mem⟩
    obtain ⟨z₀, -, hz₀⟩ := hcpt.exists_isMaxOn hne
      ((hf_cont.mono (Set.prod_mono (Set.subset_univ _) subset_rfl)).abs)
    refine ⟨max 0 |f z₀.1 z₀.2|, le_max_left _ _, fun t ht y ↦ ?_⟩
    by_cases hy : ‖y‖ ≤ max R 1
    · have hmem : (y, t) ∈ Metric.closedBall (0 : E) (max R 1) ×ˢ Set.Icc t₀ t₁ :=
        ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy), ht⟩
      exact (hz₀ hmem).trans (le_max_right _ _)
    · rw [hf_supp t ht y ((le_max_left R 1).trans (le_of_not_ge hy)), abs_zero]
      exact le_max_left _ _

private lemma continuousOn_heatKernel_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℝ) (x : E) :
    ContinuousOn (fun q : ℝ × E ↦ TauCeti.heatKernel (τ - q.1) (x - q.2))
      (Set.Iio τ ×ˢ Set.univ) := by
  intro q hq
  have hq_pos : 0 < τ - q.1 := sub_pos.mpr hq.1
  have h1 : ContinuousAt (fun p : ℝ × E ↦
      (4 * Real.pi * (τ - p.1)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - p.2‖ ^ 2 / (4 * (τ - p.1)))) q :=
    (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))).mul
      (Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)))
  exact (h1.congr (Eventually.of_forall fun p ↦ (TauCeti.heatKernel_apply _ _).symm))
    |>.continuousWithinAt

private lemma continuous_laplacian_heatKernel_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {τ : ℝ} (x : E) :
    Continuous (fun y : E ↦ Δ (TauCeti.heatKernel τ : E → ℝ) (x - y)) := by
  have h1 : (fun y : E ↦ Δ (TauCeti.heatKernel τ : E → ℝ) (x - y)) =
      fun y ↦ (‖x - y‖ ^ 2 / (4 * τ ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * τ)) *
        TauCeti.heatKernel τ (x - y) := by
    ext y; exact TauCeti.laplacian_heatKernel τ (x - y)
  rw [h1]
  exact ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).sub continuous_const).mul
    ((TauCeti.contDiff_heatKernel τ (k := 0)).continuous.comp (continuous_const.sub continuous_id))

private lemma exists_bound_shift_heatKernel_deriv {N : ℕ}
    {a b t₀ t₁ τ s₀ δ : ℝ} (R₁ : ℝ) {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (ha : a < t₀) (hb : t₁ < b) (hball_sub : Metric.closedBall s₀ δ ⊆ Set.Ioo 0 τ)
    (hw_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ w z.1 z.2)
      (Set.univ ×ˢ Set.Ioo a b))
    (hw_cdt : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (w z.1) z.2)
      (Set.univ ×ˢ Set.Ioo a b))
    (hτ1 : τ ≤ t₁ - t₀) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Metric.closedBall s₀ δ,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁,
        ‖-(Δ (TauCeti.heatKernel (τ - s) : EuclideanSpace ℝ (Fin N) → ℝ) (x - y)) *
          w y (t₀ + s) + TauCeti.heatKernel (τ - s) (x - y) * deriv (w y) (t₀ + s)‖ ≤ B := by
  let E := EuclideanSpace ℝ (Fin N)
  let K := Metric.closedBall s₀ δ ×ˢ Metric.closedBall (0 : E) R₁
  have hsub_prod : K ⊆ Set.Iio τ ×ˢ Set.univ :=
    Set.prod_mono (fun s hs ↦ (hball_sub hs).2) (Set.subset_univ _)
  have hsub_w : K ⊆ (fun q : ℝ × E ↦ (q.2, t₀ + q.1)) ⁻¹' (Set.univ ×ˢ Set.Ioo a b) := fun q hq ↦
    ⟨Set.mem_univ _, ⟨by linarith [(hball_sub hq.1).1], by linarith [(hball_sub hq.1).2, hτ1]⟩⟩
  have hmap : Continuous (fun q : ℝ × E ↦ (q.2, t₀ + q.1)) :=
    continuous_snd.prodMk (continuous_const.add continuous_fst)
  have hcoef : ContinuousOn (fun q : ℝ × E ↦
      -(‖x - q.2‖ ^ 2 / (4 * (τ - q.1) ^ 2) - (N : ℝ) / (2 * (τ - q.1)))) K := fun q hq ↦ by
    have hq_pos : 0 < τ - q.1 := sub_pos.mpr (hball_sub hq.1).2
    exact (((ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).sub
      (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity))).neg).continuousWithinAt
  have hg_cont : ContinuousOn (fun q : ℝ × E ↦
      ‖(-(‖x - q.2‖ ^ 2 / (4 * (τ - q.1) ^ 2) - (N : ℝ) / (2 * (τ - q.1))) *
          TauCeti.heatKernel (τ - q.1) (x - q.2)) * w q.2 (t₀ + q.1) +
        TauCeti.heatKernel (τ - q.1) (x - q.2) * deriv (w q.2) (t₀ + q.1)‖) K :=
    (((hcoef.mul ((continuousOn_heatKernel_sub τ x).mono hsub_prod)).mul
      (hw_c.comp hmap.continuousOn hsub_w)).add
      (((continuousOn_heatKernel_sub τ x).mono hsub_prod).mul
        (hw_cdt.comp hmap.continuousOn hsub_w))).norm
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall s₀ δ).prod (isCompact_closedBall (0 : E) R₁)).bddAbove_image hg_cont
  refine ⟨max B 0, le_max_right _ _, fun s hs y hy ↦ (hB ⟨(s, y), ⟨hs, hy⟩, ?_⟩).trans
    (le_max_left _ _)⟩
  dsimp only [Function.comp_apply]
  rw [TauCeti.laplacian_heatKernel (τ - s) (x - y), finrank_euclideanSpace_fin]; ring_nf

private lemma hasDerivAt_shift_heatKernel_integral {N : ℕ}
    {a b t₀ t₁ R₀ R₁ M_w τ s₀ : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (ha : a < t₀) (hb : t₁ < b) (hR₀ : R₀ < R₁)
    (hw : IsClassicalC21On Set.univ (Set.Ioo a b) w)
    (hw_supp : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖y‖ → w y t = 0)
    (hMw : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin N), |w y t| ≤ M_w)
    (hτ1 : τ ≤ t₁ - t₀) (x : EuclideanSpace ℝ (Fin N)) (hs₀ : s₀ ∈ Set.Ioo 0 τ) :
    HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential (fun y ↦ w y (t₀ + s)) (τ - s) x)
      (∫ y : EuclideanSpace ℝ (Fin N),
        -(Δ (TauCeti.heatKernel (τ - s₀) : EuclideanSpace ℝ (Fin N) → ℝ) (x - y)) * w y (t₀ + s₀) +
          TauCeti.heatKernel (τ - s₀) (x - y) * deriv (w y) (t₀ + s₀)) s₀ := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨-, -, hw_sp, hw_tm, hw_c, _, _, hw_cdt⟩ := isClassicalC21On_def.mp hw
  have hIcc_sub : Set.Icc t₀ t₁ ⊆ Set.Ioo a b := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hw_supp1 : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : E, R₁ ≤ ‖y‖ → w y t = 0 :=
    fun t ht' y hy ↦ hw_supp t ht' y (hR₀.le.trans hy)
  obtain ⟨δ, hδ, hball_sub⟩ : ∃ δ > 0, Metric.closedBall s₀ δ ⊆ Set.Ioo 0 τ := by
    refine ⟨min s₀ (τ - s₀) / 2, by positivity [hs₀.1, sub_pos.mpr hs₀.2], fun s hs ↦ ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hs
    have h1 := div_le_div_of_nonneg_right (min_le_left s₀ (τ - s₀)) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := div_le_div_of_nonneg_right (min_le_right s₀ (τ - s₀)) (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  obtain ⟨B, -, hB_le⟩ :=
    exists_bound_shift_heatKernel_deriv R₁ ha hb hball_sub hw_c hw_cdt hτ1 x
  have hK_c : ∀ {s}, Continuous (fun y : E ↦ TauCeti.heatKernel (τ - s) (x - y)) := fun {_} ↦
    (TauCeti.contDiff_heatKernel (E := E) _ (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)
  have hw_c' : ∀ {s}, s ∈ Set.Ioo 0 τ → Continuous (fun y : E ↦ w y (t₀ + s)) := fun hs ↦
    (contDiffOn_univ.mp
      (hw_sp _ (hIcc_sub ⟨by linarith [hs.1], by linarith [hs.2, hτ1]⟩))).continuous
  have hdt_c' : Continuous (fun y : E ↦ deriv (w y) (t₀ + s₀)) :=
    hw_cdt.comp_continuous (continuous_id.prodMk continuous_const)
      fun y ↦ ⟨Set.mem_univ _, hIcc_sub ⟨by linarith [hs₀.1], by linarith [hs₀.2, hτ1]⟩⟩
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun y : E ↦ TauCeti.heatKernel (τ - s) (x - y) * w y (t₀ + s)) :=
    eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs ↦
      (hK_c.mul (hw_c' (hball_sub (Metric.ball_subset_closedBall hs)))).aestronglyMeasurable
  have hG_s0_int : Integrable (fun y : E ↦ TauCeti.heatKernel (τ - s₀) (x - y) * w y (t₀ + s₀)) :=
    (((TauCeti.integrable_heatKernel (sub_pos.mpr hs₀.2)).comp_sub_left x).mul_const M_w).mono'
      (hK_c.mul (hw_c' hs₀)).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (TauCeti.heatKernel_pos (sub_pos.mpr hs₀.2) _).le]
        exact mul_le_mul_of_nonneg_left
          (hMw (t₀ + s₀) ⟨by linarith [hs₀.1], by linarith [hs₀.2, hτ1]⟩ y)
          (TauCeti.heatKernel_pos (sub_pos.mpr hs₀.2) _).le)
  have hG'_s0_meas : AEStronglyMeasurable (fun y : E ↦
      -(Δ (TauCeti.heatKernel (τ - s₀) : E → ℝ) (x - y)) * w y (t₀ + s₀) +
        TauCeti.heatKernel (τ - s₀) (x - y) * deriv (w y) (t₀ + s₀)) :=
    (((continuous_laplacian_heatKernel_sub x).neg.mul (hw_c' hs₀)).add
      (hK_c.mul hdt_c')).aestronglyMeasurable
  obtain ⟨bound, hbound_int, hbound⟩ : ∃ bound : E → ℝ, Integrable bound ∧
      ∀ᵐ y, ∀ s ∈ Metric.ball s₀ δ,
        ‖-(Δ (TauCeti.heatKernel (τ - s) : E → ℝ) (x - y)) * w y (t₀ + s) +
          TauCeti.heatKernel (τ - s) (x - y) * deriv (w y) (t₀ + s)‖ ≤ bound y := by
    refine ⟨(Metric.closedBall (0 : E) R₁).indicator (fun _ ↦ B),
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (isCompact_closedBall (0 : E) R₁).measure_lt_top.ne),
      ae_of_all _ fun y s hs ↦ ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : E) R₁
    · rw [Set.indicator_of_mem hy]; exact hB_le s (Metric.ball_subset_closedBall hs) y hy
    · rw [Set.indicator_of_notMem hy]
      have hy_gt : R₁ < ‖y‖ :=
        lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      have hsI := hball_sub (Metric.ball_subset_closedBall hs)
      have ht_Ioo : t₀ + s ∈ Set.Ioo t₀ t₁ := ⟨by linarith [hsI.1], by linarith [hsI.2, hτ1]⟩
      have hev0 : w y =ᶠ[𝓝 (t₀ + s)] 0 := eventually_of_mem (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)
        fun r hr ↦ hw_supp1 r (Set.Ioo_subset_Icc_self hr) y hy_gt.le
      rw [hw_supp1 (t₀ + s) (Set.Ioo_subset_Icc_self ht_Ioo) y hy_gt.le, hev0.deriv_eq]; simp
  have hdiff_G : ∀ᵐ y, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt
      (fun r ↦ TauCeti.heatKernel (τ - r) (x - y) * w y (t₀ + r))
      (-(Δ (TauCeti.heatKernel (τ - s) : E → ℝ) (x - y)) * w y (t₀ + s) +
        TauCeti.heatKernel (τ - s) (x - y) * deriv (w y) (t₀ + s)) s :=
    ae_of_all _ fun y s hs ↦ by
      have hsI := hball_sub (Metric.ball_subset_closedBall hs)
      have hK_d := (TauCeti.hasDerivAt_heatKernel (sub_pos.mpr hsI.2) (x - y)).comp s
        ((hasDerivAt_id s).const_sub τ)
      have hs_ab : t₀ + s ∈ Set.Ioo a b :=
        hIcc_sub ⟨by linarith [hsI.1], by linarith [hsI.2, hτ1]⟩
      have hw_diff := (((hw_tm y (Set.mem_univ _)).differentiableOn one_ne_zero)
        (t₀ + s) hs_ab).differentiableAt (isOpen_Ioo.mem_nhds hs_ab)
      have hw_d := hw_diff.hasDerivAt.comp s ((hasDerivAt_id s).const_add t₀)
      exact (hK_d.mul hw_d).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas hG_s0_int hG'_s0_meas hbound hbound_int hdiff_G).2.congr_of_eventuallyEq
      (eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs ↦ by
        dsimp only
        rw [TauCeti.heatCauchyPotential_eq_convolution _
            (sub_pos.mpr (hball_sub (Metric.ball_subset_closedBall hs)).2),
          heatKernel_convolution_eq_integral_sub])

private lemma integral_eq_heatKernel_conv_sub_laplacian {N : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} {R₁ M_w t : ℝ} (ht : 0 < t)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ y, R₁ ≤ ‖y‖ → φ y = 0) (hM : ∀ y, |φ y| ≤ M_w)
    (hψ : Continuous ψ) (hψ_supp : ∀ y, R₁ ≤ ‖y‖ → ψ y = 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    (∫ y : EuclideanSpace ℝ (Fin N),
        -(Δ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin N) → ℝ) (x - y)) * φ y +
          TauCeti.heatKernel t (x - y) * ψ y) =
      (TauCeti.heatKernel t ⋆ fun y ↦ ψ y - Δ φ y) x := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsupp : ∀ {g : E → ℝ}, (∀ y, R₁ ≤ ‖y‖ → g y = 0) → HasCompactSupport g := fun hg ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R₁) fun y hy ↦ by
      by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right] at hnot
      exact hy (hg y (le_of_not_ge hnot))
  have hsupp_φ := hsupp hφ_supp
  have hK : Continuous fun y : E ↦ TauCeti.heatKernel t (x - y) :=
    (TauCeti.contDiff_heatKernel (E := E) t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)
  have hint1 : Integrable (fun y : E ↦ -(Δ (TauCeti.heatKernel t : E → ℝ) (x - y)) * φ y) :=
    ((continuous_laplacian_heatKernel_sub (τ := t) x).neg.mul hφ.continuous
      ).integrable_of_hasCompactSupport (μ := (volume : Measure E)) hsupp_φ.mul_left
  have hint2 : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * ψ y) :=
    (hK.mul hψ).integrable_of_hasCompactSupport
      (μ := (volume : Measure E)) (hsupp hψ_supp).mul_left
  have hint3 : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * Δ φ y) :=
    (hK.mul hφ.continuous_laplacian).integrable_of_hasCompactSupport
      (μ := (volume : Measure E)) hsupp_φ.laplacian.mul_left
  have hconv1 : (∫ y : E, -(Δ (TauCeti.heatKernel t : E → ℝ) (x - y)) * φ y) =
      -(TauCeti.heatKernel t ⋆ Δ φ) x := by
    rw [show (fun y : E ↦ -(Δ (TauCeti.heatKernel t : E → ℝ) (x - y)) * φ y) =
        fun y ↦ -(Δ (TauCeti.heatKernel t : E → ℝ) (x - y) * φ y) from funext fun y ↦ by ring,
      integral_neg, ← heatKernel_convolution_eq_integral_sub,
      ← TauCeti.laplacian_heatKernel_convolution (M := M_w) ht hφ.continuous.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y) x,
      hsupp_φ.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (TauCeti.integrable_heatKernel ht).locallyIntegrable hφ]
  rw [integral_add hint1 hint2, hconv1, heatKernel_convolution_eq_integral_sub, add_comm,
    ← sub_eq_add_neg, ← integral_sub hint2 hint3]
  simp_rw [← mul_sub]; exact (heatKernel_convolution_eq_integral_sub _ _ x).symm

private lemma hasDerivAt_heatCauchyPotential_comp_shift {N : ℕ}
    {a b t₀ t₁ R₀ R₁ M_w τ s₀ : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (ha : a < t₀) (hb : t₁ < b) (hR₀ : R₀ < R₁)
    (hw : IsClassicalC21On Set.univ (Set.Ioo a b) w)
    (hw_supp : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖y‖ → w y t = 0)
    (hMw : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin N), |w y t| ≤ M_w)
    (hτ1 : τ ≤ t₁ - t₀) (x : EuclideanSpace ℝ (Fin N)) (hs₀ : s₀ ∈ Set.Ioo 0 τ) :
    HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential (fun y ↦ w y (t₀ + s)) (τ - s) x)
      ((TauCeti.heatKernel (τ - s₀) ⋆
        fun y ↦ deriv (w y) (t₀ + s₀) - Δ (fun z ↦ w z (t₀ + s₀)) y) x) s₀ := by
  obtain ⟨-, -, hw_sp, _, _, _, _, hw_cdt⟩ := isClassicalC21On_def.mp hw
  have hw_supp1 : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖y‖ → w y t = 0 :=
    fun t ht' y hy ↦ hw_supp t ht' y (hR₀.le.trans hy)
  have hs₀_Icc : t₀ + s₀ ∈ Set.Icc t₀ t₁ := ⟨by linarith [hs₀.1], by linarith [hs₀.2, hτ1]⟩
  have hs_ab : t₀ + s₀ ∈ Set.Ioo a b := ⟨ha.trans_le hs₀_Icc.1, hs₀_Icc.2.trans_lt hb⟩
  have hψ_supp : ∀ y : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖y‖ → deriv (w y) (t₀ + s₀) = 0 :=
    fun y hy ↦ by
      have hev : w y =ᶠ[𝓝 (t₀ + s₀)] 0 := eventually_of_mem
        (Ioo_mem_nhds (by linarith [hs₀.1]) (by linarith [hs₀.2, hτ1]))
        fun r hr ↦ hw_supp1 r (Set.Ioo_subset_Icc_self hr) y hy
      exact hev.deriv_eq.trans (by simp)
  exact (hasDerivAt_shift_heatKernel_integral ha hb hR₀ hw hw_supp hMw hτ1 x hs₀).congr_deriv
    (integral_eq_heatKernel_conv_sub_laplacian (sub_pos.mpr hs₀.2)
      (contDiffOn_univ.mp (hw_sp _ hs_ab)) (hw_supp1 (t₀ + s₀) hs₀_Icc) (hMw (t₀ + s₀) hs₀_Icc)
      (hw_cdt.comp_continuous (continuous_id.prodMk continuous_const)
        fun y ↦ ⟨Set.mem_univ _, hs_ab⟩)
      hψ_supp x)

private lemma heatDuhamelPotential_eq_projIcc {N : ℕ} {T : ℝ} (hT : 0 < T)
    (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    TauCeti.heatDuhamelPotential f t =
      TauCeti.heatDuhamelPotential (fun r y ↦ f (Set.projIcc 0 T hT.le r : ℝ) y) t := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [TauCeti.heatDuhamelPotential_zero]
  · ext x; rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht0.le]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    rw [show f r = fun y ↦ f (Set.projIcc 0 T hT.le r : ℝ) y from
      funext fun y ↦ by simp only [Set.projIcc_of_mem hT.le hr_mem] ]

/-- Duhamel representation for spatially compactly supported classical `C^{2,1}` functions:
on any `[t₀, t₁] ⊂ (a, b)`, `w x (t₀ + τ)` is the sum of the heat Cauchy potential of
`w(·, t₀)` and the Duhamel potential of `∂_t w - Δ w`, without any Hölder regularity on
`∂_t w - Δ w`. -/
theorem duhamel_representation_of_compactSupport {N : ℕ}
    {a b t₀ t₁ R₀ : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (ha : a < t₀) (ht : t₀ < t₁) (hb : t₁ < b)
    (hw : IsClassicalC21On Set.univ (Set.Ioo a b) w)
    (hw_supp : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖y‖ → w y t = 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ t₁ - t₀) (x : EuclideanSpace ℝ (Fin N)) :
    w x (t₀ + τ) =
      TauCeti.heatCauchyPotential (fun y ↦ w y t₀) τ x +
        TauCeti.heatDuhamelPotential
          (fun r y ↦ deriv (w y) (t₀ + r) - Δ (fun z ↦ w z (t₀ + r)) y) τ x := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨-, -, _, hw_tm, hw_c, _, hw_c2, hw_cdt⟩ := isClassicalC21On_def.mp hw
  have hIcc_sub : Set.Icc t₀ t₁ ⊆ Set.Ioo a b := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hΔ_cont : ContinuousOn (fun z : E × ℝ ↦ Δ (fun y ↦ w y z.2) z.1)
      (Set.univ ×ˢ Set.Icc t₀ t₁) := by
    rw [show (fun z : E × ℝ ↦ Δ (fun y ↦ w y z.2) z.1) = fun z ↦
        TauCeti.traceL (fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) z.1) from
      funext fun z ↦ TauCeti.laplacian_eq_traceL _ _]
    exact (TauCeti.traceL (E := E) (F := ℝ)).continuous.comp_continuousOn
      (hw_c2.mono (Set.prod_mono subset_rfl hIcc_sub))
  let F : E → ℝ → ℝ := fun y t ↦ deriv (w y) t - Δ (fun z ↦ w z t) y
  have hF_cont : ContinuousOn (fun z : E × ℝ ↦ F z.1 z.2) (Set.univ ×ˢ Set.Icc t₀ t₁) :=
    (hw_cdt.mono (Set.prod_mono subset_rfl hIcc_sub)).sub hΔ_cont
  let R₁ : ℝ := max R₀ 1 + 1
  have hR₀_lt1 : R₀ < R₁ := (le_max_left R₀ 1).trans_lt (by linarith)
  have hw_supp1 : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : E, R₁ ≤ ‖y‖ → w y t = 0 := fun t ht' y hy ↦
    hw_supp t ht' y (hR₀_lt1.le.trans hy)
  have hF_supp : ∀ t ∈ Set.Icc t₀ t₁, ∀ y : E, R₁ ≤ ‖y‖ → F y t = 0 := fun t ht' y hy ↦ by
    have hΔ0 := laplacian_eq_zero_of_outside_closedBall (hw_supp t ht') (hR₀_lt1.trans_le hy)
    have hdiff_t := (((hw_tm y (Set.mem_univ _)).differentiableOn one_ne_zero) t
      (hIcc_sub ht')).differentiableAt (isOpen_Ioo.mem_nhds (hIcc_sub ht')) |>.hasDerivAt
    have hzero_t : HasDerivWithinAt (w y) 0 (Set.Icc t₀ t₁) t :=
      (hasDerivWithinAt_const t (Set.Icc t₀ t₁) (0 : ℝ)).congr
        (fun r hr ↦ hw_supp1 r hr y hy) (hw_supp1 t ht' y hy)
    have hdt0 := (hdiff_t.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht t ht')).symm.trans
      (hzero_t.derivWithin (uniqueDiffOn_Icc ht t ht'))
    dsimp only [F]; rw [hdt0, hΔ0, sub_zero]
  obtain ⟨M_w, _, hMw⟩ :=
    exists_bound_on_compact_slab (hw_c.mono (Set.prod_mono subset_rfl hIcc_sub)) hw_supp1
  obtain ⟨M_F, _, hMF⟩ := exists_bound_on_compact_slab hF_cont hF_supp
  let Fc : ℝ → E → ℝ := fun r y ↦ F y (t₀ + (Set.projIcc 0 (t₁ - t₀) (sub_pos.mpr ht).le r : ℝ))
  have hFc_mem : ∀ r : ℝ,
      t₀ + (Set.projIcc 0 (t₁ - t₀) (sub_pos.mpr ht).le r : ℝ) ∈ Set.Icc t₀ t₁ :=
    fun r ↦ ⟨by linarith [(Set.projIcc 0 (t₁ - t₀) (sub_pos.mpr ht).le r).2.1],
      by linarith [(Set.projIcc 0 (t₁ - t₀) (sub_pos.mpr ht).le r).2.2]⟩
  have hFc_cont : Continuous (Function.uncurry Fc) := continuousOn_univ.mp <| hF_cont.comp
    (continuous_snd.prodMk (continuous_const.add (continuous_subtype_val.comp
      ((continuous_projIcc (h := (sub_pos.mpr ht).le)).comp continuous_fst)))).continuousOn
    fun z _ ↦ ⟨Set.mem_univ _, hFc_mem z.1⟩
  have hDuhamel_eq : TauCeti.heatDuhamelPotential (fun r y ↦ F y (t₀ + r)) τ x =
      TauCeti.heatDuhamelPotential Fc τ x :=
    congr_fun (heatDuhamelPotential_eq_projIcc (sub_pos.mpr ht) (fun r y ↦ F y (t₀ + r))
      ⟨hτ0.le, hτ1⟩) x
  have hint_Fc := TauCeti.intervalIntegrable_heatKernel_convolution (M := M_F)
    hFc_cont.stronglyMeasurable (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using hMF _ (hFc_mem s) y) hτ0 x
  let ψ : ℝ → ℝ := fun s ↦ TauCeti.heatCauchyPotential (fun y ↦ w y (t₀ + s)) (τ - s) x
  have hderiv_ψ : ∀ s₀ ∈ Set.Ioo 0 τ,
      HasDerivAt ψ ((TauCeti.heatKernel (τ - s₀) ⋆ Fc s₀) x) s₀ := fun s₀ hs₀ ↦ by
    have hs₀_mem : s₀ ∈ Set.Icc 0 (t₁ - t₀) := ⟨hs₀.1.le, hs₀.2.le.trans hτ1⟩
    rw [show Fc s₀ = fun y : E ↦ deriv (w y) (t₀ + s₀) - Δ (fun z ↦ w z (t₀ + s₀)) y from
      funext fun y ↦ by simp only [Fc, Set.projIcc_of_mem (sub_pos.mpr ht).le hs₀_mem, F] ]
    exact hasDerivAt_heatCauchyPotential_comp_shift ha hb hR₀_lt1 hw hw_supp hMw hτ1 x hs₀
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 τ) := by
    let pI : ℝ → ℝ := fun s ↦ t₀ + (Set.projIcc 0 (t₁ - t₀) (sub_pos.mpr ht).le s : ℝ)
    have hpI_cont : Continuous pI := continuous_const.add
      (continuous_subtype_val.comp (continuous_projIcc (h := (sub_pos.mpr ht).le)))
    have hpI_mem : ∀ s, pI s ∈ Set.Icc t₀ t₁ := fun s ↦ hFc_mem s
    have h_joint : Continuous (fun z : ℝ × E ↦ (x - √(τ - z.1) • z.2, pI z.1)) :=
      (continuous_const.sub ((Real.continuous_sqrt.comp
        (continuous_const.sub continuous_fst)).smul continuous_snd)).prodMk
        (hpI_cont.comp continuous_fst)
    have hw_comp := continuousOn_univ.mp <| hw_c.comp h_joint.continuousOn
      fun z _ ↦ ⟨Set.mem_univ _, hIcc_sub (hpI_mem z.1)⟩
    let Fψ : ℝ × E → ℝ := fun z ↦ TauCeti.heatKernel 1 z.2 * w (x - √(τ - z.1) • z.2) (pI z.1)
    have hFψ_cont : Continuous Fψ :=
      ((TauCeti.contDiff_heatKernel 1 (k := 0)).continuous.comp continuous_snd).mul hw_comp
    refine (continuous_of_dominated (bound := fun y ↦ TauCeti.heatKernel 1 y * M_w)
      (fun s ↦ (hFψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun s ↦ ae_of_all _ fun y ↦ by
        change |Fψ (s, y)| ≤ TauCeti.heatKernel 1 y * M_w
        dsimp only [Fψ]; rw [abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
        exact mul_le_mul_of_nonneg_left (hMw _ (hpI_mem s) _)
          (TauCeti.heatKernel_pos one_pos y).le)
      ((TauCeti.integrable_heatKernel one_pos).mul_const M_w)
      (ae_of_all _ fun y ↦ hFψ_cont.comp (continuous_id.prodMk continuous_const)))
      |>.continuousOn.congr fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 (t₁ - t₀) := ⟨hs.1, hs.2.trans hτ1⟩
        change ψ s = ∫ y : EuclideanSpace ℝ (Fin N), Fψ (s, y)
        simp only [ψ, Fψ, pI, TauCeti.heatCauchyPotential_def, smul_eq_mul,
          Set.projIcc_of_mem (sub_pos.mpr ht).le hs_mem]
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ0.le hψ_cont
    hderiv_ψ hint_Fc
  simp only [ψ, add_zero, sub_self, TauCeti.heatCauchyPotential_zero, sub_zero] at hint_eq
  rw [hDuhamel_eq, TauCeti.heatDuhamelPotential_def, hint_eq]; ring

end DuhamelRepresentation

section UniformEstimatesAndCutoff

private lemma continuous_integral_iteratedFDeriv_heatKernel_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : E → ℝ} {M : ℝ}
    (hg : Continuous g) (hM : ∀ y : E, |g y| ≤ M) (m : ℕ) :
    Continuous fun p : ℝ × E ↦
      ∫ y : E, (iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : E → ℝ) y).smulRight
        (g (p.2 - √p.1 • y)) := by
  have hK := (TauCeti.contDiff_heatKernel (k := ⊤) 1 (E := E)).continuous_iteratedFDeriv
    (m := m) le_top
  exact continuous_of_dominated
    (bound := fun y ↦ ‖iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : E → ℝ) y‖ * M)
    (fun p ↦ ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) ℝ).continuous₂.comp
      (hK.prodMk (hg.comp (continuous_const.sub
        (continuous_const.smul continuous_id))))).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun y ↦ by
      rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    ((TauCeti.integrable_iteratedFDeriv_heatKernel one_pos m).norm.mul_const M)
    (ae_of_all _ fun y ↦ (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) ℝ
      (iteratedFDeriv ℝ m (TauCeti.heatKernel 1 : E → ℝ) y)).continuous.comp
        (hg.comp (continuous_snd.sub ((Real.continuous_sqrt.comp continuous_fst).smul
          continuous_const))))

private def curryFin2CLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [×2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ E ℝ : (E [×1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ :
      (E [×2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [×1]→L[ℝ] ℝ))

private lemma curryFin2CLM_iteratedFDeriv_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) :
    curryFin2CLM E (iteratedFDeriv ℝ 2 f x) = fderiv ℝ (fderiv ℝ f) x := by
  ext u v
  simp [curryFin2CLM, continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryLeftEquiv_apply, iteratedFDeriv_two_apply]

/-- For any bounded continuous initial datum `g : E → ℝ`, its Cauchy heat potential
`(x, t) ↦ TauCeti.heatCauchyPotential g t x` belongs to `IsClassicalC21On Set.univ (Set.Ioi 0)`
and solves the homogeneous heat equation `∂_t u = Δ u` on `Set.univ × (0, ∞)`. -/
theorem heatCauchyPotential_isClassicalC21On {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hg : Continuous g) (hM : ∀ y, |g y| ≤ M) :
    IsClassicalC21On Set.univ (Set.Ioi 0)
        (fun x t ↦ TauCeti.heatCauchyPotential g t x) ∧
      ∀ x t, 0 < t →
        deriv (fun s ↦ TauCeti.heatCauchyPotential g s x) t =
          Δ (fun y ↦ TauCeti.heatCauchyPotential g t y) x := by
  let E := EuclideanSpace ℝ (Fin N)
  have hM' : ∀ y : E, ‖g y‖ ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have hdt : ∀ (x : E) (t : ℝ), 0 < t →
      HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential g s x)
        (Δ (TauCeti.heatCauchyPotential g t) x) t := fun x t ht ↦
    TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      (ae_of_all _ hM') ht x
  have hcont_m : ∀ m : ℕ, ContinuousOn (fun z : E × ℝ ↦
      iteratedFDeriv ℝ m (fun y ↦ TauCeti.heatCauchyPotential g z.2 y) z.1)
      (Set.univ ×ˢ Set.Ioi 0) := fun m ↦ by
    have hint := continuous_integral_iteratedFDeriv_heatKernel_smul hg hM m
    have hrt : ContinuousOn (fun z : E × ℝ ↦ (√z.2)⁻¹ ^ m) (Set.univ ×ˢ Set.Ioi 0) := by
      refine ContinuousOn.pow ?_ m
      exact (Real.continuous_sqrt.comp continuous_snd).continuousOn.inv₀ fun z hz ↦
        (Real.sqrt_pos.mpr hz.2).ne'
    refine (hrt.smul (hint.comp (continuous_snd.prodMk continuous_fst)).continuousOn).congr
      fun z hz ↦ ?_
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hz.2,
      TauCeti.iteratedFDeriv_heatKernel_convolution_eq_smul_integral hz.2
        hg.aestronglyMeasurable (ae_of_all _ hM') m z.1]
    rfl
  have hgrad_cont : ContinuousOn (fun z : E × ℝ ↦
      gradient (fun y ↦ TauCeti.heatCauchyPotential g z.2 y) z.1) (Set.univ ×ˢ Set.Ioi 0) := by
    rw [show (fun z : E × ℝ ↦ gradient (fun y ↦ TauCeti.heatCauchyPotential g z.2 y) z.1) =
        fun z ↦ (InnerProductSpace.toDual ℝ E).symm (continuousMultilinearCurryFin1 ℝ E ℝ
          (iteratedFDeriv ℝ 1 (fun y ↦ TauCeti.heatCauchyPotential g z.2 y) z.1)) from by
      funext z; rw [gradient]; congr 1; ext v
      rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]; simp; rfl]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (continuousMultilinearCurryFin1 ℝ E ℝ).continuous).comp_continuousOn (hcont_m 1)
  have hf2_cont : ContinuousOn (fun z : E × ℝ ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ TauCeti.heatCauchyPotential g z.2 w) y) z.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
    rw [show (fun z : E × ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ
          (fun w ↦ TauCeti.heatCauchyPotential g z.2 w) y) z.1) = fun z ↦ curryFin2CLM E
          (iteratedFDeriv ℝ 2 (fun w ↦ TauCeti.heatCauchyPotential g z.2 w) z.1) from by
      ext z u v; exact (curryFin2CLM_iteratedFDeriv_two _ z.1).symm ▸ rfl]
    exact (curryFin2CLM E).continuous.comp_continuousOn (hcont_m 2)
  have hΔ_cont : ContinuousOn (fun z : E × ℝ ↦
      Δ (fun y ↦ TauCeti.heatCauchyPotential g z.2 y) z.1) (Set.univ ×ˢ Set.Ioi 0) := by
    rw [show (fun z : E × ℝ ↦ Δ (fun y ↦ TauCeti.heatCauchyPotential g z.2 y) z.1) = fun z ↦
        TauCeti.traceL (fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ TauCeti.heatCauchyPotential g z.2 w) y)
          z.1) from by ext z; exact TauCeti.laplacian_eq_traceL _ _]
    exact (TauCeti.traceL (E := E) (F := ℝ)).continuous.comp_continuousOn hf2_cont
  refine ⟨isClassicalC21On_def.mpr ⟨isOpen_univ, isOpen_Ioi,
    fun t ht ↦ by
      rw [TauCeti.heatCauchyPotential_eq_convolution_fun g ht]
      exact ((TauCeti.contDiff_heatKernel_convolution ht
        (ae_of_all _ hM')).of_le (by norm_num)).contDiffOn,
    fun x _ ↦ by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num,
        contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
      exact fun t ht ↦ ⟨Set.Ioi 0, (Set.insert_eq_of_mem ht).symm ▸ self_mem_nhdsWithin,
        fun h ↦ absurd h (by simp),
        fun s ↦ (Δ (TauCeti.heatCauchyPotential g s) x) • ContinuousLinearMap.id ℝ ℝ,
        fun s hs ↦ ((hdt x s hs).hasFDerivAt.hasFDerivWithinAt).congr_fderiv
          (by ext; simp [mul_comm]),
        contDiffOn_zero.mpr ((hΔ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨Set.mem_univ _, hs⟩).smul continuousOn_const)⟩,
    (TauCeti.continuous_heatCauchyPotential hg hM').comp
      (continuous_snd.prodMk continuous_fst) |>.continuousOn,
    hgrad_cont, hf2_cont, hΔ_cont.congr fun z hz ↦ (hdt z.1 z.2 hz.2).deriv⟩,
    fun x t ht ↦ (hdt x t ht).deriv⟩

private lemma norm_fderiv_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (f := fderiv ℝ f), norm_iteratedFDeriv_fderiv]

private lemma rpow_half_of_le_mul_and_bdd {a L K d : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hd : 0 ≤ d) (ha1 : a ≤ L * d) (ha2 : a ≤ K) :
    a ≤ (L + K) * d ^ ((1 : ℝ) / 2) := by
  by_cases hd1 : d ≤ 1
  · have hpow : d ≤ d ^ ((1 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hd hd1 (by positivity)
        (by norm_num : (1 : ℝ) / 2 ≤ 1)
    exact ha1.trans ((mul_le_mul_of_nonneg_left hpow hL).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (Real.rpow_nonneg hd _)))
  · have hpow : 1 ≤ d ^ ((1 : ℝ) / 2) := Real.one_le_rpow (lt_of_not_ge hd1).le (by positivity)
    exact (ha2.trans_eq (mul_one K).symm).trans ((mul_le_mul_of_nonneg_left hpow hK).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (Real.rpow_nonneg hd _)))

private lemma mul_rpow_quarter_of_le {h T : ℝ} (hh : 0 ≤ h) (hhT : h ≤ T) :
    h ≤ T ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) ∧
      √h ≤ T ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) := by
  rcases hh.eq_or_lt with rfl | hhp
  · simp [Real.zero_rpow]
  · have h1 : h = h ^ ((3 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hhp]; norm_num
    have h2 : √h = h ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hhp]; norm_num
    exact ⟨h1.le.trans (by gcongr), h2.le.trans (by gcongr)⟩

private lemma min_rpow_half_quarter_le {C₁ C₂ τ d : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hτ : 0 < τ) (hd : 0 ≤ d) :
    min (2 * C₁ * τ ^ (-(1 : ℝ) / 2)) (C₂ * τ ^ (-1 : ℝ) * d) ≤
      (2 * C₁ + C₂) * d ^ ((1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 4) := by
  have hsq : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hτ_12 : τ ^ (-(1 : ℝ) / 2) = (√τ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]; norm_num
  have hτ_14 : (√τ) ^ (-(1 / 2 : ℝ)) = τ ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; norm_num
  have hτ_34 : τ ^ (-(1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 4) = τ ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_add hτ]; norm_num
  have hsplit : (d / √τ) ^ ((1 : ℝ) / 2) = d ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 4) := by
    rw [Real.div_rpow hd hsq.le, div_eq_mul_inv, ← Real.rpow_neg hsq.le, hτ_14]
  have hnn : 0 ≤ d ^ ((1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 4) := by positivity
  by_cases hcmp : d ≤ √τ
  · have hpow : d / √τ ≤ (d / √τ) ^ ((1 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hd hsq.le)
        ((div_le_one hsq).mpr hcmp) (by positivity) (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have hrew : C₂ * τ ^ (-1 : ℝ) * d = C₂ * τ ^ (-(1 : ℝ) / 2) * (d / √τ) := by
      rw [Real.rpow_neg_one, hτ_12, div_eq_mul_inv]
      field_simp [hτ.ne', hsq.ne']; rw [Real.sq_sqrt hτ.le]; ring
    have hB : C₂ * τ ^ (-1 : ℝ) * d ≤ C₂ * d ^ ((1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 4) := calc
      C₂ * τ ^ (-1 : ℝ) * d = C₂ * τ ^ (-(1 : ℝ) / 2) * (d / √τ) := hrew
      _ ≤ C₂ * τ ^ (-(1 : ℝ) / 2) * (d ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 4)) := by
          gcongr; exact hpow.trans_eq hsplit
      _ = C₂ * d ^ ((1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 4) := by rw [← hτ_34]; ring
    exact (min_le_right _ _).trans (by nlinarith)
  · have hpow : 1 ≤ (d / √τ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow ((one_le_div hsq).mpr (lt_of_not_ge hcmp).le) (by positivity)
    have hA : 2 * C₁ * τ ^ (-(1 : ℝ) / 2) ≤ 2 * C₁ * d ^ ((1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 4) := calc
      2 * C₁ * τ ^ (-(1 : ℝ) / 2) = 2 * C₁ * τ ^ (-(1 : ℝ) / 2) * 1 := by ring
      _ ≤ 2 * C₁ * τ ^ (-(1 : ℝ) / 2) * (d ^ ((1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 4)) := by
          gcongr; exact hpow.trans_eq hsplit
      _ = 2 * C₁ * d ^ ((1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 4) := by rw [← hτ_34]; ring
    exact (min_le_left _ _).trans (by nlinarith)

private lemma joint_holder_of_space_time_bounds {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {δ T B₀ B₁ B_t C M : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hspC : B₁ + 2 * B₀ ≤ C * M) (htmC : B_t ≤ C * M)
    {u : ℝ → E → F} (hu_diff : ∀ t ∈ Set.Icc δ T, Differentiable ℝ (u t))
    (hu_bdd : ∀ t ∈ Set.Icc δ T, ∀ x, ‖u t x‖ ≤ B₀)
    (hu_d1 : ∀ t ∈ Set.Icc δ T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ B₁)
    (hu_time : ∀ t ∈ Set.Icc δ T, ∀ s ∈ Set.Icc δ T, s ≤ t → ∀ x,
      ‖u t x - u s x‖ ≤ B_t * (t - s) ^ ((1 : ℝ) / 4)) :
    ∀ t ∈ Set.Icc δ T, ∀ s ∈ Set.Icc δ T, ∀ x y,
      ‖u t x - u s y‖ ≤ C * M * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) := by
  intro t ht s hs x y
  have hsp : ‖u t x - u t y‖ ≤ C * M * ‖x - y‖ ^ ((1 : ℝ) / 2) :=
    (rpow_half_of_le_mul_and_bdd hB₁ (by positivity) (norm_nonneg _)
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hu_diff t ht z)
        (fun z _ ↦ hu_d1 t ht z) (Set.mem_univ y) (Set.mem_univ x))
      ((norm_sub_le _ _).trans (by linarith [hu_bdd t ht x, hu_bdd t ht y]))).trans
      (mul_le_mul_of_nonneg_right hspC (Real.rpow_nonneg (norm_nonneg _) _))
  have htm0 : ‖u t y - u s y‖ ≤ B_t * |t - s| ^ ((1 : ℝ) / 4) := by
    rcases le_total s t with hst | hts
    · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hu_time t ht s hs hst y
    · rw [norm_sub_rev, abs_sub_comm]
      simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using hu_time s hs t ht hts y
  calc ‖u t x - u s y‖ ≤ ‖u t x - u t y‖ + ‖u t y - u s y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * M * ‖x - y‖ ^ ((1 : ℝ) / 2) + C * M * |t - s| ^ ((1 : ℝ) / 4) := add_le_add hsp
        (htm0.trans (mul_le_mul_of_nonneg_right htmC (Real.rpow_nonneg (abs_nonneg _) _)))
    _ = C * M * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) := by ring

/-- Uniform spatial and temporal `C^{1/2, 1/4}` bounds for the heat Cauchy potential and its
spatial gradient on `[δ, T] × E`, depending only on `N, δ, T`, and `sup |g|`. -/
theorem exists_cauchy_holder_bounds {N : ℕ} {δ T : ℝ} (hδ : 0 < δ) (_hδT : δ ≤ T) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ} {M₀ : ℝ},
      Continuous g → 0 ≤ M₀ → (∀ y, |g y| ≤ M₀) →
      let u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ TauCeti.heatCauchyPotential g t x
      (∀ t ∈ Set.Icc δ T, ∀ x, |u t x| ≤ M₀) ∧
        (∀ t ∈ Set.Icc δ T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C * M₀) ∧
        (∀ t ∈ Set.Icc δ T, ∀ s ∈ Set.Icc δ T, ∀ x y,
          |u t x - u s y| ≤ C * M₀ * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4))) ∧
        (∀ t ∈ Set.Icc δ T, ∀ s ∈ Set.Icc δ T, ∀ x y,
          ‖fderiv ℝ (u t) x - fderiv ℝ (u s) y‖ ≤
            C * M₀ * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4))) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨K₁, hK₁⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  obtain ⟨K₂, hK₂⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  let C₁ := max K₁ 0 * δ ^ (-(1 : ℝ) / 2)
  let C₂ := max K₂ 0 * δ ^ (-1 : ℝ)
  let L_t := (N : ℝ) * C₂
  let C_t := 2 * (L_t + C₂)
  let C := 1 + (C₁ + 2) + L_t * T ^ ((3 : ℝ) / 4) + (C₂ + 2 * C₁) + C_t * T ^ ((1 : ℝ) / 4)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hT_nn : 0 ≤ T := hδ.le.trans _hδT
  refine ⟨C, by positivity, fun {g M₀} _hg hM₀_nn hM₀ ↦ ?_⟩; intro u
  have hM₀' : ∀ y : E, ‖g y‖ ≤ M₀ := fun y ↦ by simpa [Real.norm_eq_abs] using hM₀ y
  have hu_bdd : ∀ t x, |u t x| ≤ M₀ := fun t x ↦ by
    simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hM₀' t x
  have hu_cd : ∀ t, 0 < t → ContDiff ℝ 2 (u t) := fun t ht ↦ by
    dsimp only [u]; rw [TauCeti.heatCauchyPotential_eq_convolution_fun g ht]
    exact (TauCeti.contDiff_heatKernel_convolution ht
      (ae_of_all _ hM₀')).of_le (by norm_num)
  have hu_d1 : ∀ t ∈ Set.Icc δ T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C₁ * M₀ := fun t ht x ↦ by
    have ht0 := hδ.trans_le ht.1
    dsimp only [u]
    rw [← norm_iteratedFDeriv_one, TauCeti.heatCauchyPotential_eq_convolution_fun g ht0]
    refine (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht0
      (ae_of_all _ hM₀') 1 x).trans (mul_le_mul_of_nonneg_right ((hK₁ t ht0).trans ?_) hM₀_nn)
    rw [show (-((1 : ℕ) : ℝ) / 2) = -(1 : ℝ) / 2 by norm_num]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hδ ht.1 (by norm_num))
      (Real.rpow_nonneg ht0.le _) (le_max_right _ _)
  have hu_d2 : ∀ t ∈ Set.Icc δ T, ∀ x, ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤ C₂ * M₀ := fun t ht x ↦ by
    have ht0 := hδ.trans_le ht.1
    dsimp only [u]; rw [norm_fderiv_fderiv_eq, TauCeti.heatCauchyPotential_eq_convolution_fun g ht0]
    refine (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le ht0
      (ae_of_all _ hM₀') 2 x).trans (mul_le_mul_of_nonneg_right ((hK₂ t ht0).trans ?_) hM₀_nn)
    rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hδ ht.1 (by norm_num))
      (Real.rpow_nonneg ht0.le _) (le_max_right _ _)
  have hu_time_lip : ∀ t ∈ Set.Icc δ T, ∀ s ∈ Set.Icc δ T, ∀ x,
      |u t x - u s x| ≤ L_t * M₀ * |t - s| := fun t ht s hs x ↦ by
    have hd : ∀ r ∈ Set.Icc δ T, DifferentiableAt ℝ (fun τ ↦ u τ x) r ∧
        ‖deriv (fun τ ↦ u τ x) r‖ ≤ L_t * M₀ := fun r hr ↦ by
      have h1 := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hM₀') (hδ.trans_le hr.1) x
      have hΔ := TauCeti.norm_laplacian_le (TauCeti.heatCauchyPotential g r) x
      rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at hΔ
      exact ⟨h1.differentiableAt, h1.deriv ▸ Real.norm_eq_abs _ ▸ hΔ.trans
        ((mul_le_mul_of_nonneg_left (hu_d2 r hr x) (Nat.cast_nonneg _)).trans_eq
          (by dsimp [L_t]; ring))⟩
    simpa [Real.norm_eq_abs, mul_assoc] using (convex_Icc δ T).norm_image_sub_le_of_norm_deriv_le
      (fun r hr ↦ (hd r hr).1) (fun r hr ↦ (hd r hr).2) hs ht
  have hu_grad_time : ∀ t ∈ Set.Icc δ T, ∀ s ∈ Set.Icc δ T, ∀ x,
      ‖fderiv ℝ (u t) x - fderiv ℝ (u s) x‖ ≤ C_t * M₀ * √|t - s| := fun t ht s hs x ↦ by
    rcases eq_or_ne t s with rfl | hne; · simp
    have hε : 0 < √|t - s| := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hne))
    have ht0 := hδ.trans_le ht.1; have hs0 := hδ.trans_le hs.1
    have hfdiff : ∀ {r} (hr : 0 < r) (z : E), DifferentiableAt ℝ (fderiv ℝ (u r)) z := fun hr z ↦
      ((hu_cd _ hr).fderiv_right (m := 1) (by decide)).differentiable one_ne_zero z
    have hsub_fderiv : ∀ z : E,
        fderiv ℝ (fun y ↦ u t y - u s y) z = fderiv ℝ (u t) z - fderiv ℝ (u s) z := fun z ↦
      (((hu_cd t ht0).differentiable (by norm_num) z).hasFDerivAt.fun_sub
        ((hu_cd s hs0).differentiable (by norm_num) z).hasFDerivAt).fderiv
    have hb2 : ∀ y : E, ‖iteratedFDeriv ℝ (0 + 2) (u t - u s) y‖ ≤ 2 * (C₂ * M₀) := fun y ↦ by
      have h_sub_fd : fderiv ℝ (u t - u s) = fun z ↦ fderiv ℝ (u t) z - fderiv ℝ (u s) z :=
        funext fun z ↦ fderiv_sub (((hu_cd t ht0).differentiable (by norm_num)) z)
          (((hu_cd s hs0).differentiable (by norm_num)) z)
      have h2_eq : fderiv ℝ (fderiv ℝ (u t - u s)) y =
          fderiv ℝ (fderiv ℝ (u t)) y - fderiv ℝ (fderiv ℝ (u s)) y := by
        rw [h_sub_fd]
        exact ((hfdiff ht0 y).hasFDerivAt.fun_sub (hfdiff hs0 y).hasFDerivAt).fderiv
      rw [zero_add, ← norm_fderiv_fderiv_eq, h2_eq]
      exact (norm_sub_le _ _).trans (by linarith [hu_d2 t ht y, hu_d2 s hs y])
    have hi := ((hu_cd t ht0).sub (hu_cd s hs0)
      ).norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_le
        (fun y ↦ by rw [norm_iteratedFDeriv_zero]; exact hu_time_lip t ht s hs y) hb2 hε x
    rw [show (fun x ↦ u t x - u s x) = u t - u s from rfl, zero_add, norm_iteratedFDeriv_one,
      fderiv_sub (((hu_cd t ht0).differentiable (by norm_num)) x)
        (((hu_cd s hs0).differentiable (by norm_num)) x)] at hi
    exact hi.trans_eq (by
      have hsq : |t - s| / √|t - s| = √|t - s| :=
        (div_eq_iff hε.ne').mpr (Real.mul_self_sqrt (abs_nonneg _)).symm
      calc 2 * (L_t * M₀ * |t - s|) / √|t - s| + 2 * (C₂ * M₀) * √|t - s|
          = 2 * L_t * M₀ * (|t - s| / √|t - s|) + 2 * C₂ * M₀ * √|t - s| := by ring
        _ = C_t * M₀ * √|t - s| := by rw [hsq]; dsimp [C_t]; ring)
  have hC_nn : C₁ ≤ C ∧ C₁ + 2 ≤ C ∧ L_t * T ^ ((3 : ℝ) / 4) ≤ C ∧
      C₂ + 2 * C₁ ≤ C ∧ C_t * T ^ ((1 : ℝ) / 4) ≤ C := by
    have : 0 ≤ L_t * T ^ ((3 : ℝ) / 4) := by positivity
    have : 0 ≤ C_t * T ^ ((1 : ℝ) / 4) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [C] <;> linarith
  refine ⟨fun t _ x ↦ hu_bdd t x,
    fun t ht x ↦ (hu_d1 t ht x).trans (mul_le_mul_of_nonneg_right hC_nn.1 hM₀_nn), ?_, ?_⟩
  · exact joint_holder_of_space_time_bounds hM₀_nn (mul_nonneg hC₁_nn hM₀_nn)
      (by nlinarith [hC_nn.2.1]) (mul_le_mul_of_nonneg_right hC_nn.2.2.1 hM₀_nn)
      (fun r hr ↦ (hu_cd r (hδ.trans_le hr.1)).differentiable (by norm_num))
      (fun r _ z ↦ by simpa [Real.norm_eq_abs] using hu_bdd r z) hu_d1
      (fun r hr τ hτ hτr z ↦ (hu_time_lip r hr τ hτ z).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hτr)]
        have hp1 := (mul_rpow_quarter_of_le (T := T) (sub_nonneg.mpr hτr)
          (by linarith [hr.2, hτ.1, hδ])).1
        exact (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans_eq (by ring)))
  · exact joint_holder_of_space_time_bounds (mul_nonneg hC₁_nn hM₀_nn)
      (mul_nonneg hC₂_nn hM₀_nn) (by nlinarith [hC_nn.2.2.2.1])
      (mul_le_mul_of_nonneg_right hC_nn.2.2.2.2 hM₀_nn)
      (fun r hr ↦ ((hu_cd r (hδ.trans_le hr.1)).fderiv_right (m := 1) (by decide)).differentiable
        one_ne_zero)
      hu_d1 hu_d2
      (fun r hr τ hτ hτr z ↦ (hu_grad_time r hr τ hτ z).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hτr)]
        have hp2 := (mul_rpow_quarter_of_le (T := T) (sub_nonneg.mpr hτr)
          (by linarith [hr.2, hτ.1, hδ])).2
        exact (mul_le_mul_of_nonneg_left hp2 (by positivity)).trans_eq (by ring)))

private lemma norm_iteratedFDeriv_heatKernel_conv_sub_le {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {M₁ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : Continuous g) (hM : ∀ y, |g y| ≤ M₁) (m : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ‖iteratedFDeriv ℝ m (TauCeti.heatKernel b ⋆ g) x -
        iteratedFDeriv ℝ m (TauCeti.heatKernel a ⋆ g) x‖ ≤
      (∫ z : EuclideanSpace ℝ (Fin N),
        ‖iteratedFDeriv ℝ m (TauCeti.heatKernel b) z -
          iteratedFDeriv ℝ m (TauCeti.heatKernel a) z‖) * M₁ := by
  let E := EuclideanSpace ℝ (Fin N)
  have hM' : ∀ᵐ y : E, ‖g y‖ ≤ M₁ := ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  rw [TauCeti.iteratedFDeriv_heatKernel_convolution hb hg.aestronglyMeasurable hM' m x,
    TauCeti.iteratedFDeriv_heatKernel_convolution ha hg.aestronglyMeasurable hM' m x]
  have hint_m : ∀ {τ : ℝ}, 0 < τ → Integrable (fun z : E ↦
      (iteratedFDeriv ℝ m (TauCeti.heatKernel τ) z).smulRight (g (x - z))) := fun {τ} hτ ↦
    ((TauCeti.integrable_iteratedFDeriv_heatKernel hτ m).norm.mul_const M₁).mono'
      ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) ℝ).continuous₂.comp
        (((TauCeti.contDiff_heatKernel (k := ⊤) τ (E := E)).continuous_iteratedFDeriv le_top).prodMk
          (hg.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have hsub : (fun z : E ↦ (iteratedFDeriv ℝ m (TauCeti.heatKernel b) z).smulRight (g (x - z)) -
        (iteratedFDeriv ℝ m (TauCeti.heatKernel a) z).smulRight (g (x - z))) = fun z ↦
      (iteratedFDeriv ℝ m (TauCeti.heatKernel b) z -
        iteratedFDeriv ℝ m (TauCeti.heatKernel a) z).smulRight (g (x - z)) := by
    ext z v; simp [sub_mul]
  rw [← integral_sub (hint_m hb) (hint_m ha), hsub, ← integral_mul_const]
  have hKb := (TauCeti.contDiff_heatKernel (k := ⊤) b (E := E)).continuous_iteratedFDeriv
    (m := m) le_top
  have hKa := (TauCeti.contDiff_heatKernel (k := ⊤) a (E := E)).continuous_iteratedFDeriv
    (m := m) le_top
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (((hint_m hb).sub (hint_m ha)).norm.congr (ae_of_all _ fun z ↦ by
      dsimp only; congr 1; exact congr_fun hsub z))
    ((((TauCeti.integrable_iteratedFDeriv_heatKernel hb m).norm.add
      (TauCeti.integrable_iteratedFDeriv_heatKernel ha m).norm).mono'
      (hKb.sub hKa).norm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _))
      |>.mul_const M₁)
    fun z ↦ by
      rw [ContinuousMultilinearMap.norm_smulRight, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

private lemma diff_mul_rpow_le_rpow_mul_sub {h a b α β : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hba : b ≤ a) (hha : h ≤ a)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) :
    h * a ^ (-1 - β) ≤ h ^ α * b ^ (-(α + β)) := by
  have ha : 0 < a := hb.trans_le hba
  have hpow : h / a ≤ (h / a) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg hh ha.le) ((div_le_one ha).mpr hha) hα0 hα1
  calc h * a ^ (-1 - β) = (h / a) * a ^ (-β) := by
        rw [show (-1 - β : ℝ) = (-1 : ℝ) + -β by ring, Real.rpow_add ha, Real.rpow_neg_one]; ring
    _ ≤ (h ^ α * a ^ (-α)) * a ^ (-β) := mul_le_mul_of_nonneg_right
        (hpow.trans_eq (by rw [Real.div_rpow hh ha.le, div_eq_mul_inv, Real.rpow_neg ha.le]))
        (Real.rpow_nonneg ha.le _)
    _ = h ^ α * a ^ (-(α + β)) := by rw [mul_assoc, ← Real.rpow_add ha]; ring_nf
    _ ≤ h ^ α * b ^ (-(α + β)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hb hba (by linarith)) (Real.rpow_nonneg hh _)

private lemma norm_iteratedFDeriv_one_sub_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : E → ℝ) (x y : E) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g y‖ = ‖fderiv ℝ f x - fderiv ℝ g y‖ := by
  have h := (continuousMultilinearCurryFin1 ℝ E ℝ).norm_map
    (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g y)
  have hf : ∀ (φ : E → ℝ) (z : E),
      continuousMultilinearCurryFin1 ℝ E ℝ (iteratedFDeriv ℝ 1 φ z) = fderiv ℝ φ z :=
    fun φ z ↦ by ext v; simp
  rw [map_sub, hf f x, hf g y] at h; exact h.symm

private lemma norm_integral_Iab_le_mul_sub_rpow_left {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b K u : ℝ} (hu : -1 < u) (hab : a ≤ b)
    (hf : ∀ r ∈ Set.Ioo a b, ‖f r‖ ≤ K * (b - r) ^ u) :
    ‖∫ r in a..b, f r‖ ≤ K * ((b - a) ^ (u + 1) / (u + 1)) := by
  refine TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left (E := F) hu hab ?_
  rw [← MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ hf

private lemma duhamel_iteratedFDeriv_sub_time_le {N : ℕ}
    {fc : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {M₁ C_m K_m T s t α β : ℝ} (m : ℕ)
    (hm : m ≤ 1) (hfc_smeas : StronglyMeasurable (Function.uncurry fc))
    (hfc_slice : ∀ r, Continuous (fc r)) (hfc_bdd : ∀ r y, |fc r y| ≤ M₁)
    (hM₁_nn : 0 ≤ M₁) (hC_nn : 0 ≤ C_m) (hK_nn : 0 ≤ K_m)
    (hs0 : 0 < s) (hst : s ≤ t) (h2s : t ≤ 2 * s) (htT : t ≤ T)
    (hα14 : (1 : ℝ) / 4 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hαβ : α + β < 1)
    (hK_diff : ∀ τ₁ τ₂, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ 2 * τ₁ →
      ∫ z : EuclideanSpace ℝ (Fin N),
        ‖iteratedFDeriv ℝ m (TauCeti.heatKernel τ₂) z -
          iteratedFDeriv ℝ m (TauCeti.heatKernel τ₁) z‖ ≤ C_m * (τ₂ - τ₁) * τ₁ ^ (-1 - β))
    (hK_pt : ∀ {τ : ℝ} (x : EuclideanSpace ℝ (Fin N)), 0 < τ → ∀ r,
      ‖iteratedFDeriv ℝ m (TauCeti.heatKernel τ ⋆ fc r) x‖ ≤ K_m * M₁ * τ ^ (-β))
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖iteratedFDeriv ℝ m (TauCeti.heatDuhamelPotential fc t) x -
        iteratedFDeriv ℝ m (TauCeti.heatDuhamelPotential fc s) x‖ ≤
      (C_m / (1 - α - β) + 3 * K_m / (1 - β)) * T ^ ((3 : ℝ) / 4 - β) * M₁ *
        (t - s) ^ ((1 : ℝ) / 4) := by
  have h1αβ : 0 < 1 - α - β := by linarith
  have h1β_pos : 0 < 1 - β := by linarith
  have h34β : 0 ≤ (3 : ℝ) / 4 - β := by linarith
  have hT_pos : 0 < T := hs0.trans_le (hst.trans htT)
  rcases eq_or_lt_of_le hst with rfl | hslt
  · simp only [sub_self, norm_zero]; positivity
  have ht0 := hs0.trans hslt
  have hfc_norm : ∀ r y, ‖fc r y‖ ≤ M₁ := fun r y ↦ by simpa [Real.norm_eq_abs] using hfc_bdd r y
  rw [TauCeti.iteratedFDeriv_heatDuhamelPotential hfc_smeas
      (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hfc_norm r y) ht0 hm,
    TauCeti.iteratedFDeriv_heatDuhamelPotential hfc_smeas
      (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hfc_norm r y) hs0 hm]
  have hint := fun {τ} (hτ : 0 < τ) ↦
    TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution hfc_smeas
      (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hfc_norm r y) hτ hm x
  have hsub := TauCeti.norm_intervalIntegral_sub_le_of_sub_le (c := K_m / (1 - β) * M₁)
    (β := 1 - β) (by positivity) h1β_pos.le (by linarith) (by linarith) hst (hint ht0) (hint hs0)
    (D := C_m / (1 - α - β) * T ^ ((3 : ℝ) / 4 - β) * M₁ * (t - s) ^ ((1 : ℝ) / 4)) ?_ ?_ ?_
  · have hts_pos : 0 < t - s := sub_pos.mpr hslt
    have hpow_t : (t - s) ^ (1 - β) ≤ T ^ ((3 : ℝ) / 4 - β) * (t - s) ^ ((1 : ℝ) / 4) := calc
      (t - s) ^ (1 - β) = (t - s) ^ ((3 : ℝ) / 4 - β) * (t - s) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hts_pos]; ring_nf
      _ ≤ T ^ ((3 : ℝ) / 4 - β) * (t - s) ^ ((1 : ℝ) / 4) := by gcongr; linarith
    exact hsub.trans (by
      calc _ ≤ C_m / (1 - α - β) * T ^ ((3 : ℝ) / 4 - β) * M₁ * (t - s) ^ ((1 : ℝ) / 4) +
            3 * (K_m / (1 - β) * M₁) * (T ^ ((3 : ℝ) / 4 - β) * (t - s) ^ ((1 : ℝ) / 4)) := by
            gcongr
        _ = _ := by ring)
  · have hs₀_pos : 0 ≤ 2 * s - t := by linarith
    refine (norm_integral_Iab_le_mul_sub_rpow_left (K := C_m * M₁ * (t - s) ^ α)
      (u := -(α + β)) (by linarith) hs₀_pos fun r hr ↦ ?_).trans ?_
    · have hsr : 0 < s - r := by linarith [hr.2]
      have htr : 0 < t - r := by linarith [hst, hr.2]
      have hKd := hK_diff (s - r) (t - r) hsr (sub_le_sub_right hst r) (by linarith [hr.2])
      rw [show t - r - (s - r) = t - s by ring] at hKd
      have hpow := diff_mul_rpow_le_rpow_mul_sub (a := s - r) (β := β) (sub_nonneg.mpr hst)
        (sub_pos.mpr hr.2) (by linarith [hst]) (by linarith [hr.2]) (by linarith) hα1 hβ0
      calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t - r) ⋆ fc r) x -
            iteratedFDeriv ℝ m (TauCeti.heatKernel (s - r) ⋆ fc r) x‖
          ≤ (∫ z : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t - r)) z -
              iteratedFDeriv ℝ m (TauCeti.heatKernel (s - r)) z‖) * M₁ :=
            norm_iteratedFDeriv_heatKernel_conv_sub_le hsr htr (hfc_slice r) (hfc_bdd r) m x
        _ ≤ C_m * M₁ * ((t - s) * (s - r) ^ (-1 - β)) := by nlinarith
        _ ≤ C_m * M₁ * ((t - s) ^ α * (2 * s - t - r) ^ (-(α + β))) := by gcongr
        _ = C_m * M₁ * (t - s) ^ α * (2 * s - t - r) ^ (-(α + β)) := by ring
    · have hts_pos : 0 < t - s := sub_pos.mpr hslt
      have hpow1 : (2 * s - t) ^ (1 - α - β) ≤ T ^ (1 - α - β) :=
        Real.rpow_le_rpow hs₀_pos (by linarith) h1αβ.le
      have hpow2 : (t - s) ^ α ≤ T ^ (α - (1 : ℝ) / 4) * (t - s) ^ ((1 : ℝ) / 4) := calc
        (t - s) ^ α = (t - s) ^ (α - (1 : ℝ) / 4) * (t - s) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hts_pos]; ring_nf
        _ ≤ T ^ (α - (1 : ℝ) / 4) * (t - s) ^ ((1 : ℝ) / 4) := by gcongr; linarith
      have hT_comb : T ^ (1 - α - β) * T ^ (α - (1 : ℝ) / 4) = T ^ ((3 : ℝ) / 4 - β) := by
        rw [← Real.rpow_add hT_pos]; ring_nf
      calc C_m * M₁ * (t - s) ^ α * ((2 * s - t - 0) ^ (-(α + β) + 1) / (-(α + β) + 1))
          = C_m / (1 - α - β) * (2 * s - t) ^ (1 - α - β) * M₁ * (t - s) ^ α := by
              rw [sub_zero, show -(α + β) + 1 = 1 - α - β by ring]; ring
        _ ≤ C_m / (1 - α - β) * T ^ (1 - α - β) * M₁ *
              (T ^ (α - (1 : ℝ) / 4) * (t - s) ^ ((1 : ℝ) / 4)) := by gcongr
        _ = _ := by rw [← hT_comb]; ring
  · refine (norm_integral_Iab_le_mul_sub_rpow_left (K := K_m * M₁) (u := -β) (by linarith)
      (by linarith : 2 * s - t ≤ t) fun r hr ↦ hK_pt x (by linarith [hr.2]) r).trans_eq ?_
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, show -β + 1 = 1 - β by ring]; ring
  · refine (norm_integral_Iab_le_mul_sub_rpow_left (K := K_m * M₁) (u := -β) (by linarith)
      (by linarith : 2 * s - t ≤ s) fun r hr ↦ hK_pt x (by linarith [hr.2]) r).trans_eq ?_
    rw [show s - (2 * s - t) = t - s by ring, show -β + 1 = 1 - β by ring]; ring

/-- Uniform spatial and temporal `C^{1/2, 1/4}` bounds for the Duhamel heat potential and its
spatial gradient on `[0, T] × E`, depending only on `N, T`, and `sup |f|`. -/
theorem exists_duhamel_holder_bounds {N : ℕ} {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {M₁ : ℝ},
      Continuous (Function.uncurry f) → 0 ≤ M₁ → (∀ t ∈ Set.Icc 0 T, ∀ y, |f t y| ≤ M₁) →
      let w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ TauCeti.heatDuhamelPotential f t x
      (∀ t ∈ Set.Icc 0 T, ∀ x, |w t x| ≤ C * M₁) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, ‖fderiv ℝ (w t) x‖ ≤ C * M₁) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y,
          |w t x - w s y| ≤ C * M₁ * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4))) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y,
          ‖fderiv ℝ (w t) x - fderiv ℝ (w s) y‖ ≤
            C * M₁ * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4))) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 0 le_rfl
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 1 le_rfl
  obtain ⟨K₁, hK₁⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  obtain ⟨K₂, hK₂⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  obtain ⟨Cg, hCg⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := E) (F := ℝ)
  let K₁' := max K₁ 0; let K₂' := max K₂ 0; let Cg' := max Cg 0
  let A_w : ℝ := (2 * C₀ + 3) * T ^ ((3 : ℝ) / 4)
  let A_gx : ℝ := 4 * (2 * K₁' + K₂') * T ^ ((1 : ℝ) / 4)
  let A_gt : ℝ := (3 * Cg' + 4 * C₁ + 6 * K₁') * T ^ ((1 : ℝ) / 4)
  let C : ℝ := 1 + T + (Cg' * √T + 2 * T) + A_w + A_gx + A_gt
  have hK₁'_nn : 0 ≤ K₁' := le_max_right _ _
  have hK₂'_nn : 0 ≤ K₂' := le_max_right _ _
  have hCg'_nn : 0 ≤ Cg' := le_max_right _ _
  refine ⟨C, by positivity, fun {f M₁} hf hM₁_nn hf_bdd ↦ ?_⟩; intro w
  let fc : ℝ → E → ℝ := fun r y ↦ f (Set.projIcc 0 T hT.le r : ℝ) y
  have hfc_cont : Continuous (Function.uncurry fc) := hf.comp ((continuous_subtype_val.comp
    ((continuous_projIcc (h := hT.le)).comp continuous_fst)).prodMk continuous_snd)
  have hfc_smeas := hfc_cont.stronglyMeasurable
  have hfc_slice : ∀ r, Continuous (fc r) :=
    fun r ↦ hfc_cont.comp (continuous_const.prodMk continuous_id)
  have hfc_bdd : ∀ r y, |fc r y| ≤ M₁ := fun r y ↦ hf_bdd _ (Set.projIcc 0 T hT.le r).2 y
  have hfc_norm : ∀ r y, ‖fc r y‖ ≤ M₁ := fun r y ↦ by simpa [Real.norm_eq_abs] using hfc_bdd r y
  have hw_eq : ∀ t ∈ Set.Icc 0 T, w t = TauCeti.heatDuhamelPotential fc t :=
    fun _ ht ↦ heatDuhamelPotential_eq_projIcc hT f ht
  have hw_bdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |w t x| ≤ M₁ * t := fun t ht x ↦ by
    rw [hw_eq t ht, ← Real.norm_eq_abs]
    exact TauCeti.norm_heatDuhamelPotential_le ht.1 (ae_of_all _ fun s ↦ ae_of_all _ (hfc_norm s)) x
  have hw_d1 : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖fderiv ℝ (w t) x‖ ≤ Cg' * M₁ * √t := fun t ht x ↦ by
    rw [hw_eq t ht]; rcases ht.1.eq_or_lt with rfl | ht0
    · simp [TauCeti.heatDuhamelPotential_zero]
    · exact (hCg hfc_smeas (ae_of_all _ fun s ↦ ae_of_all _ (hfc_norm s)) ht0 x).trans
        (by gcongr; exact le_max_left _ _)
  have hw_cd1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (w t) := fun t ht ↦ by
    rw [hw_eq t ht]; rcases ht.1.eq_or_lt with rfl | ht0
    · rw [TauCeti.heatDuhamelPotential_zero]; exact contDiff_const
    · exact TauCeti.contDiff_heatDuhamelPotential hfc_smeas
        (ae_of_all _ fun s ↦ ae_of_all _ (hfc_norm s)) ht0
  have hK₁_int : ∀ {τ : ℝ}, 0 < τ →
      ∫ u : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ) u‖ ≤ K₁' * τ ^ (-(1 : ℝ) / 2) :=
    fun {τ} hτ ↦ (hK₁ τ hτ).trans (by
      rw [show (-((1 : ℕ) : ℝ) / 2) = -(1 : ℝ) / 2 by norm_num]; gcongr; exact le_max_left _ _)
  have hK₂_int : ∀ {τ : ℝ}, 0 < τ →
      ∫ u : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ) u‖ ≤ K₂' * τ ^ (-1 : ℝ) :=
    fun {τ} hτ ↦ (hK₂ τ hτ).trans (by
      rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num]; gcongr; exact le_max_left _ _)
  have hw_time : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, s ≤ t → ∀ x,
      |w t x - w s x| ≤ A_w * M₁ * (t - s) ^ ((1 : ℝ) / 4) := fun t ht s hs hst x ↦ by
    by_cases h2s : t ≤ 2 * s
    · rcases eq_or_lt_of_le hst with rfl | hslt; · simp only [sub_self, abs_zero]; positivity
      have hsub := duhamel_iteratedFDeriv_sub_time_le (C_m := C₀) (K_m := 1) (T := T)
        (α := (1 : ℝ) / 2) (β := 0) 0 (by decide) hfc_smeas hfc_slice hfc_bdd hM₁_nn
        hC₀_pos.le zero_le_one (by linarith) hst h2s ht.2 (by norm_num) (by norm_num) le_rfl
        (by norm_num) (fun τ₁ τ₂ h₁ h₁₂ h₂₁ ↦ by simpa using hC₀ τ₁ τ₂ h₁ h₁₂ h₂₁)
        (fun {τ} z hτ r ↦ by
          have hb : ‖(TauCeti.heatKernel τ ⋆ fc r) z‖ ≤ M₁ := by
            rw [← TauCeti.heatCauchyPotential_eq_convolution _ hτ z]
            exact TauCeti.norm_heatCauchyPotential_le (hfc_norm r) _ z
          simpa using ((iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ ⋆ fc r) z).le_opNorm
            Fin.elim0).trans (by simpa [iteratedFDeriv_zero_apply] using hb) |>.trans_eq
            (by norm_num) : _) x
      rw [hw_eq t ht, hw_eq s hs, ← Real.norm_eq_abs]
      have h0 : ‖TauCeti.heatDuhamelPotential fc t x - TauCeti.heatDuhamelPotential fc s x‖ ≤
          ‖iteratedFDeriv ℝ 0 (TauCeti.heatDuhamelPotential fc t) x -
            iteratedFDeriv ℝ 0 (TauCeti.heatDuhamelPotential fc s) x‖ := by
        simpa [iteratedFDeriv_zero_apply] using
          (iteratedFDeriv ℝ 0 (TauCeti.heatDuhamelPotential fc t) x -
            iteratedFDeriv ℝ 0 (TauCeti.heatDuhamelPotential fc s) x).le_opNorm Fin.elim0
      exact h0.trans (hsub.trans_eq (by
        rw [show (3 : ℝ) / 4 - 0 = 3 / 4 by norm_num]; dsimp [A_w]; ring))
    · push Not at h2s
      have h3pow := (mul_rpow_quarter_of_le (T := T) (sub_nonneg.mpr hst)
        (by linarith [ht.2, hs.1])).1
      have : 0 ≤ 2 * C₀ * T ^ ((3 : ℝ) / 4) * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by positivity
      calc |w t x - w s x| ≤ |w t x| + |w s x| := abs_sub _ _
        _ ≤ M₁ * (3 * (t - s)) := by linarith [hw_bdd t ht x, hw_bdd s hs x,
            mul_le_mul_of_nonneg_left (show t + s ≤ 3 * (t - s) by linarith) hM₁_nn]
        _ ≤ M₁ * (3 * (T ^ ((3 : ℝ) / 4) * (t - s) ^ ((1 : ℝ) / 4))) := by gcongr
        _ ≤ A_w * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by dsimp [A_w]; linarith
  have hw_grad_space : ∀ t ∈ Set.Icc 0 T, ∀ x y,
      ‖fderiv ℝ (w t) x - fderiv ℝ (w t) y‖ ≤ A_gx * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2) :=
    fun t ht x y ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp only [w, TauCeti.heatDuhamelPotential_zero, fderiv_zero, Pi.zero_apply, sub_self,
          norm_zero]; positivity
      rw [hw_eq t ht, ← norm_iteratedFDeriv_one_sub_eq_fderiv,
        TauCeti.iteratedFDeriv_heatDuhamelPotential hfc_smeas
          (ae_of_all _ fun r ↦ ae_of_all _ (hfc_norm r)) ht0 le_rfl]
      have hint_k : ∀ z, IntervalIntegrable
          (fun r ↦ iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - r) ⋆ fc r) z) volume 0 t :=
        fun z ↦ TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution hfc_smeas
          (ae_of_all _ fun r ↦ ae_of_all _ (hfc_norm r)) ht0 le_rfl z
      rw [← intervalIntegral.integral_sub (hint_k x) (hint_k y)]
      refine (norm_integral_Iab_le_mul_sub_rpow_left
        (K := (2 * K₁' + K₂') * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2)) (u := -(3 : ℝ) / 4)
        (by norm_num) ht0.le fun r hr ↦ ?_).trans ?_
      · have hτ : 0 < t - r := sub_pos.mpr hr.2
        rw [norm_iteratedFDeriv_one_sub_eq_fderiv]
        have hcd2 : ContDiff ℝ 2 (TauCeti.heatKernel (t - r) ⋆ fc r) :=
          (TauCeti.contDiff_heatKernel_convolution hτ
            (ae_of_all _ (hfc_norm r))).of_le (by norm_num)
        have hb1 : ∀ z, ‖fderiv ℝ (TauCeti.heatKernel (t - r) ⋆ fc r) z‖ ≤
            K₁' * (t - r) ^ (-(1 : ℝ) / 2) * M₁ := fun z ↦ by
          rw [← norm_iteratedFDeriv_one]
          exact (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hτ
            (ae_of_all _ (hfc_norm r)) 1 z).trans
            (mul_le_mul_of_nonneg_right (hK₁_int hτ) hM₁_nn)
        have hb2 : ∀ z, ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel (t - r) ⋆ fc r)) z‖ ≤
            K₂' * (t - r) ^ (-1 : ℝ) * M₁ := fun z ↦ by
          rw [norm_fderiv_fderiv_eq]
          exact (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hτ
            (ae_of_all _ (hfc_norm r)) 2 z).trans
            (mul_le_mul_of_nonneg_right (hK₂_int hτ) hM₁_nn)
        have hd_lip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((hcd2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero) z)
          (fun z _ ↦ hb2 z) (Set.mem_univ y) (Set.mem_univ x)
        calc ‖fderiv ℝ (TauCeti.heatKernel (t - r) ⋆ fc r) x -
              fderiv ℝ (TauCeti.heatKernel (t - r) ⋆ fc r) y‖
            ≤ min (2 * K₁' * (t - r) ^ (-(1 : ℝ) / 2))
                (K₂' * (t - r) ^ (-1 : ℝ) * ‖x - y‖) * M₁ := by
                rw [min_mul_of_nonneg _ _ hM₁_nn]
                exact le_min ((norm_sub_le _ _).trans (by linarith [hb1 x, hb1 y])) (by linarith)
          _ ≤ ((2 * K₁' + K₂') * ‖x - y‖ ^ ((1 : ℝ) / 2) * (t - r) ^ (-(3 : ℝ) / 4)) * M₁ :=
              mul_le_mul_of_nonneg_right
                (min_rpow_half_quarter_le hK₁'_nn hK₂'_nn hτ (norm_nonneg (x - y))) hM₁_nn
          _ = (2 * K₁' + K₂') * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2) * (t - r) ^ (-(3 : ℝ) / 4) := by ring
      · have := Real.rpow_le_rpow ht0.le ht.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [sub_zero, show -(3 : ℝ) / 4 + 1 = 1 / 4 by norm_num]
        calc (2 * K₁' + K₂') * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 4) / (1 / 4))
            = 4 * (2 * K₁' + K₂') * t ^ ((1 : ℝ) / 4) * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2) := by ring
          _ ≤ A_gx * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2) := by dsimp [A_gx]; gcongr
  have hw_grad_time : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, s ≤ t → ∀ x,
      ‖fderiv ℝ (w t) x - fderiv ℝ (w s) x‖ ≤ A_gt * M₁ * (t - s) ^ ((1 : ℝ) / 4) :=
    fun t ht s hs hst x ↦ by
      by_cases h2s : t ≤ 2 * s
      · rcases eq_or_lt_of_le hst with rfl | hslt; · simp only [sub_self, norm_zero]; positivity
        have hsub := duhamel_iteratedFDeriv_sub_time_le (C_m := C₁) (K_m := K₁') (T := T)
          (α := (1 : ℝ) / 4) (β := (1 : ℝ) / 2) 1 le_rfl hfc_smeas hfc_slice hfc_bdd hM₁_nn
          hC₁_pos.le hK₁'_nn (by linarith) hst h2s ht.2 le_rfl (by norm_num) (by norm_num)
          (by norm_num)
          (fun τ₁ τ₂ h₁ h₁₂ h₂₁ ↦ by
            have h := hC₁ τ₁ τ₂ h₁ h₁₂ h₂₁
            simp only [Real.rpow_zero, mul_one, zero_sub, Nat.cast_one] at h
            rw [show (-(1 : ℝ) - 2) / 2 = -1 - (1 : ℝ) / 2 by norm_num] at h; exact h)
          (fun {τ} z hτ r ↦ (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hτ
            (ae_of_all _ (hfc_norm r)) 1 z).trans
            ((mul_le_mul_of_nonneg_right (hK₁_int hτ) hM₁_nn).trans_eq (by ring))) x
        rw [hw_eq t ht, hw_eq s hs, ← norm_iteratedFDeriv_one_sub_eq_fderiv]
        refine hsub.trans ?_
        rw [show (3 : ℝ) / 4 - 1 / 2 = 1 / 4 by norm_num,
          show C₁ / (1 - (1 : ℝ) / 4 - 1 / 2) + 3 * K₁' / (1 - 1 / 2) = 4 * C₁ + 6 * K₁' by ring]
        have : 0 ≤ 3 * Cg' * T ^ ((1 : ℝ) / 4) * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by positivity
        dsimp [A_gt]; linarith
      · push Not at h2s
        have hpow2 := (mul_rpow_quarter_of_le (T := T) (sub_nonneg.mpr hst)
          (by linarith [ht.2, hs.1])).2
        rw [Real.sqrt_eq_rpow] at hpow2
        have h4 : √(4 * (t - s)) = 2 * √(t - s) := by
          have hs4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num), hs4]
        have hsqrt_t : √t ≤ 2 * √(t - s) := (Real.sqrt_le_sqrt (by linarith [hs.1])).trans_eq h4
        have hsqrt_s : √s ≤ √(t - s) := Real.sqrt_le_sqrt (by linarith)
        have hnn_rest : 0 ≤ (4 * C₁ + 6 * K₁') * T ^ ((1 : ℝ) / 4) * M₁ *
            (t - s) ^ ((1 : ℝ) / 4) := by
          positivity
        calc ‖fderiv ℝ (w t) x - fderiv ℝ (w s) x‖
            ≤ ‖fderiv ℝ (w t) x‖ + ‖fderiv ℝ (w s) x‖ := norm_sub_le _ _
          _ ≤ Cg' * M₁ * (3 * (t - s) ^ ((1 : ℝ) / 2)) := by
              rw [← Real.sqrt_eq_rpow]
              linarith [hw_d1 t ht x, hw_d1 s hs x,
                mul_le_mul_of_nonneg_left (show √t + √s ≤ 3 * √(t - s) by linarith)
                  (mul_nonneg hCg'_nn hM₁_nn)]
          _ ≤ 3 * Cg' * T ^ ((1 : ℝ) / 4) * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by
              calc Cg' * M₁ * (3 * (t - s) ^ ((1 : ℝ) / 2))
                  ≤ Cg' * M₁ * (3 * (T ^ ((1 : ℝ) / 4) * (t - s) ^ ((1 : ℝ) / 4))) := by gcongr
                _ = 3 * Cg' * T ^ ((1 : ℝ) / 4) * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by ring
          _ ≤ A_gt * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by
              have hsplit : (3 * Cg' + 4 * C₁ + 6 * K₁') * T ^ ((1 : ℝ) / 4) * M₁ *
                  (t - s) ^ ((1 : ℝ) / 4) =
                  3 * Cg' * T ^ ((1 : ℝ) / 4) * M₁ * (t - s) ^ ((1 : ℝ) / 4) +
                    (4 * C₁ + 6 * K₁') * T ^ ((1 : ℝ) / 4) * M₁ * (t - s) ^ ((1 : ℝ) / 4) := by
                ring
              dsimp [A_gt]; linarith
  have hC_bds : T ≤ C ∧ Cg' * √T ≤ C ∧ Cg' * √T + 2 * T ≤ C ∧ A_w ≤ C ∧ A_gx ≤ C ∧ A_gt ≤ C := by
    have h1 : 0 ≤ T := hT.le
    have h2 : 0 ≤ Cg' * √T := by positivity
    have h3 : 0 ≤ A_w := by positivity
    have h4 : 0 ≤ A_gx := by positivity
    have h5 : 0 ≤ A_gt := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [C] <;> linarith
  refine ⟨fun t ht x ↦ (hw_bdd t ht x).trans ((mul_comm M₁ t).le.trans
      (mul_le_mul_of_nonneg_right (ht.2.trans hC_bds.1) hM₁_nn)),
    fun t ht x ↦ (hw_d1 t ht x).trans (by
      calc Cg' * M₁ * √t = Cg' * √t * M₁ := by ring
        _ ≤ Cg' * √T * M₁ := by gcongr; exact ht.2
        _ ≤ C * M₁ := by gcongr; exact hC_bds.2.1),
    fun t ht s hs x y ↦ ?_, fun t ht s hs x y ↦ ?_⟩
  · simpa [Real.norm_eq_abs] using joint_holder_of_space_time_bounds (B₀ := T * M₁)
      (B₁ := Cg' * √T * M₁) (B_t := A_w * M₁) (by positivity) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hC_bds.2.2.1 hM₁_nn])
      (mul_le_mul_of_nonneg_right hC_bds.2.2.2.1 hM₁_nn)
      (fun r hr ↦ (hw_cd1 r hr).differentiable (by norm_num))
      (fun r hr z ↦ by rw [Real.norm_eq_abs]; exact (hw_bdd r hr z).trans (by nlinarith [hr.2]))
      (fun r hr z ↦ (hw_d1 r hr z).trans (by
        calc Cg' * M₁ * √r ≤ Cg' * M₁ * √T := by gcongr; exact hr.2
          _ = Cg' * √T * M₁ := by ring)) hw_time t ht s hs x y
  · have htm : ‖fderiv ℝ (w t) y - fderiv ℝ (w s) y‖ ≤ A_gt * M₁ * |t - s| ^ ((1 : ℝ) / 4) := by
      rcases le_total s t with hst | hts
      · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hw_grad_time t ht s hs hst y
      · rw [norm_sub_rev, abs_sub_comm]
        simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using hw_grad_time s hs t ht hts y
    calc ‖fderiv ℝ (w t) x - fderiv ℝ (w s) y‖
        ≤ ‖fderiv ℝ (w t) x - fderiv ℝ (w t) y‖ + ‖fderiv ℝ (w t) y - fderiv ℝ (w s) y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * M₁ * ‖x - y‖ ^ ((1 : ℝ) / 2) + C * M₁ * |t - s| ^ ((1 : ℝ) / 4) := add_le_add
          ((hw_grad_space t ht x y).trans (by gcongr; exact hC_bds.2.2.2.2.1))
          (htm.trans (by gcongr; exact hC_bds.2.2.2.2.2))
      _ = C * M₁ * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) := by ring

/-- Multiplying a `C^{2,1}` function on `B(0, R₁) × (a, b)` by a `C²` cutoff `χ` with
`tsupport χ ⊆ B(0, R₁)` yields a global `C^{2,1}` function on `ℝ^N × (a, b)` satisfying the
localized heat operator identity. -/
theorem cutoff_isClassicalC21On {N : ℕ} {a b R₁ : ℝ}
    {χ : EuclideanSpace ℝ (Fin N) → ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hχ_cd : ContDiff ℝ 2 χ) (hχ_supp : tsupport χ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₁)
    (hv : IsClassicalC21On (Metric.ball 0 R₁) (Set.Ioo a b) v) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ χ y * v y s
    IsClassicalC21On Set.univ (Set.Ioo a b) w ∧
      (∀ s, ∀ y : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖y‖ → w y s = 0) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₁, ∀ s ∈ Set.Ioo a b,
        deriv (w y) s - Δ (fun z ↦ w z s) y =
          χ y * (deriv (v y) s - Δ (fun z ↦ v z s) y) -
            2 * ⟪gradient χ y, gradient (fun z ↦ v z s) y⟫_ℝ - v y s * Δ χ y) ∧
      (∀ y : EuclideanSpace ℝ (Fin N), ∀ s ∈ Set.Ioo a b,
        y ∉ tsupport χ → deriv (w y) s - Δ (fun z ↦ w z s) y = 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨_, _, hv_sp, hv_tm, hv_c, hv_g, hv_c2, hv_dt⟩ := isClassicalC21On_def.mp hv
  intro w
  have hw_out : ∀ s, ∀ y : E, y ∉ tsupport χ → w y s = 0 := fun s y hy ↦ by
    simp [w, image_eq_zero_of_notMem_tsupport hy]
  have hw_sp : ∀ s ∈ Set.Ioo a b, ContDiffOn ℝ 2 (fun y ↦ w y s) Set.univ := fun s hs ↦
    ((hv_sp s hs).contDiff_smul_of_tsupport_subset Metric.isOpen_ball
      hχ_cd.contDiffOn hχ_supp).contDiffOn
  have hw_tm : ∀ y : E, y ∈ Set.univ → ContDiffOn ℝ 1 (w y) (Set.Ioo a b) := fun y _ ↦ by
    by_cases hy : y ∈ Metric.ball (0 : E) R₁
    · exact contDiffOn_const.mul (hv_tm y hy)
    · rw [show w y = 0 from funext fun s ↦ hw_out s y fun h ↦ hy (hχ_supp h)]
      exact contDiffOn_const
  let B : Set (E × ℝ) := Metric.ball (0 : E) R₁ ×ˢ Set.Ioo a b
  have hcover : ∀ {G : Type} [TopologicalSpace G] {F : E × ℝ → G} (h0 : G),
      ContinuousOn F B → (∀ q ∈ (tsupport χ)ᶜ ×ˢ Set.Ioo a b, F q = h0) →
      ContinuousOn F (Set.univ ×ˢ Set.Ioo a b) := fun h0 hFB hFC q hq ↦ by
    by_cases hy : q.1 ∈ Metric.ball (0 : E) R₁
    · exact (hFB.continuousAt
        ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy, hq.2⟩)).continuousWithinAt
    · exact ((continuousAt_const (y := h0)).congr_of_eventuallyEq (eventually_of_mem
        (((isOpen_compl_iff.mpr (isClosed_tsupport χ)).prod isOpen_Ioo).mem_nhds
          ⟨fun h ↦ hy (hχ_supp h), hq.2⟩) fun p hp ↦ hFC p hp)).continuousWithinAt
  have hw_zero_nhds : ∀ {y : E}, y ∉ tsupport χ → ∀ s, (fun z ↦ w z s) =ᶠ[𝓝 y] 0 := fun hy s ↦
    (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz ↦ by simp [w, hz]
  have hf_chi : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by decide)
  have hf2_chi : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ_cd.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero
  have hv_f1 : ContinuousOn (fun q : E × ℝ ↦ fderiv ℝ (fun z ↦ v z q.2) q.1) B := by
    rw [show (fun q : E × ℝ ↦ fderiv ℝ (fun z ↦ v z q.2) q.1) =
        fun q ↦ InnerProductSpace.toDual ℝ E (gradient (fun z ↦ v z q.2) q.1) from
      funext fun q ↦ (_root_.toDual_gradient (f := fun z ↦ v z q.2) (x := q.1)).symm]
    exact (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hv_g
  have hgrad_w_eq : ∀ q ∈ B, gradient (fun z ↦ w z q.2) q.1 =
      χ q.1 • gradient (fun z ↦ v z q.2) q.1 + v q.1 q.2 • gradient χ q.1 := fun q hq ↦ by
    have hd1 := hχ_cd.differentiable (by decide) q.1
    have hd2 := ((hv_sp q.2 hq.2).contDiffAt
      (Metric.isOpen_ball.mem_nhds hq.1)).differentiableAt (by decide)
    rw [gradient, fderiv_fun_mul hd1 hd2, map_add, map_smul, map_smul, ← gradient, ← gradient]
  have hf2_w_eq : ∀ q ∈ B, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z q.2) y) q.1 =
      χ q.1 • fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z q.2) y) q.1 +
        (fderiv ℝ χ q.1).smulRight (fderiv ℝ (fun z ↦ v z q.2) q.1) +
        (v q.1 q.2 • fderiv ℝ (fderiv ℝ χ) q.1 +
          (fderiv ℝ (fun z ↦ v z q.2) q.1).smulRight (fderiv ℝ χ q.1)) := fun q hq ↦ by
    have hv_at := (hv_sp q.2 hq.2).contDiffAt (Metric.isOpen_ball.mem_nhds hq.1)
    have hev : fderiv ℝ (fun z ↦ w z q.2) =ᶠ[𝓝 q.1]
        fun z ↦ χ z • fderiv ℝ (fun u ↦ v u q.2) z + v z q.2 • fderiv ℝ χ z :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hq.1) fun z hz ↦ fderiv_fun_mul
        (hχ_cd.differentiable (by decide) z)
        (((hv_sp q.2 hq.2).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
          (by decide))
    have hχ_d := hχ_cd.differentiable (by decide) q.1
    have hχ1_d := ((hχ_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero) q.1
    have hv_d := hv_at.differentiableAt (by decide)
    have hv1_d := (hv_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    rw [hev.fderiv_eq, fderiv_fun_add (hχ_d.fun_smul hv1_d) (hv_d.fun_smul hχ1_d),
      fderiv_fun_smul hχ_d hv1_d, fderiv_fun_smul hv_d hχ1_d]
  have hsmulR : Continuous (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
  have hmc : ContinuousOn (fun q : E × ℝ ↦ w q.1 q.2) B :=
    (hχ_cd.continuous.comp continuous_fst).continuousOn.mul hv_c
  have hc_w : ContinuousOn (fun q : E × ℝ ↦ w q.1 q.2) (Set.univ ×ˢ Set.Ioo a b) :=
    hcover (0 : ℝ) hmc fun q hq ↦ hw_out q.2 q.1 hq.1
  have hg_w := hcover (0 : E)
    ((((hχ_cd.continuous.comp continuous_fst).continuousOn.smul hv_g).add
      (hv_c.smul (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        hf_chi).comp continuous_fst).continuousOn)).congr hgrad_w_eq)
    fun q hq ↦ by rw [gradient, (hw_zero_nhds hq.1 q.2).fderiv_eq]; simp
  have hf2_w := hcover (0 : E →L[ℝ] E →L[ℝ] ℝ)
    (((((hχ_cd.continuous.comp continuous_fst).continuousOn.smul hv_c2).add
        (hsmulR.comp_continuousOn ((hf_chi.comp continuous_fst).continuousOn.prodMk hv_f1))).add
      ((hv_c.smul (hf2_chi.comp continuous_fst).continuousOn).add
        (hsmulR.comp_continuousOn
          (hv_f1.prodMk (hf_chi.comp continuous_fst).continuousOn)))).congr hf2_w_eq)
    fun q hq ↦ by
      have hf1 : fderiv ℝ (fun z ↦ w z q.2) =ᶠ[𝓝 q.1] 0 :=
        Filter.Eventually.mono ((hw_zero_nhds hq.1 q.2).eventuallyEq_nhds) fun z hz ↦ by
          rw [hz.fderiv_eq]; simp
      rw [hf1.fderiv_eq]; simp
  have hdt_w : ContinuousOn (fun q : E × ℝ ↦ deriv (w q.1) q.2) (Set.univ ×ˢ Set.Ioo a b) :=
    hcover (0 : ℝ) (((hχ_cd.continuous.comp continuous_fst).continuousOn.mul hv_dt).congr
      fun q _ ↦ by dsimp [w]; rw [deriv_const_mul_field])
      fun q hq ↦ by rw [show w q.1 = 0 from funext fun s ↦ hw_out s q.1 hq.1]; simp
  refine ⟨isClassicalC21On_def.mpr ⟨isOpen_univ, isOpen_Ioo, hw_sp, hw_tm, hc_w, hg_w, hf2_w,
      hdt_w⟩,
    fun s y hy ↦ hw_out s y fun h ↦ by
      have := Metric.mem_ball.mp (hχ_supp h); rw [dist_zero_right] at this; linarith,
    fun y hy s hs ↦ ?_, fun y s _ hy ↦ ?_⟩
  · have hΔ := (hχ_cd.contDiffAt (x := y)).laplacian_fun_mul
      ((hv_sp s hs).contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    rw [show deriv (w y) s = χ y * deriv (v y) s by simp [w, deriv_const_mul_field], hΔ]; ring
  · have h0 : w y = 0 := funext fun r ↦ hw_out r y hy
    have h1 : fderiv ℝ (fun z ↦ w z s) =ᶠ[𝓝 y] 0 :=
      Filter.Eventually.mono ((hw_zero_nhds hy s).eventuallyEq_nhds) fun z hz ↦ by
        rw [hz.fderiv_eq]; simp
    rw [TauCeti.laplacian_eq_traceL, h1.fderiv_eq, h0]; simp

/-- If `f : ℝ → E → ℝ` is jointly continuous, bounded on `[0, T] × E`, and uniformly
`(1/2)`-Hölder in space on `[0, T]`, then its Duhamel potential belongs to
`IsClassicalC21On Set.univ (Set.Ioo 0 T)` and solves `∂_t w - Δ w = f` on `Set.univ × (0, T)`. -/
theorem heatDuhamelPotential_isClassicalC21On {N : ℕ} {T M : ℝ} {H : ℝ≥0}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hT : 0 < T)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bdd : ∀ s ∈ Set.Icc 0 T, ∀ y, |f s y| ≤ M)
    (hf_hol : ∀ s ∈ Set.Icc 0 T, HolderWith H ((1 : ℝ≥0) / 2) (f s)) :
    IsClassicalC21On Set.univ (Set.Ioo 0 T) (fun x t ↦ TauCeti.heatDuhamelPotential f t x) ∧
      ∀ x, ∀ t ∈ Set.Ioo 0 T,
        deriv (fun s ↦ TauCeti.heatDuhamelPotential f s x) t -
          Δ (fun y ↦ TauCeti.heatDuhamelPotential f t y) x = f t x := by
  let E := EuclideanSpace ℝ (Fin N)
  let fc : ℝ → E → ℝ := fun r y ↦ f (Set.projIcc 0 T hT.le r : ℝ) y
  let w : E → ℝ → ℝ := fun x t ↦ TauCeti.heatDuhamelPotential f t x
  let wc : E → ℝ → ℝ := fun x t ↦ TauCeti.heatDuhamelPotential fc t x
  have hfc_cont : Continuous (Function.uncurry fc) := hf_cont.comp ((continuous_subtype_val.comp
    ((continuous_projIcc (h := hT.le)).comp continuous_fst)).prodMk continuous_snd)
  have hfc_smeas := hfc_cont.stronglyMeasurable
  have hfc_norm : ∀ s y, ‖fc s y‖ ≤ M := fun s y ↦ by
    simpa [Real.norm_eq_abs] using hf_bdd _ (Set.projIcc 0 T hT.le s).2 y
  have hfc_hol : ∀ s, HolderWith H ((1 : ℝ≥0) / 2) (fc s) :=
    fun s ↦ hf_hol _ (Set.projIcc 0 T hT.le s).2
  have hw_eq : ∀ t ∈ Set.Icc 0 T, ∀ x, w x t = wc x t := fun t ht x ↦
    congr_fun (heatDuhamelPotential_eq_projIcc hT f ht) x
  have hα_pos : (0 : ℝ≥0) < (1 : ℝ≥0) / 2 := by positivity
  have hα_lt1 : (1 : ℝ≥0) / 2 < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hα_lt2 : (1 : ℝ≥0) / 2 < 2 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hdt : ∀ (x : E), ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (wc x) (Δ (fun y ↦ wc y t) x + fc t x) t := fun x t ht ↦
    TauCeti.hasDerivAt_heatDuhamelPotential (T := T) (M := M) (H := H) (α := (1 : ℝ≥0) / 2)
      hfc_smeas (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hfc_norm s y)
      (ae_of_all _ hfc_hol) hα_pos hα_lt2 ht
      (hfc_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  let toSlab : (Set.univ ×ˢ Set.Ioo 0 T : Set (E × ℝ)) →
      TauCeti.ParabolicSpaceTime.slab (E := E) 0 T := fun q ↦
    TauCeti.ParabolicSpaceTime.slabMk q.1.1 ⟨q.1.2, q.2.2.1.le, q.2.2.2.le⟩
  have htoSlab : Continuous toSlab := TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0 0)).trans (hf_bdd 0 (Set.left_mem_Icc.mpr hT.le) 0)
  have hh_cont : Continuous fun p : TauCeti.ParabolicSpaceTime.slab (E := E) 0 T ↦
      wc p.1.space p.1.time := by
    let Tnn : ℝ≥0 := ⟨T, hT.le⟩
    exact ((TauCeti.holderWith_heatDuhamelPotential (T := Tnn) (M := ⟨M, hM_nn⟩)
      hfc_smeas (fun r _ y ↦ (NNReal.coe_mk M hM_nn).symm ▸ hfc_norm r y)
      (fun r _ ↦ hfc_hol r) hα_pos hα_lt2.le).continuous hα_pos).comp (Isometry.continuous
        (f := fun p : TauCeti.ParabolicSpaceTime.slab (E := E) 0 T ↦
          (⟨p.1, p.2⟩ : TauCeti.ParabolicSpaceTime.slab (E := E) 0 (Tnn : ℝ))) fun _ _ ↦ rfl)
  have hc_wc : ContinuousOn (fun q : E × ℝ ↦ wc q.1 q.2) (Set.univ ×ˢ Set.Ioo 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr ((hh_cont.comp htoSlab).congr fun q ↦ by
      dsimp only [Function.comp_apply, wc, toSlab]
      rw [TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk]; rfl)
  have hg_wc : ContinuousOn (fun q : E × ℝ ↦ gradient (fun y ↦ wc y q.2) q.1)
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    rw [show (fun q : E × ℝ ↦ gradient (fun y ↦ wc y q.2) q.1) = fun q ↦
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (TauCeti.heatDuhamelPotential fc q.2) q.1)
      from funext fun q ↦ by ext z; rfl]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      ((TauCeti.continuousOn_fderiv_heatDuhamelPotential hfc_cont hfc_norm).comp
        (continuous_snd.prodMk continuous_fst).continuousOn fun q hq ↦ ⟨hq.2.1.le, Set.mem_univ _⟩)
  have hf2_wc : ContinuousOn
      (fun q : E × ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ wc z q.2) y) q.1)
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    obtain ⟨C₂, hC₂⟩ := TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential_slab
      (E := E) (F := ℝ) (α := (1 : ℝ≥0) / 2) hα_pos hα_lt1
    have hh2 := (hC₂ (T := T) (M := M) hfc_smeas
      (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hfc_norm s y)
      (ae_of_all _ hfc_hol)).continuous hα_pos
    have hc2_slab : ContinuousOn
        (fun q : E × ℝ ↦ iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential fc q.2) q.1)
        (Set.univ ×ˢ Set.Ioo 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr ((hh2.comp htoSlab).congr fun q ↦ by
        dsimp only [Function.comp_apply, toSlab]
        rw [TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk]; rfl)
    rw [show (fun q : E × ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ wc z q.2) y) q.1) =
        fun q ↦ curryFin2CLM E (iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential fc q.2) q.1) from
      funext fun q ↦ by ext u v; exact (curryFin2CLM_iteratedFDeriv_two _ q.1).symm ▸ rfl]
    exact (curryFin2CLM E).continuous.comp_continuousOn hc2_slab
  have hΔ_wc : ContinuousOn (fun q : E × ℝ ↦ Δ (fun y ↦ wc y q.2) q.1)
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    rw [show (fun q : E × ℝ ↦ Δ (fun y ↦ wc y q.2) q.1) = fun q ↦
        TauCeti.traceL (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ wc z q.2) y) q.1) from
      funext fun q ↦ TauCeti.laplacian_eq_traceL _ _]
    exact (TauCeti.traceL (E := E) (F := ℝ)).continuous.comp_continuousOn hf2_wc
  have hdt_wc := (hΔ_wc.add (hfc_cont.comp
      (continuous_snd.prodMk continuous_fst)).continuousOn).congr
    fun q hq ↦ (hdt q.1 q.2 hq.2).deriv
  have hw_ev : ∀ x, ∀ t ∈ Set.Ioo 0 T, w x =ᶠ[𝓝 t] wc x := fun x t ht ↦
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hw_eq s (Set.Ioo_subset_Icc_self hs) x
  have hslice_eq : ∀ q : E × ℝ, q ∈ Set.univ ×ˢ Set.Ioo 0 T →
      (fun y ↦ w y q.2) = fun y ↦ wc y q.2 :=
    fun q hq ↦ funext fun y ↦ hw_eq q.2 (Set.Ioo_subset_Icc_self hq.2) y
  refine ⟨isClassicalC21On_def.mpr ⟨isOpen_univ, isOpen_Ioo,
    fun t ht ↦ ((TauCeti.contDiff_heatDuhamelPotential_of_holderWith hfc_smeas
      (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hfc_norm s y)
      (ae_of_all _ hfc_hol) hα_pos ht.1).contDiffOn).congr
      fun y _ ↦ hw_eq t (Set.Ioo_subset_Icc_self ht) y,
    fun x _ ↦ ?_,
    hc_wc.congr (fun q hq ↦ hw_eq q.2 (Set.Ioo_subset_Icc_self hq.2) q.1),
    hg_wc.congr (fun q hq ↦ by rw [hslice_eq q hq]),
    hf2_wc.congr (fun q hq ↦ by rw [hslice_eq q hq]),
    hdt_wc.congr (fun q hq ↦ (hw_ev q.1 q.2 hq.2).deriv_eq)⟩, fun x t ht ↦ ?_⟩
  · rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    refine fun t ht ↦ ⟨Set.Ioo 0 T, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
      fun h ↦ absurd h (by simp),
      fun s ↦ (Δ (fun y ↦ wc y s) x + fc s x) • ContinuousLinearMap.id ℝ ℝ, fun s hs ↦ ?_,
      contDiffOn_zero.mpr (((hΔ_wc.add (hfc_cont.comp
        (continuous_snd.prodMk continuous_fst)).continuousOn).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨Set.mem_univ _, hs⟩).smul continuousOn_const)⟩
    exact (((hdt x s hs).congr_of_eventuallyEq (hw_ev x s hs)).hasFDerivAt.hasFDerivWithinAt
      ).congr_fderiv (by ext; simp [mul_comm])
  · rw [(hw_ev x t ht).deriv_eq,
      show (fun y ↦ w y t) = fun y ↦ wc y t from
        funext fun y ↦ hw_eq t (Set.Ioo_subset_Icc_self ht) y,
      (hdt x t ht).deriv, show fc t x = f t x by
        simp [fc, Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self ht)] ]; ring

end UniformEstimatesAndCutoff

end Papers.arxiv_2408_02893
