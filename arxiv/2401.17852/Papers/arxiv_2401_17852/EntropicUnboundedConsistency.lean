module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.EntropicUnboundedConcentration

import PaperLib.Geometry.Euclidean.MedialAxis
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Gradient Consistency of Entropic Regularization for Unbounded Constraint Sets

Section 4.2 outer-limit inclusion and pointwise gradient
consistency for `entropicUnboundedValueFun`:

1. **Gradient outer-limit inclusion**:
   `gradOuterLimit_entropicUnboundedValueFun_nonempty_and_subset`.
2. **Pointwise gradient consistency**:
   `isGradientConsistentAt_entropicUnboundedValueFun_of_{hasGradientAt,isWeaklyConcaveOn,convexOn}`
   (making §1's `Convex ℝ Y` standing hypothesis explicit).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma gradient_slice_fst_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {O_Y : Set F} {φ : WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hcd : ContDiffOn ℝ 1 φ (prodLpSet O_X O_Y))
    {x : E} (hx : x ∈ O_X) {y : F} (hy : y ∈ O_Y) :
    gradient (fun x' ↦ φ (WithLp.toLp 2 (x', y))) x =
      (gradient φ (WithLp.toLp 2 (x, y))).fst :=
  (hasGradientAt_slice_fst_of_contDiffOn hO_X hO_Y hcd hx hy).gradient

private lemma hasStrictFDerivAt_slice_fst_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {g : WithLp 2 (E × F) → ℝ} {gx : E → F → E} (y : F)
    (hgrad : ∀ x ∈ Ω, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hcont : ContinuousOn (fun x' ↦ gx x' y) Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    HasStrictFDerivAt (fun u ↦ g (WithLp.toLp 2 (u, y))) (innerSL ℝ (gx x₀ y)) x₀ :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.mono (hΩ.mem_nhds hx₀) fun x' hx' ↦ (hgrad x' hx').hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]))
    ((innerSL ℝ).continuous.continuousAt.comp
      (ContinuousWithinAt.continuousAt (hcont x₀ hx₀) (hΩ.mem_nhds hx₀)))

/-! ### Gradient Outer-Limit Inclusion and Pointwise Gradient Consistency -/

section UnboundedGradConsistency

/-- **Gradient outer-limit inclusion for unbounded entropic regularization**: under
`IsLevelBoundedOn Y g`, `IsCompactExhaustion Y Yμ` with `HasFullMeasureSupport ν (Yμ μ)`
(`ν (Yμ μ) ≠ ⊤`) and `SatisfiesControlledVolume ν Yμ`, dominating functions
`HasGibbsDominatingOnClosed` and `HasGibbsGradDominatingOnClosed`, uniform partial gradient
consistency at `x₀`, and upper semicontinuity of `partialClarkeGradX g` on `Ω ×ˢ Y`,
`gradOuterLimit (entropicUnboundedValueFun ν Yμ gμ) x₀` is nonempty and contained in
`danskinSubdiffHull Y g x₀`. -/
theorem gradOuterLimit_entropicUnboundedValueFun_nonempty_and_subset {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hΩ : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip_x : ∀ x ∈ Ω, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x)
    (hdom : HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀) :
    (gradOuterLimit (entropicUnboundedValueFun ν Yμ gμ) x₀).Nonempty ∧
      gradOuterLimit (entropicUnboundedValueFun ν Yμ gμ) x₀ ⊆ danskinSubdiffHull Y g x₀ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨δ', hδ'_pos, _, hbdd_grad⟩ := isBounded_gradient_entropicUnboundedValueFun
      hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hsm hg_cont hlb hx₀ hΩ hx₀Ω hΩ_sub
      hgrad_unif husc hlip_x hgrad_dom
    obtain ⟨B₀, hB₀⟩ := hbdd_grad.subset_closedBall 0
    set B : ℝ := max B₀ 0
    let μs : ℕ → ℝ := fun k ↦ (δ' / 2) / ((k : ℝ) + 1)
    have hμs_pos : ∀ k, 0 < μs k := fun k ↦ by dsimp [μs]; positivity
    have hμs_lt : ∀ k, μs k < δ' := fun k ↦ by
      dsimp [μs]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hμs_lim : Tendsto μs atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmem_cb : ∀ k, gradient (entropicUnboundedValueFun ν Yμ gμ (μs k)) x₀ ∈
        Metric.closedBall (0 : E) B := fun k ↦ by
      have h1 := hB₀ ⟨x₀, Metric.mem_closedBall_self hδ'_pos.le, μs k, ⟨hμs_pos k, hμs_lt k⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      exact h1.trans (le_max_left _ _)
    obtain ⟨ξ₀, _, φ, hφ, hξ_lim⟩ :=
      (isCompact_closedBall (0 : E) B).tendsto_subseq hmem_cb
    refine ⟨ξ₀, mem_gradOuterLimit_iff.2
      ⟨fun _ ↦ x₀, fun k ↦ μs (φ k), tendsto_const_nhds,
        fun k ↦ hμs_pos (φ k), hμs_lim.comp hφ.tendsto_atTop, hξ_lim⟩⟩
  · intro ξ hξ
    obtain ⟨x, μ, hx_lim, hμ_pos, hμ_lim, hgrad_lim⟩ := mem_gradOuterLimit_iff.1 hξ
    obtain ⟨hS₀_ne, hS₀_comp⟩ :=
      nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb hx₀
    have hclosed_hull : IsClosed (danskinSubdiffHull Y g x₀) :=
      isClosed_danskinSubdiffHull hx₀Ω hS₀_comp husc
        fun y hy ↦ hlip_x x₀ hx₀Ω y (bilevelArgminSet_subset Y g x₀ hy)
    rw [← hclosed_hull.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hex_δy : ∀ y : bilevelArgminSet Y g x₀, ∃ δ > 0,
        ∀ p ∈ Ω ×ˢ Y, dist p (x₀, y.1) < δ →
          partialClarkeGradX g p.1 p.2 ⊆ partialClarkeGradX g x₀ y.1 + Metric.ball 0 (ε / 4) :=
      fun y ↦ isSetUpperSemicontinuousOn_iff.1 husc (x₀, y.1)
        ⟨hx₀Ω, bilevelArgminSet_subset Y g x₀ y.2⟩ (ε / 4) (by positivity)
    choose δy hδy_pos hδy using hex_δy
    obtain ⟨t, ht_cov⟩ := (isCompact_iff_isCompact_univ.1 hS₀_comp).elim_finite_subcover
      (fun y : bilevelArgminSet Y g x₀ ↦ (Subtype.val : bilevelArgminSet Y g x₀ → F) ⁻¹'
        Metric.ball y.1 (δy y))
      (fun y ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
      fun y _ ↦ mem_iUnion.2 ⟨y, Metric.mem_ball_self (hδy_pos y)⟩
    let r : ℕ := Fintype.card t
    let equivFin : Fin r ≃ t := (Fintype.equivFin t).symm
    let yCov : Fin r → F := fun i ↦ (equivFin i).1.1
    let δCov : Fin r → ℝ := fun i ↦ δy (equivFin i).1
    have hyCov_S₀ : ∀ i : Fin r, yCov i ∈ bilevelArgminSet Y g x₀ := fun i ↦ (equivFin i).1.2
    have hδCov_pos : ∀ i : Fin r, 0 < δCov i := fun i ↦ hδy_pos (equivFin i).1
    let Ucov : Set F := ⋃ i : Fin r, Metric.ball (yCov i) (δCov i)
    have hUcov_open : IsOpen Ucov := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hS₀_cov : bilevelArgminSet Y g x₀ ⊆ Ucov := by
      intro y hy
      obtain ⟨y₀, hy₀t, hy_ball⟩ :=
        mem_iUnion₂.1 (ht_cov (mem_univ (⟨y, hy⟩ : bilevelArgminSet Y g x₀)))
      let i : Fin r := equivFin.symm ⟨y₀, hy₀t⟩
      have hi_eq : (equivFin i).1 = y₀ := by simp [i]
      exact mem_iUnion.2 ⟨i, by simpa [yCov, δCov, hi_eq, Subtype.dist_eq] using hy_ball⟩
    obtain ⟨y_rem, hy_rem⟩ := hS₀_ne
    obtain ⟨ζ_rem, hζ_rem_mem⟩ :=
      (hlip_x x₀ hx₀Ω y_rem (bilevelArgminSet_subset Y g x₀ hy_rem)).nonempty_clarkeGradSubdiff
    have hζ_rem_hull : ζ_rem ∈ danskinSubdiffHull Y g x₀ :=
      mem_danskinSubdiffHull_of_mem_partialClarkeGradX hy_rem
        (mem_partialClarkeGradX_iff.2 hζ_rem_mem)
    set M : ℝ := ‖ζ_rem‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    let Z : Set F := Y \ Ucov
    have hZ_closed : IsClosed Z := hY_closed.sdiff hUcov_open
    have hZ_sub : Z ⊆ Y \ bilevelArgminSet Y g x₀ := Set.sdiff_subset_sdiff_right hS₀_cov
    have hrem_int_lim := tendsto_setIntegral_entropicUnboundedGibbs_zero hO_X hO_Y hY_ne
      hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀ hdom hZ_closed hZ_sub
    have hrem_grad_lim := tendsto_setIntegral_entropicUnboundedGibbs_grad_zero hO_X hO_Y hY_ne
      hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀ hΩ hx₀Ω hΩ_sub
      hgrad_unif husc hlip_x hgrad_dom hZ_closed hZ_sub
    obtain ⟨H, hH_int, hH_ev⟩ :=
      (hasGibbsGradDominatingOnClosed_iff.1 hgrad_dom) Z hZ_closed hZ_sub
    obtain ⟨h, hh_int, hh_ev⟩ := (hasGibbsDominatingOnClosed_iff.1 hdom) Z hZ_closed hZ_sub
    obtain ⟨U_H, hU_H, V_H, hV_H, hH_ub⟩ := eventually_prod_iff.1 hH_ev
    obtain ⟨U_h, hU_h, V_h, hV_h, hh_ub⟩ := eventually_prod_iff.1 hh_ev
    obtain ⟨r_H, hr_H_pos, hr_H_sub⟩ := Metric.mem_nhds_iff.1 hU_H
    obtain ⟨δ_H, hδ_H_pos, hδ_H_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_H
    obtain ⟨r_h, hr_h_pos, hr_h_sub⟩ := Metric.mem_nhds_iff.1 hU_h
    obtain ⟨δ_h, hδ_h_pos, hδ_h_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_h
    obtain ⟨U_1, hU_1, V_1, hV_1, hrem_int_ub⟩ := eventually_prod_iff.1 <|
      hrem_int_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (8 * (M + 1)) by positivity))
    obtain ⟨U_2, hU_2, V_2, hV_2, hrem_grad_ub⟩ := eventually_prod_iff.1 <|
      hrem_grad_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
    obtain ⟨r_1, hr_1_pos, hr_1_sub⟩ := Metric.mem_nhds_iff.1 hU_1
    obtain ⟨δ_1, hδ_1_pos, hδ_1_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_1
    obtain ⟨r_2, hr_2_pos, hr_2_sub⟩ := Metric.mem_nhds_iff.1 hU_2
    obtain ⟨δ_2, hδ_2_pos, hδ_2_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_2
    obtain ⟨rΩ, hrΩ_pos, hrΩ_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
    obtain ⟨r_g, hr_g_pos, δ_g, hδ_g_pos, hg_unif_eps⟩ := hgrad_unif (ε / 4) (by positivity)
    let δ_cov_min : ℝ := if hne : (Finset.univ : Finset (Fin r)).Nonempty then
      (Finset.univ : Finset (Fin r)).inf' hne δCov else 1
    have hδ_cov_pos : 0 < δ_cov_min := by
      dsimp only [δ_cov_min]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδCov_pos i
      · exact zero_lt_one
    let r_dom : ℝ := min r_H r_h
    let δ_dom : ℝ := min δ_H δ_h
    have hr_dom_pos : 0 < r_dom := lt_min hr_H_pos hr_h_pos
    have hδ_dom_pos : 0 < δ_dom := lt_min hδ_H_pos hδ_h_pos
    let r_fin : ℝ := min rΩ (min r_dom (min r_1 (min r_2 (min r_g δ_cov_min))))
    let δ_fin : ℝ := min δ_dom (min δ_1 (min δ_2 δ_g))
    have hr_fin_pos : 0 < r_fin := lt_min hrΩ_pos
      (lt_min hr_dom_pos (lt_min hr_1_pos (lt_min hr_2_pos (lt_min hr_g_pos hδ_cov_pos))))
    have hδ_fin_pos : 0 < δ_fin := lt_min hδ_dom_pos (lt_min hδ_1_pos (lt_min hδ_2_pos hδ_g_pos))
    obtain ⟨N, hN⟩ := eventually_atTop.1 <|
      ((hx_lim.eventually (Metric.ball_mem_nhds x₀ hr_fin_pos)).and
        (hμ_lim.eventually (Iio_mem_nhds hδ_fin_pos))).and
        (hgrad_lim.eventually (Metric.ball_mem_nhds ξ (by positivity : (0 : ℝ) < ε / 4)))
    let xk : E := x N
    let μk : ℝ := μ N
    have hxk_ball : xk ∈ Metric.ball x₀ r_fin := (hN N le_rfl).1.1
    have hμk_pos : 0 < μk := hμ_pos N
    have hμk_lt : μk < δ_fin := (hN N le_rfl).1.2
    have hgrad_close : dist (gradient (entropicUnboundedValueFun ν Yμ gμ μk) xk) ξ < ε / 4 :=
      (hN N le_rfl).2
    have hxk_Ω : xk ∈ Ω := hrΩ_sub (Metric.ball_subset_ball (min_le_left _ _) hxk_ball)
    have hxk_O : xk ∈ O_X := hΩ_sub hxk_Ω
    let C_i : Fin r → Set E := fun i ↦ partialClarkeGradX g x₀ (yCov i)
    have hC_closed : ∀ i : Fin r, IsClosed (C_i i) := fun i ↦ by
      rw [show C_i i = VariationalAnalysis.clarkeGradSubdiff
          (fun x' ↦ g (WithLp.toLp 2 (x', yCov i))) x₀ from
        Set.ext fun _ ↦ mem_partialClarkeGradX_iff]
      exact VariationalAnalysis.isClosed_clarkeGradSubdiff _ x₀
    have hC_conv : ∀ i : Fin r, Convex ℝ (C_i i) := fun i ↦ by
      rw [show C_i i = VariationalAnalysis.clarkeGradSubdiff
          (fun x' ↦ g (WithLp.toLp 2 (x', yCov i))) x₀ from
        Set.ext fun _ ↦ mem_partialClarkeGradX_iff]
      exact VariationalAnalysis.convex_clarkeGradSubdiff _ x₀
    have hC_ne : ∀ i : Fin r, (C_i i).Nonempty := fun i ↦
      let ⟨ζ, hζ⟩ := (hlip_x x₀ hx₀Ω (yCov i)
        (bilevelArgminSet_subset Y g x₀ (hyCov_S₀ i))).nonempty_clarkeGradSubdiff
      ⟨ζ, mem_partialClarkeGradX_iff.2 hζ⟩
    classical
    let recFk : ℕ → F → E := Nat.rec (fun _ ↦ ζ_rem) fun m prev y ↦
      if hm : m < r then
        if y ∈ Metric.ball (yCov ⟨m, hm⟩) (δCov ⟨m, hm⟩) then
          Metric.nearestPointProj (C_i ⟨m, hm⟩)
            ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst)
        else prev y
      else prev y
    let fk : F → E := recFk r
    have hfk_hull : ∀ y : F, fk y ∈ danskinSubdiffHull Y g x₀ := by
      suffices h : ∀ m : ℕ, ∀ y : F, recFk m y ∈ danskinSubdiffHull Y g x₀ from h r
      intro m
      induction m with
      | zero => intro _; dsimp only [recFk]; exact hζ_rem_hull
      | succ m ih =>
          intro y; dsimp only [recFk]; split_ifs with hm hy_ball
          · exact mem_danskinSubdiffHull_of_mem_partialClarkeGradX (hyCov_S₀ ⟨m, hm⟩)
              (Metric.nearestPointProj_mem
                (Metric.metricProjSet_nonempty (hC_ne ⟨m, hm⟩) (hC_closed ⟨m, hm⟩) _))
          · exact ih y
          · exact ih y
    have hYμk_comp : IsCompact (Yμ μk) := (isCompactExhaustion_iff.1 hexh).1 μk hμk_pos
    have hYμk_sub : Yμ μk ⊆ Y := (isCompactExhaustion_iff.1 hexh).2.1 μk hμk_pos
    have hYμk_meas : MeasurableSet (Yμ μk) := hYμk_comp.isClosed.measurableSet
    have hgμ_cd := hsm.contDiffOn hμk_pos
    have hgrad_cont : ContinuousOn (gradient (gμ μk)) (prodLpSet O_X O_Y) :=
      continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
    have hslice_cont : ContinuousOn (fun y : F ↦
        (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) (Yμ μk) :=
      continuous_prodLp_fst.comp_continuousOn <|
        hgrad_cont.comp (continuous_toLp_prod.comp
          (continuous_const.prodMk continuous_id)).continuousOn
          fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO (hYμk_sub hy)⟩
    have hfk_meas : AEStronglyMeasurable fk (ν.restrict (Yμ μk)) := by
      suffices h : ∀ m : ℕ, AEStronglyMeasurable (recFk m) (ν.restrict (Yμ μk)) from h r
      intro m
      induction m with
      | zero => dsimp only [recFk]; exact aestronglyMeasurable_const
      | succ m ih =>
          dsimp only [recFk]; split_ifs with hm
          · have hproj_cont : ContinuousOn (fun y : F ↦
                Metric.nearestPointProj (C_i ⟨m, hm⟩)
                  ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst)) (Yμ μk) := fun y hy ↦
              (Metric.continuousAt_nearestPointProj (hC_ne ⟨m, hm⟩) (hC_closed ⟨m, hm⟩)
                (by
                  rw [Metric.unpSet_eq_univ_of_isClosed_convex (hC_ne ⟨m, hm⟩)
                    (hC_closed ⟨m, hm⟩) (hC_conv ⟨m, hm⟩)]
                  exact mem_univ _)).continuousWithinAt.comp
                (hslice_cont y hy) (mapsTo_univ _ _)
            have hproj_meas : AEStronglyMeasurable (fun y : F ↦
                Metric.nearestPointProj (C_i ⟨m, hm⟩)
                  ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst))
                (ν.restrict (Yμ μk)) :=
              hproj_cont.aestronglyMeasurable_of_subset_isCompact hYμk_comp hYμk_meas Subset.rfl
            have hball_meas : MeasurableSet (Metric.ball (yCov ⟨m, hm⟩) (δCov ⟨m, hm⟩)) :=
              Metric.isOpen_ball.measurableSet
            have hpiece := AEStronglyMeasurable.piecewise hball_meas.nullMeasurableSet
              (hproj_meas.mono_measure Measure.restrict_le_self)
              (ih.mono_measure Measure.restrict_le_self)
            refine hpiece.congr (Eventually.of_forall fun y ↦ ?_)
            dsimp only [Set.piecewise]
          · exact ih
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ μk (WithLp.toLp 2 (xk, y))) (Yμ μk) :=
      hgμ_cd.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO (hYμk_sub hy)⟩
    let αk : F → ℝ := entropicUnboundedGibbs ν Yμ gμ μk xk
    have hαk_nn : ∀ y : F, 0 ≤ αk y :=
      entropicCompactGibbs_nonneg hYμk_comp (hYμ_supp μk hμk_pos).measure_pos
        (hν μk hμk_pos) hμk_pos hgμ_slice
    have hαk_cont : ContinuousOn αk (Yμ μk) :=
      (continuousOn_entropicCompactGibbs hO_X hYμk_comp (hYμk_sub.trans hYO)
        (hYμ_supp μk hμk_pos).measure_pos (hν μk hμk_pos) hμk_pos hgμ_cd).comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxk_O, hy⟩
    have hαk_int : IntegrableOn αk (Yμ μk) ν :=
      hαk_cont.integrableOn_of_subset_isCompact hYμk_comp hYμk_meas Subset.rfl (hν μk hμk_pos)
    have hαk_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (αk y)) (ν.restrict (Yμ μk)) :=
      hαk_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hαk_int_one : ∫ y in Yμ μk, αk y ∂ν = 1 :=
      integral_entropicCompactGibbs_eq_one hYμk_comp (hYμ_supp μk hμk_pos).measure_pos
        (hν μk hμk_pos) hμk_pos hgμ_slice
    let ℙk : Measure F := (ν.restrict (Yμ μk)).withDensity (fun y ↦ ENNReal.ofReal (αk y))
    have hℙk_univ : ℙk Set.univ = 1 := by
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hαk_int (Eventually.of_forall hαk_nn),
        hαk_int_one, ENNReal.ofReal_one]
    have : IsProbabilityMeasure ℙk := ⟨hℙk_univ⟩
    let ξk : E := ∫ y in Yμ μk, αk y • fk y ∂ν
    have hξk_eq : ξk = ∫ y, fk y ∂ℙk := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hαk_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) fk]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hαk_nn y)])
    obtain ⟨B_fk, hB_fk⟩ :=
      (isCompact_danskinSubdiffHull hx₀Ω hS₀_comp husc
        fun y hy ↦ hlip_x x₀ hx₀Ω y (bilevelArgminSet_subset Y g x₀ hy)
        ).isBounded.subset_closedBall 0
    set M_fk : ℝ := max B_fk 0
    have hfk_norm : ∀ y : F, ‖fk y‖ ≤ M_fk := fun y ↦ by
      have h1 := hB_fk (hfk_hull y)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    obtain ⟨y_α, _, hy_α⟩ :=
      hYμk_comp.exists_isMaxOn (hYμ_supp μk hμk_pos).1 hαk_cont.norm
    have hα_fk_int : IntegrableOn (fun y ↦ αk y • fk y) (Yμ μk) ν := by
      refine IntegrableOn.of_bound (lt_top_iff_ne_top.2 (hν μk hμk_pos))
        (hαk_int.aestronglyMeasurable.smul hfk_meas) (‖αk y_α‖ * M_fk)
        ((ae_restrict_iff' hYμk_meas).2 (Eventually.of_forall fun y hy ↦ ?_))
      rw [norm_smul]
      exact mul_le_mul (hy_α hy) (hfk_norm y) (norm_nonneg _) (norm_nonneg _)
    have hfk_int_ℙk : Integrable fk ℙk := by
      rw [MeasureTheory.integrable_withDensity_iff_integrable_smul₀' hαk_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hα_fk_int.congr_fun (fun y _ ↦ by rw [ENNReal.toReal_ofReal (hαk_nn y)]) hYμk_meas
    have hξk_mem : ξk ∈ danskinSubdiffHull Y g x₀ := by
      rw [hξk_eq]
      exact Convex.integral_mem (convex_danskinSubdiffHull Y g x₀) hclosed_hull
        (Eventually.of_forall hfk_hull) hfk_int_ℙk
    refine ⟨ξk, hξk_mem, ?_⟩
    let diffVec : F → E := fun y ↦ (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst - fk y
    have hdiff_int : IntegrableOn (fun y ↦ αk y • diffVec y) (Yμ μk) ν := by
      have h1 : IntegrableOn (fun y ↦ αk y •
          (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) (Yμ μk) ν :=
        (hαk_cont.smul hslice_cont).integrableOn_of_subset_isCompact
          hYμk_comp hYμk_meas Subset.rfl (hν μk hμk_pos)
      have hsub : IntegrableOn (fun y ↦
          αk y • (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst - αk y • fk y) (Yμ μk) ν :=
        h1.sub hα_fk_int
      simpa only [diffVec, smul_sub] using hsub
    have hgrad_sub_eq : gradient (entropicUnboundedValueFun ν Yμ gμ μk) xk - ξk =
        ∫ y in Yμ μk, αk y • diffVec y ∂ν := by
      rw [gradient_entropicUnboundedValueFun hO_X hO_Y hYμk_comp (hYμk_sub.trans hYO)
        (hYμ_supp μk hμk_pos).measure_pos (hν μk hμk_pos) hμk_pos hgμ_cd hxk_O]
      have h1 : IntegrableOn (fun y ↦ αk y •
          (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) (Yμ μk) ν :=
        (hαk_cont.smul hslice_cont).integrableOn_of_subset_isCompact
          hYμk_comp hYμk_meas Subset.rfl (hν μk hμk_pos)
      rw [← integral_sub h1 hα_fk_int]
      refine setIntegral_congr_fun hYμk_meas fun y _ ↦ ?_
      simp [αk, diffVec, smul_sub]
    have hYU_meas : MeasurableSet (Yμ μk ∩ Ucov) := hYμk_meas.inter hUcov_open.measurableSet
    have hYrem_meas : MeasurableSet (Yμ μk \ Ucov) :=
      hYμk_meas.diff hUcov_open.measurableSet
    have hY_split : Yμ μk = (Yμ μk ∩ Ucov) ∪ (Yμ μk \ Ucov) :=
      (Set.inter_union_sdiff (Yμ μk) Ucov).symm
    have hdisj : Disjoint (Yμ μk ∩ Ucov) (Yμ μk \ Ucov) := disjoint_inf_sdiff
    have hcov_pt : ∀ y ∈ Yμ μk ∩ Ucov, ‖diffVec y‖ < 2 * ε / 4 := by
      rintro y ⟨hyYμ, hyU⟩
      obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 hyU
      let hitSet : Finset (Fin r) :=
        Finset.univ.filter fun i ↦ y ∈ Metric.ball (yCov i) (δCov i)
      have hhit_ne : hitSet.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hi₁⟩⟩
      let i₀ : Fin r := hitSet.max' hhit_ne
      have hy_ball₀ : y ∈ Metric.ball (yCov i₀) (δCov i₀) :=
        (Finset.mem_filter.1 (Finset.max'_mem hitSet hhit_ne)).2
      have hfk_eq_proj : fk y = Metric.nearestPointProj (C_i i₀)
          ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) := by
        have hstep : ∀ d : ℕ, recFk (i₀.1 + 1 + d) y = Metric.nearestPointProj (C_i i₀)
            ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) := by
          intro d
          induction d with
          | zero =>
              dsimp only [recFk]; rw [dite_eq_left i₀.2, ite_eq_left hy_ball₀]
          | succ d ih =>
              rw [show i₀.1 + 1 + (d + 1) = (i₀.1 + 1 + d) + 1 by ring]
              dsimp only [recFk]; split_ifs with hm hyb
              · exfalso
                have hle : (⟨i₀.1 + 1 + d, hm⟩ : Fin r) ≤ i₀ :=
                  Finset.le_max' hitSet ⟨i₀.1 + 1 + d, hm⟩
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyb⟩)
                exact Nat.not_lt_of_ge hle (by simp; omega)
              · exact ih
              · exact ih
        have h := hstep (r - (i₀.1 + 1))
        have hsum : i₀.1 + 1 + (r - (i₀.1 + 1)) = r := by omega
        rwa [hsum] at h
      have hxk_g : xk ∈ Metric.ball x₀ r_g := Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) hxk_ball
      have hμk_g : μk ∈ Ioo 0 δ_g := ⟨hμk_pos,
        hμk_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
      obtain ⟨ζ, hζ, hd_ζ⟩ := hg_unif_eps xk hxk_g μk hμk_g y (hYμk_sub hyYμ)
      rw [gradient_slice_fst_eq hO_X hO_Y hgμ_cd hxk_O (hYO (hYμk_sub hyYμ))] at hd_ζ
      have hd_pair : dist (xk, y) (x₀, yCov i₀) < δCov i₀ := by
        rw [Prod.dist_eq]
        have hx_lt : dist xk x₀ < δCov i₀ := by
          have h1 : dist xk x₀ < δ_cov_min := hxk_ball.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
          have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
          have h2 : δ_cov_min ≤ δCov i₀ := by
            dsimp only [δ_cov_min]; rw [dite_eq_left hne]
            exact Finset.inf'_le δCov (Finset.mem_univ i₀)
          exact h1.trans_le h2
        exact max_lt hx_lt hy_ball₀
      obtain ⟨η, hη, b, hb, heq⟩ :=
        hδy (equivFin i₀).1 (xk, y) ⟨hxk_Ω, hYμk_sub hyYμ⟩ hd_pair hζ
      have hb_norm : dist ζ η < ε / 4 := by
        rw [← heq, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_ball, dist_zero_right] using hb
      have hd_η : dist ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) η < 2 * ε / 4 := by
        linarith [dist_triangle ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) ζ η]
      have hproj_dist : dist ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) (fk y) =
          Metric.infDist ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) (C_i i₀) := by
        rw [hfk_eq_proj]
        exact Metric.dist_nearestPointProj
          (Metric.metricProjSet_nonempty (hC_ne i₀) (hC_closed i₀) _)
      dsimp only [diffVec]; rw [← dist_eq_norm, hproj_dist]
      exact (Metric.infDist_le_dist_of_mem hη).trans_lt hd_η
    have hint_YU_le : ∫ y in Yμ μk ∩ Ucov, αk y ∂ν ≤ 1 := by
      calc ∫ y in Yμ μk ∩ Ucov, αk y ∂ν ≤ ∫ y in Yμ μk, αk y ∂ν :=
            setIntegral_mono_set hαk_int (Eventually.of_forall hαk_nn)
              inter_subset_left.eventuallySubset
        _ = 1 := hαk_int_one
    have hpart1 : ‖∫ y in Yμ μk ∩ Ucov, αk y • diffVec y ∂ν‖ ≤ 2 * ε / 4 := by
      calc ‖∫ y in Yμ μk ∩ Ucov, αk y • diffVec y ∂ν‖
          ≤ ∫ y in Yμ μk ∩ Ucov, ‖αk y • diffVec y‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Yμ μk ∩ Ucov, αk y * (2 * ε / 4) ∂ν := by
            refine setIntegral_mono_on (hdiff_int.mono_set inter_subset_left).norm
              ((hαk_int.mono_set inter_subset_left).mul_const _) hYU_meas fun y hy ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hαk_nn y)]
            exact mul_le_mul_of_nonneg_left (hcov_pt y hy).le (hαk_nn y)
        _ = (∫ y in Yμ μk ∩ Ucov, αk y ∂ν) * (2 * ε / 4) := integral_mul_const _ _
        _ ≤ 1 * (2 * ε / 4) := mul_le_mul_of_nonneg_right hint_YU_le (by positivity)
        _ = 2 * ε / 4 := one_mul _
    have hrem_fk : ∀ y ∈ Yμ μk \ Ucov, fk y = ζ_rem := by
      intro y hy
      have hy_notU : y ∉ Ucov := hy.2
      suffices h : ∀ m : ℕ, recFk m y = ζ_rem from h r
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          dsimp only [recFk]; split_ifs with hm hyb
          · exfalso; exact hy_notU (mem_iUnion.2 ⟨⟨m, hm⟩, hyb⟩)
          · exact ih
          · exact ih
    have hxk_H : U_H xk := hr_H_sub (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hxk_ball)
    have hμk_H : V_H μk := hδ_H_sub ⟨hμk_pos,
      hμk_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hxk_h : U_h xk := hr_h_sub (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hxk_ball)
    have hμk_h : V_h μk := hδ_h_sub ⟨hμk_pos,
      hμk_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hrem_int1 :
        ∫ y in Yμ μk \ Ucov, αk y *
          ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ ∂ν < ε / 8 := by
      have hxk_2 : U_2 xk := hr_2_sub (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) hxk_ball)
      have hμk_2 : V_2 μk := hδ_2_sub ⟨hμk_pos,
        hμk_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
      have hprod_Z : IntegrableOn (fun y ↦
          αk y * ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖) Z ν := by
        have hgμ_sliceZ : ContinuousOn (fun y : F ↦ gμ μk (WithLp.toLp 2 (xk, y))) Z :=
          hgμ_cd.continuousOn.comp
            (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
            fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO (hZ_sub hy).1⟩
        have hαZ : ContinuousOn αk Z :=
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hgμ_sliceZ)).div_const _
        have hgZ : ContinuousOn (fun y ↦
            ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖) Z :=
          (continuous_prodLp_fst.comp_continuousOn <|
            hgrad_cont.comp (continuous_toLp_prod.comp
              (continuous_const.prodMk continuous_id)).continuousOn
              fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO (hZ_sub hy).1⟩).norm
        have hprod_cont : ContinuousOn (fun y ↦
            αk y * ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖) Z := hαZ.mul hgZ
        refine hH_int.mono' (hprod_cont.aestronglyMeasurable hZ_closed.measurableSet)
          ((ae_restrict_iff' hZ_closed.measurableSet).2 (Eventually.of_forall fun y hyZ ↦ ?_))
        rw [Real.norm_of_nonneg (mul_nonneg (hαk_nn y) (norm_nonneg _))]
        exact hH_ub hxk_H hμk_H y hyZ
      calc ∫ y in Yμ μk \ Ucov, αk y *
            ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ ∂ν
          ≤ ∫ y in Z, αk y * ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ ∂ν :=
              setIntegral_mono_set hprod_Z
                (Eventually.of_forall fun y ↦ mul_nonneg (hαk_nn y) (norm_nonneg _))
                (Set.sdiff_subset_sdiff_left hYμk_sub).eventuallySubset
        _ < ε / 8 := hrem_grad_ub hxk_2 hμk_2
    have hrem_int2 : ∫ y in Yμ μk \ Ucov, αk y ∂ν < ε / (8 * (M + 1)) := by
      have hxk_1 : U_1 xk := hr_1_sub (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hxk_ball)
      have hμk_1 : V_1 μk := hδ_1_sub ⟨hμk_pos,
        hμk_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hα_Z : IntegrableOn αk Z ν := by
        have hgμ_sliceZ : ContinuousOn (fun y : F ↦ gμ μk (WithLp.toLp 2 (xk, y))) Z :=
          hgμ_cd.continuousOn.comp
            (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
            fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO (hZ_sub hy).1⟩
        have hαZ : ContinuousOn αk Z :=
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hgμ_sliceZ)).div_const _
        refine hh_int.mono' (hαZ.aestronglyMeasurable hZ_closed.measurableSet)
          ((ae_restrict_iff' hZ_closed.measurableSet).2 (Eventually.of_forall fun y hyZ ↦ ?_))
        rw [Real.norm_of_nonneg (hαk_nn y)]
        exact hh_ub hxk_h hμk_h y hyZ
      calc ∫ y in Yμ μk \ Ucov, αk y ∂ν
          ≤ ∫ y in Z, αk y ∂ν :=
              setIntegral_mono_set hα_Z (Eventually.of_forall hαk_nn)
                (Set.sdiff_subset_sdiff_left hYμk_sub).eventuallySubset
        _ < ε / (8 * (M + 1)) := hrem_int_ub hxk_1 hμk_1
    have hpart2 : ‖∫ y in Yμ μk \ Ucov, αk y • diffVec y ∂ν‖ < ε / 4 := by
      have hprod_sub : IntegrableOn (fun y ↦
          αk y * ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖) (Yμ μk \ Ucov) ν :=
        ((hαk_cont.mul hslice_cont.norm).integrableOn_of_subset_isCompact
          hYμk_comp hYμk_meas Subset.rfl (hν μk hμk_pos)).mono_set Set.sdiff_subset
      calc ‖∫ y in Yμ μk \ Ucov, αk y • diffVec y ∂ν‖
          ≤ ∫ y in Yμ μk \ Ucov, ‖αk y • diffVec y‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Yμ μk \ Ucov,
              (αk y * ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ + αk y * M) ∂ν := by
            refine setIntegral_mono_on (hdiff_int.mono_set Set.sdiff_subset).norm
              (hprod_sub.add ((hαk_int.mono_set Set.sdiff_subset).mul_const M))
              hYrem_meas fun y hy ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hαk_nn y), ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (hαk_nn y)
            dsimp only [diffVec]; rw [hrem_fk y hy]
            exact norm_sub_le _ _
        _ = (∫ y in Yμ μk \ Ucov, αk y * ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ ∂ν) +
              (∫ y in Yμ μk \ Ucov, αk y ∂ν) * M := by
            rw [integral_add hprod_sub ((hαk_int.mono_set Set.sdiff_subset).mul_const M),
              integral_mul_const]
        _ < ε / 8 + (ε / (8 * (M + 1))) * M :=
            add_lt_add_of_lt_of_le hrem_int1
              (mul_le_mul_of_nonneg_right hrem_int2.le hM_nn)
        _ < ε / 4 := by
            rw [div_mul_eq_mul_div]
            have h1 : ε * M / (8 * (M + 1)) < ε / 8 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            linarith
    have hdist_xk_ξk :
        dist (gradient (entropicUnboundedValueFun ν Yμ gμ μk) xk) ξk < 3 * ε / 4 := by
      rw [dist_eq_norm, hgrad_sub_eq, hY_split, setIntegral_union hdisj hYrem_meas
        (hdiff_int.mono_set inter_subset_left) (hdiff_int.mono_set Set.sdiff_subset)]
      calc ‖(∫ y in Yμ μk ∩ Ucov, αk y • diffVec y ∂ν) + ∫ y in Yμ μk \ Ucov, αk y • diffVec y ∂ν‖
          ≤ ‖∫ y in Yμ μk ∩ Ucov, αk y • diffVec y ∂ν‖ +
              ‖∫ y in Yμ μk \ Ucov, αk y • diffVec y ∂ν‖ := norm_add_le _ _
        _ < 2 * ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hpart1 hpart2
        _ = 3 * ε / 4 := by ring
    linarith [dist_triangle ξ (gradient (entropicUnboundedValueFun ν Yμ gμ μk) xk) ξk,
      dist_comm ξ (gradient (entropicUnboundedValueFun ν Yμ gμ μk) xk)]

/-- **Theorem 4.23(a) (`\label{cor:gradconsistency_integral_noncompact}`, smooth case)**:
if `g(·, y)` has jointly continuous Fréchet gradient `gx` on `Ω ×ˢ Y`, then
`entropicUnboundedValueFun ν Yμ gμ` is gradient consistent at `x₀ ∈ Ω`. -/
theorem isGradientConsistentAt_entropicUnboundedValueFun_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hYO : Y ⊆ O_Y) (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hΩ : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (hdom : HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) :
    IsGradientConsistentAt (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) x₀ := by
  have hg_ΩY : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)) :=
    hg_cont.mono (image_mono (prod_mono hΩ_sub Subset.rfl))
  have husc := isSetUpperSemicontinuousOn_partialClarkeGradX_of_hasGradientAt hΩ hgrad hgx_cont
  have hlip_x : ∀ x ∈ Ω, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x :=
    fun x hx y hy ↦ by
      have hstrict := hasStrictFDerivAt_slice_fst_of_hasGradientAt hΩ y
        (fun x' hx' ↦ hgrad x' hx' y hy)
        (hgx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x' hx' ↦ ⟨hx', hy⟩) hx
      obtain ⟨K, U, hU, hlip⟩ := hstrict.exists_lipschitzOnWith
      exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨U, hU, hlip⟩⟩
  obtain ⟨hne, hsub⟩ := gradOuterLimit_entropicUnboundedValueFun_nonempty_and_subset
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀
    hΩ hx₀Ω hΩ_sub hgrad_unif husc hlip_x hdom hgrad_dom
  have hdanskin := (danskin_noncompact_of_hasGradientAt
    hY_ne hY_closed hΩ hx₀Ω hg_ΩY hlb hgrad hgx_cont).2.2.2.2
  exact ⟨hne, hsub.trans hdanskin.symm.subset⟩

/-- **Theorem 4.23(b) (`\label{cor:gradconsistency_integral_noncompact}`, weakly concave case)**:
if `g(·, y)` is `ρ`-weakly concave on open convex `Ω` for all `y ∈ Y`, then
`entropicUnboundedValueFun ν Yμ gμ` is gradient consistent at `x₀ ∈ Ω`. -/
theorem isGradientConsistentAt_entropicUnboundedValueFun_of_isWeaklyConcaveOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ρ : ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hYO : Y ⊆ O_Y) (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (hdom : HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsGradientConsistentAt (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) x₀ := by
  have hg_ΩY : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)) :=
    hg_cont.mono (image_mono (prod_mono hΩ_sub Subset.rfl))
  have husc := isSetUpperSemicontinuousOn_partialClarkeGradX_of_isWeaklyConcaveOn hΩ hg_ΩY hwc
  have hlip_x : ∀ x ∈ Ω, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x :=
    fun x hx y hy ↦ by
      have hcvx : ConvexOn ℝ Ω (fun x' ↦ -g (WithLp.toLp 2 (x', y)) + (ρ / 2) * ‖x'‖ ^ 2) :=
        NonsmoothOptimization.isWeaklyConcaveOn_iff.1 (hwc y hy)
      have hcont_y : ContinuousOn (fun x' ↦ g (WithLp.toLp 2 (x', y))) Ω :=
        hg_ΩY.comp (continuous_toLp_prod.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun x' hx' ↦ ⟨(x', y), ⟨hx', hy⟩, rfl⟩
      have hlip_q : LocallyLipschitzOn Ω
          (fun x' ↦ -g (WithLp.toLp 2 (x', y)) + (ρ / 2) * ‖x'‖ ^ 2) :=
        ((hcvx.continuousOn_tfae hΩ ⟨x, hx⟩).out 2 1).mp
          (hcont_y.neg.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn)
      obtain ⟨K, U, hU, hK⟩ := hlip_q hx
      rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx)] at hU
      obtain ⟨Kq, Uq, hUq, hKq⟩ := (hasStrictFDerivAt_half_mul_norm_sq ρ x).exists_lipschitzOnWith
      refine ⟨((Kq + K : ℝ≥0) : ℝ),
        VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
          ⟨U ∩ Uq, Filter.inter_mem hU hUq, ?_⟩⟩
      have heq : (fun x' ↦ g (WithLp.toLp 2 (x', y))) =
          (fun x' ↦ (ρ / 2) * ‖x'‖ ^ 2 - (-g (WithLp.toLp 2 (x', y)) + (ρ / 2) * ‖x'‖ ^ 2)) := by
        ext x'; ring
      rw [heq]
      exact (hKq.mono inter_subset_right).sub (hK.mono inter_subset_left)
  obtain ⟨hne, hsub⟩ := gradOuterLimit_entropicUnboundedValueFun_nonempty_and_subset
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀
    hΩ hx₀Ω hΩ_sub hgrad_unif husc hlip_x hdom hgrad_dom
  have hdanskin := clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds
    hY_ne hY_closed (hΩ.mem_nhds hx₀Ω) hΩ_conv hg_ΩY hlb hwc
  exact ⟨hne, hsub.trans hdanskin.2.symm.subset⟩

/-- **Theorem 4.23(c) (`\label{cor:gradconsistency_integral_noncompact}`, jointly convex case,
making §1's `Convex ℝ Y` standing hypothesis at `smoothing_bilevel.tex:527` explicit)**: if `Y` is
convex, `g` is globally jointly convex, and the partial differentiation formula holds at active
`y ∈ bilevelArgminSet Y g x₀`, then `entropicUnboundedValueFun ν Yμ gμ` is gradient consistent at
`x₀ ∈ O_X`. -/
theorem isGradientConsistentAt_entropicUnboundedValueFun_of_convexOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) (hYO : Y ⊆ O_Y) (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (hdom : HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    IsGradientConsistentAt (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) x₀ := by
  have hg_cont : Continuous g := hg_conv.locallyLipschitz.continuous
  have husc := isSetUpperSemicontinuousOn_partialClarkeGradX_of_convexOn O_X Y hg_conv
  have hlip_x : ∀ x ∈ O_X, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x :=
    fun x _ y _ ↦ by
      obtain ⟨K, U, hU, hK⟩ := hg_conv.locallyLipschitz (WithLp.toLp 2 (x, y))
      let slice : E → WithLp 2 (E × F) := fun x' ↦ WithLp.toLp 2 (x', y)
      have hslice_lip : LipschitzWith 1 slice := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        have hsub : slice x₁ - slice x₂ = WithLp.toLp 2 (x₁ - x₂, (0 : F)) := by
          apply WithLp.ofLp_injective 2; ext <;> simp [slice]
        rw [NNReal.coe_one, one_mul, dist_eq_norm, hsub, WithLp.norm_toLp_fst, ← dist_eq_norm]
      refine ⟨((K * 1 : ℝ≥0) : ℝ),
        VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
          ⟨slice ⁻¹' U, hslice_lip.continuous.continuousAt.preimage_mem_nhds hU,
            hK.comp hslice_lip.lipschitzOnWith (mapsTo_preimage slice U)⟩⟩
  obtain ⟨hne, hsub⟩ := gradOuterLimit_entropicUnboundedValueFun_nonempty_and_subset
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont.continuousOn hunif hlb hx₀
    hO_X hx₀ Subset.rfl hgrad_unif husc hlip_x hdom hgrad_dom
  have hdanskin := danskin_convex_of_partialClarkeFormula hY_ne hY_closed hY_conv hg_conv hlb hpart
  exact ⟨hne, hsub.trans hdanskin.2.2.2.symm.subset⟩

end UnboundedGradConsistency

end Papers.arxiv_2401_17852
