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

public import Papers.arxiv_2401_17852.DanskinNoncompactAndConvex
public import Papers.arxiv_2401_17852.EntropicCompactConcentration

import PaperLib.Geometry.Euclidean.MedialAxis
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Gradient Consistency of Entropic Regularization for Compact Constraint Sets

Section 4.1 gradient outer-limit inclusion and
pointwise / domain-level gradient consistency of
`entropicCompactValueFun`:

1. `gradOuterLimit_entropicCompactValueFun_nonempty_and_subset`:
   `∅ ≠ limsup_{x → x₀, μ ↘ 0} ∇ v_μ^{ent}(x) ⊆ co ⋃_{y ∈ S(x₀)} ∂_x g(x₀, y)`.
2. `isGradientConsistentAt_entropicCompactValueFun_of_{hasGradientAt,isWeaklyConcaveOn,convexOn}`
   and their domain-level counterparts `isGradientConsistentOn_entropicCompactValueFun_of_*`
   (making §1's `Convex ℝ Y` standing hypothesis explicit).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 3. Gradient Outer-Limit Inclusion and Gradient Consistency -/

section EntropicCompactGradConsistency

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

/-- **Gradient outer-limit inclusion for compact entropic regularization**: under compact
`Y ⊆ O_Y` with `HasFullMeasureSupport ν Y` (`ν Y ≠ ⊤`), uniform smooth approximation `gμ → g`,
uniform partial gradient consistency at `x₀`, and upper semicontinuity of `partialClarkeGradX g` on
`Ω ×ˢ Y`, `gradOuterLimit (entropicCompactValueFun ν Y gμ) x₀` is nonempty and contained in
`danskinSubdiffHull Y g x₀`. -/
theorem gradOuterLimit_entropicCompactValueFun_nonempty_and_subset {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hΩ : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip_x : ∀ x ∈ Ω, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x) :
    (gradOuterLimit (entropicCompactValueFun ν Y gμ) x₀).Nonempty ∧
      gradOuterLimit (entropicCompactValueFun ν Y gμ) x₀ ⊆ danskinSubdiffHull Y g x₀ := by
  obtain ⟨rΩ, hrΩ_pos, hrΩ_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
  obtain ⟨r₁, hr₁_pos, δ₁, hδ₁_pos, hunif1⟩ := hgrad_unif 1 zero_lt_one
  let r₀ : ℝ := min (rΩ / 2) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hrΩ_pos) (half_pos hr₁_pos)
  let K₀ : Set E := Metric.closedBall x₀ r₀
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall x₀ r₀
  have hK₀_Ω : K₀ ⊆ Ω := (Metric.closedBall_subset_ball
    ((min_le_left _ _).trans_lt (half_lt_self hrΩ_pos))).trans hrΩ_sub
  have hK₀_ball₁ : K₀ ⊆ Metric.ball x₀ r₁ := Metric.closedBall_subset_ball
    ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))
  have hU_bdd : Bornology.IsBounded
      (⋃ p ∈ K₀ ×ˢ Y, partialClarkeGradX g p.1 p.2) := by
    refine isBounded_biUnion_of_isSetUpperSemicontinuousOn husc
      (prod_mono hK₀_Ω Subset.rfl) (hK₀_comp.prod hY_comp) fun p hp ↦ ?_
    obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1
      (hlip_x p.1 (hK₀_Ω hp.1) p.2 hp.2)
    rw [show partialClarkeGradX g p.1 p.2 =
        VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ g (WithLp.toLp 2 (x', p.2))) p.1 from
      Set.ext fun _ ↦ mem_partialClarkeGradX_iff]
    exact hL.isCompact_clarkeGradSubdiff.isBounded
  obtain ⟨M₀, hM₀⟩ := hU_bdd.subset_closedBall 0
  set M : ℝ := max M₀ 0
  have hM_sub : ∀ x ∈ K₀, ∀ y ∈ Y, ∀ ξ ∈ partialClarkeGradX g x y, ‖ξ‖ ≤ M :=
    fun x hx y hy ξ hξ ↦ by
      have h1 := hM₀ (mem_iUnion₂.2 ⟨(x, y), ⟨hx, hy⟩, hξ⟩)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
  have hgrad_bd : ∀ x ∈ K₀, ∀ μ ∈ Ioo 0 δ₁, ∀ y ∈ Y,
      ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ≤ M + 1 := by
    intro x hx μ hμ y hy
    rw [← gradient_slice_fst_eq hO_X hO_Y (hsm.contDiffOn hμ.1) (hΩ_sub (hK₀_Ω hx)) (hYO hy)]
    obtain ⟨ξ, hξ, hd⟩ := hunif1 x (hK₀_ball₁ hx) μ hμ y hy
    rw [dist_eq_norm] at hd
    calc ‖gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x‖
        = ‖(gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x - ξ) + ξ‖ := by abel_nf
      _ ≤ ‖gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add hd.le (hM_sub x hx y hy ξ hξ)
      _ = M + 1 := add_comm _ _
  have hv_grad_bd : ∀ x ∈ K₀, ∀ μ ∈ Ioo 0 δ₁,
      ‖gradient (entropicCompactValueFun ν Y gμ μ) x‖ ≤ M + 1 := by
    intro x hx μ hμ
    have hxO : x ∈ O_X := hΩ_sub (hK₀_Ω hx)
    have hgμ_cd := hsm.contDiffOn hμ.1
    rw [gradient_entropicCompactValueFun hO_X hO_Y hY_comp hYO hY_supp.measure_pos hν hμ.1
      hgμ_cd hxO]
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y :=
      hgμ_cd.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO hy⟩
    have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
    have hint_one :=
      integral_entropicCompactGibbs_eq_one hY_comp hY_supp.measure_pos hν hμ.1 hgμ_slice
    calc ‖∫ y in Y, entropicCompactGibbs ν Y gμ μ x y •
          (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν‖
        ≤ ∫ y in Y, ‖entropicCompactGibbs ν Y gμ μ x y •
            (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Y, entropicCompactGibbs ν Y gμ μ x y * (M + 1) ∂ν := by
          refine setIntegral_mono_on ?_ ?_ hY_meas fun y hy ↦ ?_
          · have hgrad_cont : ContinuousOn (gradient (gμ μ)) (prodLpSet O_X O_Y) :=
              continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
            have hH : ContinuousOn (fun y : F ↦ entropicCompactGibbs ν Y gμ μ x y •
                (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst) Y :=
              ((continuousOn_entropicCompactGibbs hO_X hY_comp hYO hY_supp.measure_pos hν hμ.1
                hgμ_cd).comp (continuous_const.prodMk continuous_id).continuousOn
                fun y hy ↦ ⟨hxO, hy⟩).smul
                (continuous_prodLp_fst.comp_continuousOn <|
                  hgrad_cont.comp (continuous_toLp_prod.comp
                    (continuous_const.prodMk continuous_id)).continuousOn
                    fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO hy⟩)
            exact hH.norm.integrableOn_of_subset_isCompact hY_comp hY_meas Subset.rfl hν
          · exact (((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul hgμ_slice)).div_const _).mul continuousOn_const
              ).integrableOn_of_subset_isCompact hY_comp hY_meas Subset.rfl hν
          · rw [norm_smul, Real.norm_of_nonneg
              (entropicCompactGibbs_nonneg hY_comp hY_supp.measure_pos hν hμ.1 hgμ_slice y)]
            exact mul_le_mul_of_nonneg_left (hgrad_bd x hx μ hμ y hy)
              (entropicCompactGibbs_nonneg hY_comp hY_supp.measure_pos hν hμ.1 hgμ_slice y)
      _ = (∫ y in Y, entropicCompactGibbs ν Y gμ μ x y ∂ν) * (M + 1) :=
          integral_mul_const _ _
      _ = M + 1 := by rw [hint_one, one_mul]
  refine ⟨?_, ?_⟩
  · let μs : ℕ → ℝ := fun k ↦ (δ₁ / 2) / ((k : ℝ) + 1)
    have hμs_pos : ∀ k, 0 < μs k := fun k ↦ by dsimp [μs]; positivity
    have hμs_lt : ∀ k, μs k < δ₁ := fun k ↦ by
      dsimp [μs]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hμs_lim : Tendsto μs atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmem_cb : ∀ k, gradient (entropicCompactValueFun ν Y gμ (μs k)) x₀ ∈
        Metric.closedBall (0 : E) (M + 1) := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hv_grad_bd x₀ (Metric.mem_closedBall_self hr₀_pos.le) (μs k)
        ⟨hμs_pos k, hμs_lt k⟩
    obtain ⟨ξ₀, _, φ, hφ, hξ_lim⟩ :=
      (isCompact_closedBall (0 : E) (M + 1)).tendsto_subseq hmem_cb
    refine ⟨ξ₀, mem_gradOuterLimit_iff.2
      ⟨fun _ ↦ x₀, fun k ↦ μs (φ k), tendsto_const_nhds,
        fun k ↦ hμs_pos (φ k), hμs_lim.comp hφ.tendsto_atTop, hξ_lim⟩⟩
  · intro ξ hξ
    obtain ⟨x, μ, hx_lim, hμ_pos, hμ_lim, hgrad_lim⟩ := mem_gradOuterLimit_iff.1 hξ
    have hg_slice₀ : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x₀, y))) Y :=
      hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx₀, hy⟩
    obtain ⟨hS₀_ne, hS₀_comp⟩ :=
      nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice₀
    have hclosed_hull : IsClosed (danskinSubdiffHull Y g x₀) :=
      isClosed_danskinSubdiffHull hx₀Ω hS₀_comp husc fun y hy ↦
        hlip_x x₀ hx₀Ω y (bilevelArgminSet_subset Y g x₀ hy)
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
    have hS₀_cov : bilevelArgminSet Y g x₀ ⊆ Ucov := by
      intro y hy
      obtain ⟨y₀, hy₀t, hy_ball⟩ :=
        mem_iUnion₂.1 (ht_cov (mem_univ (⟨y, hy⟩ : bilevelArgminSet Y g x₀)))
      let i : Fin r := equivFin.symm ⟨y₀, hy₀t⟩
      have hi_eq : (equivFin i).1 = y₀ := by simp [i]
      exact mem_iUnion.2 ⟨i, by simpa [yCov, δCov, hi_eq, Subtype.dist_eq] using hy_ball⟩
    let Yrem : Set F := Y \ Ucov
    have hYrem_closed : IsClosed Yrem :=
      hY_comp.isClosed.sdiff (isOpen_iUnion fun i ↦ Metric.isOpen_ball)
    have hYrem_sub : Yrem ⊆ Y \ bilevelArgminSet Y g x₀ := Set.sdiff_subset_sdiff_right hS₀_cov
    have hrem_lim := tendsto_setIntegral_entropicCompactGibbs_zero hO_X hO_Y hY_comp hYO
      hY_supp hν hsm hg_cont hunif hx₀ hYrem_closed hYrem_sub
    obtain ⟨U_rem, hU_rem, V_rem, hV_rem, hrem_ub⟩ := eventually_prod_iff.1 <|
      hrem_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (4 * (2 * M + 2)) by positivity))
    obtain ⟨r_rem, hr_rem_pos, hr_rem_sub⟩ := Metric.mem_nhds_iff.1 hU_rem
    obtain ⟨δ_rem, hδ_rem_pos, hδ_rem_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_rem
    obtain ⟨r_g, hr_g_pos, δ_g, hδ_g_pos, hg_unif_eps⟩ := hgrad_unif (ε / 4) (by positivity)
    let δ_cov_min : ℝ := if hne : (Finset.univ : Finset (Fin r)).Nonempty then
      (Finset.univ : Finset (Fin r)).inf' hne δCov else 1
    have hδ_cov_pos : 0 < δ_cov_min := by
      dsimp only [δ_cov_min]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδCov_pos i
      · exact zero_lt_one
    let r_fin : ℝ := min r₀ (min r_rem (min r_g δ_cov_min))
    let δ_fin : ℝ := min δ₁ (min δ_rem δ_g)
    have hr_fin_pos : 0 < r_fin := lt_min hr₀_pos (lt_min hr_rem_pos (lt_min hr_g_pos hδ_cov_pos))
    have hδ_fin_pos : 0 < δ_fin := lt_min hδ₁_pos (lt_min hδ_rem_pos hδ_g_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.1 <|
      ((hx_lim.eventually (Metric.ball_mem_nhds x₀ hr_fin_pos)).and
        (hμ_lim.eventually (Iio_mem_nhds hδ_fin_pos))).and
        (hgrad_lim.eventually (Metric.ball_mem_nhds ξ (by positivity : (0 : ℝ) < ε / 4)))
    let xk : E := x N
    let μk : ℝ := μ N
    have hxk_ball : xk ∈ Metric.ball x₀ r_fin := (hN N le_rfl).1.1
    have hμk_pos : 0 < μk := hμ_pos N
    have hμk_lt : μk < δ_fin := (hN N le_rfl).1.2
    have hgrad_close : dist (gradient (entropicCompactValueFun ν Y gμ μk) xk) ξ < ε / 4 :=
      (hN N le_rfl).2
    have hxk_K₀ : xk ∈ K₀ := Metric.mem_closedBall.2 (hxk_ball.trans_le (min_le_left _ _)).le
    have hxk_Ω : xk ∈ Ω := hK₀_Ω hxk_K₀
    have hxk_O : xk ∈ O_X := hΩ_sub hxk_Ω
    have hμk_Ioo₁ : μk ∈ Ioo 0 δ₁ := ⟨hμk_pos, hμk_lt.trans_le (min_le_left _ _)⟩
    obtain ⟨y_rem, hy_rem⟩ := hS₀_ne
    obtain ⟨ζ_rem, hζ_rem_mem⟩ :=
      (hlip_x x₀ hx₀Ω y_rem (bilevelArgminSet_subset Y g x₀ hy_rem)).nonempty_clarkeGradSubdiff
    have hζ_rem_hull : ζ_rem ∈ danskinSubdiffHull Y g x₀ :=
      mem_danskinSubdiffHull_of_mem_partialClarkeGradX hy_rem
        (mem_partialClarkeGradX_iff.2 hζ_rem_mem)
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
          intro y
          dsimp only [recFk]
          split_ifs with hm hy_ball
          · exact mem_danskinSubdiffHull_of_mem_partialClarkeGradX (hyCov_S₀ ⟨m, hm⟩)
              (Metric.nearestPointProj_mem
                (Metric.metricProjSet_nonempty (hC_ne ⟨m, hm⟩) (hC_closed ⟨m, hm⟩) _))
          · exact ih y
          · exact ih y
    have hfk_norm : ∀ y : F, ‖fk y‖ ≤ M := by
      suffices h : ∀ m : ℕ, ∀ y : F, ‖recFk m y‖ ≤ M from h r
      intro m
      induction m with
      | zero =>
          intro _
          dsimp only [recFk]
          exact hM_sub x₀ (Metric.mem_closedBall_self hr₀_pos.le) y_rem
            (bilevelArgminSet_subset Y g x₀ hy_rem) ζ_rem
            (mem_partialClarkeGradX_iff.2 hζ_rem_mem)
      | succ m ih =>
          intro y
          dsimp only [recFk]
          split_ifs with hm hy_ball
          · exact hM_sub x₀ (Metric.mem_closedBall_self hr₀_pos.le) (yCov ⟨m, hm⟩)
              (bilevelArgminSet_subset Y g x₀ (hyCov_S₀ ⟨m, hm⟩)) _
              (Metric.nearestPointProj_mem
                (Metric.metricProjSet_nonempty (hC_ne ⟨m, hm⟩) (hC_closed ⟨m, hm⟩) _))
          · exact ih y
          · exact ih y
    have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
    have hgμ_cd := hsm.contDiffOn hμk_pos
    have hgrad_cont : ContinuousOn (gradient (gμ μk)) (prodLpSet O_X O_Y) :=
      continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
    have hslice_cont : ContinuousOn (fun y : F ↦
        (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) Y :=
      continuous_prodLp_fst.comp_continuousOn <|
        hgrad_cont.comp (continuous_toLp_prod.comp
          (continuous_const.prodMk continuous_id)).continuousOn
          fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO hy⟩
    have hfk_meas : AEStronglyMeasurable fk (ν.restrict Y) := by
      suffices h : ∀ m : ℕ, AEStronglyMeasurable (recFk m) (ν.restrict Y) from h r
      intro m
      induction m with
      | zero => dsimp only [recFk]; exact aestronglyMeasurable_const
      | succ m ih =>
          dsimp only [recFk]
          split_ifs with hm
          · have hproj_cont : ContinuousOn (fun y : F ↦
                Metric.nearestPointProj (C_i ⟨m, hm⟩)
                  ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst)) Y := fun y hy ↦
              (Metric.continuousAt_nearestPointProj (hC_ne ⟨m, hm⟩) (hC_closed ⟨m, hm⟩)
                (by
                  rw [Metric.unpSet_eq_univ_of_isClosed_convex (hC_ne ⟨m, hm⟩)
                    (hC_closed ⟨m, hm⟩) (hC_conv ⟨m, hm⟩)]
                  exact mem_univ _)).continuousWithinAt.comp
                (hslice_cont y hy) (mapsTo_univ _ _)
            have hproj_meas : AEStronglyMeasurable (fun y : F ↦
                Metric.nearestPointProj (C_i ⟨m, hm⟩)
                  ((gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst)) (ν.restrict Y) :=
              hproj_cont.aestronglyMeasurable_of_subset_isCompact hY_comp hY_meas Subset.rfl
            have hball_meas : MeasurableSet (Metric.ball (yCov ⟨m, hm⟩) (δCov ⟨m, hm⟩)) :=
              Metric.isOpen_ball.measurableSet
            have hpiece := AEStronglyMeasurable.piecewise hball_meas.nullMeasurableSet
              (hproj_meas.mono_measure Measure.restrict_le_self)
              (ih.mono_measure Measure.restrict_le_self)
            refine hpiece.congr (Eventually.of_forall fun y ↦ ?_)
            dsimp only [Set.piecewise]
          · exact ih
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ μk (WithLp.toLp 2 (xk, y))) Y :=
      hgμ_cd.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxk_O, hYO hy⟩
    let αk : F → ℝ := entropicCompactGibbs ν Y gμ μk xk
    have hαk_nn : ∀ y : F, 0 ≤ αk y :=
      entropicCompactGibbs_nonneg hY_comp hY_supp.measure_pos hν hμk_pos hgμ_slice
    have hαk_cont : ContinuousOn αk Y :=
      (continuousOn_entropicCompactGibbs hO_X hY_comp hYO hY_supp.measure_pos hν hμk_pos
        hgμ_cd).comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxk_O, hy⟩
    have hαk_int : IntegrableOn αk Y ν :=
      hαk_cont.integrableOn_of_subset_isCompact hY_comp hY_meas Subset.rfl hν
    have hαk_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (αk y)) (ν.restrict Y) :=
      hαk_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hαk_int_one : ∫ y in Y, αk y ∂ν = 1 :=
      integral_entropicCompactGibbs_eq_one hY_comp hY_supp.measure_pos hν hμk_pos hgμ_slice
    let ℙk : Measure F := (ν.restrict Y).withDensity (fun y ↦ ENNReal.ofReal (αk y))
    have hℙk_univ : ℙk Set.univ = 1 := by
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hαk_int (Eventually.of_forall hαk_nn),
        hαk_int_one, ENNReal.ofReal_one]
    have : IsProbabilityMeasure ℙk := ⟨hℙk_univ⟩
    let ξk : E := ∫ y in Y, αk y • fk y ∂ν
    have hξk_eq : ξk = ∫ y, fk y ∂ℙk := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hαk_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) fk]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hαk_nn y)])
    obtain ⟨y_α, _, hy_α⟩ := hY_comp.exists_isMaxOn hY_supp.1 hαk_cont.norm
    have hα_fk_int : IntegrableOn (fun y ↦ αk y • fk y) Y ν := by
      refine IntegrableOn.of_bound (lt_top_iff_ne_top.2 hν)
        (hαk_int.aestronglyMeasurable.smul hfk_meas) (‖αk y_α‖ * M)
        ((ae_restrict_iff' hY_meas).2 (Eventually.of_forall fun y hy ↦ ?_))
      rw [norm_smul]
      exact mul_le_mul (hy_α hy) (hfk_norm y) (norm_nonneg _) (norm_nonneg _)
    have hfk_int_ℙk : Integrable fk ℙk := by
      rw [MeasureTheory.integrable_withDensity_iff_integrable_smul₀' hαk_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hα_fk_int.congr_fun (fun y _ ↦ by rw [ENNReal.toReal_ofReal (hαk_nn y)]) hY_meas
    have hξk_mem : ξk ∈ danskinSubdiffHull Y g x₀ := by
      rw [hξk_eq]
      exact Convex.integral_mem (convex_danskinSubdiffHull Y g x₀) hclosed_hull
        (Eventually.of_forall hfk_hull) hfk_int_ℙk
    refine ⟨ξk, hξk_mem, ?_⟩
    let diffVec : F → E := fun y ↦ (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst - fk y
    have hdiff_int : IntegrableOn (fun y ↦ αk y • diffVec y) Y ν := by
      have h1 : IntegrableOn (fun y ↦ αk y •
          (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) Y ν :=
        (hαk_cont.smul hslice_cont).integrableOn_of_subset_isCompact hY_comp hY_meas Subset.rfl hν
      have hsub : IntegrableOn (fun y ↦
          αk y • (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst - αk y • fk y) Y ν :=
        h1.sub hα_fk_int
      simpa only [diffVec, smul_sub] using hsub
    have hgrad_sub_eq : gradient (entropicCompactValueFun ν Y gμ μk) xk - ξk =
        ∫ y in Y, αk y • diffVec y ∂ν := by
      rw [gradient_entropicCompactValueFun hO_X hO_Y hY_comp hYO hY_supp.measure_pos hν hμk_pos
        hgμ_cd hxk_O]
      have h1 : IntegrableOn (fun y ↦ αk y •
          (gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst) Y ν :=
        (hαk_cont.smul hslice_cont).integrableOn_of_subset_isCompact hY_comp hY_meas Subset.rfl hν
      rw [← integral_sub h1 hα_fk_int]
      refine setIntegral_congr_fun hY_meas fun y _ ↦ ?_
      simp [αk, diffVec, smul_sub]
    have hUcov_open : IsOpen Ucov := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hYU_meas : MeasurableSet (Y ∩ Ucov) := hY_meas.inter hUcov_open.measurableSet
    have hYrem_meas : MeasurableSet Yrem := hYrem_closed.measurableSet
    have hY_split : Y = (Y ∩ Ucov) ∪ Yrem := (Set.inter_union_sdiff Y Ucov).symm
    have hdisj : Disjoint (Y ∩ Ucov) Yrem := disjoint_inf_sdiff
    have hcov_pt : ∀ y ∈ Y ∩ Ucov, ‖diffVec y‖ < 2 * ε / 4 := by
      rintro y ⟨hyY, hyU⟩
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
              dsimp only [recFk]
              rw [dite_eq_left i₀.2, ite_eq_left hy_ball₀]
          | succ d ih =>
              rw [show i₀.1 + 1 + (d + 1) = (i₀.1 + 1 + d) + 1 by ring]
              dsimp only [recFk]
              split_ifs with hm hyb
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
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hxk_ball
      have hμk_g : μk ∈ Ioo 0 δ_g :=
        ⟨hμk_pos, hμk_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      obtain ⟨ζ, hζ, hd_ζ⟩ := hg_unif_eps xk hxk_g μk hμk_g y hyY
      rw [gradient_slice_fst_eq hO_X hO_Y hgμ_cd hxk_O (hYO hyY)] at hd_ζ
      have hd_pair : dist (xk, y) (x₀, yCov i₀) < δCov i₀ := by
        rw [Prod.dist_eq]
        have hx_lt : dist xk x₀ < δCov i₀ := by
          have h1 : dist xk x₀ < δ_cov_min := hxk_ball.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
          have h2 : δ_cov_min ≤ δCov i₀ := by
            dsimp only [δ_cov_min]
            rw [dite_eq_left hne]
            exact Finset.inf'_le δCov (Finset.mem_univ i₀)
          exact h1.trans_le h2
        exact max_lt hx_lt hy_ball₀
      obtain ⟨η, hη, b, hb, heq⟩ := hδy (equivFin i₀).1 (xk, y) ⟨hxk_Ω, hyY⟩ hd_pair hζ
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
    have hrem_pt : ∀ y ∈ Yrem, ‖diffVec y‖ ≤ 2 * M + 1 := fun y hy ↦ by
      have h1 : ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ ≤ M + 1 :=
        hgrad_bd xk hxk_K₀ μk hμk_Ioo₁ y hy.1
      have h2 : ‖fk y‖ ≤ M := hfk_norm y
      calc ‖diffVec y‖ ≤ ‖(gradient (gμ μk) (WithLp.toLp 2 (xk, y))).fst‖ + ‖fk y‖ :=
            norm_sub_le _ _
        _ ≤ (M + 1) + M := add_le_add h1 h2
        _ = 2 * M + 1 := by ring
    have hint_YU_le : ∫ y in Y ∩ Ucov, αk y ∂ν ≤ 1 := by
      calc ∫ y in Y ∩ Ucov, αk y ∂ν ≤ ∫ y in Y, αk y ∂ν :=
            setIntegral_mono_set hαk_int (Eventually.of_forall hαk_nn)
              inter_subset_left.eventuallySubset
        _ = 1 := hαk_int_one
    have hpart1 : ‖∫ y in Y ∩ Ucov, αk y • diffVec y ∂ν‖ ≤ 2 * ε / 4 := by
      calc ‖∫ y in Y ∩ Ucov, αk y • diffVec y ∂ν‖
          ≤ ∫ y in Y ∩ Ucov, ‖αk y • diffVec y‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Y ∩ Ucov, αk y * (2 * ε / 4) ∂ν := by
            refine setIntegral_mono_on (hdiff_int.mono_set inter_subset_left).norm
              ((hαk_int.mono_set inter_subset_left).mul_const _) hYU_meas fun y hy ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hαk_nn y)]
            exact mul_le_mul_of_nonneg_left (hcov_pt y hy).le (hαk_nn y)
        _ = (∫ y in Y ∩ Ucov, αk y ∂ν) * (2 * ε / 4) := integral_mul_const _ _
        _ ≤ 1 * (2 * ε / 4) := mul_le_mul_of_nonneg_right hint_YU_le (by positivity)
        _ = 2 * ε / 4 := one_mul _
    have hrem_int_lt : ∫ y in Yrem, αk y ∂ν < ε / (4 * (2 * M + 2)) := by
      have hxk_rem : U_rem xk := hr_rem_sub
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hxk_ball)
      have hμk_rem : V_rem μk := hδ_rem_sub
        ⟨hμk_pos, hμk_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      exact hrem_ub hxk_rem hμk_rem
    have hpart2 : ‖∫ y in Yrem, αk y • diffVec y ∂ν‖ < ε / 4 := by
      calc ‖∫ y in Yrem, αk y • diffVec y ∂ν‖
          ≤ ∫ y in Yrem, ‖αk y • diffVec y‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Yrem, αk y * (2 * M + 1) ∂ν := by
            refine setIntegral_mono_on (hdiff_int.mono_set Set.sdiff_subset).norm
              ((hαk_int.mono_set Set.sdiff_subset).mul_const _) hYrem_meas fun y hy ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hαk_nn y)]
            exact mul_le_mul_of_nonneg_left (hrem_pt y hy) (hαk_nn y)
        _ = (∫ y in Yrem, αk y ∂ν) * (2 * M + 1) := integral_mul_const _ _
        _ ≤ (ε / (4 * (2 * M + 2))) * (2 * M + 1) :=
            mul_le_mul_of_nonneg_right hrem_int_lt.le (by positivity)
        _ < ε / 4 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hdist_xk_ξk : dist (gradient (entropicCompactValueFun ν Y gμ μk) xk) ξk < 3 * ε / 4 := by
      rw [dist_eq_norm, hgrad_sub_eq, hY_split, setIntegral_union hdisj hYrem_meas
        (hdiff_int.mono_set inter_subset_left) (hdiff_int.mono_set Set.sdiff_subset)]
      calc ‖(∫ y in Y ∩ Ucov, αk y • diffVec y ∂ν) + ∫ y in Yrem, αk y • diffVec y ∂ν‖
          ≤ ‖∫ y in Y ∩ Ucov, αk y • diffVec y ∂ν‖ + ‖∫ y in Yrem, αk y • diffVec y ∂ν‖ :=
            norm_add_le _ _
        _ < 2 * ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hpart1 hpart2
        _ = 3 * ε / 4 := by ring
    linarith [dist_triangle ξ (gradient (entropicCompactValueFun ν Y gμ μk) xk) ξk,
      dist_comm ξ (gradient (entropicCompactValueFun ν Y gμ μk) xk)]

/-- **Theorem 4.11(a) (`\label{cor:gradconsistency_integral}`, smooth case)**: if `g(·, y)` has
jointly continuous Fréchet gradient `gx` on `Ω ×ˢ Y`, then `entropicCompactValueFun ν Y gμ` is
gradient consistent at `x₀ ∈ Ω`. -/
theorem isGradientConsistentAt_entropicCompactValueFun_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hΩ : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) :
    IsGradientConsistentAt (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) x₀ := by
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
  obtain ⟨hne, hsub⟩ := gradOuterLimit_entropicCompactValueFun_nonempty_and_subset
    hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif hx₀ hΩ hx₀Ω hΩ_sub hgrad_unif husc hlip_x
  have hdanskin := clarkeGradSubdiff_bilevelValueFun_eq_of_hasGradientAt_isCompact
    hY_supp.1 hY_comp hΩ hg_ΩY hgrad hgx_cont hx₀Ω
  exact ⟨hne, hsub.trans hdanskin.2.symm.subset⟩

/-- **Theorem 4.11(b) (`\label{cor:gradconsistency_integral}`, weakly concave case)**: if `g(·, y)`
is `ρ`-weakly concave on open convex `Ω` for all `y ∈ Y`, then `entropicCompactValueFun ν Y gμ` is
gradient consistent at `x₀ ∈ Ω`. -/
theorem isGradientConsistentAt_entropicCompactValueFun_of_isWeaklyConcaveOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ρ : ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hx₀Ω : x₀ ∈ Ω)
    (hΩ_sub : Ω ⊆ O_X) (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsGradientConsistentAt (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) x₀ := by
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
  obtain ⟨hne, hsub⟩ := gradOuterLimit_entropicCompactValueFun_nonempty_and_subset
    hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif hx₀ hΩ hx₀Ω hΩ_sub hgrad_unif husc hlip_x
  have hdanskin := clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds
    hY_supp.1 hY_comp.isClosed (hΩ.mem_nhds hx₀Ω) hΩ_conv hg_ΩY
    (isLevelBoundedOn_of_isBounded hY_comp.isBounded g) hwc
  exact ⟨hne, hsub.trans hdanskin.2.symm.subset⟩

/-- **Theorem 4.11(c) (`\label{cor:gradconsistency_integral}`, jointly convex case, making §1's
`Convex ℝ Y` standing hypothesis at `smoothing_bilevel.tex:527` explicit)**: if `Y` is convex, `g`
is globally jointly convex, and the partial differentiation formula holds at active
`y ∈ bilevelArgminSet Y g x₀`, then `entropicCompactValueFun ν Y gμ` is gradient consistent at
`x₀ ∈ O_X`. -/
theorem isGradientConsistentAt_entropicCompactValueFun_of_convexOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hYO : Y ⊆ O_Y) (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    IsGradientConsistentAt (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) x₀ := by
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
  obtain ⟨hne, hsub⟩ := gradOuterLimit_entropicCompactValueFun_nonempty_and_subset
    hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont.continuousOn hunif hx₀ hO_X hx₀ Subset.rfl
    hgrad_unif husc hlip_x
  have hdanskin := danskin_convex_of_partialClarkeFormula
    hY_supp.1 hY_comp.isClosed hY_conv hg_conv
    (isLevelBoundedOn_of_isBounded hY_comp.isBounded g) hpart
  exact ⟨hne, hsub.trans hdanskin.2.2.2.symm.subset⟩

private lemma isGradientConsistentOn_entropicCompactValueFun_of_at {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hgc_at : ∀ x₀ ∈ O_X,
      IsGradientConsistentAt (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) x₀) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) :=
  ⟨hO_X,
    (continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn
      hY_supp.1 hY_comp.isClosed hO_X hg_cont
      (isLevelBoundedOn_of_isBounded hY_comp.isBounded g)).1,
    isSmoothApproxFamilyOn_entropicCompactValueFun
      hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif,
    hgc_at⟩

/-- Domain-level gradient consistency of `entropicCompactValueFun ν Y gμ` on `O_X` in the
smooth case. -/
theorem isGradientConsistentOn_entropicCompactValueFun_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ Y)) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) :=
  isGradientConsistentOn_entropicCompactValueFun_of_at hO_X hO_Y hY_comp hYO hY_supp hν hsm
    hg_cont hunif fun x₀ hx₀ ↦
      isGradientConsistentAt_entropicCompactValueFun_of_hasGradientAt
        hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif hx₀ hO_X hx₀ Subset.rfl
        (hgrad_unif x₀ hx₀) hgrad hgx_cont

/-- Domain-level gradient consistency of `entropicCompactValueFun ν Y gμ` on open convex `O_X`
in the `ρ`-weakly concave case. -/
theorem isGradientConsistentOn_entropicCompactValueFun_of_isWeaklyConcaveOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ρ : ℝ}
    (hO_X : IsOpen O_X) (hO_X_conv : Convex ℝ O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y)
    (hYO : Y ⊆ O_Y) (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ O_X
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) :=
  isGradientConsistentOn_entropicCompactValueFun_of_at hO_X hO_Y hY_comp hYO hY_supp hν hsm
    hg_cont hunif fun x₀ hx₀ ↦
      isGradientConsistentAt_entropicCompactValueFun_of_isWeaklyConcaveOn
        hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif hx₀ hO_X hO_X_conv hx₀ Subset.rfl
        (hgrad_unif x₀ hx₀) hwc

/-- Domain-level gradient consistency of `entropicCompactValueFun ν Y gμ` on `O_X` in the jointly
convex case (`\label{cor:gradconsistency_integral}`, making §1's `Convex ℝ Y` standing hypothesis
at `smoothing_bilevel.tex:527` explicit). -/
theorem isGradientConsistentOn_entropicCompactValueFun_of_convexOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hYO : Y ⊆ O_Y) (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hpart : ∀ x₀ ∈ O_X, ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) :=
  isGradientConsistentOn_entropicCompactValueFun_of_at hO_X hO_Y hY_comp hYO hY_supp hν hsm
    hg_conv.locallyLipschitz.continuous.continuousOn hunif fun x₀ hx₀ ↦
      isGradientConsistentAt_entropicCompactValueFun_of_convexOn
        hO_X hO_Y hY_comp hY_conv hYO hY_supp hν hsm hunif hx₀ (hgrad_unif x₀ hx₀) hg_conv
        (hpart x₀ hx₀)

end EntropicCompactGradConsistency

end Papers.arxiv_2401_17852
