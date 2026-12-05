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

public import Papers.arxiv_2401_17852.EntropicCompactSmooth

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2401_17852.DanskinHullAndCompact

/-!
# Compact Entropic Integral Lower Bound and Value Approximation

Section 4.1 integral lower bound, smooth approximation of
the lower-level value function, isolated-point sharpness
witnesses showing why `HasFullMeasureSupport ν Y` cannot be omitted for nonconvex compact `Y` (or
general `ν`, whereas convex `Y` with `0 < volume Y` has full Lebesgue support), and a sharpness
counterexample showing boundedness of `Ω` cannot be omitted.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 4. Integral Lower Bound and Value Smoothing -/

section EntropicCompactApproximation

/-- Auxiliary equality `sSup ((fun y ↦ exp (-g (x, y))) '' Y) = exp (-bilevelValueFun Y g x)` for
nonempty compact `Y` and slice-continuous `g`. -/
theorem sSup_image_exp_neg_eq_exp_neg_bilevelValueFun {E F : Type*} [TopologicalSpace F]
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {g : WithLp 2 (E × F) → ℝ} {x : E}
    (hg : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x, y))) Y) :
    sSup ((fun y : F ↦ Real.exp (-g (WithLp.toLp 2 (x, y)))) '' Y) =
      Real.exp (-bilevelValueFun Y g x) := by
  obtain ⟨y₀, hy₀⟩ := (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp hg).1
  rw [bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (hY_ne.image _) ?_ fun w hw ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact Real.exp_le_exp.2 (neg_le_neg ((mem_bilevelArgminSet_iff.1 hy₀).2 hy))
  · exact ⟨Real.exp (-g (WithLp.toLp 2 (x, y₀))),
      ⟨y₀, (mem_bilevelArgminSet_iff.1 hy₀).1, rfl⟩, hw⟩

/-- **Integral lower bound**: for compact `Y` with
`HasFullMeasureSupport ν Y` (`0 < ν Y < ⊤`), compact `K ⊆ O_X`, `g` continuous on `K ×ˢ Y`, and
any `τ ∈ (0, 1)`, there exists `δ > 0` such that for all `μ ∈ (0, δ)` and `x ∈ K`,
`τ * (μ * ν.real Y)^μ * exp (-v(x)) ≤ (∫_Y exp (-μ⁻¹ * g(x, y)) ∂ν)^μ`.
(Passing `K = closure Ω` for bounded open `Ω` with `closure Ω ⊆ O_X` yields the paper's form.) -/
theorem integral_exp_neg_lower_bound_of_isCompact {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [T2Space F] {ν : Measure F} {K : Set E} {Y : Set F} (hK_comp : IsCompact K)
    (hY_comp : IsCompact Y) (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (prodLpSet K Y))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1) :
    ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ x ∈ K,
      τ * (μ * ν.real Y) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤
        (∫ y in Y, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν) ^ μ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, zero_lt_one, fun _ _ _ hx ↦ False.elim hx⟩
  let η : ℝ := -Real.log τ
  have hη_pos : 0 < η := neg_pos.2 (Real.log_neg hτ_pos hτ_lt)
  have hKY_comp : IsCompact (prodLpSet K Y) :=
    (hK_comp.prod hY_comp).image continuous_toLp_prod
  have hg_uc : UniformContinuousOn g (prodLpSet K Y) :=
    hKY_comp.uniformContinuousOn_of_continuous hg_cont
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.uniformContinuousOn_iff.1 hg_uc η hη_pos
  let ρ : ℝ := r₂ / 3
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨t, htY, ht_fin, ht_cov⟩ := hY_comp.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := ρ))
    fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hρ_pos)
  let tf : Finset F := ht_fin.toFinset
  have htf_ne : tf.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hY_supp.1
    obtain ⟨y, hyt, _⟩ := mem_iUnion₂.1 (ht_cov hy₀)
    exact ⟨y, ht_fin.mem_toFinset.2 hyt⟩
  have hball_pos : ∀ y ∈ tf, 0 < ν.real (Y ∩ Metric.ball y ρ) := fun y hy ↦
    ENNReal.toReal_pos (hY_supp.2 y (htY (ht_fin.mem_toFinset.1 hy)) ρ hρ_pos).ne'
      (ne_top_of_le_ne_top hν (measure_mono inter_subset_left))
  let c : ℝ := tf.inf' htf_ne fun y ↦ ν.real (Y ∩ Metric.ball y ρ)
  have hc_pos : 0 < c := (Finset.lt_inf'_iff htf_ne).2 hball_pos
  have hν_real_pos : 0 < ν.real Y := hY_supp.measureReal_pos hν
  refine ⟨c / ν.real Y, div_pos hc_pos hν_real_pos, fun μ hμ x hxK ↦ ?_⟩
  have hg_slice : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x, y))) Y :=
    hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxK, hy⟩
  obtain ⟨y_x, hy_x_min⟩ :=
    (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice).1
  obtain ⟨y_j, hy_j_t, hy_x_ball⟩ :=
    mem_iUnion₂.1 (ht_cov (mem_bilevelArgminSet_iff.1 hy_x_min).1)
  have hy_j_tf : y_j ∈ tf := ht_fin.mem_toFinset.2 hy_j_t
  let B := Y ∩ Metric.ball y_j ρ
  have hc_le_B : c ≤ ν.real B :=
    Finset.inf'_le (f := fun y ↦ ν.real (Y ∩ Metric.ball y ρ)) hy_j_tf
  have hB_meas : MeasurableSet B := hY_comp.isClosed.measurableSet.inter isOpen_ball.measurableSet
  have hB_ne_top : ν B ≠ ⊤ := ne_top_of_le_ne_top hν (measure_mono inter_subset_left)
  have hdist_xy : ∀ y ∈ B, dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x, y_x)) < r₂ :=
    fun y hyB ↦ by
      have hdy : dist y y_x < 2 * ρ := by
        calc dist y y_x ≤ dist y y_j + dist y_j y_x := dist_triangle _ _ _
          _ < ρ + ρ := add_lt_add (Metric.mem_ball.1 hyB.2)
              (Metric.mem_ball_comm.1 hy_x_ball)
          _ = 2 * ρ := by ring
      have hnorm_sub : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x, y_x) =
          WithLp.toLp 2 ((0 : E), y - y_x) := by
        apply WithLp.ofLp_injective 2; ext <;> simp
      have hdeq : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x, y_x)) = dist y y_x := by
        rw [dist_eq_norm, hnorm_sub, WithLp.norm_toLp_snd, ← dist_eq_norm]
      dsimp only [ρ] at hdy
      rw [hdeq]; linarith
  have hpt_lb : ∀ y ∈ B,
      (τ * Real.exp (-bilevelValueFun Y g x)) ^ μ⁻¹ ≤
        Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) := fun y hyB ↦ by
    have hdiff := hr₂ (WithLp.toLp 2 (x, y)) (mem_prodLpSet_iff.2 ⟨hxK, hyB.1⟩)
      (WithLp.toLp 2 (x, y_x))
      (mem_prodLpSet_iff.2 ⟨hxK, (mem_bilevelArgminSet_iff.1 hy_x_min).1⟩) (hdist_xy y hyB)
    rw [Real.dist_eq, abs_lt] at hdiff
    have hv_eq : bilevelValueFun Y g x = g (WithLp.toLp 2 (x, y_x)) :=
      bilevelValueFun_eq_of_mem_bilevelArgminSet hy_x_min
    have hexp_mul :
        τ * Real.exp (-bilevelValueFun Y g x) = Real.exp (-(η + g (WithLp.toLp 2 (x, y_x)))) := by
      rw [show η = -Real.log τ from rfl, neg_add, Real.exp_add, neg_neg, Real.exp_log hτ_pos, hv_eq]
    rw [hexp_mul, ← Real.exp_mul, Real.exp_le_exp]
    have hneg_ge : -(η + g (WithLp.toLp 2 (x, y_x))) ≤ -g (WithLp.toLp 2 (x, y)) := by linarith
    have := mul_le_mul_of_nonneg_right hneg_ge (inv_nonneg.2 hμ.1.le)
    linarith
  have hB_int : IntegrableOn (fun y : F ↦ Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y)))) B ν :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg_slice)
      ).integrableOn_of_subset_isCompact hY_comp hB_meas inter_subset_left hB_ne_top
  have hge_B := setIntegral_ge_of_const_le hB_meas hB_ne_top hpt_lb hB_int
  rw [smul_eq_mul] at hge_B
  have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
  have hY_int : IntegrableOn (fun y : F ↦ Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y)))) Y ν :=
    integrableOn_exp_slice hY_comp hY_meas hν (-μ⁻¹) hg_slice
  have hmono := setIntegral_mono_set hY_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (inter_subset_left (s := Y) (t := Metric.ball y_j ρ)).eventuallySubset
  have hcomb_lb : c * (τ * Real.exp (-bilevelValueFun Y g x)) ^ μ⁻¹ ≤
      ∫ y in Y, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν := by
    have hmul : c * (τ * Real.exp (-bilevelValueFun Y g x)) ^ μ⁻¹ ≤
        ν.real B * (τ * Real.exp (-bilevelValueFun Y g x)) ^ μ⁻¹ :=
      mul_le_mul_of_nonneg_right hc_le_B (Real.rpow_nonneg (mul_pos hτ_pos (Real.exp_pos _)).le _)
    exact hmul.trans (hge_B.trans hmono)
  have hpow := Real.rpow_le_rpow (mul_nonneg hc_pos.le (Real.rpow_nonneg
    (mul_pos hτ_pos (Real.exp_pos _)).le _)) hcomb_lb hμ.1.le
  rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (mul_pos hτ_pos (Real.exp_pos _)).le _),
    Real.rpow_inv_rpow (mul_pos hτ_pos (Real.exp_pos _)).le hμ.1.ne'] at hpow
  have hμ_vol_le : μ * ν.real Y ≤ c := (lt_div_iff₀ hν_real_pos).1 hμ.2 |>.le
  have hpow_c : (μ * ν.real Y) ^ μ ≤ c ^ μ :=
    Real.rpow_le_rpow (mul_nonneg hμ.1.le hν_real_pos.le) hμ_vol_le hμ.1.le
  have hmul_c : τ * (μ * ν.real Y) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤
      c ^ μ * (τ * Real.exp (-bilevelValueFun Y g x)) := by
    calc τ * (μ * ν.real Y) ^ μ * Real.exp (-bilevelValueFun Y g x)
        = (μ * ν.real Y) ^ μ * (τ * Real.exp (-bilevelValueFun Y g x)) := by ring
      _ ≤ c ^ μ * (τ * Real.exp (-bilevelValueFun Y g x)) :=
        mul_le_mul_of_nonneg_right hpow_c (mul_pos hτ_pos (Real.exp_pos _)).le
  exact hmul_c.trans hpow

/-- Open-bounded-neighborhood form of `integral_exp_neg_lower_bound_of_isCompact`:
for bounded `Ω` with `closure Ω ⊆ O_X` in finite dimensions.
-/
theorem integral_exp_neg_lower_bound_of_closure_isBounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [T2Space F] {ν : Measure F} {O_X Ω : Set E} {Y : Set F} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_sub : closure Ω ⊆ O_X) (hY_comp : IsCompact Y) (hY_supp : HasFullMeasureSupport ν Y)
    (hν : ν Y ≠ ⊤) {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (prodLpSet O_X Y))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1) :
    ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ x ∈ closure Ω,
      τ * (μ * ν.real Y) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤
        (∫ y in Y, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν) ^ μ :=
  integral_exp_neg_lower_bound_of_isCompact hΩ_bdd.isCompact_closure hY_comp hY_supp hν
    (hg_cont.mono fun _ hz ↦ mem_prodLpSet_iff.2
      ⟨hΩ_sub (mem_prodLpSet_iff.1 hz).1, (mem_prodLpSet_iff.1 hz).2⟩) hτ_pos hτ_lt

/-- **Compact entropic value-function smoothing**: if `O_X`,
`O_Y` are open, `Y ⊆ O_Y` is compact with `HasFullMeasureSupport ν Y` (`0 < ν Y < ⊤`), `g` is
continuous on `O_X ×ˢ Y`, `gμ` is a smooth approximation family of `g` on `O_X ×ˢ O_Y` satisfying
`IsUniformSmoothApproxOn O_X Y g gμ`, then `entropicCompactValueFun ν Y gμ` is a smooth
approximation family of `bilevelValueFun Y g` on `O_X`. -/
theorem isSmoothApproxFamilyOn_entropicCompactValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ) :
    IsSmoothApproxFamilyOn O_X (bilevelValueFun Y g) (entropicCompactValueFun ν Y gμ) := by
  have hY_pos : 0 < ν Y := hY_supp.measure_pos
  have hν_real_pos : 0 < ν.real Y := hY_supp.measureReal_pos hν
  refine ⟨fun μ hμ ↦ contDiffOn_entropicCompactValueFun hO_X hO_Y hY_comp hYO hY_pos hν hμ
    (hsm.contDiffOn hμ), fun x₀ hx₀ ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε4 hε4
  set ε : ℝ := ε4 / 5
  have hε : 0 < ε := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hO_X x₀ hx₀
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  let K : Set E := Metric.closedBall x₀ r
  have hK_comp : IsCompact K := isCompact_closedBall x₀ r
  have hKO : K ⊆ O_X := (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hg_K : ContinuousOn g (prodLpSet K Y) :=
    hg_cont.mono fun z hz ↦ mem_prodLpSet_iff.2 ⟨hKO (mem_prodLpSet_iff.1 hz).1,
      (mem_prodLpSet_iff.1 hz).2⟩
  let τ : ℝ := (Real.exp (-ε) + 1) / 2
  have hτ_gt : Real.exp (-ε) < τ := by
    dsimp only [τ]; linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)]
  have hτ_lt : τ < 1 := by
    dsimp only [τ]; linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)]
  have hτ_pos : 0 < τ := lt_trans (Real.exp_pos _) hτ_gt
  obtain ⟨δ₁, hδ₁_pos, hlb_int⟩ :=
    integral_exp_neg_lower_bound_of_isCompact hK_comp hY_comp hY_supp hν hg_K hτ_pos hτ_lt
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hmlog_lim : Tendsto (fun μ : ℝ ↦ μ * Real.log (μ * ν.real Y)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun μ : ℝ ↦ μ * ν.real Y) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hid.mul_const (ν.real Y),
        eventually_nhdsWithin_of_forall fun μ hμ ↦ mul_pos hμ hν_real_pos⟩
    have hcomp : Tendsto (fun μ : ℝ ↦ (μ * ν.real Y) * Real.log (μ * ν.real Y) / ν.real Y)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (h1.comp hmul).div_const (ν.real Y)
    exact hcomp.congr fun μ ↦ by field_simp [hν_real_pos.ne']
  have hlogY_lim : Tendsto (fun μ : ℝ ↦ μ * Real.log (ν.real Y)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const (Real.log (ν.real Y))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 <|
    (hmlog_lim.eventually (Metric.ball_mem_nhds 0 hε)).and
      (hlogY_lim.eventually (Metric.ball_mem_nhds 0 hε))
  obtain ⟨δ₃, hδ₃_pos, hunif_err⟩ := hunif K hK_comp hKO ε hε
  have hKY_comp : IsCompact (prodLpSet K Y) := (hK_comp.prod hY_comp).image continuous_toLp_prod
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.uniformContinuousOn_iff.1
    (hKY_comp.uniformContinuousOn_of_continuous hg_K) (ε / 2) (half_pos hε)
  refine Filter.mem_prod_iff.2 ⟨Metric.ball x₀ (min r r₁),
    Metric.ball_mem_nhds x₀ (lt_min hr_pos hr₁_pos),
    Ioo 0 (min δ₁ (min δ₂ δ₃)),
    Ioo_mem_nhdsGT (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)), ?_⟩
  rintro ⟨x, μ⟩ ⟨hx, hμ⟩
  dsimp only
  have hxK : x ∈ K := Metric.mem_closedBall.2 (hx.trans_le (min_le_left _ _)).le
  have hx₀K : x₀ ∈ K := Metric.mem_closedBall_self hr_pos.le
  have hx_r₁ : dist x x₀ < r₁ := hx.trans_le (min_le_right _ _)
  have hμ1 : μ ∈ Ioo 0 δ₁ := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμ2 : μ ∈ Ioo 0 δ₂ := ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hμ3 : μ ∈ Ioo 0 δ₃ := ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hg_slice : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x, y))) Y :=
    hg_K.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxK, hy⟩
  have hg_slice₀ : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x₀, y))) Y :=
    hg_K.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx₀K, hy⟩
  have hgμ_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Y :=
    (hsm.contDiffOn hμ.1).continuousOn.comp
      (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hKO hxK, hYO hy⟩
  set Zg : ℝ := entropicPartitionIntegral ν Y (fun _ z ↦ g z) μ x
  set Zμ : ℝ := entropicPartitionIntegral ν Y gμ μ x
  have hZg_pos : 0 < Zg := entropicPartitionIntegral_pos hY_comp hY_pos hν hμ.1 hg_slice
  have hZμ_pos : 0 < Zμ := entropicPartitionIntegral_pos hY_comp hY_pos hν hμ.1 hgμ_slice
  have hY_meas : MeasurableSet Y := hY_comp.isClosed.measurableSet
  have hZg_int : IntegrableOn (fun y : F ↦ Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y)))) Y ν :=
    integrableOn_exp_slice hY_comp hY_meas hν (-μ⁻¹) hg_slice
  have hZμ_int : IntegrableOn (fun y : F ↦ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y)))) Y ν :=
    integrableOn_exp_slice hY_comp hY_meas hν (-μ⁻¹) hgμ_slice
  have hZg_le : Zg ≤ ν.real Y * Real.exp (-μ⁻¹ * bilevelValueFun Y g x) := by
    have hbdd := bddBelow_image_of_nonempty_bilevelArgminSet
      (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice).1
    have hpt : ∀ y ∈ Y, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ≤
        Real.exp (-μ⁻¹ * bilevelValueFun Y g x) := fun y hy ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left (bilevelValueFun_le_of_mem hbdd hy)
        (neg_nonpos.2 (inv_nonneg.2 hμ.1.le)))
    simpa [Zg, entropicPartitionIntegral_apply, setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hZg_int (integrableOn_const hν) hY_meas hpt
  have hv_Zg_lb : bilevelValueFun Y g x - ε < -μ * Real.log Zg := by
    have hlog := Real.log_le_log hZg_pos hZg_le
    rw [Real.log_mul hν_real_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hμ.1.le)
    have heq : -μ * (Real.log (ν.real Y) + -μ⁻¹ * bilevelValueFun Y g x) =
        bilevelValueFun Y g x - μ * Real.log (ν.real Y) := by field_simp [hμ.1.ne']; ring
    have hlogY : |μ * Real.log (ν.real Y)| < ε := by
      simpa [Real.dist_0_eq_abs] using (hδ₂ hμ2).2
    linarith [(abs_lt.1 hlogY).2]
  have hv_Zg_ub : -μ * Real.log Zg < bilevelValueFun Y g x + 2 * ε := by
    have hpow := hlb_int μ hμ1 x hxK
    change τ * (μ * ν.real Y) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤ Zg ^ μ at hpow
    have hpos_lhs : 0 < τ * (μ * ν.real Y) ^ μ * Real.exp (-bilevelValueFun Y g x) :=
      mul_pos (mul_pos hτ_pos (Real.rpow_pos_of_pos (mul_pos hμ.1 hν_real_pos) _))
        (Real.exp_pos _)
    have hlog := Real.log_le_log hpos_lhs hpow
    rw [Real.log_mul (mul_pos hτ_pos (Real.rpow_pos_of_pos (mul_pos hμ.1 hν_real_pos) _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul hτ_pos.ne' (Real.rpow_pos_of_pos (mul_pos hμ.1 hν_real_pos) _).ne',
      Real.log_rpow (mul_pos hμ.1 hν_real_pos), Real.log_rpow hZg_pos, Real.log_exp] at hlog
    have hτ_log : -ε < Real.log τ := by
      have := Real.log_lt_log (Real.exp_pos _) hτ_gt; rwa [Real.log_exp] at this
    have hmlog_bd : |μ * Real.log (μ * ν.real Y)| < ε := by
      simpa [Real.dist_0_eq_abs] using (hδ₂ hμ2).1
    linarith [(abs_lt.1 hmlog_bd).1]
  have hpert : |(-μ * Real.log Zμ) - (-μ * Real.log Zg)| ≤ ε := by
    have hlo_pt : ∀ y ∈ Y,
        Real.exp (-μ⁻¹ * ε) * Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ≤
          Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) := fun y hy ↦ by
      rw [← Real.exp_add, Real.exp_le_exp]
      have herr := (abs_lt.1 (hunif_err μ hμ3 x hxK y hy)).2
      have hmul := mul_le_mul_of_nonpos_left (by linarith : gμ μ (WithLp.toLp 2 (x, y)) ≤
        g (WithLp.toLp 2 (x, y)) + ε) (neg_nonpos.2 (inv_nonneg.2 hμ.1.le))
      linarith
    have hhi_pt : ∀ y ∈ Y,
        Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) ≤
          Real.exp (μ⁻¹ * ε) * Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) := fun y hy ↦ by
      rw [← Real.exp_add, Real.exp_le_exp]
      have herr := (abs_lt.1 (hunif_err μ hμ3 x hxK y hy)).1
      have hmul := mul_le_mul_of_nonpos_left (by linarith : g (WithLp.toLp 2 (x, y)) - ε ≤
        gμ μ (WithLp.toLp 2 (x, y))) (neg_nonpos.2 (inv_nonneg.2 hμ.1.le))
      linarith
    have hlo_int : Real.exp (-μ⁻¹ * ε) * Zg ≤ Zμ := by
      have hint := setIntegral_mono_on (hZg_int.const_mul _) hZμ_int hY_meas hlo_pt
      simpa [Zg, Zμ, entropicPartitionIntegral_apply, integral_const_mul] using hint
    have hhi_int : Zμ ≤ Real.exp (μ⁻¹ * ε) * Zg := by
      have hint := setIntegral_mono_on hZμ_int (hZg_int.const_mul _) hY_meas hhi_pt
      simpa [Zg, Zμ, entropicPartitionIntegral_apply, integral_const_mul] using hint
    have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos _) hZg_pos) hlo_int
    have hlog_hi := Real.log_le_log hZμ_pos hhi_int
    rw [Real.log_mul (Real.exp_pos _).ne' hZg_pos.ne', Real.log_exp] at hlog_lo hlog_hi
    have hmul_lo := mul_le_mul_of_nonpos_left hlog_lo (neg_nonpos.2 hμ.1.le)
    have hmul_hi := mul_le_mul_of_nonpos_left hlog_hi (neg_nonpos.2 hμ.1.le)
    have h1 : -μ * (-μ⁻¹ * ε + Real.log Zg) = -μ * Real.log Zg + ε := by
      field_simp [hμ.1.ne']; ring
    have h2 : -μ * (μ⁻¹ * ε + Real.log Zg) = -μ * Real.log Zg - ε := by
      field_simp [hμ.1.ne']; ring
    rw [h1] at hmul_lo; rw [h2] at hmul_hi
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hv_cont_err : |bilevelValueFun Y g x - bilevelValueFun Y g x₀| < ε := by
    have hdiff_y : ∀ y ∈ Y, |g (WithLp.toLp 2 (x, y)) - g (WithLp.toLp 2 (x₀, y))| < ε / 2 :=
      fun y hy ↦ by
        have hsub_lp : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y) =
            WithLp.toLp 2 (x - x₀, (0 : F)) := by
          apply WithLp.ofLp_injective 2; ext <;> simp
        have hdeq : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x₀, y)) = dist x x₀ := by
          rw [dist_eq_norm, hsub_lp, WithLp.norm_toLp_fst, ← dist_eq_norm]
        simpa [Real.dist_eq] using hr₁ (WithLp.toLp 2 (x, y)) (mem_prodLpSet_iff.2 ⟨hxK, hy⟩)
          (WithLp.toLp 2 (x₀, y)) (mem_prodLpSet_iff.2 ⟨hx₀K, hy⟩) (hdeq.symm ▸ hx_r₁)
    have hbdd₀ := bddBelow_image_of_nonempty_bilevelArgminSet
      (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice₀).1
    obtain ⟨y₀, hy₀⟩ :=
      (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice₀).1
    have hbdd_x := bddBelow_image_of_nonempty_bilevelArgminSet
      (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice).1
    have hv_lo : bilevelValueFun Y g x₀ - ε / 2 ≤ bilevelValueFun Y g x :=
      le_bilevelValueFun_of_forall hY_supp.1 fun y hy ↦ by
        have := (abs_lt.1 (hdiff_y y hy)).1
        linarith [bilevelValueFun_le_of_mem hbdd₀ hy]
    have hv_hi : bilevelValueFun Y g x < bilevelValueFun Y g x₀ + ε / 2 := by
      have := (abs_lt.1 (hdiff_y y₀ (mem_bilevelArgminSet_iff.1 hy₀).1)).2
      have hvx := bilevelValueFun_le_of_mem hbdd_x (mem_bilevelArgminSet_iff.1 hy₀).1
      rw [bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀]; linarith
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  change dist (entropicCompactValueFun ν Y gμ μ x) (bilevelValueFun Y g x₀) < ε4
  rw [Real.dist_eq, show entropicCompactValueFun ν Y gμ μ x = -μ * Real.log Zμ from rfl]
  have h1 := abs_sub_le (-μ * Real.log Zμ) (-μ * Real.log Zg) (bilevelValueFun Y g x₀)
  have h2 := abs_sub_le (-μ * Real.log Zg) (bilevelValueFun Y g x) (bilevelValueFun Y g x₀)
  have hzg_err : |(-μ * Real.log Zg) - bilevelValueFun Y g x| < 2 * ε :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  dsimp [ε] at *; linarith

/-- **Sharpness witness (omitted convexity / full-measure support) for
`\label{lemma:integral_lower_bound}` (isolated measure-0 point)**: under §1's standing convexity
assumption on `Y` (`smoothing_bilevel.tex:527`) together with `0 < volume Y`, Lebesgue measure
automatically satisfies `HasFullMeasureSupport volume Y`, whereas for nonconvex compact `Y` (or
general measures `ν`) `HasFullMeasureSupport ν Y` cannot be omitted. If `Y = {0} ∪ [1, 2]`,
`Y ⊆ ball 0 3` is compact with `0 < volume Y < ⊤`, `g(x, y) = y^2` is `C¹`, globally convex, and
`6`-Lipschitz on `ℝ × ball 0 3`, and `K = {0}`, then `bilevelValueFun Y g 0 = 0`, yet
`∫_Y exp (-μ⁻¹ y^2) dy ≤ exp (-μ⁻¹)` so the integral lower bound fails for `τ = 3 / 4`. -/
theorem not_integral_exp_neg_lower_bound_isolated_point :
    let Y : Set ℝ := insert 0 (Icc 1 2)
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.snd ^ 2
    IsCompact Y ∧ (0 : ENNReal) < volume Y ∧ volume Y ≠ ⊤ ∧
      Y ⊆ Metric.ball 0 3 ∧ ContDiff ℝ 1 g ∧ ConvexOn ℝ Set.univ g ∧
      LipschitzOnWith 6 g (prodLpSet Set.univ (Metric.ball 0 3)) ∧
      ¬ ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ x ∈ ({0} : Set ℝ),
        (3 / 4 : ℝ) * (μ * (volume : Measure ℝ).real Y) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤
          (∫ y in Y, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y)))) ^ μ := by
  dsimp only
  let Y : Set ℝ := insert 0 (Icc (1 : ℝ) 2)
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.snd ^ 2
  have hY_comp : IsCompact Y := isCompact_singleton.union isCompact_Icc
  have hvol_Icc : (volume : Measure ℝ) (Icc 1 2) = 1 := by simp only [Real.volume_Icc]; norm_num
  have hvol_eq : (volume : Measure ℝ) Y = 1 := le_antisymm
    ((measure_union_le ({0} : Set ℝ) (Icc 1 2)).trans (by simp [measure_singleton, hvol_Icc]))
    (hvol_Icc ▸ measure_mono (subset_insert 0 (Icc 1 2)))
  have hvol_real : (volume : Measure ℝ).real Y = 1 := by simp [Measure.real_def, hvol_eq]
  have hY_sub : Y ⊆ Metric.ball (0 : ℝ) 3 := fun y hy ↦ by
    rcases hy with rfl | ⟨hy1, hy2⟩
    · simp [Metric.mem_ball]
    · rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  have hg_cd : ContDiff ℝ 1 g :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff).pow 2
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hsnd : (a • z₁ + b • z₂).snd = a * z₁.snd + b * z₂.snd := rfl
    simp only [smul_eq_mul, g, hsnd]
    have hdiff : a * z₁.snd ^ 2 + b * z₂.snd ^ 2 - (a * z₁.snd + b * z₂.snd) ^ 2 =
        a * b * (z₁.snd - z₂.snd) ^ 2 := by
      calc a * z₁.snd ^ 2 + b * z₂.snd ^ 2 - (a * z₁.snd + b * z₂.snd) ^ 2
          = a * (a + b) * z₁.snd ^ 2 + b * (a + b) * z₂.snd ^ 2 -
              (a * z₁.snd + b * z₂.snd) ^ 2 := by rw [hab]; ring
        _ = a * b * (z₁.snd - z₂.snd) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (z₁.snd - z₂.snd) ^ 2 := by positivity
    linarith
  have hg_lip : LipschitzOnWith 6 g (prodLpSet Set.univ (Metric.ball 0 3)) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [mem_prodLpSet_iff] at hz₁ hz₂
    have h1 : |z₁.snd| < 3 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hz₁.2
    have h2 : |z₂.snd| < 3 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hz₂.2
    have hsum : |z₁.snd + z₂.snd| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith)
    have hsnd : |z₁.snd - z₂.snd| ≤ dist z₁ z₂ := by
      have hle : ‖(z₁ - z₂).snd‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [prodLp_norm_sq]; linarith [sq_nonneg ‖(z₁ - z₂).fst‖]
      have hle' := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs,
        ← dist_eq_norm] at hle'
    rw [Real.dist_eq, NNReal.coe_ofNat]
    calc |z₁.snd ^ 2 - z₂.snd ^ 2|
        = |z₁.snd + z₂.snd| * |z₁.snd - z₂.snd| := by rw [← abs_mul]; ring_nf
      _ ≤ 6 * dist z₁ z₂ := mul_le_mul hsum hsnd (abs_nonneg _) (by norm_num)
  have hv0 : bilevelValueFun Y g 0 = 0 := by
    have h0 : (0 : ℝ) ∈ bilevelArgminSet Y g 0 :=
      mem_bilevelArgminSet_iff.2 ⟨Or.inl rfl, fun y _ ↦ by
        change (0 : ℝ) ^ 2 ≤ y ^ 2; norm_num; positivity⟩
    simpa [g] using bilevelValueFun_eq_of_mem_bilevelArgminSet h0
  refine ⟨hY_comp, by rw [hvol_eq]; exact zero_lt_one,
    by rw [hvol_eq]; exact ENNReal.one_ne_top, hY_sub, hg_cd, hg_conv, hg_lip, ?_⟩
  rintro ⟨δ, hδ_pos, hbd⟩
  have hm_lim : Tendsto (fun μ : ℝ ↦ μ * Real.log μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have hneg : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  obtain ⟨μ, hμ_mem, hμ_gt⟩ := ((hm_lim.eventually (Ioi_mem_nhds hneg)).and
    (Ioo_mem_nhdsGT hδ_pos)).exists
  have hμ_pos : 0 < μ := hμ_gt.1
  have hpow_gt : (2 / 3 : ℝ) < μ ^ μ := by
    refine (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos hμ_pos μ)).1 ?_
    rw [Real.log_rpow hμ_pos]; exact hμ_mem
  have hineq := hbd μ hμ_gt 0 rfl
  rw [hvol_real, mul_one, hv0, neg_zero, Real.exp_zero, mul_one] at hineq
  have hae : Y =ᵐ[volume] Icc (1 : ℝ) 2 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun a ha ↦ ?_) (measure_singleton 0),
      by rw [sdiff_eq_empty.2 (subset_insert 0 (Icc 1 2))]; simp⟩
    simp only [Y, Set.mem_sdiff, mem_insert_iff] at ha; tauto
  have hint_ub : ∫ y in Y, Real.exp (-μ⁻¹ * (WithLp.toLp 2 ((0 : ℝ), y)).snd ^ 2) ≤
      Real.exp (-μ⁻¹) := by
    have hY_eq : (∫ y in Y, Real.exp (-μ⁻¹ * y ^ 2)) =
        ∫ y in Icc (1 : ℝ) 2, Real.exp (-μ⁻¹ * y ^ 2) := setIntegral_congr_set hae
    have hIcc_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-μ⁻¹ * y ^ 2)) (Icc 1 2) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_Icc
    have hpt : ∀ y ∈ Icc (1 : ℝ) 2, Real.exp (-μ⁻¹ * y ^ 2) ≤ Real.exp (-μ⁻¹) := fun y hy ↦ by
      rw [Real.exp_le_exp]
      have hy_sq : (1 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
      nlinarith [inv_pos.2 hμ_pos]
    have hle := setIntegral_mono_on hIcc_int (integrableOn_const (by simp)) measurableSet_Icc hpt
    simp only [WithLp.toLp_snd] at *; rw [hY_eq]
    refine hle.trans_eq ?_
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num
  have hpow_ub : (∫ y in Y, Real.exp (-μ⁻¹ * (WithLp.toLp 2 ((0 : ℝ), y)).snd ^ 2)) ^ μ ≤
      Real.exp (-1) := by
    have hnn : 0 ≤ ∫ y in Y, Real.exp (-μ⁻¹ * (WithLp.toLp 2 ((0 : ℝ), y)).snd ^ 2) :=
      setIntegral_nonneg hY_comp.isClosed.measurableSet fun _ _ ↦ (Real.exp_pos _).le
    have h1 := Real.rpow_le_rpow hnn hint_ub hμ_pos.le
    rw [← Real.exp_mul, show (-μ⁻¹) * μ = -1 from by field_simp [hμ_pos.ne']] at h1
    exact h1
  have hexp_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h1
  linarith [hineq.trans (hpow_ub.trans hexp_lt.le)]

/-- **Sharpness witness (omitted convexity / full-measure support) for
`\label{thm:smoothing_integral}` (isolated measure-0 point)**: under §1's standing convexity
assumption on `Y` (`smoothing_bilevel.tex:527`) together with `0 < volume Y`, Lebesgue measure
automatically satisfies `HasFullMeasureSupport volume Y`, whereas for nonconvex compact `Y` (or
general measures `ν`) `HasFullMeasureSupport ν Y` cannot be omitted. With
`Y = {0} ∪ [1, 2] ⊆ ball 0 3`, `g(x, y) = g_μ(x, y) = y^2`,
`entropicCompactValueFun volume Y gμ μ x ≥ 1` for all `x` and `μ > 0` while
`bilevelValueFun Y g 0 = 0`, so entropic smoothing fails despite `0 < volume Y < ⊤`. -/
theorem not_isSmoothApproxFamilyOn_entropicCompactValueFun_isolated_point :
    let Y : Set ℝ := insert 0 (Icc 1 2)
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.snd ^ 2
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    IsCompact Y ∧ (0 : ENNReal) < volume Y ∧ volume Y ≠ ⊤ ∧
      Y ⊆ Metric.ball 0 3 ∧ ContDiff ℝ 1 g ∧ ConvexOn ℝ Set.univ g ∧
      LipschitzOnWith 6 g (prodLpSet Set.univ (Metric.ball 0 3)) ∧
      IsSmoothApproxFamilyOn (prodLpSet Set.univ (Metric.ball 0 3)) g gμ ∧
      IsSmoothApproxFamilyOn Set.univ g gμ ∧
      IsUniformSmoothApproxOn Set.univ Y g gμ ∧
      ¬ IsSmoothApproxFamilyOn Set.univ (bilevelValueFun Y g)
        (entropicCompactValueFun volume Y gμ) := by
  dsimp only
  let Y : Set ℝ := insert 0 (Icc (1 : ℝ) 2)
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.snd ^ 2
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  have hY_comp : IsCompact Y := isCompact_singleton.union isCompact_Icc
  have hvol_Icc : (volume : Measure ℝ) (Icc 1 2) = 1 := by simp only [Real.volume_Icc]; norm_num
  have hvol_eq : (volume : Measure ℝ) Y = 1 := le_antisymm
    ((measure_union_le ({0} : Set ℝ) (Icc 1 2)).trans (by simp [measure_singleton, hvol_Icc]))
    (hvol_Icc ▸ measure_mono (subset_insert 0 (Icc 1 2)))
  have hY_sub : Y ⊆ Metric.ball (0 : ℝ) 3 := fun y hy ↦ by
    rcases hy with rfl | ⟨hy1, hy2⟩
    · simp [Metric.mem_ball]
    · rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  have hv0 : bilevelValueFun Y g 0 = 0 := by
    have h0 : (0 : ℝ) ∈ bilevelArgminSet Y g 0 :=
      mem_bilevelArgminSet_iff.2 ⟨Or.inl rfl, fun y _ ↦ by
        change (0 : ℝ) ^ 2 ≤ y ^ 2; norm_num; positivity⟩
    simpa [g] using bilevelValueFun_eq_of_mem_bilevelArgminSet h0
  have hcd : ContDiff ℝ 1 g :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff).pow 2
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hsnd : (a • z₁ + b • z₂).snd = a * z₁.snd + b * z₂.snd := rfl
    simp only [smul_eq_mul, g, hsnd]
    have hdiff : a * z₁.snd ^ 2 + b * z₂.snd ^ 2 - (a * z₁.snd + b * z₂.snd) ^ 2 =
        a * b * (z₁.snd - z₂.snd) ^ 2 := by
      calc a * z₁.snd ^ 2 + b * z₂.snd ^ 2 - (a * z₁.snd + b * z₂.snd) ^ 2
          = a * (a + b) * z₁.snd ^ 2 + b * (a + b) * z₂.snd ^ 2 -
              (a * z₁.snd + b * z₂.snd) ^ 2 := by rw [hab]; ring
        _ = a * b * (z₁.snd - z₂.snd) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (z₁.snd - z₂.snd) ^ 2 := by positivity
    linarith
  have hg_lip : LipschitzOnWith 6 g (prodLpSet Set.univ (Metric.ball 0 3)) := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [mem_prodLpSet_iff] at hz₁ hz₂
    have h1 : |z₁.snd| < 3 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hz₁.2
    have h2 : |z₂.snd| < 3 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hz₂.2
    have hsum : |z₁.snd + z₂.snd| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith)
    have hsnd : |z₁.snd - z₂.snd| ≤ dist z₁ z₂ := by
      have hle : ‖(z₁ - z₂).snd‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [prodLp_norm_sq]; linarith [sq_nonneg ‖(z₁ - z₂).fst‖]
      have hle' := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs,
        ← dist_eq_norm] at hle'
    rw [Real.dist_eq, NNReal.coe_ofNat]
    calc |z₁.snd ^ 2 - z₂.snd ^ 2|
        = |z₁.snd + z₂.snd| * |z₁.snd - z₂.snd| := by rw [← abs_mul]; ring_nf
      _ ≤ 6 * dist z₁ z₂ := mul_le_mul hsum hsnd (abs_nonneg _) (by norm_num)
  have hsm : IsSmoothApproxFamilyOn Set.univ g gμ :=
    ⟨fun _ _ ↦ hcd.contDiffOn, fun z₀ _ ↦ (hcd.continuous.tendsto z₀).comp tendsto_fst⟩
  have hsm_ball : IsSmoothApproxFamilyOn (prodLpSet Set.univ (Metric.ball 0 3)) g gμ :=
    hsm.mono (subset_univ _)
  have hunif : IsUniformSmoothApproxOn Set.univ Y g gμ := fun _ _ _ ε hε ↦
    ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [gμ] using hε⟩
  refine ⟨hY_comp, by rw [hvol_eq]; exact zero_lt_one,
    by rw [hvol_eq]; exact ENNReal.one_ne_top, hY_sub, hcd, hg_conv, hg_lip,
    hsm_ball, hsm, hunif, fun hsm_v ↦ ?_⟩
  have htend := hsm_v.2 0 (mem_univ _)
  have hae : Y =ᵐ[volume] Icc (1 : ℝ) 2 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun a ha ↦ ?_) (measure_singleton 0),
      by rw [sdiff_eq_empty.2 (subset_insert 0 (Icc 1 2))]; simp⟩
    simp only [Y, Set.mem_sdiff, mem_insert_iff] at ha; tauto
  have hge_one : ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      (1 : ℝ) ≤ entropicCompactValueFun volume Y gμ p.2 p.1 := by
    refine Filter.mem_prod_iff.2 ⟨univ, univ_mem, Ioi 0, self_mem_nhdsWithin, ?_⟩
    rintro ⟨x, μ⟩ ⟨_, hμ : 0 < μ⟩
    have hY_eq : entropicPartitionIntegral volume Y gμ μ x =
        ∫ y in Icc (1 : ℝ) 2, Real.exp (-μ⁻¹ * y ^ 2) := by
      simp only [entropicPartitionIntegral_apply, gμ, g, WithLp.toLp_snd]
      exact setIntegral_congr_set hae
    have hIcc_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-μ⁻¹ * y ^ 2)) (Icc 1 2) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn.integrableOn_Icc
    have hZ_pos : 0 < entropicPartitionIntegral volume Y gμ μ x := by
      rw [hY_eq]
      have hlo : ∀ y ∈ Icc (1 : ℝ) 2, Real.exp (-μ⁻¹ * 4) ≤ Real.exp (-μ⁻¹ * y ^ 2) :=
        fun y hy ↦ Real.exp_le_exp.2 (by
          have : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
          nlinarith [inv_pos.2 hμ])
      have hge := setIntegral_ge_of_const_le measurableSet_Icc (by simp) hlo hIcc_int
      rw [smul_eq_mul, Real.volume_real_Icc] at hge
      exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hge
    have hZ_le : entropicPartitionIntegral volume Y gμ μ x ≤ Real.exp (-μ⁻¹) := by
      rw [hY_eq]
      have hpt : ∀ y ∈ Icc (1 : ℝ) 2, Real.exp (-μ⁻¹ * y ^ 2) ≤ Real.exp (-μ⁻¹) := fun y hy ↦ by
        rw [Real.exp_le_exp]
        have : (1 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
        nlinarith [inv_pos.2 hμ]
      exact (setIntegral_mono_on hIcc_int (integrableOn_const (by simp)) measurableSet_Icc hpt
        ).trans_eq (by
          simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num)
    have hlog := Real.log_le_log hZ_pos hZ_le
    rw [Real.log_exp] at hlog
    change (1 : ℝ) ≤ entropicCompactValueFun volume Y gμ μ x
    rw [entropicCompactValueFun_apply]
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hμ.le)
    rwa [show -μ * -μ⁻¹ = 1 from by field_simp [hμ.ne']] at hmul
  have h1 : (1 : ℝ) ≤ bilevelValueFun Y g 0 := ge_of_tendsto htend hge_one
  linarith [h1, hv0]

/-- **Sharpness counterexample for `\label{lemma:integral_lower_bound}` without boundedness of
`Ω`**: for `O_X = Ω = ℝ` (`IsOpen Ω`, `Convex ℝ Ω`, `closure Ω ⊆ O_X`), `Y = [0, 1]`
(`IsCompact Y`, `Convex ℝ Y`, `HasFullMeasureSupport volume Y`), and `g(x, y) = exp x * y`
(`ContDiff ℝ 1 g`, `LocallyLipschitz g`), no uniform `δ > 0` for `τ = 1 / 2` satisfies the lower
bound of `\label{lemma:integral_lower_bound}` across all `x ∈ closure Ω` and `μ ∈ (0, δ)`. -/
theorem not_integral_exp_neg_lower_bound_unbounded_omega :
    let O_X : Set ℝ := Set.univ
    let Ω : Set ℝ := Set.univ
    let Y : Set ℝ := Icc 0 1
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ Real.exp z.fst * z.snd
    IsOpen Ω ∧ Convex ℝ Ω ∧ closure Ω ⊆ O_X ∧ IsCompact Y ∧
      HasFullMeasureSupport volume Y ∧ ContDiff ℝ 1 g ∧ LocallyLipschitz g ∧
      ¬ ∃ δ > 0, ∀ x ∈ closure Ω, ∀ μ ∈ Ioo 0 δ,
        (1 / 2 : ℝ) * (μ * (volume : Measure ℝ).real Y) ^ μ *
            Real.exp (-bilevelValueFun Y g x) ≤
          (∫ y in Y, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y)))) ^ μ := by
  dsimp only
  let Y : Set ℝ := Icc (0 : ℝ) 1
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ Real.exp z.fst * z.snd
  have hg_cd : ContDiff ℝ 1 g := by
    let fstL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
    let sndL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
    exact fstL.contDiff.exp.mul sndL.contDiff
  have hg_llip : LocallyLipschitz g := hg_cd.locallyLipschitz
  refine ⟨isOpen_univ, convex_univ, subset_univ _, isCompact_Icc,
    hasFullMeasureSupport_Icc zero_lt_one, hg_cd, hg_llip, ?_⟩
  rintro ⟨δ, hδ_pos, hbd⟩
  let μ : ℝ := min (δ / 2) (1 / 2)
  have hμ_pos : 0 < μ := lt_min (half_pos hδ_pos) (by norm_num)
  have hμ_lt_δ : μ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hμ_le_half : μ ≤ 1 / 2 := min_le_right _ _
  let a : ℝ := (1 / 4 : ℝ) ^ (μ⁻¹) * (μ / 2)
  have hrpow_pos : 0 < (1 / 4 : ℝ) ^ (μ⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow_lt1 : (1 / 4 : ℝ) ^ (μ⁻¹) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.2 hμ_pos)
  have ha_pos : 0 < a := mul_pos hrpow_pos (half_pos hμ_pos)
  have ha_lt1 : a < 1 := by
    calc a < 1 * (μ / 2) := mul_lt_mul_of_pos_right hrpow_lt1 (half_pos hμ_pos)
      _ ≤ 1 / 4 := by linarith
      _ < 1 := by norm_num
  have hlog_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt1
  let x : ℝ := Real.log (μ * (-Real.log a) / a + 1)
  have hx_arg_pos : 0 < μ * (-Real.log a) / a + 1 :=
    add_pos (div_pos (mul_pos hμ_pos (neg_pos.2 hlog_neg)) ha_pos) zero_lt_one
  have hexpx : Real.exp x = μ * (-Real.log a) / a + 1 := Real.exp_log hx_arg_pos
  have hvx : bilevelValueFun Y g x = 0 := by
    have h0 : (0 : ℝ) ∈ bilevelArgminSet Y g x :=
      mem_bilevelArgminSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun y hy ↦ by
        change Real.exp x * 0 ≤ Real.exp x * y
        exact mul_le_mul_of_nonneg_left hy.1 (Real.exp_pos x).le⟩
    simpa [g] using bilevelValueFun_eq_of_mem_bilevelArgminSet h0
  let φ : ℝ → ℝ := fun y ↦ Real.exp (-μ⁻¹ * (Real.exp x * y))
  have hφ_int : IntegrableOn φ Y :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))
      ).continuousOn.integrableOn_Icc
  have hsplit : Y = Icc 0 a ∪ Ioc a 1 := (Icc_union_Ioc_eq_Icc ha_pos.le ha_lt1.le).symm
  have hint_le : ∫ y in Y, φ y ≤ 2 * a := by
    have hdisj : Disjoint (Icc 0 a) (Ioc a 1) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_gt h2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hφ_int.mono_set (Icc_subset_Icc_right ha_lt1.le))
      (hφ_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha_pos.le)))]
    have hp1 : ∫ y in Icc 0 a, φ y ≤ a := by
      have hpt1 : ∀ y ∈ Icc 0 a, φ y ≤ 1 := fun y hy ↦ by
        change Real.exp (-μ⁻¹ * (Real.exp x * y)) ≤ 1
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 hμ_pos.le))
          (mul_nonneg (Real.exp_pos x).le hy.1)
      have hc1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 a) :=
        continuousOn_const.integrableOn_Icc
      have h1 := setIntegral_mono_on (hφ_int.mono_set (Icc_subset_Icc_right ha_lt1.le))
        hc1 measurableSet_Icc hpt1
      simpa [Real.volume_real_Icc, ha_pos.le] using h1
    have hp2 : ∫ y in Ioc a 1, φ y ≤ a := by
      have hexp_a : Real.exp (-μ⁻¹ * (Real.exp x * a)) ≤ a := by
        conv_rhs => rw [← Real.exp_log ha_pos]
        rw [Real.exp_le_exp]
        have heq : μ⁻¹ * (Real.exp x * a) = -Real.log a + μ⁻¹ * a := by
          rw [hexpx]; field_simp [hμ_pos.ne', ha_pos.ne']
        linarith [mul_pos (inv_pos.2 hμ_pos) ha_pos]
      have hpt2 : ∀ y ∈ Ioc a 1, φ y ≤ a := fun y hy ↦ by
        refine (Real.exp_le_exp.2 ?_).trans hexp_a
        have hle : Real.exp x * a ≤ Real.exp x * y :=
          mul_le_mul_of_nonneg_left hy.1.le (Real.exp_pos x).le
        exact mul_le_mul_of_nonpos_left hle (neg_nonpos.2 (inv_nonneg.2 hμ_pos.le))
      have hc2 : IntegrableOn (fun _ : ℝ ↦ a) (Ioc a 1) :=
        continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h2 := setIntegral_mono_on
        (hφ_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha_pos.le)))
        hc2 measurableSet_Ioc hpt2
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha_lt1.le] at h2
      exact h2.trans (by nlinarith [ha_pos, ha_lt1])
    linarith
  have h2a_eq : 2 * a = (1 / 4 : ℝ) ^ (μ⁻¹) * μ := by dsimp [a]; ring
  have hint_nn : 0 ≤ ∫ y in Y, φ y :=
    setIntegral_nonneg measurableSet_Icc fun y _ ↦ (Real.exp_pos _).le
  have hrpow_le : (∫ y in Y, φ y) ^ μ ≤ (1 / 4 : ℝ) * μ ^ μ := by
    calc (∫ y in Y, φ y) ^ μ ≤ ((1 / 4 : ℝ) ^ (μ⁻¹) * μ) ^ μ :=
          Real.rpow_le_rpow hint_nn (h2a_eq ▸ hint_le) hμ_pos.le
      _ = ((1 / 4 : ℝ) ^ (μ⁻¹)) ^ μ * μ ^ μ :=
          Real.mul_rpow hrpow_pos.le hμ_pos.le
      _ = (1 / 4 : ℝ) * μ ^ μ := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hμ_pos.ne', Real.rpow_one]
  have hspec := hbd x (by simp) μ ⟨hμ_pos, hμ_lt_δ⟩
  have hvolY : (volume : Measure ℝ).real Y = 1 := by simp [Y, Real.volume_real_Icc]
  rw [hvolY, mul_one, hvx, neg_zero, Real.exp_zero, mul_one] at hspec
  have hμ_rpow_pos : 0 < μ ^ μ := Real.rpow_pos_of_pos hμ_pos μ
  change (1 / 2 : ℝ) * μ ^ μ ≤ (∫ y in Y, φ y) ^ μ at hspec
  linarith

end EntropicCompactApproximation

end Papers.arxiv_2401_17852
