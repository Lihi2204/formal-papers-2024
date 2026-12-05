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
public import Papers.arxiv_2401_17852.EntropicCompactApprox
public import Papers.arxiv_2401_17852.QuadraticRegularizationBase

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact Entropic Gibbs Concentration and Uniform Partial Gradient Consistency

Section 4.1 Gibbs concentration outside the lower-level solution set and uniform partial
gradient consistency:

1. **Gibbs weight convergence**:
   `tendsto_entropicCompactGibbs_zero_of_notMem_argminSet`,
   `not_tendsto_entropicCompactGibbs_zero_isolated_point`, and
   `tendsto_setIntegral_entropicCompactGibbs_zero` (with the uniform lower bound
   `min_{y ∈ Z} g(x₀, y) - v(x₀) > 0`).
2. **Uniform partial gradient consistency**:
   `IsUniformPartialGradConsistentAt`, `IsUniformPartialGradConsistentOn`,
   `isUniformPartialGradConsistentAt_iff_infDist`, together with structural criteria for separable
   compositions (`add_comp_isUniformPartialGradConsistentAt`, Remark 4.9; further Lipschitz-`p`
   Remark 4.9 extensions live in `UniformPartialGradCriteria`) and hyperparameter learning
   (`hyperparamLowerObj_isUniformPartialGradConsistentAt`, Example 4.10).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 1. Gibbs Concentration Outside `S(x₀)` -/

section GibbsConcentration

/-- **Pointwise Gibbs vanishing outside `S(x₀)`**:
under compact `Y ⊆ O_Y` with `HasFullMeasureSupport ν Y` (`ν Y ≠ ⊤`) and uniform smooth
approximation `gμ → g`, for every `x₀ ∈ O_X` and `y' ∈ Y \ bilevelArgminSet Y g x₀`,
`entropicCompactGibbs ν Y gμ μ x y' → 0` as `(x, μ) → (x₀, 0⁺)`. -/
theorem tendsto_entropicCompactGibbs_zero_of_notMem_argminSet {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) {y' : F} (hy'Y : y' ∈ Y)
    (hy'_not : y' ∉ bilevelArgminSet Y g x₀) :
    Tendsto (fun p : E × ℝ ↦ entropicCompactGibbs ν Y gμ p.2 p.1 y')
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have hg_slice₀ : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x₀, y))) Y :=
    hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx₀, hy⟩
  have hbdd₀ := bddBelow_image_of_nonempty_bilevelArgminSet
    (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice₀).1
  have hv_lt : bilevelValueFun Y g x₀ < g (WithLp.toLp 2 (x₀, y')) := by
    refine lt_of_le_of_ne (bilevelValueFun_le_of_mem hbdd₀ hy'Y) fun heq ↦ hy'_not ?_
    exact (mem_bilevelArgminSet_iff_eq_bilevelValueFun hbdd₀).2 ⟨hy'Y, heq.symm⟩
  set c : ℝ := (-g (WithLp.toLp 2 (x₀, y')) + bilevelValueFun Y g x₀) / 2
  have hc_neg : c < 0 := by dsimp [c]; linarith
  have hv_sm := isSmoothApproxFamilyOn_entropicCompactValueFun
    hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif
  have hgμ_lim : Tendsto (fun p : E × ℝ ↦ gμ p.2 (WithLp.toLp 2 (p.1, y')))
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (g (WithLp.toLp 2 (x₀, y')))) := by
    have hmap : Tendsto (fun p : E × ℝ ↦ (WithLp.toLp 2 (p.1, y'), p.2))
        (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (WithLp.toLp 2 (x₀, y')) ×ˢ 𝓝[>] 0) :=
      (((continuous_toLp_prod.comp (continuous_id.prodMk continuous_const)).tendsto x₀).comp
        tendsto_fst).prodMk tendsto_snd
    exact (hsm.tendsto_prod
      (mem_prodLpSet_iff (z := WithLp.toLp 2 (x₀, y')).2 ⟨hx₀, hYO hy'Y⟩)).comp hmap
  have hdiff_lim : Tendsto (fun p : E × ℝ ↦
      -gμ p.2 (WithLp.toLp 2 (p.1, y')) + entropicCompactValueFun ν Y gμ p.2 p.1)
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (-g (WithLp.toLp 2 (x₀, y')) + bilevelValueFun Y g x₀)) :=
    hgμ_lim.neg.add (hv_sm.tendsto_prod hx₀)
  have hexp_lim : Tendsto (fun p : E × ℝ ↦ Real.exp (c / p.2)) (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun μ : ℝ ↦ μ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun μ : ℝ ↦ c / μ) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg hc_neg hinv
    exact (Real.tendsto_exp_atBot.comp hmul).comp tendsto_snd
  refine squeeze_zero' ?_ ?_ hexp_lim
  · filter_upwards [tendsto_fst.eventually (hO_X.mem_nhds hx₀),
      tendsto_snd.eventually self_mem_nhdsWithin] with p hx hμ
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ p.2 (WithLp.toLp 2 (p.1, y))) Y :=
      (hsm.contDiffOn hμ).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hYO hy⟩
    exact entropicCompactGibbs_nonneg hY_comp hY_supp.measure_pos hν hμ hgμ_slice y'
  · filter_upwards [tendsto_fst.eventually (hO_X.mem_nhds hx₀),
      tendsto_snd.eventually self_mem_nhdsWithin,
      hdiff_lim.eventually (Iio_mem_nhds (show -g (WithLp.toLp 2 (x₀, y')) +
        bilevelValueFun Y g x₀ < c by dsimp [c]; linarith))] with p hx hμ hlt
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ p.2 (WithLp.toLp 2 (p.1, y))) Y :=
      (hsm.contDiffOn hμ).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hYO hy⟩
    rw [entropicCompactGibbs_eq_exp_sub hY_comp hY_supp.measure_pos hν hμ hgμ_slice y',
      Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.2 hμ.le)
    simpa [div_eq_inv_mul] using hmul

/-- **Sharpness witness (omitted convexity / full-measure support) for
`\label{lemma:alpha_outside_solutionset}`**: under §1's standing convexity of `Y`
(`smoothing_bilevel.tex:527`) together with `0 < volume Y`, Lebesgue measure automatically
satisfies `HasFullMeasureSupport volume Y`, whereas for nonconvex compact `Y` (or general measures
`ν`) `HasFullMeasureSupport ν Y` cannot be omitted. On `Y = {0} ∪ [1, 2] ⊆ ball 0 3` with
`g(x, y) = g_μ(x, y) = y^2`, all smoothing, convexity of `g`, Lipschitz, and uniform-approximation
hypotheses hold on `ℝ × ball 0 3` and `1 ∈ Y \ S(0)`, yet `α_μ(0, 1) ≥ 1` for all `μ > 0`. -/
theorem not_tendsto_entropicCompactGibbs_zero_isolated_point :
    let Y : Set ℝ := insert 0 (Icc 1 2)
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.snd ^ 2
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    IsCompact Y ∧ (0 : ENNReal) < volume Y ∧ volume Y ≠ ⊤ ∧
      Y ⊆ Metric.ball 0 3 ∧ ContDiff ℝ 1 g ∧ ConvexOn ℝ Set.univ g ∧
      LipschitzOnWith 6 g (prodLpSet Set.univ (Metric.ball 0 3)) ∧
      IsSmoothApproxFamilyOn (prodLpSet Set.univ (Metric.ball 0 3)) g gμ ∧
      IsUniformSmoothApproxOn Set.univ Y g gμ ∧
      (1 : ℝ) ∈ Y \ bilevelArgminSet Y g 0 ∧
      ¬ Tendsto (fun p : ℝ × ℝ ↦ entropicCompactGibbs volume Y gμ p.2 p.1 1)
        (𝓝 (0 : ℝ) ×ˢ 𝓝[>] 0) (𝓝 0) := by
  dsimp only
  let Y : Set ℝ := insert 0 (Icc (1 : ℝ) 2)
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.snd ^ 2
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  obtain ⟨hY_comp, hvol_pos, hvol_top, hY_sub, hg_cd, hg_conv, hg_lip, hsm_ball, _,
    hunif, _⟩ := not_isSmoothApproxFamilyOn_entropicCompactValueFun_isolated_point
  have hnot_min : (1 : ℝ) ∉ bilevelArgminSet Y g 0 := fun h ↦ by
    have hle := (mem_bilevelArgminSet_iff.1 h).2 (Or.inl rfl)
    change (1 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2 at hle; norm_num at hle
  refine ⟨hY_comp, hvol_pos, hvol_top, hY_sub, hg_cd, hg_conv, hg_lip, hsm_ball, hunif,
    ⟨Or.inr ⟨le_rfl, by norm_num⟩, hnot_min⟩, fun htend ↦ ?_⟩
  have hae : Y =ᵐ[volume] Icc (1 : ℝ) 2 := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun a ha ↦ ?_) (measure_singleton 0),
      by rw [sdiff_eq_empty.2 (subset_insert 0 (Icc 1 2))]; simp⟩
    simp only [Y, Set.mem_sdiff, mem_insert_iff] at ha; tauto
  have hge_one : ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      (1 : ℝ) ≤ entropicCompactGibbs volume Y gμ p.2 p.1 1 := by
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
        ).trans_eq (by simp [Real.volume_real_Icc]; norm_num)
    change (1 : ℝ) ≤ Real.exp (-μ⁻¹ * (WithLp.toLp 2 (x, (1 : ℝ))).snd ^ 2) /
      entropicPartitionIntegral volume Y gμ μ x
    rw [WithLp.toLp_snd, one_pow, mul_one, le_div_iff₀ hZ_pos, one_mul]
    exact hZ_le
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend hge_one
  linarith

/-- **Integrated Gibbs vanishing outside `S(x₀)`**: for any closed subset
`Z ⊆ Y \ bilevelArgminSet Y g x₀`,
`∫ y in Z, entropicCompactGibbs ν Y gμ μ x y ∂ν → 0` as `(x, μ) → (x₀, 0⁺)`. -/
theorem tendsto_setIntegral_entropicCompactGibbs_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y Y Z : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hZ_closed : IsClosed Z)
    (hZ_sub : Z ⊆ Y \ bilevelArgminSet Y g x₀) :
    Tendsto (fun p : E × ℝ ↦ ∫ y in Z, entropicCompactGibbs ν Y gμ p.2 p.1 y ∂ν)
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  have hZY : Z ⊆ Y := hZ_sub.trans sdiff_subset
  have hZ_comp : IsCompact Z := hY_comp.of_isClosed_subset hZ_closed hZY
  have hg_slice₀ : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x₀, y))) Y :=
    hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx₀, hy⟩
  have hbdd₀ := bddBelow_image_of_nonempty_bilevelArgminSet
    (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_supp.1 hY_comp hg_slice₀).1
  obtain ⟨y_Z, hy_Z_mem, hy_Z_min⟩ := hZ_comp.exists_isMinOn hZ_ne (hg_slice₀.mono hZY)
  set εZ : ℝ := g (WithLp.toLp 2 (x₀, y_Z)) - bilevelValueFun Y g x₀
  have hεZ_pos : 0 < εZ := by
    have hle := bilevelValueFun_le_of_mem hbdd₀ (hZY hy_Z_mem)
    refine sub_pos.2 (lt_of_le_of_ne hle fun heq ↦ (hZ_sub hy_Z_mem).2 ?_)
    exact (mem_bilevelArgminSet_iff_eq_bilevelValueFun hbdd₀).2 ⟨hZY hy_Z_mem, heq.symm⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hO_X x₀ hx₀
  let K : Set E := Metric.closedBall x₀ (r₀ / 2)
  have hK_comp : IsCompact K := isCompact_closedBall x₀ (r₀ / 2)
  have hKO : K ⊆ O_X := (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨δ₁, hδ₁_pos, hunif_err⟩ := hunif K hK_comp hKO (εZ / 4) (by positivity)
  have hg_K : ContinuousOn g (prodLpSet K Y) :=
    hg_cont.mono fun z hz ↦ mem_prodLpSet_iff.2 ⟨hKO (mem_prodLpSet_iff.1 hz).1,
      (mem_prodLpSet_iff.1 hz).2⟩
  obtain ⟨r₁, hr₁_pos, hg_uc⟩ := Metric.uniformContinuousOn_iff.1
    (((hK_comp.prod hY_comp).image continuous_toLp_prod).uniformContinuousOn_of_continuous hg_K)
    (εZ / 4) (by positivity)
  have hv_sm := isSmoothApproxFamilyOn_entropicCompactValueFun
    hO_X hO_Y hY_comp hYO hY_supp hν hsm hg_cont hunif
  obtain ⟨U_v, hU_v, V_v, hV_v, hv_ub⟩ := eventually_prod_iff.1 <|
    (hv_sm.tendsto_prod hx₀).eventually (Iio_mem_nhds (by linarith :
      bilevelValueFun Y g x₀ < bilevelValueFun Y g x₀ + εZ / 2))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.1 hU_v
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_v
  let r : ℝ := min (r₀ / 2) (min r₁ r₂)
  let δ : ℝ := min δ₁ δ₂
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (lt_min hr₁_pos hr₂_pos)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hub_one : ∀ x ∈ Metric.ball x₀ r, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Z,
      0 ≤ entropicCompactGibbs ν Y gμ μ x y ∧ entropicCompactGibbs ν Y gμ μ x y ≤ 1 := by
    intro x hx μ hμ y hyZ
    have hxK : x ∈ K := Metric.mem_closedBall.2 (hx.trans_le (min_le_left _ _)).le
    have hxO : x ∈ O_X := hKO hxK
    have hgμ_slice : ContinuousOn (fun y' : F ↦ gμ μ (WithLp.toLp 2 (x, y'))) Y :=
      (hsm.contDiffOn hμ.1).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y' hy' ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO hy'⟩
    refine ⟨entropicCompactGibbs_nonneg hY_comp hY_supp.measure_pos hν hμ.1 hgμ_slice y, ?_⟩
    rw [entropicCompactGibbs_eq_exp_sub hY_comp hY_supp.measure_pos hν hμ.1 hgμ_slice y,
      Real.exp_le_one_iff]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hμ.1.le) ?_
    have h1 := (abs_lt.1 (hunif_err μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
      x hxK y (hZY hyZ))).1
    have hdist_lp : dist (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x₀, y)) < r₁ := by
      have hsub_lp : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y) =
          WithLp.toLp 2 (x - x₀, (0 : F)) := prodLp_ext (by simp) (by simp)
      rw [dist_eq_norm, hsub_lp, WithLp.norm_toLp_fst, ← dist_eq_norm]
      exact hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (abs_lt.1 (by
      simpa [Real.dist_eq] using hg_uc (WithLp.toLp 2 (x, y))
        (mem_prodLpSet_iff.2 ⟨hxK, hZY hyZ⟩) (WithLp.toLp 2 (x₀, y))
        (mem_prodLpSet_iff.2 ⟨Metric.mem_closedBall_self (half_pos hr₀_pos).le, hZY hyZ⟩)
        hdist_lp)).1
    have h3 : entropicCompactValueFun ν Y gμ μ x < bilevelValueFun Y g x₀ + εZ / 2 :=
      hv_ub (hr₂_sub (Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_right _ _)) hx))
        (hδ₂_sub ⟨hμ.1, hμ.2.trans_le (min_le_right _ _)⟩)
    have h4 : g (WithLp.toLp 2 (x₀, y_Z)) ≤ g (WithLp.toLp 2 (x₀, y)) := hy_Z_min hyZ
    simp only [entropicCompactValueFun_apply, entropicPartitionIntegral_apply] at h3 ⊢
    dsimp [εZ] at h1 h2 h3; linarith
  refine Filter.tendsto_iff_seq_tendsto.2 fun p hp ↦ ?_
  obtain ⟨hx_lim, hμ_within⟩ := Filter.tendsto_prod_iff'.1 hp
  obtain ⟨hμ_lim, hμ_pos_ev⟩ := tendsto_nhdsWithin_iff.1 hμ_within
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    ((hx_lim.eventually (Metric.ball_mem_nhds x₀ hr_pos)).and
      (hμ_lim.eventually (Iio_mem_nhds hδ_pos))).and hμ_pos_ev
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  let xs : ℕ → E := fun k ↦ (p (k + N)).1
  let μs : ℕ → ℝ := fun k ↦ (p (k + N)).2
  have hxs_lim : Tendsto xs atTop (𝓝 x₀) := hx_lim.comp (tendsto_add_atTop_nat N)
  have hμs_lim : Tendsto μs atTop (𝓝 0) := hμ_lim.comp (tendsto_add_atTop_nat N)
  have hμs_pos : ∀ k, 0 < μs k := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
  have hxs_ball : ∀ k, xs k ∈ Metric.ball x₀ r := fun k ↦
    (hN (k + N) (Nat.le_add_left N k)).1.1
  have hμs_Ioo : ∀ k, μs k ∈ Ioo 0 δ := fun k ↦
    ⟨hμs_pos k, (hN (k + N) (Nat.le_add_left N k)).1.2⟩
  have hZ_meas : MeasurableSet Z := hZ_closed.measurableSet
  have hνZ_lt : ν Z < ⊤ := lt_of_le_of_lt (measure_mono hZY) (lt_top_iff_ne_top.2 hν)
  have hmeas : ∀ k, AEStronglyMeasurable (fun y ↦ entropicCompactGibbs ν Y gμ (μs k) (xs k) y)
      (ν.restrict Z) := fun k ↦ by
    have hxO : xs k ∈ O_X :=
      hKO (Metric.mem_closedBall.2 ((hxs_ball k).trans_le (min_le_left _ _)).le)
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ (μs k) (WithLp.toLp 2 (xs k, y))) Y :=
      (hsm.contDiffOn (hμs_pos k)).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO hy⟩
    have hcont : ContinuousOn (fun y ↦ entropicCompactGibbs ν Y gμ (μs k) (xs k) y) Z :=
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hgμ_slice)).div_const _).mono hZY
    exact hcont.aestronglyMeasurable_of_subset_isCompact hZ_comp hZ_meas Subset.rfl
  have hdom_int : Integrable (fun _ : F ↦ (1 : ℝ)) (ν.restrict Z) :=
    integrableOn_const hνZ_lt.ne
  have hbd : ∀ k, ∀ᵐ y ∂(ν.restrict Z),
      ‖entropicCompactGibbs ν Y gμ (μs k) (xs k) y‖ ≤ (1 : ℝ) := fun k ↦
    (ae_restrict_iff' hZ_meas).2 (Eventually.of_forall fun y hyZ ↦ by
      obtain ⟨hnn, hle1⟩ := hub_one (xs k) (hxs_ball k) (μs k) (hμs_Ioo k) y hyZ
      rwa [Real.norm_of_nonneg hnn])
  have hpt : ∀ᵐ y ∂(ν.restrict Z),
      Tendsto (fun k ↦ entropicCompactGibbs ν Y gμ (μs k) (xs k) y) atTop (𝓝 0) :=
    (ae_restrict_iff' hZ_meas).2 (Eventually.of_forall fun y hyZ ↦
      (tendsto_entropicCompactGibbs_zero_of_notMem_argminSet hO_X hO_Y hY_comp hYO hY_supp hν
        hsm hg_cont hunif hx₀ (hZY hyZ) (hZ_sub hyZ).2).comp
        (hxs_lim.prodMk (tendsto_nhdsWithin_iff.2 ⟨hμs_lim, Eventually.of_forall hμs_pos⟩)))
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : F ↦ (1 : ℝ)) hmeas hdom_int hbd hpt

end GibbsConcentration

/-! ### 2. Uniform Partial Gradient Consistency -/

section UniformPartialGradConsistency

/-- Pointwise uniform partial gradient consistency:
as `(x, μ) → (x₀, 0⁺)`, every `y ∈ Y` admits a partial Clarke subgradient `ξ ∈ ∂_x g(x, y)`
within `ε` of `∇_x g_μ(x, y)`. -/
@[expose] def IsUniformPartialGradConsistentAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (x₀ : E) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ r, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y,
    ∃ ξ ∈ partialClarkeGradX g x y,
      dist (gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x) ξ < ε

@[grind =] theorem isUniformPartialGradConsistentAt_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {x₀ : E} :
    IsUniformPartialGradConsistentAt Y g gμ x₀ ↔
      ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ r, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y,
        ∃ ξ ∈ partialClarkeGradX g x y,
          dist (gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x) ξ < ε := Iff.rfl

/-- Equivalence between `IsUniformPartialGradConsistentAt` and the paper's `Metric.infDist`
formulation together with local nonemptiness of
`partialClarkeGradX g x y`. -/
theorem isUniformPartialGradConsistentAt_iff_infDist {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {x₀ : E} :
    IsUniformPartialGradConsistentAt Y g gμ x₀ ↔
      (∃ r₀ > 0, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Y, (partialClarkeGradX g x y).Nonempty) ∧
      ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ r, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y,
        Metric.infDist (gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x)
          (partialClarkeGradX g x y) < ε := by
  refine ⟨fun h ↦ ⟨?_, fun ε hε ↦ ?_⟩, fun ⟨⟨r₀, hr₀, hne⟩, hinf⟩ ε hε ↦ ?_⟩
  · obtain ⟨r, hr, δ, hδ, hbd⟩ := h 1 zero_lt_one
    exact ⟨r, hr, fun x hx y hy ↦
      let ⟨ξ, hξ, _⟩ := hbd x hx (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩ y hy; ⟨ξ, hξ⟩⟩
  · obtain ⟨r, hr, δ, hδ, hbd⟩ := h ε hε
    exact ⟨r, hr, δ, hδ, fun x hx μ hμ y hy ↦
      let ⟨ξ, hξ, hd⟩ := hbd x hx μ hμ y hy
      (Metric.infDist_le_dist_of_mem hξ).trans_lt hd⟩
  · obtain ⟨r₁, hr₁, δ, hδ, hbd⟩ := hinf ε hε
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, δ, hδ, fun x hx μ hμ y hy ↦ ?_⟩
    exact (Metric.infDist_lt_iff (hne x (Metric.ball_subset_ball (min_le_left _ _) hx) y hy)).1
      (hbd x (Metric.ball_subset_ball (min_le_right _ _) hx) μ hμ y hy)

/-- Domain-level uniform partial gradient consistency on `O_X`. -/
@[expose] def IsUniformPartialGradConsistentOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (O_X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ) : Prop :=
  ∀ x₀ ∈ O_X, IsUniformPartialGradConsistentAt Y g gμ x₀

@[grind =] theorem isUniformPartialGradConsistentOn_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {O_X : Set E} {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} :
    IsUniformPartialGradConsistentOn O_X Y g gμ ↔
      ∀ x₀ ∈ O_X, IsUniformPartialGradConsistentAt Y g gμ x₀ := Iff.rfl

/-- **Remark 4.9 (`smoothing_bilevel.tex:1621-1628`)**: if `g(x, y) = a(x, y) + b(p(x), q(y))` where
`a(·, y)`, `b`, `p`, and `p_μ` have Fréchet gradients with `∇_x a`, `∇_1 b` continuous (and
`∇_1 b` locally Lipschitz in its first argument), `q` continuous on compact `Y`,
`p_μ(x) → p(x)` and `∇p_μ(x) → ∇p(x)` uniformly near `x₀`, and `q_μ → q` uniformly on `Y`, then
`g_μ(x, y) = a(x, y) + b(p_μ(x), q_μ(y))` satisfies `IsUniformPartialGradConsistentAt Y g gμ x₀`. -/
theorem add_comp_isUniformPartialGradConsistentAt {E F U V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {O_X : Set E} (hO_X : IsOpen O_X) {Y : Set F} (hY_comp : IsCompact Y)
    {a : WithLp 2 (E × F) → ℝ} {b : WithLp 2 (U × V) → ℝ}
    {p : E → U} {pμ : ℝ → E → U} {q : F → V} {qμ : ℝ → F → V}
    {gradAx : E → F → E} {gradB1 : U → V → U} {gradB2 : U → V → V}
    {dp : E → E →L[ℝ] U} {dpμ : ℝ → E → E →L[ℝ] U}
    (ha_grad : ∀ x ∈ O_X, ∀ y ∈ Y,
      HasGradientAt (fun x' ↦ a (WithLp.toLp 2 (x', y))) (gradAx x y) x)
    (ha_cont : ∀ y ∈ Y, ContinuousOn (fun x' ↦ gradAx x' y) O_X)
    (hb_grad : ∀ u : U, ∀ v : V,
      HasGradientAt (fun p' : WithLp 2 (U × V) ↦ b p')
        (WithLp.toLp 2 (gradB1 u v, gradB2 u v)) (WithLp.toLp 2 (u, v)))
    (hb1_lip : ∃ L : ℝ≥0, ∀ u₁ u₂ : U, ∀ v : V, dist (gradB1 u₁ v) (gradB1 u₂ v) ≤ L * dist u₁ u₂)
    (hb1_cont : Continuous (fun w : U × V ↦ gradB1 w.1 w.2))
    (hp_fderiv : ∀ x ∈ O_X, HasFDerivAt p (dp x) x)
    (hpμ_fderiv : ∀ μ > 0, ∀ x ∈ O_X, HasFDerivAt (pμ μ) (dpμ μ x) x)
    (dp_cont : ContinuousOn dp O_X)
    (hq_cont : ContinuousOn q Y)
    {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hp_lim : ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ r, ∀ μ ∈ Ioo 0 δ,
      dist (pμ μ x) (p x) < ε ∧ ‖dpμ μ x - dp x‖ < ε)
    (hq_lim : ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y, dist (qμ μ y) (q y) < ε) :
    IsUniformPartialGradConsistentAt Y
      (fun z ↦ a z + b (WithLp.toLp 2 (p z.fst, q z.snd)))
      (fun μ z ↦ a z + b (WithLp.toLp 2 (pμ μ z.fst, qμ μ z.snd))) x₀ := by
  intro ε hε
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hO_X x₀ hx₀
  let K : Set E := Metric.closedBall x₀ (r₀ / 2)
  have hK_comp : IsCompact K := isCompact_closedBall x₀ (r₀ / 2)
  have hKO : K ⊆ O_X := (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hp_cont : ContinuousOn p O_X := fun x hx ↦ (hp_fderiv x hx).continuousAt.continuousWithinAt
  have hdp_bdd : ∃ C_dp ≥ 0, ∀ x ∈ K, ‖dp x‖ ≤ C_dp := by
    obtain ⟨xm, _, hxm⟩ :=
      hK_comp.exists_isMaxOn ⟨x₀, Metric.mem_closedBall_self (half_pos hr₀_pos).le⟩
        (continuous_norm.comp_continuousOn (dp_cont.mono hKO))
    refine ⟨max ‖dp xm‖ 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have h := hxm hx
    dsimp only at h
    exact h.trans (le_max_left _ _)
  obtain ⟨C_dp, hCdp_nn, hCdp⟩ := hdp_bdd
  have hb1_bdd : ∃ C_b ≥ 0, ∀ x ∈ K, ∀ y ∈ Y, ‖gradB1 (p x) (q y)‖ ≤ C_b := by
    rcases Y.eq_empty_or_nonempty with hY_emp | hYne
    · rw [hY_emp]; exact ⟨0, le_rfl, fun _ _ _ hy ↦ False.elim hy⟩
    have hcomp : IsCompact (K ×ˢ Y) := hK_comp.prod hY_comp
    have hcont : ContinuousOn (fun w : E × F ↦ ‖gradB1 (p w.1) (q w.2)‖) (K ×ˢ Y) :=
      continuous_norm.comp_continuousOn <|
        hb1_cont.comp_continuousOn ((hp_cont.mono hKO).prodMap hq_cont)
    obtain ⟨wm, _, hwm⟩ := hcomp.exists_isMaxOn
      ⟨(x₀, hYne.some), ⟨Metric.mem_closedBall_self (half_pos hr₀_pos).le, hYne.some_mem⟩⟩ hcont
    refine ⟨max ‖gradB1 (p wm.1) (q wm.2)‖ 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    have h := hwm (show (x, y) ∈ K ×ˢ Y from ⟨hx, hy⟩)
    dsimp only at h
    exact h.trans (le_max_left _ _)
  obtain ⟨C_b, hCb_nn, hCb⟩ := hb1_bdd
  obtain ⟨L, hL⟩ := hb1_lip
  have huc_b1 : ∃ r_q > 0, ∀ x ∈ K, ∀ y ∈ Y, ∀ v : V, dist v (q y) < r_q →
      dist (gradB1 (p x) v) (gradB1 (p x) (q y)) < min 1 (ε / (3 * (C_dp + 1))) := by
    rcases Y.eq_empty_or_nonempty with hY_emp | hYne
    · rw [hY_emp]; exact ⟨1, zero_lt_one, fun _ _ _ hy ↦ False.elim hy⟩
    let Pimg : Set U := p '' K
    have hP_comp : IsCompact Pimg := hK_comp.image_of_continuousOn (hp_cont.mono hKO)
    let Box : Set (U × V) := Pimg ×ˢ Metric.closedBall (q hYne.some)
      (sSup ((fun y ↦ dist (q y) (q hYne.some)) '' Y) + 1)
    have hBox_comp : IsCompact Box := hP_comp.prod (isCompact_closedBall _ _)
    have huc := hBox_comp.uniformContinuousOn_of_continuous hb1_cont.continuousOn
    obtain ⟨rq, hrq_pos, hrq⟩ := Metric.uniformContinuousOn_iff.1 huc
      (min 1 (ε / (3 * (C_dp + 1)))) (by positivity)
    refine ⟨min rq 1, lt_min hrq_pos zero_lt_one, fun x hx y hy v hv ↦ ?_⟩
    have hq_dist_cont : ContinuousOn (fun y' : F ↦ dist (q y') (q hYne.some)) Y :=
      (continuous_norm.comp_continuousOn (hq_cont.sub continuousOn_const)).congr
        fun y' _ ↦ by dsimp; rw [dist_eq_norm]
    have hq_le : dist (q y) (q hYne.some) ≤ sSup ((fun y' ↦ dist (q y') (q hYne.some)) '' Y) :=
      le_csSup (hY_comp.image_of_continuousOn hq_dist_cont).bddAbove (mem_image_of_mem _ hy)
    have hv_box : (p x, v) ∈ Box := ⟨mem_image_of_mem p hx, Metric.mem_closedBall.2
      (by linarith [dist_triangle v (q y) (q hYne.some), hv.trans_le (min_le_right _ _)])⟩
    have hqy_box : (p x, q y) ∈ Box :=
      ⟨mem_image_of_mem p hx, Metric.mem_closedBall.2 (by linarith)⟩
    have hdist_uv : dist (p x, v) (p x, q y) < rq := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hrq_pos (hv.trans_le (min_le_left _ _))
    exact hrq (p x, v) hv_box (p x, q y) hqy_box hdist_uv
  obtain ⟨r_q, hr_q_pos, hr_q⟩ := huc_b1
  obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ := hq_lim r_q hr_q_pos
  set ηp : ℝ := min 1 (min (ε / (3 * ((L : ℝ) + 1) * (C_dp + 1)))
    (ε / (3 * ((L : ℝ) + C_b + 2))))
  have hηp_pos : 0 < ηp := by dsimp [ηp]; positivity
  obtain ⟨r_p, hr_p_pos, δ_p, hδ_p_pos, hδ_p⟩ := hp_lim ηp hηp_pos
  refine ⟨min (r₀ / 2) r_p, lt_min (half_pos hr₀_pos) hr_p_pos,
    min δ_q δ_p, lt_min hδ_q_pos hδ_p_pos, fun x hx μ hμ y hy ↦ ?_⟩
  have hxK : x ∈ K := Metric.mem_closedBall.2 (hx.trans_le (min_le_left _ _)).le
  have hxO : x ∈ O_X := hKO hxK
  let gradComp : (E → U) → (E → E →L[ℝ] U) → V → E → E := fun φ dφ v x' ↦
    gradAx x' y + (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ (gradB1 (φ x') v)).comp (dφ x'))
  have hchain : ∀ (φ : E → U) (dφ : E → E →L[ℝ] U) (v : V) (x' : E), x' ∈ O_X →
      HasFDerivAt φ (dφ x') x' →
      HasGradientAt (fun u ↦ a (WithLp.toLp 2 (u, y)) + b (WithLp.toLp 2 (φ u, v)))
        (gradComp φ dφ v x') x' := by
    intro φ dφ v x' hx' hφ
    let liftU : U →L[ℝ] WithLp 2 (U × V) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ U V).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ U V)
    have hpath : HasFDerivAt (fun u : E ↦ WithLp.toLp 2 (φ u, v)) (liftU.comp (dφ x')) x' := by
      have h1 : HasFDerivAt (fun u : E ↦ liftU (φ u) + WithLp.toLp 2 (0, v))
          (liftU.comp (dφ x')) x' := (liftU.hasFDerivAt.comp x' hφ).add_const _
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ prodLp_ext ?_ ?_) <;>
        simp [liftU]
    have hb_comp : HasFDerivAt (fun u : E ↦ b (WithLp.toLp 2 (φ u, v)))
        ((innerSL ℝ (gradB1 (φ x') v)).comp (dφ x')) x' := by
      refine ((hb_grad (φ x') v).hasFDerivAt.comp x' hpath).congr_fderiv ?_
      ext w
      simp [liftU, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
        WithLp.prod_inner_apply]
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((ha_grad x' hx' y hy).hasFDerivAt.add hb_comp).congr_fderiv ?_
    ext w; dsimp [gradComp]
    rw [add_apply, inner_add_left,
      ← InnerProductSpace.toDual_apply_apply (x := (InnerProductSpace.toDual ℝ E).symm _),
      LinearIsometryEquiv.apply_symm_apply]
    simp [innerSL_apply_apply]
  let g_exact : E → ℝ := fun u ↦ a (WithLp.toLp 2 (u, y)) + b (WithLp.toLp 2 (p u, q y))
  have hg_ex_grad := hchain p dp (q y) x hxO (hp_fderiv x hxO)
  have hg_ap_grad := hchain (pμ μ) (dpμ μ) (qμ μ y) x hxO (hpμ_fderiv μ hμ.1 x hxO)
  have hgradComp_cont : ContinuousOn (gradComp p dp (q y)) O_X := by
    refine (ha_cont y hy).add ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn ?_)
    have hb1_px : ContinuousOn (fun x' ↦ gradB1 (p x') (q y)) O_X :=
      hb1_cont.comp_continuousOn (hp_cont.prodMk continuousOn_const)
    have hinner_cont : ContinuousOn (fun x' ↦ innerSL ℝ (gradB1 (p x') (q y))) O_X :=
      (innerSL ℝ : U →L[ℝ] (U →L[ℝ] ℝ)).continuous.comp_continuousOn hb1_px
    exact ContinuousLinearMap.compL ℝ E U ℝ |>.continuous₂.comp_continuousOn
      (hinner_cont.prodMk dp_cont)
  have hstrict : HasStrictFDerivAt g_exact
      ((InnerProductSpace.toDual ℝ E) (gradComp p dp (q y) x)) x :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.mono (hO_X.mem_nhds hxO) fun x' hx' ↦
        (hchain p dp (q y) x' hx' (hp_fderiv x' hx')).hasFDerivAt)
      ((((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn
        hgradComp_cont).continuousWithinAt hxO).continuousAt (hO_X.mem_nhds hxO))
  refine ⟨gradient g_exact x, ?_, ?_⟩
  · simp only [mem_partialClarkeGradX_iff, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hg_ex_grad.gradient, hstrict.clarkeGradSubdiff_eq_singleton]
    rfl
  · simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hg_ap_grad.gradient, hg_ex_grad.gradient, dist_eq_norm]
    have hsub : gradComp (pμ μ) (dpμ μ) (qμ μ y) x - gradComp p dp (q y) x =
        (InnerProductSpace.toDual ℝ E).symm
          ((innerSL ℝ (gradB1 (pμ μ x) (qμ μ y))).comp (dpμ μ x) -
            (innerSL ℝ (gradB1 (p x) (q y))).comp (dp x)) := by
      dsimp only [gradComp]; rw [add_sub_add_left_eq_sub, ← map_sub]
    rw [hsub, LinearIsometryEquiv.norm_map]
    have hxp : x ∈ Metric.ball x₀ r_p := Metric.ball_subset_ball (min_le_right _ _) hx
    have hμp : μ ∈ Ioo 0 δ_p := ⟨hμ.1, hμ.2.trans_le (min_le_right _ _)⟩
    have hμq : μ ∈ Ioo 0 δ_q := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hp_dist, hdp_dist⟩ := hδ_p x hxp μ hμp
    have hq_dist := hδ_q μ hμq y hy
    have hb_q : dist (gradB1 (p x) (qμ μ y)) (gradB1 (p x) (q y)) <
        min 1 (ε / (3 * (C_dp + 1))) := hr_q x hxK y hy (qμ μ y) hq_dist
    have hb_p : dist (gradB1 (pμ μ x) (qμ μ y)) (gradB1 (p x) (qμ μ y)) ≤ (L : ℝ) * ηp :=
      (hL (pμ μ x) (p x) (qμ μ y)).trans
        (mul_le_mul_of_nonneg_left hp_dist.le (NNReal.coe_nonneg L))
    have hb_norm : ‖gradB1 (pμ μ x) (qμ μ y)‖ ≤ (L : ℝ) + C_b + 1 := by
      have htri : dist (gradB1 (pμ μ x) (qμ μ y)) (gradB1 (p x) (q y)) ≤
          dist (gradB1 (pμ μ x) (qμ μ y)) (gradB1 (p x) (qμ μ y)) +
            dist (gradB1 (p x) (qμ μ y)) (gradB1 (p x) (q y)) := dist_triangle _ _ _
      have h1 : (L : ℝ) * ηp ≤ (L : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (NNReal.coe_nonneg L)
      have h2 : dist (gradB1 (p x) (qμ μ y)) (gradB1 (p x) (q y)) ≤ 1 :=
        (hb_q.trans_le (min_le_left _ _)).le
      have h3 : ‖gradB1 (pμ μ x) (qμ μ y)‖ ≤
          dist (gradB1 (pμ μ x) (qμ μ y)) (gradB1 (p x) (q y)) + ‖gradB1 (p x) (q y)‖ := by
        simpa [dist_eq_norm] using norm_add_le
          (gradB1 (pμ μ x) (qμ μ y) - gradB1 (p x) (q y)) (gradB1 (p x) (q y))
      linarith [hCb x hxK y hy]
    let T1 : E →L[ℝ] ℝ := (innerSL ℝ (gradB1 (pμ μ x) (qμ μ y))).comp (dpμ μ x - dp x)
    let T2 : E →L[ℝ] ℝ :=
      (innerSL ℝ (gradB1 (pμ μ x) (qμ μ y) - gradB1 (p x) (qμ μ y))).comp (dp x)
    let T3 : E →L[ℝ] ℝ := (innerSL ℝ (gradB1 (p x) (qμ μ y) - gradB1 (p x) (q y))).comp (dp x)
    have hdecomp : (innerSL ℝ (gradB1 (pμ μ x) (qμ μ y))).comp (dpμ μ x) -
        (innerSL ℝ (gradB1 (p x) (q y))).comp (dp x) = T1 + T2 + T3 := by
      ext w; simp [T1, T2, T3, innerSL_apply_apply]
    have hT1 : ‖T1‖ < ε / 3 := by
      calc ‖T1‖ ≤ ‖innerSL ℝ (gradB1 (pμ μ x) (qμ μ y))‖ * ‖dpμ μ x - dp x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖gradB1 (pμ μ x) (qμ μ y)‖ * ‖dpμ μ x - dp x‖ := by simp
        _ ≤ ((L : ℝ) + C_b + 1) * ‖dpμ μ x - dp x‖ :=
            mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _)
        _ < ((L : ℝ) + C_b + 1) * ηp :=
            mul_lt_mul_of_pos_left hdp_dist (by positivity)
        _ ≤ ((L : ℝ) + C_b + 1) * (ε / (3 * ((L : ℝ) + C_b + 2))) :=
            mul_le_mul_of_nonneg_left
              ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ < ε / 3 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [NNReal.coe_nonneg L]
    have hT2 : ‖T2‖ < ε / 3 := by
      calc ‖T2‖ ≤ ‖innerSL ℝ (gradB1 (pμ μ x) (qμ μ y) - gradB1 (p x) (qμ μ y))‖ * ‖dp x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = dist (gradB1 (pμ μ x) (qμ μ y)) (gradB1 (p x) (qμ μ y)) * ‖dp x‖ := by
            rw [innerSL_apply_norm, dist_eq_norm]
        _ ≤ ((L : ℝ) * ηp) * C_dp :=
            mul_le_mul hb_p (hCdp x hxK) (norm_nonneg _) (by positivity)
        _ ≤ ((L : ℝ) * (ε / (3 * ((L : ℝ) + 1) * (C_dp + 1)))) * C_dp := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg L))
              hCdp_nn
            exact (min_le_right _ _).trans (min_le_left _ _)
        _ < ε / 3 := by
            have hnum : (L : ℝ) * ε * C_dp < ε * (((L : ℝ) + 1) * (C_dp + 1)) := by
              nlinarith [NNReal.coe_nonneg L]
            calc ((L : ℝ) * (ε / (3 * ((L : ℝ) + 1) * (C_dp + 1)))) * C_dp
                = ((L : ℝ) * ε * C_dp) / (3 * (((L : ℝ) + 1) * (C_dp + 1))) := by ring
              _ < (ε * (((L : ℝ) + 1) * (C_dp + 1))) / (3 * (((L : ℝ) + 1) * (C_dp + 1))) :=
                  div_lt_div_of_pos_right hnum (by positivity)
              _ = ε / 3 := by field_simp
    have hT3 : ‖T3‖ < ε / 3 := by
      calc ‖T3‖ ≤ ‖innerSL ℝ (gradB1 (p x) (qμ μ y) - gradB1 (p x) (q y))‖ * ‖dp x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = dist (gradB1 (p x) (qμ μ y)) (gradB1 (p x) (q y)) * ‖dp x‖ := by
            rw [innerSL_apply_norm, dist_eq_norm]
        _ ≤ (ε / (3 * (C_dp + 1))) * C_dp :=
            mul_le_mul (hb_q.trans_le (min_le_right _ _)).le (hCdp x hxK) (norm_nonneg _)
              (by positivity)
        _ < ε / 3 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    rw [hdecomp]
    linarith [norm_add_le (T1 + T2) T3, norm_add_le T1 T2]

/-- **Example 4.10 (`smoothing_bilevel.tex:1635-1638`)**: for the hyperparameter-learning
lower-level objective `g(x, y) = ℓ(y) + ∑ i, x_i * p_i(y)` (`hyperparamLowerObj ℓ p`) with
smoothings `g_μ(x, y) = ℓ_μ(y) + ∑ i, x_i * p_{i,μ}(y)`, if `p_{i,μ} → p_i` uniformly on `Y` for
every `i`, then `IsUniformPartialGradConsistentAt Y g gμ x₀` holds at every
`x₀ : EuclideanSpace ℝ ι`. -/
theorem hyperparamLowerObj_isUniformPartialGradConsistentAt {ι F : Type*} [Fintype ι]
    {Y : Set F} {ℓ : F → ℝ} {p : ι → F → ℝ} {ℓμ : ℝ → F → ℝ} {pμ : ι → ℝ → F → ℝ}
    (hp_unif : ∀ i : ι, ∀ ε > 0, ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∀ y ∈ Y, |pμ i μ y - p i y| < ε)
    (x₀ : EuclideanSpace ℝ ι) :
    IsUniformPartialGradConsistentAt Y (hyperparamLowerObj ℓ p)
      (fun μ ↦ hyperparamLowerObj (ℓμ μ) (fun i ↦ pμ i μ)) x₀ := by
  classical
  have hgrad_formula : ∀ (φ₀ : ℝ) (w : ι → ℝ) (x : EuclideanSpace ℝ ι),
      HasGradientAt (fun x' : EuclideanSpace ℝ ι ↦ φ₀ + ∑ i : ι, x' i * w i)
        (WithLp.toLp 2 w) x := by
    intro φ₀ w x
    rw [hasGradientAt_iff_hasFDerivAt]
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
      (WithLp.toLp 2 w)
    have h1 : HasFDerivAt (fun x' : EuclideanSpace ℝ ι ↦ φ₀ + L x') L x :=
      (L.hasFDerivAt (x := x)).const_add φ₀
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)
    dsimp only [L]
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  intro ε hε
  let nCard : ℝ := (Fintype.card ι : ℝ) + 1
  have hn_pos : 0 < nCard := by positivity
  choose δi hδi_pos hδi using fun i : ι ↦ hp_unif i (ε / nCard) (by positivity)
  let δ : ℝ := if hne : (Finset.univ : Finset ι).Nonempty then
    (Finset.univ : Finset ι).inf' hne δi else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδi_pos i
    · exact zero_lt_one
  refine ⟨1, zero_lt_one, δ, hδ_pos, fun x _ μ hμ y hy ↦ ?_⟩
  have hstrict : HasStrictFDerivAt
      (fun x' : EuclideanSpace ℝ ι ↦ hyperparamLowerObj ℓ p (WithLp.toLp 2 (x', y)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (fun i ↦ p i y))) x := by
    have hcont : Continuous (fun _ : EuclideanSpace ℝ ι ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (fun i ↦ p i y))) :=
      continuous_const
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Eventually.of_forall fun x' ↦ (hgrad_formula (ℓ y) (fun i ↦ p i y) x').hasFDerivAt)
      hcont.continuousAt
  refine ⟨WithLp.toLp 2 (fun i ↦ p i y), ?_, ?_⟩
  · rw [mem_partialClarkeGradX_iff, hstrict.clarkeGradSubdiff_eq_singleton]; rfl
  · simp only [hyperparamLowerObj_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [(hgrad_formula (ℓμ μ y) (fun i ↦ pμ i μ y) x).gradient, dist_eq_norm]
    have hsub : WithLp.toLp 2 (fun i ↦ pμ i μ y) - WithLp.toLp 2 (fun i ↦ p i y) =
        WithLp.toLp 2 (fun i ↦ pμ i μ y - p i y) := by
      apply WithLp.ofLp_injective 2; ext i; simp
    rw [hsub, EuclideanSpace.norm_eq]
    have hsq_le : ∑ i : ι, ‖pμ i μ y - p i y‖ ^ 2 ≤
        (Fintype.card ι : ℝ) * (ε / nCard) ^ 2 := by
      calc ∑ i : ι, ‖pμ i μ y - p i y‖ ^ 2
          ≤ ∑ _ : ι, (ε / nCard) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
            have hμi : μ ∈ Ioo 0 (δi i) := ⟨hμ.1, hμ.2.trans_le
              (by dsimp [δ]; split_ifs; exact Finset.inf'_le δi (Finset.mem_univ i))⟩
            exact sq_le_sq.2 (by
              rw [abs_abs, abs_of_pos (div_pos hε hn_pos)]
              exact (hδi i μ hμi y hy).le)
        _ = (Fintype.card ι : ℝ) * (ε / nCard) ^ 2 := by simp
    have hlt_sq : (Fintype.card ι : ℝ) * (ε / nCard) ^ 2 < ε ^ 2 := by
      have h1 : (Fintype.card ι : ℝ) < nCard ^ 2 := by
        dsimp [nCard]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
      calc (Fintype.card ι : ℝ) * (ε / nCard) ^ 2
          = ((Fintype.card ι : ℝ) / nCard ^ 2) * ε ^ 2 := by ring_nf
        _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one (sq_pos_of_pos hn_pos)).2 h1)
            (sq_pos_of_pos hε)
        _ = ε ^ 2 := one_mul _
    exact (Real.sqrt_le_sqrt hsq_le).trans_lt ((Real.sqrt_lt' hε).2 hlt_sq)

end UniformPartialGradConsistency

end Papers.arxiv_2401_17852
