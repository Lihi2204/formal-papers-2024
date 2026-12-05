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

public import Papers.arxiv_2401_17852.DanskinHullAndCompact
public import Papers.arxiv_2401_17852.LevelBoundedness
public import Papers.arxiv_2401_17852.PartialClarke

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2401_17852.DanskinExtended

/-!
# Non-Compact Weakly Concave Danskin's Theorem, Jointly Convex Case, and Nonconvex-Y Witness

Non-compact `ρ`-weakly concave Danskin's theorem,
jointly convex Danskin's theorem, joint non-vacuity witness
(`witness_danskin_convex`), and counterexample for omitted convexity of `Y`
(`danskin_convex_nonconvexY_counterexample`).
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 5. Non-Compact Weakly Concave Extended Danskin's Theorem -/

section NoncompactWeaklyConcaveDanskin

/-- Preservation of `ρ`-weak concavity on a convex set `Ω` by `bilevelValueFun Y g` under
`IsLevelBoundedOn Y g` for nonempty closed `Y` and `g` continuous on `Ω ×ˢ Y`. -/
theorem isWeaklyConcaveOn_bilevelValueFun_of_isLevelBoundedOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    {Ω : Set E} (hΩ_conv : Convex ℝ Ω) {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y))) (hlb : IsLevelBoundedOn Y g)
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω (bilevelValueFun Y g) := by
  rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
  refine ⟨hΩ_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨y₀, hy₀⟩, _⟩ := nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn
    hY_ne hY_closed hg_cont hlb (hΩ_conv hx₁ hx₂ ha hb hab)
  have hbdd₁ := bddBelow_image_of_nonempty_bilevelArgminSet
    (nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb hx₁).1
  have hbdd₂ := bddBelow_image_of_nonempty_bilevelArgminSet
    (nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb hx₂).1
  have hc := (NonsmoothOptimization.isWeaklyConcaveOn_iff.1
    (hwc y₀ (mem_bilevelArgminSet_iff.1 hy₀).1)).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hc ⊢; rw [bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀]
  nlinarith [bilevelValueFun_le_of_mem hbdd₁ (mem_bilevelArgminSet_iff.1 hy₀).1,
    bilevelValueFun_le_of_mem hbdd₂ (mem_bilevelArgminSet_iff.1 hy₀).1]

section NoncompactWeaklyConcaveSubdiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Non-Compact Extended Danskin's Theorem (neighborhood form)**: for nonempty closed `Y : Set F`,
`IsLevelBoundedOn Y g`, convex neighborhood `Ω ∈ 𝓝 x₀`, `g` continuous on `Ω ×ˢ Y`, and `g(·, y)`
`ρ`-weakly concave on `Ω` for every `y ∈ Y`, `bilevelValueFun Y g` is `ρ`-weakly concave on `Ω`
and `clarkeGradSubdiff (bilevelValueFun Y g) x₀ = danskinSubdiffHull Y g x₀`. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) {Ω : Set E} {x₀ : E}
    (hΩ_nhds : Ω ∈ 𝓝 x₀) (hΩ_conv : Convex ℝ Ω) {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y))) (hlb : IsLevelBoundedOn Y g)
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω (bilevelValueFun Y g) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  refine ⟨isWeaklyConcaveOn_bilevelValueFun_of_isLevelBoundedOn
    hY_ne hY_closed hΩ_conv hg_cont hlb hwc, ?_⟩
  have hx₀_int : x₀ ∈ interior Ω := mem_interior_iff_mem_nhds.2 hΩ_nhds
  obtain ⟨α, hα_pos, hcball_int, hYhat_ne, hYhat_sub, hYhat_comp, hloc⟩ :=
    exists_closedBall_isCompact_biUnion_bilevelArgminSet hY_ne hY_closed isOpen_interior hx₀_int
      (hg_cont.mono (image_mono (prod_mono interior_subset Subset.rfl))) hlb
  set Yhat : Set F := ⋃ x ∈ Metric.closedBall x₀ α, bilevelArgminSet Y g x
  set B : Set E := Metric.ball x₀ α; have hB_Ω : B ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans hcball_int).trans interior_subset
  let ghat : WithLp 2 (E × F) → ℝ := fun p ↦ g p - (ρ / 2) * ‖p.fst‖ ^ 2
  have hfst_cont : Continuous (fun p : WithLp 2 (E × F) ↦ p.fst) :=
    (ContinuousLinearMap.fst ℝ E F).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous
  have hsub_hat := clarkeGradSubdiff_bilevelValueFun_eq_of_concaveOn_isCompact (g := ghat)
    hYhat_ne hYhat_comp Metric.isOpen_ball (convex_ball x₀ α) (Metric.mem_ball_self hα_pos)
    ((hg_cont.mono (image_mono (prod_mono hB_Ω hYhat_sub))).sub
      (continuous_const.mul (hfst_cont.norm.pow 2)).continuousOn) fun y hy ↦ by
    have hcvx := (NonsmoothOptimization.isWeaklyConcaveOn_iff.1 (hwc y (hYhat_sub hy))).subset
      hB_Ω (convex_ball x₀ α)
    convert hcvx.neg using 1; ext x; dsimp [ghat]; ring
  have harg_ghat : ∀ x : E, bilevelArgminSet Yhat ghat x = bilevelArgminSet Yhat g x := fun x ↦ by
    ext y; simp only [mem_bilevelArgminSet_iff, isMinOn_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun y' _ ↦ ?_
    dsimp [ghat]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hev_val : bilevelValueFun Y g =ᶠ[𝓝 x₀]
      bilevelValueFun Yhat ghat + fun x ↦ (ρ / 2) * ‖x‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds x₀ hα_pos] with x hxB
    obtain ⟨y_x, hy_x⟩ := (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hYhat_ne hYhat_comp
      (continuousOn_slice_y (hg_cont.mono (image_mono (prod_mono hB_Ω hYhat_sub))) hxB)).1
    rw [Pi.add_apply, ← (hloc x (Metric.ball_subset_closedBall hxB)).2,
      bilevelValueFun_eq_of_mem_bilevelArgminSet hy_x,
      bilevelValueFun_eq_of_mem_bilevelArgminSet ((harg_ghat x).symm ▸ hy_x)]
    dsimp [ghat]; ring
  have hpart_ghat : ∀ y : F, partialClarkeGradX ghat x₀ y =
      partialClarkeGradX g x₀ y + {-(ρ • x₀)} := fun y ↦ by
    have hsub_y : VariationalAnalysis.clarkeGradSubdiff
        (fun x' ↦ ghat (WithLp.toLp 2 (x', y))) x₀ =
        VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀ +
          {-(ρ • x₀)} := by
      rw [show (fun x' ↦ ghat (WithLp.toLp 2 (x', y))) =
          (fun x' ↦ g (WithLp.toLp 2 (x', y))) + fun x' ↦ ((-ρ) / 2) * ‖x'‖ ^ 2 from
          funext fun x' ↦ by dsimp [ghat]; ring,
        VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
          (hasStrictFDerivAt_half_mul_norm_sq (-ρ) x₀), neg_smul]
    ext ξ
    simp only [mem_partialClarkeGradX_iff, Set.mem_add, Set.mem_singleton_iff]
    rw [hsub_y]
    simp only [Set.mem_add, Set.mem_singleton_iff]
  have harg_eq : bilevelArgminSet Yhat ghat x₀ = bilevelArgminSet Y g x₀ :=
    (harg_ghat x₀).trans (hloc x₀ (Metric.mem_closedBall_self hα_pos.le)).1
  rw [clarkeGradSubdiff_congr_nhds hev_val,
    VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (hasStrictFDerivAt_half_mul_norm_sq ρ x₀), hsub_hat]
  exact danskinSubdiffHull_add_singleton_of_forall_eq harg_eq fun y _ ↦ hpart_ghat y

/-- **Non-Compact Extended Danskin's Theorem**: for nonempty closed `Y ⊆ O_Y`,
`IsLevelBoundedOn Y g`, open convex `Ω` with `x₀ ∈ Ω`, `g` locally Lipschitz on `Ω ×ˢ O_Y`, and
`g(·, y)` `ρ`-weakly concave on `Ω` for every `y ∈ O_Y`, `bilevelValueFun Y g` is `ρ`-weakly
concave on `Ω` and `clarkeGradSubdiff (bilevelValueFun Y g) x₀ = danskinSubdiffHull Y g x₀`. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn
    {Y O_Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_sub : Y ⊆ O_Y)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) {ρ : ℝ}
    {g : WithLp 2 (E × F) → ℝ} (hg_lip : LocallyLipschitzOn (WithLp.toLp 2 '' (Ω ×ˢ O_Y)) g)
    (hlb : IsLevelBoundedOn Y g) (hwc : ∀ y ∈ O_Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω (bilevelValueFun Y g) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ = danskinSubdiffHull Y g x₀ :=
  clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds hY_ne hY_closed
    (hΩ_open.mem_nhds hx₀) hΩ_conv
    (hg_lip.continuousOn.mono (image_mono (prod_mono Subset.rfl hY_sub))) hlb
    fun y hy ↦ hwc y (hY_sub hy)

/-- Global `LipschitzOnWith L` specialization of non-compact weakly concave Extended Danskin's
Theorem on `Ω ×ˢ O_Y`. -/
theorem lipschitzOnWith_and_clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn
    {Y O_Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_sub : Y ⊆ O_Y)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {L : ℝ≥0} {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    (hg_lip : LipschitzOnWith L g (WithLp.toLp 2 '' (Ω ×ˢ O_Y))) (hlb : IsLevelBoundedOn Y g)
    (hwc : ∀ y ∈ O_Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    LipschitzOnWith L (bilevelValueFun Y g) Ω ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω (bilevelValueFun Y g) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  have hg_lip_Y := hg_lip.mono (image_mono (prod_mono Subset.rfl hY_sub))
  refine ⟨lipschitzOnWith_bilevelValueFun_of_joint_lipschitzOnWith hg_lip_Y fun x hx ↦
      (nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn
        hY_ne hY_closed hg_lip_Y.continuousOn hlb hx).1,
    clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds hY_ne hY_closed
      (hΩ_open.mem_nhds hx₀) hΩ_conv hg_lip_Y.continuousOn hlb fun y hy ↦ hwc y (hY_sub hy)⟩

end NoncompactWeaklyConcaveSubdiff

end NoncompactWeaklyConcaveDanskin

/-! ### 6. Jointly Convex Danskin's Theorem and Nonconvex-Y Sharpness Witness -/

section JointlyConvexDanskin

/-- Joint convexity of `g` on `E × F` and convexity of `Y` imply global convexity of
`bilevelValueFun Y g` whenever `bilevelArgminSet Y g x` is nonempty at every `x : E`. -/
theorem convexOn_bilevelValueFun_of_convexOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {Y : Set F} (hY_conv : Convex ℝ Y)
    {g : WithLp 2 (E × F) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hatt : ∀ x : E, (bilevelArgminSet Y g x).Nonempty) :
    ConvexOn ℝ Set.univ (bilevelValueFun Y g) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := hatt x₁; obtain ⟨y₂, hy₂⟩ := hatt x₂
  have hcomb : WithLp.toLp 2 (a • x₁ + b • x₂, a • y₁ + b • y₂) =
      a • WithLp.toLp 2 (x₁, y₁) + b • WithLp.toLp 2 (x₂, y₂) := prodLp_ext rfl rfl
  have hv_le := bilevelValueFun_le_of_mem (bddBelow_image_of_nonempty_bilevelArgminSet
    (hatt (a • x₁ + b • x₂)))
    (hY_conv (mem_bilevelArgminSet_iff.1 hy₁).1 (mem_bilevelArgminSet_iff.1 hy₂).1 ha hb hab)
  have hcvx := hg_conv.2 (mem_univ (WithLp.toLp 2 (x₁, y₁)))
    (mem_univ (WithLp.toLp 2 (x₂, y₂))) ha hb hab
  rw [← hcomb, ← bilevelValueFun_eq_of_mem_bilevelArgminSet hy₁,
    ← bilevelValueFun_eq_of_mem_bilevelArgminSet hy₂] at hcvx
  simp only [smul_eq_mul] at hcvx ⊢
  exact hv_le.trans hcvx

section JointlyConvexDanskinSubdiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Jointly Convex Danskin's Theorem**: for nonempty closed convex `Y : Set F`, jointly convex
`g` on `WithLp 2 (E × F)`, `IsLevelBoundedOn Y g`, and the partial differentiation formula
`ζ ∈ ∂g(x₀, y) ↔ ζ.fst ∈ ∂_x g(x₀, y) ∧ ζ.snd ∈ ∂_y g(x₀, y)` at active `y`, `bilevelValueFun Y g`
is globally convex, `bilevelArgminSet Y g x₀` is nonempty, and
`clarkeGradSubdiff (bilevelValueFun Y g) x₀ = partialClarkeGradX g x₀ y` for every active `y`
(hence also equals `danskinSubdiffHull Y g x₀`). -/
theorem danskin_convex_of_partialClarkeFormula
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {g : WithLp 2 (E × F) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hlb : IsLevelBoundedOn Y g)
    {x₀ : E} (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    ConvexOn ℝ Set.univ (bilevelValueFun Y g) ∧ (bilevelArgminSet Y g x₀).Nonempty ∧
      (∀ y ∈ bilevelArgminSet Y g x₀,
        VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
          partialClarkeGradX g x₀ y) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  have hg_cont : Continuous g := hg_conv.locallyLipschitz.continuous
  have hatt : ∀ x : E, (bilevelArgminSet Y g x).Nonempty := fun x ↦
    (nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn
      hY_ne hY_closed hg_cont.continuousOn hlb (mem_univ x)).1
  have hv_conv := convexOn_bilevelValueFun_of_convexOn hY_conv hg_conv hatt
  have hv_cont : Continuous (bilevelValueFun Y g) := hv_conv.locallyLipschitz.continuous
  have hsingle_eq : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        partialClarkeGradX g x₀ y₀ := fun y₀ hy₀ ↦ by
    have hgx_conv : ConvexOn ℝ Set.univ (fun x ↦ g (WithLp.toLp 2 (x, y₀))) :=
      ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
        have h := hg_conv.2 (mem_univ (WithLp.toLp 2 (x₁, y₀)))
          (mem_univ (WithLp.toLp 2 (x₂, y₀))) ha hb hab
        rwa [show a • WithLp.toLp 2 (x₁, y₀) + b • WithLp.toLp 2 (x₂, y₀) =
          WithLp.toLp 2 (a • x₁ + b • x₂, y₀) from prodLp_ext rfl (by simp [← add_smul, hab])] at h⟩
    have hgy_conv : ConvexOn ℝ Set.univ (fun y ↦ g (WithLp.toLp 2 (x₀, y))) :=
      ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
        have h := hg_conv.2 (mem_univ (WithLp.toLp 2 (x₀, y₁)))
          (mem_univ (WithLp.toLp 2 (x₀, y₂))) ha hb hab
        rwa [show a • WithLp.toLp 2 (x₀, y₁) + b • WithLp.toLp 2 (x₀, y₂) =
          WithLp.toLp 2 (x₀, a • y₁ + b • y₂) from prodLp_ext (by simp [← add_smul, hab]) rfl] at h⟩
    have hgx_cont : Continuous (fun x ↦ g (WithLp.toLp 2 (x, y₀))) :=
      hg_cont.comp (continuous_toLp_prod.comp (continuous_id.prodMk continuous_const))
    have hgy_cont : Continuous (fun y ↦ g (WithLp.toLp 2 (x₀, y))) :=
      hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id))
    ext ξ; rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
        hv_conv hv_cont.continuousAt, mem_partialClarkeGradX_iff,
      VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
        hgx_conv hgx_cont.continuousAt]
    simp only [mem_ofPred_eq]; refine ⟨fun hv x ↦ ?_, fun hξ x ↦ ?_⟩
    · have hv₀ := bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀
      exact (hv₀ ▸ hv x).trans (bilevelValueFun_le_of_mem
        (bddBelow_image_of_nonempty_bilevelArgminSet (hatt x)) (mem_bilevelArgminSet_iff.1 hy₀).1)
    · obtain ⟨η, hη_sub, hη_nc⟩ := (VariationalAnalysis.isMinOn_iff_exists_neg_mem_convexNormalCone
        hY_conv hgy_conv hgy_cont.continuousAt (mem_bilevelArgminSet_iff.1 hy₀).1).1
        (mem_bilevelArgminSet_iff.1 hy₀).2
      have hξ_mem : ξ ∈ partialClarkeGradX g x₀ y₀ := by
        rw [mem_partialClarkeGradX_iff,
          VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
            hgx_conv hgx_cont.continuousAt]; exact hξ
      have hζ_mem := (hpart y₀ hy₀ (WithLp.toLp 2 (ξ, η))).2
        ⟨hξ_mem, mem_partialClarkeGradY_iff.2 hη_sub⟩
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
        hg_conv hg_cont.continuousAt] at hζ_mem
      have hv₀ := bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀
      refine le_bilevelValueFun_of_forall hY_ne fun y hyY ↦ ?_
      have hj := hζ_mem (WithLp.toLp 2 (x, y))
      rw [show WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y₀) =
        WithLp.toLp 2 (x - x₀, y - y₀) from prodLp_ext rfl rfl, WithLp.prod_inner_apply] at hj
      have hnc := (VariationalAnalysis.mem_convexNormalCone_iff.1 hη_nc).2 y hyY
      rw [inner_neg_left] at hnc; dsimp only at hj; linarith only [hv₀, hj, hnc]
  have hhull_eq : VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
      danskinSubdiffHull Y g x₀ :=
    (danskinSubdiffHull_eq_of_forall_eq (hatt x₀)
      (VariationalAnalysis.convex_clarkeGradSubdiff _ x₀)
      (fun y hy ↦ (hsingle_eq y hy).symm)).symm
  exact ⟨hv_conv, hatt x₀, hsingle_eq, hhull_eq⟩

/-- Single-minimizer Clarke subdifferential identity `∂v(x₀) = ∂_x g(x₀, y)` under joint convexity
and the partial differentiation formula. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_partialClarkeGradX_of_convexOn
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {g : WithLp 2 (E × F) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hlb : IsLevelBoundedOn Y g)
    {x₀ : E} (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y)
    {y : F} (hy : y ∈ bilevelArgminSet Y g x₀) :
    VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ = partialClarkeGradX g x₀ y :=
  (danskin_convex_of_partialClarkeFormula hY_ne hY_closed hY_conv hg_conv hlb hpart).2.2.1 y hy

/-- Hull-form Clarke subdifferential identity `∂v(x₀) = danskinSubdiffHull Y g x₀` under joint
convexity and the partial differentiation formula. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_danskinSubdiffHull_of_convexOn
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {g : WithLp 2 (E × F) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hlb : IsLevelBoundedOn Y g)
    {x₀ : E} (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ = danskinSubdiffHull Y g x₀ :=
  (danskin_convex_of_partialClarkeFormula hY_ne hY_closed hY_conv hg_conv hlb hpart).2.2.2

end JointlyConvexDanskinSubdiff

section JointlyConvexWitness

/-- Unconditional non-degenerate joint-hypothesis witness for
`danskin_convex_of_partialClarkeFormula`: for the unbounded closed
convex set `Y = Set.Ici (0 : ℝ)` and the nonsmooth jointly convex objective
`g (x, y) = |x| + (x - y) ^ 2` at `x₀ = 0`, every hypothesis and conclusion of
`danskin_convex_of_partialClarkeFormula` holds, with `bilevelArgminSet Y g 0 = {0}` and
`clarkeGradSubdiff (bilevelValueFun Y g) 0 = Set.Icc (-1 : ℝ) 1 = partialClarkeGradX g 0 0`. -/
theorem witness_danskin_convex :
    let Y : Set ℝ := Set.Ici 0
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ |p.fst| + (p.fst - p.snd) ^ 2
    Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧
      ConvexOn ℝ Set.univ g ∧ IsLevelBoundedOn Y g ∧
      (∀ y ∈ bilevelArgminSet Y g 0, ∀ ζ : WithLp 2 (ℝ × ℝ),
        ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (0, y)) ↔
          ζ.fst ∈ partialClarkeGradX g 0 y ∧ ζ.snd ∈ partialClarkeGradY g 0 y) ∧
      bilevelArgminSet Y g 0 = {0} ∧
      ConvexOn ℝ Set.univ (bilevelValueFun Y g) ∧
      (bilevelArgminSet Y g 0).Nonempty ∧
      (∀ y ∈ bilevelArgminSet Y g 0,
        VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 =
          partialClarkeGradX g 0 y) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 = danskinSubdiffHull Y g 0 ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 = Set.Icc (-1 : ℝ) 1 ∧
      partialClarkeGradX g 0 0 = Set.Icc (-1 : ℝ) 1 := by
  dsimp only
  let Y : Set ℝ := Set.Ici 0
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ |p.fst| + (p.fst - p.snd) ^ 2
  have hY_ne : Y.Nonempty := ⟨0, le_rfl⟩
  have hY_closed : IsClosed Y := isClosed_Ici
  have hY_conv : Convex ℝ Y := convex_Ici 0
  have habs_conv : ConvexOn ℝ Set.univ (fun p : WithLp 2 (ℝ × ℝ) ↦ |p.fst|) :=
    ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb _hab ↦ by
      change |a * p₁.fst + b * p₂.fst| ≤ a * |p₁.fst| + b * |p₂.fst|
      calc |a * p₁.fst + b * p₂.fst| ≤ |a * p₁.fst| + |b * p₂.fst| := abs_add_le _ _
        _ = a * |p₁.fst| + b * |p₂.fst| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hsq_conv : ConvexOn ℝ Set.univ (fun p : WithLp 2 (ℝ × ℝ) ↦ (p.fst - p.snd) ^ 2) :=
    ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ by
      change (a * p₁.fst + b * p₂.fst - (a * p₁.snd + b * p₂.snd)) ^ 2 ≤
        a * (p₁.fst - p₁.snd) ^ 2 + b * (p₂.fst - p₂.snd) ^ 2
      have h1 := hab ▸ one_mul (a * (p₁.fst - p₁.snd) ^ 2 + b * (p₂.fst - p₂.snd) ^ 2)
      nlinarith only [h1, mul_nonneg ha hb, sq_nonneg ((p₁.fst - p₁.snd) - (p₂.fst - p₂.snd))]⟩
  have hg_conv : ConvexOn ℝ Set.univ g := habs_conv.add hsq_conv
  have hg_cont : Continuous g := hg_conv.locallyLipschitz.continuous
  have hlb : IsLevelBoundedOn Y g := isLevelBoundedOn_iff_exists_norm_le.2 fun x' M ↦ by
    refine ⟨Metric.ball x' 1, Metric.ball_mem_nhds x' zero_lt_one,
      |x'| + 1 + Real.sqrt (max M 0), fun x hx y _ hgy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hsq_le : (x - y) ^ 2 ≤ max M 0 := by
      have h1 : |x| + (x - y) ^ 2 ≤ M := hgy
      linarith only [h1, abs_nonneg x, le_max_left M 0]
    have hxy_abs : |x - y| ≤ Real.sqrt (max M 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
    have hx_abs : |x| ≤ |x'| + 1 := by
      have := abs_sub_abs_le_abs_sub x x'; linarith only [hx, this]
    rw [Real.norm_eq_abs]
    calc |y| = |x - (x - y)| := by ring_nf
      _ ≤ |x| + |x - y| := abs_sub _ _
      _ ≤ |x'| + 1 + Real.sqrt (max M 0) := add_le_add hx_abs hxy_abs
  have harg0 : bilevelArgminSet Y g 0 = {0} := by
    ext y
    simp only [mem_bilevelArgminSet_iff, isMinOn_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, hmin⟩ ↦ ?_, ?_⟩
    · have hle : g (WithLp.toLp 2 (0, y)) ≤ g (WithLp.toLp 2 (0, 0)) := hmin 0 le_rfl
      change |0| + (0 - y) ^ 2 ≤ |0| + (0 - 0) ^ 2 at hle
      nlinarith only [hle]
    · rintro rfl
      refine ⟨le_rfl, fun y' _ ↦ ?_⟩
      change |0| + (0 - 0) ^ 2 ≤ |0| + (0 - y') ^ 2
      nlinarith only [sq_nonneg y']
  have hgx0_conv : ConvexOn ℝ Set.univ (fun x' : ℝ ↦ g (WithLp.toLp 2 (x', 0))) :=
    ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      have h := hg_conv.2 (mem_univ (WithLp.toLp 2 (x₁, 0)))
        (mem_univ (WithLp.toLp 2 (x₂, 0))) ha hb hab
      rwa [show a • WithLp.toLp 2 (x₁, (0 : ℝ)) + b • WithLp.toLp 2 (x₂, (0 : ℝ)) =
        WithLp.toLp 2 (a * x₁ + b * x₂, 0) from prodLp_ext rfl (by simp)] at h⟩
  have hgx0_cont : Continuous (fun x' : ℝ ↦ g (WithLp.toLp 2 (x', 0))) :=
    hgx0_conv.locallyLipschitz.continuous
  have hpx00 : partialClarkeGradX g 0 0 = Set.Icc (-1 : ℝ) 1 := by
    ext ξ
    rw [mem_partialClarkeGradX_iff,
      VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
        hgx0_conv hgx0_cont.continuousAt]
    simp only [mem_ofPred_eq, Set.mem_Icc]
    have h00 : |(0 : ℝ)| + (0 - 0) ^ 2 = 0 := by norm_num
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ x' ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      have hval := h ((ξ + 1) / 2)
      simp only [RCLike.inner_apply, conj_trivial, sub_zero] at hval
      change |0| + (0 - 0) ^ 2 + ((ξ + 1) / 2) * ξ ≤
        |(ξ + 1) / 2| + ((ξ + 1) / 2 - 0) ^ 2 at hval
      rw [h00, zero_add, abs_of_neg (show (ξ + 1) / 2 < 0 by linarith only [hlt])] at hval
      nlinarith only [hlt, hval]
    · by_contra hgt; push Not at hgt
      have hval := h ((ξ - 1) / 2)
      simp only [RCLike.inner_apply, conj_trivial, sub_zero] at hval
      change |0| + (0 - 0) ^ 2 + ((ξ - 1) / 2) * ξ ≤
        |(ξ - 1) / 2| + ((ξ - 1) / 2 - 0) ^ 2 at hval
      rw [h00, zero_add, abs_of_pos (show 0 < (ξ - 1) / 2 by linarith only [hgt])] at hval
      nlinarith only [hgt, hval]
    · simp only [RCLike.inner_apply, conj_trivial, sub_zero]
      change |0| + (0 - 0) ^ 2 + x' * ξ ≤ |x'| + (x' - 0) ^ 2
      have habs : x' * ξ ≤ |x'| := (le_abs_self (x' * ξ)).trans <| by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x') (abs_le.2 ⟨h1, h2⟩)
      rw [h00, zero_add]; nlinarith only [habs, sq_nonneg x']
  have hpy00 : partialClarkeGradY g 0 0 = {0} := by
    have hfn : (fun y' : ℝ ↦ g (WithLp.toLp 2 (0, y'))) = fun y' : ℝ ↦ ‖y'‖ ^ 2 :=
      funext fun y' ↦ by change |0| + (0 - y') ^ 2 = ‖y'‖ ^ 2; simp [Real.norm_eq_abs]
    have hderiv : HasStrictFDerivAt (fun y' : ℝ ↦ g (WithLp.toLp 2 (0, y')))
        (innerSL ℝ (0 : ℝ)) 0 := by
      rw [hfn]; simpa using hasStrictFDerivAt_norm_sq (0 : ℝ)
    ext η
    rw [mem_partialClarkeGradY_iff, hderiv.clarkeGradSubdiff_eq_singleton]
  have hpart : ∀ y ∈ bilevelArgminSet Y g 0, ∀ ζ : WithLp 2 (ℝ × ℝ),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (0, y)) ↔
        ζ.fst ∈ partialClarkeGradX g 0 y ∧ ζ.snd ∈ partialClarkeGradY g 0 y := by
    intro y hy ζ
    rw [harg0, mem_singleton_iff] at hy
    subst hy
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      hg_conv hg_cont.continuousAt, hpx00, hpy00]
    simp only [mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    have hsub0 : ∀ p : WithLp 2 (ℝ × ℝ), p - WithLp.toLp 2 (0, 0) = p := fun p ↦
      prodLp_ext (sub_zero _) (sub_zero _)
    have h00 : |(0 : ℝ)| + (0 - 0) ^ 2 = 0 := by norm_num
    refine ⟨fun h ↦ ?_, fun ⟨⟨h1, h2⟩, h3⟩ p ↦ ?_⟩
    · have hbound : ∀ x y : ℝ, x * ζ.fst + y * ζ.snd ≤ |x| + (x - y) ^ 2 := fun x y ↦ by
        have hx := h (WithLp.toLp 2 (x, y))
        rw [hsub0, WithLp.prod_inner_apply] at hx
        simp only [RCLike.inner_apply, conj_trivial] at hx
        change |0| + (0 - 0) ^ 2 + (x * ζ.fst + y * ζ.snd) ≤ |x| + (x - y) ^ 2 at hx
        rw [h00, zero_add] at hx
        exact hx
      have h0 := hbound 0 (ζ.snd / 2)
      have hsnd : ζ.snd = 0 := by
        rw [zero_mul, zero_add, show |(0 : ℝ)| = 0 by norm_num, zero_add] at h0
        nlinarith only [h0]
      have hm1 := hbound (-1) (-1)
      have hp1 := hbound 1 1
      rw [hsnd] at hm1 hp1
      exact ⟨⟨by linarith only [hm1, show |(-1 : ℝ)| = 1 by norm_num],
        by linarith only [hp1, show |(1 : ℝ)| = 1 by norm_num]⟩, hsnd⟩
    · rw [hsub0, WithLp.prod_inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      change |0| + (0 - 0) ^ 2 + (p.fst * ζ.fst + p.snd * ζ.snd) ≤ |p.fst| + (p.fst - p.snd) ^ 2
      have habs : p.fst * ζ.fst ≤ |p.fst| := (le_abs_self (p.fst * ζ.fst)).trans <| by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg p.fst) (abs_le.2 ⟨h1, h2⟩)
      rw [h00, zero_add, h3]; nlinarith only [habs, sq_nonneg (p.fst - p.snd)]
  obtain ⟨hv_conv, hne0, hsingle_eq, hhull_eq⟩ :=
    danskin_convex_of_partialClarkeFormula hY_ne hY_closed hY_conv hg_conv hlb hpart
  have hv_sub_eq : VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 =
      Set.Icc (-1 : ℝ) 1 := by
    rw [hsingle_eq 0 (by rw [harg0]; exact rfl), hpx00]
  exact ⟨hY_ne, hY_closed, hY_conv, hg_conv, hlb, hpart, harg0, hv_conv, hne0, hsingle_eq,
    hhull_eq, hv_sub_eq, hpx00⟩

end JointlyConvexWitness

end JointlyConvexDanskin

section NonconvexYSharpnessWitness

private lemma hasStrictFDerivAt_diffSq_joint (x y : ℝ) :
    HasStrictFDerivAt (fun p : WithLp 2 (ℝ × ℝ) ↦ (p.fst - p.snd) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 (2 * (x - y), -2 * (x - y)))) (WithLp.toLp 2 (x, y)) := by
  let diffCLM : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have hfn : (fun p : WithLp 2 (ℝ × ℝ) ↦ (p.fst - p.snd) ^ 2) = (fun t : ℝ ↦ ‖t‖ ^ 2) ∘ diffCLM :=
    funext fun p ↦ by change (p.fst - p.snd) ^ 2 = ‖p.fst - p.snd‖ ^ 2; simp [Real.norm_eq_abs]
  rw [hfn]
  refine ((hasStrictFDerivAt_norm_sq (diffCLM (WithLp.toLp 2 (x, y)))).comp
    (WithLp.toLp 2 (x, y)) diffCLM.hasStrictFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  change 2 • ((v.fst - v.snd) * (x - y)) = v.fst * (2 * (x - y)) + v.snd * (-2 * (x - y))
  rw [two_smul]; ring

private lemma hasStrictFDerivAt_diffSq_x (x y : ℝ) :
    HasStrictFDerivAt (fun x' : ℝ ↦ (x' - y) ^ 2) (innerSL ℝ (2 * (x - y))) x := by
  have hfn : (fun x' : ℝ ↦ (x' - y) ^ 2) = (fun t : ℝ ↦ ‖t‖ ^ 2) ∘ fun x' : ℝ ↦ x' - y :=
    funext fun _ ↦ by change (_ : ℝ) ^ 2 = ‖_‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]
  rw [hfn]; refine ((hasStrictFDerivAt_norm_sq (x - y)).comp x
    ((hasStrictFDerivAt_id x).sub (hasStrictFDerivAt_const y x))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, sub_zero,
    innerSL_apply_apply, RCLike.inner_apply, conj_trivial]; rw [two_smul]; ring

private lemma hasStrictFDerivAt_diffSq_y (x y : ℝ) :
    HasStrictFDerivAt (fun y' : ℝ ↦ (x - y') ^ 2) (innerSL ℝ (-2 * (x - y))) y := by
  have hfn : (fun y' : ℝ ↦ (x - y') ^ 2) = (fun t : ℝ ↦ ‖t‖ ^ 2) ∘ fun y' : ℝ ↦ x - y' :=
    funext fun _ ↦ by change (_ : ℝ) ^ 2 = ‖_‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]
  rw [hfn]; refine ((hasStrictFDerivAt_norm_sq (x - y)).comp y
    ((hasStrictFDerivAt_const x y).sub (hasStrictFDerivAt_id y))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, zero_sub, neg_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  rw [two_smul]; ring

/-- **Sharpness witness showing `Convex ℝ Y` cannot be dropped in jointly convex Danskin**:
`Convex ℝ Y` is a standing assumption in §1 (`smoothing_bilevel.tex:527`), though omitted from the
local statement of Theorem 3.12 right after Theorems 3.10–3.11.
For `Y = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2` and `g (x, y) = (x - y) ^ 2`, `Y` is nonempty,
compact, closed, and non-convex, `g` is globally convex and uniformly level-bounded on `Y`, the
partial differentiation formula `ζ ∈ ∂g(0, y) ↔ ζ.fst ∈ ∂_x g(0, y) ∧ ζ.snd ∈ ∂_y g(0, y)` holds
for all `y ∈ bilevelArgminSet Y g 0`, `1 ∈ bilevelArgminSet Y g 0` with
`partialClarkeGradX g 0 1 = {-2}`, yet
`clarkeGradSubdiff (bilevelValueFun Y g) 0 = Set.Icc (-2 : ℝ) 2 ≠ partialClarkeGradX g 0 1`. -/
theorem danskin_convex_nonconvexY_counterexample :
    let Y : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ (p.fst - p.snd) ^ 2
    Y.Nonempty ∧ IsCompact Y ∧ IsClosed Y ∧ ¬ Convex ℝ Y ∧
      ConvexOn ℝ Set.univ g ∧ IsLevelBoundedOn Y g ∧
      (∀ y ∈ bilevelArgminSet Y g 0, ∀ ζ : WithLp 2 (ℝ × ℝ),
        ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (0, y)) ↔
          ζ.fst ∈ partialClarkeGradX g 0 y ∧ ζ.snd ∈ partialClarkeGradY g 0 y) ∧
      (1 : ℝ) ∈ bilevelArgminSet Y g 0 ∧ partialClarkeGradX g 0 1 = {-2} ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 = Set.Icc (-2 : ℝ) 2 ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 ≠ partialClarkeGradX g 0 1 := by
  dsimp only; let Y : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ (p.fst - p.snd) ^ 2
  have hY_ne : Y.Nonempty := ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩
  have hY_comp : IsCompact Y := isCompact_Icc.union isCompact_Icc
  have hY_not_conv : ¬ Convex ℝ Y := fun hconv ↦ by
    have h0 := hconv (x := -1) (Or.inl ⟨by norm_num, le_rfl⟩) (y := 1)
      (Or.inr ⟨le_rfl, by norm_num⟩) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num); norm_num [Y] at h0
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ by
    change (a * p₁.fst + b * p₂.fst - (a * p₁.snd + b * p₂.snd)) ^ 2 ≤
      a * (p₁.fst - p₁.snd) ^ 2 + b * (p₂.fst - p₂.snd) ^ 2
    have h1 := hab ▸ one_mul (a * (p₁.fst - p₁.snd) ^ 2 + b * (p₂.fst - p₂.snd) ^ 2)
    nlinarith [mul_nonneg ha hb, sq_nonneg ((p₁.fst - p₁.snd) - (p₂.fst - p₂.snd))]⟩
  have hpart_x : ∀ x y : ℝ, partialClarkeGradX g x y = {2 * (x - y)} := fun x y ↦ by
    ext ξ
    rw [mem_partialClarkeGradX_iff]
    change ξ ∈ VariationalAnalysis.clarkeGradSubdiff (fun x' : ℝ ↦ (x' - y) ^ 2) x ↔
      ξ ∈ {2 * (x - y)}
    rw [(hasStrictFDerivAt_diffSq_x x y).clarkeGradSubdiff_eq_singleton]
  have hpart_y : ∀ x y : ℝ, partialClarkeGradY g x y = {-2 * (x - y)} := fun x y ↦ by
    ext η
    rw [mem_partialClarkeGradY_iff]
    change η ∈ VariationalAnalysis.clarkeGradSubdiff (fun y' : ℝ ↦ (x - y') ^ 2) y ↔
      η ∈ {-2 * (x - y)}
    rw [(hasStrictFDerivAt_diffSq_y x y).clarkeGradSubdiff_eq_singleton]
  have hpart_formula : ∀ y ∈ bilevelArgminSet Y g 0, ∀ ζ : WithLp 2 (ℝ × ℝ),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (0, y)) ↔
        ζ.fst ∈ partialClarkeGradX g 0 y ∧ ζ.snd ∈ partialClarkeGradY g 0 y := fun y _ ζ ↦ by
    rw [(hasStrictFDerivAt_diffSq_joint 0 y).clarkeGradSubdiff_eq_singleton, hpart_x 0 y,
      hpart_y 0 y, mem_singleton_iff, mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ prodLp_ext h1 h2⟩
  have harg0 : bilevelArgminSet Y g 0 = {-1, 1} := by
    ext y; simp only [mem_bilevelArgminSet_iff, isMinOn_iff, mem_insert_iff, mem_singleton_iff]
    have hge1 : ∀ y' ∈ Y, (1 : ℝ) ≤ g (WithLp.toLp 2 (0, y')) := fun y' hy' ↦ by
      change (1 : ℝ) ≤ (0 - y') ^ 2; rcases hy' with ⟨_, hy'⟩ | ⟨hy', _⟩ <;> nlinarith
    refine ⟨fun ⟨hyY, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hle1 : (0 - y) ^ 2 ≤ 1 := by
        simpa [g] using hmin (1 : ℝ) (Or.inr ⟨le_rfl, by norm_num⟩)
      have hge1' : (1 : ℝ) ≤ (0 - y) ^ 2 := hge1 y hyY
      rcases sq_eq_one_iff.1 (by nlinarith : y ^ 2 = 1) with rfl | rfl <;> [exact Or.inr rfl;
        exact Or.inl rfl]
    · rcases h with rfl | rfl
      · exact ⟨Or.inl ⟨by norm_num, le_rfl⟩, fun y' hy' ↦ by simpa [g] using hge1 y' hy'⟩
      · exact ⟨Or.inr ⟨le_rfl, by norm_num⟩, fun y' hy' ↦ by simpa [g] using hge1 y' hy'⟩
  have hpx_01 : partialClarkeGradX g 0 1 = {-2} := by rw [hpart_x 0 1]; norm_num
  have hwc_g : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn 2 Set.univ
      (fun x : ℝ ↦ g (WithLp.toLp 2 (x, y))) := fun y _ ↦ by
    rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
    change -((a * x₁ + b * x₂ - y) ^ 2) + (2 / 2) * ‖a * x₁ + b * x₂‖ ^ 2 ≤
      a * (-((x₁ - y) ^ 2) + (2 / 2) * ‖x₁‖ ^ 2) + b * (-((x₂ - y) ^ 2) + (2 / 2) * ‖x₂‖ ^ 2)
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (a + b - 1) * y ^ 2 = 0 := by rw [hab, sub_self, zero_mul]
    linarith [show a * (-(x₁ - y) ^ 2 + 2 / 2 * x₁ ^ 2) + b * (-(x₂ - y) ^ 2 + 2 / 2 * x₂ ^ 2) -
        (-(a * x₁ + b * x₂ - y) ^ 2 + 2 / 2 * (a * x₁ + b * x₂) ^ 2) = -((a + b - 1) * y ^ 2) by
      ring]
  have hg_cont : Continuous g :=
    let he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
    ((continuous_fst.comp he).sub (continuous_snd.comp he)).pow 2
  have hv_sub : VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 = Set.Icc (-2) 2 := by
    rw [(clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds hY_ne hY_comp.isClosed
      univ_mem convex_univ hg_cont.continuousOn
      (isLevelBoundedOn_of_isBounded hY_comp.isBounded g) hwc_g).2,
      danskinSubdiffHull_eq_convexHull_image_of_eq_singleton (fun y _ ↦ hpart_x 0 y), harg0,
      show (fun y : ℝ ↦ 2 * (0 - y)) '' ({-1, 1} : Set ℝ) = {-2, 2} by
        ext ξ; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
        exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩ <;> norm_num,
          fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨1, Or.inr rfl, by norm_num⟩;
            exact ⟨-1, Or.inl rfl, by norm_num⟩]⟩]
    refine Subset.antisymm (convexHull_min ?_ (convex_Icc (-2) 2)) fun t ⟨ht1, ht2⟩ ↦ ?_
    · rintro ξ (rfl | rfl) <;> constructor <;> norm_num
    · have hcomb : ((2 - t) / 4) • (-2 : ℝ) + ((t + 2) / 4) • (2 : ℝ) = t := by
        simp only [smul_eq_mul]; ring
      exact hcomb ▸ (convex_convexHull ℝ ({-2, 2} : Set ℝ))
        (subset_convexHull ℝ _ (Or.inl rfl)) (subset_convexHull ℝ _ (Or.inr rfl))
        (by linarith) (by linarith) (by ring)
  have hv_ne : VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) 0 ≠
      partialClarkeGradX g 0 1 := by
    rw [hv_sub, hpx_01]; intro heq
    have hmem : (2 : ℝ) ∈ ({-2} : Set ℝ) := heq ▸ ⟨by norm_num, le_rfl⟩; norm_num at hmem
  exact ⟨hY_ne, hY_comp, hY_comp.isClosed, hY_not_conv, hg_conv,
    isLevelBoundedOn_of_isBounded hY_comp.isBounded g, hpart_formula,
    by rw [harg0]; exact Or.inr rfl, hpx_01, hv_sub, hv_ne⟩

end NonconvexYSharpnessWitness

end Papers.arxiv_2401_17852
