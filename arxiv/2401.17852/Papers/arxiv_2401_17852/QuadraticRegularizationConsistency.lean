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

public import Papers.arxiv_2401_17852.QuadraticRegularizationSmooth

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2401_17852.DanskinExtended
import Papers.arxiv_2401_17852.DanskinNoncompactAndConvex

/-!
# Quadratic Regularization Gradient Consistency (Section 3.2)

Gradient outer-limit inclusion (`gradOuterLimit_quadRegValueFun_nonempty_and_subset`),
pointwise/domain-level gradient consistency under smoothness (requiring `O_Y` neighborhood per
Formalization Note A.2), weak concavity, and joint convexity, and a joint non-degenerate Section 3
witness (`witness_quadReg_gradConsistent`). (See `QuadraticRegularizationErratum` for the
`Ω × Y` vs. `Ω × O_Y` formalization note counterexample.)
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma norm_fst_le_prodLp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) :
    ‖z.fst‖ ≤ ‖z‖ := by
  have hle : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [prodLp_norm_sq]; linarith [sq_nonneg ‖z.snd‖]
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

/-! ### 6. Gradient Outer Limit and Gradient Consistency -/

section QuadRegGradientConsistency

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Nonemptiness and active partial-subdifferential inclusion of `gradOuterLimit (quadRegValueFun
Y gμ) x₀` under explicit local gradient boundedness of `gμ` near active lower-level minimizers. -/
theorem gradOuterLimit_quadRegValueFun_nonempty_and_subset_of_bounded
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hgc : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hproj : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀)
    (hbdd : ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    (gradOuterLimit (quadRegValueFun Y gμ) x₀).Nonempty ∧
      gradOuterLimit (quadRegValueFun Y gμ) x₀ ⊆
        ⋃ y₀ ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y₀ := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  have hgμ_cont : ∀ μ > 0, ContinuousOn (gμ μ) (prodLpSet O_X Y) := fun μ hμ ↦
    (hsm.contDiffOn hμ).continuousOn.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  refine ⟨?_, fun ξ hξ ↦ ?_⟩
  · let μ₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hμ₀_pos : ∀ k, 0 < μ₀ k := fun k ↦ by positivity
    have hμ₀_lim : Tendsto μ₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨hbdd_y, hcl_y⟩ := isBounded_and_clusterPt_mem_bilevelArgminSet_quadRegMinimizer
      hY_ne hY_closed hO_X hgμ_cont hg_cont hA hlb hunif hx₀ tendsto_const_nhds hμ₀_pos hμ₀_lim
    obtain ⟨y₀, _, n₁, hn₁, hy₀_lim⟩ := hbdd_y.isCompact_closure.tendsto_subseq
      fun k ↦ subset_closure (mem_range_self k)
    have hy₀_opt : y₀ ∈ bilevelArgminSet Y g x₀ :=
      hcl_y y₀ (hy₀_lim.mapClusterPt.of_comp hn₁.tendsto_atTop)
    obtain ⟨δ, hδ_pos, M, hM⟩ := hbdd y₀ hy₀_opt
    obtain ⟨N, hN⟩ := eventually_atTop.1 <|
      (hy₀_lim.eventually (ball_mem_nhds y₀ hδ_pos)).and
        ((hμ₀_lim.comp hn₁.tendsto_atTop).eventually (Iio_mem_nhds hδ_pos))
    let gseq : ℕ → E := fun j ↦ gradient (quadRegValueFun Y gμ (μ₀ (n₁ (j + N)))) x₀
    have hgseq_cb : ∀ j, gseq j ∈ closedBall (0 : E) (max M 0) := fun j ↦ by
      rw [mem_closedBall, dist_zero_right]
      have ⟨hy_j, hμ_j⟩ := hN (j + N) (Nat.le_add_left N j)
      let m := n₁ (j + N)
      have hgfst := gradient_quadRegValueFun_eq_fst hY_ne hY_closed hO_X hO_Y hYO
        (hsm.contDiffOn (hμ₀_pos m)) hA (hμ₀_pos m) hx₀
      dsimp only [gseq]; rw [hgfst]
      exact (norm_fst_le_prodLp _).trans
        ((hM x₀ (mem_ball_self hδ_pos) _ hy_j _ ⟨hμ₀_pos m, hμ_j⟩).trans (le_max_left _ _))
    obtain ⟨ξ₀, _, n₂, hn₂, hξ₀_lim⟩ := (isCompact_closedBall (0 : E) (max M 0)).tendsto_subseq
      hgseq_cb
    exact ⟨ξ₀, fun _ ↦ x₀, fun m ↦ μ₀ (n₁ (n₂ m + N)), tendsto_const_nhds,
      fun m ↦ hμ₀_pos _, (hμ₀_lim.comp hn₁.tendsto_atTop).comp
        ((tendsto_add_atTop_nat N).comp hn₂.tendsto_atTop), hξ₀_lim⟩
  · obtain ⟨x, μ, hx_lim, hμ_pos, hμ_lim, hg_lim⟩ := mem_gradOuterLimit_iff.1 hξ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx_lim.eventually (hO_X.mem_nhds hx₀))
    obtain ⟨hbdd_y, hcl_y⟩ := isBounded_and_clusterPt_mem_bilevelArgminSet_quadRegMinimizer
      hY_ne hY_closed hO_X hgμ_cont hg_cont hA hlb hunif hx₀ hx_lim hμ_pos hμ_lim
    let y : ℕ → F := fun k ↦ quadRegMinimizer Y gμ (μ k) (x k)
    obtain ⟨y₀, _, n₁, hn₁, hy₀_lim⟩ := hbdd_y.isCompact_closure.tendsto_subseq
      fun j ↦ subset_closure (mem_range_self (j + N₀))
    let idx₁ : ℕ → ℕ := fun j ↦ n₁ j + N₀
    have hidx₁_mono : StrictMono idx₁ := (strictMono_add_nat N₀).comp hn₁
    have hy₀_opt : y₀ ∈ bilevelArgminSet Y g x₀ :=
      hcl_y y₀ (hy₀_lim.mapClusterPt.of_comp hidx₁_mono.tendsto_atTop)
    obtain ⟨δ, hδ_pos, M, hM⟩ := hbdd y₀ hy₀_opt
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 <|
      (((hx_lim.comp hidx₁_mono.tendsto_atTop).eventually (ball_mem_nhds x₀ hδ_pos)).and
        (hy₀_lim.eventually (ball_mem_nhds y₀ hδ_pos))).and
        ((hμ_lim.comp hidx₁_mono.tendsto_atTop).eventually (Iio_mem_nhds hδ_pos))
    let idx₂ : ℕ → ℕ := fun j ↦ idx₁ (j + N₁)
    have hidx₂_mono : StrictMono idx₂ := hidx₁_mono.comp (strictMono_add_nat N₁)
    let zseq : ℕ → WithLp 2 (E × F) := fun j ↦ WithLp.toLp 2 (x (idx₂ j), y (idx₂ j))
    have hzgrad_cb : ∀ j,
        gradient (gμ (μ (idx₂ j))) (zseq j) ∈ closedBall (0 : WithLp 2 (E × F)) (max M 0) :=
      fun j ↦ by
        rw [mem_closedBall, dist_zero_right]
        obtain ⟨⟨hx_j, hy_j⟩, hμ_j⟩ := hN₁ (j + N₁) (Nat.le_add_left N₁ j)
        exact (hM _ hx_j _ hy_j _ ⟨hμ_pos _, hμ_j⟩).trans (le_max_left _ _)
    obtain ⟨ζ, _, n₂, hn₂, hζ_lim⟩ :=
      (isCompact_closedBall (0 : WithLp 2 (E × F)) (max M 0)).tendsto_subseq hzgrad_cb
    have hz_sub : Tendsto (zseq ∘ n₂) atTop (𝓝 (WithLp.toLp 2 (x₀, y₀))) :=
      (continuous_toLp_prod.tendsto (x₀, y₀)).comp <|
        (hx_lim.comp (hidx₂_mono.comp hn₂).tendsto_atTop).prodMk_nhds
          (hy₀_lim.comp ((tendsto_add_atTop_nat N₁).comp hn₂.tendsto_atTop))
    have hζ_clarke : ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀)) :=
      (hgc y₀ hy₀_opt).2 ⟨zseq ∘ n₂, μ ∘ idx₂ ∘ n₂, hz_sub, fun m ↦ hμ_pos _,
        hμ_lim.comp (hidx₂_mono.comp hn₂).tendsto_atTop, hζ_lim⟩
    have hfst_lim : Tendsto (fun m ↦ (gradient (gμ (μ (idx₂ (n₂ m)))) (zseq (n₂ m))).fst)
        atTop (𝓝 ζ.fst) := (continuous_prodLp_fst.tendsto ζ).comp hζ_lim
    have hfst_eq_ξ : Tendsto (fun m ↦ (gradient (gμ (μ (idx₂ (n₂ m)))) (zseq (n₂ m))).fst)
        atTop (𝓝 ξ) := by
      refine (hg_lim.comp (hidx₂_mono.comp hn₂).tendsto_atTop).congr fun m ↦ ?_
      have hx_mem : x (idx₂ (n₂ m)) ∈ O_X :=
        hN₀ (idx₂ (n₂ m)) ((Nat.le_add_left N₀ _).trans le_rfl)
      exact gradient_quadRegValueFun_eq_fst hY_ne hY_closed hO_X hO_Y hYO
        (hsm.contDiffOn (hμ_pos _)) hA (hμ_pos _) hx_mem
    have hξ_eq : ξ = ζ.fst := tendsto_nhds_unique hfst_eq_ξ hfst_lim
    refine mem_iUnion₂.2 ⟨y₀, hy₀_opt, hproj y₀ hy₀_opt ?_⟩
    rw [hξ_eq]
    exact mem_prodLpFstSet_iff.2 ⟨ζ.snd, (toLp_fst_snd ζ).symm ▸ hζ_clarke⟩

/-- Nonemptiness and active partial-subdifferential inclusion of `gradOuterLimit (quadRegValueFun
Y gμ) x₀` with local gradient boundedness discharged automatically from `IsGradientConsistentOn` and
local Lipschitzness of `g`. -/
theorem gradOuterLimit_quadRegValueFun_nonempty_and_subset
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hlip : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hproj : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀) :
    (gradOuterLimit (quadRegValueFun Y gμ) x₀).Nonempty ∧
      gradOuterLimit (quadRegValueFun Y gμ) x₀ ⊆
        ⋃ y₀ ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y₀ := by
  obtain ⟨_, hg_cont_OY, hsm, hgc_all⟩ := isGradientConsistentOn_iff.1 hg_gc
  have hg_cont : ContinuousOn g (prodLpSet O_X Y) :=
    hg_cont_OY.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  exact gradOuterLimit_quadRegValueFun_nonempty_and_subset_of_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀
    (fun y₀ hy₀ ↦ hgc_all _ (mem_prodLpSet_iff.2 ⟨hx₀, hYO (mem_bilevelArgminSet_iff.1 hy₀).1⟩))
    hproj
    fun y₀ hy₀ ↦ local_gradient_bound_of_isGradientConsistentOn hYO hg_gc hx₀ hy₀ (hlip y₀ hy₀)

private lemma isGradientConsistentAt_quadRegValueFun_of_danskinHull_bounded
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hgc : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M)
    (hproj : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀)
    (hdanskin : danskinSubdiffHull Y g x₀ ⊆
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  obtain ⟨hne, hsub⟩ := gradOuterLimit_quadRegValueFun_nonempty_and_subset_of_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hgc hproj hbdd
  rw [isGradientConsistentAt_iff]
  exact ⟨hne, hsub.trans fun ξ hξ ↦
    hdanskin (mem_danskinSubdiffHull_iff.2 (subset_convexHull ℝ _ hξ))⟩

private lemma isGradientConsistentOn_of_at {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hat : ∀ x₀ ∈ O_X, IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) := by
  rw [isGradientConsistentOn_iff]
  exact ⟨hO_X, (continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn
      hY_ne hY_closed hO_X (by rwa [← prodLpSet_apply]) hlb).1,
    isSmoothApproxFamilyOn_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif,
    hat⟩

private lemma isGradientConsistentOn_of_gc_at {O_X : Set E} {O_Y Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hat : ∀ x₀ ∈ O_X, IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) := by
  obtain ⟨_, hg_cont_OY, hsm, _⟩ := isGradientConsistentOn_iff.1 hg_gc
  have hg_cont : ContinuousOn g (prodLpSet O_X Y) :=
    hg_cont_OY.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  exact isGradientConsistentOn_of_at hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hat

/-- Pointwise gradient consistency of `quadRegValueFun Y gμ` at `x₀ ∈ O_X` under explicit local
gradient boundedness and a jointly continuous partial `x`-gradient `gx` on `Ω ×ˢ O_Y`. -/
theorem isGradientConsistentAt_quadRegValueFun_of_hasGradientAt_bounded
    {O_X Ω : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    {gx : E → F → E} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hΩ_open : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω)
    (hlip : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ O_Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ O_Y))
    (hgc : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  have hproj : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀ := fun y₀ hy₀ ↦ by
    have hy₀Y : y₀ ∈ Y := (mem_bilevelArgminSet_iff.1 hy₀).1
    have hnhds : Ω ×ˢ O_Y ∈ 𝓝 (x₀, y₀) := (hΩ_open.prod hO_Y).mem_nhds ⟨hx₀Ω, hYO hy₀Y⟩
    rw [prodLpFstSet_clarkeGradSubdiff_eq_singleton_of_hasGradientAt (hlip y₀ hy₀)
      (Eventually.mono hnhds fun p hp ↦ hgrad p.1 hp.1 p.2 hp.2)
      ((hgx_cont (x₀, y₀) ⟨hx₀Ω, hYO hy₀Y⟩).continuousAt hnhds)]
    have hc : ContinuousOn (fun x' ↦ gx x' y₀) Ω :=
      hgx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x' hx' ↦ ⟨hx', hYO hy₀Y⟩
    have hfderiv : ∀ᶠ x' in 𝓝 x₀,
        HasFDerivAt (fun u ↦ g (WithLp.toLp 2 (u, y₀))) (innerSL ℝ (gx x' y₀)) x' :=
      Eventually.mono (hΩ_open.mem_nhds hx₀Ω) fun x' hx' ↦ by
        convert (hgrad x' hx' y₀ (hYO hy₀Y)).hasFDerivAt using 1
        ext v; simp [InnerProductSpace.toDual_apply_apply]
    intro ξ hξ
    rw [mem_singleton_iff] at hξ
    rw [hξ, mem_partialClarkeGradX_iff,
      HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hfderiv
        ((hc x₀ hx₀Ω).continuousAt (hΩ_open.mem_nhds hx₀Ω))]
    exact mem_singleton _
  have hdanskin := (danskin_noncompact_of_hasGradientAt hY_ne hY_closed (hΩ_open.inter hO_X)
    ⟨hx₀Ω, hx₀⟩ (hg_cont.mono (image_mono (prod_mono inter_subset_right Subset.rfl))) hlb
    (fun x hx y hy ↦ hgrad x hx.1 y (hYO hy))
    (hgx_cont.mono (prod_mono inter_subset_left hYO))).2.2.2.2
  exact isGradientConsistentAt_quadRegValueFun_of_danskinHull_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hgc hbdd hproj hdanskin.symm.subset

/-- Pointwise gradient consistency of `quadRegValueFun Y gμ` at `x₀ ∈ O_X` under
`IsGradientConsistentOn` and a jointly continuous partial `x`-gradient `gx` on `Ω ×ˢ O_Y`. -/
theorem isGradientConsistentAt_quadRegValueFun_of_hasGradientAt
    {O_X Ω : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    {gx : E → F → E} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hΩ_open : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω)
    (hlip : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ O_Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ O_Y)) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  obtain ⟨_, hg_cont_OY, hsm, hgc_all⟩ := isGradientConsistentOn_iff.1 hg_gc
  have hg_cont : ContinuousOn g (prodLpSet O_X Y) :=
    hg_cont_OY.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  exact isGradientConsistentAt_quadRegValueFun_of_hasGradientAt_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hΩ_open hx₀Ω hlip hgrad hgx_cont
    (fun y₀ hy₀ ↦ hgc_all _ (mem_prodLpSet_iff.2 ⟨hx₀, hYO (mem_bilevelArgminSet_iff.1 hy₀).1⟩))
    fun y₀ hy₀ ↦ local_gradient_bound_of_isGradientConsistentOn hYO hg_gc hx₀ hy₀ (hlip y₀ hy₀)

/-- Domain-level gradient consistency of `quadRegValueFun Y gμ` on `O_X` under explicit local
gradient boundedness and a jointly continuous partial `x`-gradient `gx` on `O_X ×ˢ O_Y`. -/
theorem isGradientConsistentOn_quadRegValueFun_of_hasGradientAt_bounded
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    {gx : E → F → E} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlip : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ O_Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ O_Y))
    (hgc : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) :=
  isGradientConsistentOn_of_at hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif
    fun x₀ hx₀ ↦ isGradientConsistentAt_quadRegValueFun_of_hasGradientAt_bounded
      hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hO_X hx₀
      (hlip x₀ hx₀) hgrad hgx_cont (hgc x₀ hx₀) (hbdd x₀ hx₀)

/-- Domain-level gradient consistency of `quadRegValueFun Y gμ` on `O_X` under
`IsGradientConsistentOn` and a jointly continuous partial `x`-gradient `gx` on `O_X ×ˢ O_Y`. -/
theorem isGradientConsistentOn_quadRegValueFun_of_hasGradientAt
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    {gx : E → F → E} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlip : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ O_Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ O_Y)) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) :=
  isGradientConsistentOn_of_gc_at hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb hunif
    fun x₀ hx₀ ↦ isGradientConsistentAt_quadRegValueFun_of_hasGradientAt
      hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb hunif hx₀ hO_X hx₀ (hlip x₀ hx₀) hgrad hgx_cont

/-- Pointwise gradient consistency of `quadRegValueFun Y gμ` at `x₀ ∈ O_X` under explicit local
gradient boundedness, `ρ`-weak concavity of `x ↦ g (x, y)` on `Ω` for `y ∈ O_Y`. -/
theorem isGradientConsistentAt_quadRegValueFun_of_isWeaklyConcaveOn_bounded
    {O_X Ω : Set E} {O_Y Y : Set F} {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hΩ_open : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω)
    (hlip : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hwc : ∀ y ∈ O_Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y))))
    (hgc : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  have hproj : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀ := fun y₀ hy₀ ↦
    prodLpFstSet_clarkeGradSubdiff_subset_partialClarkeGradX_of_isWeaklyConcaveOn hΩ_open hx₀Ω
      (hlip y₀ hy₀)
      (Eventually.mono (hO_Y.mem_nhds (hYO (mem_bilevelArgminSet_iff.1 hy₀).1))
        fun y hy ↦ hwc y hy)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 (hΩ_open.inter hO_X) x₀ ⟨hx₀Ω, hx₀⟩
  have hdanskin := (clarkeGradSubdiff_bilevelValueFun_eq_of_isWeaklyConcaveOn_nhds hY_ne hY_closed
    (ball_mem_nhds x₀ hr_pos) (convex_ball x₀ r)
    (hg_cont.mono (image_mono (prod_mono (fun _ hu ↦ (hr_sub hu).2) Subset.rfl))) hlb fun y hy ↦ by
      rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
      exact (NonsmoothOptimization.isWeaklyConcaveOn_iff.1
        (hwc y (hYO hy))).subset (fun _ hu ↦ (hr_sub hu).1) (convex_ball x₀ r)).2
  exact isGradientConsistentAt_quadRegValueFun_of_danskinHull_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hgc hbdd hproj hdanskin.symm.subset

/-- Pointwise gradient consistency of `quadRegValueFun Y gμ` at `x₀ ∈ O_X` under
`IsGradientConsistentOn` and `ρ`-weak concavity of `x ↦ g (x, y)` on `Ω` for `y ∈ O_Y`. -/
theorem isGradientConsistentAt_quadRegValueFun_of_isWeaklyConcaveOn
    {O_X Ω : Set E} {O_Y Y : Set F} {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hΩ_open : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω)
    (hlip : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hwc : ∀ y ∈ O_Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ Ω
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  obtain ⟨_, hg_cont_OY, hsm, hgc_all⟩ := isGradientConsistentOn_iff.1 hg_gc
  have hg_cont : ContinuousOn g (prodLpSet O_X Y) :=
    hg_cont_OY.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  exact isGradientConsistentAt_quadRegValueFun_of_isWeaklyConcaveOn_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hΩ_open hx₀Ω hlip hwc
    (fun y₀ hy₀ ↦ hgc_all _ (mem_prodLpSet_iff.2 ⟨hx₀, hYO (mem_bilevelArgminSet_iff.1 hy₀).1⟩))
    fun y₀ hy₀ ↦ local_gradient_bound_of_isGradientConsistentOn hYO hg_gc hx₀ hy₀ (hlip y₀ hy₀)

/-- Domain-level gradient consistency of `quadRegValueFun Y gμ` on `O_X` under explicit local
gradient boundedness and `ρ`-weak concavity of `x ↦ g (x, y)` on `O_X` for `y ∈ O_Y`. -/
theorem isGradientConsistentOn_quadRegValueFun_of_isWeaklyConcaveOn_bounded
    {O_X : Set E} {O_Y Y : Set F} {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlip : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hwc : ∀ y ∈ O_Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ O_X
      (fun x ↦ g (WithLp.toLp 2 (x, y))))
    (hgc : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) :=
  isGradientConsistentOn_of_at hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif
    fun x₀ hx₀ ↦ isGradientConsistentAt_quadRegValueFun_of_isWeaklyConcaveOn_bounded
      hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hO_X hx₀
      (hlip x₀ hx₀) hwc (hgc x₀ hx₀) (hbdd x₀ hx₀)

/-- Domain-level gradient consistency of `quadRegValueFun Y gμ` on `O_X` under
`IsGradientConsistentOn` and `ρ`-weak concavity of `x ↦ g (x, y)` on `O_X` for `y ∈ O_Y`. -/
theorem isGradientConsistentOn_quadRegValueFun_of_isWeaklyConcaveOn
    {O_X : Set E} {O_Y Y : Set F} {ρ : ℝ} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlip : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hwc : ∀ y ∈ O_Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ O_X
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) :=
  isGradientConsistentOn_of_gc_at hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb hunif
    fun x₀ hx₀ ↦ isGradientConsistentAt_quadRegValueFun_of_isWeaklyConcaveOn
      hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb hunif hx₀ hO_X hx₀ (hlip x₀ hx₀) hwc

/-- Pointwise gradient consistency of `quadRegValueFun Y gμ` at `x₀ ∈ O_X` under explicit local
gradient boundedness, joint convexity `ConvexOn ℝ Set.univ g`, and partial Clarke subdifferential
factorization at active lower-level minimizers. -/
theorem isGradientConsistentAt_quadRegValueFun_of_convexOn_bounded
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) (hg_conv : ConvexOn ℝ Set.univ g)
    {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y)
    (hgc : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  have hg_cont : ContinuousOn g (prodLpSet O_X Y) :=
    hg_conv.locallyLipschitz.continuous.continuousOn
  have hY_conv : Convex ℝ Y := (hA.convexOn hx₀ zero_lt_one).1
  have hproj : ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀ := fun y₀ hy₀ ξ hξ ↦ by
    obtain ⟨η, hζη⟩ := mem_prodLpFstSet_iff.1 hξ
    exact ((hpart y₀ hy₀ (WithLp.toLp 2 (ξ, η))).1 hζη).1
  have hdanskin := clarkeGradSubdiff_bilevelValueFun_eq_danskinSubdiffHull_of_convexOn
    hY_ne hY_closed hY_conv hg_conv hlb hpart
  exact isGradientConsistentAt_quadRegValueFun_of_danskinHull_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif hx₀ hgc hbdd hproj hdanskin.symm.subset

/-- Pointwise gradient consistency of `quadRegValueFun Y gμ` at `x₀ ∈ O_X` under
`IsGradientConsistentOn`, joint convexity `ConvexOn ℝ Set.univ g`, and partial Clarke
subdifferential factorization at active lower-level minimizers. -/
theorem isGradientConsistentAt_quadRegValueFun_of_convexOn
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) (hg_conv : ConvexOn ℝ Set.univ g)
    {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hpart : ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    IsGradientConsistentAt (bilevelValueFun Y g) (quadRegValueFun Y gμ) x₀ := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  have hlip_all : ∀ p : WithLp 2 (E × F), VariationalAnalysis.IsLocallyLipschitzAt g p :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg_conv.locallyLipschitz
  obtain ⟨_, _, hsm, hgc_all⟩ := isGradientConsistentOn_iff.1 hg_gc
  exact isGradientConsistentAt_quadRegValueFun_of_convexOn_bounded
    hY_ne hY_closed hO_X hO_Y hYO hsm hA hlb hunif hg_conv hx₀ hpart
    (fun y₀ hy₀ ↦ hgc_all _ (mem_prodLpSet_iff.2 ⟨hx₀, hYO (mem_bilevelArgminSet_iff.1 hy₀).1⟩))
    fun y₀ hy₀ ↦ local_gradient_bound_of_isGradientConsistentOn hYO hg_gc hx₀ hy₀
      (hlip_all (WithLp.toLp 2 (x₀, y₀)))

/-- Domain-level gradient consistency of `quadRegValueFun Y gμ` on `O_X` under explicit local
gradient boundedness, joint convexity `ConvexOn ℝ Set.univ g`, and partial Clarke subdifferential
factorization on `O_X`. -/
theorem isGradientConsistentOn_quadRegValueFun_of_convexOn_bounded
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) (hg_conv : ConvexOn ℝ Set.univ g)
    (hpart : ∀ x₀ ∈ O_X, ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y)
    (hgc : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      IsGradientConsistentAt g gμ (WithLp.toLp 2 (x₀, y₀)))
    (hbdd : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀, ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
        ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  have hg_cont : ContinuousOn g (prodLpSet O_X Y) :=
    hg_conv.locallyLipschitz.continuous.continuousOn
  exact isGradientConsistentOn_of_at hY_ne hY_closed hO_X hO_Y hYO hsm hg_cont hA hlb hunif
    fun x₀ hx₀ ↦ isGradientConsistentAt_quadRegValueFun_of_convexOn_bounded
      hY_ne hY_closed hO_X hO_Y hYO hsm hA hlb hunif hg_conv hx₀
      (hpart x₀ hx₀) (hgc x₀ hx₀) (hbdd x₀ hx₀)

/-- Domain-level gradient consistency of `quadRegValueFun Y gμ` on `O_X` under
`IsGradientConsistentOn`, joint convexity `ConvexOn ℝ Set.univ g`, and partial Clarke
subdifferential factorization on `O_X`. -/
theorem isGradientConsistentOn_quadRegValueFun_of_convexOn
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hYO : Y ⊆ O_Y) (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hlb : IsLevelBoundedOn Y g)
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) (hg_conv : ConvexOn ℝ Set.univ g)
    (hpart : ∀ x₀ ∈ O_X, ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) :=
  isGradientConsistentOn_of_gc_at hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb hunif
    fun x₀ hx₀ ↦ isGradientConsistentAt_quadRegValueFun_of_convexOn
      hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb hunif hg_conv hx₀ (hpart x₀ hx₀)

end QuadRegGradientConsistency

section QuadRegWitness

private lemma hasStrictFDerivAt_of_contDiff_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) (z₀ : H) :
    HasStrictFDerivAt φ (innerSL ℝ (gradient φ z₀)) z₀ := by
  have hgrad : ∀ z : H, HasGradientAt φ (gradient φ z) z :=
    fun z ↦ (hφ.differentiable one_ne_zero z).hasGradientAt
  have hgrad_cont : Continuous (gradient φ) :=
    continuousOn_univ.1 (continuousOn_gradient_of_contDiffOn isOpen_univ hφ.contDiffOn)
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall fun z ↦ (hgrad z).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp))
    ((innerSL ℝ).continuous.continuousAt.comp hgrad_cont.continuousAt)

private lemma isGradientConsistentOn_const_of_contDiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsGradientConsistentOn Set.univ φ (fun _ ↦ φ) := by
  have hgrad_cont : Continuous (gradient φ) :=
    continuousOn_univ.1 (continuousOn_gradient_of_contDiffOn isOpen_univ hφ.contDiffOn)
  refine ⟨isOpen_univ, hφ.continuous.continuousOn,
    ⟨fun _ _ ↦ hφ.contDiffOn, fun z₀ _ ↦ (hφ.continuous.continuousAt.tendsto).comp tendsto_fst⟩,
    fun z₀ _ ↦ ?_⟩
  refine ⟨⟨gradient φ z₀, mem_gradOuterLimit_iff.2
    ⟨fun _ ↦ z₀, fun k ↦ 1 / ((k : ℝ) + 1), tendsto_const_nhds,
      fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩⟩, ?_⟩
  intro ξ hξ
  obtain ⟨z, _, hz_lim, _, _, hgrad_lim⟩ := mem_gradOuterLimit_iff.1 hξ
  have heq : ξ = gradient φ z₀ :=
    tendsto_nhds_unique hgrad_lim (hgrad_cont.continuousAt.tendsto.comp hz_lim)
  rw [heq, (hasStrictFDerivAt_of_contDiff_one hφ z₀).clarkeGradSubdiff_eq_singleton]
  exact mem_singleton _

/-- Unconditional joint non-degenerate witness for Section 3 (`QuadraticRegularizationSmooth` and
`QuadraticRegularizationConsistency`): for `O_X = O_Y = X = Set.univ`, `Y = Set.Ici (0 : ℝ)`,
`g (x, y) = (x - y) ^ 2`, and `gμ _ z = g z`, every hypothesis and conclusion of
`contDiffOn_quadRegValueFun`, `satisfiesSmoothedENNAMCQAt_quadRegValueFun`,
`isSmoothApproxFamilyOn_quadRegValueFun`, `gradOuterLimit_quadRegValueFun_nonempty_and_subset`,
`isGradientConsistentOn_quadRegValueFun_of_hasGradientAt`, and
`isGradientConsistentOn_quadRegValueFun_of_convexOn` holds simultaneously, and `bilevelValueFun Y g`
is non-constant (`bilevelValueFun Y g (-1) = 1 ≠ 0 = bilevelValueFun Y g 1`). -/
theorem witness_quadReg_gradConsistent :
    let O_X : Set ℝ := Set.univ
    let O_Y : Set ℝ := Set.univ
    let X : Set ℝ := Set.univ
    let Y : Set ℝ := Set.Ici 0
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    let gx : ℝ → ℝ → ℝ := fun x y ↦ 2 * (x - y)
    Y.Nonempty ∧ IsClosed Y ∧ IsOpen O_X ∧ IsOpen O_Y ∧ X ⊆ O_X ∧ Y ⊆ O_Y ∧
      IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ ∧
      SatisfiesQuadRegAssumption O_X Y gμ ∧
      IsLevelBoundedOn Y g ∧
      IsUniformSmoothApproxOn O_X Y g gμ ∧
      ConvexOn ℝ Set.univ g ∧
      (∀ x ∈ O_X, ∀ y ∈ O_Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ gx p.1 p.2) (O_X ×ˢ O_Y) ∧
      (∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
        VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀))) ∧
      (∀ x₀ ∈ O_X, ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (ℝ × ℝ),
        ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
          ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) ∧
      (∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
        prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
          partialClarkeGradX g x₀ y₀) ∧
      bilevelValueFun Y g (-1) = 1 ∧
      bilevelValueFun Y g 1 = 0 ∧
      bilevelValueFun Y g (-1) ≠ bilevelValueFun Y g 1 ∧
      (∀ μ > 0, ContDiffOn ℝ 1 (quadRegValueFun Y gμ μ) O_X) ∧
      (∀ ε > 0, ∀ μ > 0, ∀ z₀ ∈ prodLpSet X Y,
        SatisfiesSmoothedENNAMCQAt X Y gμ (quadRegValueFun Y gμ) ε μ z₀) ∧
      IsSmoothApproxFamilyOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) ∧
      (∀ x₀ ∈ O_X, (gradOuterLimit (quadRegValueFun Y gμ) x₀).Nonempty ∧
        gradOuterLimit (quadRegValueFun Y gμ) x₀ ⊆
          ⋃ y₀ ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y₀) ∧
      IsGradientConsistentOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) := by
  dsimp only
  let O_X : Set ℝ := Set.univ
  let O_Y : Set ℝ := Set.univ
  let X : Set ℝ := Set.univ
  let Y : Set ℝ := Set.Ici (0 : ℝ)
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  let gx : ℝ → ℝ → ℝ := fun x y ↦ 2 * (x - y)
  have hY_ne : Y.Nonempty := ⟨0, le_rfl⟩
  have hY_closed : IsClosed Y := isClosed_Ici
  have hO_X : IsOpen O_X := isOpen_univ
  have hO_Y : IsOpen O_Y := isOpen_univ
  have hXO : X ⊆ O_X := subset_univ _
  have hYO : Y ⊆ O_Y := subset_univ _
  have hprod_univ : prodLpSet O_X O_Y = Set.univ := by
    ext z; simp [O_X, O_Y, mem_prodLpSet_iff]
  have hgrad_joint : ∀ z : WithLp 2 (ℝ × ℝ),
      HasGradientAt g (WithLp.toLp 2 (2 * (z.fst - z.snd), -(2 * (z.fst - z.snd)))) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    let fstL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
    let sndL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
    have hdiff : HasFDerivAt g ((2 * (z.fst - z.snd)) • (fstL - sndL)) z := by
      have hsq := ((hasDerivAt_id (z.fst - z.snd)).pow 2).comp_hasFDerivAt z
        (fstL - sndL).hasFDerivAt
      refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
      · simp [g, fstL, sndL]
      · ext w; simp
    refine hdiff.congr_fderiv ?_
    ext w
    simp [fstL, sndL, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    ring
  have hg_c1 : ContDiff ℝ 1 g := by
    have hgrad_cont : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦
        WithLp.toLp 2 (2 * (z.fst - z.snd), -(2 * (z.fst - z.snd)))) :=
      continuous_toLp_prod.comp
        ((continuous_const.mul (continuous_prodLp_fst.sub continuous_prodLp_snd)).prodMk
          ((continuous_const.mul (continuous_prodLp_fst.sub continuous_prodLp_snd)).neg))
    exact contDiffOn_univ.1
      (contDiffOn_one_of_hasGradientAt isOpen_univ (fun z _ ↦ hgrad_joint z)
        hgrad_cont.continuousOn).1
  have hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ := by
    rw [hprod_univ]
    exact isGradientConsistentOn_const_of_contDiff hg_c1
  have hg_conv : ConvexOn ℝ Set.univ g :=
    ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ by
      change (a * p₁.fst + b * p₂.fst - (a * p₁.snd + b * p₂.snd)) ^ 2 ≤
        a * (p₁.fst - p₁.snd) ^ 2 + b * (p₂.fst - p₂.snd) ^ 2
      have h1 := hab ▸ one_mul (a * (p₁.fst - p₁.snd) ^ 2 + b * (p₂.fst - p₂.snd) ^ 2)
      nlinarith only [h1, mul_nonneg ha hb, sq_nonneg ((p₁.fst - p₁.snd) - (p₂.fst - p₂.snd))]⟩
  have hA : SatisfiesQuadRegAssumption O_X Y gμ := by
    refine ⟨fun _ _ _ _ _ ↦ ⟨0, fun x _ y _ ↦ sq_nonneg _⟩, fun x _ _ _ ↦ ?_⟩
    refine ⟨convex_Ici 0, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have h := hg_conv.2 (mem_univ (WithLp.toLp 2 (x, y₁)))
      (mem_univ (WithLp.toLp 2 (x, y₂))) ha hb hab
    rwa [show a • WithLp.toLp 2 (x, y₁) + b • WithLp.toLp 2 (x, y₂) =
      WithLp.toLp 2 (x, a • y₁ + b • y₂) from WithLp.ofLp_injective 2
        (Prod.ext (by change a * x + b * x = x; rw [← add_mul, hab, one_mul]) rfl)] at h
  have hlb : IsLevelBoundedOn Y g := isLevelBoundedOn_iff_exists_norm_le.2 fun x' c ↦ by
    refine ⟨Metric.ball x' 1, Metric.ball_mem_nhds x' zero_lt_one,
      |x'| + 1 + Real.sqrt (max c 0), fun x hx y _ hgy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hsq_le : (x - y) ^ 2 ≤ max c 0 := (hgy : (x - y) ^ 2 ≤ c).trans (le_max_left c 0)
    have hxy_abs : |x - y| ≤ Real.sqrt (max c 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
    have hx_abs : |x| ≤ |x'| + 1 := by
      have := abs_sub_abs_le_abs_sub x x'; linarith only [hx, this]
    rw [Real.norm_eq_abs]
    calc |y| = |x - (x - y)| := by ring_nf
      _ ≤ |x| + |x - y| := abs_sub _ _
      _ ≤ |x'| + 1 + Real.sqrt (max c 0) := add_le_add hx_abs hxy_abs
  have hunif : IsUniformSmoothApproxOn O_X Y g gμ := fun _ _ _ ε hε ↦
    ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simp [gμ, hε]⟩
  have hgrad : ∀ x ∈ O_X, ∀ y ∈ O_Y,
      HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x := fun x _ y _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasDerivAt_id x).sub_const y).mul ((hasDerivAt_id x).sub_const y)
    convert h1.hasFDerivAt using 1
    · ext x'; simp [g, sq]
    · ext; simp [gx, InnerProductSpace.toDual_apply_apply]; ring
  have hgx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ gx p.1 p.2) (O_X ×ˢ O_Y) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd)).continuousOn
  have hgrad_y : ∀ x y : ℝ,
      HasGradientAt (fun y' ↦ g (WithLp.toLp 2 (x, y'))) (-(2 * (x - y))) y := fun x y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasDerivAt_const y x).sub (hasDerivAt_id y)).pow 2
    refine h1.hasFDerivAt.congr_fderiv ?_
    ext; simp [InnerProductSpace.toDual_apply_apply]
  have hlip : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)) := fun x₀ _ y₀ _ ↦
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      hg_conv.locallyLipschitz _
  have hclarke_joint : ∀ x₀ y : ℝ,
      VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) =
        {WithLp.toLp 2 (2 * (x₀ - y), -(2 * (x₀ - y)))} := fun x₀ y ↦ by
    have hstrict := hasStrictFDerivAt_of_contDiff_one hg_c1 (WithLp.toLp 2 (x₀, y))
    rw [hstrict.clarkeGradSubdiff_eq_singleton, (hgrad_joint (WithLp.toLp 2 (x₀, y))).gradient]
    rfl
  have hclarke_x : ∀ x₀ y : ℝ, partialClarkeGradX g x₀ y = {2 * (x₀ - y)} := fun x₀ y ↦ by
    have hstrict : HasStrictFDerivAt (fun x' ↦ g (WithLp.toLp 2 (x', y)))
        (innerSL ℝ (2 * (x₀ - y))) x₀ :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (Filter.Eventually.of_forall fun x' ↦
          (hgrad x' trivial y trivial).hasFDerivAt.congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp [gx]))
        ((innerSL ℝ).continuous.continuousAt.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt))
    ext ξ
    rw [mem_partialClarkeGradX_iff, hstrict.clarkeGradSubdiff_eq_singleton]
  have hclarke_y : ∀ x₀ y : ℝ, partialClarkeGradY g x₀ y = {-(2 * (x₀ - y))} := fun x₀ y ↦ by
    have hstrict : HasStrictFDerivAt (fun y' ↦ g (WithLp.toLp 2 (x₀, y')))
        (innerSL ℝ (-(2 * (x₀ - y)))) y :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (Filter.Eventually.of_forall fun y' ↦
          (hgrad_y x₀ y').hasFDerivAt.congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp))
        ((innerSL ℝ).continuous.continuousAt.comp
          (((continuous_const.mul (continuous_const.sub continuous_id)).neg).continuousAt))
    ext η
    rw [mem_partialClarkeGradY_iff, hstrict.clarkeGradSubdiff_eq_singleton]
  have hpart : ∀ x₀ ∈ O_X, ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (ℝ × ℝ),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y := by
    intro x₀ _ y _ ζ
    rw [hclarke_joint, hclarke_x, hclarke_y, mem_singleton_iff, mem_singleton_iff,
      mem_singleton_iff]
    exact ⟨fun h ↦ ⟨congrArg WithLp.fst h, congrArg WithLp.snd h⟩,
      fun ⟨h1, h2⟩ ↦ WithLp.ofLp_injective 2 (Prod.ext h1 h2)⟩
  have hproj : ∀ x₀ ∈ O_X, ∀ y₀ ∈ bilevelArgminSet Y g x₀,
      prodLpFstSet (VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) ⊆
        partialClarkeGradX g x₀ y₀ := fun x₀ _ y₀ _ ξ hξ ↦ by
    obtain ⟨η, hζη⟩ := mem_prodLpFstSet_iff.1 hξ
    rw [hclarke_joint, mem_singleton_iff] at hζη
    rw [hclarke_x, mem_singleton_iff]
    exact congrArg WithLp.fst hζη
  have hv_neg1 : bilevelValueFun Y g (-1) = 1 := by
    have h0 : (0 : ℝ) ∈ bilevelArgminSet Y g (-1) := by
      refine mem_bilevelArgminSet_iff.2 ⟨le_rfl, fun y hy ↦ ?_⟩
      change (-1 - (0 : ℝ)) ^ 2 ≤ (-1 - y) ^ 2
      have hy0 : 0 ≤ y := hy
      nlinarith
    simpa [g] using bilevelValueFun_eq_of_mem_bilevelArgminSet h0
  have hv_pos1 : bilevelValueFun Y g 1 = 0 := by
    have h1 : (1 : ℝ) ∈ bilevelArgminSet Y g 1 := by
      refine mem_bilevelArgminSet_iff.2 ⟨zero_le_one, fun y _ ↦ ?_⟩
      change (1 - (1 : ℝ)) ^ 2 ≤ (1 - y) ^ 2
      nlinarith [sq_nonneg (1 - y)]
    simpa [g] using bilevelValueFun_eq_of_mem_bilevelArgminSet h1
  have hcontDiff : ∀ μ > 0, ContDiffOn ℝ 1 (quadRegValueFun Y gμ μ) O_X := fun μ hμ ↦
    contDiffOn_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO
      (hg_gc.2.2.1.contDiffOn hμ) hA hμ
  have henn : ∀ ε > 0, ∀ μ > 0, ∀ z₀ ∈ prodLpSet X Y,
      SatisfiesSmoothedENNAMCQAt X Y gμ (quadRegValueFun Y gμ) ε μ z₀ :=
    fun ε hε μ hμ z₀ hz₀ ↦ satisfiesSmoothedENNAMCQAt_quadRegValueFun hY_closed hXO hYO hO_X hO_Y
      (hg_gc.2.2.1.contDiffOn hμ) hA hε hμ hz₀
  have hsm_val : IsSmoothApproxFamilyOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) :=
    isSmoothApproxFamilyOn_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO hg_gc.2.2.1
      (hg_gc.2.1.mono fun z hz ↦ mem_prodLpSet_iff.2
        ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩) hA hlb hunif
  have houter : ∀ x₀ ∈ O_X, (gradOuterLimit (quadRegValueFun Y gμ) x₀).Nonempty ∧
      gradOuterLimit (quadRegValueFun Y gμ) x₀ ⊆
        ⋃ y₀ ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y₀ := fun x₀ hx₀ ↦
    gradOuterLimit_quadRegValueFun_nonempty_and_subset hY_ne hY_closed hO_X hO_Y hYO hg_gc hA hlb
      hunif hx₀ (hlip x₀ hx₀) (hproj x₀ hx₀)
  have hgc_conv := isGradientConsistentOn_quadRegValueFun_of_convexOn hY_ne hY_closed hO_X hO_Y
    hYO hg_gc hA hlb hunif hg_conv hpart
  exact ⟨hY_ne, hY_closed, hO_X, hO_Y, hXO, hYO, hg_gc, hA, hlb, hunif, hg_conv, hgrad, hgx_cont,
    hlip, hpart, hproj, hv_neg1, hv_pos1, by rw [hv_neg1, hv_pos1]; norm_num, hcontDiff, henn,
    hsm_val, houter, hgc_conv⟩

end QuadRegWitness

end Papers.arxiv_2401_17852

