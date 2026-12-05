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

public import Papers.arxiv_2401_17852.LevelBoundedness
public import Papers.arxiv_2401_17852.SubdifferentialUSC

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Danskin Subdifferential Hull, Compact Smooth Danskin's Theorem, and Clarke-Regularity Sign Note

Shared Danskin subdifferential hull (`danskinSubdiffHull`), classic compact Danskin's theorem, and
counterexample demonstrating that `-v` (not `v`) is Clarke regular
(`danskin_min_not_isClarkeRegularAt_counterexample`).
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2401_17852

/-! ### Public Calculus and Congruence Helpers -/

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-- Lower bound on `Filter.limsup u l` from an eventual lower bound along a nontrivial filter
`l`. -/
theorem ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma tendsto_of_dist_lt_inv {α : Type*} [PseudoMetricSpace α] {z : ℕ → α} {z₀ : α}
    {δ₀ : ℝ} (hdist : ∀ n : ℕ, dist (z n) z₀ < min δ₀ ((n + 1 : ℝ)⁻¹)) :
    Tendsto z atTop (𝓝 z₀) := Metric.tendsto_atTop.2 fun r hr ↦ by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, fun n hn ↦ (hdist n).trans_le ((min_le_right _ _).trans ?_)⟩
  have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  exact (inv_anti₀ (by positivity) hle).trans (by simpa [one_div] using hN.le)

/-- The one-dimensional slice limsup along direction `d` is bounded above by
`VariationalAnalysis.clarkeDirDeriv φ x₀ d`. -/
theorem slice_limsup_le_clarkeDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x₀ d : E) :
    Filter.limsup (fun t : ℝ ↦ (((φ (x₀ + t • d) - φ x₀) / t : ℝ) : EReal)) (𝓝[>] 0) ≤
      VariationalAnalysis.clarkeDirDeriv φ x₀ d := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦
    ((tendsto_const_nhds (x := x₀)).prodMk (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually ha

private lemma clarkeDirDeriv_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x₀ : E} (h : f₁ =ᶠ[𝓝 x₀] f₂) (d : E) :
    VariationalAnalysis.clarkeDirDeriv f₁ x₀ d = VariationalAnalysis.clarkeDirDeriv f₂ x₀ d := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
  have h1 : Tendsto (fun p : E × ℝ ↦ p.1) (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 x₀) := tendsto_fst
  have h2 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • d) (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 x₀) := by
    have ht : Tendsto (fun p : E × ℝ ↦ p.2) (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd
    simpa using h1.add (ht.smul_const d)
  refine Filter.limsup_congr ?_
  filter_upwards [h1.eventually h, h2.eventually h] with p hp1 hp2; rw [hp1, hp2]

/-- Local congruence of `VariationalAnalysis.clarkeGradSubdiff` under `f₁ =ᶠ[𝓝 x₀] f₂`. -/
theorem clarkeGradSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H → ℝ} {x₀ : H} (h : f₁ =ᶠ[𝓝 x₀] f₂) :
    VariationalAnalysis.clarkeGradSubdiff f₁ x₀ = VariationalAnalysis.clarkeGradSubdiff f₂ x₀ := by
  ext g; simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le,
    clarkeDirDeriv_congr_nhds h]

/-- Along `t → 0⁺`, the ray `x₀ + t • d` converges to `x₀`. -/
theorem tendsto_line_nhdsGT {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ d : E) : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] 0) (𝓝 x₀) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x₀)).add (ht.smul_const d)

/-- Local congruence of `VariationalAnalysis.HasRightDirDerivAt` under `f₁ =ᶠ[𝓝 x₀] f₂`. -/
theorem hasRightDirDerivAt_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x₀ d : E} {L : ℝ} (h : f₁ =ᶠ[𝓝 x₀] f₂) :
    VariationalAnalysis.HasRightDirDerivAt f₁ x₀ d L ↔
      VariationalAnalysis.HasRightDirDerivAt f₂ x₀ d L := by
  rw [VariationalAnalysis.hasRightDirDerivAt_iff, VariationalAnalysis.hasRightDirDerivAt_iff]
  refine tendsto_congr' ?_
  filter_upwards [(tendsto_line_nhdsGT x₀ d).eventually h] with t ht; rw [ht, h.eq_of_nhds]

/-- Local congruence of `VariationalAnalysis.IsLocallyLipschitzAt` under `f₁ =ᶠ[𝓝 x₀] f₂`. -/
theorem isLocallyLipschitzAt_congr_nhds {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ : E → ℝ} {x₀ : E} (h : f₁ =ᶠ[𝓝 x₀] f₂)
    (hf₁ : VariationalAnalysis.IsLocallyLipschitzAt f₁ x₀) :
    VariationalAnalysis.IsLocallyLipschitzAt f₂ x₀ := by
  rw [VariationalAnalysis.isLocallyLipschitzAt_iff] at hf₁ ⊢; obtain ⟨K, hK⟩ := hf₁
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff] at hK; obtain ⟨hK_nn, U, hU, hlip⟩ := hK
  exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2 ⟨hK_nn, U ∩ {z | f₁ z = f₂ z},
    Filter.inter_mem hU h, fun y hy z hz ↦ by rw [← hy.2, ← hz.2]; exact hlip y hy.1 z hz.1⟩⟩

/-- Local congruence of `IsClarkeRegularAt` under `f₁ =ᶠ[𝓝 x₀] f₂`. -/
theorem isClarkeRegularAt_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x₀ : E} (h : f₁ =ᶠ[𝓝 x₀] f₂) :
    IsClarkeRegularAt f₁ x₀ ↔ IsClarkeRegularAt f₂ x₀ := by
  rw [isClarkeRegularAt_iff, isClarkeRegularAt_iff]
  refine and_congr ⟨isLocallyLipschitzAt_congr_nhds h, isLocallyLipschitzAt_congr_nhds h.symm⟩ ?_
  rw [VariationalAnalysis.isClarkeRegularAt_iff, VariationalAnalysis.isClarkeRegularAt_iff]
  refine ⟨fun hreg d ↦ ?_, fun hreg d ↦ ?_⟩
  · rw [← clarkeDirDeriv_congr_nhds h d]
    refine (hreg d).congr' ?_
    filter_upwards [(tendsto_line_nhdsGT x₀ d).eventually h] with t ht
    rw [ht, h.eq_of_nhds]
  · rw [clarkeDirDeriv_congr_nhds h d]
    refine (hreg d).congr' ?_
    filter_upwards [(tendsto_line_nhdsGT x₀ d).eventually h] with t ht
    rw [ht, h.eq_of_nhds]

/-- Strict Fréchet derivative of the quadratic function `x ↦ (ρ / 2) * ‖x‖ ^ 2` at `x₀`. -/
theorem hasStrictFDerivAt_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : ℝ) (x₀ : H) :
    HasStrictFDerivAt (fun x : H ↦ (ρ / 2) * ‖x‖ ^ 2) (innerSL ℝ (ρ • x₀)) x₀ :=
  ((hasStrictFDerivAt_norm_sq x₀).const_mul (ρ / 2)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [innerSL_apply_apply]; ring)

/-- Continuity of the `y`-slice `y ↦ g (WithLp.toLp 2 (x, y))` on `Y` for fixed `x ∈ Ω`. -/
theorem continuousOn_slice_y {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} (hg : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {x : E} (hx : x ∈ Ω) : ContinuousOn (fun y ↦ g (WithLp.toLp 2 (x, y))) Y :=
  hg.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun y hy ↦ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Joint sequential continuity along `(x k, y k) → (x₀, y₀)` inside `Ω ×ˢ Y`. -/
theorem tendsto_uncurry_within {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} (hg : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {x : ℕ → E} {y : ℕ → F} {x₀ : E} {y₀ : F} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Y) (hx_Ω : ∀ k, x k ∈ Ω)
    (hy_Y : ∀ k, y k ∈ Y) (hx_lim : Tendsto x atTop (𝓝 x₀)) (hy_lim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ g (WithLp.toLp 2 (x k, y k))) atTop (𝓝 (g (WithLp.toLp 2 (x₀, y₀)))) :=
  ((hg.comp continuous_toLp_prod.continuousOn (mapsTo_image _ _))
    (x₀, y₀) ⟨hx₀, hy₀⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx_lim.prodMk_nhds hy_lim,
      Eventually.of_forall fun k ↦ ⟨hx_Ω k, hy_Y k⟩⟩)

private lemma hasStrictFDerivAt_slice_of_hasGradientAt {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} {gx : E → F → E} (y : F)
    (hgrad : ∀ x ∈ Ω, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hcont : ContinuousOn (fun x' ↦ gx x' y) Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    HasStrictFDerivAt (fun u ↦ g (WithLp.toLp 2 (u, y))) (innerSL ℝ (gx x₀ y)) x₀ :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.mono (hΩ.mem_nhds hx₀) fun x' hx' ↦ (hgrad x' hx').hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]))
    ((innerSL ℝ).continuous.continuousAt.comp
      (ContinuousWithinAt.continuousAt (hcont x₀ hx₀) (hΩ.mem_nhds hx₀)))

/-! ### 1. Shared Danskin Subdifferential Hull and Compact Argmin Properties -/

section DanskinHullBasic
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex hull of active partial Clarke generalized gradients
`convexHull ℝ (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y)`. -/
def danskinSubdiffHull (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (x₀ : E) : Set E :=
  convexHull ℝ (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y)

/-- Membership characterization for `danskinSubdiffHull Y g x₀`. -/
theorem mem_danskinSubdiffHull_iff {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {x₀ ξ : E} :
    ξ ∈ danskinSubdiffHull Y g x₀ ↔
      ξ ∈ convexHull ℝ (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y) :=
  Iff.rfl

/-- Congruence of `danskinSubdiffHull` under equal active argmin sets and pointwise-equal partial
Clarke subdifferentials on the active argmin set. -/
theorem danskinSubdiffHull_congr {Y₁ Y₂ : Set F} {g₁ g₂ : WithLp 2 (E × F) → ℝ} {x₀ : E}
    (harg : bilevelArgminSet Y₁ g₁ x₀ = bilevelArgminSet Y₂ g₂ x₀)
    (hgrad : ∀ y ∈ bilevelArgminSet Y₁ g₁ x₀,
      partialClarkeGradX g₁ x₀ y = partialClarkeGradX g₂ x₀ y) :
    danskinSubdiffHull Y₁ g₁ x₀ = danskinSubdiffHull Y₂ g₂ x₀ := by
  have hbi : (⋃ y ∈ bilevelArgminSet Y₁ g₁ x₀, partialClarkeGradX g₁ x₀ y) =
      ⋃ y ∈ bilevelArgminSet Y₂ g₂ x₀, partialClarkeGradX g₂ x₀ y := by
    ext ζ
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨y, hy, hζ⟩ ↦ ⟨y, harg ▸ hy, hgrad y hy ▸ hζ⟩,
      fun ⟨y, hy, hζ⟩ ↦ ⟨y, harg.symm ▸ hy, (hgrad y (harg.symm ▸ hy)).symm ▸ hζ⟩⟩
  exact Set.ext fun ξ ↦ by simp only [mem_danskinSubdiffHull_iff, hbi]

/-- Equality of `danskinSubdiffHull Y₁ g x₀` and `danskinSubdiffHull Y₂ g x₀` when
`bilevelArgminSet Y₁ g x₀ = bilevelArgminSet Y₂ g x₀`. -/
theorem danskinSubdiffHull_eq_of_bilevelArgminSet_eq {Y₁ Y₂ : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E}
    (harg : bilevelArgminSet Y₁ g x₀ = bilevelArgminSet Y₂ g x₀) :
    danskinSubdiffHull Y₁ g x₀ = danskinSubdiffHull Y₂ g x₀ :=
  danskinSubdiffHull_congr harg fun _ _ ↦ rfl

/-- Simplification of `danskinSubdiffHull Y g x₀` when every active partial Clarke subdifferential
`partialClarkeGradX g x₀ y` is a singleton `{f y}`. -/
theorem danskinSubdiffHull_eq_convexHull_image_of_eq_singleton {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E} {f : F → E}
    (hsingle : ∀ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y = {f y}) :
    danskinSubdiffHull Y g x₀ = convexHull ℝ (f '' bilevelArgminSet Y g x₀) := by
  have hbi : (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y) =
      f '' bilevelArgminSet Y g x₀ := by
    ext ξ
    simp only [mem_iUnion, mem_image, exists_prop]
    exact ⟨fun ⟨y, hy, hξ⟩ ↦ ⟨y, hy, (mem_singleton_iff.1 (hsingle y hy ▸ hξ)).symm⟩,
      fun ⟨y, hy, hξ⟩ ↦ ⟨y, hy, hsingle y hy ▸ mem_singleton_iff.2 hξ.symm⟩⟩
  exact Set.ext fun ξ ↦ by rw [mem_danskinSubdiffHull_iff, hbi]

/-- If `bilevelArgminSet Y g x₀` is nonempty and `partialClarkeGradX g x₀ y = C` for every
`y ∈ bilevelArgminSet Y g x₀` with `C` convex, then `danskinSubdiffHull Y g x₀ = C`. -/
theorem danskinSubdiffHull_eq_of_forall_eq {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {x₀ : E}
    {C : Set E} (hne : (bilevelArgminSet Y g x₀).Nonempty) (hC : Convex ℝ C)
    (heq : ∀ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y = C) :
    danskinSubdiffHull Y g x₀ = C := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hbi : (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y) = C := by
    ext ξ
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨y, hy, hξ⟩ ↦ heq y hy ▸ hξ, fun hξ ↦ ⟨y₀, hy₀, heq y₀ hy₀ ▸ hξ⟩⟩
  exact Set.ext fun ξ ↦ by rw [mem_danskinSubdiffHull_iff, hbi, hC.convexHull_eq]

/-- Translation invariance of `danskinSubdiffHull` under shifting every active partial Clarke
subdifferential by `-c : E`. -/
theorem danskinSubdiffHull_add_singleton_of_forall_eq {Y₁ Y₂ : Set F}
    {g₁ g₂ : WithLp 2 (E × F) → ℝ} {x₀ c : E}
    (harg : bilevelArgminSet Y₁ g₁ x₀ = bilevelArgminSet Y₂ g₂ x₀)
    (hgrad : ∀ y ∈ bilevelArgminSet Y₁ g₁ x₀,
      partialClarkeGradX g₁ x₀ y = partialClarkeGradX g₂ x₀ y + {-c}) :
    danskinSubdiffHull Y₁ g₁ x₀ + {c} = danskinSubdiffHull Y₂ g₂ x₀ := by
  set U := ⋃ y ∈ bilevelArgminSet Y₂ g₂ x₀, partialClarkeGradX g₂ x₀ y
  have hbi : (⋃ y ∈ bilevelArgminSet Y₁ g₁ x₀, partialClarkeGradX g₁ x₀ y) = U + {-c} := by
    ext z
    simp only [mem_iUnion, exists_prop, Set.mem_add, Set.mem_singleton_iff, U]
    refine ⟨fun ⟨y, hy, hz⟩ ↦ ?_, fun ⟨u, ⟨y, hy, hu⟩, v, hv, heq⟩ ↦ ?_⟩
    · have hz' : z ∈ partialClarkeGradX g₂ x₀ y + {-c} := hgrad y hy ▸ hz
      obtain ⟨u, hu, v, hv, rfl⟩ := hz'
      exact ⟨u, ⟨y, harg ▸ hy, hu⟩, v, hv, rfl⟩
    · refine ⟨y, harg.symm ▸ hy, ?_⟩
      rw [hgrad y (harg.symm ▸ hy)]
      exact ⟨u, hu, v, hv, heq⟩
  have hsub : ∀ z, z ∈ danskinSubdiffHull Y₁ g₁ x₀ ↔ z ∈ convexHull ℝ (U + {-c}) := fun z ↦ by
    rw [mem_danskinSubdiffHull_iff, hbi]
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨w, hw, y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    have hw' : w ∈ convexHull ℝ (U + {-c}) := (hsub w).1 hw
    have hmin : convexHull ℝ (U + {-c}) ⊆ convexHull ℝ U + {-c} :=
      convexHull_min (add_subset_add_right (subset_convexHull ℝ U))
        ((convex_convexHull ℝ U).add (convex_singleton (-c)))
    obtain ⟨u, hu, v, hv, heq⟩ := hmin hw'
    rw [Set.mem_singleton_iff.1 hv] at heq
    rw [← heq]; simpa [mem_danskinSubdiffHull_iff] using hu
  · intro z hz
    have hz' : z ∈ convexHull ℝ U := mem_danskinSubdiffHull_iff.1 hz
    have hmin : convexHull ℝ U ⊆ convexHull ℝ (U + {-c}) + {c} :=
      convexHull_min (fun u hu ↦ ⟨u + -c, subset_convexHull ℝ _ ⟨u, hu, -c, rfl, rfl⟩, c,
        rfl, neg_add_cancel_right u c⟩)
        ((convex_convexHull ℝ (U + {-c})).add (convex_singleton c))
    obtain ⟨w, hw, y, hy, heq⟩ := hmin hz'
    exact ⟨w, (hsub w).2 hw, y, hy, heq⟩

/-- Evaluation of `danskinSubdiffHull` on a singleton feasible set `{y}`. -/
@[simp, grind =] theorem danskinSubdiffHull_singleton (y : F) (g : WithLp 2 (E × F) → ℝ)
    (x₀ : E) : danskinSubdiffHull {y} g x₀ = partialClarkeGradX g x₀ y := by
  have harg : bilevelArgminSet {y} g x₀ = {y} := by
    ext y'; simp only [mem_bilevelArgminSet_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun z hz ↦ by rw [h, mem_singleton_iff.1 hz]; exact le_rfl⟩⟩
  have hpart : partialClarkeGradX g x₀ y =
      VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀ :=
    Set.ext fun _ ↦ mem_partialClarkeGradX_iff
  refine Set.ext fun ξ ↦ ?_
  rw [mem_danskinSubdiffHull_iff, harg, biUnion_singleton, hpart,
    (VariationalAnalysis.convex_clarkeGradSubdiff _ x₀).convexHull_eq]

/-- Active partial Clarke subgradients at `y ∈ bilevelArgminSet Y g x₀` belong to
`danskinSubdiffHull Y g x₀`. -/
theorem mem_danskinSubdiffHull_of_mem_partialClarkeGradX {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ ξ : E} {y : F}
    (hy : y ∈ bilevelArgminSet Y g x₀) (hξ : ξ ∈ partialClarkeGradX g x₀ y) :
    ξ ∈ danskinSubdiffHull Y g x₀ :=
  mem_danskinSubdiffHull_iff.2 (subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨y, hy, hξ⟩))

/-- Inclusion of `danskinSubdiffHull Y g x₀` into any convex set `C`. -/
theorem danskinSubdiffHull_subset_iff {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {x₀ : E}
    {C : Set E} (hC : Convex ℝ C) : danskinSubdiffHull Y g x₀ ⊆ C ↔
      ∀ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y ⊆ C :=
  ⟨fun h _ hy _ hξ ↦ h (mem_danskinSubdiffHull_of_mem_partialClarkeGradX hy hξ),
    fun h _ hξ ↦ convexHull_min (iUnion₂_subset h) hC (mem_danskinSubdiffHull_iff.1 hξ)⟩

/-- At every point `x₀ : E`, `danskinSubdiffHull Y g x₀` is convex. -/
theorem convex_danskinSubdiffHull (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (x₀ : E) :
    Convex ℝ (danskinSubdiffHull Y g x₀) :=
  convex_convexHull ℝ _

/-- Nonemptiness of `danskinSubdiffHull Y g x₀` when `bilevelArgminSet Y g x₀` is nonempty and
`x' ↦ g (x', y)` is locally Lipschitz at `x₀` for active `y`. -/
theorem nonempty_danskinSubdiffHull [CompleteSpace E] {Y : Set F} {g : WithLp 2 (E × F) → ℝ}
    {x₀ : E} (hne : (bilevelArgminSet Y g x₀).Nonempty) (hlip : ∀ y ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀) :
    (danskinSubdiffHull Y g x₀).Nonempty := by
  obtain ⟨y, hy⟩ := hne; obtain ⟨ξ, hξ⟩ := (hlip y hy).nonempty_clarkeGradSubdiff
  exact ⟨ξ, mem_danskinSubdiffHull_of_mem_partialClarkeGradX hy (mem_partialClarkeGradX_iff.2 hξ)⟩

/-- Hahn–Banach support-function membership criterion with positive slack. -/
theorem mem_danskinSubdiffHull_of_forall_pos_inner_le [CompleteSpace E] {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ ξ₀ : E} (hclosed : IsClosed (danskinSubdiffHull Y g x₀))
    (hle : ∀ d : E, ∀ ε > 0, ∃ y ∈ bilevelArgminSet Y g x₀,
      ∃ ζ ∈ partialClarkeGradX g x₀ y, ⟪ξ₀, d⟫_ℝ ≤ ⟪ζ, d⟫_ℝ + ε) :
    ξ₀ ∈ danskinSubdiffHull Y g x₀ := by
  by_contra hnot; obtain ⟨L, u, hL_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_danskinSubdiffHull Y g x₀) hclosed hnot
  let d : E := (InnerProductSpace.toDual ℝ E).symm L
  have hL_eq : ∀ z : E, L z = ⟪z, d⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply).symm
  rw [hL_eq] at hu_lt; obtain ⟨y, hy, ζ, hζ, hineq⟩ := hle d ((⟪ξ₀, d⟫_ℝ - u) / 2) (by linarith)
  have hζ_lt := hL_lt ζ (mem_danskinSubdiffHull_of_mem_partialClarkeGradX hy hζ)
  rw [hL_eq] at hζ_lt; linarith

/-- Hahn–Banach support-function membership criterion. -/
theorem mem_danskinSubdiffHull_of_forall_inner_le [CompleteSpace E] {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ ξ₀ : E} (hclosed : IsClosed (danskinSubdiffHull Y g x₀))
    (hle : ∀ d : E, ∃ y ∈ bilevelArgminSet Y g x₀,
      ∃ ζ ∈ partialClarkeGradX g x₀ y, ⟪ξ₀, d⟫_ℝ ≤ ⟪ζ, d⟫_ℝ) : ξ₀ ∈ danskinSubdiffHull Y g x₀ :=
  mem_danskinSubdiffHull_of_forall_pos_inner_le hclosed fun d _ _ ↦
    let ⟨y, hy, ζ, hζ, h⟩ := hle d; ⟨y, hy, ζ, hζ, by linarith⟩
end DanskinHullBasic

section DanskinHullCompactness
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [PseudoMetricSpace F]

/-- Compactness of `⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y` under compactness of
`bilevelArgminSet Y g x₀`, upper semicontinuity of `partialClarkeGradX` on `Ω ×ˢ Y`, and slice
local Lipschitzness at `x₀`. -/
theorem isCompact_biUnion_partialClarkeGradX {Ω : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hS_comp : IsCompact (bilevelArgminSet Y g x₀))
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip : ∀ y ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀) :
    IsCompact (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y) := by
  set S₀ := bilevelArgminSet Y g x₀; set K : Set (E × F) := ({x₀} : Set E) ×ˢ S₀
  have hbdd_pt : ∀ p ∈ K, Bornology.IsBounded (partialClarkeGradX g p.1 p.2) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    have hsub : partialClarkeGradX g x₀ y =
        VariationalAnalysis.clarkeGradSubdiff (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀ :=
      Set.ext fun _ ↦ mem_partialClarkeGradX_iff
    rw [mem_singleton_iff.1 hx, hsub]
    obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 (hlip y hy)
    exact hL.isCompact_clarkeGradSubdiff.isBounded
  have hU_bdd : Bornology.IsBounded (⋃ y ∈ S₀, partialClarkeGradX g x₀ y) :=
    (isBounded_biUnion_of_isSetUpperSemicontinuousOn husc
      (prod_mono (singleton_subset_iff.2 hx₀) (bilevelArgminSet_subset Y g x₀))
      (isCompact_singleton.prod hS_comp) hbdd_pt).subset fun ξ hξ ↦ by
      obtain ⟨y, hy, hξy⟩ := mem_iUnion₂.1 hξ; exact mem_iUnion₂.2 ⟨(x₀, y), ⟨rfl, hy⟩, hξy⟩
  refine Metric.isCompact_of_isClosed_isBounded ?_ hU_bdd
  rw [← isSeqClosed_iff_isClosed]; intro ξ ξ₀ hξ_mem hξ_lim
  choose y hyS₀ hξy using fun n ↦ mem_iUnion₂.1 (hξ_mem n)
  obtain ⟨y₀, hy₀S₀, φ, hφ, hy_lim⟩ := hS_comp.tendsto_subseq hyS₀
  refine mem_iUnion₂.2 ⟨y₀, hy₀S₀, ?_⟩
  rw [mem_partialClarkeGradX_iff,
    ← (VariationalAnalysis.isClosed_clarkeGradSubdiff _ x₀).closure_eq,
    Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := isSetUpperSemicontinuousOn_iff.1 husc (x₀, y₀)
    ⟨hx₀, (mem_bilevelArgminSet_iff.1 hy₀S₀).1⟩ (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hy_lim δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hξ_lim.comp hφ.tendsto_atTop) (ε / 2) (half_pos hε)
  let k := max N₁ N₂; have hd_pair : dist (x₀, y (φ k)) (x₀, y₀) < δ := by
    rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos (hN₁ k (le_max_left _ _))
  obtain ⟨ζ, hζ, b, hb, heq⟩ := hδ (x₀, y (φ k))
    ⟨hx₀, (mem_bilevelArgminSet_iff.1 (hyS₀ (φ k))).1⟩ hd_pair (hξy (φ k))
  refine ⟨ζ, mem_partialClarkeGradX_iff.1 hζ, ?_⟩
  have hb_norm : dist (ξ (φ k)) ζ < ε / 2 := by
    rw [← heq, dist_eq_norm, add_sub_cancel_left]; simpa [Metric.mem_ball, dist_zero_right] using hb
  have hξ_dist : dist ξ₀ (ξ (φ k)) < ε / 2 := by rw [dist_comm]; exact hN₂ k (le_max_right _ _)
  linarith [dist_triangle ξ₀ (ξ (φ k)) ζ]

/-- Compactness of `danskinSubdiffHull Y g x₀` in finite-dimensional `E` under compactness of
`bilevelArgminSet Y g x₀`, upper semicontinuity of `partialClarkeGradX`, and slice Lipschitzness. -/
theorem isCompact_danskinSubdiffHull {Ω : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hS_comp : IsCompact (bilevelArgminSet Y g x₀))
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip : ∀ y ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀) :
    IsCompact (danskinSubdiffHull Y g x₀) := by
  have heq : danskinSubdiffHull Y g x₀ =
      convexHull ℝ (⋃ y ∈ bilevelArgminSet Y g x₀, partialClarkeGradX g x₀ y) :=
    Set.ext fun _ ↦ mem_danskinSubdiffHull_iff
  rw [heq]
  exact (isCompact_biUnion_partialClarkeGradX hx₀ hS_comp husc hlip).convexHull

/-- Closedness of `danskinSubdiffHull Y g x₀` in finite-dimensional `E` under compactness of
`bilevelArgminSet Y g x₀`, upper semicontinuity of `partialClarkeGradX`, and slice Lipschitzness. -/
theorem isClosed_danskinSubdiffHull {Ω : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hS_comp : IsCompact (bilevelArgminSet Y g x₀))
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip : ∀ y ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀) :
    IsClosed (danskinSubdiffHull Y g x₀) :=
  (isCompact_danskinSubdiffHull hx₀ hS_comp husc hlip).isClosed
end DanskinHullCompactness

section CompactArgminHelpers
/-- Any bounded constraint set `Y` makes every objective `g` uniformly level-bounded on `Y`. -/
theorem isLevelBoundedOn_of_isBounded {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {Y : Set F} (hY : Bornology.IsBounded Y)
    (g : WithLp 2 (E × F) → ℝ) : IsLevelBoundedOn Y g :=
  isLevelBoundedOn_iff.2 fun x' _ ↦ ⟨1, zero_lt_one,
    (hY.prod (Metric.isBounded_ball (x := x') (r := 1))).subset fun _ ⟨hy, hx, _⟩ ↦ ⟨hy, hx⟩⟩

/-- On a nonempty compact constraint set `Y`, if `y ↦ g (x, y)` is continuous on `Y`, then
`bilevelArgminSet Y g x` is nonempty and compact. -/
theorem nonempty_and_isCompact_bilevelArgminSet_of_isCompact {E F : Type*} [TopologicalSpace F]
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {g : WithLp 2 (E × F) → ℝ} {x : E}
    (hcont : ContinuousOn (fun y ↦ g (WithLp.toLp 2 (x, y))) Y) :
    (bilevelArgminSet Y g x).Nonempty ∧ IsCompact (bilevelArgminSet Y g x) := by
  obtain ⟨y₀, hy₀Y, hmin⟩ := hY_comp.exists_isMinOn hY_ne hcont
  have hne : (bilevelArgminSet Y g x).Nonempty := ⟨y₀, mem_bilevelArgminSet_iff.2 ⟨hy₀Y, hmin⟩⟩
  have hbdd := bddBelow_image_of_nonempty_bilevelArgminSet hne
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY_comp
  have hcl : IsClosed {y : Y | g (WithLp.toLp 2 (x, y.1)) = bilevelValueFun Y g x} :=
    isClosed_singleton.preimage hcont.domRestrict
  have himg : Subtype.val '' {y : Y | g (WithLp.toLp 2 (x, y.1)) = bilevelValueFun Y g x} =
      bilevelArgminSet Y g x := by
    ext y; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      exists_prop, mem_bilevelArgminSet_iff_eq_bilevelValueFun hbdd]
  exact ⟨hne, himg ▸ hcl.isCompact.image continuous_subtype_val⟩

/-- Cluster-point optimality: if `y k ∈ bilevelArgminSet Y g (x k)` with `(x k, y k) → (x₀, y₀)`
inside `Ω ×ˢ Y` and `g` is continuous on `Ω ×ˢ Y`, then `y₀ ∈ bilevelArgminSet Y g x₀`. -/
theorem mem_bilevelArgminSet_of_tendsto_isCompact {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {x : ℕ → E} {y : ℕ → F} {x₀ : E} {y₀ : F} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Y)
    (hx_Ω : ∀ k, x k ∈ Ω) (hx_lim : Tendsto x atTop (𝓝 x₀)) (hy_lim : Tendsto y atTop (𝓝 y₀))
    (hy_min : ∀ k, y k ∈ bilevelArgminSet Y g (x k)) : y₀ ∈ bilevelArgminSet Y g x₀ := by
  refine mem_bilevelArgminSet_iff.2 ⟨hy₀, fun z hz ↦ ?_⟩
  have h1 := tendsto_uncurry_within hg_cont hx₀ hy₀ hx_Ω
    (fun k ↦ (mem_bilevelArgminSet_iff.1 (hy_min k)).1) hx_lim hy_lim
  have h2 := tendsto_uncurry_within hg_cont hx₀ hz hx_Ω (fun _ ↦ hz) hx_lim tendsto_const_nhds
  exact le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun k ↦ (mem_bilevelArgminSet_iff.1 (hy_min k)).2 hz)
end CompactArgminHelpers

/-! ### 2. Classic Compact Danskin's Theorem and Clarke-Regularity Sign Note -/

section ClassicCompactDanskin
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma exists_mem_Ioo_inner_gx_eq_slope {Ω : Set E} {Y : Set F} {g : WithLp 2 (E × F) → ℝ}
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    {x w : E} {y : F} (hy : y ∈ Y) {T : ℝ} (hT : 0 < T)
    (hseg : ∀ s ∈ Icc (0 : ℝ) T, x + s • w ∈ Ω) : ∃ c ∈ Ioo (0 : ℝ) T, ⟪gx (x + c • w) y, w⟫_ℝ =
      (g (WithLp.toLp 2 (x + T • w, y)) - g (WithLp.toLp 2 (x, y))) / T := by
  have hderiv : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun τ : ℝ ↦ g (WithLp.toLp 2 (x + τ • w, y))) ⟪gx (x + s • w) y, w⟫_ℝ s :=
    fun s hs ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add x
      have hcomp := (hgrad _ (hseg s hs) y hy).hasFDerivAt.comp_hasDerivAt s hline
      dsimp only [Function.comp_def] at hcomp
      simpa [InnerProductSpace.toDual_apply_apply] using hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ g (WithLp.toLp 2 (x + τ • w, y))) (fun τ : ℝ ↦ ⟪gx (x + τ • w) y, w⟫_ℝ) hT
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
  exact ⟨c, hc, by simpa using hslope⟩
private lemma exists_ball_lipschitzOnWith_bilevelValueFun_of_hasGradientAt_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x : E} (hx : x ∈ Ω) :
    ∃ r > 0, ∃ K : ℝ≥0, Metric.ball x r ⊆ Ω ∧
      LipschitzOnWith K (bilevelValueFun Y g) (Metric.ball x r) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hex : ∀ y₀ : Y, ∃ δ > 0, ∀ p ∈ Ω ×ˢ Y, dist p (x, y₀.1) < δ →
      ‖gx p.1 p.2 - gx x y₀.1‖ < 1 := fun y₀ ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
      (hgx_cont (x, y₀.1) ⟨hx, y₀.2⟩) 1 zero_lt_one
    exact ⟨δ, hδ_pos, fun p hp hd ↦ by simpa [dist_eq_norm] using hδ hp hd⟩
  choose δ hδ_pos hδ_bd using hex
  obtain ⟨t, ht_cov⟩ := (isCompact_iff_isCompact_univ.1 hY_comp).elim_finite_subcover
    (fun y₀ : Y ↦ (Subtype.val : Y → F) ⁻¹' Metric.ball y₀.1 (δ y₀))
    (fun y₀ ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
    fun y₀ _ ↦ mem_iUnion.2 ⟨y₀, Metric.mem_ball_self (hδ_pos y₀)⟩
  have ⟨y_init, hy_init⟩ := hY_ne
  obtain ⟨y₀_init, hy₀_init, _⟩ := mem_iUnion₂.1 (ht_cov (mem_univ (⟨y_init, hy_init⟩ : Y)))
  have ht_ne : t.Nonempty := ⟨y₀_init, hy₀_init⟩; let r : ℝ := min r₀ (t.inf' ht_ne δ)
  have hr_pos : 0 < r := lt_min hr₀_pos ((Finset.lt_inf'_iff ht_ne).2 fun y₀ _ ↦ hδ_pos y₀)
  let M : ℝ := t.sup' ht_ne (fun y₀ ↦ ‖gx x y₀.1‖ + 1)
  have hM_nn : 0 ≤ M := le_trans (by positivity)
    (Finset.le_sup' (fun y₀ : Y ↦ ‖gx x y₀.1‖ + 1) hy₀_init); let K : ℝ≥0 := ⟨M, hM_nn⟩
  have hball_Ω : Metric.ball x r ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
  have hnorm_le : ∀ x' ∈ Metric.ball x r, ∀ y ∈ Y, ‖gx x' y‖ ≤ K := fun x' hx' y hy ↦ by
    obtain ⟨y₀, hy₀t, hy_ball⟩ := mem_iUnion₂.1 (ht_cov (mem_univ (⟨y, hy⟩ : Y)))
    have hdx := (Metric.mem_ball.1 hx').trans_le ((min_le_right _ _).trans (Finset.inf'_le δ hy₀t))
    have hdiff := hδ_bd y₀ (x', y) ⟨hball_Ω hx', hy⟩ (max_lt hdx hy_ball)
    have h1 : ‖gx x' y‖ ≤ ‖gx x y₀.1‖ + 1 := by
      calc ‖gx x' y‖ = ‖(gx x' y - gx x y₀.1) + gx x y₀.1‖ := by abel_nf
        _ ≤ ‖gx x' y - gx x y₀.1‖ + ‖gx x y₀.1‖ := norm_add_le _ _
        _ ≤ ‖gx x y₀.1‖ + 1 := by linarith
    exact h1.trans (Finset.le_sup' (fun z : Y ↦ ‖gx x z.1‖ + 1) hy₀t)
  refine ⟨r, hr_pos, K, hball_Ω, lipschitzOnWith_bilevelValueFun_of_lipschitzOnWith
    (fun y hy ↦ LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_)
    fun x' hx' ↦ (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp
      (continuousOn_slice_y hg_cont (hball_Ω hx'))).1⟩
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x₁ + τ • (x₂ - x₁) ∈ Metric.ball x r := fun τ hτ ↦ by
    have hcomb : (1 - τ) • x₁ + τ • x₂ = x₁ + τ • (x₂ - x₁) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    exact hcomb ▸ (convex_ball x r) hx₁ hx₂ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  obtain ⟨c, hc, hslope⟩ := exists_mem_Ioo_inner_gx_eq_slope hgrad hy zero_lt_one
    fun τ hτ ↦ hball_Ω (hseg τ hτ)
  rw [one_smul, add_sub_cancel, div_one] at hslope
  rw [Real.dist_eq, abs_sub_comm, ← hslope, dist_eq_norm]
  calc |⟪gx (x₁ + c • (x₂ - x₁)) y, x₂ - x₁⟫_ℝ|
      ≤ ‖gx (x₁ + c • (x₂ - x₁)) y‖ * ‖x₂ - x₁‖ := abs_real_inner_le_norm _ _
    _ ≤ K * ‖x₁ - x₂‖ := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right
        (hnorm_le _ (hseg c (Ioo_subset_Icc_self hc)) y hy) (norm_nonneg _)
/-- Under the hypotheses of compact Danskin's theorem, `bilevelValueFun Y g` is locally Lipschitz
at every `x ∈ Ω`. -/
theorem isLocallyLipschitzAt_bilevelValueFun_of_hasGradientAt_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x : E} (hx : x ∈ Ω) :
    VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) x := by
  obtain ⟨r, hr_pos, K, _, hlip⟩ :=
    exists_ball_lipschitzOnWith_bilevelValueFun_of_hasGradientAt_isCompact
      hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx
  exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨Metric.ball x r, Metric.ball_mem_nhds x hr_pos, hlip⟩⟩
private lemma eventually_slope_gt_sInf_of_hasGradientAt_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x : E} (hx : x ∈ Ω)
    (d : E) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0,
      sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' bilevelArgminSet Y g x) - ε <
        (bilevelValueFun Y g (p.1 + p.2 • d) - bilevelValueFun Y g p.1) / p.2 := by
  set Sx := bilevelArgminSet Y g x; set L := sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' Sx)
  obtain ⟨_, hSx_comp⟩ := nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp
    (continuousOn_slice_y hg_cont hx)
  have hgx_y_cont : ContinuousOn (fun y ↦ ⟪gx x y, d⟫_ℝ) Sx :=
    (hgx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨hx, bilevelArgminSet_subset Y g x hy⟩).inner continuousOn_const
  have hbdd_L := (hSx_comp.image_of_continuousOn hgx_y_cont).bddBelow
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hΩ x hx; by_contra hnot
  have hfail : ∀ n : ℕ, ∃ z : E, ∃ t : ℝ, dist z x < min (r₀ / 2) ((n + 1 : ℝ)⁻¹) ∧
      0 < t ∧ t < min ((r₀ / 2) / (‖d‖ + 1)) ((n + 1 : ℝ)⁻¹) ∧
      (bilevelValueFun Y g (z + t • d) - bilevelValueFun Y g z) / t ≤ L - ε := fun n ↦ by
    have hmem : Metric.ball x (min (r₀ / 2) ((n + 1 : ℝ)⁻¹)) ×ˢ
        Ioo 0 (min ((r₀ / 2) / (‖d‖ + 1)) ((n + 1 : ℝ)⁻¹)) ∈ 𝓝 x ×ˢ 𝓝[>] 0 :=
      prod_mem_prod (Metric.ball_mem_nhds x (lt_min (half_pos hr₀_pos) (by positivity)))
        (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity)))
    by_contra hall; push Not at hall
    exact hnot (Filter.mem_of_superset hmem fun ⟨z, t⟩ ⟨hz, ht0, htδ⟩ ↦ hall z t hz ht0 htδ)
  choose z t hdz ht_pos hdt hle_slope using hfail
  have hseg_Ω : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) (t n), z n + s • d ∈ Ω := fun n s hs ↦ hr₀_sub <| by
    rw [Metric.mem_ball]; have hz_lt : dist (z n) x < r₀ / 2 := (hdz n).trans_le (min_le_left _ _)
    have hs_lt : ‖s • d‖ < r₀ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]; have ht_lt : t n * ‖d‖ < r₀ / 2 := by
        have h1 := mul_lt_mul_of_pos_left ((hdt n).trans_le (min_le_left _ _))
          (show 0 < ‖d‖ + 1 by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h1; nlinarith [norm_nonneg d, (ht_pos n).le]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)).trans_lt ht_lt
    linarith [dist_triangle (z n + s • d) (z n) x,
      show dist (z n + s • d) (z n) = ‖s • d‖ by rw [dist_eq_norm, add_sub_cancel_left]]
  have hz_Ω : ∀ n, z n ∈ Ω := fun n ↦ by simpa using hseg_Ω n 0 ⟨le_rfl, (ht_pos n).le⟩
  have hzt_Ω : ∀ n, z n + t n • d ∈ Ω := fun n ↦ hseg_Ω n (t n) ⟨(ht_pos n).le, le_rfl⟩
  choose y hy_min using fun n ↦ (nonempty_and_isCompact_bilevelArgminSet_of_isCompact
    hY_ne hY_comp (continuousOn_slice_y hg_cont (hzt_Ω n))).1
  have hc_ex : ∀ n : ℕ, ∃ c ∈ Ioo (0 : ℝ) (t n), ⟪gx (z n + c • d) (y n), d⟫_ℝ ≤ L - ε := fun n ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_mem_Ioo_inner_gx_eq_slope hgrad
      (mem_bilevelArgminSet_iff.1 (hy_min n)).1 (ht_pos n) (hseg_Ω n)
    refine ⟨c, hc, ?_⟩; have hv_zt := bilevelValueFun_eq_of_mem_bilevelArgminSet (hy_min n)
    have hv_z := bilevelValueFun_le_of_mem (bddBelow_image_of_nonempty_bilevelArgminSet
      (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp
        (continuousOn_slice_y hg_cont (hz_Ω n))).1) (mem_bilevelArgminSet_iff.1 (hy_min n)).1
    have hquot : (g (WithLp.toLp 2 (z n + t n • d, y n)) - g (WithLp.toLp 2 (z n, y n))) / t n ≤
        (bilevelValueFun Y g (z n + t n • d) - bilevelValueFun Y g (z n)) / t n :=
      div_le_div_of_nonneg_right (by linarith) (ht_pos n).le
    linarith [hle_slope n]
  choose c hc_mem hc_le using hc_ex
  obtain ⟨y₀, hy₀Y, φ, hφ, hy_lim⟩ :=
    hY_comp.tendsto_subseq fun n ↦ (mem_bilevelArgminSet_iff.1 (hy_min n)).1
  have hz_lim : Tendsto z atTop (𝓝 x) := tendsto_of_dist_lt_inv hdz
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_of_dist_lt_inv fun n ↦ by
    simpa [Real.dist_0_eq_abs, abs_of_pos (ht_pos n)] using hdt n
  have hc_lim := squeeze_zero (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le) ht_lim
  have hzt_lim : Tendsto (fun k ↦ z (φ k) + t (φ k) • d) atTop (𝓝 x) := by
    simpa using (hz_lim.comp hφ.tendsto_atTop).add ((ht_lim.comp hφ.tendsto_atTop).smul_const d)
  have hy₀_min : y₀ ∈ Sx := mem_bilevelArgminSet_of_tendsto_isCompact hg_cont hx hy₀Y
    (fun k ↦ hzt_Ω (φ k)) hzt_lim hy_lim (fun k ↦ hy_min (φ k))
  have hzc_lim : Tendsto (fun k ↦ z (φ k) + c (φ k) • d) atTop (𝓝 x) := by
    simpa using (hz_lim.comp hφ.tendsto_atTop).add ((hc_lim.comp hφ.tendsto_atTop).smul_const d)
  have hgx_lim : Tendsto (fun k ↦ ⟪gx (z (φ k) + c (φ k) • d) (y (φ k)), d⟫_ℝ) atTop
      (𝓝 ⟪gx x y₀, d⟫_ℝ) :=
    ((hgx_cont (x, y₀) ⟨hx, hy₀Y⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzc_lim.prodMk_nhds hy_lim, Eventually.of_forall fun k ↦
        ⟨hseg_Ω (φ k) (c (φ k)) (Ioo_subset_Icc_self (hc_mem (φ k))),
          (mem_bilevelArgminSet_iff.1 (hy_min (φ k))).1⟩⟩)).inner
      tendsto_const_nhds
  linarith [le_of_tendsto hgx_lim (Eventually.of_forall fun k ↦ hc_le (φ k)),
    csInf_le hbdd_L ⟨y₀, hy₀_min, rfl⟩]
/-- Under the hypotheses of compact Danskin's theorem, at every `x ∈ Ω` the value function
`bilevelValueFun Y g` has right directional derivative
`sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' bilevelArgminSet Y g x)` in every direction `d : E` and
`-bilevelValueFun Y g` is Clarke regular at `x`. -/
theorem hasRightDirDerivAt_and_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x : E} (hx : x ∈ Ω) :
    (∀ d : E, VariationalAnalysis.HasRightDirDerivAt (bilevelValueFun Y g) x d
      (sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' bilevelArgminSet Y g x))) ∧
      IsClarkeRegularAt (-bilevelValueFun Y g) x := by
  have hlip_v := isLocallyLipschitzAt_bilevelValueFun_of_hasGradientAt_isCompact
    hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx
  obtain ⟨K, hK_neg⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hlip_v.neg
  obtain ⟨hSx_ne, hSx_comp⟩ := nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp
    (continuousOn_slice_y hg_cont hx)
  have hdir : ∀ d : E, VariationalAnalysis.HasRightDirDerivAt (bilevelValueFun Y g) x d
        (sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' bilevelArgminSet Y g x)) ∧
      (VariationalAnalysis.clarkeDirDeriv (-bilevelValueFun Y g) x d).toReal =
        -sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' bilevelArgminSet Y g x) := fun d ↦ by
    set Sx := bilevelArgminSet Y g x; set L := sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' Sx)
    have hgx_y_cont : ContinuousOn (fun y ↦ ⟪gx x y, d⟫_ℝ) Sx :=
      (hgx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx, bilevelArgminSet_subset Y g x hy⟩).inner continuousOn_const
    obtain ⟨y₀, hy₀Sx, hy₀_min⟩ := hSx_comp.exists_isMinOn hSx_ne hgx_y_cont
    have hL_eq : L = ⟪gx x y₀, d⟫_ℝ :=
      IsLeast.csInf_eq ⟨⟨y₀, hy₀Sx, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hy₀_min hy'⟩
    have hR : VariationalAnalysis.HasRightDirDerivAt (bilevelValueFun Y g) x d L := by
      rw [VariationalAnalysis.hasRightDirDerivAt_iff, tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · have hev := eventually_slope_gt_sInf_of_hasGradientAt_isCompact
          hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx d (show 0 < L - a by linarith)
        filter_upwards [((tendsto_const_nhds (x := x)).prodMk
          (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually hev] with t ht
        change L - (L - a) < (bilevelValueFun Y g (x + t • d) - bilevelValueFun Y g x) / t at ht
        linarith
      · have hy₀_grad : VariationalAnalysis.HasRightDirDerivAt
            (fun x' ↦ g (WithLp.toLp 2 (x', y₀))) x d ⟪gx x y₀, d⟫_ℝ := by
          simpa [InnerProductSpace.toDual_apply_apply] using
            hasRightDirDerivAt_of_hasFDerivAt
              (hgrad x hx y₀ (mem_bilevelArgminSet_iff.1 hy₀Sx).1).hasFDerivAt d
        filter_upwards [self_mem_nhdsWithin, (tendsto_line_nhdsGT x d).eventually (hΩ.mem_nhds hx),
          hy₀_grad.eventually (Iio_mem_nhds (hL_eq ▸ hb))] with t ht_pos hxt_Ω ht_ub
        have hv_le := bilevelValueFun_le_of_mem (bddBelow_image_of_nonempty_bilevelArgminSet
          (nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp
            (continuousOn_slice_y hg_cont hxt_Ω)).1) (mem_bilevelArgminSet_iff.1 hy₀Sx).1
        have hv_eq := bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀Sx
        exact (div_le_div_of_nonneg_right (by linarith) ht_pos.le).trans_lt ht_ub
    have hclarke_le : (VariationalAnalysis.clarkeDirDeriv (-bilevelValueFun Y g) x d).toReal ≤ -L :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        have hev := eventually_slope_gt_sInf_of_hasGradientAt_isCompact
          hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx d hε
        have hsup : VariationalAnalysis.clarkeDirDeriv (-bilevelValueFun Y g) x d ≤
            (((-L + ε : ℝ) : EReal)) := by
          rw [VariationalAnalysis.clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
          filter_upwards [hev] with p hp; rw [EReal.coe_le_coe_iff]
          change (-bilevelValueFun Y g (p.1 + p.2 • d) - -bilevelValueFun Y g p.1) / p.2 ≤ -L + ε
          have hneg : (-bilevelValueFun Y g (p.1 + p.2 • d) - -bilevelValueFun Y g p.1) / p.2 =
              -((bilevelValueFun Y g (p.1 + p.2 • d) - bilevelValueFun Y g p.1) / p.2) := by ring
          rw [hneg]; linarith
        exact EReal.coe_le_coe_iff.1 ((hK_neg.coe_toReal_clarkeDirDeriv d).le.trans hsup)
    exact ⟨hR, le_antisymm hclarke_le (HasRightDirDerivAt.le_toReal_clarkeDirDeriv hlip_v.neg
      (HasRightDirDerivAt.neg hR))⟩
  refine ⟨fun d ↦ (hdir d).1,
    (isClarkeRegularAt_iff_of_isLocallyLipschitzAt hlip_v.neg).2 fun d ↦ ?_⟩
  rw [(hdir d).2]; exact HasRightDirDerivAt.neg (hdir d).1

/-- Eventual Clarke regularity of `-bilevelValueFun Y g` near `x₀ ∈ Ω` under compact Danskin's
hypotheses. -/
theorem eventually_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∀ᶠ x in 𝓝 x₀, IsClarkeRegularAt (-bilevelValueFun Y g) x :=
  Filter.Eventually.mono (hΩ.mem_nhds hx₀) fun _ hx ↦
    (hasRightDirDerivAt_and_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
      hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx).2
end ClassicCompactDanskin

section ClassicCompactDanskinSubdiff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact Clarke generalized gradient formulas for `bilevelValueFun Y g` under compact Danskin's
hypotheses in finite-dimensional `E`. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_of_hasGradientAt_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  have hstrict_y : ∀ y ∈ Y, HasStrictFDerivAt (fun u ↦ g (WithLp.toLp 2 (u, y)))
      (innerSL ℝ (gx x₀ y)) x₀ := fun y hy ↦
    hasStrictFDerivAt_slice_of_hasGradientAt hΩ y (fun x' hx' ↦ hgrad x' hx' y hy)
      (hgx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x' hx' ↦ ⟨hx', hy⟩) hx₀
  have hsingle : ∀ y ∈ Y, partialClarkeGradX g x₀ y = {gx x₀ y} := fun y hy ↦
    Set.ext fun _ ↦ by rw [mem_partialClarkeGradX_iff,
      (hstrict_y y hy).clarkeGradSubdiff_eq_singleton]
  have hhull_eq : danskinSubdiffHull Y g x₀ =
      convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀) :=
    danskinSubdiffHull_eq_convexHull_image_of_eq_singleton
      fun y hy ↦ hsingle y (mem_bilevelArgminSet_iff.1 hy).1
  suffices hmain : VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
      danskinSubdiffHull Y g x₀ from ⟨hmain.trans hhull_eq, hmain⟩
  obtain ⟨hSx₀_ne, hSx₀_comp⟩ := nonempty_and_isCompact_bilevelArgminSet_of_isCompact
    hY_ne hY_comp (continuousOn_slice_y hg_cont hx₀)
  obtain ⟨hR, hreg⟩ := hasRightDirDerivAt_and_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
    hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx₀
  have hlip_v := isLocallyLipschitzAt_bilevelValueFun_of_hasGradientAt_isCompact
    hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx₀
  obtain ⟨Kv, hKv⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hlip_v.neg
  have hdir_eq : ∀ d : E, (VariationalAnalysis.clarkeDirDeriv (-bilevelValueFun Y g) x₀ d).toReal =
      -sInf ((fun y ↦ ⟪gx x₀ y, d⟫_ℝ) '' bilevelArgminSet Y g x₀) := fun d ↦
    (hreg.hasRightDirDerivAt_toReal d).unique (HasRightDirDerivAt.neg (hR d))
  have hslice_lip : ∀ y ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀ :=
    fun y hy ↦ by
      obtain ⟨Ky, Uy, hUy, hlip_y⟩ :=
        (hstrict_y y (mem_bilevelArgminSet_iff.1 hy).1).exists_lipschitzOnWith
      exact ⟨(Ky : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨Uy, hUy, hlip_y⟩⟩
  have hclosed := isClosed_danskinSubdiffHull hx₀ hSx₀_comp
    (isSetUpperSemicontinuousOn_partialClarkeGradX_of_hasGradientAt hΩ hgrad hgx_cont) hslice_lip
  refine Subset.antisymm (fun ξ₀ hξ₀ ↦ ?_) ?_
  · refine mem_danskinSubdiffHull_of_forall_inner_le hclosed fun d ↦ ?_
    have hneg_mem : -ξ₀ ∈ VariationalAnalysis.clarkeGradSubdiff (-bilevelValueFun Y g) x₀ := by
      rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]; exact hξ₀
    have hineq : ⟪ξ₀, d⟫_ℝ ≤
        (VariationalAnalysis.clarkeDirDeriv (-bilevelValueFun Y g) x₀ (-d)).toReal := by
      have h1 := (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.1 hneg_mem (-d))
      rw [← hKv.coe_toReal_clarkeDirDeriv (-d), EReal.coe_le_coe_iff, inner_neg_left,
        inner_neg_right, neg_neg] at h1; exact h1
    rw [hdir_eq (-d)] at hineq
    have hgx_cont_S : ContinuousOn (fun y ↦ ⟪gx x₀ y, -d⟫_ℝ) (bilevelArgminSet Y g x₀) :=
      (hgx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx₀, bilevelArgminSet_subset Y g x₀ hy⟩).inner continuousOn_const
    obtain ⟨y_d, hy_d, hmin_d⟩ := hSx₀_comp.exists_isMinOn hSx₀_ne hgx_cont_S
    have hsInf_eq : sInf ((fun y ↦ ⟪gx x₀ y, -d⟫_ℝ) '' bilevelArgminSet Y g x₀) =
        -⟪gx x₀ y_d, d⟫_ℝ := by
      have h1 : sInf ((fun y ↦ ⟪gx x₀ y, -d⟫_ℝ) '' bilevelArgminSet Y g x₀) = ⟪gx x₀ y_d, -d⟫_ℝ :=
        IsLeast.csInf_eq ⟨⟨y_d, hy_d, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hmin_d hy'⟩
      rw [h1, inner_neg_right]
    refine ⟨y_d, hy_d, gx x₀ y_d,
      by rw [hsingle y_d (mem_bilevelArgminSet_iff.1 hy_d).1]; rfl, ?_⟩
    rw [hsInf_eq, neg_neg] at hineq; exact hineq
  · rw [danskinSubdiffHull_subset_iff (VariationalAnalysis.convex_clarkeGradSubdiff _ x₀)]
    intro y hy ξ hξ
    have hξ_eq : ξ = gx x₀ y := by
      rwa [hsingle y (mem_bilevelArgminSet_iff.1 hy).1, mem_singleton_iff] at hξ
    subst hξ_eq; have hneg_mem :
        -gx x₀ y ∈ VariationalAnalysis.clarkeGradSubdiff (-bilevelValueFun Y g) x₀ := by
      rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]; intro d
      rw [← hKv.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff, hdir_eq d, inner_neg_left]
      have hgx_cont_S : ContinuousOn (fun y' ↦ ⟪gx x₀ y', d⟫_ℝ) (bilevelArgminSet Y g x₀) :=
        (hgx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y' hy' ↦ ⟨hx₀, bilevelArgminSet_subset Y g x₀ hy'⟩).inner continuousOn_const
      exact neg_le_neg (csInf_le (hSx₀_comp.image_of_continuousOn hgx_cont_S).bddBelow ⟨y, hy, rfl⟩)
    rwa [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg] at hneg_mem

/-- **Compact Danskin's Theorem**: for nonempty compact `Y : Set F`, open `Ω : Set E` with
`x₀ ∈ Ω`, `g` continuous on `Ω ×ˢ Y`, and jointly continuous partial `x`-gradient `gx` on `Ω ×ˢ Y`,
`bilevelValueFun Y g` is locally Lipschitz on `Ω`, `-bilevelValueFun Y g` is Clarke regular near
`x₀` with right directional derivative `sInf_{y ∈ S(x)} ⟪gx x y, d⟫_ℝ`, and its Clarke
subdifferential at `x₀` equals `convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀)` and
`danskinSubdiffHull Y g x₀`. -/
theorem danskin_compact_of_hasGradientAt
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    (∀ x ∈ Ω, VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) x) ∧
      (∀ x ∈ Ω, ∀ d : E, VariationalAnalysis.HasRightDirDerivAt (bilevelValueFun Y g) x d
        (sInf ((fun y ↦ ⟪gx x y, d⟫_ℝ) '' bilevelArgminSet Y g x))) ∧
      (∀ᶠ x in 𝓝 x₀, IsClarkeRegularAt (-bilevelValueFun Y g) x) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ :=
  ⟨fun _ hx ↦ isLocallyLipschitzAt_bilevelValueFun_of_hasGradientAt_isCompact
      hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx,
    fun _ hx d ↦ (hasRightDirDerivAt_and_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
      hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx).1 d,
    eventually_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
      hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx₀,
    clarkeGradSubdiff_bilevelValueFun_eq_of_hasGradientAt_isCompact
      hY_ne hY_comp hΩ hg_cont hgrad hgx_cont hx₀⟩
end ClassicCompactDanskinSubdiff

section ClarkeSignCounterexample
/-- **Sharpness counterexample on Clarke regularity of minimum value functions**:
for `Y = Set.Icc (-1 : ℝ) 1` and `g (x, y) = x * y`, `Y` is nonempty, compact, and convex, `g` is
continuous, uniformly level-bounded on `Y`, and smooth in `x` with jointly continuous gradient
`gx x y = y`, and `bilevelValueFun Y g x = -|x|`, so `-bilevelValueFun Y g` is Clarke regular at `0`
whereas `bilevelValueFun Y g` itself is **not** Clarke regular at `0`. -/
theorem danskin_min_not_isClarkeRegularAt_counterexample :
    let Y : Set ℝ := Set.Icc (-1 : ℝ) 1; let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ p.fst * p.snd
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ y
    Y.Nonempty ∧ IsCompact Y ∧ Convex ℝ Y ∧ IsLevelBoundedOn Y g ∧ Continuous g ∧
      Continuous (fun p : ℝ × ℝ ↦ gx p.1 p.2) ∧
      (∀ x y : ℝ, HasGradientAt (fun x' : ℝ ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x) ∧
      (∀ x : ℝ, bilevelValueFun Y g x = -|x|) ∧
      IsClarkeRegularAt (-bilevelValueFun Y g) 0 ∧ ¬ IsClarkeRegularAt (bilevelValueFun Y g) 0 := by
  dsimp only; let Y : Set ℝ := Set.Icc (-1 : ℝ) 1
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ p.fst * p.snd
  have hY_ne : Y.Nonempty := ⟨0, by norm_num [Y]⟩; have hY_comp : IsCompact Y := isCompact_Icc
  have hg_cont : Continuous g :=
    (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous).mul
      (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous)
  have hgrad : ∀ x y : ℝ, HasGradientAt (fun x' : ℝ ↦ g (WithLp.toLp 2 (x', y))) y x :=
    fun x y ↦ hasGradientAt_iff_hasFDerivAt.2 <|
      ((hasFDerivAt_id x).mul_const y).congr_fderiv <| by ext; simp [mul_comm]
  have hv_eq : ∀ x : ℝ, bilevelValueFun Y g x = -|x| := fun x ↦ by
    have hlo : ∀ y ∈ Y, -|x| ≤ g (WithLp.toLp 2 (x, y)) := fun y ⟨hy1, hy2⟩ ↦ by
      change -|x| ≤ x * y
      rcases le_or_gt 0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_neg hx]] <;> nlinarith
    have hbdd : BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y) :=
      ⟨-|x|, by rintro _ ⟨y, hy, rfl⟩; exact hlo y hy⟩
    refine le_antisymm ?_ (le_bilevelValueFun_of_forall hY_ne hlo)
    rcases le_or_gt 0 x with hx | hx
    · exact (bilevelValueFun_le_of_mem hbdd ⟨le_rfl, by norm_num⟩).trans_eq <| by
        change x * (-1) = -|x|; rw [abs_of_nonneg hx]; ring
    · exact (bilevelValueFun_le_of_mem hbdd ⟨by norm_num, le_rfl⟩).trans_eq <| by
        change x * 1 = -|x|; rw [abs_of_neg hx]; ring
  have hreg_neg := (hasRightDirDerivAt_and_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
    hY_ne hY_comp isOpen_univ hg_cont.continuousOn (fun x _ y _ ↦ hgrad x y)
    continuous_snd.continuousOn (mem_univ (0 : ℝ))).2
  have hnot_reg : ¬ IsClarkeRegularAt (bilevelValueFun Y g) 0 := fun hreg ↦ by
    have hv_fun : bilevelValueFun Y g = fun t : ℝ ↦ -|t| := funext hv_eq
    rw [hv_fun] at hreg; have hd1 := hreg.hasRightDirDerivAt_toReal 1
    rw [VariationalAnalysis.clarkeDirDeriv_neg_abs_zero 1, abs_one, EReal.toReal_coe] at hd1
    have hR_neg1 : VariationalAnalysis.HasRightDirDerivAt (fun t : ℝ ↦ -|t|) 0 1 (-1) := by
      rw [VariationalAnalysis.hasRightDirDerivAt_iff]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change (-1 : ℝ) = (-|0 + t • (1 : ℝ)| - -|0|) / t
      rw [zero_add, abs_zero, neg_zero, sub_zero, smul_eq_mul, mul_one, abs_of_pos ht,
        neg_div, div_self ht.ne']
    linarith [hd1.unique hR_neg1]
  exact ⟨hY_ne, hY_comp, convex_Icc (-1) 1, isLevelBoundedOn_of_isBounded hY_comp.isBounded g,
    hg_cont, continuous_snd, hgrad, hv_eq, hreg_neg, hnot_reg⟩
end ClarkeSignCounterexample

end Papers.arxiv_2401_17852
