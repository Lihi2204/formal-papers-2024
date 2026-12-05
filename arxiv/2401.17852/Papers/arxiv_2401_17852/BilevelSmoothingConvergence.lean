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

public import Papers.arxiv_2401_17852.EntropicCompactConsistency
public import Papers.arxiv_2401_17852.EntropicUnboundedConsistency
public import Papers.arxiv_2401_17852.SmoothedConvergence

import Mathlib.Analysis.Convex.Continuous

/-!
# Domain-Level Unbounded Entropic Gradient Consistency and End-to-End Bilevel Convergence

This module completes Section 4.2 at the
domain level and connects the smoothing frameworks of Sections 4.1–4.2 with the subsequential
stationarity convergence theorems of Section 2.3:

1. **Domain-level gradient consistency for unbounded entropic regularization**:
   `isGradientConsistentOn_entropicUnboundedValueFun_of_{hasGradientAt,isWeaklyConcaveOn,convexOn}`.
2. **End-to-end smoothed bilevel stationarity convergence**:
   `isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_{bounded,ennamcq}` and
   `isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicUnbounded_{bounded,ennamcq}`.

See `BilevelSmoothingWitnesses` for joint non-vacuity witnesses on `ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 1. Domain-Level Gradient Consistency for Unbounded Entropic Regularization -/

section UnboundedGradConsistencyOn

/-- Domain-level gradient consistency of `entropicUnboundedValueFun ν Yμ gμ` on `O_X` in the
smooth case. -/
theorem isGradientConsistentOn_entropicUnboundedValueFun_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hYO : Y ⊆ O_Y) (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hdom : ∀ x₀ ∈ O_X, HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : ∀ x₀ ∈ O_X, HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ Y)) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) :=
  have hv_sm := isSmoothApproxFamilyOn_entropicUnboundedValueFun
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb
  have hv_cont := (continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn
    hY_ne hY_closed hO_X hg_cont hlb).1
  ⟨hO_X, hv_cont, hv_sm, fun x₀ hx₀ ↦
    isGradientConsistentAt_entropicUnboundedValueFun_of_hasGradientAt
      hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀
      hO_X hx₀ Subset.rfl (hgrad_unif x₀ hx₀) (hdom x₀ hx₀) (hgrad_dom x₀ hx₀)
      hgrad hgx_cont⟩

/-- Domain-level gradient consistency of `entropicUnboundedValueFun ν Yμ gμ` on open convex `O_X`
in the `ρ`-weakly concave case. -/
theorem isGradientConsistentOn_entropicUnboundedValueFun_of_isWeaklyConcaveOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ρ : ℝ}
    (hO_X : IsOpen O_X) (hO_X_conv : Convex ℝ O_X) (hO_Y : IsOpen O_Y) (hY_ne : Y.Nonempty)
    (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y) (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hdom : ∀ x₀ ∈ O_X, HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : ∀ x₀ ∈ O_X, HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hwc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConcaveOn ρ O_X
      (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) :=
  have hv_sm := isSmoothApproxFamilyOn_entropicUnboundedValueFun
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb
  have hv_cont := (continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn
    hY_ne hY_closed hO_X hg_cont hlb).1
  ⟨hO_X, hv_cont, hv_sm, fun x₀ hx₀ ↦
    isGradientConsistentAt_entropicUnboundedValueFun_of_isWeaklyConcaveOn
      hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀
      hO_X hO_X_conv hx₀ Subset.rfl (hgrad_unif x₀ hx₀) (hdom x₀ hx₀) (hgrad_dom x₀ hx₀) hwc⟩

/-- Domain-level gradient consistency of `entropicUnboundedValueFun ν Yμ gμ` on `O_X` in the
jointly convex case (`\label{cor:gradconsistency_integral_noncompact}`, using explicit
`Convex ℝ Y` from the Section 1 standing hypothesis). -/
theorem isGradientConsistentOn_entropicUnboundedValueFun_of_convexOn {E F : Type*}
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
    (hlb : IsLevelBoundedOn Y g)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hdom : ∀ x₀ ∈ O_X, HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : ∀ x₀ ∈ O_X, HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hpart : ∀ x₀ ∈ O_X, ∀ y ∈ bilevelArgminSet Y g x₀, ∀ ζ : WithLp 2 (E × F),
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y)) ↔
        ζ.fst ∈ partialClarkeGradX g x₀ y ∧ ζ.snd ∈ partialClarkeGradY g x₀ y) :
    IsGradientConsistentOn O_X (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) :=
  have hg_cont : Continuous g := hg_conv.locallyLipschitz.continuous
  have hv_sm := isSmoothApproxFamilyOn_entropicUnboundedValueFun
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont.continuousOn hunif hlb
  have hv_cont := (continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn
    hY_ne hY_closed hO_X hg_cont.continuousOn hlb).1
  ⟨hO_X, hv_cont, hv_sm, fun x₀ hx₀ ↦
    isGradientConsistentAt_entropicUnboundedValueFun_of_convexOn
      hO_X hO_Y hY_ne hY_closed hY_conv hYO hexh hYμ_supp hν hvol hsm hunif hlb hx₀
      (hgrad_unif x₀ hx₀) (hdom x₀ hx₀) (hgrad_dom x₀ hx₀) hg_conv (hpart x₀ hx₀)⟩

end UnboundedGradConsistencyOn

/-! ### 2. End-to-End Smoothed Bilevel Stationarity Convergence -/

section EndToEndBilevelConvergence

/-- **End-to-end smoothed bilevel convergence for compact entropic regularization under bounded
multipliers**: combines `isGradientConsistentOn_entropicCompactValueFun_of_hasGradientAt` with
`isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded` to deduce `IsVFPStationaryAt` at any cluster
point `z₀` of approximate smoothed KKT iterates. -/
theorem isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_bounded {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {X O_X : Set E} {O_Y Y : Set F}
    {f g : WithLp 2 (E × F) → ℝ} {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E} {ε : ℝ}
    (hX_closed : IsClosed X) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hf_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) f fμ)
    (hg_sm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ Y))
    {z₀ : WithLp 2 (E × F)} (hz₀_X : z₀.fst ∈ O_X) (hz₀_Y : z₀.snd ∈ O_Y)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℕ → ℝ}
    (hkkt : ∀ k, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicCompactValueFun ν Y gμ) ε
      (μ k) (z k) (lam k) (ε₁ k) (ε₂ k) (ε₃ k))
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (hε₃ : Tendsto ε₃ atTop (𝓝 0))
    (hlam_bdd : Bornology.IsBounded (Set.range lam)) (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  have hv_gc := isGradientConsistentOn_entropicCompactValueFun_of_hasGradientAt
    hO_X hO_Y hY_comp hYO hY_supp hν hg_sm hg_cont hunif hgrad_unif hgrad hgx_cont
  exact isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded hX_closed hY_comp.isClosed
    hf_gc hg_gc hv_gc (mem_prodLpSet_iff.2 ⟨hz₀_X, hz₀_Y⟩) hz₀_X
    hf_lip hg_lip hv_lip hμ_pos hμ_lim hkkt hε₁ hε₂ hε₃ hlam_bdd hz₀

/-- **End-to-end smoothed bilevel convergence for compact entropic regularization under
`ENNAMCQ`**: combines `isGradientConsistentOn_entropicCompactValueFun_of_hasGradientAt` with
`isVFPStationaryAt_of_approxSmoothedVFPKKT_ennamcq` to deduce `IsVFPStationaryAt` at any cluster
point `z₀` satisfying `SatisfiesVFPsENNAMCQAt`. -/
theorem isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_ennamcq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {X O_X : Set E} {O_Y Y : Set F}
    {f g : WithLp 2 (E × F) → ℝ} {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E} {ε : ℝ}
    (hX_closed : IsClosed X) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_comp : IsCompact Y) (hYO : Y ⊆ O_Y)
    (hY_supp : HasFullMeasureSupport ν Y) (hν : ν Y ≠ ⊤)
    (hf_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) f fμ)
    (hg_sm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ Y))
    {z₀ : WithLp 2 (E × F)} (hz₀_X : z₀.fst ∈ O_X) (hz₀_Y : z₀.snd ∈ O_Y)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hcq : SatisfiesVFPsENNAMCQAt X Y g ε z₀)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℕ → ℝ}
    (hkkt : ∀ k, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicCompactValueFun ν Y gμ) ε
      (μ k) (z k) (lam k) (ε₁ k) (ε₂ k) (ε₃ k))
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (hε₃ : Tendsto ε₃ atTop (𝓝 0))
    (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  have hv_gc := isGradientConsistentOn_entropicCompactValueFun_of_hasGradientAt
    hO_X hO_Y hY_comp hYO hY_supp hν hg_sm hg_cont hunif hgrad_unif hgrad hgx_cont
  exact isVFPStationaryAt_of_approxSmoothedVFPKKT_ennamcq hX_closed hY_comp.isClosed
    hf_gc hg_gc hv_gc (mem_prodLpSet_iff.2 ⟨hz₀_X, hz₀_Y⟩) hz₀_X
    hf_lip hg_lip hv_lip hcq hμ_pos hμ_lim hkkt hε₁ hε₂ hε₃ hz₀

/-- **End-to-end smoothed bilevel convergence for unbounded entropic regularization under bounded
multipliers**: combines `isGradientConsistentOn_entropicUnboundedValueFun_of_hasGradientAt` with
`isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded` to deduce `IsVFPStationaryAt` at any cluster
point `z₀` of approximate smoothed KKT iterates. -/
theorem isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicUnbounded_bounded {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {X O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {f g : WithLp 2 (E × F) → ℝ}
    {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E} {ε : ℝ}
    (hX_closed : IsClosed X) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hf_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) f fμ)
    (hg_sm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hdom : ∀ x₀ ∈ O_X, HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : ∀ x₀ ∈ O_X, HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ Y))
    {z₀ : WithLp 2 (E × F)} (hz₀_X : z₀.fst ∈ O_X) (hz₀_Y : z₀.snd ∈ O_Y)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℕ → ℝ}
    (hkkt : ∀ k, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicUnboundedValueFun ν Yμ gμ) ε
      (μ k) (z k) (lam k) (ε₁ k) (ε₂ k) (ε₃ k))
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (hε₃ : Tendsto ε₃ atTop (𝓝 0))
    (hlam_bdd : Bornology.IsBounded (Set.range lam)) (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  have hv_gc := isGradientConsistentOn_entropicUnboundedValueFun_of_hasGradientAt
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hg_sm hg_cont hunif hlb
    hgrad_unif hdom hgrad_dom hgrad hgx_cont
  exact isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded hX_closed hY_closed
    hf_gc hg_gc hv_gc (mem_prodLpSet_iff.2 ⟨hz₀_X, hz₀_Y⟩) hz₀_X
    hf_lip hg_lip hv_lip hμ_pos hμ_lim hkkt hε₁ hε₂ hε₃ hlam_bdd hz₀

/-- **End-to-end smoothed bilevel convergence for unbounded entropic regularization under
`ENNAMCQ`**: combines `isGradientConsistentOn_entropicUnboundedValueFun_of_hasGradientAt` with
`isVFPStationaryAt_of_approxSmoothedVFPKKT_ennamcq` to deduce `IsVFPStationaryAt` at any cluster
point `z₀` satisfying `SatisfiesVFPsENNAMCQAt`. -/
theorem isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicUnbounded_ennamcq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {X O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {f g : WithLp 2 (E × F) → ℝ}
    {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {gx : E → F → E} {ε : ℝ}
    (hX_closed : IsClosed X) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hf_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) f fμ)
    (hg_sm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g)
    (hgrad_unif : IsUniformPartialGradConsistentOn O_X Y g gμ)
    (hdom : ∀ x₀ ∈ O_X, HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad_dom : ∀ x₀ ∈ O_X, HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hgrad : ∀ x ∈ O_X, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (O_X ×ˢ Y))
    {z₀ : WithLp 2 (E × F)} (hz₀_X : z₀.fst ∈ O_X) (hz₀_Y : z₀.snd ∈ O_Y)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hcq : SatisfiesVFPsENNAMCQAt X Y g ε z₀)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℕ → ℝ}
    (hkkt : ∀ k, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicUnboundedValueFun ν Yμ gμ) ε
      (μ k) (z k) (lam k) (ε₁ k) (ε₂ k) (ε₃ k))
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (hε₃ : Tendsto ε₃ atTop (𝓝 0))
    (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  have hv_gc := isGradientConsistentOn_entropicUnboundedValueFun_of_hasGradientAt
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hg_sm hg_cont hunif hlb
    hgrad_unif hdom hgrad_dom hgrad hgx_cont
  exact isVFPStationaryAt_of_approxSmoothedVFPKKT_ennamcq hX_closed hY_closed
    hf_gc hg_gc hv_gc (mem_prodLpSet_iff.2 ⟨hz₀_X, hz₀_Y⟩) hz₀_X
    hf_lip hg_lip hv_lip hcq hμ_pos hμ_lim hkkt hε₁ hε₂ hε₃ hz₀

end EndToEndBilevelConvergence

end Papers.arxiv_2401_17852
