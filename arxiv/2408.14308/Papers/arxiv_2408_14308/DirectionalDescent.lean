module

/- Source paper attribution (adapted work):
   Adapted from: Andrew J. Young, "Directional descent", arXiv:2408.14308
   (2025-09-18 revision), https://arxiv.org/abs/2408.14308. Copyright (c) 2024-2025
   Andrew J. Young, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2408_14308.LowerConvexEnvelope
public import Papers.arxiv_2408_14308.OptimalDirection

/-!
# Subgradient Characterization at Convexity Points and the Directional Descent Algorithm

This module establishes the equivalence between subgradient existence and points of convexity at
interior points of the effective domain, synthesizes the global-minimizer and subgradient properties
for Lipschitz objectives over compact effective domains, and formalizes the two-stage directional
descent algorithm together with its constrained-ball analysis, Lipschitz iteration complexity, and
two-dimensional counterexample and non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2408_14308.mem_convexityPoints_of_nonempty_subdifferential`,
  `Papers.arxiv_2408_14308.mem_convexityPoints_of_nonempty_subdifferential_euclidean`,
  `Papers.arxiv_2408_14308.nonempty_subdifferential_of_mem_convexityPoints`,
  `Papers.arxiv_2408_14308.nonempty_subdifferential_of_mem_convexityPoints_euclidean`: subgradient
  existence implies convexity at the point, and conversely at interior points of the effective
  domain
  when the lower convex envelope is proper.
* `Papers.arxiv_2408_14308.lowerSemicontinuous_of_isClosed_dom_of_continuousOn_toReal`,
  `Papers.arxiv_2408_14308.lowerSemicontinuous_of_isClosed_dom_of_lipschitzOnWith`,
  `Papers.arxiv_2408_14308.lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith`,
  `Papers.arxiv_2408_14308.isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz`,
  `Papers.arxiv_2408_14308.isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz_euclidean`,
  `Papers.arxiv_2408_14308.nonempty_subdifferential_of_isCompact_lipschitz`,
  `Papers.arxiv_2408_14308.nonempty_subdifferential_of_isCompact_lipschitz_euclidean`: lower
  semicontinuity, envelope unique-minimizer preservation, and interior subgradient existence for
  functions that are `K`-Lipschitz on a compact effective domain.
* `Papers.arxiv_2408_14308.stageOne_unique_min_of_norm_sub_le`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_of_norm_sub_le_euclidean`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_of_finrank_le_one`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_fin_one`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_of_finrank_le_one_of_isCompact_lipschitz`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_of_isRadiallySymmetricAt`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_of_isRadiallySymmetricAt_euclidean`,
  `Papers.arxiv_2408_14308.stageOne_unique_min_of_isRadiallySymmetricAt_of_isCompact_lipschitz`:
  Stage 1 constrained closed-ball minimization in the large-radius regime `‖xStar - x₀‖ ≤ δ` and in
  the small-radius regime `0 ≤ δ ≤ ‖xStar - x₀‖` (unconditionally in dimension at most `1` and under
  radial symmetry of `erealLowerEnvelope f` about `xStar` in arbitrary dimension).
* `Papers.arxiv_2408_14308.compactAnisotropicQuad2D`,
  `Papers.arxiv_2408_14308.isCompact_dom_compactAnisotropicQuad2D`,
  `Papers.arxiv_2408_14308.lipschitzOnWith_compactAnisotropicQuad2D`,
  `Papers.arxiv_2408_14308.exists_lipschitzOnWith_compactAnisotropicQuad2D`,
  `Papers.arxiv_2408_14308.isUniqueGlobalMin_compactAnisotropicQuad2D`,
  `Papers.arxiv_2408_14308.exists_stageOne_counterexample_compactAnisotropicQuad2D`: compact-domain
  Lipschitz two-dimensional counterexample showing that `δ • optimalUnitDir x₀ xStar` need not
  solve the Stage 1 ball problem in dimension `n ≥ 2` without radial symmetry.
* `Papers.arxiv_2408_14308.directionalDescentStep`,
  `Papers.arxiv_2408_14308.lipschitz_directional_step_sub_le`,
  `Papers.arxiv_2408_14308.lipschitz_directional_step_le`,
  `Papers.arxiv_2408_14308.lipschitz_directional_floor_sub_le`,
  `Papers.arxiv_2408_14308.lipschitz_directional_floor_le`,
  `Papers.arxiv_2408_14308.lipschitz_directional_floor_sub_le_euclidean`,
  `Papers.arxiv_2408_14308.lipschitz_directionalDescentStep_floor_sub_le`,
  `Papers.arxiv_2408_14308.lipschitz_directional_eps_optimal`,
  `Papers.arxiv_2408_14308.lipschitz_directional_eps_optimal_le`: Stage 2 incrementation step,
  general step-`m` and floor-step Lipschitz error bounds, and `O(1 / ε)` iteration complexity.
* `Papers.arxiv_2408_14308.radialPiecewiseProfile`, `Papers.arxiv_2408_14308.radialPiecewiseBowl2D`,
  `Papers.arxiv_2408_14308.erealLowerEnvelope_radialPiecewiseBowl2D`,
  `Papers.arxiv_2408_14308.nonempty_interior_convexityPoints_radialPiecewiseBowl2D`,
  `Papers.arxiv_2408_14308.stageOne_and_stageTwo_witness_radialPiecewiseBowl2D`: non-convex
  two-dimensional compact-domain `3`-Lipschitz witness whose convexity points have nonempty interior
  in the effective domain and on which both stages of directional descent succeed from a strictly
  non-convex initial point.

## Source correspondence

Adapted from Andrew J. Young, *Directional descent*, `arXiv:2408.14308` (`2025-09-18` revision):
* Section 1 (line 43): `radialPiecewiseBowl2D`,
  `nonempty_interior_convexityPoints_radialPiecewiseBowl2D`,
  `stageOne_and_stageTwo_witness_radialPiecewiseBowl2D`.
* Section 3.2, Lemma 4 (lines 159–205):
  * Part (i) (line 163): `mem_convexityPoints_of_nonempty_subdifferential`,
    `mem_convexityPoints_of_nonempty_subdifferential_euclidean`.
  * Part (ii) (line 165): `nonempty_subdifferential_of_mem_convexityPoints`,
    `nonempty_subdifferential_of_mem_convexityPoints_euclidean`.
* Section 4 (lines 339–346):
  `lowerSemicontinuous_of_isClosed_dom_of_continuousOn_toReal`,
  `lowerSemicontinuous_of_isClosed_dom_of_lipschitzOnWith`,
  `lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith`,
  `isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz`,
  `isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz_euclidean`,
  `nonempty_subdifferential_of_isCompact_lipschitz`,
  `nonempty_subdifferential_of_isCompact_lipschitz_euclidean`.
* Section 4.1, Algorithm 7 (`Directional descent`, lines 352–370):
  * Stage 1 large-radius regime (line 368): `stageOne_unique_min_of_norm_sub_le`,
    `stageOne_unique_min_of_norm_sub_le_euclidean`.
  * Stage 1 small-radius regime (line 369): `stageOne_unique_min_of_finrank_le_one`,
    `stageOne_unique_min_fin_one`,
    `stageOne_unique_min_of_finrank_le_one_of_isCompact_lipschitz`,
    `stageOne_unique_min_of_isRadiallySymmetricAt`,
    `stageOne_unique_min_of_isRadiallySymmetricAt_euclidean`,
    `stageOne_unique_min_of_isRadiallySymmetricAt_of_isCompact_lipschitz`, and two-dimensional
    counterexample `compactAnisotropicQuad2D`,
    `exists_stageOne_counterexample_compactAnisotropicQuad2D`.
  * Stage 2 incrementation and Lipschitz complexity bounds (lines 361–383):
    `directionalDescentStep`, `lipschitz_directional_step_sub_le`,
    `lipschitz_directional_step_le`, `lipschitz_directional_floor_sub_le`,
    `lipschitz_directional_floor_le`, `lipschitz_directional_floor_sub_le_euclidean`,
    `lipschitz_directionalDescentStep_floor_sub_le`, `lipschitz_directional_eps_optimal`,
    `lipschitz_directional_eps_optimal_le`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2408_14308

/-! ### Subgradients and Points of Convexity -/

section SubgradientsAndConvexityPoints

/-- If `f : E → EReal` has a subgradient at `z` with respect to a bilinear pairing `B`, then `f` is
convex at `z` (`z ∈ convexityPoints f`). -/
theorem mem_convexityPoints_of_nonempty_subdifferential
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {z : E}
    (hsub : (TauCeti.subdifferential B f z).Nonempty) :
    z ∈ convexityPoints f := by
  obtain ⟨g, hg⟩ := hsub
  have hbot : ∀ x, f x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential B hg
  have hfz : (((f z).toReal : ℝ) : EReal) = f z :=
    EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential B hg)
      (TauCeti.ne_bot_of_mem_subdifferential B hg)
  rw [mem_convexityPoints_iff_eq_erealLowerEnvelope hbot]
  refine le_antisymm ?_ (erealLowerEnvelope_le_self f z)
  let h : E → EReal := fun x ↦ (((f z).toReal + B (x - z) g : ℝ) : EReal)
  have hle : h ≤ f := fun x ↦ by
    dsimp only [h]
    rw [EReal.coe_add, hfz]
    exact TauCeti.add_le_of_mem_subdifferential B hg x
  have hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, h, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp₁ hp₂ ⊢
    have hlin : a • x₁ + b • x₂ - z = a • (x₁ - z) + b • (x₂ - z) := by
      calc
        a • x₁ + b • x₂ - z = a • x₁ + b • x₂ - (a + b) • z := by rw [hab, one_smul]
        _ = a • (x₁ - z) + b • (x₂ - z) := by simp only [add_smul, smul_sub]; abel
    have hB : B (a • x₁ + b • x₂ - z) g = a * B (x₁ - z) g + b * B (x₂ - z) g := by
      rw [hlin, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : a * ((f z).toReal + B (x₁ - z) g) ≤ a * r₁ := mul_le_mul_of_nonneg_left hp₁ ha
    have h2 : b * ((f z).toReal + B (x₂ - z) g) ≤ b * r₂ := mul_le_mul_of_nonneg_left hp₂ hb
    have hsum : a * (f z).toReal + b * (f z).toReal = (f z).toReal := by
      rw [← add_mul, hab, one_mul]
    rw [hB]
    linarith
  calc
    f z = h z := by simp [h, hfz]
    _ ≤ erealLowerEnvelope f z := le_erealLowerEnvelope_of_convex_epigraph hconv hle z

/-- Euclidean specialization of `mem_convexityPoints_of_nonempty_subdifferential`: on
`EuclideanSpace ℝ (Fin n)`, if `f` has an inner-product subgradient at `z`, then `z` is a point of
convexity of `f`. -/
theorem mem_convexityPoints_of_nonempty_subdifferential_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {z : EuclideanSpace ℝ (Fin n)}
    (hsub : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f z).Nonempty) :
    z ∈ convexityPoints f :=
  mem_convexityPoints_of_nonempty_subdifferential hsub

/-- On a finite-dimensional real inner product space, if `f : E → EReal` never takes `⊥`, its lower
convex envelope `erealLowerEnvelope f` is proper, `z` lies in the interior of the effective domain
`{x | f x ≠ ⊤}`, and `f` is convex at `z`, then `f` has a subgradient at `z`. -/
theorem nonempty_subdifferential_of_mem_convexityPoints
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hprop : IsProperEReal (erealLowerEnvelope f))
    {z : E} (hz_int : z ∈ interior {x | f x ≠ ⊤}) (hz_conv : z ∈ convexityPoints f) :
    (TauCeti.subdifferential (innerₗ E) f z).Nonempty := by
  have hz_env : z ∈ interior {x | erealLowerEnvelope f x ≠ ⊤} := by
    rw [setOf_erealLowerEnvelope_ne_top hbot]
    exact interior_mono (subset_convexHull ℝ {x | f x ≠ ⊤}) hz_int
  obtain ⟨g, hg⟩ :=
    (nonempty_and_isCompact_subdifferential_of_mem_interior
      (convex_epigraph_erealLowerEnvelope f) hprop.ne_bot hz_env).1
  refine ⟨g, ?_⟩
  rw [TauCeti.mem_subdifferential_iff] at hg ⊢
  rw [(mem_convexityPoints_iff_eq_erealLowerEnvelope hbot).mp hz_conv]
  exact ⟨hg.1, hg.2.1, fun x' ↦ (hg.2.2 x').trans (erealLowerEnvelope_le_self f x')⟩

/-- Euclidean specialization of `nonempty_subdifferential_of_mem_convexityPoints`: on
`EuclideanSpace ℝ (Fin n)`, if `f` never takes `⊥`, `erealLowerEnvelope f` is proper,
`z ∈ interior {x | f x ≠ ⊤}`, and `z ∈ convexityPoints f`, then `f` has a subgradient at `z`. -/
theorem nonempty_subdifferential_of_mem_convexityPoints_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hprop : IsProperEReal (erealLowerEnvelope f)) {z : EuclideanSpace ℝ (Fin n)}
    (hz_int : z ∈ interior {x | f x ≠ ⊤}) (hz_conv : z ∈ convexityPoints f) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f z).Nonempty :=
  nonempty_subdifferential_of_mem_convexityPoints hbot hprop hz_int hz_conv

end SubgradientsAndConvexityPoints

/-! ### Compact-Domain Lipschitz Synthesis -/

section CompactLipschitzSynthesis

/-- If `f : E → EReal` never takes `⊥`, has closed effective domain `{x | f x ≠ ⊤}`, and its real
representative `x ↦ (f x).toReal` is continuous on `{x | f x ≠ ⊤}`, then `f` is lower
semicontinuous. -/
theorem lowerSemicontinuous_of_isClosed_dom_of_continuousOn_toReal
    {E : Type*} [TopologicalSpace E] {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hclosed : IsClosed {x | f x ≠ ⊤})
    (hcont : ContinuousOn (fun x ↦ (f x).toReal) {x | f x ≠ ⊤}) :
    LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    rw [show f ⁻¹' Set.Iic (⊥ : EReal) = ∅ by ext x; simp [hbot x]]
    exact isClosed_empty
  | top =>
    rw [show f ⁻¹' Set.Iic (⊤ : EReal) = Set.univ by ext x; simp]
    exact isClosed_univ
  | coe r =>
    have heq : f ⁻¹' Set.Iic (r : EReal) =
        {x | f x ≠ ⊤} ∩ (fun x ↦ (f x).toReal) ⁻¹' Set.Iic r := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hle ↦ ?_, fun ⟨htop, hle⟩ ↦ ?_⟩
      · have htop : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
        rw [← EReal.coe_toReal htop (hbot x), EReal.coe_le_coe_iff] at hle
        exact ⟨htop, hle⟩
      · rwa [← EReal.coe_toReal htop (hbot x), EReal.coe_le_coe_iff]
    rw [heq]
    exact hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic

/-- On a pseudometric space, if `f : E → EReal` never takes `⊥`, has closed effective domain
`{x | f x ≠ ⊤}`, and `x ↦ (f x).toReal` is `K`-Lipschitz on `{x | f x ≠ ⊤}`, then `f` is lower
semicontinuous. -/
theorem lowerSemicontinuous_of_isClosed_dom_of_lipschitzOnWith
    {E : Type*} [PseudoMetricSpace E] {f : E → EReal} {K : NNReal} (hbot : ∀ x, f x ≠ ⊥)
    (hclosed : IsClosed {x | f x ≠ ⊤})
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤}) :
    LowerSemicontinuous f :=
  lowerSemicontinuous_of_isClosed_dom_of_continuousOn_toReal hbot hclosed hlip.continuousOn

/-- On a metric space, if `f : E → EReal` never takes `⊥`, has compact effective domain
`{x | f x ≠ ⊤}`, and `x ↦ (f x).toReal` is `K`-Lipschitz on `{x | f x ≠ ⊤}`, then `f` is lower
semicontinuous. -/
theorem lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith
    {E : Type*} [MetricSpace E] {f : E → EReal} {K : NNReal} (hbot : ∀ x, f x ≠ ⊥)
    (hcpt : IsCompact {x | f x ≠ ⊤})
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤}) :
    LowerSemicontinuous f :=
  lowerSemicontinuous_of_isClosed_dom_of_lipschitzOnWith hbot hcpt.isClosed hlip

/-- On a finite-dimensional real normed space, if `f : E → EReal` never takes `⊥`, has compact
effective domain `{x | f x ≠ ⊤}`, is `K`-Lipschitz on `{x | f x ≠ ⊤}`, and has unique global
minimizer `xStar`, then `erealLowerEnvelope f` has the same unique global minimizer `xStar`. -/
theorem isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {K : NNReal} {xStar : E}
    (hbot : ∀ x, f x ≠ ⊥) (hcpt : IsCompact {x | f x ≠ ⊤})
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    (hmin : IsUniqueGlobalMin f xStar) :
    IsUniqueGlobalMin (erealLowerEnvelope f) xStar :=
  isUniqueGlobalMin_erealLowerEnvelope hbot
    (lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith hbot hcpt hlip) hcpt.isBounded hmin

/-- Euclidean specialization of `isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz`: on
`EuclideanSpace ℝ (Fin n)`, if `f` never takes `⊥`, has compact effective domain, is `K`-Lipschitz
on its effective domain, and has unique global minimizer `xStar`, then `erealLowerEnvelope f` has
the same unique global minimizer `xStar`. -/
theorem isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {K : NNReal} {xStar : EuclideanSpace ℝ (Fin n)}
    (hbot : ∀ x, f x ≠ ⊥) (hcpt : IsCompact {x | f x ≠ ⊤})
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    (hmin : IsUniqueGlobalMin f xStar) :
    IsUniqueGlobalMin (erealLowerEnvelope f) xStar :=
  isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz hbot hcpt hlip hmin

/-- On a finite-dimensional real inner product space, if `f : E → EReal` never takes `⊥`, has
compact effective domain `{y | f y ≠ ⊤}`, is `K`-Lipschitz on `{y | f y ≠ ⊤}`, and has unique global
minimizer `xStar`, then `f` has a subgradient at every point
`x ∈ convexityPoints f ∩ interior {y | f y ≠ ⊤}`. -/
theorem nonempty_subdifferential_of_isCompact_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {K : NNReal} {xStar : E}
    (hbot : ∀ y, f y ≠ ⊥) (hcpt : IsCompact {y | f y ≠ ⊤})
    (hlip : LipschitzOnWith K (fun y ↦ (f y).toReal) {y | f y ≠ ⊤})
    (hmin : IsUniqueGlobalMin f xStar)
    {x : E} (hx : x ∈ convexityPoints f ∩ interior {y | f y ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ E) f x).Nonempty := by
  have hmin_env :=
    isUniqueGlobalMin_erealLowerEnvelope_of_isCompact_lipschitz hbot hcpt hlip hmin
  have henx_top : erealLowerEnvelope f x ≠ ⊤ :=
    ne_top_of_le_ne_top (interior_subset hx.2) (erealLowerEnvelope_le_self f x)
  have henStar_eq : erealLowerEnvelope f xStar = f xStar :=
    erealLowerEnvelope_eq_of_isMinOn_univ hmin.isMinOn
  have hprop : IsProperEReal (erealLowerEnvelope f) := by
    rw [isProperEReal_iff]
    refine ⟨fun y hy ↦ hbot xStar ?_, ⟨x, henx_top⟩⟩
    have hle : erealLowerEnvelope f xStar ≤ erealLowerEnvelope f y :=
      hmin_env.isMinOn (Set.mem_univ y)
    rw [henStar_eq, hy] at hle
    exact le_bot_iff.mp hle
  exact nonempty_subdifferential_of_mem_convexityPoints hbot hprop hx.2 hx.1

/-- Euclidean specialization of `nonempty_subdifferential_of_isCompact_lipschitz`: on
`EuclideanSpace ℝ (Fin n)`, if `f` never takes `⊥`, has compact effective domain, is `K`-Lipschitz
on its effective domain, and has unique global minimizer `xStar`, then `f` has a subgradient at
every `x ∈ convexityPoints f ∩ interior {y | f y ≠ ⊤}`. -/
theorem nonempty_subdifferential_of_isCompact_lipschitz_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {K : NNReal} {xStar : EuclideanSpace ℝ (Fin n)}
    (hbot : ∀ y, f y ≠ ⊥) (hcpt : IsCompact {y | f y ≠ ⊤})
    (hlip : LipschitzOnWith K (fun y ↦ (f y).toReal) {y | f y ≠ ⊤})
    (hmin : IsUniqueGlobalMin f xStar)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexityPoints f ∩ interior {y | f y ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x).Nonempty :=
  nonempty_subdifferential_of_isCompact_lipschitz hbot hcpt hlip hmin hx

end CompactLipschitzSynthesis

/-! ### Stage 1: Constrained Closed-Ball Minimization -/

section StageOne

/-- In the large-radius regime `‖xStar - x₀‖ ≤ δ` on any seminormed group, if `xStar` is the unique
global minimizer of `f`, then `xStar - x₀` lies in `Metric.closedBall 0 δ` and is the strict unique
minimizer of `d ↦ f (x₀ + d)` over `Metric.closedBall 0 δ`. -/
theorem stageOne_unique_min_of_norm_sub_le
    {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal} {xStar x₀ : E} {δ : ℝ}
    (hmin : IsUniqueGlobalMin f xStar) (hδ : ‖xStar - x₀‖ ≤ δ) :
    xStar - x₀ ∈ Metric.closedBall (0 : E) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall (0 : E) δ) (xStar - x₀) ∧
      ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ xStar - x₀ →
        f (x₀ + (xStar - x₀)) < f (x₀ + d) := by
  refine ⟨by simpa [Metric.mem_closedBall] using hδ, fun d _ ↦ ?_, fun d _ hd_ne ↦ ?_⟩
  · simpa [add_sub_cancel] using hmin.isMinOn (Set.mem_univ (x₀ + d))
  · rw [add_sub_cancel]
    exact hmin.lt_of_ne fun heq ↦ hd_ne (by rw [← heq, add_sub_cancel_left])

/-- Euclidean specialization of `stageOne_unique_min_of_norm_sub_le`: when `‖xStar - x₀‖ ≤ δ` on
`EuclideanSpace ℝ (Fin n)`, `xStar - x₀` is the strict unique minimizer of `d ↦ f (x₀ + d)` over
`Metric.closedBall 0 δ`. -/
theorem stageOne_unique_min_of_norm_sub_le_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {xStar x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hmin : IsUniqueGlobalMin f xStar) (hδ : ‖xStar - x₀‖ ≤ δ) :
    xStar - x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall 0 δ) (xStar - x₀) ∧
      ∀ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ, d ≠ xStar - x₀ →
        f (x₀ + (xStar - x₀)) < f (x₀ + d) :=
  stageOne_unique_min_of_norm_sub_le hmin hδ

private lemma stageOne_unique_min_of_envelope_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {xStar x₀ : E} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hne : x₀ ≠ xStar) (hδ0 : 0 ≤ δ)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f)
    (hlt_env : ∀ d : E, ‖d‖ ≤ δ → d ≠ δ • optimalUnitDir x₀ xStar →
      erealLowerEnvelope f (x₀ + δ • optimalUnitDir x₀ xStar) < erealLowerEnvelope f (x₀ + d)) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : E) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall (0 : E) δ)
        (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ δ • optimalUnitDir x₀ xStar →
        f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) := by
  have hmem : δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : E) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul_optimalUnitDir hδ0 hne]
  have hstrict : ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ δ • optimalUnitDir x₀ xStar →
      f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) := fun d hd hd_ne ↦ by
    have hd_norm : ‖d‖ ≤ δ := by simpa [Metric.mem_closedBall] using hd
    rw [(mem_convexityPoints_iff_eq_erealLowerEnvelope hbot).mp hconv]
    exact (hlt_env d hd_norm hd_ne).trans_le (erealLowerEnvelope_le_self f (x₀ + d))
  refine ⟨hmem, fun d hd ↦ ?_, hstrict⟩
  change f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d)
  by_cases hd_eq : d = δ • optimalUnitDir x₀ xStar
  · rw [hd_eq]
  · exact (hstrict d hd hd_eq).le

/-- In a real normed vector space of dimension at most `1`, if `f : E → EReal` never takes `⊥`, is
lower semicontinuous, has bounded effective domain, and has unique global minimizer `xStar`, then
for every `x₀ ≠ xStar` with `f x₀ ≠ ⊤` and `0 ≤ δ ≤ ‖xStar - x₀‖` such that
`x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f`, the step `δ • optimalUnitDir x₀ xStar` is
the strict unique minimizer of `d ↦ f (x₀ + d)` over `Metric.closedBall 0 δ`. -/
theorem stageOne_unique_min_of_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) {f : E → EReal} {xStar x₀ : E} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x | f x ≠ ⊤}) (hmin : IsUniqueGlobalMin f xStar)
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : E) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall (0 : E) δ)
        (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ δ • optimalUnitDir x₀ xStar →
        f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) := by
  have hmin_env := isUniqueGlobalMin_erealLowerEnvelope hbot hlsc hbdd hmin
  have hprop := isProperEReal_erealLowerEnvelope_of_isMinOn_univ (hbot xStar)
    (ne_top_of_le_ne_top hx₀ (hmin.isMinOn (Set.mem_univ x₀))) hmin.isMinOn
  have hx₀_env := ne_top_of_le_ne_top hx₀ (erealLowerEnvelope_le_self f x₀)
  exact stageOne_unique_min_of_envelope_lt hbot hne hδ0 hconv fun _ hd hd_ne ↦
    lt_along_optimalUnitDir_of_finrank_le_one hdim hprop.ne_bot
      (convex_epigraph_erealLowerEnvelope f)
      (isUniqueGlobalMin_iff_forall_ne_lt.mp hmin_env) hne hx₀_env hd hδ hd_ne

/-- One-dimensional Euclidean specialization of `stageOne_unique_min_of_finrank_le_one`: on
`EuclideanSpace ℝ (Fin 1)`, `δ • optimalUnitDir x₀ xStar` is the strict unique minimizer of
`d ↦ f (x₀ + d)` over `Metric.closedBall 0 δ` whenever `0 ≤ δ ≤ ‖xStar - x₀‖` and
`x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f`. -/
theorem stageOne_unique_min_fin_one
    {f : EuclideanSpace ℝ (Fin 1) → EReal} {xStar x₀ : EuclideanSpace ℝ (Fin 1)} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x | f x ≠ ⊤}) (hmin : IsUniqueGlobalMin f xStar)
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall 0 δ) (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ,
        d ≠ δ • optimalUnitDir x₀ xStar →
          f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) :=
  stageOne_unique_min_of_finrank_le_one (by simp) hbot hlsc hbdd hmin hne hx₀ hδ0 hδ hconv

/-- Compact-domain Lipschitz specialization of `stageOne_unique_min_of_finrank_le_one` in dimension
at most `1`. -/
theorem stageOne_unique_min_of_finrank_le_one_of_isCompact_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) {f : E → EReal} {K : NNReal} {xStar x₀ : E} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hcpt : IsCompact {x | f x ≠ ⊤})
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    (hmin : IsUniqueGlobalMin f xStar) (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : E) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall (0 : E) δ)
        (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ δ • optimalUnitDir x₀ xStar →
        f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) :=
  stageOne_unique_min_of_finrank_le_one hdim hbot
    (lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith hbot hcpt hlip)
    hcpt.isBounded hmin hne hx₀ hδ0 hδ hconv

/-- On a finite-dimensional real inner product space, if `f : E → EReal` never takes `⊥`, is lower
semicontinuous, has bounded effective domain, has unique global minimizer `xStar`, and its lower
convex envelope `erealLowerEnvelope f` is radially symmetric about `xStar`, then for every
`x₀ ≠ xStar` with `f x₀ ≠ ⊤` and `0 ≤ δ ≤ ‖xStar - x₀‖` such that
`x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f`, `δ • optimalUnitDir x₀ xStar` is the strict
unique minimizer of `d ↦ f (x₀ + d)` over `Metric.closedBall 0 δ`. -/
theorem stageOne_unique_min_of_isRadiallySymmetricAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {xStar x₀ : E} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x | f x ≠ ⊤}) (hmin : IsUniqueGlobalMin f xStar)
    (hrad : IsRadiallySymmetricAt (erealLowerEnvelope f) xStar)
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : E) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall (0 : E) δ)
        (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ δ • optimalUnitDir x₀ xStar →
        f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) := by
  have hmin_env := isUniqueGlobalMin_erealLowerEnvelope hbot hlsc hbdd hmin
  have hprop := isProperEReal_erealLowerEnvelope_of_isMinOn_univ (hbot xStar)
    (ne_top_of_le_ne_top hx₀ (hmin.isMinOn (Set.mem_univ x₀))) hmin.isMinOn
  have hx₀_env := ne_top_of_le_ne_top hx₀ (erealLowerEnvelope_le_self f x₀)
  exact stageOne_unique_min_of_envelope_lt hbot hne hδ0 hconv fun _ hd hd_ne ↦
    lt_along_optimalUnitDir_of_isRadiallySymmetricAt hprop.ne_bot
      (convex_epigraph_erealLowerEnvelope f)
      (isUniqueGlobalMin_iff_forall_ne_lt.mp hmin_env) hrad hne hx₀_env hd hδ hd_ne

/-- Euclidean specialization of `stageOne_unique_min_of_isRadiallySymmetricAt`: on
`EuclideanSpace ℝ (Fin n)`, when `erealLowerEnvelope f` is radially symmetric about `xStar`,
`δ • optimalUnitDir x₀ xStar` uniquely minimizes `d ↦ f (x₀ + d)` over `Metric.closedBall 0 δ` for
`0 ≤ δ ≤ ‖xStar - x₀‖` whenever `x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f`. -/
theorem stageOne_unique_min_of_isRadiallySymmetricAt_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {xStar x₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x | f x ≠ ⊤}) (hmin : IsUniqueGlobalMin f xStar)
    (hrad : IsRadiallySymmetricAt (erealLowerEnvelope f) xStar)
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall 0 δ) (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ,
        d ≠ δ • optimalUnitDir x₀ xStar →
          f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) :=
  stageOne_unique_min_of_isRadiallySymmetricAt hbot hlsc hbdd hmin hrad hne hx₀ hδ0 hδ hconv

/-- Compact-domain Lipschitz specialization of `stageOne_unique_min_of_isRadiallySymmetricAt` on a
finite-dimensional real inner product space. -/
theorem stageOne_unique_min_of_isRadiallySymmetricAt_of_isCompact_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {K : NNReal} {xStar x₀ : E} {δ : ℝ}
    (hbot : ∀ x, f x ≠ ⊥) (hcpt : IsCompact {x | f x ≠ ⊤})
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    (hmin : IsUniqueGlobalMin f xStar)
    (hrad : IsRadiallySymmetricAt (erealLowerEnvelope f) xStar)
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hconv : x₀ + δ • optimalUnitDir x₀ xStar ∈ convexityPoints f) :
    δ • optimalUnitDir x₀ xStar ∈ Metric.closedBall (0 : E) δ ∧
      IsMinOn (fun d ↦ f (x₀ + d)) (Metric.closedBall (0 : E) δ)
        (δ • optimalUnitDir x₀ xStar) ∧
      ∀ d ∈ Metric.closedBall (0 : E) δ, d ≠ δ • optimalUnitDir x₀ xStar →
        f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) :=
  stageOne_unique_min_of_isRadiallySymmetricAt hbot
    (lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith hbot hcpt hlip)
    hcpt.isBounded hmin hrad hne hx₀ hδ0 hδ hconv

end StageOne

/-! ### Compact-Domain Lipschitz Stage 1 Counterexample in Dimension `2` -/

section StageOneCounterexample2D

private lemma abs_apply_le_norm_fin_two (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |u i| ≤ ‖u‖ := by
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  fin_cases i
  · change u 0 ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2
    linarith [sq_nonneg (u 1)]
  · change u 1 ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2
    linarith [sq_nonneg (u 0)]

/-- Restriction of the anisotropic strictly convex quadratic `anisotropicQuad2D` (`x₀² + 16 x₁²`)
to the compact closed ball `Metric.closedBall 0 2` on `EuclideanSpace ℝ (Fin 2)`, taking the value
`⊤` outside `Metric.closedBall 0 2`. -/
noncomputable def compactAnisotropicQuad2D (x : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 then anisotropicQuad2D x else ⊤

theorem compactAnisotropicQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    compactAnisotropicQuad2D x =
      by classical
        exact if x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 then
          anisotropicQuad2D x
        else ⊤ := by rfl

@[simp]
theorem compactAnisotropicQuad2D_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    compactAnisotropicQuad2D x = anisotropicQuad2D x := by
  classical
  rw [compactAnisotropicQuad2D_def, ite_eq_left hx]

@[simp]
theorem compactAnisotropicQuad2D_of_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    compactAnisotropicQuad2D x = ⊤ := by
  classical
  rw [compactAnisotropicQuad2D_def, ite_eq_right hx]

/-- `compactAnisotropicQuad2D` vanishes at the origin `0`. -/
@[grind =]
theorem compactAnisotropicQuad2D_zero : compactAnisotropicQuad2D 0 = 0 := by
  rw [compactAnisotropicQuad2D_of_mem (Metric.mem_closedBall_self (by norm_num)),
    anisotropicQuad2D_zero]

/-- `compactAnisotropicQuad2D` never takes the value `⊥`. -/
theorem compactAnisotropicQuad2D_ne_bot (x : EuclideanSpace ℝ (Fin 2)) :
    compactAnisotropicQuad2D x ≠ ⊥ := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  · rw [compactAnisotropicQuad2D_of_mem hx]; exact anisotropicQuad2D_ne_bot x
  · rw [compactAnisotropicQuad2D_of_notMem hx]; exact top_ne_bot

/-- The effective domain of `compactAnisotropicQuad2D` is `Metric.closedBall 0 2`. -/
theorem setOf_compactAnisotropicQuad2D_ne_top :
    {x : EuclideanSpace ℝ (Fin 2) | compactAnisotropicQuad2D x ≠ ⊤} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  ext x
  rw [Set.mem_ofPred_eq]
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 <;>
    simp [hx, anisotropicQuad2D_ne_top]

/-- The effective domain of `compactAnisotropicQuad2D` is compact. -/
theorem isCompact_dom_compactAnisotropicQuad2D :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | compactAnisotropicQuad2D x ≠ ⊤} := by
  rw [setOf_compactAnisotropicQuad2D_ne_top]
  exact isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2

/-- The real representative `x ↦ (compactAnisotropicQuad2D x).toReal` is `68`-Lipschitz on the
effective domain `{x | compactAnisotropicQuad2D x ≠ ⊤}`. -/
theorem lipschitzOnWith_compactAnisotropicQuad2D :
    LipschitzOnWith 68 (fun x ↦ (compactAnisotropicQuad2D x).toReal)
      {x : EuclideanSpace ℝ (Fin 2) | compactAnisotropicQuad2D x ≠ ⊤} := by
  rw [setOf_compactAnisotropicQuad2D_ne_top]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [compactAnisotropicQuad2D_of_mem hx, compactAnisotropicQuad2D_of_mem hy,
    anisotropicQuad2D_def, anisotropicQuad2D_def, EReal.toReal_coe, EReal.toReal_coe,
    Real.dist_eq, dist_eq_norm]
  have hx_norm : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hx
  have hy_norm : ‖y‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hy
  have hx0 : |x 0| ≤ 2 := (abs_apply_le_norm_fin_two x 0).trans hx_norm
  have hy0 : |y 0| ≤ 2 := (abs_apply_le_norm_fin_two y 0).trans hy_norm
  have hx1 : |x 1| ≤ 2 := (abs_apply_le_norm_fin_two x 1).trans hx_norm
  have hy1 : |y 1| ≤ 2 := (abs_apply_le_norm_fin_two y 1).trans hy_norm
  have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_apply_le_norm_fin_two (x - y) 0
  have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_apply_le_norm_fin_two (x - y) 1
  have hsum0 : |x 0 + y 0| ≤ 4 := (abs_add_le (x 0) (y 0)).trans (by linarith)
  have hsum1 : |x 1 + y 1| ≤ 4 := (abs_add_le (x 1) (y 1)).trans (by linarith)
  rw [show (x 0 ^ 2 + 16 * x 1 ^ 2) - (y 0 ^ 2 + 16 * y 1 ^ 2) =
    (x 0 + y 0) * (x 0 - y 0) + 16 * ((x 1 + y 1) * (x 1 - y 1)) by ring]
  calc
    |(x 0 + y 0) * (x 0 - y 0) + 16 * ((x 1 + y 1) * (x 1 - y 1))|
        ≤ |(x 0 + y 0) * (x 0 - y 0)| + |16 * ((x 1 + y 1) * (x 1 - y 1))| := abs_add_le _ _
    _ = |x 0 + y 0| * |x 0 - y 0| + 16 * (|x 1 + y 1| * |x 1 - y 1|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), abs_mul]
    _ ≤ 4 * ‖x - y‖ + 16 * (4 * ‖x - y‖) := by gcongr
    _ = ((68 : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- Existential Lipschitz-constant form of `lipschitzOnWith_compactAnisotropicQuad2D`. -/
theorem exists_lipschitzOnWith_compactAnisotropicQuad2D :
    ∃ K : NNReal, LipschitzOnWith K (fun x ↦ (compactAnisotropicQuad2D x).toReal)
      {x : EuclideanSpace ℝ (Fin 2) | compactAnisotropicQuad2D x ≠ ⊤} :=
  ⟨68, lipschitzOnWith_compactAnisotropicQuad2D⟩

/-- The real epigraph of `compactAnisotropicQuad2D` is convex over `ℝ`. -/
theorem convex_epigraph_compactAnisotropicQuad2D :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | compactAnisotropicQuad2D p.1 ≤ p.2} := by
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    by_contra hx_not
    rw [compactAnisotropicQuad2D_of_notMem hx_not] at hx
    exact (EReal.coe_lt_top r).not_ge hx
  have hyB : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    by_contra hy_not
    rw [compactAnisotropicQuad2D_of_notMem hy_not] at hy
    exact (EReal.coe_lt_top s).not_ge hy
  rw [compactAnisotropicQuad2D_of_mem hxB] at hx
  rw [compactAnisotropicQuad2D_of_mem hyB] at hy
  have habB := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) hxB hyB ha hb hab
  change compactAnisotropicQuad2D (a • x + b • y) ≤ (((a • (x, r) + b • (y, s)).2 : ℝ) : EReal)
  rw [compactAnisotropicQuad2D_of_mem habB]
  exact convex_epigraph_anisotropicQuad2D
    (show (x, r) ∈ {p | anisotropicQuad2D p.1 ≤ p.2} from hx)
    (show (y, s) ∈ {p | anisotropicQuad2D p.1 ≤ p.2} from hy) ha hb hab

/-- Every point of `EuclideanSpace ℝ (Fin 2)` is a point of convexity of
`compactAnisotropicQuad2D`. -/
theorem convexityPoints_compactAnisotropicQuad2D :
    convexityPoints compactAnisotropicQuad2D = Set.univ := by
  rw [convexityPoints_eq_setOf_eq_erealLowerEnvelope compactAnisotropicQuad2D_ne_bot,
    erealLowerEnvelope_eq_self_of_convex_epigraph convex_epigraph_compactAnisotropicQuad2D]
  ext x; simp

/-- `0` is the unique global minimizer of `compactAnisotropicQuad2D`. -/
theorem isUniqueGlobalMin_compactAnisotropicQuad2D :
    IsUniqueGlobalMin compactAnisotropicQuad2D 0 := by
  rw [isUniqueGlobalMin_iff_forall_ne_lt, compactAnisotropicQuad2D_zero]
  intro x hx
  by_cases hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  · rw [compactAnisotropicQuad2D_of_mem hxB, ← anisotropicQuad2D_zero]
    exact zero_lt_anisotropicQuad2D_of_ne_zero x hx
  · rw [compactAnisotropicQuad2D_of_notMem hxB]; exact EReal.zero_lt_top

/-- Closed-ball minimization counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying all
compact-domain Lipschitz optimization hypotheses: at `x₀ = (1, 1)` and `δ = 1`, one has `x₀ ≠ 0`,
`compactAnisotropicQuad2D x₀ ≠ ⊤`, `0 < δ`, `δ ≤ ‖0 - x₀‖`, and
`x₀ + δ • optimalUnitDir x₀ 0 ∈ convexityPoints compactAnisotropicQuad2D`, yet there exists
`d ∈ Metric.closedBall 0 δ` strictly beating `δ • optimalUnitDir x₀ 0` (so `δ • optimalUnitDir x₀ 0`
does not minimize `d ↦ compactAnisotropicQuad2D (x₀ + d)` over `Metric.closedBall 0 δ`). -/
theorem exists_stageOne_counterexample_compactAnisotropicQuad2D :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let δ : ℝ := 1
    x₀ ≠ 0 ∧
      compactAnisotropicQuad2D x₀ ≠ ⊤ ∧
      0 < δ ∧
      δ ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ ∧
      x₀ + δ • optimalUnitDir x₀ 0 ∈ convexityPoints compactAnisotropicQuad2D ∧
      (∃ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ,
        compactAnisotropicQuad2D (x₀ + d) <
          compactAnisotropicQuad2D (x₀ + δ • optimalUnitDir x₀ 0)) ∧
      ¬ IsMinOn (fun d ↦ compactAnisotropicQuad2D (x₀ + d))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) (δ • optimalUnitDir x₀ 0) := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hx₀0 : x₀ 0 = 1 := rfl
  have hx₀1 : x₀ 1 = 1 := rfl
  have hd0 : d 0 = 0 := rfl
  have hd1 : d 1 = -1 := rfl
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [hx₀0] at hc
  have hx₀_norm : ‖x₀‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx₀0, hx₀1]; norm_num
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by simp
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]; exact hsqrt2_le_two
  have hd_ball : d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hxd_ball : x₀ + d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.add_apply, hx₀0, hx₀1, hd0, hd1]
    norm_num
  have hxopt_ball :
      x₀ + (1 : ℝ) • optimalUnitDir x₀ 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hvec : x₀ + (1 : ℝ) • optimalUnitDir x₀ 0 = (1 - (Real.sqrt 2)⁻¹) • x₀ := by
      rw [one_smul, optimalUnitDir_def, zero_sub, norm_neg, hx₀_norm, smul_neg, sub_smul,
        one_smul, sub_eq_add_neg]
    rw [hvec, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1_le_sqrt2)), hx₀_norm, sub_mul, one_mul,
      inv_mul_cancel₀ hsqrt2_pos.ne']
    linarith
  have hlt : compactAnisotropicQuad2D (x₀ + d) <
      compactAnisotropicQuad2D (x₀ + (1 : ℝ) • optimalUnitDir x₀ 0) := by
    rw [compactAnisotropicQuad2D_of_mem hxd_ball, compactAnisotropicQuad2D_of_mem hxopt_ball,
      anisotropicQuad2D_def, anisotropicQuad2D_def, EReal.coe_lt_coe_iff]
    have h_lhs : (x₀ + d) 0 ^ 2 + 16 * (x₀ + d) 1 ^ 2 = 1 := by
      simp only [PiLp.add_apply, hx₀0, hx₀1, hd0, hd1]; norm_num
    have h_rhs : (x₀ + (1 : ℝ) • optimalUnitDir x₀ 0) 0 ^ 2 +
        16 * (x₀ + (1 : ℝ) • optimalUnitDir x₀ 0) 1 ^ 2 = 17 * (1 - (Real.sqrt 2)⁻¹) ^ 2 := by
      simp only [one_smul, optimalUnitDir_def, zero_sub, norm_neg, hx₀_norm, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, hx₀0, hx₀1, smul_eq_mul]
      ring
    rw [h_lhs, h_rhs]
    have h43_lt : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_lt : (Real.sqrt 2)⁻¹ < 3 / 4 := by
      rw [inv_lt_comm₀ hsqrt2_pos (by norm_num)]; simpa using h43_lt
    nlinarith
  refine ⟨hx₀_ne, ?_, one_pos, ?_, ?_, ⟨d, hd_ball, hlt⟩, fun hmin ↦ hlt.not_ge (hmin hd_ball)⟩
  · rw [compactAnisotropicQuad2D_of_mem hx₀_ball]; exact anisotropicQuad2D_ne_top x₀
  · rw [zero_sub, norm_neg, hx₀_norm]; exact h1_le_sqrt2
  · rw [convexityPoints_compactAnisotropicQuad2D]; exact Set.mem_univ _

end StageOneCounterexample2D

/-! ### Stage 2: Incrementation and Lipschitz Iteration Complexity -/

section StageTwo

/-- The `m`-th directional descent iterate `x₀ + (m * α) • (δ⁻¹ • dStar)` starting at `x₀` along a
direction vector `dStar` of radius parameter `δ` with step size `α`. -/
noncomputable def directionalDescentStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dStar : E) (δ α : ℝ) (m : ℕ) : E :=
  x₀ + ((m : ℝ) * α) • (δ⁻¹ • dStar)

theorem directionalDescentStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dStar : E) (δ α : ℝ) (m : ℕ) :
    directionalDescentStep x₀ dStar δ α m = x₀ + ((m : ℝ) * α) • (δ⁻¹ • dStar) := by rfl

@[simp, grind =]
theorem directionalDescentStep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dStar : E) (δ α : ℝ) :
    directionalDescentStep x₀ dStar δ α 0 = x₀ := by
  simp [directionalDescentStep_def]

/-- When `dStar = δ • d` with `δ ≠ 0`, the `m`-th directional descent step equals
`x₀ + (m * α) • d`. -/
theorem directionalDescentStep_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ d : E) {δ : ℝ} (hδ : δ ≠ 0) (α : ℝ) (m : ℕ) :
    directionalDescentStep x₀ (δ • d) δ α m = x₀ + ((m : ℝ) * α) • d := by
  rw [directionalDescentStep_def, inv_smul_smul₀ hδ]

/-- General step-`m` Lipschitz error bound: if `x ↦ (f x).toReal` is `K`-Lipschitz on the effective
domain `{x | f x ≠ ⊤}`, `xStar` lies in `{x | f x ≠ ⊤}` with `x₀ ≠ xStar`, `0 ≤ α`, and
`x_m = x₀ + (m * α) • d` remains in `{x | f x ≠ ⊤}`, then
`(f x_m).toReal - (f xStar).toReal ≤ K * |m * α - ‖xStar - x₀‖| + K * m * α * ‖d - d₀‖`, where
`d₀ = optimalUnitDir x₀ xStar`. -/
theorem lipschitz_directional_step_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (hxm : x₀ + ((m : ℝ) * α) • d ∈ {x | f x ≠ ⊤}) :
    (f (x₀ + ((m : ℝ) * α) • d)).toReal - (f xStar).toReal ≤
      (K : ℝ) * |(m : ℝ) * α - ‖xStar - x₀‖| +
        (K : ℝ) * (m : ℝ) * α * ‖d - optimalUnitDir x₀ xStar‖ := by
  set t : ℝ := (m : ℝ) * α
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg m) hα
  have hdist := hlip.dist_le_mul (x₀ + t • d) hxm xStar hxStar
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hsplit : (x₀ + t • d) - xStar =
      (t - ‖xStar - x₀‖) • optimalUnitDir x₀ xStar + t • (d - optimalUnitDir x₀ xStar) := by
    calc
      (x₀ + t • d) - xStar = t • d - (xStar - x₀) := by abel
      _ = t • d - ‖xStar - x₀‖ • optimalUnitDir x₀ xStar := by
            rw [norm_sub_smul_optimalUnitDir hne]
      _ = (t - ‖xStar - x₀‖) • optimalUnitDir x₀ xStar + t • (d - optimalUnitDir x₀ xStar) := by
            simp only [sub_smul, smul_sub]; abel
  have hnorm : ‖(x₀ + t • d) - xStar‖ ≤ |t - ‖xStar - x₀‖| + t * ‖d - optimalUnitDir x₀ xStar‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, norm_optimalUnitDir hne, mul_one, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    (f (x₀ + t • d)).toReal - (f xStar).toReal
        ≤ |(f (x₀ + t • d)).toReal - (f xStar).toReal| := le_abs_self _
    _ ≤ (K : ℝ) * ‖(x₀ + t • d) - xStar‖ := hdist
    _ ≤ (K : ℝ) * (|t - ‖xStar - x₀‖| + t * ‖d - optimalUnitDir x₀ xStar‖) :=
          mul_le_mul_of_nonneg_left hnorm (NNReal.coe_nonneg K)
    _ = (K : ℝ) * |t - ‖xStar - x₀‖| +
          (K : ℝ) * (m : ℝ) * α * ‖d - optimalUnitDir x₀ xStar‖ := by
          dsimp only [t]; ring

/-- Extended-real form of `lipschitz_directional_step_sub_le` for `f : E → EReal` never taking
`⊥`. -/
theorem lipschitz_directional_step_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hbot : ∀ x, f x ≠ ⊥)
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (hxm : x₀ + ((m : ℝ) * α) • d ∈ {x | f x ≠ ⊤}) :
    f (x₀ + ((m : ℝ) * α) • d) ≤
      f xStar + (((K : ℝ) * |(m : ℝ) * α - ‖xStar - x₀‖| +
        (K : ℝ) * (m : ℝ) * α * ‖d - optimalUnitDir x₀ xStar‖ : ℝ) : EReal) := by
  have hsub := lipschitz_directional_step_sub_le hlip hxStar hne hα m hxm
  rw [← EReal.coe_toReal hxm (hbot _), ← EReal.coe_toReal hxStar (hbot xStar),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Floor-step Lipschitz error bound at `m = ⌊‖xStar - x₀‖ / α⌋₊`: for `0 < α` and `x₀ ≠ xStar`,
if `x_m = x₀ + (m * α) • d` lies in `{x | f x ≠ ⊤}`, then
`(f x_m).toReal - (f xStar).toReal ≤ K * α + K * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖`. -/
theorem lipschitz_directional_floor_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {α : ℝ} (hα : 0 < α)
    (hxm : x₀ + ((Nat.floor (‖xStar - x₀‖ / α) : ℝ) * α) • d ∈ {x | f x ≠ ⊤}) :
    (f (x₀ + ((Nat.floor (‖xStar - x₀‖ / α) : ℝ) * α) • d)).toReal - (f xStar).toReal ≤
      (K : ℝ) * α + (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖ := by
  set m : ℕ := Nat.floor (‖xStar - x₀‖ / α)
  have hm_le : (m : ℝ) * α ≤ ‖xStar - x₀‖ :=
    (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg (norm_nonneg _) hα.le))
  have hm_gt : ‖xStar - x₀‖ < ((m : ℝ) + 1) * α :=
    (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (‖xStar - x₀‖ / α))
  have habs : |(m : ℝ) * α - ‖xStar - x₀‖| ≤ α := by
    rw [abs_of_nonpos (sub_nonpos.2 hm_le)]; linarith
  have hstep := lipschitz_directional_step_sub_le hlip hxStar hne hα.le m hxm
  have h1 : (K : ℝ) * |(m : ℝ) * α - ‖xStar - x₀‖| ≤ (K : ℝ) * α :=
    mul_le_mul_of_nonneg_left habs (NNReal.coe_nonneg K)
  have h2 : (K : ℝ) * (m : ℝ) * α * ‖d - optimalUnitDir x₀ xStar‖ ≤
      (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖ := by
    rw [mul_assoc (K : ℝ) (m : ℝ) α]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_le (NNReal.coe_nonneg K)) (norm_nonneg _)
  linarith

/-- Extended-real form of `lipschitz_directional_floor_sub_le` for `f : E → EReal` never taking
`⊥`. -/
theorem lipschitz_directional_floor_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hbot : ∀ x, f x ≠ ⊥)
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {α : ℝ} (hα : 0 < α)
    (hxm : x₀ + ((Nat.floor (‖xStar - x₀‖ / α) : ℝ) * α) • d ∈ {x | f x ≠ ⊤}) :
    f (x₀ + ((Nat.floor (‖xStar - x₀‖ / α) : ℝ) * α) • d) ≤
      f xStar + (((K : ℝ) * α +
        (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖ : ℝ) : EReal) := by
  have hsub := lipschitz_directional_floor_sub_le hlip hxStar hne hα hxm
  rw [← EReal.coe_toReal hxm (hbot _), ← EReal.coe_toReal hxStar (hbot xStar),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Euclidean specialization of `lipschitz_directional_floor_sub_le` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitz_directional_floor_sub_le_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {K : NNReal}
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    {xStar x₀ d : EuclideanSpace ℝ (Fin n)} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {α : ℝ} (hα : 0 < α)
    (hxm : x₀ + ((Nat.floor (‖xStar - x₀‖ / α) : ℝ) * α) • d ∈ {x | f x ≠ ⊤}) :
    (f (x₀ + ((Nat.floor (‖xStar - x₀‖ / α) : ℝ) * α) • d)).toReal - (f xStar).toReal ≤
      (K : ℝ) * α + (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖ :=
  lipschitz_directional_floor_sub_le hlip hxStar hne hα hxm

/-- Floor-step Lipschitz error bound stated directly in terms of `directionalDescentStep` for a
scaled direction `dStar = δ • d` with `δ ≠ 0`. -/
theorem lipschitz_directionalDescentStep_floor_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 < α)
    (hxm : directionalDescentStep x₀ (δ • d) δ α (Nat.floor (‖xStar - x₀‖ / α)) ∈
      {x | f x ≠ ⊤}) :
    (f (directionalDescentStep x₀ (δ • d) δ α (Nat.floor (‖xStar - x₀‖ / α)))).toReal -
        (f xStar).toReal ≤
      (K : ℝ) * α + (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖ := by
  rw [directionalDescentStep_smul x₀ d hδ] at hxm ⊢
  exact lipschitz_directional_floor_sub_le hlip hxStar hne hα hxm

/-- `O(1 / ε)` iteration complexity of directional descent: for `0 < ε`, `0 < K`, `x₀ ≠ xStar`,
step size `α = ε / (2 * K)`, and a direction `d` satisfying
`‖d - optimalUnitDir x₀ xStar‖ ≤ ε / (2 * K * ‖xStar - x₀‖)`, the floor iterate
`m = ⌊‖xStar - x₀‖ / α⌋₊` satisfies `m ≤ 2 * K * ‖xStar - x₀‖ / ε` and achieves `ε`-optimality
whenever `x₀ + (m * α) • d` remains in `{x | f x ≠ ⊤}`. -/
theorem lipschitz_directional_eps_optimal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    (hK : 0 < (K : ℝ)) {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {ε : ℝ} (hε : 0 < ε)
    (hd : ‖d - optimalUnitDir x₀ xStar‖ ≤ ε / (2 * (K : ℝ) * ‖xStar - x₀‖))
    (hxm : x₀ + ((Nat.floor (‖xStar - x₀‖ / (ε / (2 * (K : ℝ)))) : ℝ) *
      (ε / (2 * (K : ℝ)))) • d ∈ {x | f x ≠ ⊤}) :
    (Nat.floor (‖xStar - x₀‖ / (ε / (2 * (K : ℝ)))) : ℝ) ≤
        2 * (K : ℝ) * ‖xStar - x₀‖ / ε ∧
      (f (x₀ + ((Nat.floor (‖xStar - x₀‖ / (ε / (2 * (K : ℝ)))) : ℝ) *
        (ε / (2 * (K : ℝ)))) • d)).toReal - (f xStar).toReal ≤ ε := by
  set α : ℝ := ε / (2 * (K : ℝ))
  have hα : 0 < α := div_pos hε (by positivity)
  have hdist_pos : 0 < ‖xStar - x₀‖ := norm_sub_pos_iff.2 hne.symm
  have hm_bound : (Nat.floor (‖xStar - x₀‖ / α) : ℝ) ≤ 2 * (K : ℝ) * ‖xStar - x₀‖ / ε := by
    refine (Nat.floor_le (div_nonneg hdist_pos.le hα.le)).trans_eq ?_
    dsimp only [α]
    rw [div_div_eq_mul_div, mul_comm]
  refine ⟨hm_bound, ?_⟩
  have hfloor := lipschitz_directional_floor_sub_le hlip hxStar hne hα hxm
  have hterm1 : (K : ℝ) * α = ε / 2 := by dsimp only [α]; field_simp [hK.ne']
  have hterm2 : (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖ ≤ ε / 2 := by
    have hpos : 0 < (K : ℝ) * ‖xStar - x₀‖ := mul_pos hK hdist_pos
    calc
      (K : ℝ) * ‖xStar - x₀‖ * ‖d - optimalUnitDir x₀ xStar‖
          ≤ (K : ℝ) * ‖xStar - x₀‖ * (ε / (2 * (K : ℝ) * ‖xStar - x₀‖)) :=
            mul_le_mul_of_nonneg_left hd hpos.le
      _ = ε / 2 := by field_simp [hK.ne', hdist_pos.ne']
  linarith

/-- Extended-real form of `lipschitz_directional_eps_optimal` for `f : E → EReal` never taking
`⊥`. -/
theorem lipschitz_directional_eps_optimal_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {K : NNReal}
    (hbot : ∀ x, f x ≠ ⊥)
    (hlip : LipschitzOnWith K (fun x ↦ (f x).toReal) {x | f x ≠ ⊤})
    (hK : 0 < (K : ℝ)) {xStar x₀ d : E} (hxStar : f xStar ≠ ⊤) (hne : x₀ ≠ xStar)
    {ε : ℝ} (hε : 0 < ε)
    (hd : ‖d - optimalUnitDir x₀ xStar‖ ≤ ε / (2 * (K : ℝ) * ‖xStar - x₀‖))
    (hxm : x₀ + ((Nat.floor (‖xStar - x₀‖ / (ε / (2 * (K : ℝ)))) : ℝ) *
      (ε / (2 * (K : ℝ)))) • d ∈ {x | f x ≠ ⊤}) :
    (Nat.floor (‖xStar - x₀‖ / (ε / (2 * (K : ℝ)))) : ℝ) ≤
        2 * (K : ℝ) * ‖xStar - x₀‖ / ε ∧
      f (x₀ + ((Nat.floor (‖xStar - x₀‖ / (ε / (2 * (K : ℝ)))) : ℝ) *
        (ε / (2 * (K : ℝ)))) • d) ≤ f xStar + (ε : EReal) := by
  obtain ⟨hm, hsub⟩ := lipschitz_directional_eps_optimal hlip hK hxStar hne hε hd hxm
  refine ⟨hm, ?_⟩
  rw [← EReal.coe_toReal hxm (hbot _), ← EReal.coe_toReal hxStar (hbot xStar),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end StageTwo

/-! ### Non-Convex Two-Dimensional Intended-Domain Witness -/

section NonConvexWitness2D

private lemma norm_toLp_fst_zero {c : ℝ} (hc : 0 ≤ c) :
    ‖(WithLp.toLp 2 ![c, 0] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖c‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = c
  rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hc]

/-- Continuous piecewise-linear radial profile `r` on `(-∞, 1]`, `3 r - 2` on `(1, 2]`, and `r + 2`
on `(2, ∞)`, whose restriction to `[0, 3]` is non-convex on `[1, 3]` while coinciding with its
lower convex envelope on `[0, 1]`. -/
noncomputable def radialPiecewiseProfile (r : ℝ) : ℝ :=
  if r ≤ 1 then r else if r ≤ 2 then 3 * r - 2 else r + 2

theorem radialPiecewiseProfile_def (r : ℝ) :
    radialPiecewiseProfile r = if r ≤ 1 then r else if r ≤ 2 then 3 * r - 2 else r + 2 := by
  rfl

@[simp, grind =]
theorem radialPiecewiseProfile_zero : radialPiecewiseProfile 0 = 0 := by
  norm_num [radialPiecewiseProfile_def]

private lemma radialPiecewiseProfile_eq_max_min (r : ℝ) :
    radialPiecewiseProfile r = max r (min (3 * r - 2) (r + 2)) := by
  rw [radialPiecewiseProfile_def]
  split_ifs with h1 h2
  · exact (max_eq_left ((min_le_left _ _).trans (by linarith))).symm
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma abs_radialPiecewiseProfile_sub_le (r s : ℝ) :
    |radialPiecewiseProfile r - radialPiecewiseProfile s| ≤ 3 * |r - s| := by
  have haux : ∀ u v : ℝ, radialPiecewiseProfile u - radialPiecewiseProfile v ≤ 3 * |u - v| := by
    intro u v
    rw [radialPiecewiseProfile_eq_max_min u, radialPiecewiseProfile_eq_max_min v]
    have hdiff : u - v ≤ |u - v| := le_abs_self (u - v)
    have habs_nn : 0 ≤ |u - v| := abs_nonneg (u - v)
    have hmin_le : min (3 * u - 2) (u + 2) ≤ min (3 * v - 2) (v + 2) + 3 * |u - v| := by
      rcases le_total (3 * v - 2) (v + 2) with hv | hv
      · rw [min_eq_left hv]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hv]; exact (min_le_right _ _).trans (by linarith)
    have hmax_le :
        max u (min (3 * u - 2) (u + 2)) ≤ max v (min (3 * v - 2) (v + 2)) + 3 * |u - v| :=
      max_le (by linarith [le_max_left v (min (3 * v - 2) (v + 2))])
        (by linarith [le_max_right v (min (3 * v - 2) (v + 2)), hmin_le])
    linarith
  rw [abs_sub_le_iff]
  exact ⟨haux r s, abs_sub_comm r s ▸ haux s r⟩

/-- Non-convex radially symmetric two-dimensional bowl on `EuclideanSpace ℝ (Fin 2)` equal to
`radialPiecewiseProfile ‖x‖` on `Metric.closedBall 0 3` and `⊤` outside. -/
noncomputable def radialPiecewiseBowl2D (x : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 then
    ((radialPiecewiseProfile ‖x‖ : ℝ) : EReal)
  else ⊤

theorem radialPiecewiseBowl2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    radialPiecewiseBowl2D x =
      by classical
        exact if x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 then
          ((radialPiecewiseProfile ‖x‖ : ℝ) : EReal)
        else ⊤ := by rfl

@[simp]
theorem radialPiecewiseBowl2D_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :
    radialPiecewiseBowl2D x = ((radialPiecewiseProfile ‖x‖ : ℝ) : EReal) := by
  classical
  rw [radialPiecewiseBowl2D_def, ite_eq_left hx]

@[simp]
theorem radialPiecewiseBowl2D_of_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) :
    radialPiecewiseBowl2D x = ⊤ := by
  classical
  rw [radialPiecewiseBowl2D_def, ite_eq_right hx]

/-- `radialPiecewiseBowl2D` vanishes at the origin `0`. -/
@[grind =]
theorem radialPiecewiseBowl2D_zero : radialPiecewiseBowl2D 0 = 0 := by
  simp

/-- `radialPiecewiseBowl2D` never takes the value `⊥`. -/
theorem radialPiecewiseBowl2D_ne_bot (x : EuclideanSpace ℝ (Fin 2)) :
    radialPiecewiseBowl2D x ≠ ⊥ := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3
  · rw [radialPiecewiseBowl2D_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [radialPiecewiseBowl2D_of_notMem hx]; exact top_ne_bot

/-- The effective domain of `radialPiecewiseBowl2D` is `Metric.closedBall 0 3`. -/
theorem setOf_radialPiecewiseBowl2D_ne_top :
    {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  ext x
  rw [Set.mem_ofPred_eq]
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 <;> simp [hx]

/-- The effective domain of `radialPiecewiseBowl2D` is compact. -/
theorem isCompact_dom_radialPiecewiseBowl2D :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} := by
  rw [setOf_radialPiecewiseBowl2D_ne_top]
  exact isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3

/-- The real representative `x ↦ (radialPiecewiseBowl2D x).toReal` is `3`-Lipschitz on
`{x | radialPiecewiseBowl2D x ≠ ⊤}`. -/
theorem lipschitzOnWith_radialPiecewiseBowl2D :
    LipschitzOnWith 3 (fun x ↦ (radialPiecewiseBowl2D x).toReal)
      {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} := by
  rw [setOf_radialPiecewiseBowl2D_ne_top]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [radialPiecewiseBowl2D_of_mem hx, radialPiecewiseBowl2D_of_mem hy, EReal.toReal_coe,
    EReal.toReal_coe, Real.dist_eq, dist_eq_norm]
  calc
    |radialPiecewiseProfile ‖x‖ - radialPiecewiseProfile ‖y‖|
        ≤ 3 * |‖x‖ - ‖y‖| := abs_radialPiecewiseProfile_sub_le ‖x‖ ‖y‖
    _ ≤ ((3 : NNReal) : ℝ) * ‖x - y‖ := by
          push_cast
          exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)

/-- `radialPiecewiseBowl2D` is lower semicontinuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lowerSemicontinuous_radialPiecewiseBowl2D :
    LowerSemicontinuous radialPiecewiseBowl2D :=
  lowerSemicontinuous_of_isCompact_dom_of_lipschitzOnWith radialPiecewiseBowl2D_ne_bot
    isCompact_dom_radialPiecewiseBowl2D lipschitzOnWith_radialPiecewiseBowl2D

/-- `0` is the unique global minimizer of `radialPiecewiseBowl2D`. -/
theorem isUniqueGlobalMin_radialPiecewiseBowl2D :
    IsUniqueGlobalMin radialPiecewiseBowl2D 0 := by
  rw [isUniqueGlobalMin_iff_forall_ne_lt, radialPiecewiseBowl2D_zero]
  intro x hx
  by_cases hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3
  · rw [radialPiecewiseBowl2D_of_mem hxB, EReal.coe_pos, radialPiecewiseProfile_def]
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    split_ifs with h1 h2 <;> linarith
  · rw [radialPiecewiseBowl2D_of_notMem hxB]; exact EReal.zero_lt_top

/-- `radialPiecewiseBowl2D` is genuinely non-convex: its real epigraph is not convex over `ℝ`. -/
theorem not_convex_epigraph_radialPiecewiseBowl2D :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | radialPiecewiseBowl2D p.1 ≤ p.2} := by
  intro hconv
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  have hx₁_norm : ‖x₁‖ = 1 := norm_toLp_fst_zero (by norm_num)
  have hx₂_norm : ‖x₂‖ = 3 := norm_toLp_fst_zero (by norm_num)
  have hp₁ : (x₁, (1 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | radialPiecewiseBowl2D p.1 ≤ p.2} := by
    rw [Set.mem_ofPred_eq, radialPiecewiseBowl2D_of_mem (by
      rw [Metric.mem_closedBall, dist_zero_right, hx₁_norm]; norm_num), hx₁_norm,
      radialPiecewiseProfile_def]
    norm_num
  have hp₂ : (x₂, (5 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | radialPiecewiseBowl2D p.1 ≤ p.2} := by
    rw [Set.mem_ofPred_eq, radialPiecewiseBowl2D_of_mem (by
      rw [Metric.mem_closedBall, dist_zero_right, hx₂_norm]), hx₂_norm,
      radialPiecewiseProfile_def]
    norm_num
  have hmid := hconv hp₁ hp₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [Set.mem_ofPred_eq] at hmid
  have hmid_fst : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = WithLp.toLp 2 ![2, 0] := by
    ext i; fin_cases i
    · change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2; norm_num
    · change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0; norm_num
  have hmid_norm : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 :=
    norm_toLp_fst_zero (by norm_num)
  change radialPiecewiseBowl2D ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≤
    (((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 5 : ℝ) : EReal) at hmid
  rw [hmid_fst, radialPiecewiseBowl2D_of_mem (by
    rw [Metric.mem_closedBall, dist_zero_right, hmid_norm]; norm_num), hmid_norm,
    radialPiecewiseProfile_def, EReal.coe_le_coe_iff] at hmid
  norm_num at hmid

/-- Exact formula for the lower convex envelope of `radialPiecewiseBowl2D`: it equals
`max ‖x‖ (2 * ‖x‖ - 1)` on `Metric.closedBall 0 3` and `⊤` outside. -/
theorem erealLowerEnvelope_radialPiecewiseBowl2D (x : EuclideanSpace ℝ (Fin 2)) :
    erealLowerEnvelope radialPiecewiseBowl2D x =
      by classical
        exact if x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 then
          ((max ‖x‖ (2 * ‖x‖ - 1) : ℝ) : EReal)
        else ⊤ := by
  classical
  let H : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦
    if z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 then
      ((max ‖z‖ (2 * ‖z‖ - 1) : ℝ) : EReal)
    else ⊤
  change erealLowerEnvelope radialPiecewiseBowl2D x = H x
  have hH_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | H p.1 ≤ p.2} := by
    rintro ⟨u, r⟩ hu ⟨v, s⟩ hv a b ha hb hab
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    have huB : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
      by_contra hnot
      simp only [H, ite_eq_right hnot] at hu
      exact (EReal.coe_lt_top r).not_ge hu
    have hvB : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
      by_contra hnot
      simp only [H, ite_eq_right hnot] at hv
      exact (EReal.coe_lt_top s).not_ge hv
    simp only [H, ite_eq_left huB, EReal.coe_le_coe_iff] at hu
    simp only [H, ite_eq_left hvB, EReal.coe_le_coe_iff] at hv
    have habB := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) huB hvB ha hb hab
    change H (a • u + b • v) ≤ ((a * r + b * s : ℝ) : EReal)
    simp only [H, ite_eq_left habB, EReal.coe_le_coe_iff]
    have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb]
    refine max_le ?_ ?_
    · nlinarith [le_max_left ‖u‖ (2 * ‖u‖ - 1), le_max_left ‖v‖ (2 * ‖v‖ - 1)]
    · nlinarith [(le_max_right ‖u‖ (2 * ‖u‖ - 1)).trans hu,
        (le_max_right ‖v‖ (2 * ‖v‖ - 1)).trans hv]
  have hH_le : H ≤ radialPiecewiseBowl2D := fun z ↦ by
    by_cases hzB : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3
    · simp only [H, ite_eq_left hzB, radialPiecewiseBowl2D_of_mem hzB, EReal.coe_le_coe_iff,
        radialPiecewiseProfile_def]
      have hz_norm : ‖z‖ ≤ 3 := by simpa [Metric.mem_closedBall] using hzB
      split_ifs with h1 h2 <;> exact max_le (by linarith) (by linarith)
    · dsimp only [H]; rw [ite_eq_right hzB, radialPiecewiseBowl2D_of_notMem hzB]
  refine le_antisymm ?_ (le_erealLowerEnvelope_of_convex_epigraph hH_conv hH_le x)
  by_cases hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3
  · simp only [H, ite_eq_left hxB]
    have hx_norm : ‖x‖ ≤ 3 := by simpa [Metric.mem_closedBall] using hxB
    by_cases hx1 : ‖x‖ ≤ 1
    · have hfx : radialPiecewiseBowl2D x = ((‖x‖ : ℝ) : EReal) := by
        rw [radialPiecewiseBowl2D_of_mem hxB, radialPiecewiseProfile_def, ite_eq_left hx1]
      rw [max_eq_left (by linarith), ← hfx]
      exact erealLowerEnvelope_le_self radialPiecewiseBowl2D x
    · push Not at hx1
      have hx_pos : 0 < ‖x‖ := lt_trans one_pos hx1
      rw [max_eq_right (by linarith),
        erealLowerEnvelope_eq_sInf_domConvexComb radialPiecewiseBowl2D_ne_bot x]
      let u₁ : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      let u₂ : EuclideanSpace ℝ (Fin 2) := (3 * ‖x‖⁻¹) • x
      have hu₁_norm : ‖u₁‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hu₂_norm : ‖u₂‖ = 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ‖x‖⁻¹), mul_assoc,
          inv_mul_cancel₀ hx_pos.ne', mul_one]
      have hu₁_val : radialPiecewiseBowl2D u₁ = ((1 : ℝ) : EReal) := by
        rw [radialPiecewiseBowl2D_of_mem (by
          rw [Metric.mem_closedBall, dist_zero_right, hu₁_norm]; norm_num), hu₁_norm,
          radialPiecewiseProfile_def]
        norm_num
      have hu₂_val : radialPiecewiseBowl2D u₂ = ((5 : ℝ) : EReal) := by
        rw [radialPiecewiseBowl2D_of_mem (by
          rw [Metric.mem_closedBall, dist_zero_right, hu₂_norm]), hu₂_norm,
          radialPiecewiseProfile_def]
        norm_num
      let lam : Fin 2 → ℝ := ![(3 - ‖x‖) / 2, (‖x‖ - 1) / 2]
      let pts : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u₁, u₂]
      have hc : IsDomConvexComb radialPiecewiseBowl2D x 2 lam pts := by
        rw [isDomConvexComb_iff]
        refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
        · fin_cases k <;> dsimp [lam] <;> linarith
        · simp only [Fin.sum_univ_two, lam, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        · fin_cases k
          · change radialPiecewiseBowl2D u₁ ≠ ⊤; rw [hu₁_val]; exact EReal.coe_ne_top 1
          · change radialPiecewiseBowl2D u₂ ≠ ⊤; rw [hu₂_val]; exact EReal.coe_ne_top 5
        · simp only [Fin.sum_univ_two, lam, pts, Matrix.cons_val_zero, Matrix.cons_val_one, u₁, u₂,
            smul_smul, ← add_smul]
          have hcoef : (3 - ‖x‖) / 2 * ‖x‖⁻¹ + (‖x‖ - 1) / 2 * (3 * ‖x‖⁻¹) = 1 := by
            field_simp [hx_pos.ne']; ring
          rw [hcoef, one_smul]
      have hle_comb :
          sInf {v : EReal | ∃ (m : ℕ) (lam' : Fin m → ℝ) (pts' : Fin m → EuclideanSpace ℝ (Fin 2)),
            IsDomConvexComb radialPiecewiseBowl2D x m lam' pts' ∧
              (∑ k : Fin m, (lam' k : EReal) * radialPiecewiseBowl2D (pts' k)) = v} ≤
            ∑ k : Fin 2, (lam k : EReal) * radialPiecewiseBowl2D (pts k) :=
        sInf_le ⟨2, lam, pts, hc, rfl⟩
      refine hle_comb.trans ?_
      simp only [Fin.sum_univ_two, lam, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu₁_val, hu₂_val, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · dsimp only [H]; rw [ite_eq_right hxB]; exact le_top

/-- The lower convex envelope of `radialPiecewiseBowl2D` is radially symmetric about `0`. -/
theorem isRadiallySymmetricAt_erealLowerEnvelope_radialPiecewiseBowl2D :
    IsRadiallySymmetricAt (erealLowerEnvelope radialPiecewiseBowl2D) 0 := by
  classical
  rw [isRadiallySymmetricAt_iff]
  intro u v huv
  simp only [zero_add, erealLowerEnvelope_radialPiecewiseBowl2D, Metric.mem_closedBall,
    dist_zero_right, huv]

/-- The lower convex envelope of `radialPiecewiseBowl2D` is proper. -/
theorem isProperEReal_erealLowerEnvelope_radialPiecewiseBowl2D :
    IsProperEReal (erealLowerEnvelope radialPiecewiseBowl2D) :=
  isProperEReal_erealLowerEnvelope_of_isMinOn_univ (radialPiecewiseBowl2D_ne_bot 0)
    (by simp) isUniqueGlobalMin_radialPiecewiseBowl2D.isMinOn

/-- The convexity points of `radialPiecewiseBowl2D` inside its effective domain contain the open
unit ball `Metric.ball 0 1` and therefore have nonempty interior. -/
theorem nonempty_interior_convexityPoints_radialPiecewiseBowl2D :
    (interior (convexityPoints radialPiecewiseBowl2D ∩
      {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤})).Nonempty := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      convexityPoints radialPiecewiseBowl2D ∩
        {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} := by
    intro x hx
    have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    refine ⟨?_, ?_⟩
    · rw [mem_convexityPoints_iff_eq_erealLowerEnvelope radialPiecewiseBowl2D_ne_bot,
        radialPiecewiseBowl2D_of_mem hxB, erealLowerEnvelope_radialPiecewiseBowl2D]
      classical
      rw [ite_eq_left hxB, radialPiecewiseProfile_def, ite_eq_left hx_lt.le,
        max_eq_left (by linarith)]
    · rw [Set.mem_ofPred_eq, radialPiecewiseBowl2D_of_mem hxB]
      exact EReal.coe_ne_top _
  exact ⟨0, interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self one_pos)⟩

/-- End-to-end directional descent witness on the genuinely non-convex two-dimensional objective
`radialPiecewiseBowl2D`: starting at the strictly non-convex point `x₀ = (3 / 2, 0)`
(`x₀ ∉ convexityPoints radialPiecewiseBowl2D`) with radius `δ = 1 / 2 < ‖0 - x₀‖`, the boundary
point `x₀ + δ • optimalUnitDir x₀ 0 = (1, 0)` lies in `convexityPoints radialPiecewiseBowl2D`,
`dStar = δ • optimalUnitDir x₀ 0` is the strict unique closed-ball minimizer over
`Metric.closedBall 0 δ`, and for every `ε > 0`, stepping with `α = ε / 6` and floor iterate
`m = ⌊‖0 - x₀‖ / α⌋₊` remains in the effective domain and achieves `ε`-optimality in at most
`9 / ε` steps. -/
theorem stageOne_and_stageTwo_witness_radialPiecewiseBowl2D :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
    let δ : ℝ := 1 / 2
    let dStar : EuclideanSpace ℝ (Fin 2) := δ • optimalUnitDir x₀ 0
    x₀ ∉ convexityPoints radialPiecewiseBowl2D ∧
      radialPiecewiseBowl2D x₀ ≠ ⊤ ∧
      δ < ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ ∧
      x₀ + dStar ∈ convexityPoints radialPiecewiseBowl2D ∧
      IsMinOn (fun d ↦ radialPiecewiseBowl2D (x₀ + d))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) dStar ∧
      (∀ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, d ≠ dStar →
        radialPiecewiseBowl2D (x₀ + dStar) < radialPiecewiseBowl2D (x₀ + d)) ∧
      ∀ ε : ℝ, 0 < ε →
        let α : ℝ := ε / 6
        let m : ℕ := Nat.floor (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ / α)
        directionalDescentStep x₀ dStar δ α m ∈
            {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} ∧
          (m : ℝ) ≤ 9 / ε ∧
          (radialPiecewiseBowl2D (directionalDescentStep x₀ dStar δ α m)).toReal -
            (radialPiecewiseBowl2D 0).toReal ≤ ε := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  set δ : ℝ := 1 / 2
  set dStar : EuclideanSpace ℝ (Fin 2) := δ • optimalUnitDir x₀ 0
  have hx₀0 : x₀ 0 = 3 / 2 := rfl
  have hx₀1 : x₀ 1 = 0 := rfl
  have hx₀_norm : ‖x₀‖ = 3 / 2 := norm_toLp_fst_zero (by norm_num)
  have hx₀_sub_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ = 3 / 2 := by
    rw [zero_sub, norm_neg, hx₀_norm]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [hx₀0] at hc
  have hx₀B : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]; norm_num
  have hx₀_top : radialPiecewiseBowl2D x₀ ≠ ⊤ := by
    rw [radialPiecewiseBowl2D_of_mem hx₀B]; exact EReal.coe_ne_top _
  have hx₀_not_conv : x₀ ∉ convexityPoints radialPiecewiseBowl2D := by
    rw [mem_convexityPoints_iff_eq_erealLowerEnvelope radialPiecewiseBowl2D_ne_bot,
      radialPiecewiseBowl2D_of_mem hx₀B, erealLowerEnvelope_radialPiecewiseBowl2D]
    classical
    rw [ite_eq_left hx₀B, hx₀_norm, radialPiecewiseProfile_def]
    norm_num
  have hopt_norm : ‖x₀ + dStar‖ = 1 := by
    have hvec : x₀ + dStar = (2 / 3 : ℝ) • x₀ := by
      dsimp only [dStar, δ]
      rw [optimalUnitDir_def, hx₀_sub_norm, zero_sub, smul_neg, smul_neg, smul_smul, ← neg_smul]
      nth_rw 1 [← one_smul ℝ x₀]
      rw [← add_smul]
      norm_num
    rw [hvec, norm_smul, Real.norm_eq_abs, hx₀_norm]; norm_num
  have hoptB : x₀ + dStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, hopt_norm]; norm_num
  have hopt_conv : x₀ + dStar ∈ convexityPoints radialPiecewiseBowl2D := by
    rw [mem_convexityPoints_iff_eq_erealLowerEnvelope radialPiecewiseBowl2D_ne_bot,
      radialPiecewiseBowl2D_of_mem hoptB, erealLowerEnvelope_radialPiecewiseBowl2D]
    classical
    rw [ite_eq_left hoptB, hopt_norm, radialPiecewiseProfile_def]
    norm_num
  have hδ_lt : δ < ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ := by
    rw [hx₀_sub_norm]; norm_num [δ]
  obtain ⟨_, hmin1, hstrict1⟩ :=
    stageOne_unique_min_of_isRadiallySymmetricAt_of_isCompact_lipschitz
      radialPiecewiseBowl2D_ne_bot isCompact_dom_radialPiecewiseBowl2D
      lipschitzOnWith_radialPiecewiseBowl2D isUniqueGlobalMin_radialPiecewiseBowl2D
      isRadiallySymmetricAt_erealLowerEnvelope_radialPiecewiseBowl2D hx₀_ne hx₀_top
      (by norm_num [δ]) hδ_lt.le hopt_conv
  refine ⟨hx₀_not_conv, hx₀_top, hδ_lt, hopt_conv, hmin1, hstrict1, fun ε hε ↦ ?_⟩
  set α : ℝ := ε / (2 * ((3 : NNReal) : ℝ))
  have hα_eq : ε / 6 = α := by dsimp only [α]; norm_num
  change directionalDescentStep x₀ dStar δ (ε / 6)
      (Nat.floor (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ / (ε / 6))) ∈
        {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} ∧
    (Nat.floor (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ / (ε / 6)) : ℝ) ≤ 9 / ε ∧
    (radialPiecewiseBowl2D (directionalDescentStep x₀ dStar δ (ε / 6)
      (Nat.floor (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ / (ε / 6))))).toReal -
      (radialPiecewiseBowl2D 0).toReal ≤ ε
  rw [hα_eq]
  set m : ℕ := Nat.floor (‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ / α)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hδ_ne : δ ≠ 0 := by norm_num [δ]
  have hstep_eq :
      directionalDescentStep x₀ dStar δ α m = x₀ + ((m : ℝ) * α) • optimalUnitDir x₀ 0 :=
    directionalDescentStep_smul x₀ (optimalUnitDir x₀ 0) hδ_ne α m
  have hxm_mem : x₀ + ((m : ℝ) * α) • optimalUnitDir x₀ 0 ∈
      {x : EuclideanSpace ℝ (Fin 2) | radialPiecewiseBowl2D x ≠ ⊤} := by
    rw [setOf_radialPiecewiseBowl2D_ne_top, Metric.mem_closedBall, dist_zero_right]
    have hm_le : (m : ℝ) * α ≤ 3 / 2 :=
      ((le_div_iff₀ hα_pos).mp
        (Nat.floor_le (div_nonneg (norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) - x₀))
          hα_pos.le))).trans_eq hx₀_sub_norm
    have hm_nn : 0 ≤ (m : ℝ) * α := mul_nonneg (Nat.cast_nonneg m) hα_pos.le
    have hvec :
        x₀ + ((m : ℝ) * α) • optimalUnitDir x₀ 0 = (1 - (m : ℝ) * α * (3 / 2)⁻¹) • x₀ := by
      rw [optimalUnitDir_def, hx₀_sub_norm, zero_sub, smul_neg, smul_neg, smul_smul, sub_smul,
        one_smul, sub_eq_add_neg]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hx₀_norm]
    linarith
  have hd_zero : ‖optimalUnitDir x₀ 0 - optimalUnitDir x₀ 0‖ ≤
      ε / (2 * ((3 : NNReal) : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖) := by
    rw [sub_self, norm_zero]; positivity
  obtain ⟨hm_le_eps, heps_opt⟩ :=
    lipschitz_directional_eps_optimal lipschitzOnWith_radialPiecewiseBowl2D
      (by norm_num) (by simp) hx₀_ne hε hd_zero hxm_mem
  rw [hstep_eq]
  refine ⟨hxm_mem, hm_le_eps.trans_eq ?_, heps_opt⟩
  rw [hx₀_sub_norm]; push_cast; ring

end NonConvexWitness2D

end Papers.arxiv_2408_14308
