module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "$K-$frames for Super
   Hilbert Spaces", arXiv:2407.00857, https://arxiv.org/abs/2407.00857v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Papers.arxiv_2407_00857.KDualityAndBases

/-!
# $K$-Frames, $L$-Frames, and $K \oplus L$-Frames for Super Hilbert Spaces

This module formalizes the relationship between $K$-frames on a Hilbert space $H_1$, $L$-frames on
a Hilbert space $H_2$, and $(K \oplus L)$-frames on the super Hilbert space $H_1 \oplus H_2$,
modeled on the canonical $L^2$ direct sum `WithLp 2 (H₁ × H₂)`, proved under standard Lean axioms.

We define the coordinate projections `projFstOp` ($P_1$) and `projSndOp` ($P_2$), direct-sum
indexed families `directSumSeq` ($\{x_i \oplus y_i\}$), and block-diagonal bounded operators
`directSumOp` ($K \oplus L$). We establish orthogonal-projection properties of $P_1, P_2$,
componentwise characterization of Bessel sequences, explicit synthesis/analysis/frame operator
formulas on $H_1 \oplus H_2$, componentwise $M$-frame and $(K \oplus L)$-frame bounds, existence
of countable $(K \oplus L)$-frames on separable Hilbert spaces, the Hilbert adjoint formula
$(K \oplus L)^* = K^* \oplus L^*$, the diagonal obstruction for $\{x_i \oplus x_i\}$, sufficient
conditions via orthogonal analysis ranges (with an explicit subspace-projection witness),
range-into-image-of-kernel necessary conditions, non-minimality obstructions (with even/odd shift
operators `basisEvenShift` and `basisOddShift`), and the Riesz-basis obstruction for ordinary
direct-sum frames.

## Main declarations

* Super-space carriers and operators: `projFstOp`, `projSndOp`, `directSumSeq`, `directSumOp`,
  `adjoint_directSumOp`.
* Coordinate projections: `isIdempotentElem_projFstOp`, `isSelfAdjoint_projFstOp`,
  `range_projFstOp`, `projFstOp_eq_starProjection`, `isIdempotentElem_projSndOp`,
  `isSelfAdjoint_projSndOp`, `range_projSndOp`, `projSndOp_eq_starProjection`.
* Bessel characterization and frame operators: `IsBesselWithBound.of_directSumSeq_left`,
  `IsBesselWithBound.of_directSumSeq_right`, `IsBesselWithBound.directSumSeq`,
  `isBesselSeq_directSumSeq_iff`, `synthesisOp_directSumSeq_apply`,
  `analysisOp_directSumSeq_apply`, `frameOp_directSumSeq_apply`,
  `frameOp_directSumSeq_eq_blockOp`.
* Necessary bounds, existence, and diagonal obstruction: `IsKFrameWithBounds.fst_comp_bounds`,
  `IsKFrameWithBounds.snd_comp_bounds`, `prop2_4_bounds_of_isKFrameWithBounds`,
  `IsKFrameWithBounds.of_directSumOp`, `IsKFrame.of_directSumOp`, `IsParsevalKFrame.of_directSumOp`,
  `exists_isParsevalFrameSeq_nat`, `exists_isKFrame_directSumSeq`,
  `isKFrame_directSumSeq_self_iff_of_bessel_pair`, `isKFrame_directSumSeq_self_iff`,
  `not_isKFrame_directSumSeq_self_of_ne_zero`.
* Sufficient orthogonality condition and projection witness:
  `IsKFrame.directSumSeq_of_inner_analysisOp_eq_zero`, `IsKFrame.directSumSeq_of_range_orthogonal`,
  `mulFourSubspace`, `oddSubspace`, `mulFourProj`, `oddProj`, `mulFourSubspace_le_orthogonal`,
  `isKFrame_directSumSeq_mulFourProj_oddProj`, `example_mulFourProj_oddProj_lp`.
* Range-kernel obstruction, minimality corollaries, even/odd shifts, and Riesz-basis obstruction:
  `range_le_map_ker_of_isKFrame_directSumSeq`, `IsKFrame.range_le_map_ker_of_directSumSeq`,
  `eq_zero_right_of_isKMinimalFrame_left`, `eq_zero_left_of_isKMinimalFrame_right`,
  `eq_zero_both_of_isKMinimalFrame`, `not_isKFrame_directSumSeq_of_isKMinimalFrame`,
  `basisEvenShift`, `basisOddShift`, `not_isKFrame_directSumSeq_basisEvenShift_basisOddShift`,
  `example_basisEvenShift_basisOddShift_lp`, `not_isFrameSeq_directSumSeq_of_isRieszBasis`,
  `not_exists_isFrameSeq_directSumSeq_of_isRieszBasis`.

## Source correspondence

From Section 2.1 of `main.tex` (`arXiv:2407.00857v1`):

* Proposition 2.1 (, lines 191–212): `projFstOp`, `projSndOp`,
  `isIdempotentElem_projFstOp`, `isSelfAdjoint_projFstOp`, `range_projFstOp`,
  `coe_range_projFstOp`, `projFstOp_eq_starProjection`, `isIdempotentElem_projSndOp`,
  `isSelfAdjoint_projSndOp`, `range_projSndOp`, `coe_range_projSndOp`,
  `projSndOp_eq_starProjection`.
* Proposition 2.2 (lines 214–232): `IsBesselWithBound.of_directSumSeq_left`,
  `IsBesselWithBound.of_directSumSeq_right`, `IsBesselWithBound.directSumSeq`,
  `isBesselSeq_directSumSeq_iff`.
* Proposition 2.3 (, lines 234–265): `synthesisOp_directSumSeq_apply`,
  `analysisOp_directSumSeq_apply`, `analysisOp_directSumSeq_toLp`, `frameOp_directSumSeq_apply`,
  `frameOp_directSumSeq_eq_blockOp`.
* Proposition 2.4 (, lines 267–293): `eq_toLp_fstL_comp_sndL_comp`,
  `adjoint_fstL_comp_apply`, `adjoint_sndL_comp_apply`, `IsKFrameWithBounds.fst_comp_bounds`,
  `IsKFrameWithBounds.snd_comp_bounds`, `prop2_4_bounds_of_isKFrameWithBounds`.
* Corollary 2.5 (, lines 295–310): `IsKFrameWithBounds.of_directSumOp`,
  `IsKFrame.of_directSumOp`, `IsParsevalKFrame.of_directSumOp`.
* Corollary 2.6 (lines 311–316): `exists_isParsevalFrameSeq_nat`, `exists_isKFrame_directSumSeq`.
* Lemma 2.7 (lines 318–329): `adjoint_directSumOp`.
* Proposition 2.8 (, lines 331–340):
  `isKFrame_directSumSeq_self_iff_of_bessel_pair`, `isKFrame_directSumSeq_self_iff`.
* Example 2.9 (lines 342–344): `not_isKFrame_directSumSeq_self_of_ne_zero`.
* Proposition 2.10 (, lines 347–363):
  `IsKFrame.directSumSeq_of_inner_analysisOp_eq_zero`, `IsKFrame.directSumSeq_of_range_orthogonal`.
* Example 2.11 (lines 365–374): `mulFourSubspace`, `oddSubspace`, `mulFourProj`, `oddProj`,
  `mulFourSubspace_le_orthogonal`, `range_analysisOp_mulFourProj_le_orthogonal`,
  `isKFrame_directSumSeq_mulFourProj_oddProj`, `example_mulFourProj_oddProj_lp`.
* Proposition 2.12 (, lines 377–391): `range_le_map_ker_of_isKFrame_directSumSeq`,
  `IsKFrame.range_le_map_ker_of_directSumSeq`.
* Corollary 2.13 (, lines 393–409): `eq_zero_right_of_isKMinimalFrame_left`,
  `eq_zero_left_of_isKMinimalFrame_right`, `eq_zero_both_of_isKMinimalFrame`,
  `not_isKFrame_directSumSeq_of_isKMinimalFrame`.
* Example 2.14 (lines 410–413): `basisEvenShift`, `basisOddShift`, `basisEvenShift_ne_zero`,
  `basisOddShift_ne_zero`, `isKMinimalFrame_basisEvenShift`, `isKMinimalFrame_basisOddShift`,
  `not_isKFrame_directSumSeq_basisEvenShift_basisOddShift`,
  `example_basisEvenShift_basisOddShift_lp`.
* Corollary 2.15 (lines 414–419): `not_isFrameSeq_directSumSeq_of_isRieszBasis`,
  `not_exists_isFrameSeq_directSumSeq_of_isRieszBasis`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2407_00857

/-! ### Coordinate projections, direct-sum sequences, and block-diagonal operators -/

section CarriersAndProjections

section Projections

variable (𝕜 H₁ H₂ : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Coordinate projection `P₁ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)` onto the first
summand `H₁ ⊕ 0`, sending `z` to `(z.fst, 0)`. -/
def projFstOp : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  WithLp.inlL 2 𝕜 H₁ H₂ ∘L WithLp.fstL 2 𝕜 H₁ H₂

/-- Coordinate projection `P₂ : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)` onto the second
summand `0 ⊕ H₂`, sending `z` to `(0, z.snd)`. -/
def projSndOp : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  WithLp.inrL 2 𝕜 H₁ H₂ ∘L WithLp.sndL 2 𝕜 H₁ H₂

/-- Definitional equation for `projFstOp`. -/
theorem projFstOp_def :
    projFstOp 𝕜 H₁ H₂ = WithLp.inlL 2 𝕜 H₁ H₂ ∘L WithLp.fstL 2 𝕜 H₁ H₂ := rfl
/-- Definitional equation for `projSndOp`. -/
theorem projSndOp_def :
    projSndOp 𝕜 H₁ H₂ = WithLp.inrL 2 𝕜 H₁ H₂ ∘L WithLp.sndL 2 𝕜 H₁ H₂ := rfl
/-- Pointwise evaluation `projFstOp 𝕜 H₁ H₂ z = WithLp.toLp 2 (z.fst, 0)`. -/
@[simp, grind =] theorem projFstOp_apply (z : WithLp 2 (H₁ × H₂)) :
    projFstOp 𝕜 H₁ H₂ z = WithLp.toLp 2 (z.fst, 0) := rfl
/-- Pointwise evaluation `projSndOp 𝕜 H₁ H₂ z = WithLp.toLp 2 (0, z.snd)`. -/
@[simp, grind =] theorem projSndOp_apply (z : WithLp 2 (H₁ × H₂)) :
    projSndOp 𝕜 H₁ H₂ z = WithLp.toLp 2 (0, z.snd) := rfl
/-- First coordinate of `projFstOp 𝕜 H₁ H₂ z`. -/
theorem fst_projFstOp_apply (z : WithLp 2 (H₁ × H₂)) : (projFstOp 𝕜 H₁ H₂ z).fst = z.fst := rfl
/-- Second coordinate of `projFstOp 𝕜 H₁ H₂ z`. -/
theorem snd_projFstOp_apply (z : WithLp 2 (H₁ × H₂)) : (projFstOp 𝕜 H₁ H₂ z).snd = 0 := rfl
/-- Evaluation of `projFstOp` on `WithLp.toLp 2 (u, v)`. -/
theorem projFstOp_toLp (u : H₁) (v : H₂) :
    projFstOp 𝕜 H₁ H₂ (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (u, 0) := rfl
/-- First coordinate of `projSndOp 𝕜 H₁ H₂ z`. -/
theorem fst_projSndOp_apply (z : WithLp 2 (H₁ × H₂)) : (projSndOp 𝕜 H₁ H₂ z).fst = 0 := rfl
/-- Second coordinate of `projSndOp 𝕜 H₁ H₂ z`. -/
theorem snd_projSndOp_apply (z : WithLp 2 (H₁ × H₂)) : (projSndOp 𝕜 H₁ H₂ z).snd = z.snd := rfl
/-- Evaluation of `projSndOp` on `WithLp.toLp 2 (u, v)`. -/
theorem projSndOp_toLp (u : H₁) (v : H₂) :
    projSndOp 𝕜 H₁ H₂ (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (0, v) := rfl
/-- Partition of unity `projFstOp + projSndOp = .id`. -/
theorem projFstOp_add_projSndOp :
    projFstOp 𝕜 H₁ H₂ + projSndOp 𝕜 H₁ H₂ = .id 𝕜 (WithLp 2 (H₁ × H₂)) :=
  WithLp.inlL_comp_fstL_add_inrL_comp_sndL 2 𝕜 H₁ H₂
/-- Composition idempotence `projFstOp ∘L projFstOp = projFstOp`. -/
@[simp, grind =] theorem projFstOp_comp_self :
    projFstOp 𝕜 H₁ H₂ ∘L projFstOp 𝕜 H₁ H₂ = projFstOp 𝕜 H₁ H₂ := by
  ext z; exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
/-- Composition idempotence `projSndOp ∘L projSndOp = projSndOp`. -/
@[simp, grind =] theorem projSndOp_comp_self :
    projSndOp 𝕜 H₁ H₂ ∘L projSndOp 𝕜 H₁ H₂ = projSndOp 𝕜 H₁ H₂ := by
  ext z; exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
/-- Mutual annihilation `projFstOp ∘L projSndOp = 0`. -/
@[simp, grind =] theorem projFstOp_comp_projSndOp :
    projFstOp 𝕜 H₁ H₂ ∘L projSndOp 𝕜 H₁ H₂ = 0 := by
  ext z; exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
/-- Mutual annihilation `projSndOp ∘L projFstOp = 0`. -/
@[simp, grind =] theorem projSndOp_comp_projFstOp :
    projSndOp 𝕜 H₁ H₂ ∘L projFstOp 𝕜 H₁ H₂ = 0 := by
  ext z; exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
/-- Ring idempotence `IsIdempotentElem (projFstOp 𝕜 H₁ H₂)`. -/
theorem isIdempotentElem_projFstOp : IsIdempotentElem (projFstOp 𝕜 H₁ H₂) :=
  projFstOp_comp_self 𝕜 H₁ H₂
/-- Ring idempotence `IsIdempotentElem (projSndOp 𝕜 H₁ H₂)`. -/
theorem isIdempotentElem_projSndOp : IsIdempotentElem (projSndOp 𝕜 H₁ H₂) :=
  projSndOp_comp_self 𝕜 H₁ H₂

/-- The range of `projFstOp 𝕜 H₁ H₂` equals the range of `WithLp.inlL 2 𝕜 H₁ H₂` (`H₁ ⊕ 0`). -/
theorem range_projFstOp :
    LinearMap.range (projFstOp 𝕜 H₁ H₂ : WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) =
      LinearMap.range (WithLp.inlL 2 𝕜 H₁ H₂ : H₁ →ₗ[𝕜] WithLp 2 (H₁ × H₂)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩; exact ⟨z.fst, rfl⟩
  · rintro _ ⟨u, rfl⟩; exact ⟨WithLp.toLp 2 (u, 0), rfl⟩

/-- Membership characterization `z ∈ LinearMap.range (projFstOp 𝕜 H₁ H₂) ↔ z.snd = 0`. -/
theorem mem_range_projFstOp_iff (z : WithLp 2 (H₁ × H₂)) :
    z ∈ LinearMap.range (projFstOp 𝕜 H₁ H₂ : WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) ↔
      z.snd = 0 := by
  refine ⟨?_, fun hz ↦ ⟨z, WithLp.ofLp_injective 2 <| Prod.ext rfl hz.symm⟩⟩
  rintro ⟨w, rfl⟩; rfl

/-- Underlying carrier set of `LinearMap.range (projFstOp 𝕜 H₁ H₂)` is `{z | z.snd = 0}`. -/
theorem coe_range_projFstOp :
    (LinearMap.range (projFstOp 𝕜 H₁ H₂ : WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) :
        Set (WithLp 2 (H₁ × H₂))) = {z | z.snd = 0} := by
  ext z; exact mem_range_projFstOp_iff 𝕜 H₁ H₂ z

/-- The range of `projSndOp 𝕜 H₁ H₂` equals the range of `WithLp.inrL 2 𝕜 H₁ H₂` (`0 ⊕ H₂`). -/
theorem range_projSndOp :
    LinearMap.range (projSndOp 𝕜 H₁ H₂ : WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) =
      LinearMap.range (WithLp.inrL 2 𝕜 H₁ H₂ : H₂ →ₗ[𝕜] WithLp 2 (H₁ × H₂)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩; exact ⟨z.snd, rfl⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨WithLp.toLp 2 (0, v), rfl⟩

/-- Membership characterization `z ∈ LinearMap.range (projSndOp 𝕜 H₁ H₂) ↔ z.fst = 0`. -/
theorem mem_range_projSndOp_iff (z : WithLp 2 (H₁ × H₂)) :
    z ∈ LinearMap.range (projSndOp 𝕜 H₁ H₂ : WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) ↔
      z.fst = 0 := by
  refine ⟨?_, fun hz ↦ ⟨z, WithLp.ofLp_injective 2 <| Prod.ext hz.symm rfl⟩⟩
  rintro ⟨w, rfl⟩; rfl

/-- Underlying carrier set of `LinearMap.range (projSndOp 𝕜 H₁ H₂)` is `{z | z.fst = 0}`. -/
theorem coe_range_projSndOp :
    (LinearMap.range (projSndOp 𝕜 H₁ H₂ : WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) :
        Set (WithLp 2 (H₁ × H₂))) = {z | z.fst = 0} := by
  ext z; exact mem_range_projSndOp_iff 𝕜 H₁ H₂ z

/-- Orthogonal-projection witness for the first coordinate summand `H₁ ⊕ 0`. -/
instance hasOrthogonalProjection_range_inlL :
    (LinearMap.range (WithLp.inlL 2 𝕜 H₁ H₂ : H₁ →ₗ[𝕜] WithLp 2 (H₁ × H₂))).HasOrthogonalProjection
    where
  exists_orthogonal z := by
    refine ⟨WithLp.toLp 2 (z.fst, 0), ⟨z.fst, rfl⟩, ?_⟩
    rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩; simp [WithLp.prod_inner_apply]

/-- Orthogonal-projection witness for the second coordinate summand `0 ⊕ H₂`. -/
instance hasOrthogonalProjection_range_inrL :
    (LinearMap.range (WithLp.inrL 2 𝕜 H₁ H₂ : H₂ →ₗ[𝕜] WithLp 2 (H₁ × H₂))).HasOrthogonalProjection
    where
  exists_orthogonal z := by
    refine ⟨WithLp.toLp 2 (0, z.snd), ⟨z.snd, rfl⟩, ?_⟩
    rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩; simp [WithLp.prod_inner_apply]

/-- Identification of `projFstOp 𝕜 H₁ H₂` with `Submodule.starProjection` onto `H₁ ⊕ 0`. -/
theorem projFstOp_eq_starProjection :
    projFstOp 𝕜 H₁ H₂ =
      (LinearMap.range (WithLp.inlL 2 𝕜 H₁ H₂ : H₁ →ₗ[𝕜] WithLp 2 (H₁ × H₂))).starProjection := by
  ext z; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨z.fst, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩; simp [WithLp.prod_inner_apply]

/-- Identification of `projSndOp 𝕜 H₁ H₂` with `Submodule.starProjection` onto `0 ⊕ H₂`. -/
theorem projSndOp_eq_starProjection :
    projSndOp 𝕜 H₁ H₂ =
      (LinearMap.range (WithLp.inrL 2 𝕜 H₁ H₂ : H₂ →ₗ[𝕜] WithLp 2 (H₁ × H₂))).starProjection := by
  ext z; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨z.snd, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩; simp [WithLp.prod_inner_apply]

section CompleteProjections

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Hilbert self-adjointness `(projFstOp 𝕜 H₁ H₂).adjoint = projFstOp 𝕜 H₁ H₂`. -/
@[simp, grind =] theorem adjoint_projFstOp :
    (projFstOp 𝕜 H₁ H₂).adjoint = projFstOp 𝕜 H₁ H₂ := by
  rw [projFstOp_def, adjoint_comp, WithLp.adjoint_fstL, WithLp.adjoint_inlL]
/-- Hilbert self-adjointness `(projSndOp 𝕜 H₁ H₂).adjoint = projSndOp 𝕜 H₁ H₂`. -/
@[simp, grind =] theorem adjoint_projSndOp :
    (projSndOp 𝕜 H₁ H₂).adjoint = projSndOp 𝕜 H₁ H₂ := by
  rw [projSndOp_def, adjoint_comp, WithLp.adjoint_sndL, WithLp.adjoint_inrL]
/-- `projFstOp 𝕜 H₁ H₂` is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_projFstOp : IsSelfAdjoint (projFstOp 𝕜 H₁ H₂) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_projFstOp 𝕜 H₁ H₂)
/-- `projSndOp 𝕜 H₁ H₂` is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_projSndOp : IsSelfAdjoint (projSndOp 𝕜 H₁ H₂) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_projSndOp 𝕜 H₁ H₂)

end CompleteProjections

end Projections

section DirectSumSeq

variable {H₁ H₂ ι : Type*}

/-- Direct-sum sequence `i ↦ WithLp.toLp 2 (x i, y i)` in `WithLp 2 (H₁ × H₂)`. -/
def directSumSeq (x : ι → H₁) (y : ι → H₂) : ι → WithLp 2 (H₁ × H₂) :=
  fun i ↦ WithLp.toLp 2 (x i, y i)
/-- Definitional equation for `directSumSeq`. -/
theorem directSumSeq_def (x : ι → H₁) (y : ι → H₂) :
    directSumSeq x y = fun i ↦ WithLp.toLp 2 (x i, y i) := rfl
/-- Evaluation of `directSumSeq x y` at index `i`. -/
@[simp, grind =] theorem directSumSeq_apply (x : ι → H₁) (y : ι → H₂) (i : ι) :
    directSumSeq x y i = WithLp.toLp 2 (x i, y i) := rfl
/-- First coordinate of `directSumSeq x y i`. -/
theorem fst_directSumSeq_apply (x : ι → H₁) (y : ι → H₂) (i : ι) :
    (directSumSeq x y i).fst = x i := rfl
/-- Second coordinate of `directSumSeq x y i`. -/
theorem snd_directSumSeq_apply (x : ι → H₁) (y : ι → H₂) (i : ι) :
    (directSumSeq x y i).snd = y i := rfl
/-- Direct sum of two zero families is the zero family in `WithLp 2 (H₁ × H₂)`. -/
@[simp, grind =] theorem directSumSeq_zero_zero [AddCommGroup H₁] [AddCommGroup H₂] :
    directSumSeq (fun _ : ι ↦ (0 : H₁)) (fun _ : ι ↦ (0 : H₂)) =
      fun _ : ι ↦ (0 : WithLp 2 (H₁ × H₂)) := rfl
/-- Every family `z : ι → WithLp 2 (H₁ × H₂)` decomposes as the `directSumSeq` of its first and
second coordinates. -/
@[simp] theorem directSumSeq_fst_snd (z : ι → WithLp 2 (H₁ × H₂)) :
    directSumSeq (fun i ↦ (z i).fst) (fun i ↦ (z i).snd) = z := rfl
/-- Coordinate decomposition witness `z = directSumSeq x y` for any family in `WithLp 2 (H₁ × H₂)`.
-/
theorem exists_eq_directSumSeq (z : ι → WithLp 2 (H₁ × H₂)) :
    ∃ (x : ι → H₁) (y : ι → H₂), z = directSumSeq x y :=
  ⟨fun i ↦ (z i).fst, fun i ↦ (z i).snd, rfl⟩

end DirectSumSeq

section DirectSumOp

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Block-diagonal bounded linear operator `K ⊕ L` on `WithLp 2 (H₁ × H₂)`, defined as
`ContinuousLinearMap.blockOp K 0 0 L`. -/
def directSumOp (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) :
    WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  ContinuousLinearMap.blockOp K 0 0 L
/-- Definitional equation for `directSumOp`. -/
theorem directSumOp_def (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) :
    directSumOp K L = ContinuousLinearMap.blockOp K 0 0 L := rfl
/-- Pointwise evaluation `directSumOp K L z = WithLp.toLp 2 (K z.fst, L z.snd)`. -/
@[simp, grind =] theorem directSumOp_apply (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    directSumOp K L z = WithLp.toLp 2 (K z.fst, L z.snd) := by simp [directSumOp_def]
/-- First coordinate `(directSumOp K L z).fst = K z.fst`. -/
theorem fst_directSumOp_apply (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    (directSumOp K L z).fst = K z.fst := by simp [directSumOp_apply]
/-- Second coordinate `(directSumOp K L z).snd = L z.snd`. -/
theorem snd_directSumOp_apply (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    (directSumOp K L z).snd = L z.snd := by simp [directSumOp_apply]
/-- Evaluation of `directSumOp K L` on `WithLp.toLp 2 (a, b)`. -/
theorem directSumOp_toLp (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) (a : H₁) (b : H₂) :
    directSumOp K L (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (K a, L b) := by
  simp [directSumOp_apply]
/-- Action of `directSumOp K L` on `directSumSeq x y`. -/
theorem directSumOp_directSumSeq (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) (x : ι → H₁) (y : ι → H₂) :
    (fun i ↦ directSumOp K L (directSumSeq x y i)) =
      directSumSeq (fun i ↦ K (x i)) (fun i ↦ L (y i)) := by
  ext i : 1; simp [directSumOp_apply, directSumSeq_apply]
/-- The block-diagonal operator `0 ⊕ 0` is `0`. -/
@[simp, grind =] theorem directSumOp_zero :
    directSumOp (0 : H₁ →L[𝕜] H₁) (0 : H₂ →L[𝕜] H₂) = 0 := by
  rw [directSumOp_def, ContinuousLinearMap.blockOp_zero]
/-- The block-diagonal operator `.id ⊕ .id` is `.id`. -/
@[simp, grind =] theorem directSumOp_id :
    directSumOp (.id 𝕜 H₁) (.id 𝕜 H₂) = .id 𝕜 (WithLp 2 (H₁ × H₂)) := by
  rw [directSumOp_def, ContinuousLinearMap.blockOp_id]
/-- Composition `(K₁ ⊕ L₁) ∘L (K₂ ⊕ L₂) = (K₁ ∘L K₂) ⊕ (L₁ ∘L L₂)`. -/
@[simp, grind =] theorem directSumOp_comp (K₁ K₂ : H₁ →L[𝕜] H₁) (L₁ L₂ : H₂ →L[𝕜] H₂) :
    directSumOp K₁ L₁ ∘L directSumOp K₂ L₂ = directSumOp (K₁ ∘L K₂) (L₁ ∘L L₂) := by
  simp [directSumOp_def]
/-- Equality characterization `directSumOp K₁ L₁ = directSumOp K₂ L₂ ↔ K₁ = K₂ ∧ L₁ = L₂`. -/
@[grind =] theorem directSumOp_eq_iff {K₁ K₂ : H₁ →L[𝕜] H₁} {L₁ L₂ : H₂ →L[𝕜] H₂} :
    directSumOp K₁ L₁ = directSumOp K₂ L₂ ↔ K₁ = K₂ ∧ L₁ = L₂ := by
  simp [directSumOp_def, ContinuousLinearMap.blockOp_eq_iff]
/-- Vanishing characterization `directSumOp K L = 0 ↔ K = 0 ∧ L = 0`. -/
theorem directSumOp_eq_zero_iff {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} :
    directSumOp K L = 0 ↔ K = 0 ∧ L = 0 := by rw [← directSumOp_zero, directSumOp_eq_iff]
/-- Squared norm identity `‖directSumOp K L z‖ ^ 2 = ‖K z.fst‖ ^ 2 + ‖L z.snd‖ ^ 2`. -/
theorem norm_directSumOp_apply_sq (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    ‖directSumOp K L z‖ ^ 2 = ‖K z.fst‖ ^ 2 + ‖L z.snd‖ ^ 2 := by
  simp [directSumOp_apply, WithLp.prod_norm_sq_eq_of_L2]

/-- **Hilbert Adjoint of a Block-Diagonal Operator**: `(K ⊕ L)^* = K^* ⊕ L^*`. -/
@[simp, grind =] theorem adjoint_directSumOp [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) :
    (directSumOp K L).adjoint = directSumOp K.adjoint L.adjoint := by
  simp [directSumOp_def, ContinuousLinearMap.adjoint_blockOp]

/-- Squared norm identity for `(directSumOp K L).adjoint z`. -/
theorem norm_adjoint_directSumOp_apply_sq [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    ‖(directSumOp K L).adjoint z‖ ^ 2 = ‖K.adjoint z.fst‖ ^ 2 + ‖L.adjoint z.snd‖ ^ 2 := by
  rw [adjoint_directSumOp, norm_directSumOp_apply_sq]

end DirectSumOp

end CarriersAndProjections

/-! ### Bessel characterization and associated operators on $H_1 \oplus H_2$ -/

section BesselAndOperators

section Bessel

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- If `directSumSeq x y` is Bessel with bound `B`, then `x` is Bessel with bound `B`. -/
theorem IsBesselWithBound.of_directSumSeq_left {x : ι → H₁} {y : ι → H₂} {B : ℝ}
    (hxy : IsBesselWithBound 𝕜 (directSumSeq x y) B) : IsBesselWithBound 𝕜 x B := by
  rw [isBesselWithBound_iff] at hxy ⊢
  refine ⟨hxy.1, fun u ↦ ?_⟩
  have hz := hxy.2 (WithLp.toLp 2 (u, (0 : H₂)))
  have hinner : ∀ i : ι,
      ⟪directSumSeq x y i, WithLp.toLp 2 (u, (0 : H₂))⟫_𝕜 = ⟪x i, u⟫_𝕜 := fun i ↦ by
    simp [directSumSeq_apply, WithLp.prod_inner_apply]
  have hnorm : ‖WithLp.toLp 2 (u, (0 : H₂))‖ = ‖u‖ := (WithLp.inlLi 2 𝕜 H₁ H₂).norm_map u
  simpa only [hinner, hnorm] using hz

/-- If `directSumSeq x y` is Bessel with bound `B`, then `y` is Bessel with bound `B`. -/
theorem IsBesselWithBound.of_directSumSeq_right {x : ι → H₁} {y : ι → H₂} {B : ℝ}
    (hxy : IsBesselWithBound 𝕜 (directSumSeq x y) B) : IsBesselWithBound 𝕜 y B := by
  rw [isBesselWithBound_iff] at hxy ⊢
  refine ⟨hxy.1, fun v ↦ ?_⟩
  have hz := hxy.2 (WithLp.toLp 2 ((0 : H₁), v))
  have hinner : ∀ i : ι,
      ⟪directSumSeq x y i, WithLp.toLp 2 ((0 : H₁), v)⟫_𝕜 = ⟪y i, v⟫_𝕜 := fun i ↦ by
    simp [directSumSeq_apply, WithLp.prod_inner_apply]
  have hnorm : ‖WithLp.toLp 2 ((0 : H₁), v)‖ = ‖v‖ := (WithLp.inrLi 2 𝕜 H₁ H₂).norm_map v
  simpa only [hinner, hnorm] using hz

/-- If `x` is Bessel with bound `B₁` and `y` is Bessel with bound `B₂`, then `directSumSeq x y`
is Bessel with bound `2 * max B₁ B₂`. -/
theorem IsBesselWithBound.directSumSeq {x : ι → H₁} {y : ι → H₂} {B₁ B₂ : ℝ}
    (hx : IsBesselWithBound 𝕜 x B₁) (hy : IsBesselWithBound 𝕜 y B₂) :
    IsBesselWithBound 𝕜 (Papers.arxiv_2407_00857.directSumSeq x y) (2 * max B₁ B₂) := by
  rw [isBesselWithBound_iff]
  have hB : 0 < max B₁ B₂ := hx.pos.trans_le (le_max_left B₁ B₂)
  refine ⟨by positivity, fun z ↦ ?_⟩
  have hdom : Summable (fun i ↦ 2 * ‖⟪x i, z.fst⟫_𝕜‖ ^ 2 + 2 * ‖⟪y i, z.snd⟫_𝕜‖ ^ 2) :=
    ((hx.summable z.fst).mul_left 2).add ((hy.summable z.snd).mul_left 2)
  have hle : ∀ i : ι, ‖⟪Papers.arxiv_2407_00857.directSumSeq x y i, z⟫_𝕜‖ ^ 2 ≤
      2 * ‖⟪x i, z.fst⟫_𝕜‖ ^ 2 + 2 * ‖⟪y i, z.snd⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [directSumSeq_apply, WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    set a := ‖⟪x i, z.fst⟫_𝕜‖
    set b := ‖⟪y i, z.snd⟫_𝕜‖
    calc ‖⟪x i, z.fst⟫_𝕜 + ⟪y i, z.snd⟫_𝕜‖ ^ 2 ≤ (a + b) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsum : Summable (fun i ↦ ‖⟪Papers.arxiv_2407_00857.directSumSeq x y i, z⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  refine ⟨hsum, (hsum.tsum_le_tsum hle hdom).trans ?_⟩
  rw [Summable.tsum_add ((hx.summable z.fst).mul_left 2) ((hy.summable z.snd).mul_left 2),
    tsum_mul_left, tsum_mul_left, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : B₁ ≤ max B₁ B₂ := le_max_left B₁ B₂
  have h2 : B₂ ≤ max B₁ B₂ := le_max_right B₁ B₂
  nlinarith [hx.tsum_le z.fst, hy.tsum_le z.snd, sq_nonneg ‖z.fst‖, sq_nonneg ‖z.snd‖]

/-- **Componentwise Characterization of Direct-Sum Bessel Sequences**: `directSumSeq x y` is a
Bessel sequence in `WithLp 2 (H₁ × H₂)` if and only if `x` is Bessel in `H₁` and `y` is Bessel
in `H₂`. -/
@[simp, grind =] theorem isBesselSeq_directSumSeq_iff {x : ι → H₁} {y : ι → H₂} :
    IsBesselSeq 𝕜 (directSumSeq x y) ↔ IsBesselSeq 𝕜 x ∧ IsBesselSeq 𝕜 y := by
  simp only [isBesselSeq_iff]
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨⟨B, hB.of_directSumSeq_left⟩, ⟨B, hB.of_directSumSeq_right⟩⟩,
    fun ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ ↦ ⟨2 * max B₁ B₂, hB₁.directSumSeq hB₂⟩⟩

/-- Operator identity for the analysis operator of `directSumSeq x y` when `x` and `y` are Bessel
sequences. -/
theorem analysisOp_directSumSeq_eq {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) :
    analysisOp (𝕜 := 𝕜) (directSumSeq x y) =
      analysisOp (𝕜 := 𝕜) x ∘L WithLp.fstL 2 𝕜 H₁ H₂ +
        analysisOp (𝕜 := 𝕜) y ∘L WithLp.sndL 2 𝕜 H₁ H₂ := by
  have hxy : IsBesselSeq 𝕜 (directSumSeq x y) := isBesselSeq_directSumSeq_iff.mpr ⟨hx, hy⟩
  ext z i
  simp [analysisOp_apply hxy, analysisOp_apply hx, analysisOp_apply hy, WithLp.prod_inner_apply]

/-- Pointwise evaluation `θ(z) = θ₁(z.fst) + θ₂(z.snd)` for the analysis operator of a direct-sum
Bessel sequence. -/
theorem analysisOp_directSumSeq_apply {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) (z : WithLp 2 (H₁ × H₂)) :
    analysisOp (𝕜 := 𝕜) (directSumSeq x y) z =
      analysisOp (𝕜 := 𝕜) x z.fst + analysisOp (𝕜 := 𝕜) y z.snd := by
  rw [analysisOp_directSumSeq_eq hx hy, add_apply, comp_apply, comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply]

/-- Evaluation `θ(u ⊕ v) = θ₁(u) + θ₂(v)` of `analysisOp (directSumSeq x y)` on `WithLp.toLp 2`.
-/
theorem analysisOp_directSumSeq_toLp {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) (u : H₁) (v : H₂) :
    analysisOp (𝕜 := 𝕜) (directSumSeq x y) (WithLp.toLp 2 (u, v)) =
      analysisOp (𝕜 := 𝕜) x u + analysisOp (𝕜 := 𝕜) y v :=
  analysisOp_directSumSeq_apply hx hy (WithLp.toLp 2 (u, v))

end Bessel

section SynthesisAndFrameOp

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Operator identity for the synthesis operator of `directSumSeq x y` when `x` and `y` are Bessel
sequences. -/
theorem synthesisOp_directSumSeq_eq {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) :
    synthesisOp (𝕜 := 𝕜) (directSumSeq x y) =
      WithLp.inlL 2 𝕜 H₁ H₂ ∘L synthesisOp (𝕜 := 𝕜) x +
        WithLp.inrL 2 𝕜 H₁ H₂ ∘L synthesisOp (𝕜 := 𝕜) y := by
  rw [← adjoint_analysisOp, analysisOp_directSumSeq_eq hx hy, map_add, adjoint_comp, adjoint_comp,
    WithLp.adjoint_fstL, WithLp.adjoint_sndL, adjoint_analysisOp, adjoint_analysisOp]

/-- Pointwise evaluation `T(a) = T₁(a) ⊕ T₂(a)` for the synthesis operator of a direct-sum Bessel
sequence. -/
theorem synthesisOp_directSumSeq_apply {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) (a : lp (fun _ : ι ↦ 𝕜) 2) :
    synthesisOp (𝕜 := 𝕜) (directSumSeq x y) a =
      WithLp.toLp 2 (synthesisOp (𝕜 := 𝕜) x a, synthesisOp (𝕜 := 𝕜) y a) := by
  rw [synthesisOp_directSumSeq_eq hx hy]
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- Pointwise evaluation `S(z) = (S₁(z.fst) + T₁ θ₂(z.snd)) ⊕ (S₂(z.snd) + T₂ θ₁(z.fst))` for the
frame operator of a direct-sum Bessel sequence. -/
theorem frameOp_directSumSeq_apply {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) (z : WithLp 2 (H₁ × H₂)) :
    frameOp (𝕜 := 𝕜) (directSumSeq x y) z =
      WithLp.toLp 2
        (frameOp (𝕜 := 𝕜) x z.fst + synthesisOp (𝕜 := 𝕜) x (analysisOp (𝕜 := 𝕜) y z.snd),
          frameOp (𝕜 := 𝕜) y z.snd + synthesisOp (𝕜 := 𝕜) y (analysisOp (𝕜 := 𝕜) x z.fst)) := by
  rw [frameOp_apply, analysisOp_directSumSeq_apply hx hy, synthesisOp_directSumSeq_apply hx hy,
    map_add, map_add, ← frameOp_apply, ← frameOp_apply,
    add_comm (synthesisOp (𝕜 := 𝕜) y (analysisOp (𝕜 := 𝕜) x z.fst)) (frameOp (𝕜 := 𝕜) y z.snd)]

/-- Evaluation of `frameOp (directSumSeq x y)` on `WithLp.toLp 2 (u, v)`. -/
theorem frameOp_directSumSeq_toLp {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) (u : H₁) (v : H₂) :
    frameOp (𝕜 := 𝕜) (directSumSeq x y) (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2
        (frameOp (𝕜 := 𝕜) x u + synthesisOp (𝕜 := 𝕜) x (analysisOp (𝕜 := 𝕜) y v),
          frameOp (𝕜 := 𝕜) y v + synthesisOp (𝕜 := 𝕜) y (analysisOp (𝕜 := 𝕜) x u)) :=
  frameOp_directSumSeq_apply hx hy (WithLp.toLp 2 (u, v))

/-- `2 × 2` block-operator representation `[[S₁, T₁ θ₂], [T₂ θ₁, S₂]]` of the frame operator of
`directSumSeq x y`. -/
theorem frameOp_directSumSeq_eq_blockOp {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) :
    frameOp (𝕜 := 𝕜) (directSumSeq x y) =
      ContinuousLinearMap.blockOp (frameOp (𝕜 := 𝕜) x)
        (synthesisOp (𝕜 := 𝕜) x ∘L analysisOp (𝕜 := 𝕜) y)
        (synthesisOp (𝕜 := 𝕜) y ∘L analysisOp (𝕜 := 𝕜) x)
        (frameOp (𝕜 := 𝕜) y) := by
  ext z
  rw [frameOp_directSumSeq_apply hx hy, ContinuousLinearMap.blockOp_apply]
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl (add_comm _ _)

end SynthesisAndFrameOp

end BesselAndOperators

/-! ### Componentwise bounds for $M$-frames and $(K \oplus L)$-frames, and existence -/

section BoundsAndExistence

section Bounds

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Coordinate decomposition `M z = (M₁ z, M₂ z)` for any bounded operator `M` on
`WithLp 2 (H₁ × H₂)`. -/
theorem eq_toLp_fstL_comp_sndL_comp
    (M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) (z : WithLp 2 (H₁ × H₂)) :
    M z = WithLp.toLp 2 ((WithLp.fstL 2 𝕜 H₁ H₂ ∘L M) z, (WithLp.sndL 2 𝕜 H₁ H₂ ∘L M) z) := rfl

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Adjoint formula `M₁^*(u) = M^*(u ⊕ 0)` for `M₁ = fstL ∘L M`. -/
theorem adjoint_fstL_comp_apply
    (M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) (u : H₁) :
    (WithLp.fstL 2 𝕜 H₁ H₂ ∘L M).adjoint u = M.adjoint (WithLp.toLp 2 (u, 0)) := by
  rw [adjoint_comp, WithLp.adjoint_fstL, comp_apply, WithLp.inlL_apply]

/-- Adjoint formula `M₂^*(v) = M^*(0 ⊕ v)` for `M₂ = sndL ∘L M`. -/
theorem adjoint_sndL_comp_apply
    (M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) (v : H₂) :
    (WithLp.sndL 2 𝕜 H₁ H₂ ∘L M).adjoint v = M.adjoint (WithLp.toLp 2 (0, v)) := by
  rw [adjoint_comp, WithLp.adjoint_sndL, comp_apply, WithLp.inrL_apply]

/-- First-component necessary inequalities for an `M`-frame `directSumSeq x y` with bounds
`(A, B)`. -/
theorem IsKFrameWithBounds.fst_comp_bounds
    {M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)} {x : ι → H₁} {y : ι → H₂} {A B : ℝ}
    (hM : IsKFrameWithBounds M (directSumSeq x y) A B) (u : H₁) :
    Summable (fun i ↦ ‖⟪x i, u⟫_𝕜‖ ^ 2) ∧
      A * ‖(WithLp.fstL 2 𝕜 H₁ H₂ ∘L M).adjoint u‖ ^ 2 ≤ (∑' i, ‖⟪x i, u⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪x i, u⟫_𝕜‖ ^ 2) ≤ B * ‖u‖ ^ 2 := by
  obtain ⟨_, _, hbounds⟩ := isKFrameWithBounds_iff.mp hM
  have hz := hbounds (WithLp.toLp 2 (u, (0 : H₂)))
  have hinner : ∀ i : ι,
      ⟪directSumSeq x y i, WithLp.toLp 2 (u, (0 : H₂))⟫_𝕜 = ⟪x i, u⟫_𝕜 := fun i ↦ by
    simp [directSumSeq_apply, WithLp.prod_inner_apply]
  have hnorm : ‖WithLp.toLp 2 (u, (0 : H₂))‖ = ‖u‖ := (WithLp.inlLi 2 𝕜 H₁ H₂).norm_map u
  rw [adjoint_fstL_comp_apply]
  simpa only [hinner, hnorm] using hz

/-- Second-component necessary inequalities for an `M`-frame `directSumSeq x y` with bounds
`(A, B)`. -/
theorem IsKFrameWithBounds.snd_comp_bounds
    {M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)} {x : ι → H₁} {y : ι → H₂} {A B : ℝ}
    (hM : IsKFrameWithBounds M (directSumSeq x y) A B) (v : H₂) :
    Summable (fun i ↦ ‖⟪y i, v⟫_𝕜‖ ^ 2) ∧
      A * ‖(WithLp.sndL 2 𝕜 H₁ H₂ ∘L M).adjoint v‖ ^ 2 ≤ (∑' i, ‖⟪y i, v⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪y i, v⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2 := by
  obtain ⟨_, _, hbounds⟩ := isKFrameWithBounds_iff.mp hM
  have hz := hbounds (WithLp.toLp 2 ((0 : H₁), v))
  have hinner : ∀ i : ι,
      ⟪directSumSeq x y i, WithLp.toLp 2 ((0 : H₁), v)⟫_𝕜 = ⟪y i, v⟫_𝕜 := fun i ↦ by
    simp [directSumSeq_apply, WithLp.prod_inner_apply]
  have hnorm : ‖WithLp.toLp 2 ((0 : H₁), v)‖ = ‖v‖ := (WithLp.inrLi 2 𝕜 H₁ H₂).norm_map v
  rw [adjoint_sndL_comp_apply]
  simpa only [hinner, hnorm] using hz

/-- Combined first- and second-component frame inequalities for an `M`-frame `directSumSeq x y`
with bounds `(A, B)`. -/
theorem prop2_4_bounds_of_isKFrameWithBounds
    {M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)} {x : ι → H₁} {y : ι → H₂} {A B : ℝ}
    (hM : IsKFrameWithBounds M (directSumSeq x y) A B) :
    (∀ u : H₁, Summable (fun i ↦ ‖⟪x i, u⟫_𝕜‖ ^ 2) ∧
      A * ‖(WithLp.fstL 2 𝕜 H₁ H₂ ∘L M).adjoint u‖ ^ 2 ≤ (∑' i, ‖⟪x i, u⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪x i, u⟫_𝕜‖ ^ 2) ≤ B * ‖u‖ ^ 2) ∧
    (∀ v : H₂, Summable (fun i ↦ ‖⟪y i, v⟫_𝕜‖ ^ 2) ∧
      A * ‖(WithLp.sndL 2 𝕜 H₁ H₂ ∘L M).adjoint v‖ ^ 2 ≤ (∑' i, ‖⟪y i, v⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪y i, v⟫_𝕜‖ ^ 2) ≤ B * ‖v‖ ^ 2) :=
  ⟨hM.fst_comp_bounds, hM.snd_comp_bounds⟩

/-- If `directSumSeq x y` is a `(K ⊕ L)`-frame with bounds `(A, B)`, then `x` is a `K`-frame with
bounds `(A, B)` and `y` is an `L`-frame with bounds `(A, B)`. -/
theorem IsKFrameWithBounds.of_directSumOp {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} {A B : ℝ}
    (h : IsKFrameWithBounds (directSumOp K L) (directSumSeq x y) A B) :
    IsKFrameWithBounds K x A B ∧ IsKFrameWithBounds L y A B := by
  obtain ⟨hA, hB, -⟩ := isKFrameWithBounds_iff.mp h
  rw [isKFrameWithBounds_iff, isKFrameWithBounds_iff]
  refine ⟨⟨hA, hB, fun u ↦ ?_⟩, ⟨hA, hB, fun v ↦ ?_⟩⟩
  · have hu := h.fst_comp_bounds u
    have hnorm : ‖(WithLp.fstL 2 𝕜 H₁ H₂ ∘L directSumOp K L).adjoint u‖ = ‖K.adjoint u‖ := by
      rw [adjoint_fstL_comp_apply, adjoint_directSumOp, directSumOp_toLp, map_zero]
      exact (WithLp.inlLi 2 𝕜 H₁ H₂).norm_map (K.adjoint u)
    simpa only [hnorm] using hu
  · have hv := h.snd_comp_bounds v
    have hnorm : ‖(WithLp.sndL 2 𝕜 H₁ H₂ ∘L directSumOp K L).adjoint v‖ = ‖L.adjoint v‖ := by
      rw [adjoint_sndL_comp_apply, adjoint_directSumOp, directSumOp_toLp, map_zero]
      exact (WithLp.inrLi 2 𝕜 H₁ H₂).norm_map (L.adjoint v)
    simpa only [hnorm] using hv

/-- **Componentwise Consequence of $(K \oplus L)$-Frames**: if `directSumSeq x y` is a
`(directSumOp K L)`-frame for `WithLp 2 (H₁ × H₂)`, then `x` is a `K`-frame for `H₁` and `y` is
an `L`-frame for `H₂`. -/
theorem IsKFrame.of_directSumOp {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (h : IsKFrame (directSumOp K L) (directSumSeq x y)) :
    IsKFrame K x ∧ IsKFrame L y := by
  obtain ⟨A, B, hAB⟩ := isKFrame_iff.mp h
  obtain ⟨hx, hy⟩ := hAB.of_directSumOp
  exact ⟨hx.isKFrame, hy.isKFrame⟩

/-- If `directSumSeq x y` is a Parseval `(K ⊕ L)`-frame, then `x` is a Parseval `K`-frame and `y`
is a Parseval `L`-frame. -/
theorem IsParsevalKFrame.of_directSumOp {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂}
    (h : IsParsevalKFrame (directSumOp K L) (directSumSeq x y)) :
    IsParsevalKFrame K x ∧ IsParsevalKFrame L y := by
  rw [isParsevalKFrame_iff] at h
  rw [isParsevalKFrame_iff, isParsevalKFrame_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hu := h (WithLp.toLp 2 (u, (0 : H₂)))
    have hinner : ∀ i : ι,
        ⟪directSumSeq x y i, WithLp.toLp 2 (u, (0 : H₂))⟫_𝕜 = ⟪x i, u⟫_𝕜 := fun i ↦ by
      simp [directSumSeq_apply, WithLp.prod_inner_apply]
    have hnorm : ‖(directSumOp K L).adjoint (WithLp.toLp 2 (u, (0 : H₂)))‖ ^ 2 =
        ‖K.adjoint u‖ ^ 2 := by
      simp
    simpa only [hinner, hnorm] using hu
  · have hv := h (WithLp.toLp 2 ((0 : H₁), v))
    have hinner : ∀ i : ι,
        ⟪directSumSeq x y i, WithLp.toLp 2 ((0 : H₁), v)⟫_𝕜 = ⟪y i, v⟫_𝕜 := fun i ↦ by
      simp [directSumSeq_apply, WithLp.prod_inner_apply]
    have hnorm : ‖(directSumOp K L).adjoint (WithLp.toLp 2 ((0 : H₁), v))‖ ^ 2 =
        ‖L.adjoint v‖ ^ 2 := by
      simp
    simpa only [hinner, hnorm] using hv

/-- If `directSumSeq x y` is an ordinary Parseval frame for `WithLp 2 (H₁ × H₂)`, then `x` is a
Parseval frame for `H₁` and `y` is a Parseval frame for `H₂`. -/
theorem IsParsevalFrameSeq.of_directSumSeq {x : ι → H₁} {y : ι → H₂}
    (h : IsParsevalFrameSeq 𝕜 (directSumSeq x y)) :
    IsParsevalFrameSeq 𝕜 x ∧ IsParsevalFrameSeq 𝕜 y := by
  have hk : IsParsevalKFrame (directSumOp (.id 𝕜 H₁) (.id 𝕜 H₂)) (directSumSeq x y) := by
    rw [directSumOp_id]
    exact isParsevalKFrame_id_iff_isParsevalFrameSeq.mpr h
  obtain ⟨hx, hy⟩ := hk.of_directSumOp
  exact ⟨isParsevalKFrame_id_iff_isParsevalFrameSeq.mp hx,
    isParsevalKFrame_id_iff_isParsevalFrameSeq.mp hy⟩

end Bounds

section Existence

/-- Every separable complete Hilbert space `E` over `𝕜` admits an `ℕ`-indexed Parseval frame
(obtained by embedding a `HilbertBasis` into `ℕ` and padding unused indices with `0`). -/
theorem exists_isParsevalFrameSeq_nat (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ z : ℕ → E, IsParsevalFrameSeq 𝕜 z := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have : Countable w := by
    obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
    have hnonempty : ∀ i : w, (Metric.ball (b i) (1 / 2 : ℝ) ∩ s).Nonempty := fun i ↦
      hs_dense.inter_open_nonempty (Metric.ball (b i) (1 / 2 : ℝ)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by norm_num))
    let g : w → s := fun i ↦ ⟨(hnonempty i).choose, (hnonempty i).choose_spec.2⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have hi : dist (g i : E) (b i) < 1 / 2 := Metric.mem_ball.mp (hnonempty i).choose_spec.1
      have hj : dist (g j : E) (b j) < 1 / 2 := Metric.mem_ball.mp (hnonempty j).choose_spec.1
      have hsame : (g i : E) = (g j : E) := congrArg Subtype.val hij
      have hdist_lt : dist (b i) (b j) < 1 := by
        calc dist (b i) (b j)
            ≤ dist (b i) (g i : E) + dist (g i : E) (b j) := dist_triangle _ _ _
          _ = dist (g i : E) (b i) + dist (g j : E) (b j) := by rw [dist_comm (b i), hsame]
          _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
          _ = 1 := by norm_num
      have horth : ⟪b i, b j⟫_𝕜 = 0 := b.orthonormal.2 hne
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        have hsub : ⟪b i - b j, b i - b j⟫_𝕜 = 2 := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
            inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, b.orthonormal.1 j, horth,
            inner_eq_zero_symm.mp horth]
          norm_num
        have hre := congrArg RCLike.re hsub
        simpa [inner_self_eq_norm_sq] using hre
      rw [dist_eq_norm] at hdist_lt
      have hlt_sq : ‖b i - b j‖ ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ hdist_lt (norm_nonneg _) (by norm_num)
      linarith
    have : Countable s := hs_count.to_subtype
    exact hg_inj.countable
  obtain ⟨f, hf⟩ := exists_injective_nat w
  let z : ℕ → E := fun n ↦ if h : ∃ i : w, f i = n then b h.choose else 0
  have hzf : ∀ i : w, z (f i) = b i := fun i ↦ by
    dsimp only [z]
    split_ifs with hex
    · exact congrArg b (hf hex.choose_spec)
    · exact (hex ⟨i, rfl⟩).elim
  refine ⟨z, isParsevalFrameSeq_iff.mpr fun u ↦ ?_⟩
  let φ : ℕ → ℝ := fun n ↦ ‖⟪z n, u⟫_𝕜‖ ^ 2
  have hsupp : ∀ n ∉ Set.range f, φ n = 0 := fun n hn ↦ by
    have hzn : z n = 0 := by
      dsimp only [z]
      split_ifs with hex
      · exact (hn ⟨hex.choose, hex.choose_spec⟩).elim
      · rfl
    simp [φ, hzn]
  have hcomp : φ ∘ f = fun i : w ↦ ‖⟪b i, u⟫_𝕜‖ ^ 2 := by
    ext i; simp [φ, Function.comp_apply, hzf]
  obtain ⟨hb_sum, hb_tsum⟩ := isParsevalFrameSeq_iff.mp (isParsevalFrameSeq_hilbertBasis b) u
  have hcf_sum : Summable (φ ∘ f) := by rwa [hcomp]
  have hφ_sum : Summable φ := (hf.summable_iff hsupp).mp hcf_sum
  have hsupp' : Function.support φ ⊆ Set.range f := fun n hn ↦
    by_contra fun hnr ↦ hn (hsupp n hnr)
  have hφ_tsum : (∑' n : ℕ, φ n) = ‖u‖ ^ 2 := by
    rw [← Function.Injective.tsum_eq hf hsupp']
    exact (congrArg tsum hcomp).trans hb_tsum
  exact ⟨hφ_sum, hφ_tsum⟩

/-- **Existence of Direct-Sum $(K \oplus L)$-Frames**: on separable Hilbert spaces `H₁` and `H₂`,
for any bounded operators `K : H₁ →L[𝕜] H₁` and `L : H₂ →L[𝕜] H₂`, there exist a `K`-frame
`x : ℕ → H₁` and an `L`-frame `y : ℕ → H₂` such that `directSumSeq x y` is a
`(directSumOp K L)`-frame for `WithLp 2 (H₁ × H₂)`. -/
theorem exists_isKFrame_directSumSeq {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂]
    (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) :
    ∃ (x : ℕ → H₁) (y : ℕ → H₂),
      IsKFrame K x ∧ IsKFrame L y ∧ IsKFrame (directSumOp K L) (directSumSeq x y) := by
  have : TopologicalSpace.SeparableSpace (WithLp 2 (H₁ × H₂)) := by
    obtain ⟨s₁, hs₁_c, hs₁_d⟩ := TopologicalSpace.exists_countable_dense H₁
    obtain ⟨s₂, hs₂_c, hs₂_d⟩ := TopologicalSpace.exists_countable_dense H₂
    refine ⟨⟨(fun p : H₁ × H₂ ↦ WithLp.toLp 2 p) '' (s₁ ×ˢ s₂), (hs₁_c.prod hs₂_c).image _, ?_⟩⟩
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu_s₁, hu_d⟩ := Metric.mem_closure_iff.mp (hs₁_d z.fst) (ε / 2) (half_pos hε)
    obtain ⟨v, hv_s₂, hv_d⟩ := Metric.mem_closure_iff.mp (hs₂_d z.snd) (ε / 2) (half_pos hε)
    refine ⟨WithLp.toLp 2 (u, v), ⟨(u, v), ⟨hu_s₁, hv_s₂⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hu_d hv_d ⊢
    have hsq : ‖z - WithLp.toLp 2 (u, v)‖ ^ 2 < ε ^ 2 := by
      have hfst : (z - WithLp.toLp 2 (u, v)).fst = z.fst - u := rfl
      have hsnd : (z - WithLp.toLp 2 (u, v)).snd = z.snd - v := rfl
      rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]
      have h1 : ‖z.fst - u‖ ^ 2 < (ε / 2) ^ 2 :=
        pow_lt_pow_left₀ hu_d (norm_nonneg _) (by norm_num)
      have h2 : ‖z.snd - v‖ ^ 2 < (ε / 2) ^ 2 :=
        pow_lt_pow_left₀ hv_d (norm_nonneg _) (by norm_num)
      nlinarith
    by_contra! hge
    have hle := pow_le_pow_left₀ hε.le hge 2
    linarith
  obtain ⟨z, hz⟩ := exists_isParsevalFrameSeq_nat 𝕜 (WithLp 2 (H₁ × H₂))
  let x : ℕ → H₁ := fun n ↦ K (z n).fst
  let y : ℕ → H₂ := fun n ↦ L (z n).snd
  have hmap : (fun n ↦ directSumOp K L (z n)) = directSumSeq x y := by
    ext n : 1; simp [x, y, directSumOp_apply, directSumSeq_apply]
  have hKL : IsKFrame (directSumOp K L) (directSumSeq x y) :=
    hmap ▸ hz.isFrameSeq.isKFrame_map (directSumOp K L)
  obtain ⟨hK, hL⟩ := IsKFrame.of_directSumOp hKL
  exact ⟨x, y, hK, hL, hKL⟩

end Existence

end BoundsAndExistence

/-! ### Diagonal obstruction for $\{x_i \oplus x_i\}$ -/

section DiagonalObstruction

variable {𝕜 H ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Diagonal Obstruction for Direct-Sum $(K \oplus L)$-Frames**: for a Bessel sequence `x` in
`H` and bounded operators `K, L : H →L[𝕜] H`, `directSumSeq x x` is a `(directSumOp K L)`-frame
for `WithLp 2 (H × H)` if and only if `K = 0 ∧ L = 0`. -/
theorem isKFrame_directSumSeq_self_iff {K L : H →L[𝕜] H} {x : ι → H} (hx : IsBesselSeq 𝕜 x) :
    IsKFrame (directSumOp K L) (directSumSeq x x) ↔ K = 0 ∧ L = 0 := by
  refine ⟨fun hframe ↦ ?_, ?_⟩
  · obtain ⟨A, B, hAB⟩ := isKFrame_iff.mp hframe
    obtain ⟨hA, _, hbounds⟩ := isKFrameWithBounds_iff.mp hAB
    have hadj : ∀ u : H, K.adjoint u = 0 ∧ L.adjoint u = 0 := fun u ↦ by
      let z : WithLp 2 (H × H) := WithLp.toLp 2 (u, -u)
      have hinner : ∀ i : ι, ⟪directSumSeq x x i, z⟫_𝕜 = 0 := fun i ↦ by
        simp [z, directSumSeq_apply, WithLp.prod_inner_apply]
      have hlow := (hbounds z).2.1
      simp only [hinner, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        tsum_zero, norm_adjoint_directSumOp_apply_sq, z, WithLp.toLp_fst, WithLp.toLp_snd,
        map_neg, norm_neg] at hlow
      have hsum_le : ‖K.adjoint u‖ ^ 2 + ‖L.adjoint u‖ ^ 2 ≤ 0 := by nlinarith
      have hK0 : ‖K.adjoint u‖ ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg ‖L.adjoint u‖]) (sq_nonneg _)
      have hL0 : ‖L.adjoint u‖ ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg ‖K.adjoint u‖]) (sq_nonneg _)
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hK0), norm_eq_zero.mp (sq_eq_zero_iff.mp hL0)⟩
    have hKadj : K.adjoint = 0 := ContinuousLinearMap.ext fun u ↦ (hadj u).1
    have hLadj : L.adjoint = 0 := ContinuousLinearMap.ext fun u ↦ (hadj u).2
    exact ⟨by rw [← K.adjoint_adjoint, hKadj, map_zero],
      by rw [← L.adjoint_adjoint, hLadj, map_zero]⟩
  · rintro ⟨rfl, rfl⟩
    rw [directSumOp_zero, isKFrame_zero_iff_isBesselSeq, isBesselSeq_directSumSeq_iff]
    exact ⟨hx, hx⟩

/-- Variant of `isKFrame_directSumSeq_self_iff` assuming `IsBesselSeq 𝕜 (directSumSeq x y)`. -/
theorem isKFrame_directSumSeq_self_iff_of_bessel_pair {K L : H →L[𝕜] H} {x y : ι → H}
    (hxy : IsBesselSeq 𝕜 (directSumSeq x y)) :
    IsKFrame (directSumOp K L) (directSumSeq x x) ↔ K = 0 ∧ L = 0 :=
  isKFrame_directSumSeq_self_iff (isBesselSeq_directSumSeq_iff.mp hxy).1

/-- For any nonzero bounded operator `K ≠ 0` and any `K`-frame `x`, the diagonal sequence
`directSumSeq x x` is never a `(directSumOp K K)`-frame for `WithLp 2 (H × H)`. -/
theorem not_isKFrame_directSumSeq_self_of_ne_zero {K : H →L[𝕜] H} (hK : K ≠ 0) {x : ι → H}
    (hx : IsKFrame K x) : ¬ IsKFrame (directSumOp K K) (directSumSeq x x) := fun h ↦
  hK ((isKFrame_directSumSeq_self_iff hx.isBesselSeq).mp h).1

end DiagonalObstruction

/-! ### Sufficient condition via orthogonal analysis ranges and subspace-projection example -/

section OrthogonalRangeSufficiency

section Sufficiency

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- When `⟪θ₁ u, θ₂ v⟫ = 0` for all `u, v`, the cross operators `T₁ ∘L θ₂` and `T₂ ∘L θ₁` vanish
and `frameOp (directSumSeq x y) = directSumOp (frameOp x) (frameOp y)`. -/
theorem frameOp_directSumSeq_eq_directSumOp_of_inner_analysisOp_eq_zero
    {x : ι → H₁} {y : ι → H₂} (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y)
    (horth : ∀ (u : H₁) (v : H₂), ⟪analysisOp (𝕜 := 𝕜) x u, analysisOp (𝕜 := 𝕜) y v⟫_𝕜 = 0) :
    frameOp (𝕜 := 𝕜) (directSumSeq x y) =
      directSumOp (frameOp (𝕜 := 𝕜) x) (frameOp (𝕜 := 𝕜) y) := by
  have h12 : synthesisOp (𝕜 := 𝕜) x ∘L analysisOp (𝕜 := 𝕜) y = 0 := by
    ext v
    refine ext_inner_right 𝕜 fun u ↦ ?_
    rw [comp_apply, zero_apply, inner_zero_left, inner_synthesisOp_left,
      inner_eq_zero_symm.mpr (horth u v)]
  have h21 : synthesisOp (𝕜 := 𝕜) y ∘L analysisOp (𝕜 := 𝕜) x = 0 := by
    ext u
    refine ext_inner_right 𝕜 fun v ↦ ?_
    rw [comp_apply, zero_apply, inner_zero_left, inner_synthesisOp_left, horth u v]
  rw [frameOp_directSumSeq_eq_blockOp hx hy, h12, h21, ← directSumOp_def]

/-- Quantitative version of sufficient orthogonality: if `x` has `K`-frame bounds `(A₁, B₁)`, `y`
has `L`-frame bounds `(A₂, B₂)`, and `∀ u v, ⟪analysisOp x u, analysisOp y v⟫_𝕜 = 0`, then
`directSumSeq x y` has `(directSumOp K L)`-frame bounds `(min A₁ A₂, max B₁ B₂)`. -/
theorem IsKFrameWithBounds.directSumSeq_of_inner_analysisOp_eq_zero
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂} {A₁ B₁ A₂ B₂ : ℝ}
    (hx : IsKFrameWithBounds K x A₁ B₁) (hy : IsKFrameWithBounds L y A₂ B₂)
    (horth : ∀ (u : H₁) (v : H₂), ⟪analysisOp (𝕜 := 𝕜) x u, analysisOp (𝕜 := 𝕜) y v⟫_𝕜 = 0) :
    IsKFrameWithBounds (directSumOp K L) (directSumSeq x y) (min A₁ A₂) (max B₁ B₂) := by
  have hx_b : IsBesselSeq 𝕜 x := hx.isBesselWithBound.isBesselSeq
  have hy_b : IsBesselSeq 𝕜 y := hy.isBesselWithBound.isBesselSeq
  have hxy_b : IsBesselSeq 𝕜 (directSumSeq x y) := isBesselSeq_directSumSeq_iff.mpr ⟨hx_b, hy_b⟩
  obtain ⟨hA₁, hB₁, hx_bd⟩ := isKFrameWithBounds_iff.mp hx
  obtain ⟨hA₂, _, hy_bd⟩ := isKFrameWithBounds_iff.mp hy
  rw [isKFrameWithBounds_iff]
  refine ⟨lt_min hA₁ hA₂, hB₁.trans_le (le_max_left B₁ B₂), fun z ↦ ⟨hxy_b.summable z, ?_⟩⟩
  have hpyth : (∑' i, ‖⟪directSumSeq x y i, z⟫_𝕜‖ ^ 2) =
      (∑' i, ‖⟪x i, z.fst⟫_𝕜‖ ^ 2) + (∑' i, ‖⟪y i, z.snd⟫_𝕜‖ ^ 2) := by
    rw [← norm_analysisOp_sq hxy_b z, analysisOp_directSumSeq_apply hx_b hy_b z,
      ← norm_analysisOp_sq hx_b, ← norm_analysisOp_sq hy_b]
    simp only [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth z.fst z.snd)]
  rw [hpyth, norm_adjoint_directSumOp_apply_sq, WithLp.prod_norm_sq_eq_of_L2]
  have hmin1 : min A₁ A₂ ≤ A₁ := min_le_left A₁ A₂
  have hmin2 : min A₁ A₂ ≤ A₂ := min_le_right A₁ A₂
  have hmax1 : B₁ ≤ max B₁ B₂ := le_max_left B₁ B₂
  have hmax2 : B₂ ≤ max B₁ B₂ := le_max_right B₁ B₂
  exact ⟨by nlinarith [(hx_bd z.fst).2.1, (hy_bd z.snd).2.1,
      sq_nonneg ‖K.adjoint z.fst‖, sq_nonneg ‖L.adjoint z.snd‖],
    by nlinarith [(hx_bd z.fst).2.2, (hy_bd z.snd).2.2,
      sq_nonneg ‖z.fst‖, sq_nonneg ‖z.snd‖]⟩

/-- If `x` is a `K`-frame, `y` is an `L`-frame, and `∀ u v, ⟪analysisOp x u, analysisOp y v⟫_𝕜 = 0`,
then `directSumSeq x y` is a `(directSumOp K L)`-frame. -/
theorem IsKFrame.directSumSeq_of_inner_analysisOp_eq_zero
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hx : IsKFrame K x) (hy : IsKFrame L y)
    (horth : ∀ (u : H₁) (v : H₂), ⟪analysisOp (𝕜 := 𝕜) x u, analysisOp (𝕜 := 𝕜) y v⟫_𝕜 = 0) :
    IsKFrame (directSumOp K L) (directSumSeq x y) := by
  obtain ⟨A₁, B₁, hx_bd⟩ := isKFrame_iff.mp hx
  obtain ⟨A₂, B₂, hy_bd⟩ := isKFrame_iff.mp hy
  exact (hx_bd.directSumSeq_of_inner_analysisOp_eq_zero hy_bd horth).isKFrame

/-- **Sufficient Orthogonality Condition for Direct-Sum $(K \oplus L)$-Frames**: if `x` is a
`K`-frame for `H₁`, `y` is an `L`-frame for `H₂`, and `LinearMap.range (analysisOp x) ≤
(LinearMap.range (analysisOp y))ᗮ` in `lp (fun _ : ι ↦ 𝕜) 2`, then `directSumSeq x y` is a
`(directSumOp K L)`-frame for `WithLp 2 (H₁ × H₂)`. -/
theorem IsKFrame.directSumSeq_of_range_orthogonal
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hx : IsKFrame K x) (hy : IsKFrame L y)
    (horth : LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) ≤
      (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ) :
    IsKFrame (directSumOp K L) (directSumSeq x y) := by
  refine hx.directSumSeq_of_inner_analysisOp_eq_zero hy fun u v ↦ ?_
  have hmem := horth ⟨u, rfl⟩
  exact (Submodule.mem_orthogonal' _ _).mp hmem _ ⟨v, rfl⟩

end Sufficiency

section ProjectionExample

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Closed subspace spanned by `{e (4 * (k + 1)) | k : ℕ}` for an orthonormal basis `e`. -/
def mulFourSubspace (e : HilbertBasis ℕ 𝕜 H) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e (4 * (k + 1)))).topologicalClosure
/-- Definitional equation for `mulFourSubspace`. -/
theorem mulFourSubspace_def (e : HilbertBasis ℕ 𝕜 H) :
    mulFourSubspace e =
      (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e (4 * (k + 1)))).topologicalClosure := rfl
/-- Closed subspace spanned by `{e (2 * k + 1) | k : ℕ}` for an orthonormal basis `e`. -/
def oddSubspace (e : HilbertBasis ℕ 𝕜 H) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e (2 * k + 1))).topologicalClosure
/-- Definitional equation for `oddSubspace`. -/
theorem oddSubspace_def (e : HilbertBasis ℕ 𝕜 H) :
    oddSubspace e =
      (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e (2 * k + 1))).topologicalClosure := rfl

/-- The closed subspaces `mulFourSubspace e` and `oddSubspace e` are mutually orthogonal. -/
theorem mulFourSubspace_le_orthogonal (e : HilbertBasis ℕ 𝕜 H) :
    mulFourSubspace e ≤ (oddSubspace e)ᗮ := by
  let S₁ : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun k : ℕ ↦ e (4 * (k + 1)))
  let S₂ : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun m : ℕ ↦ e (2 * m + 1))
  have hS₁S₂ : S₁ ≤ S₂ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    have hsub : S₂ ≤ LinearMap.ker (innerSL 𝕜 (e (4 * (k + 1))) : H →ₗ[𝕜] 𝕜) := by
      rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact e.orthonormal.2 (by omega)
    exact fun y hy ↦ hsub hy
  have hcl₁ : S₁.topologicalClosure ≤ S₂ᗮ :=
    S₁.topologicalClosure_minimal hS₁S₂ S₂.isClosed_orthogonal
  have hS₂_le : S₂ ≤ (S₁.topologicalClosure)ᗮ := by
    intro v hv; rw [Submodule.mem_orthogonal']; intro u hu
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' S₂ u).mp (hcl₁ hu) v hv)
  have hcl₂ : S₂.topologicalClosure ≤ (S₁.topologicalClosure)ᗮ :=
    S₂.topologicalClosure_minimal hS₂_le S₁.topologicalClosure.isClosed_orthogonal
  intro u hu; rw [Submodule.mem_orthogonal']; intro v hv
  exact inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal' S₁.topologicalClosure v).mp (hcl₂ hv) u hu)

variable [CompleteSpace H]

/-- Orthogonal-projection instance for `mulFourSubspace e` on a complete Hilbert space. -/
instance hasOrthogonalProjection_mulFourSubspace (e : HilbertBasis ℕ 𝕜 H) :
    (mulFourSubspace e).HasOrthogonalProjection := by
  rw [mulFourSubspace_def]; infer_instance
/-- Orthogonal-projection instance for `oddSubspace e` on a complete Hilbert space. -/
instance hasOrthogonalProjection_oddSubspace (e : HilbertBasis ℕ 𝕜 H) :
    (oddSubspace e).HasOrthogonalProjection := by
  rw [oddSubspace_def]; infer_instance
/-- Orthogonal projection `P` onto `mulFourSubspace e`. -/
def mulFourProj (e : HilbertBasis ℕ 𝕜 H) : H →L[𝕜] H := (mulFourSubspace e).starProjection
/-- Definitional equation for `mulFourProj`. -/
theorem mulFourProj_def (e : HilbertBasis ℕ 𝕜 H) :
    mulFourProj e = (mulFourSubspace e).starProjection := rfl
/-- Orthogonal projection `Q` onto `oddSubspace e`. -/
def oddProj (e : HilbertBasis ℕ 𝕜 H) : H →L[𝕜] H := (oddSubspace e).starProjection
/-- Definitional equation for `oddProj`. -/
theorem oddProj_def (e : HilbertBasis ℕ 𝕜 H) :
    oddProj e = (oddSubspace e).starProjection := rfl

/-- Non-vanishing `mulFourProj e ≠ 0` of the orthogonal projection onto `mulFourSubspace e`. -/
theorem mulFourProj_ne_zero (e : HilbertBasis ℕ 𝕜 H) : mulFourProj e ≠ 0 := by
  intro h0
  have hmem : e 4 ∈ mulFourSubspace e :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨0, by norm_num⟩)
  have heq : mulFourProj e (e 4) = e 4 := by
    rw [mulFourProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  rw [h0, zero_apply] at heq
  have hnorm : ‖e 4‖ = 1 := e.orthonormal.1 4
  rw [← heq, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Non-vanishing `oddProj e ≠ 0` of the orthogonal projection onto `oddSubspace e`. -/
theorem oddProj_ne_zero (e : HilbertBasis ℕ 𝕜 H) : oddProj e ≠ 0 := by
  intro h0
  have hmem : e 1 ∈ oddSubspace e :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨0, by norm_num⟩)
  have heq : oddProj e (e 1) = e 1 := by
    rw [oddProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  rw [h0, zero_apply] at heq
  have hnorm : ‖e 1‖ = 1 := e.orthonormal.1 1
  rw [← heq, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Orthogonality of the analysis-operator ranges of `n ↦ mulFourProj e (e n)` and
`n ↦ oddProj e (e n)` in `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem range_analysisOp_mulFourProj_le_orthogonal (e : HilbertBasis ℕ 𝕜 H) :
    LinearMap.range
        (analysisOp (𝕜 := 𝕜) (fun n ↦ mulFourProj e (e n)) : H →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) ≤
      (LinearMap.range
        (analysisOp (𝕜 := 𝕜) (fun n ↦ oddProj e (e n)) : H →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2))ᗮ := by
  have he_b : IsBesselSeq 𝕜 e := isBesselSeq_of_orthonormal e.orthonormal
  have hP_b : IsBesselSeq 𝕜 (fun n ↦ mulFourProj e (e n)) := he_b.map (mulFourProj e)
  have hQ_b : IsBesselSeq 𝕜 (fun n ↦ oddProj e (e n)) := he_b.map (oddProj e)
  have hanP : ∀ x : H, analysisOp (𝕜 := 𝕜) (fun n ↦ mulFourProj e (e n)) x =
      analysisOp (𝕜 := 𝕜) e (mulFourProj e x) := fun x ↦ by
    ext n
    rw [analysisOp_apply hP_b, analysisOp_apply he_b, mulFourProj_def,
      Submodule.inner_starProjection_left_eq_right]
  have hanQ : ∀ y : H, analysisOp (𝕜 := 𝕜) (fun n ↦ oddProj e (e n)) y =
      analysisOp (𝕜 := 𝕜) e (oddProj e y) := fun y ↦ by
    ext n
    rw [analysisOp_apply hQ_b, analysisOp_apply he_b, oddProj_def,
      Submodule.inner_starProjection_left_eq_right]
  have hiso : IsOperatorIsometry (analysisOp (𝕜 := 𝕜) e) :=
    (isParsevalFrameSeq_hilbertBasis e).norm_analysisOp
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨y, rfl⟩
  change ⟪analysisOp (𝕜 := 𝕜) (fun n ↦ mulFourProj e (e n)) x,
      analysisOp (𝕜 := 𝕜) (fun n ↦ oddProj e (e n)) y⟫_𝕜 = 0
  rw [hanP x, hanQ y, hiso.inner_map_map]
  have hPx_mem : mulFourProj e x ∈ mulFourSubspace e := by
    rw [mulFourProj_def]
    exact Submodule.starProjection_apply_mem _ x
  have hQy_mem : oddProj e y ∈ oddSubspace e := by
    rw [oddProj_def]
    exact Submodule.starProjection_apply_mem _ y
  exact (Submodule.mem_orthogonal' _ _).mp
    (mulFourSubspace_le_orthogonal e hPx_mem) _ hQy_mem

/-- For any `e : HilbertBasis ℕ 𝕜 H`, `directSumSeq (fun n ↦ P (e n)) (fun n ↦ Q (e n))` is a
`(directSumOp P Q)`-frame for `WithLp 2 (H × H)`, where `P = mulFourProj e` and `Q = oddProj e`. -/
theorem isKFrame_directSumSeq_mulFourProj_oddProj (e : HilbertBasis ℕ 𝕜 H) :
    IsKFrame (directSumOp (mulFourProj e) (oddProj e))
      (directSumSeq (fun n ↦ mulFourProj e (e n)) (fun n ↦ oddProj e (e n))) :=
  IsKFrame.directSumSeq_of_range_orthogonal
    ((isFrameSeq_hilbertBasis e).isKFrame_map (mulFourProj e))
    ((isFrameSeq_hilbertBasis e).isKFrame_map (oddProj e))
    (range_analysisOp_mulFourProj_le_orthogonal e)

/-- Concrete instantiation of the orthogonal-projection direct-sum `(P ⊕ Q)`-frame on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem example_mulFourProj_oddProj_lp :
    let e := lpSingleHilbertBasis ℂ ℕ
    let P := mulFourProj e
    let Q := oddProj e
    P ≠ 0 ∧ Q ≠ 0 ∧ mulFourSubspace e ≤ (oddSubspace e)ᗮ ∧
      IsKFrame (directSumOp P Q) (directSumSeq (fun n ↦ P (e n)) (fun n ↦ Q (e n))) :=
  ⟨mulFourProj_ne_zero _, oddProj_ne_zero _, mulFourSubspace_le_orthogonal _,
    isKFrame_directSumSeq_mulFourProj_oddProj _⟩

end ProjectionExample

end OrthogonalRangeSufficiency

/-! ### Range-kernel necessary condition, minimality obstructions, and Riesz-basis corollary -/

section RangeKernelAndMinimality

section RangeKernel

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Range-into-Image-of-Kernel Necessary Condition for $(K \oplus L)$-Frames**: if `x` is a
`K`-frame for `H₁`, `y` is an `L`-frame for `H₂`, and `directSumSeq x y` is a
`(directSumOp K L)`-frame for `WithLp 2 (H₁ × H₂)`, then `R(K) ≤ T₁(N(T₂))` and
`R(L) ≤ T₂(N(T₁))`. -/
theorem range_le_map_ker_of_isKFrame_directSumSeq {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} (hx : IsKFrame K x) (hy : IsKFrame L y)
    (hxy : IsKFrame (directSumOp K L) (directSumSeq x y)) :
    LinearMap.range (K : H₁ →ₗ[𝕜] H₁) ≤
        Submodule.map (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁)
          (LinearMap.ker (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂)) ∧
      LinearMap.range (L : H₂ →ₗ[𝕜] H₂) ≤
        Submodule.map (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂)
          (LinearMap.ker (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁)) := by
  have hrange :=
    (isKFrame_iff_range_le_range_synthesisOp hxy.isBesselSeq (directSumOp K L)).mp hxy
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    have hmem : directSumOp K L (WithLp.toLp 2 (u, (0 : H₂))) ∈
        LinearMap.range (directSumOp K L :
          WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) := ⟨WithLp.toLp 2 (u, 0), rfl⟩
    obtain ⟨a, ha⟩ := hrange hmem
    change synthesisOp (𝕜 := 𝕜) (directSumSeq x y) a =
      directSumOp K L (WithLp.toLp 2 (u, 0)) at ha
    rw [synthesisOp_directSumSeq_apply hx.isBesselSeq hy.isBesselSeq, directSumOp_toLp,
      map_zero] at ha
    exact ⟨a, congrArg WithLp.snd ha, congrArg WithLp.fst ha⟩
  · rintro _ ⟨v, rfl⟩
    have hmem : directSumOp K L (WithLp.toLp 2 ((0 : H₁), v)) ∈
        LinearMap.range (directSumOp K L :
          WithLp 2 (H₁ × H₂) →ₗ[𝕜] WithLp 2 (H₁ × H₂)) := ⟨WithLp.toLp 2 (0, v), rfl⟩
    obtain ⟨a, ha⟩ := hrange hmem
    change synthesisOp (𝕜 := 𝕜) (directSumSeq x y) a =
      directSumOp K L (WithLp.toLp 2 (0, v)) at ha
    rw [synthesisOp_directSumSeq_apply hx.isBesselSeq hy.isBesselSeq, directSumOp_toLp,
      map_zero] at ha
    exact ⟨a, congrArg WithLp.fst ha, congrArg WithLp.snd ha⟩

/-- Variant of `range_le_map_ker_of_isKFrame_directSumSeq` deriving `IsKFrame K x` and
`IsKFrame L y` automatically from `hxy`. -/
theorem IsKFrame.range_le_map_ker_of_directSumSeq {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} (hxy : IsKFrame (directSumOp K L) (directSumSeq x y)) :
    LinearMap.range (K : H₁ →ₗ[𝕜] H₁) ≤
        Submodule.map (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁)
          (LinearMap.ker (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂)) ∧
      LinearMap.range (L : H₂ →ₗ[𝕜] H₂) ≤
        Submodule.map (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂)
          (LinearMap.ker (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁)) := by
  obtain ⟨hx, hy⟩ := IsKFrame.of_directSumOp hxy
  exact range_le_map_ker_of_isKFrame_directSumSeq hx hy hxy

/-- If `directSumSeq x y` is a `(directSumOp K L)`-frame and `x` is `K`-minimal, then `L = 0`. -/
theorem eq_zero_right_of_isKMinimalFrame_left {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} (hxy : IsKFrame (directSumOp K L) (directSumSeq x y))
    (hx : IsKMinimalFrame K x) : L = 0 := by
  have hker : LinearMap.ker (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁) = ⊥ :=
    (isKMinimalFrame_iff_ker_eq_bot.mp hx).2
  have hL := hxy.range_le_map_ker_of_directSumSeq.2
  rw [hker, Submodule.map_bot] at hL
  ext v
  exact (Submodule.mem_bot 𝕜).mp (hL ⟨v, rfl⟩)

/-- If `directSumSeq x y` is a `(directSumOp K L)`-frame and `y` is `L`-minimal, then `K = 0`. -/
theorem eq_zero_left_of_isKMinimalFrame_right {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} (hxy : IsKFrame (directSumOp K L) (directSumSeq x y))
    (hy : IsKMinimalFrame L y) : K = 0 := by
  have hker : LinearMap.ker (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂) = ⊥ :=
    (isKMinimalFrame_iff_ker_eq_bot.mp hy).2
  have hK := hxy.range_le_map_ker_of_directSumSeq.1
  rw [hker, Submodule.map_bot] at hK
  ext u
  exact (Submodule.mem_bot 𝕜).mp (hK ⟨u, rfl⟩)

/-- If `directSumSeq x y` is a `(directSumOp K L)`-frame with `x` `K`-minimal and `y` `L`-minimal,
then `K = 0` and `L = 0`. -/
theorem eq_zero_both_of_isKMinimalFrame {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} (hxy : IsKFrame (directSumOp K L) (directSumSeq x y))
    (hx : IsKMinimalFrame K x) (hy : IsKMinimalFrame L y) : K = 0 ∧ L = 0 :=
  ⟨eq_zero_left_of_isKMinimalFrame_right hxy hy, eq_zero_right_of_isKMinimalFrame_left hxy hx⟩

/-- For `K ≠ 0` and `L ≠ 0`, if either `x` is `K`-minimal or `y` is `L`-minimal, then
`directSumSeq x y` is never a `(directSumOp K L)`-frame for `WithLp 2 (H₁ × H₂)`. -/
theorem not_isKFrame_directSumSeq_of_isKMinimalFrame {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    (hK : K ≠ 0) (hL : L ≠ 0) {x : ι → H₁} {y : ι → H₂}
    (hmin : IsKMinimalFrame K x ∨ IsKMinimalFrame L y) :
    ¬ IsKFrame (directSumOp K L) (directSumSeq x y) := by
  intro hxy
  rcases hmin with hx | hy
  · exact hL (eq_zero_right_of_isKMinimalFrame_left hxy hx)
  · exact hK (eq_zero_left_of_isKMinimalFrame_right hxy hy)

/-- **Riesz-Basis Obstruction for Direct-Sum Frames**: if `x : ι → H₁` is a Riesz basis for `H₁`
and `H₂` is nontrivial, then for every family `y : ι → H₂`, `directSumSeq x y` is not an ordinary
frame for `WithLp 2 (H₁ × H₂)`. -/
theorem not_isFrameSeq_directSumSeq_of_isRieszBasis [Nontrivial H₂]
    {x : ι → H₁} {A B : ℝ} (hx : InnerProductSpace.IsRieszBasis 𝕜 x A B) (y : ι → H₂) :
    ¬ IsFrameSeq 𝕜 (directSumSeq x y) := by
  intro hf
  have hxy : IsKFrame (directSumOp (.id 𝕜 H₁) (.id 𝕜 H₂)) (directSumSeq x y) := by
    rw [directSumOp_id]
    exact isKFrame_id_iff_isFrameSeq.mpr hf
  have hid : (.id 𝕜 H₂ : H₂ →L[𝕜] H₂) = 0 :=
    eq_zero_right_of_isKMinimalFrame_left hxy (IsRieszBasis.isKMinimalFrame_id hx)
  obtain ⟨v, hv⟩ := exists_ne (0 : H₂)
  exact hv (by simpa using DFunLike.congr_fun hid v)

/-- Existential negation form of `not_isFrameSeq_directSumSeq_of_isRieszBasis`. -/
theorem not_exists_isFrameSeq_directSumSeq_of_isRieszBasis [Nontrivial H₂]
    {x : ι → H₁} {A B : ℝ} (hx : InnerProductSpace.IsRieszBasis 𝕜 x A B) :
    ¬ ∃ y : ι → H₂, IsFrameSeq 𝕜 (directSumSeq x y) := by
  rintro ⟨y, hy⟩
  exact not_isFrameSeq_directSumSeq_of_isRieszBasis hx y hy

end RangeKernel

section EvenOddShifts

variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Orthonormality of the even-indexed subsequence `n ↦ e (2 * n)` of a `HilbertBasis`. -/
theorem orthonormal_even_subseq (e : HilbertBasis ℕ 𝕜 H) : Orthonormal 𝕜 (fun n ↦ e (2 * n)) :=
  e.orthonormal.comp (fun n ↦ 2 * n) fun _ _ h ↦ by dsimp only at h; omega
/-- Orthonormality of the odd-indexed subsequence `n ↦ f (2 * n + 1)` of a `HilbertBasis`. -/
theorem orthonormal_odd_subseq (f : HilbertBasis ℕ 𝕜 H) : Orthonormal 𝕜 (fun n ↦ f (2 * n + 1)) :=
  f.orthonormal.comp (fun n ↦ 2 * n + 1) fun _ _ h ↦ by dsimp only at h; omega

variable [CompleteSpace H] [CompleteSpace H₁] [CompleteSpace H₂]

/-- Even-index shift operator `K : H →L[𝕜] H` along `e : HilbertBasis ℕ 𝕜 H`, sending `e n` to
`e (2 * n)` for every `n : ℕ`. -/
def basisEvenShift (e : HilbertBasis ℕ 𝕜 H) : H →L[𝕜] H :=
  synthesisOp (𝕜 := 𝕜) (fun n ↦ e (2 * n)) ∘L analysisOp (𝕜 := 𝕜) e
/-- Definitional equation for `basisEvenShift`. -/
theorem basisEvenShift_def (e : HilbertBasis ℕ 𝕜 H) :
    basisEvenShift e = synthesisOp (𝕜 := 𝕜) (fun n ↦ e (2 * n)) ∘L analysisOp (𝕜 := 𝕜) e := rfl
/-- Action of `basisEvenShift e` on basis vectors: `basisEvenShift e (e n) = e (2 * n)`. -/
@[simp, grind =] theorem basisEvenShift_apply_basis (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    basisEvenShift e (e n) = e (2 * n) := by
  rw [basisEvenShift_def, comp_apply, analysisOp_orthonormal_self e.orthonormal n,
    synthesisOp_single (isBesselSeq_of_orthonormal (orthonormal_even_subseq e)), one_smul]

/-- Odd-index shift operator `L : H →L[𝕜] H` along `f : HilbertBasis ℕ 𝕜 H`, sending `f n` to
`f (2 * n + 1)` for every `n : ℕ`. -/
def basisOddShift (f : HilbertBasis ℕ 𝕜 H) : H →L[𝕜] H :=
  synthesisOp (𝕜 := 𝕜) (fun n ↦ f (2 * n + 1)) ∘L analysisOp (𝕜 := 𝕜) f
/-- Definitional equation for `basisOddShift`. -/
theorem basisOddShift_def (f : HilbertBasis ℕ 𝕜 H) :
    basisOddShift f = synthesisOp (𝕜 := 𝕜) (fun n ↦ f (2 * n + 1)) ∘L analysisOp (𝕜 := 𝕜) f := rfl
/-- Action of `basisOddShift f` on basis vectors: `basisOddShift f (f n) = f (2 * n + 1)`. -/
@[simp, grind =] theorem basisOddShift_apply_basis (f : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    basisOddShift f (f n) = f (2 * n + 1) := by
  rw [basisOddShift_def, comp_apply, analysisOp_orthonormal_self f.orthonormal n,
    synthesisOp_single (isBesselSeq_of_orthonormal (orthonormal_odd_subseq f)), one_smul]

/-- Explicit factorization of `(basisEvenShift e).adjoint`. -/
theorem adjoint_basisEvenShift (e : HilbertBasis ℕ 𝕜 H) :
    (basisEvenShift e).adjoint =
      synthesisOp (𝕜 := 𝕜) e ∘L analysisOp (𝕜 := 𝕜) (fun n ↦ e (2 * n)) := by
  rw [basisEvenShift_def, adjoint_comp, adjoint_analysisOp, adjoint_synthesisOp]
/-- Explicit factorization of `(basisOddShift f).adjoint`. -/
theorem adjoint_basisOddShift (f : HilbertBasis ℕ 𝕜 H) :
    (basisOddShift f).adjoint =
      synthesisOp (𝕜 := 𝕜) f ∘L analysisOp (𝕜 := 𝕜) (fun n ↦ f (2 * n + 1)) := by
  rw [basisOddShift_def, adjoint_comp, adjoint_analysisOp, adjoint_synthesisOp]

/-- Squared norm identity `‖(basisEvenShift e).adjoint u‖ ^ 2 = ∑' n, ‖⟪e (2 * n), u⟫_𝕜‖ ^ 2`. -/
theorem norm_adjoint_basisEvenShift_sq (e : HilbertBasis ℕ 𝕜 H) (u : H) :
    ‖(basisEvenShift e).adjoint u‖ ^ 2 = ∑' n : ℕ, ‖⟪e (2 * n), u⟫_𝕜‖ ^ 2 := by
  have hb := isBesselSeq_of_orthonormal (orthonormal_even_subseq e)
  rw [adjoint_basisEvenShift, comp_apply, norm_synthesisOp_of_orthonormal e.orthonormal,
    norm_analysisOp_sq hb]
/-- Squared norm identity `‖(basisOddShift f).adjoint v‖ ^ 2 = ∑' n, ‖⟪f (2 * n + 1), v⟫_𝕜‖ ^ 2`.
-/
theorem norm_adjoint_basisOddShift_sq (f : HilbertBasis ℕ 𝕜 H) (v : H) :
    ‖(basisOddShift f).adjoint v‖ ^ 2 = ∑' n : ℕ, ‖⟪f (2 * n + 1), v⟫_𝕜‖ ^ 2 := by
  have hb := isBesselSeq_of_orthonormal (orthonormal_odd_subseq f)
  rw [adjoint_basisOddShift, comp_apply, norm_synthesisOp_of_orthonormal f.orthonormal,
    norm_analysisOp_sq hb]

/-- Non-vanishing `basisEvenShift e ≠ 0`. -/
theorem basisEvenShift_ne_zero (e : HilbertBasis ℕ 𝕜 H) : basisEvenShift e ≠ 0 := by
  intro h0
  have he0 : e 0 = 0 := by simpa [h0] using (basisEvenShift_apply_basis e 0).symm
  have hnorm : ‖e 0‖ = 1 := e.orthonormal.1 0
  rw [he0, norm_zero] at hnorm; exact zero_ne_one hnorm
/-- Non-vanishing `basisOddShift f ≠ 0`. -/
theorem basisOddShift_ne_zero (f : HilbertBasis ℕ 𝕜 H) : basisOddShift f ≠ 0 := by
  intro h0
  have hf1 : f 1 = 0 := by simpa [h0] using (basisOddShift_apply_basis f 0).symm
  have hnorm : ‖f 1‖ = 1 := f.orthonormal.1 1
  rw [hf1, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- `n ↦ e (2 * n)` is a Parseval `(basisEvenShift e)`-frame for `H`. -/
theorem isParsevalKFrame_basisEvenShift (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalKFrame (basisEvenShift e) (fun n ↦ e (2 * n)) := by
  have hb := isBesselSeq_of_orthonormal (orthonormal_even_subseq e)
  exact isParsevalKFrame_iff.mpr fun u ↦ ⟨hb.summable u, norm_adjoint_basisEvenShift_sq e u⟩
/-- `n ↦ f (2 * n + 1)` is a Parseval `(basisOddShift f)`-frame for `H`. -/
theorem isParsevalKFrame_basisOddShift (f : HilbertBasis ℕ 𝕜 H) :
    IsParsevalKFrame (basisOddShift f) (fun n ↦ f (2 * n + 1)) := by
  have hb := isBesselSeq_of_orthonormal (orthonormal_odd_subseq f)
  exact isParsevalKFrame_iff.mpr fun v ↦ ⟨hb.summable v, norm_adjoint_basisOddShift_sq f v⟩

/-- `n ↦ e (2 * n)` is a `(basisEvenShift e)`-minimal frame for `H`. -/
theorem isKMinimalFrame_basisEvenShift (e : HilbertBasis ℕ 𝕜 H) :
    IsKMinimalFrame (basisEvenShift e) (fun n ↦ e (2 * n)) :=
  isKMinimalFrame_iff.mpr ⟨(isParsevalKFrame_basisEvenShift e).isKFrame,
    injective_synthesisOp_of_orthonormal (orthonormal_even_subseq e)⟩
/-- `n ↦ f (2 * n + 1)` is a `(basisOddShift f)`-minimal frame for `H`. -/
theorem isKMinimalFrame_basisOddShift (f : HilbertBasis ℕ 𝕜 H) :
    IsKMinimalFrame (basisOddShift f) (fun n ↦ f (2 * n + 1)) :=
  isKMinimalFrame_iff.mpr ⟨(isParsevalKFrame_basisOddShift f).isKFrame,
    injective_synthesisOp_of_orthonormal (orthonormal_odd_subseq f)⟩

/-- For orthonormal bases `e` of `H₁` and `f` of `H₂`, `{e (2 * n)}` is a `(basisEvenShift e)`-frame
and `{f (2 * n + 1)}` is a `(basisOddShift f)`-frame, yet their direct sum is not a
`(directSumOp (basisEvenShift e) (basisOddShift f))`-frame for `WithLp 2 (H₁ × H₂)`. -/
theorem not_isKFrame_directSumSeq_basisEvenShift_basisOddShift
    (e : HilbertBasis ℕ 𝕜 H₁) (f : HilbertBasis ℕ 𝕜 H₂) :
    ¬ IsKFrame (directSumOp (basisEvenShift e) (basisOddShift f))
      (directSumSeq (fun n ↦ e (2 * n)) (fun n ↦ f (2 * n + 1))) :=
  not_isKFrame_directSumSeq_of_isKMinimalFrame
    (basisEvenShift_ne_zero e) (basisOddShift_ne_zero f)
    (Or.inl (isKMinimalFrame_basisEvenShift e))

/-- Concrete instantiation of the even/odd shift minimality counterexample on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem example_basisEvenShift_basisOddShift_lp :
    let e := lpSingleHilbertBasis ℂ ℕ
    let K := basisEvenShift e
    let L := basisOddShift e
    K ≠ 0 ∧ L ≠ 0 ∧
      IsKMinimalFrame K (fun n ↦ e (2 * n)) ∧
      IsKMinimalFrame L (fun n ↦ e (2 * n + 1)) ∧
      ¬ IsKFrame (directSumOp K L)
        (directSumSeq (fun n ↦ e (2 * n)) (fun n ↦ e (2 * n + 1))) :=
  ⟨basisEvenShift_ne_zero _, basisOddShift_ne_zero _,
    isKMinimalFrame_basisEvenShift _, isKMinimalFrame_basisOddShift _,
    not_isKFrame_directSumSeq_basisEvenShift_basisOddShift _ _⟩

end EvenOddShifts

end RangeKernelAndMinimality

end Papers.arxiv_2407_00857
