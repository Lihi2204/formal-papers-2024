module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v1),
   https://arxiv.org/abs/2407.19536v1, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Unitary Operator Reduction: Core Definitions and Existence Theorem

This module introduces the orthogonal-subspace decomposition lemma, the unitary reduction equation
system, the existence and uniqueness theorem for the reduced unitary operator, the canonical
block decomposition, and the maximal loop-invariant subspace.

## Main declarations

* `Papers.arxiv_2407_19536.submodule_eq_sup_starProjection_inf` — orthogonal projection
  decomposition of a subspace `W ≤ A ⊔ B` with `A ⟂ B`.
* `Papers.arxiv_2407_19536.fixedSubspace` — the fixed subspace `V₁ = ker(I - F₁ U Ω)`.
* `Papers.arxiv_2407_19536.ReductionSystem` — the defining equations of unitary reduction.
* `Papers.arxiv_2407_19536.reductionSystem_exists_unique` — existence, uniqueness of `φ₀`, and
  norm preservation for `ReductionSystem`.
* `Papers.arxiv_2407_19536.unitaryReduction` — the reduced unitary operator `Ω · U`.
* `Papers.arxiv_2407_19536.maxInvariantSubspace` — the maximal `(U Ω)`-invariant subspace `V`.

## Source correspondence

* `paper.v2.tex` Section 2 (`sec:1`), Lemma 1 (`lm:3`, lines 477-490), Theorem 1 (`th:1`, lines
  492-603), Definition 1 (`df:1`, lines 605-612), Particular Case 1 (`pc:1`, lines 624-628),
  equations `(2.2)`-`(2.9)` (`eq:1.1`, `eq:1.3`, `eq:1.3b`, `eq:2.5`, `eq:1.6`, `eq:1.20`, `eq:1.8`,
  `eq:1.9`), `(2.44)`, and setup of Lemma 2 (`lm:1`, lines 638-643), `arXiv:2407.19536v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped InnerProductSpace

section OrthogonalDecomposition

/-- For orthogonal complementary subspaces `A ⟂ B` with `A ⊔ B = ⊤` in a finite-dimensional
complex Hilbert space `H` and any subspace `W : Submodule ℂ H`, the image `W.starProjection '' A`
and `W ⊓ B` are orthogonal and sum to `W` (`W = W A ⊕ (W ∩ B)`). -/
theorem submodule_eq_sup_starProjection_inf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A B W : Submodule ℂ H}
    (hAB : A ⟂ B) (hsup : A ⊔ B = ⊤) :
    A.map W.starProjection.toLinearMap ⟂ (W ⊓ B) ∧
      A.map W.starProjection.toLinearMap ⊔ (W ⊓ B) = W := by
  have hle : A.map W.starProjection.toLinearMap ≤ W := by
    rintro _ ⟨a, _, rfl⟩
    exact W.starProjection_apply_mem a
  have hB_eq : B = Aᗮ := by
    apply le_antisymm
    · exact fun x hx => hAB.symm hx
    · intro x hx
      have hmem : x ∈ A ⊔ B := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, rfl⟩
      have hab : ⟪a, a + b⟫_ℂ = 0 := hx a ha
      have ha_zero : a = 0 := by
        have hba : ⟪a, b⟫_ℂ = 0 := inner_eq_zero_symm.mp (hAB ha b hb)
        have haa : ⟪a, a⟫_ℂ = 0 := by
          simpa [inner_add_right, hba] using hab
        exact inner_self_eq_zero.mp haa
      simpa [ha_zero] using hb
  have hproj_inner (a x : H) (hxW : x ∈ W) : ⟪W.starProjection a, x⟫_ℂ = ⟪a, x⟫_ℂ := by
    have horth : ⟪x, a - W.starProjection a⟫_ℂ = 0 := W.sub_starProjection_mem_orthogonal a x hxW
    have hdiff : ⟪a - W.starProjection a, x⟫_ℂ = 0 := inner_eq_zero_symm.mp horth
    rw [inner_sub_left, sub_eq_zero] at hdiff
    exact hdiff.symm
  have horth : A.map W.starProjection.toLinearMap ⟂ (W ⊓ B) := by
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨a, ha, rfl⟩ w ⟨hwW, hwB⟩
    change ⟪W.starProjection a, w⟫_ℂ = 0
    rw [hproj_inner a w hwW]
    exact inner_eq_zero_symm.mp (hAB ha w hwB)
  refine ⟨horth, ?_⟩
  have hWB_eq : W ⊓ B = (A.map W.starProjection.toLinearMap)ᗮ ⊓ W := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_orthogonal, Submodule.mem_map,
      ContinuousLinearMap.coe_coe, forall_exists_index, and_imp]
    constructor
    · rintro ⟨hxW, hxB⟩
      refine ⟨?_, hxW⟩
      rintro _ a ha rfl
      change ⟪W.starProjection a, x⟫_ℂ = 0
      rw [hproj_inner a x hxW]
      exact inner_eq_zero_symm.mp (hAB ha x hxB)
    · rintro ⟨hxorth, hxW⟩
      refine ⟨hxW, ?_⟩
      rw [hB_eq]
      intro a ha
      have h0 : ⟪W.starProjection a, x⟫_ℂ = 0 := hxorth (W.starProjection a) a ha rfl
      rw [hproj_inner a x hxW] at h0
      exact h0
  rw [hWB_eq]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle

end OrthogonalDecomposition

section CoreOperators

section BasicMaps

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The isometric map `U ∘ Ω : F₁ →ₗᵢ[ℂ] F` sending `φ₁ ∈ F₁` to `U (Ω φ₁) ∈ F`. -/
noncomputable def loopFullMap (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : F₁ →ₗᵢ[ℂ] F :=
  U.toLinearIsometry.comp (H₁.subtypeₗᵢ.comp Ω.toLinearIsometry)

theorem loopFullMap_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    loopFullMap U Ω = U.toLinearIsometry.comp (H₁.subtypeₗᵢ.comp Ω.toLinearIsometry) := by rfl

@[simp]
theorem loopFullMap_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁) : loopFullMap U Ω φ₁ = U (Ω φ₁ : H) := by rfl

end BasicMaps

section ProjectedMaps

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The loop operator `F₁ U Ω : F₁ →L[ℂ] F₁`. -/
noncomputable def loopOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : F₁ →L[ℂ] F₁ :=
  F₁.orthogonalProjectionOnto.comp (loopFullMap U Ω).toContinuousLinearMap

theorem loopOp_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    loopOp U Ω = F₁.orthogonalProjectionOnto.comp (loopFullMap U Ω).toContinuousLinearMap := by rfl

@[simp]
theorem loopOp_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁) :
    loopOp U Ω φ₁ = F₁.orthogonalProjectionOnto (U (Ω φ₁ : H)) := by rfl

/-- The fixed subspace `V₁ = {φ₁ ∈ F₁ | U (Ω φ₁) = φ₁}` of the loop map. -/
noncomputable def fixedSubspace (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Submodule ℂ F₁ :=
  LinearMap.ker (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap

theorem fixedSubspace_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    fixedSubspace U Ω = LinearMap.ker (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap := by
  rfl

@[simp]
theorem mem_fixedSubspace_iff (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁) :
    φ₁ ∈ fixedSubspace U Ω ↔ U (Ω φ₁ : H) = (φ₁ : F) := by
  rw [fixedSubspace_def, LinearMap.mem_ker]
  change (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) φ₁ = 0 ↔ U (Ω φ₁ : H) = (φ₁ : F)
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, loopOp_apply]
  constructor
  · intro h
    have hnorm_proj : ‖F₁.starProjection (U (Ω φ₁ : H))‖ = ‖U (Ω φ₁ : H)‖ := by
      have hp : F₁.starProjection (U (Ω φ₁ : H)) = (φ₁ : F) := by
        rw [F₁.starProjection_apply, ← h]
      rw [hp, U.norm_map]
      change ‖φ₁‖ = ‖Ω φ₁‖
      exact (Ω.norm_map φ₁).symm
    have hsq := F₁.norm_sq_eq_add_norm_sq_starProjection (U (Ω φ₁ : H))
    rw [hnorm_proj] at hsq
    have horth_sq : ‖F₁ᗮ.starProjection (U (Ω φ₁ : H))‖ ^ 2 = 0 := by linarith
    have horth_zero : F₁ᗮ.starProjection (U (Ω φ₁ : H)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp horth_sq)
    have hadd := F₁.starProjection_add_starProjection_orthogonal (U (Ω φ₁ : H))
    rw [horth_zero, add_zero, F₁.starProjection_apply, ← h] at hadd
    exact hadd.symm
  · intro h
    rw [h]
    exact (F₁.orthogonalProjectionOnto_mem_subspace_eq_self φ₁).symm

/-- The orthogonal decomposition `F₁ = V₁ ⊕ (I - F₁ U Ω) F₁`. -/
theorem fixedSubspace_orthogonal_eq_range (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (fixedSubspace U Ω)ᗮ =
      LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap := by
  have := FiniteDimensional.completeSpace ℂ F
  set T : F₁ →ₗ[ℂ] F₁ := (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap
  have hle : LinearMap.range T ≤ (fixedSubspace U Ω)ᗮ := by
    rintro _ ⟨w, rfl⟩ v hv
    rw [mem_fixedSubspace_iff] at hv
    have hv' : (v : F) = U (Ω v : H) := hv.symm
    change ⟪v, w - loopOp U Ω w⟫_ℂ = 0
    rw [inner_sub_right]
    have hinner : ⟪v, loopOp U Ω w⟫_ℂ = ⟪v, w⟫_ℂ := by
      change ⟪v, F₁.orthogonalProjectionOnto (U (Ω w : H))⟫_ℂ = ⟪v, w⟫_ℂ
      have h1 : ⟪v, F₁.orthogonalProjectionOnto (U (Ω w : H))⟫_ℂ =
          ⟪(v : F), U (Ω w : H)⟫_ℂ := by
        rw [← Submodule.adjoint_subtypeL F₁, ContinuousLinearMap.adjoint_inner_right]
        rfl
      rw [h1, hv', U.inner_map_map]
      change ⟪Ω v, Ω w⟫_ℂ = ⟪v, w⟫_ℂ
      exact Ω.inner_map_map v w
    rw [hinner, sub_self]
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := Submodule.finrank_add_finrank_orthogonal (fixedSubspace U Ω)
  have hker : LinearMap.ker T = fixedSubspace U Ω := rfl
  rw [hker] at h1
  omega

/-- The block operator `U₀₀ = F₀ U H₀ : H₁ᗮ →L[ℂ] F₁ᗮ`. -/
noncomputable def block00 (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) :
    ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ :=
  F₁ᗮ.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL)

theorem block00_def (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) :
    block00 U H₁ F₁ = F₁ᗮ.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL) := by
  rfl

@[simp]
theorem block00_apply (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (ψ₀ : ↥H₁ᗮ) :
    block00 U H₁ F₁ ψ₀ = F₁ᗮ.orthogonalProjectionOnto (U (ψ₀ : H)) := by rfl

/-- The block operator `Ũ₀₁ = F₀ U Ω F₁ : F₁ →L[ℂ] F₁ᗮ`. -/
noncomputable def block01 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : F₁ →L[ℂ] ↥F₁ᗮ :=
  F₁ᗮ.orthogonalProjectionOnto.comp (loopFullMap U Ω).toContinuousLinearMap

theorem block01_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    block01 U Ω = F₁ᗮ.orthogonalProjectionOnto.comp (loopFullMap U Ω).toContinuousLinearMap := by
  rfl

@[simp]
theorem block01_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁) :
    block01 U Ω φ₁ = F₁ᗮ.orthogonalProjectionOnto (U (Ω φ₁ : H)) := by rfl

/-- The block operator `U₁₀ = F₁ U H₀ : H₁ᗮ →L[ℂ] F₁`. -/
noncomputable def block10 (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) :
    ↥H₁ᗮ →L[ℂ] F₁ :=
  F₁.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL)

theorem block10_def (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) :
    block10 U H₁ F₁ = F₁.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL) := by
  rfl

@[simp]
theorem block10_apply (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (ψ₀ : ↥H₁ᗮ) :
    block10 U H₁ F₁ ψ₀ = F₁.orthogonalProjectionOnto (U (ψ₀ : H)) := by rfl

/-- The block operator `Ũ₁₁ = F₁ U Ω F₁ : F₁ →L[ℂ] F₁`, equal to `loopOp U Ω`. -/
noncomputable def block11 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : F₁ →L[ℂ] F₁ :=
  loopOp U Ω

theorem block11_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : block11 U Ω = loopOp U Ω := by rfl

@[simp]
theorem block11_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁) : block11 U Ω φ₁ = loopOp U Ω φ₁ := by rfl

/-- Ambient loop operator `U Ω F₁ : F →L[ℂ] F` acting on the full codomain space `F`. -/
noncomputable def extLoopOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : F →L[ℂ] F :=
  (loopFullMap U Ω).toContinuousLinearMap.comp F₁.orthogonalProjectionOnto

theorem extLoopOp_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    extLoopOp U Ω =
      (loopFullMap U Ω).toContinuousLinearMap.comp F₁.orthogonalProjectionOnto := by rfl

@[simp]
theorem extLoopOp_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ : F) :
    extLoopOp U Ω φ = U (Ω (F₁.orthogonalProjectionOnto φ) : H) := by rfl

/-- The solvability inclusion `range (F₁ U H₀) ≤ range (I - F₁ U Ω)`. -/
theorem range_block10_le_range_one_sub_loopOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    LinearMap.range (block10 U H₁ F₁).toLinearMap ≤
      LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap := by
  have := FiniteDimensional.completeSpace ℂ F
  rw [← fixedSubspace_orthogonal_eq_range U Ω]
  rintro _ ⟨ψ₀, rfl⟩ v hv
  rw [mem_fixedSubspace_iff] at hv
  change ⟪v, block10 U H₁ F₁ ψ₀⟫_ℂ = 0
  have h1 : ⟪v, block10 U H₁ F₁ ψ₀⟫_ℂ = ⟪(v : F), U (ψ₀ : H)⟫_ℂ := by
    rw [block10_apply, ← Submodule.adjoint_subtypeL F₁, ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [h1, ← hv, U.inner_map_map]
  exact ψ₀.2 _ (Ω v).2

end ProjectedMaps

end CoreOperators

section ReductionDefinition

section SystemDef

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The defining system of unitary reduction equations for `U : H ≃ₗᵢ[ℂ] F` and
connection `Ω : F₁ ≃ₗᵢ[ℂ] H₁`: `φ₀ + φ₁ = U (ψ₀ + ψ₁)` and `ψ₁ = Ω φ₁`. -/
def ReductionSystem (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁) : Prop :=
  (φ₀ : F) + (φ₁ : F) = U ((ψ₀ : H) + (ψ₁ : H)) ∧ (ψ₁ : H) = Ω φ₁

theorem reductionSystem_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁) :
    ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ ↔
      (φ₀ : F) + (φ₁ : F) = U ((ψ₀ : H) + (ψ₁ : H)) ∧ (ψ₁ : H) = Ω φ₁ := by rfl

end SystemDef

section BlockCharacterization

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Characterization of `ReductionSystem` in block form (equations `(2.3)` / `eq:1.3` and
`(2.4)` / `eq:1.3b`). -/
theorem reductionSystem_iff_block (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁) :
    ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ ↔
      (ψ₁ : H) = Ω φ₁ ∧
        φ₀ = block00 U H₁ F₁ ψ₀ + block01 U Ω φ₁ ∧
        (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) φ₁ = block10 U H₁ F₁ ψ₀ := by
  constructor
  · rintro ⟨heq, hψ⟩
    refine ⟨hψ, ?_, ?_⟩
    · have hproj0 := congrArg F₁ᗮ.orthogonalProjectionOnto heq
      have hφ1_0 : F₁ᗮ.orthogonalProjectionOnto (φ₁ : F) = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
        exact F₁.le_orthogonal_orthogonal φ₁.2
      have hφ0_0 : F₁ᗮ.orthogonalProjectionOnto (φ₀ : F) = φ₀ :=
        F₁ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self φ₀
      rw [map_add, hφ0_0, hφ1_0, add_zero] at hproj0
      rw [hproj0, hψ, map_add, map_add]
      rfl
    · have hproj1 := congrArg F₁.orthogonalProjectionOnto heq
      have hφ0_1 : F₁.orthogonalProjectionOnto (φ₀ : F) = 0 :=
        F₁.orthogonalProjectionOnto_eq_zero_iff.mpr φ₀.2
      have hφ1_1 : F₁.orthogonalProjectionOnto (φ₁ : F) = φ₁ :=
        F₁.orthogonalProjectionOnto_mem_subspace_eq_self φ₁
      rw [map_add, hφ0_1, zero_add, hφ1_1] at hproj1
      simp only [sub_apply, ContinuousLinearMap.id_apply, loopOp_apply, block10_apply]
      rw [hψ, map_add, map_add] at hproj1
      rw [sub_eq_iff_eq_add]
      exact hproj1
  · rintro ⟨hψ, hφ₀, hφ₁⟩
    refine ⟨?_, hψ⟩
    have hsplit := F₁.starProjection_add_starProjection_orthogonal (U ((ψ₀ : H) + (ψ₁ : H)))
    rw [← hsplit]
    have hp1 : F₁.starProjection (U ((ψ₀ : H) + (ψ₁ : H))) = (φ₁ : F) := by
      rw [F₁.starProjection_apply, hψ, map_add, map_add]
      have hb : F₁.orthogonalProjectionOnto (U (ψ₀ : H)) = block10 U H₁ F₁ ψ₀ := by rfl
      have hl : F₁.orthogonalProjectionOnto (U (Ω φ₁ : H)) = loopOp U Ω φ₁ := by rfl
      rw [hb, hl, ← hφ₁]
      simp [sub_add_cancel]
    have hp0 : F₁ᗮ.starProjection (U ((ψ₀ : H) + (ψ₁ : H))) = (φ₀ : F) := by
      rw [F₁ᗮ.starProjection_apply, hψ, map_add, map_add, hφ₀]
      simp [block00_apply, block01_apply]
    rw [hp1, hp0, add_comm]

/-- Existence, uniqueness of `φ₀`, and norm preservation for the unitary reduction system
(Theorem 1 of the paper). -/
theorem reductionSystem_exists_unique (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    (∃ (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁), ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁) ∧
      (∀ (ψ₁ ψ₁' : H₁) (φ₀ φ₀' : ↥F₁ᗮ) (φ₁ φ₁' : F₁),
        ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ → ReductionSystem U Ω ψ₀ ψ₁' φ₀' φ₁' → φ₀ = φ₀') ∧
      (∀ (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁),
        ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ → ‖φ₀‖ = ‖ψ₀‖) := by
  have hex : ∃ (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁), ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ := by
    have hmem : block10 U H₁ F₁ ψ₀ ∈
        LinearMap.range (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω).toLinearMap :=
      range_block10_le_range_one_sub_loopOp U Ω ⟨ψ₀, rfl⟩
    rcases hmem with ⟨φ₁, hφ₁⟩
    refine ⟨Ω φ₁, block00 U H₁ F₁ ψ₀ + block01 U Ω φ₁, φ₁, ?_⟩
    rw [reductionSystem_iff_block]
    exact ⟨rfl, rfl, hφ₁⟩
  have huniq : ∀ (ψ₁ ψ₁' : H₁) (φ₀ φ₀' : ↥F₁ᗮ) (φ₁ φ₁' : F₁),
      ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ → ReductionSystem U Ω ψ₀ ψ₁' φ₀' φ₁' → φ₀ = φ₀' := by
    intro ψ₁ ψ₁' φ₀ φ₀' φ₁ φ₁' h1 h2
    rw [reductionSystem_iff_block] at h1 h2
    rcases h1 with ⟨_, hφ₀, hφ₁⟩
    rcases h2 with ⟨_, hφ₀', hφ₁'⟩
    have hker : φ₁ - φ₁' ∈ fixedSubspace U Ω := by
      rw [fixedSubspace_def, LinearMap.mem_ker]
      change (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) (φ₁ - φ₁') = 0
      rw [map_sub, hφ₁, hφ₁', sub_self]
    rw [mem_fixedSubspace_iff] at hker
    have hkill : block01 U Ω (φ₁ - φ₁') = 0 := by
      rw [block01_apply, hker, F₁ᗮ.orthogonalProjectionOnto_eq_zero_iff]
      exact F₁.le_orthogonal_orthogonal (φ₁ - φ₁').2
    have hdiff : φ₀ - φ₀' = 0 := by
      rw [hφ₀, hφ₀']
      have hlin : block01 U Ω φ₁ - block01 U Ω φ₁' = block01 U Ω (φ₁ - φ₁') :=
        (map_sub (block01 U Ω) φ₁ φ₁').symm
      calc
        (block00 U H₁ F₁ ψ₀ + block01 U Ω φ₁) - (block00 U H₁ F₁ ψ₀ + block01 U Ω φ₁') =
            block01 U Ω φ₁ - block01 U Ω φ₁' := by abel
        _ = block01 U Ω (φ₁ - φ₁') := hlin
        _ = 0 := hkill
    exact sub_eq_zero.mp hdiff
  have hnorm : ∀ (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁),
      ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ → ‖φ₀‖ = ‖ψ₀‖ := by
    intro ψ₁ φ₀ φ₁ ⟨heq, hψ⟩
    have hsq_lhs : ‖(φ₀ : F) + (φ₁ : F)‖ ^ 2 = ‖φ₀‖ ^ 2 + ‖φ₁‖ ^ 2 := by
      have horth : ⟪(φ₀ : F), (φ₁ : F)⟫_ℂ = 0 := inner_eq_zero_symm.mp (φ₀.2 _ φ₁.2)
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hsq_rhs : ‖U ((ψ₀ : H) + (ψ₁ : H))‖ ^ 2 = ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 := by
      rw [U.norm_map]
      have horth : ⟪(ψ₀ : H), (ψ₁ : H)⟫_ℂ = 0 := inner_eq_zero_symm.mp (ψ₀.2 _ ψ₁.2)
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hsq_eq : ‖φ₀‖ ^ 2 + ‖φ₁‖ ^ 2 = ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 := by
      rw [← hsq_lhs, ← hsq_rhs, heq]
    have hψ₁_norm : ‖ψ₁‖ = ‖φ₁‖ := by
      change ‖(ψ₁ : H)‖ = ‖(φ₁ : F)‖
      rw [hψ]
      exact Ω.norm_map φ₁
    have hsq0 : ‖φ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by rw [hψ₁_norm] at hsq_eq; linarith
    nlinarith [norm_nonneg φ₀, norm_nonneg ψ₀]
  exact ⟨hex, huniq, hnorm⟩

private noncomputable def unitaryReductionLinearIsometry (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ↥H₁ᗮ →ₗᵢ[ℂ] ↥F₁ᗮ :=
  let toFun : ↥H₁ᗮ → ↥F₁ᗮ := fun ψ₀ =>
    Classical.choose (Classical.choose_spec (reductionSystem_exists_unique U Ω ψ₀).1)
  have hspec (ψ₀ : ↥H₁ᗮ) :
      ∃ (ψ₁ : H₁) (φ₁ : F₁), ReductionSystem U Ω ψ₀ ψ₁ (toFun ψ₀) φ₁ := by
    have hs :=
      Classical.choose_spec (Classical.choose_spec (reductionSystem_exists_unique U Ω ψ₀).1)
    exact ⟨Classical.choose (reductionSystem_exists_unique U Ω ψ₀).1, Classical.choose hs,
      Classical.choose_spec hs⟩
  have hmap_add (x y : ↥H₁ᗮ) : toFun (x + y) = toFun x + toFun y := by
    rcases hspec x with ⟨ψ₁x, φ₁x, hx⟩
    rcases hspec y with ⟨ψ₁y, φ₁y, hy⟩
    rcases hspec (x + y) with ⟨ψ₁xy, φ₁xy, hxy⟩
    have hsum : ReductionSystem U Ω (x + y) (ψ₁x + ψ₁y) (toFun x + toFun y) (φ₁x + φ₁y) := by
      refine ⟨?_, ?_⟩
      · have h1 := hx.1
        have h2 := hy.1
        calc
          ((toFun x + toFun y : ↥F₁ᗮ) : F) + ((φ₁x + φ₁y : F₁) : F) =
              ((toFun x : F) + (φ₁x : F)) + ((toFun y : F) + (φ₁y : F)) := by
                simp only [Submodule.coe_add]; abel
          _ = U ((x : H) + (ψ₁x : H)) + U ((y : H) + (ψ₁y : H)) := by rw [h1, h2]
          _ = U (((x + y : ↥H₁ᗮ) : H) + ((ψ₁x + ψ₁y : H₁) : H)) := by
              rw [← map_add]; congr 1; simp only [Submodule.coe_add]; abel
      · simp only [Submodule.coe_add, map_add, hx.2, hy.2]
    exact (reductionSystem_exists_unique U Ω (x + y)).2.1 _ _ _ _ _ _ hxy hsum
  have hmap_smul (c : ℂ) (x : ↥H₁ᗮ) : toFun (c • x) = c • toFun x := by
    rcases hspec x with ⟨ψ₁x, φ₁x, hx⟩
    rcases hspec (c • x) with ⟨ψ₁cx, φ₁cx, hcx⟩
    have hsm : ReductionSystem U Ω (c • x) (c • ψ₁x) (c • toFun x) (c • φ₁x) := by
      refine ⟨?_, ?_⟩
      · simp only [Submodule.coe_smul, map_smul, ← smul_add, hx.1]
      · simp only [Submodule.coe_smul, map_smul, hx.2]
    exact (reductionSystem_exists_unique U Ω (c • x)).2.1 _ _ _ _ _ _ hcx hsm
  have hnorm (x : ↥H₁ᗮ) : ‖toFun x‖ = ‖x‖ := by
    rcases hspec x with ⟨ψ₁x, φ₁x, hx⟩
    exact (reductionSystem_exists_unique U Ω x).2.2 _ _ _ hx
  { toFun := toFun
    map_add' := hmap_add
    map_smul' := hmap_smul
    norm_map' := hnorm }

end BlockCharacterization

section MainReduction

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The unitary reduction `Ω · U : H₁ᗮ ≃ₗᵢ[ℂ] F₁ᗮ` of `U : H ≃ₗᵢ[ℂ] F` with connection
`Ω : F₁ ≃ₗᵢ[ℂ] H₁` (Definition 1 of the paper). -/
noncomputable def unitaryReduction (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ :=
  (unitaryReductionLinearIsometry U Ω).toLinearIsometryEquiv <| by
    have hHF : Module.finrank ℂ H = Module.finrank ℂ F := U.toLinearEquiv.finrank_eq
    have h1 : Module.finrank ℂ H₁ = Module.finrank ℂ F₁ := Ω.symm.toLinearEquiv.finrank_eq
    have hH := Submodule.finrank_add_finrank_orthogonal H₁
    have hF := Submodule.finrank_add_finrank_orthogonal F₁
    omega

theorem unitaryReduction_spec (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ∃ (ψ₁ : H₁) (φ₁ : F₁), ReductionSystem U Ω ψ₀ ψ₁ (unitaryReduction U Ω ψ₀) φ₁ := by
  change ∃ (ψ₁ : H₁) (φ₁ : F₁),
    ReductionSystem U Ω ψ₀ ψ₁ (unitaryReductionLinearIsometry U Ω ψ₀) φ₁
  have hs := Classical.choose_spec (Classical.choose_spec (reductionSystem_exists_unique U Ω ψ₀).1)
  exact ⟨Classical.choose (reductionSystem_exists_unique U Ω ψ₀).1, Classical.choose hs,
    Classical.choose_spec hs⟩

/-- Any solution `(ψ₁, φ₀, φ₁)` of `ReductionSystem` for `ψ₀` satisfies
`φ₀ = unitaryReduction U Ω ψ₀`. -/
theorem eq_unitaryReduction_of_reductionSystem {U : H ≃ₗᵢ[ℂ] F} {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {Ω : F₁ ≃ₗᵢ[ℂ] H₁} {ψ₀ : ↥H₁ᗮ} {ψ₁ : H₁} {φ₀ : ↥F₁ᗮ} {φ₁ : F₁}
    (h : ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁) :
    φ₀ = unitaryReduction U Ω ψ₀ := by
  rcases unitaryReduction_spec U Ω ψ₀ with ⟨ψ₁', φ₁', h'⟩
  exact (reductionSystem_exists_unique U Ω ψ₀).2.1 _ _ _ _ _ _ h h'

/-- Characterization of the value of `unitaryReduction U Ω ψ₀`. -/
theorem unitaryReduction_apply_eq_iff (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) (φ₀ : ↥F₁ᗮ) :
    unitaryReduction U Ω ψ₀ = φ₀ ↔ ∃ (ψ₁ : H₁) (φ₁ : F₁), ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ := by
  constructor
  · intro h
    rw [← h]
    exact unitaryReduction_spec U Ω ψ₀
  · rintro ⟨ψ₁, φ₁, h⟩
    exact (eq_unitaryReduction_of_reductionSystem h).symm

/-- Block expression `unitaryReduction U Ω ψ₀ = U₀₀ ψ₀ + Ũ₀₁ φ₁` for any solution `φ₁`
of `(I - F₁ U Ω) φ₁ = F₁ U ψ₀` (equation `(2.9)` / `eq:1.9`). -/
theorem unitaryReduction_apply_eq_block (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) {φ₁ : F₁}
    (hφ₁ : (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) φ₁ = block10 U H₁ F₁ ψ₀) :
    unitaryReduction U Ω ψ₀ = block00 U H₁ F₁ ψ₀ + block01 U Ω φ₁ := by
  symm
  apply eq_unitaryReduction_of_reductionSystem
  rw [reductionSystem_iff_block]
  exact ⟨rfl, rfl, hφ₁⟩

/-- The particular case `H₁ · U = I_{H₁} · U` reducing `U : H ≃ₗᵢ[ℂ] H` onto `H₁ᗮ` with
identity connection on `H₁` (Particular Case 1). -/
noncomputable def subspaceReduction (U : H ≃ₗᵢ[ℂ] H) (H₁ : Submodule ℂ H) :
    ↥H₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ :=
  unitaryReduction U (LinearIsometryEquiv.refl ℂ H₁)

theorem subspaceReduction_def (U : H ≃ₗᵢ[ℂ] H) (H₁ : Submodule ℂ H) :
    subspaceReduction U H₁ = unitaryReduction U (LinearIsometryEquiv.refl ℂ H₁) := by rfl

@[simp]
theorem subspaceReduction_apply (U : H ≃ₗᵢ[ℂ] H) (H₁ : Submodule ℂ H) (ψ₀ : ↥H₁ᗮ) :
    subspaceReduction U H₁ ψ₀ = unitaryReduction U (LinearIsometryEquiv.refl ℂ H₁) ψ₀ := by rfl

/-- Reduction of the identity operator `1` by `1` on `H` is the identity. -/
theorem unitaryReduction_id (H₁ : Submodule ℂ H) :
    unitaryReduction (LinearIsometryEquiv.refl ℂ H) (LinearIsometryEquiv.refl ℂ H₁) =
      LinearIsometryEquiv.refl ℂ ↥H₁ᗮ := by
  ext1 ψ₀
  symm
  apply eq_unitaryReduction_of_reductionSystem (ψ₁ := (0 : H₁)) (φ₁ := (0 : H₁))
  simp [reductionSystem_def]

end MainReduction

end ReductionDefinition

section MaximalInvariantSubspace

section InvariantBasic

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Predicate asserting that `W ≤ F₁` is invariant under `U ∘ Ω : F₁ → F`. -/
def IsLoopInvariant (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (W : Submodule ℂ F₁) : Prop :=
  ∀ x ∈ W, ∃ y ∈ W, U (Ω x : H) = (y : F)

theorem isLoopInvariant_iff (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (W : Submodule ℂ F₁) :
    IsLoopInvariant U Ω W ↔ ∀ x ∈ W, ∃ y ∈ W, U (Ω x : H) = (y : F) := by rfl

theorem isLoopInvariant_sup {U : H ≃ₗᵢ[ℂ] F} {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {Ω : F₁ ≃ₗᵢ[ℂ] H₁} {W₁ W₂ : Submodule ℂ F₁}
    (h₁ : IsLoopInvariant U Ω W₁) (h₂ : IsLoopInvariant U Ω W₂) :
    IsLoopInvariant U Ω (W₁ ⊔ W₂) := by
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases h₁ x₁ hx₁ with ⟨y₁, hy₁, hxy₁⟩
  rcases h₂ x₂ hx₂ with ⟨y₂, hy₂, hxy₂⟩
  refine ⟨y₁ + y₂, Submodule.add_mem _ (Submodule.mem_sup_left hy₁) (Submodule.mem_sup_right hy₂),
    ?_⟩
  simp only [Submodule.coe_add, map_add, hxy₁, hxy₂]

theorem isLoopInvariant_sSup {U : H ≃ₗᵢ[ℂ] F} {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {Ω : F₁ ≃ₗᵢ[ℂ] H₁} (S : Set (Submodule ℂ F₁)) (hS : ∀ W ∈ S, IsLoopInvariant U Ω W) :
    IsLoopInvariant U Ω (sSup S) := by
  let M : Submodule ℂ F₁ :=
    { carrier := {x : F₁ | ∃ y ∈ sSup S, U (Ω x : H) = (y : F)}
      zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨ya, hya, ha⟩ ⟨yb, hyb, hb⟩
        exact ⟨ya + yb, Submodule.add_mem _ hya hyb, by simp [ha, hb]⟩
      smul_mem' := by
        rintro c a ⟨ya, hya, ha⟩
        exact ⟨c • ya, Submodule.smul_mem _ c hya, by simp [ha]⟩ }
  have hle : sSup S ≤ M := by
    refine sSup_le fun W hW x hx => ?_
    rcases hS W hW x hx with ⟨y, hy, hxy⟩
    exact ⟨y, le_sSup hW hy, hxy⟩
  exact fun x hx => hle hx

/-- The largest subspace `V ≤ F₁` invariant under `U ∘ Ω`. -/
noncomputable def maxInvariantSubspace (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Submodule ℂ F₁ :=
  sSup {W : Submodule ℂ F₁ | IsLoopInvariant U Ω W}

theorem maxInvariantSubspace_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    maxInvariantSubspace U Ω = sSup {W : Submodule ℂ F₁ | IsLoopInvariant U Ω W} := by rfl

theorem isLoopInvariant_maxInvariantSubspace (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    IsLoopInvariant U Ω (maxInvariantSubspace U Ω) :=
  isLoopInvariant_sSup _ fun _ hW => hW

theorem le_maxInvariantSubspace_of_isLoopInvariant {U : H ≃ₗᵢ[ℂ] F} {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {Ω : F₁ ≃ₗᵢ[ℂ] H₁} {W : Submodule ℂ F₁}
    (hW : IsLoopInvariant U Ω W) : W ≤ maxInvariantSubspace U Ω :=
  le_sSup hW

end InvariantBasic

section InvariantFiniteDim

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem fixedSubspace_le_maxInvariantSubspace (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    fixedSubspace U Ω ≤ maxInvariantSubspace U Ω := by
  apply le_maxInvariantSubspace_of_isLoopInvariant
  intro x hx
  have hx' := (mem_fixedSubspace_iff U Ω x).mp hx
  exact ⟨x, hx, hx'⟩

/-- For any `(U Ω)`-invariant subspace `W ≤ F₁`, `U (Ω W) = W` in `F`, and `W` lies in
`F₁ ∩ U H₁`. -/
theorem map_maxInvariantSubspace_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (maxInvariantSubspace U Ω).map (loopFullMap U Ω).toLinearMap =
      (maxInvariantSubspace U Ω).map F₁.subtype := by
  set V := maxInvariantSubspace U Ω
  have hle : V.map (loopFullMap U Ω).toLinearMap ≤ V.map F₁.subtype := by
    rintro _ ⟨x, hx, rfl⟩
    rcases isLoopInvariant_maxInvariantSubspace U Ω x hx with ⟨y, hy, heq⟩
    exact ⟨y, hy, heq.symm⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 : Module.finrank ℂ (V.map (loopFullMap U Ω).toLinearMap) = Module.finrank ℂ V :=
    (Submodule.equivMapOfInjective _ (loopFullMap U Ω).injective V).finrank_eq.symm
  have h2 : Module.finrank ℂ (V.map F₁.subtype) = Module.finrank ℂ V :=
    F₁.finrank_map_subtype_eq V
  rw [h1, h2]

theorem maxInvariantSubspace_le_comap_map (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    maxInvariantSubspace U Ω ≤ (H₁.map U.toLinearMap).comap F₁.subtype := by
  intro x hx
  have hmem : (x : F) ∈ (maxInvariantSubspace U Ω).map F₁.subtype := ⟨x, hx, rfl⟩
  rw [← map_maxInvariantSubspace_eq U Ω] at hmem
  rcases hmem with ⟨y, _, hy⟩
  change (x : F) ∈ H₁.map U.toLinearMap
  rw [← hy]
  exact ⟨(Ω y : H), (Ω y).2, rfl⟩

end InvariantFiniteDim

end MaximalInvariantSubspace

end Papers.arxiv_2407_19536
