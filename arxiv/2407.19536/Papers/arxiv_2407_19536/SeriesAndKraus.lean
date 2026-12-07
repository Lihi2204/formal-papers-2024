module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.UnitaryProperties
public import Mathlib.Analysis.Normed.Group.InfiniteSum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Resolvent Forms, Direct Sum (2.7), Theorem 3, and Proposition 5

This module formalizes `(2.7)` (`eq:1.20`) and Section 2.3 of `paper.v2.tex`: resolvent forms of
unitary reduction, Theorem 3 (`th:3`, absolute convergence of the Neumann series `(2.46)` /
`eq:1.1c`), and Proposition 5 (`pr:4`, ambient resolvent `(2.47)` / `eq:1.37` and iterative
projection limit `(2.48)` / `eq:1.38a` via `(2.51)` / `eq:1.40`).

## Main declarations

* `Papers.arxiv_2407_19536.unitaryReduction_toContinuousLinearMap_eq_resolvent` and
  `Papers.arxiv_2407_19536.unitaryReduction_toContinuousLinearMap_eq_resolvent_stripped` —
  block resolvent formulas `(2.43)` (`eq:1.10a`) and `(2.45)` (`eq:1.10`).
* `Papers.arxiv_2407_19536.unitaryReduction_toContinuousLinearMap_eq_extResolvent` and
  `Papers.arxiv_2407_19536.unitaryReduction_toContinuousLinearMap_eq_extResolvent_stripped` —
  ambient resolvent formula `(2.47)` (`eq:1.37`).
* `Papers.arxiv_2407_19536.range_block10_map_subtype_sup_inf` and
  `Papers.arxiv_2407_19536.range_block10_sup_comap` — orthogonal direct sum `(2.7)` (`eq:1.20`).
* `Papers.arxiv_2407_19536.summable_norm_kraus_term`,
  `Papers.arxiv_2407_19536.summable_norm_block11_pow_comp_block10`, and
  `Papers.arxiv_2407_19536.unitaryReduction_toContinuousLinearMap_eq_tsum` — Theorem 3 (`th:3`)
  and Neumann series `(2.46)` (`eq:1.1c`).
* `Papers.arxiv_2407_19536.ambient_projector_pow_unitary_eq` and
  `Papers.arxiv_2407_19536.tendsto_unitary_projector_pow` — Proposition 5 (`pr:4`, equations
  `(2.51)` / `eq:1.40` and `(2.48)` / `eq:1.38a`).

## Source correspondence

* `paper.v2.tex` Section 2.1: equation `(2.7)` (`eq:1.20`, lines 566-573).
* `paper.v2.tex` Section 2.3: `(2.43)` (`eq:1.10a`), `(2.45)` (`eq:1.10`), `(2.44)`, Theorem 3
  (`th:3`, `(2.46)` / `eq:1.1c`, lines 1234-1267), Proposition 5 (`pr:4`, `(2.47)` / `eq:1.37`,
  `(2.48)` / `eq:1.38a`, `(2.51)` / `eq:1.40`, lines 1277-1330), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped InnerProductSpace

section ResolventForms

section FixedSubspaceBot

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private theorem isUnit_of_ker_eq_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →L[ℂ] E} (hker : LinearMap.ker T.toLinearMap = ⊥) :
    IsUnit T := by
  have := FiniteDimensional.completeSpace ℂ E
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- When `fixedSubspace U Ω = ⊥`, `I - block11 U Ω` is invertible on `F₁`. -/
theorem isUnit_one_sub_block11_of_fixedSubspace_eq_bot (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (hV : fixedSubspace U Ω = ⊥) :
    IsUnit (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) := by
  refine isUnit_of_ker_eq_bot ?_
  rw [block11_def, ← fixedSubspace_def U Ω]
  exact hV

/-- When `fixedSubspace U Ω = ⊥`, `I - extLoopOp U Ω` is invertible on `F`. -/
theorem isUnit_one_sub_extLoopOp_of_fixedSubspace_eq_bot (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (hV : fixedSubspace U Ω = ⊥) :
    IsUnit (ContinuousLinearMap.id ℂ F - extLoopOp U Ω) := by
  refine isUnit_of_ker_eq_bot ((LinearMap.ker_eq_bot).mpr (injective_iff_map_eq_zero _ |>.mpr ?_))
  intro φ hφ
  have hfix : φ = extLoopOp U Ω φ := sub_eq_zero.mp hφ
  have hmem : F₁.orthogonalProjectionOnto φ ∈ fixedSubspace U Ω := by
    rw [fixedSubspace_def, LinearMap.mem_ker]
    change (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) (F₁.orthogonalProjectionOnto φ) = 0
    rw [sub_apply, ContinuousLinearMap.id_apply, loopOp_apply, sub_eq_zero]
    have h1 := congrArg F₁.orthogonalProjectionOnto hfix
    rw [extLoopOp_apply] at h1
    exact h1
  rw [hV, Submodule.mem_bot] at hmem
  rw [hfix, extLoopOp_apply, hmem, map_zero, Submodule.coe_zero, map_zero]

/-- On the stripped space with maximal invariant subspace removed, `maxInvariantSubspace = ⊥`. -/
theorem maxInvariantSubspace_stripped_eq_bot (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    maxInvariantSubspace (strippedUnitaryMap U Ω) (strippedConnection U Ω) = ⊥ := by
  let incl : ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype) →ₗ[ℂ] F₁ :=
    { toFun := fun x => ⟨(x : F), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W₁ : Submodule ℂ F₁ :=
    (maxInvariantSubspace (strippedUnitaryMap U Ω) (strippedConnection U Ω)).map incl
  have hW₁ : IsLoopInvariant U Ω W₁ := by
    rw [isLoopInvariant_iff]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := (isLoopInvariant_iff _ _ _).mp
      (isLoopInvariant_maxInvariantSubspace (strippedUnitaryMap U Ω) (strippedConnection U Ω))
      x hx
    refine ⟨incl y, ⟨y, hy, rfl⟩, ?_⟩
    have hcoe : ((strippedUnitaryMap U Ω) ((strippedConnection U Ω) x) : F) = (y : F) :=
      congrArg Subtype.val hy_eq
    simpa [incl] using hcoe
  have hle : W₁ ≤ maxInvariantSubspace U Ω := le_maxInvariantSubspace_of_isLoopInvariant hW₁
  rw [eq_bot_iff]
  intro x hx
  have hxV : incl x ∈ maxInvariantSubspace U Ω := hle ⟨x, hx, rfl⟩
  have hxVF : (x : F) ∈ maxInvariantSubspaceF U Ω :=
    (SetLike.ext_iff.mp (maxInvariantSubspaceF_def U Ω) (x : F)).mpr ⟨incl x, hxV, rfl⟩
  have hxVF_orth : (x : F) ∈ (maxInvariantSubspaceF U Ω)ᗮ := x.1.2
  rw [Submodule.mem_bot]
  exact Subtype.ext <| Subtype.ext <| inner_self_eq_zero.mp (hxVF_orth (x : F) hxVF)

/-- On the stripped invariant-free space, `fixedSubspace = ⊥`. -/
theorem fixedSubspace_stripped_eq_bot (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    fixedSubspace (strippedUnitaryMap U Ω) (strippedConnection U Ω) = ⊥ :=
  le_antisymm ((fixedSubspace_le_maxInvariantSubspace _ _).trans
    (maxInvariantSubspace_stripped_eq_bot U Ω).le) bot_le

/-- `I - block11` is always invertible on the stripped invariant-free space. -/
theorem isUnit_one_sub_block11_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    IsUnit (ContinuousLinearMap.id ℂ ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype) -
      block11 (strippedUnitaryMap U Ω) (strippedConnection U Ω)) :=
  isUnit_one_sub_block11_of_fixedSubspace_eq_bot _ _ (fixedSubspace_stripped_eq_bot U Ω)

/-- `I - extLoopOp` is always invertible on the stripped invariant-free space. -/
theorem isUnit_one_sub_extLoopOp_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    IsUnit (ContinuousLinearMap.id ℂ ↥(maxInvariantSubspaceF U Ω)ᗮ -
      extLoopOp (strippedUnitaryMap U Ω) (strippedConnection U Ω)) :=
  isUnit_one_sub_extLoopOp_of_fixedSubspace_eq_bot _ _ (fixedSubspace_stripped_eq_bot U Ω)

/-- The restriction of `I - block11 U Ω` to `(fixedSubspace U Ω)ᗮ` is invertible. -/
theorem isUnit_one_sub_block11_restrict_orthogonal (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    IsUnit ((fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto ∘L
      (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) ∘L (fixedSubspace U Ω)ᗮ.subtypeL) := by
  refine isUnit_of_ker_eq_bot (LinearMap.ker_eq_bot.mpr ((injective_iff_map_eq_zero _).mpr ?_))
  intro x hx
  have hmem : (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) (x : F₁) ∈ (fixedSubspace U Ω)ᗮ := by
    rw [block11_def]
    exact (SetLike.ext_iff.mp (fixedSubspace_orthogonal_eq_range U Ω) _).mpr ⟨(x : F₁), rfl⟩
  have hproj : (fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto
      ((ContinuousLinearMap.id ℂ F₁ - block11 U Ω) (x : F₁)) =
      ⟨(ContinuousLinearMap.id ℂ F₁ - block11 U Ω) (x : F₁), hmem⟩ :=
    (fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩
  change (fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto
    ((ContinuousLinearMap.id ℂ F₁ - block11 U Ω) (x : F₁)) = 0 at hx
  rw [hproj] at hx
  have hx0 : (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) (x : F₁) = 0 := by
    rw [← block11_def]
    exact congrArg Subtype.val hx
  have hxV₁ : (x : F₁) ∈ fixedSubspace U Ω :=
    (SetLike.ext_iff.mp (fixedSubspace_def U Ω) _).mpr (LinearMap.mem_ker.mpr hx0)
  exact Subtype.ext (inner_self_eq_zero.mp (x.2 (x : F₁) hxV₁))

end FixedSubspaceBot

section ResolventIdentities

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Resolvent formula `(2.43)`/`(2.45)` (`eq:1.10a`/`eq:1.10`): when `fixedSubspace U Ω = ⊥`,
`Ω · U = U₀₀ + Ũ₀₁ (I - Ũ₁₁)⁻¹ U₁₀`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_resolvent (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (hV : fixedSubspace U Ω = ⊥) :
    (unitaryReduction U Ω).toContinuousLinearMap = block00 U H₁ F₁ +
      block01 U Ω ∘L Ring.inverse (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) ∘L
        block10 U H₁ F₁ := by
  have hu := isUnit_one_sub_block11_of_fixedSubspace_eq_bot U Ω hV
  ext1 ψ₀
  simp only [LinearMap.coe_toContinuousLinearMap', LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe, add_apply, ContinuousLinearMap.comp_apply]
  refine unitaryReduction_apply_eq_block U Ω ψ₀ ?_
  rw [← block11_def]
  have hmul : (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) *
      Ring.inverse (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) = 1 :=
    Ring.mul_inverse_cancel _ hu
  exact DFunLike.congr_fun hmul (block10 U H₁ F₁ ψ₀)

/-- Ambient resolvent formula `(2.47)` (`eq:1.37`): when `fixedSubspace U Ω = ⊥`,
`Ω · U = F₀ (I - U Ω F₁)⁻¹ U H₀`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_extResolvent (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (hV : fixedSubspace U Ω = ⊥) :
    (unitaryReduction U Ω).toContinuousLinearMap = F₁ᗮ.orthogonalProjectionOnto ∘L
      Ring.inverse (ContinuousLinearMap.id ℂ F - extLoopOp U Ω) ∘L
        ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL) := by
  have hu := isUnit_one_sub_extLoopOp_of_fixedSubspace_eq_bot U Ω hV
  ext1 ψ₀
  simp only [LinearMap.coe_toContinuousLinearMap', LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  set φ : F := Ring.inverse (ContinuousLinearMap.id ℂ F - extLoopOp U Ω) (U (ψ₀ : H))
  have hmul : (ContinuousLinearMap.id ℂ F - extLoopOp U Ω) *
      Ring.inverse (ContinuousLinearMap.id ℂ F - extLoopOp U Ω) = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hS : (ContinuousLinearMap.id ℂ F - extLoopOp U Ω) φ = U (ψ₀ : H) :=
    DFunLike.congr_fun hmul (U (ψ₀ : H))
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_iff_eq_add, extLoopOp_apply] at hS
  set φ₀ := F₁ᗮ.orthogonalProjectionOnto φ
  set φ₁ := F₁.orthogonalProjectionOnto φ
  symm
  refine eq_unitaryReduction_of_reductionSystem (ψ₁ := Ω φ₁) (φ₁ := φ₁) ?_
  rw [reductionSystem_def]
  refine ⟨?_, rfl⟩
  calc
    (φ₀ : F) + (φ₁ : F) = F₁.starProjection φ + F₁ᗮ.starProjection φ := by
      rw [← F₁ᗮ.starProjection_apply, ← F₁.starProjection_apply, add_comm]
    _ = φ := F₁.starProjection_add_starProjection_orthogonal φ
    _ = U (ψ₀ : H) + U (Ω φ₁ : H) := hS
    _ = U ((ψ₀ : H) + (Ω φ₁ : H)) := (map_add U _ _).symm

/-- General block resolvent formula on `(fixedSubspace U Ω)ᗮ`, valid for arbitrary `U` and `Ω`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_resolvent_orthogonal (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (unitaryReduction U Ω).toContinuousLinearMap = block00 U H₁ F₁ +
      block01 U Ω ∘L (fixedSubspace U Ω)ᗮ.subtypeL ∘L
        Ring.inverse ((fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto ∘L
          (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) ∘L (fixedSubspace U Ω)ᗮ.subtypeL) ∘L
        (fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto ∘L block10 U H₁ F₁ := by
  have hu := isUnit_one_sub_block11_restrict_orthogonal U Ω
  set T := (fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto ∘L
    (ContinuousLinearMap.id ℂ F₁ - block11 U Ω) ∘L (fixedSubspace U Ω)ᗮ.subtypeL
  ext1 ψ₀
  simp only [LinearMap.coe_toContinuousLinearMap', LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe, add_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  set φ₁ : ↥(fixedSubspace U Ω)ᗮ :=
    Ring.inverse T ((fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto (block10 U H₁ F₁ ψ₀))
  refine unitaryReduction_apply_eq_block U Ω ψ₀ ?_
  have hmul : T (Ring.inverse T
      ((fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto (block10 U H₁ F₁ ψ₀))) =
      (fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto (block10 U H₁ F₁ ψ₀) :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel T hu) _
  have hmem_res : (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) (φ₁ : F₁) ∈
      (fixedSubspace U Ω)ᗮ :=
    (SetLike.ext_iff.mp (fixedSubspace_orthogonal_eq_range U Ω) _).mpr ⟨(φ₁ : F₁), rfl⟩
  have hmem_b10 : block10 U H₁ F₁ ψ₀ ∈ (fixedSubspace U Ω)ᗮ :=
    (SetLike.ext_iff.mp (fixedSubspace_orthogonal_eq_range U Ω) _).mpr
      (range_block10_le_range_one_sub_loopOp U Ω ⟨ψ₀, rfl⟩)
  have hT_coe : (T φ₁ : F₁) = (ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) (φ₁ : F₁) := by
    change ((fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto
      ((ContinuousLinearMap.id ℂ F₁ - block11 U Ω) (φ₁ : F₁)) : F₁) = _
    rw [block11_def, ← (fixedSubspace U Ω)ᗮ.starProjection_apply,
      (fixedSubspace U Ω)ᗮ.starProjection_eq_self_iff.mpr hmem_res]
  have hb_coe : ((fixedSubspace U Ω)ᗮ.orthogonalProjectionOnto (block10 U H₁ F₁ ψ₀) : F₁) =
      block10 U H₁ F₁ ψ₀ := by
    rw [← (fixedSubspace U Ω)ᗮ.starProjection_apply,
      (fixedSubspace U Ω)ᗮ.starProjection_eq_self_iff.mpr hmem_b10]
  exact hT_coe.symm.trans ((congrArg Subtype.val hmul).trans hb_coe)

/-- General stripped block resolvent formula `(2.45)` (`eq:1.10`) via `strippedUnitaryMap` and
`strippedConnection`, valid for arbitrary `U` and `Ω`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_resolvent_stripped (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    let eH₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)
    let eF₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)
    let U' := strippedUnitaryMap U Ω
    let Ω' := strippedConnection U Ω
    let H₁' := H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype
    let F₁' := F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype
    (unitaryReduction U Ω).toContinuousLinearMap =
      eF₀.symm.toContinuousLinearMap ∘L (block00 U' H₁' F₁' +
        block01 U' Ω' ∘L Ring.inverse (ContinuousLinearMap.id ℂ F₁' - block11 U' Ω') ∘L
          block10 U' H₁' F₁') ∘L eH₀.toContinuousLinearMap := by
  intro eH₀ eF₀ U' Ω' H₁' F₁'
  rw [← unitaryReduction_toContinuousLinearMap_eq_resolvent U' Ω'
    (fixedSubspace_stripped_eq_bot U Ω)]
  ext1 ψ₀
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  exact Subtype.ext <| by
    simpa [eF₀, eH₀] using (unitaryReduction_strip_maxInvariant U Ω ψ₀).symm

/-- General stripped ambient resolvent formula `(2.47)` (`eq:1.37`) via `strippedUnitaryMap` and
`strippedConnection`, valid for arbitrary `U` and `Ω`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_extResolvent_stripped (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    let U' := strippedUnitaryMap U Ω
    let Ω' := strippedConnection U Ω
    (unitaryReduction U Ω).toContinuousLinearMap =
      (orthogonalSubspaceOrthogonalEquiv
          (maxInvariantSubspaceF_le U Ω)).symm.toContinuousLinearMap ∘L
        ((F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype)ᗮ.orthogonalProjectionOnto ∘L
          Ring.inverse (ContinuousLinearMap.id ℂ _ - extLoopOp U' Ω') ∘L
          ((U' : ↥(maxInvariantSubspaceH U Ω)ᗮ →L[ℂ] ↥(maxInvariantSubspaceF U Ω)ᗮ) ∘L
            (H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype)ᗮ.subtypeL)) ∘L
        (orthogonalSubspaceOrthogonalEquiv
          (maxInvariantSubspaceH_le U Ω)).toContinuousLinearMap := by
  intro U' Ω'
  rw [← unitaryReduction_toContinuousLinearMap_eq_extResolvent U' Ω'
    (fixedSubspace_stripped_eq_bot U Ω)]
  ext1 ψ₀
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  exact Subtype.ext <| by
    simpa using (unitaryReduction_strip_maxInvariant U Ω ψ₀).symm

end ResolventIdentities

end ResolventForms

section BlockDirectSum

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ H] in
private theorem image_starProjection_U_orth (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H)
    (F₁ : Submodule ℂ F) :
    (H₁ᗮ.map U.toLinearMap).map F₁.starProjection.toLinearMap =
      (LinearMap.range (block10 U H₁ F₁).toLinearMap).map F₁.subtype := by
  ext y
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, LinearMap.mem_range,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, Submodule.coe_subtype]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨block10 U H₁ F₁ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rw [block10_apply, ← F₁.starProjection_apply]
  · rintro ⟨_, ⟨ψ₀, rfl⟩, rfl⟩
    refine ⟨U (ψ₀ : H), ⟨(ψ₀ : H), ψ₀.2, rfl⟩, ?_⟩
    rw [block10_apply, ← F₁.starProjection_apply]

/-- Orthogonal direct-sum decomposition `(2.7)` (`eq:1.20`):
`F₁ U H₀ ⊕ (F₁ ∩ U H₁) = F₁` inside the ambient space `F`. -/
theorem range_block10_map_subtype_sup_inf (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H)
    (F₁ : Submodule ℂ F) :
    (LinearMap.range (block10 U H₁ F₁).toLinearMap).map F₁.subtype ⟂
        (F₁ ⊓ H₁.map U.toLinearMap) ∧
      (LinearMap.range (block10 U H₁ F₁).toLinearMap).map F₁.subtype ⊔
        (F₁ ⊓ H₁.map U.toLinearMap) = F₁ := by
  have hAB : H₁ᗮ.map U.toLinearMap ⟂ H₁.map U.toLinearMap := by
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change ⟪U x, U y⟫_ℂ = 0
    rw [U.inner_map_map]
    exact inner_eq_zero_symm.mp (hx y hy)
  have hsup : H₁ᗮ.map U.toLinearMap ⊔ H₁.map U.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hsplit := H₁.starProjection_add_starProjection_orthogonal (U.symm y)
    have hy : U (H₁.starProjection (U.symm y)) + U (H₁ᗮ.starProjection (U.symm y)) = y := by
      rw [← map_add, hsplit, U.apply_symm_apply]
    rw [← hy, add_comm]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨H₁ᗮ.starProjection (U.symm y),
        H₁ᗮ.starProjection_apply_mem _, rfl⟩)
      (Submodule.mem_sup_right ⟨H₁.starProjection (U.symm y),
        H₁.starProjection_apply_mem _, rfl⟩)
  have h := submodule_eq_sup_starProjection_inf (W := F₁) hAB hsup
  rwa [image_starProjection_U_orth] at h

/-- Intrinsic `F₁`-space form of `(2.7)` (`eq:1.20`):
`range (F₁ U H₀) ⊕ (F₁ ∩ U H₁) = ⊤` in `F₁`. -/
theorem range_block10_sup_comap (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) :
    LinearMap.range (block10 U H₁ F₁).toLinearMap ⟂ (H₁.map U.toLinearMap).comap F₁.subtype ∧
      LinearMap.range (block10 U H₁ F₁).toLinearMap ⊔ (H₁.map U.toLinearMap).comap F₁.subtype =
        ⊤ := by
  have ⟨horth, hsup⟩ := range_block10_map_subtype_sup_inf U H₁ F₁
  refine ⟨?_, ?_⟩
  · rw [Submodule.isOrtho_iff_inner_eq] at horth ⊢
    intro x hx y hy
    exact horth (x : F) ⟨x, hx, rfl⟩ (y : F) ⟨y.2, hy⟩
  · apply Submodule.map_injective_of_injective F₁.subtype_injective
    rw [Submodule.map_sup, Submodule.map_comap_eq, F₁.range_subtype, Submodule.map_top,
      F₁.range_subtype]
    exact hsup

end BlockDirectSum

section SeriesConvergence

section SpectralDecay

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private theorem norm_add_eq_of_inner_eq_zero' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} {x : ℝ} (hx : 0 ≤ x) (huv : ⟪u, v⟫_ℂ = 0)
    (hsq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = x ^ 2) : ‖u + v‖ = x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hx, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ huv, ← sq, ← sq, hsq]

private noncomputable def extendIsometry {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω₀ : ↥F₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : F ≃ₗᵢ[ℂ] H where
  toFun x := (Ω₀ (F₁ᗮ.orthogonalProjectionOnto x) : H) + (Ω (F₁.orthogonalProjectionOnto x) : H)
  invFun y := (Ω₀.symm (H₁ᗮ.orthogonalProjectionOnto y) : F) +
    (Ω.symm (H₁.orthogonalProjectionOnto y) : F)
  left_inv x := by
    dsimp only
    have hproj0 : H₁ᗮ.orthogonalProjectionOnto
        ((Ω₀ (F₁ᗮ.orthogonalProjectionOnto x) : H) + (Ω (F₁.orthogonalProjectionOnto x) : H)) =
        Ω₀ (F₁ᗮ.orthogonalProjectionOnto x) := by
      rw [map_add, H₁ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,
        H₁ᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (H₁.le_orthogonal_orthogonal (Ω _).2), add_zero]
    have hproj1 : H₁.orthogonalProjectionOnto
        ((Ω₀ (F₁ᗮ.orthogonalProjectionOnto x) : H) + (Ω (F₁.orthogonalProjectionOnto x) : H)) =
        Ω (F₁.orthogonalProjectionOnto x) := by
      rw [map_add, H₁.orthogonalProjectionOnto_apply_of_mem_orthogonal (Ω₀ _).2,
        H₁.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
    rw [hproj0, hproj1, Ω₀.symm_apply_apply, Ω.symm_apply_apply, ← F₁ᗮ.starProjection_apply,
      ← F₁.starProjection_apply, add_comm, F₁.starProjection_add_starProjection_orthogonal]
  right_inv y := by
    dsimp only
    have hproj0 : F₁ᗮ.orthogonalProjectionOnto
        ((Ω₀.symm (H₁ᗮ.orthogonalProjectionOnto y) : F) +
          (Ω.symm (H₁.orthogonalProjectionOnto y) : F)) =
        Ω₀.symm (H₁ᗮ.orthogonalProjectionOnto y) := by
      rw [map_add, F₁ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,
        F₁ᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (F₁.le_orthogonal_orthogonal (Ω.symm _).2), add_zero]
    have hproj1 : F₁.orthogonalProjectionOnto
        ((Ω₀.symm (H₁ᗮ.orthogonalProjectionOnto y) : F) +
          (Ω.symm (H₁.orthogonalProjectionOnto y) : F)) =
        Ω.symm (H₁.orthogonalProjectionOnto y) := by
      rw [map_add, F₁.orthogonalProjectionOnto_apply_of_mem_orthogonal (Ω₀.symm _).2,
        F₁.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
    rw [hproj0, hproj1, Ω₀.apply_symm_apply, Ω.apply_symm_apply, ← H₁ᗮ.starProjection_apply,
      ← H₁.starProjection_apply, add_comm, H₁.starProjection_add_starProjection_orthogonal]
  map_add' _ _ := by simp only [map_add, Submodule.coe_add]; abel
  map_smul' _ _ := by simp only [map_smul, Submodule.coe_smul, smul_add]; rfl
  norm_map' x := norm_add_eq_of_inner_eq_zero' (norm_nonneg x)
    (inner_eq_zero_symm.mpr ((Ω₀ _).2 _ (Ω _).2)) <| by
      rw [show ‖(Ω₀ (F₁ᗮ.orthogonalProjectionOnto x) : H)‖ = ‖F₁ᗮ.starProjection x‖ from
          Ω₀.norm_map _,
        show ‖(Ω (F₁.orthogonalProjectionOnto x) : H)‖ = ‖F₁.starProjection x‖ from
          Ω.norm_map _,
        F₁.norm_sq_eq_add_norm_sq_starProjection x, add_comm]

private theorem extendIsometry_apply_mem {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω₀ : ↥F₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (φ₁ : F₁) :
    extendIsometry Ω₀ Ω (φ₁ : F) = (Ω φ₁ : H) := by
  dsimp [extendIsometry]
  rw [F₁ᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (F₁.le_orthogonal_orthogonal φ₁.2),
    map_zero, Submodule.coe_zero, zero_add, F₁.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem pow_proj_comp_extendIsometry_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω₀ : ↥F₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ) (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (m : ℕ) (hm : 1 ≤ m) (x : F) :
    (((F₁.starProjection ∘L (((extendIsometry Ω₀ Ω).trans U : F →L[ℂ] F) ∘L F₁.starProjection)) ^
      m) x) = (((loopOp U Ω) ^ m) (F₁.orthogonalProjectionOnto x) : F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change F₁.starProjection (U (extendIsometry Ω₀ Ω (F₁.starProjection x))) =
      (loopOp U Ω (F₁.orthogonalProjectionOnto x) : F)
    rw [F₁.starProjection_apply, F₁.starProjection_apply, extendIsometry_apply_mem, loopOp_apply,
      ← F₁.starProjection_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (Nat.le_add_left 1 k)]
    change F₁.starProjection (U (extendIsometry Ω₀ Ω
      (F₁.starProjection (((loopOp U Ω) ^ (k + 1)) (F₁.orthogonalProjectionOnto x) : F)))) = _
    rw [F₁.starProjection_apply, F₁.starProjection_apply,
      F₁.orthogonalProjectionOnto_mem_subspace_eq_self, extendIsometry_apply_mem,
      ← loopOp_apply U Ω, ← mul_apply_eq_comp, ← pow_succ']

private theorem clm_norm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) : ∀ n : ℕ, 1 ≤ n → ‖T ^ n‖ ≤ ‖T‖ ^ n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by rw [pow_one, pow_one]
  | n + 2, _ => by
    have ih := clm_norm_pow_le T (n + 1) (Nat.le_add_left 1 n)
    rw [pow_succ' T (n + 1), pow_succ' ‖T‖ (n + 1), ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.opNorm_comp_le T _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg T))

/-- When `maxInvariantSubspace U Ω = ⊥` and `F₁ ≠ ⊥`, `‖(block11 U Ω) ^ d'‖ < 1` for all
`d' ≥ finrank ℂ F₁`. -/
theorem opNorm_block11_pow_lt_one_of_maxInvariantSubspace_eq_bot (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁)
    (hV : maxInvariantSubspace U Ω = ⊥) (hF₁ : F₁ ≠ ⊥) {d' : ℕ}
    (hd : Module.finrank ℂ F₁ ≤ d') :
    ‖(block11 U Ω) ^ d'‖ < 1 := by
  have hdim_eq : Module.finrank ℂ ↥F₁ᗮ = Module.finrank ℂ ↥H₁ᗮ := by
    have hHF := U.toLinearEquiv.finrank_eq
    have h1 := Ω.toLinearEquiv.finrank_eq
    have hH := Submodule.finrank_add_finrank_orthogonal H₁
    have hF := Submodule.finrank_add_finrank_orthogonal F₁
    omega
  let Ω₀ : ↥F₁ᗮ ≃ₗᵢ[ℂ] ↥H₁ᗮ :=
    (stdOrthonormalBasis ℂ ↥F₁ᗮ).equiv (stdOrthonormalBasis ℂ ↥H₁ᗮ) (finCongr hdim_eq)
  let U_self : F ≃ₗᵢ[ℂ] F := (extendIsometry Ω₀ Ω).trans U
  have hd_pos : 1 ≤ d' := le_trans (Module.finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr hF₁)) hd
  let T_self : F →L[ℂ] F := F₁.starProjection ∘L ((U_self : F →L[ℂ] F) ∘L F₁.starProjection)
  have hnorm_eq : ‖T_self ^ d'‖ = ‖(loopOp U Ω) ^ d'‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (loopOp U Ω ^ d')) fun x => ?_
      rw [pow_proj_comp_extendIsometry_apply U Ω₀ Ω d' hd_pos x, Submodule.norm_coe]
      exact (((loopOp U Ω) ^ d').le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (F₁.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T_self ^ d')) fun φ₁ => ?_
      have h1 : (((loopOp U Ω) ^ d') φ₁ : F) = (T_self ^ d') (φ₁ : F) := by
        rw [pow_proj_comp_extendIsometry_apply U Ω₀ Ω d' hd_pos (φ₁ : F),
          F₁.orthogonalProjectionOnto_mem_subspace_eq_self]
      rw [← Submodule.norm_coe (((loopOp U Ω) ^ d') φ₁), h1]
      exact (T_self ^ d').le_opNorm (φ₁ : F)
  have hne_one : ‖T_self ^ d'‖ ≠ 1 := by
    intro h1
    obtain ⟨K, hKF₁, hKne, hKinv⟩ :=
      (exists_invariant_submodule_iff_opNorm_pow_eq_one U_self F₁ hF₁ hd).mpr h1
    let K₁ : Submodule ℂ F₁ := K.comap F₁.subtype
    have hK₁_inv : IsLoopInvariant U Ω K₁ := by
      rw [isLoopInvariant_iff]
      intro y hy
      have hyK : (y : F) ∈ K := hy
      have hUy : U_self (y : F) ∈ K := hKinv (y : F) hyK
      have hUeq : U_self (y : F) = U (Ω y : H) := by
        change U (extendIsometry Ω₀ Ω (y : F)) = _
        rw [extendIsometry_apply_mem]
      rw [hUeq] at hUy
      exact ⟨⟨U (Ω y : H), hKF₁ hUy⟩, hUy, rfl⟩
    have hK₁_le : K₁ ≤ maxInvariantSubspace U Ω :=
      le_maxInvariantSubspace_of_isLoopInvariant hK₁_inv
    rw [hV, le_bot_iff] at hK₁_le
    apply hKne
    rw [eq_bot_iff]
    intro x hxK
    have hxF₁ : x ∈ F₁ := hKF₁ hxK
    have hxK₁ : (⟨x, hxF₁⟩ : F₁) ∈ K₁ := hxK
    rw [hK₁_le] at hxK₁
    exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hxK₁))
  have hloop_le : ‖loopOp U Ω‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [loopOp_apply, one_mul]
    exact (F₁.norm_orthogonalProjectionOnto_apply_le _).trans
      (by rw [U.norm_map]; exact (Ω.norm_map z).le)
  have hpow_le : ‖(loopOp U Ω) ^ d'‖ ≤ 1 := by
    calc ‖(loopOp U Ω) ^ d'‖ ≤ ‖loopOp U Ω‖ ^ d' := clm_norm_pow_le _ d' hd_pos
      _ ≤ 1 ^ d' := pow_le_pow_left₀ (norm_nonneg (loopOp U Ω)) hloop_le d'
      _ = 1 := one_pow d'
  rw [block11_def]
  exact lt_of_le_of_ne hpow_le (hnorm_eq ▸ hne_one)

/-- On the stripped invariant-free space, letting `d := Module.finrank ℂ F₁`, either
`block11 = 0` or `‖block11 ^ d‖ < 1`. -/
theorem block11_stripped_eq_zero_or_opNorm_pow_lt_one (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    let U' := strippedUnitaryMap U Ω
    let Ω' := strippedConnection U Ω
    block11 U' Ω' = 0 ∨ ‖(block11 U' Ω') ^ Module.finrank ℂ F₁‖ < 1 := by
  intro U' Ω'
  by_cases hbot : F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype = ⊥
  · left
    ext1 x
    have hsub : Subsingleton ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype) := by
      rw [hbot]
      infer_instance
    simp [Subsingleton.elim x 0]
  · right
    refine opNorm_block11_pow_lt_one_of_maxInvariantSubspace_eq_bot _ _
      (maxInvariantSubspace_stripped_eq_bot U Ω) hbot ?_
    let incl : F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype →ₗ[ℂ] F₁ :=
      { toFun := fun x => ⟨(x : F), x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : F₁ => (z : F)) h))
    exact LinearMap.finrank_le_finrank_of_injective hinj

private def natProdFinEquiv {d : ℕ} (hd : 0 < d) : ℕ × Fin d ≃ ℕ where
  toFun p := p.1 * d + p.2
  invFun n := (n / d, ⟨n % d, Nat.mod_lt n hd⟩)
  left_inv p := by
    ext1
    · dsimp only
      rw [Nat.mul_comm p.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.2, add_zero]
    · ext1
      dsimp only
      rw [Nat.mul_comm p.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv n := Nat.div_add_mod' n d

private theorem summable_norm_pow_of_opNorm_le_one_of_pow_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) {d : ℕ} (hd : 0 < d)
    (hpow : ‖T ^ d‖ < 1) : Summable (fun n : ℕ => ‖T ^ n‖) := by
  set N : ℝ := ‖T ^ d‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hpow_le : ∀ m : ℕ, ‖T ^ m‖ ≤ 1 := fun m => by
    induction m with
    | zero => exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le T _).trans
        ((mul_le_mul hT ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hgeom : Summable (fun p : ℕ × Fin d => N ^ p.1) := by
    rw [summable_prod_of_nonneg (fun _ => pow_nonneg hN0 _)]
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simpa [tsum_fintype] using (summable_geometric_of_lt_one hN0 hpow).mul_left (d : ℝ)
  rw [← (natProdFinEquiv hd).summable_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hgeom
  change ‖T ^ (p.1 * d + (p.2 : ℕ))‖ ≤ N ^ p.1
  rw [pow_add, mul_comm p.1 d, pow_mul, ContinuousLinearMap.mul_def]
  calc
    ‖((T ^ d) ^ p.1).comp (T ^ (p.2 : ℕ))‖ ≤ ‖(T ^ d) ^ p.1‖ * ‖T ^ (p.2 : ℕ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (N ^ p.1) * 1 := by
      refine mul_le_mul ?_ (hpow_le _) (norm_nonneg _) (pow_nonneg hN0 _)
      by_cases hp : p.1 = 0
      · rw [hp, pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
      · exact clm_norm_pow_le (T ^ d) p.1 (Nat.pos_of_ne_zero hp)
    _ = N ^ p.1 := mul_one _

/-- On the stripped invariant-free space, `fun n ↦ ‖(block11 U' Ω') ^ n‖` is summable. -/
theorem summable_norm_pow_block11_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    let U' := strippedUnitaryMap U Ω
    let Ω' := strippedConnection U Ω
    Summable (fun n : ℕ => ‖(block11 U' Ω') ^ n‖) := by
  intro U' Ω'
  have hzero_case : block11 U' Ω' = 0 → Summable (fun n : ℕ => ‖(block11 U' Ω') ^ n‖) := by
    intro h0
    rw [h0, ← summable_nat_add_iff 1]
    simp only [zero_pow (Nat.succ_ne_zero _), norm_zero]
    exact summable_zero
  rcases block11_stripped_eq_zero_or_opNorm_pow_lt_one U Ω with h0 | hlt
  · exact hzero_case h0
  · set d := Module.finrank ℂ F₁
    by_cases hd0 : d = 0
    · have hF₁ : F₁ = ⊥ := Submodule.finrank_eq_zero.mp hd0
      have hF₁' : F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hxF₁ : (x.1 : F) ∈ F₁ := Submodule.mem_comap.mp hx
        have hx0 : (x.1 : F) = 0 := (Submodule.mem_bot ℂ).mp (hF₁ ▸ hxF₁)
        exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hx0)
      have hsub : Subsingleton ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype) := by
        rw [hF₁']
        infer_instance
      exact hzero_case (Subsingleton.elim _ _)
    · have hd : 0 < d := Nat.pos_of_ne_zero hd0
      have hle : ‖block11 U' Ω'‖ ≤ 1 := by
        rw [block11_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
        rw [loopOp_apply, one_mul]
        exact (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans
          (by rw [U'.norm_map]; exact (Ω'.norm_map z).le)
      exact summable_norm_pow_of_opNorm_le_one_of_pow_lt_one hle hd hlt

end SpectralDecay

section StrippedBridge

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ H] in
private theorem orthogonalProjectionOnto_stripped_coe (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (y' : ↥(maxInvariantSubspaceF U Ω)ᗮ) :
    (((F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype).orthogonalProjectionOnto y' :
      ↥(F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype)) : F) =
      (F₁ ⊓ (maxInvariantSubspaceF U Ω)ᗮ).starProjection (y' : F) := by
  let VF := maxInvariantSubspaceF U Ω
  let F₁' := F₁.comap VFᗮ.subtype
  have hmemF₁ : ((F₁'.orthogonalProjectionOnto y' : ↥VFᗮ) : F) ∈ F₁ :=
    (F₁'.orthogonalProjectionOnto y').2
  have hmemVF : ((F₁'.orthogonalProjectionOnto y' : ↥VFᗮ) : F) ∈ VFᗮ :=
    (F₁'.orthogonalProjectionOnto y' : ↥VFᗮ).2
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.mem_inf.mpr ⟨hmemF₁, hmemVF⟩) ?_).symm
  rintro w ⟨hwF₁, hwVF⟩
  have h1 := F₁'.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨⟨w, hwVF⟩, hwF₁⟩ y'
  change ⟪(F₁'.orthogonalProjectionOnto y' : F), w⟫_ℂ = ⟪(y' : F), w⟫_ℂ at h1
  have h1' : ⟪w, (F₁'.orthogonalProjectionOnto y' : F)⟫_ℂ = ⟪w, (y' : F)⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) w, ← inner_conj_symm (𝕜 := ℂ) w, h1]
  rw [inner_sub_right, h1', sub_self]

omit [FiniteDimensional ℂ H] in
private theorem orthogonalProjectionOnto_orthogonal_stripped_coe (U : H ≃ₗᵢ[ℂ] F)
    {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁)
    (y' : ↥(maxInvariantSubspaceF U Ω)ᗮ) :
    ((orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)).symm
      ((F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype)ᗮ.orthogonalProjectionOnto y') : F) =
      F₁ᗮ.orthogonalProjectionOnto (y' : F) := by
  let F₁' : Submodule ℂ ↥(maxInvariantSubspaceF U Ω)ᗮ :=
    F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype
  let eF₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)
  rw [← F₁ᗮ.starProjection_apply]
  refine (Submodule.eq_starProjection_of_mem_orthogonal (eF₀.symm _).2 fun w hw => ?_).symm
  have h1 := (F₁'ᗮ : Submodule ℂ _).inner_orthogonalProjectionOnto_eq_of_mem_right
    (eF₀ ⟨w, hw⟩) y'
  change ⟪((F₁'ᗮ.orthogonalProjectionOnto y' : ↥(maxInvariantSubspaceF U Ω)ᗮ) : F),
      ((eF₀ ⟨w, hw⟩ : ↥(maxInvariantSubspaceF U Ω)ᗮ) : F)⟫_ℂ =
    ⟪(y' : F), ((eF₀ ⟨w, hw⟩ : ↥(maxInvariantSubspaceF U Ω)ᗮ) : F)⟫_ℂ at h1
  rw [coe_orthogonalSubspaceOrthogonalEquiv,
    ← coe_orthogonalSubspaceOrthogonalEquiv_symm (maxInvariantSubspaceF_le U Ω)] at h1
  have h1' :
      ⟪w, (eF₀.symm (F₁'ᗮ.orthogonalProjectionOnto y') : F)⟫_ℂ = ⟪w, (y' : F)⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) w, ← inner_conj_symm (𝕜 := ℂ) w, h1]
  rw [inner_sub_right, h1', sub_self]

private theorem pow_extLoopOp_stripped_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (n : ℕ) (ψ₀ : ↥H₁ᗮ) :
    let U' := strippedUnitaryMap U Ω
    let Ω' := strippedConnection U Ω
    let eH₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)
    (((extLoopOp U' Ω' ^ n) (U' ((eH₀ ψ₀ : ↥(H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype)ᗮ) :
      ↥(maxInvariantSubspaceH U Ω)ᗮ)) : ↥(maxInvariantSubspaceF U Ω)ᗮ) : F) =
      (extLoopOp U Ω ^ n) (U (ψ₀ : H)) := by
  intro U' Ω' eH₀
  let VF := maxInvariantSubspaceF U Ω
  have hU : ∀ x : H, (U : H →L[ℂ] F) x = U x := fun _ => rfl
  have hpow := DFunLike.congr_fun (pow_extLoopOp_comp_U_eq_stripped U Ω n) ψ₀
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    hU] at hpow
  rw [hpow]
  clear hpow
  dsimp only [U', Ω', eH₀]
  induction n with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      coe_strippedUnitaryMap, coe_orthogonalSubspaceOrthogonalEquiv]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    have hstep : ∀ y' : ↥VFᗮ,
        ((extLoopOp U' Ω' y' : ↥VFᗮ) : F) =
          (extLoopOp U Ω ∘L (F₁ ⊓ VFᗮ).starProjection) (y' : F) := fun y' => by
      dsimp only [U', Ω']
      rw [extLoopOp_apply, coe_strippedUnitaryMap, coe_strippedConnection,
        ContinuousLinearMap.comp_apply, extLoopOp_apply]
      have hp : F₁.orthogonalProjectionOnto ((F₁ ⊓ VFᗮ).starProjection (y' : F)) =
          ⟨(F₁ ⊓ VFᗮ).starProjection (y' : F), ((F₁ ⊓ VFᗮ).starProjection_apply_mem _).1⟩ :=
        Subtype.ext (by rw [← F₁.starProjection_apply, F₁.starProjection_eq_self_iff.mpr
          ((F₁ ⊓ VFᗮ).starProjection_apply_mem _).1])
      rw [hp]
      have hsub : (⟨(F₁ ⊓ VFᗮ).starProjection (y' : F),
            ((F₁ ⊓ VFᗮ).starProjection_apply_mem (y' : F)).1⟩ : F₁) =
          ⟨((F₁.comap VFᗮ.subtype).orthogonalProjectionOnto y' : ↥VFᗮ),
            ((F₁.comap VFᗮ.subtype).orthogonalProjectionOnto y').2⟩ :=
        Subtype.ext (orthogonalProjectionOnto_stripped_coe U Ω y').symm
      rw [← hsub]
    dsimp only [U', Ω'] at hstep
    rw [hstep, ih]

section TailPowers

variable {H' F' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']

/-- Iterated loop block formula:
`(((block11 U Ω) ^ m) ∘L block10 U H₁ F₁) ψ₀ =
  F₁.orthogonalProjectionOnto ((extLoopOp U Ω ^ m) (U ψ₀))`. -/
theorem block11_pow_comp_block10_apply (U : H' ≃ₗᵢ[ℂ] F') {H₁' : Submodule ℂ H'}
    {F₁' : Submodule ℂ F'} (Ω : F₁' ≃ₗᵢ[ℂ] H₁') (m : ℕ) (ψ₀ : ↥H₁'ᗮ) :
    (((block11 U Ω) ^ m) ∘L block10 U H₁' F₁') ψ₀ =
      F₁'.orthogonalProjectionOnto ((extLoopOp U Ω ^ m) (U (ψ₀ : H'))) := by
  induction m with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, block10_apply]
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change block11 U Ω ((((block11 U Ω) ^ m) ∘L block10 U H₁' F₁') ψ₀) = _
    rw [ih, block11_apply, loopOp_apply, pow_succ', mul_apply_eq_comp, extLoopOp_apply]

/-- Iterated Kraus term formula:
`(block01 U Ω ∘L ((block11 U Ω) ^ m) ∘L block10 U H₁ F₁) ψ₀ =
  F₁ᗮ.orthogonalProjectionOnto ((extLoopOp U Ω ^ (m + 1)) (U ψ₀))`. -/
theorem block01_comp_block11_pow_comp_block10_apply (U : H' ≃ₗᵢ[ℂ] F') {H₁' : Submodule ℂ H'}
    {F₁' : Submodule ℂ F'} (Ω : F₁' ≃ₗᵢ[ℂ] H₁') (m : ℕ) (ψ₀ : ↥H₁'ᗮ) :
    (block01 U Ω ∘L ((block11 U Ω) ^ m) ∘L block10 U H₁' F₁') ψ₀ =
      F₁'ᗮ.orthogonalProjectionOnto ((extLoopOp U Ω ^ (m + 1)) (U (ψ₀ : H'))) := by
  rw [ContinuousLinearMap.comp_apply, block11_pow_comp_block10_apply, block01_apply, pow_succ',
    mul_apply_eq_comp, extLoopOp_apply]

end TailPowers

private theorem kraus_tail_eq_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (n : ℕ) :
    let U' := strippedUnitaryMap U Ω
    let Ω' := strippedConnection U Ω
    block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁ =
      (orthogonalSubspaceOrthogonalEquiv
          (maxInvariantSubspaceF_le U Ω)).symm.toContinuousLinearMap ∘L
        (block01 U' Ω' ∘L ((block11 U' Ω') ^ n) ∘L
          block10 U' (H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype)
            (F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype)) ∘L
        (orthogonalSubspaceOrthogonalEquiv
          (maxInvariantSubspaceH_le U Ω)).toContinuousLinearMap := by
  intro U' Ω'
  let eH₀ := orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)
  ext1 ψ₀
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  dsimp only [U', Ω']
  change (block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀ =
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)).symm
      ((block01 (strippedUnitaryMap U Ω) (strippedConnection U Ω) ∘L
        ((block11 (strippedUnitaryMap U Ω) (strippedConnection U Ω)) ^ n) ∘L
        block10 (strippedUnitaryMap U Ω) (H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype)
          (F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype)) (eH₀ ψ₀))
  rw [block01_comp_block11_pow_comp_block10_apply U Ω n ψ₀,
    block01_comp_block11_pow_comp_block10_apply (strippedUnitaryMap U Ω) (strippedConnection U Ω) n
      (eH₀ ψ₀)]
  refine Subtype.ext ?_
  rw [orthogonalProjectionOnto_orthogonal_stripped_coe U Ω,
    pow_extLoopOp_stripped_apply U Ω (n + 1)]

private theorem loop_tail_eq_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (n : ℕ) (ψ₀ : ↥H₁ᗮ) :
    ((((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀ : F) =
      ((((block11 (strippedUnitaryMap U Ω) (strippedConnection U Ω)) ^ n) ∘L
          block10 (strippedUnitaryMap U Ω) (H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype)
            (F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype))
        (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω) ψ₀) : F) := by
  rw [block11_pow_comp_block10_apply U Ω n ψ₀,
    block11_pow_comp_block10_apply (strippedUnitaryMap U Ω) (strippedConnection U Ω) n _,
    orthogonalProjectionOnto_stripped_coe U Ω, pow_extLoopOp_stripped_apply U Ω n ψ₀]
  have hVF_orth : (extLoopOp U Ω ^ n) (U (ψ₀ : H)) ∈ (maxInvariantSubspaceF U Ω)ᗮ := by
    rw [← pow_extLoopOp_stripped_apply U Ω n ψ₀]
    exact Submodule.coe_mem _
  have hsplit := DFunLike.congr_fun (starProjection_eq_stripped_add_maxInvariantF U Ω)
    ((extLoopOp U Ω ^ n) (U (ψ₀ : H)))
  rw [add_apply, (maxInvariantSubspaceF U Ω).starProjection_apply_eq_zero_iff.mpr hVF_orth,
    add_zero] at hsplit
  rw [← F₁.starProjection_apply, hsplit]

private theorem block00_eq_stripped (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)).symm.toContinuousLinearMap ∘L
        block00 (strippedUnitaryMap U Ω) (H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype)
          (F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype) ∘L
        (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)).toContinuousLinearMap =
      block00 U H₁ F₁ := by
  ext1 ψ₀
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, block00_apply]
  refine Subtype.ext ?_
  rw [orthogonalProjectionOnto_orthogonal_stripped_coe U Ω, coe_strippedUnitaryMap,
    coe_orthogonalSubspaceOrthogonalEquiv]

end StrippedBridge

section Theorem3AndProp4

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Absolute convergence of the Kraus operator series in Theorem 3 (`th:3`, `(2.46)` / `eq:1.1c`):
`Summable (fun n ↦ ‖Ũ₀₁ Ũ₁₁^n U₁₀‖)`. -/
theorem summable_norm_kraus_term (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    Summable (fun n : ℕ => ‖block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁‖) := by
  let U' := strippedUnitaryMap U Ω
  let Ω' := strippedConnection U Ω
  let H₁' := H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype
  let F₁' := F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype
  let eH₀ :=
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)).toContinuousLinearMap
  let eF₀ :=
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)).symm.toContinuousLinearMap
  have hbound : Summable
      (fun n : ℕ => ‖eF₀‖ * (‖block01 U' Ω'‖ * ‖block11 U' Ω' ^ n‖ * ‖block10 U' H₁' F₁'‖) *
        ‖eH₀‖) :=
    ((((summable_norm_pow_block11_stripped U Ω).mul_left ‖block01 U' Ω'‖).mul_right
      ‖block10 U' H₁' F₁'‖).mul_left ‖eF₀‖).mul_right ‖eH₀‖
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hbound
  rw [kraus_tail_eq_stripped U Ω n]
  calc ‖eF₀ ∘L (block01 U' Ω' ∘L ((block11 U' Ω') ^ n) ∘L block10 U' H₁' F₁') ∘L eH₀‖
      ≤ ‖eF₀‖ * ‖(block01 U' Ω' ∘L ((block11 U' Ω') ^ n) ∘L block10 U' H₁' F₁') ∘L eH₀‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖eF₀‖ * ((‖block01 U' Ω'‖ * ‖block11 U' Ω' ^ n‖ * ‖block10 U' H₁' F₁'‖) * ‖eH₀‖) := by
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖eF₀‖ * (‖block01 U' Ω'‖ * ‖block11 U' Ω' ^ n‖ * ‖block10 U' H₁' F₁'‖) * ‖eH₀‖ := by
        ring

/-- Absolute convergence of the internal loop sequence:
`Summable (fun n ↦ ‖Ũ₁₁^n U₁₀‖)`. -/
theorem summable_norm_block11_pow_comp_block10 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    Summable (fun n : ℕ => ‖((block11 U Ω) ^ n) ∘L block10 U H₁ F₁‖) := by
  let U' := strippedUnitaryMap U Ω
  let Ω' := strippedConnection U Ω
  let H₁' := H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype
  let F₁' := F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype
  have hbound : Summable (fun n : ℕ => ‖block11 U' Ω' ^ n‖ * ‖block10 U' H₁' F₁'‖) :=
    (summable_norm_pow_block11_stripped U Ω).mul_right _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hbound
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ₀ => ?_
  have hcoe : ‖((((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀)‖ =
      ‖((((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀ : F)‖ := rfl
  rw [hcoe, loop_tail_eq_stripped U Ω n ψ₀]
  change ‖((((block11 U' Ω') ^ n) ∘L block10 U' H₁' F₁')
      (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω) ψ₀))‖ ≤ _
  rw [ContinuousLinearMap.comp_apply]
  refine ((block11 U' Ω' ^ n).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((block10 U' H₁' F₁').le_opNorm _) (norm_nonneg _)).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_assoc]

private theorem ring_inverse_one_sub_eq_tsum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {T : E →L[ℂ] E}
    (hu : IsUnit (ContinuousLinearMap.id ℂ E - T))
    (hsum : Summable (fun n : ℕ => ‖T ^ n‖)) :
    Ring.inverse (ContinuousLinearMap.id ℂ E - T) = ∑' n : ℕ, T ^ n := by
  have := FiniteDimensional.completeSpace ℂ E
  rw [← ContinuousLinearMap.one_def] at hu ⊢
  have hT : Summable (fun n : ℕ => T ^ n) := hsum.of_norm
  have hmul : (1 - T) * ∑' n : ℕ, T ^ n = 1 := hT.one_sub_mul_tsum_pow
  calc
    Ring.inverse (1 - T) = Ring.inverse (1 - T) * ((1 - T) * ∑' n : ℕ, T ^ n) := by
      rw [hmul, mul_one]
    _ = (Ring.inverse (1 - T) * (1 - T)) * ∑' n : ℕ, T ^ n := (mul_assoc _ _ _).symm
    _ = ∑' n : ℕ, T ^ n := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

/-- Theorem 3 (`th:3`, `(2.46)` / `eq:1.1c`): Neumann series expansion
`Ω · U = U₀₀ + ∑' n, Ũ₀₁ Ũ₁₁^n U₁₀`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_tsum (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (unitaryReduction U Ω).toContinuousLinearMap = block00 U H₁ F₁ +
      ∑' n : ℕ, block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁ := by
  have := FiniteDimensional.completeSpace ℂ H
  have := FiniteDimensional.completeSpace ℂ F
  let U' := strippedUnitaryMap U Ω
  let Ω' := strippedConnection U Ω
  let H₁' := H₁.comap (maxInvariantSubspaceH U Ω)ᗮ.subtype
  let F₁' := F₁.comap (maxInvariantSubspaceF U Ω)ᗮ.subtype
  let eH₀ :=
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceH_le U Ω)).toContinuousLinearMap
  let eF₀ :=
    (orthogonalSubspaceOrthogonalEquiv (maxInvariantSubspaceF_le U Ω)).symm.toContinuousLinearMap
  have hres := unitaryReduction_toContinuousLinearMap_eq_resolvent_stripped U Ω
  have hinv : Ring.inverse (ContinuousLinearMap.id ℂ F₁' - block11 U' Ω') =
      ∑' n : ℕ, block11 U' Ω' ^ n :=
    ring_inverse_one_sub_eq_tsum (isUnit_one_sub_block11_stripped U Ω)
      (summable_norm_pow_block11_stripped U Ω)
  have hT_hasSum : HasSum (fun n : ℕ => block11 U' Ω' ^ n) (∑' n : ℕ, block11 U' Ω' ^ n) :=
    (summable_norm_pow_block11_stripped U Ω).of_norm.hasSum
  let g : (F₁' →L[ℂ] F₁') →+ (↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) :=
    { toFun := fun X => eF₀ ∘L (block01 U' Ω' ∘L X ∘L block10 U' H₁' F₁') ∘L eH₀
      map_zero' := by simp
      map_add' := fun X Y => by
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add] }
  have hg_cont : Continuous g := by
    change Continuous fun X : F₁' →L[ℂ] F₁' =>
      eF₀ ∘L (block01 U' Ω' ∘L X ∘L block10 U' H₁' F₁') ∘L eH₀
    exact continuous_const.clm_comp
      ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).clm_comp
        continuous_const)
  have hg_hasSum := hT_hasSum.map g hg_cont
  have hterm : ∀ n : ℕ,
      g (block11 U' Ω' ^ n) = block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁ :=
    fun n => (kraus_tail_eq_stripped U Ω n).symm
  simp_rw [Function.comp_def, hterm] at hg_hasSum
  rw [hres, hinv, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    block00_eq_stripped U Ω]
  exact congrArg (block00 U H₁ F₁ + ·) hg_hasSum.tsum_eq.symm

/-- Pointwise form of Theorem 3 (`th:3`, `(2.46)` / `eq:1.1c`):
`unitaryReduction U Ω ψ₀ = U₀₀ ψ₀ + ∑' n, (Ũ₀₁ Ũ₁₁^n U₁₀) ψ₀`. -/
theorem unitaryReduction_apply_eq_tsum (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    unitaryReduction U Ω ψ₀ = block00 U H₁ F₁ ψ₀ +
      ∑' n : ℕ, (block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀ := by
  have := FiniteDimensional.completeSpace ℂ H
  have := FiniteDimensional.completeSpace ℂ F
  have hsum : Summable (fun n : ℕ => block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) :=
    (summable_norm_kraus_term U Ω).of_norm
  have hev :
      (∑' n : ℕ, block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀ =
        ∑' n : ℕ, (block01 U Ω ∘L ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) ψ₀ :=
    (hsum.hasSum.map (ContinuousLinearMap.apply ℂ ↥F₁ᗮ ψ₀).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ ↥F₁ᗮ ψ₀).continuous).tsum_eq.symm
  change (unitaryReduction U Ω).toContinuousLinearMap ψ₀ = _
  rw [unitaryReduction_toContinuousLinearMap_eq_tsum U Ω, add_apply, hev]

omit [FiniteDimensional ℂ H] in
private theorem extLoopOp_comp_starProjection (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    extLoopOp U Ω ∘L F₁.starProjection = extLoopOp U Ω := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, extLoopOp_apply]
  have hp : F₁.orthogonalProjectionOnto (F₁.starProjection x) = F₁.orthogonalProjectionOnto x :=
    Subtype.ext <| by
      rw [← F₁.starProjection_apply, ← F₁.starProjection_apply,
        F₁.starProjection_eq_self_iff.mpr (F₁.starProjection_apply_mem x)]
  rw [hp]

omit [FiniteDimensional ℂ H] in
private theorem extLoopOp_comp_orthogonal_starProjection (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    extLoopOp U Ω ∘L F₁ᗮ.starProjection = 0 := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, extLoopOp_apply, zero_apply]
  have h0 : F₁.orthogonalProjectionOnto (F₁ᗮ.starProjection x) = 0 :=
    F₁.orthogonalProjectionOnto_eq_zero_iff.mpr (F₁ᗮ.starProjection_apply_mem x)
  rw [h0, map_zero, Submodule.coe_zero, map_zero]

omit [FiniteDimensional ℂ H] in
/-- Proposition 5 identity `(2.51)` (`eq:1.40`):
`(F₀ + U Ω F₁) ^ n = F₁ (U Ω F₁) ^ n + ∑ k ∈ range (n + 1), F₀ (U Ω F₁) ^ k`. -/
theorem ambient_projector_pow_unitary_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (n : ℕ) :
    (F₁ᗮ.starProjection + extLoopOp U Ω) ^ n =
      F₁.starProjection ∘L (extLoopOp U Ω ^ n) +
        ∑ k ∈ Finset.range (n + 1), F₁ᗮ.starProjection ∘L (extLoopOp U Ω ^ k) := by
  let P₀ := F₁ᗮ.starProjection
  let P₁ := F₁.starProjection
  let L := extLoopOp U Ω
  have hsum_proj : P₁ + P₀ = 1 := by
    ext1 x
    exact F₁.starProjection_add_starProjection_orthogonal x
  have h01 : P₀ ∘L P₁ = 0 := by
    ext1 x
    exact F₁ᗮ.starProjection_apply_eq_zero_iff.mpr
      (F₁.le_orthogonal_orthogonal (F₁.starProjection_apply_mem x))
  have h00 : P₀ ∘L P₀ = P₀ := by
    ext1 x
    exact F₁ᗮ.starProjection_eq_self_iff.mpr (F₁ᗮ.starProjection_apply_mem x)
  induction n with
  | zero =>
    simp only [zero_add, pow_zero, Finset.sum_range_one]
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_one, mul_one, hsum_proj]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    have h1 : P₀ ∘L (P₁ ∘L L ^ n) = 0 := by
      rw [← ContinuousLinearMap.comp_assoc, h01, ContinuousLinearMap.zero_comp]
    have h2 : P₀ ∘L ∑ k ∈ Finset.range (n + 1), P₀ ∘L L ^ k =
        ∑ k ∈ Finset.range (n + 1), P₀ ∘L L ^ k := by
      rw [← ContinuousLinearMap.compL_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.compL_apply, ← ContinuousLinearMap.comp_assoc, h00]
    have h3 : L ∘L (P₁ ∘L L ^ n) = P₁ ∘L L ^ (n + 1) + P₀ ∘L L ^ (n + 1) := by
      rw [← ContinuousLinearMap.comp_assoc, extLoopOp_comp_starProjection U Ω,
        ← ContinuousLinearMap.mul_def, ← pow_succ', ← ContinuousLinearMap.add_comp, hsum_proj,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    have h4 : L ∘L ∑ k ∈ Finset.range (n + 1), P₀ ∘L L ^ k = 0 := by
      rw [← ContinuousLinearMap.compL_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ContinuousLinearMap.compL_apply, ← ContinuousLinearMap.comp_assoc,
        extLoopOp_comp_orthogonal_starProjection U Ω, ContinuousLinearMap.zero_comp]
    rw [h1, h2, h3, h4, zero_add, add_zero, Finset.sum_range_succ _ (n + 1)]
    abel

/-- Proposition 5 limit `(2.48)` (`eq:1.38a`):
`Tendsto (fun n ↦ (F₀ + U Ω F₁) ^ n ∘L (U ∘L H₀.subtypeL)) atTop (nhds (F₀.subtypeL ∘L Ω · U))`. -/
theorem tendsto_unitary_projector_pow (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((F₁ᗮ.starProjection + extLoopOp U Ω) ^ n) ∘L ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL))
      Filter.atTop (nhds (F₁ᗮ.subtypeL ∘L (unitaryReduction U Ω).toContinuousLinearMap)) := by
  have := FiniteDimensional.completeSpace ℂ F
  have hU : ∀ x : H, (U : H →L[ℂ] F) x = U x := fun _ => rfl
  let U₀ : ↥H₁ᗮ →L[ℂ] F := (U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL
  have hform : ∀ n : ℕ,
      ((F₁ᗮ.starProjection + extLoopOp U Ω) ^ n) ∘L U₀ =
        F₁.subtypeL ∘L (((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) +
          ∑ k ∈ Finset.range (n + 1), (F₁ᗮ.starProjection ∘L extLoopOp U Ω ^ k) ∘L U₀ := by
    intro n
    ext1 ψ₀
    rw [ambient_projector_pow_unitary_eq U Ω n]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_apply, add_apply,
      sum_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, hU, U₀]
    rw [← ContinuousLinearMap.comp_apply (block11 U Ω ^ n),
      block11_pow_comp_block10_apply U Ω n ψ₀, ← F₁.starProjection_apply]
  have hform' : (fun n : ℕ => ((F₁ᗮ.starProjection + extLoopOp U Ω) ^ n) ∘L U₀) =
      fun n => F₁.subtypeL ∘L (((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) +
        ∑ k ∈ Finset.range (n + 1), (F₁ᗮ.starProjection ∘L extLoopOp U Ω ^ k) ∘L U₀ :=
    funext hform
  rw [show ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL) = U₀ from rfl, hform']
  have htail_zero : Filter.Tendsto
      (fun n : ℕ => F₁.subtypeL ∘L (((block11 U Ω) ^ n) ∘L block10 U H₁ F₁))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((block11 U Ω) ^ n) ∘L block10 U H₁ F₁) Filter.atTop
        (nhds 0) :=
      (summable_norm_block11_pow_comp_block10 U Ω).of_norm.tendsto_atTop_zero
    simpa only [Function.comp_def, ContinuousLinearMap.compL_apply, map_zero] using
      ((ContinuousLinearMap.compL ℂ ↥H₁ᗮ F₁ F F₁.subtypeL).continuous.tendsto 0).comp h0
  let g : ℕ → (↥H₁ᗮ →L[ℂ] F) := fun k => (F₁ᗮ.starProjection ∘L extLoopOp U Ω ^ k) ∘L U₀
  have hg0 : g 0 = F₁ᗮ.subtypeL ∘L block00 U H₁ F₁ := by
    ext1 ψ₀
    simp only [g, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      block00_apply, F₁ᗮ.starProjection_apply, hU, U₀]
  have hg_succ : ∀ m : ℕ,
      g (m + 1) = F₁ᗮ.subtypeL ∘L (block01 U Ω ∘L ((block11 U Ω) ^ m) ∘L block10 U H₁ F₁) := by
    intro m
    ext1 ψ₀
    simp only [g, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      hU, U₀]
    rw [← ContinuousLinearMap.comp_apply (block11 U Ω ^ m),
      ← ContinuousLinearMap.comp_apply (block01 U Ω),
      block01_comp_block11_pow_comp_block10_apply U Ω m ψ₀, ← F₁ᗮ.starProjection_apply]
  have hkraus_sum : Summable (fun m : ℕ => block01 U Ω ∘L ((block11 U Ω) ^ m) ∘L block10 U H₁ F₁) :=
    (summable_norm_kraus_term U Ω).of_norm
  have hg_succ_hasSum : HasSum (fun m : ℕ => g (m + 1))
      (F₁ᗮ.subtypeL ∘L ∑' m : ℕ, block01 U Ω ∘L ((block11 U Ω) ^ m) ∘L block10 U H₁ F₁) := by
    simpa [Function.comp_def, hg_succ] using
      hkraus_sum.hasSum.map (ContinuousLinearMap.compL ℂ ↥H₁ᗮ ↥F₁ᗮ F F₁ᗮ.subtypeL).toAddMonoidHom
        (ContinuousLinearMap.compL ℂ ↥H₁ᗮ ↥F₁ᗮ F F₁ᗮ.subtypeL).continuous
  have hg_hasSum : HasSum g (F₁ᗮ.subtypeL ∘L (unitaryReduction U Ω).toContinuousLinearMap) := by
    rw [unitaryReduction_toContinuousLinearMap_eq_tsum U Ω, ContinuousLinearMap.comp_add, ← hg0]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa using hg_succ_hasSum
  have hsum_tendsto : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), g k) Filter.atTop
      (nhds (F₁ᗮ.subtypeL ∘L (unitaryReduction U Ω).toContinuousLinearMap)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hg_hasSum.tendsto_sum_nat
  simpa using htail_zero.add hsum_tendsto

/-- Pointwise form of Proposition 5 limit `(2.48)` (`eq:1.38a`):
`Tendsto (fun n ↦ ((F₀ + U Ω F₁) ^ n) (U ψ₀)) atTop (nhds (unitaryReduction U Ω ψ₀ : F))`. -/
theorem tendsto_unitary_projector_pow_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    Filter.Tendsto (fun n : ℕ => ((F₁ᗮ.starProjection + extLoopOp U Ω) ^ n) (U (ψ₀ : H)))
      Filter.atTop (nhds ((unitaryReduction U Ω ψ₀ : ↥F₁ᗮ) : F)) := by
  have hU : ∀ x : H, (U : H →L[ℂ] F) x = U x := fun _ => rfl
  have hev := ((ContinuousLinearMap.apply ℂ F ψ₀).continuous.tendsto
    (F₁ᗮ.subtypeL ∘L (unitaryReduction U Ω).toContinuousLinearMap)).comp
      (tendsto_unitary_projector_pow U Ω)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, hU, LinearMap.coe_toContinuousLinearMap',
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe] using hev

end Theorem3AndProp4

end SeriesConvergence

end Papers.arxiv_2407_19536
