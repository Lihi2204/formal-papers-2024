module

/- Source paper attribution (adapted work):
   Adapted from: Hongsheng Hu, "On exterior powers of reflection representations, II",
   arXiv:2401.08215, https://arxiv.org/abs/2401.08215 (also published in Canadian Journal of
   Mathematics, 2025, DOI: https://doi.org/10.4153/s0008414x25000215).
   Copyright (c) 2025 Hongsheng Hu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Papers.arxiv_2401_08215.Preliminaries
public import TauCeti.RepresentationTheory.ExteriorPower

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior Powers of Reflection Representations

This module formalizes Section 3 (excluding the semisimplicity lemma) of Hongsheng Hu,
"On exterior powers of reflection representations, II" (`arXiv:2401.08215`):

1. **Top exterior power action and reflection determinants**: the action of a representation on
   its top exterior power is multiplication by the determinant
   (`Papers.arxiv_2401_08215.exteriorPower_top_apply`), the determinant of any generalized
   reflection equals its non-unit eigenvalue
   (`Papers.arxiv_2401_08215.IsGeneralizedReflection.det_eq_eigenvalue`), and every order-two
   reflection in a reflection representation has determinant `-1`
   (`Papers.arxiv_2401_08215.IsReflectionRep.det_eq_neg_one_of_sq`).
2. **Exterior-power eigenspaces and equivariant transport**: for a generalized reflection `s`,
   the eigenspaces `Papers.arxiv_2401_08215.extPosEigenspace` (for eigenvalue `1`) and
   `Papers.arxiv_2401_08215.extNegEigenspace` (for `hs.eigenvalue`) on `⋀[F]^d V`, together with
   transport and dimension preservation along intertwining maps and representation equivalences.
3. **Structure of single-reflection eigenspaces**: identification of `extPosEigenspace s d` with
   the image of `⋀[F]^d (reflectionHyperplane s)`, explicit basis and dimension formulas for both
   eigenspaces, direct-sum complementarity
   (`Papers.arxiv_2401_08215.isCompl_extPosEigenspace_extNegEigenspace`), and exhaustion of
   possible eigenvalues (`Papers.arxiv_2401_08215.ext_eigenvalue_eq_one_or_eigenvalue`).
4. **Intersections of negative eigenspaces**: vanishing below the number of linearly independent
   reflection vectors (`Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_bot_of_lt`), explicit
   basis and binomial dimension formulas above
   (`Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_span_basis`,
   `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace`), one-dimensionality and generator at
   the critical degree (`Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_span_ιMulti`), and
   finite-set indexed variants.
5. **Extra reflection vector in the span**: if an additional reflection vector lies in the span of
   linearly independent reflection vectors, its negative eigenspace contains the intersection of
   theirs (`Papers.arxiv_2401_08215.iInf_extNegEigenspace_le_of_mem_span`,
   `Papers.arxiv_2401_08215.iInf_extNegEigenspace_inf_eq_of_mem_span`).
6. **Non-isomorphism of distinct exterior powers**: if a representation has at least one element
   acting as a generalized reflection, then isomorphic exterior powers within range have equal
   degrees (`Papers.arxiv_2401_08215.eq_of_equiv_exteriorPower`).

## Main declarations

- `Papers.arxiv_2401_08215.exteriorPower_top_apply`,
  `Papers.arxiv_2401_08215.IsGeneralizedReflection.eigenvalue_eq_neg_one`,
  `Papers.arxiv_2401_08215.IsGeneralizedReflection.det_eq_eigenvalue`,
  `Papers.arxiv_2401_08215.IsGeneralizedReflection.det_eq_neg_one`,
  `Papers.arxiv_2401_08215.IsReflectionRep.det_eq_neg_one_of_sq`
- `Papers.arxiv_2401_08215.extPosEigenspace`, `Papers.arxiv_2401_08215.extNegEigenspace`
- `Papers.arxiv_2401_08215.map_extPosEigenspace_le`,
  `Papers.arxiv_2401_08215.map_extNegEigenspace_le`,
  `Papers.arxiv_2401_08215.map_iInf_extNegEigenspace_le`,
  `Papers.arxiv_2401_08215.map_extPosEigenspace_eq`,
  `Papers.arxiv_2401_08215.map_extNegEigenspace_eq`,
  `Papers.arxiv_2401_08215.map_iInf_extNegEigenspace_eq`,
  `Papers.arxiv_2401_08215.finrank_extPosEigenspace_eq_of_equiv`,
  `Papers.arxiv_2401_08215.finrank_extNegEigenspace_eq_of_equiv`,
  `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace_eq_of_equiv`
- `Papers.arxiv_2401_08215.extPosEigenspace_eq_range_map_reflectionHyperplane`,
  `Papers.arxiv_2401_08215.finrank_extPosEigenspace`,
  `Papers.arxiv_2401_08215.map_exteriorPower_ιMulti_of_exists_eq`,
  `Papers.arxiv_2401_08215.extNegEigenspace_eq_span_basis`,
  `Papers.arxiv_2401_08215.extNegEigenspaceBasis`,
  `Papers.arxiv_2401_08215.extNegEigenspace_zero`,
  `Papers.arxiv_2401_08215.finrank_extNegEigenspace_succ`,
  `Papers.arxiv_2401_08215.finrank_extNegEigenspace`,
  `Papers.arxiv_2401_08215.isCompl_extPosEigenspace_extNegEigenspace`,
  `Papers.arxiv_2401_08215.ext_eigenvalue_eq_one_or_eigenvalue`,
  `Papers.arxiv_2401_08215.extPosEigenspace_ne_bot`,
  `Papers.arxiv_2401_08215.extNegEigenspace_ne_bot`
- `Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_bot_of_lt`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_span_basis`,
  `Papers.arxiv_2401_08215.iInfExtNegEigenspaceBasis`,
  `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_ne_bot`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_span_ιMulti`,
  `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace_self`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_finset_eq_bot_of_lt`,
  `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace_finset`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_finset_eq_span_ιMulti`
- `Papers.arxiv_2401_08215.iInf_extNegEigenspace_le_of_mem_span`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_inf_eq_of_mem_span`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_finset_le_of_mem_span`,
  `Papers.arxiv_2401_08215.iInf_extNegEigenspace_finset_inf_eq_of_mem_span`
- `Papers.arxiv_2401_08215.eq_of_equiv_exteriorPower`

## Source correspondence

- `ext-powers-II.tex`:
  - Section 1.1, Remark after `\label{thm-main2}` (lines 150–153):
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.eigenvalue_eq_neg_one`,
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.det_eq_eigenvalue`,
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.det_eq_neg_one`,
    `Papers.arxiv_2401_08215.IsReflectionRep.det_eq_neg_one_of_sq`.
  - `\label{sec-ext}` (top exterior power action):
    `Papers.arxiv_2401_08215.exteriorPower_top_apply`.
  - `\label{lem-eigenspace}`:
    `Papers.arxiv_2401_08215.extPosEigenspace_eq_range_map_reflectionHyperplane`,
    `Papers.arxiv_2401_08215.finrank_extPosEigenspace`,
    `Papers.arxiv_2401_08215.extNegEigenspace_eq_span_basis`,
    `Papers.arxiv_2401_08215.extNegEigenspaceBasis`,
    `Papers.arxiv_2401_08215.extNegEigenspace_zero`,
    `Papers.arxiv_2401_08215.finrank_extNegEigenspace_succ`,
    `Papers.arxiv_2401_08215.finrank_extNegEigenspace`,
    `Papers.arxiv_2401_08215.isCompl_extPosEigenspace_extNegEigenspace`,
    `Papers.arxiv_2401_08215.ext_eigenvalue_eq_one_or_eigenvalue`.
  - `\label{lem-intersect-eigenspace}`:
    `Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_bot_of_lt`,
    `Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_span_basis`,
    `Papers.arxiv_2401_08215.iInfExtNegEigenspaceBasis`,
    `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace`,
    `Papers.arxiv_2401_08215.iInf_extNegEigenspace_eq_span_ιMulti`,
    `Papers.arxiv_2401_08215.finrank_iInf_extNegEigenspace_self`.
  - `\label{lem-extra-eigen}`: `Papers.arxiv_2401_08215.iInf_extNegEigenspace_le_of_mem_span`,
    `Papers.arxiv_2401_08215.iInf_extNegEigenspace_inf_eq_of_mem_span`,
    `Papers.arxiv_2401_08215.iInf_extNegEigenspace_ne_bot`.
  - `\label{lem-ext-num}` and `\label{rmk-ext-num}`:
    `Papers.arxiv_2401_08215.eq_of_equiv_exteriorPower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08215

/-! ### Top exterior power action -/

section TopExteriorPower

variable {F W V : Type*} [Field F] [Monoid W] [AddCommGroup V] [Module F V]

/-- On the exterior power of degree `Module.finrank F V`, a representation `ρ` acts by
multiplication by the determinant `LinearMap.det (ρ w)`. -/
theorem exteriorPower_top_apply (ρ : Representation F W V) (w : W) :
    ρ.exteriorPower (Module.finrank F V) w = LinearMap.det (ρ w) • LinearMap.id := by
  rw [Representation.exteriorPower_apply, LinearMap.map_exteriorPower_finrank_eq_det_smul]

end TopExteriorPower

section ReflectionDeterminant

/-- If a generalized reflection `s` satisfies `s ^ 2 = 1`, its non-unit eigenvalue is `-1`. -/
theorem IsGeneralizedReflection.eigenvalue_eq_neg_one
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {s : Module.End F V} (hs : IsGeneralizedReflection s) (hs2 : s ^ 2 = 1) :
    hs.eigenvalue = -1 := by
  obtain ⟨α, hα⟩ := hs.exists_reflectionVector
  have h1 : (s ^ 2) α = α := by rw [hs2, one_apply_eq_self]
  have h2 : (s ^ 2) α = (hs.eigenvalue * hs.eigenvalue) • α := by
    rw [sq, mul_apply_eq_comp, hs.apply_reflectionVector hα, map_smul,
      hs.apply_reflectionVector hα, smul_smul]
  have hsub : (hs.eigenvalue * hs.eigenvalue - 1) • α = 0 := by
    rw [sub_smul, one_smul, ← h2, h1, sub_self]
  have hmul : (hs.eigenvalue - 1) * (hs.eigenvalue + 1) = 0 := by
    rw [sub_mul, mul_add, one_mul, mul_one, ← sub_sub, add_sub_cancel_right]
    exact (smul_eq_zero.mp hsub).resolve_right hα.1
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hs.eigenvalue_ne_one))

/-- On a finite-dimensional space, the determinant of a generalized reflection equals its non-unit
eigenvalue `hs.eigenvalue`. -/
theorem IsGeneralizedReflection.det_eq_eigenvalue
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s : Module.End F V} (hs : IsGeneralizedReflection s) :
    LinearMap.det s = hs.eigenvalue := by
  obtain ⟨α, hα⟩ := hs.exists_reflectionVector
  let L : Submodule F V := Submodule.span F {α}
  let H : Submodule F V := reflectionHyperplane s
  have hcompl : IsCompl L H := (hs.isCompl_reflectionHyperplane_span hα).symm
  let e : (F × ↥H) ≃ₗ[F] V :=
    ((LinearEquiv.toSpanNonzeroSingleton F V α hα.1).prodCongr (LinearEquiv.refl F H)).trans
      (Submodule.prodEquivOfIsCompl L H hcompl)
  let m : Module.End F (F × ↥H) :=
    LinearMap.prodMap (hs.eigenvalue • LinearMap.id) LinearMap.id
  have hs_conj : s = (e : (F × ↥H) →ₗ[F] V) ∘ₗ m ∘ₗ (e.symm : V →ₗ[F] (F × ↥H)) := by
    ext v
    obtain ⟨⟨c, h⟩, rfl⟩ := e.surjective v
    have hh : s (h : V) = h := mem_reflectionHyperplane_iff.mp h.2
    have hs_eval : s (e (c, h)) = e (hs.eigenvalue * c, h) := by
      change s (c • α + (h : V)) = (hs.eigenvalue * c) • α + (h : V)
      rw [map_add, map_smul, hs.apply_reflectionVector hα, hh, smul_smul, mul_comm]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, m, LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, hs_eval]
  conv_lhs => rw [hs_conj]
  rw [LinearMap.det_conj m e, LinearMap.det_prodMap, LinearMap.det_ring,
    LinearMap.det_id, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one, mul_one]

/-- On a finite-dimensional space, if a generalized reflection `s` satisfies `s ^ 2 = 1`, then
`LinearMap.det s = -1`. -/
theorem IsGeneralizedReflection.det_eq_neg_one
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s : Module.End F V} (hs : IsGeneralizedReflection s) (hs2 : s ^ 2 = 1) :
    LinearMap.det s = -1 :=
  hs.det_eq_eigenvalue.trans (hs.eigenvalue_eq_neg_one hs2)

/-- In a finite-dimensional reflection representation `(V, ρ)` of `(W, S)`, if a generator
`s ∈ S` has order dividing `2` (`s ^ 2 = 1`), then `LinearMap.det (ρ s) = -1` (Remark 1.4). -/
theorem IsReflectionRep.det_eq_neg_one_of_sq
    {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {s : W} (hs : s ∈ S) (hs2 : s ^ 2 = 1) :
    LinearMap.det (ρ s) = -1 :=
  (hρ s hs).det_eq_neg_one (by rw [← map_pow, hs2, map_one])

end ReflectionDeterminant

/-! ### Eigenspaces on exterior powers and equivariant transport -/

section Eigenspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The `1`-eigenspace of `exteriorPower.map d s` on `⋀[F]^d V`. -/
@[expose] noncomputable def extPosEigenspace (s : Module.End F V) (d : ℕ) :
    Submodule F (⋀[F]^d V) :=
  Module.End.eigenspace (exteriorPower.map d s) 1

/-- Definitional unfolding of `Papers.arxiv_2401_08215.extPosEigenspace`. -/
lemma extPosEigenspace_def (s : Module.End F V) (d : ℕ) :
    extPosEigenspace s d = Module.End.eigenspace (exteriorPower.map d s) 1 := rfl

@[simp]
lemma mem_extPosEigenspace_iff {s : Module.End F V} {d : ℕ} {x : ⋀[F]^d V} :
    x ∈ extPosEigenspace s d ↔ exteriorPower.map d s x = x := by
  simp [extPosEigenspace]

/-- The eigenspace of `exteriorPower.map d s` on `⋀[F]^d V` for the non-unit reflection
eigenvalue `hs.eigenvalue`. -/
@[expose] noncomputable def extNegEigenspace {s : Module.End F V} (hs : IsGeneralizedReflection s)
    (d : ℕ) : Submodule F (⋀[F]^d V) :=
  Module.End.eigenspace (exteriorPower.map d s) hs.eigenvalue

/-- Definitional unfolding of `Papers.arxiv_2401_08215.extNegEigenspace`. -/
lemma extNegEigenspace_def {s : Module.End F V} (hs : IsGeneralizedReflection s) (d : ℕ) :
    extNegEigenspace hs d = Module.End.eigenspace (exteriorPower.map d s) hs.eigenvalue := rfl

@[simp]
lemma mem_extNegEigenspace_iff {s : Module.End F V} {hs : IsGeneralizedReflection s}
    {d : ℕ} {x : ⋀[F]^d V} :
    x ∈ extNegEigenspace hs d ↔ exteriorPower.map d s x = hs.eigenvalue • x := by
  simp [extNegEigenspace]

/-- In degree `0`, the non-unit eigenspace of a generalized reflection is trivial. -/
theorem extNegEigenspace_zero {s : Module.End F V} (hs : IsGeneralizedReflection s) :
    extNegEigenspace hs 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [mem_extNegEigenspace_iff] at hx
  have hmap : exteriorPower.map 0 s x = x := by
    apply (exteriorPower.zeroEquiv F V).injective
    simpa using LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality s) x
  have hsub : (hs.eigenvalue - 1) • x = 0 := by
    rw [sub_smul, one_smul, ← hx, hmap, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs.eigenvalue_ne_one)

end Eigenspaces

section Transport

variable {F W V₁ V₂ : Type*} [Field F] [Monoid W]
variable [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
variable {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂} {d₁ d₂ : ℕ}

/-- An intertwining map sends `1`-eigenvectors on exterior powers to `1`-eigenvectors. -/
theorem apply_mem_extPosEigenspace
    (φ : (ρ₁.exteriorPower d₁).IntertwiningMap (ρ₂.exteriorPower d₂))
    {w : W} {x : ⋀[F]^d₁ V₁} (hx : x ∈ extPosEigenspace (ρ₁ w) d₁) :
    φ x ∈ extPosEigenspace (ρ₂ w) d₂ := by
  rw [mem_extPosEigenspace_iff] at hx ⊢
  have hcomm := LinearMap.congr_fun (φ.isIntertwining' w) x
  simp only [LinearMap.coe_comp, Function.comp_apply, Representation.exteriorPower_apply,
    Representation.IntertwiningMap.coe_toLinearMap] at hcomm
  rw [← hcomm, hx]

/-- An intertwining map maps `extPosEigenspace (ρ₁ w) d₁` into `extPosEigenspace (ρ₂ w) d₂`. -/
theorem map_extPosEigenspace_le
    (φ : (ρ₁.exteriorPower d₁).IntertwiningMap (ρ₂.exteriorPower d₂)) (w : W) :
    (extPosEigenspace (ρ₁ w) d₁).map φ.toLinearMap ≤ extPosEigenspace (ρ₂ w) d₂ := by
  rintro _ ⟨x, hx, rfl⟩
  exact apply_mem_extPosEigenspace φ hx

/-- An intertwining map sends negative eigenvectors to negative eigenvectors when the reflection
eigenvalues coincide. -/
theorem apply_mem_extNegEigenspace
    (φ : (ρ₁.exteriorPower d₁).IntertwiningMap (ρ₂.exteriorPower d₂))
    {w : W} {hs₁ : IsGeneralizedReflection (ρ₁ w)} {hs₂ : IsGeneralizedReflection (ρ₂ w)}
    (hlam : hs₁.eigenvalue = hs₂.eigenvalue)
    {x : ⋀[F]^d₁ V₁} (hx : x ∈ extNegEigenspace hs₁ d₁) :
    φ x ∈ extNegEigenspace hs₂ d₂ := by
  rw [mem_extNegEigenspace_iff] at hx ⊢
  have hcomm := LinearMap.congr_fun (φ.isIntertwining' w) x
  simp only [LinearMap.coe_comp, Function.comp_apply, Representation.exteriorPower_apply,
    Representation.IntertwiningMap.coe_toLinearMap] at hcomm
  rw [← hcomm, hx, map_smul, hlam]

/-- An intertwining map maps `extNegEigenspace hs₁ d₁` into `extNegEigenspace hs₂ d₂` when the
reflection eigenvalues coincide. -/
theorem map_extNegEigenspace_le
    (φ : (ρ₁.exteriorPower d₁).IntertwiningMap (ρ₂.exteriorPower d₂))
    {w : W} (hs₁ : IsGeneralizedReflection (ρ₁ w)) (hs₂ : IsGeneralizedReflection (ρ₂ w))
    (hlam : hs₁.eigenvalue = hs₂.eigenvalue) :
    (extNegEigenspace hs₁ d₁).map φ.toLinearMap ≤ extNegEigenspace hs₂ d₂ := by
  rintro _ ⟨x, hx, rfl⟩
  exact apply_mem_extNegEigenspace φ hlam hx

/-- An intertwining map sends an intersection of negative eigenspaces into the corresponding
intersection when the reflection eigenvalues match at every index. -/
theorem map_iInf_extNegEigenspace_le
    (φ : (ρ₁.exteriorPower d₁).IntertwiningMap (ρ₂.exteriorPower d₂))
    {ι : Type*} {w : ι → W}
    (hs₁ : ∀ i : ι, IsGeneralizedReflection (ρ₁ (w i)))
    (hs₂ : ∀ i : ι, IsGeneralizedReflection (ρ₂ (w i)))
    (hlam : ∀ i : ι, (hs₁ i).eigenvalue = (hs₂ i).eigenvalue) :
    (⨅ i : ι, extNegEigenspace (hs₁ i) d₁).map φ.toLinearMap ≤
      ⨅ i : ι, extNegEigenspace (hs₂ i) d₂ :=
  le_iInf fun i ↦ le_trans (Submodule.map_mono (iInf_le _ i))
    (map_extNegEigenspace_le φ (hs₁ i) (hs₂ i) (hlam i))

/-- An equivalence of exterior-power representations maps `extPosEigenspace (ρ₁ w) d₁` onto
`extPosEigenspace (ρ₂ w) d₂`. -/
theorem map_extPosEigenspace_eq
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂)) (w : W) :
    (extPosEigenspace (ρ₁ w) d₁).map φ.toLinearMap = extPosEigenspace (ρ₂ w) d₂ := by
  apply le_antisymm (map_extPosEigenspace_le φ.toIntertwiningMap w)
  intro y hy
  exact ⟨φ.symm y, apply_mem_extPosEigenspace φ.symm.toIntertwiningMap hy, φ.apply_symm_apply y⟩

/-- An equivalence of exterior-power representations maps `extNegEigenspace hs₁ d₁` onto
`extNegEigenspace hs₂ d₂` when the reflection eigenvalues coincide. -/
theorem map_extNegEigenspace_eq
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {w : W} (hs₁ : IsGeneralizedReflection (ρ₁ w)) (hs₂ : IsGeneralizedReflection (ρ₂ w))
    (hlam : hs₁.eigenvalue = hs₂.eigenvalue) :
    (extNegEigenspace hs₁ d₁).map φ.toLinearMap = extNegEigenspace hs₂ d₂ := by
  apply le_antisymm (map_extNegEigenspace_le φ.toIntertwiningMap hs₁ hs₂ hlam)
  intro y hy
  exact ⟨φ.symm y, apply_mem_extNegEigenspace φ.symm.toIntertwiningMap hlam.symm hy,
    φ.apply_symm_apply y⟩

/-- An equivalence of exterior-power representations maps intersections of negative eigenspaces
onto the corresponding intersections when reflection eigenvalues match at every index. -/
theorem map_iInf_extNegEigenspace_eq
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {ι : Type*} {w : ι → W}
    (hs₁ : ∀ i : ι, IsGeneralizedReflection (ρ₁ (w i)))
    (hs₂ : ∀ i : ι, IsGeneralizedReflection (ρ₂ (w i)))
    (hlam : ∀ i : ι, (hs₁ i).eigenvalue = (hs₂ i).eigenvalue) :
    (⨅ i : ι, extNegEigenspace (hs₁ i) d₁).map φ.toLinearMap =
      ⨅ i : ι, extNegEigenspace (hs₂ i) d₂ := by
  apply le_antisymm (map_iInf_extNegEigenspace_le φ.toIntertwiningMap hs₁ hs₂ hlam)
  intro y hy
  refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
  change φ.symm y ∈ ⨅ i : ι, extNegEigenspace (hs₁ i) d₁
  rw [Submodule.mem_iInf] at hy ⊢
  exact fun i ↦ apply_mem_extNegEigenspace φ.symm.toIntertwiningMap (hlam i).symm (hy i)

/-- Equivalent exterior-power representations have equal `finrank` on their `1`-eigenspaces. -/
theorem finrank_extPosEigenspace_eq_of_equiv
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂)) (w : W) :
    Module.finrank F (extPosEigenspace (ρ₁ w) d₁) =
      Module.finrank F (extPosEigenspace (ρ₂ w) d₂) := by
  rw [← map_extPosEigenspace_eq φ w]
  exact (LinearEquiv.finrank_map_eq φ.toLinearEquiv (extPosEigenspace (ρ₁ w) d₁)).symm

/-- Equivalent exterior-power representations have equal `finrank` on negative eigenspaces with
matching reflection eigenvalues. -/
theorem finrank_extNegEigenspace_eq_of_equiv
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {w : W} (hs₁ : IsGeneralizedReflection (ρ₁ w)) (hs₂ : IsGeneralizedReflection (ρ₂ w))
    (hlam : hs₁.eigenvalue = hs₂.eigenvalue) :
    Module.finrank F (extNegEigenspace hs₁ d₁) = Module.finrank F (extNegEigenspace hs₂ d₂) := by
  rw [← map_extNegEigenspace_eq φ hs₁ hs₂ hlam]
  exact (LinearEquiv.finrank_map_eq φ.toLinearEquiv (extNegEigenspace hs₁ d₁)).symm

/-- Equivalent exterior-power representations have equal `finrank` on intersections of negative
eigenspaces with matching reflection eigenvalues. -/
theorem finrank_iInf_extNegEigenspace_eq_of_equiv
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {ι : Type*} {w : ι → W}
    (hs₁ : ∀ i : ι, IsGeneralizedReflection (ρ₁ (w i)))
    (hs₂ : ∀ i : ι, IsGeneralizedReflection (ρ₂ (w i)))
    (hlam : ∀ i : ι, (hs₁ i).eigenvalue = (hs₂ i).eigenvalue) :
    Module.finrank F ↥(⨅ i : ι, extNegEigenspace (hs₁ i) d₁) =
      Module.finrank F ↥(⨅ i : ι, extNegEigenspace (hs₂ i) d₂) := by
  rw [← map_iInf_extNegEigenspace_eq φ hs₁ hs₂ hlam]
  exact (LinearEquiv.finrank_map_eq φ.toLinearEquiv _).symm

/-- An intertwining map sends a `Finset`-indexed intersection of negative eigenspaces into the
corresponding intersection when reflection eigenvalues match on `J`. -/
theorem map_iInf_extNegEigenspace_finset_le
    (φ : (ρ₁.exteriorPower d₁).IntertwiningMap (ρ₂.exteriorPower d₂))
    {ι : Type*} {J : Finset ι} {w : ι → W}
    (hs₁ : ∀ i : ι, IsGeneralizedReflection (ρ₁ (w i)))
    (hs₂ : ∀ i : ι, IsGeneralizedReflection (ρ₂ (w i)))
    (hlam : ∀ i ∈ J, (hs₁ i).eigenvalue = (hs₂ i).eigenvalue) :
    (⨅ i ∈ J, extNegEigenspace (hs₁ i) d₁).map φ.toLinearMap ≤
      ⨅ i ∈ J, extNegEigenspace (hs₂ i) d₂ :=
  le_iInf₂ fun i hi ↦ le_trans (Submodule.map_mono (iInf₂_le i hi))
    (map_extNegEigenspace_le φ (hs₁ i) (hs₂ i) (hlam i hi))

/-- An equivalence of exterior-power representations maps a `Finset`-indexed intersection of
negative eigenspaces onto the corresponding intersection when reflection eigenvalues match on
`J`. -/
theorem map_iInf_extNegEigenspace_finset_eq
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {ι : Type*} {J : Finset ι} {w : ι → W}
    (hs₁ : ∀ i : ι, IsGeneralizedReflection (ρ₁ (w i)))
    (hs₂ : ∀ i : ι, IsGeneralizedReflection (ρ₂ (w i)))
    (hlam : ∀ i ∈ J, (hs₁ i).eigenvalue = (hs₂ i).eigenvalue) :
    (⨅ i ∈ J, extNegEigenspace (hs₁ i) d₁).map φ.toLinearMap =
      ⨅ i ∈ J, extNegEigenspace (hs₂ i) d₂ := by
  apply le_antisymm (map_iInf_extNegEigenspace_finset_le φ.toIntertwiningMap hs₁ hs₂ hlam)
  intro y hy
  refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
  change φ.symm y ∈ ⨅ i ∈ J, extNegEigenspace (hs₁ i) d₁
  rw [Submodule.mem_iInf] at hy ⊢
  intro i
  have hyi := hy i
  rw [Submodule.mem_iInf] at hyi ⊢
  intro hi
  exact apply_mem_extNegEigenspace φ.symm.toIntertwiningMap (hlam i hi).symm (hyi hi)

/-- Equivalent exterior-power representations have equal `finrank` on `Finset`-indexed
intersections of negative eigenspaces when reflection eigenvalues match on `J`. -/
theorem finrank_iInf_extNegEigenspace_finset_eq_of_equiv
    (φ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {ι : Type*} {J : Finset ι} {w : ι → W}
    (hs₁ : ∀ i : ι, IsGeneralizedReflection (ρ₁ (w i)))
    (hs₂ : ∀ i : ι, IsGeneralizedReflection (ρ₂ (w i)))
    (hlam : ∀ i ∈ J, (hs₁ i).eigenvalue = (hs₂ i).eigenvalue) :
    Module.finrank F ↥(⨅ i ∈ J, extNegEigenspace (hs₁ i) d₁) =
      Module.finrank F ↥(⨅ i ∈ J, extNegEigenspace (hs₂ i) d₂) := by
  rw [← map_iInf_extNegEigenspace_finset_eq φ hs₁ hs₂ hlam]
  exact (LinearEquiv.finrank_map_eq φ.toLinearEquiv _).symm

end Transport

/-! ### Private linear-algebra and combinatorics helpers -/

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma mem_span_basis_subtype_iff {κ M : Type*} [Finite κ] [AddCommGroup M] [Module F M]
    (B : Module.Basis κ F M) (P : κ → Prop) (x : M) :
    x ∈ Submodule.span F (Set.range fun t : {k : κ // P k} ↦ B t.1) ↔
      ∀ k : κ, B.repr x k ≠ 0 → P k := by
  have : Fintype κ := Fintype.ofFinite κ
  constructor
  · intro hx k hxk
    by_contra hnp
    have hle : Submodule.span F (Set.range fun t : {k : κ // P k} ↦ B t.1) ≤
        LinearMap.ker (B.coord k) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun h ↦ hnp (h ▸ t.2))
    exact hxk (by simpa [Module.Basis.coord_apply] using hle hx)
  · intro h
    rw [← B.sum_repr x]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : B.repr x k = 0
    · simp [hk]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, h k hk⟩, rfl⟩)

private lemma mem_eigenspace_iff_of_diagonal {κ M : Type*} [Finite κ] [AddCommGroup M]
    [Module F M] (B : Module.Basis κ F M) (T : Module.End F M) (eig : κ → F)
    (hT : ∀ k : κ, T (B k) = eig k • B k) (μ : F) (x : M) :
    T x = μ • x ↔ ∀ k : κ, B.repr x k ≠ 0 → eig k = μ := by
  have : Fintype κ := Fintype.ofFinite κ
  classical
  have hrepr : ∀ k : κ, B.repr (T x) k = B.repr x k * eig k := fun k ↦ by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum, map_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single k]
    · simp [hT k, smul_smul]
    · intro i _ hik
      simp [hT i, smul_smul, hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← B.repr.injective.eq_iff, Finsupp.ext_iff]
  constructor
  · intro h k hxk
    have hk := h k
    rw [hrepr k, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm μ] at hk
    exact mul_left_cancel₀ hxk hk
  · intro h k
    rw [hrepr k, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm μ]
    by_cases hxk : B.repr x k = 0
    · simp [hxk]
    · rw [h k hxk]

private lemma ofFinEmbEquiv_symm_map_orderEmb {I J : Type*} [LinearOrder I] [LinearOrder J]
    {d : ℕ} (e : I ↪o J) (u : Set.powersetCard I d) :
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.map d e.toEmbedding u) =
      (Set.powersetCard.ofFinEmbEquiv.symm u).trans e := by
  apply Set.powersetCard.ofFinEmbEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  ext j
  simp only [Set.powersetCard.val_map, Set.powersetCard.ofFinEmbEquiv_apply,
    Set.powersetCard.val_ofFinEmb, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, RelEmbedding.trans_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem u i).mpr hi
    exact ⟨k, by rw [hk]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, Finset.orderEmbOfFin_mem u.val u.prop k, rfl⟩

private lemma range_map_subtype_eq_of_span {I : Type*} [LinearOrder I] {v : I → V}
    {H : Submodule F V} (hv : Submodule.span F (Set.range v) = H) (d : ℕ) :
    LinearMap.range (exteriorPower.map d H.subtype) =
      Submodule.span F (Set.range (exteriorPower.ιMulti_family F d v)) := by
  subst hv
  exact exteriorPower.ιMulti_family_span F v

private def powersetCardSupersetEquiv {ι : Type*} [DecidableEq ι] (S : Finset ι) {d : ℕ}
    (hS : S.card ≤ d) :
    Set.powersetCard {x : ι // x ∉ S} (d - S.card) ≃
      {t : Set.powersetCard ι d // S ⊆ t.val} where
  toFun u :=
    have hdisj : Disjoint S (u.val.map (Function.Embedding.subtype _)) := by
      refine Finset.disjoint_left.mpr fun x hxS hxu ↦ ?_
      rcases Finset.mem_map.mp hxu with ⟨⟨y, hy⟩, -, rfl⟩
      exact hy hxS
    ⟨⟨S ∪ u.val.map (Function.Embedding.subtype _), by
      rw [Set.powersetCard.mem_iff, Finset.card_union_of_disjoint hdisj, Finset.card_map,
        u.prop]
      omega⟩, Finset.subset_union_left⟩
  invFun t :=
    ⟨t.1.val.subtype (· ∉ S), by
      rw [Set.powersetCard.mem_iff, Finset.card_subtype]
      have hfilt : t.1.val.filter (· ∉ S) = t.1.val \ S := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
      rw [hfilt]
      have hsdiff := Finset.card_sdiff_add_card_eq_card t.2
      have htcard : t.1.val.card = d := t.1.prop
      omega⟩
  left_inv u := by apply Subtype.ext; ext ⟨x, hx⟩; simp [hx]
  right_inv t := by
    apply Subtype.ext; apply Subtype.ext; ext x
    by_cases hx : x ∈ S
    · simp [hx, t.2 hx]
    · simp [hx]

private lemma card_powersetCard_superset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {d : ℕ} (hS : S.card ≤ d) :
    Fintype.card {t : Set.powersetCard ι d // S ⊆ t.val} =
      (Fintype.card ι - S.card).choose (d - S.card) := by
  rw [← Fintype.card_congr (powersetCardSupersetEquiv S hS), ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_coe]

/-- Construct a basis of `V` diagonalizing a generalized reflection `s` whose tail spans
`reflectionHyperplane s`, together with its diagonal action on `⋀[F]^d V`. -/
private lemma exists_diag_ext_basis [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) :
    ∃ b : Module.Basis (Fin (1 + Module.finrank F (reflectionHyperplane s))) F V,
      Submodule.span F (Set.range (b ∘ Fin.natAdd 1)) = reflectionHyperplane s ∧
      ∀ t : Set.powersetCard (Fin (1 + Module.finrank F (reflectionHyperplane s))) d,
        exteriorPower.map d s (b.exteriorPower d t) =
          (if (0 : Fin (1 + Module.finrank F (reflectionHyperplane s))) ∈ t.val then
            hs.eigenvalue else 1) • b.exteriorPower d t := by
  obtain ⟨α, hα⟩ := hs.exists_reflectionVector
  let L : Submodule F V := Submodule.span F {α}
  let H : Submodule F V := reflectionHyperplane s
  let m := Module.finrank F H
  have hcompl : IsCompl L H := (hs.isCompl_reflectionHyperplane_span hα).symm
  let bL : Module.Basis (Fin 1) F L :=
    (Module.Basis.singleton (Fin 1) F).map (LinearEquiv.toSpanNonzeroSingleton F V α hα.1)
  let bH : Module.Basis (Fin m) F H := Module.finBasis F H
  let eProd : (↥L × ↥H) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl L H hcompl
  let b : Module.Basis (Fin (1 + m)) F V :=
    ((bL.prod bH).map eProd).reindex finSumFinEquiv
  have hb0 : b 0 = α := by
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + m)) = Sum.inl 0 := by
      apply finSumFinEquiv.injective; apply Fin.ext; simp
    simp [b, h0, eProd, bL, LinearEquiv.toSpanNonzeroSingleton]
  have hbH : ∀ k : Fin m, b (Fin.natAdd 1 k) = (bH k : V) := fun k ↦ by
    have hk : finSumFinEquiv.symm (Fin.natAdd 1 k) = Sum.inr k := by
      apply finSumFinEquiv.injective; simp
    simp [b, hk, eProd]
  have hspanH : Submodule.span F (Set.range (b ∘ Fin.natAdd 1)) = H := by
    have hrange : Set.range (b ∘ Fin.natAdd 1) = (H.subtype) '' Set.range bH := by
      ext v
      simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Submodule.coe_subtype]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨bH k, ⟨k, rfl⟩, hk ▸ (hbH k).symm⟩,
        fun ⟨_, ⟨k, rfl⟩, hv⟩ ↦ ⟨k, hv ▸ hbH k⟩⟩
    rw [hrange, ← Submodule.map_span, bH.span_eq, Submodule.map_top, Submodule.range_subtype]
  let a : Fin (1 + m) → F := fun i ↦ if i = 0 then hs.eigenvalue else 1
  have hdiag : ∀ i : Fin (1 + m), s (b i) = a i • b i := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp [a, hb0, hs.apply_reflectionVector hα]
    · have hi' : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hk : ∃ k : Fin m, Fin.natAdd 1 k = i :=
        ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨k, rfl⟩ := hk
      have hfix : s (b (Fin.natAdd 1 k)) = b (Fin.natAdd 1 k) :=
        mem_reflectionHyperplane_iff.mp (by rw [hbH k]; exact (bH k).2)
      simp [a, hi, hfix]
  refine ⟨b, hspanH, fun t ↦ ?_⟩
  rw [b.map_exteriorPower_of_apply s a hdiag d t]
  congr 1
  by_cases h0 : (0 : Fin (1 + m)) ∈ t.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), ← Finset.mul_prod_erase t.val a h0]
    have hrest : ∏ i ∈ t.val.erase 0, a i = 1 :=
      Finset.prod_eq_one fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1
    simp [a, hrest]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    exact Finset.prod_eq_one fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) h0

/-- Extend a linearly independent `Fin m`-indexed family in a finite-dimensional space `V` to a
`Fin (Module.finrank F V)`-indexed basis of `V`. -/
private lemma exists_basis_extend_linearIndependent [FiniteDimensional F V] {m : ℕ} {α : Fin m → V}
    (hind : LinearIndependent F α) :
    ∃ (hm : m ≤ Module.finrank F V) (b : Module.Basis (Fin (Module.finrank F V)) F V),
      ∀ i : Fin m, b (Fin.castLE hm i) = α i := by
  let S : Submodule F V := Submodule.span F (Set.range α)
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
  let bS : Module.Basis (Fin m) F S := Module.Basis.span hind
  let bT : Module.Basis (Fin (Module.finrank F T)) F T := Module.finBasis F T
  have hS_dim : Module.finrank F S = m := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hsum : m + Module.finrank F T = Module.finrank F V := by
    rw [← hS_dim]
    exact Submodule.finrank_add_eq_of_isCompl hcompl
  have hm : m ≤ Module.finrank F V := by omega
  let eProd : (↥S × ↥T) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl S T hcompl
  let eIdx : Fin m ⊕ Fin (Module.finrank F T) ≃ Fin (Module.finrank F V) :=
    finSumFinEquiv.trans (finCongr hsum)
  let b : Module.Basis (Fin (Module.finrank F V)) F V :=
    ((bS.prod bT).map eProd).reindex eIdx
  refine ⟨hm, b, fun i ↦ ?_⟩
  have hi : eIdx.symm (Fin.castLE hm i) = Sum.inl i := by
    apply eIdx.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [eIdx]
  have hval : b (Fin.castLE hm i) = (bS i : V) := by simp [b, hi, eProd]
  rw [hval, Module.Basis.span_apply]

end Helpers

/-! ### Eigenspaces of a single generalized reflection -/

section SingleReflection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If one of the factors of a pure exterior product is a reflection vector `α` of a generalized
reflection `s`, then `exteriorPower.map d s` scales the product by `hs.eigenvalue`. -/
theorem map_exteriorPower_ιMulti_of_exists_eq {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    {d : ℕ} (v : Fin d → V) (hv : ∃ j : Fin d, v j = α) :
    exteriorPower.map d s (exteriorPower.ιMulti F d v) =
      hs.eigenvalue • exteriorPower.ιMulti F d v := by
  obtain ⟨j, hj⟩ := hv
  rw [exteriorPower.map_apply_ιMulti]
  have hupd : s ∘ v = Function.update (s ∘ v) j (hs.eigenvalue • α) := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [hj, hs.apply_reflectionVector hα]
    · simp [hi]
  rw [hupd, AlternatingMap.map_update_smul]
  congr 1
  let P : Submodule F V := Submodule.span F {α}
  have hP_fin : FiniteDimensional F P := FiniteDimensional.span_of_finite F (Set.finite_singleton α)
  have hP_rank : Module.finrank F P ≤ ({j} : Finset (Fin d)).card := by
    rw [Finset.card_singleton, finrank_span_singleton hα.1]
  refine Submodule.ιMulti_eq_of_sub_mem P {j} hP_rank ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_singleton.mp hi, Function.update_self]
    exact Submodule.subset_span (Set.mem_singleton α)
  · intro i hi
    rw [Finset.mem_singleton.mp hi, Function.update_self, hj]
  · intro i hi
    have hij : i ≠ j := Finset.mem_singleton.not.mp hi
    rw [Function.update_of_ne hij, Function.comp_apply, hs.apply_eq_add_dual_smul hα (v i),
      add_sub_cancel_left]
    exact Submodule.smul_mem P _ (Submodule.subset_span (Set.mem_singleton α))

/-- The `1`-eigenspace of a generalized reflection `s` on `⋀[F]^d V` coincides with the image of
`⋀[F]^d (reflectionHyperplane s)`. -/
theorem extPosEigenspace_eq_range_map_reflectionHyperplane [FiniteDimensional F V]
    {s : Module.End F V} (hs : IsGeneralizedReflection s) (d : ℕ) :
    extPosEigenspace s d =
      LinearMap.range (exteriorPower.map d (reflectionHyperplane s).subtype) := by
  obtain ⟨b, hspanH, hBdiag⟩ := exists_diag_ext_basis hs d
  let m := Module.finrank F (reflectionHyperplane s)
  let B := b.exteriorPower d
  let eig : Set.powersetCard (Fin (1 + m)) d → F :=
    fun t ↦ if (0 : Fin (1 + m)) ∈ t.val then hs.eigenvalue else 1
  have hpos_span : extPosEigenspace s d =
      Submodule.span F
        (Set.range fun t : {t : Set.powersetCard (Fin (1 + m)) d // (0 : Fin (1 + m)) ∉ t.val} ↦
          B t.1) := by
    ext x
    rw [mem_extPosEigenspace_iff]
    conv_lhs => rhs; rw [← one_smul F x]
    rw [mem_eigenspace_iff_of_diagonal B (exteriorPower.map d s) eig hBdiag 1 x,
      mem_span_basis_subtype_iff B (fun t ↦ (0 : Fin (1 + m)) ∉ t.val) x]
    constructor <;> intro h t ht
    · intro h0
      have heq := h t ht
      simp only [eig, h0, ↓reduceIte] at heq
      exact hs.eigenvalue_ne_one heq
    · simp only [eig, h t ht, ↓reduceIte]
  have hrange : LinearMap.range (exteriorPower.map d (reflectionHyperplane s).subtype) =
      Submodule.span F (Set.range (exteriorPower.ιMulti_family F d (b ∘ Fin.natAdd 1))) :=
    range_map_subtype_eq_of_span hspanH d
  have hmap_eq : ∀ u : Set.powersetCard (Fin m) d,
      B (Set.powersetCard.map d (Fin.natAddOrderEmb 1).toEmbedding u) =
        exteriorPower.ιMulti_family F d (b ∘ Fin.natAdd 1) u := fun u ↦ by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
      ofFinEmbEquiv_symm_map_orderEmb]
    rfl
  rw [hpos_span, hrange]
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨⟨t, ht0⟩, rfl⟩
    let uFin : Finset (Fin m) := t.val.preimage (Fin.natAdd 1)
      (fun a _ b _ h ↦ (Fin.natAddOrderEmb 1).injective h)
    have hmap : uFin.map (Fin.natAddOrderEmb 1).toEmbedding = t.val := by
      ext i
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.natAddOrderEmb_apply]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact Finset.mem_preimage.mp hk
      · intro hi
        have hi0 : i ≠ 0 := fun h ↦ ht0 (h ▸ hi)
        have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
        let k : Fin m := ⟨i.1 - 1, by omega⟩
        have hki : Fin.natAdd 1 k = i := Fin.ext (by simp [k]; omega)
        exact ⟨k, Finset.mem_preimage.mpr (hki.symm ▸ hi), hki⟩
    have hucard : uFin.card = d := by
      have h1 := congrArg Finset.card hmap
      rw [Finset.card_map, t.prop] at h1
      exact h1
    let u : Set.powersetCard (Fin m) d := ⟨uFin, Set.powersetCard.mem_iff.mpr hucard⟩
    have hut : Set.powersetCard.map d (Fin.natAddOrderEmb 1).toEmbedding u = t :=
      Subtype.ext hmap
    exact ⟨u, by rw [← hmap_eq u, hut]⟩
  · rintro ⟨u, rfl⟩
    let t := Set.powersetCard.map d (Fin.natAddOrderEmb 1).toEmbedding u
    have ht0 : (0 : Fin (1 + m)) ∉ t.val := by
      simp only [t, Set.powersetCard.val_map, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        Fin.natAddOrderEmb_apply, not_exists, not_and]
      intro k _ h
      have hval := congrArg Fin.val h
      simp at hval
    exact ⟨⟨t, ht0⟩, hmap_eq u⟩

/-- The `1`-eigenspace of a generalized reflection on `⋀[F]^d V` has dimension
`(Module.finrank F V - 1).choose d`. -/
theorem finrank_extPosEigenspace [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) :
    Module.finrank F (extPosEigenspace s d) = (Module.finrank F V - 1).choose d := by
  rw [extPosEigenspace_eq_range_map_reflectionHyperplane hs d,
    TauCeti.exteriorPower.finrank_range_map (Submodule.subtype_injective _) d]
  have hdim : Module.finrank F (reflectionHyperplane s) = Module.finrank F V - 1 := by
    have := hs.finrank_reflectionHyperplane; omega
  rw [hdim]

/-- As subspaces of `⋀[F]^d V`, the `1`-eigenspace and the `hs.eigenvalue`-eigenspace of a
generalized reflection `s` are complementary. -/
theorem isCompl_extPosEigenspace_extNegEigenspace [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) :
    IsCompl (extPosEigenspace s d) (extNegEigenspace hs d) := by
  obtain ⟨b, -, hBdiag⟩ := exists_diag_ext_basis hs d
  let m := Module.finrank F (reflectionHyperplane s)
  let B := b.exteriorPower d
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxpos hxneg
    rw [mem_extPosEigenspace_iff] at hxpos
    rw [mem_extNegEigenspace_iff] at hxneg
    have hsub : (hs.eigenvalue - 1) • x = 0 := by
      rw [sub_smul, one_smul, ← hxneg, hxpos, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs.eigenvalue_ne_one)
  · rw [codisjoint_iff_le_sup, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    by_cases h0 : (0 : Fin (1 + m)) ∈ t.val
    · refine Submodule.mem_sup_right ?_
      rw [mem_extNegEigenspace_iff]
      simpa only [h0, ↓reduceIte] using hBdiag t
    · refine Submodule.mem_sup_left ?_
      rw [mem_extPosEigenspace_iff]
      simpa only [h0, ↓reduceIte, one_smul] using hBdiag t

/-- The only possible eigenvalues of `exteriorPower.map d s` for a generalized reflection `s` are
`1` and `hs.eigenvalue`. -/
theorem ext_eigenvalue_eq_one_or_eigenvalue [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) {μ : F}
    (hμ : Module.End.eigenspace (exteriorPower.map d s) μ ≠ ⊥) :
    μ = 1 ∨ μ = hs.eigenvalue := by
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hx_mem
  have hcompl := isCompl_extPosEigenspace_extNegEigenspace hs d
  have hx_sup : x ∈ extPosEigenspace s d ⊔ extNegEigenspace hs d := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hact : exteriorPower.map d s (x₁ + x₂) = x₁ + hs.eigenvalue • x₂ := by
    rw [map_add, mem_extPosEigenspace_iff.mp hx₁, mem_extNegEigenspace_iff.mp hx₂]
  have hdiff : (μ - 1) • x₁ = (hs.eigenvalue - μ) • x₂ := by
    have hEq : μ • x₁ + μ • x₂ = x₁ + hs.eigenvalue • x₂ := by
      rw [← smul_add, ← hx_mem, hact]
    rw [sub_smul, one_smul, sub_smul]
    calc
      μ • x₁ - x₁ = μ • x₁ + μ • x₂ - x₁ - μ • x₂ := by abel
      _ = x₁ + hs.eigenvalue • x₂ - x₁ - μ • x₂ := by rw [hEq]
      _ = hs.eigenvalue • x₂ - μ • x₂ := by abel
  have hzero : (μ - 1) • x₁ = 0 := by
    have hmem : (μ - 1) • x₁ ∈ extPosEigenspace s d ⊓ extNegEigenspace hs d := by
      refine ⟨Submodule.smul_mem _ _ hx₁, ?_⟩
      rw [hdiff]
      exact Submodule.smul_mem _ _ hx₂
    rw [hcompl.inf_eq_bot] at hmem
    exact hmem
  have hzero₂ : (hs.eigenvalue - μ) • x₂ = 0 := by rw [← hdiff, hzero]
  by_cases hx₁_ne : x₁ ≠ 0
  · left
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hx₁_ne)
  · push Not at hx₁_ne
    have hx₂_ne : x₂ ≠ 0 := fun h ↦ hx_ne (by simp [hx₁_ne, h])
    right
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hzero₂).resolve_right hx₂_ne)).symm

/-- In degree `d + 1`, the non-unit eigenspace of a generalized reflection on `⋀[F]^(d + 1) V` has
dimension `(Module.finrank F V - 1).choose d`. -/
theorem finrank_extNegEigenspace_succ [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) (d : ℕ) :
    Module.finrank F (extNegEigenspace hs (d + 1)) = (Module.finrank F V - 1).choose d := by
  have hsum := Submodule.finrank_add_eq_of_isCompl
    (isCompl_extPosEigenspace_extNegEigenspace hs (d + 1))
  rw [finrank_extPosEigenspace hs (d + 1), exteriorPower.finrank_eq] at hsum
  have hn_pos : 1 ≤ Module.finrank F V := by
    have := hs.finrank_reflectionHyperplane; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn_pos
  rw [hm] at hsum ⊢
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.succ_eq_add_one] at hsum ⊢
  omega

/-- For `1 ≤ d`, the non-unit eigenspace of a generalized reflection on `⋀[F]^d V` has dimension
`(Module.finrank F V - 1).choose (d - 1)`. -/
theorem finrank_extNegEigenspace [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank F (extNegEigenspace hs d) = (Module.finrank F V - 1).choose (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa using finrank_extNegEigenspace_succ hs k

/-- The `1`-eigenspace of a generalized reflection on `⋀[F]^d V` is nonzero whenever
`d ≤ Module.finrank F V - 1`. -/
theorem extPosEigenspace_ne_bot [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {d : ℕ} (hd : d ≤ Module.finrank F V - 1) :
    extPosEigenspace s d ≠ ⊥ := by
  intro hbot
  have h0 : Module.finrank F (extPosEigenspace s d) = 0 := by rw [hbot, finrank_bot]
  rw [finrank_extPosEigenspace hs d] at h0
  exact Nat.ne_of_gt (Nat.choose_pos hd) h0

/-- The non-unit eigenspace of a generalized reflection on `⋀[F]^d V` is nonzero whenever
`1 ≤ d` and `d ≤ Module.finrank F V`. -/
theorem extNegEigenspace_ne_bot [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V) :
    extNegEigenspace hs d ≠ ⊥ := by
  intro hbot
  have h0 : Module.finrank F (extNegEigenspace hs d) = 0 := by rw [hbot, finrank_bot]
  rw [finrank_extNegEigenspace hs hd_lo] at h0
  exact Nat.ne_of_gt (Nat.choose_pos (by omega)) h0

/-- For any basis `b : Module.Basis (Fin n) F V` containing a reflection vector `α = b p` of `s`,
the non-unit eigenspace `extNegEigenspace hs d` is spanned by the exterior-power basis vectors
`b.exteriorPower d t` with `p ∈ t.val`. -/
theorem extNegEigenspace_eq_span_basis {n d : ℕ} {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    (b : Module.Basis (Fin n) F V) (p : Fin n) (hbp : b p = α) :
    extNegEigenspace hs d =
      Submodule.span F
        (Set.range fun t : {t : Set.powersetCard (Fin n) d // p ∈ t.val} ↦
          b.exteriorPower d t.1) := by
  have : FiniteDimensional F V := Module.Finite.of_basis b
  let S : Submodule F (⋀[F]^d V) :=
    Submodule.span F
      (Set.range fun t : {t : Set.powersetCard (Fin n) d // p ∈ t.val} ↦ b.exteriorPower d t.1)
  have hle : S ≤ extNegEigenspace hs d := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    rw [SetLike.mem_coe, mem_extNegEigenspace_iff]
    dsimp only
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t p).mpr ht
    exact map_exteriorPower_ιMulti_of_exists_eq hs hα _ ⟨j, by simp [hj, hbp]⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [extNegEigenspace_zero hs] at hle ⊢
    exact (le_bot_iff.mp hle).symm
  · have hli : LinearIndependent F
        (fun t : {t : Set.powersetCard (Fin n) d // p ∈ t.val} ↦ b.exteriorPower d t.1) :=
      (b.exteriorPower d).linearIndependent.comp _ Subtype.val_injective
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd_pos
    have hS_dim : Module.finrank F S = (Module.finrank F V - 1).choose (d - 1) := by
      rw [finrank_span_eq_card hli]
      have heq : Fintype.card {t : Set.powersetCard (Fin n) d // p ∈ t.val} =
          Fintype.card {t : Set.powersetCard (Fin n) d // ({p} : Finset (Fin n)) ⊆ t.val} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.singleton_subset_iff.symm)
      rw [heq, card_powersetCard_superset ({p} : Finset (Fin n)) (by simpa using hd1),
        Fintype.card_fin, Finset.card_singleton, Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hneg_dim : Module.finrank F (extNegEigenspace hs d) =
        (Module.finrank F V - 1).choose (d - 1) :=
      finrank_extNegEigenspace hs hd1
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hS_dim, hneg_dim])).symm

/-- For any basis `b : Module.Basis (Fin n) F V` containing a reflection vector `α = b p` of `s`,
the exterior-power basis vectors `b.exteriorPower d t` with `p ∈ t.val` form a basis of
`extNegEigenspace hs d`. -/
noncomputable def extNegEigenspaceBasis {n d : ℕ} {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    (b : Module.Basis (Fin n) F V) (p : Fin n) (hbp : b p = α) :
    Module.Basis {t : Set.powersetCard (Fin n) d // p ∈ t.val} F (extNegEigenspace hs d) :=
  (Module.Basis.span
    ((b.exteriorPower d).linearIndependent.comp
      (fun t : {t : Set.powersetCard (Fin n) d // p ∈ t.val} ↦ t.1) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (extNegEigenspace_eq_span_basis hs hα b p hbp).symm)

@[simp]
lemma extNegEigenspaceBasis_apply {n d : ℕ} {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α)
    (b : Module.Basis (Fin n) F V) (p : Fin n) (hbp : b p = α)
    (t : {t : Set.powersetCard (Fin n) d // p ∈ t.val}) :
    ((extNegEigenspaceBasis hs hα b p hbp t : extNegEigenspace hs d) : ⋀[F]^d V) =
      b.exteriorPower d t.1 := by
  simp [extNegEigenspaceBasis]

end SingleReflection

/-! ### Intersections of negative eigenspaces -/

section IntersectEigenspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Given a basis `b : Module.Basis (Fin n) F V` extending a family of reflection vectors
`α : Fin m → V`, the intersection `⨅ i : Fin m, extNegEigenspace (hs i) d` is spanned by those
exterior-power basis vectors `b.exteriorPower d t` whose index set `t` contains all indices
`Fin.castLE hm i`. -/
theorem iInf_extNegEigenspace_eq_span_basis {m n d : ℕ} {s : Fin m → Module.End F V}
    (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (b : Module.Basis (Fin n) F V) (hm : m ≤ n) (hb : ∀ i : Fin m, b (Fin.castLE hm i) = α i) :
    (⨅ i : Fin m, extNegEigenspace (hs i) d) =
      Submodule.span F
        (Set.range fun t :
          {t : Set.powersetCard (Fin n) d // ∀ i : Fin m, Fin.castLE hm i ∈ t.val} ↦
            b.exteriorPower d t.1) := by
  ext x
  rw [Submodule.mem_iInf,
    mem_span_basis_subtype_iff (b.exteriorPower d)
      (fun t ↦ ∀ i : Fin m, Fin.castLE hm i ∈ t.val) x]
  have hi : ∀ i : Fin m, x ∈ extNegEigenspace (hs i) d ↔
      ∀ t : Set.powersetCard (Fin n) d, (b.exteriorPower d).repr x t ≠ 0 →
        Fin.castLE hm i ∈ t.val := fun i ↦ by
    rw [extNegEigenspace_eq_span_basis (hs i) (hα i) b (Fin.castLE hm i) (hb i),
      mem_span_basis_subtype_iff (b.exteriorPower d)]
  simp_rw [hi]
  exact ⟨fun h t ht i ↦ h i t ht, fun h i t ht ↦ h t ht i⟩

/-- Bundled basis of `⨅ i : Fin m, extNegEigenspace (hs i) d` induced by a basis `b` extending
the reflection vectors `α : Fin m → V`. -/
noncomputable def iInfExtNegEigenspaceBasis {m n d : ℕ} {s : Fin m → Module.End F V}
    (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (b : Module.Basis (Fin n) F V) (hm : m ≤ n) (hb : ∀ i : Fin m, b (Fin.castLE hm i) = α i) :
    Module.Basis {t : Set.powersetCard (Fin n) d // ∀ i : Fin m, Fin.castLE hm i ∈ t.val} F
      ↥(⨅ i : Fin m, extNegEigenspace (hs i) d) :=
  (Module.Basis.span
    ((b.exteriorPower d).linearIndependent.comp
      (fun t : {t : Set.powersetCard (Fin n) d // ∀ i : Fin m, Fin.castLE hm i ∈ t.val} ↦ t.1)
      Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (iInf_extNegEigenspace_eq_span_basis hs hα b hm hb).symm)

@[simp]
lemma iInfExtNegEigenspaceBasis_apply {m n d : ℕ} {s : Fin m → Module.End F V}
    (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (b : Module.Basis (Fin n) F V) (hm : m ≤ n) (hb : ∀ i : Fin m, b (Fin.castLE hm i) = α i)
    (t : {t : Set.powersetCard (Fin n) d // ∀ i : Fin m, Fin.castLE hm i ∈ t.val}) :
    ((iInfExtNegEigenspaceBasis hs hα b hm hb t :
        ↥(⨅ i : Fin m, extNegEigenspace (hs i) d)) : ⋀[F]^d V) =
      b.exteriorPower d t.1 := by
  simp [iInfExtNegEigenspaceBasis]

/-- If `α : Fin m → V` are linearly independent reflection vectors and `d < m`, then the
intersection of the corresponding negative eigenspaces in `⋀[F]^d V` is trivial. -/
theorem iInf_extNegEigenspace_eq_bot_of_lt [FiniteDimensional F V] {m d : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α) (hd : d < m) :
    (⨅ i : Fin m, extNegEigenspace (hs i) d) = ⊥ := by
  obtain ⟨hm, b, hb⟩ := exists_basis_extend_linearIndependent hind
  rw [iInf_extNegEigenspace_eq_span_basis hs hα b hm hb]
  have hempty :
      IsEmpty {t : Set.powersetCard (Fin (Module.finrank F V)) d //
        ∀ i : Fin m, Fin.castLE hm i ∈ t.val} := by
    refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩
    let S : Finset (Fin (Module.finrank F V)) := Finset.univ.image (Fin.castLE hm)
    have hsub : S ⊆ t.val := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ht i
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
    have hle : m ≤ d := by
      rw [← hScard, ← t.prop]
      exact Finset.card_le_card hsub
    omega
  rw [Set.range_eq_empty, Submodule.span_empty]

/-- For `m ≤ d` and linearly independent reflection vectors `α : Fin m → V`, the intersection of
their negative eigenspaces on `⋀[F]^d V` has dimension
`(Module.finrank F V - m).choose (d - m)`. -/
theorem finrank_iInf_extNegEigenspace [FiniteDimensional F V] {m d : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α) (hmd : m ≤ d) :
    Module.finrank F ↥(⨅ i : Fin m, extNegEigenspace (hs i) d) =
      (Module.finrank F V - m).choose (d - m) := by
  obtain ⟨hm, b, hb⟩ := exists_basis_extend_linearIndependent hind
  let B := iInfExtNegEigenspaceBasis hs hα b hm hb (d := d)
  rw [Module.finrank_eq_card_basis B]
  let S : Finset (Fin (Module.finrank F V)) := Finset.univ.image (Fin.castLE hm)
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
  have heq :
      Fintype.card {t : Set.powersetCard (Fin (Module.finrank F V)) d //
        ∀ i : Fin m, Fin.castLE hm i ∈ t.val} =
      Fintype.card {t : Set.powersetCard (Fin (Module.finrank F V)) d // S ⊆ t.val} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun t ↦ ?_)
    exact ⟨fun ht x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ht i,
      fun hsub i ↦ hsub (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  rw [heq, card_powersetCard_superset S (by omega), Fintype.card_fin, hScard]

/-- For `m ≤ d ≤ Module.finrank F V` and linearly independent reflection vectors `α : Fin m → V`,
the intersection of their negative eigenspaces in `⋀[F]^d V` is nonzero. -/
theorem iInf_extNegEigenspace_ne_bot [FiniteDimensional F V] {m d : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α) (hmd : m ≤ d) (hdn : d ≤ Module.finrank F V) :
    (⨅ i : Fin m, extNegEigenspace (hs i) d) ≠ ⊥ := by
  intro hbot
  have h0 : Module.finrank F ↥(⨅ i : Fin m, extNegEigenspace (hs i) d) = 0 := by
    rw [hbot, finrank_bot]
  rw [finrank_iInf_extNegEigenspace hs hα hind hmd] at h0
  exact Nat.ne_of_gt (Nat.choose_pos (by omega)) h0

/-- The pure exterior product of reflection vectors `α : Fin m → V` lies in the intersection of
their negative eigenspaces in degree `m`. -/
theorem ιMulti_mem_iInf_extNegEigenspace {m : ℕ} {s : Fin m → Module.End F V}
    (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i)) :
    exteriorPower.ιMulti F m α ∈ ⨅ i : Fin m, extNegEigenspace (hs i) m := by
  rw [Submodule.mem_iInf]
  intro i
  rw [mem_extNegEigenspace_iff]
  exact map_exteriorPower_ιMulti_of_exists_eq (hs i) (hα i) α ⟨i, rfl⟩

/-- At the critical degree `d = m`, the intersection of the negative eigenspaces of `m` linearly
independent reflection vectors `α : Fin m → V` is spanned by `exteriorPower.ιMulti F m α`. -/
theorem iInf_extNegEigenspace_eq_span_ιMulti [FiniteDimensional F V] {m : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α) :
    (⨅ i : Fin m, extNegEigenspace (hs i) m) = Submodule.span F {exteriorPower.ιMulti F m α} := by
  obtain ⟨hm, b, hb⟩ := exists_basis_extend_linearIndependent hind
  rw [iInf_extNegEigenspace_eq_span_basis hs hα b hm hb]
  congr 1
  let t₀ : Set.powersetCard (Fin (Module.finrank F V)) m :=
    Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hm)
  have ht₀_mem : ∀ i : Fin m, Fin.castLE hm i ∈ t₀.val := fun i ↦
    (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range (Fin.castLEOrderEmb hm) _).mpr ⟨i, rfl⟩
  have ht₀_val : b.exteriorPower m t₀ = exteriorPower.ιMulti F m α := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1; funext i; simp [t₀, hb i]
  ext x
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩
    have hsub : t₀.val ⊆ t.val := fun j hj ↦ by
      obtain ⟨i, rfl⟩ :=
        (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range (Fin.castLEOrderEmb hm) j).mp hj
      exact ht i
    have ht_eq : t = t₀ := (Set.powersetCard.eq_iff_subset.mpr hsub).symm
    dsimp only
    rw [ht_eq, ht₀_val]
  · rintro rfl
    exact ⟨⟨t₀, ht₀_mem⟩, ht₀_val⟩

/-- At the critical degree `d = m`, the intersection of the negative eigenspaces of `m` linearly
independent reflection vectors has dimension `1`. -/
theorem finrank_iInf_extNegEigenspace_self [FiniteDimensional F V] {m : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α) :
    Module.finrank F ↥(⨅ i : Fin m, extNegEigenspace (hs i) m) = 1 := by
  rw [iInf_extNegEigenspace_eq_span_ιMulti hs hα hind,
    finrank_span_singleton ((exteriorPower.ιMulti_ne_zero_iff α).mpr hind)]

section FinsetIndexed

variable {ι : Type*}

private lemma iInf_finset_eq_iInf_fin {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i)) (d : ℕ) {m : ℕ} (e : Fin m ≃ J) :
    (⨅ i ∈ J, extNegEigenspace (hs i) d) = ⨅ k : Fin m, extNegEigenspace (hs (e k).1) d := by
  apply le_antisymm
  · exact le_iInf fun k ↦ iInf₂_le (e k).1 (e k).2
  · exact le_iInf₂ fun i hi ↦ by
      simpa using iInf_le (fun k : Fin m ↦ extNegEigenspace (hs (e k).1) d) (e.symm ⟨i, hi⟩)

/-- `Finset`-indexed form of vanishing below the cardinality: if `d < J.card` and
`{α i | i ∈ J}` is linearly independent, then `⨅ i ∈ J, extNegEigenspace (hs i) d = ⊥`. -/
theorem iInf_extNegEigenspace_finset_eq_bot_of_lt [FiniteDimensional F V]
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1)
    {d : ℕ} (hd : d < J.card) :
    (⨅ i ∈ J, extNegEigenspace (hs i) d) = ⊥ := by
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  rw [iInf_finset_eq_iInf_fin hs d e]
  exact iInf_extNegEigenspace_eq_bot_of_lt (fun k ↦ hs (e k).1) (fun k ↦ hα (e k).1 (e k).2)
    (hind.comp e e.injective) hd

/-- `Finset`-indexed dimension formula for intersections of negative eigenspaces when
`J.card ≤ d`. -/
theorem finrank_iInf_extNegEigenspace_finset [FiniteDimensional F V]
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1)
    {d : ℕ} (hJd : J.card ≤ d) :
    Module.finrank F ↥(⨅ i ∈ J, extNegEigenspace (hs i) d) =
      (Module.finrank F V - J.card).choose (d - J.card) := by
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  rw [iInf_finset_eq_iInf_fin hs d e]
  exact finrank_iInf_extNegEigenspace (fun k ↦ hs (e k).1) (fun k ↦ hα (e k).1 (e k).2)
    (hind.comp e e.injective) hJd

/-- `Finset`-indexed nonvanishing of intersections of negative eigenspaces when
`J.card ≤ d ≤ Module.finrank F V`. -/
theorem iInf_extNegEigenspace_finset_ne_bot [FiniteDimensional F V]
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1)
    {d : ℕ} (hJd : J.card ≤ d) (hdn : d ≤ Module.finrank F V) :
    (⨅ i ∈ J, extNegEigenspace (hs i) d) ≠ ⊥ := by
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  rw [iInf_finset_eq_iInf_fin hs d e]
  exact iInf_extNegEigenspace_ne_bot (fun k ↦ hs (e k).1) (fun k ↦ hα (e k).1 (e k).2)
    (hind.comp e e.injective) hJd hdn

/-- `Finset`-indexed critical-degree characterization: given an enumeration `e : Fin d ≃ J` of a
`d`-element subset whose reflection vectors are linearly independent, the intersection of their
negative eigenspaces in `⋀[F]^d V` is spanned by the wedge of the enumerated reflection vectors. -/
theorem iInf_extNegEigenspace_finset_eq_span_ιMulti [FiniteDimensional F V]
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1)
    {d : ℕ} (e : Fin d ≃ J) :
    (⨅ i ∈ J, extNegEigenspace (hs i) d) =
      Submodule.span F {exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1} := by
  rw [iInf_finset_eq_iInf_fin hs d e]
  exact iInf_extNegEigenspace_eq_span_ιMulti (fun k ↦ hs (e k).1) (fun k ↦ hα (e k).1 (e k).2)
    (hind.comp e e.injective)

/-- `Finset`-indexed critical-degree dimension: when `{α i | i ∈ J}` is linearly independent,
`⨅ i ∈ J, extNegEigenspace (hs i) J.card` has dimension `1`. -/
theorem finrank_iInf_extNegEigenspace_finset_self [FiniteDimensional F V]
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1) :
    Module.finrank F ↥(⨅ i ∈ J, extNegEigenspace (hs i) J.card) = 1 := by
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  rw [iInf_finset_eq_iInf_fin hs J.card e]
  exact finrank_iInf_extNegEigenspace_self (fun k ↦ hs (e k).1) (fun k ↦ hα (e k).1 (e k).2)
    (hind.comp e e.injective)

end FinsetIndexed

end IntersectEigenspaces

/-! ### Extra reflection vector in the span -/

section ExtraEigenspace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If `α : Fin m → V` are linearly independent reflection vectors and `α'` is a reflection vector
of `s'` lying in `Submodule.span F (Set.range α)`, then `⨅ i, extNegEigenspace (hs i) d` is
contained in `extNegEigenspace hs' d`. -/
theorem iInf_extNegEigenspace_le_of_mem_span [FiniteDimensional F V] {m d : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α)
    {s' : Module.End F V} (hs' : IsGeneralizedReflection s')
    {α' : V} (hα' : IsReflectionVector s' α')
    (hmem : α' ∈ Submodule.span F (Set.range α)) :
    (⨅ i : Fin m, extNegEigenspace (hs i) d) ≤ extNegEigenspace hs' d := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  have hex : ∃ i₀ : Fin m, c i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hα'.1
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨hm, b, hb⟩ := exists_basis_extend_linearIndependent hind
  rw [iInf_extNegEigenspace_eq_span_basis hs hα b hm hb, Submodule.span_le]
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  rw [SetLike.mem_coe]
  dsimp only
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  let f : Fin d → Fin (Module.finrank F V) := Set.powersetCard.ofFinEmbEquiv.symm t
  have hf_mem : ∀ i : Fin m, ∃ j : Fin d, f j = Fin.castLE hm i := fun i ↦
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (Fin.castLE hm i)).mpr (ht i)
  choose j hj using hf_mem
  have hbf : ∀ i : Fin m, (b ∘ f) (j i) = α i := fun i ↦ by
    rw [Function.comp_apply, hj i, hb i]
  have hj_ne : ∀ i : Fin m, i ≠ i₀ → j i ≠ j i₀ := fun i hi hEq ↦
    hi (Fin.castLE_injective hm (by rw [← hj i, ← hj i₀, hEq]))
  have hsum : exteriorPower.ιMulti F d (Function.update (b ∘ f) (j i₀) α') =
      c i₀ • exteriorPower.ιMulti F d (b ∘ f) := by
    rw [← hc, AlternatingMap.map_update_sum]
    rw [Finset.sum_eq_single i₀]
    · rw [AlternatingMap.map_update_smul, ← hbf i₀, Function.update_eq_self]
    · intro i _ hi
      rw [AlternatingMap.map_update_smul]
      have hzero : exteriorPower.ιMulti F d (Function.update (b ∘ f) (j i₀) (α i)) = 0 := by
        refine (exteriorPower.ιMulti F d).map_eq_zero_of_eq _ (i := j i) (j := j i₀) ?_
          (hj_ne i hi)
        rw [Function.update_of_ne (hj_ne i hi), Function.update_self, hbf i]
      rw [hzero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hmem_upd : exteriorPower.ιMulti F d (Function.update (b ∘ f) (j i₀) α') ∈
      extNegEigenspace hs' d := by
    rw [mem_extNegEigenspace_iff]
    exact map_exteriorPower_ιMulti_of_exists_eq hs' hα' _ ⟨j i₀, Function.update_self _ _ _⟩
  have hscaled := Submodule.smul_mem (extNegEigenspace hs' d) (c i₀)⁻¹ hmem_upd
  rwa [hsum, smul_smul, inv_mul_cancel₀ hi₀, one_smul] at hscaled

/-- Adjoining a reflection vector lying in the span of linearly independent reflection vectors
leaves the intersection of their negative eigenspaces unchanged. -/
theorem iInf_extNegEigenspace_inf_eq_of_mem_span [FiniteDimensional F V] {m d : ℕ}
    {s : Fin m → Module.End F V} (hs : ∀ i : Fin m, IsGeneralizedReflection (s i))
    {α : Fin m → V} (hα : ∀ i : Fin m, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F α)
    {s' : Module.End F V} (hs' : IsGeneralizedReflection s')
    {α' : V} (hα' : IsReflectionVector s' α')
    (hmem : α' ∈ Submodule.span F (Set.range α)) :
    (⨅ i : Fin m, extNegEigenspace (hs i) d) ⊓ extNegEigenspace hs' d =
      ⨅ i : Fin m, extNegEigenspace (hs i) d :=
  inf_eq_left.mpr (iInf_extNegEigenspace_le_of_mem_span hs hα hind hs' hα' hmem)

/-- `Finset`-indexed form of `iInf_extNegEigenspace_le_of_mem_span`. -/
theorem iInf_extNegEigenspace_finset_le_of_mem_span [FiniteDimensional F V] {ι : Type*}
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1)
    {s' : Module.End F V} (hs' : IsGeneralizedReflection s')
    {α' : V} (hα' : IsReflectionVector s' α')
    (hmem : α' ∈ Submodule.span F (Set.range fun i : J ↦ α i.1)) (d : ℕ) :
    (⨅ i ∈ J, extNegEigenspace (hs i) d) ≤ extNegEigenspace hs' d := by
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  rw [iInf_finset_eq_iInf_fin hs d e]
  have hmem' : α' ∈ Submodule.span F (Set.range fun k : Fin J.card ↦ α (e k).1) := by
    have hrange : (Set.range fun k : Fin J.card ↦ α (e k).1) = Set.range fun i : J ↦ α i.1 := by
      ext v
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
    rwa [hrange]
  exact iInf_extNegEigenspace_le_of_mem_span (fun k ↦ hs (e k).1) (fun k ↦ hα (e k).1 (e k).2)
    (hind.comp e e.injective) hs' hα' hmem'

/-- `Finset`-indexed form of `iInf_extNegEigenspace_inf_eq_of_mem_span`. -/
theorem iInf_extNegEigenspace_finset_inf_eq_of_mem_span [FiniteDimensional F V] {ι : Type*}
    {J : Finset ι} {s : ι → Module.End F V}
    (hs : ∀ i : ι, IsGeneralizedReflection (s i))
    {α : ι → V} (hα : ∀ i ∈ J, IsReflectionVector (s i) (α i))
    (hind : LinearIndependent F fun i : J ↦ α i.1)
    {s' : Module.End F V} (hs' : IsGeneralizedReflection s')
    {α' : V} (hα' : IsReflectionVector s' α')
    (hmem : α' ∈ Submodule.span F (Set.range fun i : J ↦ α i.1)) (d : ℕ) :
    (⨅ i ∈ J, extNegEigenspace (hs i) d) ⊓ extNegEigenspace hs' d =
      ⨅ i ∈ J, extNegEigenspace (hs i) d :=
  inf_eq_left.mpr (iInf_extNegEigenspace_finset_le_of_mem_span hs hα hind hs' hα' hmem d)

end ExtraEigenspace

/-! ### Pairwise non-isomorphism of exterior powers -/

section NonIsomorphism

variable {F W V : Type*} [Field F] [Monoid W] [AddCommGroup V] [Module F V]

/-- If a finite-dimensional representation `ρ` has at least one element acting as a generalized
reflection, then any two isomorphic exterior powers `⋀[F]^d V` and `⋀[F]^d' V` with
`d, d' ≤ Module.finrank F V` have equal degrees `d = d'`. -/
theorem eq_of_equiv_exteriorPower [FiniteDimensional F V] {ρ : Representation F W V}
    (hrefl : ∃ s : W, IsGeneralizedReflection (ρ s))
    {d d' : ℕ} (hd : d ≤ Module.finrank F V) (hd' : d' ≤ Module.finrank F V)
    (heq : Nonempty ((ρ.exteriorPower d).Equiv (ρ.exteriorPower d'))) :
    d = d' := by
  obtain ⟨s, hs⟩ := hrefl
  obtain ⟨φ⟩ := heq
  have hn_pos : 1 ≤ Module.finrank F V := by
    have := hs.finrank_reflectionHyperplane; omega
  have hpos_dim : (Module.finrank F V - 1).choose d = (Module.finrank F V - 1).choose d' := by
    have h := finrank_extPosEigenspace_eq_of_equiv φ s
    rwa [finrank_extPosEigenspace hs d, finrank_extPosEigenspace hs d'] at h
  have hneg_dim : Module.finrank F (extNegEigenspace hs d) =
      Module.finrank F (extNegEigenspace hs d') :=
    finrank_extNegEigenspace_eq_of_equiv φ hs hs rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd_lo
  · rw [extNegEigenspace_zero hs, finrank_bot] at hneg_dim
    by_contra hd'_ne
    have hd'_lo : 1 ≤ d' := Nat.pos_of_ne_zero (Ne.symm hd'_ne)
    rw [finrank_extNegEigenspace hs hd'_lo] at hneg_dim
    exact Nat.ne_of_gt (Nat.choose_pos (by omega)) hneg_dim.symm
  · rcases Nat.eq_zero_or_pos d' with rfl | hd'_lo
    · rw [extNegEigenspace_zero hs, finrank_bot] at hneg_dim
      rw [finrank_extNegEigenspace hs hd_lo] at hneg_dim
      exact absurd hneg_dim (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    · by_cases hd_top : d = Module.finrank F V
      · subst hd_top
        rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos_dim
        by_contra hne
        exact Nat.ne_of_gt (Nat.choose_pos (by omega)) hpos_dim.symm
      · by_cases hd'_top : d' = Module.finrank F V
        · subst hd'_top
          have hd_lt : d ≤ Module.finrank F V - 1 := by omega
          rw [Nat.choose_eq_zero_of_lt (show Module.finrank F V - 1 < Module.finrank F V by omega)]
            at hpos_dim
          exact absurd hpos_dim (Nat.ne_of_gt (Nat.choose_pos hd_lt))
        · rw [finrank_extNegEigenspace hs hd_lo, finrank_extNegEigenspace hs hd'_lo] at hneg_dim
          exact (eq_of_choose_pred_eq hd_lo (by omega) hd'_lo (by omega) hpos_dim hneg_dim).2

end NonIsomorphism

end Papers.arxiv_2401_08215
