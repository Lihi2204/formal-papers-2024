module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Yoshizawa, "Mutations of ordinary
   torsion theories and generalized torsion theories connected by a Serre subcategory",
   arXiv:2405.14152, https://arxiv.org/abs/2405.14152, DOI:
   https://doi.org/10.1080/00927872.2025.2580536. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Abelian.TorsionPair
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Extension Subcategories and Serre Torsion Theories

This module formalizes the foundational definitions and basic properties from Section 2 of Takeshi
Yoshizawa, *Mutations of ordinary torsion theories and generalized torsion theories connected by a
Serre subcategory* (`arXiv:2405.14152`): extension subcategories $\mathcal{P} * \mathcal{Q}$,
ordinary torsion theories in `ModuleCat R`, and Serre torsion theories $(\mathcal{T}, \mathcal{F})$
connected by a Serre subcategory $\mathcal{S}$ (`IsSerreTorsionTheory`).

## Main declarations

* `Papers.arxiv_2405_14152.extensionSubcategory`,
  `Papers.arxiv_2405_14152.extensionSubcategory_assoc`,
  `Papers.arxiv_2405_14152.moduleCat_extensionSubcategory_iff_exists_submodule`:
  extension subcategory $\mathcal{P} * \mathcal{Q}$, opposite-category duality, associativity in
  abelian categories, and submodule-quotient characterization in `ModuleCat R`.
* `Papers.arxiv_2405_14152.torsionTheory_iff_hom_eq_zero`,
  `Papers.arxiv_2405_14152.isDicksonTorsionPair_iff_torsionTheory_moduleCat`,
  `Papers.arxiv_2405_14152.extensionSubcategory_eq_top_of_torsionTheory`,
  `Papers.arxiv_2405_14152.torsionTheory_iff_inf_eq_isZero_and_extensionSubcategory_eq_top`:
  Hom-orthogonality and canonical short-exact characterizations of torsion theories in
  `ModuleCat R`.
* `Papers.arxiv_2405_14152.IsSerreTorsionTheory` and its API (`inf_eq_heart`,
  `extensionSubcategory_heart_right`, `extensionSubcategory_heart_left`, `left_canonical_le`,
  `right_canonical_le`, `op`, `unop`): $\mathcal{S}$-torsion theories and heart properties.

## Source correspondence

* Section `\label{Preliminaries}` (`main.tex`, lines 432–595):
  - Unlabelled first definition (lines 454–479): `Abelian.TorsionTheory`,
    `torsionTheory_iff_hom_eq_zero`, `ObjectProperty.IsSerreClass`, `extensionSubcategory`,
    `ObjectProperty.leftOrthogonal`, `ObjectProperty.rightOrthogonal`.
  - `\label{basic-remark-ordinal}`: `isDicksonTorsionPair_iff_torsionTheory_moduleCat`,
    `extensionSubcategory_eq_top_of_torsionTheory`,
    `torsionTheory_iff_inf_eq_isZero_and_extensionSubcategory_eq_top`.
  - `\label{Heart-torsion-theory}`: `IsSerreTorsionTheory`,
    `isSerreTorsionTheory_moduleCat_iff_range`, `moduleCat_image_mem_iff_range`.
  - `\label{basic-lemma}`: `IsSerreTorsionTheory.extensionSubcategory_heart_right`,
    `IsSerreTorsionTheory.extensionSubcategory_heart_left`,
    `IsSerreTorsionTheory.inf_eq_heart`, `IsSerreTorsionTheory.le_left`,
    `IsSerreTorsionTheory.le_right`, `IsSerreTorsionTheory.left_inf_heart`,
    `IsSerreTorsionTheory.heart_inf_right`, `IsSerreTorsionTheory.left_canonical_le`,
    `IsSerreTorsionTheory.right_canonical_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

/-! ### Extension Subcategory -/

section ZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- For object properties `P` and `Q` in a category with zero morphisms, the extension subcategory
`extensionSubcategory P Q` ($\mathcal{P} * \mathcal{Q}$) consists of all objects `M` admitting a
short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₂ = M`, `P X₁`, and `Q X₃`. -/
def extensionSubcategory (P Q : ObjectProperty C) : ObjectProperty C :=
  fun M ↦ ∃ S : ShortComplex C, S.X₂ = M ∧ S.ShortExact ∧ P S.X₁ ∧ Q S.X₃

/-- Definitional formula for `extensionSubcategory P Q`. -/
lemma extensionSubcategory_def (P Q : ObjectProperty C) :
    extensionSubcategory P Q =
      fun M ↦ ∃ S : ShortComplex C, S.X₂ = M ∧ S.ShortExact ∧ P S.X₁ ∧ Q S.X₃ := by
  unfold extensionSubcategory
  rfl

/-- Membership in `extensionSubcategory P Q` at `M` means `M` is the middle term of a short exact
sequence with first term in `P` and third term in `Q`. -/
@[simp, grind =]
theorem extensionSubcategory_iff {P Q : ObjectProperty C} {M : C} :
    extensionSubcategory P Q M ↔
      ∃ S : ShortComplex C, S.X₂ = M ∧ S.ShortExact ∧ P S.X₁ ∧ Q S.X₃ := Iff.rfl

/-- Membership in `extensionSubcategory P Q M` is equivalent to the existence of a short exact
sequence `0 ⟶ X₁ ⟶ M ⟶ X₃ ⟶ 0` with `P X₁` and `Q X₃`. -/
theorem extensionSubcategory_iff_exists_shortExact {P Q : ObjectProperty C} {M : C} :
    extensionSubcategory P Q M ↔
      ∃ (X₁ X₃ : C) (f : X₁ ⟶ M) (g : M ⟶ X₃) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact ∧ P X₁ ∧ Q X₃ := by
  refine ⟨?_, fun ⟨_, _, f, g, w, hS, hP, hQ⟩ ↦ ⟨ShortComplex.mk f g w, rfl, hS, hP, hQ⟩⟩
  rintro ⟨S, rfl, hS, hP, hQ⟩
  exact ⟨S.X₁, S.X₃, S.f, S.g, S.zero, hS, hP, hQ⟩

/-- Every extension subcategory `extensionSubcategory P Q` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtensionSubcategory (P Q : ObjectProperty C) :
    (extensionSubcategory P Q).IsClosedUnderIsomorphisms where
  of_iso {X Y} e := by
    rw [extensionSubcategory_iff_exists_shortExact, extensionSubcategory_iff_exists_shortExact]
    rintro ⟨X₁, X₃, f, g, w, hS, hP, hQ⟩
    have w' : (f ≫ e.hom) ≫ (e.inv ≫ g) = 0 := by rw [Category.assoc, Iso.hom_inv_id_assoc, w]
    let φ : ShortComplex.mk f g w ≅ ShortComplex.mk (f ≫ e.hom) (e.inv ≫ g) w' :=
      ShortComplex.isoMk (Iso.refl X₁) e (Iso.refl X₃) (Category.id_comp _)
        (by dsimp; rw [Iso.hom_inv_id_assoc, Category.comp_id])
    exact ⟨X₁, X₃, f ≫ e.hom, e.inv ≫ g, w', ShortComplex.shortExact_of_iso φ hS, hP, hQ⟩

/-- `extensionSubcategory` is monotone in its left argument. -/
theorem extensionSubcategory_mono_left {P₁ P₂ : ObjectProperty C} (hP : P₁ ≤ P₂)
    (Q : ObjectProperty C) :
    extensionSubcategory P₁ Q ≤ extensionSubcategory P₂ Q := by
  rintro _ ⟨S, rfl, hS, hP₁, hQ⟩
  exact ⟨S, rfl, hS, hP _ hP₁, hQ⟩

/-- `extensionSubcategory` is monotone in its right argument. -/
theorem extensionSubcategory_mono_right (P : ObjectProperty C) {Q₁ Q₂ : ObjectProperty C}
    (hQ : Q₁ ≤ Q₂) :
    extensionSubcategory P Q₁ ≤ extensionSubcategory P Q₂ := by
  rintro _ ⟨S, rfl, hS, hP, hQ₁⟩
  exact ⟨S, rfl, hS, hP, hQ _ hQ₁⟩

/-- `extensionSubcategory` is monotone in both arguments. -/
theorem extensionSubcategory_mono {P₁ P₂ Q₁ Q₂ : ObjectProperty C} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    extensionSubcategory P₁ Q₁ ≤ extensionSubcategory P₂ Q₂ :=
  (extensionSubcategory_mono_left hP Q₁).trans (extensionSubcategory_mono_right P₂ hQ)

/-- Opposite-category duality reverses extension products:
`(extensionSubcategory P Q).op = extensionSubcategory Q.op P.op`. -/
@[simp]
theorem extensionSubcategory_op (P Q : ObjectProperty C) :
    (extensionSubcategory P Q).op = extensionSubcategory Q.op P.op := by
  ext M
  constructor
  · rintro ⟨S, hS₂, hS, hP, hQ⟩
    exact ⟨S.op, congrArg Opposite.op hS₂, hS.op, hQ, hP⟩
  · rintro ⟨S, hS₂, hS, hQ, hP⟩
    exact ⟨S.unop, congrArg Opposite.unop hS₂, hS.unop, hP, hQ⟩

/-- Un-opposite duality reverses extension products:
`(extensionSubcategory P Q).unop = extensionSubcategory Q.unop P.unop`. -/
@[simp]
theorem extensionSubcategory_unop (P Q : ObjectProperty Cᵒᵖ) :
    (extensionSubcategory P Q).unop = extensionSubcategory Q.unop P.unop := by
  ext M
  constructor
  · rintro ⟨S, hS₂, hS, hP, hQ⟩
    exact ⟨S.unop, congrArg Opposite.unop hS₂, hS.unop, hQ, hP⟩
  · rintro ⟨S, hS₂, hS, hQ, hP⟩
    exact ⟨S.op, congrArg Opposite.op hS₂, hS.op, hP, hQ⟩

end ZeroMorphisms

section AbelianExtension

variable {C : Type*} [Category* C] [Abelian C]

private lemma shortExact_id_left (M Z : C) (hZ : IsZero Z) :
    (ShortComplex.mk (𝟙 M) (0 : M ⟶ Z) comp_zero).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_epi (ShortComplex.mk (𝟙 M) (0 : M ⟶ Z) comp_zero) rfl).mpr
      inferInstance) inferInstance (hZ.epi _)

private lemma shortExact_id_right (Z M : C) (hZ : IsZero Z) :
    (ShortComplex.mk (0 : Z ⟶ M) (𝟙 M) zero_comp).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_mono (ShortComplex.mk (0 : Z ⟶ M) (𝟙 M) zero_comp) rfl).mpr
      inferInstance) (hZ.mono _) inferInstance

/-- If `P` and `Q` contain zero objects in an abelian category, then `extensionSubcategory P Q`
contains a zero object. -/
instance instContainsZeroExtensionSubcategory (P Q : ObjectProperty C)
    [P.ContainsZero] [Q.ContainsZero] :
    (extensionSubcategory P Q).ContainsZero where
  exists_zero := by
    obtain ⟨Z₁, hZ₁, hP⟩ := P.exists_prop_of_containsZero
    obtain ⟨Z₃, hZ₃, hQ⟩ := Q.exists_prop_of_containsZero
    exact ⟨Z₁, hZ₁, ⟨ShortComplex.mk (𝟙 Z₁) (0 : Z₁ ⟶ Z₃) comp_zero, rfl,
      shortExact_id_left Z₁ Z₃ hZ₃, hP, hQ⟩⟩

/-- If a zero object belongs to `extensionSubcategory P Q`, then both `P` and `Q` contain zero
objects. -/
theorem containsZero_of_isZero_mem_extensionSubcategory {P Q : ObjectProperty C} {Z : C}
    (hZ : IsZero Z) (h : extensionSubcategory P Q Z) :
    P.ContainsZero ∧ Q.ContainsZero := by
  rcases h with ⟨S, rfl, hS, hP, hQ⟩
  have := hS.mono_f; have := hS.epi_g
  exact ⟨⟨⟨S.X₁, IsZero.of_mono S.f hZ, hP⟩⟩, ⟨⟨S.X₃, IsZero.of_epi S.g hZ, hQ⟩⟩⟩

/-- When `Q` contains a zero object, `P ≤ extensionSubcategory P Q`. -/
theorem le_extensionSubcategory_left (P Q : ObjectProperty C) [Q.ContainsZero] :
    P ≤ extensionSubcategory P Q := fun M hM ↦
  let ⟨Z, hZ, hQ⟩ := Q.exists_prop_of_containsZero
  ⟨ShortComplex.mk (𝟙 M) (0 : M ⟶ Z) comp_zero, rfl, shortExact_id_left M Z hZ, hM, hQ⟩

/-- When `P` contains a zero object, `Q ≤ extensionSubcategory P Q`. -/
theorem le_extensionSubcategory_right (P Q : ObjectProperty C) [P.ContainsZero] :
    Q ≤ extensionSubcategory P Q := fun M hM ↦
  let ⟨Z, hZ, hP⟩ := P.exists_prop_of_containsZero
  ⟨ShortComplex.mk (0 : Z ⟶ M) (𝟙 M) zero_comp, rfl, shortExact_id_right Z M hZ, hP, hM⟩

/-- Extending `IsZero` on the left of an isomorphism-closed property `Q` recovers `Q`. -/
@[simp]
theorem isZero_extensionSubcategory (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms] :
    extensionSubcategory (IsZero (C := C)) Q = Q := by
  refine le_antisymm ?_ (le_extensionSubcategory_right (IsZero (C := C)) Q)
  rintro M ⟨S, rfl, hS, hZ, hQ⟩
  have : IsIso S.g := hS.isIso_g_iff.mpr hZ
  exact Q.prop_of_iso (asIso S.g).symm hQ

/-- Extending an isomorphism-closed property `P` on the right by `IsZero` recovers `P`. -/
@[simp]
theorem extensionSubcategory_isZero (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    extensionSubcategory P (IsZero (C := C)) = P := by
  refine le_antisymm ?_ (le_extensionSubcategory_left P (IsZero (C := C)))
  rintro M ⟨S, rfl, hS, hP, hZ⟩
  have : IsIso S.f := hS.isIso_f_iff.mpr hZ
  exact P.prop_of_iso (asIso S.f) hP

/-- An extension-closed property containing zero satisfies `extensionSubcategory P P = P`. -/
@[simp]
theorem extensionSubcategory_self (P : ObjectProperty C) [P.ContainsZero]
    [P.IsClosedUnderExtensions] :
    extensionSubcategory P P = P := by
  refine le_antisymm ?_ (le_extensionSubcategory_left P P)
  rintro _ ⟨S, rfl, hS, hP₁, hP₃⟩
  exact P.prop_X₂_of_shortExact hS hP₁ hP₃

/-- Associativity of the extension subcategory operation in an abelian category:
$(\mathcal{P} * \mathcal{Q}) * \mathcal{R} = \mathcal{P} * (\mathcal{Q} * \mathcal{R})$. -/
theorem extensionSubcategory_assoc (P Q R' : ObjectProperty C) :
    extensionSubcategory (extensionSubcategory P Q) R' =
      extensionSubcategory P (extensionSubcategory Q R') := by
  ext W
  simp only [extensionSubcategory_iff_exists_shortExact]
  constructor
  · rintro ⟨Y, V, j, v, hjv, h₂, ⟨X, Z, i, p, hip, h₁, hP, hQ⟩, hR⟩
    obtain ⟨U, c, α, β, hc, hβ, hU₁, hU₂, -, -⟩ :=
      (TauCeti.ExactStructure.abelian C).exists_conflation_comp
        ((TauCeti.ExactStructure.abelian_conflation _).mpr h₁)
        ((TauCeti.ExactStructure.abelian_conflation _).mpr h₂)
    exact ⟨X, U, i ≫ j, c, hc, (TauCeti.ExactStructure.abelian_conflation _).mp hU₁, hP,
      ⟨Z, V, α, β, hβ, (TauCeti.ExactStructure.abelian_conflation _).mp hU₂, hQ, hR⟩⟩
  · rintro ⟨X, Y, v, q, hvq, h₂, hP, ⟨U, Z, i, p, hip, h₁, hQ, hR⟩⟩
    obtain ⟨K, c, α, β, hc, hβ, hK₁, hK₂, -, -⟩ :=
      (TauCeti.ExactStructure.abelian C).exists_conflation_comp'
        ((TauCeti.ExactStructure.abelian_conflation _).mpr h₁)
        ((TauCeti.ExactStructure.abelian_conflation _).mpr h₂)
    exact ⟨K, Z, c, q ≫ p, hc, (TauCeti.ExactStructure.abelian_conflation _).mp hK₁,
      ⟨X, U, β, α, hβ, (TauCeti.ExactStructure.abelian_conflation _).mp hK₂, hP, hQ⟩, hR⟩

end AbelianExtension

/-! ### Module-Category Characterization and Ordinary Torsion Theories -/

section ModuleCatExtension

variable {R : Type u} [Ring R]

/-- Hom-orthogonal characterization of `Abelian.TorsionTheory X Y` in an abelian category. -/
theorem torsionTheory_iff_hom_eq_zero {C : Type*} [Category* C] [Abelian C]
    (X Y : ObjectProperty C) :
    Abelian.TorsionTheory X Y ↔
      (∀ ⦃A B : C⦄ (φ : A ⟶ B), X A → Y B → φ = 0) ∧
        (∀ M : C, (∀ ⦃B : C⦄ (φ : M ⟶ B), Y B → φ = 0) → X M) ∧
        (∀ M : C, (∀ ⦃A : C⦄ (φ : A ⟶ M), X A → φ = 0) → Y M) := by
  constructor
  · intro hXY
    refine ⟨fun A B φ hXA hYB ↦ (hXY.torsion_iff A).mp hXA φ hYB,
      fun M hM ↦ (hXY.torsion_iff M).mpr hM,
      fun M hM ↦ (hXY.torsionFree_iff M).mpr hM⟩
  · rintro ⟨hHom, hTT2, hTT3⟩
    refine ⟨?_, ?_⟩
    · ext M
      rw [ObjectProperty.leftOrthogonal_iff]
      exact ⟨fun hM ↦ hTT2 M hM, fun hXM B φ hYB ↦ hHom φ hXM hYB⟩
    · ext M
      rw [ObjectProperty.rightOrthogonal_iff]
      exact ⟨fun hM ↦ hTT3 M hM, fun hYM A φ hXA ↦ hHom φ hXA hYM⟩

/-- For isomorphism-closed object properties `P` and `Q` on `ModuleCat R`, an `R`-module `M`
belongs to `extensionSubcategory P Q` if and only if `M` has a submodule `N` with `N ∈ P` and
`M ⧸ N ∈ Q`. -/
theorem moduleCat_extensionSubcategory_iff_exists_submodule
    {P Q : ObjectProperty (ModuleCat.{v} R)}
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] (M : ModuleCat.{v} R) :
    extensionSubcategory P Q M ↔
      ∃ N : Submodule R M, P (ModuleCat.of R N) ∧ Q (ModuleCat.of R (M ⧸ N)) := by
  constructor
  · rintro ⟨S, rfl, hS, hP, hQ⟩
    let N : Submodule R S.X₂ := LinearMap.range S.f.hom
    have e₁ : S.X₁ ≃ₗ[R] N := LinearEquiv.ofInjective S.f.hom hS.moduleCat_injective_f
    have hker : LinearMap.ker S.g.hom = N := hS.exact.moduleCat_range_eq_ker.symm
    have e₃ : (S.X₂ ⧸ N) ≃ₗ[R] S.X₃ :=
      (Submodule.quotEquivOfEq N (LinearMap.ker S.g.hom) hker.symm).trans
        (S.g.hom.quotKerEquivOfSurjective hS.moduleCat_surjective_g)
    exact ⟨N, P.prop_of_iso e₁.toModuleIso hP, Q.prop_of_iso e₃.symm.toModuleIso hQ⟩
  · rintro ⟨N, hP, hQ⟩
    exact ⟨N.quotientShortComplex, rfl, N.shortExact_quotientShortComplex, hP, hQ⟩

/-- In `ModuleCat R`, Dickson torsion pairs coincide with Hom-orthogonal torsion theories. -/
theorem isDicksonTorsionPair_iff_torsionTheory_moduleCat
    {X Y : ObjectProperty (ModuleCat.{v} R)} :
    Abelian.IsDicksonTorsionPair X Y ↔ Abelian.TorsionTheory X Y := by
  refine ⟨Abelian.IsDicksonTorsionPair.torsionTheory, fun hXY ↦ ?_⟩
  have hXiso : X.IsClosedUnderIsomorphisms := by rw [← hXY.leftOrthogonal_eq]; infer_instance
  rw [← hXY.rightOrthogonal_eq]
  exact (Abelian.isDicksonTorsionPair_iff_torsionTheory_of_wellPowered.{v} X).mpr
    (hXY.rightOrthogonal_eq.symm ▸ hXY)

/-- Every torsion theory `(X, Y)` in `ModuleCat R` satisfies `extensionSubcategory X Y = ⊤`. -/
theorem extensionSubcategory_eq_top_of_torsionTheory
    {X Y : ObjectProperty (ModuleCat.{v} R)} (hXY : Abelian.TorsionTheory X Y) :
    extensionSubcategory X Y = ⊤ :=
  eq_top_iff.mpr fun M _ ↦
    (isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hXY).exists_shortExact M

/-- Characterization of ordinary torsion theories `(X, Y)` in `ModuleCat R` via zero
intersection, quotient and subobject closure, and canonical short exact sequences
(`X * Y = ⊤`). -/
theorem torsionTheory_iff_inf_eq_isZero_and_extensionSubcategory_eq_top
    (X Y : ObjectProperty (ModuleCat.{v} R)) :
    Abelian.TorsionTheory X Y ↔
      X ⊓ Y = IsZero ∧ X.IsClosedUnderQuotients ∧ Y.IsClosedUnderSubobjects ∧
        extensionSubcategory X Y = ⊤ := by
  constructor
  · intro hXY
    have := hXY.isTorsionClass; have := hXY.isTorsionFreeClass
    refine ⟨?_, inferInstance, inferInstance, extensionSubcategory_eq_top_of_torsionTheory hXY⟩
    ext M
    simp only [ObjectProperty.prop_inf_iff]
    exact ⟨fun ⟨hXM, hYM⟩ ↦ (IsZero.iff_id_eq_zero M).mpr ((hXY.torsion_iff M).mp hXM (𝟙 M) hYM),
      fun hZ ↦ ⟨X.prop_of_isZero hZ, Y.prop_of_isZero hZ⟩⟩
  · rintro ⟨hInf, hXquot, hYsub, hTop⟩
    have hom_zero : ∀ ⦃A B : ModuleCat.{v} R⦄ (φ : A ⟶ B), X A → Y B → φ = 0 := by
      intro A B φ hXA hYB
      have himZ : IsZero (Limits.image φ) := hInf ▸
        ⟨X.prop_of_epi (Limits.factorThruImage φ) hXA, Y.prop_of_mono (Limits.image.ι φ) hYB⟩
      rw [← Limits.image.fac φ, himZ.eq_of_src (Limits.image.ι φ) 0, comp_zero]
    have hD : Abelian.IsDicksonTorsionPair X Y :=
      ⟨inferInstance, inferInstance, hom_zero, fun M ↦ by
        have hM : extensionSubcategory X Y M := by rw [hTop]; trivial
        exact hM⟩
    exact hD.torsionTheory

/-- For an isomorphism-closed object property `S` on `ModuleCat R` and a morphism `φ`, the
categorical image `Limits.image φ` satisfies `S` if and only if `LinearMap.range φ.hom` does. -/
theorem moduleCat_image_mem_iff_range {S : ObjectProperty (ModuleCat.{v} R)}
    [S.IsClosedUnderIsomorphisms] {X Y : ModuleCat.{v} R} (φ : X ⟶ Y) :
    S (Limits.image φ) ↔ S (ModuleCat.of R (LinearMap.range φ.hom)) :=
  S.prop_iff_of_iso (ModuleCat.imageIsoRange φ)

end ModuleCatExtension

/-! ### Serre Torsion Theories and Heart Properties -/

section SerreTorsionTheory

variable {C : Type*} [Category* C] [Abelian C]

/-- For a Serre class `S` and a short exact sequence `0 ⟶ E.X₁ ⟶ E.X₂ ⟶ E.X₃ ⟶ 0`, if the
image of `E.f ≫ φ` belongs to `S` and `E.X₃` belongs to `S`, then `Limits.image φ ∈ S`. -/
theorem serre_image_of_shortExact {S : ObjectProperty C} [S.IsSerreClass]
    {E : ShortComplex C} (hE : E.ShortExact) {N : C} (φ : E.X₂ ⟶ N)
    (h₁ : S (Limits.image (E.f ≫ φ))) (h₃ : S E.X₃) :
    S (Limits.image φ) := by
  have := hE.mono_f; have := hE.epi_g
  let p : E.X₂ ⟶ Limits.image φ := Limits.factorThruImage φ
  let f : E.X₁ ⟶ Limits.image φ := E.f ≫ p
  have hf_im : S (Limits.image f) := by
    have hfac : f ≫ Limits.image.ι φ = E.f ≫ φ := by simp [f, p]
    let e : Limits.image f ≅ Limits.image (E.f ≫ φ) :=
      Limits.image.isoStrongEpiMono (Limits.factorThruImage f)
        (Limits.image.ι f ≫ Limits.image.ι φ) (by rw [← Category.assoc, Limits.image.fac, hfac])
    exact S.prop_of_iso e.symm h₁
  have hcok : S (cokernel (Limits.image.ι f)) := by
    let α : E.X₂ ⟶ cokernel (Limits.image.ι f) := p ≫ cokernel.π (Limits.image.ι f)
    have hα : E.f ≫ α = 0 := by
      dsimp [α]
      have hff : E.f ≫ p = Limits.factorThruImage f ≫ Limits.image.ι f := (Limits.image.fac f).symm
      rw [← Category.assoc, hff, Category.assoc, cokernel.condition, comp_zero]
    have : Epi α := by dsimp [α]; infer_instance
    obtain ⟨q, hq⟩ := CokernelCofork.IsColimit.desc' hE.gIsCokernel α hα
    have : Epi q := epi_of_epi_fac hq
    exact S.prop_of_epi q h₃
  have hse : (ShortComplex.mk (Limits.image.ι f) (cokernel.π (Limits.image.ι f))
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  exact S.prop_X₂_of_shortExact hse hf_im hcok

/-- A pair `(T, F)` of object properties in an abelian category `C` is an `S`-torsion theory
(a torsion theory connected by a Serre subcategory `S`, with heart `S`) if `S` is a Serre class
and `(T, F)` satisfies `(TT1)`–`(TT3)` with respect to categorical images landing in `S`. -/
def IsSerreTorsionTheory (S T F : ObjectProperty C) : Prop :=
  S.IsSerreClass ∧
    (∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → S (Limits.image φ)) ∧
    (∀ M : C, (∀ ⦃Y : C⦄ (φ : M ⟶ Y), F Y → S (Limits.image φ)) → T M) ∧
    (∀ M : C, (∀ ⦃X : C⦄ (φ : X ⟶ M), T X → S (Limits.image φ)) → F M)

/-- Definitional formula for `IsSerreTorsionTheory S T F`. -/
lemma isSerreTorsionTheory_def (S T F : ObjectProperty C) :
    IsSerreTorsionTheory S T F =
      (S.IsSerreClass ∧
        (∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → S (Limits.image φ)) ∧
        (∀ M : C, (∀ ⦃Y : C⦄ (φ : M ⟶ Y), F Y → S (Limits.image φ)) → T M) ∧
        (∀ M : C, (∀ ⦃X : C⦄ (φ : X ⟶ M), T X → S (Limits.image φ)) → F M)) := by
  unfold IsSerreTorsionTheory
  rfl

/-- Characterization of `IsSerreTorsionTheory S T F` via Serre-class heart and `(TT1)`–`(TT3)`. -/
@[simp, grind =]
theorem isSerreTorsionTheory_iff {S T F : ObjectProperty C} :
    IsSerreTorsionTheory S T F ↔
      S.IsSerreClass ∧
        (∀ ⦃X Y : C⦄ (φ : X ⟶ Y), T X → F Y → S (Limits.image φ)) ∧
        (∀ M : C, (∀ ⦃Y : C⦄ (φ : M ⟶ Y), F Y → S (Limits.image φ)) → T M) ∧
        (∀ M : C, (∀ ⦃X : C⦄ (φ : X ⟶ M), T X → S (Limits.image φ)) → F M) := Iff.rfl

/-- In `ModuleCat R`, `IsSerreTorsionTheory S T F` is equivalent to the range formulation
`ModuleCat.of R (LinearMap.range φ.hom) ∈ S` for `(TT1)`–`(TT3)`. -/
theorem isSerreTorsionTheory_moduleCat_iff_range {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} :
    IsSerreTorsionTheory S T F ↔
      S.IsSerreClass ∧
        (∀ ⦃X Y : ModuleCat.{v} R⦄ (φ : X ⟶ Y), T X → F Y →
          S (ModuleCat.of R (LinearMap.range φ.hom))) ∧
        (∀ M : ModuleCat.{v} R,
          (∀ ⦃Y : ModuleCat.{v} R⦄ (φ : M ⟶ Y), F Y →
            S (ModuleCat.of R (LinearMap.range φ.hom))) → T M) ∧
        (∀ M : ModuleCat.{v} R,
          (∀ ⦃X : ModuleCat.{v} R⦄ (φ : X ⟶ M), T X →
            S (ModuleCat.of R (LinearMap.range φ.hom))) → F M) := by
  rw [isSerreTorsionTheory_iff]
  constructor
  · rintro ⟨hS, h1, h2, h3⟩
    refine ⟨hS, fun X Y φ hX hY ↦ (moduleCat_image_mem_iff_range φ).mp (h1 φ hX hY),
      fun M hM ↦ h2 M fun Y φ hY ↦ (moduleCat_image_mem_iff_range φ).mpr (hM φ hY),
      fun M hM ↦ h3 M fun X φ hX ↦ (moduleCat_image_mem_iff_range φ).mpr (hM φ hX)⟩
  · rintro ⟨hS, h1, h2, h3⟩
    refine ⟨hS, fun X Y φ hX hY ↦ (moduleCat_image_mem_iff_range φ).mpr (h1 φ hX hY),
      fun M hM ↦ h2 M fun Y φ hY ↦ (moduleCat_image_mem_iff_range φ).mp (hM φ hY),
      fun M hM ↦ h3 M fun X φ hX ↦ (moduleCat_image_mem_iff_range φ).mp (hM φ hX)⟩

namespace IsSerreTorsionTheory

/-- The heart `S` of an `S`-torsion theory `(T, F)` is a Serre class. -/
theorem isSerreClass {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    S.IsSerreClass := hTF.1

/-- Condition `(TT1)`: every morphism `φ : X ⟶ Y` with `T X` and `F Y` has image in `S`. -/
theorem image_mem {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) {X Y : C}
    (φ : X ⟶ Y) (hX : T X) (hY : F Y) :
    S (Limits.image φ) := hTF.2.1 φ hX hY

/-- Condition `(TT2)`: if every morphism out of `M` into `F` has image in `S`, then `T M`. -/
theorem mem_left_of_forall_image {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    {M : C} (h : ∀ ⦃Y : C⦄ (φ : M ⟶ Y), F Y → S (Limits.image φ)) :
    T M := hTF.2.2.1 M h

/-- Condition `(TT3)`: if every morphism from `T` into `M` has image in `S`, then `F M`. -/
theorem mem_right_of_forall_image {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F)
    {M : C} (h : ∀ ⦃X : C⦄ (φ : X ⟶ M), T X → S (Limits.image φ)) :
    F M := hTF.2.2.2 M h

/-- The heart `S` is contained in the `S`-torsion part `T`. -/
theorem le_left {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) : S ≤ T := by
  have := hTF.isSerreClass
  exact fun _ hSM ↦ hTF.mem_left_of_forall_image fun _ φ _ ↦
    S.prop_of_epi (Limits.factorThruImage φ) hSM

/-- The heart `S` is contained in the `S`-torsion-free part `F`. -/
theorem le_right {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) : S ≤ F := by
  have := hTF.isSerreClass
  exact fun _ hSM ↦ hTF.mem_right_of_forall_image fun _ φ _ ↦
    S.prop_of_mono (Limits.image.ι φ) hSM

/-- The `S`-torsion part `T` contains a zero object. -/
theorem containsZero_left {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    T.ContainsZero := by
  have := hTF.isSerreClass
  obtain ⟨Z, hZ, hSZ⟩ := S.exists_prop_of_containsZero
  exact ⟨⟨Z, hZ, hTF.le_left Z hSZ⟩⟩

/-- The `S`-torsion-free part `F` contains a zero object. -/
theorem containsZero_right {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    F.ContainsZero := by
  have := hTF.isSerreClass
  obtain ⟨Z, hZ, hSZ⟩ := S.exists_prop_of_containsZero
  exact ⟨⟨Z, hZ, hTF.le_right Z hSZ⟩⟩

/-- The `S`-torsion part `T` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_left {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    T.IsClosedUnderIsomorphisms := by
  have := hTF.isSerreClass
  refine ⟨fun {X X'} e hTX ↦ hTF.mem_left_of_forall_image fun Y φ hFY ↦ ?_⟩
  exact S.prop_of_iso (asIso (Limits.image.preComp e.hom φ)) (hTF.image_mem (e.hom ≫ φ) hTX hFY)

/-- The `S`-torsion-free part `F` is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_right {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    F.IsClosedUnderIsomorphisms := by
  have := hTF.isSerreClass
  refine ⟨fun {Y Y'} e hFY ↦ hTF.mem_right_of_forall_image fun X φ hTX ↦ ?_⟩
  exact S.prop_of_iso (Limits.image.compIso φ e.inv).symm (hTF.image_mem (φ ≫ e.inv) hTX hFY)

/-- Opposite-category duality for `S`-torsion theories: `(F.op, T.op)` is an `S.op`-torsion
theory in `Cᵒᵖ`. -/
theorem op {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    IsSerreTorsionTheory S.op F.op T.op := by
  have := hTF.isSerreClass
  refine ⟨{}, fun _ _ φ hFX hTY ↦ ?_,
    fun _ hM ↦ hTF.mem_right_of_forall_image fun _ φ hTX ↦
      S.prop_of_iso (imageOpUnop φ) (hM φ.op hTX),
    fun _ hM ↦ hTF.mem_left_of_forall_image fun _ φ hFY ↦
      S.prop_of_iso (imageOpUnop φ) (hM φ.op hFY)⟩
  change S (Limits.image φ).unop
  exact S.prop_of_iso (imageUnopUnop φ).symm (hTF.image_mem φ.unop hTY hFX)

/-- Un-opposite duality for `S`-torsion theories: `(F.unop, T.unop)` is an `S.unop`-torsion
theory in `C`. -/
theorem unop {S T F : ObjectProperty Cᵒᵖ} (hTF : IsSerreTorsionTheory S T F) :
    IsSerreTorsionTheory S.unop F.unop T.unop := by
  have := hTF.isSerreClass
  refine ⟨{}, fun _ _ φ hFX hTY ↦ ?_,
    fun _ hM ↦ hTF.mem_right_of_forall_image fun _ φ hTX ↦
      S.prop_of_iso (imageUnopOp φ) (hM φ.unop hTX),
    fun _ hM ↦ hTF.mem_left_of_forall_image fun _ φ hFY ↦
      S.prop_of_iso (imageUnopOp φ) (hM φ.unop hFY)⟩
  change S (Opposite.op (Limits.image φ))
  exact S.prop_of_iso (imageOpOp φ).symm (hTF.image_mem φ.op hTY hFX)

/-- The intersection `T ⊓ F` of an `S`-torsion theory `(T, F)` equals its heart `S`. -/
theorem inf_eq_heart {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    T ⊓ F = S := by
  have := hTF.isSerreClass
  exact le_antisymm
    (fun M ⟨hTM, hFM⟩ ↦ S.prop_of_iso (Limits.imageMonoIsoSource (𝟙 M))
      (hTF.image_mem (𝟙 M) hTM hFM))
    (le_inf hTF.le_left hTF.le_right)

/-- For an `S`-torsion theory `(T, F)`, `T ⊓ S = S`. -/
theorem left_inf_heart {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    T ⊓ S = S := inf_eq_right.mpr hTF.le_left

/-- For an `S`-torsion theory `(T, F)`, `S ⊓ F = S`. -/
theorem heart_inf_right {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    S ⊓ F = S := inf_eq_left.mpr hTF.le_right

/-- Every `S`-torsion theory `(T, F)` is right `S`-extension-closed:
`extensionSubcategory T S = T`. -/
theorem extensionSubcategory_heart_right {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    extensionSubcategory T S = T := by
  have := hTF.isSerreClass
  refine le_antisymm ?_ (le_extensionSubcategory_left T S)
  rintro M ⟨E, rfl, hE, hTE, hSE⟩
  exact hTF.mem_left_of_forall_image fun Y φ hFY ↦
    serre_image_of_shortExact hE φ (hTF.image_mem (E.f ≫ φ) hTE hFY) hSE

/-- Every `S`-torsion theory `(T, F)` is left `S`-extension-closed:
`extensionSubcategory S F = F`. -/
theorem extensionSubcategory_heart_left {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    extensionSubcategory S F = F := by
  have := hTF.isSerreClass
  refine le_antisymm ?_ (le_extensionSubcategory_right S F)
  rintro M ⟨E, rfl, hE, hSE, hFE⟩
  have hOpMem : extensionSubcategory F.op S.op (Opposite.op E.X₂) := ⟨E.op, rfl, hE.op, hFE, hSE⟩
  have hFOp : F.op (Opposite.op E.X₂) := hTF.op.extensionSubcategory_heart_right ▸ hOpMem
  exact hFOp

/-- For an `S`-torsion theory `(T, F)`,
`extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) ≤ T`. -/
theorem left_canonical_le {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) ≤ T :=
  (extensionSubcategory_mono inf_le_left inf_le_right).trans hTF.extensionSubcategory_heart_right.le

/-- For an `S`-torsion theory `(T, F)`,
`extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) ≤ F`. -/
theorem right_canonical_le {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) ≤ F :=
  (extensionSubcategory_mono inf_le_left inf_le_right).trans hTF.extensionSubcategory_heart_left.le

end IsSerreTorsionTheory

/-- Every morphism from `X ∈ T` to `Y ∈ F` in a `ModuleCat` `S`-torsion theory has range in `S`
(helper for working with `LinearMap.range`). -/
theorem IsSerreTorsionTheory.moduleCat_range_mem {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F)
    {X Y : ModuleCat.{v} R} (φ : X ⟶ Y) (hX : T X) (hY : F Y) :
    S (ModuleCat.of R (LinearMap.range φ.hom)) := by
  have := hTF.isSerreClass
  exact (moduleCat_image_mem_iff_range φ).mp (hTF.image_mem φ hX hY)

end SerreTorsionTheory

end Papers.arxiv_2405_14152
