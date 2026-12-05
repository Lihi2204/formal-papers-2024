module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrés Chacón, María Camila Ramírez, and
Armando Reyes, "Maps between schematic semi-graded rings", arXiv:2401.15631 (v1, staged source
dated 2024-01-28), https://arxiv.org/abs/2401.15631. Original paper copyright (c) 2024 Andrés
Chacón, María Camila Ramírez, and Armando Reyes, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Non-Commutative Space Morphisms, Closed Immersions, and Adjoint Triples

This module formalizes morphisms between non-commutative spaces in the sense of Smith
(S. P. Smith, *Maps between non-commutative spaces*, Trans. Amer. Math. Soc. **356** (2004),
2927–2944, and *Corrigendum to "Maps between non-commutative spaces"*, Trans. Amer. Math. Soc.
**368** (2016), 8295–8302), as used in Andrés Chacón, María Camila Ramírez, and Armando Reyes,
*Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`).

In Rosenberg–Van den Bergh–Smith non-commutative algebraic geometry, a non-commutative space `X` is
represented by its category of quasi-coherent modules `𝒳 = Mod X`, and a morphism `g : Y → X` of
spaces is given by an adjoint pair `(g^*, g_*)` with direct image `g_* : 𝒴 ⥤ 𝒳` and left-adjoint
inverse image `g^* : 𝒳 ⥤ 𝒴` (`g^* ⊣ g_*`):

- **Space morphisms (`SpaceMap`)**: bundles `pullback : 𝒳 ⥤ 𝒴`, `pushforward : 𝒴 ⥤ 𝒳`, and
  `adj : pullback ⊣ pushforward`, equipped with identity (`SpaceMap.id`), categorical composition
  (`SpaceMap.comp`), equivalence transport (`SpaceMap.ofEquivalence`, `SpaceMap.congrEquiv`), and
  the affine predicate `SpaceMap.IsAffine` requiring `g_*` to be faithful and admit a right adjoint.
- **Subquotient-closed essential images (`IsClosedSubquotientImage`)**: expresses that the essential
  image `F.essImage` of a functor `F : 𝒴 ⥤ 𝒳` is closed under subobjects (sources of monomorphisms)
  and quotients (targets of epimorphisms), together with invariance under natural isomorphism and
  under pre- and post-composition with categorical equivalences.
- **Closed immersions (`SpaceMap.IsClosedImmersion`)**: requires `g` to be affine, `g_*` to be full
  (hence fully faithful, per Smith's 2016 corrigendum and Lemma 3.12 of `arXiv:2401.15631v1`), and
  `g_*` to have subquotient-closed essential image; invariant under equivalence conjugation
  (`SpaceMap.isClosedImmersion_congrEquiv_iff`) and closed under composition.
- **Adjoint triples (`AdjointTriple`)**: bundles functors `(i^*, i_*, i^!)` with adjunctions
  `i^* ⊣ i_* ⊣ i^!`, projecting to `SpaceMap` via `AdjointTriple.toSpaceMap`, simplifying closed
  immersions to `i_*.Full ∧ i_*.Faithful ∧ IsClosedSubquotientImage i_*`
  (`AdjointTriple.isClosedImmersion_iff`), and transporting across equivalences via
  `AdjointTriple.congrEquiv` (`AdjointTriple.isClosedImmersion_congrEquiv_iff`).

## Main declarations

- `Papers.«arxiv-2401.15631».SpaceMap`, `SpaceMap.id`, `SpaceMap.comp`, `SpaceMap.ofEquivalence`,
  `SpaceMap.congrEquiv`: morphisms between non-commutative spaces and their categorical
  constructors.
- `Papers.«arxiv-2401.15631».SpaceMap.IsAffine`, `SpaceMap.isAffine_iff`,
  `SpaceMap.isAffine_congrEquiv_iff`: affine space morphisms and equivalence invariance.
- `Papers.«arxiv-2401.15631».IsClosedSubquotientImage`, `isClosedSubquotientImage_iff`,
  `IsClosedSubquotientImage.of_natIso`, `isClosedSubquotientImage_congr`,
  `isClosedSubquotientImage_essSurj_comp_iff`, `isClosedSubquotientImage_comp_isEquivalence_iff`,
  `isClosedSubquotientImage_comp_equivalence_iff`: closure of a functor's essential image under
  subobjects and quotients and its invariance under natural isomorphisms and categorical
  equivalences.
- `Papers.«arxiv-2401.15631».SpaceMap.IsClosedImmersion`, `SpaceMap.isClosedImmersion_iff`,
  `SpaceMap.isClosedImmersion_congrEquiv_iff`: closed immersions of non-commutative spaces and
  their invariance under categorical equivalences.
- `Papers.«arxiv-2401.15631».AdjointTriple`, `AdjointTriple.toSpaceMap`,
  `AdjointTriple.IsClosedImmersion`, `AdjointTriple.isClosedImmersion_iff`,
  `AdjointTriple.congrEquiv`, `AdjointTriple.isClosedImmersion_congrEquiv_iff`,
  `AdjointTriple.id`, `AdjointTriple.isClosedImmersion_id`: adjoint triples `(i^*, i_*, i^!)` and
  their closed-immersion characterization.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.15631v1`):

- Section 1 (lines 108–109, Smith's space maps, affine maps, and closed immersions):
  `SpaceMap`, `SpaceMap.IsAffine`, `IsClosedSubquotientImage`, `SpaceMap.IsClosedImmersion`.
- Section 3, Lemma 3.12 (`\label{Prop adjoint_and_fully}`), Theorem 3.14
  (`\label{Smith2003Theorem3.2Generalization}`, lines 373–378 and 411–420), and Corollary 3.15
  (`\label{Smith2003Theorem3.2}`, lines 424–429): `AdjointTriple`,
  `AdjointTriple.IsClosedImmersion`, `AdjointTriple.isClosedImmersion_iff`,
  `AdjointTriple.congrEquiv`, `AdjointTriple.isClosedImmersion_congrEquiv_iff`.

Note: Section 1 (line 108) summarizes Smith's 2003 prose characterization while explicitly citing
both `Smith2003` and `Smith2016` (where Smith added full faithfulness of `g_*` to the definition
of closed immersion) and proving full faithfulness of `i_*` in Lemma 3.12
(`\label{Prop adjoint_and_fully}`) as part of Theorem 3.14
(`\label{Smith2003Theorem3.2Generalization}`, line 415); `SpaceMap.IsClosedImmersion` includes
`g.pushforward.Full` accordingly.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Papers.arxiv_2401_15631

open CategoryTheory

/-! ### 1. Subquotient closure of a functor's essential image -/

section SubquotientImage

variable {𝒴 : Type u₁} [Category.{v₁} 𝒴] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- The essential image of a functor `F : 𝒴 ⥤ 𝒳` is closed under subobjects and quotients if every
monomorphism into an object of `F.essImage` has domain in `F.essImage` and every epimorphism out of
an object of `F.essImage` has codomain in `F.essImage`. -/
def IsClosedSubquotientImage (F : 𝒴 ⥤ 𝒳) : Prop :=
  (∀ ⦃S M : 𝒳⦄ (μ : S ⟶ M) [Mono μ], F.essImage M → F.essImage S) ∧
    (∀ ⦃M P : 𝒳⦄ (ε : M ⟶ P) [Epi ε], F.essImage M → F.essImage P)

/-- Definitional expansion of `IsClosedSubquotientImage`. -/
theorem isClosedSubquotientImage_def (F : 𝒴 ⥤ 𝒳) :
    IsClosedSubquotientImage F =
      ((∀ ⦃S M : 𝒳⦄ (μ : S ⟶ M) [Mono μ], F.essImage M → F.essImage S) ∧
        (∀ ⦃M P : 𝒳⦄ (ε : M ⟶ P) [Epi ε], F.essImage M → F.essImage P)) :=
  rfl

@[simp, grind =]
theorem isClosedSubquotientImage_iff (F : 𝒴 ⥤ 𝒳) :
    IsClosedSubquotientImage F ↔
      (∀ ⦃S M : 𝒳⦄ (μ : S ⟶ M) [Mono μ], F.essImage M → F.essImage S) ∧
        (∀ ⦃M P : 𝒳⦄ (ε : M ⟶ P) [Epi ε], F.essImage M → F.essImage P) :=
  Iff.rfl

/-- Closure of the essential image under subobjects: if `μ : S ⟶ M` is a monomorphism and `M` lies
in `F.essImage`, then `S` lies in `F.essImage`. -/
theorem IsClosedSubquotientImage.of_mono {F : 𝒴 ⥤ 𝒳} (hF : IsClosedSubquotientImage F)
    {S M : 𝒳} (μ : S ⟶ M) [Mono μ] (hM : F.essImage M) : F.essImage S :=
  hF.1 μ hM

/-- Closure of the essential image under quotients: if `ε : M ⟶ P` is an epimorphism and `M` lies
in `F.essImage`, then `P` lies in `F.essImage`. -/
theorem IsClosedSubquotientImage.of_epi {F : 𝒴 ⥤ 𝒳} (hF : IsClosedSubquotientImage F)
    {M P : 𝒳} (ε : M ⟶ P) [Epi ε] (hM : F.essImage M) : F.essImage P :=
  hF.2 ε hM

/-- Any essentially surjective functor has subquotient-closed essential image. -/
theorem isClosedSubquotientImage_of_essSurj (F : 𝒴 ⥤ 𝒳) [F.EssSurj] :
    IsClosedSubquotientImage F :=
  ⟨fun _ _ _ _ _ ↦ Functor.EssSurj.mem_essImage F _,
    fun _ _ _ _ _ ↦ Functor.EssSurj.mem_essImage F _⟩

/-- The identity functor on any category has subquotient-closed essential image.
Tagged `@[simp high]` so it simplifies before `isClosedSubquotientImage_iff` expands. -/
@[simp high]
theorem isClosedSubquotientImage_id (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    IsClosedSubquotientImage (𝟭 𝒳) :=
  isClosedSubquotientImage_of_essSurj (𝟭 𝒳)

/-- The forward functor of any categorical equivalence has subquotient-closed essential image. -/
theorem isClosedSubquotientImage_equivalence_functor (e : 𝒴 ≌ 𝒳) :
    IsClosedSubquotientImage e.functor :=
  isClosedSubquotientImage_of_essSurj e.functor

/-- Subquotient closure of the essential image is invariant under natural isomorphism. -/
theorem IsClosedSubquotientImage.of_natIso {F F' : 𝒴 ⥤ 𝒳}
    (hF : IsClosedSubquotientImage F) (e : F ≅ F') : IsClosedSubquotientImage F' := by
  simpa only [isClosedSubquotientImage_iff, ← Functor.essImage_eq_of_natIso e] using hF

/-- Naturally isomorphic functors have the same subquotient-closure property on their essential
images. -/
theorem isClosedSubquotientImage_congr {F F' : 𝒴 ⥤ 𝒳} (e : F ≅ F') :
    IsClosedSubquotientImage F ↔ IsClosedSubquotientImage F' :=
  ⟨fun hF ↦ hF.of_natIso e, fun hF' ↦ hF'.of_natIso e.symm⟩

/-- Precomposing with an essentially surjective functor preserves and reflects
`IsClosedSubquotientImage`. Tagged `@[simp high]` so it simplifies before
`isClosedSubquotientImage_iff` expands the conjunction. -/
@[simp high]
theorem isClosedSubquotientImage_essSurj_comp_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    (L : 𝒴' ⥤ 𝒴) [L.EssSurj] (F : 𝒴 ⥤ 𝒳) :
    IsClosedSubquotientImage (L ⋙ F) ↔ IsClosedSubquotientImage F := by
  simp only [isClosedSubquotientImage_iff, Functor.essImage_comp_of_essSurj]

/-- Precomposing with the functor of an equivalence `e𝒴 : 𝒴' ≌ 𝒴` preserves and reflects
`IsClosedSubquotientImage`. -/
theorem isClosedSubquotientImage_equivalence_functor_comp_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    (e𝒴 : 𝒴' ≌ 𝒴) (F : 𝒴 ⥤ 𝒳) :
    IsClosedSubquotientImage (e𝒴.functor ⋙ F) ↔ IsClosedSubquotientImage F :=
  isClosedSubquotientImage_essSurj_comp_iff e𝒴.functor F

/-- Precomposing with the inverse of an equivalence `e𝒴 : 𝒴 ≌ 𝒴'` preserves and reflects
`IsClosedSubquotientImage`. -/
theorem isClosedSubquotientImage_equivalence_inverse_comp_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    (e𝒴 : 𝒴 ≌ 𝒴') (F : 𝒴 ⥤ 𝒳) :
    IsClosedSubquotientImage (e𝒴.inverse ⋙ F) ↔ IsClosedSubquotientImage F :=
  isClosedSubquotientImage_essSurj_comp_iff e𝒴.inverse F

private lemma essImage_comp_isEquivalence_iff {𝒳' : Type u₃} [Category.{v₃} 𝒳']
    (F : 𝒴 ⥤ 𝒳) (G : 𝒳 ⥤ 𝒳') [G.IsEquivalence] (X' : 𝒳') :
    (F ⋙ G).essImage X' ↔ F.essImage (G.inv.obj X') where
  mp := fun ⟨Y, ⟨α⟩⟩ ↦
    ⟨Y, ⟨G.asEquivalence.unitIso.app (F.obj Y) ≪≫ G.inv.mapIso α⟩⟩
  mpr := fun ⟨Y, ⟨β⟩⟩ ↦
    ⟨Y, ⟨G.mapIso β ≪≫ G.asEquivalence.counitIso.app X'⟩⟩

/-- Postcomposing a functor with an equivalence of categories preserves
`IsClosedSubquotientImage`. -/
theorem IsClosedSubquotientImage.comp_isEquivalence {𝒳' : Type u₃} [Category.{v₃} 𝒳']
    {F : 𝒴 ⥤ 𝒳} (hF : IsClosedSubquotientImage F) (G : 𝒳 ⥤ 𝒳') [G.IsEquivalence] :
    IsClosedSubquotientImage (F ⋙ G) := by
  refine ⟨fun S' M' μ' _ hM' ↦ ?_, fun M' P' ε' _ hM' ↦ ?_⟩
  · rw [essImage_comp_isEquivalence_iff] at hM' ⊢
    exact hF.of_mono (G.inv.map μ') hM'
  · rw [essImage_comp_isEquivalence_iff] at hM' ⊢
    exact hF.of_epi (G.inv.map ε') hM'

/-- Postcomposing with a functor that is an equivalence preserves and reflects
`IsClosedSubquotientImage`. Tagged `@[simp high]` so it simplifies before
`isClosedSubquotientImage_iff` expands the conjunction. -/
@[simp high]
theorem isClosedSubquotientImage_comp_isEquivalence_iff {𝒳' : Type u₃} [Category.{v₃} 𝒳']
    (F : 𝒴 ⥤ 𝒳) (G : 𝒳 ⥤ 𝒳') [G.IsEquivalence] :
    IsClosedSubquotientImage (F ⋙ G) ↔ IsClosedSubquotientImage F where
  mp hFG := by
    let cancelIso : (F ⋙ G) ⋙ G.inv ≅ F :=
      Functor.associator F G G.inv ≪≫
        Functor.isoWhiskerLeft F G.asEquivalence.unitIso.symm ≪≫ F.rightUnitor
    exact (hFG.comp_isEquivalence G.inv).of_natIso cancelIso
  mpr hF := hF.comp_isEquivalence G

/-- Postcomposing with the functor of an equivalence `e𝒳 : 𝒳 ≌ 𝒳'` preserves and reflects
`IsClosedSubquotientImage`. -/
theorem isClosedSubquotientImage_comp_equivalence_iff {𝒳' : Type u₃} [Category.{v₃} 𝒳']
    (F : 𝒴 ⥤ 𝒳) (e𝒳 : 𝒳 ≌ 𝒳') :
    IsClosedSubquotientImage (F ⋙ e𝒳.functor) ↔ IsClosedSubquotientImage F :=
  isClosedSubquotientImage_comp_isEquivalence_iff F e𝒳.functor

/-- Postcomposing with the inverse of an equivalence `e𝒳 : 𝒳' ≌ 𝒳` preserves and reflects
`IsClosedSubquotientImage`. -/
theorem isClosedSubquotientImage_comp_equivalence_inverse_iff {𝒳' : Type u₃} [Category.{v₃} 𝒳']
    (F : 𝒴 ⥤ 𝒳) (e𝒳 : 𝒳' ≌ 𝒳) :
    IsClosedSubquotientImage (F ⋙ e𝒳.inverse) ↔ IsClosedSubquotientImage F :=
  isClosedSubquotientImage_comp_isEquivalence_iff F e𝒳.inverse

/-- Conjugating a functor `F : 𝒴 ⥤ 𝒳` by categorical equivalences `e𝒴 : 𝒴' ≌ 𝒴` and
`e𝒳 : 𝒳 ≌ 𝒳'` preserves and reflects `IsClosedSubquotientImage`. -/
theorem isClosedSubquotientImage_equivalence_comp_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (F : 𝒴 ⥤ 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    IsClosedSubquotientImage (e𝒴.functor ⋙ F ⋙ e𝒳.functor) ↔ IsClosedSubquotientImage F := by
  simp

/-- If `F : 𝒵 ⥤ 𝒴` and `G : 𝒴 ⥤ 𝒳` have subquotient-closed essential images and `G` is fully
faithful, then `F ⋙ G` has subquotient-closed essential image. -/
theorem IsClosedSubquotientImage.comp_of_full_faithful {𝒵 : Type u₃} [Category.{v₃} 𝒵]
    {F : 𝒵 ⥤ 𝒴} {G : 𝒴 ⥤ 𝒳} (hF : IsClosedSubquotientImage F)
    (hG : IsClosedSubquotientImage G) [G.Full] [G.Faithful] :
    IsClosedSubquotientImage (F ⋙ G) := by
  refine ⟨fun S M μ _ ⟨Z, ⟨eM⟩⟩ ↦ ?_, fun M P ε _ ⟨Z, ⟨eM⟩⟩ ↦ ?_⟩
  · obtain ⟨Y, ⟨eS⟩⟩ := hG.of_mono μ ⟨F.obj Z, ⟨eM⟩⟩
    let μ' : G.obj Y ⟶ G.obj (F.obj Z) := eS.hom ≫ μ ≫ eM.inv
    have hμ' : Mono (G.map (G.preimage μ')) := by
      rw [G.map_preimage]
      exact mono_comp eS.hom (μ ≫ eM.inv)
    have : Mono (G.preimage μ') := G.mono_of_mono_map hμ'
    obtain ⟨Z', ⟨eY⟩⟩ := hF.of_mono (G.preimage μ') (F.obj_mem_essImage Z)
    exact ⟨Z', ⟨G.mapIso eY ≪≫ eS⟩⟩
  · obtain ⟨Y, ⟨eP⟩⟩ := hG.of_epi ε ⟨F.obj Z, ⟨eM⟩⟩
    let ε' : G.obj (F.obj Z) ⟶ G.obj Y := eM.hom ≫ ε ≫ eP.inv
    have hε' : Epi (G.map (G.preimage ε')) := by
      rw [G.map_preimage]
      exact epi_comp eM.hom (ε ≫ eP.inv)
    have : Epi (G.preimage ε') := G.epi_of_epi_map hε'
    obtain ⟨Z', ⟨eY⟩⟩ := hF.of_epi (G.preimage ε') (F.obj_mem_essImage Z)
    exact ⟨Z', ⟨G.mapIso eY ≪≫ eP⟩⟩

end SubquotientImage

/-! ### 2. Non-commutative space morphisms, affine maps, and closed immersions -/

/-- A morphism `g : 𝒴 → 𝒳` of non-commutative spaces in the sense of Smith, represented on their
module categories by a pullback (inverse image) functor `g^* : 𝒳 ⥤ 𝒴`, a pushforward (direct
image) functor `g_* : 𝒴 ⥤ 𝒳`, and an adjunction `g^* ⊣ g_*`. -/
structure SpaceMap (𝒴 : Type u₁) [Category.{v₁} 𝒴] (𝒳 : Type u₂) [Category.{v₂} 𝒳] where
  /-- The pullback (inverse image) functor `g^* : 𝒳 ⥤ 𝒴`. -/
  pullback : 𝒳 ⥤ 𝒴
  /-- The pushforward (direct image) functor `g_* : 𝒴 ⥤ 𝒳`. -/
  pushforward : 𝒴 ⥤ 𝒳
  /-- The defining adjunction `g^* ⊣ g_*`. -/
  adj : pullback ⊣ pushforward

namespace SpaceMap

section Basic

variable {𝒴 : Type u₁} [Category.{v₁} 𝒴] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- The pullback functor of a space morphism is a left adjoint (`g^* ⊣ g_*`). -/
instance instIsLeftAdjointPullback (g : SpaceMap 𝒴 𝒳) : g.pullback.IsLeftAdjoint :=
  g.adj.isLeftAdjoint

/-- The pushforward functor of a space morphism is a right adjoint (`g^* ⊣ g_*`). -/
instance instIsRightAdjointPushforward (g : SpaceMap 𝒴 𝒳) : g.pushforward.IsRightAdjoint :=
  g.adj.isRightAdjoint

/-- The identity non-commutative space morphism on a category `𝒳`. -/
def id (𝒳 : Type u₁) [Category.{v₁} 𝒳] : SpaceMap 𝒳 𝒳 where
  pullback := 𝟭 𝒳
  pushforward := 𝟭 𝒳
  adj := Adjunction.id

/-- Default space endomorphism on `𝒳`, given by `SpaceMap.id 𝒳`. -/
instance instInhabited (𝒳 : Type u₁) [Category.{v₁} 𝒳] : Inhabited (SpaceMap 𝒳 𝒳) :=
  ⟨SpaceMap.id 𝒳⟩

@[simp]
theorem id_pullback (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (SpaceMap.id 𝒳).pullback = 𝟭 𝒳 :=
  rfl

@[simp]
theorem id_pushforward (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (SpaceMap.id 𝒳).pushforward = 𝟭 𝒳 :=
  rfl

@[simp]
theorem id_adj (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (SpaceMap.id 𝒳).adj = Adjunction.id :=
  rfl

/-- Composition of non-commutative space morphisms `f : 𝒵 → 𝒴` and `g : 𝒴 → 𝒳`, with pullback
`g.pullback ⋙ f.pullback` and pushforward `f.pushforward ⋙ g.pushforward`. -/
def comp {𝒵 : Type u₃} [Category.{v₃} 𝒵] (f : SpaceMap 𝒵 𝒴) (g : SpaceMap 𝒴 𝒳) :
    SpaceMap 𝒵 𝒳 where
  pullback := g.pullback ⋙ f.pullback
  pushforward := f.pushforward ⋙ g.pushforward
  adj := g.adj.comp f.adj

@[simp]
theorem comp_pullback {𝒵 : Type u₃} [Category.{v₃} 𝒵] (f : SpaceMap 𝒵 𝒴) (g : SpaceMap 𝒴 𝒳) :
    (f.comp g).pullback = g.pullback ⋙ f.pullback :=
  rfl

@[simp]
theorem comp_pushforward {𝒵 : Type u₃} [Category.{v₃} 𝒵] (f : SpaceMap 𝒵 𝒴) (g : SpaceMap 𝒴 𝒳) :
    (f.comp g).pushforward = f.pushforward ⋙ g.pushforward :=
  rfl

@[simp]
theorem comp_adj {𝒵 : Type u₃} [Category.{v₃} 𝒵] (f : SpaceMap 𝒵 𝒴) (g : SpaceMap 𝒴 𝒳) :
    (f.comp g).adj = g.adj.comp f.adj :=
  rfl

/-- A categorical equivalence `e : 𝒴 ≌ 𝒳` induces a space morphism with pullback `e.inverse` and
pushforward `e.functor`. -/
def ofEquivalence (e : 𝒴 ≌ 𝒳) : SpaceMap 𝒴 𝒳 where
  pullback := e.inverse
  pushforward := e.functor
  adj := e.symm.toAdjunction

@[simp]
theorem ofEquivalence_pullback (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).pullback = e.inverse :=
  rfl

@[simp]
theorem ofEquivalence_pushforward (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).pushforward = e.functor :=
  rfl

@[simp]
theorem ofEquivalence_adj (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).adj = e.symm.toAdjunction :=
  rfl

/-- Transport a space morphism `g : SpaceMap 𝒴 𝒳` across categorical equivalences `e𝒴 : 𝒴' ≌ 𝒴`
and `e𝒳 : 𝒳 ≌ 𝒳'`. -/
def congrEquiv {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (g : SpaceMap 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') : SpaceMap 𝒴' 𝒳' where
  pullback := e𝒳.inverse ⋙ g.pullback ⋙ e𝒴.inverse
  pushforward := e𝒴.functor ⋙ g.pushforward ⋙ e𝒳.functor
  adj := (e𝒳.symm.toAdjunction.comp (g.adj.comp e𝒴.symm.toAdjunction)).ofNatIsoRight
    (Functor.associator _ _ _)

@[simp]
theorem congrEquiv_pullback {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (g : SpaceMap 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (g.congrEquiv e𝒴 e𝒳).pullback = e𝒳.inverse ⋙ g.pullback ⋙ e𝒴.inverse :=
  rfl

@[simp]
theorem congrEquiv_pushforward {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (g : SpaceMap 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (g.congrEquiv e𝒴 e𝒳).pushforward = e𝒴.functor ⋙ g.pushforward ⋙ e𝒳.functor :=
  rfl

@[simp]
theorem congrEquiv_adj {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (g : SpaceMap 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (g.congrEquiv e𝒴 e𝒳).adj =
      (e𝒳.symm.toAdjunction.comp (g.adj.comp e𝒴.symm.toAdjunction)).ofNatIsoRight
        (Functor.associator _ _ _) :=
  rfl

/-! ### 3. Affine space morphisms -/

/-- A non-commutative space morphism `g : 𝒴 → 𝒳` is *affine* if its pushforward functor `g_*` is
faithful and admits a right adjoint `g^!` (`g_* ⊣ g^!`). -/
def IsAffine (g : SpaceMap 𝒴 𝒳) : Prop :=
  g.pushforward.Faithful ∧ g.pushforward.IsLeftAdjoint

/-- Definitional expansion of `SpaceMap.IsAffine`. -/
theorem isAffine_def (g : SpaceMap 𝒴 𝒳) :
    g.IsAffine = (g.pushforward.Faithful ∧ g.pushforward.IsLeftAdjoint) :=
  rfl

@[simp, grind =]
theorem isAffine_iff (g : SpaceMap 𝒴 𝒳) :
    g.IsAffine ↔ g.pushforward.Faithful ∧ g.pushforward.IsLeftAdjoint :=
  Iff.rfl

/-- The pushforward functor of an affine space morphism is faithful. -/
theorem IsAffine.faithful {g : SpaceMap 𝒴 𝒳} (hg : g.IsAffine) : g.pushforward.Faithful :=
  hg.1

/-- The pushforward functor of an affine space morphism admits a right adjoint. -/
theorem IsAffine.isLeftAdjoint {g : SpaceMap 𝒴 𝒳} (hg : g.IsAffine) :
    g.pushforward.IsLeftAdjoint :=
  hg.2

/-- The identity space morphism on any category is affine.
Tagged `@[simp high]` so it simplifies before `isAffine_iff` expands the conjunction. -/
@[simp high]
theorem isAffine_id (𝒳 : Type u₁) [Category.{v₁} 𝒳] : (SpaceMap.id 𝒳).IsAffine := by
  rw [isAffine_iff, id_pushforward]
  exact ⟨inferInstance, inferInstance⟩

/-- Any space morphism induced by a categorical equivalence is affine.
Tagged `@[simp high]` so it simplifies before `isAffine_iff` expands the conjunction. -/
@[simp high]
theorem isAffine_ofEquivalence (e : 𝒴 ≌ 𝒳) : (SpaceMap.ofEquivalence e).IsAffine := by
  rw [isAffine_iff, ofEquivalence_pushforward]
  exact ⟨inferInstance, inferInstance⟩

/-- Affine space morphisms are closed under composition. -/
theorem IsAffine.comp {𝒵 : Type u₃} [Category.{v₃} 𝒵] {f : SpaceMap 𝒵 𝒴} {g : SpaceMap 𝒴 𝒳}
    (hf : f.IsAffine) (hg : g.IsAffine) : (f.comp g).IsAffine := by
  have := hf.faithful
  have := hg.faithful
  have := hf.isLeftAdjoint
  have := hg.isLeftAdjoint
  rw [isAffine_iff, comp_pushforward]
  exact ⟨inferInstance, inferInstance⟩

private lemma faithful_equivalence_comp_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (F : 𝒴 ⥤ 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (e𝒴.functor ⋙ F ⋙ e𝒳.functor).Faithful ↔ F.Faithful where
  mp h := by
    have h₁ : (e𝒴.inverse ⋙ e𝒴.functor ⋙ F ⋙ e𝒳.functor).Faithful := inferInstance
    have h₂ : (F ⋙ e𝒳.functor).Faithful :=
      Functor.Faithful.of_iso (e𝒴.invFunIdAssoc (F ⋙ e𝒳.functor))
    exact Functor.Faithful.of_comp F e𝒳.functor
  mpr _ := inferInstance

private lemma full_equivalence_comp_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (F : 𝒴 ⥤ 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (e𝒴.functor ⋙ F ⋙ e𝒳.functor).Full ↔ F.Full where
  mp h := by
    have h₁ : (e𝒴.inverse ⋙ e𝒴.functor ⋙ F ⋙ e𝒳.functor).Full := inferInstance
    have h₂ : (F ⋙ e𝒳.functor).Full :=
      Functor.Full.of_iso (e𝒴.invFunIdAssoc (F ⋙ e𝒳.functor))
    exact Functor.Full.of_comp_faithful F e𝒳.functor
  mpr _ := inferInstance

/-- Transporting a space morphism across categorical equivalences preserves and reflects
affineness. Tagged `@[simp high]` so it simplifies before `isAffine_iff` expands. -/
@[simp high]
theorem isAffine_congrEquiv_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (g : SpaceMap 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (g.congrEquiv e𝒴 e𝒳).IsAffine ↔ g.IsAffine := by
  rw [isAffine_iff, isAffine_iff, congrEquiv_pushforward,
    faithful_equivalence_comp_iff, Functor.isLeftAdjoint_comp_iff_right,
    Functor.isLeftAdjoint_comp_iff_left]

/-! ### 4. Closed immersions of non-commutative spaces -/

/-- A non-commutative space morphism `g : 𝒴 → 𝒳` is a *closed immersion* if it is affine, its
pushforward functor `g_*` is full (hence fully faithful), and the essential image of `g_*` is
closed under subobjects and quotients. -/
def IsClosedImmersion (g : SpaceMap 𝒴 𝒳) : Prop :=
  g.IsAffine ∧ g.pushforward.Full ∧ IsClosedSubquotientImage g.pushforward

/-- Definitional expansion of `SpaceMap.IsClosedImmersion`. -/
theorem isClosedImmersion_def (g : SpaceMap 𝒴 𝒳) :
    g.IsClosedImmersion =
      (g.IsAffine ∧ g.pushforward.Full ∧ IsClosedSubquotientImage g.pushforward) :=
  rfl

@[simp, grind =]
theorem isClosedImmersion_iff (g : SpaceMap 𝒴 𝒳) :
    g.IsClosedImmersion ↔
      g.IsAffine ∧ g.pushforward.Full ∧ IsClosedSubquotientImage g.pushforward :=
  Iff.rfl

/-- Every closed immersion of non-commutative spaces is affine. -/
theorem IsClosedImmersion.isAffine {g : SpaceMap 𝒴 𝒳} (hg : g.IsClosedImmersion) : g.IsAffine :=
  hg.1

/-- The pushforward functor of a closed immersion is full. -/
theorem IsClosedImmersion.full {g : SpaceMap 𝒴 𝒳} (hg : g.IsClosedImmersion) :
    g.pushforward.Full :=
  hg.2.1

/-- The pushforward functor of a closed immersion is faithful. -/
theorem IsClosedImmersion.faithful {g : SpaceMap 𝒴 𝒳} (hg : g.IsClosedImmersion) :
    g.pushforward.Faithful :=
  hg.isAffine.faithful

/-- The pushforward functor of a closed immersion admits a right adjoint. -/
theorem IsClosedImmersion.isLeftAdjoint {g : SpaceMap 𝒴 𝒳} (hg : g.IsClosedImmersion) :
    g.pushforward.IsLeftAdjoint :=
  hg.isAffine.isLeftAdjoint

/-- The essential image of the pushforward functor of a closed immersion is closed under subobjects
and quotients. -/
theorem IsClosedImmersion.isClosedSubquotientImage {g : SpaceMap 𝒴 𝒳} (hg : g.IsClosedImmersion) :
    IsClosedSubquotientImage g.pushforward :=
  hg.2.2

/-- The identity space morphism on any category is a closed immersion.
Tagged `@[simp high]` so it simplifies before `isClosedImmersion_iff` expands. -/
@[simp high]
theorem isClosedImmersion_id (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (SpaceMap.id 𝒳).IsClosedImmersion := by
  rw [isClosedImmersion_iff, id_pushforward]
  exact ⟨isAffine_id 𝒳, inferInstance, isClosedSubquotientImage_id 𝒳⟩

/-- Any space morphism induced by a categorical equivalence is a closed immersion.
Tagged `@[simp high]` so it simplifies before `isClosedImmersion_iff` expands. -/
@[simp high]
theorem isClosedImmersion_ofEquivalence (e : 𝒴 ≌ 𝒳) :
    (SpaceMap.ofEquivalence e).IsClosedImmersion := by
  rw [isClosedImmersion_iff, ofEquivalence_pushforward]
  exact ⟨isAffine_ofEquivalence e, inferInstance, isClosedSubquotientImage_equivalence_functor e⟩

/-- Closed immersions of non-commutative spaces are closed under composition. -/
theorem IsClosedImmersion.comp {𝒵 : Type u₃} [Category.{v₃} 𝒵]
    {f : SpaceMap 𝒵 𝒴} {g : SpaceMap 𝒴 𝒳}
    (hf : f.IsClosedImmersion) (hg : g.IsClosedImmersion) : (f.comp g).IsClosedImmersion := by
  have := hf.full
  have := hg.full
  have := hg.faithful
  rw [isClosedImmersion_iff, comp_pushforward]
  exact ⟨hf.isAffine.comp hg.isAffine, inferInstance,
    hf.isClosedSubquotientImage.comp_of_full_faithful hg.isClosedSubquotientImage⟩

/-- Transporting a space morphism across categorical equivalences preserves and reflects being a
closed immersion. Tagged `@[simp high]` so it simplifies before `isClosedImmersion_iff` expands. -/
@[simp high]
theorem isClosedImmersion_congrEquiv_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (g : SpaceMap 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (g.congrEquiv e𝒴 e𝒳).IsClosedImmersion ↔ g.IsClosedImmersion := by
  rw [isClosedImmersion_iff, isClosedImmersion_iff, isAffine_congrEquiv_iff,
    congrEquiv_pushforward, full_equivalence_comp_iff,
    isClosedSubquotientImage_equivalence_comp_iff]

end Basic

end SpaceMap

/-! ### 5. Adjoint triples `(i^*, i_*, i^!)` and induced closed immersions -/

/-- An adjoint triple `(i^*, i_*, i^!)` between categories `𝒴` and `𝒳`, consisting of a pullback
functor `i^* : 𝒳 ⥤ 𝒴`, a pushforward functor `i_* : 𝒴 ⥤ 𝒳`, an exceptional pullback functor
`i^! : 𝒳 ⥤ 𝒴`, and adjunctions `i^* ⊣ i_*` and `i_* ⊣ i^!`. -/
structure AdjointTriple (𝒴 : Type u₁) [Category.{v₁} 𝒴] (𝒳 : Type u₂) [Category.{v₂} 𝒳] where
  /-- The pullback (left adjoint) functor `i^* : 𝒳 ⥤ 𝒴`. -/
  pullback : 𝒳 ⥤ 𝒴
  /-- The pushforward (middle) functor `i_* : 𝒴 ⥤ 𝒳`. -/
  pushforward : 𝒴 ⥤ 𝒳
  /-- The exceptional pullback (right adjoint) functor `i^! : 𝒳 ⥤ 𝒴`. -/
  exceptionalPullback : 𝒳 ⥤ 𝒴
  /-- The left adjunction `i^* ⊣ i_*`. -/
  leftAdj : pullback ⊣ pushforward
  /-- The right adjunction `i_* ⊣ i^!`. -/
  rightAdj : pushforward ⊣ exceptionalPullback

namespace AdjointTriple

section Basic

variable {𝒴 : Type u₁} [Category.{v₁} 𝒴] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- Underlying space morphism `(i^*, i_*)` of an adjoint triple `(i^*, i_*, i^!)`. -/
def toSpaceMap (T : AdjointTriple 𝒴 𝒳) : SpaceMap 𝒴 𝒳 where
  pullback := T.pullback
  pushforward := T.pushforward
  adj := T.leftAdj

@[simp]
theorem toSpaceMap_pullback (T : AdjointTriple 𝒴 𝒳) : T.toSpaceMap.pullback = T.pullback :=
  rfl

@[simp]
theorem toSpaceMap_pushforward (T : AdjointTriple 𝒴 𝒳) :
    T.toSpaceMap.pushforward = T.pushforward :=
  rfl

@[simp]
theorem toSpaceMap_adj (T : AdjointTriple 𝒴 𝒳) : T.toSpaceMap.adj = T.leftAdj :=
  rfl

/-- The pushforward functor `i_*` of an adjoint triple `(i^*, i_*, i^!)` admits a right adjoint. -/
theorem isLeftAdjoint_pushforward (T : AdjointTriple 𝒴 𝒳) : T.pushforward.IsLeftAdjoint :=
  T.rightAdj.isLeftAdjoint

/-- Left-adjoint instance on `T.pullback` from `T.leftAdj`. -/
instance instIsLeftAdjointPullback (T : AdjointTriple 𝒴 𝒳) : T.pullback.IsLeftAdjoint :=
  T.leftAdj.isLeftAdjoint

/-- Right-adjoint instance on `T.pushforward` from `T.leftAdj`. -/
instance instIsRightAdjointPushforward (T : AdjointTriple 𝒴 𝒳) : T.pushforward.IsRightAdjoint :=
  T.leftAdj.isRightAdjoint

/-- Left-adjoint instance on `T.pushforward` from `T.rightAdj`. -/
instance instIsLeftAdjointPushforward (T : AdjointTriple 𝒴 𝒳) : T.pushforward.IsLeftAdjoint :=
  T.isLeftAdjoint_pushforward

/-- Right-adjoint instance on `T.exceptionalPullback` from `T.rightAdj`. -/
instance instIsRightAdjointExceptionalPullback (T : AdjointTriple 𝒴 𝒳) :
    T.exceptionalPullback.IsRightAdjoint :=
  T.rightAdj.isRightAdjoint

/-- An adjoint triple `(i^*, i_*, i^!)` defines a closed immersion of non-commutative spaces if its
underlying space morphism `(i^*, i_*)` is a closed immersion. -/
def IsClosedImmersion (T : AdjointTriple 𝒴 𝒳) : Prop :=
  T.toSpaceMap.IsClosedImmersion

/-- Definitional expansion of `AdjointTriple.IsClosedImmersion`. -/
theorem isClosedImmersion_def (T : AdjointTriple 𝒴 𝒳) :
    T.IsClosedImmersion = T.toSpaceMap.IsClosedImmersion :=
  rfl

/-- Since `i_*` already has the right adjoint `i^!`, an adjoint triple `(i^*, i_*, i^!)` is a
closed immersion if and only if `i_*` is full, faithful, and has subquotient-closed essential
image. -/
@[simp, grind =]
theorem isClosedImmersion_iff (T : AdjointTriple 𝒴 𝒳) :
    T.IsClosedImmersion ↔
      T.pushforward.Full ∧ T.pushforward.Faithful ∧
        IsClosedSubquotientImage T.pushforward := by
  rw [isClosedImmersion_def, SpaceMap.isClosedImmersion_iff, SpaceMap.isAffine_iff,
    toSpaceMap_pushforward, and_iff_left T.isLeftAdjoint_pushforward]
  exact ⟨fun ⟨hFaith, hFull, hCl⟩ ↦ ⟨hFull, hFaith, hCl⟩,
    fun ⟨hFull, hFaith, hCl⟩ ↦ ⟨hFaith, hFull, hCl⟩⟩

/-- View a closed-immersion adjoint triple as a closed immersion of non-commutative spaces. -/
theorem IsClosedImmersion.toSpaceMap {T : AdjointTriple 𝒴 𝒳} (hT : T.IsClosedImmersion) :
    T.toSpaceMap.IsClosedImmersion :=
  hT

/-- The underlying space morphism of a closed-immersion adjoint triple is affine. -/
theorem IsClosedImmersion.isAffine {T : AdjointTriple 𝒴 𝒳} (hT : T.IsClosedImmersion) :
    T.toSpaceMap.IsAffine :=
  SpaceMap.IsClosedImmersion.isAffine hT

/-- The pushforward functor of a closed-immersion adjoint triple is full. -/
theorem IsClosedImmersion.full {T : AdjointTriple 𝒴 𝒳} (hT : T.IsClosedImmersion) :
    T.pushforward.Full :=
  SpaceMap.IsClosedImmersion.full hT

/-- The pushforward functor of a closed-immersion adjoint triple is faithful. -/
theorem IsClosedImmersion.faithful {T : AdjointTriple 𝒴 𝒳} (hT : T.IsClosedImmersion) :
    T.pushforward.Faithful :=
  SpaceMap.IsClosedImmersion.faithful hT

/-- The pushforward functor of a closed-immersion adjoint triple has subquotient-closed essential
image. -/
theorem IsClosedImmersion.isClosedSubquotientImage {T : AdjointTriple 𝒴 𝒳}
    (hT : T.IsClosedImmersion) : IsClosedSubquotientImage T.pushforward :=
  SpaceMap.IsClosedImmersion.isClosedSubquotientImage hT

/-- The identity adjoint triple `(𝟭 𝒳, 𝟭 𝒳, 𝟭 𝒳)` on a category `𝒳`. -/
def id (𝒳 : Type u₁) [Category.{v₁} 𝒳] : AdjointTriple 𝒳 𝒳 where
  pullback := 𝟭 𝒳
  pushforward := 𝟭 𝒳
  exceptionalPullback := 𝟭 𝒳
  leftAdj := Adjunction.id
  rightAdj := Adjunction.id

/-- Default adjoint triple on `𝒳`, given by `AdjointTriple.id 𝒳`. -/
instance instInhabited (𝒳 : Type u₁) [Category.{v₁} 𝒳] : Inhabited (AdjointTriple 𝒳 𝒳) :=
  ⟨AdjointTriple.id 𝒳⟩

@[simp]
theorem id_pullback (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).pullback = 𝟭 𝒳 :=
  rfl

@[simp]
theorem id_pushforward (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).pushforward = 𝟭 𝒳 :=
  rfl

@[simp]
theorem id_exceptionalPullback (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).exceptionalPullback = 𝟭 𝒳 :=
  rfl

@[simp]
theorem id_leftAdj (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).leftAdj = Adjunction.id :=
  rfl

@[simp]
theorem id_rightAdj (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).rightAdj = Adjunction.id :=
  rfl

@[simp]
theorem toSpaceMap_id (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).toSpaceMap = SpaceMap.id 𝒳 :=
  rfl

/-- The identity adjoint triple on any category is a closed immersion.
Tagged `@[simp high]` so it simplifies before `isClosedImmersion_iff` expands. -/
@[simp high]
theorem isClosedImmersion_id (𝒳 : Type u₁) [Category.{v₁} 𝒳] :
    (AdjointTriple.id 𝒳).IsClosedImmersion :=
  SpaceMap.isClosedImmersion_id 𝒳

/-- Composition of adjoint triples `S : AdjointTriple 𝒵 𝒴` and `T : AdjointTriple 𝒴 𝒳`. -/
def comp {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴) (T : AdjointTriple 𝒴 𝒳) :
    AdjointTriple 𝒵 𝒳 where
  pullback := T.pullback ⋙ S.pullback
  pushforward := S.pushforward ⋙ T.pushforward
  exceptionalPullback := T.exceptionalPullback ⋙ S.exceptionalPullback
  leftAdj := T.leftAdj.comp S.leftAdj
  rightAdj := S.rightAdj.comp T.rightAdj

@[simp]
theorem comp_pullback {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴)
    (T : AdjointTriple 𝒴 𝒳) : (S.comp T).pullback = T.pullback ⋙ S.pullback :=
  rfl

@[simp]
theorem comp_pushforward {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴)
    (T : AdjointTriple 𝒴 𝒳) : (S.comp T).pushforward = S.pushforward ⋙ T.pushforward :=
  rfl

@[simp]
theorem comp_exceptionalPullback {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴)
    (T : AdjointTriple 𝒴 𝒳) :
    (S.comp T).exceptionalPullback = T.exceptionalPullback ⋙ S.exceptionalPullback :=
  rfl

@[simp]
theorem comp_leftAdj {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴)
    (T : AdjointTriple 𝒴 𝒳) : (S.comp T).leftAdj = T.leftAdj.comp S.leftAdj :=
  rfl

@[simp]
theorem comp_rightAdj {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴)
    (T : AdjointTriple 𝒴 𝒳) : (S.comp T).rightAdj = S.rightAdj.comp T.rightAdj :=
  rfl

@[simp]
theorem toSpaceMap_comp {𝒵 : Type u₃} [Category.{v₃} 𝒵] (S : AdjointTriple 𝒵 𝒴)
    (T : AdjointTriple 𝒴 𝒳) : (S.comp T).toSpaceMap = S.toSpaceMap.comp T.toSpaceMap :=
  rfl

/-- Closed-immersion adjoint triples are closed under composition. -/
theorem IsClosedImmersion.comp {𝒵 : Type u₃} [Category.{v₃} 𝒵]
    {S : AdjointTriple 𝒵 𝒴} {T : AdjointTriple 𝒴 𝒳}
    (hS : S.IsClosedImmersion) (hT : T.IsClosedImmersion) : (S.comp T).IsClosedImmersion :=
  SpaceMap.IsClosedImmersion.comp hS hT

/-- A categorical equivalence `e : 𝒴 ≌ 𝒳` induces an adjoint triple `(e.inverse, e.functor,
e.inverse)`. -/
def ofEquivalence (e : 𝒴 ≌ 𝒳) : AdjointTriple 𝒴 𝒳 where
  pullback := e.inverse
  pushforward := e.functor
  exceptionalPullback := e.inverse
  leftAdj := e.symm.toAdjunction
  rightAdj := e.toAdjunction

@[simp]
theorem ofEquivalence_pullback (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).pullback = e.inverse :=
  rfl

@[simp]
theorem ofEquivalence_pushforward (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).pushforward = e.functor :=
  rfl

@[simp]
theorem ofEquivalence_exceptionalPullback (e : 𝒴 ≌ 𝒳) :
    (ofEquivalence e).exceptionalPullback = e.inverse :=
  rfl

@[simp]
theorem ofEquivalence_leftAdj (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).leftAdj = e.symm.toAdjunction :=
  rfl

@[simp]
theorem ofEquivalence_rightAdj (e : 𝒴 ≌ 𝒳) : (ofEquivalence e).rightAdj = e.toAdjunction :=
  rfl

@[simp]
theorem toSpaceMap_ofEquivalence (e : 𝒴 ≌ 𝒳) :
    (ofEquivalence e).toSpaceMap = SpaceMap.ofEquivalence e :=
  rfl

/-- Any adjoint triple induced by a categorical equivalence is a closed immersion.
Tagged `@[simp high]` so it simplifies before `isClosedImmersion_iff` expands. -/
@[simp high]
theorem isClosedImmersion_ofEquivalence (e : 𝒴 ≌ 𝒳) :
    (ofEquivalence e).IsClosedImmersion :=
  SpaceMap.isClosedImmersion_ofEquivalence e

/-- Transport an adjoint triple `T : AdjointTriple 𝒴 𝒳` across categorical equivalences
`e𝒴 : 𝒴' ≌ 𝒴` and `e𝒳 : 𝒳 ≌ 𝒳'`. -/
def congrEquiv {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') : AdjointTriple 𝒴' 𝒳' where
  pullback := e𝒳.inverse ⋙ T.pullback ⋙ e𝒴.inverse
  pushforward := e𝒴.functor ⋙ T.pushforward ⋙ e𝒳.functor
  exceptionalPullback := e𝒳.inverse ⋙ T.exceptionalPullback ⋙ e𝒴.inverse
  leftAdj := (e𝒳.symm.toAdjunction.comp (T.leftAdj.comp e𝒴.symm.toAdjunction)).ofNatIsoRight
    (Functor.associator _ _ _)
  rightAdj := (e𝒴.toAdjunction.comp (T.rightAdj.comp e𝒳.toAdjunction)).ofNatIsoRight
    (Functor.associator _ _ _)

@[simp]
theorem congrEquiv_pullback {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).pullback = e𝒳.inverse ⋙ T.pullback ⋙ e𝒴.inverse :=
  rfl

@[simp]
theorem congrEquiv_pushforward {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).pushforward = e𝒴.functor ⋙ T.pushforward ⋙ e𝒳.functor :=
  rfl

@[simp]
theorem congrEquiv_exceptionalPullback {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).exceptionalPullback =
      e𝒳.inverse ⋙ T.exceptionalPullback ⋙ e𝒴.inverse :=
  rfl

@[simp]
theorem congrEquiv_leftAdj {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).leftAdj =
      (e𝒳.symm.toAdjunction.comp (T.leftAdj.comp e𝒴.symm.toAdjunction)).ofNatIsoRight
        (Functor.associator _ _ _) :=
  rfl

@[simp]
theorem congrEquiv_rightAdj {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).rightAdj =
      (e𝒴.toAdjunction.comp (T.rightAdj.comp e𝒳.toAdjunction)).ofNatIsoRight
        (Functor.associator _ _ _) :=
  rfl

@[simp]
theorem toSpaceMap_congrEquiv {𝒴' : Type u₃} [Category.{v₃} 𝒴'] {𝒳' : Type u₄} [Category.{v₄} 𝒳']
    (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).toSpaceMap = T.toSpaceMap.congrEquiv e𝒴 e𝒳 :=
  rfl

/-- Transporting an adjoint triple across categorical equivalences preserves and reflects being a
closed immersion. Tagged `@[simp high]` so it simplifies before `isClosedImmersion_iff` expands. -/
@[simp high]
theorem isClosedImmersion_congrEquiv_iff {𝒴' : Type u₃} [Category.{v₃} 𝒴']
    {𝒳' : Type u₄} [Category.{v₄} 𝒳'] (T : AdjointTriple 𝒴 𝒳) (e𝒴 : 𝒴' ≌ 𝒴) (e𝒳 : 𝒳 ≌ 𝒳') :
    (T.congrEquiv e𝒴 e𝒳).IsClosedImmersion ↔ T.IsClosedImmersion :=
  T.toSpaceMap.isClosedImmersion_congrEquiv_iff e𝒴 e𝒳

end Basic

end AdjointTriple

end Papers.arxiv_2401_15631
