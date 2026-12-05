module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20428.AcyclicResolutions
public import Papers.arxiv_2407_20428.CategoryModules
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Modules and Homology over Product Categories

This module formalizes Sections 2.1–2.2 and the acyclicity core of Theorem 2.4 of Gan and Ta
(`gt-v2_4.tex`, lines 210–353): modules over a product `A × B` of directed skeletal small
categories, horizontal and vertical submodules and homology functors, restriction functors,
and acyclicity of `H^\hor_0(P)` for `H^\ver_0` (and symmetrically `H^\ver_0(P)` for `H^\hor_0`)
on projective `(A × B)`-modules `P`.

## Main declarations

* `instIsDirectedCatProd`, `homRel_prod_iff`, `homStrictRel_prod_iff`: directed skeletal
  structure on `A × B`.
* `horSubmodule`, `verSubmodule`, `horSubmod`, `verSubmod`,
  `tildeSubmodule_eq_horSubmodule_sup_verSubmodule`: horizontal and vertical submodules.
* `horHomologyZero`, `verHomologyZero`, `verCompHorHomologyZeroIso`, `horCompVerHomologyZeroIso`,
  `horHomology`, `verHomology`, `horHomologyZeroIso`, `verHomologyZeroIso`: horizontal and
  vertical homology functors and iterated degree-zero homology isomorphisms.
* `inclRight`, `inclLeft`, `restrictRight`, `restrictLeft`: restriction functors
  `V ↦ V_{(X,-)}` and `V ↦ V_{(-,Y)}`.
* `restrictRightPrincipalProjIso`, `restrictLeftPrincipalProjIso`, `isFreeCMod_restrictRight_sigma`,
  `isFreeCMod_restrictLeft_sigma`, `instProjectiveRestrictRight`, `instProjectiveRestrictLeft`:
  restriction of principal projective, free, and projective modules.
* `verHomologyZeroCompRestrictRightIso`, `horHomologyZeroCompRestrictLeftIso`,
  `restrictRightVerHomologyIso`, `restrictLeftHorHomologyIso`: commutation of horizontal and
  vertical homology with restriction.
* `isZero_restrictRight_horHomologyZero_principalProj_of_ne`,
  `restrictRightHorHomologyZeroPrincipalProjSelfIso`,
  `isZero_verHomology_succ_horHomologyZero_of_projective`, and their left/vertical counterparts:
  acyclicity of `H^\hor_0(P)` for `H^\ver_0` and `H^\ver_0(P)` for `H^\hor_0` on projectives.

## Source correspondence

* Section 2.1 of `gt-v2_4.tex`: `instIsDirectedCatProd`, `horSubmodule`, `verSubmodule`,
  `horSubmod`, `verSubmod`, `tildeSubmodule_eq_horSubmodule_sup_verSubmodule` (Lemma 2.1),
  `horHomologyZero`, `verHomologyZero`, `verCompHorHomologyZeroIso`, `horCompVerHomologyZeroIso`
  (Eq. (2.2)), `horHomology`, `verHomology`.
* Section 2.2 of `gt-v2_4.tex`: `inclRight`, `inclLeft`, `restrictRight`, `restrictLeft`,
  `restrictRightPrincipalProjIso`, `restrictLeftPrincipalProjIso` (Lemma 2.2),
  `restrictRightVerHomologyIso`, `restrictLeftHorHomologyIso` (Lemma 2.3).
* Section 2.3 (proof of Theorem 2.4) of `gt-v2_4.tex`:
  `isZero_restrictRight_horHomologyZero_principalProj_of_ne`,
  `restrictRightHorHomologyZeroPrincipalProjSelfIso`,
  `isZero_verHomology_succ_horHomologyZero_of_projective`, and vertical/left counterparts.

## Formalization Notes

None (the index typo writing `H^\ver_0` instead of `H^\ver_i` for `i ≥ 1` in the display
at the end of the proof of Theorem 2.4 in `gt-v2_4.tex` is handled by proving vanishing for all
`i ≥ 1`).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace Papers.arxiv_2407_20428

section ProductDirected

universe v₁ v₂ v₁' v₂'

theorem homRel_prod_iff {A : Type v₁} [Category.{v₁'} A] {B : Type v₂} [Category.{v₂'} B]
    {W X : A} {Z Y : B} :
    homRel (W, Z) (X, Y) ↔ homRel W X ∧ homRel Z Y :=
  ⟨fun ⟨fg⟩ ↦ ⟨⟨fg.1⟩, ⟨fg.2⟩⟩, fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ⟨Prod.mkHom f g⟩⟩

theorem homStrictRel_prod_iff {A : Type v₁} [Category.{v₁'} A] {B : Type v₂} [Category.{v₂'} B]
    {W X : A} {Z Y : B} :
    homStrictRel (W, Z) (X, Y) ↔
      (homStrictRel W X ∧ homRel Z Y) ∨ (homRel W X ∧ homStrictRel Z Y) := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hWX, hZY⟩ := homRel_prod_iff.1 h1
    by_cases hXW : homRel X W
    · exact Or.inr ⟨hWX, hZY, fun hYZ ↦ h2 (homRel_prod_iff.2 ⟨hXW, hYZ⟩)⟩
    · exact Or.inl ⟨⟨hWX, hXW⟩, hZY⟩
  · rintro (⟨⟨hWX, hXW⟩, hZY⟩ | ⟨hWX, ⟨hZY, hYZ⟩⟩)
    · exact ⟨homRel_prod_iff.2 ⟨hWX, hZY⟩, fun h ↦ hXW (homRel_prod_iff.1 h).1⟩
    · exact ⟨homRel_prod_iff.2 ⟨hWX, hZY⟩, fun h ↦ hYZ (homRel_prod_iff.1 h).2⟩

/-- A product of directed skeletal small categories is a directed skeletal small category. -/
instance instIsDirectedCatProd {A : Type v₁} [SmallCategory A] [IsDirectedCat A]
    {B : Type v₂} [SmallCategory B] [IsDirectedCat B] : IsDirectedCat (A × B) :=
  IsDirectedCat.of_antisymm fun {p q} hpq hqp ↦ by
    obtain ⟨h1, h2⟩ := homRel_prod_iff.1 hpq
    obtain ⟨h1', h2'⟩ := homRel_prod_iff.1 hqp
    exact Prod.ext (IsDirectedCat.homRel_antisymm h1 h1')
      (IsDirectedCat.homRel_antisymm h2 h2')

end ProductDirected

section HorizontalVertical

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [SmallCategory A] {B : Type v} [SmallCategory B]

/-- The horizontal submodule `V^\hor_{(X,Y)}` of `V_{(X,Y)}`, generated by images of morphisms
`(f, 𝟙 Y)` with `W ≺ X`. -/
@[expose] def horSubmodule (V : CMod k (A × B)) (p : A × B) : Submodule k (V.obj p) :=
  ⨆ (W : A) (_ : homStrictRel W p.1) (f : W ⟶ p.1),
    LinearMap.range (V.map (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p)).hom

/-- The vertical submodule `V^\ver_{(X,Y)}` of `V_{(X,Y)}`, generated by images of morphisms
`(𝟙 X, g)` with `Z ≺ Y`. -/
@[expose] def verSubmodule (V : CMod k (A × B)) (p : A × B) : Submodule k (V.obj p) :=
  ⨆ (Z : B) (_ : homStrictRel Z p.2) (g : Z ⟶ p.2),
    LinearMap.range (V.map (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p)).hom

theorem map_mem_horSubmodule (V : CMod k (A × B)) {W X : A} {Y : B}
    (hWX : homStrictRel W X) (f : W ⟶ X) (v : V.obj (W, Y)) :
    (V.map (Prod.mkHom f (𝟙 Y))).hom v ∈ horSubmodule V (X, Y) :=
  Submodule.mem_iSup_of_mem W <| Submodule.mem_iSup_of_mem hWX <|
    Submodule.mem_iSup_of_mem f ⟨v, rfl⟩

theorem horSubmodule_le_iff {V : CMod k (A × B)} {p : A × B} (S : Submodule k (V.obj p)) :
    horSubmodule V p ≤ S ↔
      ∀ W : A, homStrictRel W p.1 → ∀ (f : W ⟶ p.1) (v : V.obj (W, p.2)),
        (V.map (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p)).hom v ∈ S :=
  ⟨fun h _ hWX f v ↦ h (map_mem_horSubmodule V hWX f v), fun h ↦
    iSup₂_le fun W hWX ↦ iSup_le fun f ↦ LinearMap.range_le_iff_comap.2 <|
      eq_top_iff.2 fun v _ ↦ h W hWX f v⟩

theorem map_mem_verSubmodule (V : CMod k (A × B)) {X : A} {Z Y : B}
    (hZY : homStrictRel Z Y) (g : Z ⟶ Y) (v : V.obj (X, Z)) :
    (V.map (Prod.mkHom (𝟙 X) g)).hom v ∈ verSubmodule V (X, Y) :=
  Submodule.mem_iSup_of_mem Z <| Submodule.mem_iSup_of_mem hZY <|
    Submodule.mem_iSup_of_mem g ⟨v, rfl⟩

theorem verSubmodule_le_iff {V : CMod k (A × B)} {p : A × B} (S : Submodule k (V.obj p)) :
    verSubmodule V p ≤ S ↔
      ∀ Z : B, homStrictRel Z p.2 → ∀ (g : Z ⟶ p.2) (v : V.obj (p.1, Z)),
        (V.map (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p)).hom v ∈ S :=
  ⟨fun h _ hZY g v ↦ h (map_mem_verSubmodule V hZY g v), fun h ↦
    iSup₂_le fun Z hZY ↦ iSup_le fun g ↦ LinearMap.range_le_iff_comap.2 <|
      eq_top_iff.2 fun v _ ↦ h Z hZY g v⟩

/-- `horSubmodule V` is stable under morphisms in `A × B`. -/
theorem map_mem_horSubmodule_of_mem (V : CMod k (A × B)) {p q : A × B} (gh : p ⟶ q)
    {v : V.obj p} (hv : v ∈ horSubmodule V p) :
    (V.map gh).hom v ∈ horSubmodule V q := by
  have hle : horSubmodule V p ≤ (horSubmodule V q).comap (V.map gh).hom := by
    rw [horSubmodule_le_iff]
    intro W hW f w
    rw [Submodule.mem_comap]
    have hfac : (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p) ≫ gh =
        (Prod.mkHom (𝟙 W) gh.2 : (W, p.2) ⟶ (W, q.2)) ≫
          (Prod.mkHom (f ≫ gh.1) (𝟙 q.2) : (W, q.2) ⟶ q) :=
      Prod.hom_ext (by simp) (by simp)
    have hcomp : (V.map gh).hom ((V.map (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p)).hom w) =
        (V.map (Prod.mkHom (f ≫ gh.1) (𝟙 q.2) : (W, q.2) ⟶ q)).hom
          ((V.map (Prod.mkHom (𝟙 W) gh.2)).hom w) := by
      have h1 : (V.map gh).hom ((V.map (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p)).hom w) =
          (V.map ((Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p) ≫ gh)).hom w := by
        rw [V.map_comp]; rfl
      rw [h1, hfac, V.map_comp]; rfl
    rw [hcomp]
    exact map_mem_horSubmodule V (homStrictRel_of_homStrictRel_of_homRel hW ⟨gh.1⟩)
      (f ≫ gh.1) ((V.map (Prod.mkHom (𝟙 W) gh.2)).hom w)
  exact hle hv

theorem app_mem_horSubmodule {U V : CMod k (A × B)} (α : U ⟶ V) {p : A × B} {u : U.obj p}
    (hu : u ∈ horSubmodule U p) : (α.app p).hom u ∈ horSubmodule V p := by
  have hle : horSubmodule U p ≤ (horSubmodule V p).comap (α.app p).hom := by
    rw [horSubmodule_le_iff]
    intro W hW f w
    rw [Submodule.mem_comap]
    have hnat := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (α.naturality (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p))) w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat]
    exact map_mem_horSubmodule V hW f ((α.app (W, p.2)).hom w)
  exact hle hu

/-- The horizontal `(A × B)`-submodule `V^\hor` of `V`. -/
def horSubmod (V : CMod k (A × B)) : CMod k (A × B) where
  obj p := ModuleCat.of k (horSubmodule V p)
  map {p q} gh := ModuleCat.ofHom
    ((V.map gh).hom.restrict fun _ hv ↦ map_mem_horSubmodule_of_mem V gh hv)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦
    Subtype.ext (by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearMap.restrict_apply, V.map_comp])

/-- The canonical monomorphism `V^\hor ⟶ V`. -/
def horSubmodι (V : CMod k (A × B)) : horSubmod V ⟶ V where
  app p := ModuleCat.ofHom (horSubmodule V p).subtype
  naturality := fun {p q} gh ↦ by
    dsimp [horSubmod]
    exact ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ rfl

instance instMonoHorSubmodι (V : CMod k (A × B)) : Mono (horSubmodι V) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun p ↦ (ModuleCat.mono_iff_injective _).2 (horSubmodule V p).injective_subtype

/-- `verSubmodule V` is stable under morphisms in `A × B`. -/
theorem map_mem_verSubmodule_of_mem (V : CMod k (A × B)) {p q : A × B} (gh : p ⟶ q)
    {v : V.obj p} (hv : v ∈ verSubmodule V p) :
    (V.map gh).hom v ∈ verSubmodule V q := by
  have hle : verSubmodule V p ≤ (verSubmodule V q).comap (V.map gh).hom := by
    rw [verSubmodule_le_iff]
    intro Z hZ g w
    rw [Submodule.mem_comap]
    have hfac : (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p) ≫ gh =
        (Prod.mkHom gh.1 (𝟙 Z) : (p.1, Z) ⟶ (q.1, Z)) ≫
          (Prod.mkHom (𝟙 q.1) (g ≫ gh.2) : (q.1, Z) ⟶ q) :=
      Prod.hom_ext (by simp) (by simp)
    have hcomp : (V.map gh).hom ((V.map (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p)).hom w) =
        (V.map (Prod.mkHom (𝟙 q.1) (g ≫ gh.2) : (q.1, Z) ⟶ q)).hom
          ((V.map (Prod.mkHom gh.1 (𝟙 Z))).hom w) := by
      have h1 : (V.map gh).hom ((V.map (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p)).hom w) =
          (V.map ((Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p) ≫ gh)).hom w := by
        rw [V.map_comp]; rfl
      rw [h1, hfac, V.map_comp]; rfl
    rw [hcomp]
    exact map_mem_verSubmodule V (homStrictRel_of_homStrictRel_of_homRel hZ ⟨gh.2⟩)
      (g ≫ gh.2) ((V.map (Prod.mkHom gh.1 (𝟙 Z))).hom w)
  exact hle hv

theorem app_mem_verSubmodule {U V : CMod k (A × B)} (α : U ⟶ V) {p : A × B} {u : U.obj p}
    (hu : u ∈ verSubmodule U p) : (α.app p).hom u ∈ verSubmodule V p := by
  have hle : verSubmodule U p ≤ (verSubmodule V p).comap (α.app p).hom := by
    rw [verSubmodule_le_iff]
    intro Z hZ g w
    rw [Submodule.mem_comap]
    have hnat := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (α.naturality (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p))) w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat]
    exact map_mem_verSubmodule V hZ g ((α.app (p.1, Z)).hom w)
  exact hle hu

/-- The vertical `(A × B)`-submodule `V^\ver` of `V`. -/
def verSubmod (V : CMod k (A × B)) : CMod k (A × B) where
  obj p := ModuleCat.of k (verSubmodule V p)
  map {p q} gh := ModuleCat.ofHom
    ((V.map gh).hom.restrict fun _ hv ↦ map_mem_verSubmodule_of_mem V gh hv)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦
    Subtype.ext (by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearMap.restrict_apply, V.map_comp])

/-- The canonical monomorphism `V^\ver ⟶ V`. -/
def verSubmodι (V : CMod k (A × B)) : verSubmod V ⟶ V where
  app p := ModuleCat.ofHom (verSubmodule V p).subtype
  naturality := fun {p q} gh ↦ by
    dsimp [verSubmod]
    exact ModuleCat.hom_ext <| LinearMap.ext fun ⟨_, _⟩ ↦ rfl

instance instMonoVerSubmodι (V : CMod k (A × B)) : Mono (verSubmodι V) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun p ↦ (ModuleCat.mono_iff_injective _).2 (verSubmodule V p).injective_subtype

/-- On a product of small categories,
`\widetilde{V}_{(X,Y)} = V^\hor_{(X,Y)} + V^\ver_{(X,Y)}`. -/
theorem tildeSubmodule_eq_horSubmodule_sup_verSubmodule
    (V : CMod k (A × B)) (p : A × B) :
    tildeSubmodule V p = horSubmodule V p ⊔ verSubmodule V p := by
  apply le_antisymm
  · rw [tildeSubmodule_le_iff]
    rintro ⟨W, Z⟩ hWZ fg v
    rcases homStrictRel_prod_iff.1 hWZ with ⟨hWX, _⟩ | ⟨_, hZY⟩
    · have hfac : fg = (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, p.2)) ≫
          (Prod.mkHom fg.1 (𝟙 p.2) : (W, p.2) ⟶ p) :=
        Prod.hom_ext (by simp) (by simp)
      have hcomp : (V.map fg).hom v =
          (V.map (Prod.mkHom fg.1 (𝟙 p.2) : (W, p.2) ⟶ p)).hom
            ((V.map (Prod.mkHom (𝟙 W) fg.2)).hom v) := by
        conv_lhs => rw [hfac, V.map_comp]
        rfl
      rw [hcomp]
      exact Submodule.mem_sup_left
        (map_mem_horSubmodule V hWX fg.1 ((V.map (Prod.mkHom (𝟙 W) fg.2)).hom v))
    · have hfac : fg = (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (p.1, Z)) ≫
          (Prod.mkHom (𝟙 p.1) fg.2 : (p.1, Z) ⟶ p) :=
        Prod.hom_ext (by simp) (by simp)
      have hcomp : (V.map fg).hom v =
          (V.map (Prod.mkHom (𝟙 p.1) fg.2 : (p.1, Z) ⟶ p)).hom
            ((V.map (Prod.mkHom fg.1 (𝟙 Z))).hom v) := by
        conv_lhs => rw [hfac, V.map_comp]
        rfl
      rw [hcomp]
      exact Submodule.mem_sup_right
        (map_mem_verSubmodule V hZY fg.2 ((V.map (Prod.mkHom fg.1 (𝟙 Z))).hom v))
  · refine sup_le ?_ ?_
    · rw [horSubmodule_le_iff]
      intro W hWX f v
      exact map_mem_tildeSubmodule V
        (homStrictRel_prod_iff.2 (Or.inl ⟨hWX, homRel_refl p.2⟩))
        (Prod.mkHom f (𝟙 p.2) : (W, p.2) ⟶ p) v
    · rw [verSubmodule_le_iff]
      intro Z hZY g v
      exact map_mem_tildeSubmodule V
        (homStrictRel_prod_iff.2 (Or.inr ⟨homRel_refl p.1, hZY⟩))
        (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p) v

/-- Degree-zero horizontal homology functor `\mathrm{H}^\hor_0(V) = V / V^\hor`. -/
@[expose] def horHomologyZero : CMod k (A × B) ⥤ CMod k (A × B) where
  obj V :=
    { obj := fun p ↦ ModuleCat.of k (V.obj p ⧸ horSubmodule V p)
      map := fun {p q} gh ↦ ModuleCat.ofHom
        ((horSubmodule V p).mapQ (horSubmodule V q) (V.map gh).hom
          fun _ hv ↦ map_mem_horSubmodule_of_mem V gh hv)
      map_id := fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp
      map_comp := fun gh gh' ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ s
        change Submodule.Quotient.mk ((V.map (gh ≫ gh')).hom x) =
          Submodule.Quotient.mk ((V.map gh').hom ((V.map gh).hom x))
        rw [V.map_comp]; rfl }
  map {U V} α :=
    { app := fun p ↦ ModuleCat.ofHom
        ((horSubmodule U p).mapQ (horSubmodule V p) (α.app p).hom
          fun _ hv ↦ app_mem_horSubmodule α hv)
      naturality := fun {p q} gh ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ r
        have hnat := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality gh)) x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        change Submodule.Quotient.mk ((α.app q).hom ((U.map gh).hom x)) =
          Submodule.Quotient.mk ((V.map gh).hom ((α.app p).hom x))
        rw [hnat] }
  map_id _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl

/-- Canonical quotient epimorphism `V ⟶ horHomologyZero.obj V`. -/
def horHomologyZeroπ (V : CMod k (A × B)) :
    V ⟶ (horHomologyZero (k := k) (A := A) (B := B)).obj V where
  app p := ModuleCat.ofHom (horSubmodule V p).mkQ
  naturality := fun {p q} gh ↦ by
    dsimp [horHomologyZero]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

instance instEpiHorHomologyZeroπ (V : CMod k (A × B)) : Epi (horHomologyZeroπ V) := by
  rw [NatTrans.epi_iff_epi_app]
  exact fun p ↦ (ModuleCat.epi_iff_surjective _).2 (Submodule.Quotient.mk_surjective _)

/-- The quotient projection `𝟭 ⟶ horHomologyZero` as a natural transformation. -/
def horHomologyZeroπNat : 𝟭 (CMod k (A × B)) ⟶ horHomologyZero (k := k) (A := A) (B := B) where
  app := horHomologyZeroπ
  naturality := fun {U V} α ↦ NatTrans.ext <| funext fun _ ↦ by
    dsimp [horHomologyZero, horHomologyZeroπ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

instance instAdditiveHorHomologyZero :
    (horHomologyZero (k := k) (A := A) (B := B)).Additive where
  map_add {U V α β} := NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (((α + β).app p).hom x) =
      Submodule.Quotient.mk ((α.app p).hom x) + Submodule.Quotient.mk ((β.app p).hom x)
    simp [← Submodule.Quotient.mk_add]

private def horHomologyZeroAdjData :
    PointwiseQuotientAdjunction (horHomologyZero (k := k) (A := A) (B := B))
      (horSubmodule (k := k) (A := A) (B := B)) where
  π := horHomologyZeroπNat (k := k) (A := A) (B := B)
  epi_π := instEpiHorHomologyZeroπ
  lift {V U} f hnat hker :=
    { app := fun p ↦ ModuleCat.ofHom ((horSubmodule V p).liftQ (f p) (hker p))
      naturality := fun {p q} gh ↦ by
        dsimp [horHomologyZero]
        exact ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ r
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
          rw [Submodule.mapQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]
          exact hnat gh x }
  π_comp_lift _ _ _ _ _ := rfl
  mem_sub_ker_π V p _ hv := (Submodule.Quotient.mk_eq_zero _).2 hv
  rightSub U p :=
    { carrier := { u | ∀ (X : A), homStrictRel p.1 X → ∀ (f : p.1 ⟶ X),
        (U.map (Prod.mkHom f (𝟙 p.2) : p ⟶ (X, p.2))).hom u = 0 }
      zero_mem' := fun _ _ _ ↦ by simp
      add_mem' := fun hu hv X hX f ↦ by simp [hu X hX f, hv X hX f]
      smul_mem' := fun _ _ hu X hX f ↦ by simp [hu X hX f] }
  rightSub_map U {p q} gh {u} hu X hqX f := by
    have hfac : gh ≫ (Prod.mkHom f (𝟙 q.2) : q ⟶ (X, q.2)) =
        (Prod.mkHom (gh.1 ≫ f) (𝟙 p.2) : p ⟶ (X, p.2)) ≫
          (Prod.mkHom (𝟙 X) gh.2 : (X, p.2) ⟶ (X, q.2)) :=
      Prod.hom_ext (by simp) (by simp)
    have hcomp : (U.map (Prod.mkHom f (𝟙 q.2) : q ⟶ (X, q.2))).hom ((U.map gh).hom u) =
        (U.map (Prod.mkHom (𝟙 X) gh.2)).hom
          ((U.map (Prod.mkHom (gh.1 ≫ f) (𝟙 p.2) : p ⟶ (X, p.2))).hom u) := by
      have h1 : (U.map (Prod.mkHom f (𝟙 q.2) : q ⟶ (X, q.2))).hom ((U.map gh).hom u) =
          (U.map (gh ≫ (Prod.mkHom f (𝟙 q.2) : q ⟶ (X, q.2)))).hom u := by
        rw [U.map_comp]; rfl
      rw [h1, hfac, U.map_comp]; rfl
    change (U.map (Prod.mkHom f (𝟙 q.2) : q ⟶ (X, q.2))).hom ((U.map gh).hom u) = 0
    rw [hcomp, hu X (homStrictRel_of_homRel_of_homStrictRel ⟨gh.1⟩ hqX) (gh.1 ≫ f), map_zero]
  rightSub_app {U₁ U₂} β p {u} hu X hX f := by
    have hnat := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (β.naturality (Prod.mkHom f (𝟙 p.2) : p ⟶ (X, p.2)))) u
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change (U₂.map (Prod.mkHom f (𝟙 p.2) : p ⟶ (X, p.2))).hom ((β.app p).hom u) = 0
    rw [← hnat, hu X hX f, map_zero]
  iff_ker V U f hnat := by
    simp only [horSubmodule_le_iff, LinearMap.mem_ker, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h p v X hX g ↦ (hnat (Prod.mkHom g (𝟙 p.2) : p ⟶ (X, p.2)) v).symm.trans
        (h (X, p.2) p.1 hX g v),
      fun h p W hW g v ↦ (hnat (Prod.mkHom g (𝟙 p.2) : (W, p.2) ⟶ p) v).trans
        (h (W, p.2) v p.1 hW g)⟩

instance instIsLeftAdjointHorHomologyZero :
    (horHomologyZero (k := k) (A := A) (B := B)).IsLeftAdjoint :=
  (quotAdjunction horHomologyZeroAdjData).isLeftAdjoint

instance instPreservesFiniteColimitsHorHomologyZero :
    PreservesFiniteColimits (horHomologyZero (k := k) (A := A) (B := B)) :=
  inferInstance

/-- Degree-zero vertical homology functor `\mathrm{H}^\ver_0(V) = V / V^\ver`. -/
@[expose] def verHomologyZero : CMod k (A × B) ⥤ CMod k (A × B) where
  obj V :=
    { obj := fun p ↦ ModuleCat.of k (V.obj p ⧸ verSubmodule V p)
      map := fun {p q} gh ↦ ModuleCat.ofHom
        ((verSubmodule V p).mapQ (verSubmodule V q) (V.map gh).hom
          fun _ hv ↦ map_mem_verSubmodule_of_mem V gh hv)
      map_id := fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp
      map_comp := fun gh gh' ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ s
        change Submodule.Quotient.mk ((V.map (gh ≫ gh')).hom x) =
          Submodule.Quotient.mk ((V.map gh').hom ((V.map gh).hom x))
        rw [V.map_comp]; rfl }
  map {U V} α :=
    { app := fun p ↦ ModuleCat.ofHom
        ((verSubmodule U p).mapQ (verSubmodule V p) (α.app p).hom
          fun _ hv ↦ app_mem_verSubmodule α hv)
      naturality := fun {p q} gh ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ r
        have hnat := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality gh)) x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
        change Submodule.Quotient.mk ((α.app q).hom ((U.map gh).hom x)) =
          Submodule.Quotient.mk ((V.map gh).hom ((α.app p).hom x))
        rw [hnat] }
  map_id _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl

/-- Canonical quotient epimorphism `V ⟶ verHomologyZero.obj V`. -/
def verHomologyZeroπ (V : CMod k (A × B)) :
    V ⟶ (verHomologyZero (k := k) (A := A) (B := B)).obj V where
  app p := ModuleCat.ofHom (verSubmodule V p).mkQ
  naturality := fun {p q} gh ↦ by
    dsimp [verHomologyZero]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

instance instEpiVerHomologyZeroπ (V : CMod k (A × B)) : Epi (verHomologyZeroπ V) := by
  rw [NatTrans.epi_iff_epi_app]
  exact fun p ↦ (ModuleCat.epi_iff_surjective _).2 (Submodule.Quotient.mk_surjective _)

/-- The quotient projection `𝟭 ⟶ verHomologyZero` as a natural transformation. -/
def verHomologyZeroπNat : 𝟭 (CMod k (A × B)) ⟶ verHomologyZero (k := k) (A := A) (B := B) where
  app := verHomologyZeroπ
  naturality := fun {U V} α ↦ NatTrans.ext <| funext fun _ ↦ by
    dsimp [verHomologyZero, verHomologyZeroπ]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

instance instAdditiveVerHomologyZero :
    (verHomologyZero (k := k) (A := A) (B := B)).Additive where
  map_add {U V α β} := NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (((α + β).app p).hom x) =
      Submodule.Quotient.mk ((α.app p).hom x) + Submodule.Quotient.mk ((β.app p).hom x)
    simp [← Submodule.Quotient.mk_add]

private def verHomologyZeroAdjData :
    PointwiseQuotientAdjunction (verHomologyZero (k := k) (A := A) (B := B))
      (verSubmodule (k := k) (A := A) (B := B)) where
  π := verHomologyZeroπNat (k := k) (A := A) (B := B)
  epi_π := instEpiVerHomologyZeroπ
  lift {V U} f hnat hker :=
    { app := fun p ↦ ModuleCat.ofHom ((verSubmodule V p).liftQ (f p) (hker p))
      naturality := fun {p q} gh ↦ by
        dsimp [verHomologyZero]
        exact ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ r
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
          rw [Submodule.mapQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]
          exact hnat gh x }
  π_comp_lift _ _ _ _ _ := rfl
  mem_sub_ker_π V p _ hv := (Submodule.Quotient.mk_eq_zero _).2 hv
  rightSub U p :=
    { carrier := { u | ∀ (Y : B), homStrictRel p.2 Y → ∀ (g : p.2 ⟶ Y),
        (U.map (Prod.mkHom (𝟙 p.1) g : p ⟶ (p.1, Y))).hom u = 0 }
      zero_mem' := fun _ _ _ ↦ by simp
      add_mem' := fun hu hv Y hY g ↦ by simp [hu Y hY g, hv Y hY g]
      smul_mem' := fun _ _ hu Y hY g ↦ by simp [hu Y hY g] }
  rightSub_map U {p q} gh {u} hu Y hqY g := by
    have hfac : gh ≫ (Prod.mkHom (𝟙 q.1) g : q ⟶ (q.1, Y)) =
        (Prod.mkHom (𝟙 p.1) (gh.2 ≫ g) : p ⟶ (p.1, Y)) ≫
          (Prod.mkHom gh.1 (𝟙 Y) : (p.1, Y) ⟶ (q.1, Y)) :=
      Prod.hom_ext (by simp) (by simp)
    have hcomp : (U.map (Prod.mkHom (𝟙 q.1) g : q ⟶ (q.1, Y))).hom ((U.map gh).hom u) =
        (U.map (Prod.mkHom gh.1 (𝟙 Y))).hom
          ((U.map (Prod.mkHom (𝟙 p.1) (gh.2 ≫ g) : p ⟶ (p.1, Y))).hom u) := by
      have h1 : (U.map (Prod.mkHom (𝟙 q.1) g : q ⟶ (q.1, Y))).hom ((U.map gh).hom u) =
          (U.map (gh ≫ (Prod.mkHom (𝟙 q.1) g : q ⟶ (q.1, Y)))).hom u := by
        rw [U.map_comp]; rfl
      rw [h1, hfac, U.map_comp]; rfl
    change (U.map (Prod.mkHom (𝟙 q.1) g : q ⟶ (q.1, Y))).hom ((U.map gh).hom u) = 0
    rw [hcomp, hu Y (homStrictRel_of_homRel_of_homStrictRel ⟨gh.2⟩ hqY) (gh.2 ≫ g), map_zero]
  rightSub_app {U₁ U₂} β p {u} hu Y hY g := by
    have hnat := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (β.naturality (Prod.mkHom (𝟙 p.1) g : p ⟶ (p.1, Y)))) u
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change (U₂.map (Prod.mkHom (𝟙 p.1) g : p ⟶ (p.1, Y))).hom ((β.app p).hom u) = 0
    rw [← hnat, hu Y hY g, map_zero]
  iff_ker V U f hnat := by
    simp only [verSubmodule_le_iff, LinearMap.mem_ker, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h p v Y hY g ↦ (hnat (Prod.mkHom (𝟙 p.1) g : p ⟶ (p.1, Y)) v).symm.trans
        (h (p.1, Y) p.2 hY g v),
      fun h p Z hZ g v ↦ (hnat (Prod.mkHom (𝟙 p.1) g : (p.1, Z) ⟶ p) v).trans
        (h (p.1, Z) v p.2 hZ g)⟩

instance instIsLeftAdjointVerHomologyZero :
    (verHomologyZero (k := k) (A := A) (B := B)).IsLeftAdjoint :=
  (quotAdjunction verHomologyZeroAdjData).isLeftAdjoint

instance instPreservesFiniteColimitsVerHomologyZero :
    PreservesFiniteColimits (verHomologyZero (k := k) (A := A) (B := B)) :=
  inferInstance

private def verCompHorHomologyZeroObjIso
    (V : CMod k (A × B)) (p : A × B) :
    ((verHomologyZero (k := k) (A := A) (B := B)).obj
        ((horHomologyZero (k := k) (A := A) (B := B)).obj V)).obj p ≅
      ((cHomologyZero (k := k) (C := A × B)).obj V).obj p :=
  let H := horHomologyZero (k := k) (A := A) (B := B)
  have hht : horSubmodule V p ≤ tildeSubmodule V p :=
    (tildeSubmodule_eq_horSubmodule_sup_verSubmodule V p) ▸ le_sup_left
  have hvt : verSubmodule V p ≤ tildeSubmodule V p :=
    (tildeSubmodule_eq_horSubmodule_sup_verSubmodule V p) ▸ le_sup_right
  let f₁ : (H.obj V).obj p →ₗ[k] V.obj p ⧸ tildeSubmodule V p :=
    (horSubmodule V p).liftQ (tildeSubmodule V p).mkQ (by simpa [Submodule.ker_mkQ] using hht)
  have hf₁ : verSubmodule (H.obj V) p ≤ LinearMap.ker f₁ := by
    rw [verSubmodule_le_iff]
    intro Z hZ g q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2 (hvt (map_mem_verSubmodule V hZ g x))
  let g₀ : V.obj p →ₗ[k] (verHomologyZero.obj (H.obj V)).obj p :=
    (verSubmodule (H.obj V) p).mkQ.comp (horSubmodule V p).mkQ
  have hg₀ : tildeSubmodule V p ≤ LinearMap.ker g₀ := by
    rw [tildeSubmodule_eq_horSubmodule_sup_verSubmodule]
    refine sup_le ?_ ?_
    · intro v hv
      exact (congrArg (verSubmodule (H.obj V) p).mkQ
        ((Submodule.Quotient.mk_eq_zero _).2 hv)).trans (map_zero _)
    · rw [verSubmodule_le_iff]
      intro Z hZ g w
      exact (Submodule.Quotient.mk_eq_zero _).2
        (map_mem_verSubmodule (H.obj V) hZ g (Submodule.Quotient.mk w))
  { hom := ModuleCat.ofHom ((verSubmodule (H.obj V) p).liftQ f₁ hf₁)
    inv := ModuleCat.ofHom ((tildeSubmodule V p).liftQ g₀ hg₀)
    hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ r; rfl
    inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }

/-- Natural isomorphism `\mathrm{H}^\ver_0(\mathrm{H}^\hor_0(V)) \cong \mathrm{H}_0(V)`. -/
def verCompHorHomologyZeroIso :
    horHomologyZero (k := k) (A := A) (B := B) ⋙
      verHomologyZero (k := k) (A := A) (B := B) ≅
    cHomologyZero (k := k) (C := A × B) :=
  NatIso.ofComponents
    (fun V ↦
      NatIso.ofComponents (fun p ↦ verCompHorHomologyZeroObjIso V p)
        (fun {p q} gh ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
          obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ r
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ s; rfl))
    (fun {U V} α ↦ NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ r
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ s; rfl)

private def horCompVerHomologyZeroObjIso
    (V : CMod k (A × B)) (p : A × B) :
    ((horHomologyZero (k := k) (A := A) (B := B)).obj
        ((verHomologyZero (k := k) (A := A) (B := B)).obj V)).obj p ≅
      ((cHomologyZero (k := k) (C := A × B)).obj V).obj p :=
  let Vh := verHomologyZero (k := k) (A := A) (B := B)
  have hht : horSubmodule V p ≤ tildeSubmodule V p :=
    (tildeSubmodule_eq_horSubmodule_sup_verSubmodule V p) ▸ le_sup_left
  have hvt : verSubmodule V p ≤ tildeSubmodule V p :=
    (tildeSubmodule_eq_horSubmodule_sup_verSubmodule V p) ▸ le_sup_right
  let f₁ : (Vh.obj V).obj p →ₗ[k] V.obj p ⧸ tildeSubmodule V p :=
    (verSubmodule V p).liftQ (tildeSubmodule V p).mkQ (by simpa [Submodule.ker_mkQ] using hvt)
  have hf₁ : horSubmodule (Vh.obj V) p ≤ LinearMap.ker f₁ := by
    rw [horSubmodule_le_iff]
    intro W hW f q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2 (hht (map_mem_horSubmodule V hW f x))
  let g₀ : V.obj p →ₗ[k] (horHomologyZero.obj (Vh.obj V)).obj p :=
    (horSubmodule (Vh.obj V) p).mkQ.comp (verSubmodule V p).mkQ
  have hg₀ : tildeSubmodule V p ≤ LinearMap.ker g₀ := by
    rw [tildeSubmodule_eq_horSubmodule_sup_verSubmodule]
    refine sup_le ?_ ?_
    · rw [horSubmodule_le_iff]
      intro W hW f w
      exact (Submodule.Quotient.mk_eq_zero _).2
        (map_mem_horSubmodule (Vh.obj V) hW f (Submodule.Quotient.mk w))
    · intro v hv
      exact (congrArg (horSubmodule (Vh.obj V) p).mkQ
        ((Submodule.Quotient.mk_eq_zero _).2 hv)).trans (map_zero _)
  { hom := ModuleCat.ofHom ((horSubmodule (Vh.obj V) p).liftQ f₁ hf₁)
    inv := ModuleCat.ofHom ((tildeSubmodule V p).liftQ g₀ hg₀)
    hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ r; rfl
    inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }

/-- Natural isomorphism `\mathrm{H}^\hor_0(\mathrm{H}^\ver_0(V)) \cong \mathrm{H}_0(V)`. -/
def horCompVerHomologyZeroIso :
    verHomologyZero (k := k) (A := A) (B := B) ⋙
      horHomologyZero (k := k) (A := A) (B := B) ≅
    cHomologyZero (k := k) (C := A × B) :=
  NatIso.ofComponents
    (fun V ↦
      NatIso.ofComponents (fun p ↦ horCompVerHomologyZeroObjIso V p)
        (fun {p q} gh ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
          obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ r
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ s; rfl))
    (fun {U V} α ↦ NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ r
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ s; rfl)

/-- The `i`-th horizontal homology functor `\mathrm{H}^\hor_i`. -/
@[expose] def horHomology (i : ℕ) : CMod k (A × B) ⥤ CMod k (A × B) :=
  (horHomologyZero (k := k) (A := A) (B := B)).leftDerived i

/-- The `i`-th vertical homology functor `\mathrm{H}^\ver_i`. -/
@[expose] def verHomology (i : ℕ) : CMod k (A × B) ⥤ CMod k (A × B) :=
  (verHomologyZero (k := k) (A := A) (B := B)).leftDerived i

/-- Canonical natural isomorphism `horHomology 0 ≅ horHomologyZero`. -/
def horHomologyZeroIso :
    horHomology (k := k) (A := A) (B := B) 0 ≅
      horHomologyZero (k := k) (A := A) (B := B) :=
  (horHomologyZero (k := k) (A := A) (B := B)).leftDerivedZeroIsoSelf

/-- Canonical natural isomorphism `verHomology 0 ≅ verHomologyZero`. -/
def verHomologyZeroIso :
    verHomology (k := k) (A := A) (B := B) 0 ≅
      verHomologyZero (k := k) (A := A) (B := B) :=
  (verHomologyZero (k := k) (A := A) (B := B)).leftDerivedZeroIsoSelf

end HorizontalVertical

section RestrictionFunctors

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [SmallCategory A] {B : Type v} [SmallCategory B]

/-- The inclusion functor `B ⥤ A × B` fixing the first coordinate at `X : A`. -/
@[expose] def inclRight (X : A) : B ⥤ A × B where
  obj Y := (X, Y)
  map g := Prod.mkHom (𝟙 X) g
  map_id _ := Prod.hom_ext rfl rfl
  map_comp _ _ := Prod.hom_ext (by simp) rfl

/-- The inclusion functor `A ⥤ A × B` fixing the second coordinate at `Y : B`. -/
@[expose] def inclLeft (Y : B) : A ⥤ A × B where
  obj X := (X, Y)
  map f := Prod.mkHom f (𝟙 Y)
  map_id _ := Prod.hom_ext rfl rfl
  map_comp _ _ := Prod.hom_ext rfl (by simp)

/-- The restriction functor `CMod k (A × B) ⥤ CMod k B`, sending `V ↦ V_{(X,-)}`. -/
@[expose] def restrictRight (X : A) : CMod k (A × B) ⥤ CMod k B :=
  (Functor.whiskeringLeft B (A × B) (ModuleCat.{max u v} k)).obj (inclRight X)

/-- The restriction functor `CMod k (A × B) ⥤ CMod k A`, sending `V ↦ V_{(-,Y)}`. -/
@[expose] def restrictLeft (Y : B) : CMod k (A × B) ⥤ CMod k A :=
  (Functor.whiskeringLeft A (A × B) (ModuleCat.{max u v} k)).obj (inclLeft Y)

instance instAdditiveRestrictRight (X : A) :
    (restrictRight (k := k) (A := A) (B := B) X).Additive where
  map_add := by intros; ext; rfl

instance instAdditiveRestrictLeft (Y : B) :
    (restrictLeft (k := k) (A := A) (B := B) Y).Additive where
  map_add := by intros; ext; rfl

instance instPreservesLimitsRestrictRight (X : A) :
    PreservesLimitsOfSize.{max u v, max u v}
      (restrictRight (k := k) (A := A) (B := B) X) :=
  whiskeringLeft_preservesLimits.{max u v, max u v} (D := ModuleCat.{max u v} k) (inclRight X)

instance instPreservesColimitsRestrictRight (X : A) :
    PreservesColimitsOfSize.{max u v, max u v}
      (restrictRight (k := k) (A := A) (B := B) X) :=
  whiskeringLeft_preservesColimit.{max u v, max u v} (D := ModuleCat.{max u v} k) (inclRight X)

instance instPreservesFiniteLimitsRestrictRight (X : A) :
    PreservesFiniteLimits (restrictRight (k := k) (A := A) (B := B) X) :=
  inferInstanceAs
    (PreservesFiniteLimits
      ((Functor.whiskeringLeft B (A × B) (ModuleCat.{max u v} k)).obj (inclRight X)))

instance instPreservesFiniteColimitsRestrictRight (X : A) :
    PreservesFiniteColimits (restrictRight (k := k) (A := A) (B := B) X) :=
  inferInstanceAs
    (PreservesFiniteColimits
      ((Functor.whiskeringLeft B (A × B) (ModuleCat.{max u v} k)).obj (inclRight X)))

instance instPreservesHomologyRestrictRight (X : A) :
    (restrictRight (k := k) (A := A) (B := B) X).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance instPreservesLimitsRestrictLeft (Y : B) :
    PreservesLimitsOfSize.{max u v, max u v}
      (restrictLeft (k := k) (A := A) (B := B) Y) :=
  whiskeringLeft_preservesLimits.{max u v, max u v} (D := ModuleCat.{max u v} k) (inclLeft Y)

instance instPreservesColimitsRestrictLeft (Y : B) :
    PreservesColimitsOfSize.{max u v, max u v}
      (restrictLeft (k := k) (A := A) (B := B) Y) :=
  whiskeringLeft_preservesColimit.{max u v, max u v} (D := ModuleCat.{max u v} k) (inclLeft Y)

instance instPreservesFiniteLimitsRestrictLeft (Y : B) :
    PreservesFiniteLimits (restrictLeft (k := k) (A := A) (B := B) Y) :=
  inferInstanceAs
    (PreservesFiniteLimits
      ((Functor.whiskeringLeft A (A × B) (ModuleCat.{max u v} k)).obj (inclLeft Y)))

instance instPreservesFiniteColimitsRestrictLeft (Y : B) :
    PreservesFiniteColimits (restrictLeft (k := k) (A := A) (B := B) Y) :=
  inferInstanceAs
    (PreservesFiniteColimits
      ((Functor.whiskeringLeft A (A × B) (ModuleCat.{max u v} k)).obj (inclLeft Y)))

instance instPreservesHomologyRestrictLeft (Y : B) :
    (restrictLeft (k := k) (A := A) (B := B) Y).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Restriction of a principal projective `(A × B)`-module to `{X} × B` splits as a coproduct
of copies of `principalProj Z` indexed by `W ⟶ X`. -/
def restrictRightPrincipalProjIso (W : A) (Z : B) (X : A) :
    (restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)) ≅
      ∐ fun _ : W ⟶ X ↦ principalProj (k := k) Z := by
  let S : CMod k B := ∐ fun _ : W ⟶ X ↦ principalProj (k := k) Z
  let homMap (Y : B) : (((W, Z) ⟶ (X, Y)) →₀ k) →ₗ[k] S.obj Y :=
    Finsupp.linearCombination k fun fg : (W, Z) ⟶ (X, Y) ↦
      ((Sigma.ι (fun _ : W ⟶ X ↦ principalProj (k := k) Z) fg.1).app Y).hom
        (Finsupp.single fg.2 (1 : k))
  let hom : (restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)) ⟶ S :=
    { app := fun Y ↦ ModuleCat.ofHom (homMap Y)
      naturality := fun {Y₁ Y₂} g ↦ ModuleCat.hom_ext <|
        Finsupp.lhom_ext' fun fg₀ ↦ LinearMap.ext fun r ↦ by
          let fg : (W, Z) ⟶ (X, Y₁) := fg₀
          change homMap Y₂
              (((principalProj (k := k) (W, Z)).map (Prod.mkHom (𝟙 X) g)).hom
                (Finsupp.single fg r)) =
            (S.map g).hom (homMap Y₁ (Finsupp.single fg r))
          rw [principalProj_map_single]
          dsimp only [homMap]
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
          have h1 : (fg ≫ (Prod.mkHom (𝟙 X) g : (X, Y₁) ⟶ (X, Y₂))).1 = fg.1 :=
            Category.comp_id fg.1
          have h2 : (fg ≫ (Prod.mkHom (𝟙 X) g : (X, Y₁) ⟶ (X, Y₂))).2 = fg.2 ≫ g := rfl
          have hnat := DFunLike.congr_fun
            (congrArg ModuleCat.Hom.hom
              ((Sigma.ι (fun _ : W ⟶ X ↦ principalProj (k := k) Z) fg.1).naturality g))
            (Finsupp.single fg.2 (1 : k))
          change ((Sigma.ι (fun _ : W ⟶ X ↦ principalProj (k := k) Z) fg.1).app Y₂).hom
              (((principalProj (k := k) Z).map g).hom (Finsupp.single fg.2 (1 : k))) =
            (S.map g).hom (((Sigma.ι (fun _ : W ⟶ X ↦ principalProj (k := k) Z) fg.1).app Y₁).hom
              (Finsupp.single fg.2 (1 : k))) at hnat
          rw [principalProj_map_single] at hnat
          refine congrArg (r • ·) ?_
          rw [h1, h2]
          exact hnat }
  let inv : S ⟶ (restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)) :=
    Sigma.desc fun f : W ⟶ X ↦
      (principalProjHomEquiv Z
        ((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom f (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k))
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine NatTrans.ext <| funext fun Y ↦ ModuleCat.hom_ext <|
      Finsupp.lhom_ext' fun fg₀ ↦ LinearMap.ext fun r ↦ ?_
    let fg : (W, Z) ⟶ (X, Y) := fg₀
    have hcomp := Sigma.ι_comp_desc
      (fun f' : W ⟶ X ↦ (principalProjHomEquiv Z
        ((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom f' (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k))) fg.1
    have happ := DFunLike.congr_fun
      (congrArg (fun t : principalProj (k := k) Z ⟶ _ ↦ (t.app Y).hom) hcomp)
      (Finsupp.single fg.2 (1 : k))
    change (inv.app Y).hom
        (((Sigma.ι (fun _ : W ⟶ X ↦ principalProj (k := k) Z) fg.1).app Y).hom
          (Finsupp.single fg.2 (1 : k))) =
      ((((principalProjHomEquiv Z
        ((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k))).app Y).hom
        (Finsupp.single fg.2 (1 : k))) at happ
    have hsym : ((((principalProjHomEquiv Z
        ((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k))).app Y).hom
        (Finsupp.single fg.2 (1 : k))) =
        (1 : k) • (((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z))).map fg.2).hom
          (Finsupp.single (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k)) :=
      principalProjHomEquiv_symm_app_single Z _ _ fg.2 1
    change (inv.app Y).hom (homMap Y (Finsupp.single fg r)) = Finsupp.single fg r
    dsimp only [homMap]
    rw [Finsupp.linearCombination_single, map_smul, happ, hsym]
    change r • (1 : k) • ((principalProj (k := k) (W, Z)).map (Prod.mkHom (𝟙 X) fg.2)).hom
      (Finsupp.single (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k)) = _
    rw [one_smul, principalProj_map_single]
    change r • (Finsupp.single
      ((Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) ≫ Prod.mkHom (𝟙 X) fg.2) (1 : k) :
        ((W, Z) ⟶ (X, Y)) →₀ k) = Finsupp.single fg r
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (Finsupp.single · r) (Prod.hom_ext (by simp) (by simp))
  · refine Sigma.hom_ext _ _ fun f ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply (principalProjHomEquiv Z S).injective
    rw [principalProjHomEquiv_comp]
    have hsymm : principalProjHomEquiv Z
        ((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)))
        ((principalProjHomEquiv Z
          ((restrictRight (k := k) X).obj (principalProj (k := k) (W, Z)))).symm
          (Finsupp.single (Prod.mkHom f (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k))) =
        Finsupp.single (Prod.mkHom f (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k) :=
      LinearEquiv.apply_symm_apply _ _
    refine (congrArg (hom.app Z).hom hsymm).trans ?_
    change homMap Z (Finsupp.single (Prod.mkHom f (𝟙 Z) : (W, Z) ⟶ (X, Z)) (1 : k)) =
      ((Sigma.ι (fun _ : W ⟶ X ↦ principalProj (k := k) Z) f).app Z).hom
        (Finsupp.single (𝟙 Z) (1 : k))
    dsimp only [homMap]
    rw [Finsupp.linearCombination_single, one_smul]

/-- Restriction of a principal projective `(A × B)`-module to `A × {Y}` splits as a coproduct
of copies of `principalProj W` indexed by `Z ⟶ Y`. -/
def restrictLeftPrincipalProjIso (W : A) (Z : B) (Y : B) :
    (restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)) ≅
      ∐ fun _ : Z ⟶ Y ↦ principalProj (k := k) W := by
  let S : CMod k A := ∐ fun _ : Z ⟶ Y ↦ principalProj (k := k) W
  let homMap (X : A) : (((W, Z) ⟶ (X, Y)) →₀ k) →ₗ[k] S.obj X :=
    Finsupp.linearCombination k fun fg : (W, Z) ⟶ (X, Y) ↦
      ((Sigma.ι (fun _ : Z ⟶ Y ↦ principalProj (k := k) W) fg.2).app X).hom
        (Finsupp.single fg.1 (1 : k))
  let hom : (restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)) ⟶ S :=
    { app := fun X ↦ ModuleCat.ofHom (homMap X)
      naturality := fun {X₁ X₂} f ↦ ModuleCat.hom_ext <|
        Finsupp.lhom_ext' fun fg₀ ↦ LinearMap.ext fun r ↦ by
          let fg : (W, Z) ⟶ (X₁, Y) := fg₀
          change homMap X₂
              (((principalProj (k := k) (W, Z)).map (Prod.mkHom f (𝟙 Y))).hom
                (Finsupp.single fg r)) =
            (S.map f).hom (homMap X₁ (Finsupp.single fg r))
          rw [principalProj_map_single]
          dsimp only [homMap]
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
          have h1 : (fg ≫ (Prod.mkHom f (𝟙 Y) : (X₁, Y) ⟶ (X₂, Y))).1 = fg.1 ≫ f := rfl
          have h2 : (fg ≫ (Prod.mkHom f (𝟙 Y) : (X₁, Y) ⟶ (X₂, Y))).2 = fg.2 :=
            Category.comp_id fg.2
          have hnat := DFunLike.congr_fun
            (congrArg ModuleCat.Hom.hom
              ((Sigma.ι (fun _ : Z ⟶ Y ↦ principalProj (k := k) W) fg.2).naturality f))
            (Finsupp.single fg.1 (1 : k))
          change ((Sigma.ι (fun _ : Z ⟶ Y ↦ principalProj (k := k) W) fg.2).app X₂).hom
              (((principalProj (k := k) W).map f).hom (Finsupp.single fg.1 (1 : k))) =
            (S.map f).hom (((Sigma.ι (fun _ : Z ⟶ Y ↦ principalProj (k := k) W) fg.2).app X₁).hom
              (Finsupp.single fg.1 (1 : k))) at hnat
          rw [principalProj_map_single] at hnat
          refine congrArg (r • ·) ?_
          rw [h1, h2]
          exact hnat }
  let inv : S ⟶ (restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)) :=
    Sigma.desc fun g : Z ⟶ Y ↦
      (principalProjHomEquiv W
        ((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom (𝟙 W) g : (W, Z) ⟶ (W, Y)) (1 : k))
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine NatTrans.ext <| funext fun X ↦ ModuleCat.hom_ext <|
      Finsupp.lhom_ext' fun fg₀ ↦ LinearMap.ext fun r ↦ ?_
    let fg : (W, Z) ⟶ (X, Y) := fg₀
    have hcomp := Sigma.ι_comp_desc
      (fun g' : Z ⟶ Y ↦ (principalProjHomEquiv W
        ((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom (𝟙 W) g' : (W, Z) ⟶ (W, Y)) (1 : k))) fg.2
    have happ := DFunLike.congr_fun
      (congrArg (fun t : principalProj (k := k) W ⟶ _ ↦ (t.app X).hom) hcomp)
      (Finsupp.single fg.1 (1 : k))
    change (inv.app X).hom
        (((Sigma.ι (fun _ : Z ⟶ Y ↦ principalProj (k := k) W) fg.2).app X).hom
          (Finsupp.single fg.1 (1 : k))) =
      ((((principalProjHomEquiv W
        ((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) (1 : k))).app X).hom
        (Finsupp.single fg.1 (1 : k))) at happ
    have hsym : ((((principalProjHomEquiv W
        ((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)))).symm
        (Finsupp.single (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) (1 : k))).app X).hom
        (Finsupp.single fg.1 (1 : k))) =
        (1 : k) • (((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z))).map fg.1).hom
          (Finsupp.single (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) (1 : k)) :=
      principalProjHomEquiv_symm_app_single W _ _ fg.1 1
    change (inv.app X).hom (homMap X (Finsupp.single fg r)) = Finsupp.single fg r
    dsimp only [homMap]
    rw [Finsupp.linearCombination_single, map_smul, happ, hsym]
    change r • (1 : k) • ((principalProj (k := k) (W, Z)).map (Prod.mkHom fg.1 (𝟙 Y))).hom
      (Finsupp.single (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) (1 : k)) = _
    rw [one_smul, principalProj_map_single]
    change r • (Finsupp.single
      ((Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) ≫ Prod.mkHom fg.1 (𝟙 Y)) (1 : k) :
        ((W, Z) ⟶ (X, Y)) →₀ k) = Finsupp.single fg r
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (Finsupp.single · r) (Prod.hom_ext (by simp) (by simp))
  · refine Sigma.hom_ext _ _ fun g ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply (principalProjHomEquiv W S).injective
    rw [principalProjHomEquiv_comp]
    have hsymm : principalProjHomEquiv W
        ((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)))
        ((principalProjHomEquiv W
          ((restrictLeft (k := k) Y).obj (principalProj (k := k) (W, Z)))).symm
          (Finsupp.single (Prod.mkHom (𝟙 W) g : (W, Z) ⟶ (W, Y)) (1 : k))) =
        Finsupp.single (Prod.mkHom (𝟙 W) g : (W, Z) ⟶ (W, Y)) (1 : k) :=
      LinearEquiv.apply_symm_apply _ _
    refine (congrArg (hom.app W).hom hsymm).trans ?_
    change homMap W (Finsupp.single (Prod.mkHom (𝟙 W) g : (W, Z) ⟶ (W, Y)) (1 : k)) =
      ((Sigma.ι (fun _ : Z ⟶ Y ↦ principalProj (k := k) W) g).app W).hom
        (Finsupp.single (𝟙 W) (1 : k))
    dsimp only [homMap]
    rw [Finsupp.linearCombination_single, one_smul]

private theorem projective_of_retract {D : Type*} [Category* D] {P Q : D} [Projective Q]
    (h : Retract P Q) : Projective P where
  factors f e _ :=
    ⟨h.i ≫ Projective.factorThru (h.r ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, h.retract_assoc]⟩

private theorem small_hom_max {C : Type v} [SmallCategory C] (X Y : C) :
    Small.{max u v} (X ⟶ Y) :=
  ⟨⟨ULift.{max u v} (X ⟶ Y), ⟨Equiv.ulift.symm⟩⟩⟩

private def localFreeCover (V : CMod k (A × B)) : CMod k (A × B) :=
  ∐ fun p : (Σ W : A × B, V.obj W) ↦ principalProj (k := k) p.1

private def localFreeCoverπ (V : CMod k (A × B)) : localFreeCover V ⟶ V :=
  Sigma.desc fun p ↦ (principalProjHomEquiv p.1 V).symm p.2

private instance instEpiLocalFreeCoverπ (V : CMod k (A × B)) : Epi (localFreeCoverπ V) := by
  rw [NatTrans.epi_iff_epi_app]
  intro p
  rw [ModuleCat.epi_iff_surjective]
  intro x
  have hcomp := Sigma.ι_comp_desc (fun q : (Σ W : A × B, V.obj W) ↦
    (principalProjHomEquiv q.1 V).symm q.2) ⟨p, x⟩
  have happ := DFunLike.congr_fun
    (congrArg (fun t : principalProj (k := k) p ⟶ V ↦ (t.app p).hom) hcomp)
    (Finsupp.single (𝟙 p) (1 : k))
  simp only [NatTrans.comp_app, ModuleCat.hom_comp] at happ
  change ((localFreeCoverπ V).app p).hom _ = _ at happ
  exact ⟨_, happ.trans ((principalProjHomEquiv p V).apply_symm_apply x)⟩

private def localFreeRetract (P : CMod k (A × B)) [Projective P] :
    Retract P (localFreeCover P) where
  i := Projective.factorThru (𝟙 P) (localFreeCoverπ P)
  r := localFreeCoverπ P
  retract := Projective.factorThru_comp _ _

/-- The restriction `V_{(X,-)}` of a coproduct of principal projectives is free. -/
theorem isFreeCMod_restrictRight_sigma {I : Type*} [Small.{max u v} I]
    (w : I → A × B) [HasCoproduct fun i ↦ principalProj (k := k) (w i)] (X : A) :
    IsFreeCMod ((restrictRight (k := k) X).obj (∐ fun i ↦ principalProj (k := k) (w i))) := by
  have : HasCoproductsOfShape I (CMod k B) := Limits.hasCoproductsOfShape_of_small (CMod k B) I
  have : HasColimitsOfShape (Discrete I) (ModuleCat.{max u v} k) :=
    Limits.hasCoproductsOfShape_of_small (ModuleCat.{max u v} k) I
  have : PreservesColimitsOfShape (Discrete I) (restrictRight (k := k) (A := A) (B := B) X) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{max u v} k) (Discrete I) (inclRight X)
  have e₁ : (restrictRight (k := k) X).obj (∐ fun i ↦ principalProj (k := k) (w i)) ≅
      ∐ fun i : I ↦ (restrictRight (k := k) X).obj (principalProj (k := k) (w i)) :=
    PreservesCoproduct.iso (restrictRight (k := k) X) (fun i : I ↦ principalProj (k := k) (w i))
  refine IsFreeCMod.of_iso e₁.symm (IsFreeCMod.sigma _ fun i ↦ ?_)
  have : Small.{max u v} ((w i).1 ⟶ X) := small_hom_max (w i).1 X
  exact IsFreeCMod.of_iso_sigma (fun _ : (w i).1 ⟶ X ↦ (w i).2)
    (restrictRightPrincipalProjIso (w i).1 (w i).2 X)

/-- The restriction `V_{(-,Y)}` of a coproduct of principal projectives is free. -/
theorem isFreeCMod_restrictLeft_sigma {I : Type*} [Small.{max u v} I]
    (w : I → A × B) [HasCoproduct fun i ↦ principalProj (k := k) (w i)] (Y : B) :
    IsFreeCMod ((restrictLeft (k := k) Y).obj (∐ fun i ↦ principalProj (k := k) (w i))) := by
  have : HasCoproductsOfShape I (CMod k A) := Limits.hasCoproductsOfShape_of_small (CMod k A) I
  have : HasColimitsOfShape (Discrete I) (ModuleCat.{max u v} k) :=
    Limits.hasCoproductsOfShape_of_small (ModuleCat.{max u v} k) I
  have : PreservesColimitsOfShape (Discrete I) (restrictLeft (k := k) (A := A) (B := B) Y) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{max u v} k) (Discrete I) (inclLeft Y)
  have e₁ : (restrictLeft (k := k) Y).obj (∐ fun i ↦ principalProj (k := k) (w i)) ≅
      ∐ fun i : I ↦ (restrictLeft (k := k) Y).obj (principalProj (k := k) (w i)) :=
    PreservesCoproduct.iso (restrictLeft (k := k) Y) (fun i : I ↦ principalProj (k := k) (w i))
  refine IsFreeCMod.of_iso e₁.symm (IsFreeCMod.sigma _ fun i ↦ ?_)
  have : Small.{max u v} ((w i).2 ⟶ Y) := small_hom_max (w i).2 Y
  exact IsFreeCMod.of_iso_sigma (fun _ : (w i).2 ⟶ Y ↦ (w i).1)
    (restrictLeftPrincipalProjIso (w i).1 (w i).2 Y)

/-- Restriction `V ↦ V_{(X,-)}` preserves projectives. -/
instance instProjectiveRestrictRight (P : CMod k (A × B)) [Projective P] (X : A) :
    Projective ((restrictRight (k := k) X).obj P) := by
  have : Projective ((restrictRight (k := k) X).obj (localFreeCover P)) :=
    (isFreeCMod_restrictRight_sigma (fun p : (Σ W : A × B, P.obj W) ↦ p.1) X).projective
  exact projective_of_retract ((localFreeRetract P).map (restrictRight (k := k) X))

/-- Restriction `V ↦ V_{(-,Y)}` preserves projectives. -/
instance instProjectiveRestrictLeft (P : CMod k (A × B)) [Projective P] (Y : B) :
    Projective ((restrictLeft (k := k) Y).obj P) := by
  have : Projective ((restrictLeft (k := k) Y).obj (localFreeCover P)) :=
    (isFreeCMod_restrictLeft_sigma (fun p : (Σ W : A × B, P.obj W) ↦ p.1) Y).projective
  exact projective_of_retract ((localFreeRetract P).map (restrictLeft (k := k) Y))

end RestrictionFunctors

section HomologyAndRestrict

universe u v

private noncomputable def mapHomologicalComplexCompIso' {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] {ι : Type*} (c : ComplexShape ι) :
    (F ⋙ G).mapHomologicalComplex c ≅
      F.mapHomologicalComplex c ⋙ G.mapHomologicalComplex c :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by simp))
    (fun _ ↦ by ext; simp)

private noncomputable def mapProjectiveResolution {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (E : C ⥤ D) [E.Additive] [E.PreservesHomology]
    (hProj : ∀ P : C, Projective P → Projective (E.obj P))
    {X : C} (P : ProjectiveResolution X) : ProjectiveResolution (E.obj X) where
  complex := (E.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  projective n := hProj (P.complex.X n) (P.projective n)
  π := (E.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π ≫
    (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).hom.app X
  quasiIso := by
    have : QuasiIso ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) :=
      ⟨fun n ↦ HomologicalComplex.quasiIsoAt_map_of_preservesHomology P.π E n⟩
    exact quasiIso_comp _ _

/-- Left-derived functors commute with precomposition by an exact functor sending projectives
to projectives: `(E ⋙ G).leftDerived n ≅ E ⋙ G.leftDerived n`. -/
def leftDerivedExactCompIso {C D F : Type*} [Category* C] [Category* D] [Category* F]
    [Abelian C] [HasProjectiveResolutions C] [Abelian D] [HasProjectiveResolutions D] [Abelian F]
    (E : C ⥤ D) (G : D ⥤ F) [E.Additive] [E.PreservesHomology] [G.Additive]
    (hProj : ∀ P : C, Projective P → Projective (E.obj P)) (n : ℕ) :
    (E ⋙ G).leftDerived n ≅ E ⋙ G.leftDerived n :=
  NatIso.ofComponents
    (fun X ↦
      let P := projectiveResolution X
      let EP := mapProjectiveResolution E hProj P
      P.isoLeftDerivedObj (E ⋙ G) n ≪≫
        (HomologicalComplex.homologyFunctor F (ComplexShape.down ℕ) n).mapIso
          ((mapHomologicalComplexCompIso' E G (ComplexShape.down ℕ)).app P.complex) ≪≫
        (EP.isoLeftDerivedObj G n).symm)
    (fun {X Y} f ↦ by
      let P := projectiveResolution X
      let Q := projectiveResolution Y
      let EP := mapProjectiveResolution E hProj P
      let EQ := mapProjectiveResolution E hProj Q
      let φ := ProjectiveResolution.lift f P Q
      have hφ_hom : φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f :=
        ProjectiveResolution.lift_commutes f P Q
      have hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := ProjectiveResolution.lift_commutes_zero f P Q
      let Eφ : EP.complex ⟶ EQ.complex :=
        (E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ
      have hEφ_hom : Eφ ≫ EQ.π = EP.π ≫ (ChainComplex.single₀ D).map (E.map f) := by
        dsimp only [Eφ, EP, EQ, mapProjectiveResolution]
        have hnat :=
          (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).hom.naturality
            f
        calc (E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ ≫
              (E.mapHomologicalComplex (ComplexShape.down ℕ)).map Q.π ≫
              (HomologicalComplex.singleMapHomologicalComplex E _ 0).hom.app Y
            = ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map (φ ≫ Q.π)) ≫
              (HomologicalComplex.singleMapHomologicalComplex E _ 0).hom.app Y := by
              rw [Functor.map_comp, Category.assoc]
          _ = ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) ≫
              ((HomologicalComplex.single C (ComplexShape.down ℕ) 0 ⋙
                E.mapHomologicalComplex (ComplexShape.down ℕ)).map f ≫
              (HomologicalComplex.singleMapHomologicalComplex E _ 0).hom.app Y) := by
              rw [hφ_hom, Functor.map_comp, Category.assoc]; rfl
          _ = ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π ≫
              (HomologicalComplex.singleMapHomologicalComplex E _ 0).hom.app X) ≫
              (ChainComplex.single₀ D).map (E.map f) := by
              rw [hnat, ← Category.assoc]; rfl
      have hEφ : Eφ.f 0 ≫ EQ.π.f 0 = EP.π.f 0 ≫ E.map f := by
        simpa [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using
          HomologicalComplex.congr_hom hEφ_hom 0
      let H := HomologicalComplex.homologyFunctor F (ComplexShape.down ℕ) n
      let c := mapHomologicalComplexCompIso' E G (ComplexShape.down ℕ)
      have h1 : ((E ⋙ G).leftDerived n).map f ≫ (Q.isoLeftDerivedObj (E ⋙ G) n).hom =
          (P.isoLeftDerivedObj (E ⋙ G) n).hom ≫
            H.map (((E ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) :=
        ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ (E ⋙ G) n
      have h2 : H.map (((E ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).map φ) ≫
            H.map (c.hom.app Q.complex) =
          H.map (c.hom.app P.complex) ≫
            H.map ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map
              ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)) := by
        rw [← H.map_comp, ← H.map_comp]
        exact congrArg H.map (c.hom.naturality φ)
      have h3 : H.map ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map
            ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)) ≫
            (EQ.isoLeftDerivedObj G n).inv =
          (EP.isoLeftDerivedObj G n).inv ≫ (G.leftDerived n).map (E.map f) :=
        (ProjectiveResolution.isoLeftDerivedObj_inv_naturality
          (E.map f) EP EQ Eφ hEφ G n).symm
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.comp_map,
        Functor.comp_obj, Iso.app_hom]
      exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h1).trans <|
        ((Category.assoc _ _ _).trans
          (congrArg ((P.isoLeftDerivedObj (E ⋙ G) n).hom ≫ ·) (Category.assoc _ _ _).symm)).trans <|
        (congrArg (fun m ↦ (P.isoLeftDerivedObj (E ⋙ G) n).hom ≫
          m ≫ (EQ.isoLeftDerivedObj G n).inv) h2).trans <|
        (congrArg ((P.isoLeftDerivedObj (E ⋙ G) n).hom ≫ ·) (Category.assoc _ _ _)).trans <|
        (congrArg ((P.isoLeftDerivedObj (E ⋙ G) n).hom ≫ H.map (c.hom.app P.complex) ≫ ·)
          h3).trans <|
        (congrArg ((P.isoLeftDerivedObj (E ⋙ G) n).hom ≫ ·) (Category.assoc _ _ _).symm).trans
          (Category.assoc _ _ _).symm)

variable {k : Type u} [CommRing k] {A : Type v} [SmallCategory A] {B : Type v} [SmallCategory B]
variable [IsDirectedCat A] [IsDirectedCat B]

/-- Degree-zero vertical homology commutes with restriction to `{X} × B`:
`(\mathrm{H}^\ver_0(V))_{(X,-)} \cong \mathrm{H}^B_0(V_{(X,-)})` naturally in `V`. -/
def verHomologyZeroCompRestrictRightIso (X : A) :
    verHomologyZero (k := k) (A := A) (B := B) ⋙ restrictRight (k := k) X ≅
      restrictRight (k := k) X ⋙ cHomologyZero (k := k) (C := B) :=
  NatIso.ofComponents
    (fun V ↦
      NatIso.ofComponents
        (fun Y ↦
          have hsub : verSubmodule V (X, Y) =
              tildeSubmodule ((restrictRight (k := k) X).obj V) Y :=
            le_antisymm
              ((verSubmodule_le_iff (V := V) (p := (X, Y))
                (tildeSubmodule ((restrictRight (k := k) X).obj V) Y)).2
                fun _ hZ g v ↦ map_mem_tildeSubmodule ((restrictRight (k := k) X).obj V) hZ g v)
              ((tildeSubmodule_le_iff (V := (restrictRight (k := k) X).obj V) (X := Y)
                (verSubmodule V (X, Y))).2
                fun _ hZ g v ↦ map_mem_verSubmodule V hZ g v)
          (Submodule.quotEquivOfEq (verSubmodule V (X, Y))
            (tildeSubmodule ((restrictRight (k := k) X).obj V) Y) hsub).toModuleIso)
        (fun {Y₁ Y₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl))
    (fun {U V} α ↦ NatTrans.ext <| funext fun Y ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)

/-- Degree-zero horizontal homology commutes with restriction to `A × {Y}`:
`(\mathrm{H}^\hor_0(V))_{(-,Y)} \cong \mathrm{H}^A_0(V_{(-,Y)})` naturally in `V`. -/
def horHomologyZeroCompRestrictLeftIso (Y : B) :
    horHomologyZero (k := k) (A := A) (B := B) ⋙ restrictLeft (k := k) Y ≅
      restrictLeft (k := k) Y ⋙ cHomologyZero (k := k) (C := A) :=
  NatIso.ofComponents
    (fun V ↦
      NatIso.ofComponents
        (fun X ↦
          have hsub : horSubmodule V (X, Y) =
              tildeSubmodule ((restrictLeft (k := k) Y).obj V) X :=
            le_antisymm
              ((horSubmodule_le_iff (V := V) (p := (X, Y))
                (tildeSubmodule ((restrictLeft (k := k) Y).obj V) X)).2
                fun _ hW f v ↦ map_mem_tildeSubmodule ((restrictLeft (k := k) Y).obj V) hW f v)
              ((tildeSubmodule_le_iff (V := (restrictLeft (k := k) Y).obj V) (X := X)
                (horSubmodule V (X, Y))).2
                fun _ hW f v ↦ map_mem_horSubmodule V hW f v)
          (Submodule.quotEquivOfEq (horSubmodule V (X, Y))
            (tildeSubmodule ((restrictLeft (k := k) Y).obj V) X) hsub).toModuleIso)
        (fun {X₁ X₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl))
    (fun {U V} α ↦ NatTrans.ext <| funext fun X ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)

/-- For every `X : A` and `i : ℕ`, vertical homology commutes with restriction to `{X} × B`:
`(\mathrm{H}^\ver_i(V))_{(X,-)} \cong \mathrm{H}^B_i(V_{(X,-)})` naturally in `V`. -/
def restrictRightVerHomologyIso (X : A) (i : ℕ) :
    verHomology (k := k) (A := A) (B := B) i ⋙ restrictRight (k := k) X ≅
      restrictRight (k := k) X ⋙ cHomology (k := k) (C := B) i :=
  (leftDerivedCompExactIso (verHomologyZero (k := k) (A := A) (B := B))
      (restrictRight (k := k) X) i).symm ≪≫
    natIsoLeftDerived (verHomologyZeroCompRestrictRightIso (k := k) X) i ≪≫
    leftDerivedExactCompIso (restrictRight (k := k) X) (cHomologyZero (k := k) (C := B))
      (fun P _ ↦ instProjectiveRestrictRight P X) i

/-- For every `Y : B` and `i : ℕ`, horizontal homology commutes with restriction to `A × {Y}`:
`(\mathrm{H}^\hor_i(V))_{(-,Y)} \cong \mathrm{H}^A_i(V_{(-,Y)})` naturally in `V`. -/
def restrictLeftHorHomologyIso (Y : B) (i : ℕ) :
    horHomology (k := k) (A := A) (B := B) i ⋙ restrictLeft (k := k) Y ≅
      restrictLeft (k := k) Y ⋙ cHomology (k := k) (C := A) i :=
  (leftDerivedCompExactIso (horHomologyZero (k := k) (A := A) (B := B))
      (restrictLeft (k := k) Y) i).symm ≪≫
    natIsoLeftDerived (horHomologyZeroCompRestrictLeftIso (k := k) Y) i ≪≫
    leftDerivedExactCompIso (restrictLeft (k := k) Y) (cHomologyZero (k := k) (C := A))
      (fun P _ ↦ instProjectiveRestrictLeft P Y) i

end HomologyAndRestrict

section AcyclicityForGrothendieck

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [SmallCategory A] {B : Type v} [SmallCategory B]
variable [IsDirectedCat A] [IsDirectedCat B]

private theorem isFreeCMod_of_isZero {C : Type v} [SmallCategory C] {V : CMod k C}
    (hV : IsZero V) : IsFreeCMod V := by
  have hZero : IsZero (∐ fun i : PEmpty.{1} ↦ principalProj (k := k) (PEmpty.elim i : C)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun i ↦ PEmpty.elim i
  exact IsFreeCMod.of_iso_sigma (fun i : PEmpty.{1} ↦ (PEmpty.elim i : C)) (hV.iso hZero)

omit [IsDirectedCat B] in
theorem horSubmodule_principalProj_of_ne {W X : A} (hne : W ≠ X) (Z Y : B) :
    horSubmodule (k := k) (principalProj (k := k) (W, Z)) (X, Y) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | single fg r =>
    have h := map_mem_horSubmodule (principalProj (k := k) (W, Z))
      (homStrictRel_of_hom_ne fg.1 hne) fg.1
      (Finsupp.single (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) r)
    rw [principalProj_map_single] at h
    have heq : (Prod.mkHom (𝟙 W) fg.2 : (W, Z) ⟶ (W, Y)) ≫
        (Prod.mkHom fg.1 (𝟙 Y) : (W, Y) ⟶ (X, Y)) = fg :=
      Prod.hom_ext (by simp) (by simp)
    rwa [heq] at h

omit [IsDirectedCat A] [IsDirectedCat B] in
theorem horSubmodule_principalProj_self (W : A) (Z Y : B) :
    horSubmodule (k := k) (principalProj (k := k) (W, Z)) (W, Y) = ⊥ := by
  rw [eq_bot_iff, horSubmodule_le_iff]
  intro U hUW f x
  have hEmpty : IsEmpty ((W, Z) ⟶ (U, Y)) := ⟨fun fg ↦ hUW.2 ⟨fg.1⟩⟩
  rw [show x = 0 from Finsupp.ext fun fg ↦ hEmpty.elim fg, map_zero]
  exact Submodule.zero_mem _

omit [IsDirectedCat A] in
theorem verSubmodule_principalProj_of_ne (W X : A) {Z Y : B} (hne : Z ≠ Y) :
    verSubmodule (k := k) (principalProj (k := k) (W, Z)) (X, Y) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | single fg r =>
    have h := map_mem_verSubmodule (principalProj (k := k) (W, Z))
      (homStrictRel_of_hom_ne fg.2 hne) fg.2
      (Finsupp.single (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) r)
    rw [principalProj_map_single] at h
    have heq : (Prod.mkHom fg.1 (𝟙 Z) : (W, Z) ⟶ (X, Z)) ≫
        (Prod.mkHom (𝟙 X) fg.2 : (X, Z) ⟶ (X, Y)) = fg :=
      Prod.hom_ext (by simp) (by simp)
    rwa [heq] at h

omit [IsDirectedCat A] [IsDirectedCat B] in
theorem verSubmodule_principalProj_self (W X : A) (Z : B) :
    verSubmodule (k := k) (principalProj (k := k) (W, Z)) (X, Z) = ⊥ := by
  rw [eq_bot_iff, verSubmodule_le_iff]
  intro U hUZ g x
  have hEmpty : IsEmpty ((W, Z) ⟶ (X, U)) := ⟨fun fg ↦ hUZ.2 ⟨fg.2⟩⟩
  rw [show x = 0 from Finsupp.ext fun fg ↦ hEmpty.elim fg, map_zero]
  exact Submodule.zero_mem _

omit [IsDirectedCat B] in
/-- For `X ≠ W`, restricting `\mathrm{H}^\hor_0(M(W, Z))` to `{X} × B` yields the zero module. -/
theorem isZero_restrictRight_horHomologyZero_principalProj_of_ne {W X : A} (hne : X ≠ W) (Z : B) :
    IsZero ((restrictRight (k := k) X).obj
      ((horHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z)))) := by
  refine isZero_cMod_of_forall fun Y ↦ ?_
  rw [IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (Submodule.Quotient.mk x : (principalProj (k := k) (W, Z)).obj (X, Y) ⧸
    horSubmodule (k := k) (principalProj (k := k) (W, Z)) (X, Y)) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2
    (horSubmodule_principalProj_of_ne (k := k) hne.symm Z Y ▸ trivial)

omit [IsDirectedCat A] [IsDirectedCat B] in
/-- For `X = W`, restricting `\mathrm{H}^\hor_0(M(W, Z))` to `{W} × B` is isomorphic to
`\bigoplus_{W ⟶ W} M^B(Z)`. -/
def restrictRightHorHomologyZeroPrincipalProjSelfIso (W : A) (Z : B) :
    (restrictRight (k := k) W).obj
      ((horHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z))) ≅
    ∐ fun _ : W ⟶ W ↦ principalProj (k := k) Z :=
  have e : (restrictRight (k := k) W).obj
      ((horHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z))) ≅
      (restrictRight (k := k) W).obj (principalProj (k := k) (W, Z)) :=
    NatIso.ofComponents
      (fun Y ↦
        (Submodule.quotEquivOfEqBot _ (horSubmodule_principalProj_self (k := k) W Z Y)).toModuleIso)
      (fun {Y₁ Y₂} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)
  e ≪≫ restrictRightPrincipalProjIso W Z W

omit [IsDirectedCat A] in
/-- For `Y ≠ Z`, restricting `\mathrm{H}^\ver_0(M(W, Z))` to `A × {Y}` yields the zero module. -/
theorem isZero_restrictLeft_verHomologyZero_principalProj_of_ne (W : A) {Z Y : B} (hne : Y ≠ Z) :
    IsZero ((restrictLeft (k := k) Y).obj
      ((verHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z)))) := by
  refine isZero_cMod_of_forall fun X ↦ ?_
  rw [IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext <| LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (Submodule.Quotient.mk x : (principalProj (k := k) (W, Z)).obj (X, Y) ⧸
    verSubmodule (k := k) (principalProj (k := k) (W, Z)) (X, Y)) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2
    (verSubmodule_principalProj_of_ne (k := k) W X hne.symm ▸ trivial)

omit [IsDirectedCat A] [IsDirectedCat B] in
/-- For `Y = Z`, restricting `\mathrm{H}^\ver_0(M(W, Z))` to `A × {Z}` is isomorphic to
`\bigoplus_{Z ⟶ Z} M^A(W)`. -/
def restrictLeftVerHomologyZeroPrincipalProjSelfIso (W : A) (Z : B) :
    (restrictLeft (k := k) Z).obj
      ((verHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z))) ≅
    ∐ fun _ : Z ⟶ Z ↦ principalProj (k := k) W :=
  have e : (restrictLeft (k := k) Z).obj
      ((verHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z))) ≅
      (restrictLeft (k := k) Z).obj (principalProj (k := k) (W, Z)) :=
    NatIso.ofComponents
      (fun X ↦
        (Submodule.quotEquivOfEqBot _ (verSubmodule_principalProj_self (k := k) W X Z)).toModuleIso)
      (fun {X₁ X₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)
  e ≪≫ restrictLeftPrincipalProjIso W Z Z

omit [IsDirectedCat B] in
private theorem isFreeCMod_restrictRight_horHomologyZero_principalProj
    (W : A) (Z : B) (X : A) :
    IsFreeCMod ((restrictRight (k := k) X).obj
      ((horHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z)))) := by
  classical
  by_cases h : X = W
  · subst h
    have : Small.{max u v} (X ⟶ X) := small_hom_max X X
    exact IsFreeCMod.of_iso_sigma (fun _ : X ⟶ X ↦ Z)
      (restrictRightHorHomologyZeroPrincipalProjSelfIso X Z)
  · exact isFreeCMod_of_isZero
      (isZero_restrictRight_horHomologyZero_principalProj_of_ne h Z)

omit [IsDirectedCat A] in
private theorem isFreeCMod_restrictLeft_verHomologyZero_principalProj
    (W : A) (Z : B) (Y : B) :
    IsFreeCMod ((restrictLeft (k := k) Y).obj
      ((verHomologyZero (k := k) (A := A) (B := B)).obj (principalProj (k := k) (W, Z)))) := by
  classical
  by_cases h : Y = Z
  · subst h
    have : Small.{max u v} (Y ⟶ Y) := small_hom_max Y Y
    exact IsFreeCMod.of_iso_sigma (fun _ : Y ⟶ Y ↦ W)
      (restrictLeftVerHomologyZeroPrincipalProjSelfIso W Y)
  · exact isFreeCMod_of_isZero
      (isZero_restrictLeft_verHomologyZero_principalProj_of_ne W h)

omit [IsDirectedCat B] in
/-- For every projective `(A × B)`-module `P` and every `q : ℕ`,
`\mathrm{H}^\ver_{q+1}(\mathrm{H}^\hor_0(P)) = 0`. -/
theorem isZero_verHomology_succ_horHomologyZero_of_projective
    (P : CMod k (A × B)) [Projective P] (q : ℕ) :
    IsZero ((verHomology (k := k) (A := A) (B := B) (q + 1)).obj
      ((horHomologyZero (k := k) (A := A) (B := B)).obj P)) := by
  refine isZero_cMod_of_forall fun ⟨X, Y⟩ ↦ ?_
  let G : CMod k (A × B) ⥤ CMod k B :=
    horHomologyZero (k := k) (A := A) (B := B) ⋙ restrictRight (k := k) X
  let I : Type (max u v) := Σ W : A × B, P.obj W
  have : PreservesColimitsOfShape (Discrete I) (horHomologyZero (k := k) (A := A) (B := B)) :=
    inferInstance
  have : PreservesColimitsOfShape (Discrete I) (restrictRight (k := k) (A := A) (B := B) X) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{max u v} k) (Discrete I) (inclRight X)
  have : PreservesColimitsOfShape (Discrete I) G :=
    Limits.comp_preservesColimitsOfShape _ (restrictRight (k := k) X)
  have eGF : G.obj (localFreeCover P) ≅ ∐ fun p : I ↦ G.obj (principalProj (k := k) p.1) :=
    PreservesCoproduct.iso G (fun p : I ↦ principalProj (k := k) p.1)
  have : Projective (G.obj (localFreeCover P)) :=
    (IsFreeCMod.of_iso eGF.symm <| IsFreeCMod.sigma _ fun p ↦
      isFreeCMod_restrictRight_horHomologyZero_principalProj p.1.1 p.1.2 X).projective
  have : Projective (G.obj P) := projective_of_retract ((localFreeRetract P).map G)
  have hZeroRestr : IsZero ((restrictRight (k := k) X).obj
      ((verHomology (k := k) (A := A) (B := B) (q + 1)).obj
        ((horHomologyZero (k := k) (A := A) (B := B)).obj P))) :=
    (isZero_cHomology_succ_of_projective (G.obj P) q).of_iso
      ((restrictRightVerHomologyIso (k := k) X (q + 1)).app
        ((horHomologyZero (k := k) (A := A) (B := B)).obj P))
  exact Functor.map_isZero ((evaluation B (ModuleCat.{max u v} k)).obj Y) hZeroRestr

omit [IsDirectedCat A] in
/-- For every projective `(A × B)`-module `P` and every `q : ℕ`,
`\mathrm{H}^\hor_{q+1}(\mathrm{H}^\ver_0(P)) = 0`. -/
theorem isZero_horHomology_succ_verHomologyZero_of_projective
    (P : CMod k (A × B)) [Projective P] (q : ℕ) :
    IsZero ((horHomology (k := k) (A := A) (B := B) (q + 1)).obj
      ((verHomologyZero (k := k) (A := A) (B := B)).obj P)) := by
  refine isZero_cMod_of_forall fun ⟨X, Y⟩ ↦ ?_
  let G : CMod k (A × B) ⥤ CMod k A :=
    verHomologyZero (k := k) (A := A) (B := B) ⋙ restrictLeft (k := k) Y
  let I : Type (max u v) := Σ W : A × B, P.obj W
  have : PreservesColimitsOfShape (Discrete I) (verHomologyZero (k := k) (A := A) (B := B)) :=
    inferInstance
  have : PreservesColimitsOfShape (Discrete I) (restrictLeft (k := k) (A := A) (B := B) Y) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{max u v} k) (Discrete I) (inclLeft Y)
  have : PreservesColimitsOfShape (Discrete I) G :=
    Limits.comp_preservesColimitsOfShape _ (restrictLeft (k := k) Y)
  have eGF : G.obj (localFreeCover P) ≅ ∐ fun p : I ↦ G.obj (principalProj (k := k) p.1) :=
    PreservesCoproduct.iso G (fun p : I ↦ principalProj (k := k) p.1)
  have : Projective (G.obj (localFreeCover P)) :=
    (IsFreeCMod.of_iso eGF.symm <| IsFreeCMod.sigma _ fun p ↦
      isFreeCMod_restrictLeft_verHomologyZero_principalProj p.1.1 p.1.2 Y).projective
  have : Projective (G.obj P) := projective_of_retract ((localFreeRetract P).map G)
  have hZeroRestr : IsZero ((restrictLeft (k := k) Y).obj
      ((horHomology (k := k) (A := A) (B := B) (q + 1)).obj
        ((verHomologyZero (k := k) (A := A) (B := B)).obj P))) :=
    (isZero_cHomology_succ_of_projective (G.obj P) q).of_iso
      ((restrictLeftHorHomologyIso (k := k) Y (q + 1)).app
        ((verHomologyZero (k := k) (A := A) (B := B)).obj P))
  exact Functor.map_isZero ((evaluation A (ModuleCat.{max u v} k)).obj X) hZeroRestr

end AcyclicityForGrothendieck

end Papers.arxiv_2407_20428

end
