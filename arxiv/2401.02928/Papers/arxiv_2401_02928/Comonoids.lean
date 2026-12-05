module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Positselski, "The categories of
   corings and coalgebras over a ring are locally countably presentable", arXiv:2401.02928,
   https://arxiv.org/abs/2401.02928, DOI: https://doi.org/10.1007/s10474-025-01538-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Presentable.Equifier
public import PaperLib.CategoryTheory.Presentable.Inserter
public import PaperLib.CategoryTheory.Presentable.Product
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2401_02928.CoalgebraDefs

import PaperLib.CategoryTheory.Presentable.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.Data.Rat.Encodable
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Accessibility of Comonoid and Cocommutative Comonoid Categories

This module formalizes Section 2 (*Comonoid Objects in Monoidal Categories*) of Leonid
Positselski's paper *The categories of corings and coalgebras over a ring are locally countably
presentable* (`arXiv:2401.02928`, `Theorem 2.1`):

1. **Joint `κ`-accessibility of the tensor product (`isCardinalAccessible_tensorBifunctor`)**:
   If `M` is a monoidal category whose left and right tensor functors `tensorLeft X` and
   `tensorRight X` are `κ`-accessible for every `X : M`, then the uncurried monoidal product
   `tensorBifunctor M : M × M ⥤ M` is `κ`-accessible.
2. **Pre-comonoid inserter category (`ComonPreCat M`)**:
   Following Positselski's two-step construction, `ComonPreCat M` is defined as the inserter of
   `C ↦ (C, C)` and `C ↦ (C ⊗ C, 𝟙_ M)` into `M × M`. By `Inserter.isCardinalAccessibleCategory`,
   when `M` is `κ`-accessible with `μ`-indexed chain colimits (`ℵ₀ ≤ μ < κ`) and separately
   `κ`-accessible tensor product, `ComonPreCat M` is `κ`-accessible with `μ`-chain colimits, and
   an object `(C, (Δ, ε))` is `κ`-presentable iff `C` is `κ`-presentable in `M`.
3. **Theorem 2.1 (`comonoids_accessible_theorem`, `cocomm_comonoids_accessible_theorem`)**:
   Realizing `Comon M` (resp. `CommComon M` when `M` is braided/symmetric monoidal) as an equifier
   over `ComonPreCat M` imposing coassociativity and left/right counitality (resp. plus
   cocommutativity), `Equifier.isCardinalAccessibleCategory` yields that `Comon M` (resp.
   `CommComon M`) is `κ`-accessible, and an object is `κ`-presentable iff its underlying object in
   `M` is `κ`-presentable.
4. **Non-degenerate `[Nontrivial]` witness (`comonoids_nontrivial_witness`)**:
   Instantiates Theorem 2.1(a, b) on `ModuleCat.{0} ℤ` and `ModuleCat.{0} ℚ` with
   `(κ, μ) = (ℵ₁, ℵ₀)`, verifying `Nontrivial` for `ModuleCat.{0} ℤ`, `Comon (ModuleCat.{0} ℤ)`,
   and `CommComon (ModuleCat.{0} ℤ)`, `ℵ₁`-accessibility of `Comon` and `CommComon`, and
   `ℵ₁`-presentability of trivial comonoids and the countably generated free coalgebra `ℕ →₀ ℤ`.

## Main declarations

- `Papers.«arxiv-2401.02928».preservesColimitsOfShape_prod'`,
  `Papers.«arxiv-2401.02928».isCardinalAccessible_prod'`.
- `Papers.«arxiv-2401.02928».tensorBifunctor`,
  `Papers.«arxiv-2401.02928».tensorBifunctor_obj`,
  `Papers.«arxiv-2401.02928».tensorBifunctor_map`,
  `Papers.«arxiv-2401.02928».isCardinalAccessible_tensorBifunctor`.
- `Papers.«arxiv-2401.02928».comonPreF`, `Papers.«arxiv-2401.02928».comonPreF_obj`,
  `Papers.«arxiv-2401.02928».comonPreF_map`,
  `Papers.«arxiv-2401.02928».comonPreG`, `Papers.«arxiv-2401.02928».comonPreG_obj`,
  `Papers.«arxiv-2401.02928».comonPreG_map`,
  `Papers.«arxiv-2401.02928».ComonPreCat`, `Papers.«arxiv-2401.02928».ComonPreCat.forget`,
  `Papers.«arxiv-2401.02928».comonPreCat_isCardinalAccessibleCategory`,
  `Papers.«arxiv-2401.02928».comonPreCat_isCardinalPresentable_iff`.
- `Papers.«arxiv-2401.02928».tripleTensorRight`,
  `Papers.«arxiv-2401.02928».tripleTensorRight_obj`,
  `Papers.«arxiv-2401.02928».tripleTensorRight_map`,
  `Papers.«arxiv-2401.02928».comonEqF`, `Papers.«arxiv-2401.02928».comonEqF_obj`,
  `Papers.«arxiv-2401.02928».comonEqF_map`,
  `Papers.«arxiv-2401.02928».comonEqG`, `Papers.«arxiv-2401.02928».comonEqG_obj`,
  `Papers.«arxiv-2401.02928».comonEqG_map`,
  `Papers.«arxiv-2401.02928».comonEqPhi`, `Papers.«arxiv-2401.02928».comonEqPhi_app`,
  `Papers.«arxiv-2401.02928».comonEqPsi`, `Papers.«arxiv-2401.02928».comonEqPsi_app`,
  `Papers.«arxiv-2401.02928».equifierEquivComon`,
  `Papers.«arxiv-2401.02928».comon_isCardinalAccessibleCategory`,
  `Papers.«arxiv-2401.02928».comon_isCardinalPresentable_iff`,
  `Papers.«arxiv-2401.02928».comonoids_accessible_theorem`.
- `Papers.«arxiv-2401.02928».commComonEqF`, `Papers.«arxiv-2401.02928».commComonEqF_obj`,
  `Papers.«arxiv-2401.02928».commComonEqF_map`,
  `Papers.«arxiv-2401.02928».commComonEqG`, `Papers.«arxiv-2401.02928».commComonEqG_obj`,
  `Papers.«arxiv-2401.02928».commComonEqG_map`,
  `Papers.«arxiv-2401.02928».commComonEqPhi`, `Papers.«arxiv-2401.02928».commComonEqPhi_app`,
  `Papers.«arxiv-2401.02928».commComonEqPsi`, `Papers.«arxiv-2401.02928».commComonEqPsi_app`,
  `Papers.«arxiv-2401.02928».equifierEquivCommComon`,
  `Papers.«arxiv-2401.02928».commComon_isCardinalAccessibleCategory`,
  `Papers.«arxiv-2401.02928».commComon_isCardinalPresentable_iff`,
  `Papers.«arxiv-2401.02928».cocomm_comonoids_accessible_theorem`.
- `Papers.«arxiv-2401.02928».comonoids_nontrivial_witness`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 2
(`\label{monoidal-secn}`, `arXiv:2401.02928`):
- `\label{comonoids-accessible-theorem}` (Theorem 2.1(a)):
  `isCardinalAccessible_tensorBifunctor`, `ComonPreCat`,
  `comonPreCat_isCardinalAccessibleCategory`, `comonPreCat_isCardinalPresentable_iff`,
  `equifierEquivComon`, `comon_isCardinalAccessibleCategory`,
  `comon_isCardinalPresentable_iff`, `comonoids_accessible_theorem`.
- `\label{comonoids-accessible-theorem}` (Theorem 2.1(b)):
  `equifierEquivCommComon`, `commComon_isCardinalAccessibleCategory`,
  `commComon_isCardinalPresentable_iff`, `cocomm_comonoids_accessible_theorem`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

/-! ### 1. Product-Functor Preservation and Joint `κ`-Accessibility of `⊗` -/

section TensorBifunctor

/-- Helper: lift a cocone on `D ⋙ CategoryTheory.Prod.fst C₁ C₂` together with the second
coordinate of `c` into a cocone on `D`. -/
private def liftCoconeFst {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} (c : Cocone D)
    (s₁ : Cocone (D ⋙ CategoryTheory.Prod.fst C₁ C₂)) : Cocone D where
  pt := (s₁.pt, c.pt.2)
  ι :=
    { app := fun j ↦ (s₁.ι.app j, (c.ι.app j).2)
      naturality := fun j₁ j₂ f ↦ by
        ext
        · simpa using s₁.ι.naturality f
        · let ι₁ : (D.obj j₁).2 ⟶ c.pt.2 := (c.ι.app j₁).2
          let ι₂ : (D.obj j₂).2 ⟶ c.pt.2 := (c.ι.app j₂).2
          have hw : (D.map f).2 ≫ ι₂ = ι₁ := congrArg _root_.Prod.snd (c.w f)
          change (D.map f).2 ≫ ι₂ = ι₁ ≫ 𝟙 c.pt.2
          rw [hw, Category.comp_id] }

/-- Helper: `CategoryTheory.Prod.fst C₁ C₂` preserves every colimit cocone. -/
private def isColimitMapCoconeFst {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((CategoryTheory.Prod.fst C₁ C₂).mapCocone c) where
  desc s₁ := (hc.desc (liftCoconeFst c s₁)).1
  fac s₁ j := congrArg _root_.Prod.fst (hc.fac (liftCoconeFst c s₁) j)
  uniq s₁ m₁ hm₁ := by
    have huniq : (m₁, 𝟙 c.pt.2) = hc.desc (liftCoconeFst c s₁) := by
      refine hc.uniq (liftCoconeFst c s₁) (m₁, 𝟙 c.pt.2) fun j ↦ ?_
      ext
      · exact hm₁ j
      · exact Category.comp_id _
    exact congrArg _root_.Prod.fst huniq

/-- Helper: lift a cocone on `D ⋙ CategoryTheory.Prod.snd C₁ C₂` together with the first
coordinate of `c` into a cocone on `D`. -/
private def liftCoconeSnd {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} (c : Cocone D)
    (s₂ : Cocone (D ⋙ CategoryTheory.Prod.snd C₁ C₂)) : Cocone D where
  pt := (c.pt.1, s₂.pt)
  ι :=
    { app := fun j ↦ ((c.ι.app j).1, s₂.ι.app j)
      naturality := fun j₁ j₂ f ↦ by
        ext
        · let ι₁ : (D.obj j₁).1 ⟶ c.pt.1 := (c.ι.app j₁).1
          let ι₂ : (D.obj j₂).1 ⟶ c.pt.1 := (c.ι.app j₂).1
          have hw : (D.map f).1 ≫ ι₂ = ι₁ := congrArg _root_.Prod.fst (c.w f)
          change (D.map f).1 ≫ ι₂ = ι₁ ≫ 𝟙 c.pt.1
          rw [hw, Category.comp_id]
        · simpa using s₂.ι.naturality f }

/-- Helper: `CategoryTheory.Prod.snd C₁ C₂` preserves every colimit cocone. -/
private def isColimitMapCoconeSnd {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] {J : Type w} [Category.{w'} J]
    {D : J ⥤ C₁ × C₂} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((CategoryTheory.Prod.snd C₁ C₂).mapCocone c) where
  desc s₂ := (hc.desc (liftCoconeSnd c s₂)).2
  fac s₂ j := congrArg _root_.Prod.snd (hc.fac (liftCoconeSnd c s₂) j)
  uniq s₂ m₂ hm₂ := by
    have huniq : (𝟙 c.pt.1, m₂) = hc.desc (liftCoconeSnd c s₂) := by
      refine hc.uniq (liftCoconeSnd c s₂) (𝟙 c.pt.1, m₂) fun j ↦ ?_
      ext
      · exact Category.comp_id _
      · exact hm₂ j
    exact congrArg _root_.Prod.snd huniq

/-- If `F₁ : K ⥤ C₁` and `F₂ : K ⥤ C₂` preserve colimits of shape `J`, then so does `F₁.prod' F₂`.
-/
theorem preservesColimitsOfShape_prod' {K : Type u₁} [Category.{v₁} K]
    {C₁ : Type u₂} [Category.{v₂} C₁] {C₂ : Type u₃} [Category.{v₃} C₂]
    (F₁ : K ⥤ C₁) (F₂ : K ⥤ C₂) (J : Type w) [Category.{w'} J]
    [PreservesColimitsOfShape J F₁] [PreservesColimitsOfShape J F₂] :
    PreservesColimitsOfShape J (F₁.prod' F₂) where
  preservesColimit {D} :=
    { preserves := fun {c} hc ↦ by
        refine ⟨CategoryTheory.Prod.isColimitOfPair ((F₁.prod' F₂).mapCocone c) ?_ ?_⟩
        · have hc₁ : IsColimit (F₁.mapCocone c) := isColimitOfPreserves F₁ hc
          let e : D ⋙ F₁.prod' F₂ ⋙ CategoryTheory.Prod.fst C₁ C₂ ≅ D ⋙ F₁ :=
            Functor.isoWhiskerLeft D (F₁.prod'CompFst F₂)
          have hpre := (IsColimit.precomposeInvEquiv e (F₁.mapCocone c)).symm hc₁
          refine IsColimit.ofIsoColimit hpre (Cocone.ext (Iso.refl _) fun j ↦ ?_)
          change ((𝟙 (F₁.obj (D.obj j)) ≫ F₁.map (c.ι.app j)) ≫ 𝟙 _) =
            F₁.map (c.ι.app j)
          simp
        · have hc₂ : IsColimit (F₂.mapCocone c) := isColimitOfPreserves F₂ hc
          let e : D ⋙ F₁.prod' F₂ ⋙ CategoryTheory.Prod.snd C₁ C₂ ≅ D ⋙ F₂ :=
            Functor.isoWhiskerLeft D (F₁.prod'CompSnd F₂)
          have hpre := (IsColimit.precomposeInvEquiv e (F₂.mapCocone c)).symm hc₂
          refine IsColimit.ofIsoColimit hpre (Cocone.ext (Iso.refl _) fun j ↦ ?_)
          change ((𝟙 (F₂.obj (D.obj j)) ≫ F₂.map (c.ι.app j)) ≫ 𝟙 _) =
            F₂.map (c.ι.app j)
          simp }

/-- `Functor.diag K` preserves colimits of every shape `J`. -/
private theorem preservesColimitsOfShape_diag (K : Type u₁) [Category.{v₁} K]
    (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (Functor.diag K) :=
  preservesColimitsOfShape_prod' (𝟭 K) (𝟭 K) J

/-- If `F₁ : K ⥤ C₁` and `F₂ : K ⥤ C₂` are `κ`-accessible, then `F₁.prod' F₂` is `κ`-accessible.
-/
theorem isCardinalAccessible_prod' {K : Type u₁} [Category.{v₁} K]
    {C₁ : Type u₂} [Category.{v₂} C₁] {C₂ : Type u₃} [Category.{v₃} C₂]
    (F₁ : K ⥤ C₁) (F₂ : K ⥤ C₂) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ] :
    (F₁.prod' F₂).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : PreservesColimitsOfShape J F₁ := F₁.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfShape J F₂ := F₂.preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact preservesColimitsOfShape_prod' F₁ F₂ J

/-- `Functor.diag K` is `κ`-accessible for every regular cardinal `κ`. -/
private theorem isCardinalAccessible_diag (K : Type u₁) [Category.{v₁} K]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (Functor.diag K).IsCardinalAccessible κ :=
  isCardinalAccessible_prod' (𝟭 K) (𝟭 K) κ

/-- The uncurried monoidal product functor `M × M ⥤ M` sending `(X, Y)` to `X ⊗ Y` and `(f, g)`
to `f ⊗ₘ g`. -/
@[expose]
def tensorBifunctor (M : Type u₁) [Category.{v₁} M] [MonoidalCategory.{v₁} M] : M × M ⥤ M where
  obj X := X.1 ⊗ X.2
  map f := f.1 ⊗ₘ f.2
  map_id X := by simp
  map_comp f g := by simp

@[simp]
theorem tensorBifunctor_obj {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    (X : M × M) : (tensorBifunctor M).obj X = X.1 ⊗ X.2 :=
  rfl

@[simp]
theorem tensorBifunctor_map {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    {X Y : M × M} (f : X ⟶ Y) : (tensorBifunctor M).map f = f.1 ⊗ₘ f.2 :=
  rfl

/-- Helper: given a cocone `s` under `D ⋙ tensorBifunctor M` with `IsFiltered J`, extend `s` to
arbitrary pairs `(j₁, j₂)` via a common upper bound in `J`. -/
private noncomputable def tensorCross {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    {J : Type w} [Category.{w'} J] [IsFiltered J] {D : J ⥤ M × M}
    (s : Cocone (D ⋙ tensorBifunctor M)) (j₁ j₂ : J) :
    (D.obj j₁).1 ⊗ (D.obj j₂).2 ⟶ s.pt :=
  ((D.map (IsFiltered.leftToMax j₁ j₂)).1 ⊗ₘ
      (D.map (IsFiltered.rightToMax j₁ j₂)).2) ≫ s.ι.app (IsFiltered.max j₁ j₂)

/-- Helper: `tensorCross s j₁ j₂` is independent of the chosen upper bound `m` and maps
`u₁ : j₁ ⟶ m`, `u₂ : j₂ ⟶ m`. -/
private lemma tensorCross_eq {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    {J : Type w} [Category.{w'} J] [IsFiltered J] {D : J ⥤ M × M}
    (s : Cocone (D ⋙ tensorBifunctor M)) {j₁ j₂ m : J} (u₁ : j₁ ⟶ m) (u₂ : j₂ ⟶ m) :
    ((D.map u₁).1 ⊗ₘ (D.map u₂).2) ≫ s.ι.app m = tensorCross s j₁ j₂ := by
  let ι (j : J) : (D.obj j).1 ⊗ (D.obj j).2 ⟶ s.pt := s.ι.app j
  let m₀ := IsFiltered.max j₁ j₂
  let a₁ : j₁ ⟶ m₀ := IsFiltered.leftToMax j₁ j₂
  let a₂ : j₂ ⟶ m₀ := IsFiltered.rightToMax j₁ j₂
  let n₀ := IsFiltered.max m m₀
  let p : m ⟶ n₀ := IsFiltered.leftToMax m m₀
  let q : m₀ ⟶ n₀ := IsFiltered.rightToMax m m₀
  let n₁ := IsFiltered.coeq (u₁ ≫ p) (a₁ ≫ q)
  let h₁ : n₀ ⟶ n₁ := IsFiltered.coeqHom (u₁ ≫ p) (a₁ ≫ q)
  have hu₁ : (u₁ ≫ p) ≫ h₁ = (a₁ ≫ q) ≫ h₁ := IsFiltered.coeq_condition (u₁ ≫ p) (a₁ ≫ q)
  let n₂ := IsFiltered.coeq (u₂ ≫ p ≫ h₁) (a₂ ≫ q ≫ h₁)
  let h₂ : n₁ ⟶ n₂ := IsFiltered.coeqHom (u₂ ≫ p ≫ h₁) (a₂ ≫ q ≫ h₁)
  let v : m ⟶ n₂ := p ≫ h₁ ≫ h₂
  let w : m₀ ⟶ n₂ := q ≫ h₁ ≫ h₂
  have hv₁ : u₁ ≫ v = a₁ ≫ w := by
    have hstep := congrArg (· ≫ h₂) hu₁
    simpa only [v, w, Category.assoc] using hstep
  have hv₂ : u₂ ≫ v = a₂ ≫ w := by
    simpa only [v, w, Category.assoc] using
      IsFiltered.coeq_condition (u₂ ≫ p ≫ h₁) (a₂ ≫ q ≫ h₁)
  have hsv : ((D.map v).1 ⊗ₘ (D.map v).2) ≫ ι n₂ = ι m := s.w v
  have hsw : ((D.map w).1 ⊗ₘ (D.map w).2) ≫ ι n₂ = ι m₀ := s.w w
  calc ((D.map u₁).1 ⊗ₘ (D.map u₂).2) ≫ ι m
      = ((D.map u₁).1 ⊗ₘ (D.map u₂).2) ≫
          ((D.map v).1 ⊗ₘ (D.map v).2) ≫ ι n₂ := by rw [hsv]
    _ = ((D.map (u₁ ≫ v)).1 ⊗ₘ (D.map (u₂ ≫ v)).2) ≫ ι n₂ := by
          have h₁' : (D.map u₁).1 ≫ (D.map v).1 = (D.map (u₁ ≫ v)).1 :=
            congrArg _root_.Prod.fst (D.map_comp u₁ v).symm
          have h₂' : (D.map u₂).2 ≫ (D.map v).2 = (D.map (u₂ ≫ v)).2 :=
            congrArg _root_.Prod.snd (D.map_comp u₂ v).symm
          rw [← Category.assoc, tensorHom_comp_tensorHom, h₁', h₂']
    _ = ((D.map (a₁ ≫ w)).1 ⊗ₘ (D.map (a₂ ≫ w)).2) ≫ ι n₂ := by rw [hv₁, hv₂]
    _ = ((D.map a₁).1 ⊗ₘ (D.map a₂).2) ≫
          ((D.map w).1 ⊗ₘ (D.map w).2) ≫ ι n₂ := by
          have h₁' : (D.map a₁).1 ≫ (D.map w).1 = (D.map (a₁ ≫ w)).1 :=
            congrArg _root_.Prod.fst (D.map_comp a₁ w).symm
          have h₂' : (D.map a₂).2 ≫ (D.map w).2 = (D.map (a₂ ≫ w)).2 :=
            congrArg _root_.Prod.snd (D.map_comp a₂ w).symm
          symm
          rw [← Category.assoc, tensorHom_comp_tensorHom, h₁', h₂']
    _ = tensorCross s j₁ j₂ := by rw [hsw]; rfl

/-- Helper: on the diagonal `(j, j)`, `tensorCross s j j = s.ι.app j`. -/
private lemma tensorCross_self {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    {J : Type w} [Category.{w'} J] [IsFiltered J] {D : J ⥤ M × M}
    (s : Cocone (D ⋙ tensorBifunctor M)) (j : J) :
    tensorCross s j j = s.ι.app j := by
  let ιj : (D.obj j).1 ⊗ (D.obj j).2 ⟶ s.pt := s.ι.app j
  have h : ((D.map (𝟙 j)).1 ⊗ₘ (D.map (𝟙 j)).2) ≫ ιj = tensorCross s j j :=
    tensorCross_eq s (𝟙 j) (𝟙 j)
  simpa using h.symm

/-- Helper: given `j₁ : J`, package `j₂ ↦ tensorCross s j₁ j₂` as a cocone under
`(D ⋙ CategoryTheory.Prod.snd M M) ⋙ tensorLeft (D.obj j₁).1`. -/
private noncomputable def tensorLeftCocone {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    {J : Type w} [Category.{w'} J] [IsFiltered J] {D : J ⥤ M × M}
    (s : Cocone (D ⋙ tensorBifunctor M)) (j₁ : J) :
    Cocone ((D ⋙ CategoryTheory.Prod.snd M M) ⋙ tensorLeft (D.obj j₁).1) where
  pt := s.pt
  ι :=
    { app := fun j₂ ↦ tensorCross s j₁ j₂
      naturality := fun j₂ j₂' g ↦ by
        dsimp
        let m := IsFiltered.max j₁ j₂'
        let a₁ : j₁ ⟶ m := IsFiltered.leftToMax j₁ j₂'
        let a₂ : j₂' ⟶ m := IsFiltered.rightToMax j₁ j₂'
        let ιm : (D.obj m).1 ⊗ (D.obj m).2 ⟶ s.pt := s.ι.app m
        have h₁ : ((D.map a₁).1 ⊗ₘ (D.map a₂).2) ≫ ιm = tensorCross s j₁ j₂' :=
          tensorCross_eq s a₁ a₂
        have h₂ : ((D.map a₁).1 ⊗ₘ (D.map (g ≫ a₂)).2) ≫ ιm = tensorCross s j₁ j₂ :=
          tensorCross_eq s a₁ (g ≫ a₂)
        have hg : (D.map g).2 ≫ (D.map a₂).2 = (D.map (g ≫ a₂)).2 :=
          congrArg _root_.Prod.snd (D.map_comp g a₂).symm
        rw [Category.comp_id, ← h₁, ← Category.assoc, whiskerLeft_comp_tensorHom, hg, h₂] }

/-- If `tensorLeft X` and `tensorRight X` are `κ`-accessible for every `X : M`, then the
uncurried monoidal product functor `tensorBifunctor M : M × M ⥤ M` is `κ`-accessible. -/
theorem isCardinalAccessible_tensorBifunctor
    {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ] :
    (tensorBifunctor M).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ :=
    { preservesColimit := fun {D} ↦
        { preserves := fun {c} hc ↦ ⟨by
            have hJ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
            have hc₁ : IsColimit ((CategoryTheory.Prod.fst M M).mapCocone c) :=
              isColimitMapCoconeFst hc
            have hc₂ : IsColimit ((CategoryTheory.Prod.snd M M).mapCocone c) :=
              isColimitMapCoconeSnd hc
            have hL : ∀ X : M, PreservesColimitsOfShape J (tensorLeft X) := fun X ↦
              (tensorLeft X).preservesColimitsOfShape_of_isCardinalAccessible κ J
            have hR : ∀ X : M, PreservesColimitsOfShape J (tensorRight X) := fun X ↦
              (tensorRight X).preservesColimitsOfShape_of_isCardinalAccessible κ J
            have hcL : ∀ j₁ : J,
                IsColimit ((tensorLeft (D.obj j₁).1).mapCocone
                  ((CategoryTheory.Prod.snd M M).mapCocone c)) :=
              fun j₁ ↦ have := hL (D.obj j₁).1; isColimitOfPreserves (tensorLeft _) hc₂
            have hcR :
                IsColimit ((tensorRight c.pt.2).mapCocone
                  ((CategoryTheory.Prod.fst M M).mapCocone c)) :=
              have := hR c.pt.2; isColimitOfPreserves (tensorRight _) hc₁
            let φ (j₁ : J) (s : Cocone (D ⋙ tensorBifunctor M)) :
                (D.obj j₁).1 ⊗ c.pt.2 ⟶ s.pt :=
              (hcL j₁).desc (tensorLeftCocone s j₁)
            have hφ_fac (s : Cocone (D ⋙ tensorBifunctor M)) (j₁ j₂ : J) :
                (D.obj j₁).1 ◁ (c.ι.app j₂).2 ≫ φ j₁ s = tensorCross s j₁ j₂ :=
              (hcL j₁).fac (tensorLeftCocone s j₁) j₂
            let outerCocone (s : Cocone (D ⋙ tensorBifunctor M)) :
                Cocone ((D ⋙ CategoryTheory.Prod.fst M M) ⋙ tensorRight c.pt.2) :=
              { pt := s.pt
                ι :=
                  { app := fun j₁ ↦ φ j₁ s
                    naturality := fun j₁ j₁' f ↦ by
                      dsimp
                      rw [Category.comp_id]
                      refine (hcL j₁).hom_ext fun j₂ ↦ ?_
                      dsimp [Functor.mapCocone]
                      rw [hφ_fac s j₁ j₂, ← Category.assoc, whisker_exchange, Category.assoc,
                        hφ_fac s j₁' j₂]
                      let m' := IsFiltered.max j₁' j₂
                      let a₁' : j₁' ⟶ m' := IsFiltered.leftToMax j₁' j₂
                      let a₂' : j₂ ⟶ m' := IsFiltered.rightToMax j₁' j₂
                      let ιm' : (D.obj m').1 ⊗ (D.obj m').2 ⟶ s.pt := s.ι.app m'
                      have hm' : ((D.map (f ≫ a₁')).1 ⊗ₘ (D.map a₂').2) ≫ ιm' =
                          tensorCross s j₁ j₂ :=
                        tensorCross_eq s (f ≫ a₁') a₂'
                      rw [← hm']
                      change ((D.map f).1 ▷ (D.obj j₂).2) ≫
                          ((D.map a₁').1 ⊗ₘ (D.map a₂').2) ≫ ιm' =
                        ((D.map (f ≫ a₁')).1 ⊗ₘ (D.map a₂').2) ≫ ιm'
                      rw [← Category.assoc, whiskerRight_comp_tensorHom, D.map_comp]
                      rfl } }
            refine
              { desc := fun s ↦ hcR.desc (outerCocone s)
                fac := fun s j ↦ by
                  change ((c.ι.app j).1 ⊗ₘ (c.ι.app j).2) ≫ hcR.desc (outerCocone s) = s.ι.app j
                  rw [tensorHom_def', Category.assoc]
                  dsimp only [Functor.const_obj_obj]
                  have hfacR : (c.ι.app j).1 ▷ c.pt.2 ≫ hcR.desc (outerCocone s) = φ j s :=
                    hcR.fac (outerCocone s) j
                  rw [hfacR, hφ_fac s j j, tensorCross_self]
                uniq := fun s m hm ↦ by
                  refine hcR.uniq (outerCocone s) m fun j₁ ↦ ?_
                  refine (hcL j₁).hom_ext fun j₂ ↦ ?_
                  let m' : c.pt.1 ⊗ c.pt.2 ⟶ s.pt := m
                  let ι₁ : (D.obj j₁).1 ⟶ c.pt.1 := (c.ι.app j₁).1
                  let ι₂ : (D.obj j₂).2 ⟶ c.pt.2 := (c.ι.app j₂).2
                  change (D.obj j₁).1 ◁ ι₂ ≫ ι₁ ▷ c.pt.2 ≫ m' =
                    (D.obj j₁).1 ◁ ι₂ ≫ φ j₁ s
                  rw [hφ_fac s j₁ j₂, ← Category.assoc, ← tensorHom_def']
                  let m₀ := IsFiltered.max j₁ j₂
                  let a₁ : j₁ ⟶ m₀ := IsFiltered.leftToMax j₁ j₂
                  let a₂ : j₂ ⟶ m₀ := IsFiltered.rightToMax j₁ j₂
                  let ι₁' : (D.obj m₀).1 ⟶ c.pt.1 := (c.ι.app m₀).1
                  let ι₂' : (D.obj m₀).2 ⟶ c.pt.2 := (c.ι.app m₀).2
                  have hw₁ : (D.map a₁).1 ≫ ι₁' = ι₁ := congrArg _root_.Prod.fst (c.w a₁)
                  have hw₂ : (D.map a₂).2 ≫ ι₂' = ι₂ := congrArg _root_.Prod.snd (c.w a₂)
                  let ιm₀ : (D.obj m₀).1 ⊗ (D.obj m₀).2 ⟶ s.pt := s.ι.app m₀
                  have hm₀ : (ι₁' ⊗ₘ ι₂') ≫ m' = ιm₀ := hm m₀
                  rw [← hw₁, ← hw₂, ← tensorHom_comp_tensorHom, Category.assoc, hm₀,
                    tensorCross_eq] }⟩ } }

end TensorBifunctor

/-! ### 2. Step 1: The Pre-Comonoid Inserter Category `ComonPreCat M` -/

section PreComonoidInserter

/-- Helper: `K × K` is locally `w`-small whenever `K` is locally `w`-small. -/
private lemma locallySmall_prod_self (K : Type u₁) [Category.{v₁} K] [LocallySmall.{w} K] :
    LocallySmall.{w} (K × K) :=
  { hom_small := fun X Y ↦ inferInstanceAs (Small.{w} ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))) }

variable (M : Type u₁) [Category.{v₁} M] [MonoidalCategory.{v₁} M]

/-- First functor `M ⥤ M × M` sending `C ↦ (C, C)` in Positselski's inserter construction. -/
@[expose]
def comonPreF : M ⥤ M × M :=
  Functor.diag M

omit [MonoidalCategory.{v₁} M] in
@[simp]
theorem comonPreF_obj (C : M) : (comonPreF M).obj C = (C, C) :=
  rfl

omit [MonoidalCategory.{v₁} M] in
@[simp]
theorem comonPreF_map {C D : M} (f : C ⟶ D) : (comonPreF M).map f = (f, f) :=
  rfl

/-- Second functor `M ⥤ M × M` sending `C ↦ (C ⊗ C, 𝟙_ M)` in Positselski's inserter
construction. -/
@[expose]
def comonPreG : M ⥤ M × M :=
  (Functor.diag M ⋙ tensorBifunctor M).prod' ((Functor.const M).obj (𝟙_ M))

@[simp]
theorem comonPreG_obj (C : M) : (comonPreG M).obj C = (C ⊗ C, 𝟙_ M) :=
  rfl

@[simp]
theorem comonPreG_map {C D : M} (f : C ⟶ D) :
    (comonPreG M).map f = (f ⊗ₘ f, 𝟙 (𝟙_ M)) :=
  rfl

/-- The category of objects `C : M` equipped with arbitrary comultiplication `C ⟶ C ⊗ C` and
counit `C ⟶ 𝟙_ M`, realized as `Inserter (comonPreF M) (comonPreG M)`. -/
abbrev ComonPreCat :=
  Inserter (comonPreF M) (comonPreG M)

/-- Forgetful functor `ComonPreCat M ⥤ M`. -/
abbrev ComonPreCat.forget : ComonPreCat M ⥤ M :=
  Inserter.proj (comonPreF M) (comonPreG M)

omit [MonoidalCategory.{v₁} M] in
/-- Step 1 accessibility: `comonPreF M` preserves colimits of every shape `J`. -/
private theorem preservesColimitsOfShape_comonPreF (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (comonPreF M) :=
  preservesColimitsOfShape_diag M J

omit [MonoidalCategory.{v₁} M] in
/-- Step 1 accessibility: `comonPreF M` is `κ`-accessible. -/
private theorem isCardinalAccessible_comonPreF (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    (comonPreF M).IsCardinalAccessible κ :=
  isCardinalAccessible_diag M κ

/-- Step 1 accessibility: `Functor.diag M ⋙ tensorBifunctor M` is `κ`-accessible when `tensorLeft X`
and `tensorRight X` are `κ`-accessible for all `X : M`. -/
private theorem isCardinalAccessible_diag_tensor (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ] :
    (Functor.diag M ⋙ tensorBifunctor M).IsCardinalAccessible κ := by
  have : (Functor.diag M).IsCardinalAccessible κ := isCardinalAccessible_diag M κ
  have : (tensorBifunctor M).IsCardinalAccessible κ := isCardinalAccessible_tensorBifunctor κ
  infer_instance

/-- Step 1 accessibility: `comonPreG M` is `κ`-accessible when `tensorLeft X` and `tensorRight X`
are `κ`-accessible for all `X : M`. -/
private theorem isCardinalAccessible_comonPreG (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ] :
    (comonPreG M).IsCardinalAccessible κ := by
  have : (Functor.diag M ⋙ tensorBifunctor M).IsCardinalAccessible κ :=
    isCardinalAccessible_diag_tensor M κ
  exact isCardinalAccessible_prod' (Functor.diag M ⋙ tensorBifunctor M)
    ((Functor.const M).obj (𝟙_ M)) κ

/-- Step 1 of Positselski's proof: `ComonPreCat M` is `κ`-accessible. -/
theorem comonPreCat_isCardinalAccessibleCategory (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (ComonPreCat M) κ :=
  have : LocallySmall.{w} (M × M) := locallySmall_prod_self M
  have : (comonPreF M).IsCardinalAccessible κ := isCardinalAccessible_comonPreF M κ
  have : (comonPreG M).IsCardinalAccessible κ := isCardinalAccessible_comonPreG M κ
  have : PreservesColimitsOfShape μ.ord.ToType (comonPreF M) :=
    preservesColimitsOfShape_comonPreF M μ.ord.ToType
  Inserter.isCardinalAccessibleCategory (comonPreF M) (comonPreG M)
    (fun S hS ↦ (CategoryTheory.Prod.isCardinalPresentable_iff (S, S)).2 ⟨hS, hS⟩) hμ_inf hμκ

/-- Step 1 presentability characterization: an object `E : ComonPreCat M` is `κ`-presentable iff
its underlying object `E.obj` is `κ`-presentable in `M`. -/
theorem comonPreCat_isCardinalPresentable_iff (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) (E : ComonPreCat M) :
    IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj κ :=
  have : LocallySmall.{w} (M × M) := locallySmall_prod_self M
  have : (comonPreF M).IsCardinalAccessible κ := isCardinalAccessible_comonPreF M κ
  have : (comonPreG M).IsCardinalAccessible κ := isCardinalAccessible_comonPreG M κ
  have : PreservesColimitsOfShape μ.ord.ToType (comonPreF M) :=
    preservesColimitsOfShape_comonPreF M μ.ord.ToType
  Inserter.isCardinalPresentable_iff (comonPreF M) (comonPreG M)
    (fun S hS ↦ (CategoryTheory.Prod.isCardinalPresentable_iff (S, S)).2 ⟨hS, hS⟩) hμ_inf hμκ E

end PreComonoidInserter

/-! ### 3. Step 2: The Equifier Constructions for `Comon M` and `CommComon M` -/

section EquifierComon

variable (M : Type u₁) [Category.{v₁} M] [MonoidalCategory.{v₁} M]

/-- Right-associated triple tensor endofunctor `M ⥤ M` sending `X ↦ X ⊗ (X ⊗ X)` and
`f ↦ f ⊗ₘ (f ⊗ₘ f)`. -/
@[expose]
def tripleTensorRight : M ⥤ M :=
  (𝟭 M).prod' (Functor.diag M ⋙ tensorBifunctor M) ⋙ tensorBifunctor M

@[simp]
theorem tripleTensorRight_obj (X : M) :
    (tripleTensorRight M).obj X = X ⊗ (X ⊗ X) :=
  rfl

@[simp]
theorem tripleTensorRight_map {X Y : M} (f : X ⟶ Y) :
    (tripleTensorRight M).map f = f ⊗ₘ (f ⊗ₘ f) :=
  rfl

/-- Helper: `tripleTensorRight M` is `κ`-accessible when `tensorLeft X` and `tensorRight X` are
`κ`-accessible for all `X : M`. -/
private theorem isCardinalAccessible_tripleTensorRight (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ] :
    (tripleTensorRight M).IsCardinalAccessible κ := by
  have : (tensorBifunctor M).IsCardinalAccessible κ := isCardinalAccessible_tensorBifunctor κ
  have : (Functor.diag M ⋙ tensorBifunctor M).IsCardinalAccessible κ :=
    isCardinalAccessible_diag_tensor M κ
  have : ((𝟭 M).prod' (Functor.diag M ⋙ tensorBifunctor M)).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (𝟭 M) (Functor.diag M ⋙ tensorBifunctor M) κ
  change (((𝟭 M).prod' (Functor.diag M ⋙ tensorBifunctor M)) ⋙
    tensorBifunctor M).IsCardinalAccessible κ
  infer_instance

/-- First functor `ComonPreCat M ⥤ M × (M × M)` for the `Comon M` equifier, sending `E` to
`(E.obj, (E.obj, E.obj))`. -/
@[expose]
def comonEqF : ComonPreCat M ⥤ M × (M × M) :=
  ComonPreCat.forget M ⋙ ((𝟭 M).prod' (Functor.diag M))

@[simp]
theorem comonEqF_obj (E : ComonPreCat M) :
    (comonEqF M).obj E = (E.obj, (E.obj, E.obj)) :=
  rfl

@[simp]
theorem comonEqF_map {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (comonEqF M).map f = (f.hom, (f.hom, f.hom)) :=
  rfl

/-- Second functor `ComonPreCat M ⥤ M × (M × M)` for the `Comon M` equifier, sending `E` to
`(E.obj ⊗ (E.obj ⊗ E.obj), (𝟙_ M ⊗ E.obj, E.obj ⊗ 𝟙_ M))`. -/
@[expose]
def comonEqG : ComonPreCat M ⥤ M × (M × M) :=
  ComonPreCat.forget M ⋙
    ((tripleTensorRight M).prod' ((tensorLeft (𝟙_ M)).prod' (tensorRight (𝟙_ M))))

@[simp]
theorem comonEqG_obj (E : ComonPreCat M) :
    (comonEqG M).obj E = (E.obj ⊗ (E.obj ⊗ E.obj), (𝟙_ M ⊗ E.obj, E.obj ⊗ 𝟙_ M)) :=
  rfl

@[simp]
theorem comonEqG_map {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (comonEqG M).map f = (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom), (𝟙_ M ◁ f.hom, f.hom ▷ 𝟙_ M)) :=
  rfl

/-- Helper: naturality of `comul ≫ (X ◁ comul)` for `ComonPreCat` morphisms. -/
private lemma comul_whiskerLeft_natural {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (f.hom : E₁.obj ⟶ E₂.obj) ≫
        ((E₂.hom.1 : E₂.obj ⟶ E₂.obj ⊗ E₂.obj) ≫ E₂.obj ◁ (E₂.hom.1 : E₂.obj ⟶ E₂.obj ⊗ E₂.obj)) =
      ((E₁.hom.1 : E₁.obj ⟶ E₁.obj ⊗ E₁.obj) ≫ E₁.obj ◁ (E₁.hom.1 : E₁.obj ⟶ E₁.obj ⊗ E₁.obj)) ≫
        (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
  let d₁ : E₁.obj ⟶ E₁.obj ⊗ E₁.obj := E₁.hom.1
  let d₂ : E₂.obj ⟶ E₂.obj ⊗ E₂.obj := E₂.hom.1
  have h1 : f.hom ≫ d₂ = d₁ ≫ (f.hom ⊗ₘ f.hom) :=
    congrArg _root_.Prod.fst f.comm
  change f.hom ≫ (d₂ ≫ E₂.obj ◁ d₂) = (d₁ ≫ E₁.obj ◁ d₁) ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom))
  calc f.hom ≫ (d₂ ≫ E₂.obj ◁ d₂)
      = (f.hom ≫ d₂) ≫ E₂.obj ◁ d₂ := by rw [Category.assoc]
    _ = d₁ ≫ (f.hom ⊗ₘ f.hom) ≫ E₂.obj ◁ d₂ := by rw [h1, Category.assoc]
    _ = d₁ ≫ (f.hom ⊗ₘ (f.hom ≫ d₂)) := by rw [tensorHom_comp_whiskerLeft]
    _ = d₁ ≫ (f.hom ⊗ₘ (d₁ ≫ (f.hom ⊗ₘ f.hom))) := by rw [h1]
    _ = (d₁ ≫ E₁.obj ◁ d₁) ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
          rw [← whiskerLeft_comp_tensorHom, Category.assoc]

/-- Helper: naturality of `comul ≫ (comul ▷ X) ≫ (α_ X X X).hom` for `ComonPreCat` morphisms.
-/
private lemma comul_whiskerRight_assoc_natural {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (f.hom : E₁.obj ⟶ E₂.obj) ≫
        ((E₂.hom.1 : E₂.obj ⟶ E₂.obj ⊗ E₂.obj) ≫
          ((E₂.hom.1 : E₂.obj ⟶ E₂.obj ⊗ E₂.obj) ▷ E₂.obj) ≫
          (α_ E₂.obj E₂.obj E₂.obj).hom) =
      ((E₁.hom.1 : E₁.obj ⟶ E₁.obj ⊗ E₁.obj) ≫
          ((E₁.hom.1 : E₁.obj ⟶ E₁.obj ⊗ E₁.obj) ▷ E₁.obj) ≫
          (α_ E₁.obj E₁.obj E₁.obj).hom) ≫
        (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
  let d₁ : E₁.obj ⟶ E₁.obj ⊗ E₁.obj := E₁.hom.1
  let d₂ : E₂.obj ⟶ E₂.obj ⊗ E₂.obj := E₂.hom.1
  have h1 : f.hom ≫ d₂ = d₁ ≫ (f.hom ⊗ₘ f.hom) :=
    congrArg _root_.Prod.fst f.comm
  change f.hom ≫ (d₂ ≫ (d₂ ▷ E₂.obj) ≫ (α_ E₂.obj E₂.obj E₂.obj).hom) =
    (d₁ ≫ (d₁ ▷ E₁.obj) ≫ (α_ E₁.obj E₁.obj E₁.obj).hom) ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom))
  calc f.hom ≫ (d₂ ≫ (d₂ ▷ E₂.obj) ≫ (α_ E₂.obj E₂.obj E₂.obj).hom)
      = (f.hom ≫ d₂) ≫ (d₂ ▷ E₂.obj) ≫ (α_ E₂.obj E₂.obj E₂.obj).hom := by
          rw [Category.assoc]
    _ = d₁ ≫ ((f.hom ⊗ₘ f.hom) ≫ (d₂ ▷ E₂.obj)) ≫
          (α_ E₂.obj E₂.obj E₂.obj).hom := by
          rw [h1, Category.assoc, Category.assoc]
    _ = d₁ ≫ (((f.hom ≫ d₂) ⊗ₘ f.hom) ≫ (α_ E₂.obj E₂.obj E₂.obj).hom) := by
          rw [tensorHom_comp_whiskerRight]
    _ = d₁ ≫ (((d₁ ≫ (f.hom ⊗ₘ f.hom)) ⊗ₘ f.hom) ≫
          (α_ E₂.obj E₂.obj E₂.obj).hom) := by rw [h1]
    _ = d₁ ≫ (d₁ ▷ E₁.obj) ≫ (((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫
          (α_ E₂.obj E₂.obj E₂.obj).hom) := by
          rw [← whiskerRight_comp_tensorHom, Category.assoc]
    _ = (d₁ ≫ (d₁ ▷ E₁.obj) ≫ (α_ E₁.obj E₁.obj E₁.obj).hom) ≫
          (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
          rw [associator_naturality, Category.assoc, Category.assoc]

/-- Helper: naturality of `comul ≫ (counit ▷ X)` for `ComonPreCat` morphisms. -/
private lemma comul_counit_left_natural {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (f.hom : E₁.obj ⟶ E₂.obj) ≫
        ((E₂.hom.1 : E₂.obj ⟶ E₂.obj ⊗ E₂.obj) ≫ (E₂.hom.2 : E₂.obj ⟶ 𝟙_ M) ▷ E₂.obj) =
      ((E₁.hom.1 : E₁.obj ⟶ E₁.obj ⊗ E₁.obj) ≫ (E₁.hom.2 : E₁.obj ⟶ 𝟙_ M) ▷ E₁.obj) ≫
        (𝟙_ M ◁ f.hom) := by
  let d₁ : E₁.obj ⟶ E₁.obj ⊗ E₁.obj := E₁.hom.1
  let d₂ : E₂.obj ⟶ E₂.obj ⊗ E₂.obj := E₂.hom.1
  let e₁ : E₁.obj ⟶ 𝟙_ M := E₁.hom.2
  let e₂ : E₂.obj ⟶ 𝟙_ M := E₂.hom.2
  have h1 : f.hom ≫ d₂ = d₁ ≫ (f.hom ⊗ₘ f.hom) :=
    congrArg _root_.Prod.fst f.comm
  have h2 : f.hom ≫ e₂ = e₁ :=
    (congrArg _root_.Prod.snd f.comm).trans (Category.comp_id _)
  change f.hom ≫ (d₂ ≫ e₂ ▷ E₂.obj) = (d₁ ≫ e₁ ▷ E₁.obj) ≫ (𝟙_ M ◁ f.hom)
  calc f.hom ≫ (d₂ ≫ e₂ ▷ E₂.obj)
      = (f.hom ≫ d₂) ≫ e₂ ▷ E₂.obj := by rw [Category.assoc]
    _ = d₁ ≫ (f.hom ⊗ₘ f.hom) ≫ e₂ ▷ E₂.obj := by rw [h1, Category.assoc]
    _ = d₁ ≫ ((f.hom ≫ e₂) ⊗ₘ f.hom) := by rw [tensorHom_comp_whiskerRight]
    _ = d₁ ≫ (e₁ ⊗ₘ f.hom) := by rw [h2]
    _ = (d₁ ≫ e₁ ▷ E₁.obj) ≫ (𝟙_ M ◁ f.hom) := by
          rw [tensorHom_def, Category.assoc]

/-- Helper: naturality of `comul ≫ (X ◁ counit)` for `ComonPreCat` morphisms. -/
private lemma comul_counit_right_natural {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (f.hom : E₁.obj ⟶ E₂.obj) ≫
        ((E₂.hom.1 : E₂.obj ⟶ E₂.obj ⊗ E₂.obj) ≫ E₂.obj ◁ (E₂.hom.2 : E₂.obj ⟶ 𝟙_ M)) =
      ((E₁.hom.1 : E₁.obj ⟶ E₁.obj ⊗ E₁.obj) ≫ E₁.obj ◁ (E₁.hom.2 : E₁.obj ⟶ 𝟙_ M)) ≫
        (f.hom ▷ 𝟙_ M) := by
  let d₁ : E₁.obj ⟶ E₁.obj ⊗ E₁.obj := E₁.hom.1
  let d₂ : E₂.obj ⟶ E₂.obj ⊗ E₂.obj := E₂.hom.1
  let e₁ : E₁.obj ⟶ 𝟙_ M := E₁.hom.2
  let e₂ : E₂.obj ⟶ 𝟙_ M := E₂.hom.2
  have h1 : f.hom ≫ d₂ = d₁ ≫ (f.hom ⊗ₘ f.hom) :=
    congrArg _root_.Prod.fst f.comm
  have h2 : f.hom ≫ e₂ = e₁ :=
    (congrArg _root_.Prod.snd f.comm).trans (Category.comp_id _)
  change f.hom ≫ (d₂ ≫ E₂.obj ◁ e₂) = (d₁ ≫ E₁.obj ◁ e₁) ≫ (f.hom ▷ 𝟙_ M)
  calc f.hom ≫ (d₂ ≫ E₂.obj ◁ e₂)
      = (f.hom ≫ d₂) ≫ E₂.obj ◁ e₂ := by rw [Category.assoc]
    _ = d₁ ≫ (f.hom ⊗ₘ f.hom) ≫ E₂.obj ◁ e₂ := by rw [h1, Category.assoc]
    _ = d₁ ≫ (f.hom ⊗ₘ (f.hom ≫ e₂)) := by rw [tensorHom_comp_whiskerLeft]
    _ = d₁ ≫ (f.hom ⊗ₘ e₁) := by rw [h2]
    _ = (d₁ ≫ E₁.obj ◁ e₁) ≫ (f.hom ▷ 𝟙_ M) := by
          rw [tensorHom_def', Category.assoc]

/-- First natural transformation `comonEqF M ⟶ comonEqG M` encoding the left-hand sides of
coassociativity and left/right counitality. -/
@[expose]
def comonEqPhi : comonEqF M ⟶ comonEqG M where
  app E :=
    ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj),
      ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ (E.hom.2 : E.obj ⟶ 𝟙_ M) ▷ E.obj,
        (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.2 : E.obj ⟶ 𝟙_ M)))
  naturality _ _ f := by
    ext
    · exact comul_whiskerLeft_natural M f
    · exact comul_counit_left_natural M f
    · exact comul_counit_right_natural M f

@[simp]
theorem comonEqPhi_app (E : ComonPreCat M) :
    (comonEqPhi M).app E =
      ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj),
        ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ (E.hom.2 : E.obj ⟶ 𝟙_ M) ▷ E.obj,
          (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.2 : E.obj ⟶ 𝟙_ M))) :=
  rfl

/-- Second natural transformation `comonEqF M ⟶ comonEqG M` encoding the right-hand sides of
coassociativity and left/right counitality. -/
@[expose]
def comonEqPsi : comonEqF M ⟶ comonEqG M where
  app E :=
    ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫
        ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ▷ E.obj) ≫ (α_ E.obj E.obj E.obj).hom,
      ((λ_ E.obj).inv, (ρ_ E.obj).inv))
  naturality _ _ f := by
    ext
    · exact comul_whiskerRight_assoc_natural M f
    · exact leftUnitor_inv_naturality f.hom
    · exact rightUnitor_inv_naturality f.hom

@[simp]
theorem comonEqPsi_app (E : ComonPreCat M) :
    (comonEqPsi M).app E =
      ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫
          ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ▷ E.obj) ≫ (α_ E.obj E.obj E.obj).hom,
        ((λ_ E.obj).inv, (ρ_ E.obj).inv)) :=
  rfl

/-- Helper: build a `Comon M` object from an object of `Equifier (comonEqPhi M) (comonEqPsi M)`. -/
private abbrev equifierToComonObj (E : Equifier (comonEqPhi M) (comonEqPsi M)) : Comon M where
  X := E.obj.obj
  comon :=
    { counit := E.obj.hom.2
      comul := E.obj.hom.1
      counit_comul := congrArg (fun p ↦ p.2.1) E.property
      comul_counit := congrArg (fun p ↦ p.2.2) E.property
      comul_assoc := congrArg _root_.Prod.fst E.property }

/-- Canonical equivalence of categories `Equifier (comonEqPhi M) (comonEqPsi M) ≌ Comon M`. -/
def equifierEquivComon : Equifier (comonEqPhi M) (comonEqPsi M) ≌ Comon M where
  functor :=
    { obj := equifierToComonObj M
      map := fun {E₁ E₂} f ↦
        let _ := (equifierToComonObj M E₁).comon
        let _ := (equifierToComonObj M E₂).comon
        @Comon.Hom.mk M _ _ (equifierToComonObj M E₁) (equifierToComonObj M E₂) f.hom.hom
          { hom_counit := (congrArg _root_.Prod.snd f.hom.comm).trans (Category.comp_id _)
            hom_comul := congrArg _root_.Prod.fst f.hom.comm }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun C ↦
        Equifier.mk { obj := C.X, hom := (Δ[C.X], ε[C.X]) }
          (Prod.ext (ComonObj.comul_assoc C.X)
            (Prod.ext (ComonObj.counit_comul C.X) (ComonObj.comul_counit C.X)))
      map := fun f ↦
        ObjectProperty.homMk
          { hom := f.hom
            comm := Prod.ext (IsComonHom.hom_comul f.hom)
              ((IsComonHom.hom_counit f.hom).trans (Category.comp_id _).symm) }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso :=
    NatIso.ofComponents
      (fun E ↦ Equifier.mkIso (Inserter.mkIso (Iso.refl E.obj.obj) (by
        ext
        · change 𝟙 E.obj.obj ≫ (E.obj.hom.1 : E.obj.obj ⟶ E.obj.obj ⊗ E.obj.obj) =
            (E.obj.hom.1 : E.obj.obj ⟶ E.obj.obj ⊗ E.obj.obj) ≫ (𝟙 E.obj.obj ⊗ₘ 𝟙 E.obj.obj)
          simp
        · change 𝟙 E.obj.obj ≫ (E.obj.hom.2 : E.obj.obj ⟶ 𝟙_ M) =
            (E.obj.hom.2 : E.obj.obj ⟶ 𝟙_ M) ≫ 𝟙 (𝟙_ M)
          simp)))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        apply Inserter.hom_ext
        change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
        simp)
  counitIso :=
    NatIso.ofComponents
      (fun C ↦ Comon.mkIso (Iso.refl C.X)
        (by change 𝟙 C.X ≫ ε[C.X] = ε[C.X]; simp)
        (by change 𝟙 C.X ≫ Δ[C.X] = Δ[C.X] ≫ (𝟙 C.X ⊗ₘ 𝟙 C.X); simp))
      (fun f ↦ by
        apply Comon.ext
        change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
        simp)
  functor_unitIso_comp := fun E ↦ by
    apply Comon.ext
    change 𝟙 E.obj.obj ≫ 𝟙 E.obj.obj = 𝟙 E.obj.obj
    simp

/-- Helper: both `Equifier (comonEqPhi M) (comonEqPsi M)` accessibility and its `κ`-presentable
characterization follow in one call from `Equifier.isCardinalAccessibleCategory` and
`Equifier.isCardinalPresentable_iff`. -/
private theorem equifierComon_accessible_and_presentable (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Equifier (comonEqPhi M) (comonEqPsi M)) κ ∧
      ∀ E : Equifier (comonEqPhi M) (comonEqPsi M),
        IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj.obj κ := by
  have : IsCardinalAccessibleCategory.{w} (ComonPreCat M) κ :=
    comonPreCat_isCardinalAccessibleCategory M κ μ hμ_inf hμκ
  have : (comonPreF M).IsCardinalAccessible κ := isCardinalAccessible_comonPreF M κ
  have : (ComonPreCat.forget M).IsCardinalAccessible κ := Inserter.isCardinalAccessible_proj κ
  have : PreservesColimitsOfShape μ.ord.ToType (comonPreF M) :=
    preservesColimitsOfShape_comonPreF M μ.ord.ToType
  have : HasColimitsOfShape μ.ord.ToType (ComonPreCat M) := Inserter.hasColimitsOfShape
  have : (Functor.diag M).IsCardinalAccessible κ := isCardinalAccessible_diag M κ
  have : ((𝟭 M).prod' (Functor.diag M)).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (𝟭 M) (Functor.diag M) κ
  have : (comonEqF M).IsCardinalAccessible κ := by
    change (ComonPreCat.forget M ⋙ ((𝟭 M).prod' (Functor.diag M))).IsCardinalAccessible κ
    infer_instance
  have : (tripleTensorRight M).IsCardinalAccessible κ :=
    isCardinalAccessible_tripleTensorRight M κ
  have : ((tensorLeft (𝟙_ M)).prod' (tensorRight (𝟙_ M))).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (tensorLeft (𝟙_ M)) (tensorRight (𝟙_ M)) κ
  have : ((tripleTensorRight M).prod'
      ((tensorLeft (𝟙_ M)).prod' (tensorRight (𝟙_ M)))).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (tripleTensorRight M) _ κ
  have : (comonEqG M).IsCardinalAccessible κ := by
    change (ComonPreCat.forget M ⋙ ((tripleTensorRight M).prod'
      ((tensorLeft (𝟙_ M)).prod' (tensorRight (𝟙_ M))))).IsCardinalAccessible κ
    infer_instance
  have : PreservesColimitsOfShape μ.ord.ToType (Functor.diag M) :=
    preservesColimitsOfShape_diag M μ.ord.ToType
  have : PreservesColimitsOfShape μ.ord.ToType ((𝟭 M).prod' (Functor.diag M)) :=
    preservesColimitsOfShape_prod' (𝟭 M) (Functor.diag M) μ.ord.ToType
  have : PreservesColimitsOfShape μ.ord.ToType (comonEqF M) := by
    change PreservesColimitsOfShape μ.ord.ToType
      (ComonPreCat.forget M ⋙ ((𝟭 M).prod' (Functor.diag M)))
    infer_instance
  have hF_pres : ∀ S : ComonPreCat M, IsCardinalPresentable S κ →
      IsCardinalPresentable ((comonEqF M).obj S) κ := by
    intro S hS
    have hS_obj : IsCardinalPresentable S.obj κ :=
      (comonPreCat_isCardinalPresentable_iff M κ μ hμ_inf hμκ S).1 hS
    have _ := CategoryTheory.Prod.hasCardinalFilteredColimits (C₁ := M) (C₂ := M) κ
    have _ := CategoryTheory.Prod.hasCardinalFilteredColimits (C₁ := M) (C₂ := M × M) κ
    exact (CategoryTheory.Prod.isCardinalPresentable_iff (S.obj, (S.obj, S.obj))).2
      ⟨hS_obj, (CategoryTheory.Prod.isCardinalPresentable_iff (S.obj, S.obj)).2
        ⟨hS_obj, hS_obj⟩⟩
  refine ⟨Equifier.isCardinalAccessibleCategory (comonEqPhi M) (comonEqPsi M) hF_pres hμ_inf hμκ,
    fun E ↦ ?_⟩
  exact (Equifier.isCardinalPresentable_iff
      (comonEqPhi M) (comonEqPsi M) hF_pres hμ_inf hμκ E).trans
    (comonPreCat_isCardinalPresentable_iff M κ μ hμ_inf hμκ E.obj)

/-- **Theorem 2.1(a), accessibility** (`\label{comonoids-accessible-theorem}`): under the
hypotheses of Theorem 2.1(a), `Comon M` is `κ`-accessible. -/
theorem comon_isCardinalAccessibleCategory (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Comon M) κ := by
  have := (equifierComon_accessible_and_presentable M κ μ hμ_inf hμκ).1
  exact (equifierEquivComon M).isCardinalAccessibleCategory κ

/-- **Theorem 2.1(a), presentable objects** (`\label{comonoids-accessible-theorem}`): under the
hypotheses of Theorem 2.1(a), `C : Comon M` is `κ`-presentable iff `C.X` is `κ`-presentable in
`M`. -/
theorem comon_isCardinalPresentable_iff (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) (C : Comon M) :
    IsCardinalPresentable C κ ↔ IsCardinalPresentable C.X κ := by
  let E := (equifierEquivComon M).inverse.obj C
  have hCX : E.obj.obj = C.X := rfl
  have hiff := (isCardinalPresentable_iff_of_isEquivalence C κ
    (equifierEquivComon M).inverse).symm.trans
    ((equifierComon_accessible_and_presentable M κ μ hμ_inf hμκ).2 E)
  rwa [hCX] at hiff

/-- **Theorem 2.1(a)** (`\label{comonoids-accessible-theorem}`): Let `κ` be a regular cardinal,
`μ < κ` an infinite cardinal, and `M` a `κ`-accessible monoidal category admitting colimits of
`μ`-indexed chains whose tensor product preserves `κ`-filtered (= `κ`-directed) colimits in both
arguments. Then `Comon M` is `κ`-accessible, and an object `C : Comon M` is `κ`-presentable iff
its underlying object `C.X` is `κ`-presentable in `M`. -/
theorem comonoids_accessible_theorem (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Comon M) κ ∧
      ∀ C : Comon M, IsCardinalPresentable C κ ↔ IsCardinalPresentable C.X κ :=
  ⟨comon_isCardinalAccessibleCategory M κ μ hμ_inf hμκ,
    comon_isCardinalPresentable_iff M κ μ hμ_inf hμκ⟩

end EquifierComon

section EquifierCommComon

variable (M : Type u₁) [Category.{v₁} M] [MonoidalCategory.{v₁} M]

/-- First functor `ComonPreCat M ⥤ (M × M) × (M × M)` for the `CommComon M` equifier, sending
`E` to `((E.obj, E.obj), (E.obj, E.obj))`. -/
@[expose]
def commComonEqF : ComonPreCat M ⥤ (M × M) × (M × M) :=
  ComonPreCat.forget M ⋙ ((Functor.diag M).prod' (Functor.diag M))

@[simp]
theorem commComonEqF_obj (E : ComonPreCat M) :
    (commComonEqF M).obj E = ((E.obj, E.obj), (E.obj, E.obj)) :=
  rfl

@[simp]
theorem commComonEqF_map {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (commComonEqF M).map f = ((f.hom, f.hom), (f.hom, f.hom)) :=
  rfl

/-- Second functor `ComonPreCat M ⥤ (M × M) × (M × M)` for the `CommComon M` equifier, sending
`E` to `((E.obj ⊗ (E.obj ⊗ E.obj), 𝟙_ M ⊗ E.obj), (E.obj ⊗ 𝟙_ M, E.obj ⊗ E.obj))`. -/
@[expose]
def commComonEqG : ComonPreCat M ⥤ (M × M) × (M × M) :=
  ComonPreCat.forget M ⋙
    (((tripleTensorRight M).prod' (tensorLeft (𝟙_ M))).prod'
      ((tensorRight (𝟙_ M)).prod' (Functor.diag M ⋙ tensorBifunctor M)))

@[simp]
theorem commComonEqG_obj (E : ComonPreCat M) :
    (commComonEqG M).obj E =
      ((E.obj ⊗ (E.obj ⊗ E.obj), 𝟙_ M ⊗ E.obj), (E.obj ⊗ 𝟙_ M, E.obj ⊗ E.obj)) :=
  rfl

@[simp]
theorem commComonEqG_map {E₁ E₂ : ComonPreCat M} (f : E₁ ⟶ E₂) :
    (commComonEqG M).map f =
      ((f.hom ⊗ₘ (f.hom ⊗ₘ f.hom), 𝟙_ M ◁ f.hom), (f.hom ▷ 𝟙_ M, f.hom ⊗ₘ f.hom)) :=
  rfl

section Braided

variable [BraidedCategory.{v₁} M]

/-- First natural transformation `commComonEqF M ⟶ commComonEqG M` encoding the left-hand sides
of coassociativity, left/right counitality, and cocommutativity. -/
@[expose]
def commComonEqPhi : commComonEqF M ⟶ commComonEqG M where
  app E :=
    (((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj),
        (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ (E.hom.2 : E.obj ⟶ 𝟙_ M) ▷ E.obj),
      ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.2 : E.obj ⟶ 𝟙_ M),
        (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ (β_ E.obj E.obj).hom))
  naturality {E₁ E₂} f := by
    ext
    · exact comul_whiskerLeft_natural M f
    · exact comul_counit_left_natural M f
    · exact comul_counit_right_natural M f
    · let d₁ : E₁.obj ⟶ E₁.obj ⊗ E₁.obj := E₁.hom.1
      let d₂ : E₂.obj ⟶ E₂.obj ⊗ E₂.obj := E₂.hom.1
      have h1 : f.hom ≫ d₂ = d₁ ≫ (f.hom ⊗ₘ f.hom) :=
        congrArg _root_.Prod.fst f.comm
      change f.hom ≫ (d₂ ≫ (β_ E₂.obj E₂.obj).hom) =
        (d₁ ≫ (β_ E₁.obj E₁.obj).hom) ≫ (f.hom ⊗ₘ f.hom)
      rw [← Category.assoc, h1, Category.assoc, BraidedCategory.braiding_naturality,
        ← Category.assoc]

@[simp]
theorem commComonEqPhi_app (E : ComonPreCat M) :
    (commComonEqPhi M).app E =
      (((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj),
          (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ (E.hom.2 : E.obj ⟶ 𝟙_ M) ▷ E.obj),
        ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ E.obj ◁ (E.hom.2 : E.obj ⟶ 𝟙_ M),
          (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫ (β_ E.obj E.obj).hom)) :=
  rfl

/-- Second natural transformation `commComonEqF M ⟶ commComonEqG M` encoding the right-hand sides
of coassociativity, left/right counitality, and cocommutativity. -/
@[expose]
def commComonEqPsi : commComonEqF M ⟶ commComonEqG M where
  app E :=
    (((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫
        ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ▷ E.obj) ≫ (α_ E.obj E.obj E.obj).hom,
        (λ_ E.obj).inv),
      ((ρ_ E.obj).inv, (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj)))
  naturality _ _ f := by
    ext
    · exact comul_whiskerRight_assoc_natural M f
    · exact leftUnitor_inv_naturality f.hom
    · exact rightUnitor_inv_naturality f.hom
    · exact congrArg _root_.Prod.fst f.comm

omit [BraidedCategory.{v₁} M] in
@[simp]
theorem commComonEqPsi_app (E : ComonPreCat M) :
    (commComonEqPsi M).app E =
      (((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ≫
          ((E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj) ▷ E.obj) ≫ (α_ E.obj E.obj E.obj).hom,
          (λ_ E.obj).inv),
        ((ρ_ E.obj).inv, (E.hom.1 : E.obj ⟶ E.obj ⊗ E.obj))) :=
  rfl

/-- Helper: build a `CommComon M` object from an object of
`Equifier (commComonEqPhi M) (commComonEqPsi M)`. -/
private abbrev equifierToCommComonObj (E : Equifier (commComonEqPhi M) (commComonEqPsi M)) :
    CommComon M :=
  let cObj : ComonObj E.obj.obj :=
    { counit := E.obj.hom.2
      comul := E.obj.hom.1
      counit_comul := congrArg (fun p ↦ p.1.2) E.property
      comul_counit := congrArg (fun p ↦ p.2.1) E.property
      comul_assoc := congrArg (fun p ↦ p.1.1) E.property }
  @CommComon.mk M _ _ _ E.obj.obj cObj
    (@IsCommComonObj.mk M _ _ _ E.obj.obj cObj (congrArg (fun p ↦ p.2.2) E.property))

/-- Canonical equivalence of categories
`Equifier (commComonEqPhi M) (commComonEqPsi M) ≌ CommComon M`. -/
def equifierEquivCommComon : Equifier (commComonEqPhi M) (commComonEqPsi M) ≌ CommComon M where
  functor :=
    { obj := equifierToCommComonObj M
      map := fun {E₁ E₂} f ↦
        let _ := (equifierToCommComonObj M E₁).comon
        let _ := (equifierToCommComonObj M E₂).comon
        InducedCategory.homMk
          (@Comon.Hom.mk M _ _ (equifierToCommComonObj M E₁).toComon
            (equifierToCommComonObj M E₂).toComon f.hom.hom
            { hom_counit := (congrArg _root_.Prod.snd f.hom.comm).trans (Category.comp_id _)
              hom_comul := congrArg _root_.Prod.fst f.hom.comm })
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun C ↦
        Equifier.mk { obj := C.X, hom := (Δ[C.X], ε[C.X]) }
          (Prod.ext
            (Prod.ext (ComonObj.comul_assoc C.X) (ComonObj.counit_comul C.X))
            (Prod.ext (ComonObj.comul_counit C.X) (IsCommComonObj.comul_comm C.X)))
      map := fun f ↦
        ObjectProperty.homMk
          { hom := f.hom.hom
            comm := Prod.ext (IsComonHom.hom_comul f.hom.hom)
              ((IsComonHom.hom_counit f.hom.hom).trans (Category.comp_id _).symm) }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso :=
    NatIso.ofComponents
      (fun E ↦ Equifier.mkIso (Inserter.mkIso (Iso.refl E.obj.obj) (by
        ext
        · change 𝟙 E.obj.obj ≫ (E.obj.hom.1 : E.obj.obj ⟶ E.obj.obj ⊗ E.obj.obj) =
            (E.obj.hom.1 : E.obj.obj ⟶ E.obj.obj ⊗ E.obj.obj) ≫ (𝟙 E.obj.obj ⊗ₘ 𝟙 E.obj.obj)
          simp
        · change 𝟙 E.obj.obj ≫ (E.obj.hom.2 : E.obj.obj ⟶ 𝟙_ M) =
            (E.obj.hom.2 : E.obj.obj ⟶ 𝟙_ M) ≫ 𝟙 (𝟙_ M)
          simp)))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        apply Inserter.hom_ext
        change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
        simp)
  counitIso :=
    NatIso.ofComponents
      (fun C ↦
        { hom := InducedCategory.homMk
            (Comon.Hom.mk' (𝟙 C.X)
              (by change 𝟙 C.X ≫ ε[C.X] = ε[C.X]; simp)
              (by change 𝟙 C.X ≫ Δ[C.X] = Δ[C.X] ≫ (𝟙 C.X ⊗ₘ 𝟙 C.X); simp))
          inv := InducedCategory.homMk
            (Comon.Hom.mk' (𝟙 C.X)
              (by change 𝟙 C.X ≫ ε[C.X] = ε[C.X]; simp)
              (by change 𝟙 C.X ≫ Δ[C.X] = Δ[C.X] ≫ (𝟙 C.X ⊗ₘ 𝟙 C.X); simp))
          hom_inv_id := by
            apply CommComon.hom_ext
            change 𝟙 C.X ≫ 𝟙 C.X = 𝟙 C.X
            simp
          inv_hom_id := by
            apply CommComon.hom_ext
            change 𝟙 C.X ≫ 𝟙 C.X = 𝟙 C.X
            simp })
      (fun f ↦ by
        apply CommComon.hom_ext
        change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
        simp)
  functor_unitIso_comp := fun E ↦ by
    apply CommComon.hom_ext
    change 𝟙 E.obj.obj ≫ 𝟙 E.obj.obj = 𝟙 E.obj.obj
    simp

/-- Helper: both `Equifier (commComonEqPhi M) (commComonEqPsi M)` accessibility and its
`κ`-presentable characterization follow from `Equifier.isCardinalAccessibleCategory` and
`Equifier.isCardinalPresentable_iff`. -/
private theorem equifierCommComon_accessible_and_presentable (κ μ : Cardinal.{w})
    [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Equifier (commComonEqPhi M) (commComonEqPsi M)) κ ∧
      ∀ E : Equifier (commComonEqPhi M) (commComonEqPsi M),
        IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj.obj κ := by
  have : IsCardinalAccessibleCategory.{w} (ComonPreCat M) κ :=
    comonPreCat_isCardinalAccessibleCategory M κ μ hμ_inf hμκ
  have : (comonPreF M).IsCardinalAccessible κ := isCardinalAccessible_comonPreF M κ
  have : (ComonPreCat.forget M).IsCardinalAccessible κ := Inserter.isCardinalAccessible_proj κ
  have : PreservesColimitsOfShape μ.ord.ToType (comonPreF M) :=
    preservesColimitsOfShape_comonPreF M μ.ord.ToType
  have : HasColimitsOfShape μ.ord.ToType (ComonPreCat M) := Inserter.hasColimitsOfShape
  have : (Functor.diag M).IsCardinalAccessible κ := isCardinalAccessible_diag M κ
  have : ((Functor.diag M).prod' (Functor.diag M)).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (Functor.diag M) (Functor.diag M) κ
  have : (commComonEqF M).IsCardinalAccessible κ := by
    change (ComonPreCat.forget M ⋙
      ((Functor.diag M).prod' (Functor.diag M))).IsCardinalAccessible κ
    infer_instance
  have : (tripleTensorRight M).IsCardinalAccessible κ :=
    isCardinalAccessible_tripleTensorRight M κ
  have : (Functor.diag M ⋙ tensorBifunctor M).IsCardinalAccessible κ :=
    isCardinalAccessible_diag_tensor M κ
  have : ((tripleTensorRight M).prod' (tensorLeft (𝟙_ M))).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (tripleTensorRight M) (tensorLeft (𝟙_ M)) κ
  have : ((tensorRight (𝟙_ M)).prod'
      (Functor.diag M ⋙ tensorBifunctor M)).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' (tensorRight (𝟙_ M)) (Functor.diag M ⋙ tensorBifunctor M) κ
  have : (((tripleTensorRight M).prod' (tensorLeft (𝟙_ M))).prod'
      ((tensorRight (𝟙_ M)).prod'
        (Functor.diag M ⋙ tensorBifunctor M))).IsCardinalAccessible κ :=
    isCardinalAccessible_prod' _ _ κ
  have : (commComonEqG M).IsCardinalAccessible κ := by
    change (ComonPreCat.forget M ⋙ (((tripleTensorRight M).prod' (tensorLeft (𝟙_ M))).prod'
      ((tensorRight (𝟙_ M)).prod'
        (Functor.diag M ⋙ tensorBifunctor M)))).IsCardinalAccessible κ
    infer_instance
  have : PreservesColimitsOfShape μ.ord.ToType (Functor.diag M) :=
    preservesColimitsOfShape_diag M μ.ord.ToType
  have : PreservesColimitsOfShape μ.ord.ToType ((Functor.diag M).prod' (Functor.diag M)) :=
    preservesColimitsOfShape_prod' (Functor.diag M) (Functor.diag M) μ.ord.ToType
  have : PreservesColimitsOfShape μ.ord.ToType (commComonEqF M) := by
    change PreservesColimitsOfShape μ.ord.ToType
      (ComonPreCat.forget M ⋙ ((Functor.diag M).prod' (Functor.diag M)))
    infer_instance
  have hF_pres : ∀ S : ComonPreCat M, IsCardinalPresentable S κ →
      IsCardinalPresentable ((commComonEqF M).obj S) κ := by
    intro S hS
    have hS_obj : IsCardinalPresentable S.obj κ :=
      (comonPreCat_isCardinalPresentable_iff M κ μ hμ_inf hμκ S).1 hS
    have _ := CategoryTheory.Prod.hasCardinalFilteredColimits (C₁ := M) (C₂ := M) κ
    have _ := CategoryTheory.Prod.hasCardinalFilteredColimits (C₁ := M × M) (C₂ := M × M) κ
    have hpair : IsCardinalPresentable (S.obj, S.obj) κ :=
      (CategoryTheory.Prod.isCardinalPresentable_iff (S.obj, S.obj)).2 ⟨hS_obj, hS_obj⟩
    exact (CategoryTheory.Prod.isCardinalPresentable_iff ((S.obj, S.obj), (S.obj, S.obj))).2
      ⟨hpair, hpair⟩
  refine ⟨Equifier.isCardinalAccessibleCategory (commComonEqPhi M) (commComonEqPsi M) hF_pres
      hμ_inf hμκ, fun E ↦ ?_⟩
  exact (Equifier.isCardinalPresentable_iff (commComonEqPhi M) (commComonEqPsi M) hF_pres
      hμ_inf hμκ E).trans
    (comonPreCat_isCardinalPresentable_iff M κ μ hμ_inf hμκ E.obj)

/-- Accessibility of `CommComon M` (braided/symmetric case of Theorem 2.1(b)). -/
theorem commComon_isCardinalAccessibleCategory (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (CommComon M) κ := by
  have := (equifierCommComon_accessible_and_presentable M κ μ hμ_inf hμκ).1
  exact (equifierEquivCommComon M).isCardinalAccessibleCategory κ

/-- Presentable objects of `CommComon M` (braided/symmetric case of Theorem 2.1(b)). -/
theorem commComon_isCardinalPresentable_iff (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) (C : CommComon M) :
    IsCardinalPresentable C κ ↔ IsCardinalPresentable C.X κ := by
  let E := (equifierEquivCommComon M).inverse.obj C
  have hCX : E.obj.obj = C.X := rfl
  have hiff := (isCardinalPresentable_iff_of_isEquivalence C κ
      (equifierEquivCommComon M).inverse).symm.trans
    ((equifierCommComon_accessible_and_presentable M κ μ hμ_inf hμκ).2 E)
  rwa [hCX] at hiff

end Braided

/-- **Theorem 2.1(b)** (`\label{comonoids-accessible-theorem}`): In the context of Theorem 2.1(a),
assume additionally that `M` is a symmetric monoidal category. Then `CommComon M` is
`κ`-accessible, and an object `C : CommComon M` is `κ`-presentable iff its underlying object `C.X`
is `κ`-presentable in `M`. -/
theorem cocomm_comonoids_accessible_theorem [SymmetricCategory.{v₁} M]
    (κ μ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} M κ] [HasColimitsOfShape μ.ord.ToType M]
    [∀ X : M, (tensorLeft X).IsCardinalAccessible κ]
    [∀ X : M, (tensorRight X).IsCardinalAccessible κ]
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (CommComon M) κ ∧
      ∀ C : CommComon M, IsCardinalPresentable C κ ↔ IsCardinalPresentable C.X κ :=
  ⟨commComon_isCardinalAccessibleCategory M κ μ hμ_inf hμκ,
    commComon_isCardinalPresentable_iff M κ μ hμ_inf hμκ⟩

end EquifierCommComon

/-! ### 4. Non-Degenerate Witnesses -/

section Witnesses

open scoped Cardinal

private theorem moduleCat_tensorLeft_isCardinalAccessible
    (R : Type 0) [CommRing R] (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : ModuleCat.{0} R) :
    (tensorLeft X).IsCardinalAccessible κ := by
  have : MonoidalClosed (ModuleCat.{0} R) := inferInstance
  have : (tensorLeft X).IsLeftAdjoint := inferInstance
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft X)).leftAdjoint_preservesColimits
  infer_instance

private theorem moduleCat_tensorRight_isCardinalAccessible
    (R : Type 0) [CommRing R] (κ : Cardinal.{0}) [Fact κ.IsRegular] (X : ModuleCat.{0} R) :
    (tensorRight X).IsCardinalAccessible κ := by
  have : MonoidalClosed (ModuleCat.{0} R) := inferInstance
  have : (tensorRight X).IsLeftAdjoint := inferInstance
  have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight X)).leftAdjoint_preservesColimits
  infer_instance

private theorem not_moduleFinite_finsupp_nat (R : Type 0) [Ring R] [Nontrivial R] :
    ¬ Module.Finite R (ℕ →₀ R) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N : ℕ := s.sup (fun f ↦ f.support.sup id) + 1
  have hzero : ∀ x ∈ Submodule.span R (s : Set (ℕ →₀ R)), x N = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ y N = 0) ?_ (by simp) ?_ ?_ hx
    · intro f hf
      by_contra hne
      have hmem : N ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hle1 : N ≤ f.support.sup id := Finset.le_sup (f := id) hmem
      have hle2 : f.support.sup id ≤ s.sup (fun g ↦ g.support.sup id) :=
        Finset.le_sup (f := fun g : ℕ →₀ R ↦ g.support.sup id) hf
      omega
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro r a _ ha
      simp [ha]
  have hmem : Finsupp.single N (1 : R) ∈ Submodule.span R (s : Set (ℕ →₀ R)) := by
    rw [hs]
    exact Submodule.mem_top
  have h1 := hzero _ hmem
  simp at h1

private theorem moduleCat_comonoids_alephOne (R : Type 0) [CommRing R] [Nontrivial R] :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    let _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    Nontrivial (ModuleCat.{0} R) ∧
      Nontrivial (Comon (ModuleCat.{0} R)) ∧
      Nontrivial (CommComon (ModuleCat.{0} R)) ∧
      IsCardinalAccessibleCategory.{0} (Comon (ModuleCat.{0} R)) κ ∧
      IsCardinalAccessibleCategory.{0} (CommComon (ModuleCat.{0} R)) κ ∧
      (∀ C : Comon (ModuleCat.{0} R),
        IsCardinalPresentable.{0} C κ ↔ IsCardinalPresentable.{0} C.X κ) ∧
      (∀ C : CommComon (ModuleCat.{0} R),
        IsCardinalPresentable.{0} C κ ↔ IsCardinalPresentable.{0} C.X κ) := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have _ := ModuleCat.isCardinalLocallyPresentable R κ
  have hμ_inf : Cardinal.aleph0.{0} ≤ Cardinal.aleph0.{0} := le_rfl
  have hμκ : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have : ∀ X : ModuleCat.{0} R, (tensorLeft X).IsCardinalAccessible κ :=
    fun X ↦ moduleCat_tensorLeft_isCardinalAccessible R κ X
  have : ∀ X : ModuleCat.{0} R, (tensorRight X).IsCardinalAccessible κ :=
    fun X ↦ moduleCat_tensorRight_isCardinalAccessible R κ X
  have hComon := comonoids_accessible_theorem (M := ModuleCat.{0} R) κ Cardinal.aleph0.{0}
    hμ_inf hμκ
  have hCommComon := cocomm_comonoids_accessible_theorem (M := ModuleCat.{0} R)
    κ Cardinal.aleph0.{0} hμ_inf hμκ
  have hnt_mod : Nontrivial (ModuleCat.{0} R) :=
    ⟨ModuleCat.of R PUnit.{1}, ModuleCat.of R R, fun h ↦ by
      have heq : (PUnit.{1} : Type 0) = R :=
        congrArg (fun M : ModuleCat.{0} R ↦ (M : Type 0)) h
      have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton PUnit.{1})
      exact zero_ne_one (α := R) (Subsingleton.elim 0 1)⟩
  let Z₀ : CommComon (ModuleCat.{0} R) :=
    (commCoalgEquivCommComon R).functor.obj (CommCoalgCat.of R (Empty →₀ R))
  let U₀ : CommComon (ModuleCat.{0} R) :=
    (commCoalgEquivCommComon R).functor.obj (CommCoalgCat.of R R)
  have hne_comm : Z₀ ≠ U₀ := fun h ↦ by
    have heq : (Empty →₀ R) = R :=
      congrArg (fun C : CommComon (ModuleCat.{0} R) ↦ (C.X : Type 0)) h
    have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton (Empty →₀ R))
    exact zero_ne_one (α := R) (Subsingleton.elim 0 1)
  have hne_comon : Z₀.toComon ≠ U₀.toComon := fun h ↦
    hne_comm (by
      have heq : (Empty →₀ R) = R :=
        congrArg (fun C : Comon (ModuleCat.{0} R) ↦ (C.X : Type 0)) h
      have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton (Empty →₀ R))
      exact False.elim (zero_ne_one (α := R) (Subsingleton.elim 0 1)))
  exact ⟨hnt_mod, ⟨Z₀.toComon, U₀.toComon, hne_comon⟩, ⟨Z₀, U₀, hne_comm⟩,
    hComon.1, hCommComon.1, hComon.2, hCommComon.2⟩

/-- Non-degenerate `[Nontrivial]` witness instantiating Theorem 2.1(a) and Theorem 2.1(b)
(`comonoids_accessible_theorem` and `cocomm_comonoids_accessible_theorem`) on `ModuleCat.{0} ℤ`
and `ModuleCat.{0} ℚ` with `(κ, μ) = (Order.succ Cardinal.aleph0.{0}, Cardinal.aleph0.{0})`:
- `ModuleCat.{0} ℤ`, `Comon (ModuleCat.{0} ℤ)`, and `CommComon (ModuleCat.{0} ℤ)` are `Nontrivial`.
- `Comon (ModuleCat.{0} ℤ)`, `CommComon (ModuleCat.{0} ℤ)`, `Comon (ModuleCat.{0} ℚ)`, and
  `CommComon (ModuleCat.{0} ℚ)` are `ℵ₁`-accessible, with an object `ℵ₁`-presentable iff its
  underlying module is `ℵ₁`-presentable.
- Trivial comonoids `Comon.trivial` and `CommComon.trivial` over `ℤ` and `ℚ`, as well as the
  countably-generated free coalgebra on `ℕ →₀ ℤ` (which is not finitely presentable as a
  `ℤ`-module) and `ℕ →₀ ℚ`, are `ℵ₁`-presentable in `Comon` and `CommComon`; and `ModuleCat.of ℤ ℚ`
  is `ℵ₁`-presentable in `ModuleCat.{0} ℤ` while failing to be finitely presentable. -/
theorem comonoids_nontrivial_witness :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    let _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    Nontrivial (ModuleCat.{0} ℤ) ∧
      Nontrivial (Comon (ModuleCat.{0} ℤ)) ∧
      Nontrivial (CommComon (ModuleCat.{0} ℤ)) ∧
      IsCardinalAccessibleCategory.{0} (Comon (ModuleCat.{0} ℤ)) κ ∧
      IsCardinalAccessibleCategory.{0} (CommComon (ModuleCat.{0} ℤ)) κ ∧
      IsCardinalPresentable.{0} (Comon.trivial (ModuleCat.{0} ℤ)) κ ∧
      IsCardinalPresentable.{0} (CommComon.trivial (ModuleCat.{0} ℤ)) κ ∧
      ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ℕ →₀ ℤ)) ∧
      IsCardinalPresentable.{0} (CoalgCat.toComonObj (CoalgCat.of ℤ (ℕ →₀ ℤ))) κ ∧
      IsCardinalPresentable.{0}
        ((commCoalgEquivCommComon ℤ).functor.obj (CommCoalgCat.of ℤ (ℕ →₀ ℤ))) κ ∧
      IsCardinalAccessibleCategory.{0} (Comon (ModuleCat.{0} ℚ)) κ ∧
      IsCardinalAccessibleCategory.{0} (CommComon (ModuleCat.{0} ℚ)) κ ∧
      IsCardinalPresentable.{0} (Comon.trivial (ModuleCat.{0} ℚ)) κ ∧
      IsCardinalPresentable.{0} (CommComon.trivial (ModuleCat.{0} ℚ)) κ ∧
      IsCardinalPresentable.{0} (CoalgCat.toComonObj (CoalgCat.of ℚ (ℕ →₀ ℚ))) κ ∧
      IsCardinalPresentable.{0}
        ((commCoalgEquivCommComon ℚ).functor.obj (CommCoalgCat.of ℚ (ℕ →₀ ℚ))) κ ∧
      ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℤ ℚ) ∧
      IsCardinalPresentable.{0} (ModuleCat.of ℤ ℚ) κ := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have _ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hlt : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hz_card : #ℤ < κ := Cardinal.mk_le_aleph0.trans_lt hlt
  have hq_card : #ℚ < κ := Cardinal.mk_le_aleph0.trans_lt hlt
  have hnat_card : #ℕ < κ := by simpa using hlt
  have hℤ := moduleCat_comonoids_alephOne ℤ
  have hℚ := moduleCat_comonoids_alephOne ℚ
  have htriv_ℤ : IsCardinalPresentable.{0} (Comon.trivial (ModuleCat.{0} ℤ)).X κ := by
    change IsCardinalPresentable.{0} (ModuleCat.of ℤ ℤ) κ
    exact (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hz_card).2 hz_card
  have htriv_comm_ℤ : IsCardinalPresentable.{0} (CommComon.trivial (ModuleCat.{0} ℤ)).X κ :=
    htriv_ℤ
  have hfinsupp_ℤ : IsCardinalPresentable.{0} (ModuleCat.of ℤ (ℕ →₀ ℤ)) κ :=
    ModuleCat.isCardinalPresentable_finsupp κ hnat_card
  have hnot_fp_finsupp_ℤ : ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ℕ →₀ ℤ)) := by
    rw [ModuleCat.isFinitelyPresentable_iff_finitePresentation]
    intro hfp
    have : Module.Finite ℤ (ℕ →₀ ℤ) := inferInstance
    exact not_moduleFinite_finsupp_nat ℤ this
  have htriv_ℚ : IsCardinalPresentable.{0} (Comon.trivial (ModuleCat.{0} ℚ)).X κ := by
    change IsCardinalPresentable.{0} (ModuleCat.of ℚ ℚ) κ
    exact (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hq_card).2 hq_card
  have htriv_comm_ℚ : IsCardinalPresentable.{0} (CommComon.trivial (ModuleCat.{0} ℚ)).X κ :=
    htriv_ℚ
  have hfinsupp_ℚ : IsCardinalPresentable.{0} (ModuleCat.of ℚ (ℕ →₀ ℚ)) κ :=
    ModuleCat.isCardinalPresentable_finsupp κ hnat_card
  have hrat_mod : IsCardinalPresentable.{0} (ModuleCat.of ℤ ℚ) κ :=
    (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hz_card).2 hq_card
  have hrat_not_fp : ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℤ ℚ) := fun h ↦
    FlatModuleCat.not_isFinitelyPresentable_rat.2
      ((FlatModuleCat.isFinitelyPresentable_iff_finitePresentation FlatModuleCat.ratFlat).2
        ((ModuleCat.isFinitelyPresentable_iff_finitePresentation (ModuleCat.of ℤ ℚ)).1 h))
  refine ⟨hℤ.1, hℤ.2.1, hℤ.2.2.1, hℤ.2.2.2.1, hℤ.2.2.2.2.1,
    (hℤ.2.2.2.2.2.1 _).2 htriv_ℤ, (hℤ.2.2.2.2.2.2 _).2 htriv_comm_ℤ,
    hnot_fp_finsupp_ℤ, (hℤ.2.2.2.2.2.1 _).2 hfinsupp_ℤ, (hℤ.2.2.2.2.2.2 _).2 hfinsupp_ℤ,
    hℚ.2.2.2.1, hℚ.2.2.2.2.1, (hℚ.2.2.2.2.2.1 _).2 htriv_ℚ,
    (hℚ.2.2.2.2.2.2 _).2 htriv_comm_ℚ, (hℚ.2.2.2.2.2.1 _).2 hfinsupp_ℚ,
    (hℚ.2.2.2.2.2.2 _).2 hfinsupp_ℚ, hrat_not_fp, hrat_mod⟩

end Witnesses

end Papers.arxiv_2401_02928
