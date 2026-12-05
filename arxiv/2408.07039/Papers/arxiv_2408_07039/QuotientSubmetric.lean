module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abbadini, Dirk Hofmann,
   "Barr-coexactness for metric compact Hausdorff spaces", arXiv:2408.07039,
   https://arxiv.org/abs/2408.07039, DOI: https://doi.org/10.70930/tac/9suljz7r. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07039.Defs
public import Papers.arxiv_2408_07039.CategoryStructure
public import Mathlib.Order.Antisymmetrization
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Quotient Objects and Continuous Submetrics

This module formalizes Section 3 of Abbadini–Hofmann (*Barr-coexactness for metric compact
Hausdorff spaces*, arXiv:2408.07039) under standard Lean axioms:

* `QuotObj X`: the preordered class of surjective morphisms out of `X : MetCHSep`, ordered by
  factorization.
* Remark 3.1 (`d:rem:3`): the coreflection of the full subcategory `QuotObjCat X` of surjective
  morphisms into the coslice category `Under X` via the orthogonal factorization system
  `(surjective morphisms, embeddings)` (`QuotObj.factor_iff_le_ofImage`,
  `quotObjCoreflectionAdjunction`).
* Definition 3.2 (`n:quotequiv`): the poset `QuotEquiv X` of quotient objects of `X`, obtained as
  the antisymmetrization of `QuotObj X`.
* Definitions 3.4 & 3.5 (`n:les-f`): continuous submetrics `ContinuousSubmetric X` ordered
  pointwise, and the kernel metric `kernelMetric f` of a morphism `f : X ⟶ Y`.
* Remark 3.6 (`r:sym`): recovery of a surjective morphism `γ.proj : X ⟶ γ.quot` from a continuous
  submetric `γ` via the separation-reflection quotient `MetCH.sepQuot`.
* Theorem 3.8 (`d:prop:2`): the dual adjunction between `QuotObj X` and `ContinuousSubmetric X`
  (`kernelMetric_le_iff_toQuotObj_le`), the factoring characterization
  (`ContinuousSubmetric.exists_factor_proj_iff`), the canonical isomorphism
  `isIso_quotComparison`, and the dual order isomorphism
  `quotEquivOrderIso : QuotEquiv X ≃o (ContinuousSubmetric X)ᵒᵈ`.
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory Topology
open scoped ENNReal

universe u

/-! ### Quotient objects `QuotObj X` (Section 3, lines 485–494) -/

/-- A surjective morphism in `MetCHSep` with domain `X`, representing an element of `Quot(X)`. -/
structure QuotObj (X : MetCHSep.{u}) where
  /-- The codomain of the quotient morphism. -/
  cod : MetCHSep.{u}
  /-- The surjective morphism out of `X`. -/
  hom : X ⟶ cod
  /-- Surjectivity of `hom`. -/
  surjective : Function.Surjective hom

namespace QuotObj

/-- Since `q.hom` is surjective, it is an epimorphism in `MetCHSep`. -/
theorem hom_ext {X Z : MetCHSep.{u}} (q : QuotObj X) {h₁ h₂ : q.cod ⟶ Z}
    (heq : q.hom ≫ h₁ = q.hom ≫ h₂) : h₁ = h₂ :=
  MetCHSep.Hom.ext fun y => by
    obtain ⟨x, rfl⟩ := q.surjective y
    have h := congrArg (fun k : X ⟶ Z => k x) heq
    simpa using h

/-- The factorization preorder on `QuotObj X`: `q₁ ≤ q₂` iff `q₂.hom` factors through `q₁.hom`. -/
instance (X : MetCHSep.{u}) : Preorder (QuotObj X) where
  le q₁ q₂ := ∃ h : q₁.cod ⟶ q₂.cod, q₁.hom ≫ h = q₂.hom
  le_refl q := ⟨𝟙 q.cod, Category.comp_id q.hom⟩
  le_trans _ _ _ := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    exact ⟨h₁ ≫ h₂, by rw [← Category.assoc, hh₁, hh₂]⟩

/-- Characterization of the preorder on `QuotObj X`. -/
@[simp]
theorem le_iff {X : MetCHSep.{u}} (q₁ q₂ : QuotObj X) :
    q₁ ≤ q₂ ↔ ∃ h : q₁.cod ⟶ q₂.cod, q₁.hom ≫ h = q₂.hom := Iff.rfl

/-- If `q₁` and `q₂` factor through each other, the mediating morphism `q₁.cod ⟶ q₂.cod` is an
isomorphism in `MetCHSep`. -/
theorem isIso_of_le_antisymm {X : MetCHSep.{u}} {q₁ q₂ : QuotObj X}
    (h : q₁.cod ⟶ q₂.cod) (hh : q₁.hom ≫ h = q₂.hom) (h₂₁ : q₂ ≤ q₁) : IsIso h := by
  obtain ⟨k, hk⟩ := h₂₁
  refine ⟨⟨k, q₁.hom_ext ?_, q₂.hom_ext ?_⟩⟩
  · rw [← Category.assoc, hh, hk, Category.comp_id]
  · rw [← Category.assoc, hk, hh, Category.comp_id]

/-- Two elements of `QuotObj X` are preorder-equivalent iff their codomains are isomorphic
compatibly with the quotient morphisms. -/
theorem antisymmRel_iff_exists_iso {X : MetCHSep.{u}} (q₁ q₂ : QuotObj X) :
    AntisymmRel (· ≤ ·) q₁ q₂ ↔ ∃ e : q₁.cod ≅ q₂.cod, q₁.hom ≫ e.hom = q₂.hom := by
  constructor
  · rintro ⟨⟨h, hh⟩, h₂₁⟩
    have : IsIso h := isIso_of_le_antisymm h hh h₂₁
    exact ⟨asIso h, hh⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨e.hom, he⟩, ⟨e.inv, ?_⟩⟩
    rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]

/-! ### Remark 3.1 (`d:rem:3`): Coreflection into the coslice category `Under X` -/

/-- The surjective part of the `(surjective, embedding)` factorization of `f : X ⟶ Y`, viewed as
an element of `QuotObj X`. -/
@[expose] def ofImage {X Y : MetCHSep.{u}} (f : X ⟶ Y) : QuotObj X where
  cod := MetCHSep.imageSubspace f
  hom := MetCHSep.imageProj f
  surjective := MetCHSep.surjective_imageProj f

/-- The codomain of `QuotObj.ofImage f` is `MetCHSep.imageSubspace f`. -/
@[simp]
theorem ofImage_cod {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    (ofImage f).cod = MetCHSep.imageSubspace f := rfl

/-- The morphism of `QuotObj.ofImage f` is `MetCHSep.imageProj f`. -/
@[simp]
theorem ofImage_hom {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    (ofImage f).hom = MetCHSep.imageProj f := rfl

/-- Coreflection universal property (Remark 3.1): a morphism `f : X ⟶ Y` factors through a
quotient `q : QuotObj X` iff `q ≤ QuotObj.ofImage f`. -/
theorem factor_iff_le_ofImage {X Y : MetCHSep.{u}} (q : QuotObj X) (f : X ⟶ Y) :
    (∃ h : q.cod ⟶ Y, q.hom ≫ h = f) ↔ q ≤ ofImage f := by
  constructor
  · rintro ⟨h, hh⟩
    have hlift : HasLiftingProperty q.hom (MetCHSep.imageIncl f) :=
      (MetCHSep.hasUniqueLiftingProperty_of_surjective_of_isEmbedding
        q.hom (MetCHSep.imageIncl f) q.surjective
        (MetCHSep.isEmbedding_imageIncl f)).toHasLiftingProperty
    let sq : CommSq (MetCHSep.imageProj f) q.hom (MetCHSep.imageIncl f) h :=
      ⟨by rw [MetCHSep.imageProj_comp_imageIncl, hh]⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · rintro ⟨l, hl⟩
    dsimp only [ofImage] at l hl
    refine ⟨l ≫ MetCHSep.imageIncl f, ?_⟩
    rw [← Category.assoc, hl, MetCHSep.imageProj_comp_imageIncl]

/-- Uniqueness-strengthened form of `factor_iff_le_ofImage`. -/
theorem existsUnique_factor_iff_le_ofImage {X Y : MetCHSep.{u}} (q : QuotObj X) (f : X ⟶ Y) :
    (∃! h : q.cod ⟶ Y, q.hom ≫ h = f) ↔ q ≤ ofImage f := by
  rw [← factor_iff_le_ofImage]
  exact ⟨fun ⟨h, hh, _⟩ => ⟨h, hh⟩,
    fun ⟨h, hh⟩ => ⟨h, hh, fun h' hh' => q.hom_ext (hh'.trans hh.symm)⟩⟩

end QuotObj

/-- The object property on the coslice category `Under X` selecting surjective morphisms out of
`X`. -/
def quotObjProperty (X : MetCHSep.{u}) : ObjectProperty (Under X) :=
  fun u => Function.Surjective u.hom

/-- The full subcategory `Quot(X)` of the coslice category `Under X` spanned by surjective
morphisms out of `X`. -/
abbrev QuotObjCat (X : MetCHSep.{u}) := (quotObjProperty X).FullSubcategory

/-- `QuotObjCat X` is a thin category (a preordered class): any two morphisms between the same
objects are equal, since surjective morphisms are epimorphisms in `MetCHSep`. -/
instance (X : MetCHSep.{u}) (q₁ q₂ : QuotObjCat X) : Subsingleton (q₁ ⟶ q₂) where
  allEq f g := ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext <| MetCHSep.Hom.ext fun y => by
    obtain ⟨x, rfl⟩ := q₁.property y
    have hf := congrArg (fun k : X ⟶ q₂.obj.right => k x) f.hom.w
    have hg := congrArg (fun k : X ⟶ q₂.obj.right => k x) g.hom.w
    simp only [MetCHSep.comp_apply] at hf hg
    exact hf.trans hg.symm

/-- View a `QuotObj X` as an object of the full subcategory `QuotObjCat X`. -/
def QuotObj.toQuotObjCat {X : MetCHSep.{u}} (q : QuotObj X) : QuotObjCat X :=
  ⟨Under.mk q.hom, q.surjective⟩

/-- View an object of `QuotObjCat X` as a `QuotObj X`. -/
def QuotObjCat.toQuotObj {X : MetCHSep.{u}} (q : QuotObjCat X) : QuotObj X :=
  ⟨q.obj.right, q.obj.hom, q.property⟩

/-- Morphisms in `QuotObjCat X` correspond to the preorder on `QuotObj X`. -/
theorem QuotObjCat.nonempty_hom_iff_le {X : MetCHSep.{u}} (q₁ q₂ : QuotObjCat X) :
    Nonempty (q₁ ⟶ q₂) ↔ q₁.toQuotObj ≤ q₂.toQuotObj := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.hom.right, f.hom.w⟩
  · rintro ⟨h, hh⟩
    exact ⟨ObjectProperty.homMk (Under.homMk h hh)⟩

/-- The full inclusion functor `Quot(X) ⥤ Under X`. -/
abbrev quotObjInclusion (X : MetCHSep.{u}) : QuotObjCat X ⥤ Under X :=
  (quotObjProperty X).ι

/-- Unique diagonal lift of a morphism in `Under X` into the image factorization of its codomain
(used to define the coreflector and the coreflection adjunction). -/
private noncomputable def liftToImage {X : MetCHSep.{u}} {q u : Under X}
    (hq : Function.Surjective q.hom) (f : q ⟶ u) :
    q ⟶ Under.mk (MetCHSep.imageProj u.hom) :=
  have : HasLiftingProperty q.hom (MetCHSep.imageIncl u.hom) :=
    (MetCHSep.hasUniqueLiftingProperty_of_surjective_of_isEmbedding
      q.hom (MetCHSep.imageIncl u.hom) hq
      (MetCHSep.isEmbedding_imageIncl u.hom)).toHasLiftingProperty
  let sq : CommSq (MetCHSep.imageProj u.hom) q.hom (MetCHSep.imageIncl u.hom) f.right :=
    ⟨by rw [MetCHSep.imageProj_comp_imageIncl, f.w]⟩
  Under.homMk sq.lift sq.fac_left

private theorem liftToImage_comp_imageIncl {X : MetCHSep.{u}} {q u : Under X}
    (hq : Function.Surjective q.hom) (f : q ⟶ u) :
    (liftToImage hq f).right ≫ MetCHSep.imageIncl u.hom = f.right := by
  have : HasLiftingProperty q.hom (MetCHSep.imageIncl u.hom) :=
    (MetCHSep.hasUniqueLiftingProperty_of_surjective_of_isEmbedding
      q.hom (MetCHSep.imageIncl u.hom) hq
      (MetCHSep.isEmbedding_imageIncl u.hom)).toHasLiftingProperty
  dsimp only [liftToImage, Under.homMk_right]
  exact CommSq.fac_right _

/-- The coreflector functor `Under X ⥤ QuotObjCat X` sending a morphism out of `X` to the
surjective component of its `(surjective, embedding)` factorization (Remark 3.1). -/
noncomputable def quotObjCoreflector (X : MetCHSep.{u}) : Under X ⥤ QuotObjCat X where
  obj u := ⟨Under.mk (MetCHSep.imageProj u.hom), MetCHSep.surjective_imageProj u.hom⟩
  map {u₁ _} g :=
    let incl : Under.mk (MetCHSep.imageProj u₁.hom) ⟶ u₁ :=
      Under.homMk (MetCHSep.imageIncl u₁.hom) (MetCHSep.imageProj_comp_imageIncl u₁.hom)
    ObjectProperty.homMk (liftToImage (MetCHSep.surjective_imageProj u₁.hom) (incl ≫ g))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Remark 3.1 (`d:rem:3`): the inclusion `Quot(X) ⥤ Under X` is left adjoint to the
image-factorization coreflector. -/
noncomputable def quotObjCoreflectionAdjunction (X : MetCHSep.{u}) :
    quotObjInclusion X ⊣ quotObjCoreflector X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun q u =>
        { toFun := fun f => ObjectProperty.homMk (liftToImage q.property f)
          invFun := fun g =>
            g.hom ≫ Under.homMk (MetCHSep.imageIncl u.hom)
              (MetCHSep.imageProj_comp_imageIncl u.hom)
          left_inv := fun f => Under.UnderMorphism.ext (liftToImage_comp_imageIncl q.property f)
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun f g => by
        apply Under.UnderMorphism.ext
        simp [Category.assoc]
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

/-- Remark 3.1 (`d:rem:3`): `QuotObjCat X` is a coreflective full subcategory of `Under X`. -/
noncomputable instance (X : MetCHSep.{u}) : Coreflective (quotObjInclusion X) where
  R := quotObjCoreflector X
  adj := quotObjCoreflectionAdjunction X

/-! ### Definition 3.2 (`n:quotequiv`): The poset `QuotEquiv X` of quotient objects -/

/-- The poset `QuotEquiv(X)` of quotient objects of `X : MetCHSep`, defined as the
antisymmetrization of the preordered class `QuotObj X` (Definition 3.2). -/
abbrev QuotEquiv (X : MetCHSep.{u}) := Antisymmetrization (QuotObj X) (· ≤ ·)

/-! ### Definitions 3.4 & 3.5 (`n:les-f`): Continuous submetrics and kernel metrics -/

/-- A continuous submetric on a separated metric compact Hausdorff space `X` (Definition 3.5): a
(not necessarily separated) Lawvere metric `γ : X × X → [0, ∞]` continuous into the upper topology
and pointwise bounded above by `X.dist`. -/
structure ContinuousSubmetric (X : MetCHSep.{u}) where
  /-- The underlying distance function `X → X → [0, ∞]`. -/
  dist : X → X → ℝ≥0∞
  /-- Zero self-distance. -/
  dist_self : ∀ x : X, dist x x = 0
  /-- The triangle inequality. -/
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z
  /-- Continuity into the upper topology on `[0, ∞]`. -/
  continuous_dist : Continuous (fun p : X × X => WithUpper.toUpper (dist p.1 p.2))
  /-- The submetric bound `γ(x, y) ≤ d_X(x, y)`. -/
  le_dist : ∀ x y : X, dist x y ≤ X.dist x y

namespace ContinuousSubmetric

/-- Coercion of a `ContinuousSubmetric X` to its underlying binary function `X → X → ℝ≥0∞`. -/
instance (X : MetCHSep.{u}) : CoeFun (ContinuousSubmetric X) (fun _ => X → X → ℝ≥0∞) :=
  ⟨fun γ => γ.dist⟩

/-- Extensionality for continuous submetrics. -/
@[ext]
theorem ext {X : MetCHSep.{u}} {γ₁ γ₂ : ContinuousSubmetric X}
    (h : ∀ x y : X, γ₁.dist x y = γ₂.dist x y) : γ₁ = γ₂ := by
  cases γ₁
  cases γ₂
  congr
  funext x y
  exact h x y

/-- Pointwise partial order on `ContinuousSubmetric X` (Section 3, Definition of `Subm(X)`). -/
instance (X : MetCHSep.{u}) : PartialOrder (ContinuousSubmetric X) where
  le γ₁ γ₂ := ∀ x y : X, γ₁.dist x y ≤ γ₂.dist x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := le_trans (h₁₂ x y) (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y => le_antisymm (h₁₂ x y) (h₂₁ x y)

/-- Pointwise characterization of the partial order on `ContinuousSubmetric X`. -/
@[simp]
theorem le_iff {X : MetCHSep.{u}} (γ₁ γ₂ : ContinuousSubmetric X) :
    γ₁ ≤ γ₂ ↔ ∀ x y : X, γ₁.dist x y ≤ γ₂.dist x y := Iff.rfl

/-- The distance function of a continuous submetric is lower semicontinuous. -/
theorem lowerSemicontinuous_dist {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) :
    LowerSemicontinuous (fun p : X × X => γ.dist p.1 p.2) :=
  continuous_toUpper_iff_lowerSemicontinuous.mp γ.continuous_dist

/-- Sublevel sets `{ (x, y) | γ(x, y) ≤ u }` of a continuous submetric are closed. -/
theorem isClosed_dist_le {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) (u : ℝ≥0∞) :
    IsClosed {p : X × X | γ.dist p.1 p.2 ≤ u} :=
  continuous_toUpper_iff_isClosed_sublevel.mp γ.continuous_dist u

end ContinuousSubmetric

/-- Definition 3.4 (`n:les-f`): the kernel metric `κ_f` of a morphism `f : X ⟶ Y` in `MetCHSep`,
defined by `κ_f(x, y) = d_Y(f x, f y)`. -/
def kernelMetric {X Y : MetCHSep.{u}} (f : X ⟶ Y) : ContinuousSubmetric X where
  dist x y := Y.dist (f x) (f y)
  dist_self x := Y.dist_self (f x)
  dist_triangle x y z := Y.dist_triangle (f x) (f y) (f z)
  continuous_dist := Y.continuous_dist.comp (f.continuous.prodMap f.continuous)
  le_dist x y := f.dist_le x y

/-- Pointwise evaluation of `kernelMetric f`. -/
@[simp]
theorem kernelMetric_apply {X Y : MetCHSep.{u}} (f : X ⟶ Y) (x y : X) :
    (kernelMetric f).dist x y = Y.dist (f x) (f y) := by rfl

/-! ### Remark 3.6 (`r:sym`): Recovering a quotient morphism from a continuous submetric -/

namespace ContinuousSubmetric

/-- View `X` equipped with a continuous submetric `γ` as a (possibly non-separated) metric
compact Hausdorff space in `MetCH`. -/
@[expose] def toMetCH {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) : MetCH.{u} where
  toCompHaus := X.toCompHaus
  dist := γ.dist
  dist_self := γ.dist_self
  dist_triangle := γ.dist_triangle
  continuous_dist := γ.continuous_dist

/-- The separation-reflection quotient `X / ~_γ` of `X` with respect to a continuous submetric `γ`
(Remark 3.6). -/
@[expose] def quot {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) : MetCHSep.{u} :=
  γ.toMetCH.sepQuot

/-- The canonical projection `p_γ : X ⟶ X / ~_γ` in `MetCHSep` (Remark 3.6). -/
def proj {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) : X ⟶ γ.quot where
  toFun := γ.toMetCH.sepQuotProj
  continuous_toFun := γ.toMetCH.sepQuotProj.continuous
  nonexpansive x y := by
    have h := γ.toMetCH.sepQuot_dist_proj x y
    exact h.le.trans (γ.le_dist x y)

/-- The canonical projection `γ.proj : X ⟶ γ.quot` is surjective. -/
theorem proj_surjective {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) :
    Function.Surjective γ.proj :=
  γ.toMetCH.sepQuotProj_surjective

/-- The metric on `γ.quot` pulled back along `γ.proj` equals `γ.dist`. -/
@[simp]
theorem quot_dist_proj {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) (x y : X) :
    γ.quot.dist (γ.proj x) (γ.proj y) = γ.dist x y :=
  γ.toMetCH.sepQuot_dist_proj x y

/-- The kernel metric of `γ.proj` recovers `γ`. -/
@[simp]
theorem kernelMetric_proj {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) :
    kernelMetric γ.proj = γ :=
  ContinuousSubmetric.ext fun x y => γ.quot_dist_proj x y

/-- The quotient object `p_γ : X ↠ X / ~_γ` associated to a continuous submetric `γ`. -/
@[expose] def toQuotObj {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) : QuotObj X where
  cod := γ.quot
  hom := γ.proj
  surjective := γ.proj_surjective

/-- The codomain of `γ.toQuotObj` is `γ.quot`. -/
@[simp]
theorem toQuotObj_cod {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) :
    γ.toQuotObj.cod = γ.quot := rfl

/-- The morphism of `γ.toQuotObj` is `γ.proj`. -/
@[simp]
theorem toQuotObj_hom {X : MetCHSep.{u}} (γ : ContinuousSubmetric X) :
    γ.toQuotObj.hom = γ.proj := rfl

/-! ### Theorem 3.8 (`d:prop:2`): Factoring through `γ.proj` and dual isomorphism -/

/-- Lift a morphism `f : X ⟶ Y` along `γ.proj : X ⟶ γ.quot` whenever `kernelMetric f ≤ γ`. -/
def liftOfKernelMetricLe {X Y : MetCHSep.{u}} (γ : ContinuousSubmetric X)
    (f : X ⟶ Y) (h : kernelMetric f ≤ γ) : γ.quot ⟶ Y :=
  MetCH.sepQuotLift
    ({ toFun := f
       continuous_toFun := f.continuous
       nonexpansive := fun x y => h x y } : γ.toMetCH ⟶ Y.toMetCH)

/-- Pointwise computation of `liftOfKernelMetricLe` on `γ.proj x`. -/
@[simp]
theorem liftOfKernelMetricLe_proj {X Y : MetCHSep.{u}} (γ : ContinuousSubmetric X)
    (f : X ⟶ Y) (h : kernelMetric f ≤ γ) (x : X) :
    γ.liftOfKernelMetricLe f h (γ.proj x) = f x :=
  MetCH.sepQuotLift_proj
    ({ toFun := f
       continuous_toFun := f.continuous
       nonexpansive := fun x y => h x y } : γ.toMetCH ⟶ Y.toMetCH) x

/-- Factorization identity for `liftOfKernelMetricLe`. -/
@[simp]
theorem proj_comp_liftOfKernelMetricLe {X Y : MetCHSep.{u}} (γ : ContinuousSubmetric X)
    (f : X ⟶ Y) (h : kernelMetric f ≤ γ) :
    γ.proj ≫ γ.liftOfKernelMetricLe f h = f :=
  MetCHSep.Hom.ext fun x => γ.liftOfKernelMetricLe_proj f h x

/-- Uniqueness of the factorization through `γ.proj`. -/
theorem liftOfKernelMetricLe_unique {X Y : MetCHSep.{u}} (γ : ContinuousSubmetric X)
    (f : X ⟶ Y) (h : kernelMetric f ≤ γ) (g : γ.quot ⟶ Y) (hg : γ.proj ≫ g = f) :
    g = γ.liftOfKernelMetricLe f h :=
  γ.toQuotObj.hom_ext (by
    change γ.proj ≫ g = γ.proj ≫ γ.liftOfKernelMetricLe f h
    rw [hg, proj_comp_liftOfKernelMetricLe])

/-- A morphism `f : X ⟶ Y` factors through `γ.proj : X ⟶ γ.quot` iff `kernelMetric f ≤ γ`. -/
theorem exists_factor_proj_iff {X Y : MetCHSep.{u}} (γ : ContinuousSubmetric X) (f : X ⟶ Y) :
    (∃ h : γ.quot ⟶ Y, γ.proj ≫ h = f) ↔ kernelMetric f ≤ γ := by
  constructor
  · rintro ⟨h, hh⟩ x y
    have hfx : f x = h (γ.proj x) := (congrArg (fun k : X ⟶ Y => k x) hh).symm
    have hfy : f y = h (γ.proj y) := (congrArg (fun k : X ⟶ Y => k y) hh).symm
    rw [kernelMetric_apply, hfx, hfy]
    calc Y.dist (h (γ.proj x)) (h (γ.proj y))
        ≤ γ.quot.dist (γ.proj x) (γ.proj y) := h.dist_le _ _
      _ = γ.dist x y := γ.quot_dist_proj x y
  · intro hf
    exact ⟨γ.liftOfKernelMetricLe f hf, γ.proj_comp_liftOfKernelMetricLe f hf⟩

end ContinuousSubmetric

/-- Dual adjunction between `QuotObj X` and `ContinuousSubmetric X` (Theorem 3.8):
`κ_q ≤ γ ↔ p_γ ≤ q`. -/
theorem kernelMetric_le_iff_toQuotObj_le {X : MetCHSep.{u}}
    (q : QuotObj X) (γ : ContinuousSubmetric X) :
    kernelMetric q.hom ≤ γ ↔ γ.toQuotObj ≤ q :=
  (γ.exists_factor_proj_iff q.hom).symm

/-- Taking kernel metrics is antitone on `QuotObj X`. -/
theorem kernelMetric_antitone {X : MetCHSep.{u}} {q₁ q₂ : QuotObj X} (h : q₁ ≤ q₂) :
    kernelMetric q₂.hom ≤ kernelMetric q₁.hom := by
  obtain ⟨k, hk⟩ := h
  intro x y
  have h1 : q₂.hom x = k (q₁.hom x) := (congrArg (fun f : X ⟶ q₂.cod => f x) hk).symm
  have h2 : q₂.hom y = k (q₁.hom y) := (congrArg (fun f : X ⟶ q₂.cod => f y) hk).symm
  rw [kernelMetric_apply, kernelMetric_apply, h1, h2]
  exact k.dist_le _ _

/-- Sending a continuous submetric `γ` to its quotient `γ.toQuotObj` is antitone. -/
theorem toQuotObj_antitone {X : MetCHSep.{u}} {γ₁ γ₂ : ContinuousSubmetric X} (h : γ₁ ≤ γ₂) :
    γ₂.toQuotObj ≤ γ₁.toQuotObj := by
  rw [← kernelMetric_le_iff_toQuotObj_le]
  change kernelMetric γ₁.proj ≤ γ₂
  rw [ContinuousSubmetric.kernelMetric_proj]
  exact h

/-- The canonical comparison morphism `ε_f : (kernelMetric f).quot ⟶ Y` factoring `f : X ⟶ Y`
through `(kernelMetric f).proj` (Theorem 3.8). -/
def quotComparison {X Y : MetCHSep.{u}} (f : X ⟶ Y) : (kernelMetric f).quot ⟶ Y :=
  (kernelMetric f).liftOfKernelMetricLe f le_rfl

/-- Pointwise evaluation of `quotComparison f` on `(kernelMetric f).proj x`. -/
@[simp]
theorem quotComparison_proj {X Y : MetCHSep.{u}} (f : X ⟶ Y) (x : X) :
    quotComparison f ((kernelMetric f).proj x) = f x :=
  (kernelMetric f).liftOfKernelMetricLe_proj f le_rfl x

/-- Factorization identity `(kernelMetric f).proj ≫ quotComparison f = f`. -/
@[simp]
theorem proj_comp_quotComparison {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    (kernelMetric f).proj ≫ quotComparison f = f :=
  (kernelMetric f).proj_comp_liftOfKernelMetricLe f le_rfl

/-- The canonical comparison morphism `quotComparison f` is an embedding for every morphism
`f : X ⟶ Y` in `MetCHSep` (Theorem 3.8). -/
theorem isEmbedding_quotComparison {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    MetCHSep.IsEmbedding (quotComparison f) :=
  MetCHSep.isEmbedding_of_dist_eq fun a b => by
    obtain ⟨x, rfl⟩ := (kernelMetric f).proj_surjective a
    obtain ⟨y, rfl⟩ := (kernelMetric f).proj_surjective b
    rw [quotComparison_proj, quotComparison_proj, ContinuousSubmetric.quot_dist_proj,
      kernelMetric_apply]

/-- For a surjective morphism `q : QuotObj X`, the canonical comparison morphism
`quotComparison q.hom : (kernelMetric q.hom).quot ⟶ q.cod` is an isomorphism (Theorem 3.8). -/
theorem isIso_quotComparison {X : MetCHSep.{u}} (q : QuotObj X) :
    IsIso (quotComparison q.hom) := by
  have hsurj : Function.Surjective (quotComparison q.hom) := fun y => by
    obtain ⟨x, rfl⟩ := q.surjective y
    exact ⟨(kernelMetric q.hom).proj x, quotComparison_proj q.hom x⟩
  exact MetCHSep.isOrthogonalFactorization_surjective_embedding.isIso_of_mem_left_of_mem_right
    ((MetCHSep.surjectiveMorphism_iff _).mpr hsurj)
    ((MetCHSep.embeddingMorphism_iff _).mpr (isEmbedding_quotComparison q.hom))

/-- For every `q : QuotObj X`, `(kernelMetric q.hom).toQuotObj` is preorder-equivalent to `q`
(Theorem 3.8). -/
theorem toQuotObj_kernelMetric_antisymmRel {X : MetCHSep.{u}} (q : QuotObj X) :
    AntisymmRel (· ≤ ·) (kernelMetric q.hom).toQuotObj q := by
  have : IsIso (quotComparison q.hom) := isIso_quotComparison q
  let e : (kernelMetric q.hom).quot ≅ q.cod := asIso (quotComparison q.hom)
  refine ⟨⟨e.hom, proj_comp_quotComparison q.hom⟩, ⟨e.inv, ?_⟩⟩
  change q.hom ≫ e.inv = (kernelMetric q.hom).proj
  calc q.hom ≫ e.inv
      = ((kernelMetric q.hom).proj ≫ quotComparison q.hom) ≫ e.inv := by
        rw [proj_comp_quotComparison]
    _ = (kernelMetric q.hom).proj ≫ (quotComparison q.hom ≫ e.inv) := Category.assoc _ _ _
    _ = (kernelMetric q.hom).proj ≫ 𝟙 _ := congrArg ((kernelMetric q.hom).proj ≫ ·) e.hom_inv_id
    _ = (kernelMetric q.hom).proj := Category.comp_id _

/-- Theorem 3.8 (`d:prop:2`): the dual order isomorphism `QuotEquiv X ≃o (ContinuousSubmetric X)ᵒᵈ`
between quotient objects of `X` and continuous submetrics on `X` with the reversed order. -/
def quotEquivOrderIso (X : MetCHSep.{u}) :
    QuotEquiv X ≃o (ContinuousSubmetric X)ᵒᵈ where
  toFun := Quotient.lift (fun q : QuotObj X => OrderDual.toDual (kernelMetric q.hom))
    fun q₁ q₂ h => congrArg OrderDual.toDual
      (le_antisymm (kernelMetric_antitone h.2) (kernelMetric_antitone h.1))
  invFun γ := toAntisymmetrization (· ≤ ·) (OrderDual.ofDual γ).toQuotObj
  left_inv q := by
    induction q using Antisymmetrization.ind with | _ q =>
    exact Quotient.sound (toQuotObj_kernelMetric_antisymmRel q)
  right_inv γ := by
    change OrderDual.toDual (kernelMetric (OrderDual.ofDual γ).proj) = γ
    rw [ContinuousSubmetric.kernelMetric_proj]
    rfl
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Antisymmetrization.ind with | _ q₁ =>
    induction q₂ using Antisymmetrization.ind with | _ q₂ =>
    change OrderDual.toDual (kernelMetric q₁.hom) ≤ OrderDual.toDual (kernelMetric q₂.hom) ↔
      toAntisymmetrization (· ≤ ·) q₁ ≤ toAntisymmetrization (· ≤ ·) q₂
    rw [OrderDual.toDual_le_toDual, toAntisymmetrization_le_toAntisymmetrization_iff]
    constructor
    · intro h
      exact le_trans (toQuotObj_kernelMetric_antisymmRel q₁).2
        ((kernelMetric_le_iff_toQuotObj_le q₂ (kernelMetric q₁.hom)).mp h)
    · exact kernelMetric_antitone

/-- Evaluation of `quotEquivOrderIso` on a quotient representative. -/
@[simp]
theorem quotEquivOrderIso_toAntisymmetrization {X : MetCHSep.{u}} (q : QuotObj X) :
    quotEquivOrderIso X (toAntisymmetrization (· ≤ ·) q) =
      OrderDual.toDual (kernelMetric q.hom) := by rfl

/-- Evaluation of `(quotEquivOrderIso X).symm` on a continuous submetric. -/
@[simp]
theorem quotEquivOrderIso_symm_apply {X : MetCHSep.{u}} (γ : (ContinuousSubmetric X)ᵒᵈ) :
    (quotEquivOrderIso X).symm γ =
      toAntisymmetrization (· ≤ ·) (OrderDual.ofDual γ).toQuotObj := by rfl

end Papers.arxiv_2408_07039
