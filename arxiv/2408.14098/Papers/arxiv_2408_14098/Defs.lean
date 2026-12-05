module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
   Jiaqun Wei, "Quotients of extriangulated categories induced by selforthogonal subcategories",
   arXiv:2408.14098, https://arxiv.org/abs/2408.14098. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14098/README.md.
-/

public import PaperLib.CategoryTheory.Extriangulated.Basic
public import PaperLib.CategoryTheory.Extriangulated.CotorsionPair
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough

/-!
# Definitions and Preliminaries for Quotients of Extriangulated Categories

This module formalizes Section 2 of Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang, and Jiaqun Wei,
*Quotients of extriangulated categories induced by selforthogonal subcategories*
(`arXiv:2408.14098`), on top of `CategoryTheory.Extriangulated.ExtriangulatedStructure` and
`TauCeti.MorphismIdeal`.

## Main declarations

- `Papers.arxiv_2408_14098.ModCat`, `Papers.arxiv_2408_14098.modCat`,
  `Papers.arxiv_2408_14098.quotientCat`, `Papers.arxiv_2408_14098.quotientFunctor`,
  `Papers.arxiv_2408_14098.subcatProp`, `Papers.arxiv_2408_14098.stableQuotient`,
  `Papers.arxiv_2408_14098.stableQuotientFunctor`:
  ideal quotient categories and coherent functor categories.
- `Papers.arxiv_2408_14098.IsInflation`, `Papers.arxiv_2408_14098.IsDeflation`,
  `Papers.arxiv_2408_14098.isInflation_biprod_lift`,
  `Papers.arxiv_2408_14098.isDeflation_biprod_desc`:
  inflations, deflations, and `[NP, Corollary 3.16]` biproduct gluing.
- `Papers.arxiv_2408_14098.IsProjective`, `Papers.arxiv_2408_14098.IsInjective`,
  `Papers.arxiv_2408_14098.projectiveSubcat`, `Papers.arxiv_2408_14098.injectiveSubcat`,
  `Papers.arxiv_2408_14098.HasEnoughProjectives`,
  `Papers.arxiv_2408_14098.HasEnoughInjectives`:
  projective and injective objects in an extriangulated category (`[HZZ, Definition 4.1]`).
- `Papers.arxiv_2408_14098.IsExactOn`, `Papers.arxiv_2408_14098.IsCoexactOn`:
  $\mathcal{W}$-exact and $\mathcal{W}$-coexact $\mathbb{E}$-triangles (`[HZZ]`).
- `Papers.arxiv_2408_14098.IsSelforthogonal`:
  selforthogonal subcategories ($\mathbb{E}(\mathcal{X}, \mathcal{X}) = 0$).
- `Papers.arxiv_2408_14098.IsStronglyContravariantlyFiniteIn`,
  `Papers.arxiv_2408_14098.IsStronglyCovariantlyFiniteIn`,
  `Papers.arxiv_2408_14098.IsStronglyContravariantlyFinite`,
  `Papers.arxiv_2408_14098.IsStronglyCovariantlyFinite`,
  `Papers.arxiv_2408_14098.IsStronglyFunctoriallyFinite`,
  `Papers.arxiv_2408_14098.IsClusterTilting`:
  strong finiteness conditions (`[ZZ, Definition 3.21]`) and cluster-tilting subcategories
  (`[CZZ]`).
- `Papers.arxiv_2408_14098.isStronglyContravariantlyFinite_iff`,
  `Papers.arxiv_2408_14098.isStronglyCovariantlyFinite_iff`,
  `Papers.arxiv_2408_14098.isStronglyFunctoriallyFinite_iff`:
  characterizations via approximations and projectives/injectives
  (Remark 2.10, citing `[ZZ1, Remark 2.9]`).

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, lines 151--426) of
`main.tex` (`arXiv:2408.14098`).
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Opposite TauCeti ZeroObject

universe w v u

section Carriers

@[expose] public section

/-- The category `Mod D` of contravariant additive-group-valued functors on `D`. -/
abbrev ModCat (D : Type u) [Category.{v} D] : Type (max u (v + 1)) :=
  Dᵒᵖ ⥤ AddCommGrpCat.{v}

/-- The category `mod D` of coherent (finitely presented) contravariant functors on a preadditive
category `D`. -/
abbrev modCat (D : Type u) [Category.{v} D] [Preadditive D] : Type (max u (v + 1)) :=
  (TauCeti.isFinitelyPresentedFunctor D).FullSubcategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The ideal quotient category `C / [X]` modulo morphisms factoring through `X`. -/
abbrev quotientCat (X : ObjectProperty C) : Type u :=
  X.factorIdeal.Quotient

/-- The quotient functor `C ⥤ C / [X]`. -/
abbrev quotientFunctor (X : ObjectProperty C) : C ⥤ quotientCat X :=
  X.factorIdeal.quotientFunctor

/-- Restriction of an object property `U` to the full subcategory determined by `X`. -/
def subcatProp (U X : ObjectProperty C) : ObjectProperty X.FullSubcategory :=
  fun x ↦ U x.obj

/-- The stable quotient category `X / [U]` of a full subcategory `X` modulo morphisms factoring
through `U`. -/
abbrev stableQuotient (U X : ObjectProperty C) : Type u :=
  (subcatProp U X).factorIdeal.Quotient

/-- The quotient functor `X.FullSubcategory ⥤ X / [U]`. -/
abbrev stableQuotientFunctor (U X : ObjectProperty C) :
    X.FullSubcategory ⥤ stableQuotient U X :=
  (subcatProp U X).factorIdeal.quotientFunctor

end

end Carriers

public section

section Approximations

variable {C : Type u} [Category.{v} C]

/-- A morphism `f : U₀ ⟶ A` is a **right `U`-approximation** of `A` if `U U₀` and every morphism
`W ⟶ A` from an object `W` with `U W` factors through `f`. -/
structure IsRightApproximation (U : ObjectProperty C) {U₀ A : C} (f : U₀ ⟶ A) : Prop where
  prop : U U₀
  exists_comp_eq : ∀ {W : C}, U W → ∀ (g : W ⟶ A), ∃ h : W ⟶ U₀, h ≫ f = g

/-- A morphism `f : A ⟶ V₀` is a **left `V`-approximation** of `A` if `V V₀` and every morphism
`A ⟶ W` into an object `W` with `V W` factors through `f`. -/
structure IsLeftApproximation (V : ObjectProperty C) {A V₀ : C} (f : A ⟶ V₀) : Prop where
  prop : V V₀
  exists_comp_eq : ∀ {W : C}, V W → ∀ (g : A ⟶ W), ∃ h : V₀ ⟶ W, f ≫ h = g

lemma isLeftApproximation_id {V : ObjectProperty C} {A : C} (hA : V A) :
    IsLeftApproximation V (𝟙 A) :=
  ⟨hA, fun _ g ↦ ⟨g, Category.id_comp g⟩⟩

lemma IsLeftApproximation.biprodMap_of_prop [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {V : ObjectProperty C} {A₁ V₁ A₂ V₂ : C} {f₁ : A₁ ⟶ V₁} {f₂ : A₂ ⟶ V₂}
    (hf₁ : IsLeftApproximation V f₁) (hf₂ : IsLeftApproximation V f₂) (hV : V (V₁ ⊞ V₂)) :
    IsLeftApproximation V (biprod.map f₁ f₂) :=
  ⟨hV, fun {W} hW g ↦ by
    obtain ⟨h₁, hh₁⟩ := hf₁.exists_comp_eq hW (biprod.inl ≫ g)
    obtain ⟨h₂, hh₂⟩ := hf₂.exists_comp_eq hW (biprod.inr ≫ g)
    refine ⟨biprod.desc h₁ h₂, ?_⟩
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_map, Category.assoc, biprod.inl_desc, hh₁]
    · rw [← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_desc, hh₂]⟩

lemma IsLeftApproximation.biprodMap [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {V : ObjectProperty C} [V.IsClosedUnderBinaryProducts]
    {A₁ V₁ A₂ V₂ : C} {f₁ : A₁ ⟶ V₁} {f₂ : A₂ ⟶ V₂}
    (hf₁ : IsLeftApproximation V f₁) (hf₂ : IsLeftApproximation V f₂) :
    IsLeftApproximation V (biprod.map f₁ f₂) :=
  hf₁.biprodMap_of_prop hf₂ (V.prop_biprod_of_isClosedUnderBinaryProducts hf₁.prop hf₂.prop)

/-- An object property `X` is **contravariantly finite** if every object admits a right
`X`-approximation. -/
structure IsContravariantlyFinite (X : ObjectProperty C) : Prop where
  exists_rightApproximation (A : C) : ∃ (X₀ : C) (f : X₀ ⟶ A), IsRightApproximation X f

/-- An object property `X` is **covariantly finite** if every object admits a left
`X`-approximation. -/
structure IsCovariantlyFinite (X : ObjectProperty C) : Prop where
  exists_leftApproximation (A : C) : ∃ (X₀ : C) (f : A ⟶ X₀), IsLeftApproximation X f

/-- An object property `X` is **functorially finite** if it is both contravariantly finite and
covariantly finite. -/
@[expose]
def IsFunctoriallyFinite (X : ObjectProperty C) : Prop :=
  IsContravariantlyFinite X ∧ IsCovariantlyFinite X

lemma isFunctoriallyFinite_iff (X : ObjectProperty C) :
    IsFunctoriallyFinite X ↔ IsContravariantlyFinite X ∧ IsCovariantlyFinite X :=
  Iff.rfl

end Approximations

variable {C : Type u} [Category.{v} C] [Preadditive C]

omit [Preadditive C] in
lemma subcatProp_def (U X : ObjectProperty C) :
    subcatProp U X = fun x ↦ U x.obj :=
  rfl

omit [Preadditive C] in
@[simp]
lemma mem_subcatProp_iff (U X : ObjectProperty C) (x : X.FullSubcategory) :
    subcatProp U X x ↔ U x.obj :=
  Iff.rfl

section ExtriangulatedDefs

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-! ### Inflations, deflations, and `[NP, Corollary 3.16]` -/

/-- A morphism `x : A ⟶ B` is an **inflation** (`[NP, Definition 2.15]`) if it occurs as the
first morphism of some `𝔼`-triangle `A ⟶ B ⟶ D`. -/
@[expose]
def IsInflation (S : ExtriangulatedStructure.{w} C) {A B : C} (x : A ⟶ B) : Prop :=
  ∃ (D : C) (y : B ⟶ D) (δ : S.EObj D A), S.IsETriangle x y δ

/-- A morphism `y : B ⟶ D` is a **deflation** (`[NP, Definition 2.15]`) if it occurs as the
second morphism of some `𝔼`-triangle `A ⟶ B ⟶ D`. -/
@[expose]
def IsDeflation (S : ExtriangulatedStructure.{w} C) {B D : C} (y : B ⟶ D) : Prop :=
  ∃ (A : C) (x : A ⟶ B) (δ : S.EObj D A), S.IsETriangle x y δ

lemma isInflation_def (S : ExtriangulatedStructure.{w} C) {A B : C} (x : A ⟶ B) :
    IsInflation S x = ∃ (D : C) (y : B ⟶ D) (δ : S.EObj D A), S.IsETriangle x y δ :=
  rfl

lemma isDeflation_def (S : ExtriangulatedStructure.{w} C) {B D : C} (y : B ⟶ D) :
    IsDeflation S y = ∃ (A : C) (x : A ⟶ B) (δ : S.EObj D A), S.IsETriangle x y δ :=
  rfl

lemma isInflation_of_isETriangle {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) :
    IsInflation S x :=
  ⟨D, y, δ, h⟩

lemma isDeflation_of_isETriangle {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) :
    IsDeflation S y :=
  ⟨A, x, δ, h⟩

/-- **`[NP, Corollary 3.16(1)]`**: if `x : A ⟶ B` is an inflation and `f : A ⟶ C₀` is any
morphism, then `biprod.lift f x : A ⟶ C₀ ⊞ B` is part of an `𝔼`-triangle. -/
theorem isInflation_biprod_lift {S : ExtriangulatedStructure.{w} C} {A B C₀ : C}
    (f : A ⟶ C₀) {x : A ⟶ B} (hx : IsInflation S x) :
    ∃ (E : C) (y' : C₀ ⊞ B ⟶ E) (δ' : S.EObj E A),
      S.IsETriangle (biprod.lift f x) y' δ' := by
  obtain ⟨D, y, δ, hxy⟩ := hx
  let β : C₀ ⊞ A ≅ C₀ ⊞ A :=
    { hom := biprod.desc biprod.inl (biprod.inr + f ≫ biprod.inl)
      inv := biprod.desc biprod.inl (biprod.inr - f ≫ biprod.inl)
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_desc, biprod.inl_desc, Category.comp_id]
        · rw [← Category.assoc, biprod.inr_desc, Preadditive.add_comp, biprod.inr_desc,
            Category.assoc, biprod.inl_desc, sub_add_cancel, Category.comp_id]
      inv_hom_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_desc, biprod.inl_desc, Category.comp_id]
        · rw [← Category.assoc, biprod.inr_desc, Preadditive.sub_comp, biprod.inr_desc,
            Category.assoc, biprod.inl_desc, add_sub_cancel_right, Category.comp_id] }
  have hlift : (biprod.inl : A ⟶ A ⊞ C₀) ≫ (biprod.braiding A C₀ ≪≫ β).hom =
      biprod.lift f (𝟙 A) := by
    apply biprod.hom_ext
    · simp [β]
    · simp [β]
  have hinf₁ : S.IsETriangle (biprod.lift f (𝟙 A))
      ((biprod.braiding A C₀ ≪≫ β).inv ≫ biprod.snd)
      (S.pullback (Iso.refl C₀).inv (S.pushout (Iso.refl A).hom (0 : S.EObj C₀ A))) :=
    (S.isETriangle_zero A C₀).isETriangle_of_iso (Iso.refl A) (biprod.braiding A C₀ ≪≫ β)
      (Iso.refl C₀) (by simpa using hlift) (by simp)
  have hinf₂ : S.IsETriangle (biprod.map (𝟙 C₀) x) (biprod.map (0 : C₀ ⟶ 0) y)
      (S.pullback biprod.fst (S.pushout biprod.inl (0 : S.EObj 0 C₀)) +
        S.pullback biprod.snd (S.pushout biprod.inr δ)) :=
    S.isETriangle_biprod (ExtriangulatedStructure.IsETriangle.id_zero S C₀) hxy
  obtain ⟨E, h', _, _, δ'', hcomp, _, _⟩ := S.et4 hinf₁ hinf₂
  have hl : biprod.lift f (𝟙 A) ≫ biprod.map (𝟙 C₀) x = biprod.lift f x := by
    apply biprod.hom_ext <;> simp
  rw [hl] at hcomp
  exact ⟨E, h', δ'', hcomp⟩

/-- **`[NP, Corollary 3.16(2)]`**: if `y : D ⟶ C₀` is a deflation and `f : A ⟶ C₀` is any
morphism, then `biprod.desc f y : A ⊞ D ⟶ C₀` is part of an `𝔼`-triangle. -/
theorem isDeflation_biprod_desc {S : ExtriangulatedStructure.{w} C} {A C₀ D : C}
    (f : A ⟶ C₀) {y : D ⟶ C₀} (hy : IsDeflation S y) :
    ∃ (B : C) (x' : B ⟶ A ⊞ D) (δ' : S.EObj C₀ B),
      S.IsETriangle x' (biprod.desc f y) δ' := by
  obtain ⟨B₀, x₀, δ₀, hxy⟩ := hy
  have hxop : IsInflation S.op y.op :=
    ⟨op B₀, x₀.op, δ₀, (S.op_isETriangle_op x₀ y δ₀).mpr hxy⟩
  obtain ⟨Eop, gop, δop, hgop⟩ := isInflation_biprod_lift (S := S.op) f.op hxop
  let ψ : op A ⊞ op D ≅ op (A ⊞ D) := (biprod.opIso A D).symm
  have hdesc : (biprod.lift f.op y.op ≫ ψ.hom).unop = biprod.desc f y := by
    apply biprod.hom_ext'
    · apply Quiver.Hom.op_inj
      simp [ψ]
    · apply Quiver.Hom.op_inj
      simp [ψ]
  have hcomm : biprod.lift f.op y.op ≫ ψ.hom = (Iso.refl (op C₀)).hom ≫ (biprod.desc f y).op := by
    rw [Iso.refl_hom, Category.id_comp, ← hdesc, Quiver.Hom.op_unop]
  have htr := hgop.isETriangle_of_iso (Iso.refl (op C₀)) ψ (Iso.refl Eop)
    (x' := (biprod.desc f y).op) (y' := ψ.inv ≫ gop) hcomm (by simp)
  exact ⟨Eop.unop, (ψ.inv ≫ gop).unop, _, (S.op_isETriangle _ _ _).mp htr⟩

/-! ### Projective and injective objects in an extriangulated category -/

/-- An object `P` in an extriangulated category `(C, S)` is **projective** (`[HZZ, Definition 4.1]`)
if `g ↦ g ≫ y` is surjective on `Hom_C(P, B) ⟶ Hom_C(P, D)` for every `𝔼`-triangle `A ⟶ B ⟶ D`
(equivalently, `𝔼(P, -) = 0`; in exact/abelian categories this makes
`0 ⟶ Hom_C(P, A) ⟶ Hom_C(P, B) ⟶ Hom_C(P, D) ⟶ 0` exact). -/
@[expose]
def IsProjective (S : ExtriangulatedStructure.{w} C) (P : C) : Prop :=
  ∀ {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A},
    S.IsETriangle x y δ → ∀ f : P ⟶ D, ∃ g : P ⟶ B, g ≫ y = f

/-- An object `I` in an extriangulated category `(C, S)` is **injective** (`[HZZ, Definition 4.1]`)
if `g ↦ x ≫ g` is surjective on `Hom_C(B, I) ⟶ Hom_C(A, I)` for every `𝔼`-triangle `A ⟶ B ⟶ D`
(equivalently, `𝔼(-, I) = 0`; in exact/abelian categories this makes
`0 ⟶ Hom_C(D, I) ⟶ Hom_C(B, I) ⟶ Hom_C(A, I) ⟶ 0` exact). -/
@[expose]
def IsInjective (S : ExtriangulatedStructure.{w} C) (I : C) : Prop :=
  ∀ {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A},
    S.IsETriangle x y δ → ∀ f : A ⟶ I, ∃ g : B ⟶ I, x ≫ g = f

lemma isProjective_def (S : ExtriangulatedStructure.{w} C) (P : C) :
    IsProjective S P =
      ∀ {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A},
        S.IsETriangle x y δ → ∀ f : P ⟶ D, ∃ g : P ⟶ B, g ≫ y = f :=
  rfl

lemma isInjective_def (S : ExtriangulatedStructure.{w} C) (I : C) :
    IsInjective S I =
      ∀ {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A},
        S.IsETriangle x y δ → ∀ f : A ⟶ I, ∃ g : B ⟶ I, x ≫ g = f :=
  rfl

/-- Lift a morphism `P ⟶ D` along the deflation `y : B ⟶ D` when `P` is projective. -/
lemma IsProjective.exists_comp_eq {S : ExtriangulatedStructure.{w} C} {P : C}
    (hP : IsProjective S P) {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (htri : S.IsETriangle x y δ) (f : P ⟶ D) : ∃ g : P ⟶ B, g ≫ y = f :=
  hP htri f

/-- Extend a morphism `A ⟶ I` along the inflation `x : A ⟶ B` when `I` is injective. -/
lemma IsInjective.exists_comp_eq {S : ExtriangulatedStructure.{w} C} {I : C}
    (hI : IsInjective S I) {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (htri : S.IsETriangle x y δ) (f : A ⟶ I) : ∃ g : B ⟶ I, x ≫ g = f :=
  hI htri f

/-- The full subcategory of projective objects of `(C, S)`. -/
@[expose]
def projectiveSubcat (S : ExtriangulatedStructure.{w} C) : ObjectProperty C :=
  IsProjective S

/-- The full subcategory of injective objects of `(C, S)`. -/
@[expose]
def injectiveSubcat (S : ExtriangulatedStructure.{w} C) : ObjectProperty C :=
  IsInjective S

@[simp]
lemma mem_projectiveSubcat_iff (S : ExtriangulatedStructure.{w} C) (P : C) :
    projectiveSubcat S P ↔ IsProjective S P :=
  Iff.rfl

@[simp]
lemma mem_injectiveSubcat_iff (S : ExtriangulatedStructure.{w} C) (I : C) :
    injectiveSubcat S I ↔ IsInjective S I :=
  Iff.rfl

/-- An extriangulated category `(C, S)` has **enough projective objects** if every object `A` admits
an `𝔼`-triangle `B ⟶ P ⟶ A` with `P` projective. -/
@[expose]
def HasEnoughProjectives (S : ExtriangulatedStructure.{w} C) : Prop :=
  ∀ A : C, ∃ (B P : C) (x : B ⟶ P) (y : P ⟶ A) (δ : S.EObj A B),
    S.IsETriangle x y δ ∧ IsProjective S P

/-- An extriangulated category `(C, S)` has **enough injective objects** if every object `A` admits
an `𝔼`-triangle `A ⟶ I ⟶ B` with `I` injective. -/
@[expose]
def HasEnoughInjectives (S : ExtriangulatedStructure.{w} C) : Prop :=
  ∀ A : C, ∃ (I B : C) (x : A ⟶ I) (y : I ⟶ B) (δ : S.EObj B A),
    S.IsETriangle x y δ ∧ IsInjective S I

lemma hasEnoughProjectives_def (S : ExtriangulatedStructure.{w} C) :
    HasEnoughProjectives S =
      ∀ A : C, ∃ (B P : C) (x : B ⟶ P) (y : P ⟶ A) (δ : S.EObj A B),
        S.IsETriangle x y δ ∧ IsProjective S P :=
  rfl

lemma hasEnoughInjectives_def (S : ExtriangulatedStructure.{w} C) :
    HasEnoughInjectives S =
      ∀ A : C, ∃ (I B : C) (x : A ⟶ I) (y : I ⟶ B) (δ : S.EObj B A),
        S.IsETriangle x y δ ∧ IsInjective S I :=
  rfl

/-! ### `W`-exact and `W`-coexact `𝔼`-triangles and selforthogonal subcategories -/

/-- An `𝔼`-triangle `A ⟶ B ⟶ D` is **`W`-exact** (`[HZZ]`, `main.tex:315--319`) if for every
`W₀ ∈ W`, every morphism `A ⟶ W₀` extends along `x : A ⟶ B` to `B ⟶ W₀` (using extriangulated
right-exactness rather than exact-category monicity `0 → Hom(D, W₀) → ...`, matching every use in
`main.tex` and coinciding with `main.tex:317` in exact/abelian categories). -/
@[expose]
def IsExactOn (S : ExtriangulatedStructure.{w} C) (W : ObjectProperty C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) : Prop :=
  S.IsETriangle x y δ ∧ ∀ {W₀ : C}, W W₀ → ∀ f : A ⟶ W₀, ∃ g : B ⟶ W₀, x ≫ g = f

/-- An `𝔼`-triangle `A ⟶ B ⟶ D` is **`W`-coexact** (`[HZZ]`, `main.tex:318`) if for every `W₀ ∈ W`,
every morphism `W₀ ⟶ D` lifts along `y : B ⟶ D` to `W₀ ⟶ B` (matching every use in `main.tex` and
coinciding with `0 → Hom(W₀, A) → ... → 0` in exact/abelian categories). -/
@[expose]
def IsCoexactOn (S : ExtriangulatedStructure.{w} C) (W : ObjectProperty C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) : Prop :=
  S.IsETriangle x y δ ∧ ∀ {W₀ : C}, W W₀ → ∀ f : W₀ ⟶ D, ∃ g : W₀ ⟶ B, g ≫ y = f

lemma isExactOn_def (S : ExtriangulatedStructure.{w} C) (W : ObjectProperty C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) :
    IsExactOn S W x y δ =
      (S.IsETriangle x y δ ∧ ∀ {W₀ : C}, W W₀ → ∀ f : A ⟶ W₀, ∃ g : B ⟶ W₀, x ≫ g = f) :=
  rfl

lemma isCoexactOn_def (S : ExtriangulatedStructure.{w} C) (W : ObjectProperty C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) :
    IsCoexactOn S W x y δ =
      (S.IsETriangle x y δ ∧ ∀ {W₀ : C}, W W₀ → ∀ f : W₀ ⟶ D, ∃ g : W₀ ⟶ B, g ≫ y = f) :=
  rfl

lemma IsExactOn.isETriangle {S : ExtriangulatedStructure.{w} C} {W : ObjectProperty C}
    {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : IsExactOn S W x y δ) : S.IsETriangle x y δ :=
  h.1

lemma IsExactOn.exists_ext {S : ExtriangulatedStructure.{w} C} {W : ObjectProperty C}
    {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : IsExactOn S W x y δ) {W₀ : C} (hW₀ : W W₀) (f : A ⟶ W₀) :
    ∃ g : B ⟶ W₀, x ≫ g = f :=
  h.2 hW₀ f

lemma IsCoexactOn.isETriangle {S : ExtriangulatedStructure.{w} C} {W : ObjectProperty C}
    {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : IsCoexactOn S W x y δ) : S.IsETriangle x y δ :=
  h.1

lemma IsCoexactOn.exists_lift {S : ExtriangulatedStructure.{w} C} {W : ObjectProperty C}
    {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : IsCoexactOn S W x y δ) {W₀ : C} (hW₀ : W W₀) (f : W₀ ⟶ D) :
    ∃ g : W₀ ⟶ B, g ≫ y = f :=
  h.2 hW₀ f

/-- A subcategory `X` is **selforthogonal** if `𝔼(X, X) = 0`. -/
@[expose, reducible]
def IsSelforthogonal (S : ExtriangulatedStructure.{w} C) (X : ObjectProperty C) : Prop :=
  ∀ {X₁ X₂ : C}, X X₁ → X X₂ → S.IsEOrthogonal X₁ X₂

lemma isSelforthogonal_def (S : ExtriangulatedStructure.{w} C) (X : ObjectProperty C) :
    IsSelforthogonal S X = ∀ {X₁ X₂ : C}, X X₁ → X X₂ → S.IsEOrthogonal X₁ X₂ :=
  rfl

lemma isSelforthogonal_iff_forall_eq_zero (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) :
    IsSelforthogonal S X ↔ ∀ {X₁ X₂ : C}, X X₁ → X X₂ → ∀ δ : S.EObj X₁ X₂, δ = 0 := by
  simp [isSelforthogonal_def, S.isEOrthogonal_iff_forall_eq_zero]

lemma IsSelforthogonal.isEOrthogonal {S : ExtriangulatedStructure.{w} C} {X : ObjectProperty C}
    (hX : IsSelforthogonal S X) {X₁ X₂ : C} (h₁ : X X₁) (h₂ : X X₂) :
    S.IsEOrthogonal X₁ X₂ :=
  hX h₁ h₂

lemma IsSelforthogonal.ext_eq_zero {S : ExtriangulatedStructure.{w} C} {X : ObjectProperty C}
    (hX : IsSelforthogonal S X) {X₁ X₂ : C} (h₁ : X X₁) (h₂ : X X₂) (δ : S.EObj X₁ X₂) :
    δ = 0 :=
  (hX h₁ h₂).eq_zero δ

/-! ### Strong finiteness and cluster-tilting subcategories -/

/-- A subcategory `U` is **strongly contravariantly finite in `X`** (`[ZZ, Definition 3.21]`) if
every `A ∈ X` admits an `𝔼`-triangle `A₁ ⟶ U₀ \xrightarrow{f} A` with `f` a right
`U`-approximation of `A`. -/
@[expose]
def IsStronglyContravariantlyFiniteIn (S : ExtriangulatedStructure.{w} C)
    (U X : ObjectProperty C) : Prop :=
  ∀ {A : C}, X A → ∃ (A₁ U₀ : C) (x : A₁ ⟶ U₀) (f : U₀ ⟶ A) (δ : S.EObj A A₁),
    S.IsETriangle x f δ ∧ IsRightApproximation U f

/-- A subcategory `V` is **strongly covariantly finite in `X`** (`[ZZ, Definition 3.21]`) if
every `A ∈ X` admits an `𝔼`-triangle `A \xrightarrow{f} V₀ ⟶ A¹` with `f` a left
`V`-approximation of `A`. -/
@[expose]
def IsStronglyCovariantlyFiniteIn (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) : Prop :=
  ∀ {A : C}, X A → ∃ (V₀ A₁ : C) (f : A ⟶ V₀) (y : V₀ ⟶ A₁) (δ : S.EObj A₁ A),
    S.IsETriangle f y δ ∧ IsLeftApproximation V f

/-- A subcategory `X` is **strongly contravariantly finite** in `C` if it is strongly
contravariantly finite in `⊤`. -/
@[expose]
def IsStronglyContravariantlyFinite (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) : Prop :=
  IsStronglyContravariantlyFiniteIn S X ⊤

/-- A subcategory `X` is **strongly covariantly finite** in `C` if it is strongly covariantly
finite in `⊤`. -/
@[expose]
def IsStronglyCovariantlyFinite (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) : Prop :=
  IsStronglyCovariantlyFiniteIn S X ⊤

/-- A subcategory `X` is **strongly functorially finite** in `C` if it is both strongly
contravariantly finite and strongly covariantly finite in `C`. -/
@[expose]
def IsStronglyFunctoriallyFinite (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) : Prop :=
  IsStronglyContravariantlyFinite S X ∧ IsStronglyCovariantlyFinite S X

/-- A subcategory `X` is **cluster-tilting** (`[CZZ]`) if it is strongly functorially finite in `C`
and satisfies `M ∈ X ↔ 𝔼(M, X) = 0` and `M ∈ X ↔ 𝔼(X, M) = 0`. -/
@[expose]
def IsClusterTilting (S : ExtriangulatedStructure.{w} C) (X : ObjectProperty C) : Prop :=
  IsStronglyFunctoriallyFinite S X ∧
    (∀ M : C, X M ↔ ∀ {X₀ : C}, X X₀ → S.IsEOrthogonal M X₀) ∧
    (∀ M : C, X M ↔ ∀ {X₀ : C}, X X₀ → S.IsEOrthogonal X₀ M)

lemma isStronglyContravariantlyFiniteIn_def (S : ExtriangulatedStructure.{w} C)
    (U X : ObjectProperty C) :
    IsStronglyContravariantlyFiniteIn S U X =
      ∀ {A : C}, X A → ∃ (A₁ U₀ : C) (x : A₁ ⟶ U₀) (f : U₀ ⟶ A) (δ : S.EObj A A₁),
        S.IsETriangle x f δ ∧ IsRightApproximation U f :=
  rfl

lemma isStronglyCovariantlyFiniteIn_def (S : ExtriangulatedStructure.{w} C)
    (V X : ObjectProperty C) :
    IsStronglyCovariantlyFiniteIn S V X =
      ∀ {A : C}, X A → ∃ (V₀ A₁ : C) (f : A ⟶ V₀) (y : V₀ ⟶ A₁) (δ : S.EObj A₁ A),
        S.IsETriangle f y δ ∧ IsLeftApproximation V f :=
  rfl

lemma isStronglyContravariantlyFinite_def (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) :
    IsStronglyContravariantlyFinite S X = IsStronglyContravariantlyFiniteIn S X ⊤ :=
  rfl

lemma isStronglyCovariantlyFinite_def (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) :
    IsStronglyCovariantlyFinite S X = IsStronglyCovariantlyFiniteIn S X ⊤ :=
  rfl

lemma isStronglyFunctoriallyFinite_def (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) :
    IsStronglyFunctoriallyFinite S X =
      (IsStronglyContravariantlyFinite S X ∧ IsStronglyCovariantlyFinite S X) :=
  rfl

lemma isClusterTilting_def (S : ExtriangulatedStructure.{w} C) (X : ObjectProperty C) :
    IsClusterTilting S X =
      (IsStronglyFunctoriallyFinite S X ∧
        (∀ M : C, X M ↔ ∀ {X₀ : C}, X X₀ → S.IsEOrthogonal M X₀) ∧
        (∀ M : C, X M ↔ ∀ {X₀ : C}, X X₀ → S.IsEOrthogonal X₀ M)) :=
  rfl

/-! ### Basic properties and Remark 2.10 (`[ZZ1, Remark 2.9]`) -/

lemma isCoexactOn_of_isRightApproximation {S : ExtriangulatedStructure.{w} C}
    {U : ObjectProperty C} {A₁ U₀ A : C} {x : A₁ ⟶ U₀} {f : U₀ ⟶ A} {δ : S.EObj A A₁}
    (htri : S.IsETriangle x f δ) (hf : IsRightApproximation U f) :
    IsCoexactOn S U x f δ :=
  ⟨htri, fun {_} hW g ↦ hf.exists_comp_eq hW g⟩

lemma isExactOn_of_isLeftApproximation {S : ExtriangulatedStructure.{w} C}
    {V : ObjectProperty C} {A V₀ A₁ : C} {f : A ⟶ V₀} {y : V₀ ⟶ A₁} {δ : S.EObj A₁ A}
    (htri : S.IsETriangle f y δ) (hf : IsLeftApproximation V f) :
    IsExactOn S V f y δ :=
  ⟨htri, fun {_} hW g ↦ hf.exists_comp_eq hW g⟩

lemma isProjective_iff_ext_eq_zero {S : ExtriangulatedStructure.{w} C} (P : C) :
    IsProjective S P ↔ ∀ {A : C} (δ : S.EObj P A), δ = 0 := by
  constructor
  · intro hP A δ
    obtain ⟨B, x, y, htri⟩ := S.exists_etriangle δ
    obtain ⟨g, hg⟩ := hP htri (𝟙 P)
    exact htri.eq_zero_iff_isSplitEpi.mpr ⟨⟨g, hg⟩⟩
  · intro h0 A B D x y δ htri f
    exact (htri.exists_comp_y_eq_iff f).mp (h0 (S.pullback f δ))

lemma isInjective_iff_ext_eq_zero {S : ExtriangulatedStructure.{w} C} (I : C) :
    IsInjective S I ↔ ∀ {D : C} (δ : S.EObj D I), δ = 0 := by
  constructor
  · intro hI D δ
    obtain ⟨B, x, y, htri⟩ := S.exists_etriangle δ
    obtain ⟨g, hg⟩ := hI htri (𝟙 I)
    exact htri.eq_zero_iff_isSplitMono.mpr ⟨⟨g, hg⟩⟩
  · intro h0 A B D x y δ htri f
    exact (htri.exists_x_comp_eq_iff f).mp (h0 (S.pushout f δ))

/-- Retracts of projective objects are projective. -/
lemma IsProjective.of_retract {S : ExtriangulatedStructure.{w} C} {P Q : C}
    (r : Retract P Q) (hQ : IsProjective S Q) : IsProjective S P := by
  intro A B D x y δ htri f
  obtain ⟨g, hg⟩ := hQ htri (r.r ≫ f)
  exact ⟨r.i ≫ g, by rw [Category.assoc, hg, r.retract_assoc]⟩

/-- Retracts of injective objects are injective. -/
lemma IsInjective.of_retract {S : ExtriangulatedStructure.{w} C} {I J : C}
    (r : Retract I J) (hJ : IsInjective S J) : IsInjective S I := by
  intro A B D x y δ htri f
  obtain ⟨g, hg⟩ := hJ htri (f ≫ r.i)
  exact ⟨g ≫ r.r, by rw [reassoc_of% hg, r.retract, Category.comp_id]⟩

/-- Binary biproducts of projective objects are projective. -/
lemma IsProjective.biprod {S : ExtriangulatedStructure.{w} C} {P₁ P₂ : C}
    (hP₁ : IsProjective S P₁) (hP₂ : IsProjective S P₂) : IsProjective S (P₁ ⊞ P₂) := by
  intro A B D x y δ htri f
  obtain ⟨g₁, hg₁⟩ := hP₁ htri (biprod.inl ≫ f)
  obtain ⟨g₂, hg₂⟩ := hP₂ htri (biprod.inr ≫ f)
  refine ⟨biprod.desc g₁ g₂, ?_⟩
  apply biprod.hom_ext'
  · simp [hg₁]
  · simp [hg₂]

/-- Binary biproducts of injective objects are injective. -/
lemma IsInjective.biprod {S : ExtriangulatedStructure.{w} C} {I₁ I₂ : C}
    (hI₁ : IsInjective S I₁) (hI₂ : IsInjective S I₂) : IsInjective S (I₁ ⊞ I₂) := by
  intro A B D x y δ htri f
  obtain ⟨g₁, hg₁⟩ := hI₁ htri (f ≫ biprod.fst)
  obtain ⟨g₂, hg₂⟩ := hI₂ htri (f ≫ biprod.snd)
  refine ⟨biprod.lift g₁ g₂, ?_⟩
  apply biprod.hom_ext
  · simp [hg₁]
  · simp [hg₂]

/-- A projective object is `E`-orthogonal on the left to every object. -/
lemma IsProjective.isEOrthogonal {S : ExtriangulatedStructure.{w} C} {P : C}
    (hP : IsProjective S P) (A : C) : S.IsEOrthogonal P A :=
  S.isEOrthogonal_iff_forall_eq_zero.mpr fun δ ↦ (isProjective_iff_ext_eq_zero P).mp hP δ

/-- An injective object is `E`-orthogonal on the right to every object. -/
lemma IsInjective.isEOrthogonal {S : ExtriangulatedStructure.{w} C} {I : C}
    (hI : IsInjective S I) (D : C) : S.IsEOrthogonal D I :=
  S.isEOrthogonal_iff_forall_eq_zero.mpr fun δ ↦ (isInjective_iff_ext_eq_zero I).mp hI δ

/-- Zero objects are projective, so `projectiveSubcat S` contains zero. -/
instance instContainsZeroProjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (projectiveSubcat S).ContainsZero := by
  refine ⟨0, isZero_zero C, ?_⟩
  rw [mem_projectiveSubcat_iff, isProjective_iff_ext_eq_zero]
  intro A δ
  exact (S.isEOrthogonal_of_isZero_left (isZero_zero C)).eq_zero δ

/-- Zero objects are injective, so `injectiveSubcat S` contains zero. -/
instance instContainsZeroInjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (injectiveSubcat S).ContainsZero := by
  refine ⟨0, isZero_zero C, ?_⟩
  rw [mem_injectiveSubcat_iff, isInjective_iff_ext_eq_zero]
  intro D δ
  exact (S.isEOrthogonal_of_isZero_right (isZero_zero C)).eq_zero δ

/-- `projectiveSubcat S` is closed under retracts (and hence isomorphisms). -/
instance instIsStableUnderRetractsProjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (projectiveSubcat S).IsStableUnderRetracts where
  of_retract r hQ := IsProjective.of_retract r hQ

/-- `injectiveSubcat S` is closed under retracts (and hence isomorphisms). -/
instance instIsStableUnderRetractsInjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (injectiveSubcat S).IsStableUnderRetracts where
  of_retract r hJ := IsInjective.of_retract r hJ

/-- Zero objects are projective, so `projectiveSubcat S` is nonempty. -/
instance instNonemptyProjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (projectiveSubcat S).Nonempty :=
  ⟨0, (projectiveSubcat S).prop_zero⟩

/-- Zero objects are injective, so `injectiveSubcat S` is nonempty. -/
instance instNonemptyInjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (injectiveSubcat S).Nonempty :=
  ⟨0, (injectiveSubcat S).prop_zero⟩

/-- `projectiveSubcat S` is closed under binary biproducts. -/
instance instIsClosedUnderBinaryProductsProjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (projectiveSubcat S).IsClosedUnderBinaryProducts :=
  (projectiveSubcat S).isClosedUnderBinaryProducts_of_prop_biprod
    fun _ _ h₁ h₂ ↦ IsProjective.biprod h₁ h₂

/-- `injectiveSubcat S` is closed under binary biproducts. -/
instance instIsClosedUnderBinaryProductsInjectiveSubcat (S : ExtriangulatedStructure.{w} C) :
    (injectiveSubcat S).IsClosedUnderBinaryProducts :=
  (injectiveSubcat S).isClosedUnderBinaryProducts_of_prop_biprod
    fun _ _ h₁ h₂ ↦ IsInjective.biprod h₁ h₂

/-- When `(C, S)` has enough projectives, `P(C)` is nonempty. -/
lemma HasEnoughProjectives.projectiveSubcat_nonempty {S : ExtriangulatedStructure.{w} C}
    (hProj : HasEnoughProjectives S) : (projectiveSubcat S).Nonempty := by
  obtain ⟨_, P, _, _, _, _, hP⟩ := hProj 0
  exact ⟨P, hP⟩

/-- When `(C, S)` has enough injectives, `I(C)` is nonempty. -/
lemma HasEnoughInjectives.injectiveSubcat_nonempty {S : ExtriangulatedStructure.{w} C}
    (hInj : HasEnoughInjectives S) : (injectiveSubcat S).Nonempty := by
  obtain ⟨I, _, _, _, _, _, hI⟩ := hInj 0
  exact ⟨I, hI⟩

/-- When `(C, S)` has enough projectives, `P(C)` is strongly contravariantly finite in every
subcategory `X`. -/
lemma isStronglyContravariantlyFiniteIn_projectiveSubcat {S : ExtriangulatedStructure.{w} C}
    (hProj : HasEnoughProjectives S) (X : ObjectProperty C) :
    IsStronglyContravariantlyFiniteIn S (projectiveSubcat S) X := by
  intro A _
  obtain ⟨B, P, x, y, δ, htri, hP⟩ := hProj A
  exact ⟨B, P, x, y, δ, htri, ⟨hP, fun {P'} hP' g ↦ hP' htri g⟩⟩

/-- When `(C, S)` has enough injectives, `I(C)` is strongly covariantly finite in every
subcategory `X`. -/
lemma isStronglyCovariantlyFiniteIn_injectiveSubcat {S : ExtriangulatedStructure.{w} C}
    (hInj : HasEnoughInjectives S) (X : ObjectProperty C) :
    IsStronglyCovariantlyFiniteIn S (injectiveSubcat S) X := by
  intro A _
  obtain ⟨I, B, x, y, δ, htri, hI⟩ := hInj A
  exact ⟨I, B, x, y, δ, htri, ⟨hI, fun {I'} hI' g ↦ hI' htri g⟩⟩

/-- **Remark 2.10(1) (`[ZZ1, Remark 2.9]`)**: Under enough projectives, a retract-closed
subcategory `X` is strongly contravariantly finite in `C` if and only if `X` is contravariantly
finite in `C` and contains `P(C)`. -/
theorem isStronglyContravariantlyFinite_iff {S : ExtriangulatedStructure.{w} C}
    (hProj : HasEnoughProjectives S) (X : ObjectProperty C) [X.IsStableUnderRetracts]
    [X.IsClosedUnderBinaryProducts] :
    IsStronglyContravariantlyFinite S X ↔
      IsContravariantlyFinite X ∧ projectiveSubcat S ≤ X := by
  constructor
  · intro hStrong
    refine ⟨⟨fun A ↦ ?_⟩, fun P hP ↦ ?_⟩
    · obtain ⟨_, X₀, _, f, _, _, hf⟩ := hStrong trivial
      exact ⟨X₀, f, hf⟩
    · obtain ⟨_, X₀, _, f, _, htri, hf⟩ := hStrong trivial
      obtain ⟨s, hs⟩ := hP htri (𝟙 P)
      exact X.prop_of_retract ⟨s, f, hs⟩ hf.prop
  · rintro ⟨hContra, hPX⟩ A _
    obtain ⟨X₀, f₀, hf₀⟩ := hContra.exists_rightApproximation A
    obtain ⟨B, P, x, p, δ, htri, hP⟩ := hProj A
    have hX₀P : X (X₀ ⊞ P) := X.prop_biprod_of_isClosedUnderBinaryProducts hf₀.prop (hPX P hP)
    obtain ⟨K, g, δ', htri'⟩ := isInflation_biprod_lift (S := S.op) f₀.op
      ⟨op B, x.op, δ, (S.op_isETriangle_op x p δ).mpr htri⟩
    let ψ : op X₀ ⊞ op P ≅ op (X₀ ⊞ P) := (biprod.opIso X₀ P).symm
    have hdesc : (biprod.lift f₀.op p.op ≫ ψ.hom).unop = biprod.desc f₀ p := by
      apply biprod.hom_ext'
      · apply Quiver.Hom.op_inj; simp [ψ]
      · apply Quiver.Hom.op_inj; simp [ψ]
    have hcomm : biprod.lift f₀.op p.op ≫ ψ.hom =
        (Iso.refl (op A)).hom ≫ (biprod.desc f₀ p).op := by
      rw [Iso.refl_hom, Category.id_comp, ← hdesc, Quiver.Hom.op_unop]
    have htr := (S.op_isETriangle _ _ _).mp
      (htri'.isETriangle_of_iso (Iso.refl (op A)) ψ (Iso.refl K)
        (x' := (biprod.desc f₀ p).op) (y' := ψ.inv ≫ g) hcomm (by simp))
    refine ⟨K.unop, X₀ ⊞ P, (ψ.inv ≫ g).unop, biprod.desc f₀ p, _, htr, ⟨hX₀P, fun {X'} hX' u ↦ ?_⟩⟩
    obtain ⟨h₀, hh₀⟩ := hf₀.exists_comp_eq hX' u
    exact ⟨biprod.lift h₀ 0, by simp [hh₀]⟩

/-- **Remark 2.10(2) (`[ZZ1, Remark 2.9]`)**: Under enough injectives, a retract-closed
subcategory `X` is strongly covariantly finite in `C` if and only if `X` is covariantly finite in
`C` and contains `I(C)`. -/
theorem isStronglyCovariantlyFinite_iff {S : ExtriangulatedStructure.{w} C}
    (hInj : HasEnoughInjectives S) (X : ObjectProperty C) [X.IsStableUnderRetracts]
    [X.IsClosedUnderBinaryProducts] :
    IsStronglyCovariantlyFinite S X ↔
      IsCovariantlyFinite X ∧ injectiveSubcat S ≤ X := by
  constructor
  · intro hStrong
    refine ⟨⟨fun A ↦ ?_⟩, fun I hI ↦ ?_⟩
    · obtain ⟨X₀, _, f, _, _, _, hf⟩ := hStrong trivial
      exact ⟨X₀, f, hf⟩
    · obtain ⟨X₀, _, f, _, _, htri, hf⟩ := hStrong trivial
      obtain ⟨r, hr⟩ := hI htri (𝟙 I)
      exact X.prop_of_retract ⟨f, r, hr⟩ hf.prop
  · rintro ⟨hCov, hIX⟩ A _
    obtain ⟨X₀, f₀, hf₀⟩ := hCov.exists_leftApproximation A
    obtain ⟨I, B, i, y, δ, htri, hI⟩ := hInj A
    have hX₀I : X (X₀ ⊞ I) := X.prop_biprod_of_isClosedUnderBinaryProducts hf₀.prop (hIX I hI)
    obtain ⟨K, g, δ', htri'⟩ := isInflation_biprod_lift f₀ (isInflation_of_isETriangle htri)
    refine ⟨X₀ ⊞ I, K, biprod.lift f₀ i, g, δ', htri', ⟨hX₀I, fun {X'} hX' u ↦ ?_⟩⟩
    obtain ⟨h₀, hh₀⟩ := hf₀.exists_comp_eq hX' u
    exact ⟨biprod.desc h₀ 0, by simp [hh₀]⟩

/-- **Remark 2.10(3) (`[ZZ1, Remark 2.9]`)**: Under enough projectives and enough injectives, a
retract-closed subcategory `X` is strongly functorially finite in `C` if and only if `X` is
functorially finite and contains `P(C)` and `I(C)`. -/
theorem isStronglyFunctoriallyFinite_iff {S : ExtriangulatedStructure.{w} C}
    (hProj : HasEnoughProjectives S) (hInj : HasEnoughInjectives S)
    (X : ObjectProperty C) [X.IsStableUnderRetracts] [X.IsClosedUnderBinaryProducts] :
    IsStronglyFunctoriallyFinite S X ↔
      IsFunctoriallyFinite X ∧ projectiveSubcat S ≤ X ∧ injectiveSubcat S ≤ X := by
  rw [isStronglyFunctoriallyFinite_def, isFunctoriallyFinite_iff,
    isStronglyContravariantlyFinite_iff hProj X, isStronglyCovariantlyFinite_iff hInj X]
  tauto

end ExtriangulatedDefs

/-! ### Ideal membership in full subcategories -/

/-- Any morphism in `(subcatProp U X).factorIdeal` has underlying morphism in `U.factorIdeal`. -/
lemma mem_factorIdeal_of_mem_subcatFactorIdeal {U X : ObjectProperty C}
    {x y : X.FullSubcategory} {f : x ⟶ y}
    (hf : f ∈ (subcatProp U X).factorIdeal.hom x y) :
    f.hom ∈ U.factorIdeal.hom x.obj y.obj := by
  let I : TauCeti.MorphismIdeal X.FullSubcategory :=
    { hom := fun a b ↦
        { carrier := {g : a ⟶ b | g.hom ∈ U.factorIdeal.hom a.obj b.obj}
          zero_mem' := (U.factorIdeal.hom a.obj b.obj).zero_mem'
          add_mem' := fun {g₁ g₂} h₁ h₂ ↦ (U.factorIdeal.hom a.obj b.obj).add_mem' h₁ h₂
          neg_mem' := fun {g} hg ↦ (U.factorIdeal.hom a.obj b.obj).neg_mem' hg }
      comp_mem_left := fun {a b c} g h hg ↦ U.factorIdeal.comp_mem_left g.hom hg
      comp_mem_right := fun {a b c} g h hg ↦ U.factorIdeal.comp_mem_right h.hom hg }
  have hle : (subcatProp U X).factorIdeal ≤ I :=
    (subcatProp U X).factorIdeal_le_iff.mpr fun {a b z} hz i p ↦
      U.comp_mem_factorIdeal hz i.hom p.hom
  exact hle x y hf

/-- When `U ≤ X` with `U` nonempty and closed under binary biproducts, a morphism `f : x ⟶ y` in
`X.FullSubcategory` lies in `(subcatProp U X).factorIdeal` if and only if `f.hom : x.obj ⟶ y.obj`
factors through some object `U₀` satisfying `U U₀`. -/
lemma mem_subcatFactorIdeal_iff [HasBinaryBiproducts C] {U X : ObjectProperty C} (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    {x y : X.FullSubcategory} {f : x ⟶ y} :
    f ∈ (subcatProp U X).factorIdeal.hom x y ↔
      ∃ (U₀ : C), U U₀ ∧ ∃ (i : x.obj ⟶ U₀) (p : U₀ ⟶ y.obj), f.hom = i ≫ p := by
  constructor
  · intro hf
    have hf' : f.hom ∈ U.factorIdeal.hom x.obj y.obj :=
      mem_factorIdeal_of_mem_subcatFactorIdeal hf
    rw [U.mem_factorIdeal_iff, U.factorsThrough_iff] at hf'
    exact hf'
  · rintro ⟨U₀, hU₀, i, p, hf⟩
    let u : X.FullSubcategory := ⟨U₀, hUX U₀ hU₀⟩
    have hcomp : (ObjectProperty.homMk i : x ⟶ u) ≫ (ObjectProperty.homMk p : u ⟶ y) = f := by
      ext
      exact hf.symm
    rw [← hcomp]
    exact (subcatProp U X).comp_mem_factorIdeal (Z := u) hU₀ _ _

/-- A composite `i ≫ p` factoring through `U₀` with `U U₀` lies in `(subcatProp U X).factorIdeal`
when `U ≤ X`. -/
lemma mem_subcatFactorIdeal_of_comp {U X : ObjectProperty C} (hUX : U ≤ X)
    {x y : X.FullSubcategory} {U₀ : C} (hU₀ : U U₀) (i : x.obj ⟶ U₀) (p : U₀ ⟶ y.obj) :
    (ObjectProperty.homMk (i ≫ p) : x ⟶ y) ∈ (subcatProp U X).factorIdeal.hom x y := by
  let u : X.FullSubcategory := ⟨U₀, hUX U₀ hU₀⟩
  have hcomp : (ObjectProperty.homMk i : x ⟶ u) ≫ (ObjectProperty.homMk p : u ⟶ y) =
      (ObjectProperty.homMk (i ≫ p) : x ⟶ y) := by
    ext
    rfl
  rw [← hcomp]
  exact (subcatProp U X).comp_mem_factorIdeal (Z := u) hU₀ _ _

end

end Papers.arxiv_2408_14098
