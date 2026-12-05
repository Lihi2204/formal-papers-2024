module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Menni, Walter Tholen, "Revisiting
   Hugo Volger's paper Uber die Existenz der freien Algebren", arXiv:2412.20286 (v2),
   https://arxiv.org/abs/2412.20286v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2412_20286.KanColimits
public import Papers.arxiv_2412_20286.WeaklyCofiltered

import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Volger's Pullback Lemma, Howlett--Schumacher Finality, and Volger's Theorem+

Formalizes Section 3 (`\label{Lemma5}`, `Volger_March_2026.tex:567–607`) and Section 4.2
(`\label{HSLemma4}` `688–705`, `\label{VolgerTheorem+}` `744–758`) of Matías Menni and Walter
Tholen, *Revisiting Hugo Volger's paper Über die Existenz der freien Algebren*
(`arXiv:2412.20286v2`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on `WeaklyCofiltered.lean` for Section 2 (`\label{PropLem3.2}`–`\label{Lemma5WPCnew}`):

- **Lemma 3.5**: Span transitivity of
  `ElementSpanRel (commaProjHomFunctor F G c d)` and quotient formulas
  (`colimitCommaProjHomIsoQuot`, `lemma5_colimitIsoSigmaQuot`) when `B` has pullbacks preserved
  (weakly) by `G`, along with the forward span-transitivity consequence of Proposition 2.7 and
  Remark 2.6.
- **Lemma 4.1**: Adjunction `hsPiLeftFunctor F c ⊣ hsPiFunctor F c` and
  finality of `hsPiFunctor F c` with no product-preservation assumption on `F`.
- **Theorem 4.2**: Preservation of `< r`-ary products by
  `F.lan.obj (G ⋙ coyoneda.obj (op d))` when `G` satisfies `(WPC)` and preserves `< r`-ary
  products (`volgerPlus_preservesLimit`, `volgerPlus_preservesProductsOfShape`,
  `volgerPlus_preservesCardProducts`).

## Main declarations

- `Papers.arxiv_2412_20286.commaProjHomFunctor`,
  `Papers.arxiv_2412_20286.elementSpanRel_commaProjHomFunctor_iff`,
  `Papers.arxiv_2412_20286.isSpanTransitive_commaProjHomFunctor_of_isWeaklyCofiltered`,
  `Papers.arxiv_2412_20286.colimitCommaProjHomIsoQuot`,
  `Papers.arxiv_2412_20286.lemma5_colimitIsoSigmaQuot`
- `Papers.arxiv_2412_20286.hsPiProjFunctor`, `Papers.arxiv_2412_20286.hsPiFunctor`,
  `Papers.arxiv_2412_20286.hsPiLeftFunctor`, `Papers.arxiv_2412_20286.hsPiAdjunction`,
  `Papers.arxiv_2412_20286.hsPiFunctor_final`, `Papers.arxiv_2412_20286.hsColimitIso`
- `Papers.arxiv_2412_20286.volgerPlus_preservesLimit`,
  `Papers.arxiv_2412_20286.volgerPlus_preservesProductsOfShape`,
  `Papers.arxiv_2412_20286.volgerPlus_preservesCardProducts`

## Source correspondence

- Section 2 (`\label{PropLem3.2}`–`\label{Lemma5WPCnew}`, `Volger_March_2026.tex:358–462`):
  `IsWeaklyCofiltered`, `HasWeakPullbackCondition`, `isWeaklyCofiltered_structuredArrow_of_wpc`,
  `SpanTripleRel`, and `lemma5WPCnew_colimitIsoSigmaQuot` live in `WeaklyCofiltered.lean` and are
  re-exported via `public import`.
- Section 3, `\label{Lemma5}` (`Volger_March_2026.tex:567–607`): `commaProjHomFunctor`,
  `elementSpanRel_commaProjHomFunctor_iff`, `isSpanTransitive_commaProjHomFunctor_of_wpc`,
  `colimitCommaProjHomIsoQuotOfWPC`,
  `isSpanTransitive_commaProjHomFunctor_of_preservesWeakPullbacks`,
  `isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks`, `colimitCommaProjHomIsoQuot`,
  `lemma5_colimitIsoSigmaQuot`.
- Section 4.2, `\label{HSLemma4}` (`Volger_March_2026.tex:688–705`): `hsPiProjFunctor`,
  `hsPiFunctor`, `hsPiLeftFunctor`, `hsPiFunctorCompProjIso`, `hsPiAdjunction`,
  `hsPiFunctor_final`, `hsColimitIso`.
- Section 4.2, `\label{VolgerTheorem+}` (`Volger_March_2026.tex:744–758`):
  `volgerPlus_preservesLimit`, `volgerPlus_preservesProductsOfShape`,
  `volgerPlus_preservesCardProducts`.
-/

public section

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits Opposite ConcreteCategory
open scoped Cardinal

section Lemma5AndWPC

universe w v₁ v₂ u₁ u₂ u₃

/-- The functor `P_{c,d} := D(d, G(V_{F,c}(-))) : CostructuredArrow F c ⥤ Type w`
of `\label{Lemma5}` (`Volger_March_2026.tex:570–571`) and `\label{Lemma5WPCnew}` (`434–440`). -/
@[implicit_reducible, expose]
def commaProjHomFunctor {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D) :
    CostructuredArrow F c ⥤ Type w :=
  CostructuredArrow.proj F c ⋙ G ⋙ coyoneda.obj (op d)

/-- Definitional unfolding of `commaProjHomFunctor`. -/
theorem commaProjHomFunctor_def {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D) :
    commaProjHomFunctor F G c d = CostructuredArrow.proj F c ⋙ G ⋙ coyoneda.obj (op d) :=
  rfl

@[simp]
theorem commaProjHomFunctor_obj {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (p : CostructuredArrow F c) :
    (commaProjHomFunctor F G c d).obj p = (d ⟶ G.obj p.left) := by
  exact rfl

@[simp]
theorem commaProjHomFunctor_map_apply {B : Type w} [Category.{v₁} B]
    {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    (c : C) (d : D) {p q : CostructuredArrow F c} (u : p ⟶ q) (x : d ⟶ G.obj p.left) :
    (commaProjHomFunctor F G c d).map u x = x ≫ G.map u.left :=
  rfl

/-- Explicit span characterization of `ElementSpanRel (commaProjHomFunctor F G c d)` matching
**Lemma 3.5 (`\label{Lemma5}`, `Volger_March_2026.tex:569–593`)**. -/
theorem elementSpanRel_commaProjHomFunctor_iff {B : Type w} [Category.{v₁} B]
    {C : Type u₂} [Category.{w} C] {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    (c : C) (d : D)
    (p p' : Σ q : CostructuredArrow F c, (commaProjHomFunctor F G c d).obj q) :
    ElementSpanRel (commaProjHomFunctor F G c d) p p' ↔
      ∃ (b₁ : B) (z₁ : F.obj b₁ ⟶ c) (f : CostructuredArrow.mk z₁ ⟶ p.1)
        (g : CostructuredArrow.mk z₁ ⟶ p'.1) (x₁ : d ⟶ G.obj b₁),
        x₁ ≫ G.map f.left = p.2 ∧ x₁ ≫ G.map g.left = p'.2 := by
  rw [elementSpanRel_iff_exists]
  exact ⟨fun ⟨q₁, x₁, f, g, hf, hg⟩ ↦ ⟨q₁.left, q₁.hom, f, g, x₁, hf, hg⟩,
    fun ⟨_, z₁, f, g, x₁, hf, hg⟩ ↦ ⟨CostructuredArrow.mk z₁, x₁, f, g, hf, hg⟩⟩

/-- Elementwise span characterization of `ElementSpanRel (commaProjHomFunctor F G c d)` in terms
of morphisms in `B`. -/
theorem elementSpanRel_commaProjHomFunctor_iff_exists {B : Type w} [Category.{v₁} B]
    {C : Type u₂} [Category.{w} C] {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    (c : C) (d : D)
    (p p' : Σ q : CostructuredArrow F c, (commaProjHomFunctor F G c d).obj q) :
    ElementSpanRel (commaProjHomFunctor F G c d) p p' ↔
      ∃ (b₁ : B) (f : b₁ ⟶ p.1.left) (g : b₁ ⟶ p'.1.left) (x₁ : d ⟶ G.obj b₁),
        F.map f ≫ p.1.hom = F.map g ≫ p'.1.hom ∧
          x₁ ≫ G.map f = p.2 ∧ x₁ ≫ G.map g = p'.2 := by
  rw [elementSpanRel_commaProjHomFunctor_iff]
  exact ⟨fun ⟨b₁, _, f, g, x₁, hf, hg⟩ ↦
      ⟨b₁, f.left, g.left, x₁,
        (CostructuredArrow.w f).trans (CostructuredArrow.w g).symm, hf, hg⟩,
    fun ⟨b₁, f, g, x₁, hfg, hf, hg⟩ ↦
      ⟨b₁, F.map f ≫ p.1.hom, CostructuredArrow.homMk f rfl,
        CostructuredArrow.homMk g hfg.symm, x₁, hf, hg⟩⟩

/-- Forward span-transitivity direction extending Proposition 2.7 (`\label{PropLem3.2}`,
`Volger_March_2026.tex:358–400`) via Remark 2.6: if
`StructuredArrow d G` is weakly cofiltered, then `ElementSpanRel (commaProjHomFunctor F G c d)`
is transitive for every `F : B ⥤ C` and `c : C`. -/
theorem isSpanTransitive_commaProjHomFunctor_of_isWeaklyCofiltered
    {B : Type w} [Category.{v₁} B] {D : Type u₃} [Category.{w} D] (G : B ⥤ D) (d : D)
    (hwc : IsWeaklyCofiltered (StructuredArrow d G))
    {C : Type u₂} [Category.{w} C] (F : B ⥤ C) (c : C) :
    IsSpanTransitive (commaProjHomFunctor F G c d) := by
  rw [isSpanTransitive_def]
  intro p₁ p₂ p₃ h₁₂ h₂₃
  rw [elementSpanRel_iff_exists] at h₁₂ h₂₃ ⊢
  let P := commaHomFunctor F G c d
  have hwcE := isWeaklyCofiltered_elements_commaHomFunctor_of_structuredArrow G d hwc F c
  exact (objSpanRel_elements_iff P (P.elementsMk p₁.1 p₁.2) (P.elementsMk p₃.1 p₃.2)).mp
    (hwcE.objSpanRel_transitive
      ((objSpanRel_elements_iff P (P.elementsMk p₁.1 p₁.2) (P.elementsMk p₂.1 p₂.2)).mpr h₁₂)
      ((objSpanRel_elements_iff P (P.elementsMk p₂.1 p₂.2) (P.elementsMk p₃.1 p₃.2)).mpr h₂₃))


/-- Quotient presentation of `colimit (commaProjHomFunctor F G c d)` under weak cofilteredness
of `StructuredArrow d G`. -/
noncomputable def colimitCommaProjHomIsoQuotOfIsWeaklyCofiltered
    {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (hwc : IsWeaklyCofiltered (StructuredArrow d G)) :
    colimit (commaProjHomFunctor F G c d) ≅ Quot (ElementSpanRel (commaProjHomFunctor F G c d)) :=
  colimitIsoQuotOfTransitive (commaProjHomFunctor F G c d)
    (isSpanTransitive_commaProjHomFunctor_of_isWeaklyCofiltered G d hwc F c)

/-- Under `(WPC)` on `G`, `ElementSpanRel (commaProjHomFunctor F G c d)` is transitive for any
`F : B ⥤ C` and `c : C`. -/
theorem isSpanTransitive_commaProjHomFunctor_of_wpc
    {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (hWPC : HasWeakPullbackCondition G) :
    IsSpanTransitive (commaProjHomFunctor F G c d) :=
  isSpanTransitive_commaProjHomFunctor_of_isWeaklyCofiltered G d
    (isWeaklyCofiltered_structuredArrow_of_wpc G hWPC d) F c

/-- Quotient presentation of `colimit (commaProjHomFunctor F G c d)` under `(WPC)` on `G`. -/
noncomputable def colimitCommaProjHomIsoQuotOfWPC
    {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    (hWPC : HasWeakPullbackCondition G) :
    colimit (commaProjHomFunctor F G c d) ≅ Quot (ElementSpanRel (commaProjHomFunctor F G c d)) :=
  colimitIsoQuotOfTransitive (commaProjHomFunctor F G c d)
    (isSpanTransitive_commaProjHomFunctor_of_wpc F G c d hWPC)

/-- **Lemma 3.5 (`\label{Lemma5}`, weak pullback preservation)**: If `B` has pullbacks and `G`
preserves weak pullbacks, then `ElementSpanRel (commaProjHomFunctor F G c d)` is transitive. -/
theorem isSpanTransitive_commaProjHomFunctor_of_preservesWeakPullbacks
    {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    [HasPullbacks B] [G.PreservesWeakPullbacks] :
    IsSpanTransitive (commaProjHomFunctor F G c d) :=
  isSpanTransitive_commaProjHomFunctor_of_wpc F G c d
    (hasWeakPullbackCondition_of_preservesWeakPullbacks G)

/-- **Lemma 3.5 (`\label{Lemma5}`, pullback preservation)**: If `B` has pullbacks and `G`
preserves them, then `ElementSpanRel (commaProjHomFunctor F G c d)` is transitive. -/
theorem isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks
    {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    [HasPullbacks B] [PreservesLimitsOfShape WalkingCospan G] :
    IsSpanTransitive (commaProjHomFunctor F G c d) :=
  isSpanTransitive_commaProjHomFunctor_of_preservesWeakPullbacks F G c d

/-- **Lemma 3.5**: Quotient presentation of
`colimit (commaProjHomFunctor F G c d)` when `B` has pullbacks and `G` preserves them. -/
noncomputable def colimitCommaProjHomIsoQuot
    {B : Type w} [Category.{v₁} B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    [HasPullbacks B] [PreservesLimitsOfShape WalkingCospan G] :
    colimit (commaProjHomFunctor F G c d) ≅ Quot (ElementSpanRel (commaProjHomFunctor F G c d)) :=
  colimitIsoQuotOfTransitive (commaProjHomFunctor F G c d)
    (isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks F G c d)

/-- **Lemma 3.5 (`\label{Lemma5}`, triple-quotient form, `Volger_March_2026.tex:574, 578`)**:
Quotient presentation `colimit (commaProjHomFunctor F G c d) ≅ Quot (SpanTripleRel F G c d)`
when `B` has pullbacks preserved by `G`. -/
noncomputable def lemma5_colimitIsoSigmaQuot
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D) (c : C) (d : D)
    [HasPullbacks B] [PreservesLimitsOfShape WalkingCospan G] :
    colimit (commaProjHomFunctor F G c d) ≅ Quot (SpanTripleRel F G c d) :=
  lemma5WPCnew_colimitIsoSigmaQuot F G c d (hasWeakPullbackCondition_of_preservesPullbacks G)

end Lemma5AndWPC

section HSLemma4

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {I : Type w}
variable {B : Type u₁} [Category.{v₁} B]
variable {C : Type u₂} [Category.{v₂} C]

/-- Product-projection functor `(∀ i, F/c_i) ⥤ B` sending `p` to `∏ᶜ fun i ↦ (p i).left`. -/
@[implicit_reducible, expose]
noncomputable def hsPiProjFunctor [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C) :
    (∀ i : I, CostructuredArrow F (c i)) ⥤ B where
  obj p := ∏ᶜ fun i ↦ (p i).left
  map f := Limits.Pi.map fun i ↦ (f i).left
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

@[simp]
theorem hsPiProjFunctor_obj [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    (p : ∀ i : I, CostructuredArrow F (c i)) :
    (hsPiProjFunctor F c).obj p = ∏ᶜ fun i ↦ (p i).left :=
  rfl

@[simp]
theorem hsPiProjFunctor_map [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    {p q : ∀ i : I, CostructuredArrow F (c i)} (f : p ⟶ q) :
    (hsPiProjFunctor F c).map f = Limits.Pi.map fun i ↦ (f i).left :=
  rfl

/-- Howlett--Schumacher functor `W : (∀ i, F/c_i) ⥤ F/(∏ᶜ c)` sending `p` to
`(∏ (p i).left, Pi.lift fun i ↦ F.map (Pi.π _ i) ≫ (p i).hom)`, with no product preservation
assumed on `F`. -/
@[implicit_reducible, expose]
noncomputable def hsPiFunctor [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] :
    (∀ i : I, CostructuredArrow F (c i)) ⥤ CostructuredArrow F (∏ᶜ c) where
  obj p := CostructuredArrow.mk (Y := ∏ᶜ fun i ↦ (p i).left)
    (Limits.Pi.lift fun i ↦ F.map (Limits.Pi.π (fun j ↦ (p j).left) i) ≫ (p i).hom)
  map {p q} f := CostructuredArrow.homMk (Limits.Pi.map fun i ↦ (f i).left) (by
    dsimp
    ext i
    simp only [Category.assoc, Limits.Pi.lift_comp_π, ← F.map_comp_assoc, Limits.Pi.map_π,
      F.map_comp_assoc, CostructuredArrow.w])
  map_id p := by apply CostructuredArrow.hom_ext; dsimp; apply Limits.Pi.hom_ext; intro; simp
  map_comp f g := by apply CostructuredArrow.hom_ext; dsimp; apply Limits.Pi.hom_ext; intro; simp

@[simp]
theorem hsPiFunctor_obj_left [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] (p : ∀ i : I, CostructuredArrow F (c i)) :
    ((hsPiFunctor F c).obj p).left = ∏ᶜ fun i ↦ (p i).left :=
  rfl

@[simp]
theorem hsPiFunctor_obj_hom [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] (p : ∀ i : I, CostructuredArrow F (c i)) :
    ((hsPiFunctor F c).obj p).hom =
      Limits.Pi.lift fun i ↦ F.map (Limits.Pi.π (fun j ↦ (p j).left) i) ≫ (p i).hom :=
  rfl

@[simp]
theorem hsPiFunctor_map_left [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] {p q : ∀ i : I, CostructuredArrow F (c i)} (f : p ⟶ q) :
    ((hsPiFunctor F c).map f).left = Limits.Pi.map fun i ↦ (f i).left :=
  rfl

/-- Left adjoint `L : F/(∏ᶜ c) ⥤ (∀ i, F/c_i)` to `hsPiFunctor F c` sending `(b, z)` to
`fun i ↦ CostructuredArrow.mk (z ≫ Pi.π c i)`. -/
@[implicit_reducible, expose]
noncomputable def hsPiLeftFunctor (F : B ⥤ C) (c : I → C) [HasProduct c] :
    CostructuredArrow F (∏ᶜ c) ⥤ ∀ i : I, CostructuredArrow F (c i) where
  obj bz i := CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i)
  map f i :=
    CostructuredArrow.homMk f.left (by dsimp; rw [← Category.assoc, CostructuredArrow.w f])
  map_id _ := by ext i; simp
  map_comp _ _ := by ext i; simp

@[simp]
theorem hsPiLeftFunctor_obj (F : B ⥤ C) (c : I → C) [HasProduct c]
    (bz : CostructuredArrow F (∏ᶜ c)) (i : I) :
    (hsPiLeftFunctor F c).obj bz i = CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i) :=
  rfl

@[simp]
theorem hsPiLeftFunctor_map_left (F : B ⥤ C) (c : I → C) [HasProduct c]
    {bz₁ bz₂ : CostructuredArrow F (∏ᶜ c)} (f : bz₁ ⟶ bz₂) (i : I) :
    ((hsPiLeftFunctor F c).map f i).left = f.left :=
  rfl

/-- Natural isomorphism `hsPiFunctor F c ⋙ CostructuredArrow.proj F (∏ᶜ c) ≅ hsPiProjFunctor F c`
for the triangle in `\label{HSLemma4}`. -/
noncomputable def hsPiFunctorCompProjIso [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C)
    (c : I → C) [HasProduct c] :
    hsPiFunctor F c ⋙ CostructuredArrow.proj F (∏ᶜ c) ≅ hsPiProjFunctor F c :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)

/-- Adjunction `hsPiLeftFunctor F c ⊣ hsPiFunctor F c`. -/
noncomputable def hsPiAdjunction [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] :
    hsPiLeftFunctor F c ⊣ hsPiFunctor F c where
  unit :=
    { app := fun bz ↦ CostructuredArrow.homMk (Limits.Pi.lift fun _ ↦ 𝟙 bz.left) (by
        dsimp
        ext i
        simp only [Category.assoc, Limits.Pi.lift_comp_π, ← F.map_comp_assoc, F.map_id,
          Category.id_comp])
      naturality := fun _ _ f ↦ by
        apply CostructuredArrow.hom_ext; dsimp; apply Limits.Pi.hom_ext; intro; simp }
  counit :=
    { app := fun p i ↦ CostructuredArrow.homMk (Limits.Pi.π (fun j ↦ (p j).left) i) (by simp)
      naturality := fun _ _ f ↦ by ext i; simp }
  left_triangle_components _ := by ext i; simp
  right_triangle_components _ := by
    apply CostructuredArrow.hom_ext; dsimp; apply Limits.Pi.hom_ext; intro; simp

@[simp]
theorem hsPiAdjunction_unit_app_left [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] (bz : CostructuredArrow F (∏ᶜ c)) :
    ((hsPiAdjunction F c).unit.app bz).left = Limits.Pi.lift fun _ ↦ 𝟙 bz.left := by
  dsimp [hsPiAdjunction]

/-- **`\label{HSLemma4}` (finality)**: As a right adjoint, `hsPiFunctor F c` is final. -/
theorem hsPiFunctor_final [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] :
    (hsPiFunctor F c).Final :=
  Functor.final_of_adjunction (hsPiAdjunction F c)

/-- **`\label{HSLemma4}` (colimit invariance)**: For any `X : B ⥤ E`,
`colimit (CostructuredArrow.proj F (∏ᶜ c) ⋙ X) ≅ colimit (hsPiProjFunctor F c ⋙ X)`. -/
noncomputable def hsColimitIso [HasLimitsOfShape (Discrete I) B] (F : B ⥤ C) (c : I → C)
    [HasProduct c] {E : Type u₃} [Category.{v₃} E] (X : B ⥤ E)
    [HasColimit (CostructuredArrow.proj F (∏ᶜ c) ⋙ X)]
    [HasColimit (hsPiProjFunctor F c ⋙ X)] :
    colimit (CostructuredArrow.proj F (∏ᶜ c) ⋙ X) ≅ colimit (hsPiProjFunctor F c ⋙ X) :=
  have _ : (hsPiFunctor F c).Final := hsPiFunctor_final F c
  (Functor.Final.colimitIso (hsPiFunctor F c) (CostructuredArrow.proj F (∏ᶜ c) ⋙ X)).symm ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerRight (hsPiFunctorCompProjIso F c) X)

end HSLemma4

section VolgerTheoremPlus

universe w v₁ u₂ u₃

private lemma compCoyoneda_product_apply {B : Type w} [SmallCategory B]
    {D : Type u₃} [Category.{w} D] (G : B ⥤ D) (d : D) {I : Type w}
    (f : I → B) [HasProduct f] (x : d ⟶ G.obj (∏ᶜ f)) (i : I) :
    (Types.productIso (fun j ↦ d ⟶ G.obj (f j))).hom
        (Limits.piComparison (G ⋙ coyoneda.obj (op d)) f x) i =
      x ≫ G.map (Limits.Pi.π f i) := by
  have h₁ := congr_hom (Types.productIso_hom_comp_eval (fun j ↦ d ⟶ G.obj (f j)) i)
    (Limits.piComparison (G ⋙ coyoneda.obj (op d)) f x)
  have h₂ := congr_hom (Limits.piComparison_comp_π (G ⋙ coyoneda.obj (op d)) f i) x
  exact h₁.trans h₂

private noncomputable def hsPiProjCompHomIsoFunctorPi
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    {I : Type w} [HasProductsOfShape I B] [PreservesLimitsOfShape (Discrete I) G]
    (c : I → C) (d : D) :
    hsPiProjFunctor F c ⋙ (G ⋙ coyoneda.obj (op d)) ≅
      functorPi (fun i ↦ commaProjHomFunctor F G (c i) d) :=
  NatIso.ofComponents
    (fun p ↦
      PreservesProduct.iso (G ⋙ coyoneda.obj (op d)) (fun i ↦ (p i).left) ≪≫
        Types.productIso (fun i ↦ (G ⋙ coyoneda.obj (op d)).obj (p i).left))
    (fun {p q} f ↦ by
      apply ConcreteCategory.hom_ext
      intro (x : d ⟶ G.obj (∏ᶜ fun j ↦ (p j).left))
      funext i
      simp only [Iso.trans_hom, PreservesProduct.iso_hom, ConcreteCategory.comp_apply,
        Functor.comp_obj, Functor.comp_map, hsPiProjFunctor_obj, hsPiProjFunctor_map,
        functorPi_map_apply, commaProjHomFunctor_map_apply]
      rw [compCoyoneda_product_apply, compCoyoneda_product_apply]
      dsimp
      rw [Category.assoc, ← G.map_comp, Limits.Pi.map_π, G.map_comp, ← Category.assoc])

private lemma colimitPiComparison_bijective {I : Type w} [Small.{w} I]
    {B : I → Type w} [∀ i, Category.{v₁} (B i)] [∀ i, Small.{w} (B i)]
    (P : ∀ i, B i ⥤ Type w) (ht : ∀ i, IsSpanTransitive (P i)) :
    Function.Bijective (colimitPiComparison P) := by
  classical
  refine ⟨fun z₁ z₂ h ↦ ?_, fun fam ↦ ?_⟩
  · obtain ⟨b₁, x₁, rfl⟩ := Limits.Types.jointly_surjective' z₁
    obtain ⟨b₂, x₂, rfl⟩ := Limits.Types.jointly_surjective' z₂
    apply (colimitEquivQuotOfTransitive (functorPi P)
      (transitive_elementSpanRel_functorPi P ht)).injective
    simp only [colimitEquivQuotOfTransitive_apply]
    apply Quot.sound
    rw [elementSpanRel_functorPi_iff]
    intro i
    refine (elementSpanRel_equivalence (ht i)).eqvGen_iff.mp (Quot.eq.mp ?_)
    have hi := congrFun h i
    simp only [colimitPiComparison_ι] at hi
    simpa only [colimitEquivQuotOfTransitive_apply] using
      congrArg (colimitEquivQuotOfTransitive (P i) (ht i)) hi
  · choose b x hx using fun i ↦ Limits.Types.jointly_surjective' (fam i)
    exact ⟨colimit.ι (functorPi P) b x, funext fun i ↦ by rw [colimitPiComparison_ι, hx i]⟩

/-- **`\label{VolgerTheorem+}`**: If `G : B ⥤ D` satisfies `(WPC)` and preserves `I`-products
existing in `B`, then `F.lan.obj (G ⋙ coyoneda.obj (op d))` preserves the product of any
`I`-indexed family `c : I → C` admitting a product in `C`. -/
theorem volgerPlus_preservesLimit
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    (hWPC : HasWeakPullbackCondition G)
    (I : Type w) [HasProductsOfShape I B] [PreservesLimitsOfShape (Discrete I) G]
    (d : D) (c : I → C) [HasProduct c] :
    PreservesLimit (Discrete.functor c) (F.lan.obj (G ⋙ coyoneda.obj (op d))) := by
  let X_d : B ⥤ Type w := G ⋙ coyoneda.obj (op d)
  let L : C ⥤ Type w := F.leftKanExtension X_d
  have ht : ∀ i : I, IsSpanTransitive (commaProjHomFunctor F G (c i) d) :=
    fun i ↦ isSpanTransitive_commaProjHomFunctor_of_wpc F G (c i) d hWPC
  let iso_c (i : I) : L.obj (c i) ≅ colimit (commaProjHomFunctor F G (c i) d) :=
    F.leftKanExtensionObjIsoColimit X_d (c i)
  let e₁ : L.obj (∏ᶜ c) ≅ colimit (CostructuredArrow.proj F (∏ᶜ c) ⋙ X_d) :=
    F.leftKanExtensionObjIsoColimit X_d (∏ᶜ c)
  let e₂ := hsColimitIso F c X_d
  let e₃ := HasColimit.isoOfNatIso (hsPiProjCompHomIsoFunctorPi F G c d)
  let e₄ : colimit (functorPi (fun i ↦ commaProjHomFunctor F G (c i) d)) ≅
      ∏ᶜ fun i ↦ colimit (commaProjHomFunctor F G (c i) d) :=
    (Equiv.ofBijective (colimitPiComparison (fun i ↦ commaProjHomFunctor F G (c i) d))
      (colimitPiComparison_bijective _ ht)).toIso ≪≫
      (Types.productIso (fun i ↦ colimit (commaProjHomFunctor F G (c i) d))).symm
  let e₅ : (∏ᶜ fun i ↦ colimit (commaProjHomFunctor F G (c i) d)) ≅
      ∏ᶜ fun i ↦ L.obj (c i) :=
    Limits.Pi.mapIso fun i ↦ (iso_c i).symm
  let e : L.obj (∏ᶜ c) ≅ ∏ᶜ fun i ↦ L.obj (c i) := e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅
  have hcomp : Limits.piComparison L c = e.hom := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Limits.piComparison_comp_π]
    change L.map (Limits.Pi.π c i) =
      (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ e₄.hom ≫ e₅.hom) ≫ Limits.Pi.π (fun j ↦ L.obj (c j)) i
    rw [Category.assoc, ← Iso.inv_comp_eq]
    apply colimit.hom_ext
    intro bz
    apply ConcreteCategory.hom_ext
    intro x
    have hrhs : colimit.ι (CostructuredArrow.proj F (∏ᶜ c) ⋙ X_d) bz ≫
          e₁.inv ≫ L.map (Limits.Pi.π c i) =
        colimit.ι (commaProjHomFunctor F G (c i) d)
          (CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i)) ≫ (iso_c i).inv := by
      dsimp [e₁, iso_c]
      change (colimit.ι (CostructuredArrow.proj F (∏ᶜ c) ⋙ X_d) bz ≫
          (F.leftKanExtensionObjIsoColimit X_d (∏ᶜ c)).inv) ≫ L.map (Limits.Pi.π c i) =
        colimit.ι (CostructuredArrow.proj F (c i) ⋙ X_d)
          (CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i)) ≫
          (F.leftKanExtensionObjIsoColimit X_d (c i)).inv
      rw [F.ι_leftKanExtensionObjIsoColimit_inv X_d (∏ᶜ c) bz, Category.assoc, ← L.map_comp,
        F.ι_leftKanExtensionObjIsoColimit_inv X_d (c i)
          (CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i))]
      rfl
    have h2 : colimit.ι (CostructuredArrow.proj F (∏ᶜ c) ⋙ X_d) bz ≫ e₂.hom =
        (CostructuredArrow.proj F (∏ᶜ c) ⋙ X_d).map ((hsPiAdjunction F c).unit.app bz) ≫
          colimit.ι (hsPiProjFunctor F c ⋙ X_d) ((hsPiLeftFunctor F c).obj bz) := by
      have _ : (hsPiFunctor F c).Final := hsPiFunctor_final F c
      have hw := (colimit.w (CostructuredArrow.proj F (∏ᶜ c) ⋙ X_d)
        ((hsPiAdjunction F c).unit.app bz)).symm
      dsimp only [Functor.id_obj, Functor.comp_obj] at hw
      dsimp [e₂, hsColimitIso]
      rw [hw, Category.assoc, ← Category.assoc (colimit.ι _ _),
        Functor.Final.ι_colimitIso_inv (hsPiFunctor F c) _ _]
      simp [hsPiFunctorCompProjIso]
    have h3 :
        e₃.hom (colimit.ι (hsPiProjFunctor F c ⋙ X_d) ((hsPiLeftFunctor F c).obj bz)
          (X_d.map (Limits.Pi.lift fun _ ↦ 𝟙 bz.left) x)) =
          colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
            ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x) := by
      have hnat := congr_hom (by dsimp [e₃]; simp :
        colimit.ι (hsPiProjFunctor F c ⋙ X_d) ((hsPiLeftFunctor F c).obj bz) ≫ e₃.hom =
          (hsPiProjCompHomIsoFunctorPi F G c d).hom.app ((hsPiLeftFunctor F c).obj bz) ≫
            colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
              ((hsPiLeftFunctor F c).obj bz))
        (X_d.map (Limits.Pi.lift fun _ ↦ 𝟙 bz.left) x)
      dsimp at hnat
      rw [hnat]
      congr 1
      funext j
      dsimp [hsPiProjCompHomIsoFunctorPi]
      rw [compCoyoneda_product_apply]
      dsimp [X_d]
      rw [Category.assoc, ← G.map_comp, Limits.Pi.lift_comp_π, G.map_id, Category.comp_id]
    have h4 :
        (Limits.Pi.π (fun j ↦ colimit (commaProjHomFunctor F G (c j) d)) i)
          (e₄.hom (colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
            ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x))) =
          colimit.ι (commaProjHomFunctor F G (c i) d)
            (CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i)) x := by
      have hπ := congr_hom
        (Types.productIso_inv_comp_π (fun j ↦ colimit (commaProjHomFunctor F G (c j) d)) i)
        (colimitPiComparison (fun j ↦ commaProjHomFunctor F G (c j) d)
          (colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
            ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x)))
      simp only [ConcreteCategory.comp_apply] at hπ
      change (Limits.Pi.π (fun j ↦ colimit (commaProjHomFunctor F G (c j) d)) i)
        ((Types.productIso (fun j ↦ colimit (commaProjHomFunctor F G (c j) d))).inv
          (colimitPiComparison (fun j ↦ commaProjHomFunctor F G (c j) d)
            (colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
              ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x)))) = _
      rw [hπ]
      change colimitPiComparison (fun j ↦ commaProjHomFunctor F G (c j) d)
        (colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
          ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x)) i = _
      rw [colimitPiComparison_ι]
      rfl
    have h5_π : e₅.hom ≫ Limits.Pi.π (fun j ↦ L.obj (c j)) i =
        Limits.Pi.π (fun j ↦ colimit (commaProjHomFunctor F G (c j) d)) i ≫ (iso_c i).inv := by
      dsimp [e₅, Limits.Pi.mapIso]
      rw [Limits.limMap_π]
      rfl
    have h5 :
        (Limits.Pi.π (fun j ↦ L.obj (c j)) i)
          (e₅.hom (e₄.hom (colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
            ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x)))) =
          (iso_c i).inv
            (colimit.ι (commaProjHomFunctor F G (c i) d)
              (CostructuredArrow.mk (bz.hom ≫ Limits.Pi.π c i)) x) := by
      have happ := congr_hom h5_π
        (e₄.hom (colimit.ι (functorPi (fun j ↦ commaProjHomFunctor F G (c j) d))
          ((hsPiLeftFunctor F c).obj bz) (fun _ ↦ x)))
      simp only [ConcreteCategory.comp_apply] at happ
      rw [happ, h4]
    have hrhs' := congr_hom hrhs x
    have h2' := congr_hom h2 x
    simp only [ConcreteCategory.comp_apply, Functor.comp_map, CostructuredArrow.proj_map,
      hsPiAdjunction_unit_app_left] at hrhs' h2'
    simp only [ConcreteCategory.comp_apply]
    rw [hrhs', h2', h3, h5]
  have : IsIso (Limits.piComparison L c) := by rw [hcomp]; infer_instance
  exact PreservesProduct.of_iso_comparison L c

/-- **`\label{VolgerTheorem+}` (products-of-shape form)**:
`F.lan.obj (G ⋙ coyoneda.obj (op d))` preserves any existing `I`-indexed products in `C`. -/
theorem volgerPlus_preservesProductsOfShape
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    (hWPC : HasWeakPullbackCondition G)
    (I : Type w) [HasProductsOfShape I B]
    [PreservesLimitsOfShape (Discrete I) G] (d : D) :
    PreservesLimitsOfShape (Discrete I) (F.lan.obj (G ⋙ coyoneda.obj (op d))) where
  preservesLimit {K} :=
    { preserves := fun {c} hc ↦ by
        have _ : HasLimit K := ⟨⟨c, hc⟩⟩
        have hIso : Discrete.functor (fun i ↦ K.obj ⟨i⟩) ≅ K := Discrete.natIso fun _ ↦ Iso.refl _
        have _ : HasProduct (fun i ↦ K.obj ⟨i⟩) := hasLimit_of_iso hIso.symm
        have _ := volgerPlus_preservesLimit F G hWPC I d (fun i ↦ K.obj ⟨i⟩)
        have _ := preservesLimit_of_iso_diagram (F.lan.obj (G ⋙ coyoneda.obj (op d))) hIso
        exact PreservesLimit.preserves hc }

/-- **Theorem 4.2 (`\label{VolgerTheorem+}`, `< r`-products form,
`Volger_March_2026.tex:744–747`)**: If `G` satisfies `(WPC)` and `B` has `< r`-ary products
preserved by `G`, then `F.lan.obj (G ⋙ coyoneda.obj (op d))` preserves all `< r`-ary products
existing in `C`. -/
theorem volgerPlus_preservesCardProducts
    {B : Type w} [SmallCategory B] {C : Type u₂} [Category.{w} C]
    {D : Type u₃} [Category.{w} D] (F : B ⥤ C) (G : B ⥤ D)
    (hWPC : HasWeakPullbackCondition G) (r : Cardinal.{w})
    (hB : ∀ I : Type w, #I < r → HasProductsOfShape I B)
    (hG : ∀ I : Type w, #I < r → PreservesLimitsOfShape (Discrete I) G) (d : D) :
    ∀ I : Type w, #I < r →
      PreservesLimitsOfShape (Discrete I) (F.lan.obj (G ⋙ coyoneda.obj (op d))) :=
  fun I hI ↦
    have _ := hB I hI
    have _ := hG I hI
    volgerPlus_preservesProductsOfShape F G hWPC I d

end VolgerTheoremPlus

end Papers.arxiv_2412_20286
