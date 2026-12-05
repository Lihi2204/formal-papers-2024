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

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Pointwise Left Kan Extensions, Set Colimits, and Finality

Formalizes Section 3 (`\label{Lemma1}`, and `\label{Lemma4}`)
of Matías Menni and Walter Tholen, *Revisiting Hugo Volger's paper Über die Existenz der freien
Algebren* (`arXiv:2412.20286v2`):

- **Lemma 3.1**: Adjunction `F.lan ⊣ (whiskeringLeft B C E).obj F` and the
  pointwise colimit formula `(F.lan.obj X).obj c ≅ colimit (CostructuredArrow.proj F c ⋙ X)`.
- **Lemma 3.2**: Explicit presentation of `colimit P` for `P : B ⥤ Type u` as
  the quotient of `Σ b : B, P.obj b` by the transitive hull of the span relation in the element
  category `1/P` (`StructuredArrow PUnit P`, equivalent to `P.Elements`).
- **Lemma 3.3**: Preservation of products by `Type`-valued colimits when each
  component functor has a transitive span relation, in both binary (`colimitProdEquivOfTransitive`)
  and general `I`-indexed (`colimitPiEquivOfTransitive`) forms.
- **Lemma 3.4**: André's finality lemma showing that for a binary-product-
  preserving functor `F : B ⥤ C`, the induced functor
  `CostructuredArrow F c₁ × CostructuredArrow F c₂ ⥤ CostructuredArrow F (c₁ ⨯ c₂)` admits a weakly
  initial object in every comma category `(b, z) / W`, hence is final.

## Main declarations

- `Papers.arxiv_2412_20286.lanAdjunction`, `Papers.arxiv_2412_20286.lanObjIsoColimit`:
  adjunction and pointwise colimit formula for left Kan extensions (Lemma 3.1).
- `Papers.arxiv_2412_20286.ElementSpanRel`, `Papers.arxiv_2412_20286.IsSpanTransitive`,
  `Papers.arxiv_2412_20286.transGen_elementSpanRel_iff_eqvGen_colimitTypeRel`,
  `Papers.arxiv_2412_20286.colimitEquivSpanQuot`,
  `Papers.arxiv_2412_20286.colimitIsoSpanQuot`:
  explicit colimit formula in `Type u` via spans in the element category (Lemma 3.2).
- `Papers.arxiv_2412_20286.functorProd`, `Papers.arxiv_2412_20286.functorPi`,
  `Papers.arxiv_2412_20286.colimitProdComparison`,
  `Papers.arxiv_2412_20286.colimitProdEquivOfTransitive`,
  `Papers.arxiv_2412_20286.colimitPiComparison`,
  `Papers.arxiv_2412_20286.colimitPiEquivOfTransitive`:
  commutation of `Type`-valued colimits with binary and arbitrary products under transitivity
  of the element span relation (Lemma 3.3).
- `Papers.arxiv_2412_20286.andreProdFunctor`,
  `Papers.arxiv_2412_20286.andreProdFunctor_final`,
  `Papers.arxiv_2412_20286.andreColimitIso`:
  finality of the product comma functor and resulting colimit isomorphism (Lemma 3.4).

## Source correspondence

- `\label{Lemma1}` (`Volger_March_2026.tex`, lines 494–498):
  `lanAdjunction`, `lanObjIsoColimit`.
- `\label{Lemma2}` (`Volger_March_2026.tex`, lines 501–510):
  `ElementSpanRel`, `IsSpanTransitive`, `elementSpanRel_structuredArrow_iff`,
  `transGen_elementSpanRel_iff_eqvGen_colimitTypeRel`, `colimitEquivSpanQuot`, `colimitIsoSpanQuot`,
  `colimitEquivQuotOfTransitive`, `colimitIsoQuotOfTransitive`.
- `\label{Lemma3}` (`Volger_March_2026.tex`, lines 514–527):
  `functorProd`, `functorPi`, `colimitProdComparison`, `colimitProdEquivOfTransitive`,
  `colimitProdIsoOfTransitive`, `colimitPiComparison`, `colimitPiEquivOfTransitive`,
  `colimitPiIsoOfTransitive`.
- `\label{Lemma4}` (`Volger_March_2026.tex`, lines 531–558):
  `prodProjFunctor`, `andreProdFunctor`, `andreProdFunctorCompProjIso`, `andreProdFunctor_final`,
  `andreColimitIso`.
-/

public section

namespace Papers.arxiv_2412_20286

open CategoryTheory Category Limits Opposite ConcreteCategory Functor

section Lemma1

universe v₃ u₂ u₃ w

/-- **Lemma 3.1**: When `B` is small, `C` is locally small, and `E` is
small-cocomplete, precomposition `(whiskeringLeft B C E).obj F` admits a left adjoint `F.lan`. -/
noncomputable def lanAdjunction
    {B : Type w} [SmallCategory B]
    {C : Type u₂} [Category.{w} C]
    (E : Type u₃) [Category.{v₃} E]
    [HasColimitsOfSize.{w, w} E]
    (F : B ⥤ C) :
    F.lan ⊣ (whiskeringLeft B C E).obj F :=
  F.lanAdjunction E

/-- **Lemma 3.1**: Pointwise formula
`(F.lan.obj X).obj c ≅ colimit (V_{F,c} ⋙ X)` expressing the value of the left Kan extension
at `c : C` as the colimit over the comma category `CostructuredArrow F c`. -/
noncomputable def lanObjIsoColimit
    {B : Type w} [SmallCategory B]
    {C : Type u₂} [Category.{w} C]
    {E : Type u₃} [Category.{v₃} E]
    [HasColimitsOfSize.{w, w} E]
    (F : B ⥤ C) (X : B ⥤ E) (c : C) :
    (F.lan.obj X).obj c ≅ colimit (CostructuredArrow.proj F c ⋙ X) :=
  F.leftKanExtensionObjIsoColimit X c

end Lemma1

section Lemma2

universe v u

variable {B : Type u} [Category.{v} B]

/-- The span relation `R` on `Σ b : B, P.obj b` induced by a functor `P : B ⥤ Type u`:
`(b, x) R (b', x')` iff there exists a span `(b, x) ← (b₀, x₀) → (b', x')` in the category of
elements `P.Elements` (equivalently in `1/P = StructuredArrow PUnit P`). -/
def ElementSpanRel (P : B ⥤ Type u) (p p' : Σ b : B, P.obj b) : Prop :=
  ∃ (b₀ : B) (x₀ : P.obj b₀) (f : b₀ ⟶ p.1) (g : b₀ ⟶ p'.1),
    P.map f x₀ = p.2 ∧ P.map g x₀ = p'.2

/-- Definitional unfolding of `ElementSpanRel`. -/
theorem elementSpanRel_def (P : B ⥤ Type u) :
    ElementSpanRel P = fun p p' : Σ b : B, P.obj b ↦
      ∃ (b₀ : B) (x₀ : P.obj b₀) (f : b₀ ⟶ p.1) (g : b₀ ⟶ p'.1),
        P.map f x₀ = p.2 ∧ P.map g x₀ = p'.2 := by
  exact rfl

/-- Elementwise characterization of `ElementSpanRel`. -/
theorem elementSpanRel_iff_exists (P : B ⥤ Type u) (p p' : Σ b : B, P.obj b) :
    ElementSpanRel P p p' ↔
      ∃ (b₀ : B) (x₀ : P.obj b₀) (f : b₀ ⟶ p.1) (g : b₀ ⟶ p'.1),
        P.map f x₀ = p.2 ∧ P.map g x₀ = p'.2 := by
  exact Iff.rfl

/-- Characterization of `ElementSpanRel` in terms of spans in `P.Elements`. -/
theorem elementSpanRel_iff (P : B ⥤ Type u) (p p' : Σ b : B, P.obj b) :
    ElementSpanRel P p p' ↔
      ∃ e₀ : P.Elements,
        Nonempty (e₀ ⟶ Functor.elementsMk P p.1 p.2) ∧
          Nonempty (e₀ ⟶ Functor.elementsMk P p'.1 p'.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b₀, x₀, f, g, hf, hg⟩
    exact ⟨Functor.elementsMk P b₀ x₀, ⟨⟨f, hf⟩⟩, ⟨⟨g, hg⟩⟩⟩
  · rintro ⟨e₀, ⟨f⟩, ⟨g⟩⟩
    exact ⟨e₀.1, e₀.2, f.1, g.1, f.2, g.2⟩

/-- Characterization of `ElementSpanRel` in terms of spans in the comma category
`1/P = StructuredArrow PUnit P`. -/
theorem elementSpanRel_structuredArrow_iff (P : B ⥤ Type u) (p p' : Σ b : B, P.obj b) :
    ElementSpanRel P p p' ↔
      ∃ e₀ : StructuredArrow PUnit.{u + 1} P,
        Nonempty (e₀ ⟶ StructuredArrow.mk (Y := p.1) (↾fun _ ↦ p.2)) ∧
          Nonempty (e₀ ⟶ StructuredArrow.mk (Y := p'.1) (↾fun _ ↦ p'.2)) := by
  rw [elementSpanRel_iff]
  let E := Functor.Elements.structuredArrowEquivalence P
  refine ⟨?_, ?_⟩
  · rintro ⟨e₀, ⟨f⟩, ⟨g⟩⟩
    refine ⟨E.functor.obj e₀, ⟨E.functor.map f⟩, ⟨E.functor.map g⟩⟩
  · rintro ⟨e₀, ⟨f⟩, ⟨g⟩⟩
    refine ⟨E.inverse.obj e₀,
      ⟨E.inverse.map f ≫ (E.unitIso.inv.app (Functor.elementsMk P p.1 p.2))⟩,
      ⟨E.inverse.map g ≫ (E.unitIso.inv.app (Functor.elementsMk P p'.1 p'.2))⟩⟩

/-- Transitivity predicate for `ElementSpanRel P`. -/
def IsSpanTransitive (P : B ⥤ Type u) : Prop :=
  ∀ ⦃p₁ p₂ p₃ : Σ b : B, P.obj b⦄,
    ElementSpanRel P p₁ p₂ → ElementSpanRel P p₂ p₃ → ElementSpanRel P p₁ p₃

/-- Definitional unfolding of `IsSpanTransitive`. -/
theorem isSpanTransitive_def (P : B ⥤ Type u) :
    IsSpanTransitive P = ∀ ⦃p₁ p₂ p₃ : Σ b : B, P.obj b⦄,
      ElementSpanRel P p₁ p₂ → ElementSpanRel P p₂ p₃ → ElementSpanRel P p₁ p₃ := by
  exact rfl

/-- Applying transitivity of a `IsSpanTransitive` relation. -/
theorem IsSpanTransitive.trans {P : B ⥤ Type u} (h : IsSpanTransitive P)
    {p₁ p₂ p₃ : Σ b : B, P.obj b} (h₁ : ElementSpanRel P p₁ p₂)
    (h₂ : ElementSpanRel P p₂ p₃) : ElementSpanRel P p₁ p₃ :=
  h h₁ h₂

/-- `ElementSpanRel P` is reflexive. -/
theorem elementSpanRel_refl (P : B ⥤ Type u) (p : Σ b : B, P.obj b) :
    ElementSpanRel P p p :=
  ⟨p.1, p.2, 𝟙 p.1, 𝟙 p.1, by simp, by simp⟩

/-- `ElementSpanRel P` is symmetric. -/
theorem elementSpanRel_symm (P : B ⥤ Type u) {p p' : Σ b : B, P.obj b}
    (h : ElementSpanRel P p p') : ElementSpanRel P p' p := by
  obtain ⟨b₀, x₀, f, g, hf, hg⟩ := h
  exact ⟨b₀, x₀, g, f, hg, hf⟩

/-- `ElementSpanRel P` is an equivalence relation whenever it is transitive. -/
theorem elementSpanRel_equivalence {P : B ⥤ Type u} (h : IsSpanTransitive P) :
    Equivalence (ElementSpanRel P) where
  refl := elementSpanRel_refl P
  symm := elementSpanRel_symm P
  trans := @h

/-- Every step of `P.ColimitTypeRel` is an instance of `ElementSpanRel P`. -/
theorem elementSpanRel_of_colimitTypeRel (P : B ⥤ Type u) {p p' : Σ b : B, P.obj b}
    (h : P.ColimitTypeRel p p') : ElementSpanRel P p p' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨p.1, p.2, 𝟙 p.1, f, by simp, hf.symm⟩

/-- Every pair related by `ElementSpanRel P` is related by `Relation.EqvGen P.ColimitTypeRel`. -/
theorem eqvGen_colimitTypeRel_of_elementSpanRel (P : B ⥤ Type u) {p p' : Σ b : B, P.obj b}
    (h : ElementSpanRel P p p') : Relation.EqvGen P.ColimitTypeRel p p' := by
  obtain ⟨b₀, x₀, f, g, hf, hg⟩ := h
  have h₁ : P.ColimitTypeRel ⟨b₀, x₀⟩ p := ⟨f, hf.symm⟩
  have h₂ : P.ColimitTypeRel ⟨b₀, x₀⟩ p' := ⟨g, hg.symm⟩
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₁))
    (Relation.EqvGen.rel _ _ h₂)

private lemma transGen_elementSpanRel_symm (P : B ⥤ Type u) {p p' : Σ b : B, P.obj b}
    (h : Relation.TransGen (ElementSpanRel P) p p') :
    Relation.TransGen (ElementSpanRel P) p' p := by
  induction h with
  | single h₁ => exact Relation.TransGen.single (elementSpanRel_symm P h₁)
  | tail _ h₂ ih =>
    exact Relation.TransGen.trans (Relation.TransGen.single (elementSpanRel_symm P h₂)) ih

/-- The transitive hull of `ElementSpanRel P` coincides with `Relation.EqvGen P.ColimitTypeRel`. -/
theorem transGen_elementSpanRel_iff_eqvGen_colimitTypeRel (P : B ⥤ Type u)
    (p p' : Σ b : B, P.obj b) :
    Relation.TransGen (ElementSpanRel P) p p' ↔ Relation.EqvGen P.ColimitTypeRel p p' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single h₁ => exact eqvGen_colimitTypeRel_of_elementSpanRel P h₁
    | tail _ h₂ ih =>
      exact Relation.EqvGen.trans _ _ _ ih (eqvGen_colimitTypeRel_of_elementSpanRel P h₂)
  · induction h with
    | rel _ _ h₁ => exact Relation.TransGen.single (elementSpanRel_of_colimitTypeRel P h₁)
    | refl x => exact Relation.TransGen.single (elementSpanRel_refl P x)
    | symm _ _ _ ih => exact transGen_elementSpanRel_symm P ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.TransGen.trans ih₁ ih₂

/-- **Lemma 3.2**: Explicit bijection between `colimit P` (for `P : B ⥤ Type u`
with `Small.{u} B`) and the quotient `(Σ b : B, P.obj b) / ~` by the transitive hull of
`ElementSpanRel P`. -/
noncomputable def colimitEquivSpanQuot [Small.{u} B] (P : B ⥤ Type u) :
    (colimit P : Type u) ≃ Quot (Relation.TransGen (ElementSpanRel P)) :=
  (Limits.Types.colimitEquivColimitType P).trans
    { toFun := Quot.lift
        (fun p ↦ Quot.mk (Relation.TransGen (ElementSpanRel P)) p)
        (fun _ _ h ↦ Quot.sound (Relation.TransGen.single
          (elementSpanRel_of_colimitTypeRel P h)))
      invFun := Quot.lift
        (fun p ↦ Quot.mk P.ColimitTypeRel p)
        (fun _ _ h ↦ Quot.eq.mpr
          ((transGen_elementSpanRel_iff_eqvGen_colimitTypeRel P _ _).mp h))
      left_inv := by
        rintro ⟨p⟩
        rfl
      right_inv := by
        rintro ⟨p⟩
        rfl }

/-- Evaluation of `colimitEquivSpanQuot P` on a colimit injection `colimit.ι P b x`. -/
@[simp]
theorem colimitEquivSpanQuot_apply [Small.{u} B] (P : B ⥤ Type u) (b : B) (x : P.obj b) :
    colimitEquivSpanQuot P (colimit.ι P b x) =
      Quot.mk (Relation.TransGen (ElementSpanRel P)) ⟨b, x⟩ := by
  simp only [colimitEquivSpanQuot, Equiv.trans_apply, Limits.Types.colimitEquivColimitType_apply]
  rfl

/-- Evaluation of `(colimitEquivSpanQuot P).symm` on a quotient class. -/
@[simp]
theorem colimitEquivSpanQuot_symm_apply [Small.{u} B] (P : B ⥤ Type u) (p : Σ b : B, P.obj b) :
    (colimitEquivSpanQuot P).symm (Quot.mk _ p) = colimit.ι P p.1 p.2 := by
  apply (colimitEquivSpanQuot P).injective
  simp only [Equiv.apply_symm_apply, colimitEquivSpanQuot_apply]

/-- Categorical isomorphism in `Type u` corresponding to `colimitEquivSpanQuot`. -/
noncomputable def colimitIsoSpanQuot [Small.{u} B] (P : B ⥤ Type u) :
    colimit P ≅ Quot (Relation.TransGen (ElementSpanRel P)) where
  hom := ↾(colimitEquivSpanQuot P).toFun
  inv := ↾(colimitEquivSpanQuot P).invFun
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (colimitEquivSpanQuot P).left_inv z
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (colimitEquivSpanQuot P).right_inv q

/-- Equivalence between `Quot (ElementSpanRel P)` and `Quot (Relation.TransGen (ElementSpanRel P))`
when `ElementSpanRel P` is transitive. -/
theorem transGen_elementSpanRel_iff_of_transitive (P : B ⥤ Type u)
    (htrans : IsSpanTransitive P) (p p' : Σ b : B, P.obj b) :
    Relation.TransGen (ElementSpanRel P) p p' ↔ ElementSpanRel P p p' := by
  refine ⟨fun h ↦ ?_, fun h ↦ Relation.TransGen.single h⟩
  induction h with
  | single h₁ => exact h₁
  | tail _ h₂ ih => exact htrans ih h₂

/-- When `ElementSpanRel P` is already transitive, `colimit P` is canonically in bijection with
`Quot (ElementSpanRel P)`. -/
noncomputable def colimitEquivQuotOfTransitive [Small.{u} B] (P : B ⥤ Type u)
    (htrans : IsSpanTransitive P) :
    (colimit P : Type u) ≃ Quot (ElementSpanRel P) :=
  (colimitEquivSpanQuot P).trans
    { toFun := Quot.lift
        (fun p ↦ Quot.mk (ElementSpanRel P) p)
        (fun _ _ h ↦ Quot.sound ((transGen_elementSpanRel_iff_of_transitive P htrans _ _).mp h))
      invFun := Quot.lift
        (fun p ↦ Quot.mk (Relation.TransGen (ElementSpanRel P)) p)
        (fun _ _ h ↦ Quot.sound (Relation.TransGen.single h))
      left_inv := by
        rintro ⟨p⟩
        rfl
      right_inv := by
        rintro ⟨p⟩
        rfl }

@[simp]
theorem colimitEquivQuotOfTransitive_apply [Small.{u} B] (P : B ⥤ Type u)
    (htrans : IsSpanTransitive P) (b : B) (x : P.obj b) :
    colimitEquivQuotOfTransitive P htrans (colimit.ι P b x) =
      Quot.mk (ElementSpanRel P) ⟨b, x⟩ := by
  simp only [colimitEquivQuotOfTransitive, Equiv.trans_apply, colimitEquivSpanQuot_apply]
  rfl

@[simp]
theorem colimitEquivQuotOfTransitive_symm_apply [Small.{u} B] (P : B ⥤ Type u)
    (htrans : IsSpanTransitive P) (p : Σ b : B, P.obj b) :
    (colimitEquivQuotOfTransitive P htrans).symm (Quot.mk _ p) = colimit.ι P p.1 p.2 := by
  apply (colimitEquivQuotOfTransitive P htrans).injective
  simp only [Equiv.apply_symm_apply, colimitEquivQuotOfTransitive_apply]

/-- Categorical isomorphism in `Type u` between `colimit P` and `Quot (ElementSpanRel P)` when
`ElementSpanRel P` is transitive. -/
noncomputable def colimitIsoQuotOfTransitive [Small.{u} B] (P : B ⥤ Type u)
    (htrans : IsSpanTransitive P) :
    colimit P ≅ Quot (ElementSpanRel P) where
  hom := ↾(colimitEquivQuotOfTransitive P htrans).toFun
  inv := ↾(colimitEquivQuotOfTransitive P htrans).invFun
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (colimitEquivQuotOfTransitive P htrans).left_inv z
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (colimitEquivQuotOfTransitive P htrans).right_inv q

end Lemma2

section Lemma3

universe v u

/-- Product functor `P₁ ⊗ P₂ : B₁ × B₂ ⥤ Type u` mapping `(b₁, b₂) ↦ P₁.obj b₁ × P₂.obj b₂`. -/
@[implicit_reducible, expose]
def functorProd {B₁ : Type u} [Category.{v} B₁] {B₂ : Type u} [Category.{v} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u) : B₁ × B₂ ⥤ Type u where
  obj p := P₁.obj p.1 × P₂.obj p.2
  map f := ↾fun x ↦ (P₁.map f.1 x.1, P₂.map f.2 x.2)
  map_id p := by
    apply ConcreteCategory.hom_ext
    intro x
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    simp

@[simp]
theorem functorProd_obj {B₁ : Type u} [Category.{v} B₁] {B₂ : Type u} [Category.{v} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u) (p : B₁ × B₂) :
    (functorProd P₁ P₂).obj p = (P₁.obj p.1 × P₂.obj p.2) := by
  exact rfl

@[simp]
theorem functorProd_map_apply {B₁ : Type u} [Category.{v} B₁] {B₂ : Type u} [Category.{v} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u) {p q : B₁ × B₂} (f : p ⟶ q)
    (x : (functorProd P₁ P₂).obj p) :
    (functorProd P₁ P₂).map f x = (P₁.map f.1 x.1, P₂.map f.2 x.2) := by
  exact rfl

/-- Componentwise characterization of `ElementSpanRel (functorProd P₁ P₂)`. -/
theorem elementSpanRel_functorProd_iff {B₁ : Type u} [Category.{v} B₁]
    {B₂ : Type u} [Category.{v} B₂] (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u)
    (p p' : Σ b : B₁ × B₂, (functorProd P₁ P₂).obj b) :
    ElementSpanRel (functorProd P₁ P₂) p p' ↔
      ElementSpanRel P₁ ⟨p.1.1, p.2.1⟩ ⟨p'.1.1, p'.2.1⟩ ∧
        ElementSpanRel P₂ ⟨p.1.2, p.2.2⟩ ⟨p'.1.2, p'.2.2⟩ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨b₀₁, b₀₂⟩, ⟨x₀₁, x₀₂⟩, ⟨f₁, f₂⟩, ⟨g₁, g₂⟩, hf, hg⟩
    exact ⟨⟨b₀₁, x₀₁, f₁, g₁, congrArg Prod.fst hf, congrArg Prod.fst hg⟩,
      ⟨b₀₂, x₀₂, f₂, g₂, congrArg Prod.snd hf, congrArg Prod.snd hg⟩⟩
  · rintro ⟨⟨b₀₁, x₀₁, f₁, g₁, hf₁, hg₁⟩, ⟨b₀₂, x₀₂, f₂, g₂, hf₂, hg₂⟩⟩
    exact ⟨(b₀₁, b₀₂), (x₀₁, x₀₂), (f₁, f₂), (g₁, g₂),
      Prod.ext hf₁ hf₂, Prod.ext hg₁ hg₂⟩

/-- If `ElementSpanRel P₁` and `ElementSpanRel P₂` are transitive, so is
`ElementSpanRel (functorProd P₁ P₂)`. -/
theorem transitive_elementSpanRel_functorProd {B₁ : Type u} [Category.{v} B₁]
    {B₂ : Type u} [Category.{v} B₂] (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u)
    (ht₁ : IsSpanTransitive P₁) (ht₂ : IsSpanTransitive P₂) :
    IsSpanTransitive (functorProd P₁ P₂) := by
  intro p p' p'' h₁ h₂
  rw [elementSpanRel_functorProd_iff] at h₁ h₂ ⊢
  exact ⟨ht₁ h₁.1 h₂.1, ht₂ h₁.2 h₂.2⟩

/-- Canonical comparison map `colimit (P₁ ⊗ P₂) → colimit P₁ × colimit P₂`. -/
noncomputable def colimitProdComparison {B₁ : Type u} [Category.{v} B₁] [Small.{u} B₁]
    {B₂ : Type u} [Category.{v} B₂] [Small.{u} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u) :
    (colimit (functorProd P₁ P₂) : Type u) → (colimit P₁) × (colimit P₂) :=
  fun z ↦
    (colimit.desc (functorProd P₁ P₂)
        { pt := colimit P₁
          ι :=
            { app := fun b ↦ ↾fun x ↦ colimit.ι P₁ b.1 x.1
              naturality := fun b b' f ↦ by
                apply ConcreteCategory.hom_ext
                intro x
                exact colimit.w_apply P₁ f.1 x.1 } } z,
     colimit.desc (functorProd P₁ P₂)
        { pt := colimit P₂
          ι :=
            { app := fun b ↦ ↾fun x ↦ colimit.ι P₂ b.2 x.2
              naturality := fun b b' f ↦ by
                apply ConcreteCategory.hom_ext
                intro x
                exact colimit.w_apply P₂ f.2 x.2 } } z)

@[simp]
theorem colimitProdComparison_ι {B₁ : Type u} [Category.{v} B₁] [Small.{u} B₁]
    {B₂ : Type u} [Category.{v} B₂] [Small.{u} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u) (b : B₁ × B₂) (x : (functorProd P₁ P₂).obj b) :
    colimitProdComparison P₁ P₂ (colimit.ι (functorProd P₁ P₂) b x) =
      (colimit.ι P₁ b.1 x.1, colimit.ι P₂ b.2 x.2) :=
  Prod.ext (colimit.ι_desc_apply _ _ _) (colimit.ι_desc_apply _ _ _)

/-- **Lemma 3.3 (`\label{Lemma3}`, binary case)**: When the span relations of `P₁` and `P₂` are
transitive, the canonical comparison map `colimit (P₁ ⊗ P₂) → colimit P₁ × colimit P₂` is a
bijection. -/
noncomputable def colimitProdEquivOfTransitive {B₁ : Type u} [Category.{v} B₁] [Small.{u} B₁]
    {B₂ : Type u} [Category.{v} B₂] [Small.{u} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u)
    (ht₁ : IsSpanTransitive P₁) (ht₂ : IsSpanTransitive P₂) :
    (colimit (functorProd P₁ P₂) : Type u) ≃ (colimit P₁) × (colimit P₂) where
  toFun := colimitProdComparison P₁ P₂
  invFun pair :=
    Quot.liftOn₂ (colimitEquivQuotOfTransitive P₁ ht₁ pair.1)
      (colimitEquivQuotOfTransitive P₂ ht₂ pair.2)
      (fun p₁ p₂ ↦ colimit.ι (functorProd P₁ P₂) (p₁.1, p₂.1) (p₁.2, p₂.2))
      (fun p₁ p₁' p₂ h₁ ↦ by
        apply (colimitEquivQuotOfTransitive (functorProd P₁ P₂)
          (transitive_elementSpanRel_functorProd P₁ P₂ ht₁ ht₂)).injective
        simp only [colimitEquivQuotOfTransitive_apply]
        apply Quot.sound
        exact (elementSpanRel_functorProd_iff P₁ P₂ _ _).mpr ⟨elementSpanRel_refl P₁ p₁, h₁⟩)
      (fun p₁ p₂ p₂' h₂ ↦ by
        apply (colimitEquivQuotOfTransitive (functorProd P₁ P₂)
          (transitive_elementSpanRel_functorProd P₁ P₂ ht₁ ht₂)).injective
        simp only [colimitEquivQuotOfTransitive_apply]
        apply Quot.sound
        exact (elementSpanRel_functorProd_iff P₁ P₂ _ _).mpr ⟨h₂, elementSpanRel_refl P₂ p₂'⟩)
  left_inv z := by
    obtain ⟨⟨b₁, b₂⟩, x, rfl⟩ := Limits.Types.jointly_surjective' z
    simp
  right_inv := by
    rintro ⟨z₁, z₂⟩
    obtain ⟨b₁, x₁, rfl⟩ := Limits.Types.jointly_surjective' z₁
    obtain ⟨b₂, x₂, rfl⟩ := Limits.Types.jointly_surjective' z₂
    simp

/-- Categorical isomorphism in `Type u` for Lemma 3.3 (binary case). -/
noncomputable def colimitProdIsoOfTransitive {B₁ : Type u} [Category.{v} B₁] [Small.{u} B₁]
    {B₂ : Type u} [Category.{v} B₂] [Small.{u} B₂]
    (P₁ : B₁ ⥤ Type u) (P₂ : B₂ ⥤ Type u)
    (ht₁ : IsSpanTransitive P₁) (ht₂ : IsSpanTransitive P₂) :
    colimit (functorProd P₁ P₂) ≅ colimit P₁ ⨯ colimit P₂ :=
  { hom := ↾(colimitProdEquivOfTransitive P₁ P₂ ht₁ ht₂).toFun
    inv := ↾(colimitProdEquivOfTransitive P₁ P₂ ht₁ ht₂).invFun
    hom_inv_id := by
      apply ConcreteCategory.hom_ext
      intro z
      exact (colimitProdEquivOfTransitive P₁ P₂ ht₁ ht₂).left_inv z
    inv_hom_id := by
      apply ConcreteCategory.hom_ext
      intro p
      exact (colimitProdEquivOfTransitive P₁ P₂ ht₁ ht₂).right_inv p } ≪≫
    (Limits.Types.binaryProductIso (colimit P₁) (colimit P₂)).symm

/-- `I`-indexed product functor `⨂_{i ∈ I} Pᵢ : (∀ i, Bᵢ) ⥤ Type u` mapping
`b ↦ ∀ i, (P i).obj (b i)` (endnote to Lemma 3.3). -/
@[implicit_reducible, expose] def functorPi {I : Type u} {B : I → Type u} [∀ i, Category.{v} (B i)]
    (P : ∀ i, B i ⥤ Type u) : (∀ i, B i) ⥤ Type u where
  obj b := ∀ i, (P i).obj (b i)
  map f := ↾fun x i ↦ (P i).map (f i) (x i)
  map_id b := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    simp

@[simp]
theorem functorPi_obj {I : Type u} {B : I → Type u} [∀ i, Category.{v} (B i)]
    (P : ∀ i, B i ⥤ Type u) (b : ∀ i, B i) :
    (functorPi P).obj b = (∀ i, (P i).obj (b i)) := by
  exact rfl

@[simp]
theorem functorPi_map_apply {I : Type u} {B : I → Type u} [∀ i, Category.{v} (B i)]
    (P : ∀ i, B i ⥤ Type u) {b b' : ∀ i, B i} (f : b ⟶ b') (x : (functorPi P).obj b) (i : I) :
    (functorPi P).map f x i = (P i).map (f i) (x i) := by
  exact rfl

/-- Componentwise characterization of `ElementSpanRel (functorPi P)` using choice across `I`. -/
theorem elementSpanRel_functorPi_iff {I : Type u} {B : I → Type u} [∀ i, Category.{v} (B i)]
    (P : ∀ i, B i ⥤ Type u) (p p' : Σ b : ∀ i, B i, (functorPi P).obj b) :
    ElementSpanRel (functorPi P) p p' ↔
      ∀ i, ElementSpanRel (P i) ⟨p.1 i, p.2 i⟩ ⟨p'.1 i, p'.2 i⟩ := by
  classical
  refine ⟨fun ⟨b₀, x₀, f, g, hf, hg⟩ i ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨b₀ i, x₀ i, f i, g i, congrFun hf i, congrFun hg i⟩
  · choose b₀ x₀ f g hf hg using h
    exact ⟨b₀, x₀, f, g, funext hf, funext hg⟩

/-- If `ElementSpanRel (P i)` is transitive for every `i : I`, so is
`ElementSpanRel (functorPi P)`. -/
theorem transitive_elementSpanRel_functorPi {I : Type u} {B : I → Type u}
    [∀ i, Category.{v} (B i)] (P : ∀ i, B i ⥤ Type u)
    (ht : ∀ i, IsSpanTransitive (P i)) :
    IsSpanTransitive (functorPi P) := by
  intro p p' p'' h₁ h₂
  rw [elementSpanRel_functorPi_iff] at h₁ h₂ ⊢
  exact fun i ↦ ht i (h₁ i) (h₂ i)

/-- Canonical comparison map `colimit (⨂_{i ∈ I} Pᵢ) → ∀ i, colimit (P i)`. -/
noncomputable def colimitPiComparison {I : Type u} [Small.{u} I]
    {B : I → Type u} [∀ i, Category.{v} (B i)] [∀ i, Small.{u} (B i)]
    (P : ∀ i, B i ⥤ Type u) :
    (colimit (functorPi P) : Type u) → ∀ i, (colimit (P i) : Type u) :=
  fun z i ↦
    colimit.desc (functorPi P)
      { pt := colimit (P i)
        ι :=
          { app := fun b ↦ ↾fun x ↦ colimit.ι (P i) (b i) (x i)
            naturality := fun b b' f ↦ by
              apply ConcreteCategory.hom_ext
              intro x
              exact colimit.w_apply (P i) (f i) (x i) } } z

@[simp]
theorem colimitPiComparison_ι {I : Type u} [Small.{u} I]
    {B : I → Type u} [∀ i, Category.{v} (B i)] [∀ i, Small.{u} (B i)]
    (P : ∀ i, B i ⥤ Type u) (b : ∀ i, B i) (x : (functorPi P).obj b) (i : I) :
    colimitPiComparison P (colimit.ι (functorPi P) b x) i = colimit.ι (P i) (b i) (x i) :=
  colimit.ι_desc_apply _ _ _

/-- **Lemma 3.3 (`\label{Lemma3}`, `I`-indexed family version, endnote at line 515)**: For any
index set `I : Type u` (`[Small.{u} I]`, including `I = Empty`), if `ElementSpanRel (P i)` is
transitive for every `i : I`, then the canonical comparison map
`colimit (⨂_{i ∈ I} Pᵢ) → ∀ i, colimit (P i)` is a bijection. -/
noncomputable def colimitPiEquivOfTransitive {I : Type u} [Small.{u} I]
    {B : I → Type u} [∀ i, Category.{v} (B i)] [∀ i, Small.{u} (B i)]
    (P : ∀ i, B i ⥤ Type u)
    (ht : ∀ i, IsSpanTransitive (P i)) :
    (colimit (functorPi P) : Type u) ≃ ∀ i, (colimit (P i) : Type u) where
  toFun := colimitPiComparison P
  invFun fam :=
    let rep : ∀ i, Σ b : B i, (P i).obj b :=
      fun i ↦ Quot.out (colimitEquivQuotOfTransitive (P i) (ht i) (fam i))
    colimit.ι (functorPi P) (fun i ↦ (rep i).1) (fun i ↦ (rep i).2)
  left_inv z := by
    obtain ⟨b, x, rfl⟩ := Limits.Types.jointly_surjective' z
    apply (colimitEquivQuotOfTransitive (functorPi P)
      (transitive_elementSpanRel_functorPi P ht)).injective
    simp only [colimitEquivQuotOfTransitive_apply]
    apply Quot.sound
    rw [elementSpanRel_functorPi_iff]
    intro i
    refine (elementSpanRel_equivalence (ht i)).eqvGen_iff.mp (Quot.eq.mp ?_)
    simp only [Sigma.eta, Quot.out_eq, colimitPiComparison_ι, colimitEquivQuotOfTransitive_apply]
  right_inv fam := by
    ext i
    dsimp only
    simp only [colimitPiComparison_ι]
    exact (colimitEquivQuotOfTransitive (P i) (ht i)).injective
      (by rw [colimitEquivQuotOfTransitive_apply, Quot.out_eq])

/-- Categorical isomorphism in `Type u` for Lemma 3.3 (`I`-indexed family version). -/
noncomputable def colimitPiIsoOfTransitive {I : Type u} [Small.{u} I]
    {B : I → Type u} [∀ i, Category.{v} (B i)] [∀ i, Small.{u} (B i)]
    (P : ∀ i, B i ⥤ Type u)
    (ht : ∀ i, IsSpanTransitive (P i)) :
    colimit (functorPi P) ≅ ∏ᶜ fun i ↦ colimit (P i) :=
  { hom := ↾(colimitPiEquivOfTransitive P ht).toFun
    inv := ↾(colimitPiEquivOfTransitive P ht).invFun
    hom_inv_id := by
      apply ConcreteCategory.hom_ext
      intro z
      exact (colimitPiEquivOfTransitive P ht).left_inv z
    inv_hom_id := by
      apply ConcreteCategory.hom_ext
      intro fam
      exact (colimitPiEquivOfTransitive P ht).right_inv fam } ≪≫
    (Limits.Types.productIso (fun i ↦ colimit (P i))).symm

end Lemma3

section Lemma4

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Category.{v₁} B]
variable {C : Type u₂} [Category.{v₂} C]

/-- Diagonal-projection functor `V_{F,c₁} ⊗ V_{F,c₂} : F/c₁ × F/c₂ ⥤ B` mapping
`((b₁, z₁), (b₂, z₂)) ↦ b₁ ⨯ b₂`. -/
@[implicit_reducible, expose]
noncomputable def prodProjFunctor [HasBinaryProducts B] (F : B ⥤ C) (c₁ c₂ : C) :
    CostructuredArrow F c₁ × CostructuredArrow F c₂ ⥤ B where
  obj p := p.1.left ⨯ p.2.left
  map f := Limits.prod.map f.1.left f.2.left
  map_id _ := Limits.prod.map_id_id
  map_comp _ _ := (Limits.prod.map_map _ _ _ _).symm

@[simp]
theorem prodProjFunctor_obj [HasBinaryProducts B] (F : B ⥤ C) (c₁ c₂ : C)
    (p : CostructuredArrow F c₁ × CostructuredArrow F c₂) :
    (prodProjFunctor F c₁ c₂).obj p = (p.1.left ⨯ p.2.left) := by
  exact rfl

@[simp]
theorem prodProjFunctor_map [HasBinaryProducts B] (F : B ⥤ C) (c₁ c₂ : C)
    {p q : CostructuredArrow F c₁ × CostructuredArrow F c₂} (f : p ⟶ q) :
    (prodProjFunctor F c₁ c₂).map f = Limits.prod.map f.1.left f.2.left := by
  exact rfl

/-- André's functor `W : F/c₁ × F/c₂ ⥤ F/(c₁ ⨯ c₂)` sending `((b₁, z₁), (b₂, z₂))` to
`(b₁ ⨯ b₂, i_{b₁,b₂} ≫ (z₁ ⨯ z₂))` when `F` preserves binary products. -/
@[implicit_reducible, expose] noncomputable def andreProdFunctor [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂] :
    CostructuredArrow F c₁ × CostructuredArrow F c₂ ⥤ CostructuredArrow F (c₁ ⨯ c₂) where
  obj p :=
    CostructuredArrow.mk
      ((Limits.PreservesLimitPair.iso F p.1.left p.2.left).hom ≫
        Limits.prod.map p.1.hom p.2.hom)
  map {p q} f :=
    CostructuredArrow.homMk (Limits.prod.map f.1.left f.2.left) (by
      dsimp
      calc F.map (Limits.prod.map f.1.left f.2.left) ≫
              Limits.prodComparison F q.1.left q.2.left ≫
              Limits.prod.map q.1.hom q.2.hom
        _ = (F.map (Limits.prod.map f.1.left f.2.left) ≫
              Limits.prodComparison F q.1.left q.2.left) ≫
              Limits.prod.map q.1.hom q.2.hom := by
            rw [Category.assoc]
        _ = (Limits.prodComparison F p.1.left p.2.left ≫
              Limits.prod.map (F.map f.1.left) (F.map f.2.left)) ≫
              Limits.prod.map q.1.hom q.2.hom := by
            rw [Limits.prodComparison_natural]
        _ = Limits.prodComparison F p.1.left p.2.left ≫
              Limits.prod.map (F.map f.1.left ≫ q.1.hom) (F.map f.2.left ≫ q.2.hom) := by
            rw [Category.assoc, ← Limits.prod.map_map]
        _ = Limits.prodComparison F p.1.left p.2.left ≫
              Limits.prod.map p.1.hom p.2.hom := by
            simp)
  map_id _ := by
    apply CostructuredArrow.hom_ext
    exact Limits.prod.map_id_id
  map_comp _ _ := by
    apply CostructuredArrow.hom_ext
    exact (Limits.prod.map_map _ _ _ _).symm

@[simp]
theorem andreProdFunctor_obj_left [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂]
    (p : CostructuredArrow F c₁ × CostructuredArrow F c₂) :
    ((andreProdFunctor F c₁ c₂).obj p).left = (p.1.left ⨯ p.2.left) := by
  exact rfl

@[simp]
theorem andreProdFunctor_obj_hom [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂]
    (p : CostructuredArrow F c₁ × CostructuredArrow F c₂) :
    ((andreProdFunctor F c₁ c₂).obj p).hom =
      (Limits.PreservesLimitPair.iso F p.1.left p.2.left).hom ≫
        Limits.prod.map p.1.hom p.2.hom := by
  exact rfl

@[simp]
theorem andreProdFunctor_map_left [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂]
    {p q : CostructuredArrow F c₁ × CostructuredArrow F c₂} (f : p ⟶ q) :
    ((andreProdFunctor F c₁ c₂).map f).left = Limits.prod.map f.1.left f.2.left := by
  exact rfl

/-- Natural isomorphism `W ⋙ V_{F, c₁ ⨯ c₂} ≅ V_{F, c₁} ⊗ V_{F, c₂}` for the triangle in
Lemma 3.4. -/
noncomputable def andreProdFunctorCompProjIso [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂] :
    andreProdFunctor F c₁ c₂ ⋙ CostructuredArrow.proj F (c₁ ⨯ c₂) ≅
      prodProjFunctor F c₁ c₂ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp)

/-- **Lemma 3.4**: When `B` has binary products and `F : B ⥤ C` preserves them,
André's functor `W : F/c₁ × F/c₂ ⥤ F/(c₁ ⨯ c₂)` admits a weakly initial object in every comma
category `(b, z) / W`, hence is final. -/
theorem andreProdFunctor_final [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂] :
    (andreProdFunctor F c₁ c₂).Final where
  out bz := by
    let w₀ : CostructuredArrow F c₁ × CostructuredArrow F c₂ :=
      (CostructuredArrow.mk (bz.hom ≫ Limits.prod.fst),
       CostructuredArrow.mk (bz.hom ≫ Limits.prod.snd))
    let s₀ : StructuredArrow bz (andreProdFunctor F c₁ c₂) :=
      StructuredArrow.mk (Y := w₀)
        (CostructuredArrow.homMk (Limits.prod.lift (𝟙 bz.left) (𝟙 bz.left)) (by
          dsimp [w₀]
          ext
          · simp only [andreProdFunctor_obj_hom, Category.assoc, Limits.prod.map_fst,
              Limits.PreservesLimitPair.iso_hom, Limits.prodComparison_fst_assoc,
              CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self]
            rw [← F.map_comp_assoc, Limits.prod.lift_fst, F.map_id, Category.id_comp]
          · simp only [andreProdFunctor_obj_hom, Category.assoc, Limits.prod.map_snd,
              Limits.PreservesLimitPair.iso_hom, Limits.prodComparison_snd_assoc,
              CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self]
            rw [← F.map_comp_assoc, Limits.prod.lift_snd, F.map_id, Category.id_comp]))
    have hweak : ∀ s : StructuredArrow bz (andreProdFunctor F c₁ c₂), Nonempty (s₀ ⟶ s) := by
      intro s
      let u : bz.left ⟶ s.right.1.left ⨯ s.right.2.left := s.hom.left
      have hu : F.map u ≫ (Limits.PreservesLimitPair.iso F s.right.1.left s.right.2.left).hom ≫
          Limits.prod.map s.right.1.hom s.right.2.hom = bz.hom := by
        simpa [andreProdFunctor_obj_hom] using CostructuredArrow.w s.hom
      let m₁ : w₀.1 ⟶ s.right.1 :=
        CostructuredArrow.homMk (u ≫ Limits.prod.fst) (by
          dsimp [w₀]
          have hu₁ := congrArg (fun k : F.obj bz.left ⟶ c₁ ⨯ c₂ ↦ k ≫ Limits.prod.fst) hu
          simpa [F.map_comp, Category.assoc] using hu₁)
      let m₂ : w₀.2 ⟶ s.right.2 :=
        CostructuredArrow.homMk (u ≫ Limits.prod.snd) (by
          dsimp [w₀]
          have hu₂ := congrArg (fun k : F.obj bz.left ⟶ c₁ ⨯ c₂ ↦ k ≫ Limits.prod.snd) hu
          simpa [F.map_comp, Category.assoc] using hu₂)
      refine ⟨StructuredArrow.homMk (m₁, m₂) ?_⟩
      apply CostructuredArrow.hom_ext
      simp only [CostructuredArrow.comp_left, CostructuredArrow.homMk_left,
        andreProdFunctor_map_left, s₀, m₁, m₂, u]
      apply Limits.prod.hom_ext <;> simp
    exact @zigzag_isConnected _ _ ⟨s₀⟩ fun s₁ s₂ ↦
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inr ⟨(hweak s₁).some⟩))
        (Relation.ReflTransGen.single (Or.inl ⟨(hweak s₂).some⟩))

/-- **Lemma 3.4 (`\label{Lemma4}`, colimit consequence)**: For any functor `X : B ⥤ E`,
`colimit (V_{F, c₁ ⨯ c₂} ⋙ X) ≅ colimit ((V_{F, c₁} ⊗ V_{F, c₂}) ⋙ X)`. -/
noncomputable def andreColimitIso [HasBinaryProducts B] (F : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (c₁ c₂ : C) [HasBinaryProduct c₁ c₂]
    {E : Type u₃} [Category.{v₃} E]
    (X : B ⥤ E) [HasColimit (CostructuredArrow.proj F (c₁ ⨯ c₂) ⋙ X)]
    [HasColimit (prodProjFunctor F c₁ c₂ ⋙ X)] :
    colimit (CostructuredArrow.proj F (c₁ ⨯ c₂) ⋙ X) ≅
      colimit (prodProjFunctor F c₁ c₂ ⋙ X) :=
  have _ : (andreProdFunctor F c₁ c₂).Final := andreProdFunctor_final F c₁ c₂
  (Functor.Final.colimitIso (andreProdFunctor F c₁ c₂)
    (CostructuredArrow.proj F (c₁ ⨯ c₂) ⋙ X)).symm ≪≫
    HasColimit.isoOfNatIso (isoWhiskerRight (andreProdFunctorCompProjIso F c₁ c₂) X)

end Lemma4

end Papers.arxiv_2412_20286
