module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Marks, "A Categorical Development of
   Right Derived Functors", arXiv:2405.10332 (v1), https://arxiv.org/abs/2405.10332. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Additive Categories from Binary Biproducts

This module formalizes Section 1.2 ("Additive Categories") and Section 1.2.1 ("Additive Functors")
of Skyler Marks, *A Categorical Development of Right Derived Functors* (`arXiv:2405.10332v1`).

## Main declarations

* `Papers.arxiv_2405_10332.zero_equalizes` and `Papers.arxiv_2405_10332.biprodMap_unique`:
  zero-equalizing characterization and universal property of binary biproduct maps.
* `Papers.arxiv_2405_10332.diagMap` and `Papers.arxiv_2405_10332.codiagMap`: the diagonal
  morphism `d : A ⟶ A ⊞ A` and codiagonal morphism `d' : A ⊞ A ⟶ A`.
* `Papers.arxiv_2405_10332.biproductAdd`: the binary operation `f + g := d' ≫ (f ⊕ g) ≫ d` on
  morphisms induced by binary biproducts.
* `Papers.arxiv_2405_10332.AdditiveFromBiproducts`: a category with zero morphisms, a zero
  object, binary biproducts, and an endomorphism `-𝟙 A` satisfying `𝟙 A + (-𝟙 A) = 0` for every
  object `A`.
* `Papers.arxiv_2405_10332.preadditiveOfBiproducts`: construction of a `Preadditive` structure
  from `AdditiveFromBiproducts`, showing that composition is bilinear and each `Hom A B` is an
  abelian group.
* `Papers.arxiv_2405_10332.biproductAdd_unique_of_bilinear`: uniqueness of any zero-unital
  bilinear addition on morphisms.
* `Papers.arxiv_2405_10332.map_biproductAdd_iff_additive`: equivalence between preserving the
  biproduct-induced addition and being an additive functor preserving binary biproducts.

## Source correspondence

* Section 1.2 (`pset.tex`, lines 99–463): Definitions 1.1–1.4, Equations (1) and (2), Lemmas
  1.1–1.7, Theorem 1.8, and Theorem 1.9.
* Section 1.2.1 (`pset.tex`, lines 465–518): Definition 1.5 and Lemma 1.10.
-/

@[expose] public section

namespace Papers.arxiv_2405_10332

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

section ZeroEqualizing

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The zero endomorphism `0 : B ⟶ B` equalizes any parallel pair `f, g : A ⟶ B` on the left
(i.e., `f ≫ 0 = g ≫ 0`, corresponding to `0 ∘ f = 0 ∘ g`). -/
theorem zero_equalizes {A B : C} (f g : A ⟶ B) :
    f ≫ (0 : B ⟶ B) = g ≫ (0 : B ⟶ B) := by
  simp

/-- Any endomorphism `z : B ⟶ B` such that `f ≫ z = g ≫ z` for every parallel pair
`f, g : A ⟶ B` is `0`. -/
theorem eq_zero_of_equalizes {B : C} (z : B ⟶ B)
    (hz : ∀ {A : C} (f g : A ⟶ B), f ≫ z = g ≫ z) : z = 0 := by
  have h := hz (𝟙 B) (0 : B ⟶ B)
  simpa using h

end ZeroEqualizing

section Biproducts

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Natural associativity isomorphism `(A ⊞ B) ⊞ C ≅ A ⊞ (B ⊞ C)` for binary biproducts. -/
noncomputable def biprodAssociator (A B C' : C) : (A ⊞ B) ⊞ C' ≅ A ⊞ (B ⊞ C') where
  hom := biprod.lift (biprod.fst ≫ biprod.fst)
    (biprod.lift (biprod.fst ≫ biprod.snd) biprod.snd)
  inv := biprod.lift (biprod.lift biprod.fst (biprod.snd ≫ biprod.fst))
    (biprod.snd ≫ biprod.snd)
  hom_inv_id := by
    apply biprod.hom_ext
    · apply biprod.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext <;> simp

/-- Naturality of `biprodAssociator` with respect to triples of morphisms. -/
@[reassoc]
theorem biprodAssociator_hom_naturality {A₁ A₂ B₁ B₂ C₁ C₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : C₁ ⟶ C₂) :
    biprod.map (biprod.map f g) h ≫ (biprodAssociator A₂ B₂ C₂).hom =
      (biprodAssociator A₁ B₁ C₁).hom ≫ biprod.map f (biprod.map g h) := by
  apply biprod.hom_ext
  · simp [biprodAssociator]
  · apply biprod.hom_ext <;> simp [biprodAssociator]

/-- Uniqueness of the biproduct morphism `f ⊕ g : A ⊞ A' ⟶ B ⊞ B'` characterized by its
projections. -/
theorem biprodMap_unique {A A' B B' : C} (f : A ⟶ B) (g : A' ⟶ B') (φ : A ⊞ A' ⟶ B ⊞ B')
    (h₁ : φ ≫ biprod.fst = biprod.fst ≫ f) (h₂ : φ ≫ biprod.snd = biprod.snd ≫ g) :
    φ = biprod.map f g := by
  apply biprod.hom_ext <;> simp [h₁, h₂]

/-- Projection compatibility of `biprod.map f g` with `biprod.fst` and `biprod.snd`. -/
theorem biprodMap_proj {A A' B B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    biprod.map f g ≫ biprod.fst = biprod.fst ≫ f ∧
      biprod.map f g ≫ biprod.snd = biprod.snd ≫ g :=
  ⟨biprod.map_fst f g, biprod.map_snd f g⟩

/-- Inclusion compatibility of `biprod.map f g` with `biprod.inl` and `biprod.inr`. -/
theorem biprodMap_inj {A A' B B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    biprod.inl ≫ biprod.map f g = f ≫ biprod.inl ∧
      biprod.inr ≫ biprod.map f g = g ≫ biprod.inr :=
  ⟨biprod.inl_map f g, biprod.inr_map f g⟩

/-- The diagonal morphism `d : A ⟶ A ⊞ A` characterized by `d ≫ π₁ = 𝟙 A` and `d ≫ π₂ = 𝟙 A`. -/
noncomputable def diagMap (A : C) : A ⟶ A ⊞ A :=
  biprod.lift (𝟙 A) (𝟙 A)

/-- The codiagonal morphism `d' : A ⊞ A ⟶ A` characterized by `ι₁ ≫ d' = 𝟙 A` and
`ι₂ ≫ d' = 𝟙 A`. -/
noncomputable def codiagMap (A : C) : A ⊞ A ⟶ A :=
  biprod.desc (𝟙 A) (𝟙 A)

@[reassoc (attr := simp)]
theorem diagMap_fst (A : C) : diagMap A ≫ biprod.fst = 𝟙 A :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
theorem diagMap_snd (A : C) : diagMap A ≫ biprod.snd = 𝟙 A :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)]
theorem inl_codiagMap (A : C) : biprod.inl ≫ codiagMap A = 𝟙 A :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_codiagMap (A : C) : biprod.inr ≫ codiagMap A = 𝟙 A :=
  biprod.inr_desc _ _

/-- Categorical addition on `A ⟶ B` induced by binary biproducts:
`f + g := diagMap A ≫ biprod.map f g ≫ codiagMap B`. -/
noncomputable def biproductAdd {A B : C} (f g : A ⟶ B) : A ⟶ B :=
  diagMap A ≫ biprod.map f g ≫ codiagMap B

theorem biproductAdd_def {A B : C} (f g : A ⟶ B) :
    biproductAdd f g = diagMap A ≫ biprod.map f g ≫ codiagMap B :=
  rfl

/-- Cross-annihilation of biproduct inclusions and projections: `ι₁ ≫ π₂ = 0` and `ι₂ ≫ π₁ = 0`. -/
theorem biprod_cross_zero (B : C) :
    (biprod.inl : B ⟶ B ⊞ B) ≫ biprod.snd = 0 ∧
      (biprod.inr : B ⟶ B ⊞ B) ≫ biprod.fst = 0 :=
  ⟨biprod.inl_snd, biprod.inr_fst⟩

/-- Naturality of the diagonal morphism: `f ≫ diagMap B = diagMap A ≫ biprod.map f f`. -/
@[reassoc]
theorem diagMap_natural {A B : C} (f : A ⟶ B) :
    f ≫ diagMap B = diagMap A ≫ biprod.map f f := by
  apply biprod.hom_ext <;> simp

/-- Naturality of the codiagonal morphism: `biprod.map f f ≫ codiagMap B = codiagMap A ≫ f`. -/
@[reassoc]
theorem codiagMap_natural {A B : C} (f : A ⟶ B) :
    biprod.map f f ≫ codiagMap B = codiagMap A ≫ f := by
  apply biprod.hom_ext' <;> simp

/-- Right distributivity of composition over `biproductAdd`. -/
theorem biproductAdd_comp {A B D : C} (f g : A ⟶ B) (h : D ⟶ A) :
    h ≫ biproductAdd f g = biproductAdd (h ≫ f) (h ≫ g) := by
  have hmap : biprod.map h h ≫ biprod.map f g = biprod.map (h ≫ f) (h ≫ g) := by
    apply biprod.hom_ext <;> simp
  calc
    h ≫ biproductAdd f g
        = (h ≫ diagMap A) ≫ biprod.map f g ≫ codiagMap B := by
          simp only [biproductAdd_def, Category.assoc]
    _ = diagMap D ≫ (biprod.map h h ≫ biprod.map f g) ≫ codiagMap B := by
          rw [diagMap_natural]; simp only [Category.assoc]
    _ = biproductAdd (h ≫ f) (h ≫ g) := by
          rw [hmap, biproductAdd_def]

/-- Left distributivity of composition over `biproductAdd`. -/
theorem comp_biproductAdd {A B D : C} (f g : A ⟶ B) (k : B ⟶ D) :
    biproductAdd f g ≫ k = biproductAdd (f ≫ k) (g ≫ k) := by
  have hmap : biprod.map f g ≫ biprod.map k k = biprod.map (f ≫ k) (g ≫ k) := by
    apply biprod.hom_ext <;> simp
  calc
    biproductAdd f g ≫ k
        = diagMap A ≫ biprod.map f g ≫ (codiagMap B ≫ k) := by
          simp only [biproductAdd_def, Category.assoc]
    _ = diagMap A ≫ (biprod.map f g ≫ biprod.map k k) ≫ codiagMap D := by
          rw [← codiagMap_natural]; simp only [Category.assoc]
    _ = biproductAdd (f ≫ k) (g ≫ k) := by
          rw [hmap, biproductAdd_def]

/-- Associativity of `biproductAdd` proved via naturality of `biprodAssociator`. -/
theorem biproductAdd_assoc {A B : C} (f g h : A ⟶ B) :
    biproductAdd (biproductAdd f g) h = biproductAdd f (biproductAdd g h) := by
  have hl : biproductAdd (biproductAdd f g) h =
      diagMap A ≫ biprod.map (diagMap A) (𝟙 A) ≫ biprod.map (biprod.map f g) h ≫
        biprod.map (codiagMap B) (𝟙 B) ≫ codiagMap B := by
    simp only [biproductAdd_def, ← Category.assoc]
    congr 1
    apply biprod.hom_ext <;> simp
  have hr : biproductAdd f (biproductAdd g h) =
      diagMap A ≫ biprod.map (𝟙 A) (diagMap A) ≫ biprod.map f (biprod.map g h) ≫
        biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B := by
    simp only [biproductAdd_def, ← Category.assoc]
    congr 1
    apply biprod.hom_ext <;> simp
  have hdiag : diagMap A ≫ biprod.map (diagMap A) (𝟙 A) ≫ (biprodAssociator A A A).hom =
      diagMap A ≫ biprod.map (𝟙 A) (diagMap A) := by
    apply biprod.hom_ext
    · simp [biprodAssociator]
    · apply biprod.hom_ext <;> simp [biprodAssociator]
  have hcodiag : (biprodAssociator B B B).hom ≫ biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B =
      biprod.map (codiagMap B) (𝟙 B) ≫ codiagMap B := by
    have hrhs : biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B =
        biprod.desc (𝟙 B) (codiagMap B) := by
      apply biprod.hom_ext' <;> simp
    have hlhs : biprod.map (codiagMap B) (𝟙 B) ≫ codiagMap B =
        biprod.desc (codiagMap B) (𝟙 B) := by
      apply biprod.hom_ext' <;> simp
    have hassoc : (biprodAssociator B B B).hom =
        biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr))
          (biprod.inr ≫ biprod.inr) := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [biprodAssociator]
          · apply biprod.hom_ext <;> simp [biprodAssociator]
        · apply biprod.hom_ext
          · simp [biprodAssociator]
          · apply biprod.hom_ext <;> simp [biprodAssociator]
      · apply biprod.hom_ext
        · simp [biprodAssociator]
        · apply biprod.hom_ext <;> simp [biprodAssociator]
    rw [hrhs, hlhs, hassoc]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp [codiagMap]
    · simp [codiagMap]
  rw [hl, hr, ← hcodiag]
  have hnat := biprodAssociator_hom_naturality f g h
  calc
    diagMap A ≫ biprod.map (diagMap A) (𝟙 A) ≫ biprod.map (biprod.map f g) h ≫
        ((biprodAssociator B B B).hom ≫ biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B)
        = diagMap A ≫ biprod.map (diagMap A) (𝟙 A) ≫
            (biprod.map (biprod.map f g) h ≫ (biprodAssociator B B B).hom) ≫
            biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B := by
          simp only [Category.assoc]
    _ = (diagMap A ≫ biprod.map (diagMap A) (𝟙 A) ≫ (biprodAssociator A A A).hom) ≫
          biprod.map f (biprod.map g h) ≫ biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B := by
          rw [hnat]; simp only [Category.assoc]
    _ = diagMap A ≫ biprod.map (𝟙 A) (diagMap A) ≫ biprod.map f (biprod.map g h) ≫
          biprod.map (𝟙 B) (codiagMap B) ≫ codiagMap B := by
          rw [hdiag]; simp only [Category.assoc]

/-- Right unit law `f + 0 = f` for `biproductAdd`. -/
@[simp]
theorem biproductAdd_zero {A B : C} (f : A ⟶ B) : biproductAdd f 0 = f := by
  have hid : biproductAdd (𝟙 A) 0 = 𝟙 A := by
    have h1 : diagMap A ≫ biprod.map (𝟙 A) (0 : A ⟶ A) = biprod.inl := by
      apply biprod.hom_ext <;> simp
    rw [biproductAdd_def, ← Category.assoc, h1, inl_codiagMap]
  calc
    biproductAdd f 0 = biproductAdd (𝟙 A ≫ f) (0 ≫ f) := by simp
    _ = biproductAdd (𝟙 A) 0 ≫ f := (comp_biproductAdd (𝟙 A) 0 f).symm
    _ = f := by rw [hid, Category.id_comp]

/-- Left unit law `0 + f = f` for `biproductAdd`. -/
@[simp]
theorem zero_biproductAdd {A B : C} (f : A ⟶ B) : biproductAdd 0 f = f := by
  have hid : biproductAdd 0 (𝟙 A) = 𝟙 A := by
    have h1 : diagMap A ≫ biprod.map (0 : A ⟶ A) (𝟙 A) = biprod.inr := by
      apply biprod.hom_ext <;> simp
    rw [biproductAdd_def, ← Category.assoc, h1, inr_codiagMap]
  calc
    biproductAdd 0 f = biproductAdd (0 ≫ f) (𝟙 A ≫ f) := by simp
    _ = biproductAdd 0 (𝟙 A) ≫ f := (comp_biproductAdd 0 (𝟙 A) f).symm
    _ = f := by rw [hid, Category.id_comp]

/-- Uniqueness of any zero-unital bilinear binary operation on morphisms: any `AddZeroClass`
addition on `Hom A B` over which composition distributes on both sides agrees with
`biproductAdd`. -/
theorem biproductAdd_unique_of_bilinear
    (addOp : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y))
    (zero_addOp : ∀ {X Y : C} (f : X ⟶ Y), addOp 0 f = f)
    (addOp_zero : ∀ {X Y : C} (f : X ⟶ Y), addOp f 0 = f)
    (comp_addOp : ∀ {X Y Z : C} (f g : X ⟶ Y) (k : Y ⟶ Z),
      addOp f g ≫ k = addOp (f ≫ k) (g ≫ k))
    (addOp_comp : ∀ {X Y Z : C} (f g : Y ⟶ Z) (h : X ⟶ Y),
      h ≫ addOp f g = addOp (h ≫ f) (h ≫ g))
    {A B : C} (f g : A ⟶ B) :
    addOp f g = biproductAdd f g := by
  have hdecomp : addOp (biprod.fst ≫ biprod.inl) (biprod.snd ≫ biprod.inr) = 𝟙 (A ⊞ A) := by
    apply biprod.hom_ext'
    · rw [addOp_comp, ← Category.assoc, biprod.inl_fst, Category.id_comp,
        ← Category.assoc, biprod.inl_snd, zero_comp, addOp_zero, Category.comp_id]
    · rw [addOp_comp, ← Category.assoc, biprod.inr_fst, zero_comp,
        ← Category.assoc, biprod.inr_snd, Category.id_comp, zero_addOp, Category.comp_id]
  calc
    addOp f g
        = addOp (diagMap A ≫ biprod.fst ≫ biprod.inl ≫ biprod.map f g ≫ codiagMap B)
            (diagMap A ≫ biprod.snd ≫ biprod.inr ≫ biprod.map f g ≫ codiagMap B) := by
          simp
    _ = diagMap A ≫ addOp (biprod.fst ≫ biprod.inl) (biprod.snd ≫ biprod.inr) ≫
          biprod.map f g ≫ codiagMap B := by
          simp only [addOp_comp, comp_addOp, Category.assoc]
    _ = diagMap A ≫ 𝟙 (A ⊞ A) ≫ biprod.map f g ≫ codiagMap B := by
          rw [hdecomp]
    _ = biproductAdd f g := by
          simp only [biproductAdd_def, Category.id_comp]

end Biproducts

/-- An additive category defined purely via zero morphisms, a zero object, binary biproducts,
and an additive inverse `-𝟙 A` for each object `A`. -/
@[ext]
structure AdditiveFromBiproducts (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] where
  /-- The additive inverse of `𝟙 A`. -/
  negId (A : C) : A ⟶ A
  /-- `𝟙 A + (-𝟙 A) = 0` under `biproductAdd`. -/
  id_add_negId (A : C) : biproductAdd (𝟙 A) (negId A) = 0

section AdditiveStructure

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-- Additive inverse of a morphism `f : A ⟶ B` defined by `f ≫ hAdd.negId B`. -/
noncomputable def biproductNeg (hAdd : AdditiveFromBiproducts C) {A B : C} (f : A ⟶ B) : A ⟶ B :=
  f ≫ hAdd.negId B

/-- Right inverse law `f + (-f) = 0` in `AdditiveFromBiproducts C`. -/
theorem biproductAdd_neg_cancel (hAdd : AdditiveFromBiproducts C) {A B : C} (f : A ⟶ B) :
    biproductAdd f (biproductNeg hAdd f) = 0 := by
  calc
    biproductAdd f (biproductNeg hAdd f)
        = biproductAdd (f ≫ 𝟙 B) (f ≫ hAdd.negId B) := by
          simp [biproductNeg]
    _ = f ≫ biproductAdd (𝟙 B) (hAdd.negId B) :=
          (biproductAdd_comp (𝟙 B) (hAdd.negId B) f).symm
    _ = 0 := by rw [hAdd.id_add_negId B, comp_zero]

/-- Endomorphism negation distributes over `biproductAdd`: `-(f + g) = (-f) + (-g)`. -/
theorem biproductNeg_biproductAdd (hAdd : AdditiveFromBiproducts C) {A B : C} (f g : A ⟶ B) :
    biproductNeg hAdd (biproductAdd f g) =
      biproductAdd (biproductNeg hAdd f) (biproductNeg hAdd g) := by
  simpa [biproductNeg] using comp_biproductAdd f g (hAdd.negId B)

/-- Left inverse law `(-f) + f = 0` in `AdditiveFromBiproducts C`. -/
theorem biproductNeg_add_cancel (hAdd : AdditiveFromBiproducts C) {A B : C} (f : A ⟶ B) :
    biproductAdd (biproductNeg hAdd f) f = 0 := by
  calc
    biproductAdd (biproductNeg hAdd f) f
        = biproductAdd (biproductAdd (biproductNeg hAdd f) f) 0 :=
          (biproductAdd_zero _).symm
    _ = biproductAdd (biproductAdd (biproductNeg hAdd f) f)
          (biproductAdd (biproductNeg hAdd f) (biproductNeg hAdd (biproductNeg hAdd f))) := by
          rw [biproductAdd_neg_cancel hAdd (biproductNeg hAdd f)]
    _ = biproductAdd (biproductNeg hAdd f)
          (biproductAdd (biproductAdd f (biproductNeg hAdd f))
            (biproductNeg hAdd (biproductNeg hAdd f))) := by
          simp only [biproductAdd_assoc]
    _ = biproductAdd (biproductNeg hAdd f) (biproductNeg hAdd (biproductNeg hAdd f)) := by
          rw [biproductAdd_neg_cancel hAdd f, zero_biproductAdd]
    _ = 0 := biproductAdd_neg_cancel hAdd (biproductNeg hAdd f)

/-- Uniqueness of right inverses with respect to `biproductAdd`. -/
theorem biproductAdd_right_inv_unique (hAdd : AdditiveFromBiproducts C) {A B : C} {f g h : A ⟶ B}
    (hg : biproductAdd f g = 0) (hh : biproductAdd f h = 0) : g = h := by
  calc
    g = biproductAdd 0 g := (zero_biproductAdd g).symm
    _ = biproductAdd (biproductAdd (biproductNeg hAdd f) f) g := by
          rw [biproductNeg_add_cancel hAdd f]
    _ = biproductAdd (biproductNeg hAdd f) (biproductAdd f g) := biproductAdd_assoc _ _ _
    _ = biproductAdd (biproductNeg hAdd f) (biproductAdd f h) := by rw [hg, hh]
    _ = biproductAdd (biproductAdd (biproductNeg hAdd f) f) h := (biproductAdd_assoc _ _ _).symm
    _ = h := by rw [biproductNeg_add_cancel hAdd f, zero_biproductAdd]

/-- Double negation `biproductNeg hAdd (biproductNeg hAdd f) = f`. -/
@[simp]
theorem biproductNeg_biproductNeg (hAdd : AdditiveFromBiproducts C) {A B : C} (f : A ⟶ B) :
    biproductNeg hAdd (biproductNeg hAdd f) = f :=
  biproductAdd_right_inv_unique hAdd (biproductAdd_neg_cancel hAdd (biproductNeg hAdd f))
    (biproductNeg_add_cancel hAdd f)

/-- Commutativity `f + g = g + f` of `biproductAdd`, deduced from `-(f + g) = (-f) + (-g)` and
`(f + g) + ((-g) + (-f)) = 0`. -/
theorem biproductAdd_comm (hAdd : AdditiveFromBiproducts C) {A B : C} (f g : A ⟶ B) :
    biproductAdd f g = biproductAdd g f := by
  have h1 :
      biproductAdd (biproductAdd f g)
        (biproductAdd (biproductNeg hAdd f) (biproductNeg hAdd g)) = 0 := by
    rw [← biproductNeg_biproductAdd]
    exact biproductAdd_neg_cancel hAdd (biproductAdd f g)
  have h2 :
      biproductAdd (biproductAdd f g)
        (biproductAdd (biproductNeg hAdd g) (biproductNeg hAdd f)) = 0 := by
    calc
      biproductAdd (biproductAdd f g)
          (biproductAdd (biproductNeg hAdd g) (biproductNeg hAdd f))
          = biproductAdd f
              (biproductAdd (biproductAdd g (biproductNeg hAdd g)) (biproductNeg hAdd f)) := by
            simp only [biproductAdd_assoc]
      _ = biproductAdd f (biproductNeg hAdd f) := by
            rw [biproductAdd_neg_cancel hAdd g, zero_biproductAdd]
      _ = 0 := biproductAdd_neg_cancel hAdd f
  have hneg : biproductAdd (biproductNeg hAdd f) (biproductNeg hAdd g) =
      biproductAdd (biproductNeg hAdd g) (biproductNeg hAdd f) :=
    biproductAdd_right_inv_unique hAdd h1 h2
  calc
    biproductAdd f g
        = biproductNeg hAdd (biproductNeg hAdd (biproductAdd f g)) :=
          (biproductNeg_biproductNeg hAdd _).symm
    _ = biproductNeg hAdd (biproductAdd (biproductNeg hAdd f) (biproductNeg hAdd g)) := by
          rw [biproductNeg_biproductAdd]
    _ = biproductNeg hAdd (biproductAdd (biproductNeg hAdd g) (biproductNeg hAdd f)) := by
          rw [hneg]
    _ = biproductAdd (biproductNeg hAdd (biproductNeg hAdd g))
          (biproductNeg hAdd (biproductNeg hAdd f)) := by
          rw [biproductNeg_biproductAdd]
    _ = biproductAdd g f := by
          simp only [biproductNeg_biproductNeg]

/-- The `AddCommGroup` structure on `A ⟶ B` induced by `AdditiveFromBiproducts C`. -/
@[instance_reducible]
noncomputable def biproductAddCommGroup (hAdd : AdditiveFromBiproducts C) (A B : C) :
    AddCommGroup (A ⟶ B) where
  add := biproductAdd
  add_assoc := biproductAdd_assoc
  zero := 0
  zero_add := zero_biproductAdd
  add_zero := biproductAdd_zero
  nsmul := let _ : Add (A ⟶ B) := ⟨biproductAdd⟩; nsmulRec
  neg := biproductNeg hAdd
  zsmul :=
    let _ : Add (A ⟶ B) := ⟨biproductAdd⟩
    let _ : Neg (A ⟶ B) := ⟨biproductNeg hAdd⟩
    zsmulRec
  neg_add_cancel := biproductNeg_add_cancel hAdd
  add_comm := biproductAdd_comm hAdd

/-- Every `AdditiveFromBiproducts` category carries a canonical `Preadditive` structure whose
addition is `biproductAdd`. -/
@[instance_reducible]
noncomputable def preadditiveOfBiproducts (hAdd : AdditiveFromBiproducts C) : Preadditive C where
  homGroup := biproductAddCommGroup hAdd
  add_comp _ _ _ f g h := comp_biproductAdd f g h
  comp_add _ _ _ f g h := biproductAdd_comp g h f

end AdditiveStructure

section PreadditiveBridge

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Any `Preadditive` category with a zero object and binary biproducts satisfies
`AdditiveFromBiproducts` with `negId A = -𝟙 A`, and its addition agrees with `biproductAdd`. -/
noncomputable def additiveFromBiproductsOfPreadditive : AdditiveFromBiproducts C where
  negId A := -𝟙 A
  id_add_negId A := by
    have hagree : (𝟙 A : A ⟶ A) + (-𝟙 A) = biproductAdd (𝟙 A) (-𝟙 A) :=
      biproductAdd_unique_of_bilinear (fun f g => f + g)
        (fun f => zero_add f) (fun f => add_zero f)
        (fun f g k => Preadditive.add_comp _ _ _ f g k)
        (fun f g h => Preadditive.comp_add _ _ _ h f g) (𝟙 A) (-𝟙 A)
    rw [← hagree, add_neg_cancel]

end PreadditiveBridge

section AdditiveFunctors

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]

/-- If `F : C ⥤ D` preserves `biproductAdd` on all morphisms, then `F` preserves zero morphisms. -/
theorem map_zero_of_map_biproductAdd (F : C ⥤ D)
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y), F.map (biproductAdd f g) = biproductAdd (F.map f) (F.map g))
    (X Y : C) : F.map (0 : X ⟶ Y) = 0 := by
  have hagree : ∀ {U V : D} (u v : U ⟶ V), biproductAdd u v = u + v := fun u v =>
    (biproductAdd_unique_of_bilinear (fun a b => a + b)
      (fun a => zero_add a) (fun a => add_zero a)
      (fun a b k => Preadditive.add_comp _ _ _ a b k)
      (fun a b h => Preadditive.comp_add _ _ _ h a b) u v).symm
  have h0 := hadd (0 : X ⟶ Y) (0 : X ⟶ Y)
  rw [zero_biproductAdd, hagree] at h0
  exact add_eq_left.mp h0.symm

/-- A functor `F : C ⥤ D` between preadditive categories with binary biproducts preserves
`biproductAdd` if and only if `F` is an additive functor (preserving binary biproducts). -/
theorem map_biproductAdd_iff_additive (F : C ⥤ D) :
    (∀ {X Y : C} (f g : X ⟶ Y),
      F.map (biproductAdd f g) = biproductAdd (F.map f) (F.map g)) ↔ F.Additive := by
  have hC : ∀ {X Y : C} (f g : X ⟶ Y), biproductAdd f g = f + g := fun f g =>
    (biproductAdd_unique_of_bilinear (fun a b => a + b)
      (fun a => zero_add a) (fun a => add_zero a)
      (fun a b k => Preadditive.add_comp _ _ _ a b k)
      (fun a b h => Preadditive.comp_add _ _ _ h a b) f g).symm
  have hD : ∀ {U V : D} (u v : U ⟶ V), biproductAdd u v = u + v := fun u v =>
    (biproductAdd_unique_of_bilinear (fun a b => a + b)
      (fun a => zero_add a) (fun a => add_zero a)
      (fun a b k => Preadditive.add_comp _ _ _ a b k)
      (fun a b h => Preadditive.comp_add _ _ _ h a b) u v).symm
  constructor
  · intro hadd
    refine ⟨fun {X Y} f g => ?_⟩
    have h := hadd f g
    rwa [hC, hD] at h
  · intro hF X Y f g
    rw [hC, hD, F.map_add]

/-- Every functor `F : C ⥤ D` preserving `biproductAdd` preserves finite (in particular, binary)
biproducts. -/
theorem preservesFiniteBiproducts_of_map_biproductAdd (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y),
      F.map (biproductAdd f g) = biproductAdd (F.map f) (F.map g)) :
    PreservesFiniteBiproducts F :=
  have : F.Additive := (map_biproductAdd_iff_additive F).mp hadd
  Functor.preservesFiniteBiproductsOfAdditive F

end AdditiveFunctors

end Papers.arxiv_2405_10332
