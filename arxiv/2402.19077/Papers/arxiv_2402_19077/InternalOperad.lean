module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Linckelmann, "The operad of Latin
   hypercubes", arXiv:2402.19077 (v2), https://arxiv.org/abs/2402.19077v2, DOI:
   https://doi.org/10.1017/S0017089525000047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Papers.arxiv_2402_19077.CategoricalOperad

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Internal Operads and the Internal Endomorphism Operad

Formalizes the Section 4 internal-Hom operadic setup (`lines 551–571`)
of Linckelmann's *The operad of Latin hypercubes* (`arXiv:2402.19077v2`,
`main.tex`) in an arbitrary Cartesian closed monoidal category
`{C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]` using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_19077.ihomTensorUnitIso`, `Papers.arxiv_2402_19077.ihomUnit`,
  `Papers.arxiv_2402_19077.ihomReindex`, `Papers.arxiv_2402_19077.curry'_comp_ihomReindex`,
  `Papers.arxiv_2402_19077.ihomPartialCompTranspose`,
  `Papers.arxiv_2402_19077.ihomPartialComp`,
  `Papers.arxiv_2402_19077.lift_curry'_comp_ihomPartialComp`: basic internal-Hom operadic
  operations in a Cartesian closed category.
- `Papers.arxiv_2402_19077.pnatPartialArity`,
  `Papers.arxiv_2402_19077.pnatPartialSlotInr`,
  `Papers.arxiv_2402_19077.pnatPartialSlotInl`, `Papers.arxiv_2402_19077.prodSwap`,
  `Papers.arxiv_2402_19077.InternalPosOperad`, `Papers.arxiv_2402_19077.InternalPosOperad.Hom`,
  `Papers.arxiv_2402_19077.InternalPosSuboperad`,
  `Papers.arxiv_2402_19077.InternalPosSuboperad.toInternalPosOperad`,
  `Papers.arxiv_2402_19077.InternalPosSuboperad.subtype`,
  `Papers.arxiv_2402_19077.ihomEndOperad`: internal positive-arity operads, internal
  suboperads, and the internal endomorphism operad of an object.

## Source correspondence

Corresponds to `main.tex` v2 (`lines 551–571`):

- Section 4 setup (`lines 551–571`): `ihomTensorUnitIso`, `ihomUnit`, `ihomReindex`,
  `curry'_comp_ihomReindex`, `ihomPartialComp`, `lift_curry'_comp_ihomPartialComp`,
  `InternalPosOperad`, `InternalPosSuboperad`, `ihomEndOperad`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-! ### 1. Basic internal-Hom operadic operations -/

section BasicInternalHomOps

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- Canonical isomorphism `(ihom (𝟙_ C)).obj X ≅ X` in a Cartesian closed category. -/
noncomputable def ihomTensorUnitIso (X : C) : (ihom (𝟙_ C)).obj X ≅ X :=
  MonoidalClosed.unitIsoSelf X

/-- Unfolding characterization of `ihomTensorUnitIso`. -/
lemma ihomTensorUnitIso_def (X : C) : ihomTensorUnitIso X = MonoidalClosed.unitIsoSelf X := by rfl

/-- Global unit element `𝟙_ C ⟶ \bHom(X^1, X)` currying the canonical singleton projection. -/
noncomputable def ihomUnit (X : C) : 𝟙_ C ⟶ (ihom (∏ᶜ fun _ : Fin 1 ↦ X)).obj X :=
  MonoidalClosed.curry' (Pi.π (fun _ : Fin 1 ↦ X) 0)

/-- Unfolding characterization of `ihomUnit`. -/
lemma ihomUnit_def (X : C) :
    ihomUnit X = MonoidalClosed.curry' (Pi.π (fun _ : Fin 1 ↦ X) 0) := by rfl

/-- Internal-Hom coordinate reindexing `\bHom(X^d, X) ⟶ \bHom(X^{d'}, X)` induced by
precomposition along `CartesianMulticat.piReindex _ e` for `e : Fin d' ≃ Fin d`. -/
noncomputable def ihomReindex (X : C) {d d' : ℕ} (e : Fin d' ≃ Fin d) :
    (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⟶ (ihom (∏ᶜ fun _ : Fin d' ↦ X)).obj X :=
  (MonoidalClosed.pre (CartesianMulticat.piReindex (fun _ : Fin d ↦ X) e)).app X

/-- Unfolding characterization of `ihomReindex`. -/
lemma ihomReindex_def (X : C) {d d' : ℕ} (e : Fin d' ≃ Fin d) :
    ihomReindex X e =
      (MonoidalClosed.pre (CartesianMulticat.piReindex (fun _ : Fin d ↦ X) e)).app X := by rfl

/-- Evaluating `ihomReindex X e` on a curried morphism `curry' f` precomposes `f` with
`CartesianMulticat.piReindex _ e`. -/
@[reassoc]
theorem curry'_comp_ihomReindex (X : C) {d d' : ℕ} (e : Fin d' ≃ Fin d)
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    MonoidalClosed.curry' f ≫ ihomReindex X e =
      MonoidalClosed.curry' (CartesianMulticat.piReindex (fun _ : Fin d ↦ X) e ≫ f) := by
  apply MonoidalClosed.uncurry'_injective
  rw [MonoidalClosed.uncurry'_curry']
  dsimp only [MonoidalClosed.uncurry', ihomReindex, MonoidalClosed.curry']
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

private noncomputable def sliceBlockHom (X : C) (d e : ℕ) (i : Fin d) :
    (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) ⟶ ∏ᶜ fun _ : Fin e ↦ X :=
  Pi.lift fun m : Fin e ↦
    Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩

private noncomputable def ihomGraftInternal (X : C) (d e : ℕ) (i : Fin d) :
    (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) ⊗
      ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⊗ (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X) ⟶
    ∏ᶜ fun _ : Fin d ↦ X :=
  let Pde := ∏ᶜ fun _ : Fin (d + e - 1) ↦ X
  let Pe := ∏ᶜ fun _ : Fin e ↦ X
  let Hd := (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X
  let He := (ihom Pe).obj X
  let evInner : Pde ⊗ (Hd ⊗ He) ⟶ X :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst Pde (Hd ⊗ He) ≫ sliceBlockHom X d e i)
      (CartesianMonoidalCategory.snd Pde (Hd ⊗ He) ≫ CartesianMonoidalCategory.snd Hd He) ≫
      (ihom.ev Pe).app X
  Pi.lift fun j : Fin d ↦
    if hj : j = i then evInner
    else if hlt : j < i then
      CartesianMonoidalCategory.fst Pde (Hd ⊗ He) ≫
        Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1, by have := i.isLt; omega⟩
    else
      CartesianMonoidalCategory.fst Pde (Hd ⊗ He) ≫
        Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1 + e - 1, by
          have : i.1 < j.1 := Fin.lt_def.mp ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)
          have := j.isLt; omega⟩

/-- Uncurried evaluation morphism for internal partial composition on `ihom`. -/
noncomputable def ihomPartialCompTranspose (X : C) (d e : ℕ) (i : Fin d) :
    (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) ⊗
      ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⊗ (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X) ⟶ X :=
  CartesianMonoidalCategory.lift (ihomGraftInternal X d e i)
    (CartesianMonoidalCategory.snd (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) _ ≫
      CartesianMonoidalCategory.fst ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X)
        ((ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X)) ≫
    (ihom.ev (∏ᶜ fun _ : Fin d ↦ X)).app X

/-- Internal partial composition morphism on internal-Hom objects in a Cartesian closed category. -/
noncomputable def ihomPartialComp (X : C) (d e : ℕ) (i : Fin d) :
    (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ⊗ (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X ⟶
      (ihom (∏ᶜ fun _ : Fin (d + e - 1) ↦ X)).obj X :=
  MonoidalClosed.curry (ihomPartialCompTranspose X d e i)

/-- Unfolding characterization of `ihomPartialComp`. -/
lemma ihomPartialComp_def (X : C) (d e : ℕ) (i : Fin d) :
    ihomPartialComp X d e i = MonoidalClosed.curry (ihomPartialCompTranspose X d e i) := by rfl

private lemma lift_toUnit_curry'_comp_ev {A B Y : C} (h : A ⟶ B) (k : B ⟶ Y) :
    CartesianMonoidalCategory.lift h
      (CartesianMonoidalCategory.toUnit A ≫ MonoidalClosed.curry' k) ≫
      (ihom.ev B).app Y = h ≫ k := by
  have hl : CartesianMonoidalCategory.lift h
      (CartesianMonoidalCategory.toUnit A ≫ MonoidalClosed.curry' k) =
      h ≫ (ρ_ B).inv ≫ B ◁ MonoidalClosed.curry' k := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rw [← Category.assoc (ρ_ B).inv, CartesianMonoidalCategory.rightUnitor_inv_snd,
        CartesianMonoidalCategory.comp_toUnit_assoc]
  rw [hl, Category.assoc, Category.assoc, MonoidalClosed.whiskerLeft_curry'_ihom_ev_app,
    Iso.inv_hom_id_assoc]

private lemma comp_ihomGraftInternal (X : C) {d e : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    ((ρ_ (∏ᶜ fun _ : Fin (d + e - 1) ↦ X)).inv ≫
      (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) ◁
        CartesianMonoidalCategory.lift (MonoidalClosed.curry' f) (MonoidalClosed.curry' g)) ≫
      ihomGraftInternal X d e i = graftProdHom X d e i g := by
  let Pde := ∏ᶜ fun _ : Fin (d + e - 1) ↦ X
  let Hd := (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X
  let He := (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X
  let pair := CartesianMonoidalCategory.lift (MonoidalClosed.curry' f) (MonoidalClosed.curry' g)
  have hsnd2 : ((ρ_ Pde).inv ≫ Pde ◁ pair) ≫
      (CartesianMonoidalCategory.snd Pde (Hd ⊗ He) ≫ CartesianMonoidalCategory.snd Hd He) =
      CartesianMonoidalCategory.toUnit Pde ≫ MonoidalClosed.curry' g := by
    rw [Category.assoc, ← Category.assoc (Pde ◁ pair), CartesianMonoidalCategory.whiskerLeft_snd,
      Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc (ρ_ Pde).inv,
      CartesianMonoidalCategory.rightUnitor_inv_snd]
  apply Pi.hom_ext; intro j
  dsimp only [ihomGraftInternal]
  rw [Category.assoc, Pi.lift_comp_π]
  by_cases hj : j = i
  · subst hj; simp only [↓reduceDIte]
    rw [graftProdHom_comp_π_self, ← Category.assoc ((ρ_ Pde).inv ≫ Pde ◁ pair),
      CartesianMonoidalCategory.comp_lift, hsnd2]
    have hslice : ((ρ_ Pde).inv ≫ Pde ◁ pair) ≫
        (CartesianMonoidalCategory.fst Pde (Hd ⊗ He) ≫ sliceBlockHom X d e j) =
        sliceBlockHom X d e j := by
      rw [Category.assoc, ← Category.assoc (Pde ◁ pair),
        CartesianMonoidalCategory.whiskerLeft_fst, ← Category.assoc,
        CartesianMonoidalCategory.rightUnitor_inv_fst, Category.id_comp]
    rw [hslice, lift_toUnit_curry'_comp_ev]; rfl
  · by_cases hlt : j < i
    · simp only [hj, ↓reduceDIte, hlt]
      rw [graftProdHom_comp_π_of_lt X d e hlt g, Category.assoc,
        ← Category.assoc (Pde ◁ pair), CartesianMonoidalCategory.whiskerLeft_fst,
        ← Category.assoc, CartesianMonoidalCategory.rightUnitor_inv_fst, Category.id_comp]
    · have hgt : i < j := (Fin.lt_or_lt_of_ne hj).resolve_left hlt
      simp only [hj, ↓reduceDIte, hlt]
      rw [graftProdHom_comp_π_of_gt X d e hgt g, Category.assoc,
        ← Category.assoc (Pde ◁ pair), CartesianMonoidalCategory.whiskerLeft_fst,
        ← Category.assoc, CartesianMonoidalCategory.rightUnitor_inv_fst, Category.id_comp]

/-- Evaluating `ihomPartialComp X d e i` on curried global points `curry' f` and `curry' g`
produces `curry' (cartesianPartialCompFin X f i g)`. -/
@[reassoc]
theorem lift_curry'_comp_ihomPartialComp (X : C) {d e : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    CartesianMonoidalCategory.lift (MonoidalClosed.curry' f) (MonoidalClosed.curry' g) ≫
        ihomPartialComp X d e i =
      MonoidalClosed.curry' (cartesianPartialCompFin X f i g) := by
  apply MonoidalClosed.uncurry'_injective
  rw [MonoidalClosed.uncurry'_curry']
  dsimp only [MonoidalClosed.uncurry', ihomPartialComp]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let Pde := ∏ᶜ fun _ : Fin (d + e - 1) ↦ X
  let Hd := (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X
  let He := (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X
  let pair := CartesianMonoidalCategory.lift (MonoidalClosed.curry' f) (MonoidalClosed.curry' g)
  have hsnd1 : ((ρ_ Pde).inv ≫ Pde ◁ pair) ≫
      (CartesianMonoidalCategory.snd Pde (Hd ⊗ He) ≫ CartesianMonoidalCategory.fst Hd He) =
      CartesianMonoidalCategory.toUnit Pde ≫ MonoidalClosed.curry' f := by
    rw [Category.assoc, ← Category.assoc (Pde ◁ pair), CartesianMonoidalCategory.whiskerLeft_snd,
      Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc (ρ_ Pde).inv,
      CartesianMonoidalCategory.rightUnitor_inv_snd]
  dsimp only [ihomPartialCompTranspose]
  rw [← Category.assoc ((ρ_ Pde).inv), ← Category.assoc ((ρ_ Pde).inv ≫ Pde ◁ pair),
    CartesianMonoidalCategory.comp_lift, hsnd1, comp_ihomGraftInternal,
    lift_toUnit_curry'_comp_ev, cartesianPartialCompFin_def]

end BasicInternalHomOps

/-! ### 2. Internal positive-arity operads, suboperads, and `ihomEndOperad` -/

section InternalPosOperadDef

/-- Positive partial-composition arity `d + e - 1`. -/
@[expose] def pnatPartialArity (d e : ℕ+) : ℕ+ :=
  ⟨(d : ℕ) + (e : ℕ) - 1, by have := d.pos; have := e.pos; omega⟩

/-- Value of `(pnatPartialArity d e : ℕ)`. -/
@[simp]
lemma pnatPartialArity_coe (d e : ℕ+) :
    ((pnatPartialArity d e : ℕ+) : ℕ) = (d : ℕ) + (e : ℕ) - 1 := rfl

/-- Grafting slot `j : Fin e` inside `Fin (pnatPartialArity d e)` at position `i : Fin d`. -/
@[expose] def pnatPartialSlotInr {d e : ℕ+} (i : Fin d) (j : Fin e) :
    Fin (pnatPartialArity d e) :=
  Fin.cast (pnatPartialArity_coe d e).symm
    ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr j))

/-- Remaining outer slot `i₂ ≠ i₁` inside `Fin (pnatPartialArity d e)` after grafting at `i₁`. -/
@[expose] def pnatPartialSlotInl {d e : ℕ+} {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    Fin (pnatPartialArity d e) :=
  Fin.cast (pnatPartialArity_coe d e).symm
    ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i₁).symm (.inl ⟨i₂, hne.symm⟩))

@[simp]
private lemma pnatPartialSlotInr_cast {d e : ℕ+} (i : Fin d) (j : Fin e) :
    Fin.cast (pnatPartialArity_coe d e) (pnatPartialSlotInr i j) =
      (finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr j) := by
  ext; rfl

@[simp]
private lemma pnatPartialSlotInl_cast {d e : ℕ+} {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    Fin.cast (pnatPartialArity_coe d e) (pnatPartialSlotInl (e := e) hne) =
      (finGraftIndexEquiv (d : ℕ) (e : ℕ) i₁).symm (.inl ⟨i₂, hne.symm⟩) := by
  ext; rfl

section CartesianHelpers

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C]

/-- Canonical factor-swapping morphism `A ⊗ B ⟶ B ⊗ A` in a Cartesian monoidal category. -/
noncomputable def prodSwap (A B : C) : A ⊗ B ⟶ B ⊗ A :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.snd A B) (CartesianMonoidalCategory.fst A B)

/-- First projection after `prodSwap A B` equals `snd A B`. -/
@[reassoc (attr := simp)]
lemma prodSwap_fst (A B : C) :
    prodSwap A B ≫ CartesianMonoidalCategory.fst B A = CartesianMonoidalCategory.snd A B :=
  CartesianMonoidalCategory.lift_fst _ _

/-- Second projection after `prodSwap A B` equals `fst A B`. -/
@[reassoc (attr := simp)]
lemma prodSwap_snd (A B : C) :
    prodSwap A B ≫ CartesianMonoidalCategory.snd B A = CartesianMonoidalCategory.fst A B :=
  CartesianMonoidalCategory.lift_snd _ _

/-- Swapping factors twice recovers the identity on `A ⊗ B`. -/
@[reassoc (attr := simp)]
theorem prodSwap_prodSwap (A B : C) : prodSwap A B ≫ prodSwap B A = 𝟙 (A ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Postcomposing `CartesianMonoidalCategory.lift f g` with `prodSwap` swaps the components. -/
@[reassoc (attr := simp)]
theorem prodSwap_lift {T A B : C} (f : T ⟶ A) (g : T ⟶ B) :
    CartesianMonoidalCategory.lift f g ≫ prodSwap A B = CartesianMonoidalCategory.lift g f := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Naturality of `prodSwap` under `f ⊗ₘ g`. -/
@[reassoc]
lemma tensorHom_comp_prodSwap {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ prodSwap A' B' = prodSwap A B ≫ (g ⊗ₘ f) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

end CartesianHelpers

/-- Canonical left-unitality equivalence `Fin (pnatPartialArity 1 e) ≃ Fin e`. -/
def pnatLeftUnitEquiv (e : ℕ+) : Fin (pnatPartialArity 1 e) ≃ Fin e :=
  finCongr (by rw [pnatPartialArity_coe]; change 1 + (e : ℕ) - 1 = (e : ℕ); omega)

/-- Canonical right-unitality equivalence `Fin (pnatPartialArity d 1) ≃ Fin d`. -/
def pnatRightUnitEquiv (d : ℕ+) : Fin (pnatPartialArity d 1) ≃ Fin d :=
  finCongr (by rw [pnatPartialArity_coe]; change (d : ℕ) + 1 - 1 = (d : ℕ); omega)

/-- Canonical simultaneous equivariance equivalence for finite-arity grafting, built from
`finGraftIndexEquiv` and `Operad.graftReindex`. -/
def pnatGraftReindexEquiv {d d' e e' : ℕ+} (σ : Fin d' ≃ Fin d) {i' : Fin d'} {i : Fin d}
    (hσ : σ i' = i) (τ : Fin e' ≃ Fin e) :
    Fin (pnatPartialArity d' e') ≃ Fin (pnatPartialArity d e) :=
  (((finCongr (pnatPartialArity_coe d' e')).trans
      (finGraftIndexEquiv (d' : ℕ) (e' : ℕ) i')).trans
    (Operad.graftReindex σ hσ τ)).trans
    ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm.trans
      (finCongr (pnatPartialArity_coe d e).symm))

/-- Canonical sequential associativity equivalence for finite-arity grafting, built from
`finGraftIndexEquiv`, `Operad.graftReindex`, and `Operad.graftAssocEquiv`. -/
def pnatGraftAssocEquiv (d e k : ℕ+) (i : Fin d) (j : Fin e) :
    Fin (pnatPartialArity (pnatPartialArity d e) k) ≃
      Fin (pnatPartialArity d (pnatPartialArity e k)) :=
  (((((finCongr (pnatPartialArity_coe (pnatPartialArity d e) k)).trans
      (finGraftIndexEquiv ((pnatPartialArity d e : ℕ+) : ℕ) (k : ℕ)
        (pnatPartialSlotInr i j))).trans
      (Operad.graftReindex
        ((finCongr (pnatPartialArity_coe d e)).trans (finGraftIndexEquiv (d : ℕ) (e : ℕ) i))
        (by rw [Equiv.trans_apply, finCongr_apply, pnatPartialSlotInr_cast, Equiv.apply_symm_apply])
        (Equiv.refl (Fin k)))).trans
      (Operad.graftAssocEquiv (Fin d) i (Fin e) j (Fin k))).trans
      (Operad.graftReindex (Equiv.refl (Fin d)) rfl
        ((finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm.trans
          (finCongr (pnatPartialArity_coe e k).symm)))).trans
    ((finGraftIndexEquiv (d : ℕ) ((pnatPartialArity e k : ℕ+) : ℕ) i).symm.trans
      (finCongr (pnatPartialArity_coe d (pnatPartialArity e k)).symm))

/-- Canonical parallel commutativity equivalence for finite-arity grafting at distinct slots
`i₁ ≠ i₂`, built from `finGraftIndexEquiv`, `Operad.graftReindex`, and `Operad.graftCommEquiv`. -/
def pnatGraftCommEquiv {d e₁ e₂ : ℕ+} {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    Fin (pnatPartialArity (pnatPartialArity d e₁) e₂) ≃
      Fin (pnatPartialArity (pnatPartialArity d e₂) e₁) :=
  (((((finCongr (pnatPartialArity_coe (pnatPartialArity d e₁) e₂)).trans
      (finGraftIndexEquiv ((pnatPartialArity d e₁ : ℕ+) : ℕ) (e₂ : ℕ)
        (pnatPartialSlotInl hne))).trans
      (Operad.graftReindex
        ((finCongr (pnatPartialArity_coe d e₁)).trans (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁))
        (by rw [Equiv.trans_apply, finCongr_apply, pnatPartialSlotInl_cast, Equiv.apply_symm_apply])
        (Equiv.refl (Fin e₂)))).trans
      (Operad.graftCommEquiv hne (Fin e₁) (Fin e₂))).trans
      (Operad.graftReindex
        ((finCongr (pnatPartialArity_coe d e₂)).trans (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂))
        (by rw [Equiv.trans_apply, finCongr_apply, pnatPartialSlotInl_cast, Equiv.apply_symm_apply])
        (Equiv.refl (Fin e₁))).symm).trans
    ((finGraftIndexEquiv ((pnatPartialArity d e₂ : ℕ+) : ℕ) (e₁ : ℕ)
        (pnatPartialSlotInl hne.symm)).symm.trans
      (finCongr (pnatPartialArity_coe (pnatPartialArity d e₂) e₁).symm))

/-- An internal positive-arity symmetric operad in a Cartesian monoidal category `C`, specified
by objects `obj d` for `d : ℕ+`, unit `𝟙_ C ⟶ obj 1`, contravariant reindexing, and
slotwise partial composition. -/
structure InternalPosOperad (C : Type u) [Category.{v, u} C] [CartesianMonoidalCategory C] where
  /-- Object of `d`-ary operations for `d : ℕ+`. -/
  obj : ℕ+ → C
  /-- Unary identity operation `𝟙_ C ⟶ obj 1`. -/
  unit : 𝟙_ C ⟶ obj 1
  /-- Contravariant reindexing along `Fin d' ≃ Fin d`. -/
  reindex : ∀ {d d' : ℕ+}, (Fin d' ≃ Fin d) → (obj d ⟶ obj d')
  /-- Slotwise internal partial composition `obj d ⊗ obj e ⟶ obj (d + e - 1)`. -/
  partialComp : ∀ (d e : ℕ+) (_i : Fin d), obj d ⊗ obj e ⟶ obj (pnatPartialArity d e)
  /-- Reindexing along the identity equivalence is the identity morphism. -/
  reindex_refl : ∀ (d : ℕ+), reindex (Equiv.refl (Fin d)) = 𝟙 (obj d)
  /-- Reindexing composes contravariantly. -/
  reindex_trans : ∀ {d₁ d₂ d₃ : ℕ+} (e₁ : Fin d₁ ≃ Fin d₂) (e₂ : Fin d₂ ≃ Fin d₃),
    reindex (e₁.trans e₂) = reindex e₂ ≫ reindex e₁
  /-- Left partial unitality. -/
  partialComp_unit_left : ∀ (e : ℕ+),
    (λ_ (obj e)).inv ≫ (unit ▷ obj e) ≫ partialComp 1 e 0 = reindex (pnatLeftUnitEquiv e)
  /-- Right partial unitality. -/
  partialComp_unit_right : ∀ (d : ℕ+) (i : Fin d),
    (ρ_ (obj d)).inv ≫ (obj d ◁ unit) ≫ partialComp d 1 i = reindex (pnatRightUnitEquiv d)
  /-- Simultaneous equivariance of partial composition under reindexing. -/
  partialComp_reindex : ∀ {d d' e e' : ℕ+} (σ : Fin d' ≃ Fin d) {i' : Fin d'} {i : Fin d}
    (hσ : σ i' = i) (τ : Fin e' ≃ Fin e),
    (reindex σ ⊗ₘ reindex τ) ≫ partialComp d' e' i' =
      partialComp d e i ≫ reindex (pnatGraftReindexEquiv σ hσ τ)
  /-- Sequential associativity of partial composition. -/
  partialComp_assoc : ∀ (d e k : ℕ+) (i : Fin d) (j : Fin e),
    (partialComp d e i ▷ obj k) ≫
        partialComp (pnatPartialArity d e) k (pnatPartialSlotInr i j) =
      (α_ (obj d) (obj e) (obj k)).hom ≫ (obj d ◁ partialComp e k j) ≫
        partialComp d (pnatPartialArity e k) i ≫ reindex (pnatGraftAssocEquiv d e k i j)
  /-- Parallel commutativity of partial composition at distinct outer slots `i₁ ≠ i₂`. -/
  partialComp_comm : ∀ (d e₁ e₂ : ℕ+) {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂),
    (partialComp d e₁ i₁ ▷ obj e₂) ≫
        partialComp (pnatPartialArity d e₁) e₂ (pnatPartialSlotInl hne) =
      (α_ (obj d) (obj e₁) (obj e₂)).hom ≫
        (obj d ◁ prodSwap (obj e₁) (obj e₂)) ≫
        (α_ (obj d) (obj e₂) (obj e₁)).inv ≫
        (partialComp d e₂ i₂ ▷ obj e₁) ≫
        partialComp (pnatPartialArity d e₂) e₁ (pnatPartialSlotInl hne.symm) ≫
        reindex (pnatGraftCommEquiv hne)

attribute [scoped simp] InternalPosOperad.reindex_refl

namespace InternalPosOperad

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C]

/-- Morphism of internal positive-arity operads in `C`. -/
@[ext]
structure Hom (O₁ O₂ : InternalPosOperad C) : Type (max 0 v) where
  /-- Component morphisms `O₁.obj d ⟶ O₂.obj d` for each positive arity `d : ℕ+`. -/
  app : ∀ d : ℕ+, O₁.obj d ⟶ O₂.obj d
  /-- Compatibility with the operadic unit. -/
  map_unit : O₁.unit ≫ app 1 = O₂.unit := by cat_disch
  /-- Compatibility with coordinate reindexing. -/
  map_reindex : ∀ {d d' : ℕ+} (e : Fin d' ≃ Fin d),
    O₁.reindex e ≫ app d' = app d ≫ O₂.reindex e := by cat_disch
  /-- Compatibility with internal partial composition. -/
  map_partialComp : ∀ (d e : ℕ+) (i : Fin d),
    (app d ⊗ₘ app e) ≫ O₂.partialComp d e i =
      O₁.partialComp d e i ≫ app (pnatPartialArity d e) := by cat_disch

attribute [reassoc (attr := simp)] Hom.map_unit Hom.map_reindex Hom.map_partialComp

/-- Category structure on internal positive-arity operads in `C`. -/
instance instCategory : Category.{v} (InternalPosOperad C) where
  Hom := Hom
  id O :=
    { app := fun d ↦ 𝟙 (O.obj d)
      map_unit := by simp
      map_reindex := fun _ ↦ by simp
      map_partialComp := fun _ _ _ ↦ by simp }
  comp f g :=
    { app := fun d ↦ f.app d ≫ g.app d
      map_unit := by rw [← Category.assoc, f.map_unit, g.map_unit]
      map_reindex := fun e ↦ by
        rw [← Category.assoc, f.map_reindex, Category.assoc, g.map_reindex, Category.assoc]
      map_partialComp := fun d e i ↦ by
        rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc, g.map_partialComp,
          ← Category.assoc, f.map_partialComp, Category.assoc] }
  id_comp f := by apply Hom.ext; funext d; simp
  comp_id f := by apply Hom.ext; funext d; simp
  assoc f g h := by apply Hom.ext; funext d; simp

/-- Component evaluation of the identity morphism `𝟙 O`. -/
@[simp]
lemma id_app (O : InternalPosOperad C) (d : ℕ+) : Hom.app (𝟙 O) d = 𝟙 (O.obj d) := by rfl

/-- Component evaluation of a composite morphism `f ≫ g`. -/
@[simp]
lemma comp_app {O₁ O₂ O₃ : InternalPosOperad C} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃) (d : ℕ+) :
    (f ≫ g).app d = f.app d ≫ g.app d := by rfl

end InternalPosOperad

/-- An internal positive-arity suboperad of `O : InternalPosOperad C`, consisting of monomorphic
subobjects `incl d : subObj d ⟶ O.obj d` together with lifted unit, reindexing, and partial
composition morphisms. -/
structure InternalPosSuboperad {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C]
    (O : InternalPosOperad C) : Type (max u v) where
  /-- Subobject in each positive arity `d : ℕ+`. -/
  subObj : ℕ+ → C
  /-- Monomorphic inclusion `subObj d ⟶ O.obj d`. -/
  incl : ∀ d : ℕ+, subObj d ⟶ O.obj d
  /-- Each inclusion `incl d` is a monomorphism. -/
  mono_incl : ∀ d : ℕ+, Mono (incl d)
  /-- Lifted unit `𝟙_ C ⟶ subObj 1`. -/
  unitLift : 𝟙_ C ⟶ subObj 1
  /-- Compatibility of `unitLift` with `incl 1` and `O.unit`. -/
  unitLift_comp : unitLift ≫ incl 1 = O.unit
  /-- Lifted reindexing `subObj d ⟶ subObj d'`. -/
  reindexLift : ∀ {d d' : ℕ+}, (Fin d' ≃ Fin d) → (subObj d ⟶ subObj d')
  /-- Compatibility of `reindexLift` with `incl` and `O.reindex`. -/
  reindexLift_comp : ∀ {d d' : ℕ+} (e : Fin d' ≃ Fin d),
    reindexLift e ≫ incl d' = incl d ≫ O.reindex e
  /-- Lifted partial composition `subObj d ⊗ subObj e ⟶ subObj (pnatPartialArity d e)`. -/
  partialCompLift : ∀ (d e : ℕ+) (_i : Fin d),
    subObj d ⊗ subObj e ⟶ subObj (pnatPartialArity d e)
  /-- Compatibility of `partialCompLift` with `incl` and `O.partialComp`. -/
  partialCompLift_comp : ∀ (d e : ℕ+) (i : Fin d),
    partialCompLift d e i ≫ incl (pnatPartialArity d e) =
      (incl d ⊗ₘ incl e) ≫ O.partialComp d e i

attribute [scoped instance] InternalPosSuboperad.mono_incl
attribute [reassoc (attr := simp)] InternalPosSuboperad.unitLift_comp
  InternalPosSuboperad.reindexLift_comp InternalPosSuboperad.partialCompLift_comp

namespace InternalPosSuboperad

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] {O : InternalPosOperad C}

theorem toOperad_reindex_refl (S : InternalPosSuboperad O) (d : ℕ+) :
    S.reindexLift (Equiv.refl (Fin d)) = 𝟙 (S.subObj d) := by
  rw [← cancel_mono (S.incl d), S.reindexLift_comp, O.reindex_refl, Category.comp_id,
    Category.id_comp]

theorem toOperad_reindex_trans (S : InternalPosSuboperad O) {d₁ d₂ d₃ : ℕ+}
    (e₁ : Fin d₁ ≃ Fin d₂) (e₂ : Fin d₂ ≃ Fin d₃) :
    S.reindexLift (e₁.trans e₂) = S.reindexLift e₂ ≫ S.reindexLift e₁ := by
  rw [← cancel_mono (S.incl d₁), S.reindexLift_comp, Category.assoc, S.reindexLift_comp,
    S.reindexLift_comp_assoc, O.reindex_trans]

theorem toOperad_partialComp_unit_left (S : InternalPosSuboperad O) (e : ℕ+) :
    (λ_ (S.subObj e)).inv ≫ (S.unitLift ▷ S.subObj e) ≫ S.partialCompLift 1 e 0 =
      S.reindexLift (pnatLeftUnitEquiv e) := by
  rw [← cancel_mono (S.incl (pnatPartialArity 1 e)), Category.assoc, Category.assoc,
    S.partialCompLift_comp, S.reindexLift_comp, ← Category.assoc (S.unitLift ▷ _),
    MonoidalCategory.whiskerRight_comp_tensorHom, S.unitLift_comp,
    MonoidalCategory.leftUnitor_inv_comp_tensorHom_assoc, O.partialComp_unit_left]

theorem toOperad_partialComp_unit_right (S : InternalPosSuboperad O)
    (d : ℕ+) (i : Fin d) :
    (ρ_ (S.subObj d)).inv ≫ (S.subObj d ◁ S.unitLift) ≫ S.partialCompLift d 1 i =
      S.reindexLift (pnatRightUnitEquiv d) := by
  rw [← cancel_mono (S.incl (pnatPartialArity d 1)), Category.assoc, Category.assoc,
    S.partialCompLift_comp, S.reindexLift_comp, ← Category.assoc (S.subObj d ◁ _),
    MonoidalCategory.whiskerLeft_comp_tensorHom, S.unitLift_comp,
    MonoidalCategory.rightUnitor_inv_comp_tensorHom_assoc, O.partialComp_unit_right]

theorem toOperad_partialComp_reindex (S : InternalPosSuboperad O)
    {d d' e e' : ℕ+} (σ : Fin d' ≃ Fin d) {i' : Fin d'} {i : Fin d} (hσ : σ i' = i)
    (τ : Fin e' ≃ Fin e) :
    (S.reindexLift σ ⊗ₘ S.reindexLift τ) ≫ S.partialCompLift d' e' i' =
      S.partialCompLift d e i ≫ S.reindexLift (pnatGraftReindexEquiv σ hσ τ) := by
  rw [← cancel_mono (S.incl (pnatPartialArity d' e')), Category.assoc, S.partialCompLift_comp,
    Category.assoc, S.reindexLift_comp, S.partialCompLift_comp_assoc, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, S.reindexLift_comp, S.reindexLift_comp,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, O.partialComp_reindex σ hσ τ]

theorem toOperad_partialComp_assoc (S : InternalPosSuboperad O)
    (d e k : ℕ+) (i : Fin d) (j : Fin e) :
    (S.partialCompLift d e i ▷ S.subObj k) ≫
        S.partialCompLift (pnatPartialArity d e) k (pnatPartialSlotInr i j) =
      (α_ (S.subObj d) (S.subObj e) (S.subObj k)).hom ≫
        (S.subObj d ◁ S.partialCompLift e k j) ≫
        S.partialCompLift d (pnatPartialArity e k) i ≫
        S.reindexLift (pnatGraftAssocEquiv d e k i j) := by
  rw [← cancel_mono (S.incl (pnatPartialArity (pnatPartialArity d e) k))]
  calc ((S.partialCompLift d e i ▷ S.subObj k) ≫
        S.partialCompLift (pnatPartialArity d e) k (pnatPartialSlotInr i j)) ≫
        S.incl (pnatPartialArity (pnatPartialArity d e) k)
    _ = ((S.incl d ⊗ₘ S.incl e) ⊗ₘ S.incl k) ≫
          (O.partialComp d e i ▷ O.obj k) ≫
          O.partialComp (pnatPartialArity d e) k (pnatPartialSlotInr i j) := by
        rw [Category.assoc, S.partialCompLift_comp, ← Category.assoc,
          MonoidalCategory.whiskerRight_comp_tensorHom, S.partialCompLift_comp,
          ← MonoidalCategory.tensorHom_comp_whiskerRight_assoc]
    _ = (α_ (S.subObj d) (S.subObj e) (S.subObj k)).hom ≫
          (S.incl d ⊗ₘ (S.incl e ⊗ₘ S.incl k)) ≫
          (O.obj d ◁ O.partialComp e k j) ≫
          O.partialComp d (pnatPartialArity e k) i ≫
          O.reindex (pnatGraftAssocEquiv d e k i j) := by
        rw [O.partialComp_assoc, MonoidalCategory.associator_naturality_assoc]
    _ = ((α_ (S.subObj d) (S.subObj e) (S.subObj k)).hom ≫
          (S.subObj d ◁ S.partialCompLift e k j) ≫
          S.partialCompLift d (pnatPartialArity e k) i ≫
          S.reindexLift (pnatGraftAssocEquiv d e k i j)) ≫
          S.incl (pnatPartialArity (pnatPartialArity d e) k) := by
        simp only [Category.assoc, S.reindexLift_comp, S.partialCompLift_comp_assoc]
        rw [← Category.assoc (S.subObj d ◁ _), MonoidalCategory.whiskerLeft_comp_tensorHom,
          S.partialCompLift_comp, ← MonoidalCategory.tensorHom_comp_whiskerLeft_assoc]

theorem toOperad_partialComp_comm (S : InternalPosSuboperad O)
    (d e₁ e₂ : ℕ+) {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    (S.partialCompLift d e₁ i₁ ▷ S.subObj e₂) ≫
        S.partialCompLift (pnatPartialArity d e₁) e₂ (pnatPartialSlotInl hne) =
      (α_ (S.subObj d) (S.subObj e₁) (S.subObj e₂)).hom ≫
        (S.subObj d ◁ prodSwap (S.subObj e₁) (S.subObj e₂)) ≫
        (α_ (S.subObj d) (S.subObj e₂) (S.subObj e₁)).inv ≫
        (S.partialCompLift d e₂ i₂ ▷ S.subObj e₁) ≫
        S.partialCompLift (pnatPartialArity d e₂) e₁ (pnatPartialSlotInl hne.symm) ≫
        S.reindexLift (pnatGraftCommEquiv hne) := by
  rw [← cancel_mono (S.incl (pnatPartialArity (pnatPartialArity d e₁) e₂))]
  calc ((S.partialCompLift d e₁ i₁ ▷ S.subObj e₂) ≫
        S.partialCompLift (pnatPartialArity d e₁) e₂ (pnatPartialSlotInl hne)) ≫
        S.incl (pnatPartialArity (pnatPartialArity d e₁) e₂)
    _ = ((S.incl d ⊗ₘ S.incl e₁) ⊗ₘ S.incl e₂) ≫
          (O.partialComp d e₁ i₁ ▷ O.obj e₂) ≫
          O.partialComp (pnatPartialArity d e₁) e₂ (pnatPartialSlotInl hne) := by
        rw [Category.assoc, S.partialCompLift_comp, ← Category.assoc,
          MonoidalCategory.whiskerRight_comp_tensorHom, S.partialCompLift_comp,
          ← MonoidalCategory.tensorHom_comp_whiskerRight_assoc]
    _ = (α_ (S.subObj d) (S.subObj e₁) (S.subObj e₂)).hom ≫
          (S.subObj d ◁ prodSwap (S.subObj e₁) (S.subObj e₂)) ≫
          (α_ (S.subObj d) (S.subObj e₂) (S.subObj e₁)).inv ≫
          ((S.incl d ⊗ₘ S.incl e₂) ⊗ₘ S.incl e₁) ≫
          (O.partialComp d e₂ i₂ ▷ O.obj e₁) ≫
          O.partialComp (pnatPartialArity d e₂) e₁ (pnatPartialSlotInl hne.symm) ≫
          O.reindex (pnatGraftCommEquiv hne) := by
        rw [O.partialComp_comm, MonoidalCategory.associator_naturality_assoc,
          MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_prodSwap,
          ← MonoidalCategory.whiskerLeft_comp_tensorHom_assoc,
          MonoidalCategory.associator_inv_naturality_assoc]
    _ = ((α_ (S.subObj d) (S.subObj e₁) (S.subObj e₂)).hom ≫
          (S.subObj d ◁ prodSwap (S.subObj e₁) (S.subObj e₂)) ≫
          (α_ (S.subObj d) (S.subObj e₂) (S.subObj e₁)).inv ≫
          (S.partialCompLift d e₂ i₂ ▷ S.subObj e₁) ≫
          S.partialCompLift (pnatPartialArity d e₂) e₁ (pnatPartialSlotInl hne.symm) ≫
          S.reindexLift (pnatGraftCommEquiv hne)) ≫
          S.incl (pnatPartialArity (pnatPartialArity d e₁) e₂) := by
        simp only [Category.assoc, S.reindexLift_comp, S.partialCompLift_comp_assoc]
        rw [← Category.assoc (S.partialCompLift _ _ _ ▷ _),
          MonoidalCategory.whiskerRight_comp_tensorHom, S.partialCompLift_comp,
          ← MonoidalCategory.tensorHom_comp_whiskerRight_assoc]

/-- The underlying `InternalPosOperad C` of an `InternalPosSuboperad O`. -/
@[expose] noncomputable def toInternalPosOperad (S : InternalPosSuboperad O) :
    InternalPosOperad C where
  obj := S.subObj
  unit := S.unitLift
  reindex := S.reindexLift
  partialComp := S.partialCompLift
  reindex_refl := toOperad_reindex_refl S
  reindex_trans := toOperad_reindex_trans S
  partialComp_unit_left := toOperad_partialComp_unit_left S
  partialComp_unit_right := toOperad_partialComp_unit_right S
  partialComp_reindex {_ _ _ _} σ {_ _} hσ τ := toOperad_partialComp_reindex S σ hσ τ
  partialComp_assoc := toOperad_partialComp_assoc S
  partialComp_comm d e₁ e₂ {_ _} hne := toOperad_partialComp_comm S d e₁ e₂ hne

@[simp]
lemma toInternalPosOperad_obj (S : InternalPosSuboperad O) (d : ℕ+) :
    S.toInternalPosOperad.obj d = S.subObj d := by rfl

@[simp]
lemma toInternalPosOperad_unit (S : InternalPosSuboperad O) :
    S.toInternalPosOperad.unit = S.unitLift := by rfl

@[simp]
lemma toInternalPosOperad_reindex (S : InternalPosSuboperad O) {d d' : ℕ+} (e : Fin d' ≃ Fin d) :
    S.toInternalPosOperad.reindex e = S.reindexLift e := by rfl

@[simp]
lemma toInternalPosOperad_partialComp (S : InternalPosSuboperad O) (d e : ℕ+) (i : Fin d) :
    S.toInternalPosOperad.partialComp d e i = S.partialCompLift d e i := by rfl

/-- Canonical inclusion morphism `S.toInternalPosOperad ⟶ O`. -/
@[expose] noncomputable def subtype (S : InternalPosSuboperad O) : S.toInternalPosOperad ⟶ O where
  app := S.incl
  map_unit := S.unitLift_comp
  map_reindex := S.reindexLift_comp
  map_partialComp d e i := (S.partialCompLift_comp d e i).symm

/-- `S.subtype` is a monomorphism in `InternalPosOperad C`. -/
instance instMonoSubtype (S : InternalPosSuboperad O) : Mono S.subtype where
  right_cancellation _ _ h := InternalPosOperad.Hom.ext (funext fun d ↦
    (cancel_mono (S.incl d)).mp (congrArg (fun φ ↦ φ.app d) h))

end InternalPosSuboperad

end InternalPosOperadDef

section IhomEndOperad

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C] [MonoidalClosed C]

private lemma uncurry_eq_lift_ev {Q Z Y : C} (k : Z ⟶ (ihom Q).obj Y) :
    MonoidalClosed.uncurry k =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst Q Z)
        (CartesianMonoidalCategory.snd Q Z ≫ k) ≫ (ihom.ev Q).app Y := by
  have h : Q ◁ k = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst Q Z)
      (CartesianMonoidalCategory.snd Q Z ≫ k) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [MonoidalClosed.uncurry_eq, h]

private lemma lift_comp_whiskerLeft_ihom_ev {W Q Z Y : C} (a : W ⟶ Q) (f : W ⟶ Z)
    (g : Z ⟶ (ihom Q).obj Y) :
    CartesianMonoidalCategory.lift a (f ≫ g) ≫ (ihom.ev Q).app Y =
      CartesianMonoidalCategory.lift a f ≫ MonoidalClosed.uncurry g := by
  have hl : CartesianMonoidalCategory.lift a (f ≫ g) =
      CartesianMonoidalCategory.lift a f ≫ (Q ◁ g) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hl, Category.assoc, ← MonoidalClosed.uncurry_eq]

private lemma lift_comp_ihomReindex_ev {W Y : C} {d d' : ℕ} (e : Fin d' ≃ Fin d)
    (a : W ⟶ ∏ᶜ fun _ : Fin d' ↦ Y) (f : W ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ Y)).obj Y) :
    CartesianMonoidalCategory.lift a (f ≫ ihomReindex Y e) ≫
        (ihom.ev (∏ᶜ fun _ : Fin d' ↦ Y)).app Y =
      CartesianMonoidalCategory.lift
          (a ≫ CartesianMulticat.piReindex (fun _ : Fin d ↦ Y) e) f ≫
        (ihom.ev (∏ᶜ fun _ : Fin d ↦ Y)).app Y := by
  have hl : CartesianMonoidalCategory.lift a (f ≫ ihomReindex Y e) =
      CartesianMonoidalCategory.lift a f ≫ ((∏ᶜ fun _ : Fin d' ↦ Y) ◁ ihomReindex Y e) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hl2 : CartesianMonoidalCategory.lift a f ≫
      (CartesianMulticat.piReindex (fun _ : Fin d ↦ Y) e ▷ _) =
      CartesianMonoidalCategory.lift
        (a ≫ CartesianMulticat.piReindex (fun _ : Fin d ↦ Y) e) f := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hl, Category.assoc, ihomReindex_def, MonoidalClosed.id_tensor_pre_app_comp_ev,
    ← Category.assoc, hl2]

private lemma lift_toUnit_ihomUnit_ev {W Y : C} (a : W ⟶ ∏ᶜ fun _ : Fin 1 ↦ Y)
    (u : W ⟶ 𝟙_ C) :
    CartesianMonoidalCategory.lift a (u ≫ ihomUnit Y) ≫
        (ihom.ev (∏ᶜ fun _ : Fin 1 ↦ Y)).app Y =
      a ≫ Pi.π (fun _ : Fin 1 ↦ Y) 0 := by
  have hu : u = CartesianMonoidalCategory.toUnit W := CartesianMonoidalCategory.toUnit_unique _ _
  rw [hu, ihomUnit_def, lift_toUnit_curry'_comp_ev]

private lemma lift_comp_ihomPartialComp_ev {W Y : C} (d e : ℕ) (i : Fin d)
    (a : W ⟶ ∏ᶜ fun _ : Fin (d + e - 1) ↦ Y)
    (b : W ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ Y)).obj Y)
    (c : W ⟶ (ihom (∏ᶜ fun _ : Fin e ↦ Y)).obj Y) :
    CartesianMonoidalCategory.lift a
        (CartesianMonoidalCategory.lift b c ≫ ihomPartialComp Y d e i) ≫
        (ihom.ev (∏ᶜ fun _ : Fin (d + e - 1) ↦ Y)).app Y =
      CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c) ≫
            ihomGraftInternal Y d e i) b ≫
        (ihom.ev (∏ᶜ fun _ : Fin d ↦ Y)).app Y := by
  rw [ihomPartialComp_def, lift_comp_whiskerLeft_ihom_ev, MonoidalClosed.uncurry_curry]
  dsimp only [ihomPartialCompTranspose]
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift,
    ← Category.assoc _ (CartesianMonoidalCategory.snd _ _), CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.lift_fst]

private lemma lift_ihomGraftInternal_self {W Y : C} (d e : ℕ) (i : Fin d)
    (a : W ⟶ ∏ᶜ fun _ : Fin (d + e - 1) ↦ Y)
    (b : W ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ Y)).obj Y ⊗ (ihom (∏ᶜ fun _ : Fin e ↦ Y)).obj Y) :
    CartesianMonoidalCategory.lift a b ≫ ihomGraftInternal Y d e i ≫ Pi.π (fun _ : Fin d ↦ Y) i =
      CartesianMonoidalCategory.lift (a ≫ sliceBlockHom Y d e i)
          (b ≫ CartesianMonoidalCategory.snd _ _) ≫
        (ihom.ev (∏ᶜ fun _ : Fin e ↦ Y)).app Y := by
  dsimp only [ihomGraftInternal]
  rw [Pi.lift_comp_π, dite_eq_left rfl, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
  simp

private lemma lift_ihomGraftInternal_ne {W Y : C} (d e : ℕ) {u i : Fin d} (hne : u ≠ i)
    (a : W ⟶ ∏ᶜ fun _ : Fin (d + e - 1) ↦ Y)
    (b : W ⟶ (ihom (∏ᶜ fun _ : Fin d ↦ Y)).obj Y ⊗ (ihom (∏ᶜ fun _ : Fin e ↦ Y)).obj Y) :
    CartesianMonoidalCategory.lift a b ≫ ihomGraftInternal Y d e i ≫ Pi.π (fun _ : Fin d ↦ Y) u =
      a ≫ Pi.π (fun _ : Fin (d + e - 1) ↦ Y)
        ((finGraftIndexEquiv d e i).symm (.inl ⟨u, hne⟩)) := by
  dsimp only [ihomGraftInternal]
  rw [Pi.lift_comp_π, dite_eq_right hne]
  by_cases hlt : u < i
  · simp [hlt, finGraftIndexEquiv_symm_inl_of_lt hlt]
  · have hgt : i < u := (Fin.lt_or_lt_of_ne hne).resolve_left hlt
    simp [hlt, finGraftIndexEquiv_symm_inl_of_gt hgt]

theorem ihomEndOperad_reindex_refl (X : C) (d : ℕ+) :
    ihomReindex X (Equiv.refl (Fin d)) = 𝟙 _ := by
  rw [ihomReindex_def, CartesianMulticat.piReindex_refl, MonoidalClosed.pre_id]; rfl

theorem ihomEndOperad_reindex_trans (X : C) {d₁ d₂ d₃ : ℕ+}
    (e₁ : Fin d₁ ≃ Fin d₂) (e₂ : Fin d₂ ≃ Fin d₃) :
    ihomReindex X (e₁.trans e₂) = ihomReindex X e₂ ≫ ihomReindex X e₁ := by
  rw [ihomReindex_def, ihomReindex_def, ihomReindex_def,
    CartesianMulticat.piReindex_trans, MonoidalClosed.pre_map]; rfl

private lemma ihomEndOperad_partialComp_unit_left_aux (X : C) (e : ℕ+) :
    (λ_ ((ihom (∏ᶜ fun _ : Fin (e : ℕ) ↦ X)).obj X)).inv ≫
        (ihomUnit X ▷ (ihom (∏ᶜ fun _ : Fin (e : ℕ) ↦ X)).obj X) ≫
        ihomPartialComp X 1 (e : ℕ) 0 =
      ihomReindex X (finCongr (by have := e.pos; change 1 + (e : ℕ) - 1 = (e : ℕ); omega)) := by
  apply MonoidalClosed.uncurry_injective
  let Pe := ∏ᶜ fun _ : Fin (e : ℕ) ↦ X
  let P1e := ∏ᶜ fun _ : Fin (1 + (e : ℕ) - 1) ↦ X
  let He := (ihom Pe).obj X
  let eqL : Fin (1 + (e : ℕ) - 1) ≃ Fin (e : ℕ) :=
    finCongr (by have := e.pos; change 1 + (e : ℕ) - 1 = (e : ℕ); omega)
  have hs : CartesianMonoidalCategory.snd P1e He ≫ (λ_ He).inv ≫ (ihomUnit X ▷ He) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit (P1e ⊗ He) ≫ ihomUnit X)
        (CartesianMonoidalCategory.snd P1e He) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.leftUnitor_inv_fst_assoc,
        CartesianMonoidalCategory.comp_toUnit_assoc]
    · simp
  have hL_main :
      CartesianMonoidalCategory.snd P1e He ≫ (λ_ He).inv ≫ (ihomUnit X ▷ He) ≫
          ihomPartialComp X 1 (e : ℕ) 0 =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit (P1e ⊗ He) ≫ ihomUnit X)
          (CartesianMonoidalCategory.snd P1e He) ≫ ihomPartialComp X 1 (e : ℕ) 0 := by
    simpa only [Category.assoc] using hs =≫ ihomPartialComp X 1 (e : ℕ) 0
  rw [uncurry_eq_lift_ev, uncurry_eq_lift_ev, hL_main, lift_comp_ihomPartialComp_ev,
    lift_toUnit_ihomUnit_ev, lift_comp_ihomReindex_ev, Category.assoc,
    lift_ihomGraftInternal_self]
  congr 1; apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst]
    dsimp only [sliceBlockHom]
    apply Pi.hom_ext; intro m
    rw [Category.assoc, Pi.lift_comp_π]
    have hm := CartesianMulticat.piReindex_π_apply (fun _ : Fin (e : ℕ) ↦ X) eqL (eqL.symm m)
    rw [Equiv.apply_symm_apply] at hm
    dsimp only [eqL] at hm
    have hidx : (⟨(0 : Fin 1).1 + m.1, by have := m.isLt; omega⟩ : Fin (1 + (e : ℕ) - 1)) =
        (finCongr (by have := e.pos; change 1 + (e : ℕ) - 1 = (e : ℕ); omega)).symm m := by
      ext; simp
    rw [Category.assoc, hm, hidx]
  · simp; rfl

theorem ihomEndOperad_partialComp_unit_left (X : C) (e : ℕ+) :
    (λ_ ((ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X)).inv ≫
        (ihomUnit X ▷ (ihom (∏ᶜ fun _ : Fin e ↦ X)).obj X) ≫
        ihomPartialComp X 1 (e : ℕ) 0 =
      ihomReindex X (pnatLeftUnitEquiv e) := by
  exact ihomEndOperad_partialComp_unit_left_aux X e

private lemma ihomEndOperad_partialComp_unit_right_aux (X : C) (d : ℕ+) (i : Fin d) :
    (ρ_ ((ihom (∏ᶜ fun _ : Fin (d : ℕ) ↦ X)).obj X)).inv ≫
        (((ihom (∏ᶜ fun _ : Fin (d : ℕ) ↦ X)).obj X) ◁ ihomUnit X) ≫
        ihomPartialComp X (d : ℕ) 1 i =
      ihomReindex X (finCongr (by have := d.pos; change (d : ℕ) + 1 - 1 = (d : ℕ); omega)) := by
  apply MonoidalClosed.uncurry_injective
  let Pd := ∏ᶜ fun _ : Fin (d : ℕ) ↦ X
  let Pd1 := ∏ᶜ fun _ : Fin ((d : ℕ) + 1 - 1) ↦ X
  let Hd := (ihom Pd).obj X
  let eqR : Fin ((d : ℕ) + 1 - 1) ≃ Fin (d : ℕ) :=
    finCongr (by have := d.pos; change (d : ℕ) + 1 - 1 = (d : ℕ); omega)
  have hs : CartesianMonoidalCategory.snd Pd1 Hd ≫ (ρ_ Hd).inv ≫ (Hd ◁ ihomUnit X) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd Pd1 Hd)
        (CartesianMonoidalCategory.toUnit (Pd1 ⊗ Hd) ≫ ihomUnit X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.rightUnitor_inv_snd_assoc,
        CartesianMonoidalCategory.comp_toUnit_assoc]
  have hL_main :
      CartesianMonoidalCategory.snd Pd1 Hd ≫ (ρ_ Hd).inv ≫ (Hd ◁ ihomUnit X) ≫
          ihomPartialComp X (d : ℕ) 1 i =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd Pd1 Hd)
          (CartesianMonoidalCategory.toUnit (Pd1 ⊗ Hd) ≫ ihomUnit X) ≫
          ihomPartialComp X (d : ℕ) 1 i := by
    simpa only [Category.assoc] using hs =≫ ihomPartialComp X (d : ℕ) 1 i
  rw [uncurry_eq_lift_ev, uncurry_eq_lift_ev, hL_main, lift_comp_ihomPartialComp_ev,
    lift_comp_ihomReindex_ev]
  congr 1; apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst]
    apply Pi.hom_ext; intro j
    rw [Category.assoc, Category.assoc]
    have hj := CartesianMulticat.piReindex_π_apply (fun _ : Fin (d : ℕ) ↦ X) eqR (eqR.symm j)
    rw [Equiv.apply_symm_apply] at hj; rw [hj]
    by_cases hij : j = i
    · subst hij
      rw [lift_ihomGraftInternal_self, CartesianMonoidalCategory.lift_snd, lift_toUnit_ihomUnit_ev]
      dsimp only [sliceBlockHom]
      rw [Category.assoc, Pi.lift_comp_π]; rfl
    · rw [lift_ihomGraftInternal_ne _ _ hij]; congr 1
      by_cases hlt : j < i
      · rw [finGraftIndexEquiv_symm_inl_of_lt hlt]; rfl
      · rw [finGraftIndexEquiv_symm_inl_of_gt ((Fin.lt_or_lt_of_ne hij).resolve_left hlt)]; rfl
  · simp; rfl

theorem ihomEndOperad_partialComp_unit_right (X : C) (d : ℕ+) (i : Fin d) :
    (ρ_ ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X)).inv ≫
        (((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X) ◁ ihomUnit X) ≫
        ihomPartialComp X (d : ℕ) 1 i =
      ihomReindex X (pnatRightUnitEquiv d) := by
  exact ihomEndOperad_partialComp_unit_right_aux X d i

private lemma ihomEndOperad_partialComp_reindex_aux (X : C) {d d' e e' : ℕ+}
    (σ : Fin d' ≃ Fin d) {i' : Fin d'} {i : Fin d} (hσ : σ i' = i) (τ : Fin e' ≃ Fin e) :
    (ihomReindex X σ ⊗ₘ ihomReindex X τ) ≫ ihomPartialComp X (d' : ℕ) (e' : ℕ) i' =
      ihomPartialComp X (d : ℕ) (e : ℕ) i ≫
        ihomReindex X
          (((finGraftIndexEquiv (d' : ℕ) (e' : ℕ) i').trans (Operad.graftReindex σ hσ τ)).trans
            (finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm) := by
  subst hσ
  apply MonoidalClosed.uncurry_injective
  let Pd := ∏ᶜ fun _ : Fin (d : ℕ) ↦ X
  let Pe := ∏ᶜ fun _ : Fin (e : ℕ) ↦ X
  let Pde' := ∏ᶜ fun _ : Fin ((d' : ℕ) + (e' : ℕ) - 1) ↦ X
  let Hd := (ihom Pd).obj X
  let He := (ihom Pe).obj X
  let eqR := ((finGraftIndexEquiv (d' : ℕ) (e' : ℕ) i').trans
    (Operad.graftReindex σ (rfl : σ i' = σ i') τ)).trans
    (finGraftIndexEquiv (d : ℕ) (e : ℕ) (σ i')).symm
  let Pγ := CartesianMulticat.piReindex (fun _ : Fin ((d : ℕ) + (e : ℕ) - 1) ↦ X) eqR
  let pD : Pde' ⊗ (Hd ⊗ He) ⟶ Hd :=
    CartesianMonoidalCategory.snd Pde' (Hd ⊗ He) ≫ CartesianMonoidalCategory.fst Hd He
  let pE : Pde' ⊗ (Hd ⊗ He) ⟶ He :=
    CartesianMonoidalCategory.snd Pde' (Hd ⊗ He) ≫ CartesianMonoidalCategory.snd Hd He
  have hpi : ∀ x : Operad.GraftIndex (Fin d') i' (Fin e'),
      Pγ ≫ Pi.π (fun _ : Fin ((d : ℕ) + (e : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv (d : ℕ) (e : ℕ) (σ i')).symm (Operad.graftReindex σ rfl τ x)) =
        Pi.π (fun _ : Fin ((d' : ℕ) + (e' : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv (d' : ℕ) (e' : ℕ) i').symm x) := fun x ↦ by
    refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
      (fun _ : Fin ((d : ℕ) + (e : ℕ) - 1) ↦ X) eqR _)
    congr 2; dsimp only [eqR, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]
  have hsL : CartesianMonoidalCategory.snd Pde' (Hd ⊗ He) ≫
      (ihomReindex X σ ⊗ₘ ihomReindex X τ) =
      CartesianMonoidalCategory.lift (pD ≫ ihomReindex X σ) (pE ≫ ihomReindex X τ) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [pD, pE]
  have hsR : CartesianMonoidalCategory.snd Pde' (Hd ⊗ He) =
      CartesianMonoidalCategory.lift pD pE := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [pD, pE]
  rw [uncurry_eq_lift_ev, ← Category.assoc (CartesianMonoidalCategory.snd _ _), hsL,
    lift_comp_ihomPartialComp_ev, lift_comp_ihomReindex_ev]
  conv_rhs =>
    rw [uncurry_eq_lift_ev, ← Category.assoc (CartesianMonoidalCategory.snd _ _),
      lift_comp_ihomReindex_ev, hsR, lift_comp_ihomPartialComp_ev]
  congr 1; apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst]
    apply Pi.hom_ext; intro j; obtain ⟨j', rfl⟩ := σ.surjective j
    simp only [Category.assoc, CartesianMulticat.piReindex_π_apply]
    by_cases hjj : j' = i'
    · subst hjj
      rw [lift_ihomGraftInternal_self, lift_ihomGraftInternal_self,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        lift_comp_ihomReindex_ev]
      congr 1; apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc]
        congr 1
        dsimp only [sliceBlockHom]
        apply Pi.hom_ext; intro m; obtain ⟨m', rfl⟩ := τ.surjective m
        simp only [Category.assoc, CartesianMulticat.piReindex_π_apply, Pi.lift_comp_π]
        simpa [Operad.graftReindex_inr] using (hpi (.inr m')).symm
      · simp [pE]
    · have hsj : σ j' ≠ σ i' := fun h ↦ hjj (σ.injective h)
      rw [lift_ihomGraftInternal_ne _ _ hjj, lift_ihomGraftInternal_ne _ _ hsj, Category.assoc]
      congr 1; exact (hpi (.inl ⟨j', hjj⟩)).symm
  · simp [pD]

theorem ihomEndOperad_partialComp_reindex (X : C) {d d' e e' : ℕ+}
    (σ : Fin d' ≃ Fin d) {i' : Fin d'} {i : Fin d} (hσ : σ i' = i) (τ : Fin e' ≃ Fin e) :
    (ihomReindex X σ ⊗ₘ ihomReindex X τ) ≫ ihomPartialComp X (d' : ℕ) (e' : ℕ) i' =
      ihomPartialComp X (d : ℕ) (e : ℕ) i ≫ ihomReindex X (pnatGraftReindexEquiv σ hσ τ) := by
  exact ihomEndOperad_partialComp_reindex_aux X σ hσ τ

private def pnatAssocRawEquiv (d e k : ℕ+) (i : Fin d) (j : Fin e) :
    Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1) ≃
      Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) :=
  let i' := (finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr j)
  ((finGraftIndexEquiv ((d : ℕ) + (e : ℕ) - 1) (k : ℕ) i').trans
    (Operad.graftReindex (finGraftIndexEquiv (d : ℕ) (e : ℕ) i)
      (Equiv.apply_symm_apply _ (.inr j)) (Equiv.refl (Fin k)))).trans
    ((Operad.graftAssocEquiv (Fin d) i (Fin e) j (Fin k)).trans
      ((Operad.graftReindex (Equiv.refl (Fin d)) rfl
        (finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm).trans
        (finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i).symm))

private lemma pnatAssocRawEquiv_apply (d e k : ℕ+) (i : Fin d) (j : Fin e)
    (x : Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1)) :
    pnatAssocRawEquiv d e k i j x =
      (finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i).symm
        ((Operad.graftReindex (Equiv.refl (Fin d)) rfl
            (finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm)
          ((Operad.graftAssocEquiv (Fin d) i (Fin e) j (Fin k))
            ((Operad.graftReindex (finGraftIndexEquiv (d : ℕ) (e : ℕ) i)
                (Equiv.apply_symm_apply _ (.inr j)) (Equiv.refl (Fin k)))
              ((finGraftIndexEquiv ((d : ℕ) + (e : ℕ) - 1) (k : ℕ)
                  ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr j))) x)))) := rfl

private lemma ihomEndOperad_partialComp_assoc_aux (X : C) (d e k : ℕ+) (i : Fin d) (j : Fin e) :
    (ihomPartialComp X (d : ℕ) (e : ℕ) i ▷ (ihom (∏ᶜ fun _ : Fin (k : ℕ) ↦ X)).obj X) ≫
        ihomPartialComp X ((d : ℕ) + (e : ℕ) - 1) (k : ℕ)
          ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr j)) =
      (α_ _ _ _).hom ≫
        ((ihom (∏ᶜ fun _ : Fin (d : ℕ) ↦ X)).obj X ◁ ihomPartialComp X (e : ℕ) (k : ℕ) j) ≫
        ihomPartialComp X (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i ≫
        ihomReindex X (pnatAssocRawEquiv d e k i j) := by
  apply MonoidalClosed.uncurry_injective
  let Pd := ∏ᶜ fun _ : Fin (d : ℕ) ↦ X
  let Pe := ∏ᶜ fun _ : Fin (e : ℕ) ↦ X
  let Pk := ∏ᶜ fun _ : Fin (k : ℕ) ↦ X
  let Pdek := ∏ᶜ fun _ : Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1) ↦ X
  let Hd := (ihom Pd).obj X
  let He := (ihom Pe).obj X
  let Hk := (ihom Pk).obj X
  let i' : Fin ((d : ℕ) + (e : ℕ) - 1) := (finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr j)
  let eqA := pnatAssocRawEquiv d e k i j
  let PA := CartesianMulticat.piReindex
    (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X) eqA
  let fstP := CartesianMonoidalCategory.fst Pdek ((Hd ⊗ He) ⊗ Hk)
  let pD : Pdek ⊗ ((Hd ⊗ He) ⊗ Hk) ⟶ Hd :=
    CartesianMonoidalCategory.snd Pdek _ ≫
      CartesianMonoidalCategory.fst (Hd ⊗ He) Hk ≫ CartesianMonoidalCategory.fst Hd He
  let pE : Pdek ⊗ ((Hd ⊗ He) ⊗ Hk) ⟶ He :=
    CartesianMonoidalCategory.snd Pdek _ ≫
      CartesianMonoidalCategory.fst (Hd ⊗ He) Hk ≫ CartesianMonoidalCategory.snd Hd He
  let pK : Pdek ⊗ ((Hd ⊗ He) ⊗ Hk) ⟶ Hk :=
    CartesianMonoidalCategory.snd Pdek _ ≫ CartesianMonoidalCategory.snd (Hd ⊗ He) Hk
  have hpi_inl : ∀ {u : Fin d} (hu : u ≠ i),
      PA ≫ Pi.π (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X)
          ((finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i).symm (.inl ⟨u, hu⟩)) =
        Pi.π (fun _ : Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e : ℕ) - 1) (k : ℕ) i').symm
            (.inl ⟨(finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inl ⟨u, hu⟩), fun h ↦
              Sum.inl_ne_inr ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm.injective h)⟩)) :=
    fun {u} hu ↦ by
      refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
        (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X) eqA _)
      congr 2; dsimp only [eqA, i']
      rw [pnatAssocRawEquiv_apply, Equiv.apply_symm_apply, Operad.graftReindex_inl]
      simp only [Equiv.apply_symm_apply]
      rw [Operad.graftAssocEquiv_inl_inl, Operad.graftReindex_inl]
      simp
  have hpi_inr_inl : ∀ {m : Fin e} (hm : m ≠ j),
      PA ≫ Pi.π (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X)
          ((finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i).symm
            (.inr ((finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm (.inl ⟨m, hm⟩)))) =
        Pi.π (fun _ : Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e : ℕ) - 1) (k : ℕ) i').symm
            (.inl ⟨(finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inr m), fun h ↦
              hm (Sum.inr.inj ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm.injective h))⟩)) :=
    fun {m} hm ↦ by
      refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
        (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X) eqA _)
      congr 2; dsimp only [eqA, i']
      rw [pnatAssocRawEquiv_apply, Equiv.apply_symm_apply, Operad.graftReindex_inl]
      simp only [Equiv.apply_symm_apply]
      rw [Operad.graftAssocEquiv_inl_inr, Operad.graftReindex_inr]
      simp
  have hpi_inr_inr : ∀ r : Fin k,
      PA ≫ Pi.π (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X)
          ((finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i).symm
            (.inr ((finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm (.inr r)))) =
        Pi.π (fun _ : Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e : ℕ) - 1) (k : ℕ) i').symm (.inr r)) := fun r ↦ by
    refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
      (fun _ : Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1) ↦ X) eqA _)
    congr 2; dsimp only [eqA, i']
    rw [pnatAssocRawEquiv_apply, Equiv.apply_symm_apply, Operad.graftReindex_inr]
    change _ = (finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i).symm
      ((Operad.graftReindex (Equiv.refl (Fin d)) rfl (finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm)
        ((Operad.graftAssocEquiv (Fin d) i (Fin e) j (Fin k)) (.inr r)))
    rw [Operad.graftAssocEquiv_inr, Operad.graftReindex_inr]
    simp
  have hsnd_lift : CartesianMonoidalCategory.snd Pdek ((Hd ⊗ He) ⊗ Hk) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift pD pE) pK := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pD, pE]
    · simp [pK]
  have hsL : CartesianMonoidalCategory.snd Pdek ((Hd ⊗ He) ⊗ Hk) ≫
      (ihomPartialComp X (d : ℕ) (e : ℕ) i ▷ Hk) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift pD pE ≫ ihomPartialComp X (d : ℕ) (e : ℕ) i) pK := by
    rw [hsnd_lift, CartesianMonoidalCategory.lift_whiskerRight]
  have hsR : CartesianMonoidalCategory.snd Pdek ((Hd ⊗ He) ⊗ Hk) ≫
      (α_ Hd He Hk).hom ≫ (Hd ◁ ihomPartialComp X (e : ℕ) (k : ℕ) j) =
      CartesianMonoidalCategory.lift pD
        (CartesianMonoidalCategory.lift pE pK ≫ ihomPartialComp X (e : ℕ) (k : ℕ) j) := by
    rw [hsnd_lift]; simp
  have hR_main :
      CartesianMonoidalCategory.snd Pdek ((Hd ⊗ He) ⊗ Hk) ≫
          (α_ Hd He Hk).hom ≫ (Hd ◁ ihomPartialComp X (e : ℕ) (k : ℕ) j) ≫
          ihomPartialComp X (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i ≫ ihomReindex X eqA =
        (CartesianMonoidalCategory.lift pD
            (CartesianMonoidalCategory.lift pE pK ≫ ihomPartialComp X (e : ℕ) (k : ℕ) j) ≫
          ihomPartialComp X (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i) ≫ ihomReindex X eqA := by
    simpa only [Category.assoc] using
      hsR =≫ (ihomPartialComp X (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) i ≫ ihomReindex X eqA)
  rw [uncurry_eq_lift_ev, ← Category.assoc (CartesianMonoidalCategory.snd _ _), hsL,
    lift_comp_ihomPartialComp_ev, lift_comp_ihomPartialComp_ev]
  conv_rhs =>
    rw [uncurry_eq_lift_ev, hR_main, lift_comp_ihomReindex_ev, lift_comp_ihomPartialComp_ev]
  congr 1; apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst]; apply Pi.hom_ext; intro u
    rw [Category.assoc, Category.assoc]
    by_cases hu : u = i
    · subst hu
      rw [lift_ihomGraftInternal_self, lift_ihomGraftInternal_self,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        lift_comp_ihomPartialComp_ev]
      congr 1; apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.lift_fst]
        dsimp only [sliceBlockHom]; apply Pi.hom_ext; intro m
        rw [Category.assoc, Pi.lift_comp_π, Category.assoc]
        by_cases hm : m = j
        · subst hm
          have hslot : (⟨u.1 + m.1, by have := u.isLt; have := m.isLt; omega⟩ :
              Fin ((d : ℕ) + (e : ℕ) - 1)) = i' := rfl
          rw [hslot, Category.assoc, lift_ihomGraftInternal_self, lift_ihomGraftInternal_self,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
          congr 1; apply CartesianMonoidalCategory.hom_ext
          · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc]
            dsimp only [sliceBlockHom]
            apply Pi.hom_ext; intro r
            simp only [Category.assoc, Pi.lift_comp_π]
            have hL_idx : (⟨i'.1 + r.1, by have := i'.isLt; have := r.isLt; omega⟩ :
                Fin (((d : ℕ) + (e : ℕ) - 1) + (k : ℕ) - 1)) =
                (finGraftIndexEquiv ((d : ℕ) + (e : ℕ) - 1) (k : ℕ) i').symm (.inr r) := rfl
            have hR_idx : (⟨u.1 + (⟨m.1 + r.1, by have := m.isLt; have := r.isLt; omega⟩ :
                Fin ((e : ℕ) + (k : ℕ) - 1)).1,
                by have := u.isLt; have := m.isLt; have := r.isLt; omega⟩ :
                Fin ((d : ℕ) + ((e : ℕ) + (k : ℕ) - 1) - 1)) =
                (finGraftIndexEquiv (d : ℕ) ((e : ℕ) + (k : ℕ) - 1) u).symm
                  (.inr ((finGraftIndexEquiv (e : ℕ) (k : ℕ) m).symm (.inr r))) := rfl
            rw [hL_idx, hR_idx]
            simpa only [Category.assoc] using congrArg (fstP ≫ ·) (hpi_inr_inr r).symm
          · simp
        · have hne : (finGraftIndexEquiv (d : ℕ) (e : ℕ) u).symm (.inr m) ≠ i' := fun h ↦
            hm (Sum.inr.inj ((finGraftIndexEquiv (d : ℕ) (e : ℕ) u).symm.injective h))
          rw [← finGraftIndexEquiv_symm_inr u m]
          simp only [Category.assoc]
          rw [lift_ihomGraftInternal_ne _ _ hne, lift_ihomGraftInternal_ne _ _ hm]
          simp only [Category.assoc, Pi.lift_comp_π]
          rw [← finGraftIndexEquiv_symm_inr u
            ((finGraftIndexEquiv (e : ℕ) (k : ℕ) j).symm (.inl ⟨m, hm⟩))]
          simpa only [Category.assoc] using congrArg (fstP ≫ ·) (hpi_inr_inl hm).symm
      · simp
    · have hne : (finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm (.inl ⟨u, hu⟩) ≠ i' := fun h ↦
        Sum.inl_ne_inr ((finGraftIndexEquiv (d : ℕ) (e : ℕ) i).symm.injective h)
      rw [lift_ihomGraftInternal_ne _ _ hu, lift_ihomGraftInternal_ne _ _ hu]
      simp only [Category.assoc]
      rw [lift_ihomGraftInternal_ne _ _ hne]
      simpa only [Category.assoc] using congrArg (fstP ≫ ·) (hpi_inl hu).symm
  · simp [pD]

private def pnatCommRawEquiv (d e₁ e₂ : ℕ+) {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) :
    Fin (((d : ℕ) + (e₁ : ℕ) - 1) + (e₂ : ℕ) - 1) ≃
      Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) :=
  let i₂' := (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inl ⟨i₂, hne.symm⟩)
  let i₁' := (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inl ⟨i₁, hne⟩)
  ((finGraftIndexEquiv ((d : ℕ) + (e₁ : ℕ) - 1) (e₂ : ℕ) i₂').trans
    (Operad.graftReindex (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁)
      (Equiv.apply_symm_apply _ (.inl ⟨i₂, hne.symm⟩)) (Equiv.refl (Fin e₂)))).trans
    ((Operad.graftCommEquiv hne (Fin e₁) (Fin e₂)).trans
      ((Operad.graftReindex (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂)
        (Equiv.apply_symm_apply _ (.inl ⟨i₁, hne⟩)) (Equiv.refl (Fin e₁))).symm.trans
        (finGraftIndexEquiv ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁').symm))

private lemma ihomEndOperad_partialComp_comm_aux (X : C) (d e₁ e₂ : ℕ+) {i₁ i₂ : Fin d}
    (hne : i₁ ≠ i₂) :
    (ihomPartialComp X (d : ℕ) (e₁ : ℕ) i₁ ▷ (ihom (∏ᶜ fun _ : Fin (e₂ : ℕ) ↦ X)).obj X) ≫
        ihomPartialComp X ((d : ℕ) + (e₁ : ℕ) - 1) (e₂ : ℕ)
          ((finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inl ⟨i₂, hne.symm⟩)) =
      (α_ _ _ _).hom ≫
        ((ihom (∏ᶜ fun _ : Fin (d : ℕ) ↦ X)).obj X ◁ prodSwap _ _) ≫
        (α_ _ _ _).inv ≫
        (ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂ ▷ (ihom (∏ᶜ fun _ : Fin (e₁ : ℕ) ↦ X)).obj X) ≫
        ihomPartialComp X ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ)
          ((finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inl ⟨i₁, hne⟩)) ≫
        ihomReindex X (pnatCommRawEquiv d e₁ e₂ hne) := by
  apply MonoidalClosed.uncurry_injective
  let Pd := ∏ᶜ fun _ : Fin (d : ℕ) ↦ X
  let Pe₁ := ∏ᶜ fun _ : Fin (e₁ : ℕ) ↦ X
  let Pe₂ := ∏ᶜ fun _ : Fin (e₂ : ℕ) ↦ X
  let P12 := ∏ᶜ fun _ : Fin (((d : ℕ) + (e₁ : ℕ) - 1) + (e₂ : ℕ) - 1) ↦ X
  let Hd := (ihom Pd).obj X
  let He₁ := (ihom Pe₁).obj X
  let He₂ := (ihom Pe₂).obj X
  let i₂' : Fin ((d : ℕ) + (e₁ : ℕ) - 1) :=
    (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inl ⟨i₂, hne.symm⟩)
  let i₁' : Fin ((d : ℕ) + (e₂ : ℕ) - 1) :=
    (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inl ⟨i₁, hne⟩)
  let eqC := pnatCommRawEquiv d e₁ e₂ hne
  let PC := CartesianMulticat.piReindex
    (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X) eqC
  let fstP := CartesianMonoidalCategory.fst P12 ((Hd ⊗ He₁) ⊗ He₂)
  let pD : P12 ⊗ ((Hd ⊗ He₁) ⊗ He₂) ⟶ Hd :=
    CartesianMonoidalCategory.snd P12 _ ≫
      CartesianMonoidalCategory.fst (Hd ⊗ He₁) He₂ ≫ CartesianMonoidalCategory.fst Hd He₁
  let pE₁ : P12 ⊗ ((Hd ⊗ He₁) ⊗ He₂) ⟶ He₁ :=
    CartesianMonoidalCategory.snd P12 _ ≫
      CartesianMonoidalCategory.fst (Hd ⊗ He₁) He₂ ≫ CartesianMonoidalCategory.snd Hd He₁
  let pE₂ : P12 ⊗ ((Hd ⊗ He₁) ⊗ He₂) ⟶ He₂ :=
    CartesianMonoidalCategory.snd P12 _ ≫ CartesianMonoidalCategory.snd (Hd ⊗ He₁) He₂
  have hpi_inl_inr : ∀ m : Fin e₁,
      PC ≫ Pi.π (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁').symm (.inr m)) =
        Pi.π (fun _ : Fin (((d : ℕ) + (e₁ : ℕ) - 1) + (e₂ : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e₁ : ℕ) - 1) (e₂ : ℕ) i₂').symm
            (.inl ⟨(finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inr m), fun h ↦
              Sum.inr_ne_inl ((finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm.injective h)⟩)) :=
    fun m ↦ by
      refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
        (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X) eqC _)
      congr 2; dsimp only [eqC, pnatCommRawEquiv, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply, Operad.graftReindex_inl]
      simp only [Equiv.apply_symm_apply]
      rw [Operad.graftCommEquiv_inl_inr]
      simp [i₁']
  have hpi_inr : ∀ m : Fin e₂,
      PC ≫ Pi.π (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁').symm
            (.inl ⟨(finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inr m), fun h ↦
              Sum.inr_ne_inl ((finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm.injective h)⟩)) =
        Pi.π (fun _ : Fin (((d : ℕ) + (e₁ : ℕ) - 1) + (e₂ : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e₁ : ℕ) - 1) (e₂ : ℕ) i₂').symm (.inr m)) :=
    fun m ↦ by
      refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
        (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X) eqC _)
      congr 2; dsimp only [eqC, pnatCommRawEquiv, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply, Operad.graftReindex_inr, Operad.graftCommEquiv_inr]
      simp [i₁']
  have hpi_other : ∀ {u : Fin d} (hu₁ : u ≠ i₁) (hu₂ : u ≠ i₂),
      PC ≫ Pi.π (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁').symm
            (.inl ⟨(finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inl ⟨u, hu₂⟩), fun h ↦
              hu₁ (Subtype.mk.inj (Sum.inl.inj
                ((finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm.injective h)))⟩)) =
        Pi.π (fun _ : Fin (((d : ℕ) + (e₁ : ℕ) - 1) + (e₂ : ℕ) - 1) ↦ X)
          ((finGraftIndexEquiv ((d : ℕ) + (e₁ : ℕ) - 1) (e₂ : ℕ) i₂').symm
            (.inl ⟨(finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inl ⟨u, hu₁⟩), fun h ↦
              hu₂ (Subtype.mk.inj (Sum.inl.inj
                ((finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm.injective h)))⟩)) :=
    fun {u} hu₁ hu₂ ↦ by
      refine Eq.trans ?_ (CartesianMulticat.piReindex_π_apply
        (fun _ : Fin (((d : ℕ) + (e₂ : ℕ) - 1) + (e₁ : ℕ) - 1) ↦ X) eqC _)
      congr 2; dsimp only [eqC, pnatCommRawEquiv, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply, Operad.graftReindex_inl]
      simp only [Equiv.apply_symm_apply]
      rw [Operad.graftCommEquiv_inl_inl]
      simp [i₁']
  have hsnd_lift : CartesianMonoidalCategory.snd P12 ((Hd ⊗ He₁) ⊗ He₂) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift pD pE₁) pE₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pD, pE₁]
    · simp [pE₂]
  have hsL : CartesianMonoidalCategory.snd P12 ((Hd ⊗ He₁) ⊗ He₂) ≫
      (ihomPartialComp X (d : ℕ) (e₁ : ℕ) i₁ ▷ He₂) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift pD pE₁ ≫ ihomPartialComp X (d : ℕ) (e₁ : ℕ) i₁) pE₂ := by
    rw [hsnd_lift, CartesianMonoidalCategory.lift_whiskerRight]
  have hsR : CartesianMonoidalCategory.snd P12 ((Hd ⊗ He₁) ⊗ He₂) ≫
      (α_ Hd He₁ He₂).hom ≫ (Hd ◁ prodSwap He₁ He₂) ≫ (α_ Hd He₂ He₁).inv ≫
      (ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂ ▷ He₁) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift pD pE₂ ≫ ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂) pE₁ := by
    rw [hsnd_lift]; simp
  have hR_main :
      CartesianMonoidalCategory.snd P12 ((Hd ⊗ He₁) ⊗ He₂) ≫
          (α_ Hd He₁ He₂).hom ≫ (Hd ◁ prodSwap He₁ He₂) ≫ (α_ Hd He₂ He₁).inv ≫
          (ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂ ▷ He₁) ≫
          ihomPartialComp X ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁' ≫ ihomReindex X eqC =
        (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift pD pE₂ ≫ ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂) pE₁ ≫
          ihomPartialComp X ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁') ≫ ihomReindex X eqC := by
    have h1 :
        CartesianMonoidalCategory.snd P12 ((Hd ⊗ He₁) ⊗ He₂) ≫
            (α_ Hd He₁ He₂).hom ≫ (Hd ◁ prodSwap He₁ He₂) ≫ (α_ Hd He₂ He₁).inv ≫
            (ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂ ▷ He₁) ≫
            ihomPartialComp X ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁' ≫ ihomReindex X eqC =
          ((CartesianMonoidalCategory.snd P12 ((Hd ⊗ He₁) ⊗ He₂) ≫
              (α_ Hd He₁ He₂).hom ≫ (Hd ◁ prodSwap He₁ He₂) ≫ (α_ Hd He₂ He₁).inv ≫
              (ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂ ▷ He₁)) ≫
            ihomPartialComp X ((d : ℕ) + (e₂ : ℕ) - 1) (e₁ : ℕ) i₁') ≫ ihomReindex X eqC := by
      simp only [Category.assoc]
    rw [h1, hsR]
  rw [uncurry_eq_lift_ev, ← Category.assoc (CartesianMonoidalCategory.snd _ _), hsL,
    lift_comp_ihomPartialComp_ev, lift_comp_ihomPartialComp_ev]
  conv_rhs =>
    rw [uncurry_eq_lift_ev, hR_main, lift_comp_ihomReindex_ev, lift_comp_ihomPartialComp_ev,
      lift_comp_ihomPartialComp_ev]
  congr 1; apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst]; apply Pi.hom_ext; intro u
    rw [Category.assoc, Category.assoc]
    by_cases hu₁ : u = i₁
    · subst hu₁
      rw [lift_ihomGraftInternal_self, lift_ihomGraftInternal_ne _ _ hne,
        CartesianMonoidalCategory.lift_snd]
      have hslot : (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inl ⟨u, hne⟩) = i₁' := rfl
      rw [hslot]; conv_rhs => rw [Category.assoc]
      rw [lift_ihomGraftInternal_self, CartesianMonoidalCategory.lift_snd]
      congr 1; apply CartesianMonoidalCategory.hom_ext
      · simp only [CartesianMonoidalCategory.lift_fst]
        dsimp only [sliceBlockHom]; apply Pi.hom_ext; intro m
        simp only [Category.assoc, Pi.lift_comp_π]
        have hne' : (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) u).symm (.inr m) ≠ i₂' := fun h ↦
          Sum.inr_ne_inl ((finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) u).symm.injective h)
        rw [← finGraftIndexEquiv_symm_inr u m, ← finGraftIndexEquiv_symm_inr i₁' m,
          lift_ihomGraftInternal_ne _ _ hne']
        simpa only [Category.assoc] using congrArg (fstP ≫ ·) (hpi_inl_inr m).symm
      · simp
    · by_cases hu₂ : u = i₂
      · subst hu₂
        rw [lift_ihomGraftInternal_ne _ _ hu₁, lift_ihomGraftInternal_self]
        have hslot : (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inl ⟨u, hu₁⟩) = i₂' := rfl
        rw [hslot]; conv_lhs => rw [Category.assoc]
        rw [lift_ihomGraftInternal_self, CartesianMonoidalCategory.lift_snd]
        congr 1; apply CartesianMonoidalCategory.hom_ext
        · simp only [CartesianMonoidalCategory.lift_fst]
          dsimp only [sliceBlockHom]; apply Pi.hom_ext; intro m
          simp only [Category.assoc, Pi.lift_comp_π]
          have hne' : (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) u).symm (.inr m) ≠ i₁' := fun h ↦
            Sum.inr_ne_inl ((finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) u).symm.injective h)
          rw [← finGraftIndexEquiv_symm_inr i₂' m, ← finGraftIndexEquiv_symm_inr u m,
            lift_ihomGraftInternal_ne _ _ hne', Category.assoc]
          simpa only [Category.assoc] using congrArg (fstP ≫ ·) (hpi_inr m).symm
        · simp
      · have hne1 : (finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm (.inl ⟨u, hu₁⟩) ≠ i₂' :=
          fun h ↦ hu₂ (Subtype.mk.inj (Sum.inl.inj
            ((finGraftIndexEquiv (d : ℕ) (e₁ : ℕ) i₁).symm.injective h)))
        have hne2 : (finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm (.inl ⟨u, hu₂⟩) ≠ i₁' :=
          fun h ↦ hu₁ (Subtype.mk.inj (Sum.inl.inj
            ((finGraftIndexEquiv (d : ℕ) (e₂ : ℕ) i₂).symm.injective h)))
        rw [lift_ihomGraftInternal_ne _ _ hu₁, lift_ihomGraftInternal_ne _ _ hu₂]
        simp only [Category.assoc]
        rw [lift_ihomGraftInternal_ne _ _ hne1, lift_ihomGraftInternal_ne _ _ hne2]
        simpa only [Category.assoc] using congrArg (fstP ≫ ·) (hpi_other hu₁ hu₂).symm
  · simp [pD]

theorem ihomEndOperad_partialComp_assoc (X : C) (d e k : ℕ+) (i : Fin d) (j : Fin e) :
    (ihomPartialComp X (d : ℕ) (e : ℕ) i ▷ (ihom (∏ᶜ fun _ : Fin k ↦ X)).obj X) ≫
        ihomPartialComp X ((pnatPartialArity d e : ℕ+) : ℕ) (k : ℕ)
          (pnatPartialSlotInr i j) =
      (α_ _ _ _).hom ≫
        ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ◁ ihomPartialComp X (e : ℕ) (k : ℕ) j) ≫
        ihomPartialComp X (d : ℕ) ((pnatPartialArity e k : ℕ+) : ℕ) i ≫
        ihomReindex X (pnatGraftAssocEquiv d e k i j) := by
  exact ihomEndOperad_partialComp_assoc_aux X d e k i j

theorem ihomEndOperad_partialComp_comm (X : C) (d e₁ e₂ : ℕ+) {i₁ i₂ : Fin d}
    (hne : i₁ ≠ i₂) :
    (ihomPartialComp X (d : ℕ) (e₁ : ℕ) i₁ ▷ (ihom (∏ᶜ fun _ : Fin e₂ ↦ X)).obj X) ≫
        ihomPartialComp X ((pnatPartialArity d e₁ : ℕ+) : ℕ) (e₂ : ℕ)
          (pnatPartialSlotInl hne) =
      (α_ _ _ _).hom ≫
        ((ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X ◁ prodSwap _ _) ≫
        (α_ _ _ _).inv ≫
        (ihomPartialComp X (d : ℕ) (e₂ : ℕ) i₂ ▷ (ihom (∏ᶜ fun _ : Fin e₁ ↦ X)).obj X) ≫
        ihomPartialComp X ((pnatPartialArity d e₂ : ℕ+) : ℕ) (e₁ : ℕ)
          (pnatPartialSlotInl hne.symm) ≫
        ihomReindex X (pnatGraftCommEquiv hne) := by
  exact ihomEndOperad_partialComp_comm_aux X d e₁ e₂ hne

/-- The internal endomorphism positive-arity operad `ihomEndOperad X` on `X : C` in a Cartesian
closed monoidal category, with arity-`d` object `(ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X`. -/
@[expose] noncomputable def ihomEndOperad (X : C) : InternalPosOperad C where
  obj d := (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X
  unit := ihomUnit X
  reindex e := ihomReindex X e
  partialComp d e i := ihomPartialComp X (d : ℕ) (e : ℕ) i
  reindex_refl d := ihomEndOperad_reindex_refl X d
  reindex_trans e₁ e₂ := ihomEndOperad_reindex_trans X e₁ e₂
  partialComp_unit_left e := ihomEndOperad_partialComp_unit_left X e
  partialComp_unit_right d i := ihomEndOperad_partialComp_unit_right X d i
  partialComp_reindex {_ _ _ _} σ {_ _} hσ τ := ihomEndOperad_partialComp_reindex X σ hσ τ
  partialComp_assoc d e k i j := ihomEndOperad_partialComp_assoc X d e k i j
  partialComp_comm d e₁ e₂ {_ _} hne := ihomEndOperad_partialComp_comm X d e₁ e₂ hne

/-- Object component of `ihomEndOperad X` at positive arity `d`. -/
@[simp]
lemma ihomEndOperad_obj (X : C) (d : ℕ+) :
    (ihomEndOperad X).obj d = (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X := by rfl

/-- Unit of `ihomEndOperad X`. -/
@[simp]
lemma ihomEndOperad_unit (X : C) : (ihomEndOperad X).unit = ihomUnit X := by rfl

/-- Reindexing of `ihomEndOperad X`. -/
@[simp]
lemma ihomEndOperad_reindex (X : C) {d d' : ℕ+} (e : Fin d' ≃ Fin d) :
    (ihomEndOperad X).reindex e = ihomReindex X e := by rfl

/-- Partial composition of `ihomEndOperad X`. -/
@[simp]
lemma ihomEndOperad_partialComp (X : C) (d e : ℕ+) (i : Fin d) :
    (ihomEndOperad X).partialComp d e i = ihomPartialComp X (d : ℕ) (e : ℕ) i := by rfl

end IhomEndOperad

end Papers.arxiv_2402_19077
