module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Gogioso, Vincent Wang-Maścianica,
   Muhammad Hamza Waseem, Carlo Maria Scandolo, Bob Coecke, "Constructor Theory as Process
   Theory", arXiv:2401.05364 (arXiv:2401.05364v1), https://arxiv.org/abs/2401.05364v1, DOI:
   https://doi.org/10.4204/EPTCS.397.9. Copyright (c) 2023 S. Gogioso, V. Wang-Maścianica,
   M. H. Waseem, C. M. Scandolo and B. Coecke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory
public import Mathlib.Data.Fin.Basic

/-!
# Conceivable Tasks in the Category of Relations

This module formalizes the process-theoretic universe of conceivable tasks from Section 2 of
Gogioso, Wang-Maścianica, Waseem, Scandolo, and Coecke, *Constructor Theory as Process Theory*
(`arXiv:2401.05364v1`, lines 188–355), under standard Lean axioms.

Conceivable tasks are modeled as morphisms in `CategoryTheory.RelCat`, the category of sets (types
in `Type u`) and binary relations (`SetRel`). Mathlib's categorical composition `f ≫ g` in `RelCat`
is diagram-order sequential composition (`f` followed by `g`), corresponding to traditional
composition $\mathfrak{B} \circ \mathfrak{A}$ when `f` represents $\mathfrak{A} : X \to Y$ and `g`
represents $\mathfrak{B} : Y \to Z$.

## Main declarations

* `ofType`, `asType`, `mkRel`: type-level bridge between `Type u` and `CategoryTheory.RelCat.{u}`,
  together with relational membership characterizations (`mkRel_rel`, `mem_id_rel_ofType`,
  `mem_comp_rel_ofType`, `mem_comp_rel`, `mem_id_rel`).
* Scoped `MonoidalCategoryStruct`, `MonoidalCategory`, `BraidedCategory`, and `SymmetricCategory`
  instances on `CategoryTheory.RelCat.{u}`, explicit swap coherence theorems
  (`braiding_hom_comp_braiding_hom`, `tensorHom_comp_braiding`, `braiding_hexagon_forward`,
  `braiding_hexagon_reverse`), and `Monoidal` and `Braided` instances on `RelCat.graphFunctor`
  (`graphFunctor_map_tensorHom`).
* `relDagger`: relational transpose ($\dagger$-involution on morphisms of `RelCat`), with coherence
  laws for sequential and parallel composition, braiding, unitors, associators, and equivalences.
* `RelSubSMC`, `conceivableTasksSubSMC`, `EndoRel`, `endoRelProp`, `EndoRelCat`,
  `endoRelCatDagger`, `IsTotalRel`, `IsDeterministicRel`, `IsTotalDeterministic`, `setSubSMC`,
  `bijSubSMC`: symmetric monoidal subcategories of `RelCat`, the wide monoidal dagger subcategory
  of endo-relations (`not_endoRelProp_braiding_of_ne`, `endoRel_swap_dom_ne_cod_discrepancy`), and
  the sub-SMCs of total deterministic functions and bijections.
* `copyMap`, `discardMap`, `relCommComon`, `matchMap`: copy ($\delta_X$), discarding ($\epsilon_X$),
  the bundled commutative comonoid `(X, copyMap X, discardMap X)` in `CommComon RelCat`, and the
  partial match map ($\delta_X^\dagger$).
* `attrRel`, `attrEquiv`, `stateAttr`, `trivialAttr`, `testRel`, `testEquiv`: relational
  representation of attributes ($S \subseteq X$ as $1 \to X$), singleton states, trivial attributes
  ($\eta_X = \epsilon_X^\dagger$), and tests ($S^\dagger : X \to 1$).
* `precondTask`, `precondDiscardTask`, `postcondTask`, `postcondDiscardTask`, `prePostcondTask`:
  pre-conditioning, post-conditioning, and simultaneous pre/post-conditioning of tasks against
  attributes, together with their exact set-builder characterizations.

## Source correspondence

* Section 2, Remark 2.1 and lines 195–259: `RelCat` monoidal, symmetric, and transpose (`relDagger`)
  structures, swap involution `braiding_hom_comp_braiding_hom`, swap naturality
  `tensorHom_comp_braiding`, hexagon laws `braiding_hexagon_forward` and
  `braiding_hexagon_reverse` (`\tikzfig{symeqs}`), and `graphFunctor_map_tensorHom`.
* Section 2, Remark 2.2 and lines 261–265: `RelSubSMC`, `conceivableTasksSubSMC`, `EndoRel`,
  `endoRelProp`, `EndoRelCat`, `endoRelCatDagger`, `IsTotalDeterministic`, `setSubSMC`
  ($\mathbf{Set} \subseteq \mathbf{Rel}$), and `bijSubSMC`.
* Section 2, lines 266–304 and 323–327: `copyMap`, `discardMap`, commutative comonoid equations
  (`\tikzfig{copydeleqs}`), `relCommComon`, terminality of the unit in `Set` versus `Rel`,
  `matchMap`, `attrRel`, `stateAttr`, `trivialAttr`, and `testRel`.
* Section 2, Definition 2.3 (lines 305–322), Definition 2.4 (lines 328–345), and Remark 2.5
  (lines 346–355): `precondTask`, `precondDiscardTask`, `postcondTask`, `postcondDiscardTask`, and
  `prePostcondTask`.

## Formalization Notes

* Section 2, Remark 2.2 (lines 261–263) of `arXiv:2401.05364v1` describes the category
  $\mathbf{EndoRel}$ of sets and endo-relations $R : X \to X$ as a sub-$\dagger$-SMC of
  $\mathbf{Rel}$. While endo-relations are closed under identities, sequential composition,
  whiskering/parallel composition, transpose (`EndoRelCat`, `endoRelCatDagger`), and self-swaps
  $\sigma_{X, X}$ (`isEndoRelHom_braiding_self`), for distinct nonempty sets $X$ and $Y$ the
  Cartesian products $X \times Y$ and $Y \times X$ are unequal
  (`endoRel_swap_dom_ne_cod_discrepancy`), so the swap $\sigma_{X, Y} : X \times Y \to Y \times X$
  has distinct domain and codomain and does not belong to $\mathbf{EndoRel}$
  (`not_endoRelProp_braiding_of_ne`).
* Section 2, Definition 2.4 (lines 333 and 341) and Remark 2.5 (line 351) of `arXiv:2401.05364v1`
  write $\mathrm{id}_X$ instead of $\mathrm{id}_Y$ on the first output factor of
  $\mathfrak{A} : X \to Y \times Z$ (respectively $\mathfrak{A} : X \times Z \to Y \times W$) in
  $(\mathrm{id}_X \times S^\dagger) \circ \mathfrak{A}$,
  $(\mathrm{id}_X \times \epsilon_Z) \circ \mathfrak{A}$, and
  $(\mathrm{id}_X \times Q^\dagger) \circ \mathfrak{A} \circ (\mathrm{id}_X \times P)$. In typed
  `RelCat`, `postcondTask`, `postcondDiscardTask`, and `prePostcondTask` whisker on `ofType Y`,
  matching the right-hand set-builder formulas in the paper; `untyped_postcond_id_dom_discrepancy`
  exhibits a concrete witness on disjoint subsets of `Fin 2` where untyped post-composition with
  $\mathrm{id}_X$ yields $\emptyset$ instead of the intended post-conditioned relation.
-/

public section

namespace Papers.arxiv_2401_05364

open CategoryTheory MonoidalCategory

universe u

/-! ### `RelCat` Type Bridge and Relational Morphism API -/

/-- View a type `X : Type u` as an object of `CategoryTheory.RelCat.{u}` via `graphFunctor`. -/
abbrev ofType (X : Type u) : RelCat.{u} := RelCat.graphFunctor.obj X

/-- View an object `X : CategoryTheory.RelCat.{u}` as its underlying carrier `Type u`. -/
abbrev asType (X : RelCat.{u}) : Type u := X

/-- Construct a morphism `ofType X ⟶ ofType Y` in `RelCat` from `R : SetRel X Y`. -/
def mkRel {X Y : Type u} (R : SetRel X Y) : ofType X ⟶ ofType Y := .ofRel R

theorem mkRel_def {X Y : Type u} (R : SetRel X Y) : mkRel R = .ofRel R := by rfl
@[simp] theorem mkRel_rel {X Y : Type u} (R : SetRel X Y) : (mkRel R).rel = R := by rfl

/-- Two morphisms in `RelCat` are equal when they relate the same input-output pairs. -/
theorem hom_ext {X Y : RelCat.{u}} {f g : X ⟶ Y}
    (h : ∀ (x : asType X) (y : asType Y), (x, y) ∈ f.rel ↔ (x, y) ∈ g.rel) : f = g := by
  apply RelCat.Hom.ext; ext ⟨x, y⟩; exact h x y

/-- Extensionality for morphisms `ofType X ⟶ ofType Y` between embedded `Type u` objects. -/
theorem ofType_hom_ext {X Y : Type u} {f g : ofType X ⟶ ofType Y}
    (h : ∀ (x : X) (y : Y), (x, y) ∈ f.rel ↔ (x, y) ∈ g.rel) : f = g := by
  apply RelCat.Hom.ext; ext ⟨x, y⟩; exact h x y

@[grind =] theorem mem_id_rel {X : RelCat.{u}} (x x' : asType X) :
    (x, x') ∈ (𝟙 X : X ⟶ X).rel ↔ x = x' := Iff.rfl

@[simp, grind =] theorem mem_id_rel_ofType {X : Type u} (x x' : X) :
    (x, x') ∈ (SetRel.id : SetRel (ofType X) (ofType X)) ↔ x = x' := Iff.rfl

/-- Diagram-order composition `f ≫ g` in `RelCat` (`g ∘ f` in traditional relational notation)
relates `x` to `z` iff there exists `y` with `(x, y) ∈ f.rel` and `(y, z) ∈ g.rel`. -/
@[grind =] theorem mem_comp_rel {X Y Z : RelCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : asType X) (z : asType Z) :
    (x, z) ∈ (f ≫ g).rel ↔ ∃ y : asType Y, (x, y) ∈ f.rel ∧ (y, z) ∈ g.rel := Iff.rfl

@[simp, grind =] theorem mem_comp_rel_ofType {X Y Z : Type u} (R : SetRel (ofType X) (ofType Y))
    (S : SetRel (ofType Y) (ofType Z)) (x : X) (z : Z) :
    (x, z) ∈ R.comp S ↔ ∃ y : Y, (x, y) ∈ R ∧ (y, z) ∈ S := Iff.rfl

@[grind =] theorem mem_graphFunctor_map_rel {X Y : Type u} (f : X ⟶ Y) (x : X) (y : Y) :
    (x, y) ∈ (RelCat.graphFunctor.map f).rel ↔ f x = y := Iff.rfl

/-! ### Symmetric Monoidal Structure on `RelCat` -/

/-- Parallel composition data on `RelCat.{u}`: Cartesian product on objects, `PUnit` unit,
componentwise parallel composition of relations, and structural isomorphisms via `graphFunctor`. -/
scoped instance instMonoidalCategoryStructRelCat : MonoidalCategoryStruct RelCat.{u} where
  tensorObj X Y := ofType (asType X × asType Y)
  whiskerLeft _ _ _ g := mkRel {((x, y), (x', z)) | x = x' ∧ (y, z) ∈ g.rel}
  whiskerRight f _ := mkRel {((x, z), (y, z')) | (x, y) ∈ f.rel ∧ z = z'}
  tensorHom f g := mkRel {((x, z), (y, w)) | (x, y) ∈ f.rel ∧ (z, w) ∈ g.rel}
  tensorUnit := ofType PUnit.{u + 1}
  associator X Y Z := RelCat.graphFunctor.mapIso (α_ (asType X) (asType Y) (asType Z))
  leftUnitor X := RelCat.graphFunctor.mapIso (λ_ (asType X))
  rightUnitor X := RelCat.graphFunctor.mapIso (ρ_ (asType X))

@[simp, grind =] theorem mem_tensorHom_rel {X Y Z W : RelCat.{u}} (f : X ⟶ Y) (g : Z ⟶ W)
    (x : asType X) (z : asType Z) (y : asType Y) (w : asType W) :
    ((x, z), (y, w)) ∈ (f ⊗ₘ g).rel ↔ (x, y) ∈ f.rel ∧ (z, w) ∈ g.rel := Iff.rfl

@[simp, grind =] theorem mem_whiskerLeft_rel (X : RelCat.{u}) {Y Z : RelCat.{u}} (g : Y ⟶ Z)
    (x x' : asType X) (y : asType Y) (z : asType Z) :
    ((x, y), (x', z)) ∈ (X ◁ g).rel ↔ x = x' ∧ (y, z) ∈ g.rel := Iff.rfl

@[simp, grind =] theorem mem_whiskerRight_rel {X Y : RelCat.{u}} (f : X ⟶ Y) (Z : RelCat.{u})
    (x : asType X) (z : asType Z) (y : asType Y) (z' : asType Z) :
    ((x, z), (y, z')) ∈ (f ▷ Z).rel ↔ (x, y) ∈ f.rel ∧ z = z' := Iff.rfl

@[simp, grind =] theorem mem_associator_hom_rel (X Y Z : RelCat.{u})
    (x x' : asType X) (y y' : asType Y) (z z' : asType Z) :
    (((x, y), z), (x', (y', z'))) ∈ (α_ X Y Z).hom.rel ↔ x = x' ∧ y = y' ∧ z = z' :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
    congrArg (Prod.snd ∘ Prod.snd) h⟩, fun ⟨hx, hy, hz⟩ => by subst hx hy hz; rfl⟩

@[simp, grind =] theorem mem_associator_inv_rel (X Y Z : RelCat.{u})
    (x x' : asType X) (y y' : asType Y) (z z' : asType Z) :
    ((x, (y, z)), ((x', y'), z')) ∈ (α_ X Y Z).inv.rel ↔ x = x' ∧ y = y' ∧ z = z' :=
  ⟨fun h => ⟨congrArg (Prod.fst ∘ Prod.fst) h, congrArg (Prod.snd ∘ Prod.fst) h,
    congrArg Prod.snd h⟩, fun ⟨hx, hy, hz⟩ => by subst hx hy hz; rfl⟩

@[simp, grind =] theorem mem_leftUnitor_hom_rel (X : RelCat.{u}) (u : PUnit.{u + 1})
    (x x' : asType X) : ((u, x), x') ∈ (λ_ X).hom.rel ↔ x = x' := Iff.rfl

@[simp, grind =] theorem mem_leftUnitor_inv_rel (X : RelCat.{u}) (x : asType X) (u : PUnit.{u + 1})
    (x' : asType X) : (x, (u, x')) ∈ (λ_ X).inv.rel ↔ x = x' :=
  ⟨fun h => congrArg Prod.snd h, fun hx => hx ▸ Prod.ext (Subsingleton.elim PUnit.unit u) rfl⟩

@[simp, grind =] theorem mem_rightUnitor_hom_rel (X : RelCat.{u}) (x : asType X) (u : PUnit.{u + 1})
    (x' : asType X) : ((x, u), x') ∈ (ρ_ X).hom.rel ↔ x = x' := Iff.rfl

@[simp, grind =] theorem mem_rightUnitor_inv_rel (X : RelCat.{u}) (x x' : asType X)
    (u : PUnit.{u + 1}) : (x, (x', u)) ∈ (ρ_ X).inv.rel ↔ x = x' :=
  ⟨fun h => congrArg Prod.fst h, fun hx => hx ▸ Prod.ext rfl (Subsingleton.elim PUnit.unit u)⟩

/-- Monoidal category structure on `RelCat.{u}` under Cartesian product and parallel composition. -/
scoped instance instMonoidalCategoryRelCat : MonoidalCategory RelCat.{u} where
  tensorHom_def f g := by
    apply RelCat.Hom.ext; ext ⟨⟨x, z⟩, ⟨y, w⟩⟩
    exact ⟨fun ⟨hxy, hzw⟩ => ⟨(y, z), ⟨hxy, rfl⟩, ⟨rfl, hzw⟩⟩,
      fun ⟨⟨y', z'⟩, ⟨hxy', hz⟩, ⟨hy, hzw⟩⟩ => ⟨hy ▸ hxy', hz.symm ▸ hzw⟩⟩
  id_tensorHom_id X Y := by
    apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨hx, hy⟩ => Prod.ext hx hy, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply RelCat.Hom.ext; ext ⟨⟨x, z⟩, ⟨y, w⟩⟩
    exact ⟨fun ⟨⟨u, v⟩, ⟨hxu, hzv⟩, ⟨huy, hvw⟩⟩ => ⟨⟨u, hxu, huy⟩, ⟨v, hzv, hvw⟩⟩,
      fun ⟨⟨u, hxu, huy⟩, ⟨v, hzv, hvw⟩⟩ => ⟨(u, v), ⟨hxu, hzv⟩, ⟨huy, hvw⟩⟩⟩
  whiskerLeft_id X Y := by
    apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨hx, hy⟩ => Prod.ext hx hy, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  id_whiskerRight X Y := by
    apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨hx, hy⟩ => Prod.ext hx hy, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  associator_naturality f₁ f₂ f₃ := by
    apply RelCat.Hom.ext; ext ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨y₁, ⟨y₂, y₃⟩⟩⟩
    exact ⟨fun ⟨_, ⟨⟨h₁, h₂⟩, h₃⟩, hα⟩ => by cases hα; exact ⟨(x₁, (x₂, x₃)), rfl, h₁, h₂, h₃⟩,
      fun ⟨_, hα, h₁, h₂, h₃⟩ => by cases hα; exact ⟨((y₁, y₂), y₃), ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩⟩
  leftUnitor_naturality f := by
    apply RelCat.Hom.ext; ext ⟨⟨u, x⟩, y⟩
    refine ⟨fun ⟨⟨_, _⟩, ⟨_, hxy'⟩, hy⟩ => ⟨x, rfl, hy ▸ hxy'⟩, fun ⟨x', hx, hx'y⟩ => ?_⟩
    have hx' : x = x' := hx; subst hx'; exact ⟨(u, y), ⟨rfl, hx'y⟩, rfl⟩
  rightUnitor_naturality f := by
    apply RelCat.Hom.ext; ext ⟨⟨x, u⟩, y⟩
    refine ⟨fun ⟨⟨_, _⟩, ⟨hxy', _⟩, hy⟩ => ⟨x, rfl, hy ▸ hxy'⟩, fun ⟨x', hx, hx'y⟩ => ?_⟩
    have hx' : x = x' := hx; subst hx'; exact ⟨(y, u), ⟨hx'y, rfl⟩, rfl⟩
  pentagon W X Y Z := by
    apply RelCat.Hom.ext; ext ⟨⟨⟨⟨w, x⟩, y⟩, z⟩, ⟨w', ⟨x', ⟨y', z'⟩⟩⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨hα₁, hz₁⟩, ⟨_, ⟨_, _⟩⟩, hα₂, hw, hα₃⟩ => by
      cases hz₁; cases hw; cases hα₁; cases hα₂; cases hα₃; exact ⟨((w, x), (y, z)), rfl, rfl⟩,
      fun ⟨⟨_, _⟩, hα₁, hα₂⟩ => by
      cases hα₁; cases hα₂; exact ⟨((w, (x, y)), z), ⟨rfl, rfl⟩, (w, ((x, y), z)), rfl, rfl, rfl⟩⟩
  triangle X Y := by
    apply RelCat.Hom.ext; ext ⟨⟨⟨x, u⟩, y⟩, ⟨x', y'⟩⟩
    refine ⟨fun ⟨⟨_, ⟨_, _⟩⟩, hα, hx, hy⟩ => by cases hα; exact ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ?_⟩
    have hx' : x = x' := hx; have hy' : y = y' := hy
    subst hx' hy'; exact ⟨(x, (u, y)), rfl, rfl, rfl⟩

/-- Braided monoidal structure on `RelCat.{u}` given by the coordinate-swap relation. -/
scoped instance instBraidedCategoryRelCat : BraidedCategory RelCat.{u} where
  braiding X Y := RelCat.graphFunctor.mapIso (β_ (asType X) (asType Y))
  braiding_naturality_right X {Y Z} f := by
    apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨z, x'⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨hx, hyz₁⟩, hβ⟩ => by cases hx; cases hβ; exact ⟨(y, x), rfl, hyz₁, rfl⟩,
      fun ⟨⟨_, _⟩, hβ, hy₁z, hx⟩ => by cases hβ; cases hx; exact ⟨(x, z), ⟨rfl, hy₁z⟩, rfl⟩⟩
  braiding_naturality_left {X Y} f Z := by
    apply RelCat.Hom.ext; ext ⟨⟨x, z⟩, ⟨z', y⟩⟩
    exact ⟨fun ⟨⟨_, _⟩, ⟨hxy₁, hz⟩, hβ⟩ => by cases hz; cases hβ; exact ⟨(z, x), rfl, rfl, hxy₁⟩,
      fun ⟨⟨_, _⟩, hβ, hz, hx₁y⟩ => by cases hβ; cases hz; exact ⟨(y, z), ⟨hx₁y, rfl⟩, rfl⟩⟩
  hexagon_forward X Y Z := by
    apply RelCat.Hom.ext; ext ⟨⟨⟨x, y⟩, z⟩, ⟨y', ⟨z', x'⟩⟩⟩
    exact ⟨fun ⟨_, hα₁, _, hβ, hα₂⟩ => by
      cases hα₁; cases hβ; cases hα₂
      exact ⟨((y, x), z), ⟨rfl, rfl⟩, (y, (x, z)), rfl, rfl, rfl⟩,
      fun ⟨⟨⟨_, _⟩, _⟩, ⟨hβ₁, hz⟩, ⟨_, ⟨_, _⟩⟩, hα, hy, hβ₂⟩ => by
      cases hz; cases hβ₁; cases hα; cases hy; cases hβ₂
      exact ⟨(x, (y, z)), rfl, ((y, z), x), rfl, rfl⟩⟩
  hexagon_reverse X Y Z := by
    apply RelCat.Hom.ext; ext ⟨⟨x, ⟨y, z⟩⟩, ⟨⟨z', x'⟩, y'⟩⟩
    exact ⟨fun ⟨_, hα₁, _, hβ, hα₂⟩ => by
      cases hα₁; cases hβ; cases hα₂
      exact ⟨(x, (z, y)), ⟨rfl, rfl⟩, ((x, z), y), rfl, rfl, rfl⟩,
      fun ⟨⟨_, ⟨_, _⟩⟩, ⟨hx, hβ₁⟩, ⟨⟨_, _⟩, _⟩, hα, hβ₂, hy⟩ => by
      cases hx; cases hβ₁; cases hα; cases hy; cases hβ₂
      exact ⟨((x, y), z), rfl, (z, (x, y)), rfl, rfl⟩⟩

@[simp, grind =] theorem mem_braiding_hom_rel (X Y : RelCat.{u})
    (x : asType X) (y : asType Y) (y' : asType Y) (x' : asType X) :
    ((x, y), (y', x')) ∈ (β_ X Y).hom.rel ↔ y' = y ∧ x' = x :=
  ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
    fun ⟨hy, hx⟩ => by subst hy hx; rfl⟩

@[simp, grind =] theorem mem_braiding_inv_rel (X Y : RelCat.{u})
    (y : asType Y) (x : asType X) (x' : asType X) (y' : asType Y) :
    ((y, x), (x', y')) ∈ (β_ X Y).inv.rel ↔ x' = x ∧ y' = y :=
  ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
    fun ⟨hx, hy⟩ => by subst hx hy; rfl⟩

/-- Symmetric monoidal category structure on `RelCat.{u}`. -/
scoped instance instSymmetricCategoryRelCat : SymmetricCategory RelCat.{u} where
  symmetry X Y := by
    apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    exact ⟨fun ⟨_, h₁, h₂⟩ => by cases h₁; exact h₂, fun h => by cases h; exact ⟨(y, x), rfl, rfl⟩⟩

/-- Swap involution law: composing two symmetry morphisms returns the identity on `X ⊗ Y`. -/
theorem braiding_hom_comp_braiding_hom (X Y : RelCat.{u}) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := SymmetricCategory.symmetry X Y

/-- The inverse of the swap isomorphism `β_ X Y` is the swap `β_ Y X`. -/
theorem braiding_inv_eq_braiding_hom (X Y : RelCat.{u}) :
    (β_ X Y).inv = (β_ Y X).hom := (SymmetricCategory.braiding_swap_eq_inv_braiding X Y).symm

/-- Naturality of the symmetry swap with respect to parallel composition of relations. -/
theorem tensorHom_comp_braiding {X Y Z W : RelCat.{u}} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g) ≫ (β_ Y W).hom = (β_ X Z).hom ≫ (g ⊗ₘ f) := BraidedCategory.braiding_naturality f g

/-- Forward hexagon coherence identity for the swap isomorphism in `RelCat`. -/
theorem braiding_hexagon_forward (X Y Z : RelCat.{u}) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) :=
  BraidedCategory.hexagon_forward X Y Z

/-- Reverse hexagon coherence identity for the swap isomorphism in `RelCat`. -/
theorem braiding_hexagon_reverse (X Y Z : RelCat.{u}) :
    (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) :=
  BraidedCategory.hexagon_reverse X Y Z

/-- Strong monoidal structure on `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`. -/
scoped instance instMonoidalGraphFunctor : RelCat.graphFunctor.{u}.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => by
        apply RelCat.Hom.ext; ext ⟨⟨x, z⟩, ⟨y, z'⟩⟩
        exact ⟨fun ⟨⟨_, _⟩, ⟨hxy₁, hz⟩, h⟩ => by
            cases hz; cases h; exact ⟨(x, z), rfl, Prod.ext hxy₁ rfl⟩,
          fun ⟨⟨_, _⟩, h₁, h₂⟩ => by
            cases h₁; exact ⟨(y, z'), ⟨congrArg Prod.fst h₂, congrArg Prod.snd h₂⟩, rfl⟩⟩
      μIso_hom_natural_right := fun X f => by
        apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨x', z⟩⟩
        exact ⟨fun ⟨⟨_, _⟩, ⟨hx, hyz₁⟩, h⟩ => by
            cases hx; cases h; exact ⟨(x, y), rfl, Prod.ext rfl hyz₁⟩,
          fun ⟨⟨_, _⟩, h₁, h₂⟩ => by
            cases h₁; exact ⟨(x', z), ⟨congrArg Prod.fst h₂, congrArg Prod.snd h₂⟩, rfl⟩⟩
      associativity := fun X Y Z => by
        apply RelCat.Hom.ext; ext ⟨⟨⟨x, y⟩, z⟩, ⟨x', ⟨y', z'⟩⟩⟩
        exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, ⟨h₁, hz⟩, ⟨⟨_, _⟩, _⟩, h₂, h₃⟩ => by
            cases hz; cases h₁; cases h₂; cases h₃
            exact ⟨(x, (y, z)), rfl, (x, (y, z)), ⟨rfl, rfl⟩, rfl⟩,
          fun ⟨⟨_, ⟨_, _⟩⟩, h₁, ⟨_, ⟨_, _⟩⟩, ⟨hx, h₂⟩, h₃⟩ => by
            cases h₁; cases hx; cases h₂; cases h₃
            exact ⟨((x, y), z), ⟨rfl, rfl⟩, ((x, y), z), rfl, rfl⟩⟩
      left_unitality := fun X => by
        apply RelCat.Hom.ext; ext ⟨⟨u, x⟩, x'⟩
        exact ⟨fun h => by cases h; exact ⟨(u, x), ⟨rfl, rfl⟩, (u, x), rfl, rfl⟩,
          fun ⟨⟨_, _⟩, ⟨_, hx⟩, ⟨_, _⟩, h₂, h₃⟩ => by cases hx; cases h₂; exact h₃⟩
      right_unitality := fun X => by
        apply RelCat.Hom.ext; ext ⟨⟨x, u⟩, x'⟩
        exact ⟨fun h => by cases h; exact ⟨(x, u), ⟨rfl, rfl⟩, (x, u), rfl, rfl⟩,
          fun ⟨⟨_, _⟩, ⟨hx, _⟩, ⟨_, _⟩, h₂, h₃⟩ => by cases hx; cases h₂; exact h₃⟩ }

@[simp] theorem graphFunctor_ε : Functor.LaxMonoidal.ε RelCat.graphFunctor.{u} = 𝟙 _ := rfl
@[simp] theorem graphFunctor_η : Functor.OplaxMonoidal.η RelCat.graphFunctor.{u} = 𝟙 _ := rfl
@[simp] theorem graphFunctor_μ (X Y : Type u) :
    Functor.LaxMonoidal.μ RelCat.graphFunctor.{u} X Y = 𝟙 _ := rfl
@[simp] theorem graphFunctor_δ (X Y : Type u) :
    Functor.OplaxMonoidal.δ RelCat.graphFunctor.{u} X Y = 𝟙 _ := rfl

/-- `RelCat.graphFunctor` strictly commutes with parallel composition of morphisms. -/
theorem graphFunctor_map_tensorHom {X Y Z W : Type u} (f : X ⟶ Y) (g : Z ⟶ W) :
    RelCat.graphFunctor.map (f ⊗ₘ g) = RelCat.graphFunctor.map f ⊗ₘ RelCat.graphFunctor.map g := by
  apply RelCat.Hom.ext; ext ⟨⟨x, z⟩, ⟨y, w⟩⟩
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂⟩

/-- Braided (symmetric) monoidal functor structure on `RelCat.graphFunctor`. -/
scoped instance instBraidedGraphFunctor : RelCat.graphFunctor.{u}.Braided where
  braided X Y := by
    apply RelCat.Hom.ext; ext ⟨⟨x, y⟩, ⟨y', x'⟩⟩
    exact ⟨fun ⟨_, h₁, h₂⟩ => by cases h₁; exact ⟨(y', x'), h₂, rfl⟩,
      fun ⟨_, h₁, h₂⟩ => by cases h₁; exact ⟨(x, y), rfl, h₂⟩⟩

/-! ### Relational Transpose (Dagger Structure) -/

/-- The transpose (dagger) `A† : Y ⟶ X` of a conceivable task `A : X ⟶ Y`, obtained by reversing
all input-output pairs. -/
def relDagger {X Y : RelCat.{u}} (A : X ⟶ Y) : Y ⟶ X := .ofRel A.rel.inv

theorem relDagger_def {X Y : RelCat.{u}} (A : X ⟶ Y) : relDagger A = .ofRel A.rel.inv := by rfl

@[simp, grind =] theorem mem_relDagger_rel {X Y : RelCat.{u}} (A : X ⟶ Y)
    (y : asType Y) (x : asType X) : (y, x) ∈ (relDagger A).rel ↔ (x, y) ∈ A.rel := Iff.rfl

@[simp] theorem relDagger_relDagger {X Y : RelCat.{u}} (A : X ⟶ Y) :
    relDagger (relDagger A) = A := by apply RelCat.Hom.ext; rfl

@[simp] theorem relDagger_id (X : RelCat.{u}) : relDagger (𝟙 X) = 𝟙 X := by
  apply RelCat.Hom.ext; ext ⟨x, x'⟩; exact eq_comm

@[simp] theorem relDagger_comp {X Y Z : RelCat.{u}} (A : X ⟶ Y) (B : Y ⟶ Z) :
    relDagger (A ≫ B) = relDagger B ≫ relDagger A := by
  apply RelCat.Hom.ext; ext ⟨z, x⟩; exact exists_congr fun _ => and_comm

@[simp] theorem relDagger_tensorHom {X Y Z W : RelCat.{u}} (A : X ⟶ Y) (B : Z ⟶ W) :
    relDagger (A ⊗ₘ B) = relDagger A ⊗ₘ relDagger B := by apply RelCat.Hom.ext; rfl

@[simp] theorem relDagger_whiskerLeft (X : RelCat.{u}) {Y Z : RelCat.{u}} (B : Y ⟶ Z) :
    relDagger (X ◁ B) = X ◁ relDagger B := by
  apply RelCat.Hom.ext; ext ⟨⟨x, z⟩, ⟨x', y⟩⟩; exact and_congr_left' eq_comm

@[simp] theorem relDagger_whiskerRight {X Y : RelCat.{u}} (A : X ⟶ Y) (Z : RelCat.{u}) :
    relDagger (A ▷ Z) = relDagger A ▷ Z := by
  apply RelCat.Hom.ext; ext ⟨⟨y, z⟩, ⟨x, z'⟩⟩; exact and_congr_right' eq_comm

@[simp] theorem relDagger_braiding_hom (X Y : RelCat.{u}) :
    relDagger (β_ X Y).hom = (β_ Y X).hom := by
  apply hom_ext; rintro ⟨y, x⟩ ⟨x', y'⟩
  exact ⟨fun h => let ⟨hy, hx⟩ := (mem_braiding_hom_rel X Y x' y' y x).mp h
    (mem_braiding_hom_rel Y X y x x' y').mpr ⟨hx.symm, hy.symm⟩,
    fun h => let ⟨hx, hy⟩ := (mem_braiding_hom_rel Y X y x x' y').mp h
    (mem_braiding_hom_rel X Y x' y' y x).mpr ⟨hy.symm, hx.symm⟩⟩

@[simp] theorem relDagger_braiding_inv (X Y : RelCat.{u}) :
    relDagger (β_ X Y).inv = (β_ Y X).inv := by
  apply hom_ext; rintro ⟨x, y⟩ ⟨y', x'⟩
  exact ⟨fun h => let ⟨hx, hy⟩ := (mem_braiding_inv_rel X Y y' x' x y).mp h
    (mem_braiding_inv_rel Y X x y y' x').mpr ⟨hy.symm, hx.symm⟩,
    fun h => let ⟨hy, hx⟩ := (mem_braiding_inv_rel Y X x y y' x').mp h
    (mem_braiding_inv_rel X Y y' x' x y).mpr ⟨hx.symm, hy.symm⟩⟩

@[simp] theorem relDagger_associator_hom (X Y Z : RelCat.{u}) :
    relDagger (α_ X Y Z).hom = (α_ X Y Z).inv := by
  apply hom_ext; rintro ⟨x, ⟨y, z⟩⟩ ⟨⟨x', y'⟩, z'⟩
  exact ⟨fun h => let ⟨hx, hy, hz⟩ := (mem_associator_hom_rel X Y Z x' x y' y z' z).mp h
    (mem_associator_inv_rel X Y Z x x' y y' z z').mpr ⟨hx.symm, hy.symm, hz.symm⟩,
    fun h => let ⟨hx, hy, hz⟩ := (mem_associator_inv_rel X Y Z x x' y y' z z').mp h
    (mem_associator_hom_rel X Y Z x' x y' y z' z).mpr ⟨hx.symm, hy.symm, hz.symm⟩⟩

@[simp] theorem relDagger_associator_inv (X Y Z : RelCat.{u}) :
    relDagger (α_ X Y Z).inv = (α_ X Y Z).hom := by
  apply hom_ext; rintro ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  exact ⟨fun h => let ⟨hx, hy, hz⟩ := (mem_associator_inv_rel X Y Z x' x y' y z' z).mp h
    (mem_associator_hom_rel X Y Z x x' y y' z z').mpr ⟨hx.symm, hy.symm, hz.symm⟩,
    fun h => let ⟨hx, hy, hz⟩ := (mem_associator_hom_rel X Y Z x x' y y' z z').mp h
    (mem_associator_inv_rel X Y Z x' x y' y z' z).mpr ⟨hx.symm, hy.symm, hz.symm⟩⟩

@[simp] theorem relDagger_leftUnitor_hom (X : RelCat.{u}) :
    relDagger (λ_ X).hom = (λ_ X).inv := by
  apply hom_ext; rintro x ⟨u, x'⟩
  exact ⟨fun h => (mem_leftUnitor_inv_rel X x u x').mpr
    ((mem_leftUnitor_hom_rel X u x' x).mp h).symm,
    fun h => (mem_leftUnitor_hom_rel X u x' x).mpr ((mem_leftUnitor_inv_rel X x u x').mp h).symm⟩

@[simp] theorem relDagger_leftUnitor_inv (X : RelCat.{u}) :
    relDagger (λ_ X).inv = (λ_ X).hom := by
  apply hom_ext; rintro ⟨u, x⟩ x'
  exact ⟨fun h => (mem_leftUnitor_hom_rel X u x x').mpr
    ((mem_leftUnitor_inv_rel X x' u x).mp h).symm,
    fun h => (mem_leftUnitor_inv_rel X x' u x).mpr ((mem_leftUnitor_hom_rel X u x x').mp h).symm⟩

@[simp] theorem relDagger_rightUnitor_hom (X : RelCat.{u}) :
    relDagger (ρ_ X).hom = (ρ_ X).inv := by
  apply hom_ext; rintro x ⟨x', u⟩
  exact ⟨fun h => (mem_rightUnitor_inv_rel X x x' u).mpr
    ((mem_rightUnitor_hom_rel X x' u x).mp h).symm,
    fun h => (mem_rightUnitor_hom_rel X x' u x).mpr ((mem_rightUnitor_inv_rel X x x' u).mp h).symm⟩

@[simp] theorem relDagger_rightUnitor_inv (X : RelCat.{u}) :
    relDagger (ρ_ X).inv = (ρ_ X).hom := by
  apply hom_ext; rintro ⟨x, u⟩ x'
  exact ⟨fun h => (mem_rightUnitor_hom_rel X x u x').mpr
    ((mem_rightUnitor_inv_rel X x' x u).mp h).symm,
    fun h => (mem_rightUnitor_inv_rel X x' x u).mpr ((mem_rightUnitor_hom_rel X x u x').mp h).symm⟩

/-- For any equivalence `e : X ≃ Y`, the transpose of the graph of `e` is the graph of `e.symm`. -/
theorem relDagger_graphFunctor_equiv {X Y : Type u} (e : X ≃ Y) :
    relDagger (RelCat.graphFunctor.map (TypeCat.ofHom e)) =
      RelCat.graphFunctor.map (TypeCat.ofHom e.symm) := by
  apply RelCat.Hom.ext; ext ⟨y, x⟩
  exact ⟨fun h : e x = y => (e.eq_symm_apply.mpr h).symm,
    fun h : e.symm y = x => e.eq_symm_apply.mp h.symm⟩

/-! ### Symmetric Monoidal Subcategories of `RelCat`, `EndoRel`, and Total Deterministic Tasks -/

/-- A symmetric monoidal subcategory of `RelCat.{u}`, specified by a monoidal predicate `objProp` on
objects and a braiding-stable predicate `homProp` on morphisms between selected objects. -/
structure RelSubSMC where
  /-- Predicate selecting the objects belonging to the sub-SMC. -/
  objProp : ObjectProperty RelCat.{u}
  /-- Closure of `objProp` under the monoidal unit and tensor product. -/
  objMonoidal : objProp.IsMonoidal
  /-- Predicate selecting the morphisms inside `objProp.FullSubcategory` in the sub-SMC. -/
  homProp : MorphismProperty objProp.FullSubcategory
  /-- Closure of `homProp` under identities, composition, tensoring, associators, unitors, and
  braidings. -/
  homBraided : homProp.IsStableUnderBraiding

attribute [instance] RelSubSMC.objMonoidal RelSubSMC.homBraided

namespace RelSubSMC

/-- Underlying category of `D : RelSubSMC.{u}`, inheriting `SymmetricCategory` from Mathlib. -/
abbrev Cat (D : RelSubSMC.{u}) : Type (u + 1) := WideSubcategory D.homProp

/-- The canonical faithful inclusion functor from `D.Cat` into `RelCat.{u}`. -/
@[expose] def inclusion (D : RelSubSMC.{u}) : D.Cat ⥤ RelCat.{u} :=
  wideSubcategoryInclusion D.homProp ⋙ D.objProp.ι

@[simp] theorem inclusion_obj (D : RelSubSMC.{u}) (X : D.Cat) : D.inclusion.obj X = X.obj.obj := rfl
@[simp] theorem inclusion_map (D : RelSubSMC.{u}) {X Y : D.Cat} (f : X ⟶ Y) :
    D.inclusion.map f = f.hom.hom := rfl

/-- The canonical inclusion functor `D.inclusion : D.Cat ⥤ RelCat.{u}` is faithful. -/
instance instFaithfulInclusion (D : RelSubSMC.{u}) : D.inclusion.Faithful :=
  inferInstanceAs (wideSubcategoryInclusion D.homProp ⋙ D.objProp.ι).Faithful

/-- Strong monoidal structure on the inclusion functor `D.inclusion : D.Cat ⥤ RelCat.{u}`. -/
instance instMonoidalInclusion (D : RelSubSMC.{u}) : D.inclusion.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by simp
      μIso_hom_natural_right := fun _ _ => by simp
      associativity := fun _ _ _ => by simp
      left_unitality := fun _ => by simp
      right_unitality := fun _ => by simp }

@[simp] theorem inclusion_ε (D : RelSubSMC.{u}) : Functor.LaxMonoidal.ε D.inclusion = 𝟙 _ := rfl
@[simp] theorem inclusion_η (D : RelSubSMC.{u}) : Functor.OplaxMonoidal.η D.inclusion = 𝟙 _ := rfl
@[simp] theorem inclusion_μ (D : RelSubSMC.{u}) (X Y : D.Cat) :
    Functor.LaxMonoidal.μ D.inclusion X Y = 𝟙 _ := rfl
@[simp] theorem inclusion_δ (D : RelSubSMC.{u}) (X Y : D.Cat) :
    Functor.OplaxMonoidal.δ D.inclusion X Y = 𝟙 _ := rfl

/-- Braided (symmetric) monoidal functor structure on `D.inclusion : D.Cat ⥤ RelCat.{u}`. -/
instance instBraidedInclusion (D : RelSubSMC.{u}) : D.inclusion.Braided where
  braided X Y :=
    (Category.id_comp ((β_ X.obj.obj Y.obj.obj).hom)).trans
      (Category.comp_id ((β_ X.obj.obj Y.obj.obj).hom)).symm

end RelSubSMC

private instance instTopObjectPropertyIsMonoidal :
    (⊤ : ObjectProperty RelCat.{u}).IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial

/-- Construct a wide symmetric monoidal subcategory of `RelCat.{u}` (containing all objects) from a
braiding-stable morphism property on `RelCat.{u}`. -/
def wideRelSubSMC (P : MorphismProperty RelCat.{u}) [P.IsStableUnderBraiding] : RelSubSMC.{u} where
  objProp := ⊤
  objMonoidal := instTopObjectPropertyIsMonoidal
  homProp := P.inverseImage (⊤ : ObjectProperty RelCat.{u}).ι
  homBraided :=
    { toIsMonoidal :=
        { id_mem := fun X => P.id_mem X.obj
          comp_mem := fun f g hf hg => P.comp_mem f.hom g.hom hf hg
          whiskerLeft := fun X _ _ g hg => P.whiskerLeft_mem X.obj g.hom hg
          whiskerRight := fun f hf Y => P.whiskerRight_mem f.hom hf Y.obj }
      associator_hom_mem := fun X Y Z => P.associator_hom_mem X.obj Y.obj Z.obj
      associator_inv_mem := fun X Y Z => P.associator_inv_mem X.obj Y.obj Z.obj
      leftUnitor_hom_mem := fun X => P.leftUnitor_hom_mem X.obj
      leftUnitor_inv_mem := fun X => P.leftUnitor_inv_mem X.obj
      rightUnitor_hom_mem := fun X => P.rightUnitor_hom_mem X.obj
      rightUnitor_inv_mem := fun X => P.rightUnitor_inv_mem X.obj
      braiding_hom_mem := fun X Y => P.braiding_hom_mem X.obj Y.obj
      braiding_inv_mem := fun X Y => P.braiding_inv_mem X.obj Y.obj }

@[simp] theorem wideRelSubSMC_objProp (P : MorphismProperty RelCat.{u}) [P.IsStableUnderBraiding] :
    (wideRelSubSMC P).objProp = (⊤ : ObjectProperty RelCat.{u}) := by rfl

@[simp] theorem wideRelSubSMC_homProp_iff (P : MorphismProperty RelCat.{u})
    [P.IsStableUnderBraiding] {X Y : (wideRelSubSMC P).objProp.FullSubcategory} (f : X ⟶ Y) :
    (wideRelSubSMC P).homProp f ↔ P f.hom := Iff.rfl

private instance instTopMorphismPropertyBraided :
    (⊤ : MorphismProperty RelCat.{u}).IsStableUnderBraiding where
  toIsMonoidal :=
    { id_mem := fun _ => trivial
      comp_mem := fun _ _ _ _ => trivial
      whiskerLeft := fun _ _ _ _ _ => trivial
      whiskerRight := fun _ _ _ => trivial }
  associator_hom_mem _ _ _ := trivial
  associator_inv_mem _ _ _ := trivial
  leftUnitor_hom_mem _ := trivial
  leftUnitor_inv_mem _ := trivial
  rightUnitor_hom_mem _ := trivial
  rightUnitor_inv_mem _ := trivial
  braiding_hom_mem _ _ := trivial
  braiding_inv_mem _ _ := trivial

/-- The maximal sub-SMC of `RelCat.{u}` consisting of all objects and all conceivable tasks. -/
def conceivableTasksSubSMC : RelSubSMC.{u} := wideRelSubSMC (⊤ : MorphismProperty RelCat.{u})

@[simp] theorem conceivableTasksSubSMC_objProp :
    conceivableTasksSubSMC.{u}.objProp = (⊤ : ObjectProperty RelCat.{u}) := by rfl

@[simp] theorem conceivableTasksSubSMC_homProp
    {X Y : conceivableTasksSubSMC.{u}.objProp.FullSubcategory} (f : X ⟶ Y) :
    conceivableTasksSubSMC.{u}.homProp f := trivial

/-- Endo-relations on an object `X` in `RelCat.{u}`, i.e. conceivable tasks `X ⟶ X`. -/
abbrev EndoRel (X : RelCat.{u}) : Type u := X ⟶ X

/-- Predicate characterizing morphisms `A : X ⟶ Y` in `RelCat.{u}` with equal domain and
codomain. -/
def IsEndoRelHom {X Y : RelCat.{u}} (_ : X ⟶ Y) : Prop := X = Y

theorem isEndoRelHom_def {X Y : RelCat.{u}} (A : X ⟶ Y) : IsEndoRelHom A ↔ X = Y := Iff.rfl
@[simp] theorem isEndoRelHom_endoRel {X : RelCat.{u}} (A : EndoRel X) : IsEndoRelHom A := by rfl
theorem isEndoRelHom_id (X : RelCat.{u}) : IsEndoRelHom (𝟙 X) := by rfl

theorem IsEndoRelHom.comp {X Y Z : RelCat.{u}} {A : X ⟶ Y} {B : Y ⟶ Z}
    (hA : IsEndoRelHom A) (hB : IsEndoRelHom B) : IsEndoRelHom (A ≫ B) := hA.trans hB

theorem IsEndoRelHom.relDagger {X Y : RelCat.{u}} {A : X ⟶ Y}
    (hA : IsEndoRelHom A) : IsEndoRelHom (relDagger A) := hA.symm

theorem IsEndoRelHom.tensorHom {X Y Z W : RelCat.{u}} {A : X ⟶ Y} {B : Z ⟶ W}
    (hA : IsEndoRelHom A) (hB : IsEndoRelHom B) : IsEndoRelHom (A ⊗ₘ B) := by
  cases hA; cases hB; rfl

/-- Self-swap `(β_ X X).hom` is an involutive, self-adjoint endo-relation on `X ⊗ X`. -/
theorem isEndoRelHom_braiding_self (X : RelCat.{u}) :
    IsEndoRelHom (β_ X X).hom ∧
      ((β_ X X).hom ≫ (β_ X X).hom : EndoRel (X ⊗ X)) = 𝟙 (X ⊗ X) ∧
      (relDagger (β_ X X).hom : EndoRel (X ⊗ X)) = (β_ X X).hom :=
  ⟨rfl, SymmetricCategory.symmetry X X, relDagger_braiding_hom X X⟩

/-- Morphism property on `RelCat.{u}` selecting endo-relations (`IsEndoRelHom`). -/
def endoRelProp : MorphismProperty RelCat.{u} := fun _ _ A => IsEndoRelHom A

theorem endoRelProp_def {X Y : RelCat.{u}} (A : X ⟶ Y) :
    endoRelProp A ↔ IsEndoRelHom A := Iff.rfl

@[simp, grind =] theorem endoRelProp_iff {X Y : RelCat.{u}} (A : X ⟶ Y) :
    endoRelProp A ↔ X = Y := Iff.rfl

/-- `endoRelProp` contains identities and is closed under relational composition. -/
instance instIsMultiplicativeEndoRelProp : MorphismProperty.IsMultiplicative endoRelProp.{u} where
  id_mem := isEndoRelHom_id
  comp_mem _ _ hA hB := hA.comp hB

/-- `endoRelProp` is closed under identities, composition, and left/right whiskering. -/
instance instIsMonoidalEndoRelProp : MorphismProperty.IsMonoidal endoRelProp.{u} where
  id_mem := isEndoRelHom_id
  comp_mem _ _ hA hB := hA.comp hB
  whiskerLeft _ _ _ _ hB := by cases hB; rfl
  whiskerRight _ hA _ := by cases hA; rfl

theorem endoRelProp.relDagger {X Y : RelCat.{u}} {A : X ⟶ Y}
    (hA : endoRelProp A) : endoRelProp (relDagger A) :=
  IsEndoRelHom.relDagger hA

/-- The wide monoidal subcategory of `RelCat.{u}` whose morphisms are endo-relations `X ⟶ X`. -/
abbrev EndoRelCat : Type (u + 1) := WideSubcategory endoRelProp.{u}

/-- Relational transpose ($\dagger$-involution) on morphisms of `EndoRelCat.{u}`. -/
def endoRelCatDagger {X Y : EndoRelCat.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨relDagger f.1, f.2.relDagger⟩

theorem endoRelCatDagger_def {X Y : EndoRelCat.{u}} (f : X ⟶ Y) :
    endoRelCatDagger f = ⟨relDagger f.1, f.2.relDagger⟩ := by rfl

@[simp] theorem endoRelCatDagger_hom {X Y : EndoRelCat.{u}} (f : X ⟶ Y) :
    (endoRelCatDagger f).hom = relDagger f.hom := by rfl

@[simp] theorem endoRelCatDagger_endoRelCatDagger {X Y : EndoRelCat.{u}} (f : X ⟶ Y) :
    endoRelCatDagger (endoRelCatDagger f) = f :=
  WideSubcategory.hom_ext endoRelProp (relDagger_relDagger f.hom)

/-- Whenever `X ⊗ Y ≠ Y ⊗ X` in `RelCat.{u}`, the swap morphism `(β_ X Y).hom : X ⊗ Y ⟶ Y ⊗ X` has
distinct domain and codomain and therefore does not satisfy `endoRelProp`. -/
theorem not_endoRelProp_braiding_of_ne {X Y : RelCat.{u}} (hne : X ⊗ Y ≠ Y ⊗ X) :
    ¬ endoRelProp (β_ X Y).hom :=
  fun h => hne ((isEndoRelHom_def (β_ X Y).hom).mp h)

/-- Concrete finite-carrier witness on disjoint nonempty sets `X = {0}` and `Y = {1}` inside
`Fin 2`: the Cartesian products `X ×ˢ Y = {(0, 1)}` and `Y ×ˢ X = {(1, 0)}` are distinct sets, so
the swap relation $\sigma_{X, Y} : X \times Y \to Y \times X$ has unequal domain and codomain and
is not an endo-relation on a single set. -/
theorem endoRel_swap_dom_ne_cod_discrepancy :
    let X : Set (Fin 2) := {0}
    let Y : Set (Fin 2) := {1}
    X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ×ˢ Y ≠ Y ×ˢ X := by
  refine ⟨Set.singleton_nonempty 0, Set.singleton_nonempty 1, by simp, fun h => ?_⟩
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ ({1} : Set (Fin 2)) ×ˢ ({0} : Set (Fin 2)) :=
    h ▸ ⟨rfl, rfl⟩
  exact absurd hmem.1 (by decide)

/-- A relation `A : X ⟶ Y` in `RelCat` is total if every input is related to at least one output. -/
def IsTotalRel {X Y : RelCat.{u}} (A : X ⟶ Y) : Prop :=
  ∀ x : asType X, ∃ y : asType Y, (x, y) ∈ A.rel

theorem isTotalRel_def {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsTotalRel A ↔ ∀ x : asType X, ∃ y : asType Y, (x, y) ∈ A.rel := Iff.rfl

/-- A relation `A : X ⟶ Y` in `RelCat` is deterministic (single-valued) if each input is related to
at most one output. -/
def IsDeterministicRel {X Y : RelCat.{u}} (A : X ⟶ Y) : Prop :=
  ∀ (x : asType X) (y₁ y₂ : asType Y), (x, y₁) ∈ A.rel → (x, y₂) ∈ A.rel → y₁ = y₂

theorem isDeterministicRel_def {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsDeterministicRel A ↔
      ∀ (x : asType X) (y₁ y₂ : asType Y), (x, y₁) ∈ A.rel → (x, y₂) ∈ A.rel → y₁ = y₂ := Iff.rfl

/-- A relation `A : X ⟶ Y` in `RelCat` is total and deterministic if it is total and
single-valued. -/
def IsTotalDeterministic {X Y : RelCat.{u}} (A : X ⟶ Y) : Prop :=
  IsTotalRel A ∧ IsDeterministicRel A

theorem isTotalDeterministic_def {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsTotalDeterministic A ↔ IsTotalRel A ∧ IsDeterministicRel A := Iff.rfl

/-- A relation is total and deterministic iff every input has a unique related output. -/
theorem isTotalDeterministic_iff_unique {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsTotalDeterministic A ↔ ∀ x : asType X, ∃! y : asType Y, (x, y) ∈ A.rel :=
  ⟨fun ⟨htot, hdet⟩ x => let ⟨y, hxy⟩ := htot x; ⟨y, hxy, fun y' hxy' => hdet x y' y hxy' hxy⟩,
    fun h => ⟨fun x => let ⟨y, hy, _⟩ := h x; ⟨y, hy⟩,
      fun x y₁ y₂ hy₁ hy₂ => let ⟨_, _, hu⟩ := h x; (hu y₁ hy₁).trans (hu y₂ hy₂).symm⟩⟩

/-- A relation `A : X ⟶ Y` in `RelCat` is total and deterministic iff it arises from a function
`f : asType X → asType Y` under `RelCat.graphFunctor`. -/
theorem isTotalDeterministic_iff_mem_range_graphFunctor {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsTotalDeterministic A ↔
      ∃ f : asType X → asType Y, RelCat.graphFunctor.map (TypeCat.ofHom f) = A := by
  rw [isTotalDeterministic_iff_unique, ← SetRel.exists_graph_eq_iff,
    Function.graph_injective.existsUnique_iff_exists]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, RelCat.Hom.ext _ _ hf⟩, fun ⟨f, hf⟩ => ⟨f, congrArg RelCat.Hom.rel hf⟩⟩

@[simp] theorem isTotalDeterministic_graphFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    IsTotalDeterministic (RelCat.graphFunctor.map f) :=
  (isTotalDeterministic_iff_mem_range_graphFunctor _).mpr ⟨f, rfl⟩

theorem isTotalDeterministic_id (X : RelCat.{u}) : IsTotalDeterministic (𝟙 X) :=
  ⟨fun x => ⟨x, rfl⟩, fun _ _ _ h₁ h₂ => h₁.symm.trans h₂⟩

theorem IsTotalDeterministic.comp {X Y Z : RelCat.{u}} {A : X ⟶ Y} {B : Y ⟶ Z}
    (hA : IsTotalDeterministic A) (hB : IsTotalDeterministic B) :
    IsTotalDeterministic (A ≫ B) := by
  refine ⟨fun x => let ⟨y, hxy⟩ := hA.1 x; let ⟨z, hyz⟩ := hB.1 y; ⟨z, y, hxy, hyz⟩,
    fun x z₁ z₂ ⟨y₁, hxy₁, hy₁z₁⟩ ⟨y₂, hxy₂, hy₂z₂⟩ => ?_⟩
  cases hA.2 x y₁ y₂ hxy₁ hxy₂; exact hB.2 y₁ z₁ z₂ hy₁z₁ hy₂z₂

theorem IsTotalDeterministic.tensorHom {X Y Z W : RelCat.{u}} {A : X ⟶ Y} {B : Z ⟶ W}
    (hA : IsTotalDeterministic A) (hB : IsTotalDeterministic B) :
    IsTotalDeterministic (A ⊗ₘ B) :=
  ⟨fun ⟨x, z⟩ => let ⟨y, hxy⟩ := hA.1 x; let ⟨w, hzw⟩ := hB.1 z; ⟨(y, w), hxy, hzw⟩,
    fun ⟨x, z⟩ ⟨y₁, w₁⟩ ⟨y₂, w₂⟩ ⟨hy₁, hw₁⟩ ⟨hy₂, hw₂⟩ =>
      Prod.ext (hA.2 x y₁ y₂ hy₁ hy₂) (hB.2 z w₁ w₂ hw₁ hw₂)⟩

theorem IsTotalDeterministic.whiskerLeft (X : RelCat.{u}) {Y Z : RelCat.{u}} {B : Y ⟶ Z}
    (hB : IsTotalDeterministic B) : IsTotalDeterministic (X ◁ B) := by
  rw [← id_tensorHom]; exact (isTotalDeterministic_id X).tensorHom hB

theorem IsTotalDeterministic.whiskerRight {X Y : RelCat.{u}} {A : X ⟶ Y}
    (hA : IsTotalDeterministic A) (Z : RelCat.{u}) : IsTotalDeterministic (A ▷ Z) := by
  rw [← tensorHom_id]; exact hA.tensorHom (isTotalDeterministic_id Z)

theorem IsTotalDeterministic.of_isIso {X Y : RelCat.{u}} (A : X ⟶ Y) [IsIso A] :
    IsTotalDeterministic A := by
  obtain ⟨e, rfl⟩ := (RelCat.rel_iso_iff A).mp inferInstance
  exact isTotalDeterministic_graphFunctor_map e.hom

private def totalDeterministicProp : MorphismProperty RelCat.{u} :=
  fun _ _ A => IsTotalDeterministic A

private instance instBraidedTotalDeterministicProp :
    totalDeterministicProp.{u}.IsStableUnderBraiding where
  toIsMonoidal :=
    { id_mem := isTotalDeterministic_id
      comp_mem := fun _ _ hA hB => hA.comp hB
      whiskerLeft := fun X _ _ _ hB => hB.whiskerLeft X
      whiskerRight := fun _ hA Z => hA.whiskerRight Z }
  associator_hom_mem X Y Z := IsTotalDeterministic.of_isIso (α_ X Y Z).hom
  associator_inv_mem X Y Z := IsTotalDeterministic.of_isIso (α_ X Y Z).inv
  leftUnitor_hom_mem X := IsTotalDeterministic.of_isIso (λ_ X).hom
  leftUnitor_inv_mem X := IsTotalDeterministic.of_isIso (λ_ X).inv
  rightUnitor_hom_mem X := IsTotalDeterministic.of_isIso (ρ_ X).hom
  rightUnitor_inv_mem X := IsTotalDeterministic.of_isIso (ρ_ X).inv
  braiding_hom_mem X Y := IsTotalDeterministic.of_isIso (β_ X Y).hom
  braiding_inv_mem X Y := IsTotalDeterministic.of_isIso (β_ X Y).inv

/-- The wide symmetric monoidal subcategory of `RelCat.{u}` of total deterministic tasks. -/
def setSubSMC : RelSubSMC.{u} := wideRelSubSMC totalDeterministicProp

@[simp] theorem setSubSMC_objProp : setSubSMC.{u}.objProp = (⊤ : ObjectProperty RelCat.{u}) := by
  rfl
@[simp] theorem setSubSMC_homProp_iff {X Y : setSubSMC.{u}.objProp.FullSubcategory} (f : X ⟶ Y) :
    setSubSMC.{u}.homProp f ↔ IsTotalDeterministic f.hom := Iff.rfl

private instance instBraidedIsomorphismsRelCat :
    (MorphismProperty.isomorphisms RelCat.{u}).IsStableUnderBraiding where
  toIsMonoidal :=
    { id_mem := fun X => inferInstanceAs (IsIso (𝟙 X))
      comp_mem := fun f g (_ : IsIso f) (_ : IsIso g) => inferInstanceAs (IsIso (f ≫ g))
      whiskerLeft := fun X _ _ g (_ : IsIso g) => inferInstanceAs (IsIso (X ◁ g))
      whiskerRight := fun f (_ : IsIso f) Y => inferInstanceAs (IsIso (f ▷ Y)) }
  associator_hom_mem X Y Z := inferInstanceAs (IsIso (α_ X Y Z).hom)
  associator_inv_mem X Y Z := inferInstanceAs (IsIso (α_ X Y Z).inv)
  leftUnitor_hom_mem X := inferInstanceAs (IsIso (λ_ X).hom)
  leftUnitor_inv_mem X := inferInstanceAs (IsIso (λ_ X).inv)
  rightUnitor_hom_mem X := inferInstanceAs (IsIso (ρ_ X).hom)
  rightUnitor_inv_mem X := inferInstanceAs (IsIso (ρ_ X).inv)
  braiding_hom_mem X Y := inferInstanceAs (IsIso (β_ X Y).hom)
  braiding_inv_mem X Y := inferInstanceAs (IsIso (β_ X Y).inv)

/-- The wide symmetric monoidal subcategory of `RelCat.{u}` of bijective tasks. -/
def bijSubSMC : RelSubSMC.{u} := wideRelSubSMC (MorphismProperty.isomorphisms RelCat.{u})

@[simp] theorem bijSubSMC_objProp : bijSubSMC.{u}.objProp = (⊤ : ObjectProperty RelCat.{u}) := by
  rfl
@[simp] theorem bijSubSMC_homProp_iff {X Y : bijSubSMC.{u}.objProp.FullSubcategory} (f : X ⟶ Y) :
    bijSubSMC.{u}.homProp f ↔ IsIso (C := RelCat.{u}) f.hom := Iff.rfl

/-! ### Copy, Discard, Commutative Comonoids, and Match -/

/-- The copy map `δ_X : X ⟶ X ⊗ X` duplicating each input state `x ↦ (x, x)`. -/
def copyMap (X : RelCat.{u}) : X ⟶ X ⊗ X :=
  RelCat.graphFunctor.map (TypeCat.ofHom fun x : asType X => (x, x))

/-- The discarding map `ε_X : X ⟶ 𝟙_ RelCat` sending every input state `x` to `PUnit.unit`. -/
def discardMap (X : RelCat.{u}) : X ⟶ 𝟙_ RelCat.{u} :=
  RelCat.graphFunctor.map (TypeCat.ofHom fun _ : asType X => PUnit.unit)

@[simp, grind =] theorem mem_copyMap_rel (X : RelCat.{u}) (x x₁ x₂ : asType X) :
    (x, (x₁, x₂)) ∈ (copyMap X).rel ↔ x = x₁ ∧ x = x₂ :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h₁, h₂⟩ => by subst h₁ h₂; rfl⟩

@[simp] theorem mem_discardMap_rel (X : RelCat.{u}) (x : asType X) (u : PUnit.{u + 1}) :
    (x, u) ∈ (discardMap X).rel := Subsingleton.elim PUnit.unit u

theorem isTotalDeterministic_copyMap (X : RelCat.{u}) : IsTotalDeterministic (copyMap X) :=
  isTotalDeterministic_graphFunctor_map _

theorem isTotalDeterministic_discardMap (X : RelCat.{u}) : IsTotalDeterministic (discardMap X) :=
  isTotalDeterministic_graphFunctor_map _

/-- Cocommutativity of the copy map: swapping the two copies leaves `copyMap X` unchanged. -/
@[simp, reassoc] theorem copyMap_braiding (X : RelCat.{u}) :
    copyMap X ≫ (β_ X X).hom = copyMap X := by
  apply hom_ext; rintro x ⟨x₁, x₂⟩; constructor
  · rintro ⟨⟨u₁, u₂⟩, hc, hβ⟩
    rcases (mem_copyMap_rel X x u₁ u₂).mp hc with ⟨rfl, rfl⟩
    rcases (mem_braiding_hom_rel X X x x x₁ x₂).mp hβ with ⟨hx₁, hx₂⟩
    exact (mem_copyMap_rel X x x₁ x₂).mpr ⟨hx₁.symm, hx₂.symm⟩
  · intro hc; rcases (mem_copyMap_rel X x x₁ x₂).mp hc with ⟨rfl, rfl⟩
    exact ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩,
      (mem_braiding_hom_rel X X x x x x).mpr ⟨rfl, rfl⟩⟩

/-- Coassociativity of the copy map in `RelCat`. -/
@[reassoc] theorem copyMap_assoc (X : RelCat.{u}) :
    copyMap X ≫ (X ◁ copyMap X) = copyMap X ≫ (copyMap X ▷ X) ≫ (α_ X X X).hom := by
  apply hom_ext; rintro x ⟨x₁, ⟨x₂, x₃⟩⟩; constructor
  · rintro ⟨⟨u₁, u₂⟩, hc₁, hw⟩
    rcases (mem_copyMap_rel X x u₁ u₂).mp hc₁ with ⟨rfl, rfl⟩
    rcases (mem_whiskerLeft_rel X (copyMap X) x x₁ x (x₂, x₃)).mp hw with ⟨rfl, hc₂⟩
    rcases (mem_copyMap_rel X x x₂ x₃).mp hc₂ with ⟨rfl, rfl⟩
    exact ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩, ((x, x), x),
      (mem_whiskerRight_rel (copyMap X) X x x (x, x) x).mpr
        ⟨(mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩, rfl⟩,
      (mem_associator_hom_rel X X X x x x x x x).mpr ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨u₁, u₂⟩, hc₁, ⟨⟨v₁, v₂⟩, v₃⟩, hw, hα⟩
    rcases (mem_copyMap_rel X x u₁ u₂).mp hc₁ with ⟨rfl, rfl⟩
    rcases (mem_whiskerRight_rel (copyMap X) X x x (v₁, v₂) v₃).mp hw with ⟨hc₂, rfl⟩
    rcases (mem_copyMap_rel X x v₁ v₂).mp hc₂ with ⟨rfl, rfl⟩
    rcases (mem_associator_hom_rel X X X x x₁ x x₂ x x₃).mp hα with ⟨rfl, rfl, rfl⟩
    exact ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩,
      (mem_whiskerLeft_rel X (copyMap X) x x x (x, x)).mpr
        ⟨rfl, (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩⟩⟩

/-- Left counitality of the copy and discarding maps. -/
@[reassoc] theorem copyMap_discard_left (X : RelCat.{u}) :
    copyMap X ≫ (discardMap X ▷ X) = (λ_ X).inv := by
  apply hom_ext; rintro x ⟨u, x'⟩; constructor
  · rintro ⟨⟨v₁, v₂⟩, hc, hw⟩
    rcases (mem_copyMap_rel X x v₁ v₂).mp hc with ⟨rfl, rfl⟩
    exact (mem_leftUnitor_inv_rel X x u x').mpr
      ((mem_whiskerRight_rel (discardMap X) X x x u x').mp hw).2
  · intro h; cases (mem_leftUnitor_inv_rel X x u x').mp h
    exact ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩,
      (mem_whiskerRight_rel (discardMap X) X x x u x).mpr ⟨mem_discardMap_rel X x u, rfl⟩⟩

/-- Right counitality of the copy and discarding maps. -/
@[reassoc] theorem copyMap_discard_right (X : RelCat.{u}) :
    copyMap X ≫ (X ◁ discardMap X) = (ρ_ X).inv := by
  apply hom_ext; rintro x ⟨x', u⟩; constructor
  · rintro ⟨⟨v₁, v₂⟩, hc, hw⟩
    rcases (mem_copyMap_rel X x v₁ v₂).mp hc with ⟨rfl, rfl⟩
    exact (mem_rightUnitor_inv_rel X x x' u).mpr
      ((mem_whiskerLeft_rel X (discardMap X) x x' x u).mp hw).1
  · intro h; cases (mem_rightUnitor_inv_rel X x x' u).mp h
    exact ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩,
      (mem_whiskerLeft_rel X (discardMap X) x x x u).mpr ⟨rfl, mem_discardMap_rel X x u⟩⟩

@[simp, reassoc] theorem copyMap_discard_left_hom (X : RelCat.{u}) :
    copyMap X ≫ (discardMap X ▷ X) ≫ (λ_ X).hom = 𝟙 X := by
  rw [← Category.assoc, copyMap_discard_left, Iso.inv_hom_id]

@[simp, reassoc] theorem copyMap_discard_right_hom (X : RelCat.{u}) :
    copyMap X ≫ (X ◁ discardMap X) ≫ (ρ_ X).hom = 𝟙 X := by
  rw [← Category.assoc, copyMap_discard_right, Iso.inv_hom_id]

/-- Comonoid object structure `(copyMap X, discardMap X)` on any object `X` of `RelCat.{u}`. -/
@[expose, instance_reducible] def relComonObj (X : RelCat.{u}) : ComonObj X where
  counit := discardMap X
  comul := copyMap X
  counit_comul := by exact copyMap_discard_left X
  comul_counit := by exact copyMap_discard_right X
  comul_assoc := by exact copyMap_assoc X

/-- Commutativity of `relComonObj X` in `RelCat.{u}`. -/
theorem relIsCommComonObj (X : RelCat.{u}) :
    @IsCommComonObj RelCat.{u} _ _ _ X (relComonObj X) :=
  let _ : ComonObj X := relComonObj X; { comul_comm := copyMap_braiding X }

/-- Bundled commutative comonoid `(X, copyMap X, discardMap X)` in `CommComon RelCat.{u}`. -/
@[expose] def relCommComon (X : RelCat.{u}) : CommComon RelCat.{u} :=
  @CommComon.mk RelCat.{u} _ _ _ X (relComonObj X) (by exact relIsCommComonObj X)

@[simp] theorem relCommComon_X (X : RelCat.{u}) : (relCommComon X).X = X := rfl
@[simp] theorem relCommComon_comul (X : RelCat.{u}) : (relCommComon X).comon.comul = copyMap X :=
  rfl
@[simp] theorem relCommComon_counit (X : RelCat.{u}) :
    (relCommComon X).comon.counit = discardMap X := rfl

/-- Characterization of totality via discarding: `A : X ⟶ Y` is total iff
`A ≫ discardMap Y = discardMap X`. -/
theorem isTotalRel_iff_comp_discardMap {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsTotalRel A ↔ A ≫ discardMap Y = discardMap X :=
  ⟨fun hA => hom_ext fun x u => ⟨fun _ => mem_discardMap_rel X x u,
      fun _ => let ⟨y, hxy⟩ := hA x; ⟨y, hxy, mem_discardMap_rel Y y u⟩⟩,
    fun h x => let ⟨y, hxy, _⟩ :=
      (h ▸ mem_discardMap_rel X x PUnit.unit : (x, PUnit.unit) ∈ (A ≫ discardMap Y).rel)
      ⟨y, hxy⟩⟩

/-- Characterization of total deterministic relations as comonoid homomorphisms
`relCommComon X ⟶ relCommComon Y`. -/
theorem isTotalDeterministic_iff_comonHom {X Y : RelCat.{u}} (A : X ⟶ Y) :
    IsTotalDeterministic A ↔
      A ≫ discardMap Y = discardMap X ∧ A ≫ copyMap Y = copyMap X ≫ (A ⊗ₘ A) := by
  rw [IsTotalDeterministic, isTotalRel_iff_comp_discardMap]
  refine and_congr_right fun _ =>
    ⟨fun hdet => hom_ext fun x ⟨y₁, y₂⟩ => ?_, fun hcopy x y₁ y₂ hy₁ hy₂ => ?_⟩
  · constructor
    · rintro ⟨y, hxy, hc⟩
      rcases (mem_copyMap_rel Y y y₁ y₂).mp hc with ⟨rfl, rfl⟩
      exact ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩, hxy, hxy⟩
    · rintro ⟨⟨x₁, x₂⟩, hc, hy₁, hy₂⟩
      rcases (mem_copyMap_rel X x x₁ x₂).mp hc with ⟨rfl, rfl⟩
      cases hdet x y₁ y₂ hy₁ hy₂
      exact ⟨y₁, hy₁, (mem_copyMap_rel Y y₁ y₁ y₁).mpr ⟨rfl, rfl⟩⟩
  · have hmem : (x, (y₁, y₂)) ∈ (copyMap X ≫ (A ⊗ₘ A)).rel :=
      ⟨(x, x), (mem_copyMap_rel X x x x).mpr ⟨rfl, rfl⟩, hy₁, hy₂⟩
    rw [← hcopy] at hmem; rcases hmem with ⟨y, _, hy⟩
    rcases (mem_copyMap_rel Y y y₁ y₂).mp hy with ⟨rfl, rfl⟩; rfl

/-- Terminality of `𝟙_ RelCat` for total deterministic morphisms: `discardMap X` is the unique
total deterministic morphism `X ⟶ 𝟙_ RelCat`. -/
theorem eq_discardMap_of_isTotalDeterministic {X : RelCat.{u}} {A : X ⟶ 𝟙_ RelCat.{u}}
    (hA : IsTotalDeterministic A) : A = discardMap X :=
  hom_ext fun x u => ⟨fun _ => mem_discardMap_rel X x u,
    fun _ => let ⟨u', hu'⟩ := hA.1 x; PUnit.ext u' u ▸ hu'⟩

/-- Non-terminality of `𝟙_ RelCat` in `RelCat`: for any nonempty state set `X`, there exists a
conceivable task `X ⟶ 𝟙_ RelCat` distinct from `discardMap X`. -/
theorem exists_hom_unit_ne_discardMap (X : RelCat.{u}) [Nonempty (asType X)] :
    ∃ A : X ⟶ 𝟙_ RelCat.{u}, A ≠ discardMap X := by
  refine ⟨.ofRel ∅, fun h => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty (asType X)›
  have hmem : (x, PUnit.unit) ∈ (.ofRel ∅ : X ⟶ 𝟙_ RelCat.{u}).rel :=
    h.symm ▸ mem_discardMap_rel X x PUnit.unit
  exact hmem

/-- The match map `δ_X† : X ⊗ X ⟶ X`, defined as the transpose of `copyMap X`. -/
def matchMap (X : RelCat.{u}) : X ⊗ X ⟶ X := relDagger (copyMap X)

theorem matchMap_def (X : RelCat.{u}) : matchMap X = relDagger (copyMap X) := by rfl

@[simp, grind =] theorem mem_matchMap_rel (X : RelCat.{u}) (x₁ x₂ x : asType X) :
    ((x₁, x₂), x) ∈ (matchMap X).rel ↔ x₁ = x ∧ x₂ = x :=
  ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
    fun ⟨h₁, h₂⟩ => by subst h₁ h₂; rfl⟩

theorem isDeterministicRel_matchMap (X : RelCat.{u}) : IsDeterministicRel (matchMap X) :=
  fun ⟨x₁, x₂⟩ y₁ y₂ hy₁ hy₂ =>
    ((mem_matchMap_rel X x₁ x₂ y₁).mp hy₁).1.symm.trans ((mem_matchMap_rel X x₁ x₂ y₂).mp hy₂).1

/-- On any state set `X` with at least two distinct states, `matchMap X` is not total
deterministic. -/
theorem not_isTotalDeterministic_matchMap (X : RelCat.{u}) [Nontrivial (asType X)] :
    ¬ IsTotalDeterministic (matchMap X) := by
  rintro ⟨htot, _⟩
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne (asType X)
  obtain ⟨y, hy⟩ := htot (x₁, x₂)
  rcases (mem_matchMap_rel X x₁ x₂ y).mp hy with ⟨rfl, hxy⟩
  exact hne hxy.symm

/-! ### Attributes, States, Trivial Attribute, and Tests -/

/-- Relational representation of an attribute `S : Set X` as `𝟙_ RelCat ⟶ ofType X`. -/
def attrRel {X : Type u} (S : Set X) : 𝟙_ RelCat.{u} ⟶ ofType X := mkRel {p | p.2 ∈ S}

theorem attrRel_def {X : Type u} (S : Set X) : attrRel S = mkRel {p | p.2 ∈ S} := by rfl

@[simp, grind =] theorem mem_attrRel_rel {X : Type u} (S : Set X) (u : PUnit.{u + 1}) (x : X) :
    (u, x) ∈ (attrRel S).rel ↔ x ∈ S := Iff.rfl

/-- Canonical bijection identifying attributes `S : Set X` with relations `𝟙_ RelCat ⟶ ofType X`. -/
def attrEquiv (X : Type u) : Set X ≃ (𝟙_ RelCat.{u} ⟶ ofType X) where
  toFun := attrRel
  invFun R := {x : X | (PUnit.unit, x) ∈ R.rel}
  left_inv S := by ext x; simp
  right_inv R := by apply RelCat.Hom.ext; ext ⟨⟨⟩, x⟩; rfl

@[simp] theorem attrEquiv_apply {X : Type u} (S : Set X) : attrEquiv X S = attrRel S := by rfl

@[simp, grind =] theorem mem_attrEquiv_symm_apply {X : Type u}
    (R : 𝟙_ RelCat.{u} ⟶ ofType X) (x : X) :
    x ∈ (attrEquiv X).symm R ↔ (PUnit.unit, x) ∈ R.rel := Iff.rfl

@[simp] theorem attrRel_inj {X : Type u} {S T : Set X} : attrRel S = attrRel T ↔ S = T :=
  (attrEquiv X).injective.eq_iff

/-- Singleton attribute `{x}` representing an individual state `x : X` as `𝟙_ RelCat ⟶ ofType X`. -/
def stateAttr {X : Type u} (x : X) : 𝟙_ RelCat.{u} ⟶ ofType X := attrRel ({x} : Set X)

theorem stateAttr_def {X : Type u} (x : X) : stateAttr x = attrRel ({x} : Set X) := by rfl

@[simp, grind =] theorem mem_stateAttr_rel {X : Type u} (x : X) (u : PUnit.{u + 1}) (y : X) :
    (u, y) ∈ (stateAttr x).rel ↔ y = x := Set.mem_singleton_iff

theorem isTotalDeterministic_stateAttr {X : Type u} (x : X) :
    IsTotalDeterministic (stateAttr x) :=
  ⟨fun _ => ⟨x, rfl⟩, fun _ _ _ hy₁ hy₂ => hy₁.trans hy₂.symm⟩

/-- An attribute `S : Set X` is total deterministic iff `S` is a singleton `{x}`. -/
theorem isTotalDeterministic_attrRel_iff {X : Type u} (S : Set X) :
    IsTotalDeterministic (attrRel S) ↔ ∃ x : X, S = {x} := by
  rw [isTotalDeterministic_iff_unique]
  exact ⟨fun h => let ⟨x, hx, hu⟩ := h PUnit.unit; ⟨x, Set.ext fun y =>
    ⟨fun hy => hu y hy, fun hy => hy.symm ▸ hx⟩⟩, fun ⟨x, hs⟩ ⟨⟩ => hs ▸ ⟨x, rfl, fun _ h => h⟩⟩

/-- The trivial attribute `η_X := ε_X† : 𝟙_ RelCat ⟶ ofType X`, defined as the transpose of the
discarding map and corresponding to `Set.univ : Set X`. -/
def trivialAttr (X : Type u) : 𝟙_ RelCat.{u} ⟶ ofType X := relDagger (discardMap (ofType X))

theorem trivialAttr_def (X : Type u) : trivialAttr X = relDagger (discardMap (ofType X)) := by rfl

@[simp] theorem mem_trivialAttr_rel (X : Type u) (u : PUnit.{u + 1}) (x : X) :
    (u, x) ∈ (trivialAttr X).rel := mem_discardMap_rel (ofType X) x u

/-- The trivial attribute `trivialAttr X` equals `attrRel Set.univ`. -/
theorem trivialAttr_eq_attrRel_univ (X : Type u) :
    trivialAttr X = attrRel (Set.univ : Set X) :=
  ofType_hom_ext fun u x => ⟨fun _ => trivial, fun _ => mem_trivialAttr_rel X u x⟩

/-- On any state set `X` with at least two distinct elements, `trivialAttr X` is not total
deterministic. -/
theorem not_isTotalDeterministic_trivialAttr (X : Type u) [Nontrivial X] :
    ¬ IsTotalDeterministic (trivialAttr X) := by
  rintro ⟨_, hdet⟩; obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact hne (hdet PUnit.unit x₁ x₂ (mem_trivialAttr_rel X _ _) (mem_trivialAttr_rel X _ _))

/-- On an empty type `X`, `trivialAttr X` fails totality and hence is not total deterministic. -/
theorem not_isTotalDeterministic_trivialAttr_of_isEmpty (X : Type u) [hX : IsEmpty X] :
    ¬ IsTotalDeterministic (trivialAttr X) := by
  rintro ⟨htot, _⟩; obtain ⟨x, _⟩ := htot PUnit.unit; exact hX.false x

/-- The test `S† : ofType X ⟶ 𝟙_ RelCat` associated to an attribute `S : Set X`, defined as the
transpose of `attrRel S`. -/
def testRel {X : Type u} (S : Set X) : ofType X ⟶ 𝟙_ RelCat.{u} := relDagger (attrRel S)

theorem testRel_def {X : Type u} (S : Set X) : testRel S = relDagger (attrRel S) := by rfl

@[simp, grind =] theorem mem_testRel_rel {X : Type u} (S : Set X) (x : X) (u : PUnit.{u + 1}) :
    (x, u) ∈ (testRel S).rel ↔ x ∈ S := Iff.rfl

@[simp] theorem relDagger_testRel {X : Type u} (S : Set X) :
    relDagger (testRel S) = attrRel S := relDagger_relDagger (attrRel S)

@[simp] theorem relDagger_trivialAttr (X : Type u) :
    relDagger (trivialAttr X) = discardMap (ofType X) := relDagger_relDagger (discardMap (ofType X))

/-- The test for `Set.univ` coincides with `discardMap`. -/
theorem testRel_univ_eq_discardMap (X : Type u) :
    testRel (Set.univ : Set X) = discardMap (ofType X) := by
  rw [testRel, ← trivialAttr_eq_attrRel_univ, relDagger_trivialAttr]

/-- Canonical bijection identifying attributes `S : Set X` with tests `ofType X ⟶ 𝟙_ RelCat`. -/
def testEquiv (X : Type u) : Set X ≃ (ofType X ⟶ 𝟙_ RelCat.{u}) where
  toFun := testRel
  invFun R := {x : X | (x, PUnit.unit) ∈ R.rel}
  left_inv S := by ext x; simp
  right_inv R := by apply RelCat.Hom.ext; ext ⟨x, ⟨⟩⟩; rfl

@[simp] theorem testEquiv_apply {X : Type u} (S : Set X) : testEquiv X S = testRel S := by rfl

@[simp, grind =] theorem mem_testEquiv_symm_apply {X : Type u}
    (R : ofType X ⟶ 𝟙_ RelCat.{u}) (x : X) :
    x ∈ (testEquiv X).symm R ↔ (x, PUnit.unit) ∈ R.rel := Iff.rfl

@[simp] theorem testRel_inj {X : Type u} {S T : Set X} : testRel S = testRel T ↔ S = T :=
  (testEquiv X).injective.eq_iff

/-- Applying `A : ofType X ⟶ ofType Y` to an input attribute `S : Set X` (`attrRel S ≫ A`,
corresponding to $\mathfrak{A} \circ S$) yields `attrRel (A.rel.image S)`. -/
theorem attrRel_comp_eq {X Y : Type u} (S : Set X) (A : ofType X ⟶ ofType Y) :
    attrRel S ≫ A = attrRel (A.rel.image S) := by apply RelCat.Hom.ext; rfl

/-- Pulling an output attribute `T : Set Y` back along `relDagger A` (`attrRel T ≫ relDagger A`,
corresponding to $\mathfrak{A}^\dagger \circ T$) yields `attrRel (A.rel.preimage T)`. -/
theorem attrRel_comp_relDagger_eq {X Y : Type u} (A : ofType X ⟶ ofType Y) (T : Set Y) :
    attrRel T ≫ relDagger A = attrRel (A.rel.preimage T) := by apply RelCat.Hom.ext; rfl

@[grind =] theorem mem_attrRel_comp_relDagger {X Y : Type u} (A : ofType X ⟶ ofType Y)
    (T : Set Y) (u : PUnit.{u + 1}) (x : X) :
    (u, x) ∈ (attrRel T ≫ relDagger A).rel ↔ ∃ y ∈ T, (x, y) ∈ A.rel := Iff.rfl

/-- Post-composing `A : ofType X ⟶ ofType Y` with `testRel T` yields
`testRel (A.rel.preimage T)`. -/
theorem comp_testRel_eq {X Y : Type u} (A : ofType X ⟶ ofType Y) (T : Set Y) :
    A ≫ testRel T = testRel (A.rel.preimage T) := by
  apply RelCat.Hom.ext; ext ⟨x, _⟩; exact exists_congr fun _ => and_comm

/-! ### Pre-Conditioned, Post-Conditioned, and Pre/Post-Conditioned Tasks -/

/-- Pre-conditioning `A : ofType X ⊗ ofType Z ⟶ ofType Y` against `S : Set Z`:
`(ρ_ (ofType X)).inv ≫ (ofType X ◁ attrRel S) ≫ A` (matching $\mathfrak{A} \circ (\mathrm{id}_X
\times S)$ in traditional composition order). -/
def precondTask {X Z Y : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y) (S : Set Z) :
    ofType X ⟶ ofType Y :=
  (ρ_ (ofType X)).inv ≫ (ofType X ◁ attrRel S) ≫ A

theorem precondTask_def {X Z Y : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y) (S : Set Z) :
    precondTask A S = (ρ_ (ofType X)).inv ≫ (ofType X ◁ attrRel S) ≫ A := by rfl

/-- Discarding the auxiliary `Z` input of `A : ofType X ⊗ ofType Z ⟶ ofType Y` by pre-conditioning
against `trivialAttr Z`. -/
def precondDiscardTask {X Z Y : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y) :
    ofType X ⟶ ofType Y :=
  (ρ_ (ofType X)).inv ≫ (ofType X ◁ trivialAttr Z) ≫ A

theorem precondDiscardTask_def {X Z Y : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y) :
    precondDiscardTask A = (ρ_ (ofType X)).inv ≫ (ofType X ◁ trivialAttr Z) ≫ A := by rfl

/-- Pre-conditioning against `trivialAttr Z` coincides with pre-conditioning against `Set.univ`. -/
theorem precondDiscardTask_eq_precondTask_univ {X Z Y : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y) :
    precondDiscardTask A = precondTask A Set.univ := by
  rw [precondDiscardTask, trivialAttr_eq_attrRel_univ, precondTask]

@[simp, grind =] theorem mem_precondTask_rel {X Z Y : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y) (S : Set Z) (x : X) (y : Y) :
    (x, y) ∈ (precondTask A S).rel ↔ ∃ z ∈ S, ((x, z), y) ∈ A.rel := by
  constructor
  · rintro ⟨⟨x₁, u⟩, hρ, ⟨x₂, z⟩, hw, hA⟩
    have hx₁ : x = x₁ := (mem_rightUnitor_inv_rel (ofType X) x x₁ u).mp hρ; subst hx₁
    rcases (mem_whiskerLeft_rel (ofType X) (attrRel S) x x₂ u z).mp hw with ⟨rfl, hz⟩
    exact ⟨z, (mem_attrRel_rel S u z).mp hz, hA⟩
  · exact fun ⟨z, hz, hA⟩ => ⟨(x, PUnit.unit),
      (mem_rightUnitor_inv_rel (ofType X) x x PUnit.unit).mpr rfl, (x, z),
      (mem_whiskerLeft_rel (ofType X) (attrRel S) x x PUnit.unit z).mpr ⟨rfl, hz⟩, hA⟩

@[simp, grind =] theorem mem_precondDiscardTask_rel {X Z Y : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y) (x : X) (y : Y) :
    (x, y) ∈ (precondDiscardTask A).rel ↔ ∃ z : Z, ((x, z), y) ∈ A.rel := by
  rw [precondDiscardTask_eq_precondTask_univ]; simp

/-- Post-conditioning `A : ofType X ⟶ ofType Y ⊗ ofType Z` against `S : Set Z` via `testRel S`:
`A ≫ (ofType Y ◁ testRel S) ≫ (ρ_ (ofType Y)).hom` (matching $(\mathrm{id}_Y \times S^\dagger)
\circ \mathfrak{A}$ in traditional composition order). -/
def postcondTask {X Y Z : Type u} (A : ofType X ⟶ ofType Y ⊗ ofType Z) (S : Set Z) :
    ofType X ⟶ ofType Y :=
  A ≫ (ofType Y ◁ testRel S) ≫ (ρ_ (ofType Y)).hom

theorem postcondTask_def {X Y Z : Type u} (A : ofType X ⟶ ofType Y ⊗ ofType Z) (S : Set Z) :
    postcondTask A S = A ≫ (ofType Y ◁ testRel S) ≫ (ρ_ (ofType Y)).hom := by rfl

/-- Discarding the auxiliary `Z` output of `A : ofType X ⟶ ofType Y ⊗ ofType Z` via `discardMap`. -/
def postcondDiscardTask {X Y Z : Type u} (A : ofType X ⟶ ofType Y ⊗ ofType Z) :
    ofType X ⟶ ofType Y :=
  A ≫ (ofType Y ◁ discardMap (ofType Z)) ≫ (ρ_ (ofType Y)).hom

theorem postcondDiscardTask_def {X Y Z : Type u} (A : ofType X ⟶ ofType Y ⊗ ofType Z) :
    postcondDiscardTask A = A ≫ (ofType Y ◁ discardMap (ofType Z)) ≫ (ρ_ (ofType Y)).hom := by rfl

/-- Discarding the `Z` output coincides with post-conditioning against `Set.univ`. -/
theorem postcondDiscardTask_eq_postcondTask_univ {X Y Z : Type u}
    (A : ofType X ⟶ ofType Y ⊗ ofType Z) :
    postcondDiscardTask A = postcondTask A Set.univ := by
  rw [postcondTask, testRel_univ_eq_discardMap, postcondDiscardTask]

@[simp, grind =] theorem mem_postcondTask_rel {X Y Z : Type u}
    (A : ofType X ⟶ ofType Y ⊗ ofType Z) (S : Set Z) (x : X) (y : Y) :
    (x, y) ∈ (postcondTask A S).rel ↔ ∃ z ∈ S, (x, (y, z)) ∈ A.rel := by
  constructor
  · rintro ⟨⟨y₁, z⟩, hA, ⟨y₂, u⟩, hw, hρ⟩
    rcases (mem_whiskerLeft_rel (ofType Y) (testRel S) y₁ y₂ z u).mp hw with ⟨rfl, hz⟩
    have hy : y₁ = y := (mem_rightUnitor_hom_rel (ofType Y) y₁ u y).mp hρ; subst hy
    exact ⟨z, (mem_testRel_rel S z u).mp hz, hA⟩
  · exact fun ⟨z, hz, hA⟩ => ⟨(y, z), hA, (y, PUnit.unit),
      (mem_whiskerLeft_rel (ofType Y) (testRel S) y y z PUnit.unit).mpr ⟨rfl, hz⟩,
      (mem_rightUnitor_hom_rel (ofType Y) y PUnit.unit y).mpr rfl⟩

@[simp, grind =] theorem mem_postcondDiscardTask_rel {X Y Z : Type u}
    (A : ofType X ⟶ ofType Y ⊗ ofType Z) (x : X) (y : Y) :
    (x, y) ∈ (postcondDiscardTask A).rel ↔ ∃ z : Z, (x, (y, z)) ∈ A.rel := by
  rw [postcondDiscardTask_eq_postcondTask_univ]; simp

/-- Relational transpose interchanges pre-conditioning and post-conditioning. -/
@[simp] theorem relDagger_precondTask {X Z Y : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y)
    (S : Set Z) : relDagger (precondTask A S) = postcondTask (relDagger A) S := by
  apply ofType_hom_ext; intro y x
  change (x, y) ∈ (precondTask A S).rel ↔ (y, x) ∈ (postcondTask (relDagger A) S).rel
  rw [mem_precondTask_rel, mem_postcondTask_rel]; rfl

@[simp] theorem relDagger_postcondTask {X Y Z : Type u} (A : ofType X ⟶ ofType Y ⊗ ofType Z)
    (S : Set Z) : relDagger (postcondTask A S) = precondTask (relDagger A) S := by
  apply ofType_hom_ext; intro y x
  change (x, y) ∈ (postcondTask A S).rel ↔ (y, x) ∈ (precondTask (relDagger A) S).rel
  rw [mem_postcondTask_rel, mem_precondTask_rel]; rfl

/-- Simultaneous pre-conditioning against `P : Set Z` and post-conditioning against `Q : Set W` of
`A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W`. -/
def prePostcondTask {X Z Y W : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W)
    (P : Set Z) (Q : Set W) : ofType X ⟶ ofType Y :=
  (ρ_ (ofType X)).inv ≫ (ofType X ◁ attrRel P) ≫ A ≫ (ofType Y ◁ testRel Q) ≫ (ρ_ (ofType Y)).hom

theorem prePostcondTask_def {X Z Y W : Type u} (A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W)
    (P : Set Z) (Q : Set W) :
    prePostcondTask A P Q =
      (ρ_ (ofType X)).inv ≫ (ofType X ◁ attrRel P) ≫ A ≫
        (ofType Y ◁ testRel Q) ≫ (ρ_ (ofType Y)).hom := by rfl

/-- Simultaneous pre/post-conditioning equals post-conditioning the pre-conditioned task. -/
theorem prePostcondTask_eq_postcond_precond {X Z Y W : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W) (P : Set Z) (Q : Set W) :
    prePostcondTask A P Q = postcondTask (precondTask A P) Q := by
  simp [prePostcondTask, postcondTask, precondTask, Category.assoc]

/-- Simultaneous pre/post-conditioning equals pre-conditioning the post-conditioned task. -/
theorem prePostcondTask_eq_precond_postcond {X Z Y W : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W) (P : Set Z) (Q : Set W) :
    prePostcondTask A P Q = precondTask (postcondTask A Q) P := by
  simp [prePostcondTask, postcondTask, precondTask, Category.assoc]

@[simp, grind =] theorem mem_prePostcondTask_rel {X Z Y W : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W) (P : Set Z) (Q : Set W) (x : X) (y : Y) :
    (x, y) ∈ (prePostcondTask A P Q).rel ↔
      ∃ p ∈ P, ∃ q ∈ Q, ((x, p), (y, q)) ∈ A.rel := by
  rw [prePostcondTask_eq_postcond_precond, mem_postcondTask_rel]
  exact ⟨fun ⟨q, hq, hpre⟩ => let ⟨p, hp, hA⟩ := (mem_precondTask_rel A P x (y, q)).mp hpre
    ⟨p, hp, q, hq, hA⟩,
    fun ⟨p, hp, q, hq, hA⟩ => ⟨q, hq, (mem_precondTask_rel A P x (y, q)).mpr ⟨p, hp, hA⟩⟩⟩

@[simp] theorem relDagger_prePostcondTask {X Z Y W : Type u}
    (A : ofType X ⊗ ofType Z ⟶ ofType Y ⊗ ofType W) (P : Set Z) (Q : Set W) :
    relDagger (prePostcondTask A P Q) = prePostcondTask (relDagger A) Q P := by
  apply ofType_hom_ext; intro y x
  change (x, y) ∈ (prePostcondTask A P Q).rel ↔
    (y, x) ∈ (prePostcondTask (relDagger A) Q P).rel
  rw [mem_prePostcondTask_rel, mem_prePostcondTask_rel]
  exact ⟨fun ⟨p, hp, q, hq, hA⟩ => ⟨q, hq, p, hp, hA⟩,
    fun ⟨q, hq, p, hp, hA⟩ => ⟨p, hp, q, hq, hA⟩⟩

/-! ### Discrepancy Witness for Untyped First-Factor Identity Subscript -/

/-- Concrete counterexample on distinct sets `X = {0}` and `Y = {1}` inside `Fin 2` (with `Z =
Fin 1`, `S = Set.univ`, and `A = {((0, 0), (1, 0))}`): post-composing `A` with
`{(p, q) | p.1 = q.1 ∧ p.1 ∈ X ∧ p.2 ∈ S}` (`id_X` on the first output factor) yields `∅`, whereas
post-composing with `{(p, q) | p.1 = q.1 ∧ p.1 ∈ Y ∧ p.2 ∈ S}` (`id_Y`) yields `{((0, 0), (1, 0))}`,
matching `{(x, y) | ∃ z ∈ S, (x, (y.1, z)) ∈ A}`. -/
theorem untyped_postcond_id_dom_discrepancy :
    let X : Set (Fin 2) := {0}
    let Y : Set (Fin 2) := {1}
    let S : Set (Fin 1) := Set.univ
    let A : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1) := {((0, 0), (1, 0))}
    let idXTestS : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1) :=
      {(p, q) | p.1 = q.1 ∧ p.1 ∈ X ∧ p.2 ∈ S}
    let idYTestS : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1) :=
      {(p, q) | p.1 = q.1 ∧ p.1 ∈ Y ∧ p.2 ∈ S}
    let intended : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1) :=
      {(x, y) | ∃ z ∈ S, (x, (y.1, z)) ∈ A}
    Disjoint X Y ∧ (∀ p q, (p, q) ∈ A → p.1 ∈ X ∧ q.1 ∈ Y) ∧ A.comp idXTestS = ∅ ∧
      A.comp idYTestS = {((0, 0), (1, 0))} ∧ intended = {((0, 0), (1, 0))} ∧
      A.comp idXTestS ≠ intended := by
  dsimp only
  have hidX : ({((0, 0), (1, 0))} : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1)).comp
      {(p, q) : (Fin 2 × Fin 1) × (Fin 2 × Fin 1) |
        p.1 = q.1 ∧ p.1 ∈ ({0} : Set (Fin 2)) ∧ p.2 ∈ (Set.univ : Set (Fin 1))} = ∅ := by
    ext ⟨p, q⟩; simp [SetRel.mem_comp]
  have hidY : ({((0, 0), (1, 0))} : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1)).comp
      {(p, q) : (Fin 2 × Fin 1) × (Fin 2 × Fin 1) |
        p.1 = q.1 ∧ p.1 ∈ ({1} : Set (Fin 2)) ∧ p.2 ∈ (Set.univ : Set (Fin 1))} =
      {((0, 0), (1, 0))} := by
    ext ⟨⟨x, u⟩, ⟨y, v⟩⟩; cases Subsingleton.elim u 0; cases Subsingleton.elim v 0
    simp [SetRel.mem_comp, Prod.exists, Prod.ext_iff, eq_comm]
  have hint : ({(x, y) : (Fin 2 × Fin 1) × (Fin 2 × Fin 1) |
      ∃ z ∈ (Set.univ : Set (Fin 1)),
        (x, (y.1, z)) ∈ ({((0, 0), (1, 0))} : SetRel (Fin 2 × Fin 1) (Fin 2 × Fin 1))}) =
      {((0, 0), (1, 0))} := by
    ext ⟨⟨x, u⟩, ⟨y, v⟩⟩; cases Subsingleton.elim u 0; cases Subsingleton.elim v 0
    simp [Prod.ext_iff]
  refine ⟨by simp, ?_, hidX, hidY, hint, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩; simp
  · rw [hidX, hint]; exact (Set.singleton_nonempty _).ne_empty.symm

end Papers.arxiv_2401_05364
