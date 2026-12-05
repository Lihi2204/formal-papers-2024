module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott and Gioele Zardini,
"Diagrammatic Negative Information", arXiv:2404.03224 (v2), https://arxiv.org/abs/2404.03224.
Original paper copyright (c) 2024 V. Abbott, G. Zardini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Yoneda

/-!
# Nategories, Hom-Functor String Diagrams, and Exact versus Inexact Norphism Composition

This module formalizes the categorical foundations of negative information via nategories and
functor string diagrams on covariant hom-functors (all declarations reside in
`namespace Papers.«arxiv-2404.03224»`):

1. **Nategories** (`Nategory`): equips a category `C` with universe-polymorphic norphism types
   `Nom a b`, binary incompatibility maps `incompat : Nom a b → (a ⟶ b) → Bool`, left and right
   inexact norphism compositions `norCompLeft` and `norCompRight`, and the left and right
   equivariance implications `equiv_left` and `equiv_right`, together with contrapositive
   compatibility propagation and multi-step compositional ban propagation.
2. **Hom-functors, Yoneda natural transformations, and sliding laws** (`coyonedaNatTransEquiv`,
   `coyoneda_map_sliding`): establishes the explicit bijection
   `(coyoneda.obj (op c) ⟶ coyoneda.obj (op a)) ≃ (a ⟶ c)` sending `η` to `η.app c (𝟙 c)` with
   inverse `f ↦ coyoneda.map f.op`, contravariant composition compatibility, and the functor-wire
   sliding identity commuting natural transformations on `coyoneda` past postcomposition maps in
   `Type v`.
3. **Curried norphisms and exact versus inexact compositions** (`curriedIncompat`,
   `curriedIncompatHom`, `homPredToTypeHom`, `exactNorCompLeft`, `exactNorCompRight`): represents
   Boolean predicates on `a ⟶ b` as morphisms `(coyoneda.obj (op a)).obj b ⟶ ULift.{v} Bool` in
   `Type v`, proves that `exactNorCompLeft` and `exactNorCompRight` factor categorically in
   `Type v` through `(coyoneda.map f.op).app c` and `(coyoneda.obj (op a)).map g`, establishes
   unitality, contravariant functoriality, bimodule commutativity, and monotonicity, and
   characterizes the nategory equivariance axioms as pointwise inequalities `≤` on
   `(_ ⟶ _) → Bool`.
4. **Canonical exact nategory and strictly inexact benchmark** (`ExactPredCat`, `DisplacementCat`):
   equips `ExactPredCat C` with the canonical exact hom-predicate nategory structure where inexact
   and exact compositions coincide, and constructs a concrete nategory `DisplacementCat` on
   `SingleObj (Multiplicative ℤ)` driven by the absolute-value triangle inequality in which both
   left and right inexact compositions are strictly smaller (`<`) than their exact counterparts.

## Main declarations

- `Papers.«arxiv-2404.03224».Nategory`
- `Papers.«arxiv-2404.03224».Nategory.incompat_norCompLeft_eq_false`,
  `Papers.«arxiv-2404.03224».Nategory.incompat_norCompRight_eq_false`
- `Papers.«arxiv-2404.03224».incompat_of_norCompLeft_norCompRight`,
  `Papers.«arxiv-2404.03224».incompat_of_norCompRight_norCompLeft`
- `Papers.«arxiv-2404.03224».coyonedaNatTransEquiv`,
  `Papers.«arxiv-2404.03224».coyonedaNatTransEquiv_id`,
  `Papers.«arxiv-2404.03224».coyonedaNatTransEquiv_comp`,
  `Papers.«arxiv-2404.03224».coyonedaNatTransEquiv_symm_comp`
- `Papers.«arxiv-2404.03224».coyoneda_map_sliding`,
  `Papers.«arxiv-2404.03224».coyonedaNatTransEquiv_symm_sliding`,
  `Papers.«arxiv-2404.03224».coyoneda_map_sliding_apply_left`,
  `Papers.«arxiv-2404.03224».coyoneda_map_sliding_apply_right`
- `Papers.«arxiv-2404.03224».homPredToTypeHom`, `Papers.«arxiv-2404.03224».curriedIncompat`,
  `Papers.«arxiv-2404.03224».curriedIncompatHom`
- `Papers.«arxiv-2404.03224».exactNorCompLeft`, `Papers.«arxiv-2404.03224».exactNorCompRight`,
  `Papers.«arxiv-2404.03224».exactNorCompRight_exactNorCompLeft`
- `Papers.«arxiv-2404.03224».coyoneda_map_comp_homPredToTypeHom`,
  `Papers.«arxiv-2404.03224».coyoneda_obj_map_comp_homPredToTypeHom`,
  `Papers.«arxiv-2404.03224».coyoneda_map_comp_curriedIncompatHom`,
  `Papers.«arxiv-2404.03224».coyoneda_obj_map_comp_curriedIncompatHom`
- `Papers.«arxiv-2404.03224».equiv_left_iff_le`, `Papers.«arxiv-2404.03224».equiv_right_iff_le`,
  `Papers.«arxiv-2404.03224».curriedIncompat_norCompLeft_le`,
  `Papers.«arxiv-2404.03224».curriedIncompat_norCompRight_le`
- `Papers.«arxiv-2404.03224».ExactPredCat`, `Papers.«arxiv-2404.03224».instCategoryExactPredCat`,
  `Papers.«arxiv-2404.03224».instNategoryExactPredCat`,
  `Papers.«arxiv-2404.03224».exactPredCat_incompat_norCompLeft_iff`,
  `Papers.«arxiv-2404.03224».exactPredCat_incompat_norCompRight_iff`
- `Papers.«arxiv-2404.03224».DisplacementCat`,
  `Papers.«arxiv-2404.03224».instCategoryDisplacementCat`,
  `Papers.«arxiv-2404.03224».instNategoryDisplacementCat`,
  `Papers.«arxiv-2404.03224».displacementCat_curriedIncompat_norCompLeft_lt`,
  `Papers.«arxiv-2404.03224».displacementCat_curriedIncompat_norCompRight_lt`

## Source correspondence

Formalizes Section 2 of `arXiv:2404.03224v2`:
- `def:nategory`, `eq:010-nategory-incompat`, `eq:011-nategory-comp`, `eq:012-nategory-norcomp`,
  `eq:cond1` (`equiv-1`), `eq:cond2` (`equiv-2`): `Nategory`, `Nategory.Nom`, `Nategory.incompat`,
  `Nategory.norCompLeft`, `Nategory.norCompRight`, `Nategory.equiv_left`, `Nategory.equiv_right`,
  `incompat_of_norCompLeft_norCompRight`, `incompat_of_norCompRight_norCompLeft`.
- `fig:FSD`, `fig:FSDhom`: `coyonedaNatTransEquiv`, `coyonedaNatTransEquiv_comp`,
  `coyoneda_map_sliding`, `coyonedaNatTransEquiv_symm_sliding`,
  `coyoneda_map_sliding_apply_left`, `coyoneda_map_sliding_apply_right`.
- `fig:FSDnorph`: `curriedIncompat`, `curriedIncompatHom`, `homPredToTypeHom`, `exactNorCompLeft`,
  `exactNorCompRight`, `exactNorCompRight_exactNorCompLeft`,
  `coyoneda_map_comp_homPredToTypeHom`, `coyoneda_obj_map_comp_homPredToTypeHom`,
  `coyoneda_map_comp_curriedIncompatHom`, `coyoneda_obj_map_comp_curriedIncompatHom`.
- `fig:inexact-composition`: `equiv_left_iff_le`, `equiv_right_iff_le`,
  `curriedIncompat_norCompLeft_le`, `curriedIncompat_norCompRight_le`, `ExactPredCat`,
  `DisplacementCat`, `displacementCat_curriedIncompat_norCompLeft_lt`,
  `displacementCat_curriedIncompat_norCompRight_lt`.
-/

@[expose] public section

universe w v u

namespace Papers.arxiv_2404_03224

open CategoryTheory Opposite

/-! ### 1. Nategories and Propagation of Negative Information -/

/-- A nategory structure on a category `C` assigns to each pair of objects `a, b : C` a type of
norphisms `Nom a b` (encoding bans or negative constraints on morphisms `a ⟶ b`), a Boolean
incompatibility relation `incompat : Nom a b → (a ⟶ b) → Bool`, and left and right inexact
norphism composition operations `norCompLeft` and `norCompRight` satisfying left and right
equivariance with respect to categorical composition `≫`. -/
class Nategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) where
  /-- The type of norphisms between two objects of `C`. -/
  Nom : C → C → Type w
  /-- Binary incompatibility function evaluating to `true` when norphism `n` bans morphism `f`. -/
  incompat : ∀ {a b : C}, Nom a b → (a ⟶ b) → Bool
  /-- Left inexact composition of a morphism `f : a ⟶ b` with a norphism `n : Nom a c`. -/
  norCompLeft : ∀ {a b c : C}, (a ⟶ b) → Nom a c → Nom b c
  /-- Right inexact composition of a norphism `n : Nom a c` with a morphism `g : b ⟶ c`. -/
  norCompRight : ∀ {a b c : C}, Nom a c → (b ⟶ c) → Nom a b
  /-- Left equivariance: if `norCompLeft f n` is incompatible with `g`, then `n` is incompatible
  with `f ≫ g`. -/
  equiv_left : ∀ {a b c : C} (f : a ⟶ b) (n : Nom a c) (g : b ⟶ c),
    incompat (norCompLeft f n) g = true → incompat n (f ≫ g) = true
  /-- Right equivariance: if `norCompRight n g` is incompatible with `f`, then `n` is incompatible
  with `f ≫ g`. -/
  equiv_right : ∀ {a b c : C} (n : Nom a c) (g : b ⟶ c) (f : a ⟶ b),
    incompat (norCompRight n g) f = true → incompat n (f ≫ g) = true

section NategoryPropagation

variable {C : Type u} [Category.{v} C] [Nategory.{w} C]

/-- Contrapositive left equivariance: if a composite morphism `f ≫ g` is compatible with `n`, then
`g` is compatible with `Nategory.norCompLeft f n`. -/
theorem Nategory.incompat_norCompLeft_eq_false {a b c : C} (f : a ⟶ b) (n : Nategory.Nom a c)
    (g : b ⟶ c) (h : Nategory.incompat n (f ≫ g) = false) :
    Nategory.incompat (Nategory.norCompLeft f n) g = false := by
  rw [← Bool.not_eq_true] at h ⊢
  exact fun hg ↦ h (Nategory.equiv_left f n g hg)

/-- Contrapositive right equivariance: if a composite morphism `f ≫ g` is compatible with `n`, then
`f` is compatible with `Nategory.norCompRight n g`. -/
theorem Nategory.incompat_norCompRight_eq_false {a b c : C} (n : Nategory.Nom a c) (g : b ⟶ c)
    (f : a ⟶ b) (h : Nategory.incompat n (f ≫ g) = false) :
    Nategory.incompat (Nategory.norCompRight n g) f = false := by
  rw [← Bool.not_eq_true] at h ⊢
  exact fun hf ↦ h (Nategory.equiv_right n g f hf)

/-- Three-step ban propagation associating left inexact composition before right inexact
composition: if `norCompRight (norCompLeft f n) h` bans `g`, then `n` bans `f ≫ g ≫ h`. -/
theorem incompat_of_norCompLeft_norCompRight {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (n : Nategory.Nom a d)
    (hban : Nategory.incompat (Nategory.norCompRight (Nategory.norCompLeft f n) h) g = true) :
    Nategory.incompat n (f ≫ g ≫ h) = true :=
  Nategory.equiv_left f n (g ≫ h) (Nategory.equiv_right (Nategory.norCompLeft f n) h g hban)

/-- Three-step ban propagation associating right inexact composition before left inexact
composition: if `norCompLeft f (norCompRight n h)` bans `g`, then `n` bans `f ≫ g ≫ h`. -/
theorem incompat_of_norCompRight_norCompLeft {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (n : Nategory.Nom a d)
    (hban : Nategory.incompat (Nategory.norCompLeft f (Nategory.norCompRight n h)) g = true) :
    Nategory.incompat n (f ≫ g ≫ h) = true := by
  rw [← Category.assoc]
  exact Nategory.equiv_right n h (f ≫ g) (Nategory.equiv_left f (Nategory.norCompRight n h) g hban)

end NategoryPropagation

/-! ### 2. Hom-Functors, Yoneda Natural Transformations, and Sliding Laws -/

section CoyonedaStringDiagrams

variable {C : Type u} [Category.{v} C]

/-- The Yoneda bijection between natural transformations `coyoneda.obj (op c) ⟶ coyoneda.obj (op a)`
of covariant hom-functors and morphisms `a ⟶ c` in `C`, sending `η` to `η.app c (𝟙 c)` and sending
`f : a ⟶ c` to precomposition `coyoneda.map f.op`. -/
def coyonedaNatTransEquiv (a c : C) :
    (coyoneda.obj (op c) ⟶ coyoneda.obj (op a)) ≃ (a ⟶ c) :=
  coyonedaEquiv

/-- Unfolding equation for `coyonedaNatTransEquiv` in terms of `coyonedaEquiv`. -/
theorem coyonedaNatTransEquiv_def (a c : C) :
    coyonedaNatTransEquiv a c = coyonedaEquiv :=
  rfl

@[simp, grind =]
theorem coyonedaNatTransEquiv_apply (a c : C)
    (η : coyoneda.obj (op c) ⟶ coyoneda.obj (op a)) :
    coyonedaNatTransEquiv a c η = η.app c (𝟙 c) :=
  rfl

@[simp, grind =]
theorem coyonedaNatTransEquiv_symm_apply (a c : C) (f : a ⟶ c) :
    (coyonedaNatTransEquiv a c).symm f = coyoneda.map f.op :=
  rfl

/-- Pointwise action of `(coyonedaNatTransEquiv a c).symm f` at object `b` on `g : c ⟶ b` is
precomposition `f ≫ g`. -/
@[simp, grind =]
theorem coyonedaNatTransEquiv_symm_app (a c : C) (f : a ⟶ c) (b : C) (g : c ⟶ b) :
    ((coyonedaNatTransEquiv a c).symm f).app b g = f ≫ g :=
  rfl

/-- The Yoneda bijection maps the identity natural transformation on `coyoneda.obj (op a)` to the
identity morphism `𝟙 a`. -/
@[grind =]
theorem coyonedaNatTransEquiv_id (a : C) :
    coyonedaNatTransEquiv a a (𝟙 (coyoneda.obj (op a))) = 𝟙 a := by
  simp

/-- Contravariant functoriality of `coyonedaNatTransEquiv`: composing natural transformations
`coyoneda.obj (op c) ⟶ coyoneda.obj (op b) ⟶ coyoneda.obj (op a)` corresponds to composing the
underlying morphisms `a ⟶ b ⟶ c`. -/
@[grind =]
theorem coyonedaNatTransEquiv_comp (a b c : C)
    (η : coyoneda.obj (op c) ⟶ coyoneda.obj (op b))
    (θ : coyoneda.obj (op b) ⟶ coyoneda.obj (op a)) :
    coyonedaNatTransEquiv a c (η ≫ θ) =
      coyonedaNatTransEquiv a b θ ≫ coyonedaNatTransEquiv b c η := by
  have hθ := (coyonedaNatTransEquiv a b).symm_apply_apply θ
  rw [coyonedaNatTransEquiv_symm_apply] at hθ
  conv_lhs => rw [← hθ]
  rfl

/-- Contravariant functoriality of `(coyonedaNatTransEquiv _ _).symm`: a composite morphism
`f₁ ≫ f₂ : a ⟶ c` lifts to the reversed composition of natural transformations on covariant
hom-functors. -/
theorem coyonedaNatTransEquiv_symm_comp {a b c : C} (f₁ : a ⟶ b) (f₂ : b ⟶ c) :
    (coyonedaNatTransEquiv a c).symm (f₁ ≫ f₂) =
      (coyonedaNatTransEquiv b c).symm f₂ ≫ (coyonedaNatTransEquiv a b).symm f₁ := by
  simp only [coyonedaNatTransEquiv_symm_apply, op_comp, Functor.map_comp]

/-- Categorical functor-string-diagram sliding identity: for `f : a ⟶ c` and `h : b ⟶ d`, applying
the natural transformation `coyoneda.map f.op` at `b` and then postcomposing via
`(coyoneda.obj (op a)).map h` equals first postcomposing via `(coyoneda.obj (op c)).map h` and then
applying `coyoneda.map f.op` at `d`. -/
theorem coyoneda_map_sliding {a b c d : C} (f : a ⟶ c) (h : b ⟶ d) :
    (coyoneda.map f.op).app b ≫ (coyoneda.obj (op a)).map h =
      (coyoneda.obj (op c)).map h ≫ (coyoneda.map f.op).app d :=
  ((coyoneda.map f.op).naturality h).symm

/-- Sliding identity phrased directly via `(coyonedaNatTransEquiv a c).symm f`. -/
theorem coyonedaNatTransEquiv_symm_sliding {a b c d : C} (f : a ⟶ c) (h : b ⟶ d) :
    ((coyonedaNatTransEquiv a c).symm f).app b ≫ (coyoneda.obj (op a)).map h =
      (coyoneda.obj (op c)).map h ≫ ((coyonedaNatTransEquiv a c).symm f).app d :=
  coyoneda_map_sliding f h

/-- Pointwise evaluation of the left-hand side of `coyoneda_map_sliding` on `g : c ⟶ b` yields
`(f ≫ g) ≫ h`. -/
@[simp, grind =]
theorem coyoneda_map_sliding_apply_left {a b c d : C} (f : a ⟶ c) (h : b ⟶ d) (g : c ⟶ b) :
    ((coyoneda.map f.op).app b ≫ (coyoneda.obj (op a)).map h) g = (f ≫ g) ≫ h :=
  rfl

/-- Pointwise evaluation of the right-hand side of `coyoneda_map_sliding` on `g : c ⟶ b` yields
`f ≫ (g ≫ h)`. -/
@[simp, grind =]
theorem coyoneda_map_sliding_apply_right {a b c d : C} (f : a ⟶ c) (h : b ⟶ d) (g : c ⟶ b) :
    ((coyoneda.obj (op c)).map h ≫ (coyoneda.map f.op).app d) g = f ≫ (g ≫ h) :=
  rfl

end CoyonedaStringDiagrams

/-! ### 3. Curried Norphisms and Exact versus Inexact Hom-Functor Compositions -/

section ExactAndInexactComposition

variable {C : Type u} [Category.{v} C]

/-- Lifts a Boolean predicate `ν : (a ⟶ b) → Bool` on a hom-set to a morphism
`(coyoneda.obj (op a)).obj b ⟶ ULift.{v} Bool` in `Type v`. -/
def homPredToTypeHom {a b : C} (ν : (a ⟶ b) → Bool) :
    (coyoneda.obj (op a)).obj b ⟶ ULift.{v} Bool :=
  TypeCat.ofHom (fun f ↦ ULift.up (ν f))

/-- Unfolding equation for `homPredToTypeHom`. -/
theorem homPredToTypeHom_def {a b : C} (ν : (a ⟶ b) → Bool) :
    homPredToTypeHom ν = TypeCat.ofHom (fun f ↦ ULift.up (ν f)) :=
  rfl

@[simp, grind =]
theorem homPredToTypeHom_apply {a b : C} (ν : (a ⟶ b) → Bool) (f : a ⟶ b) :
    homPredToTypeHom ν f = ULift.up (ν f) :=
  rfl

/-- Lifting hom-set predicates to morphisms into `ULift.{v} Bool` in `Type v` is injective. -/
@[simp]
theorem homPredToTypeHom_inj {a b : C} {ν₁ ν₂ : (a ⟶ b) → Bool} :
    homPredToTypeHom ν₁ = homPredToTypeHom ν₂ ↔ ν₁ = ν₂ := by
  constructor
  · intro h
    funext f
    exact ULift.up.inj (types_congr_hom h f)
  · rintro rfl
    rfl

/-- The curried incompatibility predicate `(a ⟶ b) → Bool` associated with a norphism
`n : Nategory.Nom a b`. -/
def curriedIncompat [Nategory.{w} C] {a b : C} (n : Nategory.Nom a b) : (a ⟶ b) → Bool :=
  Nategory.incompat n

/-- Unfolding equation for `curriedIncompat`. -/
theorem curriedIncompat_def [Nategory.{w} C] {a b : C} (n : Nategory.Nom a b) :
    curriedIncompat n = Nategory.incompat n :=
  rfl

@[simp, grind =]
theorem curriedIncompat_apply [Nategory.{w} C] {a b : C} (n : Nategory.Nom a b) (f : a ⟶ b) :
    curriedIncompat n f = Nategory.incompat n f :=
  rfl

/-- The curried incompatibility predicate of a norphism `n : Nategory.Nom a b` viewed as a morphism
`(coyoneda.obj (op a)).obj b ⟶ ULift.{v} Bool` in `Type v`. -/
def curriedIncompatHom [Nategory.{w} C] {a b : C} (n : Nategory.Nom a b) :
    (coyoneda.obj (op a)).obj b ⟶ ULift.{v} Bool :=
  TypeCat.ofHom (fun f ↦ ULift.up (Nategory.incompat n f))

/-- `curriedIncompatHom n` coincides with `homPredToTypeHom (curriedIncompat n)`. -/
theorem curriedIncompatHom_def [Nategory.{w} C] {a b : C} (n : Nategory.Nom a b) :
    curriedIncompatHom n = homPredToTypeHom (curriedIncompat n) :=
  rfl

@[simp, grind =]
theorem curriedIncompatHom_apply [Nategory.{w} C] {a b : C} (n : Nategory.Nom a b) (f : a ⟶ b) :
    curriedIncompatHom n f = ULift.up (Nategory.incompat n f) :=
  rfl

/-- Exact left composition of a morphism `f : a ⟶ b` with a hom-set predicate `ν : (a ⟶ c) → Bool`,
sending `g : b ⟶ c` to `ν (f ≫ g)`. -/
def exactNorCompLeft {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) → Bool) : (b ⟶ c) → Bool :=
  fun g ↦ ν (f ≫ g)

/-- Unfolding equation for `exactNorCompLeft`. -/
theorem exactNorCompLeft_def {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) → Bool) :
    exactNorCompLeft f ν = fun g ↦ ν (f ≫ g) :=
  rfl

@[simp, grind =]
theorem exactNorCompLeft_apply {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) → Bool) (g : b ⟶ c) :
    exactNorCompLeft f ν g = ν (f ≫ g) :=
  rfl

/-- Exact right composition of a hom-set predicate `ν : (a ⟶ c) → Bool` with a morphism
`g : b ⟶ c`, sending `f : a ⟶ b` to `ν (f ≫ g)`. -/
def exactNorCompRight {a b c : C} (ν : (a ⟶ c) → Bool) (g : b ⟶ c) : (a ⟶ b) → Bool :=
  fun f ↦ ν (f ≫ g)

/-- Unfolding equation for `exactNorCompRight`. -/
theorem exactNorCompRight_def {a b c : C} (ν : (a ⟶ c) → Bool) (g : b ⟶ c) :
    exactNorCompRight ν g = fun f ↦ ν (f ≫ g) :=
  rfl

@[simp, grind =]
theorem exactNorCompRight_apply {a b c : C} (ν : (a ⟶ c) → Bool) (g : b ⟶ c) (f : a ⟶ b) :
    exactNorCompRight ν g f = ν (f ≫ g) :=
  rfl

/-- Exact left composition with an identity morphism `𝟙 a` acts as the identity on predicates. -/
@[simp, grind =]
theorem exactNorCompLeft_id {a c : C} (ν : (a ⟶ c) → Bool) :
    exactNorCompLeft (𝟙 a) ν = ν := by
  funext g
  simp

/-- Exact right composition with an identity morphism `𝟙 c` acts as the identity on predicates. -/
@[simp, grind =]
theorem exactNorCompRight_id {a c : C} (ν : (a ⟶ c) → Bool) :
    exactNorCompRight ν (𝟙 c) = ν := by
  funext f
  simp

/-- Contravariant associativity of `exactNorCompLeft` along a composite morphism `f₁ ≫ f₂`. -/
@[grind =]
theorem exactNorCompLeft_comp {a b c d : C} (f₁ : a ⟶ b) (f₂ : b ⟶ c) (ν : (a ⟶ d) → Bool) :
    exactNorCompLeft (f₁ ≫ f₂) ν = exactNorCompLeft f₂ (exactNorCompLeft f₁ ν) := by
  funext g
  simp [Category.assoc]

/-- Contravariant associativity of `exactNorCompRight` along a composite morphism `g₁ ≫ g₂`. -/
@[grind =]
theorem exactNorCompRight_comp {a b c d : C} (ν : (a ⟶ d) → Bool) (g₁ : b ⟶ c) (g₂ : c ⟶ d) :
    exactNorCompRight ν (g₁ ≫ g₂) = exactNorCompRight (exactNorCompRight ν g₂) g₁ := by
  funext f
  simp [Category.assoc]

/-- Bimodule commutativity: exact left composition with `f : a ⟶ b` and exact right composition
with `h : c ⟶ d` commute on predicates `ν : (a ⟶ d) → Bool`. -/
theorem exactNorCompRight_exactNorCompLeft {a b c d : C} (f : a ⟶ b) (ν : (a ⟶ d) → Bool)
    (h : c ⟶ d) :
    exactNorCompRight (exactNorCompLeft f ν) h = exactNorCompLeft f (exactNorCompRight ν h) := by
  funext g
  simp [Category.assoc]

/-- Exact left composition is monotone with respect to the pointwise order on hom-set predicates. -/
theorem exactNorCompLeft_mono {a b c : C} (f : a ⟶ b) {ν₁ ν₂ : (a ⟶ c) → Bool} (h : ν₁ ≤ ν₂) :
    exactNorCompLeft f ν₁ ≤ exactNorCompLeft f ν₂ :=
  fun g ↦ h (f ≫ g)

/-- Exact right composition is monotone with respect to the pointwise order on hom-set
predicates. -/
theorem exactNorCompRight_mono {a b c : C} (g : b ⟶ c) {ν₁ ν₂ : (a ⟶ c) → Bool} (h : ν₁ ≤ ν₂) :
    exactNorCompRight ν₁ g ≤ exactNorCompRight ν₂ g :=
  fun f ↦ h (f ≫ g)

/-- Categorical factorization of `exactNorCompLeft` in `Type v`: precomposing `homPredToTypeHom ν`
with the Yoneda natural transformation component `(coyoneda.map f.op).app c` represents
`exactNorCompLeft f ν`. -/
theorem coyoneda_map_comp_homPredToTypeHom {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) → Bool) :
    (coyoneda.map f.op).app c ≫ homPredToTypeHom ν = homPredToTypeHom (exactNorCompLeft f ν) := by
  ext g
  rfl

/-- Categorical factorization of `exactNorCompRight` in `Type v`: precomposing `homPredToTypeHom ν`
with the covariant hom-functor action `(coyoneda.obj (op a)).map g` represents
`exactNorCompRight ν g`. -/
theorem coyoneda_obj_map_comp_homPredToTypeHom {a b c : C} (ν : (a ⟶ c) → Bool) (g : b ⟶ c) :
    (coyoneda.obj (op a)).map g ≫ homPredToTypeHom ν =
      homPredToTypeHom (exactNorCompRight ν g) := by
  ext f
  rfl

/-- Categorical factorization of exact left composition on a curried norphism in `Type v`. -/
theorem coyoneda_map_comp_curriedIncompatHom [Nategory.{w} C] {a b c : C} (f : a ⟶ b)
    (n : Nategory.Nom a c) :
    (coyoneda.map f.op).app c ≫ curriedIncompatHom n =
      homPredToTypeHom (exactNorCompLeft f (curriedIncompat n)) :=
  coyoneda_map_comp_homPredToTypeHom f (curriedIncompat n)

/-- Categorical factorization of exact right composition on a curried norphism in `Type v`. -/
theorem coyoneda_obj_map_comp_curriedIncompatHom [Nategory.{w} C] {a b c : C}
    (n : Nategory.Nom a c) (g : b ⟶ c) :
    (coyoneda.obj (op a)).map g ≫ curriedIncompatHom n =
      homPredToTypeHom (exactNorCompRight (curriedIncompat n) g) :=
  coyoneda_obj_map_comp_homPredToTypeHom (curriedIncompat n) g

/-- Equivalence between the left equivariance implication for a morphism `f : a ⟶ b` and norphism
`n` and the pointwise inequality `incompat (norCompLeft f n) ≤ exactNorCompLeft f (incompat n)` on
`(b ⟶ c) → Bool`. -/
theorem equiv_left_iff_le {Nom : C → C → Type w}
    (incompat : ∀ {x y : C}, Nom x y → (x ⟶ y) → Bool)
    (norCompLeft : ∀ {x y z : C}, (x ⟶ y) → Nom x z → Nom y z)
    {a b c : C} (f : a ⟶ b) (n : Nom a c) :
    (∀ g : b ⟶ c, incompat (norCompLeft f n) g = true → incompat n (f ≫ g) = true) ↔
      incompat (norCompLeft f n) ≤ exactNorCompLeft f (incompat n) := by
  simp only [Pi.le_def, Bool.le_iff_imp, exactNorCompLeft_apply]

/-- Equivalence between the right equivariance implication for a norphism `n` and morphism
`g : b ⟶ c` and the pointwise inequality
`incompat (norCompRight n g) ≤ exactNorCompRight (incompat n) g` on `(a ⟶ b) → Bool`. -/
theorem equiv_right_iff_le {Nom : C → C → Type w}
    (incompat : ∀ {x y : C}, Nom x y → (x ⟶ y) → Bool)
    (norCompRight : ∀ {x y z : C}, Nom x z → (y ⟶ z) → Nom x y)
    {a b c : C} (n : Nom a c) (g : b ⟶ c) :
    (∀ f : a ⟶ b, incompat (norCompRight n g) f = true → incompat n (f ≫ g) = true) ↔
      incompat (norCompRight n g) ≤ exactNorCompRight (incompat n) g := by
  simp only [Pi.le_def, Bool.le_iff_imp, exactNorCompRight_apply]

/-- In any nategory, the curried incompatibility predicate of the left inexact composition
`Nategory.norCompLeft f n` is pointwise bounded above by
`exactNorCompLeft f (curriedIncompat n)`. -/
theorem curriedIncompat_norCompLeft_le [Nategory.{w} C] {a b c : C} (f : a ⟶ b)
    (n : Nategory.Nom a c) :
    curriedIncompat (Nategory.norCompLeft f n) ≤ exactNorCompLeft f (curriedIncompat n) :=
  (equiv_left_iff_le Nategory.incompat Nategory.norCompLeft f n).mp (Nategory.equiv_left f n)

/-- In any nategory, the curried incompatibility predicate of the right inexact composition
`Nategory.norCompRight n g` is pointwise bounded above by
`exactNorCompRight (curriedIncompat n) g`. -/
theorem curriedIncompat_norCompRight_le [Nategory.{w} C] {a b c : C} (n : Nategory.Nom a c)
    (g : b ⟶ c) :
    curriedIncompat (Nategory.norCompRight n g) ≤ exactNorCompRight (curriedIncompat n) g :=
  (equiv_right_iff_le Nategory.incompat Nategory.norCompRight n g).mp (Nategory.equiv_right n g)

end ExactAndInexactComposition

/-! ### 4. Canonical Exact Nategory and Strictly Inexact Benchmark -/

section ExactPredCat

/-- Type wrapper equipping any category `C` with the canonical exact nategory structure whose
norphisms `a → b` are Boolean predicates `(a ⟶ b) → Bool` composed via `exactNorCompLeft` and
`exactNorCompRight`. -/
def ExactPredCat (C : Type u) : Type u :=
  C

/-- `ExactPredCat C` inherits the category structure of `C`. -/
instance instCategoryExactPredCat {C : Type u} [Category.{v} C] : Category.{v} (ExactPredCat C) :=
  inferInstanceAs (Category.{v} C)

/-- Every category `C` wrapped as `ExactPredCat C` forms a nategory with
`Nom a b = ((a ⟶ b) → Bool)` in which left and right norphism compositions are given by
`exactNorCompLeft` and `exactNorCompRight`. -/
instance instNategoryExactPredCat {C : Type u} [Category.{v} C] :
    Nategory.{v} (ExactPredCat C) where
  Nom a b := (a ⟶ b) → Bool
  incompat ν f := ν f
  norCompLeft f ν := exactNorCompLeft f ν
  norCompRight ν g := exactNorCompRight ν g
  equiv_left _ _ _ h := h
  equiv_right _ _ _ h := h

@[simp, grind =]
theorem exactPredCat_incompat_apply {C : Type u} [Category.{v} C] {a b : ExactPredCat C}
    (ν : (a ⟶ b) → Bool) (f : a ⟶ b) :
    Nategory.incompat (C := ExactPredCat C) ν f = ν f :=
  rfl

@[simp, grind =]
theorem exactPredCat_curriedIncompat {C : Type u} [Category.{v} C] {a b : ExactPredCat C}
    (ν : Nategory.Nom (C := ExactPredCat C) a b) :
    curriedIncompat (C := ExactPredCat C) ν = ν :=
  rfl

/-- In `ExactPredCat C`, left nategorical composition coincides with `exactNorCompLeft`. -/
@[simp, grind =]
theorem exactPredCat_norCompLeft {C : Type u} [Category.{v} C] {a b c : ExactPredCat C}
    (f : a ⟶ b) (ν : Nategory.Nom (C := ExactPredCat C) a c) :
    Nategory.norCompLeft (C := ExactPredCat C) f ν = exactNorCompLeft f ν :=
  rfl

/-- In `ExactPredCat C`, right nategorical composition coincides with `exactNorCompRight`. -/
@[simp, grind =]
theorem exactPredCat_norCompRight {C : Type u} [Category.{v} C] {a b c : ExactPredCat C}
    (ν : Nategory.Nom (C := ExactPredCat C) a c) (g : b ⟶ c) :
    Nategory.norCompRight (C := ExactPredCat C) ν g = exactNorCompRight ν g :=
  rfl

/-- In `ExactPredCat C`, left equivariance is a reversible logical equivalence. -/
theorem exactPredCat_incompat_norCompLeft_iff {C : Type u} [Category.{v} C]
    {a b c : ExactPredCat C} (f : a ⟶ b) (ν : Nategory.Nom (C := ExactPredCat C) a c)
    (g : b ⟶ c) :
    Nategory.incompat (C := ExactPredCat C) (Nategory.norCompLeft f ν) g = true ↔
      Nategory.incompat (C := ExactPredCat C) ν (f ≫ g) = true :=
  Iff.rfl

/-- In `ExactPredCat C`, right equivariance is a reversible logical equivalence. -/
theorem exactPredCat_incompat_norCompRight_iff {C : Type u} [Category.{v} C]
    {a b c : ExactPredCat C} (ν : Nategory.Nom (C := ExactPredCat C) a c) (g : b ⟶ c)
    (f : a ⟶ b) :
    Nategory.incompat (C := ExactPredCat C) (Nategory.norCompRight ν g) f = true ↔
      Nategory.incompat (C := ExactPredCat C) ν (f ≫ g) = true :=
  Iff.rfl

end ExactPredCat

section DisplacementCat

/-- Single-object category of integer displacements `SingleObj (Multiplicative ℤ)`, used as a
concrete benchmark in which triangle-inequality norphism composition is strictly inexact. -/
def DisplacementCat : Type :=
  SingleObj (Multiplicative ℤ)

/-- `DisplacementCat` inherits the single-object monoid category structure of
`SingleObj (Multiplicative ℤ)`. -/
instance instCategoryDisplacementCat : Category.{0} DisplacementCat :=
  inferInstanceAs (Category (SingleObj (Multiplicative ℤ)))

/-- The unique object of `DisplacementCat`. -/
def DisplacementCat.star : DisplacementCat :=
  SingleObj.star (Multiplicative ℤ)

/-- Constructs an endomorphism of `DisplacementCat.star` from an integer displacement `z : ℤ`. -/
def DisplacementCat.ofInt (z : ℤ) : DisplacementCat.star ⟶ DisplacementCat.star :=
  Multiplicative.ofAdd z

/-- Extracts the underlying integer displacement of a morphism in `DisplacementCat`. -/
def DisplacementCat.toInt {a b : DisplacementCat} (f : a ⟶ b) : ℤ :=
  Multiplicative.toAdd f

@[simp, grind =]
theorem DisplacementCat.toInt_ofInt (z : ℤ) :
    DisplacementCat.toInt (DisplacementCat.ofInt z) = z :=
  rfl

@[simp, grind =]
theorem DisplacementCat.toInt_comp {a b c : DisplacementCat} (f : a ⟶ b) (g : b ⟶ c) :
    DisplacementCat.toInt (f ≫ g) = DisplacementCat.toInt g + DisplacementCat.toInt f :=
  rfl

/-- Nategory structure on `DisplacementCat` in which a norphism `B : ℕ` bans displacements `h`
with `|toInt h| < B`, and inexact compositions subtract displacement lengths `B - |toInt f|`.
Equivariance holds by the triangle inequality `|g + f| ≤ |g| + |f|` on `ℤ`. -/
instance instNategoryDisplacementCat : Nategory.{0} DisplacementCat where
  Nom _ _ := ℕ
  incompat B h := decide ((DisplacementCat.toInt h).natAbs < B)
  norCompLeft f B := B - (DisplacementCat.toInt f).natAbs
  norCompRight B g := B - (DisplacementCat.toInt g).natAbs
  equiv_left f _ g h :=
    decide_eq_true <| lt_of_le_of_lt
      (Int.natAbs_add_le (DisplacementCat.toInt g) (DisplacementCat.toInt f))
      (Nat.add_lt_of_lt_sub (of_decide_eq_true h))
  equiv_right _ g f h :=
    decide_eq_true <| lt_of_le_of_lt
      ((Int.natAbs_add_le (DisplacementCat.toInt g) (DisplacementCat.toInt f)).trans_eq
        (Nat.add_comm _ _))
      (Nat.add_lt_of_lt_sub (of_decide_eq_true h))

/-- Witness that left equivariance is strictly non-reversible in general nategories: for minimum
displacement threshold `B = 2` and step `f = ofInt 2`, the inexact left composition
`norCompLeft f 2` is strictly smaller (`<`) than `exactNorCompLeft f (curriedIncompat 2)` because
opposing displacement `g = ofInt (-2)` cancels `f` to `0` (`|0| < 2`) while `2 - |2| = 0`. -/
theorem displacementCat_curriedIncompat_norCompLeft_lt :
    curriedIncompat
        (Nategory.norCompLeft (C := DisplacementCat) (DisplacementCat.ofInt 2) (2 : ℕ)) <
      exactNorCompLeft (DisplacementCat.ofInt 2)
        (curriedIncompat (C := DisplacementCat) (a := DisplacementCat.star)
          (b := DisplacementCat.star) (2 : ℕ)) := by
  refine lt_of_le_of_ne (curriedIncompat_norCompLeft_le (DisplacementCat.ofInt 2) (2 : ℕ)) ?_
  intro heq
  have hval := congrFun heq (DisplacementCat.ofInt (-2))
  revert hval
  decide

/-- Witness that right equivariance is strictly non-reversible in general nategories: for minimum
displacement threshold `B = 2` and step `g = ofInt (-2)`, the inexact right composition
`norCompRight 2 g` is strictly smaller (`<`) than `exactNorCompRight (curriedIncompat 2) g`. -/
theorem displacementCat_curriedIncompat_norCompRight_lt :
    curriedIncompat
        (Nategory.norCompRight (C := DisplacementCat) (a := DisplacementCat.star) (2 : ℕ)
          (DisplacementCat.ofInt (-2))) <
      exactNorCompRight
        (curriedIncompat (C := DisplacementCat) (a := DisplacementCat.star)
          (b := DisplacementCat.star) (2 : ℕ))
        (DisplacementCat.ofInt (-2)) := by
  refine lt_of_le_of_ne (curriedIncompat_norCompRight_le (2 : ℕ) (DisplacementCat.ofInt (-2))) ?_
  intro heq
  have hval := congrFun heq (DisplacementCat.ofInt 2)
  revert hval
  decide

end DisplacementCat

end Papers.arxiv_2404_03224
