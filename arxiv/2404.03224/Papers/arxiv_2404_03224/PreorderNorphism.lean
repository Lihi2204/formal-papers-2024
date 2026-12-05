module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott and Gioele Zardini,
"Diagrammatic Negative Information", arXiv:2404.03224 (v2), https://arxiv.org/abs/2404.03224.
Original paper copyright (c) 2024 V. Abbott, G. Zardini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Enriched.LocallyPreordered
public import Papers.arxiv_2404_03224.Nategory

/-!
# Diagrammatic Preorders, Preorder Transforms on Hom-Sets, and Expansive Norphisms

This module formalizes the preorder-transform representation of locally preordered categories and
expansive nategories from Section 3 and Section 3.1 of `arXiv:2404.03224v2` (all declarations
reside in `namespace Papers.«arxiv-2404.03224»`):

1. **Diagrammatic preorders on hom-sets and two-category carry-through**
   (`homIdent_comp_homOfLE`, `le_iff_nonempty_withInitialHom`, `withInitialComp_whiskerLeft`,
   `withInitialComp_whiskerRight`, `withInitialComp_horizComp`, `bicat_incl_map_horizComp`):
   represents hom-set inequalities `f ≤ g` for `f, g : a ⟶ b` as identifying-morphism
   substitutions `WithInitial.identHom f ≫ WithInitial.incl.map (homOfLE h) =
   WithInitial.identHom g` in `WithInitial (a ⟶ b)`, proves left, right, and two-sided horizontal
   carry-through under the pointed smash-composition bifunctor `LocallyPreordered.withInitialComp`,
   and connects them to horizontal `2`-morphism composition `(f ◁ θ) ≫ (η ▷ h)` in
   `LocallyPreorderedBicat C`.
2. **Order-implication on `Bool` and expansive hom-set predicates** (`bool_le_iff_imp`,
   `withInitial_bool_identHom_false_comp`, `IsExpansivePred`, `expansivePredEquivOrderHom`,
   `orderPredEquivPreordHom`): characterizes the order `false < true` on `Bool` as logical
   implication and as an irreversible transform in `WithInitial Bool`, defines expansive
   (upward-closed ban) predicates on hom-sets, proves contrapositive downward-closure of feasible
   morphisms, and establishes order isomorphisms with `(a ⟶ b) →o Bool` and morphisms
   `Preord.of (a ⟶ b) ⟶ Preord.of (ULift.{v} Bool)` in `Preord.{v}`.
3. **Exact monotone norphism compositions and expansive nategories** (`exactOrderNorCompLeft`,
   `exactOrderNorCompRight`, `ExpansiveNategory`, `curriedOrderIncompat`,
   `curriedOrderIncompat_norCompLeft_le`, `curriedOrderIncompat_norCompRight_le`,
   `incompat_comp_of_norCompLeft_of_le`, `incompat_comp_of_norCompRight_of_le`): lifts exact left
   and right hom-predicate compositions to `(a ⟶ b) →o Bool` with categorical factorizations in
   `Preord.{v}` and two-variable monotonicity, expresses nategorical equivariance as preorder
   inequalities and `WithInitial` identHom factorizations, and proves combined
   equivariance-expansiveness search-space pruning.
4. **Canonical exact expansive nategory and concrete `Preord` benchmark** (`ExactOrderPredCat`,
   `instExpansiveNategoryExactOrderPredCat`, `natEvalOnePosNor`,
   `natEvalOnePosNor_pruning_benchmark`): equips `ExactOrderPredCat C` with the canonical
   `ExpansiveNategory` structure `Nom a b = ((a ⟶ b) →o Bool)` and demonstrates strict expansive
   pruning on `Preord.of ℕ` along the successor (`n ↦ n + 1`) and doubling (`n ↦ 2 * n`)
   endomorphisms.

## Main declarations

- `Papers.«arxiv-2404.03224».homIdent_comp_homOfLE`,
  `Papers.«arxiv-2404.03224».le_iff_nonempty_withInitialHom`,
  `Papers.«arxiv-2404.03224».le_iff_exists_identHom_comp`
- `Papers.«arxiv-2404.03224».withInitialComp_whiskerLeft`,
  `Papers.«arxiv-2404.03224».withInitialComp_whiskerRight`,
  `Papers.«arxiv-2404.03224».withInitialComp_horizComp`,
  `Papers.«arxiv-2404.03224».withInitialComp_identHom_horizComp`
- `Papers.«arxiv-2404.03224».bicat_horizComp_eq`,
  `Papers.«arxiv-2404.03224».bicat_incl_map_whiskerLeft`,
  `Papers.«arxiv-2404.03224».bicat_incl_map_whiskerRight`,
  `Papers.«arxiv-2404.03224».bicat_incl_map_horizComp`
- `Papers.«arxiv-2404.03224».bool_le_iff_imp`, `Papers.«arxiv-2404.03224».bool_false_lt_true`,
  `Papers.«arxiv-2404.03224».withInitial_bool_identHom_false_comp`,
  `Papers.«arxiv-2404.03224».not_nonempty_withInitial_bool_true_to_false`
- `Papers.«arxiv-2404.03224».IsExpansivePred`, `Papers.«arxiv-2404.03224».isExpansivePred_iff`,
  `Papers.«arxiv-2404.03224».IsExpansivePred.eq_false_of_le`,
  `Papers.«arxiv-2404.03224».expansivePredEquivOrderHom`,
  `Papers.«arxiv-2404.03224».orderPredEquivPreordHom`
- `Papers.«arxiv-2404.03224».exactOrderNorCompLeft`,
  `Papers.«arxiv-2404.03224».exactOrderNorCompRight`,
  `Papers.«arxiv-2404.03224».exactOrderNorCompRight_exactOrderNorCompLeft`,
  `Papers.«arxiv-2404.03224».precompOrderHom_comp_orderPredEquivPreordHom`,
  `Papers.«arxiv-2404.03224».preordCoyonedaObj_map_comp_orderPredEquivPreordHom`
- `Papers.«arxiv-2404.03224».ExpansiveNategory`, `Papers.«arxiv-2404.03224».curriedOrderIncompat`,
  `Papers.«arxiv-2404.03224».curriedOrderIncompat_norCompLeft_le`,
  `Papers.«arxiv-2404.03224».curriedOrderIncompat_norCompRight_le`,
  `Papers.«arxiv-2404.03224».curriedOrderIncompat_norCompLeft_identHom_comp`,
  `Papers.«arxiv-2404.03224».curriedOrderIncompat_norCompRight_identHom_comp`,
  `Papers.«arxiv-2404.03224».incompat_comp_of_norCompLeft_of_le`,
  `Papers.«arxiv-2404.03224».incompat_comp_of_norCompRight_of_le`
- `Papers.«arxiv-2404.03224».ExactOrderPredCat`, `Papers.«arxiv-2404.03224».ExactOrderPredCat.of`,
  `Papers.«arxiv-2404.03224».ExactOrderPredCat.ofHom`,
  `Papers.«arxiv-2404.03224».ExactOrderPredCat.asHom`,
  `Papers.«arxiv-2404.03224».instCategoryExactOrderPredCat`,
  `Papers.«arxiv-2404.03224».instLocallyPreorderedExactOrderPredCat`,
  `Papers.«arxiv-2404.03224».instExpansiveNategoryExactOrderPredCat`,
  `Papers.«arxiv-2404.03224».exactOrderPredCat_incompat_norCompLeft_iff`,
  `Papers.«arxiv-2404.03224».exactOrderPredCat_incompat_norCompRight_iff`,
  `Papers.«arxiv-2404.03224».natEvalOnePosNor`,
  `Papers.«arxiv-2404.03224».natEvalOnePosNor_pruning_benchmark`

## Source correspondence

Formalizes Section 3 and Section 3.1 of `arXiv:2404.03224v2`:
- `fig:preorder`: `bool_le_iff_imp`, `bool_false_lt_true`,
  `withInitial_bool_identHom_false_comp`, `not_nonempty_withInitial_bool_true_to_false` (building
  on `CategoryTheory.WithInitial.identHom` and `CategoryTheory.WithInitial.identHom_comp_homOfLE`).
- `fig:FSDpreorders`, `fig:preorder-short`: `homIdent_comp_homOfLE`,
  `le_iff_nonempty_withInitialHom`, `le_iff_exists_identHom_comp`.
- `fig:twocategory`: `withInitialComp_whiskerLeft`, `withInitialComp_whiskerRight`,
  `withInitialComp_horizComp`, `withInitialComp_identHom_horizComp`, `bicat_horizComp_eq`,
  `bicat_incl_map_whiskerLeft`, `bicat_incl_map_whiskerRight`, `bicat_incl_map_horizComp`.
- `fig:inexactpreorder`: `IsExpansivePred`, `isExpansivePred_iff`,
  `IsExpansivePred.eq_false_of_le`, `expansivePredEquivOrderHom`, `orderPredEquivPreordHom`,
  `exactOrderNorCompLeft`, `exactOrderNorCompRight`, `ExpansiveNategory`, `curriedOrderIncompat`,
  `curriedOrderIncompat_norCompLeft_le`, `curriedOrderIncompat_norCompRight_le`,
  `curriedOrderIncompat_norCompLeft_identHom_comp`,
  `curriedOrderIncompat_norCompRight_identHom_comp`, `incompat_comp_of_norCompLeft_of_le`,
  `incompat_comp_of_norCompRight_of_le`, `ExactOrderPredCat`,
  `natEvalOnePosNor_pruning_benchmark`.
-/

@[expose] public section

universe w v u

namespace Papers.arxiv_2404_03224

open CategoryTheory CategoryTheory.Prod
open scoped Preord

/-! ### 1. Diagrammatic Preorders on Hom-Sets and Two-Category Carry-Through -/

section HomSetTransforms

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Substitution identity on initial-adjoined hom-set preorders `WithInitial (a ⟶ b)`: when
`f ≤ g` for `f, g : a ⟶ b`, postcomposing the identifying morphism `WithInitial.identHom f` with
`WithInitial.incl.map (homOfLE h)` produces `WithInitial.identHom g`. -/
theorem homIdent_comp_homOfLE {a b : C} {f g : a ⟶ b} (h : f ≤ g) :
    WithInitial.identHom f ≫ WithInitial.incl.map (homOfLE h) = WithInitial.identHom g :=
  WithInitial.identHom_comp_homOfLE h

/-- A preorder relation `f ≤ g` between morphisms `f, g : a ⟶ b` holds if and only if there exists
a transform `WithInitial.of f ⟶ WithInitial.of g` in `WithInitial (a ⟶ b)`. -/
theorem le_iff_nonempty_withInitialHom {a b : C} (f g : a ⟶ b) :
    f ≤ g ↔ Nonempty ((WithInitial.of f : WithInitial (a ⟶ b)) ⟶ WithInitial.of g) :=
  WithInitial.nonempty_hom_of_iff.symm

/-- A preorder relation `f ≤ g` between morphisms `f, g : a ⟶ b` holds if and only if the
identifying morphism `WithInitial.identHom g` factors through `WithInitial.identHom f` in
`WithInitial (a ⟶ b)`. -/
theorem le_iff_exists_identHom_comp {a b : C} (f g : a ⟶ b) :
    f ≤ g ↔
      ∃ t : (WithInitial.of f : WithInitial (a ⟶ b)) ⟶ WithInitial.of g,
        WithInitial.identHom f ≫ t = WithInitial.identHom g :=
  WithInitial.exists_identHom_comp_eq_iff.symm

/-- Left whiskering of hom-set transforms under `LocallyPreordered.withInitialComp`: composing the
identity transform on `WithInitial.of h` (`h : a ⟶ b`) with `WithInitial.incl.map (homOfLE hfg)`
(`f ≤ g` in `b ⟶ c`) yields the inequality transform for `h ≫ f ≤ h ≫ g`. -/
@[simp, grind =]
theorem withInitialComp_whiskerLeft {a b c : C} (h : a ⟶ b) {f g : b ⟶ c} (hfg : f ≤ g) :
    (LocallyPreordered.withInitialComp a b c).map
        (𝟙 (WithInitial.of h) ×ₘ WithInitial.incl.map (homOfLE hfg)) =
      WithInitial.incl.map (homOfLE (LocallyPreordered.comp_mono_right h hfg)) :=
  rfl

/-- Right whiskering of hom-set transforms under `LocallyPreordered.withInitialComp`: composing
`WithInitial.incl.map (homOfLE hfg)` (`f ≤ g` in `a ⟶ b`) with the identity transform on
`WithInitial.of k` (`k : b ⟶ c`) yields the inequality transform for `f ≫ k ≤ g ≫ k`. -/
@[simp, grind =]
theorem withInitialComp_whiskerRight {a b c : C} {f g : a ⟶ b} (hfg : f ≤ g) (k : b ⟶ c) :
    (LocallyPreordered.withInitialComp a b c).map
        (WithInitial.incl.map (homOfLE hfg) ×ₘ 𝟙 (WithInitial.of k)) =
      WithInitial.incl.map (homOfLE (LocallyPreordered.comp_mono_left hfg k)) :=
  rfl

/-- Two-sided horizontal carry-through of hom-set transforms under
`LocallyPreordered.withInitialComp` using the product-morphism notation `×ₘ`. -/
theorem withInitialComp_horizComp {a b c : C} {f g : a ⟶ b} {k h : b ⟶ c}
    (hfg : f ≤ g) (hkh : k ≤ h) :
    (LocallyPreordered.withInitialComp a b c).map
        (WithInitial.incl.map (homOfLE hfg) ×ₘ WithInitial.incl.map (homOfLE hkh)) =
      WithInitial.incl.map (homOfLE (LocallyPreordered.comp_mono hfg hkh)) :=
  LocallyPreordered.withInitialComp_map_incl_homOfLE a b c hfg hkh

/-- Substitution of composite identifying morphisms along two-sided horizontal transforms in
`WithInitial (a ⟶ c)`: smash-composing `WithInitial.identHom f` and `WithInitial.identHom k` and
then applying the horizontal inequality transform for `f ≤ g` and `k ≤ h` yields
`WithInitial.identHom (g ≫ h)`. -/
theorem withInitialComp_identHom_horizComp {a b c : C} {f g : a ⟶ b} {k h : b ⟶ c}
    (hfg : f ≤ g) (hkh : k ≤ h) :
    (LocallyPreordered.withInitialComp a b c).map
          (WithInitial.identHom f ×ₘ WithInitial.identHom k) ≫
        (LocallyPreordered.withInitialComp a b c).map
          (WithInitial.incl.map (homOfLE hfg) ×ₘ WithInitial.incl.map (homOfLE hkh)) =
      WithInitial.identHom (g ≫ h) :=
  rfl

end HomSetTransforms

section StrictTwoCategoryBridge

open Bicategory

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Horizontal composition `(f ◁ θ) ≫ (η ▷ h)` of `2`-morphisms `η : f ⟶ g` and `θ : k ⟶ h` in the
strict `2`-category `LocallyPreorderedBicat C` witnesses joint monotonicity `f ≫ k ≤ g ≫ h`. -/
theorem bicat_horizComp_eq {a b c : LocallyPreorderedBicat C} {f g : a ⟶ b} {k h : b ⟶ c}
    (η : f ⟶ g) (θ : k ⟶ h) :
    (f ◁ θ) ≫ (η ▷ h) =
      homOfLE (LocallyPreordered.comp_mono (C := LocallyPreorderedBicat C)
        (leOfHom η) (leOfHom θ)) :=
  Subsingleton.elim _ _

/-- Inclusion into `WithInitial` intertwines left whiskering `h ◁ homOfLE hfg` in
`LocallyPreorderedBicat C` with `LocallyPreordered.withInitialComp`. -/
theorem bicat_incl_map_whiskerLeft {a b c : LocallyPreorderedBicat C} (h : a ⟶ b) {f g : b ⟶ c}
    (hfg : f ≤ g) :
    WithInitial.incl.map (h ◁ homOfLE hfg) =
      (LocallyPreordered.withInitialComp a b c).map
        (𝟙 (WithInitial.of h) ×ₘ WithInitial.incl.map (homOfLE hfg)) :=
  rfl

/-- Inclusion into `WithInitial` intertwines right whiskering `homOfLE hfg ▷ k` in
`LocallyPreorderedBicat C` with `LocallyPreordered.withInitialComp`. -/
theorem bicat_incl_map_whiskerRight {a b c : LocallyPreorderedBicat C} {f g : a ⟶ b} (hfg : f ≤ g)
    (k : b ⟶ c) :
    WithInitial.incl.map (homOfLE hfg ▷ k) =
      (LocallyPreordered.withInitialComp a b c).map
        (WithInitial.incl.map (homOfLE hfg) ×ₘ 𝟙 (WithInitial.of k)) :=
  rfl

/-- Inclusion into `WithInitial` intertwines horizontal `2`-morphism composition
`(f ◁ θ) ≫ (η ▷ h)` in `LocallyPreorderedBicat C` with the smash-composition bifunctor
`LocallyPreordered.withInitialComp`. -/
theorem bicat_incl_map_horizComp {a b c : LocallyPreorderedBicat C} {f g : a ⟶ b} {k h : b ⟶ c}
    (η : f ⟶ g) (θ : k ⟶ h) :
    WithInitial.incl.map ((f ◁ θ) ≫ (η ▷ h)) =
      (LocallyPreordered.withInitialComp a b c).map
        (WithInitial.incl.map η ×ₘ WithInitial.incl.map θ) :=
  rfl

end StrictTwoCategoryBridge

/-! ### 2. Order-Implication on `Bool` and Expansive Hom-Set Predicates -/

section BoolAndExpansivePreds

/-- On `Bool`, the canonical order `false ≤ true` coincides with logical implication
`b₁ = true → b₂ = true`. -/
theorem bool_le_iff_imp (b₁ b₂ : Bool) : b₁ ≤ b₂ ↔ (b₁ = true → b₂ = true) :=
  Bool.le_iff_imp

/-- Strict inequality `false < true` in the two-element preorder `Bool` (`Preord.of Bool`). -/
theorem bool_false_lt_true : (false : Preord.of Bool) < (true : Preord.of Bool) :=
  Bool.false_lt_true

/-- In `WithInitial Bool`, the inequality `false ≤ true` induces the identifying-morphism
factorization `WithInitial.identHom false ≫ WithInitial.incl.map (homOfLE ...) =
WithInitial.identHom true`. -/
theorem withInitial_bool_identHom_false_comp :
    WithInitial.identHom false ≫ WithInitial.incl.map (homOfLE Bool.false_lt_true.le) =
      WithInitial.identHom true :=
  WithInitial.identHom_comp_homOfLE Bool.false_lt_true.le

/-- Irreversibility of the implication transform in `WithInitial Bool`: there is no morphism from
`WithInitial.of true` to `WithInitial.of false`. -/
theorem not_nonempty_withInitial_bool_true_to_false :
    ¬ Nonempty ((WithInitial.of true : WithInitial Bool) ⟶ WithInitial.of false) := by
  rw [WithInitial.nonempty_hom_of_iff]
  decide

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- A Boolean predicate `ν : (a ⟶ b) → Bool` on a hom-set of a locally preordered category is
*expansive* if it is monotone: whenever `f ≤ g` and `f` is banned (`ν f = true`), `g` is also
banned (`ν g = true`). -/
def IsExpansivePred {a b : C} (ν : (a ⟶ b) → Bool) : Prop :=
  Monotone ν

/-- Unfolding equation for `IsExpansivePred`. -/
theorem isExpansivePred_def {a b : C} (ν : (a ⟶ b) → Bool) :
    IsExpansivePred ν = Monotone ν :=
  rfl

/-- Characterization of `IsExpansivePred ν` as upward propagation of bans along `f ≤ g`. -/
@[simp, grind =]
theorem isExpansivePred_iff {a b : C} {ν : (a ⟶ b) → Bool} :
    IsExpansivePred ν ↔ ∀ ⦃f g : a ⟶ b⦄, f ≤ g → ν f = true → ν g = true := by
  constructor
  · intro h f g hfg hf
    exact Bool.le_iff_imp.mp (h hfg) hf
  · intro h f g hfg
    exact Bool.le_iff_imp.mpr (h hfg)

/-- Contrapositive downward-closure of feasibility: if `ν` is expansive, `f ≤ g`, and `g` is
unbanned (`ν g = false`), then `f` is also unbanned (`ν f = false`). -/
theorem IsExpansivePred.eq_false_of_le {a b : C} {ν : (a ⟶ b) → Bool} (hν : IsExpansivePred ν)
    {f g : a ⟶ b} (hfg : f ≤ g) (hg : ν g = false) :
    ν f = false := by
  rw [← Bool.not_eq_true] at hg ⊢
  exact fun hf ↦ hg (isExpansivePred_iff.mp hν hfg hf)

/-- Exact left composition `exactNorCompLeft f ν` preserves expansiveness of hom-set predicates. -/
theorem IsExpansivePred.exactNorCompLeft {a b c : C} (f : a ⟶ b) {ν : (a ⟶ c) → Bool}
    (hν : IsExpansivePred ν) :
    IsExpansivePred (Papers.arxiv_2404_03224.exactNorCompLeft f ν) :=
  fun _ _ hg ↦ hν (LocallyPreordered.comp_mono_right f hg)

/-- Exact right composition `exactNorCompRight ν g` preserves expansiveness of hom-set
predicates. -/
theorem IsExpansivePred.exactNorCompRight {a b c : C} {ν : (a ⟶ c) → Bool}
    (hν : IsExpansivePred ν) (g : b ⟶ c) :
    IsExpansivePred (Papers.arxiv_2404_03224.exactNorCompRight ν g) :=
  fun _ _ hf ↦ hν (LocallyPreordered.comp_mono_left hf g)

/-- Order isomorphism between the subtype of expansive hom-set predicates
`{ ν : (a ⟶ b) → Bool // IsExpansivePred ν }` and bundled monotone maps `(a ⟶ b) →o Bool`. -/
def expansivePredEquivOrderHom (a b : C) :
    { ν : (a ⟶ b) → Bool // IsExpansivePred ν } ≃o ((a ⟶ b) →o Bool) where
  toFun ν := ⟨ν.1, ν.2⟩
  invFun ν := ⟨ν, ν.monotone⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `expansivePredEquivOrderHom`. -/
theorem expansivePredEquivOrderHom_def (a b : C) :
    expansivePredEquivOrderHom a b =
      { toFun := fun ν ↦ ⟨ν.1, ν.2⟩
        invFun := fun ν ↦ ⟨ν, ν.monotone⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl } :=
  rfl

@[simp, grind =]
theorem expansivePredEquivOrderHom_apply (a b : C)
    (ν : { ν : (a ⟶ b) → Bool // IsExpansivePred ν }) (f : a ⟶ b) :
    expansivePredEquivOrderHom a b ν f = ν.1 f :=
  rfl

@[simp, grind =]
theorem expansivePredEquivOrderHom_symm_apply (a b : C) (ν : (a ⟶ b) →o Bool) :
    ((expansivePredEquivOrderHom a b).symm ν).1 = ν :=
  rfl

/-- Order isomorphism between bundled monotone predicates `(a ⟶ b) →o Bool` and morphisms
`Preord.of (a ⟶ b) ⟶ Preord.of (ULift.{v} Bool)` in `Preord.{v}`. -/
def orderPredEquivPreordHom (a b : C) :
    ((a ⟶ b) →o Bool) ≃o (Preord.of (a ⟶ b) ⟶ Preord.of (ULift.{v} Bool)) where
  toFun ν := Preord.ofHom ν.uliftRightMap
  invFun φ := ⟨fun f ↦ (φ f).down, fun _ _ h ↦ φ.hom.monotone h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `orderPredEquivPreordHom`. -/
theorem orderPredEquivPreordHom_def (a b : C) :
    orderPredEquivPreordHom a b =
      { toFun := fun ν ↦ Preord.ofHom ν.uliftRightMap
        invFun := fun φ ↦ ⟨fun f ↦ (φ f).down, fun _ _ h ↦ φ.hom.monotone h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl } :=
  rfl

@[simp, grind =]
theorem orderPredEquivPreordHom_apply (a b : C) (ν : (a ⟶ b) →o Bool) (f : a ⟶ b) :
    orderPredEquivPreordHom a b ν f = ULift.up (ν f) :=
  rfl

@[simp, grind =]
theorem orderPredEquivPreordHom_symm_apply (a b : C)
    (φ : Preord.of (a ⟶ b) ⟶ Preord.of (ULift.{v} Bool)) (f : a ⟶ b) :
    (orderPredEquivPreordHom a b).symm φ f = (φ f).down :=
  rfl

end BoolAndExpansivePreds

/-! ### 3. Exact Monotone Norphism Compositions and Expansive Nategories -/

section ExactOrderComposition

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Exact left composition of a morphism `f : a ⟶ b` with a bundled monotone predicate
`ν : (a ⟶ c) →o Bool`, defined by precomposing with `LocallyPreordered.precompOrderHom f c`. -/
def exactOrderNorCompLeft {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) →o Bool) : (b ⟶ c) →o Bool :=
  ν.comp (LocallyPreordered.precompOrderHom f c)

/-- Unfolding equation for `exactOrderNorCompLeft`. -/
theorem exactOrderNorCompLeft_def {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) →o Bool) :
    exactOrderNorCompLeft f ν = ν.comp (LocallyPreordered.precompOrderHom f c) :=
  rfl

@[simp, grind =]
theorem exactOrderNorCompLeft_apply {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) →o Bool) (g : b ⟶ c) :
    exactOrderNorCompLeft f ν g = ν (f ≫ g) :=
  rfl

/-- Coercion of `exactOrderNorCompLeft f ν` to a function equals `exactNorCompLeft f ν`. -/
@[grind =]
theorem exactOrderNorCompLeft_coe {a b c : C} (f : a ⟶ b) (ν : (a ⟶ c) →o Bool) :
    (exactOrderNorCompLeft f ν : (b ⟶ c) → Bool) = exactNorCompLeft f ν :=
  rfl

/-- Exact right composition of a bundled monotone predicate `ν : (a ⟶ c) →o Bool` with a morphism
`g : b ⟶ c`, defined by precomposing with `LocallyPreordered.postcompOrderHom a g`. -/
def exactOrderNorCompRight {a b c : C} (ν : (a ⟶ c) →o Bool) (g : b ⟶ c) : (a ⟶ b) →o Bool :=
  ν.comp (LocallyPreordered.postcompOrderHom a g)

/-- Unfolding equation for `exactOrderNorCompRight`. -/
theorem exactOrderNorCompRight_def {a b c : C} (ν : (a ⟶ c) →o Bool) (g : b ⟶ c) :
    exactOrderNorCompRight ν g = ν.comp (LocallyPreordered.postcompOrderHom a g) :=
  rfl

@[simp, grind =]
theorem exactOrderNorCompRight_apply {a b c : C} (ν : (a ⟶ c) →o Bool) (g : b ⟶ c) (f : a ⟶ b) :
    exactOrderNorCompRight ν g f = ν (f ≫ g) :=
  rfl

/-- Coercion of `exactOrderNorCompRight ν g` to a function equals `exactNorCompRight ν g`. -/
@[grind =]
theorem exactOrderNorCompRight_coe {a b c : C} (ν : (a ⟶ c) →o Bool) (g : b ⟶ c) :
    (exactOrderNorCompRight ν g : (a ⟶ b) → Bool) = exactNorCompRight ν g :=
  rfl

@[simp, grind =]
theorem exactOrderNorCompLeft_id {a c : C} (ν : (a ⟶ c) →o Bool) :
    exactOrderNorCompLeft (𝟙 a) ν = ν := by
  ext g
  simp

@[simp, grind =]
theorem exactOrderNorCompRight_id {a c : C} (ν : (a ⟶ c) →o Bool) :
    exactOrderNorCompRight ν (𝟙 c) = ν := by
  ext f
  simp

/-- Contravariant functoriality of `exactOrderNorCompLeft` along a composite morphism
`f₁ ≫ f₂`. -/
@[grind =]
theorem exactOrderNorCompLeft_comp {a b c d : C} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (ν : (a ⟶ d) →o Bool) :
    exactOrderNorCompLeft (f₁ ≫ f₂) ν = exactOrderNorCompLeft f₂ (exactOrderNorCompLeft f₁ ν) := by
  ext g
  simp [Category.assoc]

/-- Contravariant functoriality of `exactOrderNorCompRight` along a composite morphism
`g₁ ≫ g₂`. -/
@[grind =]
theorem exactOrderNorCompRight_comp {a b c d : C} (ν : (a ⟶ d) →o Bool) (g₁ : b ⟶ c)
    (g₂ : c ⟶ d) :
    exactOrderNorCompRight ν (g₁ ≫ g₂) =
      exactOrderNorCompRight (exactOrderNorCompRight ν g₂) g₁ := by
  ext f
  simp [Category.assoc]

/-- Left-right bimodule commutativity of `exactOrderNorCompLeft` and `exactOrderNorCompRight`. -/
theorem exactOrderNorCompRight_exactOrderNorCompLeft {a b c d : C} (f : a ⟶ b)
    (ν : (a ⟶ d) →o Bool) (h : c ⟶ d) :
    exactOrderNorCompRight (exactOrderNorCompLeft f ν) h =
      exactOrderNorCompLeft f (exactOrderNorCompRight ν h) := by
  ext g
  simp [Category.assoc]

/-- Monotonicity of `exactOrderNorCompLeft` in the morphism argument: `f₁ ≤ f₂` implies
`exactOrderNorCompLeft f₁ ν ≤ exactOrderNorCompLeft f₂ ν`. -/
theorem exactOrderNorCompLeft_mono_left {a b c : C} {f₁ f₂ : a ⟶ b} (hf : f₁ ≤ f₂)
    (ν : (a ⟶ c) →o Bool) :
    exactOrderNorCompLeft f₁ ν ≤ exactOrderNorCompLeft f₂ ν :=
  fun g ↦ ν.monotone (LocallyPreordered.comp_mono_left hf g)

/-- Monotonicity of `exactOrderNorCompLeft` in the predicate argument: `ν₁ ≤ ν₂` implies
`exactOrderNorCompLeft f ν₁ ≤ exactOrderNorCompLeft f ν₂`. -/
theorem exactOrderNorCompLeft_mono_right {a b c : C} (f : a ⟶ b) {ν₁ ν₂ : (a ⟶ c) →o Bool}
    (hν : ν₁ ≤ ν₂) :
    exactOrderNorCompLeft f ν₁ ≤ exactOrderNorCompLeft f ν₂ :=
  fun g ↦ hν (f ≫ g)

/-- Joint monotonicity of `exactOrderNorCompLeft` in both morphism and predicate arguments. -/
theorem exactOrderNorCompLeft_mono {a b c : C} {f₁ f₂ : a ⟶ b} {ν₁ ν₂ : (a ⟶ c) →o Bool}
    (hf : f₁ ≤ f₂) (hν : ν₁ ≤ ν₂) :
    exactOrderNorCompLeft f₁ ν₁ ≤ exactOrderNorCompLeft f₂ ν₂ :=
  (exactOrderNorCompLeft_mono_left hf ν₁).trans (exactOrderNorCompLeft_mono_right f₂ hν)

/-- Monotonicity of `exactOrderNorCompRight` in the predicate argument: `ν₁ ≤ ν₂` implies
`exactOrderNorCompRight ν₁ g ≤ exactOrderNorCompRight ν₂ g`. -/
theorem exactOrderNorCompRight_mono_left {a b c : C} {ν₁ ν₂ : (a ⟶ c) →o Bool} (hν : ν₁ ≤ ν₂)
    (g : b ⟶ c) :
    exactOrderNorCompRight ν₁ g ≤ exactOrderNorCompRight ν₂ g :=
  fun f ↦ hν (f ≫ g)

/-- Monotonicity of `exactOrderNorCompRight` in the morphism argument: `g₁ ≤ g₂` implies
`exactOrderNorCompRight ν g₁ ≤ exactOrderNorCompRight ν g₂`. -/
theorem exactOrderNorCompRight_mono_right {a b c : C} (ν : (a ⟶ c) →o Bool) {g₁ g₂ : b ⟶ c}
    (hg : g₁ ≤ g₂) :
    exactOrderNorCompRight ν g₁ ≤ exactOrderNorCompRight ν g₂ :=
  fun f ↦ ν.monotone (LocallyPreordered.comp_mono_right f hg)

/-- Joint monotonicity of `exactOrderNorCompRight` in both predicate and morphism arguments. -/
theorem exactOrderNorCompRight_mono {a b c : C} {ν₁ ν₂ : (a ⟶ c) →o Bool} {g₁ g₂ : b ⟶ c}
    (hν : ν₁ ≤ ν₂) (hg : g₁ ≤ g₂) :
    exactOrderNorCompRight ν₁ g₁ ≤ exactOrderNorCompRight ν₂ g₂ :=
  (exactOrderNorCompRight_mono_left hν g₁).trans (exactOrderNorCompRight_mono_right ν₂ hg)

/-- Categorical factorization of `exactOrderNorCompLeft` in `Preord.{v}` via precomposition with
`LocallyPreordered.precompOrderHom f c`. -/
theorem precompOrderHom_comp_orderPredEquivPreordHom {a b c : C} (f : a ⟶ b)
    (ν : (a ⟶ c) →o Bool) :
    Preord.ofHom (LocallyPreordered.precompOrderHom f c) ≫ orderPredEquivPreordHom a c ν =
      orderPredEquivPreordHom b c (exactOrderNorCompLeft f ν) := by
  ext g
  rfl

/-- Categorical factorization of `exactOrderNorCompRight` in `Preord.{v}` via the enriched
covariant hom-functor `LocallyPreordered.preordCoyonedaObj a`. -/
theorem preordCoyonedaObj_map_comp_orderPredEquivPreordHom {a b c : C} (ν : (a ⟶ c) →o Bool)
    (g : b ⟶ c) :
    (LocallyPreordered.preordCoyonedaObj a).map g ≫ orderPredEquivPreordHom a c ν =
      orderPredEquivPreordHom a b (exactOrderNorCompRight ν g) := by
  rw [LocallyPreordered.preordCoyonedaObj_map]
  ext f
  rfl

end ExactOrderComposition

/-- An *expansive nategory* on a locally preordered category `C` is a nategory in which every
norphism `n : Nom a b` induces a monotone Boolean predicate `incompat n : (a ⟶ b) → Bool`, so that
banning a morphism `f` automatically bans every superior morphism `g ≥ f`. -/
class ExpansiveNategory (C : Type u) [Category.{v} C] [LocallyPreordered C]
    extends Nategory.{w} C where
  /-- Monotonicity (expansiveness) of the incompatibility predicate of every norphism. -/
  incompat_mono : ∀ {a b : C} (n : Nom a b), Monotone (incompat n)

section ExpansiveNategoryLemmas

variable {C : Type u} [Category.{v} C] [LocallyPreordered C] [ExpansiveNategory.{w} C]

/-- Every norphism in an `ExpansiveNategory` defines an expansive hom-set predicate. -/
theorem ExpansiveNategory.isExpansivePred_curriedIncompat {a b : C} (n : Nategory.Nom a b) :
    IsExpansivePred (curriedIncompat n) :=
  ExpansiveNategory.incompat_mono n

/-- Upward propagation of bans in an `ExpansiveNategory`: if `n` bans `f` and `f ≤ g`, then `n`
bans `g`. -/
theorem ExpansiveNategory.incompat_eq_true_of_le {a b : C} (n : Nategory.Nom a b) {f g : a ⟶ b}
    (hfg : f ≤ g) (hf : Nategory.incompat n f = true) :
    Nategory.incompat n g = true :=
  Bool.le_iff_imp.mp (ExpansiveNategory.incompat_mono n hfg) hf

/-- Downward preservation of compatibility in an `ExpansiveNategory`: if `g` is compatible with `n`
and `f ≤ g`, then `f` is compatible with `n`. -/
theorem ExpansiveNategory.incompat_eq_false_of_le {a b : C} (n : Nategory.Nom a b) {f g : a ⟶ b}
    (hfg : f ≤ g) (hg : Nategory.incompat n g = false) :
    Nategory.incompat n f = false :=
  (ExpansiveNategory.isExpansivePred_curriedIncompat n).eq_false_of_le hfg hg

/-- Bundled monotone incompatibility predicate `(a ⟶ b) →o Bool` associated with a norphism `n` in
an `ExpansiveNategory`. -/
def curriedOrderIncompat {a b : C} (n : Nategory.Nom a b) : (a ⟶ b) →o Bool :=
  ⟨Nategory.incompat n, ExpansiveNategory.incompat_mono n⟩

/-- Unfolding equation for `curriedOrderIncompat`. -/
theorem curriedOrderIncompat_def {a b : C} (n : Nategory.Nom a b) :
    curriedOrderIncompat n = ⟨Nategory.incompat n, ExpansiveNategory.incompat_mono n⟩ :=
  rfl

@[simp, grind =]
theorem curriedOrderIncompat_apply {a b : C} (n : Nategory.Nom a b) (f : a ⟶ b) :
    curriedOrderIncompat n f = Nategory.incompat n f :=
  rfl

/-- Coercion of `curriedOrderIncompat n` to a bare function equals `curriedIncompat n`. -/
@[grind =]
theorem curriedOrderIncompat_coe {a b : C} (n : Nategory.Nom a b) :
    (curriedOrderIncompat n : (a ⟶ b) → Bool) = curriedIncompat n :=
  rfl

/-- Left equivariance in `(b ⟶ c) →o Bool`: the bundled monotone predicate of
`Nategory.norCompLeft f n` is bounded above by
`exactOrderNorCompLeft f (curriedOrderIncompat n)`. -/
theorem curriedOrderIncompat_norCompLeft_le {a b c : C} (f : a ⟶ b) (n : Nategory.Nom a c) :
    curriedOrderIncompat (Nategory.norCompLeft f n) ≤
      exactOrderNorCompLeft f (curriedOrderIncompat n) :=
  curriedIncompat_norCompLeft_le f n

/-- Right equivariance in `(a ⟶ b) →o Bool`: the bundled monotone predicate of
`Nategory.norCompRight n g` is bounded above by
`exactOrderNorCompRight (curriedOrderIncompat n) g`. -/
theorem curriedOrderIncompat_norCompRight_le {a b c : C} (n : Nategory.Nom a c) (g : b ⟶ c) :
    curriedOrderIncompat (Nategory.norCompRight n g) ≤
      exactOrderNorCompRight (curriedOrderIncompat n) g :=
  curriedIncompat_norCompRight_le n g

/-- Left equivariance expressed as an identifying-morphism factorization in
`WithInitial ((b ⟶ c) →o Bool)`: `WithInitial.identHom` of the exact left composition factors
through `WithInitial.identHom` of the inexact left composition. -/
theorem curriedOrderIncompat_norCompLeft_identHom_comp {a b c : C} (f : a ⟶ b)
    (n : Nategory.Nom a c) :
    WithInitial.identHom (curriedOrderIncompat (Nategory.norCompLeft f n)) ≫
        WithInitial.incl.map (homOfLE (curriedOrderIncompat_norCompLeft_le f n)) =
      WithInitial.identHom (exactOrderNorCompLeft f (curriedOrderIncompat n)) :=
  WithInitial.identHom_comp_homOfLE (curriedOrderIncompat_norCompLeft_le f n)

/-- Right equivariance expressed as an identifying-morphism factorization in
`WithInitial ((a ⟶ b) →o Bool)`: `WithInitial.identHom` of the exact right composition factors
through `WithInitial.identHom` of the inexact right composition. -/
theorem curriedOrderIncompat_norCompRight_identHom_comp {a b c : C} (n : Nategory.Nom a c)
    (g : b ⟶ c) :
    WithInitial.identHom (curriedOrderIncompat (Nategory.norCompRight n g)) ≫
        WithInitial.incl.map (homOfLE (curriedOrderIncompat_norCompRight_le n g)) =
      WithInitial.identHom (exactOrderNorCompRight (curriedOrderIncompat n) g) :=
  WithInitial.identHom_comp_homOfLE (curriedOrderIncompat_norCompRight_le n g)

/-- Combined left-equivariance and expansiveness search-space pruning: if `norCompLeft f₁ n` bans
`g₁`, and `f₁ ≤ f₂` and `g₁ ≤ g₂`, then `n` bans `f₂ ≫ g₂`. -/
theorem incompat_comp_of_norCompLeft_of_le {a b c : C} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (n : Nategory.Nom a c) (hban : Nategory.incompat (Nategory.norCompLeft f₁ n) g₁ = true)
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    Nategory.incompat n (f₂ ≫ g₂) = true :=
  ExpansiveNategory.incompat_eq_true_of_le n (LocallyPreordered.comp_mono hf hg)
    (Nategory.equiv_left f₁ n g₁ hban)

/-- Combined right-equivariance and expansiveness search-space pruning: if `norCompRight n g₁` bans
`f₁`, and `f₁ ≤ f₂` and `g₁ ≤ g₂`, then `n` bans `f₂ ≫ g₂`. -/
theorem incompat_comp_of_norCompRight_of_le {a b c : C} {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (n : Nategory.Nom a c) (hban : Nategory.incompat (Nategory.norCompRight n g₁) f₁ = true)
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    Nategory.incompat n (f₂ ≫ g₂) = true :=
  ExpansiveNategory.incompat_eq_true_of_le n (LocallyPreordered.comp_mono hf hg)
    (Nategory.equiv_right n g₁ f₁ hban)

end ExpansiveNategoryLemmas

/-! ### 4. Canonical Exact Expansive Nategory and Concrete `Preord` Benchmark -/

section ExactOrderPredCat

/-- Type wrapper equipping any locally preordered category `C` with the canonical exact
`ExpansiveNategory` structure whose norphisms `a → b` are bundled monotone predicates
`(a ⟶ b) →o Bool` composed via `exactOrderNorCompLeft` and `exactOrderNorCompRight`. -/
def ExactOrderPredCat (C : Type u) : Type u :=
  C

/-- Views an object of `C` as an object of `ExactOrderPredCat C`. -/
def ExactOrderPredCat.of {C : Type u} (x : C) : ExactOrderPredCat C :=
  x

/-- Views an object of `ExactOrderPredCat C` as an object of `C`. -/
def ExactOrderPredCat.as {C : Type u} (x : ExactOrderPredCat C) : C :=
  x

/-- `ExactOrderPredCat C` inherits the category structure of `C`. -/
instance instCategoryExactOrderPredCat {C : Type u} [Category.{v} C] :
    Category.{v} (ExactOrderPredCat C) :=
  inferInstanceAs (Category.{v} C)

/-- Lifts a morphism `f : x ⟶ y` in `C` to `ExactOrderPredCat.of x ⟶ ExactOrderPredCat.of y`. -/
def ExactOrderPredCat.ofHom {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y) :
    ExactOrderPredCat.of x ⟶ ExactOrderPredCat.of y :=
  f

/-- Extracts the underlying morphism `x ⟶ y` in `C` from a morphism in `ExactOrderPredCat C`. -/
def ExactOrderPredCat.asHom {C : Type u} [Category.{v} C] {x y : C}
    (f : ExactOrderPredCat.of x ⟶ ExactOrderPredCat.of y) : x ⟶ y :=
  f

@[simp, grind =]
theorem ExactOrderPredCat.asHom_ofHom {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y) :
    ExactOrderPredCat.asHom (ExactOrderPredCat.ofHom f) = f :=
  rfl

@[simp, grind =]
theorem ExactOrderPredCat.asHom_id {C : Type u} [Category.{v} C] (x : C) :
    ExactOrderPredCat.asHom (𝟙 (ExactOrderPredCat.of x)) = 𝟙 x :=
  rfl

@[simp, grind =]
theorem ExactOrderPredCat.asHom_comp {C : Type u} [Category.{v} C] {x y z : C}
    (f : ExactOrderPredCat.of x ⟶ ExactOrderPredCat.of y)
    (g : ExactOrderPredCat.of y ⟶ ExactOrderPredCat.of z) :
    ExactOrderPredCat.asHom (f ≫ g) = ExactOrderPredCat.asHom f ≫ ExactOrderPredCat.asHom g :=
  rfl

/-- `ExactOrderPredCat C` inherits the locally preordered structure of `C`. -/
instance instLocallyPreorderedExactOrderPredCat {C : Type u} [Category.{v} C]
    [LocallyPreordered C] : LocallyPreordered (ExactOrderPredCat C) :=
  inferInstanceAs (LocallyPreordered C)

@[simp, grind =]
theorem ExactOrderPredCat.ofHom_le_ofHom_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {x y : C} (f g : x ⟶ y) :
    ExactOrderPredCat.ofHom f ≤ ExactOrderPredCat.ofHom g ↔ f ≤ g :=
  Iff.rfl

@[simp, grind =]
theorem ExactOrderPredCat.asHom_le_asHom_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {x y : C} (f g : ExactOrderPredCat.of x ⟶ ExactOrderPredCat.of y) :
    ExactOrderPredCat.asHom f ≤ ExactOrderPredCat.asHom g ↔ f ≤ g :=
  Iff.rfl

/-- Canonical `ExpansiveNategory` structure on `ExactOrderPredCat C` with
`Nom a b = ((a ⟶ b) →o Bool)`, `norCompLeft = exactOrderNorCompLeft`, and
`norCompRight = exactOrderNorCompRight`. -/
instance instExpansiveNategoryExactOrderPredCat {C : Type u} [Category.{v} C]
    [LocallyPreordered C] : ExpansiveNategory.{v} (ExactOrderPredCat C) where
  Nom a b := (a ⟶ b) →o Bool
  incompat ν f := ν f
  norCompLeft f ν := exactOrderNorCompLeft f ν
  norCompRight ν g := exactOrderNorCompRight ν g
  equiv_left _ _ _ h := h
  equiv_right _ _ _ h := h
  incompat_mono ν := ν.monotone

@[simp, grind =]
theorem exactOrderPredCat_incompat_apply {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {a b : ExactOrderPredCat C} (ν : (a ⟶ b) →o Bool) (f : a ⟶ b) :
    Nategory.incompat (C := ExactOrderPredCat C) ν f = ν f :=
  rfl

@[simp, grind =]
theorem exactOrderPredCat_curriedOrderIncompat {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {a b : ExactOrderPredCat C} (ν : Nategory.Nom (C := ExactOrderPredCat C) a b) :
    curriedOrderIncompat (C := ExactOrderPredCat C) ν = ν :=
  rfl

@[simp, grind =]
theorem exactOrderPredCat_norCompLeft {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {a b c : ExactOrderPredCat C} (f : a ⟶ b) (ν : Nategory.Nom (C := ExactOrderPredCat C) a c) :
    Nategory.norCompLeft (C := ExactOrderPredCat C) f ν = exactOrderNorCompLeft f ν :=
  rfl

@[simp, grind =]
theorem exactOrderPredCat_norCompRight {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {a b c : ExactOrderPredCat C} (ν : Nategory.Nom (C := ExactOrderPredCat C) a c) (g : b ⟶ c) :
    Nategory.norCompRight (C := ExactOrderPredCat C) ν g = exactOrderNorCompRight ν g :=
  rfl

/-- In `ExactOrderPredCat C`, left equivariance is a reversible logical equivalence. -/
theorem exactOrderPredCat_incompat_norCompLeft_iff {C : Type u} [Category.{v} C]
    [LocallyPreordered C] {a b c : ExactOrderPredCat C} (f : a ⟶ b)
    (ν : Nategory.Nom (C := ExactOrderPredCat C) a c) (g : b ⟶ c) :
    Nategory.incompat (C := ExactOrderPredCat C) (Nategory.norCompLeft f ν) g = true ↔
      Nategory.incompat (C := ExactOrderPredCat C) ν (f ≫ g) = true :=
  Iff.rfl

/-- In `ExactOrderPredCat C`, right equivariance is a reversible logical equivalence. -/
theorem exactOrderPredCat_incompat_norCompRight_iff {C : Type u} [Category.{v} C]
    [LocallyPreordered C] {a b c : ExactOrderPredCat C}
    (ν : Nategory.Nom (C := ExactOrderPredCat C) a c) (g : b ⟶ c) (f : a ⟶ b) :
    Nategory.incompat (C := ExactOrderPredCat C) (Nategory.norCompRight ν g) f = true ↔
      Nategory.incompat (C := ExactOrderPredCat C) ν (f ≫ g) = true :=
  Iff.rfl

/-- Concrete monotone norphism on `ExactOrderPredCat.of (Preord.of ℕ)` banning monotone
endomorphisms `φ` that satisfy `1 ≤ (asHom φ) 1`. -/
def natEvalOnePosNor :
    (ExactOrderPredCat.of (Preord.of ℕ) ⟶ ExactOrderPredCat.of (Preord.of ℕ)) →o Bool where
  toFun φ := decide (1 ≤ ExactOrderPredCat.asHom φ 1)
  monotone' φ₁ φ₂ h :=
    Bool.le_iff_imp.mpr fun h₁ ↦
      decide_eq_true
        (le_trans (of_decide_eq_true h₁) ((ExactOrderPredCat.asHom_le_asHom_iff φ₁ φ₂).mpr h 1))

/-- Definitional formula for `natEvalOnePosNor`. -/
theorem natEvalOnePosNor_def :
    natEvalOnePosNor =
      ⟨fun φ ↦ decide (1 ≤ ExactOrderPredCat.asHom φ 1),
        fun φ₁ φ₂ h ↦
          Bool.le_iff_imp.mpr fun h₁ ↦
            decide_eq_true
              (le_trans (of_decide_eq_true h₁)
                ((ExactOrderPredCat.asHom_le_asHom_iff φ₁ φ₂).mpr h 1))⟩ :=
  rfl

@[simp, grind =]
theorem natEvalOnePosNor_apply
    (φ : ExactOrderPredCat.of (Preord.of ℕ) ⟶ ExactOrderPredCat.of (Preord.of ℕ)) :
    natEvalOnePosNor φ = decide (1 ≤ ExactOrderPredCat.asHom φ 1) :=
  rfl

/-- Non-degenerate expansive pruning benchmark on `ExactOrderPredCat Preord.{0}`:
`natEvalOnePosNor` leaves the constant-zero morphism unbanned (`= false`), bans the identity on
`ExactOrderPredCat.of (Preord.of ℕ)`, and by expansiveness plus equivariance automatically bans
both the successor endomorphism `n ↦ n + 1` and its composite with `n ↦ 2 * n`. -/
theorem natEvalOnePosNor_pruning_benchmark :
    let succHom : Preord.of ℕ ⟶ Preord.of ℕ :=
      Preord.ofHom ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_le_add_right h 1⟩
    let doubleHom : Preord.of ℕ ⟶ Preord.of ℕ :=
      Preord.ofHom ⟨fun n ↦ 2 * n, fun _ _ h ↦ Nat.mul_le_mul_left 2 h⟩
    Nategory.incompat (C := ExactOrderPredCat Preord.{0}) natEvalOnePosNor
        (ExactOrderPredCat.ofHom (Preord.ofHom (OrderHom.const ℕ (0 : ℕ)))) = false ∧
      Nategory.incompat (C := ExactOrderPredCat Preord.{0}) natEvalOnePosNor
        (𝟙 (ExactOrderPredCat.of (Preord.of ℕ))) = true ∧
      Nategory.incompat (C := ExactOrderPredCat Preord.{0}) natEvalOnePosNor
        (ExactOrderPredCat.ofHom succHom) = true ∧
      Nategory.incompat (C := ExactOrderPredCat Preord.{0}) natEvalOnePosNor
        (ExactOrderPredCat.ofHom succHom ≫ ExactOrderPredCat.ofHom doubleHom) = true := by
  intro succHom doubleHom
  have hIdBan :
      Nategory.incompat (C := ExactOrderPredCat Preord.{0})
        (Nategory.norCompLeft (𝟙 (ExactOrderPredCat.of (Preord.of ℕ))) natEvalOnePosNor)
        (𝟙 (ExactOrderPredCat.of (Preord.of ℕ))) = true := by
    simp
  have hSucc :
      (𝟙 (ExactOrderPredCat.of (Preord.of ℕ))) ≤ ExactOrderPredCat.ofHom succHom :=
    fun n ↦ Nat.le_succ n
  have hDouble :
      (𝟙 (ExactOrderPredCat.of (Preord.of ℕ))) ≤ ExactOrderPredCat.ofHom doubleHom :=
    fun n ↦ Nat.le_mul_of_pos_left n (by decide)
  refine ⟨by simp, by simp, ?_, ?_⟩
  · exact ExpansiveNategory.incompat_eq_true_of_le natEvalOnePosNor hSucc (by simp)
  · exact incompat_comp_of_norCompLeft_of_le natEvalOnePosNor hIdBan hSucc hDouble

end ExactOrderPredCat

end Papers.arxiv_2404_03224
