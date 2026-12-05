module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiang Cao, Xiwei Wu, Yalun Liang, "A Coq
   Library of Sets for Teaching Denotational Semantics", arXiv:2404.05459,
   https://arxiv.org/abs/2404.05459, DOI: https://doi.org/10.4204/EPTCS.400.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Unified Set Operators over Curried Predicate Types

This module formalizes the unified set-operator typeclass hierarchy (`Sets.SETS` and its primary
algebraic laws) from Sections 2.1, 2.2, 2.3, and 4.1 of Cao, Wu, and Liang, *"A Coq Library of
Sets for Teaching Denotational Semantics"* (`arXiv:2404.05459`, `main.tex`).

## Main definitions

- `Papers.arxiv_2404_05459.Sets`: unified set-operator class providing equivalence (`equiv`),
  inclusion (`included`), empty set (`empty`), full set (`full`), binary union (`union`), binary
  intersection (`intersect`), general union (`generalUnion`), general intersection
  (`generalIntersect`), and constant-proposition injection (`propInj`).
- `Papers.arxiv_2404_05459.SetsIndexed`: universe-polymorphic indexed union (`indexedUnion`) and
  indexed intersection (`indexedIntersect`) for arbitrary index types `I : Type v` and carrier
  types `T : Type u`.
- `Papers.arxiv_2404_05459.IsSetsLawful` and `Papers.arxiv_2404_05459.IsSetsIndexedLawful`:
  primary algebraic and order-theoretic laws from which all derived set identities and congruence
  morphisms follow, instantiated canonically on `Prop` and lifted pointwise to `A → B`.

## Main results

- Equivalence, preorder, and antisymmetry (`sets_equiv_refl`, `sets_equiv_symm`, `sets_equiv_trans`,
  `sets_included_antisymm`).
- Commutativity, associativity, idempotence, identity, absorption, and distributivity laws for
  `Sets.union`, `Sets.intersect`, `SetsIndexed.indexedUnion`, and `SetsIndexed.indexedIntersect`
  (including the countable-union distributivity law from §2.1, `main.tex:211-212`).
- Congruence and monotonicity morphism laws for all set operators (§2.3, `main.tex:348-350`).
- Equivalence of `SetsIndexed.indexedUnion` / `SetsIndexed.indexedIntersect` with
  `Sets.generalUnion` / `Sets.generalIntersect` on ranges.
-/

public section

namespace Papers.arxiv_2404_05459

universe u v w

/-- Unified set operators on a curried predicate type `T` (`Sets.SETS` in §2.1 and §4.1,
`main.tex:193-202, 559-567`). -/
class Sets (T : Type u) where
  /-- Extensional set equivalence (`==`). -/
  equiv : T → T → Prop
  /-- Set inclusion (`⊆`). -/
  included : T → T → Prop
  /-- Empty set (`∅`). -/
  empty : T
  /-- Full (universal) set. -/
  full : T
  /-- Binary union (`∪`). -/
  union : T → T → T
  /-- Binary intersection (`∩`). -/
  intersect : T → T → T
  /-- General union over a family predicate `P : T → Prop`. -/
  generalUnion : (T → Prop) → T
  /-- General intersection over a family predicate `P : T → Prop`. -/
  generalIntersect : (T → Prop) → T
  /-- Pointwise lift of a proposition into `T` (used by trace-labeled relation composition). -/
  propInj : Prop → T

/-- Universe-polymorphic indexed union (`⋃`) and indexed intersection (`⋂`) over an index type
`I : Type v` (`Sets.indexed_union` and `Sets.indexed_intersect` in §2.1, `main.tex:199-200`). -/
class SetsIndexed (I : Type v) (T : Type u) where
  /-- Indexed union `⋃_{i : I} f i`. -/
  indexedUnion : (I → T) → T
  /-- Indexed intersection `⋂_{i : I} f i`. -/
  indexedIntersect : (I → T) → T

/-- Base `Sets` instance on `Prop` (`Prop_SETS` in §4.1, `main.tex:572`). -/
instance instSetsProp : Sets Prop where
  equiv p q := p ↔ q
  included p q := p → q
  empty := False
  full := True
  union p q := p ∨ q
  intersect p q := p ∧ q
  generalUnion P := ∃ p : Prop, P p ∧ p
  generalIntersect P := ∀ p : Prop, P p → p
  propInj p := p

/-- Pointwise lifting `Sets` instance on function types `A → B` (`lift_SETS` in §4.1,
`main.tex:573`). -/
instance instSetsPi {A : Type w} {B : Type u} [Sets B] : Sets (A → B) where
  equiv X Y := ∀ a : A, Sets.equiv (X a) (Y a)
  included X Y := ∀ a : A, Sets.included (X a) (Y a)
  empty := fun _ ↦ Sets.empty
  full := fun _ ↦ Sets.full
  union X Y := fun a ↦ Sets.union (X a) (Y a)
  intersect X Y := fun a ↦ Sets.intersect (X a) (Y a)
  generalUnion P := fun a ↦ Sets.generalUnion (fun b ↦ ∃ X : A → B, P X ∧ X a = b)
  generalIntersect P := fun a ↦ Sets.generalIntersect (fun b ↦ ∃ X : A → B, P X ∧ X a = b)
  propInj p := fun _ ↦ Sets.propInj p

/-- Base `SetsIndexed` instance on `Prop`. -/
instance instSetsIndexedProp {I : Type v} : SetsIndexed I Prop where
  indexedUnion f := ∃ i : I, f i
  indexedIntersect f := ∀ i : I, f i

/-- Pointwise lifting `SetsIndexed` instance on function types `A → B`. -/
instance instSetsIndexedPi {I : Type v} {A : Type w} {B : Type u} [SetsIndexed I B] :
    SetsIndexed I (A → B) where
  indexedUnion f := fun a ↦ SetsIndexed.indexedUnion (fun i ↦ f i a)
  indexedIntersect f := fun a ↦ SetsIndexed.indexedIntersect (fun i ↦ f i a)

/-- Primary algebraic and order-theoretic properties of `Sets T`, from which derived set lemmas
follow uniformly across all curried predicate types (§4.1, `main.tex:575`). -/
class IsSetsLawful (T : Type u) [Sets T] : Prop where
  /-- Set equivalence coincides with mutual inclusion. -/
  equiv_iff_included : ∀ x y : T, Sets.equiv x y ↔ Sets.included x y ∧ Sets.included y x
  /-- Reflexivity of inclusion. -/
  included_refl : ∀ x : T, Sets.included x x
  /-- Transitivity of inclusion. -/
  included_trans : ∀ {x y z : T}, Sets.included x y → Sets.included y z → Sets.included x z
  /-- `empty` is the least element. -/
  empty_included : ∀ x : T, Sets.included Sets.empty x
  /-- `full` is the greatest element. -/
  included_full : ∀ x : T, Sets.included x Sets.full
  /-- Left injection into binary union. -/
  included_union_left : ∀ x y : T, Sets.included x (Sets.union x y)
  /-- Right injection into binary union. -/
  included_union_right : ∀ x y : T, Sets.included y (Sets.union x y)
  /-- Least upper bound property of binary union. -/
  union_included :
    ∀ {x y z : T}, Sets.included x z → Sets.included y z → Sets.included (Sets.union x y) z
  /-- Left projection from binary intersection. -/
  intersect_included_left : ∀ x y : T, Sets.included (Sets.intersect x y) x
  /-- Right projection from binary intersection. -/
  intersect_included_right : ∀ x y : T, Sets.included (Sets.intersect x y) y
  /-- Greatest lower bound property of binary intersection. -/
  included_intersect :
    ∀ {x y z : T}, Sets.included x y → Sets.included x z → Sets.included x (Sets.intersect y z)
  /-- Left distributivity of intersection over binary union. -/
  intersect_union_distr_l_incl :
    ∀ x y z : T,
      Sets.included (Sets.intersect x (Sets.union y z))
        (Sets.union (Sets.intersect x y) (Sets.intersect x z))
  /-- Upper bound property of general union. -/
  included_generalUnion :
    ∀ (P : T → Prop) (x : T), P x → Sets.included x (Sets.generalUnion P)
  /-- Least upper bound property of general union. -/
  generalUnion_included :
    ∀ (P : T → Prop) (y : T), (∀ x, P x → Sets.included x y) →
      Sets.included (Sets.generalUnion P) y
  /-- Lower bound property of general intersection. -/
  generalIntersect_included :
    ∀ (P : T → Prop) (x : T), P x → Sets.included (Sets.generalIntersect P) x
  /-- Greatest lower bound property of general intersection. -/
  included_generalIntersect :
    ∀ (P : T → Prop) (y : T), (∀ x, P x → Sets.included y x) →
      Sets.included y (Sets.generalIntersect P)
  /-- Elimination of `propInj` on the left of an intersection. -/
  intersect_propInj_included :
    ∀ {p : Prop} {x y : T}, (p → Sets.included x y) →
      Sets.included (Sets.intersect x (Sets.propInj p)) y
  /-- Introduction of `propInj` on the right of an inclusion. -/
  included_propInj : ∀ {p : Prop} (x : T), p → Sets.included x (Sets.propInj p)

/-- Primary properties of `SetsIndexed I T` relative to `Sets T`. -/
class IsSetsIndexedLawful (I : Type v) (T : Type u) [Sets T] [SetsIndexed I T] : Prop where
  /-- Upper bound property of indexed union. -/
  included_indexedUnion :
    ∀ (f : I → T) (i : I), Sets.included (f i) (SetsIndexed.indexedUnion f)
  /-- Least upper bound property of indexed union. -/
  indexedUnion_included :
    ∀ (f : I → T) (y : T), (∀ i, Sets.included (f i) y) →
      Sets.included (SetsIndexed.indexedUnion f) y
  /-- Lower bound property of indexed intersection. -/
  indexedIntersect_included :
    ∀ (f : I → T) (i : I), Sets.included (SetsIndexed.indexedIntersect f) (f i)
  /-- Greatest lower bound property of indexed intersection. -/
  included_indexedIntersect :
    ∀ (f : I → T) (y : T), (∀ i, Sets.included y (f i)) →
      Sets.included y (SetsIndexed.indexedIntersect f)
  /-- Frame distributivity of intersection over indexed union. -/
  intersect_indexedUnion_distr_l_incl :
    ∀ (x : T) (f : I → T),
      Sets.included (Sets.intersect x (SetsIndexed.indexedUnion f))
        (SetsIndexed.indexedUnion (fun i ↦ Sets.intersect x (f i)))

instance instIsSetsLawfulProp : IsSetsLawful Prop where
  equiv_iff_included _ _ := ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  included_refl _ hp := hp
  included_trans h₁ h₂ hp := h₂ (h₁ hp)
  empty_included _ h := False.elim h
  included_full _ _ := trivial
  included_union_left _ _ hp := Or.inl hp
  included_union_right _ _ hq := Or.inr hq
  union_included h₁ h₂ h := h.elim h₁ h₂
  intersect_included_left _ _ h := h.1
  intersect_included_right _ _ h := h.2
  included_intersect h₁ h₂ hp := ⟨h₁ hp, h₂ hp⟩
  intersect_union_distr_l_incl _ _ _ h := h.2.elim (fun hy ↦ Or.inl ⟨h.1, hy⟩)
    (fun hz ↦ Or.inr ⟨h.1, hz⟩)
  included_generalUnion _ x hx h := ⟨x, hx, h⟩
  generalUnion_included := fun _ _ h ⟨x, hx, h'⟩ ↦ h x hx h'
  generalIntersect_included _ x hx h := h x hx
  included_generalIntersect _ _ h hy x hx := h x hx hy
  intersect_propInj_included h hxp := h hxp.2 hxp.1
  included_propInj _ hp _ := hp

instance instIsSetsLawfulPi {A : Type w} {B : Type u} [Sets B] [IsSetsLawful B] :
    IsSetsLawful (A → B) where
  equiv_iff_included X Y := by
    constructor
    · intro h
      exact ⟨fun a ↦ (IsSetsLawful.equiv_iff_included (X a) (Y a)).1 (h a) |>.1,
             fun a ↦ (IsSetsLawful.equiv_iff_included (X a) (Y a)).1 (h a) |>.2⟩
    · intro ⟨h₁, h₂⟩ a
      exact (IsSetsLawful.equiv_iff_included (X a) (Y a)).2 ⟨h₁ a, h₂ a⟩
  included_refl X a := IsSetsLawful.included_refl (X a)
  included_trans h₁ h₂ a := IsSetsLawful.included_trans (h₁ a) (h₂ a)
  empty_included X a := IsSetsLawful.empty_included (X a)
  included_full X a := IsSetsLawful.included_full (X a)
  included_union_left X Y a := IsSetsLawful.included_union_left (X a) (Y a)
  included_union_right X Y a := IsSetsLawful.included_union_right (X a) (Y a)
  union_included h₁ h₂ a := IsSetsLawful.union_included (h₁ a) (h₂ a)
  intersect_included_left X Y a := IsSetsLawful.intersect_included_left (X a) (Y a)
  intersect_included_right X Y a := IsSetsLawful.intersect_included_right (X a) (Y a)
  included_intersect h₁ h₂ a := IsSetsLawful.included_intersect (h₁ a) (h₂ a)
  intersect_union_distr_l_incl X Y Z a :=
    IsSetsLawful.intersect_union_distr_l_incl (X a) (Y a) (Z a)
  included_generalUnion P X hP a :=
    IsSetsLawful.included_generalUnion (fun b ↦ ∃ X' : A → B, P X' ∧ X' a = b)
      (X a) ⟨X, hP, rfl⟩
  generalUnion_included P Y h a :=
    IsSetsLawful.generalUnion_included (fun b ↦ ∃ X' : A → B, P X' ∧ X' a = b) (Y a)
      (fun _ ⟨X', hP', hb⟩ ↦ hb ▸ h X' hP' a)
  generalIntersect_included P X hP a :=
    IsSetsLawful.generalIntersect_included (fun b ↦ ∃ X' : A → B, P X' ∧ X' a = b)
      (X a) ⟨X, hP, rfl⟩
  included_generalIntersect P Y h a :=
    IsSetsLawful.included_generalIntersect (fun b ↦ ∃ X' : A → B, P X' ∧ X' a = b) (Y a)
      (fun _ ⟨X', hP', hb⟩ ↦ hb ▸ h X' hP' a)
  intersect_propInj_included h a :=
    IsSetsLawful.intersect_propInj_included (fun hp ↦ h hp a)
  included_propInj X hp a := IsSetsLawful.included_propInj (X a) hp

instance instIsSetsIndexedLawfulProp {I : Type v} : IsSetsIndexedLawful I Prop where
  included_indexedUnion _ i hi := ⟨i, hi⟩
  indexedUnion_included := fun _ _ h ⟨i, hi⟩ ↦ h i hi
  indexedIntersect_included _ i h := h i
  included_indexedIntersect _ _ h hy i := h i hy
  intersect_indexedUnion_distr_l_incl := fun _ _ ⟨hx, i, hi⟩ ↦ ⟨i, hx, hi⟩

instance instIsSetsIndexedLawfulPi {I : Type v} {A : Type w} {B : Type u}
    [Sets B] [SetsIndexed I B] [IsSetsIndexedLawful I B] :
    IsSetsIndexedLawful I (A → B) where
  included_indexedUnion f i a :=
    IsSetsIndexedLawful.included_indexedUnion (fun j ↦ f j a) i
  indexedUnion_included f Y h a :=
    IsSetsIndexedLawful.indexedUnion_included (fun j ↦ f j a) (Y a) (fun i ↦ h i a)
  indexedIntersect_included f i a :=
    IsSetsIndexedLawful.indexedIntersect_included (fun j ↦ f j a) i
  included_indexedIntersect f Y h a :=
    IsSetsIndexedLawful.included_indexedIntersect (fun j ↦ f j a) (Y a) (fun i ↦ h i a)
  intersect_indexedUnion_distr_l_incl X f a :=
    IsSetsIndexedLawful.intersect_indexedUnion_distr_l_incl (X a) (fun i ↦ f i a)

section PointwiseAPI

/-- Equivalence on `Prop` is logical bi-implication. -/
theorem sets_equiv_prop_iff (p q : Prop) : Sets.equiv p q ↔ (p ↔ q) :=
  Iff.rfl

/-- Inclusion on `Prop` is logical implication. -/
theorem sets_included_prop_iff (p q : Prop) : Sets.included p q ↔ (p → q) :=
  Iff.rfl

/-- Equivalence on `A → B` is pointwise equivalence. -/
theorem sets_equiv_pi_iff {A : Type w} {B : Type u} [Sets B] (X Y : A → B) :
    Sets.equiv X Y ↔ ∀ a : A, Sets.equiv (X a) (Y a) :=
  Iff.rfl

/-- Inclusion on `A → B` is pointwise inclusion. -/
theorem sets_included_pi_iff {A : Type w} {B : Type u} [Sets B] (X Y : A → B) :
    Sets.included X Y ↔ ∀ a : A, Sets.included (X a) (Y a) :=
  Iff.rfl

/-- Pointwise evaluation of `Sets.empty` on `A → B`. -/
@[simp]
theorem sets_empty_pi_apply {A : Type w} {B : Type u} [Sets B] (a : A) :
    (Sets.empty : A → B) a = Sets.empty :=
  rfl

/-- Pointwise evaluation of `Sets.full` on `A → B`. -/
@[simp]
theorem sets_full_pi_apply {A : Type w} {B : Type u} [Sets B] (a : A) :
    (Sets.full : A → B) a = Sets.full :=
  rfl

/-- Pointwise evaluation of `Sets.union` on `A → B`. -/
@[simp]
theorem sets_union_pi_apply {A : Type w} {B : Type u} [Sets B] (X Y : A → B) (a : A) :
    Sets.union X Y a = Sets.union (X a) (Y a) :=
  rfl

/-- Pointwise evaluation of `Sets.intersect` on `A → B`. -/
@[simp]
theorem sets_intersect_pi_apply {A : Type w} {B : Type u} [Sets B] (X Y : A → B) (a : A) :
    Sets.intersect X Y a = Sets.intersect (X a) (Y a) :=
  rfl

/-- Pointwise evaluation of `Sets.propInj` on `A → B`. -/
@[simp]
theorem sets_propInj_pi_apply {A : Type w} {B : Type u} [Sets B] (p : Prop) (a : A) :
    (Sets.propInj p : A → B) a = Sets.propInj p :=
  rfl

/-- Pointwise evaluation of `SetsIndexed.indexedUnion` on `A → B`. -/
@[simp]
theorem sets_indexedUnion_pi_apply {I : Type v} {A : Type w} {B : Type u} [SetsIndexed I B]
    (f : I → A → B) (a : A) :
    SetsIndexed.indexedUnion f a = SetsIndexed.indexedUnion (fun i ↦ f i a) :=
  rfl

/-- Pointwise evaluation of `SetsIndexed.indexedIntersect` on `A → B`. -/
@[simp]
theorem sets_indexedIntersect_pi_apply {I : Type v} {A : Type w} {B : Type u} [SetsIndexed I B]
    (f : I → A → B) (a : A) :
    SetsIndexed.indexedIntersect f a = SetsIndexed.indexedIntersect (fun i ↦ f i a) :=
  rfl

/-- `Sets.empty` on `Prop` is `False`. -/
@[simp]
theorem sets_empty_prop : (Sets.empty : Prop) = False :=
  rfl

/-- `Sets.full` on `Prop` is `True`. -/
@[simp]
theorem sets_full_prop : (Sets.full : Prop) = True :=
  rfl

/-- `Sets.union` on `Prop` is disjunction. -/
theorem sets_union_prop_iff (p q : Prop) : Sets.union p q ↔ p ∨ q :=
  Iff.rfl

/-- `Sets.intersect` on `Prop` is conjunction. -/
theorem sets_intersect_prop_iff (p q : Prop) : Sets.intersect p q ↔ p ∧ q :=
  Iff.rfl

/-- `Sets.propInj` on `Prop` is the identity. -/
@[simp]
theorem sets_propInj_prop (p : Prop) : (Sets.propInj p : Prop) = p :=
  rfl

/-- `SetsIndexed.indexedUnion` on `Prop` is existential quantification. -/
theorem sets_indexedUnion_prop_iff {I : Type v} (f : I → Prop) :
    SetsIndexed.indexedUnion f ↔ ∃ i : I, f i :=
  Iff.rfl

/-- `SetsIndexed.indexedIntersect` on `Prop` is universal quantification. -/
theorem sets_indexedIntersect_prop_iff {I : Type v} (f : I → Prop) :
    SetsIndexed.indexedIntersect f ↔ ∀ i : I, f i :=
  Iff.rfl

/-- `Sets.generalUnion` on `Prop` is existential quantification over `P`. -/
theorem sets_generalUnion_prop_iff (P : Prop → Prop) :
    Sets.generalUnion P ↔ ∃ p : Prop, P p ∧ p :=
  Iff.rfl

/-- `Sets.generalIntersect` on `Prop` is universal quantification over `P`. -/
theorem sets_generalIntersect_prop_iff (P : Prop → Prop) :
    Sets.generalIntersect P ↔ ∀ p : Prop, P p → p :=
  Iff.rfl

end PointwiseAPI

section DerivedLaws

variable {T : Type u} [Sets T] [IsSetsLawful T]

/-- Inclusion implies equivalence when symmetric (antisymmetry of `⊆`, §3 `main.tex:505-518`). -/
theorem sets_included_antisymm {x y : T} (h₁ : Sets.included x y) (h₂ : Sets.included y x) :
    Sets.equiv x y :=
  (IsSetsLawful.equiv_iff_included x y).2 ⟨h₁, h₂⟩

/-- Left inclusion extracted from set equivalence. -/
theorem sets_equiv_included_l {x y : T} (h : Sets.equiv x y) : Sets.included x y :=
  ((IsSetsLawful.equiv_iff_included x y).1 h).1

/-- Right inclusion extracted from set equivalence. -/
theorem sets_equiv_included_r {x y : T} (h : Sets.equiv x y) : Sets.included y x :=
  ((IsSetsLawful.equiv_iff_included x y).1 h).2

/-- Reflexivity of `Sets.equiv`. -/
theorem sets_equiv_refl (x : T) : Sets.equiv x x :=
  sets_included_antisymm (IsSetsLawful.included_refl x) (IsSetsLawful.included_refl x)

/-- Symmetry of `Sets.equiv`. -/
theorem sets_equiv_symm {x y : T} (h : Sets.equiv x y) : Sets.equiv y x :=
  sets_included_antisymm (sets_equiv_included_r h) (sets_equiv_included_l h)

/-- Transitivity of `Sets.equiv`. -/
theorem sets_equiv_trans {x y z : T} (h₁ : Sets.equiv x y) (h₂ : Sets.equiv y z) :
    Sets.equiv x z :=
  sets_included_antisymm
    (IsSetsLawful.included_trans (sets_equiv_included_l h₁) (sets_equiv_included_l h₂))
    (IsSetsLawful.included_trans (sets_equiv_included_r h₂) (sets_equiv_included_r h₁))

/-- `Sets.equiv` is an equivalence relation on `T`. -/
theorem sets_equivalence : Equivalence (Sets.equiv (T := T)) :=
  ⟨sets_equiv_refl, sets_equiv_symm, sets_equiv_trans⟩

/-- `Sets.included` respects `Sets.equiv` in both arguments (§2.3, `main.tex:348-350`). -/
theorem sets_included_congr {x₁ x₂ y₁ y₂ : T}
    (hx : Sets.equiv x₁ x₂) (hy : Sets.equiv y₁ y₂) :
    Sets.included x₁ y₁ ↔ Sets.included x₂ y₂ :=
  ⟨fun h ↦ IsSetsLawful.included_trans (sets_equiv_included_r hx)
      (IsSetsLawful.included_trans h (sets_equiv_included_l hy)),
   fun h ↦ IsSetsLawful.included_trans (sets_equiv_included_l hx)
      (IsSetsLawful.included_trans h (sets_equiv_included_r hy))⟩

/-- Monotonicity of `Sets.union` w.r.t. `Sets.included` (§2.3, `main.tex:348`). -/
theorem sets_union_mono {x₁ x₂ y₁ y₂ : T}
    (hx : Sets.included x₁ x₂) (hy : Sets.included y₁ y₂) :
    Sets.included (Sets.union x₁ y₁) (Sets.union x₂ y₂) :=
  IsSetsLawful.union_included
    (IsSetsLawful.included_trans hx (IsSetsLawful.included_union_left x₂ y₂))
    (IsSetsLawful.included_trans hy (IsSetsLawful.included_union_right x₂ y₂))

/-- Congruence of `Sets.union` w.r.t. `Sets.equiv` (§2.3, `main.tex:348`). -/
theorem sets_union_congr {x₁ x₂ y₁ y₂ : T}
    (hx : Sets.equiv x₁ x₂) (hy : Sets.equiv y₁ y₂) :
    Sets.equiv (Sets.union x₁ y₁) (Sets.union x₂ y₂) :=
  sets_included_antisymm
    (sets_union_mono (sets_equiv_included_l hx) (sets_equiv_included_l hy))
    (sets_union_mono (sets_equiv_included_r hx) (sets_equiv_included_r hy))

/-- Monotonicity of `Sets.intersect` w.r.t. `Sets.included` (§2.3, `main.tex:348`). -/
theorem sets_intersect_mono {x₁ x₂ y₁ y₂ : T}
    (hx : Sets.included x₁ x₂) (hy : Sets.included y₁ y₂) :
    Sets.included (Sets.intersect x₁ y₁) (Sets.intersect x₂ y₂) :=
  IsSetsLawful.included_intersect
    (IsSetsLawful.included_trans (IsSetsLawful.intersect_included_left x₁ y₁) hx)
    (IsSetsLawful.included_trans (IsSetsLawful.intersect_included_right x₁ y₁) hy)

/-- Congruence of `Sets.intersect` w.r.t. `Sets.equiv` (§2.3, `main.tex:348`). -/
theorem sets_intersect_congr {x₁ x₂ y₁ y₂ : T}
    (hx : Sets.equiv x₁ x₂) (hy : Sets.equiv y₁ y₂) :
    Sets.equiv (Sets.intersect x₁ y₁) (Sets.intersect x₂ y₂) :=
  sets_included_antisymm
    (sets_intersect_mono (sets_equiv_included_l hx) (sets_equiv_included_l hy))
    (sets_intersect_mono (sets_equiv_included_r hx) (sets_equiv_included_r hy))

/-- Commutativity of `Sets.union` (`Sets_union_comm` in §2.2, `main.tex:285-286`). -/
theorem sets_union_comm (x y : T) :
    Sets.equiv (Sets.union x y) (Sets.union y x) :=
  sets_included_antisymm
    (IsSetsLawful.union_included
      (IsSetsLawful.included_union_right y x)
      (IsSetsLawful.included_union_left y x))
    (IsSetsLawful.union_included
      (IsSetsLawful.included_union_right x y)
      (IsSetsLawful.included_union_left x y))

/-- Associativity of `Sets.union` (`Sets_union_assoc` in §2.2, `main.tex:287-288`). -/
theorem sets_union_assoc (x y z : T) :
    Sets.equiv (Sets.union (Sets.union x y) z) (Sets.union x (Sets.union y z)) := by
  apply sets_included_antisymm
  · refine IsSetsLawful.union_included ?_ ?_
    · exact IsSetsLawful.union_included
        (IsSetsLawful.included_union_left x (Sets.union y z))
        (IsSetsLawful.included_trans (IsSetsLawful.included_union_left y z)
          (IsSetsLawful.included_union_right x (Sets.union y z)))
    · exact IsSetsLawful.included_trans (IsSetsLawful.included_union_right y z)
        (IsSetsLawful.included_union_right x (Sets.union y z))
  · refine IsSetsLawful.union_included ?_ ?_
    · exact IsSetsLawful.included_trans (IsSetsLawful.included_union_left x y)
        (IsSetsLawful.included_union_left (Sets.union x y) z)
    · exact IsSetsLawful.union_included
        (IsSetsLawful.included_trans (IsSetsLawful.included_union_right x y)
          (IsSetsLawful.included_union_left (Sets.union x y) z))
        (IsSetsLawful.included_union_right (Sets.union x y) z)

/-- Commutativity of `Sets.intersect` (`Sets_intersect_comm` in §2.2, `main.tex:289-290`). -/
theorem sets_intersect_comm (x y : T) :
    Sets.equiv (Sets.intersect x y) (Sets.intersect y x) :=
  sets_included_antisymm
    (IsSetsLawful.included_intersect
      (IsSetsLawful.intersect_included_right x y)
      (IsSetsLawful.intersect_included_left x y))
    (IsSetsLawful.included_intersect
      (IsSetsLawful.intersect_included_right y x)
      (IsSetsLawful.intersect_included_left y x))

/-- Associativity of `Sets.intersect` (`Sets_intersect_assoc` in §2.2, `main.tex:291-292`). -/
theorem sets_intersect_assoc (x y z : T) :
    Sets.equiv (Sets.intersect (Sets.intersect x y) z)
      (Sets.intersect x (Sets.intersect y z)) := by
  apply sets_included_antisymm
  · refine IsSetsLawful.included_intersect ?_ ?_
    · exact IsSetsLawful.included_trans
        (IsSetsLawful.intersect_included_left (Sets.intersect x y) z)
        (IsSetsLawful.intersect_included_left x y)
    · exact IsSetsLawful.included_intersect
        (IsSetsLawful.included_trans
          (IsSetsLawful.intersect_included_left (Sets.intersect x y) z)
          (IsSetsLawful.intersect_included_right x y))
        (IsSetsLawful.intersect_included_right (Sets.intersect x y) z)
  · refine IsSetsLawful.included_intersect ?_ ?_
    · exact IsSetsLawful.included_intersect
        (IsSetsLawful.intersect_included_left x (Sets.intersect y z))
        (IsSetsLawful.included_trans
          (IsSetsLawful.intersect_included_right x (Sets.intersect y z))
          (IsSetsLawful.intersect_included_left y z))
    · exact IsSetsLawful.included_trans
        (IsSetsLawful.intersect_included_right x (Sets.intersect y z))
        (IsSetsLawful.intersect_included_right y z)

/-- Idempotence of `Sets.union`. -/
theorem sets_union_idem (x : T) : Sets.equiv (Sets.union x x) x :=
  sets_included_antisymm
    (IsSetsLawful.union_included (IsSetsLawful.included_refl x) (IsSetsLawful.included_refl x))
    (IsSetsLawful.included_union_left x x)

/-- Idempotence of `Sets.intersect`. -/
theorem sets_intersect_idem (x : T) : Sets.equiv (Sets.intersect x x) x :=
  sets_included_antisymm
    (IsSetsLawful.intersect_included_left x x)
    (IsSetsLawful.included_intersect (IsSetsLawful.included_refl x) (IsSetsLawful.included_refl x))

/-- Left identity of `Sets.empty` for `Sets.union`. -/
theorem sets_union_empty_l (x : T) : Sets.equiv (Sets.union Sets.empty x) x :=
  sets_included_antisymm
    (IsSetsLawful.union_included (IsSetsLawful.empty_included x) (IsSetsLawful.included_refl x))
    (IsSetsLawful.included_union_right Sets.empty x)

/-- Right identity of `Sets.empty` for `Sets.union`. -/
theorem sets_union_empty_r (x : T) : Sets.equiv (Sets.union x Sets.empty) x :=
  sets_equiv_trans (sets_union_comm x Sets.empty) (sets_union_empty_l x)

/-- Left absorption of `Sets.full` for `Sets.union`. -/
theorem sets_union_full_l (x : T) : Sets.equiv (Sets.union Sets.full x) Sets.full :=
  sets_included_antisymm
    (IsSetsLawful.included_full _)
    (IsSetsLawful.included_union_left Sets.full x)

/-- Right absorption of `Sets.full` for `Sets.union`. -/
theorem sets_union_full_r (x : T) : Sets.equiv (Sets.union x Sets.full) Sets.full :=
  sets_equiv_trans (sets_union_comm x Sets.full) (sets_union_full_l x)

/-- Left absorption of `Sets.empty` for `Sets.intersect`. -/
theorem sets_intersect_empty_l (x : T) : Sets.equiv (Sets.intersect Sets.empty x) Sets.empty :=
  sets_included_antisymm
    (IsSetsLawful.intersect_included_left Sets.empty x)
    (IsSetsLawful.empty_included _)

/-- Right absorption of `Sets.empty` for `Sets.intersect`. -/
theorem sets_intersect_empty_r (x : T) : Sets.equiv (Sets.intersect x Sets.empty) Sets.empty :=
  sets_equiv_trans (sets_intersect_comm x Sets.empty) (sets_intersect_empty_l x)

/-- Left identity of `Sets.full` for `Sets.intersect`. -/
theorem sets_intersect_full_l (x : T) : Sets.equiv (Sets.intersect Sets.full x) x :=
  sets_included_antisymm
    (IsSetsLawful.intersect_included_right Sets.full x)
    (IsSetsLawful.included_intersect (IsSetsLawful.included_full x) (IsSetsLawful.included_refl x))

/-- Right identity of `Sets.full` for `Sets.intersect`. -/
theorem sets_intersect_full_r (x : T) : Sets.equiv (Sets.intersect x Sets.full) x :=
  sets_equiv_trans (sets_intersect_comm x Sets.full) (sets_intersect_full_l x)

/-- Absorption of intersection into union: `x ∪ (x ∩ y) == x`. -/
theorem sets_union_absorb_intersect (x y : T) :
    Sets.equiv (Sets.union x (Sets.intersect x y)) x :=
  sets_included_antisymm
    (IsSetsLawful.union_included (IsSetsLawful.included_refl x)
      (IsSetsLawful.intersect_included_left x y))
    (IsSetsLawful.included_union_left x (Sets.intersect x y))

/-- Absorption of union into intersection: `x ∩ (x ∪ y) == x`. -/
theorem sets_intersect_absorb_union (x y : T) :
    Sets.equiv (Sets.intersect x (Sets.union x y)) x :=
  sets_included_antisymm
    (IsSetsLawful.intersect_included_left x (Sets.union x y))
    (IsSetsLawful.included_intersect (IsSetsLawful.included_refl x)
      (IsSetsLawful.included_union_left x y))

/-- Left distributivity of `Sets.intersect` over `Sets.union`. -/
theorem sets_intersect_union_distr_l (x y z : T) :
    Sets.equiv (Sets.intersect x (Sets.union y z))
      (Sets.union (Sets.intersect x y) (Sets.intersect x z)) :=
  sets_included_antisymm
    (IsSetsLawful.intersect_union_distr_l_incl x y z)
    (IsSetsLawful.union_included
      (sets_intersect_mono (IsSetsLawful.included_refl x) (IsSetsLawful.included_union_left y z))
      (sets_intersect_mono (IsSetsLawful.included_refl x) (IsSetsLawful.included_union_right y z)))

/-- Right distributivity of `Sets.intersect` over `Sets.union`. -/
theorem sets_intersect_union_distr_r (x y z : T) :
    Sets.equiv (Sets.intersect (Sets.union x y) z)
      (Sets.union (Sets.intersect x z) (Sets.intersect y z)) :=
  sets_equiv_trans (sets_intersect_comm (Sets.union x y) z)
    (sets_equiv_trans (sets_intersect_union_distr_l z x y)
      (sets_union_congr (sets_intersect_comm z x) (sets_intersect_comm z y)))

/-- Left distributivity of `Sets.union` over `Sets.intersect`. -/
theorem sets_union_intersect_distr_l (x y z : T) :
    Sets.equiv (Sets.union x (Sets.intersect y z))
      (Sets.intersect (Sets.union x y) (Sets.union x z)) := by
  apply sets_included_antisymm
  · exact IsSetsLawful.included_intersect
      (sets_union_mono (IsSetsLawful.included_refl x) (IsSetsLawful.intersect_included_left y z))
      (sets_union_mono (IsSetsLawful.included_refl x) (IsSetsLawful.intersect_included_right y z))
  · have h₁ := sets_equiv_included_l (sets_intersect_union_distr_l (Sets.union x y) x z)
    have h₂ : Sets.included (Sets.intersect (Sets.union x y) x) x :=
      IsSetsLawful.intersect_included_right (Sets.union x y) x
    have h₃ : Sets.included (Sets.intersect (Sets.union x y) z)
        (Sets.union x (Sets.intersect y z)) :=
      IsSetsLawful.included_trans
        (sets_equiv_included_l (sets_intersect_union_distr_r x y z))
        (IsSetsLawful.union_included
          (IsSetsLawful.included_trans (IsSetsLawful.intersect_included_left x z)
            (IsSetsLawful.included_union_left x (Sets.intersect y z)))
          (IsSetsLawful.included_union_right x (Sets.intersect y z)))
    exact IsSetsLawful.included_trans h₁
      (IsSetsLawful.union_included
        (IsSetsLawful.included_trans h₂ (IsSetsLawful.included_union_left x (Sets.intersect y z)))
        h₃)

/-- Right distributivity of `Sets.union` over `Sets.intersect`. -/
theorem sets_union_intersect_distr_r (x y z : T) :
    Sets.equiv (Sets.union (Sets.intersect x y) z)
      (Sets.intersect (Sets.union x z) (Sets.union y z)) :=
  sets_equiv_trans (sets_union_comm (Sets.intersect x y) z)
    (sets_equiv_trans (sets_union_intersect_distr_l z x y)
      (sets_intersect_congr (sets_union_comm z x) (sets_union_comm z y)))

/-- Inclusion into `Sets.union` preserves equivalence when one summand is contained in the other. -/
theorem sets_union_eq_right_of_included {x y : T} (h : Sets.included x y) :
    Sets.equiv (Sets.union x y) y :=
  sets_included_antisymm
    (IsSetsLawful.union_included h (IsSetsLawful.included_refl y))
    (IsSetsLawful.included_union_right x y)

/-- Inclusion into `Sets.intersect` preserves equivalence when one factor is contained in the
other. -/
theorem sets_intersect_eq_left_of_included {x y : T} (h : Sets.included x y) :
    Sets.equiv (Sets.intersect x y) x :=
  sets_included_antisymm
    (IsSetsLawful.intersect_included_left x y)
    (IsSetsLawful.included_intersect (IsSetsLawful.included_refl x) h)

/-- Monotonicity of `Sets.generalUnion`. -/
theorem sets_generalUnion_mono {P Q : T → Prop} (h : ∀ x, P x → Q x) :
    Sets.included (Sets.generalUnion P) (Sets.generalUnion Q) :=
  IsSetsLawful.generalUnion_included P (Sets.generalUnion Q)
    (fun x hx ↦ IsSetsLawful.included_generalUnion Q x (h x hx))

/-- Congruence of `Sets.generalUnion`. -/
theorem sets_generalUnion_congr {P Q : T → Prop} (h : ∀ x, P x ↔ Q x) :
    Sets.equiv (Sets.generalUnion P) (Sets.generalUnion Q) :=
  sets_included_antisymm
    (sets_generalUnion_mono (fun x hx ↦ (h x).1 hx))
    (sets_generalUnion_mono (fun x hx ↦ (h x).2 hx))

/-- Antitonicity of `Sets.generalIntersect`. -/
theorem sets_generalIntersect_anti {P Q : T → Prop} (h : ∀ x, P x → Q x) :
    Sets.included (Sets.generalIntersect Q) (Sets.generalIntersect P) :=
  IsSetsLawful.included_generalIntersect P (Sets.generalIntersect Q)
    (fun x hx ↦ IsSetsLawful.generalIntersect_included Q x (h x hx))

/-- Congruence of `Sets.generalIntersect`. -/
theorem sets_generalIntersect_congr {P Q : T → Prop} (h : ∀ x, P x ↔ Q x) :
    Sets.equiv (Sets.generalIntersect P) (Sets.generalIntersect Q) :=
  sets_included_antisymm
    (sets_generalIntersect_anti (fun x hx ↦ (h x).2 hx))
    (sets_generalIntersect_anti (fun x hx ↦ (h x).1 hx))

/-- Monotonicity of `SetsIndexed.indexedUnion`. -/
theorem sets_indexedUnion_mono {I : Type v} [SetsIndexed I T] [IsSetsIndexedLawful I T]
    {f g : I → T} (h : ∀ i, Sets.included (f i) (g i)) :
    Sets.included (SetsIndexed.indexedUnion f) (SetsIndexed.indexedUnion g) :=
  IsSetsIndexedLawful.indexedUnion_included f (SetsIndexed.indexedUnion g)
    (fun i ↦ IsSetsLawful.included_trans (h i)
      (IsSetsIndexedLawful.included_indexedUnion g i))

/-- Congruence of `SetsIndexed.indexedUnion`. -/
theorem sets_indexedUnion_congr {I : Type v} [SetsIndexed I T] [IsSetsIndexedLawful I T]
    {f g : I → T} (h : ∀ i, Sets.equiv (f i) (g i)) :
    Sets.equiv (SetsIndexed.indexedUnion f) (SetsIndexed.indexedUnion g) :=
  sets_included_antisymm
    (sets_indexedUnion_mono (fun i ↦ sets_equiv_included_l (h i)))
    (sets_indexedUnion_mono (fun i ↦ sets_equiv_included_r (h i)))

/-- Monotonicity of `SetsIndexed.indexedIntersect`. -/
theorem sets_indexedIntersect_mono {I : Type v} [SetsIndexed I T] [IsSetsIndexedLawful I T]
    {f g : I → T} (h : ∀ i, Sets.included (f i) (g i)) :
    Sets.included (SetsIndexed.indexedIntersect f) (SetsIndexed.indexedIntersect g) :=
  IsSetsIndexedLawful.included_indexedIntersect g (SetsIndexed.indexedIntersect f)
    (fun i ↦ IsSetsLawful.included_trans
      (IsSetsIndexedLawful.indexedIntersect_included f i) (h i))

/-- Congruence of `SetsIndexed.indexedIntersect`. -/
theorem sets_indexedIntersect_congr {I : Type v} [SetsIndexed I T] [IsSetsIndexedLawful I T]
    {f g : I → T} (h : ∀ i, Sets.equiv (f i) (g i)) :
    Sets.equiv (SetsIndexed.indexedIntersect f) (SetsIndexed.indexedIntersect g) :=
  sets_included_antisymm
    (sets_indexedIntersect_mono (fun i ↦ sets_equiv_included_l (h i)))
    (sets_indexedIntersect_mono (fun i ↦ sets_equiv_included_r (h i)))

/-- Left distributivity of `Sets.intersect` over `SetsIndexed.indexedUnion`. -/
theorem sets_intersect_indexedUnion_distr_l {I : Type v} [SetsIndexed I T] [IsSetsIndexedLawful I T]
    (x : T) (f : I → T) :
    Sets.equiv (Sets.intersect x (SetsIndexed.indexedUnion f))
      (SetsIndexed.indexedUnion (fun i ↦ Sets.intersect x (f i))) :=
  sets_included_antisymm
    (IsSetsIndexedLawful.intersect_indexedUnion_distr_l_incl x f)
    (IsSetsIndexedLawful.indexedUnion_included (fun i ↦ Sets.intersect x (f i)) _
      (fun i ↦ sets_intersect_mono (IsSetsLawful.included_refl x)
        (IsSetsIndexedLawful.included_indexedUnion f i)))

/-- Right distributivity of `Sets.intersect` over `SetsIndexed.indexedUnion`. -/
theorem sets_intersect_indexedUnion_distr_r {I : Type v} [SetsIndexed I T] [IsSetsIndexedLawful I T]
    (f : I → T) (y : T) :
    Sets.equiv (Sets.intersect (SetsIndexed.indexedUnion f) y)
      (SetsIndexed.indexedUnion (fun i ↦ Sets.intersect (f i) y)) :=
  sets_equiv_trans (sets_intersect_comm (SetsIndexed.indexedUnion f) y)
    (sets_equiv_trans (sets_intersect_indexedUnion_distr_l y f)
      (sets_indexedUnion_congr (fun i ↦ sets_intersect_comm y (f i))))

/-- Indexed union agrees with general union over the image predicate `fun x ↦ ∃ i, x = f i`. -/
theorem sets_indexedUnion_equiv_generalUnion {I : Type v} [SetsIndexed I T]
    [IsSetsIndexedLawful I T] (f : I → T) :
    Sets.equiv (SetsIndexed.indexedUnion f) (Sets.generalUnion (fun x ↦ ∃ i : I, x = f i)) :=
  sets_included_antisymm
    (IsSetsIndexedLawful.indexedUnion_included f _
      (fun i ↦ IsSetsLawful.included_generalUnion (fun x ↦ ∃ j : I, x = f j) (f i) ⟨i, rfl⟩))
    (IsSetsLawful.generalUnion_included (fun x ↦ ∃ j : I, x = f j) _
      (fun _ ⟨i, hx⟩ ↦ hx ▸ IsSetsIndexedLawful.included_indexedUnion f i))

/-- Indexed intersection agrees with general intersection over the image predicate. -/
theorem sets_indexedIntersect_equiv_generalIntersect {I : Type v} [SetsIndexed I T]
    [IsSetsIndexedLawful I T] (f : I → T) :
    Sets.equiv (SetsIndexed.indexedIntersect f)
      (Sets.generalIntersect (fun x ↦ ∃ i : I, x = f i)) :=
  sets_included_antisymm
    (IsSetsLawful.included_generalIntersect (fun x ↦ ∃ j : I, x = f j) _
      (fun _ ⟨i, hx⟩ ↦ hx ▸ IsSetsIndexedLawful.indexedIntersect_included f i))
    (IsSetsIndexedLawful.included_indexedIntersect f _
      (fun i ↦ IsSetsLawful.generalIntersect_included (fun x ↦ ∃ j : I, x = f j) (f i) ⟨i, rfl⟩))

/-- Distributivity of intersection over a countably infinite union of sets
(§2.1 example, `main.tex:211-212`). -/
theorem sets_intersect_nat_indexedUnion_distr {A : Type u} (X : A → Prop) (Y : Nat → A → Prop) :
    Sets.equiv (Sets.intersect X (SetsIndexed.indexedUnion Y))
      (SetsIndexed.indexedUnion (fun n : Nat ↦ Sets.intersect X (Y n))) :=
  sets_intersect_indexedUnion_distr_l X Y

end DerivedLaws

end Papers.arxiv_2404_05459

end
