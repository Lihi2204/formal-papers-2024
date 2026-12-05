module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Biordered Categories

Formalization of single-sorted small categories, left/right/biordered categories, `BCCat` with
duality, the restriction characterization of biordered categories, down-set maps `vtMap` /
`vdMap`, and $v$-congruences / biordered congruences from `DRC.tex`.

## Main declarations

- **Single-sorted small categories**: `SmallAlgCat`,
  `SmallAlgCat.Obj`, `SmallAlgCat.domObj`,
  `SmallAlgCat.ranObj`, `SmallAlgCat.dom_eq_ran_of_mem`,
  `SmallAlgCat.HomSet`, `SmallAlgCat.toCategory`,
  `SmallAlgCat.Functor`.
- **Left/right/biordered categories**: `LeftOrderedCat`,
  `leftRestrict`, `RightOrderedCat`, `rightRestrict`,
  `BiorderedCat`, `instPartialOrderObj`.
- **Category `BCCat` and duality**: `BiorderedHom`, `BiorderedEquiv`,
  `BCCat`, `BCCat.of`, `BCCat.Hom`,
  `BCCat.isoMk`, `BiorderedOp`, `instBiorderedCatBiorderedOp`,
  `BCCat.opFunctor`, `BCCat.opOpIso`.
- **Restriction characterization and morphisms**: `BiorderedCat.ofRestrictions`,
  `BiorderedCat.restrictions_O1_to_O4`, `leql_iff_leftRestrict`,
  `leqr_iff_rightRestrict`, `biorderedHom_iff_preserves_restrict`.
- **Down-set maps and congruences**: `vtMap`, `vdMap`,
  `vtMap_leftRestrict`, `vdMap_rightRestrict`,
  `IsVCongruence`, `IsBiorderedCongruence`,
  `QuotientBiorderedCat`, `quotientObjOrderIso`,
  `quotient_leql_iff`, `quotient_leqr_iff`.
- **Witness and erratum counterexample**: `TwoObjThreeMor`,
  `O1O4Counterexample`, `lemBC_O1_O4_counterexample`.

## Source correspondence

- `DRC.tex`, Section 2 (`\label{sect:prelim}`, lines 610–720):
  lines 616–622 (`SmallAlgCat`, `Obj`, `dom_eq_ran_of_mem`, `toCategory`, `Functor`),
  lines 623–642 (`LeftOrderedCat`, `RightOrderedCat` using $\mathbf{r}(v) = q$ on line 633,
  `BiorderedCat`, `instPartialOrderObj`),
  lines 644–650 (`BiorderedHom`, `BCCat`, `BiorderedOp`, `opFunctor`, `opOpIso`),
  lines 651–689 (`ofRestrictions`, `restrictions_O1_to_O4`, `leql_iff_leftRestrict`,
  `leqr_iff_rightRestrict`, `biorderedHom_iff_preserves_restrict`),
  lines 691–702 (`vtMap`, `vdMap`, `vtMap_leftRestrict`, `vdMap_rightRestrict`), and
  lines 705–720 (`IsVCongruence`, `IsBiorderedCongruence`, `QuotientBiorderedCat`,
  `quotientObjOrderIso`, `quotient_leql_iff`, `quotient_leqr_iff`).

## Formalization Notes

- `\label{lem:BC}` (lines 654–680) omits ${}_p\corest q = p = q\rest_p$ for $p \le q$ in
  $v\mathcal{C}$ from `(O1)`–`(O4)`. Without it, `dom_mono_left` fails for the induced order,
  witnessed by `lemBC_O1_O4_counterexample` and repaired in `BiorderedCat.ofRestrictions`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633
universe u v w

/-! ### 1. Single-sorted small categories -/

/-- A single-sorted small category `C` identified with its morphism type, with domain `dom`,
range `ran`, and partial left-to-right composition `comp`. -/
class SmallAlgCat (C : Type u) where
  /-- Domain identity of a morphism. -/ dom : C → C
  /-- Range identity of a morphism. -/ ran : C → C
  /-- Partial left-to-right composition of morphisms with `ran a = dom b`. -/
  comp : ∀ (a b : C), ran a = dom b → C
  /-- Domain of a composite equals domain of the first factor. -/
  dom_comp : ∀ {a b : C} (h : ran a = dom b), dom (comp a b h) = dom a
  /-- Range of a composite equals range of the second factor. -/
  ran_comp : ∀ {a b : C} (h : ran a = dom b), ran (comp a b h) = ran b
  /-- Domain is idempotent. -/ dom_dom : ∀ a : C, dom (dom a) = dom a
  /-- Range of a domain equals the domain. -/ ran_dom : ∀ a : C, ran (dom a) = dom a
  /-- Domain of a range equals the range. -/ dom_ran : ∀ a : C, dom (ran a) = ran a
  /-- Range is idempotent. -/ ran_ran : ∀ a : C, ran (ran a) = ran a
  /-- Left identity law for `dom a`. -/ dom_comp_self : ∀ a : C, comp (dom a) a (ran_dom a) = a
  /-- Right identity law for `ran a`. -/
  comp_ran_self : ∀ a : C, comp a (ran a) (dom_ran a).symm = a
  /-- Associativity of partial composition on composable triples. -/
  comp_assoc : ∀ {a b c : C} (hab : ran a = dom b) (hbc : ran b = dom c),
    comp (comp a b hab) c ((ran_comp hab).trans hbc) =
      comp a (comp b c hbc) (hab.trans (dom_comp hbc).symm)
attribute [simp, grind =] SmallAlgCat.dom_comp SmallAlgCat.ran_comp SmallAlgCat.dom_dom
  SmallAlgCat.ran_dom SmallAlgCat.dom_ran SmallAlgCat.ran_ran

namespace SmallAlgCat
/-- The type of objects (identities) of a single-sorted small category `C`. -/
abbrev Obj (C : Type u) [SmallAlgCat C] : Type u := {p : C // dom p = p}
/-- Definitional unfolding of `SmallAlgCat.Obj`. -/
lemma obj_def (C : Type u) [SmallAlgCat C] : Obj C = {p : C // dom p = p} := rfl
section Basic
variable {C : Type u} [SmallAlgCat C]
/-- Congruence for `SmallAlgCat.comp` under equal factors. -/
lemma comp_congr {a a' b b' : C} (ha : a = a') (hb : b = b') (h : ran a = dom b)
    (h' : ran a' = dom b') : comp a b h = comp a' b' h' := by subst ha hb; rfl
/-- Left identity law for `dom a` with an arbitrary composability proof. -/
@[grind =] lemma dom_comp_self' {a : C} (h : ran (dom a) = dom a) :
    comp (dom a) a h = a := dom_comp_self a
/-- Right identity law for `ran a` with an arbitrary composability proof. -/
@[grind =] lemma comp_ran_self' {a : C} (h : ran a = dom (ran a)) :
    comp a (ran a) h = a := comp_ran_self a
/-- Left composition with an identity equal to `dom a`. -/
lemma comp_eq_right_of_eq_dom {p a : C} (hp : p = dom a) (h : ran p = dom a) :
    comp p a h = a := by subst hp; exact dom_comp_self a
/-- Right composition with an identity equal to `ran a`. -/
lemma comp_eq_left_of_eq_ran {a q : C} (hq : q = ran a) (h : ran a = dom q) :
    comp a q h = a := by subst hq; exact comp_ran_self a
/-- Associativity of `SmallAlgCat.comp` with arbitrary composability proofs. -/
lemma comp_assoc' {a b c : C} (hab : ran a = dom b) (hbc : ran b = dom c)
    (h₁ : ran (comp a b hab) = dom c) (h₂ : ran a = dom (comp b c hbc)) :
    comp (comp a b hab) c h₁ = comp a (comp b c hbc) h₂ := comp_assoc hab hbc
/-- Coercion from `Obj C` to `C`. -/ instance instCoeObj : Coe (Obj C) C := ⟨Subtype.val⟩
@[ext] lemma Obj.ext {p q : Obj C} (h : p.1 = q.1) : p = q := Subtype.ext h
@[simp, grind =] lemma Obj.dom_eq (p : Obj C) : dom p.1 = p.1 := p.2
@[simp, grind =] lemma Obj.ran_eq (p : Obj C) : ran p.1 = p.1 := by rw [← p.2, ran_dom, p.2]
/-- Any identity `p` with `dom p = p` satisfies `dom p = p` and `ran p = p`. -/
lemma dom_eq_ran_of_mem {p : C} (hp : dom p = p) : dom p = p ∧ ran p = p :=
  ⟨hp, by rw [← hp, ran_dom, hp]⟩
/-- Domain of `a : C` bundled in `Obj C`. -/
def domObj (a : C) : Obj C := ⟨dom a, dom_dom a⟩
/-- Range of `a : C` bundled in `Obj C`. -/
def ranObj (a : C) : Obj C := ⟨ran a, dom_ran a⟩
@[simp, grind =] lemma domObj_val (a : C) : (domObj a).1 = dom a := rfl
@[simp, grind =] lemma ranObj_val (a : C) : (ranObj a).1 = ran a := rfl
@[simp, grind =] lemma domObj_coe_obj (p : Obj C) : domObj p.1 = p := Obj.ext p.2
@[simp, grind =] lemma ranObj_coe_obj (p : Obj C) : ranObj p.1 = p := Obj.ext (Obj.ran_eq p)
@[simp, grind =] lemma domObj_dom (a : C) : domObj (dom a) = domObj a := Obj.ext (dom_dom a)
@[simp, grind =] lemma domObj_ran (a : C) : domObj (ran a) = ranObj a := Obj.ext (dom_ran a)
@[simp, grind =] lemma ranObj_dom (a : C) : ranObj (dom a) = domObj a := Obj.ext (ran_dom a)
@[simp, grind =] lemma ranObj_ran (a : C) : ranObj (ran a) = ranObj a := Obj.ext (ran_ran a)
@[simp, grind =] lemma domObj_comp {a b : C} (h : ran a = dom b) :
    domObj (comp a b h) = domObj a := Obj.ext (dom_comp h)
@[simp, grind =] lemma ranObj_comp {a b : C} (h : ran a = dom b) :
    ranObj (comp a b h) = ranObj b := Obj.ext (ran_comp h)
@[simp, grind =] lemma obj_comp_left {p : Obj C} {a : C} (h : ran p.1 = dom a) :
    comp p.1 a h = a := comp_eq_right_of_eq_dom (by simpa using h) h
@[simp, grind =] lemma comp_obj_right {a : C} {q : Obj C} (h : ran a = dom q.1) :
    comp a q.1 h = a := comp_eq_left_of_eq_ran (by simpa using h.symm) h
end Basic

/-- The hom-set of morphisms from `p` to `q` inside `C`. -/
def HomSet (C : Type u) [SmallAlgCat C] (p q : Obj C) : Set C :=
  {a : C | domObj a = p ∧ ranObj a = q}
/-- Definitional unfolding of `SmallAlgCat.HomSet`. -/
lemma homSet_def (C : Type u) [SmallAlgCat C] (p q : Obj C) :
    HomSet C p q = {a : C | domObj a = p ∧ ranObj a = q} := rfl
@[simp, grind =] lemma mem_homSet_iff {C : Type u} [SmallAlgCat C] {p q : Obj C} {a : C} :
    a ∈ HomSet C p q ↔ domObj a = p ∧ ranObj a = q := Iff.rfl
/-- The Mathlib small category on `Obj C` induced by a single-sorted small category `C`. -/
@[instance_reducible]
def toCategory (C : Type u) [SmallAlgCat C] : CategoryTheory.Category (Obj C) where
  Hom p q := {a : C // domObj a = p ∧ ranObj a = q}
  id p := ⟨p.1, domObj_coe_obj p, ranObj_coe_obj p⟩
  comp {p _ _} a b :=
    ⟨comp a.1 b.1 (by rw [← ranObj_val, ← domObj_val, a.2.2, b.2.1]),
      by rw [domObj_comp, a.2.1], by rw [ranObj_comp, b.2.2]⟩
  id_comp _ := Subtype.ext (obj_comp_left _)
  comp_id _ := Subtype.ext (comp_obj_right _)
  assoc _ _ _ := Subtype.ext (comp_assoc' _ _ _ _)
/-- A functor between single-sorted small categories `C` and `D`. -/
structure Functor (C : Type u) (D : Type v) [SmallAlgCat C] [SmallAlgCat D] where
  /-- Underlying map on morphisms. -/ toFun : C → D
  /-- Preservation of domains. -/ map_dom : ∀ a : C, toFun (dom a) = dom (toFun a)
  /-- Preservation of ranges. -/ map_ran : ∀ a : C, toFun (ran a) = ran (toFun a)
  /-- Preservation of partial composition. -/
  map_comp : ∀ {a b : C} (h : ran a = dom b),
    toFun (comp a b h) =
      comp (toFun a) (toFun b) ((map_ran a).symm.trans ((congrArg toFun h).trans (map_dom b)))

namespace Functor
/-- Identity functor on `C`. -/
def id (C : Type u) [SmallAlgCat C] : Functor C C where
  toFun a := a; map_dom _ := rfl; map_ran _ := rfl; map_comp _ := rfl
variable {C : Type u} {D : Type v} {E : Type w} [SmallAlgCat C] [SmallAlgCat D] [SmallAlgCat E]
/-- `FunLike` instance for `Functor`. -/ instance instFunLike : FunLike (Functor C D) C D where
  coe := Functor.toFun
  coe_injective f g h := by cases f; cases g; congr
@[ext] lemma ext {f g : Functor C D} (h : ∀ a : C, f a = g a) : f = g := DFunLike.ext f g h
@[simp] lemma toFun_eq_coe (f : Functor C D) : f.toFun = f := rfl
@[simp, grind =] lemma map_dom' (f : Functor C D) (a : C) : f (dom a) = dom (f a) := f.map_dom a
@[simp, grind =] lemma map_ran' (f : Functor C D) (a : C) : f (ran a) = ran (f a) := f.map_ran a
@[simp, grind =] lemma map_comp' (f : Functor C D) {a b : C} (h : ran a = dom b) :
    f (comp a b h) =
      comp (f a) (f b) ((f.map_ran' a).symm.trans ((congrArg f h).trans (f.map_dom' b))) :=
  f.map_comp h
/-- Composition preservation with an arbitrary composability proof in the codomain. -/
lemma map_comp_eq (f : Functor C D) {a b : C} (h : ran a = dom b) (h' : ran (f a) = dom (f b)) :
    f (comp a b h) = comp (f a) (f b) h' := f.map_comp h
/-- Composition of functors `g ∘ f`. -/
def comp (g : Functor D E) (f : Functor C D) : Functor C E where
  toFun a := g (f a)
  map_dom a := by rw [f.map_dom', g.map_dom']
  map_ran a := by rw [f.map_ran', g.map_ran']
  map_comp h := by rw [f.map_comp', g.map_comp']
@[simp, grind =] lemma id_apply (a : C) : id C a = a := rfl
@[simp, grind =] lemma comp_apply (g : Functor D E) (f : Functor C D) (a : C) :
    comp g f a = g (f a) := rfl
/-- Induced map on objects `Obj C → Obj D`. -/
def vMap (f : Functor C D) (p : Obj C) : Obj D := ⟨f p.1, by rw [← f.map_dom', p.2]⟩
@[simp, grind =] lemma vMap_val (f : Functor C D) (p : Obj C) : (f.vMap p).1 = f p.1 := rfl
@[simp, grind =] lemma vMap_domObj (f : Functor C D) (a : C) :
    f.vMap (domObj a) = domObj (f a) := Obj.ext (f.map_dom' a)
@[simp, grind =] lemma vMap_ranObj (f : Functor C D) (a : C) :
    f.vMap (ranObj a) = ranObj (f a) := Obj.ext (f.map_ran' a)
@[simp, grind =] lemma vMap_id (p : Obj C) : (id C).vMap p = p := rfl
@[simp, grind =] lemma vMap_comp (g : Functor D E) (f : Functor C D) (p : Obj C) :
    (comp g f).vMap p = g.vMap (f.vMap p) := rfl
end Functor
end SmallAlgCat

open CategoryTheory

/-! ### 2. Left-ordered, right-ordered, and biordered categories -/

/-- A left-ordered category: a single-sorted small category with a partial order `leql`
preserved by `dom`, `ran`, and `comp`, admitting unique left restrictions. -/
class LeftOrderedCat (C : Type u) extends SmallAlgCat C where
  /-- Left partial order on morphisms. -/ leql : C → C → Prop
  /-- Reflexivity of `leql`. -/ leql_refl : ∀ a : C, leql a a
  /-- Antisymmetry of `leql`. -/ leql_antisymm : ∀ {a b : C}, leql a b → leql b a → a = b
  /-- Transitivity of `leql`. -/ leql_trans : ∀ {a b c : C}, leql a b → leql b c → leql a c
  /-- Domain is monotone under `leql`. -/
  dom_mono_left : ∀ {a b : C}, leql a b → leql (dom a) (dom b)
  /-- Range is monotone under `leql`. -/
  ran_mono_left : ∀ {a b : C}, leql a b → leql (ran a) (ran b)
  /-- Composition is monotone under `leql`. -/
  comp_mono_left : ∀ {a b c d : C}, leql a b → leql c d →
    ∀ (hac : ran a = dom c) (hbd : ran b = dom d), leql (comp a c hac) (comp b d hbd)
  /-- Existence and uniqueness of left restrictions. -/
  existsUnique_leftRestrict : ∀ (a : C) (p : SmallAlgCat.Obj C),
    leql p.1 (dom a) → ∃! u : C, leql u a ∧ dom u = p.1
section LeftOrdered
variable {C : Type u} [LeftOrderedCat C]
/-- The unique left restriction of `a` to `p ≤ dom a`. -/
noncomputable def leftRestrict (p : SmallAlgCat.Obj C) (a : C)
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) : C :=
  Classical.choose (LeftOrderedCat.existsUnique_leftRestrict a p hpa)
/-- `leftRestrict p a hpa` lies below `a` in `leql`. -/
lemma leftRestrict_leql {p : SmallAlgCat.Obj C} {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    LeftOrderedCat.leql (leftRestrict p a hpa) a :=
  (Classical.choose_spec (LeftOrderedCat.existsUnique_leftRestrict a p hpa)).1.1
@[simp, grind =] lemma leftRestrict_dom {p : SmallAlgCat.Obj C} {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    SmallAlgCat.dom (leftRestrict p a hpa) = p.1 :=
  (Classical.choose_spec (LeftOrderedCat.existsUnique_leftRestrict a p hpa)).1.2
@[simp, grind =] lemma leftRestrict_domObj {p : SmallAlgCat.Obj C} {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    SmallAlgCat.domObj (leftRestrict p a hpa) = p := SmallAlgCat.Obj.ext (leftRestrict_dom hpa)
/-- Uniqueness characterization of `leftRestrict`. -/
lemma leftRestrict_unique {p : SmallAlgCat.Obj C} {a u : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) (hua : LeftOrderedCat.leql u a)
    (hud : SmallAlgCat.dom u = p.1) : u = leftRestrict p a hpa :=
  (Classical.choose_spec (LeftOrderedCat.existsUnique_leftRestrict a p hpa)).2 u ⟨hua, hud⟩
/-- Range bound for left restrictions: `ran (leftRestrict p a hpa) ≤ₗ ran a`. -/
lemma leftRestrict_ran_leql {p : SmallAlgCat.Obj C} {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    LeftOrderedCat.leql (SmallAlgCat.ran (leftRestrict p a hpa)) (SmallAlgCat.ran a) :=
  LeftOrderedCat.ran_mono_left (leftRestrict_leql hpa)
@[simp, grind =] lemma leftRestrict_self (a : C)
    (h : LeftOrderedCat.leql (SmallAlgCat.domObj a).1 (SmallAlgCat.dom a)) :
    leftRestrict (SmallAlgCat.domObj a) a h = a :=
  (leftRestrict_unique h (LeftOrderedCat.leql_refl a) rfl).symm
/-- Iterated left restriction law. -/
lemma leftRestrict_leftRestrict {p q : SmallAlgCat.Obj C} {a : C}
    (hqa : LeftOrderedCat.leql q.1 (SmallAlgCat.dom a))
    (hpu : LeftOrderedCat.leql p.1 (SmallAlgCat.dom (leftRestrict q a hqa)))
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)) :
    leftRestrict p (leftRestrict q a hqa) hpu = leftRestrict p a hpa :=
  leftRestrict_unique hpa
    (LeftOrderedCat.leql_trans (leftRestrict_leql hpu) (leftRestrict_leql hqa))
    (leftRestrict_dom hpu)
/-- Left restriction distributes over composition. -/
lemma leftRestrict_comp {p : SmallAlgCat.Obj C} {a b : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a))
    (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
    (hqb : LeftOrderedCat.leql (SmallAlgCat.ranObj (leftRestrict p a hpa)).1 (SmallAlgCat.dom b))
    (hpab : LeftOrderedCat.leql p.1 (SmallAlgCat.dom (SmallAlgCat.comp a b hab))) :
    leftRestrict p (SmallAlgCat.comp a b hab) hpab = SmallAlgCat.comp (leftRestrict p a hpa)
      (leftRestrict (SmallAlgCat.ranObj (leftRestrict p a hpa)) b hqb)
      (by rw [leftRestrict_dom hqb]; rfl) :=
  (leftRestrict_unique hpab (LeftOrderedCat.comp_mono_left (leftRestrict_leql hpa)
    (leftRestrict_leql hqb) _ hab) (by rw [SmallAlgCat.dom_comp, leftRestrict_dom])).symm
end LeftOrdered

/-- A right-ordered category: a single-sorted small category with a partial order `leqr`
preserved by `dom`, `ran`, and `comp`, admitting unique right restrictions. -/
class RightOrderedCat (C : Type u) extends SmallAlgCat C where
  /-- Right partial order on morphisms. -/ leqr : C → C → Prop
  /-- Reflexivity of `leqr`. -/ leqr_refl : ∀ a : C, leqr a a
  /-- Antisymmetry of `leqr`. -/ leqr_antisymm : ∀ {a b : C}, leqr a b → leqr b a → a = b
  /-- Transitivity of `leqr`. -/ leqr_trans : ∀ {a b c : C}, leqr a b → leqr b c → leqr a c
  /-- Domain is monotone under `leqr`. -/
  dom_mono_right : ∀ {a b : C}, leqr a b → leqr (dom a) (dom b)
  /-- Range is monotone under `leqr`. -/
  ran_mono_right : ∀ {a b : C}, leqr a b → leqr (ran a) (ran b)
  /-- Composition is monotone under `leqr`. -/
  comp_mono_right : ∀ {a b c d : C}, leqr a b → leqr c d →
    ∀ (hac : ran a = dom c) (hbd : ran b = dom d), leqr (comp a c hac) (comp b d hbd)
  /-- Existence and uniqueness of right restrictions (using `ran v = q.1`). -/
  existsUnique_rightRestrict : ∀ (a : C) (q : SmallAlgCat.Obj C),
    leqr q.1 (ran a) → ∃! v : C, leqr v a ∧ ran v = q.1
section RightOrdered
variable {C : Type u} [RightOrderedCat C]
/-- The unique right restriction of `a` to `q ≤ ran a`. -/
noncomputable def rightRestrict (a : C) (q : SmallAlgCat.Obj C)
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) : C :=
  Classical.choose (RightOrderedCat.existsUnique_rightRestrict a q hqa)
/-- `rightRestrict a q hqa` lies below `a` in `leqr`. -/
lemma rightRestrict_leqr {a : C} {q : SmallAlgCat.Obj C}
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) :
    RightOrderedCat.leqr (rightRestrict a q hqa) a :=
  (Classical.choose_spec (RightOrderedCat.existsUnique_rightRestrict a q hqa)).1.1
@[simp, grind =] lemma rightRestrict_ran {a : C} {q : SmallAlgCat.Obj C}
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) :
    SmallAlgCat.ran (rightRestrict a q hqa) = q.1 :=
  (Classical.choose_spec (RightOrderedCat.existsUnique_rightRestrict a q hqa)).1.2
@[simp, grind =] lemma rightRestrict_ranObj {a : C} {q : SmallAlgCat.Obj C}
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) :
    SmallAlgCat.ranObj (rightRestrict a q hqa) = q := SmallAlgCat.Obj.ext (rightRestrict_ran hqa)
/-- Uniqueness characterization of `rightRestrict`. -/
lemma rightRestrict_unique {a v : C} {q : SmallAlgCat.Obj C}
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) (hva : RightOrderedCat.leqr v a)
    (hvr : SmallAlgCat.ran v = q.1) : v = rightRestrict a q hqa :=
  (Classical.choose_spec (RightOrderedCat.existsUnique_rightRestrict a q hqa)).2 v ⟨hva, hvr⟩
/-- Domain bound for right restrictions: `dom (rightRestrict a q hqa) ≤ᵣ dom a`. -/
lemma rightRestrict_dom_leqr {a : C} {q : SmallAlgCat.Obj C}
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)) :
    RightOrderedCat.leqr (SmallAlgCat.dom (rightRestrict a q hqa)) (SmallAlgCat.dom a) :=
  RightOrderedCat.dom_mono_right (rightRestrict_leqr hqa)
@[simp, grind =] lemma rightRestrict_self (a : C)
    (h : RightOrderedCat.leqr (SmallAlgCat.ranObj a).1 (SmallAlgCat.ran a)) :
    rightRestrict a (SmallAlgCat.ranObj a) h = a :=
  (rightRestrict_unique h (RightOrderedCat.leqr_refl a) rfl).symm
/-- Iterated right restriction law. -/
lemma rightRestrict_rightRestrict {a : C} {r s : SmallAlgCat.Obj C}
    (hsa : RightOrderedCat.leqr s.1 (SmallAlgCat.ran a))
    (hrv : RightOrderedCat.leqr r.1 (SmallAlgCat.ran (rightRestrict a s hsa)))
    (hra : RightOrderedCat.leqr r.1 (SmallAlgCat.ran a)) :
    rightRestrict (rightRestrict a s hsa) r hrv = rightRestrict a r hra :=
  rightRestrict_unique hra
    (RightOrderedCat.leqr_trans (rightRestrict_leqr hrv) (rightRestrict_leqr hsa))
    (rightRestrict_ran hrv)
/-- Right restriction distributes over composition. -/
lemma rightRestrict_comp {a b : C} {r : SmallAlgCat.Obj C}
    (hrb : RightOrderedCat.leqr r.1 (SmallAlgCat.ran b))
    (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
    (hsa : RightOrderedCat.leqr (SmallAlgCat.domObj (rightRestrict b r hrb)).1 (SmallAlgCat.ran a))
    (hrab : RightOrderedCat.leqr r.1 (SmallAlgCat.ran (SmallAlgCat.comp a b hab))) :
    rightRestrict (SmallAlgCat.comp a b hab) r hrab =
      SmallAlgCat.comp (rightRestrict a (SmallAlgCat.domObj (rightRestrict b r hrb)) hsa)
        (rightRestrict b r hrb) (by rw [rightRestrict_ran hsa]; rfl) :=
  (rightRestrict_unique hrab (RightOrderedCat.comp_mono_right (rightRestrict_leqr hsa)
    (rightRestrict_leqr hrb) _ hab) (by rw [SmallAlgCat.ran_comp, rightRestrict_ran])).symm
end RightOrdered

/-- A biordered category: simultaneously left-ordered and right-ordered, with both orders
agreeing on objects. -/
class BiorderedCat (C : Type u) extends LeftOrderedCat C, RightOrderedCat C where
  /-- Compatibility of `leql` and `leqr` on `Obj C`. -/
  leql_obj_iff_leqr_obj : ∀ p q : SmallAlgCat.Obj C,
    LeftOrderedCat.leql p.1 q.1 ↔ RightOrderedCat.leqr p.1 q.1
section BiorderedOrder
variable {C : Type u} [BiorderedCat C]
/-- Partial order on `SmallAlgCat.Obj C` induced by the common restriction of `leql` and `leqr`. -/
instance instPartialOrderObj : PartialOrder (SmallAlgCat.Obj C) where
  le p q := LeftOrderedCat.leql p.1 q.1
  le_refl p := LeftOrderedCat.leql_refl p.1
  le_trans _ _ _ := LeftOrderedCat.leql_trans
  le_antisymm _ _ hpq hqp := SmallAlgCat.Obj.ext (LeftOrderedCat.leql_antisymm hpq hqp)
/-- Object order in terms of `leql`. -/
lemma obj_le_iff_leql {p q : SmallAlgCat.Obj C} : p ≤ q ↔ LeftOrderedCat.leql p.1 q.1 := Iff.rfl
/-- Object order in terms of `leqr`. -/
lemma obj_le_iff_leqr {p q : SmallAlgCat.Obj C} : p ≤ q ↔ RightOrderedCat.leqr p.1 q.1 :=
  BiorderedCat.leql_obj_iff_leqr_obj p q
@[simp, grind =] lemma leftRestrict_obj {p q : SmallAlgCat.Obj C}
    (h : LeftOrderedCat.leql p.1 (SmallAlgCat.dom q.1)) : leftRestrict p q.1 h = p.1 :=
  (leftRestrict_unique h (by simpa using h) p.2).symm
@[simp, grind =] lemma rightRestrict_obj {p q : SmallAlgCat.Obj C}
    (h : RightOrderedCat.leqr p.1 (SmallAlgCat.ran q.1)) : rightRestrict q.1 p h = p.1 :=
  (rightRestrict_unique h (by simpa using h) (SmallAlgCat.Obj.ran_eq p)).symm
end BiorderedOrder

/-! ### 3. Biordered morphisms, `BCCat`, and duality -/

/-- A biordered morphism between biordered categories: a functor preserving both `leql` and
`leqr`. -/
structure BiorderedHom (C : Type u) (D : Type v) [BiorderedCat C] [BiorderedCat D]
    extends SmallAlgCat.Functor C D where
  /-- Preservation of `leql`. -/
  map_leql : ∀ {a b : C}, LeftOrderedCat.leql a b → LeftOrderedCat.leql (toFun a) (toFun b)
  /-- Preservation of `leqr`. -/
  map_leqr : ∀ {a b : C}, RightOrderedCat.leqr a b → RightOrderedCat.leqr (toFun a) (toFun b)

namespace BiorderedHom
/-- Identity biordered morphism on `C`. -/
def id (C : Type u) [BiorderedCat C] : BiorderedHom C C where
  toFunctor := SmallAlgCat.Functor.id C; map_leql h := h; map_leqr h := h
variable {C : Type u} {D : Type v} {E : Type w} [BiorderedCat C] [BiorderedCat D] [BiorderedCat E]
/-- `FunLike` instance. -/ instance instFunLike : FunLike (BiorderedHom C D) C D where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact SmallAlgCat.Functor.ext (congrFun h)
@[ext] lemma ext {f g : BiorderedHom C D} (h : ∀ a : C, f a = g a) : f = g := DFunLike.ext f g h
@[simp] lemma toFunctor_apply (f : BiorderedHom C D) (a : C) : f.toFunctor a = f a := rfl
@[simp, grind =] lemma map_dom' (f : BiorderedHom C D) (a : C) :
    f (SmallAlgCat.dom a) = SmallAlgCat.dom (f a) := f.toFunctor.map_dom a
@[simp, grind =] lemma map_ran' (f : BiorderedHom C D) (a : C) :
    f (SmallAlgCat.ran a) = SmallAlgCat.ran (f a) := f.toFunctor.map_ran a
@[simp, grind =] lemma map_comp' (f : BiorderedHom C D) {a b : C}
    (h : SmallAlgCat.ran a = SmallAlgCat.dom b) :
    f (SmallAlgCat.comp a b h) =
      SmallAlgCat.comp (f a) (f b)
        ((f.map_ran' a).symm.trans ((congrArg f h).trans (f.map_dom' b))) := f.toFunctor.map_comp h
/-- A biordered morphism preserves `leql`. -/
lemma map_leql' (f : BiorderedHom C D) {a b : C} (h : LeftOrderedCat.leql a b) :
    LeftOrderedCat.leql (f a) (f b) := f.map_leql h
/-- A biordered morphism preserves `leqr`. -/
lemma map_leqr' (f : BiorderedHom C D) {a b : C} (h : RightOrderedCat.leqr a b) :
    RightOrderedCat.leqr (f a) (f b) := f.map_leqr h
/-- A biordered morphism induces a monotone map on objects. -/
lemma map_vMap_mono (f : BiorderedHom C D) {p q : SmallAlgCat.Obj C} (hpq : p ≤ q) :
    f.toFunctor.vMap p ≤ f.toFunctor.vMap q := f.map_leql' hpq
/-- A biordered morphism preserves left restrictions. -/
lemma map_leftRestrict (f : BiorderedHom C D) {p : SmallAlgCat.Obj C} {a : C}
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a))
    (hfpa : LeftOrderedCat.leql (f.toFunctor.vMap p).1 (SmallAlgCat.dom (f a)) := by
      rw [SmallAlgCat.Functor.vMap_val, ← f.map_dom']; exact f.map_leql' hpa) :
    f (leftRestrict p a hpa) = leftRestrict (f.toFunctor.vMap p) (f a) hfpa :=
  leftRestrict_unique hfpa (f.map_leql' (leftRestrict_leql hpa))
    (by rw [← f.map_dom', leftRestrict_dom]; rfl)
/-- A biordered morphism preserves right restrictions. -/
lemma map_rightRestrict (f : BiorderedHom C D) {a : C} {q : SmallAlgCat.Obj C}
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a))
    (hfqa : RightOrderedCat.leqr (f.toFunctor.vMap q).1 (SmallAlgCat.ran (f a)) := by
      rw [SmallAlgCat.Functor.vMap_val, ← f.map_ran']; exact f.map_leqr' hqa) :
    f (rightRestrict a q hqa) = rightRestrict (f a) (f.toFunctor.vMap q) hfqa :=
  rightRestrict_unique hfqa (f.map_leqr' (rightRestrict_leqr hqa))
    (by rw [← f.map_ran', rightRestrict_ran]; rfl)
/-- Composition of biordered morphisms `g ∘ f`. -/
def comp (g : BiorderedHom D E) (f : BiorderedHom C D) : BiorderedHom C E where
  toFunctor := g.toFunctor.comp f.toFunctor
  map_leql h := g.map_leql (f.map_leql h); map_leqr h := g.map_leqr (f.map_leqr h)
@[simp, grind =] lemma id_apply (a : C) : id C a = a := rfl
@[simp, grind =] lemma comp_apply (g : BiorderedHom D E) (f : BiorderedHom C D) (a : C) :
    comp g f a = g (f a) := rfl
@[simp] lemma id_comp (f : BiorderedHom C D) : comp (id D) f = f := rfl
@[simp] lemma comp_id (f : BiorderedHom C D) : comp f (id C) = f := rfl
@[simp] lemma comp_assoc {F : Type*} [BiorderedCat F] (h : BiorderedHom E F)
    (g : BiorderedHom D E) (f : BiorderedHom C D) : comp h (comp g f) = comp (comp h g) f := rfl
end BiorderedHom

/-- An isomorphism of biordered categories. -/
structure BiorderedEquiv (C : Type u) (D : Type v) [BiorderedCat C] [BiorderedCat D]
    extends C ≃ D where
  /-- Preservation of domain identities. -/
  map_dom' : ∀ a : C, toEquiv (SmallAlgCat.dom a) = SmallAlgCat.dom (toEquiv a)
  /-- Preservation of range identities. -/
  map_ran' : ∀ a : C, toEquiv (SmallAlgCat.ran a) = SmallAlgCat.ran (toEquiv a)
  /-- Preservation of partial composition. -/
  map_comp' : ∀ {a b : C} (h : SmallAlgCat.ran a = SmallAlgCat.dom b),
    toEquiv (SmallAlgCat.comp a b h) = SmallAlgCat.comp (toEquiv a) (toEquiv b)
      ((map_ran' a).symm.trans ((congrArg toEquiv h).trans (map_dom' b)))
  /-- Preservation and reflection of `leql`. -/
  map_leql_iff' : ∀ {a b : C},
    LeftOrderedCat.leql (toEquiv a) (toEquiv b) ↔ LeftOrderedCat.leql a b
  /-- Preservation and reflection of `leqr`. -/
  map_leqr_iff' : ∀ {a b : C},
    RightOrderedCat.leqr (toEquiv a) (toEquiv b) ↔ RightOrderedCat.leqr a b

namespace BiorderedEquiv
variable {C : Type u} {D : Type v} [BiorderedCat C] [BiorderedCat D]
/-- `EquivLike` instance for `BiorderedEquiv`. -/
instance instEquivLike : EquivLike (BiorderedEquiv C D) C D where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁
@[ext] lemma ext {e₁ e₂ : BiorderedEquiv C D} (h : ∀ a : C, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying biordered morphism of a `BiorderedEquiv`. -/
def toBiorderedHom (e : BiorderedEquiv C D) : BiorderedHom C D where
  toFun := e; map_dom := e.map_dom'; map_ran := e.map_ran'; map_comp := e.map_comp'
  map_leql h := e.map_leql_iff'.mpr h; map_leqr h := e.map_leqr_iff'.mpr h
@[simp, grind =] lemma toBiorderedHom_apply (e : BiorderedEquiv C D) (a : C) :
    e.toBiorderedHom a = e a := rfl
/-- The inverse of a biordered equivalence. -/
def invEquiv (e : BiorderedEquiv C D) : BiorderedEquiv D C where
  toEquiv := e.toEquiv.symm
  map_dom' y := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_dom', e.toEquiv.apply_symm_apply])
  map_ran' y := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_ran', e.toEquiv.apply_symm_apply])
  map_comp' {y₁ y₂} h := e.toEquiv.injective (by
    have hc : SmallAlgCat.ran (e.toEquiv.symm y₁) = SmallAlgCat.dom (e.toEquiv.symm y₂) := by
      apply e.toEquiv.injective; rw [e.map_ran', e.map_dom', e.toEquiv.apply_symm_apply,
        e.toEquiv.apply_symm_apply, h]
    rw [e.toEquiv.apply_symm_apply, e.map_comp' hc]
    exact SmallAlgCat.comp_congr (e.toEquiv.apply_symm_apply y₁).symm
      (e.toEquiv.apply_symm_apply y₂).symm h _)
  map_leql_iff' {y₁ y₂} := by
    simpa [Equiv.apply_symm_apply] using
      (e.map_leql_iff' (a := e.toEquiv.symm y₁) (b := e.toEquiv.symm y₂)).symm
  map_leqr_iff' {y₁ y₂} := by
    simpa [Equiv.apply_symm_apply] using
      (e.map_leqr_iff' (a := e.toEquiv.symm y₁) (b := e.toEquiv.symm y₂)).symm
@[simp, grind =] lemma apply_invEquiv_apply (e : BiorderedEquiv C D) (b : D) :
    e (e.invEquiv b) = b := e.toEquiv.apply_symm_apply b
@[simp, grind =] lemma invEquiv_apply_apply (e : BiorderedEquiv C D) (a : C) :
    e.invEquiv (e a) = a := e.toEquiv.symm_apply_apply a
end BiorderedEquiv

/-- The large concrete category `BCCat` of biordered categories and biordered morphisms. -/
structure BCCat : Type (u + 1) where
  /-- Underlying biordered category carrier type. -/ carrier : Type u
  /-- Biordered category structure on `carrier`. -/ [str : BiorderedCat carrier]
attribute [instance] BCCat.str

namespace BCCat
/-- Coercion from `BCCat` to `Type u`. -/
instance instCoeSort : CoeSort BCCat.{u} (Type u) := ⟨BCCat.carrier⟩
attribute [coe] BCCat.carrier
/-- Bundle a type equipped with a `BiorderedCat` instance into an object of `BCCat`. -/
abbrev of (C : Type u) [BiorderedCat C] : BCCat.{u} := ⟨C⟩
@[simp] lemma coe_of (C : Type u) [BiorderedCat C] : (of C : Type u) = C := rfl
/-- Morphisms in `BCCat.{u}` wrapping `BiorderedHom`. -/
@[ext] structure Hom (C D : BCCat.{u}) : Type u where
  /-- Underlying biordered morphism. -/ hom' : BiorderedHom C D
/-- `Category` instance on `BCCat`. -/ instance instCategory : Category BCCat.{u} where
  Hom C D := Hom C D; id C := ⟨BiorderedHom.id C⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `BCCat`. -/
instance instConcreteCategory : ConcreteCategory BCCat.{u} (BiorderedHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract the underlying `BiorderedHom` from a morphism in `BCCat`. -/
abbrev Hom.hom {C D : BCCat.{u}} (f : Hom C D) : BiorderedHom C D :=
  ConcreteCategory.hom (C := BCCat.{u}) f
/-- Bundle a `BiorderedHom` as a morphism in `BCCat`. -/
abbrev ofHom {C D : Type u} [BiorderedCat C] [BiorderedCat D] (f : BiorderedHom C D) :
    of C ⟶ of D := ConcreteCategory.ofHom (C := BCCat.{u}) f
@[ext] lemma ext {C D : BCCat.{u}} {f g : C ⟶ D} (w : ∀ a : C, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {C D : BCCat.{u}} {f g : C ⟶ D} (hf : f.hom = g.hom) : f = g := Hom.ext hf
@[simp, grind =] lemma hom_id {C : BCCat.{u}} : (𝟙 C : C ⟶ C).hom = BiorderedHom.id C := rfl
@[simp, grind =] lemma hom_comp {C D E : BCCat.{u}} (f : C ⟶ D) (g : D ⟶ E) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma hom_ofHom {C D : Type u} [BiorderedCat C] [BiorderedCat D]
    (f : BiorderedHom C D) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_hom {C D : BCCat.{u}} (f : C ⟶ D) : ofHom f.hom = f := rfl
/-- Construct an isomorphism in `BCCat.{u}` from a `BiorderedEquiv`. -/
def isoMk {C D : BCCat.{u}} (e : BiorderedEquiv C D) : C ≅ D where
  hom := ⟨e.toBiorderedHom⟩; inv := ⟨e.invEquiv.toBiorderedHom⟩
  hom_inv_id := ext fun a ↦ e.invEquiv_apply_apply a
  inv_hom_id := ext fun b ↦ e.apply_invEquiv_apply b
@[simp, grind =] lemma isoMk_hom {C D : BCCat.{u}} (e : BiorderedEquiv C D) :
    (isoMk e).hom = ⟨e.toBiorderedHom⟩ := rfl
@[simp, grind =] lemma isoMk_inv {C D : BCCat.{u}} (e : BiorderedEquiv C D) :
    (isoMk e).inv = ⟨e.invEquiv.toBiorderedHom⟩ := rfl
end BCCat

/-- Type wrapper for the opposite biordered category of `C`. -/
@[ext] structure BiorderedOp (C : Type u) : Type u where
  /-- Construct an element of `BiorderedOp C`. -/ op ::
  /-- Extract the underlying element of `C`. -/ unop : C
/-- Opposite single-sorted small category on `BiorderedOp C`. -/
instance instSmallAlgCatBiorderedOp {C : Type u} [SmallAlgCat C] : SmallAlgCat (BiorderedOp C) where
  dom x := ⟨SmallAlgCat.ran x.unop⟩; ran x := ⟨SmallAlgCat.dom x.unop⟩
  comp x y h := ⟨SmallAlgCat.comp y.unop x.unop (congrArg BiorderedOp.unop h).symm⟩
  dom_comp _ := BiorderedOp.ext (SmallAlgCat.ran_comp _)
  ran_comp _ := BiorderedOp.ext (SmallAlgCat.dom_comp _)
  dom_dom x := BiorderedOp.ext (SmallAlgCat.ran_ran x.unop)
  ran_dom x := BiorderedOp.ext (SmallAlgCat.dom_ran x.unop)
  dom_ran x := BiorderedOp.ext (SmallAlgCat.ran_dom x.unop)
  ran_ran x := BiorderedOp.ext (SmallAlgCat.dom_dom x.unop)
  dom_comp_self x := BiorderedOp.ext (SmallAlgCat.comp_ran_self x.unop)
  comp_ran_self x := BiorderedOp.ext (SmallAlgCat.dom_comp_self x.unop)
  comp_assoc _ _ := BiorderedOp.ext (SmallAlgCat.comp_assoc _ _).symm

namespace BiorderedOp
@[simp] lemma unop_op {C : Type u} (a : C) : (op a).unop = a := rfl
@[simp] lemma op_unop {C : Type u} (x : BiorderedOp C) : op x.unop = x := rfl
/-- Convert an object of `BiorderedOp C` into an object of `C`. -/
def toObj {C : Type u} [SmallAlgCat C] (p : SmallAlgCat.Obj (BiorderedOp C)) : SmallAlgCat.Obj C :=
  ⟨p.1.unop, by
    have hp : SmallAlgCat.ran p.1.unop = p.1.unop :=
      congrArg BiorderedOp.unop (SmallAlgCat.Obj.dom_eq p)
    rw [← hp, SmallAlgCat.dom_ran]⟩
end BiorderedOp

/-- Left-ordered category structure on `BiorderedOp C` induced by a `RightOrderedCat C`. -/
instance instLeftOrderedCatBiorderedOp {C : Type u} [RightOrderedCat C] :
    LeftOrderedCat (BiorderedOp C) where
  leql x y := RightOrderedCat.leqr x.unop y.unop; leql_refl x := RightOrderedCat.leqr_refl x.unop
  leql_antisymm h₁ h₂ := BiorderedOp.ext (RightOrderedCat.leqr_antisymm h₁ h₂)
  leql_trans := RightOrderedCat.leqr_trans; dom_mono_left := RightOrderedCat.ran_mono_right
  ran_mono_left := RightOrderedCat.dom_mono_right
  comp_mono_left hab hcd _ _ := RightOrderedCat.comp_mono_right hcd hab _ _
  existsUnique_leftRestrict a p hpa := by
    obtain ⟨v, ⟨hva, hvr⟩, hvu⟩ :=
      RightOrderedCat.existsUnique_rightRestrict a.unop (BiorderedOp.toObj p) hpa
    exact ⟨⟨v⟩, ⟨hva, BiorderedOp.ext hvr⟩,
      fun u ⟨hua, hud⟩ ↦ BiorderedOp.ext (hvu u.unop ⟨hua, congrArg BiorderedOp.unop hud⟩)⟩
/-- Right-ordered category structure on `BiorderedOp C` induced by a `LeftOrderedCat C`. -/
instance instRightOrderedCatBiorderedOp {C : Type u} [LeftOrderedCat C] :
    RightOrderedCat (BiorderedOp C) where
  leqr x y := LeftOrderedCat.leql x.unop y.unop; leqr_refl x := LeftOrderedCat.leql_refl x.unop
  leqr_antisymm h₁ h₂ := BiorderedOp.ext (LeftOrderedCat.leql_antisymm h₁ h₂)
  leqr_trans := LeftOrderedCat.leql_trans; dom_mono_right := LeftOrderedCat.ran_mono_left
  ran_mono_right := LeftOrderedCat.dom_mono_left
  comp_mono_right hab hcd _ _ := LeftOrderedCat.comp_mono_left hcd hab _ _
  existsUnique_rightRestrict a q hqa := by
    obtain ⟨u, ⟨hua, hud⟩, huu⟩ :=
      LeftOrderedCat.existsUnique_leftRestrict a.unop (BiorderedOp.toObj q) hqa
    exact ⟨⟨u⟩, ⟨hua, BiorderedOp.ext hud⟩,
      fun v ⟨hva, hvr⟩ ↦ BiorderedOp.ext (huu v.unop ⟨hva, congrArg BiorderedOp.unop hvr⟩)⟩
/-- Opposite biordered category structure on `BiorderedOp C`. -/
instance instBiorderedCatBiorderedOp {C : Type u} [BiorderedCat C] :
    BiorderedCat (BiorderedOp C) where
  leql_obj_iff_leqr_obj p q :=
    (BiorderedCat.leql_obj_iff_leqr_obj (BiorderedOp.toObj p) (BiorderedOp.toObj q)).symm

namespace BCCat
/-- The duality endofunctor `BCCat.{u} ⥤ BCCat.{u}` sending `C` to `BiorderedOp C`. -/
def opFunctor : BCCat.{u} ⥤ BCCat.{u} where
  obj C := BCCat.of (BiorderedOp C)
  map {C D} f := BCCat.ofHom
    { toFun := fun x ↦ ⟨f.hom x.unop⟩
      map_dom := fun x ↦ BiorderedOp.ext (f.hom.map_ran' x.unop)
      map_ran := fun x ↦ BiorderedOp.ext (f.hom.map_dom' x.unop)
      map_comp := fun h ↦ BiorderedOp.ext (f.hom.map_comp_eq (congrArg BiorderedOp.unop h).symm _)
      map_leql := fun h ↦ f.hom.map_leqr' h
      map_leqr := fun h ↦ f.hom.map_leql' h }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
/-- The double-opposite biordered equivalence `(BiorderedOp (BiorderedOp C)) ≃ C`. -/
def opOpEquiv (C : Type u) [BiorderedCat C] : BiorderedEquiv (BiorderedOp (BiorderedOp C)) C where
  toFun x := x.unop.unop; invFun a := ⟨⟨a⟩⟩; left_inv _ := rfl; right_inv _ := rfl
  map_dom' _ := rfl; map_ran' _ := rfl; map_comp' _ := rfl
  map_leql_iff' := Iff.rfl; map_leqr_iff' := Iff.rfl
/-- Natural isomorphism `opFunctor ⋙ opFunctor ≅ 𝟭 BCCat`. -/
def opOpIso : opFunctor.{u} ⋙ opFunctor.{u} ≅ 𝟭 BCCat.{u} :=
  NatIso.ofComponents (fun C ↦ isoMk (opOpEquiv C)) fun _ ↦ by ext; rfl
end BCCat

/-! ### 4. Restriction characterization (`lem:BC`) and morphism criterion -/

namespace BiorderedCat
section OfRestrictions
variable {C : Type u} [SmallAlgCat C] [po : PartialOrder (SmallAlgCat.Obj C)]
/-- Construct a `BiorderedCat` from a partial order on `Obj C` and left/right restriction
operations satisfying (O1)–(O4) plus `lRes p q.1 h = p.1` and `rRes q.1 p h = p.1`. -/
@[instance_reducible]
def ofRestrictions
    (lRes : ∀ (p : SmallAlgCat.Obj C) (a : C), p ≤ SmallAlgCat.domObj a → C)
    (rRes : ∀ (a : C) (q : SmallAlgCat.Obj C), q ≤ SmallAlgCat.ranObj a → C)
    (hO1l : ∀ {p : SmallAlgCat.Obj C} {a : C} (h : p ≤ SmallAlgCat.domObj a),
      SmallAlgCat.dom (lRes p a h) = p.1 ∧
        SmallAlgCat.ranObj (lRes p a h) ≤ SmallAlgCat.ranObj a)
    (hO1r : ∀ {a : C} {q : SmallAlgCat.Obj C} (h : q ≤ SmallAlgCat.ranObj a),
      SmallAlgCat.ran (rRes a q h) = q.1 ∧
        SmallAlgCat.domObj (rRes a q h) ≤ SmallAlgCat.domObj a)
    (hO2l : ∀ a : C, lRes (SmallAlgCat.domObj a) a le_rfl = a)
    (hO2r : ∀ a : C, rRes a (SmallAlgCat.ranObj a) le_rfl = a)
    (hO3l : ∀ {p q : SmallAlgCat.Obj C} {a : C} (hpq : p ≤ q) (hqa : q ≤ SmallAlgCat.domObj a),
      lRes p (lRes q a hqa) (le_of_le_of_eq hpq (SmallAlgCat.Obj.ext (hO1l hqa).1).symm) =
        lRes p a (hpq.trans hqa))
    (hO3r : ∀ {a : C} {r s : SmallAlgCat.Obj C} (hrs : r ≤ s) (hsa : s ≤ SmallAlgCat.ranObj a),
      rRes (rRes a s hsa) r (le_of_le_of_eq hrs (SmallAlgCat.Obj.ext (hO1r hsa).1).symm) =
        rRes a r (hrs.trans hsa))
    (hO4l : ∀ {p : SmallAlgCat.Obj C} {a b : C} (hpa : p ≤ SmallAlgCat.domObj a)
      (hab : SmallAlgCat.ran a = SmallAlgCat.dom b),
      lRes p (SmallAlgCat.comp a b hab) (le_of_le_of_eq hpa (SmallAlgCat.domObj_comp hab).symm) =
        SmallAlgCat.comp (lRes p a hpa)
          (lRes (SmallAlgCat.ranObj (lRes p a hpa)) b
            (le_trans (hO1l hpa).2 (SmallAlgCat.Obj.ext hab).le))
          ((SmallAlgCat.ranObj_val (lRes p a hpa)).symm.trans
            (hO1l (le_trans (hO1l hpa).2 (SmallAlgCat.Obj.ext hab).le)).1.symm))
    (hO4r : ∀ {a b : C} {r : SmallAlgCat.Obj C} (hrb : r ≤ SmallAlgCat.ranObj b)
      (hab : SmallAlgCat.ran a = SmallAlgCat.dom b),
      rRes (SmallAlgCat.comp a b hab) r (le_of_le_of_eq hrb (SmallAlgCat.ranObj_comp hab).symm) =
        SmallAlgCat.comp
          (rRes a (SmallAlgCat.domObj (rRes b r hrb))
            (le_trans (hO1r hrb).2 (SmallAlgCat.Obj.ext hab.symm).le))
          (rRes b r hrb)
          ((hO1r (le_trans (hO1r hrb).2 (SmallAlgCat.Obj.ext hab.symm).le)).1.trans
            (SmallAlgCat.domObj_val (rRes b r hrb)).symm))
    (hO5l : ∀ {p q : SmallAlgCat.Obj C} (h : p ≤ SmallAlgCat.domObj q.1), lRes p q.1 h = p.1)
    (hO5r : ∀ {p q : SmallAlgCat.Obj C} (h : p ≤ SmallAlgCat.ranObj q.1), rRes q.1 p h = p.1) :
    BiorderedCat C :=
  let lCongr : ∀ {p q : SmallAlgCat.Obj C} {u v : C} (hpq : p = q) (huv : u = v)
      (h₁ : p ≤ SmallAlgCat.domObj u) (h₂ : q ≤ SmallAlgCat.domObj v),
      lRes p u h₁ = lRes q v h₂ := fun hpq huv _ _ ↦ by subst hpq huv; rfl
  let rCongr : ∀ {u v : C} {p q : SmallAlgCat.Obj C} (huv : u = v) (hpq : p = q)
      (h₁ : p ≤ SmallAlgCat.ranObj u) (h₂ : q ≤ SmallAlgCat.ranObj v),
      rRes u p h₁ = rRes v q h₂ := fun huv hpq _ _ ↦ by subst huv hpq; rfl
  { leql := fun a b ↦ ∃ h : SmallAlgCat.domObj a ≤ SmallAlgCat.domObj b,
      a = lRes (SmallAlgCat.domObj a) b h
    leql_refl := fun a ↦ ⟨le_rfl, (hO2l a).symm⟩
    leql_antisymm := fun {a b} ⟨h₁, ha⟩ ⟨h₂, _⟩ ↦ by
      rw [ha, lCongr (le_antisymm h₁ h₂) rfl h₁ le_rfl, hO2l]
    leql_trans := fun {a b c} ⟨h₁, ha⟩ ⟨h₂, hb⟩ ↦ ⟨h₁.trans h₂, ha.trans
      ((lCongr rfl hb _ (le_of_le_of_eq h₁ (SmallAlgCat.Obj.ext (hO1l h₂).1).symm)).trans
        (hO3l h₁ h₂))⟩
    dom_mono_left := fun {a b} ⟨h, _⟩ ↦ ⟨by simpa using h, ((lCongr (SmallAlgCat.domObj_dom a)
      rfl (by simpa using h) (by simpa using h)).trans
      (hO5l (q := SmallAlgCat.domObj b) (by simpa using h))).symm⟩
    ran_mono_left := fun {a b} ⟨h, ha⟩ ↦ by
      have hr : SmallAlgCat.ranObj a ≤ SmallAlgCat.ranObj b := by rw [ha]; exact (hO1l h).2
      exact ⟨by simpa using hr, ((lCongr (SmallAlgCat.domObj_ran a) rfl (by simpa using hr)
        (by simpa using hr)).trans (hO5l (q := SmallAlgCat.ranObj b) (by simpa using hr))).symm⟩
    comp_mono_left := fun {a b c d} ⟨h₁, ha⟩ ⟨h₂, hc⟩ hac hbd ↦ by
      have hle : SmallAlgCat.domObj (SmallAlgCat.comp a c hac) ≤
          SmallAlgCat.domObj (SmallAlgCat.comp b d hbd) := by simpa using h₁
      have hq : SmallAlgCat.ranObj (lRes (SmallAlgCat.domObj a) b h₁) = SmallAlgCat.domObj c :=
        (congrArg SmallAlgCat.ranObj ha).symm.trans (SmallAlgCat.Obj.ext hac)
      have hl1 := lCongr (SmallAlgCat.domObj_comp hac) rfl hle
        (le_of_le_of_eq h₁ (SmallAlgCat.domObj_comp hbd).symm)
      have hc2 := hc.trans (lCongr hq.symm rfl h₂
        (le_trans (hO1l h₁).2 (SmallAlgCat.Obj.ext hbd).le))
      exact ⟨hle, (SmallAlgCat.comp_congr ha hc2 hac _).trans ((hO4l h₁ hbd).symm.trans hl1.symm)⟩
    existsUnique_leftRestrict := fun a p ⟨hp, _⟩ ↦ by
      have hpa' : p ≤ SmallAlgCat.domObj a := by simpa using hp
      refine ⟨lRes p a hpa', ⟨⟨le_of_eq_of_le (SmallAlgCat.Obj.ext (hO1l hpa').1) hpa',
        (lCongr (SmallAlgCat.Obj.ext (hO1l hpa').1) rfl _ hpa').symm⟩, (hO1l hpa').1⟩, ?_⟩
      rintro u ⟨⟨_, hu⟩, hud⟩; exact hu.trans (lCongr (SmallAlgCat.Obj.ext hud) rfl _ hpa')
    leqr := fun a b ↦ ∃ h : SmallAlgCat.ranObj a ≤ SmallAlgCat.ranObj b,
      a = rRes b (SmallAlgCat.ranObj a) h
    leqr_refl := fun a ↦ ⟨le_rfl, (hO2r a).symm⟩
    leqr_antisymm := fun {a b} ⟨h₁, ha⟩ ⟨h₂, _⟩ ↦ by
      rw [ha, rCongr rfl (le_antisymm h₁ h₂) h₁ le_rfl, hO2r]
    leqr_trans := fun {a b c} ⟨h₁, ha⟩ ⟨h₂, hb⟩ ↦ ⟨h₁.trans h₂, ha.trans
      ((rCongr hb rfl _ (le_of_le_of_eq h₁ (SmallAlgCat.Obj.ext (hO1r h₂).1).symm)).trans
        (hO3r h₁ h₂))⟩
    dom_mono_right := fun {a b} ⟨h, ha⟩ ↦ by
      have hd : SmallAlgCat.domObj a ≤ SmallAlgCat.domObj b := by rw [ha]; exact (hO1r h).2
      exact ⟨by simpa using hd, ((rCongr rfl (SmallAlgCat.ranObj_dom a) (by simpa using hd)
        (by simpa using hd)).trans (hO5r (q := SmallAlgCat.domObj b) (by simpa using hd))).symm⟩
    ran_mono_right := fun {a b} ⟨h, _⟩ ↦ ⟨by simpa using h, ((rCongr rfl (SmallAlgCat.ranObj_ran a)
      (by simpa using h) (by simpa using h)).trans
      (hO5r (q := SmallAlgCat.ranObj b) (by simpa using h))).symm⟩
    comp_mono_right := fun {a b c d} ⟨h₁, ha⟩ ⟨h₂, hc⟩ hac hbd ↦ by
      have hre : SmallAlgCat.ranObj (SmallAlgCat.comp a c hac) ≤
          SmallAlgCat.ranObj (SmallAlgCat.comp b d hbd) := by simpa using h₂
      have hs : SmallAlgCat.domObj (rRes d (SmallAlgCat.ranObj c) h₂) = SmallAlgCat.ranObj a :=
        (congrArg SmallAlgCat.domObj hc).symm.trans (SmallAlgCat.Obj.ext hac.symm)
      have hr1 := rCongr rfl (SmallAlgCat.ranObj_comp hac) hre
        (le_of_le_of_eq h₂ (SmallAlgCat.ranObj_comp hbd).symm)
      have ha2 := ha.trans (rCongr rfl hs.symm h₁
        (le_trans (hO1r h₂).2 (SmallAlgCat.Obj.ext hbd.symm).le))
      exact ⟨hre, (SmallAlgCat.comp_congr ha2 hc hac _).trans ((hO4r h₂ hbd).symm.trans hr1.symm)⟩
    existsUnique_rightRestrict := fun a q ⟨hq, _⟩ ↦ by
      have hqa' : q ≤ SmallAlgCat.ranObj a := by simpa using hq
      refine ⟨rRes a q hqa', ⟨⟨le_of_eq_of_le (SmallAlgCat.Obj.ext (hO1r hqa').1) hqa',
        (rCongr rfl (SmallAlgCat.Obj.ext (hO1r hqa').1) _ hqa').symm⟩, (hO1r hqa').1⟩, ?_⟩
      rintro v ⟨⟨_, hv⟩, hvr⟩; exact hv.trans (rCongr rfl (SmallAlgCat.Obj.ext hvr) _ hqa')
    leql_obj_iff_leqr_obj := fun p q ↦
      ⟨fun ⟨h, _⟩ ↦ ⟨by simpa using h, by simpa using (hO5r (by simpa using h)).symm⟩,
       fun ⟨h, _⟩ ↦ ⟨by simpa using h, by simpa using (hO5l (by simpa using h)).symm⟩⟩ }
end OfRestrictions

section ConverseAndChar
variable {C : Type u} [BiorderedCat C]
/-- Every biordered category satisfies (O1)–(O4) for `leftRestrict` and `rightRestrict`. -/
theorem restrictions_O1_to_O4 :
    (∀ {p : SmallAlgCat.Obj C} {a : C} (h : p ≤ SmallAlgCat.domObj a),
      SmallAlgCat.dom (leftRestrict p a (obj_le_iff_leql.mp h)) = p.1 ∧
        SmallAlgCat.ranObj (leftRestrict p a (obj_le_iff_leql.mp h)) ≤ SmallAlgCat.ranObj a) ∧
    (∀ {a : C} {q : SmallAlgCat.Obj C} (h : q ≤ SmallAlgCat.ranObj a),
      SmallAlgCat.ran (rightRestrict a q (obj_le_iff_leqr.mp h)) = q.1 ∧
        SmallAlgCat.domObj (rightRestrict a q (obj_le_iff_leqr.mp h)) ≤ SmallAlgCat.domObj a) ∧
    (∀ a : C, leftRestrict (SmallAlgCat.domObj a) a (LeftOrderedCat.leql_refl _) = a) ∧
    (∀ a : C, rightRestrict a (SmallAlgCat.ranObj a) (RightOrderedCat.leqr_refl _) = a) ∧
    (∀ {p q : SmallAlgCat.Obj C} {a : C} (hpq : p ≤ q) (hqa : q ≤ SmallAlgCat.domObj a)
      (hpu : LeftOrderedCat.leql p.1 (SmallAlgCat.dom (leftRestrict q a (obj_le_iff_leql.mp hqa)))),
      leftRestrict p (leftRestrict q a (obj_le_iff_leql.mp hqa)) hpu =
        leftRestrict p a (obj_le_iff_leql.mp (hpq.trans hqa))) ∧
    (∀ {a : C} {r s : SmallAlgCat.Obj C} (hrs : r ≤ s) (hsa : s ≤ SmallAlgCat.ranObj a)
      (hrv : RightOrderedCat.leqr r.1
        (SmallAlgCat.ran (rightRestrict a s (obj_le_iff_leqr.mp hsa)))),
      rightRestrict (rightRestrict a s (obj_le_iff_leqr.mp hsa)) r hrv =
        rightRestrict a r (obj_le_iff_leqr.mp (hrs.trans hsa))) ∧
    (∀ {p : SmallAlgCat.Obj C} {a b : C} (hpa : p ≤ SmallAlgCat.domObj a)
      (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
      (hpab : LeftOrderedCat.leql p.1 (SmallAlgCat.dom (SmallAlgCat.comp a b hab)))
      (hqb : LeftOrderedCat.leql
        (SmallAlgCat.ranObj (leftRestrict p a (obj_le_iff_leql.mp hpa))).1 (SmallAlgCat.dom b)),
      leftRestrict p (SmallAlgCat.comp a b hab) hpab =
        SmallAlgCat.comp (leftRestrict p a (obj_le_iff_leql.mp hpa))
          (leftRestrict (SmallAlgCat.ranObj (leftRestrict p a (obj_le_iff_leql.mp hpa))) b hqb)
          (by rw [leftRestrict_dom hqb]; rfl)) ∧
    (∀ {a b : C} {r : SmallAlgCat.Obj C} (hrb : r ≤ SmallAlgCat.ranObj b)
      (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
      (hrab : RightOrderedCat.leqr r.1 (SmallAlgCat.ran (SmallAlgCat.comp a b hab)))
      (hsa : RightOrderedCat.leqr
        (SmallAlgCat.domObj (rightRestrict b r (obj_le_iff_leqr.mp hrb))).1 (SmallAlgCat.ran a)),
      rightRestrict (SmallAlgCat.comp a b hab) r hrab =
        SmallAlgCat.comp
          (rightRestrict a (SmallAlgCat.domObj (rightRestrict b r (obj_le_iff_leqr.mp hrb))) hsa)
          (rightRestrict b r (obj_le_iff_leqr.mp hrb)) (by rw [rightRestrict_ran hsa]; rfl)) :=
  ⟨fun _ ↦ ⟨leftRestrict_dom _, leftRestrict_ran_leql _⟩,
   fun _ ↦ ⟨rightRestrict_ran _, obj_le_iff_leqr.mpr (rightRestrict_dom_leqr _)⟩,
   fun a ↦ leftRestrict_self a _, fun a ↦ rightRestrict_self a _,
   fun _ hqa hpu ↦ leftRestrict_leftRestrict (obj_le_iff_leql.mp hqa) hpu _,
   fun _ hsa hrv ↦ rightRestrict_rightRestrict (obj_le_iff_leqr.mp hsa) hrv _,
   fun hpa hab hpab hqb ↦ leftRestrict_comp (obj_le_iff_leql.mp hpa) hab hqb hpab,
   fun hrb hab hrab hsa ↦ rightRestrict_comp (obj_le_iff_leqr.mp hrb) hab hsa hrab⟩
end ConverseAndChar
end BiorderedCat

section RestrictEquivAndMorphism
variable {C : Type u} {D : Type v} [BiorderedCat C] [BiorderedCat D]
/-- Three-way left-order characterization in a biordered category. -/
theorem leql_iff_leftRestrict {a b : C} :
    (LeftOrderedCat.leql a b ↔
      ∃ (p : SmallAlgCat.Obj C) (h : p ≤ SmallAlgCat.domObj b),
        a = leftRestrict p b (obj_le_iff_leql.mp h)) ∧
    (LeftOrderedCat.leql a b ↔
      ∃ h : SmallAlgCat.domObj a ≤ SmallAlgCat.domObj b,
        a = leftRestrict (SmallAlgCat.domObj a) b (obj_le_iff_leql.mp h)) :=
  ⟨⟨fun hab ↦ ⟨SmallAlgCat.domObj a, LeftOrderedCat.dom_mono_left hab,
    leftRestrict_unique _ hab rfl⟩, fun ⟨_, _, ha⟩ ↦ ha ▸ leftRestrict_leql _⟩,
   ⟨fun hab ↦ ⟨LeftOrderedCat.dom_mono_left hab, leftRestrict_unique _ hab rfl⟩,
    fun ⟨_, ha⟩ ↦ ha ▸ leftRestrict_leql _⟩⟩
/-- Three-way right-order characterization in a biordered category. -/
theorem leqr_iff_rightRestrict {a b : C} :
    (RightOrderedCat.leqr a b ↔
      ∃ (q : SmallAlgCat.Obj C) (h : q ≤ SmallAlgCat.ranObj b),
        a = rightRestrict b q (obj_le_iff_leqr.mp h)) ∧
    (RightOrderedCat.leqr a b ↔
      ∃ h : SmallAlgCat.ranObj a ≤ SmallAlgCat.ranObj b,
        a = rightRestrict b (SmallAlgCat.ranObj a) (obj_le_iff_leqr.mp h)) :=
  ⟨⟨fun hab ↦ ⟨SmallAlgCat.ranObj a,
    obj_le_iff_leqr.mpr (RightOrderedCat.ran_mono_right hab), rightRestrict_unique _ hab rfl⟩,
    fun ⟨_, _, ha⟩ ↦ ha ▸ rightRestrict_leqr _⟩,
   ⟨fun hab ↦ ⟨obj_le_iff_leqr.mpr (RightOrderedCat.ran_mono_right hab),
      rightRestrict_unique _ hab rfl⟩, fun ⟨_, ha⟩ ↦ ha ▸ rightRestrict_leqr _⟩⟩
/-- A functor between biordered categories is a biordered morphism iff it preserves the object
order and both left and right restrictions. -/
theorem biorderedHom_iff_preserves_restrict (f : SmallAlgCat.Functor C D) :
    ((∀ {a b : C}, LeftOrderedCat.leql a b → LeftOrderedCat.leql (f a) (f b)) ∧
     (∀ {a b : C}, RightOrderedCat.leqr a b → RightOrderedCat.leqr (f a) (f b))) ↔
    ((∀ {p q : SmallAlgCat.Obj C}, p ≤ q → f.vMap p ≤ f.vMap q) ∧
     (∀ (p : SmallAlgCat.Obj C) (a : C) (hpa : p ≤ SmallAlgCat.domObj a)
        (hfpa : f.vMap p ≤ SmallAlgCat.domObj (f a)),
        f (leftRestrict p a (obj_le_iff_leql.mp hpa)) =
          leftRestrict (f.vMap p) (f a) (obj_le_iff_leql.mp hfpa)) ∧
     (∀ (a : C) (q : SmallAlgCat.Obj C) (hqa : q ≤ SmallAlgCat.ranObj a)
        (hfqa : f.vMap q ≤ SmallAlgCat.ranObj (f a)),
        f (rightRestrict a q (obj_le_iff_leqr.mp hqa)) =
          rightRestrict (f a) (f.vMap q) (obj_le_iff_leqr.mp hfqa))) :=
  ⟨fun ⟨hl, hr⟩ ↦ ⟨fun hpq ↦ hl hpq,
    fun p a hpa hfpa ↦ leftRestrict_unique (obj_le_iff_leql.mp hfpa) (hl (leftRestrict_leql _))
      (by rw [← f.map_dom', leftRestrict_dom (obj_le_iff_leql.mp hpa)]; rfl),
    fun a q hqa hfqa ↦ rightRestrict_unique (obj_le_iff_leqr.mp hfqa) (hr (rightRestrict_leqr _))
      (by rw [← f.map_ran', rightRestrict_ran (obj_le_iff_leqr.mp hqa)]; rfl)⟩,
   fun ⟨hv, hl, hr⟩ ↦ ⟨fun {a b} hab ↦ by
      obtain ⟨hpa, ha⟩ := leql_iff_leftRestrict.2.mp hab
      rw [ha, hl (SmallAlgCat.domObj a) b hpa (by rw [← f.vMap_domObj]; exact hv hpa)]
      exact leftRestrict_leql _,
    fun {a b} hab ↦ by
      obtain ⟨hqa, ha⟩ := leqr_iff_rightRestrict.2.mp hab
      rw [ha, hr b (SmallAlgCat.ranObj a) hqa (by rw [← f.vMap_ranObj]; exact hv hqa)]
      exact rightRestrict_leqr _⟩⟩
end RestrictEquivAndMorphism

/-! ### 5. Down-set maps `vtMap` and `vdMap` -/

section VtVd
variable {C : Type u} [BiorderedCat C]
/-- The map $\theta_a : \mathbf{d}(a)^\downarrow \to \mathbf{r}(a)^\downarrow$ sending
$p \le \mathbf{d}(a)$ to $\mathbf{r}({}_p\downharpoonleft a)$. -/
noncomputable def vtMap (a : C) :
    Set.Iic (SmallAlgCat.domObj a) → Set.Iic (SmallAlgCat.ranObj a) :=
  fun p ↦ ⟨SmallAlgCat.ranObj (leftRestrict p.1 a (obj_le_iff_leql.mp p.2)),
    leftRestrict_ran_leql (obj_le_iff_leql.mp p.2)⟩
/-- The map $\delta_a : \mathbf{r}(a)^\downarrow \to \mathbf{d}(a)^\downarrow$ sending
$q \le \mathbf{r}(a)$ to $\mathbf{d}(a\downharpoonright_q)$. -/
noncomputable def vdMap (a : C) :
    Set.Iic (SmallAlgCat.ranObj a) → Set.Iic (SmallAlgCat.domObj a) :=
  fun q ↦ ⟨SmallAlgCat.domObj (rightRestrict a q.1 (obj_le_iff_leqr.mp q.2)),
    obj_le_iff_leqr.mpr (rightRestrict_dom_leqr (obj_le_iff_leqr.mp q.2))⟩
@[simp, grind =] lemma vtMap_val (a : C) (p : Set.Iic (SmallAlgCat.domObj a)) :
    (vtMap a p).1 = SmallAlgCat.ranObj (leftRestrict p.1 a (obj_le_iff_leql.mp p.2)) := rfl
@[simp, grind =] lemma vdMap_val (a : C) (q : Set.Iic (SmallAlgCat.ranObj a)) :
    (vdMap a q).1 = SmallAlgCat.domObj (rightRestrict a q.1 (obj_le_iff_leqr.mp q.2)) := rfl
/-- `vtMap a` is monotone on the down-set of `domObj a`. -/
lemma vtMap_mono (a : C) : Monotone (vtMap a) := by
  intro s p hsp
  have hpu : LeftOrderedCat.leql s.1.1
      (SmallAlgCat.dom (leftRestrict p.1 a (obj_le_iff_leql.mp p.2))) :=
    (leftRestrict_dom (obj_le_iff_leql.mp p.2)).symm ▸ obj_le_iff_leql.mp hsp
  rw [vtMap, vtMap]; exact LeftOrderedCat.ran_mono_left (by
    rw [← leftRestrict_leftRestrict (obj_le_iff_leql.mp p.2) hpu (obj_le_iff_leql.mp s.2)]
    exact leftRestrict_leql _)
/-- `vdMap a` is monotone on the down-set of `ranObj a`. -/
lemma vdMap_mono (a : C) : Monotone (vdMap a) := by
  intro t q htq
  have hrv : RightOrderedCat.leqr t.1.1
      (SmallAlgCat.ran (rightRestrict a q.1 (obj_le_iff_leqr.mp q.2))) :=
    (rightRestrict_ran (obj_le_iff_leqr.mp q.2)).symm ▸ obj_le_iff_leqr.mp htq
  rw [vdMap, vdMap]; exact obj_le_iff_leqr.mpr (RightOrderedCat.dom_mono_right (by
    rw [← rightRestrict_rightRestrict (obj_le_iff_leqr.mp q.2) hrv (obj_le_iff_leqr.mp t.2)]
    exact rightRestrict_leqr _))
/-- Compatibility of `vtMap` with left restriction. -/
theorem vtMap_leftRestrict (a : C) {p s : SmallAlgCat.Obj C}
    (hpa : p ≤ SmallAlgCat.domObj a) (hsp : s ≤ p) :
    (vtMap (leftRestrict p a (obj_le_iff_leql.mp hpa))
        ⟨s, Set.mem_Iic.mpr (le_of_le_of_eq hsp (leftRestrict_domObj _).symm)⟩).1 =
      (vtMap a ⟨s, hsp.trans hpa⟩).1 := by
  simp only [vtMap_val]; congr 1; exact leftRestrict_leftRestrict (obj_le_iff_leql.mp hpa) _ _
/-- Compatibility of `vdMap` with right restriction. -/
theorem vdMap_rightRestrict (a : C) {q t : SmallAlgCat.Obj C}
    (hqa : q ≤ SmallAlgCat.ranObj a) (htq : t ≤ q) :
    (vdMap (rightRestrict a q (obj_le_iff_leqr.mp hqa))
        ⟨t, Set.mem_Iic.mpr (le_of_le_of_eq htq (rightRestrict_ranObj _).symm)⟩).1 =
      (vdMap a ⟨t, htq.trans hqa⟩).1 := by
  simp only [vdMap_val]; congr 1; exact rightRestrict_rightRestrict (obj_le_iff_leqr.mp hqa) _ _
end VtVd

/-! ### 6. `$v$-congruences`, biordered congruences, and quotient biordered categories -/

/-- A $v$-congruence on a single-sorted small category `C`: an equivalence relation preserving
`dom`, `ran`, and left/right composition. -/
class IsVCongruence {C : Type u} [SmallAlgCat C] (r : C → C → Prop) : Prop where
  /-- `r` is an equivalence relation. -/ equiv : Equivalence r
  /-- Related morphisms have equal domains. -/
  dom_eq : ∀ {a b : C}, r a b → SmallAlgCat.dom a = SmallAlgCat.dom b
  /-- Related morphisms have equal ranges. -/
  ran_eq : ∀ {a b : C}, r a b → SmallAlgCat.ran a = SmallAlgCat.ran b
  /-- Congruence under left multiplication. -/
  comp_left : ∀ {a b u : C}, r a b →
    ∀ (hua : SmallAlgCat.ran u = SmallAlgCat.dom a)
      (hub : SmallAlgCat.ran u = SmallAlgCat.dom b),
    r (SmallAlgCat.comp u a hua) (SmallAlgCat.comp u b hub)
  /-- Congruence under right multiplication. -/
  comp_right : ∀ {a b v : C}, r a b →
    ∀ (hav : SmallAlgCat.ran a = SmallAlgCat.dom v)
      (hbv : SmallAlgCat.ran b = SmallAlgCat.dom v),
    r (SmallAlgCat.comp a v hav) (SmallAlgCat.comp b v hbv)

namespace IsVCongruence
/-- The `Setoid C` associated to a $v$-congruence `r`. -/
def setoid {C : Type u} [SmallAlgCat C] (r : C → C → Prop) [hr : IsVCongruence r] : Setoid C :=
  ⟨r, hr.equiv⟩
/-- Congruence for simultaneous two-sided composition under a $v$-congruence. -/
lemma comp_congr {C : Type u} [SmallAlgCat C] {r : C → C → Prop} [hr : IsVCongruence r]
    {a b c d : C} (hab : r a b) (hcd : r c d) (hac : SmallAlgCat.ran a = SmallAlgCat.dom c)
    (hbd : SmallAlgCat.ran b = SmallAlgCat.dom d) :
    r (SmallAlgCat.comp a c hac) (SmallAlgCat.comp b d hbd) :=
  hr.equiv.trans (hr.comp_right hab hac (by rw [← hr.ran_eq hab, hac])) (hr.comp_left hcd _ hbd)
/-- Related objects under a $v$-congruence are equal. -/
lemma eq_of_rel_obj {C : Type u} [SmallAlgCat C] {r : C → C → Prop} [hr : IsVCongruence r]
    {p q : C} (hp : SmallAlgCat.dom p = p) (hq : SmallAlgCat.dom q = q) (h : r p q) :
    p = q := by rw [← hp, ← hq, hr.dom_eq h]
end IsVCongruence

/-- A biordered congruence on a biordered category `C`: a $v$-congruence compatible with both
left and right restrictions. -/
class IsBiorderedCongruence {C : Type u} [BiorderedCat C] (r : C → C → Prop) : Prop
    extends IsVCongruence r where
  /-- Compatibility with left restrictions. -/
  leftRestrict_compat : ∀ {a b : C} (hr : r a b) (p : SmallAlgCat.Obj C)
    (hpa : LeftOrderedCat.leql p.1 (SmallAlgCat.dom a)),
    r (leftRestrict p a hpa) (leftRestrict p b (IsVCongruence.dom_eq hr ▸ hpa))
  /-- Compatibility with right restrictions. -/
  rightRestrict_compat : ∀ {a b : C} (hr : r a b) (q : SmallAlgCat.Obj C)
    (hqa : RightOrderedCat.leqr q.1 (SmallAlgCat.ran a)),
    r (rightRestrict a q hqa) (rightRestrict b q (IsVCongruence.ran_eq hr ▸ hqa))
/-- The quotient carrier type of a biordered category modulo a biordered congruence `r`. -/
abbrev QuotientBiorderedCat {C : Type u} [BiorderedCat C] (r : C → C → Prop)
    [IsBiorderedCongruence r] : Type u := Quotient (IsVCongruence.setoid r)

namespace QuotientBiordered
variable {C : Type u} [BiorderedCat C] (r : C → C → Prop) [hr : IsBiorderedCongruence r]
/-- Canonical quotient map `C → QuotientBiorderedCat r`. -/
abbrev mk (a : C) : QuotientBiorderedCat r := Quotient.mk (IsVCongruence.setoid r) a
/-- Soundness for `QuotientBiordered.mk r`. -/
lemma qsound {a b : C} (h : r a b) : mk r a = mk r b :=
  @Quotient.sound C (IsVCongruence.setoid r) a b h
/-- Exactness for `QuotientBiordered.mk r`. -/
lemma qexact {a b : C} (h : mk r a = mk r b) : r a b :=
  @Quotient.exact C (IsVCongruence.setoid r) a b h
/-- Representative property `r (Quotient.out (mk r a)) a`. -/
lemma mk_out (a : C) : r (Quotient.out (mk r a)) a :=
  @Quotient.mk_out C (IsVCongruence.setoid r) a
/-- Representative identity `mk r (Quotient.out α) = α`. -/
lemma out_eq (α : QuotientBiorderedCat r) : mk r (Quotient.out α) = α :=
  @Quotient.out_eq C (IsVCongruence.setoid r) α
/-- Domain operation on `QuotientBiorderedCat r`. -/
def dom (α : QuotientBiorderedCat r) : QuotientBiorderedCat r :=
  Quotient.liftOn α (fun a ↦ mk r (SmallAlgCat.dom a))
    (fun _ _ (hab : r _ _) ↦
      qsound r (by rw [IsVCongruence.dom_eq (r := r) hab]; exact hr.equiv.refl _))
/-- Range operation on `QuotientBiorderedCat r`. -/
def ran (α : QuotientBiorderedCat r) : QuotientBiorderedCat r :=
  Quotient.liftOn α (fun a ↦ mk r (SmallAlgCat.ran a))
    (fun _ _ (hab : r _ _) ↦
      qsound r (by rw [IsVCongruence.ran_eq (r := r) hab]; exact hr.equiv.refl _))
@[simp] lemma dom_mk (a : C) : dom r (mk r a) = mk r (SmallAlgCat.dom a) := rfl
@[simp] lemma ran_mk (a : C) : ran r (mk r a) = mk r (SmallAlgCat.ran a) := rfl
/-- Composability in `QuotientBiorderedCat r` reflects into `C` on representatives. -/
lemma ran_mk_eq_dom_mk {a b : C} (h : ran r (mk r a) = dom r (mk r b)) :
    SmallAlgCat.ran a = SmallAlgCat.dom b :=
  IsVCongruence.eq_of_rel_obj (SmallAlgCat.dom_ran a) (SmallAlgCat.dom_dom b) (qexact r h)
/-- Composability in `QuotientBiorderedCat r` reflects onto `Quotient.out`. -/
lemma ran_out_eq_dom_out {α β : QuotientBiorderedCat r} (h : ran r α = dom r β) :
    SmallAlgCat.ran (Quotient.out α) = SmallAlgCat.dom (Quotient.out β) := by
  have h1 : ran r α = mk r (SmallAlgCat.ran (Quotient.out α)) := by
    conv_lhs => rw [← out_eq r α, ran_mk]
  have h2 : dom r β = mk r (SmallAlgCat.dom (Quotient.out β)) := by
    conv_lhs => rw [← out_eq r β, dom_mk]
  rw [h1, h2] at h; exact ran_mk_eq_dom_mk r h
/-- Composition on `QuotientBiorderedCat r`. -/
noncomputable def comp (α β : QuotientBiorderedCat r)
    (h : ran r α = dom r β) : QuotientBiorderedCat r :=
  mk r (SmallAlgCat.comp (Quotient.out α) (Quotient.out β) (ran_out_eq_dom_out r h))
/-- Quotient composition on arbitrary representatives. -/
lemma comp_eq_mk {α β : QuotientBiorderedCat r} {a b : C}
    (ha : mk r a = α) (hb : mk r b = β) (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
    {h : ran r α = dom r β} :
    comp r α β h = mk r (SmallAlgCat.comp a b hab) :=
  qsound r (IsVCongruence.comp_congr (qexact r ((out_eq r α).trans ha.symm))
    (qexact r ((out_eq r β).trans hb.symm)) _ hab)
/-- Single-sorted small category structure on `QuotientBiorderedCat r`. -/
noncomputable instance instSmallAlgCat : SmallAlgCat (QuotientBiorderedCat r) where
  dom := dom r; ran := ran r; comp := comp r
  dom_comp {α β} h := by
    induction α using Quotient.inductionOn with | _ a =>
    induction β using Quotient.inductionOn with | _ b =>
    rw [comp_eq_mk r rfl rfl (ran_mk_eq_dom_mk r h)]
    exact qsound r (by rw [SmallAlgCat.dom_comp]; exact hr.equiv.refl _)
  ran_comp {α β} h := by
    induction α using Quotient.inductionOn with | _ a =>
    induction β using Quotient.inductionOn with | _ b =>
    rw [comp_eq_mk r rfl rfl (ran_mk_eq_dom_mk r h)]
    exact qsound r (by rw [SmallAlgCat.ran_comp]; exact hr.equiv.refl _)
  dom_dom α := Quotient.inductionOn α fun a ↦
    qsound r (by rw [SmallAlgCat.dom_dom]; exact hr.equiv.refl _)
  ran_dom α := Quotient.inductionOn α fun a ↦
    qsound r (by rw [SmallAlgCat.ran_dom]; exact hr.equiv.refl _)
  dom_ran α := Quotient.inductionOn α fun a ↦
    qsound r (by rw [SmallAlgCat.dom_ran]; exact hr.equiv.refl _)
  ran_ran α := Quotient.inductionOn α fun a ↦
    qsound r (by rw [SmallAlgCat.ran_ran]; exact hr.equiv.refl _)
  dom_comp_self α := Quotient.inductionOn α fun a ↦
    (comp_eq_mk r rfl rfl (SmallAlgCat.ran_dom a)).trans (by rw [SmallAlgCat.dom_comp_self])
  comp_ran_self α := Quotient.inductionOn α fun a ↦
    (comp_eq_mk r rfl rfl (SmallAlgCat.dom_ran a).symm).trans (by rw [SmallAlgCat.comp_ran_self])
  comp_assoc {α β γ} h1 h2 := by
    induction α using Quotient.inductionOn with | _ a =>
    induction β using Quotient.inductionOn with | _ b =>
    induction γ using Quotient.inductionOn with | _ c =>
    have hab := ran_mk_eq_dom_mk r h1; have hbc := ran_mk_eq_dom_mk r h2
    have h1' : comp r (mk r a) (mk r b) h1 = mk r (SmallAlgCat.comp a b hab) :=
      comp_eq_mk r rfl rfl hab
    have h2' : comp r (mk r b) (mk r c) h2 = mk r (SmallAlgCat.comp b c hbc) :=
      comp_eq_mk r rfl rfl hbc
    have hL := comp_eq_mk r h1'.symm rfl ((SmallAlgCat.ran_comp hab).trans hbc)
      (h := by rw [h1', ran_mk, SmallAlgCat.ran_comp hab]; exact h2)
    have hR := comp_eq_mk r rfl h2'.symm (hab.trans (SmallAlgCat.dom_comp hbc).symm)
      (h := by rw [h2', dom_mk, SmallAlgCat.dom_comp hbc]; exact h1)
    exact hL.trans ((qsound r
      (by rw [SmallAlgCat.comp_assoc hab hbc]; exact hr.equiv.refl _)).trans hR.symm)
/-- Quotient left order relation. -/
def leqlRel (α β : QuotientBiorderedCat r) : Prop :=
  ∃ a' b', mk r a' = α ∧ mk r b' = β ∧ LeftOrderedCat.leql a' b'
/-- Quotient right order relation. -/
def leqrRel (α β : QuotientBiorderedCat r) : Prop :=
  ∃ a' b', mk r a' = α ∧ mk r b' = β ∧ RightOrderedCat.leqr a' b'
/-- Domain representative relation for a quotient object. -/
lemma rel_dom_of_mk_obj {P : SmallAlgCat.Obj (QuotientBiorderedCat r)} {p' : C}
    (hp' : mk r p' = P.1) : r (SmallAlgCat.dom p') p' :=
  qexact r (by rw [← dom_mk, hp']; exact P.2)
/-- Antisymmetry of `leqlRel`. -/
lemma leqlRel_antisymm {α β : QuotientBiorderedCat r}
    (h₁ : leqlRel r α β) (h₂ : leqlRel r β α) : α = β := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁⟩; rcases h₂ with ⟨b₂, a₂, hb₂, ha₂, hba₂⟩
  have ha := IsVCongruence.dom_eq (qexact r (ha₁.trans ha₂.symm))
  have hb := IsVCongruence.dom_eq (qexact r (hb₁.trans hb₂.symm))
  have hdom : SmallAlgCat.domObj a₁ = SmallAlgCat.domObj b₁ := by
    apply SmallAlgCat.Obj.ext; apply LeftOrderedCat.leql_antisymm
    · exact LeftOrderedCat.dom_mono_left hab₁
    · change LeftOrderedCat.leql (SmallAlgCat.dom b₁) (SmallAlgCat.dom a₁)
      rw [ha, hb]; exact LeftOrderedCat.dom_mono_left hba₂
  obtain ⟨_, ha1⟩ := leql_iff_leftRestrict.2.mp hab₁
  have hcon : ∀ {p q : SmallAlgCat.Obj C} (hpq : p = q) (h₁ : _) (h₂ : _),
      leftRestrict p b₁ h₁ = leftRestrict q b₁ h₂ := fun hpq _ _ ↦ by subst hpq; rfl
  rw [← ha₁, ← hb₁, ha1.trans ((hcon hdom _ (LeftOrderedCat.leql_refl _)).trans
    (leftRestrict_self b₁ _))]
/-- Transitivity of `leqlRel`. -/
lemma leqlRel_trans {α β γ : QuotientBiorderedCat r}
    (h₁ : leqlRel r α β) (h₂ : leqlRel r β γ) : leqlRel r α γ := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁⟩; rcases h₂ with ⟨b₂, c₂, hb₂, hc₂, hbc₂⟩
  have hb := qexact r (hb₁.trans hb₂.symm)
  have hpb₁ : LeftOrderedCat.leql (SmallAlgCat.domObj a₁).1 (SmallAlgCat.dom b₁) :=
    LeftOrderedCat.dom_mono_left hab₁
  have hcompat := hr.leftRestrict_compat hb (SmallAlgCat.domObj a₁) hpb₁
  rw [← leftRestrict_unique hpb₁ hab₁ rfl] at hcompat
  exact ⟨leftRestrict (SmallAlgCat.domObj a₁) b₂ (IsVCongruence.dom_eq hb ▸ hpb₁), c₂,
    (qsound r hcompat).symm.trans ha₁, hc₂, LeftOrderedCat.leql_trans (leftRestrict_leql _) hbc₂⟩
/-- Existence and uniqueness of left restrictions in `QuotientBiorderedCat r`. -/
lemma existsUnique_leftRestrict_rel (α : QuotientBiorderedCat r)
    (P : SmallAlgCat.Obj (QuotientBiorderedCat r)) (hPα : leqlRel r P.1 (SmallAlgCat.dom α)) :
    ∃! u : QuotientBiorderedCat r, leqlRel r u α ∧ SmallAlgCat.dom u = P.1 := by
  rcases hPα with ⟨p', d', hp', hd', hpd'⟩
  have hpdom := rel_dom_of_mk_obj r hp'
  have hda : SmallAlgCat.dom d' = SmallAlgCat.dom (Quotient.out α) := by
    have h1 : dom r α = mk r (SmallAlgCat.dom (Quotient.out α)) := by
      conv_lhs => rw [← out_eq r α, dom_mk]
    rw [← SmallAlgCat.dom_dom (Quotient.out α)]
    exact IsVCongruence.dom_eq (qexact r (hd'.trans h1))
  have hpa : LeftOrderedCat.leql (SmallAlgCat.domObj p').1 (SmallAlgCat.dom (Quotient.out α)) := by
    rw [SmallAlgCat.domObj_val, ← hda]; exact LeftOrderedCat.dom_mono_left hpd'
  refine ⟨mk r (leftRestrict (SmallAlgCat.domObj p') (Quotient.out α) hpa),
    ⟨⟨leftRestrict (SmallAlgCat.domObj p') (Quotient.out α) hpa, Quotient.out α, rfl,
      out_eq r α, leftRestrict_leql hpa⟩,
     by change dom r (mk r _) = P.1; rw [dom_mk, leftRestrict_dom]
        exact (qsound r hpdom).trans hp'⟩, ?_⟩
  rintro υ ⟨⟨u', a', hu', ha', hua'⟩, hud⟩
  have haa := qexact r (ha'.trans (out_eq r α).symm)
  have hud' : SmallAlgCat.dom u' = (SmallAlgCat.domObj p').1 := by
    have hru : r (SmallAlgCat.dom u') p' :=
      qexact r (by change dom r (mk r u') = mk r p'; rw [hu', hp']; exact hud)
    rw [SmallAlgCat.domObj_val, ← SmallAlgCat.dom_dom u', IsVCongruence.dom_eq hru]
  rw [← hu', leftRestrict_unique (IsVCongruence.dom_eq haa ▸ hpa) hua' hud']
  exact qsound r (hr.leftRestrict_compat haa (SmallAlgCat.domObj p') _)
/-- Antisymmetry of `leqrRel`. -/
lemma leqrRel_antisymm {α β : QuotientBiorderedCat r}
    (h₁ : leqrRel r α β) (h₂ : leqrRel r β α) : α = β := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁⟩; rcases h₂ with ⟨b₂, a₂, hb₂, ha₂, hba₂⟩
  have ha := IsVCongruence.ran_eq (qexact r (ha₁.trans ha₂.symm))
  have hb := IsVCongruence.ran_eq (qexact r (hb₁.trans hb₂.symm))
  have hran : SmallAlgCat.ranObj a₁ = SmallAlgCat.ranObj b₁ := by
    apply SmallAlgCat.Obj.ext; apply RightOrderedCat.leqr_antisymm
    · exact RightOrderedCat.ran_mono_right hab₁
    · change RightOrderedCat.leqr (SmallAlgCat.ran b₁) (SmallAlgCat.ran a₁)
      rw [ha, hb]; exact RightOrderedCat.ran_mono_right hba₂
  obtain ⟨_, ha1⟩ := leqr_iff_rightRestrict.2.mp hab₁
  have hcon : ∀ {p q : SmallAlgCat.Obj C} (hpq : p = q) (h₁ : _) (h₂ : _),
      rightRestrict b₁ p h₁ = rightRestrict b₁ q h₂ := fun hpq _ _ ↦ by subst hpq; rfl
  rw [← ha₁, ← hb₁, ha1.trans ((hcon hran _ (RightOrderedCat.leqr_refl _)).trans
    (rightRestrict_self b₁ _))]
/-- Transitivity of `leqrRel`. -/
lemma leqrRel_trans {α β γ : QuotientBiorderedCat r}
    (h₁ : leqrRel r α β) (h₂ : leqrRel r β γ) : leqrRel r α γ := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁⟩; rcases h₂ with ⟨b₂, c₂, hb₂, hc₂, hbc₂⟩
  have hb := qexact r (hb₁.trans hb₂.symm)
  have hqb₁ : RightOrderedCat.leqr (SmallAlgCat.ranObj a₁).1 (SmallAlgCat.ran b₁) :=
    RightOrderedCat.ran_mono_right hab₁
  have hcompat := hr.rightRestrict_compat hb (SmallAlgCat.ranObj a₁) hqb₁
  rw [← rightRestrict_unique hqb₁ hab₁ rfl] at hcompat
  exact ⟨rightRestrict b₂ (SmallAlgCat.ranObj a₁) (IsVCongruence.ran_eq hb ▸ hqb₁), c₂,
    (qsound r hcompat).symm.trans ha₁, hc₂, RightOrderedCat.leqr_trans (rightRestrict_leqr _) hbc₂⟩
/-- Existence and uniqueness of right restrictions in `QuotientBiorderedCat r`. -/
lemma existsUnique_rightRestrict_rel (α : QuotientBiorderedCat r)
    (Q : SmallAlgCat.Obj (QuotientBiorderedCat r)) (hQα : leqrRel r Q.1 (SmallAlgCat.ran α)) :
    ∃! v : QuotientBiorderedCat r, leqrRel r v α ∧ SmallAlgCat.ran v = Q.1 := by
  rcases hQα with ⟨q', d', hq', hd', hqd'⟩
  have hqdom := rel_dom_of_mk_obj r hq'
  have hda : SmallAlgCat.ran d' = SmallAlgCat.ran (Quotient.out α) := by
    have h1 : ran r α = mk r (SmallAlgCat.ran (Quotient.out α)) := by
      conv_lhs => rw [← out_eq r α, ran_mk]
    rw [← SmallAlgCat.ran_ran (Quotient.out α)]
    exact IsVCongruence.ran_eq (qexact r (hd'.trans h1))
  have hqa : RightOrderedCat.leqr (SmallAlgCat.domObj q').1 (SmallAlgCat.ran (Quotient.out α)) := by
    rw [SmallAlgCat.domObj_val, ← hda, ← SmallAlgCat.ran_dom q', IsVCongruence.ran_eq hqdom]
    exact RightOrderedCat.ran_mono_right hqd'
  refine ⟨mk r (rightRestrict (Quotient.out α) (SmallAlgCat.domObj q') hqa),
    ⟨⟨rightRestrict (Quotient.out α) (SmallAlgCat.domObj q') hqa, Quotient.out α, rfl,
      out_eq r α, rightRestrict_leqr hqa⟩,
     by change ran r (mk r _) = Q.1; rw [ran_mk, rightRestrict_ran, SmallAlgCat.domObj_val]
        exact (qsound r hqdom).trans hq'⟩, ?_⟩
  rintro υ ⟨⟨v', a', hv', ha', hva'⟩, hvr⟩
  have haa := qexact r (ha'.trans (out_eq r α).symm)
  have hvr' : SmallAlgCat.ran v' = (SmallAlgCat.domObj q').1 := by
    have hrv : r (SmallAlgCat.ran v') q' :=
      qexact r (by change ran r (mk r v') = mk r q'; rw [hv', hq']; exact hvr)
    rw [SmallAlgCat.domObj_val, ← SmallAlgCat.dom_ran v', IsVCongruence.dom_eq hrv]
  rw [← hv', rightRestrict_unique (IsVCongruence.ran_eq haa ▸ hqa) hva' hvr']
  exact qsound r (hr.rightRestrict_compat haa (SmallAlgCat.domObj q') _)
end QuotientBiordered

/-- Quotient biordered category structure on `QuotientBiorderedCat r`. -/
noncomputable instance instBiorderedCatQuotient {C : Type u} [BiorderedCat C]
    (r : C → C → Prop) [hr : IsBiorderedCongruence r] :
    BiorderedCat (QuotientBiorderedCat r) where
  toSmallAlgCat := QuotientBiordered.instSmallAlgCat r
  leql := QuotientBiordered.leqlRel r
  leql_refl α := Quotient.inductionOn α fun a ↦ ⟨a, a, rfl, rfl, LeftOrderedCat.leql_refl a⟩
  leql_antisymm := QuotientBiordered.leqlRel_antisymm r
  leql_trans := QuotientBiordered.leqlRel_trans r
  dom_mono_left := by
    rintro _ _ ⟨_, _, rfl, rfl, hab⟩; exact ⟨_, _, rfl, rfl, LeftOrderedCat.dom_mono_left hab⟩
  ran_mono_left := by
    rintro _ _ ⟨_, _, rfl, rfl, hab⟩; exact ⟨_, _, rfl, rfl, LeftOrderedCat.ran_mono_left hab⟩
  comp_mono_left := by
    rintro _ _ _ _ ⟨a', b', rfl, rfl, hab⟩ ⟨c', d', rfl, rfl, hcd⟩ hac hbd
    have hac' := QuotientBiordered.ran_mk_eq_dom_mk r hac
    have hbd' := QuotientBiordered.ran_mk_eq_dom_mk r hbd
    exact ⟨SmallAlgCat.comp a' c' hac', SmallAlgCat.comp b' d' hbd',
      (QuotientBiordered.comp_eq_mk r rfl rfl hac').symm,
      (QuotientBiordered.comp_eq_mk r rfl rfl hbd').symm,
      LeftOrderedCat.comp_mono_left hab hcd hac' hbd'⟩
  existsUnique_leftRestrict := QuotientBiordered.existsUnique_leftRestrict_rel r
  leqr := QuotientBiordered.leqrRel r
  leqr_refl α := Quotient.inductionOn α fun a ↦ ⟨a, a, rfl, rfl, RightOrderedCat.leqr_refl a⟩
  leqr_antisymm := QuotientBiordered.leqrRel_antisymm r
  leqr_trans := QuotientBiordered.leqrRel_trans r
  dom_mono_right := by
    rintro _ _ ⟨_, _, rfl, rfl, hab⟩; exact ⟨_, _, rfl, rfl, RightOrderedCat.dom_mono_right hab⟩
  ran_mono_right := by
    rintro _ _ ⟨_, _, rfl, rfl, hab⟩; exact ⟨_, _, rfl, rfl, RightOrderedCat.ran_mono_right hab⟩
  comp_mono_right := by
    rintro _ _ _ _ ⟨a', b', rfl, rfl, hab⟩ ⟨c', d', rfl, rfl, hcd⟩ hac hbd
    have hac' := QuotientBiordered.ran_mk_eq_dom_mk r hac
    have hbd' := QuotientBiordered.ran_mk_eq_dom_mk r hbd
    exact ⟨SmallAlgCat.comp a' c' hac', SmallAlgCat.comp b' d' hbd',
      (QuotientBiordered.comp_eq_mk r rfl rfl hac').symm,
      (QuotientBiordered.comp_eq_mk r rfl rfl hbd').symm,
      RightOrderedCat.comp_mono_right hab hcd hac' hbd'⟩
  existsUnique_rightRestrict := QuotientBiordered.existsUnique_rightRestrict_rel r
  leql_obj_iff_leqr_obj P Q := by
    constructor
    · rintro ⟨p', q', hp', hq', hpq'⟩
      exact ⟨SmallAlgCat.dom p', SmallAlgCat.dom q',
        (QuotientBiordered.qsound r (QuotientBiordered.rel_dom_of_mk_obj r hp')).trans hp',
        (QuotientBiordered.qsound r (QuotientBiordered.rel_dom_of_mk_obj r hq')).trans hq',
        obj_le_iff_leqr.mp (show SmallAlgCat.domObj p' ≤ SmallAlgCat.domObj q' from
          LeftOrderedCat.dom_mono_left hpq')⟩
    · rintro ⟨p', q', hp', hq', hpq'⟩
      have hp_ran : SmallAlgCat.ran p' = SmallAlgCat.dom p' := by
        rw [← IsVCongruence.ran_eq (QuotientBiordered.rel_dom_of_mk_obj r hp'), SmallAlgCat.ran_dom]
      have hq_ran : SmallAlgCat.ran q' = SmallAlgCat.dom q' := by
        rw [← IsVCongruence.ran_eq (QuotientBiordered.rel_dom_of_mk_obj r hq'), SmallAlgCat.ran_dom]
      have hpq_obj : SmallAlgCat.domObj p' ≤ SmallAlgCat.domObj q' := obj_le_iff_leqr.mpr (by
        rw [SmallAlgCat.domObj_val, SmallAlgCat.domObj_val, ← hp_ran, ← hq_ran]
        exact RightOrderedCat.ran_mono_right hpq')
      exact ⟨SmallAlgCat.dom p', SmallAlgCat.dom q',
        (QuotientBiordered.qsound r (QuotientBiordered.rel_dom_of_mk_obj r hp')).trans hp',
        (QuotientBiordered.qsound r (QuotientBiordered.rel_dom_of_mk_obj r hq')).trans hq', hpq_obj⟩
section QuotientAPI
variable {C : Type u} [BiorderedCat C] (r : C → C → Prop) [hr : IsBiorderedCongruence r]
/-- Order isomorphism between the object poset of `QuotientBiorderedCat r` and `Obj C`. -/
noncomputable def quotientObjOrderIso :
    SmallAlgCat.Obj (QuotientBiorderedCat r) ≃o SmallAlgCat.Obj C where
  toFun P := SmallAlgCat.domObj (Quotient.out P.1)
  invFun p := ⟨QuotientBiordered.mk r p.1,
    QuotientBiordered.qsound r (by rw [p.2]; exact hr.equiv.refl _)⟩
  left_inv P := by
    apply SmallAlgCat.Obj.ext
    change QuotientBiordered.dom r (QuotientBiordered.mk r (Quotient.out P.1)) = P.1
    rw [QuotientBiordered.dom_mk, ← QuotientBiordered.dom_mk r, QuotientBiordered.out_eq]
    exact P.2
  right_inv p := SmallAlgCat.Obj.ext (by
    change SmallAlgCat.dom (Quotient.out (QuotientBiordered.mk r p.1)) = p.1
    rw [IsVCongruence.dom_eq (QuotientBiordered.mk_out r p.1), p.2])
  map_rel_iff' {P Q} := ⟨fun h ↦ ⟨SmallAlgCat.dom (Quotient.out P.1),
      SmallAlgCat.dom (Quotient.out Q.1),
      by change QuotientBiordered.dom r (QuotientBiordered.mk r (Quotient.out P.1)) = P.1
         rw [QuotientBiordered.out_eq]; exact P.2,
      by change QuotientBiordered.dom r (QuotientBiordered.mk r (Quotient.out Q.1)) = Q.1
         rw [QuotientBiordered.out_eq]; exact Q.2, h⟩,
    fun ⟨p', q', hp', hq', hpq'⟩ ↦ by
      have hp := IsVCongruence.dom_eq
        (QuotientBiordered.qexact r ((QuotientBiordered.out_eq r P.1).trans hp'.symm))
      have hq := IsVCongruence.dom_eq
        (QuotientBiordered.qexact r ((QuotientBiordered.out_eq r Q.1).trans hq'.symm))
      change LeftOrderedCat.leql (SmallAlgCat.dom (Quotient.out P.1))
        (SmallAlgCat.dom (Quotient.out Q.1))
      rw [hp, hq]; exact LeftOrderedCat.dom_mono_left hpq'⟩
/-- Characterization of `leql` in `QuotientBiorderedCat r` via representatives. -/
theorem quotient_leql_iff (a b : C) :
    LeftOrderedCat.leql (QuotientBiordered.mk r a) (QuotientBiordered.mk r b) ↔
      ∃ a' b', r a a' ∧ r b b' ∧ LeftOrderedCat.leql a' b' :=
  ⟨fun ⟨a', b', ha, hb, hab⟩ ↦
    ⟨a', b', QuotientBiordered.qexact r ha.symm, QuotientBiordered.qexact r hb.symm, hab⟩,
   fun ⟨a', b', ha, hb, hab⟩ ↦ ⟨a', b', QuotientBiordered.qsound r (hr.equiv.symm ha),
      QuotientBiordered.qsound r (hr.equiv.symm hb), hab⟩⟩
/-- Characterization of `leqr` in `QuotientBiorderedCat r` via representatives. -/
theorem quotient_leqr_iff (a b : C) :
    RightOrderedCat.leqr (QuotientBiordered.mk r a) (QuotientBiordered.mk r b) ↔
      ∃ a' b', r a a' ∧ r b b' ∧ RightOrderedCat.leqr a' b' :=
  ⟨fun ⟨a', b', ha, hb, hab⟩ ↦
    ⟨a', b', QuotientBiordered.qexact r ha.symm, QuotientBiordered.qexact r hb.symm, hab⟩,
   fun ⟨a', b', ha, hb, hab⟩ ↦ ⟨a', b', QuotientBiordered.qsound r (hr.equiv.symm ha),
      QuotientBiordered.qsound r (hr.equiv.symm hb), hab⟩⟩
end QuotientAPI

/-! ### 7. Concrete witness and source erratum counterexample -/

/-- A two-object, three-morphism biordered category `{id0, id1, arr}` with `arr : id0 → id1`,
object order `id0 ≤ id1`, and distinct `leql` and `leqr` (`id0 ≤ᵣ arr` while `¬ id0 ≤ₗ arr`). -/
inductive TwoObjThreeMor : Type
  /-- Identity morphism at object `0`. -/ | id0
  /-- Identity morphism at object `1`. -/ | id1
  /-- Non-identity morphism from `id0` to `id1`. -/ | arr
  deriving DecidableEq

namespace TwoObjThreeMor
/-- `TwoObjThreeMor` is nontrivial. -/
instance instNontrivial : Nontrivial TwoObjThreeMor := ⟨⟨id0, id1, by decide⟩⟩
/-- Small category. -/ instance instSmallAlgCat : SmallAlgCat TwoObjThreeMor where
  dom | id0 => id0 | id1 => id1 | arr => id0; ran | id0 => id0 | id1 => id1 | arr => id1
  comp a b _ := match a, b with | id0, b => b | a, id1 => a | _, _ => id0
  dom_comp {a b} h := (by cases a <;> cases b <;> cases h <;> rfl)
  ran_comp {a b} h := (by cases a <;> cases b <;> cases h <;> rfl)
  dom_dom a := (by cases a <;> rfl); ran_dom a := (by cases a <;> rfl)
  dom_ran a := (by cases a <;> rfl); ran_ran a := (by cases a <;> rfl)
  dom_comp_self a := (by cases a <;> rfl); comp_ran_self a := (by cases a <;> rfl)
  comp_assoc {a b c} hab hbc :=
    (by cases a <;> cases b <;> cases c <;> cases hab <;> cases hbc <;> rfl)
/-- Decidable left order boolean predicate on `TwoObjThreeMor`. -/
def leqlBool : TwoObjThreeMor → TwoObjThreeMor → Bool
  | id0, id0 | id0, id1 | id1, id1 | arr, arr => true | _, _ => false
/-- Decidable right order boolean predicate on `TwoObjThreeMor`. -/
def leqrBool : TwoObjThreeMor → TwoObjThreeMor → Bool
  | id0, id0 | id0, id1 | id0, arr | id1, id1 | arr, arr => true | _, _ => false
/-- Existence and uniqueness of left restrictions on `TwoObjThreeMor`. -/
lemma euLeft (a p : TwoObjThreeMor) (hp : SmallAlgCat.dom p = p)
    (hpa : leqlBool p (SmallAlgCat.dom a) = true) :
    ∃! u : TwoObjThreeMor, leqlBool u a = true ∧ SmallAlgCat.dom u = p := by
  cases a <;> cases p <;> first
    | exact ⟨id0, ⟨rfl, rfl⟩, fun u h ↦ (by cases u <;> revert h <;> decide)⟩
    | exact ⟨id1, ⟨rfl, rfl⟩, fun u h ↦ (by cases u <;> revert h <;> decide)⟩
    | exact ⟨arr, ⟨rfl, rfl⟩, fun u h ↦ (by cases u <;> revert h <;> decide)⟩
    | exact False.elim (by revert hp hpa; decide)
/-- Existence and uniqueness of right restrictions on `TwoObjThreeMor`. -/
lemma euRight (a q : TwoObjThreeMor) (hq : SmallAlgCat.dom q = q)
    (hqa : leqrBool q (SmallAlgCat.ran a) = true) :
    ∃! v : TwoObjThreeMor, leqrBool v a = true ∧ SmallAlgCat.ran v = q := by
  cases a <;> cases q <;> first
    | exact ⟨id0, ⟨rfl, rfl⟩, fun v h ↦ (by cases v <;> revert h <;> decide)⟩
    | exact ⟨id1, ⟨rfl, rfl⟩, fun v h ↦ (by cases v <;> revert h <;> decide)⟩
    | exact ⟨arr, ⟨rfl, rfl⟩, fun v h ↦ (by cases v <;> revert h <;> decide)⟩
    | exact False.elim (by revert hq hqa; decide)
/-- Biordered category. -/ instance instBiorderedCat : BiorderedCat TwoObjThreeMor where
  leql a b := leqlBool a b = true; leql_refl a := (by cases a <;> decide)
  leql_antisymm {a b} h₁ h₂ := (by cases a <;> cases b <;> revert h₁ h₂ <;> decide)
  leql_trans {a b c} h₁ h₂ := (by cases a <;> cases b <;> cases c <;> revert h₁ h₂ <;> decide)
  dom_mono_left {a b} h := (by cases a <;> cases b <;> revert h <;> decide)
  ran_mono_left {a b} h := (by cases a <;> cases b <;> revert h <;> decide)
  comp_mono_left {a b c d} h₁ h₂ hac hbd :=
    (by cases a <;> cases b <;> cases c <;> cases d <;> revert h₁ h₂ hac hbd <;> decide)
  existsUnique_leftRestrict a p hpa := euLeft a p.1 p.2 hpa
  leqr a b := leqrBool a b = true; leqr_refl a := (by cases a <;> decide)
  leqr_antisymm {a b} h₁ h₂ := (by cases a <;> cases b <;> revert h₁ h₂ <;> decide)
  leqr_trans {a b c} h₁ h₂ := (by cases a <;> cases b <;> cases c <;> revert h₁ h₂ <;> decide)
  dom_mono_right {a b} h := (by cases a <;> cases b <;> revert h <;> decide)
  ran_mono_right {a b} h := (by cases a <;> cases b <;> revert h <;> decide)
  comp_mono_right {a b c d} h₁ h₂ hac hbd :=
    (by cases a <;> cases b <;> cases c <;> cases d <;> revert h₁ h₂ hac hbd <;> decide)
  existsUnique_rightRestrict a q hqa := euRight a q.1 q.2 hqa
  leql_obj_iff_leqr_obj p q := (by
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩; cases p <;> cases q <;> revert hp hq <;> decide)
/-- In `TwoObjThreeMor`, `leql` and `leqr` are genuinely distinct: `id0 ≤ᵣ arr` while
`¬ id0 ≤ₗ arr`. -/
theorem witness_leqr_not_leql :
    RightOrderedCat.leqr TwoObjThreeMor.id0 TwoObjThreeMor.arr ∧
      ¬ LeftOrderedCat.leql TwoObjThreeMor.id0 TwoObjThreeMor.arr :=
  ⟨rfl, fun h ↦ Bool.false_ne_true h⟩
end TwoObjThreeMor

/-- Three-morphism small category `{idP, e, idQ}` (`e : idP → idP` idempotent) witnessing that
conditions (O1)–(O4) alone do not imply `dom_mono_left` for the order defined by restrictions. -/
inductive O1O4Counterexample : Type
  /-- Identity morphism at object `p`. -/ | idP
  /-- Non-identity idempotent endomorphism at object `p`. -/ | e
  /-- Identity morphism at object `q`. -/ | idQ
  deriving DecidableEq

namespace O1O4Counterexample
/-- Small category. -/ instance instSmallAlgCat : SmallAlgCat O1O4Counterexample where
  dom | idP => idP | e => idP | idQ => idQ; ran | idP => idP | e => idP | idQ => idQ
  comp a b _ := match a, b with
    | idP, idP => idP | idP, e => e | e, idP => e | e, e => e | _, _ => idQ
  dom_comp {a b} h := (by cases a <;> cases b <;> cases h <;> rfl)
  ran_comp {a b} h := (by cases a <;> cases b <;> cases h <;> rfl)
  dom_dom a := (by cases a <;> rfl); ran_dom a := (by cases a <;> rfl)
  dom_ran a := (by cases a <;> rfl); ran_ran a := (by cases a <;> rfl)
  dom_comp_self a := (by cases a <;> rfl); comp_ran_self a := (by cases a <;> rfl)
  comp_assoc {a b c} hab hbc :=
    (by cases a <;> cases b <;> cases c <;> cases hab <;> cases hbc <;> rfl)
/-- Decidable object partial order boolean predicate `idP ≤ idQ` on `Obj O1O4Counterexample`. -/
def objLEBool (p q : O1O4Counterexample) : Bool := (p == idP) || (q == idQ)
/-- Partial order instance on `Obj O1O4Counterexample`. -/
instance instPartialOrderObj : PartialOrder (SmallAlgCat.Obj O1O4Counterexample) where
  le p q := objLEBool p.1 q.1 = true
  le_refl p := (by rcases p with ⟨p, hp⟩; cases p <;> revert hp <;> decide)
  le_trans p q s hpq hqs := (by
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩; rcases s with ⟨s, hs⟩
    cases p <;> cases q <;> cases s <;> revert hp hq hs hpq hqs <;> decide)
  le_antisymm p q hpq hqp := (by
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
    apply SmallAlgCat.Obj.ext; cases p <;> cases q <;> revert hp hq hpq hqp <;> decide)
/-- Decidability of the object partial order on `Obj O1O4Counterexample`. -/
instance instDecidableLEObj :
    DecidableRel (· ≤ · : SmallAlgCat.Obj O1O4Counterexample →
      SmallAlgCat.Obj O1O4Counterexample → Prop) :=
  fun p q ↦ inferInstanceAs (Decidable (objLEBool p.1 q.1 = true))
/-- Left restriction on `O1O4Counterexample` satisfying (O1)–(O4) with `lRes idP idQ = e`. -/
def lRes (p : SmallAlgCat.Obj O1O4Counterexample) (a : O1O4Counterexample)
    (_ : p ≤ SmallAlgCat.domObj a) : O1O4Counterexample :=
  match p.1, a with | idP, idQ => e | _, a => a
/-- Right restriction on `O1O4Counterexample` satisfying (O1)–(O4) with `rRes idQ idP = e`. -/
def rRes (a : O1O4Counterexample) (q : SmallAlgCat.Obj O1O4Counterexample)
    (_ : q ≤ SmallAlgCat.ranObj a) : O1O4Counterexample :=
  match a, q.1 with | idQ, idP => e | a, _ => a
end O1O4Counterexample

/-- Explicit counterexample showing that conditions (O1)–(O4) alone do not yield a left-ordered
category: `O1O4Counterexample.lRes` and `O1O4Counterexample.rRes` satisfy (O1)–(O4), yet the
induced relation `a ≤ₗ b ↔ ∃ h, a = lRes (domObj a) b h` fails `dom_mono_left` (since `e ≤ₗ idQ`
while `¬ idP ≤ₗ idQ`). -/
theorem lemBC_O1_O4_counterexample :
    (∀ {p : SmallAlgCat.Obj O1O4Counterexample} {a : O1O4Counterexample}
      (h : p ≤ SmallAlgCat.domObj a), SmallAlgCat.dom (O1O4Counterexample.lRes p a h) = p.1 ∧
        SmallAlgCat.ranObj (O1O4Counterexample.lRes p a h) ≤ SmallAlgCat.ranObj a) ∧
    (∀ {a : O1O4Counterexample} {q : SmallAlgCat.Obj O1O4Counterexample}
      (h : q ≤ SmallAlgCat.ranObj a), SmallAlgCat.ran (O1O4Counterexample.rRes a q h) = q.1 ∧
        SmallAlgCat.domObj (O1O4Counterexample.rRes a q h) ≤ SmallAlgCat.domObj a) ∧
    (∀ a : O1O4Counterexample, O1O4Counterexample.lRes (SmallAlgCat.domObj a) a le_rfl = a) ∧
    (∀ a : O1O4Counterexample, O1O4Counterexample.rRes a (SmallAlgCat.ranObj a) le_rfl = a) ∧
    (∀ {p q : SmallAlgCat.Obj O1O4Counterexample} {a : O1O4Counterexample}
      (hpq : p ≤ q) (hqa : q ≤ SmallAlgCat.domObj a)
      (hpu : p ≤ SmallAlgCat.domObj (O1O4Counterexample.lRes q a hqa)),
      O1O4Counterexample.lRes p (O1O4Counterexample.lRes q a hqa) hpu =
        O1O4Counterexample.lRes p a (hpq.trans hqa)) ∧
    (∀ {a : O1O4Counterexample} {r s : SmallAlgCat.Obj O1O4Counterexample}
      (hrs : r ≤ s) (hsa : s ≤ SmallAlgCat.ranObj a)
      (hrv : r ≤ SmallAlgCat.ranObj (O1O4Counterexample.rRes a s hsa)),
      O1O4Counterexample.rRes (O1O4Counterexample.rRes a s hsa) r hrv =
        O1O4Counterexample.rRes a r (hrs.trans hsa)) ∧
    (∀ {p : SmallAlgCat.Obj O1O4Counterexample} {a b : O1O4Counterexample}
      (hpa : p ≤ SmallAlgCat.domObj a) (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
      (hpab : p ≤ SmallAlgCat.domObj (SmallAlgCat.comp a b hab))
      (hqb : SmallAlgCat.ranObj (O1O4Counterexample.lRes p a hpa) ≤ SmallAlgCat.domObj b),
      O1O4Counterexample.lRes p (SmallAlgCat.comp a b hab) hpab =
        SmallAlgCat.comp (O1O4Counterexample.lRes p a hpa)
          (O1O4Counterexample.lRes (SmallAlgCat.ranObj (O1O4Counterexample.lRes p a hpa)) b hqb)
          (by rcases p with ⟨p, hp⟩
              cases a <;> cases b <;> cases p <;> revert hp hab <;> decide)) ∧
    (∀ {a b : O1O4Counterexample} {r : SmallAlgCat.Obj O1O4Counterexample}
      (hrb : r ≤ SmallAlgCat.ranObj b) (hab : SmallAlgCat.ran a = SmallAlgCat.dom b)
      (hrab : r ≤ SmallAlgCat.ranObj (SmallAlgCat.comp a b hab))
      (hsa : SmallAlgCat.domObj (O1O4Counterexample.rRes b r hrb) ≤ SmallAlgCat.ranObj a),
      O1O4Counterexample.rRes (SmallAlgCat.comp a b hab) r hrab =
        SmallAlgCat.comp
          (O1O4Counterexample.rRes a (SmallAlgCat.domObj (O1O4Counterexample.rRes b r hrb)) hsa)
          (O1O4Counterexample.rRes b r hrb)
          (by rcases r with ⟨r, hr⟩
              cases a <;> cases b <;> cases r <;> revert hr hab <;> decide)) ∧
    ¬ (∀ a b : O1O4Counterexample,
      (∃ h : SmallAlgCat.domObj a ≤ SmallAlgCat.domObj b,
        a = O1O4Counterexample.lRes (SmallAlgCat.domObj a) b h) →
      (∃ h : SmallAlgCat.domObj (SmallAlgCat.dom a) ≤ SmallAlgCat.domObj (SmallAlgCat.dom b),
        SmallAlgCat.dom a = O1O4Counterexample.lRes (SmallAlgCat.domObj (SmallAlgCat.dom a))
          (SmallAlgCat.dom b) h)) := by
  refine ⟨?_, ?_, fun a ↦ (by cases a <;> decide), fun a ↦ (by cases a <;> decide),
    ?_, ?_, ?_, ?_, fun hm ↦ ?_⟩
  · rintro ⟨p, hp⟩ a h; cases a <;> cases p <;> revert hp h <;> decide
  · rintro a ⟨q, hq⟩ h; cases a <;> cases q <;> revert hq h <;> decide
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ a hpq hqa hpu
    cases a <;> cases p <;> cases q <;>
      first | rfl | exact False.elim (by revert hp hq hpq hqa; decide)
  · rintro a ⟨r, hr⟩ ⟨s, hs⟩ hrs hsa hrv
    cases a <;> cases r <;> cases s <;>
      first | rfl | exact False.elim (by revert hr hs hrs hsa; decide)
  · rintro ⟨p, hp⟩ a b hpa hab hpab hqb
    cases a <;> cases b <;> cases p <;>
      first | rfl | exact False.elim (by revert hp hpa hab; decide)
  · rintro a b ⟨r, hr⟩ hrb hab hrab hsa
    cases a <;> cases b <;> cases r <;>
      first | rfl | exact False.elim (by revert hr hrb hab; decide)
  · obtain ⟨_, hc⟩ := hm O1O4Counterexample.e O1O4Counterexample.idQ ⟨by decide, rfl⟩
    cases hc
end Papers.arxiv_2411_06633
