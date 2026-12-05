module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili, Osman Mucuk, Nazmiye Alemdar, Tunçar Şahan,
"From cssc-crossed modules to categorical groups", arXiv:2402.07286v1,
https://arxiv.org/abs/2402.07286v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Groups Up to Congruence Relation (`c-Groups`)

This module formalizes Section 2.2 of Datuashvili, Mucuk, Alemdar, and Şahan,
*From cssc-crossed modules to categorical groups* (`arXiv:2402.07286`).

A **c-group** (group up to congruence relation) is a set $G$ equipped with an equivalence
relation $\sim_R$ (a `Setoid G`), a binary operation $+ : G \times G \to G$ respecting $\sim_R$,
a distinguished zero element $0 \in G$, and an opposite map $- : G \to G$ such that
associativity, left/right zero, and left/right inverse hold up to $\sim_R$.

We also formalize:
- **Special congruences** (`SpecialCong`), defined inductively as the smallest equivalence relation
  closed under addition and the three c-group axiom congruences (associativity, zero laws,
  inverse laws);
- **c-group morphisms** (`CGroupHom`), preserving $+$ strictly and respecting $\sim_R$ and
  special congruences, together with `BareCGroupHom` (for the Section 2.2 / Lemma 3.1
  counterexample in `Errata.lean`);
- **c-kernel** (`cKer`), **c-image** (`cIm`), **c-subgroups** (`CSubgroup`), the congruence
  membership/inclusion relations `memCong` ($\widetilde{\in}$) and `subsetCong`
  ($\widetilde{\subset}$), **normal** and **perfect** c-subgroups, and **connected** c-groups
  (`IsConnected`);
- the canonical embedding of any ordinary `AddGroup` as a c-group with equality congruence and
  the category `CGroupCat` ($\mathsf{cGr}$).

## Main declarations

- `CGroup`: c-group structure (Definition 2.2, `\label{defcgr}`).
- `CGroup.SpecialCong`: inductive special congruence relation on a c-group.
- `CGroup.SpecialCong.to_rel`: every special congruence is a congruence.
- `CGroup.SpecialCong.of_add_left`, `CGroup.SpecialCong.of_add_right`: cancellation laws
  for special congruences.
- `CGroupHom`, `BareCGroupHom`: morphisms of c-groups.
- `CGroupHom.map_specialCong`, `CGroupHom.map_zero_specialCong` (Lemma 3.1 `\label{lem1}`).
- `CGroupHom.cKer`, `CGroupHom.cIm`, `CGroupHom.cKerSubgroup`, `CGroupHom.cImSubgroup`.
- `CSubgroup`, `CSubgroup.IsNormal`, `CSubgroup.IsPerfect`: c-subgroups, normality, and
  perfection (Definition 2.3).
- `CGroup.IsConnected`: connected c-groups (Definition 2.4).
- `CGroup.ofAddGroup`: any `AddGroup` is a c-group with equality congruence.
- `CGroupCat`: the category $\mathsf{cGr}$ of c-groups.

## Source correspondence

- `main.tex` Section 2.2 and Section 3:
  - Definition 2.2: `CGroup`, `CGroup.SpecialCong`, `CGroupHom`,
    `CGroup.ofAddGroup`, `CGroupCat`.
  - Definition 2.3: `CSubgroup`, `CSubgroup.IsNormal`, `CSubgroup.IsPerfect`,
    `CGroupHom.isNormal_cKerSubgroup`, `CGroupHom.isPerfect_cKerSubgroup`,
    `CGroupHom.isPerfect_cImSubgroup`.
  - Definition 2.4: `CGroup.IsConnected`.
  - Lemma 3.1: `CGroupHom.map_zero_specialCong`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2402_07286

/-- A **c-group** (group up to congruence relation):
a type `G` equipped with an equivalence relation `rel` ($\sim_R$), a binary operation `+`
respecting `rel`, a zero element `0`, and a unary negation `-`, satisfying associativity,
zero, and inverse laws up to `rel`. -/
class CGroup (G : Type u) extends Add G, Zero G, Neg G where
  /-- Underlying congruence relation $\sim_R$ on `G`. -/
  rel : G → G → Prop
  /-- `rel` is an equivalence relation. -/
  rel_equiv : Equivalence rel
  /-- Addition respects `rel`: $+ \in \widetilde{\mathsf{Sets}}((G \times G)_{R \times R}, G_R)$. -/
  add_congr : ∀ {a₁ a₂ b₁ b₂ : G}, rel a₁ a₂ → rel b₁ b₂ → rel (a₁ + b₁) (a₂ + b₂)
  /-- Associativity up to congruence: $a + (b + c) \sim_R (a + b) + c$. -/
  add_assoc_rel : ∀ a b c : G, rel (a + (b + c)) ((a + b) + c)
  /-- Right zero up to congruence: $a + 0 \sim_R a$. -/
  add_zero_rel : ∀ a : G, rel (a + 0) a
  /-- Left zero up to congruence: $0 + a \sim_R a$. -/
  zero_add_rel : ∀ a : G, rel (0 + a) a
  /-- Right inverse up to congruence: $a + (-a) \sim_R 0$. -/
  add_neg_rel : ∀ a : G, rel (a + (-a)) 0
  /-- Left inverse up to congruence: $(-a) + a \sim_R 0$. -/
  neg_add_rel : ∀ a : G, rel ((-a) + a) 0

namespace CGroup

section Basic

variable {G : Type u} [CGroup G]

/-- Reflexivity of the c-group congruence relation. -/
@[refl]
theorem rel_refl (a : G) : rel a a := rel_equiv.refl a

/-- Symmetry of the c-group congruence relation. -/
@[symm]
theorem rel_symm {a b : G} (h : rel a b) : rel b a := rel_equiv.symm h

/-- Transitivity of the c-group congruence relation. -/
@[trans]
theorem rel_trans {a b c : G} (h₁ : rel a b) (h₂ : rel b c) : rel a c :=
  rel_equiv.trans h₁ h₂

/-- `Setoid` induced by `CGroup.rel`. -/
def toSetoid : Setoid G where
  r := rel
  iseqv := rel_equiv

/-- Left cancellation for the congruence relation `rel`. -/
theorem rel_of_add_left {a b c : G} (h : rel (c + a) (c + b)) : rel a b := by
  have h1 : rel ((-c) + (c + a)) ((-c) + (c + b)) := add_congr (rel_refl _) h
  have h2 : rel ((-c) + (c + a)) a :=
    rel_trans (add_assoc_rel (-c) c a)
      (rel_trans (add_congr (neg_add_rel c) (rel_refl a)) (zero_add_rel a))
  have h3 : rel ((-c) + (c + b)) b :=
    rel_trans (add_assoc_rel (-c) c b)
      (rel_trans (add_congr (neg_add_rel c) (rel_refl b)) (zero_add_rel b))
  exact rel_trans (rel_symm h2) (rel_trans h1 h3)

/-- Right cancellation for the congruence relation `rel`. -/
theorem rel_of_add_right {a b c : G} (h : rel (a + c) (b + c)) : rel a b := by
  have h1 : rel ((a + c) + (-c)) ((b + c) + (-c)) := add_congr h (rel_refl _)
  have h2 : rel ((a + c) + (-c)) a :=
    rel_trans (rel_symm (add_assoc_rel a c (-c)))
      (rel_trans (add_congr (rel_refl a) (add_neg_rel c)) (add_zero_rel a))
  have h3 : rel ((b + c) + (-c)) b :=
    rel_trans (rel_symm (add_assoc_rel b c (-c)))
      (rel_trans (add_congr (rel_refl b) (add_neg_rel c)) (add_zero_rel b))
  exact rel_trans (rel_symm h2) (rel_trans h1 h3)

/-- Negation automatically respects the c-group congruence relation `rel`. -/
theorem neg_congr {a b : G} (h : rel a b) : rel (-a) (-b) := by
  apply rel_of_add_right (c := b)
  exact rel_trans (rel_symm (add_congr (rel_refl (-a)) h))
    (rel_trans (neg_add_rel a) (rel_symm (neg_add_rel b)))

/-- Double negation up to congruence: `-(-a) ~ a`. -/
theorem neg_neg_rel (a : G) : rel (-(-a)) a := by
  apply rel_of_add_right (c := -a)
  exact rel_trans (neg_add_rel (-a)) (rel_symm (add_neg_rel a))

/-- Negation of zero up to congruence: `-0 ~ 0`. -/
theorem neg_zero_rel : rel (-(0 : G)) 0 := by
  apply rel_of_add_right (c := (0 : G))
  exact rel_trans (neg_add_rel 0) (rel_symm (add_zero_rel 0))

/-- Negation of a sum up to congruence: `-(a + b) ~ (-b) + (-a)`. -/
theorem neg_add_rev_rel (a b : G) : rel (-(a + b)) ((-b) + (-a)) := by
  apply rel_of_add_right (c := a + b)
  refine rel_trans (neg_add_rel (a + b)) (rel_symm ?_)
  exact rel_trans (rel_symm (add_assoc_rel (-b) (-a) (a + b)))
    (rel_trans (add_congr (rel_refl (-b)) (add_assoc_rel (-a) a b))
      (rel_trans (add_congr (rel_refl (-b)) (add_congr (neg_add_rel a) (rel_refl b)))
        (rel_trans (add_congr (rel_refl (-b)) (zero_add_rel b)) (neg_add_rel b))))

/-- **Special congruences** on a c-group: the smallest equivalence relation on `G`
containing the three defining c-group axiom congruences (associativity, zero laws, inverse laws)
and closed under addition (which automatically implies closure under negation and cancellation). -/
inductive SpecialCong : G → G → Prop
  | refl (a : G) : SpecialCong a a
  | symm {a b : G} : SpecialCong a b → SpecialCong b a
  | trans {a b c : G} : SpecialCong a b → SpecialCong b c → SpecialCong a c
  | add {a₁ a₂ b₁ b₂ : G} :
      SpecialCong a₁ a₂ → SpecialCong b₁ b₂ → SpecialCong (a₁ + b₁) (a₂ + b₂)
  | assoc (a b c : G) : SpecialCong (a + (b + c)) ((a + b) + c)
  | add_zero (a : G) : SpecialCong (a + 0) a
  | zero_add (a : G) : SpecialCong (0 + a) a
  | add_neg (a : G) : SpecialCong (a + (-a)) 0
  | neg_add (a : G) : SpecialCong ((-a) + a) 0

namespace SpecialCong

/-- Every special congruence is an underlying c-group congruence. -/
theorem to_rel {a b : G} (h : SpecialCong a b) : rel a b := by
  induction h with
  | refl a => exact rel_refl a
  | symm _ ih => exact rel_symm ih
  | trans _ _ ih₁ ih₂ => exact rel_trans ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact add_congr ih₁ ih₂
  | assoc a b c => exact add_assoc_rel a b c
  | add_zero a => exact add_zero_rel a
  | zero_add a => exact zero_add_rel a
  | add_neg a => exact add_neg_rel a
  | neg_add a => exact neg_add_rel a

/-- `SpecialCong` is an equivalence relation. -/
theorem equivalence : Equivalence (SpecialCong (G := G)) where
  refl := refl
  symm := symm
  trans := trans

/-- Left cancellation for special congruences: if `c + a ≈ c + b` specially,
then `a ≈ b` specially. -/
theorem of_add_left {a b c : G} (h : SpecialCong (c + a) (c + b)) : SpecialCong a b := by
  have h1 : SpecialCong ((-c) + (c + a)) ((-c) + (c + b)) := add (refl (-c)) h
  have h2 : SpecialCong ((-c) + (c + a)) a :=
    trans (assoc (-c) c a) (trans (add (neg_add c) (refl a)) (zero_add a))
  have h3 : SpecialCong ((-c) + (c + b)) b :=
    trans (assoc (-c) c b) (trans (add (neg_add c) (refl b)) (zero_add b))
  exact trans (symm h2) (trans h1 h3)

/-- Right cancellation for special congruences. -/
theorem of_add_right {a b c : G} (h : SpecialCong (a + c) (b + c)) : SpecialCong a b := by
  have h1 : SpecialCong ((a + c) + (-c)) ((b + c) + (-c)) := add h (refl (-c))
  have h2 : SpecialCong ((a + c) + (-c)) a :=
    trans (symm (assoc a c (-c))) (trans (add (refl a) (add_neg c)) (add_zero a))
  have h3 : SpecialCong ((b + c) + (-c)) b :=
    trans (symm (assoc b c (-c))) (trans (add (refl b) (add_neg c)) (add_zero b))
  exact trans (symm h2) (trans h1 h3)

/-- Opposite special congruence: if `a ≈ b` specially, then `-a ≈ -b` specially. -/
theorem neg {a b : G} (h : SpecialCong a b) : SpecialCong (-a) (-b) := by
  apply of_add_right (c := b)
  exact trans (symm (add (refl (-a)) h)) (trans (neg_add a) (symm (neg_add b)))

/-- Double negation special congruence: `-(-a) ≈ a`. -/
theorem neg_neg (a : G) : SpecialCong (-(-a)) a := by
  apply of_add_right (c := -a)
  exact trans (neg_add (-a)) (symm (add_neg a))

/-- Special congruence `-0 ≈ 0`. -/
theorem neg_zero : SpecialCong (-(0 : G)) 0 := by
  apply of_add_right (c := (0 : G))
  exact trans (neg_add 0) (symm (add_zero 0))

/-- Special congruence `-(a + b) ≈ (-b) + (-a)`. -/
theorem neg_add_rev (a b : G) : SpecialCong (-(a + b)) ((-b) + (-a)) := by
  apply of_add_right (c := a + b)
  refine trans (neg_add (a + b)) (symm ?_)
  exact trans (symm (assoc (-b) (-a) (a + b)))
    (trans (add (refl (-b)) (assoc (-a) a b))
      (trans (add (refl (-b)) (add (neg_add a) (refl b)))
        (trans (add (refl (-b)) (zero_add b)) (neg_add b))))

/-- Special congruence `a + (-b) ≈ 0` from `a ≈ b`. -/
theorem add_neg_of_specialCong {a b : G} (h : SpecialCong a b) : SpecialCong (a + (-b)) 0 :=
  trans (add h (refl (-b))) (add_neg b)

/-- Special congruence `b + (-a) ≈ 0` from `a ≈ b`. -/
theorem sub_eq_zero_of_specialCong {a b : G} (h : SpecialCong a b) : SpecialCong (b + (-a)) 0 :=
  add_neg_of_specialCong (symm h)

/-- Special congruence `(a + (-b)) + b ≈ a`. -/
theorem sub_add_cancel (a b : G) : SpecialCong ((a + (-b)) + b) a :=
  trans (symm (assoc a (-b) b)) (trans (add (refl a) (neg_add b)) (add_zero a))

/-- Special congruence `(a + b) + (-b) ≈ a`. -/
theorem add_sub_cancel (a b : G) : SpecialCong ((a + b) + (-b)) a :=
  trans (symm (assoc a b (-b))) (trans (add (refl a) (add_neg b)) (add_zero a))

/-- Special congruence `(-a) + (a + b) ≈ b`. -/
theorem neg_add_cancel_left (a b : G) : SpecialCong ((-a) + (a + b)) b :=
  trans (assoc (-a) a b) (trans (add (neg_add a) (refl b)) (zero_add b))

/-- Special congruence `a + ((-a) + b) ≈ b`. -/
theorem add_neg_cancel_left (a b : G) : SpecialCong (a + ((-a) + b)) b :=
  trans (assoc a (-a) b) (trans (add (add_neg a) (refl b)) (zero_add b))

/-- Special congruence `(c + (-b)) + (b + (-a)) ≈ c + (-a)`. -/
theorem sub_add_sub_cancel (a b c : G) :
    SpecialCong ((c + (-b)) + (b + (-a))) (c + (-a)) := by
  have h1 : SpecialCong ((c + (-b)) + (b + (-a))) (c + ((-b) + (b + (-a)))) :=
    symm (assoc c (-b) (b + (-a)))
  have h2 : SpecialCong ((-b) + (b + (-a))) (-a) := neg_add_cancel_left b (-a)
  exact trans h1 (add (refl c) h2)

/-- Setoid induced by `SpecialCong` on a c-group. -/
def quotientSetoid : Setoid G where
  r := SpecialCong
  iseqv := equivalence

end SpecialCong

/-- Every ordinary `AddGroup` is a c-group with equality `(=)` as its congruence relation. -/
@[instance_reducible]
def ofAddGroup (G : Type u) [AddGroup G] : CGroup G where
  rel := Eq
  rel_equiv := eq_equivalence
  add_congr h₁ h₂ := by rw [h₁, h₂]
  add_assoc_rel a b c := (add_assoc a b c).symm
  add_zero_rel := add_zero
  zero_add_rel := zero_add
  add_neg_rel := add_neg_cancel
  neg_add_rel := neg_add_cancel

/-- Congruence membership $a \widetilde{\in} H$: there exists $b \in H$ with $a \sim_R b$. -/
def memCong (a : G) (H : Set G) : Prop :=
  ∃ b ∈ H, rel a b

/-- Definitional unfolding of `memCong`. -/
theorem memCong_def (a : G) (H : Set G) : memCong a H ↔ ∃ b ∈ H, rel a b :=
  Iff.rfl

/-- Congruence subset $H \widetilde{\subset} H'$: every $h \in H$ satisfies
$h \widetilde{\in} H'$. -/
def subsetCong (H H' : Set G) : Prop :=
  ∀ h ∈ H, memCong h H'

/-- Congruence equivalence of subsets $H \sim H'$: $H \widetilde{\subset} H'$ and
$H' \widetilde{\subset} H$. -/
def setEquivCong (H H' : Set G) : Prop :=
  subsetCong H H' ∧ subsetCong H' H

end Basic

/-- A c-group $G$ is **connected** if $g \sim_R g'$ for all $g, g' \in G$. -/
class IsConnected (G : Type u) [CGroup G] : Prop where
  /-- Every pair of elements is congruent. -/
  rel_all : ∀ g g' : G, rel g g'

/-- Unfolding lemma for `IsConnected`. -/
@[simp]
theorem isConnected_iff (G : Type u) [CGroup G] :
    IsConnected G ↔ ∀ g g' : G, rel g g' :=
  ⟨fun h => h.rel_all, fun h => ⟨h⟩⟩

end CGroup

/-- A **c-group morphism** $f : G \to H$: a map preserving addition strictly
and respecting both the congruence relation and special congruences. -/
structure CGroupHom (G : Type u) (H : Type v) [CGroup G] [CGroup H] where
  /-- Underlying function. -/
  toFun : G → H
  /-- Respects the congruence relation. -/
  map_rel' : ∀ {a b : G}, CGroup.rel a b → CGroup.rel (toFun a) (toFun b)
  /-- Strictly preserves addition: $f(a + b) = f(a) + f(b)$. -/
  map_add' : ∀ a b : G, toFun (a + b) = toFun a + toFun b
  /-- Carries special congruences to special congruences. -/
  map_specialCong' : ∀ {a b : G}, CGroup.SpecialCong a b → CGroup.SpecialCong (toFun a) (toFun b)

/-- A **bare** c-group morphism preserving `+` and `rel` without assuming preservation of
special congruences. -/
structure BareCGroupHom (G : Type u) (H : Type v) [CGroup G] [CGroup H] where
  /-- Underlying function. -/
  toFun : G → H
  /-- Respects the congruence relation. -/
  map_rel' : ∀ {a b : G}, CGroup.rel a b → CGroup.rel (toFun a) (toFun b)
  /-- Strictly preserves addition. -/
  map_add' : ∀ a b : G, toFun (a + b) = toFun a + toFun b

namespace BareCGroupHom

variable {G : Type u} {H : Type v} [CGroup G] [CGroup H]

instance : CoeFun (BareCGroupHom G H) (fun _ => G → H) := ⟨BareCGroupHom.toFun⟩

@[ext]
theorem ext {f g : BareCGroupHom G H} (h : ∀ a, f a = g a) : f = g := by
  cases f; cases g; congr; funext a; exact h a

/-- Every bare c-group morphism preserves `0` up to the ambient congruence `rel`. -/
theorem map_zero_rel (f : BareCGroupHom G H) : CGroup.rel (f 0) 0 := by
  apply CGroup.rel_of_add_right (c := f 0)
  have h1 : CGroup.rel (f 0 + f 0) (f 0) := by
    rw [← f.map_add']
    exact f.map_rel' (CGroup.add_zero_rel 0)
  exact CGroup.rel_trans h1 (CGroup.rel_symm (CGroup.zero_add_rel (f 0)))

/-- Every bare c-group morphism preserves `-a` up to the ambient congruence `rel`. -/
theorem map_neg_rel (f : BareCGroupHom G H) (a : G) : CGroup.rel (f (-a)) (-f a) := by
  apply CGroup.rel_of_add_left (c := f a)
  have h1 : CGroup.rel (f a + f (-a)) 0 := by
    rw [← f.map_add']
    exact CGroup.rel_trans (f.map_rel' (CGroup.add_neg_rel a)) f.map_zero_rel
  exact CGroup.rel_trans h1 (CGroup.rel_symm (CGroup.add_neg_rel (f a)))

end BareCGroupHom

namespace CGroupHom

variable {G : Type u} {H : Type v} {K : Type w} [CGroup G] [CGroup H] [CGroup K]

instance : CoeFun (CGroupHom G H) (fun _ => G → H) := ⟨CGroupHom.toFun⟩

/-- Forgetting special-congruence preservation yields a `BareCGroupHom`. -/
def toBare (f : CGroupHom G H) : BareCGroupHom G H where
  toFun := f.toFun
  map_rel' := f.map_rel'
  map_add' := f.map_add'

@[simp]
theorem toBare_apply (f : CGroupHom G H) (a : G) : f.toBare a = f a := rfl

@[ext]
theorem ext {f g : CGroupHom G H} (h : ∀ a, f a = g a) : f = g := by
  cases f; cases g; congr; funext a; exact h a

/-- Preservation of congruence. -/
theorem map_rel (f : CGroupHom G H) {a b : G} (h : CGroup.rel a b) :
    CGroup.rel (f a) (f b) :=
  f.map_rel' h

/-- Preservation of addition. -/
@[simp]
theorem map_add (f : CGroupHom G H) (a b : G) : f (a + b) = f a + f b :=
  f.map_add' a b

/-- Preservation of special congruences. -/
theorem map_specialCong (f : CGroupHom G H) {a b : G} (h : CGroup.SpecialCong a b) :
    CGroup.SpecialCong (f a) (f b) :=
  f.map_specialCong' h

/-- Construct a `CGroupHom` from an additive congruence-preserving map that preserves `0` and `-`
up to special congruence. -/
def ofMapZeroNegSpecial (toFun : G → H)
    (map_rel' : ∀ {a b : G}, CGroup.rel a b → CGroup.rel (toFun a) (toFun b))
    (map_add' : ∀ a b : G, toFun (a + b) = toFun a + toFun b)
    (map_zero : CGroup.SpecialCong (toFun 0) 0)
    (map_neg : ∀ a : G, CGroup.SpecialCong (toFun (-a)) (-toFun a)) :
    CGroupHom G H where
  toFun := toFun
  map_rel' := map_rel'
  map_add' := map_add'
  map_specialCong' := by
    intro a b h
    induction h with
    | refl x => exact CGroup.SpecialCong.refl _
    | symm _ ih => exact CGroup.SpecialCong.symm ih
    | trans _ _ ih₁ ih₂ => exact CGroup.SpecialCong.trans ih₁ ih₂
    | add _ _ ih₁ ih₂ =>
      rw [map_add', map_add']
      exact CGroup.SpecialCong.add ih₁ ih₂
    | assoc x y z =>
      rw [map_add', map_add', map_add', map_add']
      exact CGroup.SpecialCong.assoc _ _ _
    | add_zero x =>
      rw [map_add']
      exact CGroup.SpecialCong.trans
        (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _) map_zero)
        (CGroup.SpecialCong.add_zero _)
    | zero_add x =>
      rw [map_add']
      exact CGroup.SpecialCong.trans
        (CGroup.SpecialCong.add map_zero (CGroup.SpecialCong.refl _))
        (CGroup.SpecialCong.zero_add _)
    | add_neg x =>
      rw [map_add']
      exact CGroup.SpecialCong.trans
        (CGroup.SpecialCong.add (CGroup.SpecialCong.refl _) (map_neg x))
        (CGroup.SpecialCong.trans (CGroup.SpecialCong.add_neg _) (CGroup.SpecialCong.symm map_zero))
    | neg_add x =>
      rw [map_add']
      exact CGroup.SpecialCong.trans
        (CGroup.SpecialCong.add (map_neg x) (CGroup.SpecialCong.refl _))
        (CGroup.SpecialCong.trans (CGroup.SpecialCong.neg_add _) (CGroup.SpecialCong.symm map_zero))

@[simp]
theorem ofMapZeroNegSpecial_apply (toFun : G → H)
    (map_rel' : ∀ {a b : G}, CGroup.rel a b → CGroup.rel (toFun a) (toFun b))
    (map_add' : ∀ a b : G, toFun (a + b) = toFun a + toFun b)
    (map_zero : CGroup.SpecialCong (toFun 0) 0)
    (map_neg : ∀ a : G, CGroup.SpecialCong (toFun (-a)) (-toFun a)) (a : G) :
    ofMapZeroNegSpecial toFun map_rel' map_add' map_zero map_neg a = toFun a :=
  rfl

/-- Identity c-group morphism. -/
def id : CGroupHom G G where
  toFun a := a
  map_rel' h := h
  map_add' _ _ := rfl
  map_specialCong' h := h

@[simp]
theorem id_apply (a : G) : (id (G := G)) a = a := rfl

/-- Composition of c-group morphisms. -/
def comp (g : CGroupHom H K) (f : CGroupHom G H) : CGroupHom G K where
  toFun a := g (f a)
  map_rel' h := g.map_rel (f.map_rel h)
  map_add' a b := by rw [f.map_add, g.map_add]
  map_specialCong' h := g.map_specialCong (f.map_specialCong h)

@[simp]
theorem comp_apply (g : CGroupHom H K) (f : CGroupHom G H) (a : G) :
    comp g f a = g (f a) := rfl

/-- Every c-group morphism carries `0` to an element specially congruent to `0`:
$f(0) \approx 0$. -/
theorem map_zero_specialCong (f : CGroupHom G H) : CGroup.SpecialCong (f 0) 0 := by
  have h1 : CGroup.SpecialCong (f 0 + f 0) (f 0) := by
    rw [← f.map_add]
    exact f.map_specialCong (CGroup.SpecialCong.add_zero 0)
  exact CGroup.SpecialCong.of_add_right (c := f 0)
    (CGroup.SpecialCong.trans h1 (CGroup.SpecialCong.symm (CGroup.SpecialCong.zero_add (f 0))))

/-- Preservation of zero up to `rel`. -/
theorem map_zero_rel (f : CGroupHom G H) : CGroup.rel (f 0) 0 :=
  f.map_zero_specialCong.to_rel

/-- Preservation of negation up to special congruence: $f(-a) \approx -f(a)$. -/
theorem map_neg_specialCong (f : CGroupHom G H) (a : G) :
    CGroup.SpecialCong (f (-a)) (-f a) := by
  apply CGroup.SpecialCong.of_add_left (c := f a)
  have h1 : CGroup.SpecialCong (f a + f (-a)) 0 := by
    rw [← f.map_add]
    exact CGroup.SpecialCong.trans
      (f.map_specialCong (CGroup.SpecialCong.add_neg a)) f.map_zero_specialCong
  exact CGroup.SpecialCong.trans h1 (CGroup.SpecialCong.symm (CGroup.SpecialCong.add_neg (f a)))

/-- Preservation of negation up to `rel`. -/
theorem map_neg_rel (f : CGroupHom G H) (a : G) : CGroup.rel (f (-a)) (-f a) :=
  (f.map_neg_specialCong a).to_rel

/-- Two c-group morphisms are congruent (`f ~ g`) if they take congruent values everywhere. -/
def HomRel (f g : CGroupHom G H) : Prop :=
  ∀ a : G, CGroup.rel (f a) (g a)

/-- Definitional unfolding of `HomRel`. -/
theorem homRel_def (f g : CGroupHom G H) :
    HomRel f g ↔ ∀ a : G, CGroup.rel (f a) (g a) :=
  Iff.rfl

/-- A c-group morphism `f : G → H` is a **c-isomorphism** if there exists a morphism
`f' : H → G` such that `f ∘ f' ~ id` and `f' ∘ f ~ id`. -/
def IsCGroupIso (f : CGroupHom G H) : Prop :=
  ∃ f' : CGroupHom H G, HomRel (f.comp f') (id (G := H)) ∧ HomRel (f'.comp f) (id (G := G))

/-- The **c-kernel** $\mathrm{cKer}(f) = \{a \in G \mid f(a) \sim 0\}$ of a c-group morphism. -/
def cKer (f : CGroupHom G H) : Set G :=
  {a | CGroup.rel (f a) 0}

/-- Definitional unfolding of `cKer`. -/
@[simp]
theorem mem_cKer_iff (f : CGroupHom G H) (a : G) :
    a ∈ f.cKer ↔ CGroup.rel (f a) 0 :=
  Iff.rfl

/-- The **c-image** $\mathrm{cIm}(f) = \{b \in H \mid \exists a \in G, f(a) \sim b\}$ of a
c-group morphism. -/
def cIm (f : CGroupHom G H) : Set H :=
  {b | ∃ a : G, CGroup.rel (f a) b}

/-- Definitional unfolding of `cIm`. -/
@[simp]
theorem mem_cIm_iff (f : CGroupHom G H) (b : H) :
    b ∈ f.cIm ↔ ∃ a : G, CGroup.rel (f a) b :=
  Iff.rfl

end CGroupHom

/-- A **c-subgroup** $H \subseteq G$ of a c-group $G$: a subset closed under `+`,
containing `0`, and closed under `-` (so that it inherits a `CGroup` structure with the
restricted congruence relation). -/
structure CSubgroup (G : Type u) [CGroup G] where
  /-- Underlying subset of `G`. -/
  carrier : Set G
  /-- Closure under addition. -/
  add_mem' : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Containment of zero. -/
  zero_mem' : (0 : G) ∈ carrier
  /-- Closure under negation. -/
  neg_mem' : ∀ {a : G}, a ∈ carrier → -a ∈ carrier

namespace CSubgroup

variable {G : Type u} [CGroup G]

instance : SetLike (CSubgroup G) G where
  coe H := H.carrier
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

@[ext]
theorem ext {H₁ H₂ : CSubgroup G} (h : ∀ a, a ∈ H₁ ↔ a ∈ H₂) : H₁ = H₂ :=
  SetLike.ext h

/-- Induced `CGroup` structure on a `CSubgroup` with the restricted congruence relation. -/
instance instCGroup (H : CSubgroup G) : CGroup H where
  add a b := ⟨a.1 + b.1, H.add_mem' a.2 b.2⟩
  zero := ⟨0, H.zero_mem'⟩
  neg a := ⟨-a.1, H.neg_mem' a.2⟩
  rel a b := CGroup.rel a.1 b.1
  rel_equiv := ⟨fun a => CGroup.rel_refl a.1, fun h => CGroup.rel_symm h,
    fun h₁ h₂ => CGroup.rel_trans h₁ h₂⟩
  add_congr h₁ h₂ := CGroup.add_congr h₁ h₂
  add_assoc_rel a b c := CGroup.add_assoc_rel a.1 b.1 c.1
  add_zero_rel a := CGroup.add_zero_rel a.1
  zero_add_rel a := CGroup.zero_add_rel a.1
  add_neg_rel a := CGroup.add_neg_rel a.1
  neg_add_rel a := CGroup.neg_add_rel a.1

@[simp]
theorem coe_add (H : CSubgroup G) (a b : H) : ((a + b : H) : G) = (a : G) + (b : G) := rfl

@[simp]
theorem coe_zero (H : CSubgroup G) : ((0 : H) : G) = 0 := rfl

@[simp]
theorem coe_neg (H : CSubgroup G) (a : H) : ((-a : H) : G) = -(a : G) := rfl

/-- Canonical inclusion c-group morphism `H → G`. -/
def subtype (H : CSubgroup G) : CGroupHom H G where
  toFun a := a.1
  map_rel' h := h
  map_add' _ _ := rfl
  map_specialCong' := by
    intro a b h
    induction h with
    | refl _ => exact CGroup.SpecialCong.refl _
    | symm _ ih => exact CGroup.SpecialCong.symm ih
    | trans _ _ ih₁ ih₂ => exact CGroup.SpecialCong.trans ih₁ ih₂
    | add _ _ ih₁ ih₂ => exact CGroup.SpecialCong.add ih₁ ih₂
    | assoc x y z => exact CGroup.SpecialCong.assoc x.1 y.1 z.1
    | add_zero x => exact CGroup.SpecialCong.add_zero x.1
    | zero_add x => exact CGroup.SpecialCong.zero_add x.1
    | add_neg x => exact CGroup.SpecialCong.add_neg x.1
    | neg_add x => exact CGroup.SpecialCong.neg_add x.1

@[simp]
theorem subtype_apply (H : CSubgroup G) (a : H) : H.subtype a = a.1 := rfl

/-- A c-subgroup $H$ of $G$ is **normal** if $g + (h + (-g)) \widetilde{\in} H$
for all $h \in H$ and $g \in G$. -/
class IsNormal (H : CSubgroup G) : Prop where
  /-- Conjugation lands in the congruence closure of `H`. -/
  conj_memCong : ∀ (g : G) {h : G}, h ∈ H → CGroup.memCong (g + (h + (-g))) (H : Set G)

/-- A c-subgroup $H$ of $G$ is **perfect** if $g \widetilde{\in} H$ implies $g \in H$ for
all $g \in G$. -/
class IsPerfect (H : CSubgroup G) : Prop where
  /-- `H` is saturated with respect to `CGroup.rel`. -/
  mem_of_memCong : ∀ {g : G}, CGroup.memCong g (H : Set G) → g ∈ H

/-- Unfolding lemma for `IsNormal`. -/
@[simp]
theorem isNormal_iff (H : CSubgroup G) :
    IsNormal H ↔ ∀ (g : G) {h : G}, h ∈ H → CGroup.memCong (g + (h + (-g))) (H : Set G) :=
  ⟨fun h => h.conj_memCong, fun h => ⟨h⟩⟩

/-- Unfolding lemma for `IsPerfect`. -/
@[simp]
theorem isPerfect_iff (H : CSubgroup G) :
    IsPerfect H ↔ ∀ {g : G}, CGroup.memCong g (H : Set G) → g ∈ H :=
  ⟨fun h => h.mem_of_memCong, fun h => ⟨h⟩⟩

/-- If $H$ is both normal and perfect, then $g + (h + (-g)) \in H$ strictly for all $g \in G$
and $h \in H$. -/
theorem conj_mem (H : CSubgroup G) [IsNormal H] [IsPerfect H] (g : G) {h : G} (hh : h ∈ H) :
    g + (h + (-g)) ∈ H :=
  IsPerfect.mem_of_memCong (IsNormal.conj_memCong g hh)

end CSubgroup

namespace CGroupHom

variable {G : Type u} {H : Type v} [CGroup G] [CGroup H]

/-- The c-kernel of a c-group morphism as a `CSubgroup`. -/
def cKerSubgroup (f : CGroupHom G H) : CSubgroup G where
  carrier := f.cKer
  add_mem' := by
    intro a b ha hb
    rw [mem_cKer_iff, f.map_add]
    exact CGroup.rel_trans (CGroup.add_congr ha hb) (CGroup.add_zero_rel 0)
  zero_mem' := f.map_zero_rel
  neg_mem' := by
    intro a ha
    rw [mem_cKer_iff]
    exact CGroup.rel_trans (f.map_neg_rel a)
      (CGroup.rel_trans (CGroup.neg_congr ha) CGroup.neg_zero_rel)

/-- The c-kernel of a c-group morphism is a perfect c-subgroup. -/
instance isPerfect_cKerSubgroup (f : CGroupHom G H) : f.cKerSubgroup.IsPerfect where
  mem_of_memCong := by
    rintro g ⟨h, hh, hgh⟩
    exact CGroup.rel_trans (f.map_rel hgh) hh

/-- The c-kernel of a c-group morphism is a normal c-subgroup. -/
instance isNormal_cKerSubgroup (f : CGroupHom G H) : f.cKerSubgroup.IsNormal where
  conj_memCong := by
    intro g h hh
    refine ⟨g + (h + (-g)), ?_, CGroup.rel_refl _⟩
    change CGroup.rel (f (g + (h + (-g)))) 0
    rw [f.map_add, f.map_add]
    have h1 : CGroup.rel (f h + f (-g)) (-f g) :=
      CGroup.rel_trans (CGroup.add_congr hh (f.map_neg_rel g)) (CGroup.zero_add_rel (-f g))
    exact CGroup.rel_trans (CGroup.add_congr (CGroup.rel_refl (f g)) h1) (CGroup.add_neg_rel (f g))

/-- The c-image of a c-group morphism as a `CSubgroup`. -/
def cImSubgroup (f : CGroupHom G H) : CSubgroup H where
  carrier := f.cIm
  add_mem' := by
    rintro b₁ b₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [f.map_add]; exact CGroup.add_congr ha₁ ha₂⟩
  zero_mem' := ⟨0, f.map_zero_rel⟩
  neg_mem' := by
    rintro b ⟨a, ha⟩
    exact ⟨-a, CGroup.rel_trans (f.map_neg_rel a) (CGroup.neg_congr ha)⟩

/-- The c-image of a c-group morphism is a perfect c-subgroup. -/
instance isPerfect_cImSubgroup (f : CGroupHom G H) : f.cImSubgroup.IsPerfect where
  mem_of_memCong := by
    rintro b ⟨b', ⟨a, ha⟩, hbb'⟩
    exact ⟨a, CGroup.rel_trans ha (CGroup.rel_symm hbb')⟩

end CGroupHom

/-- Bundled category $\mathsf{cGr}$ of c-groups and c-group morphisms. -/
structure CGroupCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- `CGroup` instance on the carrier. -/
  [str : CGroup carrier]

attribute [local instance] CGroupCat.str

instance : CategoryTheory.Category CGroupCat.{u} where
  Hom G H := CGroupHom G.carrier H.carrier
  id _ := CGroupHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end Papers.arxiv_2402_07286
