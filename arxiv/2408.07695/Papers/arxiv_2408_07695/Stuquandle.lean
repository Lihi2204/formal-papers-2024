module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Bondarenko, Jose Ceniceros,
   Mohamed Elhamdadi, Brooke Jones, "Generalized Quandle Polynomials and Their Applications to
   Stuquandles, Stuck Links, and RNA Folding", arXiv:2408.07695,
   https://arxiv.org/abs/2408.07695. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Oriented Singquandles, Stuquandles, Substuquandles, and Homomorphisms

This module formalizes the algebraic structures introduced in Section 4 of Bondarenko, Ceniceros,
Elhamdadi, and Jones (`arXiv:2408.07695`): oriented singquandles, oriented stuquandles,
substuquandles, stuquandle homomorphisms and isomorphisms, the image substuquandle theorem, and
the generalized affine and Alexander oriented stuquandle families.

We build directly on the canonical `Quandle` typeclass from `Mathlib.Algebra.Quandle`, where the
right-action quandle operation $x \ast y$ (and its inverse $x \overline{\ast} y$) of the paper
corresponds to Mathlib's left-action notation `y ◃ x` (and `y ◃⁻¹ x`).

## Main declarations

- `Papers.arxiv_2408_07695.Singquandle`, `Papers.arxiv_2408_07695.Stuquandle`: typeclasses for
  oriented singquandles and oriented stuquandles extending `Quandle`.
- `Papers.arxiv_2408_07695.Substuquandle`,
  `Papers.arxiv_2408_07695.Substuquandle.instStuquandle`,
  `Papers.arxiv_2408_07695.Substuquandle.closure`: substuquandles, their induced stuquandle
  structure, complete lattice, and generated substuquandle closure.
- `Papers.arxiv_2408_07695.StuquandleHom`, `Papers.arxiv_2408_07695.StuquandleEquiv`,
  `Papers.arxiv_2408_07695.StuquandleHom.range`: stuquandle homomorphisms, isomorphisms, and the
  image substuquandle (`Lemma 4.6`).
- `Papers.arxiv_2408_07695.AffineStuquandle`,
  `Papers.arxiv_2408_07695.ZModAffineStuquandle`,
  `Papers.arxiv_2408_07695.AlexanderStuquandle`: module-theoretic affine oriented stuquandles,
  the $\mathbb{Z}_n$ generalized affine oriented stuquandle, and the Alexander oriented stuquandle
  over $\Lambda = \mathbb{Z}[t^{\pm 1}, v]$.

## Source correspondence

`main.tex` (`arXiv:2408.07695`, Section 4 `\label{sec4}`):
- Definition 4.1 (quandle / subquandle): `Quandle`, `Subquandle` (reused from Mathlib /
  `PaperLib.Algebra.Quandle.Subrack`).
- Definition 4.2 (`\label{singqdle}`, `\label{eq1}`–`\label{eq5}`): `Singquandle`.
- Definition 4.3 (`\label{stuquandle}`, `\label{eq6}`–`\label{eq10}`): `Stuquandle`.
- Definition 4.4 (substuquandle): `Substuquandle`, `Substuquandle.instStuquandle`.
- Definition 4.5 (`\label{homo}`, `\label{homomorphism1}`–`\label{homomorphismlast}`):
  `StuquandleHom`, `StuquandleEquiv`.
- Lemma 4.6: `StuquandleHom.range`, `StuquandleHom.coe_range`.
- Example 4.7 (`\label{generalizedaffinestuquandle}`, `\label{sing1}`–`\label{sing3}`):
  `AffineStuquandle`, `ZModAffineStuquandle`.
- Example 4.8 (Alexander oriented stuquandle): `AlexanderRing`, `alexanderAlpha`,
  `alexanderAlpha'`, `AlexanderStuquandle`.

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2408_07695

/-! ### Oriented Singquandles and Stuquandles -/

/-- An oriented singquandle is a quandle `(X, ◃)` (where `y ◃ x` represents the paper's right
action `x * y` and `y ◃⁻¹ x` represents `x \bar{*} y`) equipped with two binary operations
`R₁, R₂ : X → X → X` satisfying the five oriented singular Reidemeister axioms. -/
class Singquandle (X : Type*) extends Quandle X where
  /-- First binary operation `R₁` at a positive singular/stuck crossing. -/
  R₁ : X → X → X
  /-- Second binary operation `R₂` at a positive singular/stuck crossing. -/
  R₂ : X → X → X
  /-- Axiom (1): `R₁(x \bar{*} y, z) * y = R₁(x, z * y)`. -/
  sing_ax₁ : ∀ x y z : X, y ◃ R₁ (y ◃⁻¹ x) z = R₁ x (y ◃ z)
  /-- Axiom (2): `R₂(x \bar{*} y, z) = R₂(x, z * y) \bar{*} y`. -/
  sing_ax₂ : ∀ x y z : X, R₂ (y ◃⁻¹ x) z = y ◃⁻¹ R₂ x (y ◃ z)
  /-- Axiom (3): `(y \bar{*} R₁(x, z)) * x = (y * R₂(x, z)) \bar{*} z`. -/
  sing_ax₃ : ∀ x y z : X, x ◃ (R₁ x z ◃⁻¹ y) = z ◃⁻¹ (R₂ x z ◃ y)
  /-- Axiom (4): `R₂(x, y) = R₁(y, x * y)`. -/
  sing_ax₄ : ∀ x y : X, R₂ x y = R₁ y (y ◃ x)
  /-- Axiom (5): `R₁(x, y) * R₂(x, y) = R₂(y, x * y)`. -/
  sing_ax₅ : ∀ x y : X, R₂ x y ◃ R₁ x y = R₂ y (y ◃ x)

/-- An oriented stuquandle extends an oriented singquandle `(X, ◃, R₁, R₂)` with two additional
binary operations `R₃, R₄ : X → X → X` governing negative stuck crossings and satisfying the five
negative stuck Reidemeister axioms. -/
class Stuquandle (X : Type*) extends Singquandle X where
  /-- First binary operation `R₃` at a negative stuck crossing. -/
  R₃ : X → X → X
  /-- Second binary operation `R₄` at a negative stuck crossing. -/
  R₄ : X → X → X
  /-- Axiom (6): `R₃(y, x) * R₄(y, x) = R₄(x * y, y)`. -/
  stu_ax₆ : ∀ x y : X, R₄ y x ◃ R₃ y x = R₄ (y ◃ x) y
  /-- Axiom (7): `R₄(y, x) = R₃(x * y, y)`. -/
  stu_ax₇ : ∀ x y : X, R₄ y x = R₃ (y ◃ x) y
  /-- Axiom (8): `R₃(y * x, z) = R₃(y, z \bar{*} x) * x`. -/
  stu_ax₈ : ∀ x y z : X, R₃ (x ◃ y) z = x ◃ R₃ y (x ◃⁻¹ z)
  /-- Axiom (9): `R₄(y, z \bar{*} x) = R₄(y * x, z) \bar{*} x`. -/
  stu_ax₉ : ∀ x y z : X, R₄ y (x ◃⁻¹ z) = x ◃⁻¹ R₄ (x ◃ y) z
  /-- Axiom (10): `(x * R₄(y, z)) \bar{*} y = (x \bar{*} R₃(y, z)) * z`. -/
  stu_ax₁₀ : ∀ x y z : X, y ◃⁻¹ (R₄ y z ◃ x) = z ◃ (R₃ y z ◃⁻¹ x)

namespace Stuquandle

section Basic

variable {X : Type*} [Stuquandle X]

/-- Equivariant form of Axiom (1): `R₁(x * y, z * y) = R₁(x, z) * y`. -/
theorem R₁_act_eq (x y z : X) :
    Singquandle.R₁ (y ◃ x) (y ◃ z) = y ◃ Singquandle.R₁ x z := by
  have h := Singquandle.sing_ax₁ (y ◃ x) y z
  rw [Rack.invAct_act_eq] at h
  exact h.symm

/-- Equivariant form of Axiom (2): `R₂(x * y, z * y) = R₂(x, z) * y`. -/
theorem R₂_act_eq (x y z : X) :
    Singquandle.R₂ (y ◃ x) (y ◃ z) = y ◃ Singquandle.R₂ x z := by
  have h := Singquandle.sing_ax₂ (y ◃ x) y z
  rw [Rack.invAct_act_eq] at h
  have h' := congrArg (y ◃ ·) h
  rw [Rack.act_invAct_eq] at h'
  exact h'.symm

/-- Under-strand slide form of Axiom (3): `(w * R₁(x, z)) * R₂(x, z) = (w * x) * z`. -/
theorem act_R₂_act_R₁ (w x z : X) :
    Singquandle.R₂ x z ◃ (Singquandle.R₁ x z ◃ w) = z ◃ (x ◃ w) := by
  have h := Singquandle.sing_ax₃ x (Singquandle.R₁ x z ◃ w) z
  rw [Rack.invAct_act_eq] at h
  have h' := congrArg (z ◃ ·) h
  rw [Rack.act_invAct_eq] at h'
  exact h'.symm

/-- Equivariant form of Axiom (8): `R₃(y * x, z * x) = R₃(y, z) * x`. -/
theorem R₃_act_eq (x y z : X) :
    Stuquandle.R₃ (x ◃ y) (x ◃ z) = x ◃ Stuquandle.R₃ y z := by
  have h := Stuquandle.stu_ax₈ x y (x ◃ z)
  rw [Rack.invAct_act_eq] at h
  exact h

/-- Equivariant form of Axiom (9): `R₄(y * x, z * x) = R₄(y, z) * x`. -/
theorem R₄_act_eq (x y z : X) :
    Stuquandle.R₄ (x ◃ y) (x ◃ z) = x ◃ Stuquandle.R₄ y z := by
  have h := Stuquandle.stu_ax₉ x y (x ◃ z)
  rw [Rack.invAct_act_eq] at h
  rw [h, Rack.act_invAct_eq]

/-- Under-strand slide form of Axiom (10): `(w * R₃(y, z)) * R₄(y, z) = (w * z) * y`. -/
theorem act_R₄_act_R₃ (w y z : X) :
    Stuquandle.R₄ y z ◃ (Stuquandle.R₃ y z ◃ w) = y ◃ (z ◃ w) := by
  have h := Stuquandle.stu_ax₁₀ (Stuquandle.R₃ y z ◃ w) y z
  rw [Rack.invAct_act_eq] at h
  have h' := congrArg (y ◃ ·) h
  rw [Rack.act_invAct_eq] at h'
  exact h'

/-- Indexed family of the five binary operations `(*, R₁, R₂, R₃, R₄)` of a stuquandle in the
paper's argument order `(x, y)` (so index `0` is `x * y = y ◃ x`, and indices `1..4` are
`R₁..R₄`). -/
def op (i : Fin 5) (x y : X) : X :=
  match i with
  | ⟨0, _⟩ => y ◃ x
  | ⟨1, _⟩ => Singquandle.R₁ x y
  | ⟨2, _⟩ => Singquandle.R₂ x y
  | ⟨3, _⟩ => Stuquandle.R₃ x y
  | ⟨4, _⟩ => Stuquandle.R₄ x y

/-- Value of `Stuquandle.op 0`: the paper's right-action quandle operation `x * y = y ◃ x`. -/
@[simp, grind =] theorem op_zero (x y : X) : op 0 x y = y ◃ x := by rfl
/-- Value of `Stuquandle.op 1`: `R₁ x y`. -/
@[simp, grind =] theorem op_one (x y : X) : op 1 x y = Singquandle.R₁ x y := by rfl
/-- Value of `Stuquandle.op 2`: `R₂ x y`. -/
@[simp, grind =] theorem op_two (x y : X) : op 2 x y = Singquandle.R₂ x y := by rfl
/-- Value of `Stuquandle.op 3`: `R₃ x y`. -/
@[simp, grind =] theorem op_three (x y : X) : op 3 x y = Stuquandle.R₃ x y := by rfl
/-- Value of `Stuquandle.op 4`: `R₄ x y`. -/
@[simp, grind =] theorem op_four (x y : X) : op 4 x y = Stuquandle.R₄ x y := by rfl

end Basic

end Stuquandle

/-! ### Substuquandles -/

/-- A substuquandle of an oriented stuquandle `X` is a subquandle `S ⊆ X` closed under the four
operations `R₁, R₂, R₃, R₄`. -/
structure Substuquandle (X : Type*) [Stuquandle X] extends Subquandle X where
  /-- Closure under `R₁`. -/
  R₁_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → Singquandle.R₁ x y ∈ carrier
  /-- Closure under `R₂`. -/
  R₂_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → Singquandle.R₂ x y ∈ carrier
  /-- Closure under `R₃`. -/
  R₃_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → Stuquandle.R₃ x y ∈ carrier
  /-- Closure under `R₄`. -/
  R₄_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → Stuquandle.R₄ x y ∈ carrier

namespace Substuquandle

variable {X : Type*} [Stuquandle X]

/-- `SetLike` coercion identifying a `Substuquandle X` with its underlying subset of `X`. -/
instance instSetLike : SetLike (Substuquandle X) X where
  coe S := S.carrier
  coe_injective S T h := by
    cases S; cases T; congr
    exact SetLike.coe_injective h

/-- Partial order on `Substuquandle X` by set inclusion. -/
instance instPartialOrder : PartialOrder (Substuquandle X) := .ofSetLike (Substuquandle X)

/-- Membership in `S.toSubrack` coincides with `x ∈ S`. -/
@[simp, grind =] theorem mem_toSubrack {S : Substuquandle X} {x : X} :
    x ∈ S.toSubrack ↔ x ∈ S := Iff.rfl

/-- Membership in `S.carrier` coincides with `x ∈ S`. -/
@[grind =] theorem mem_carrier {S : Substuquandle X} {x : X} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

/-- Two substuquandles are equal iff they have the same elements. -/
@[ext] theorem ext {S T : Substuquandle X} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- Closure of a substuquandle under `◃`. -/
theorem act_mem (S : Substuquandle X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ◃ y ∈ S :=
  S.act_mem' hx hy

/-- Closure of a substuquandle under `◃⁻¹`. -/
theorem invAct_mem (S : Substuquandle X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ◃⁻¹ y ∈ S :=
  S.invAct_mem' hx hy

/-- Closure of a substuquandle under `R₁`. -/
theorem R₁_mem (S : Substuquandle X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Singquandle.R₁ x y ∈ S := S.R₁_mem' hx hy

/-- Closure of a substuquandle under `R₂`. -/
theorem R₂_mem (S : Substuquandle X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Singquandle.R₂ x y ∈ S := S.R₂_mem' hx hy

/-- Closure of a substuquandle under `R₃`. -/
theorem R₃_mem (S : Substuquandle X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Stuquandle.R₃ x y ∈ S := S.R₃_mem' hx hy

/-- Closure of a substuquandle under `R₄`. -/
theorem R₄_mem (S : Substuquandle X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Stuquandle.R₄ x y ∈ S := S.R₄_mem' hx hy

/-- Canonical `Quandle` instance on the subtype of a substuquandle `S`. -/
instance instQuandle (S : Substuquandle X) : Quandle S :=
  Subrack.instQuandle S.toSubrack

/-- Canonical `Singquandle` instance on the subtype of a substuquandle `S`. -/
instance instSingquandle (S : Substuquandle X) : Singquandle S where
  R₁ x y := ⟨Singquandle.R₁ x.1 y.1, S.R₁_mem x.2 y.2⟩
  R₂ x y := ⟨Singquandle.R₂ x.1 y.1, S.R₂_mem x.2 y.2⟩
  sing_ax₁ x y z := Subtype.ext (Singquandle.sing_ax₁ x.1 y.1 z.1)
  sing_ax₂ x y z := Subtype.ext (Singquandle.sing_ax₂ x.1 y.1 z.1)
  sing_ax₃ x y z := Subtype.ext (Singquandle.sing_ax₃ x.1 y.1 z.1)
  sing_ax₄ x y := Subtype.ext (Singquandle.sing_ax₄ x.1 y.1)
  sing_ax₅ x y := Subtype.ext (Singquandle.sing_ax₅ x.1 y.1)

/-- Canonical `Stuquandle` instance on the subtype of a substuquandle `S`. -/
instance instStuquandle (S : Substuquandle X) : Stuquandle S where
  R₃ x y := ⟨Stuquandle.R₃ x.1 y.1, S.R₃_mem x.2 y.2⟩
  R₄ x y := ⟨Stuquandle.R₄ x.1 y.1, S.R₄_mem x.2 y.2⟩
  stu_ax₆ x y := Subtype.ext (Stuquandle.stu_ax₆ x.1 y.1)
  stu_ax₇ x y := Subtype.ext (Stuquandle.stu_ax₇ x.1 y.1)
  stu_ax₈ x y z := Subtype.ext (Stuquandle.stu_ax₈ x.1 y.1 z.1)
  stu_ax₉ x y z := Subtype.ext (Stuquandle.stu_ax₉ x.1 y.1 z.1)
  stu_ax₁₀ x y z := Subtype.ext (Stuquandle.stu_ax₁₀ x.1 y.1 z.1)

/-- Coercion of `x ◃ y` in a substuquandle `S` to `X`. -/
@[simp, grind =] theorem coe_act (S : Substuquandle X) (x y : S) :
    ((x ◃ y : S) : X) = (x : X) ◃ (y : X) := by rfl

/-- Coercion of `x ◃⁻¹ y` in a substuquandle `S` to `X`. -/
@[simp, grind =] theorem coe_invAct (S : Substuquandle X) (x y : S) :
    ((x ◃⁻¹ y : S) : X) = (x : X) ◃⁻¹ (y : X) := by rfl

/-- Coercion of `R₁ x y` in a substuquandle `S` to `X`. -/
@[simp, grind =] theorem coe_R₁ (S : Substuquandle X) (x y : S) :
    ((Singquandle.R₁ x y : S) : X) = Singquandle.R₁ (x : X) (y : X) := by rfl

/-- Coercion of `R₂ x y` in a substuquandle `S` to `X`. -/
@[simp, grind =] theorem coe_R₂ (S : Substuquandle X) (x y : S) :
    ((Singquandle.R₂ x y : S) : X) = Singquandle.R₂ (x : X) (y : X) := by rfl

/-- Coercion of `R₃ x y` in a substuquandle `S` to `X`. -/
@[simp, grind =] theorem coe_R₃ (S : Substuquandle X) (x y : S) :
    ((Stuquandle.R₃ x y : S) : X) = Stuquandle.R₃ (x : X) (y : X) := by rfl

/-- Coercion of `R₄ x y` in a substuquandle `S` to `X`. -/
@[simp, grind =] theorem coe_R₄ (S : Substuquandle X) (x y : S) :
    ((Stuquandle.R₄ x y : S) : X) = Stuquandle.R₄ (x : X) (y : X) := by rfl

/-- Top substuquandle `⊤ = Set.univ`. -/
instance instTop : Top (Substuquandle X) where
  top := ⟨⊤, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Bottom substuquandle `⊥ = ∅`. -/
instance instBot : Bot (Substuquandle X) where
  bot := ⟨⊥, fun hx _ ↦ False.elim hx, fun hx _ ↦ False.elim hx,
    fun hx _ ↦ False.elim hx, fun hx _ ↦ False.elim hx⟩

/-- `Substuquandle X` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Substuquandle X) := ⟨⊥⟩

/-- Arbitrary intersection `sInf` of substuquandles. -/
instance instInfSet : InfSet (Substuquandle X) where
  sInf 𝒜 :=
    { carrier := ⋂ S ∈ 𝒜, (S : Set X)
      act_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.act_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      invAct_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.invAct_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      R₁_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.R₁_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      R₂_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.R₂_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      R₃_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.R₃_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      R₄_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.R₄_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS) }

/-- Complete lattice structure on `Substuquandle X`. -/
instance instCompleteLattice : CompleteLattice (Substuquandle X) :=
  completeLatticeOfInf (Substuquandle X) fun 𝒜 ↦ by
    refine ⟨fun S hS x hx ↦ Set.mem_iInter₂.1 hx S hS, fun T hT x hx ↦ ?_⟩
    exact Set.mem_iInter₂.2 fun S hS ↦ hT hS hx

/-- Every element of `X` belongs to the top substuquandle `⊤`. -/
@[simp] theorem mem_top (x : X) : x ∈ (⊤ : Substuquandle X) := by trivial

/-- Underlying set of `⊤ : Substuquandle X` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : Substuquandle X) : Set X) = Set.univ := by rfl

/-- No element of `X` belongs to `⊥`. -/
@[simp] theorem notMem_bot (x : X) : x ∉ (⊥ : Substuquandle X) := by exact id

/-- Underlying set of `⊥ : Substuquandle X` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : Substuquandle X) : Set X) = ∅ := by rfl

/-- Membership in `sInf 𝒜`. -/
@[simp] theorem mem_sInf {𝒜 : Set (Substuquandle X)} {x : X} :
    x ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, x ∈ S := by
  change x ∈ (⋂ S ∈ 𝒜, (S : Set X)) ↔ ∀ S ∈ 𝒜, x ∈ S
  exact Set.mem_iInter₂

/-- The smallest substuquandle of `X` containing a subset `A ⊆ X`. -/
def closure (A : Set X) : Substuquandle X :=
  sInf {S : Substuquandle X | A ⊆ S}

/-- Definitional unfolding of `Substuquandle.closure`. -/
theorem closure_def (A : Set X) : closure A = sInf {S : Substuquandle X | A ⊆ S} := by rfl

/-- Membership characterization for `Substuquandle.closure`. -/
@[simp] theorem mem_closure_iff {A : Set X} {x : X} :
    x ∈ closure A ↔ ∀ S : Substuquandle X, A ⊆ S → x ∈ S := by
  rw [closure_def, mem_sInf]
  rfl

/-- Every subset is contained in its substuquandle closure. -/
theorem subset_closure {A : Set X} : A ⊆ (closure A : Set X) :=
  fun _ hx ↦ mem_closure_iff.2 fun _ hS ↦ hS hx

/-- Adjunction `closure A ≤ S ↔ A ⊆ S`. -/
@[simp] theorem closure_le {A : Set X} {S : Substuquandle X} :
    closure A ≤ S ↔ A ⊆ S :=
  ⟨fun h ↦ subset_closure.trans h, fun h _ hx ↦ mem_closure_iff.1 hx S h⟩

/-- Monotonicity of `Substuquandle.closure`. -/
theorem closure_mono {A B : Set X} (h : A ⊆ B) : closure A ≤ closure B :=
  closure_le.2 (h.trans subset_closure)

/-- The substuquandle closure of a substuquandle is itself. -/
@[simp] theorem closure_eq (S : Substuquandle X) : closure (S : Set X) = S :=
  le_antisymm (closure_le.2 Set.Subset.rfl) subset_closure

/-- Construction of a substuquandle on a finite carrier from closure under `◃` and `R₁..R₄`
(closure under `◃⁻¹` follows automatically from finiteness). -/
def ofFinite (s : Set X) [Finite s]
    (hact : ∀ {x y : X}, x ∈ s → y ∈ s → x ◃ y ∈ s)
    (hR₁ : ∀ {x y : X}, x ∈ s → y ∈ s → Singquandle.R₁ x y ∈ s)
    (hR₂ : ∀ {x y : X}, x ∈ s → y ∈ s → Singquandle.R₂ x y ∈ s)
    (hR₃ : ∀ {x y : X}, x ∈ s → y ∈ s → Stuquandle.R₃ x y ∈ s)
    (hR₄ : ∀ {x y : X}, x ∈ s → y ∈ s → Stuquandle.R₄ x y ∈ s) :
    Substuquandle X where
  toSubrack := (⟨s, hact⟩ : Subshelf X).toSubrackOfFinite
  R₁_mem' := hR₁
  R₂_mem' := hR₂
  R₃_mem' := hR₃
  R₄_mem' := hR₄

/-- Membership in `Substuquandle.ofFinite`. -/
@[simp] theorem mem_ofFinite {s : Set X} [Finite s] {hact hR₁ hR₂ hR₃ hR₄} {x : X} :
    x ∈ ofFinite s hact hR₁ hR₂ hR₃ hR₄ ↔ x ∈ s := by rfl

end Substuquandle

/-! ### Stuquandle Homomorphisms and Isomorphisms -/

/-- A stuquandle homomorphism `f : X → Y` preserves the quandle operation `◃` and all four
additional operations `R₁, R₂, R₃, R₄`. -/
structure StuquandleHom (X Y : Type*) [Stuquandle X] [Stuquandle Y] extends X →◃ Y where
  /-- Preservation of `R₁`. -/
  map_R₁' : ∀ x y : X, toFun (Singquandle.R₁ x y) = Singquandle.R₁ (toFun x) (toFun y)
  /-- Preservation of `R₂`. -/
  map_R₂' : ∀ x y : X, toFun (Singquandle.R₂ x y) = Singquandle.R₂ (toFun x) (toFun y)
  /-- Preservation of `R₃`. -/
  map_R₃' : ∀ x y : X, toFun (Stuquandle.R₃ x y) = Stuquandle.R₃ (toFun x) (toFun y)
  /-- Preservation of `R₄`. -/
  map_R₄' : ∀ x y : X, toFun (Stuquandle.R₄ x y) = Stuquandle.R₄ (toFun x) (toFun y)

namespace StuquandleHom

variable {X Y Z W : Type*} [Stuquandle X] [Stuquandle Y] [Stuquandle Z] [Stuquandle W]

/-- `FunLike` instance for `StuquandleHom`. -/
instance instFunLike : FunLike (StuquandleHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- Coercion compatibility with `toShelfHom`. -/
@[simp] theorem coe_toShelfHom (f : StuquandleHom X Y) : ⇑f.toShelfHom = f := by rfl

/-- Extensionality for `StuquandleHom`. -/
@[ext] theorem ext {f g : StuquandleHom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A stuquandle homomorphism preserves `◃`. -/
@[simp, grind =] theorem map_act (f : StuquandleHom X Y) (x y : X) :
    f (x ◃ y) = f x ◃ f y := f.toShelfHom.map_act

/-- A stuquandle homomorphism automatically preserves `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : StuquandleHom X Y) (x y : X) :
    f (x ◃⁻¹ y) = f x ◃⁻¹ f y := f.toShelfHom.map_invAct x y

/-- A stuquandle homomorphism preserves `R₁`. -/
@[simp, grind =] theorem map_R₁ (f : StuquandleHom X Y) (x y : X) :
    f (Singquandle.R₁ x y) = Singquandle.R₁ (f x) (f y) := f.map_R₁' x y

/-- A stuquandle homomorphism preserves `R₂`. -/
@[simp, grind =] theorem map_R₂ (f : StuquandleHom X Y) (x y : X) :
    f (Singquandle.R₂ x y) = Singquandle.R₂ (f x) (f y) := f.map_R₂' x y

/-- A stuquandle homomorphism preserves `R₃`. -/
@[simp, grind =] theorem map_R₃ (f : StuquandleHom X Y) (x y : X) :
    f (Stuquandle.R₃ x y) = Stuquandle.R₃ (f x) (f y) := f.map_R₃' x y

/-- A stuquandle homomorphism preserves `R₄`. -/
@[simp, grind =] theorem map_R₄ (f : StuquandleHom X Y) (x y : X) :
    f (Stuquandle.R₄ x y) = Stuquandle.R₄ (f x) (f y) := f.map_R₄' x y

/-- A stuquandle homomorphism preserves all five indexed operations `Stuquandle.op i`. -/
@[simp, grind =] theorem map_op (f : StuquandleHom X Y) (i : Fin 5) (x y : X) :
    f (Stuquandle.op i x y) = Stuquandle.op i (f x) (f y) := by
  fin_cases i
  · exact f.map_act y x
  · exact f.map_R₁ x y
  · exact f.map_R₂ x y
  · exact f.map_R₃ x y
  · exact f.map_R₄ x y

variable (X) in
/-- Identity stuquandle homomorphism. -/
def id : StuquandleHom X X where
  toShelfHom := ShelfHom.id X
  map_R₁' _ _ := rfl
  map_R₂' _ _ := rfl
  map_R₃' _ _ := rfl
  map_R₄' _ _ := rfl

/-- Evaluation of `StuquandleHom.id`. -/
@[simp, grind =] theorem id_apply (x : X) : StuquandleHom.id X x = x := by rfl

/-- Composition of stuquandle homomorphisms. -/
def comp (g : StuquandleHom Y Z) (f : StuquandleHom X Y) : StuquandleHom X Z where
  toShelfHom := g.toShelfHom.comp f.toShelfHom
  map_R₁' x y := by
    change g (f (Singquandle.R₁ x y)) = Singquandle.R₁ (g (f x)) (g (f y))
    rw [f.map_R₁, g.map_R₁]
  map_R₂' x y := by
    change g (f (Singquandle.R₂ x y)) = Singquandle.R₂ (g (f x)) (g (f y))
    rw [f.map_R₂, g.map_R₂]
  map_R₃' x y := by
    change g (f (Stuquandle.R₃ x y)) = Stuquandle.R₃ (g (f x)) (g (f y))
    rw [f.map_R₃, g.map_R₃]
  map_R₄' x y := by
    change g (f (Stuquandle.R₄ x y)) = Stuquandle.R₄ (g (f x)) (g (f y))
    rw [f.map_R₄, g.map_R₄]

/-- Evaluation of `StuquandleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : StuquandleHom Y Z) (f : StuquandleHom X Y) (x : X) :
    g.comp f x = g (f x) := by rfl

/-- Right identity law for composition. -/
@[simp] theorem comp_id (f : StuquandleHom X Y) : f.comp (StuquandleHom.id X) = f := by
  ext x; rfl

/-- Left identity law for composition. -/
@[simp] theorem id_comp (f : StuquandleHom X Y) : (StuquandleHom.id Y).comp f = f := by
  ext x; rfl

/-- Associativity of composition. -/
theorem comp_assoc (h : StuquandleHom Z W) (g : StuquandleHom Y Z) (f : StuquandleHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

/-- The image of a stuquandle homomorphism `f : X → Y` is a substuquandle of `Y` (Lemma 4.6). -/
def range (f : StuquandleHom X Y) : Substuquandle Y where
  toSubrack := f.toShelfHom.rackRange
  R₁_mem' := by
    intro a b ha hb
    obtain ⟨x, hx⟩ := f.toShelfHom.mem_rackRange.1 ha
    obtain ⟨y, hy⟩ := f.toShelfHom.mem_rackRange.1 hb
    exact f.toShelfHom.mem_rackRange.2 ⟨Singquandle.R₁ x y, by rw [← hx, ← hy]; exact f.map_R₁ x y⟩
  R₂_mem' := by
    intro a b ha hb
    obtain ⟨x, hx⟩ := f.toShelfHom.mem_rackRange.1 ha
    obtain ⟨y, hy⟩ := f.toShelfHom.mem_rackRange.1 hb
    exact f.toShelfHom.mem_rackRange.2 ⟨Singquandle.R₂ x y, by rw [← hx, ← hy]; exact f.map_R₂ x y⟩
  R₃_mem' := by
    intro a b ha hb
    obtain ⟨x, hx⟩ := f.toShelfHom.mem_rackRange.1 ha
    obtain ⟨y, hy⟩ := f.toShelfHom.mem_rackRange.1 hb
    exact f.toShelfHom.mem_rackRange.2 ⟨Stuquandle.R₃ x y, by rw [← hx, ← hy]; exact f.map_R₃ x y⟩
  R₄_mem' := by
    intro a b ha hb
    obtain ⟨x, hx⟩ := f.toShelfHom.mem_rackRange.1 ha
    obtain ⟨y, hy⟩ := f.toShelfHom.mem_rackRange.1 hb
    exact f.toShelfHom.mem_rackRange.2 ⟨Stuquandle.R₄ x y, by rw [← hx, ← hy]; exact f.map_R₄ x y⟩

/-- Membership in `f.range`. -/
@[simp, grind =] theorem mem_range {f : StuquandleHom X Y} {y : Y} :
    y ∈ f.range ↔ ∃ x : X, f x = y := by
  change y ∈ f.toShelfHom.rackRange ↔ ∃ x : X, f x = y
  exact f.toShelfHom.mem_rackRange

/-- Underlying set of `f.range` is `Set.range f`. -/
@[simp] theorem coe_range (f : StuquandleHom X Y) : (f.range : Set Y) = Set.range f := by
  ext y; simp

/-- Precomposing with a surjective stuquandle homomorphism leaves `range` unchanged. -/
theorem range_comp_of_surjective (g : StuquandleHom Y Z) {f : StuquandleHom X Y}
    (hf : Function.Surjective f) : (g.comp f).range = g.range := by
  ext z
  simp only [mem_range, comp_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨f x, rfl⟩
  · rintro ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, rfl⟩

/-- Canonical inclusion homomorphism from a substuquandle `S` into `X`. -/
def subtype (S : Substuquandle X) : StuquandleHom S X where
  toShelfHom := S.toSubrack.subtype
  map_R₁' _ _ := rfl
  map_R₂' _ _ := rfl
  map_R₃' _ _ := rfl
  map_R₄' _ _ := rfl

/-- Evaluation of `StuquandleHom.subtype`. -/
@[simp, grind =] theorem subtype_apply (S : Substuquandle X) (x : S) :
    subtype S x = x.1 := by rfl

end StuquandleHom

/-- A stuquandle isomorphism between `X` and `Y` is a bijective stuquandle homomorphism. -/
structure StuquandleEquiv (X Y : Type*) [Stuquandle X] [Stuquandle Y]
    extends X ≃ Y, StuquandleHom X Y

/-- Underlying `StuquandleHom` of a `StuquandleEquiv`. -/
add_decl_doc StuquandleEquiv.toStuquandleHom

namespace StuquandleEquiv

variable {X Y Z : Type*} [Stuquandle X] [Stuquandle Y] [Stuquandle Z]

/-- `EquivLike` instance for `StuquandleEquiv`. -/
instance instEquivLike : EquivLike (StuquandleEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact Equiv.coe_fn_injective h₁

/-- Underlying `Equiv` coercion compatibility. -/
@[simp] theorem coe_toEquiv (e : StuquandleEquiv X Y) : ⇑e.toEquiv = e := by rfl

/-- Underlying `StuquandleHom` coercion compatibility. -/
@[simp] theorem coe_toStuquandleHom (e : StuquandleEquiv X Y) : ⇑e.toStuquandleHom = e := by rfl

/-- Extensionality for `StuquandleEquiv`. -/
@[ext] theorem ext {e₁ e₂ : StuquandleEquiv X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Preservation of `◃`. -/
@[simp, grind =] theorem map_act (e : StuquandleEquiv X Y) (x y : X) :
    e (x ◃ y) = e x ◃ e y := e.toStuquandleHom.map_act x y

/-- Preservation of `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (e : StuquandleEquiv X Y) (x y : X) :
    e (x ◃⁻¹ y) = e x ◃⁻¹ e y := e.toStuquandleHom.map_invAct x y

/-- Preservation of `R₁`. -/
@[simp, grind =] theorem map_R₁ (e : StuquandleEquiv X Y) (x y : X) :
    e (Singquandle.R₁ x y) = Singquandle.R₁ (e x) (e y) := e.toStuquandleHom.map_R₁ x y

/-- Preservation of `R₂`. -/
@[simp, grind =] theorem map_R₂ (e : StuquandleEquiv X Y) (x y : X) :
    e (Singquandle.R₂ x y) = Singquandle.R₂ (e x) (e y) := e.toStuquandleHom.map_R₂ x y

/-- Preservation of `R₃`. -/
@[simp, grind =] theorem map_R₃ (e : StuquandleEquiv X Y) (x y : X) :
    e (Stuquandle.R₃ x y) = Stuquandle.R₃ (e x) (e y) := e.toStuquandleHom.map_R₃ x y

/-- Preservation of `R₄`. -/
@[simp, grind =] theorem map_R₄ (e : StuquandleEquiv X Y) (x y : X) :
    e (Stuquandle.R₄ x y) = Stuquandle.R₄ (e x) (e y) := e.toStuquandleHom.map_R₄ x y

/-- Preservation of all five indexed operations `Stuquandle.op i`. -/
@[simp, grind =] theorem map_op (e : StuquandleEquiv X Y) (i : Fin 5) (x y : X) :
    e (Stuquandle.op i x y) = Stuquandle.op i (e x) (e y) :=
  e.toStuquandleHom.map_op i x y

variable (X) in
/-- Reflexivity of stuquandle isomorphism. -/
def refl : StuquandleEquiv X X where
  toEquiv := Equiv.refl X
  map_act' := rfl
  map_R₁' _ _ := rfl
  map_R₂' _ _ := rfl
  map_R₃' _ _ := rfl
  map_R₄' _ _ := rfl

/-- Symmetry (inverse) of a stuquandle isomorphism. -/
def symm (e : StuquandleEquiv X Y) : StuquandleEquiv Y X where
  toEquiv := e.toEquiv.symm
  map_act' := by
    intro x y
    apply e.injective
    change e (e.toEquiv.symm (x ◃ y)) = e (e.toEquiv.symm x ◃ e.toEquiv.symm y)
    rw [e.map_act, ← coe_toEquiv]
    simp
  map_R₁' := by
    intro x y
    apply e.injective
    change e (e.toEquiv.symm (Singquandle.R₁ x y)) =
      e (Singquandle.R₁ (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_R₁, ← coe_toEquiv]
    simp
  map_R₂' := by
    intro x y
    apply e.injective
    change e (e.toEquiv.symm (Singquandle.R₂ x y)) =
      e (Singquandle.R₂ (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_R₂, ← coe_toEquiv]
    simp
  map_R₃' := by
    intro x y
    apply e.injective
    change e (e.toEquiv.symm (Stuquandle.R₃ x y)) =
      e (Stuquandle.R₃ (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_R₃, ← coe_toEquiv]
    simp
  map_R₄' := by
    intro x y
    apply e.injective
    change e (e.toEquiv.symm (Stuquandle.R₄ x y)) =
      e (Stuquandle.R₄ (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_R₄, ← coe_toEquiv]
    simp

/-- Transitivity (composition) of stuquandle isomorphisms. -/
def trans (e₁ : StuquandleEquiv X Y) (e₂ : StuquandleEquiv Y Z) : StuquandleEquiv X Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_act' := by
    intro x y
    change e₂ (e₁ (x ◃ y)) = e₂ (e₁ x) ◃ e₂ (e₁ y)
    rw [e₁.map_act, e₂.map_act]
  map_R₁' := by
    intro x y
    change e₂ (e₁ (Singquandle.R₁ x y)) = Singquandle.R₁ (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_R₁, e₂.map_R₁]
  map_R₂' := by
    intro x y
    change e₂ (e₁ (Singquandle.R₂ x y)) = Singquandle.R₂ (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_R₂, e₂.map_R₂]
  map_R₃' := by
    intro x y
    change e₂ (e₁ (Stuquandle.R₃ x y)) = Stuquandle.R₃ (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_R₃, e₂.map_R₃]
  map_R₄' := by
    intro x y
    change e₂ (e₁ (Stuquandle.R₄ x y)) = Stuquandle.R₄ (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_R₄, e₂.map_R₄]

/-- Construct a `StuquandleEquiv` from a bijective `StuquandleHom`. -/
noncomputable def ofBijective (f : StuquandleHom X Y) (hf : Function.Bijective f) :
    StuquandleEquiv X Y where
  toEquiv := Equiv.ofBijective f hf
  map_act' := f.map_act'
  map_R₁' := f.map_R₁'
  map_R₂' := f.map_R₂'
  map_R₃' := f.map_R₃'
  map_R₄' := f.map_R₄'

/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =] theorem symm_apply_apply (e : StuquandleEquiv X Y) (x : X) :
    e.symm (e x) = x := e.left_inv x

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =] theorem apply_symm_apply (e : StuquandleEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.right_inv y

/-- Evaluation of `StuquandleEquiv.refl`. -/
@[simp] theorem refl_apply (x : X) : refl X x = x := by rfl

/-- Evaluation of `StuquandleEquiv.trans`. -/
@[simp] theorem trans_apply (e₁ : StuquandleEquiv X Y) (e₂ : StuquandleEquiv Y Z) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl

end StuquandleEquiv

/-! ### Generalized Affine and Alexander Oriented Stuquandles -/

/-- Type wrapper equipping an `R`-module `M` over a commutative ring `R`, a unit `a : Rˣ`, and
arbitrary scalars `b, e : R` with the generalized affine oriented stuquandle structure:
- `x * y = a • x + (1 - a) • y` (i.e., `y ◃ x = a • x + (1 - a) • y`),
- `R₁(x, y) = b • x + (1 - b) • y`,
- `R₂(x, y) = (a * (1 - b)) • x + (1 - a * (1 - b)) • y`,
- `R₃(x, y) = (1 - e) • x + e • y`,
- `R₄(x, y) = (1 - a * (1 - e)) • x + (a * (1 - e)) • y`. -/
@[ext]
structure AffineStuquandle (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (a : Rˣ) (b e : R) where
  /-- Wraps an element of `M` into `AffineStuquandle R M a b e`. -/
  ofVal ::
  /-- Extracts the underlying element of `M`. -/
  val : M

namespace AffineStuquandle

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a : Rˣ} {b e : R}

/-- Extracting `.val` after `ofVal`. -/
@[simp] theorem val_ofVal (m : M) : (ofVal m : AffineStuquandle R M a b e).val = m := rfl

/-- Wrapping `x.val` recovers `x`. -/
@[simp] theorem ofVal_val (x : AffineStuquandle R M a b e) : ofVal x.val = x := rfl

variable (R M a b e) in
/-- Canonical bijection between `AffineStuquandle R M a b e` and `M`. -/
def equiv : AffineStuquandle R M a b e ≃ M := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `AffineStuquandle.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : AffineStuquandle R M a b e) :
    equiv R M a b e x = x.val := by rfl

/-- Evaluation of `(AffineStuquandle.equiv).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (m : M) :
    (equiv R M a b e).symm m = ofVal m := by rfl

/-- `AffineStuquandle` is inhabited by `ofVal 0`. -/
instance instInhabited : Inhabited (AffineStuquandle R M a b e) := ⟨ofVal 0⟩

/-- `AffineStuquandle` is finite whenever `M` is finite. -/
instance instFinite [Finite M] : Finite (AffineStuquandle R M a b e) :=
  Finite.of_equiv M (equiv R M a b e).symm

/-- `AffineStuquandle` inherits `Fintype` from `M`. -/
instance instFintype [Fintype M] : Fintype (AffineStuquandle R M a b e) :=
  Fintype.ofEquiv M (equiv R M a b e).symm

/-- `AffineStuquandle` inherits `DecidableEq` from `M`. -/
instance instDecidableEq [DecidableEq M] : DecidableEq (AffineStuquandle R M a b e) :=
  (equiv R M a b e).decidableEq

/-- Canonical `Quandle` instance on `AffineStuquandle R M a b e`, coinciding with
`Quandle.Alexander R M a`. -/
instance instQuandle : Quandle (AffineStuquandle R M a b e) where
  act y x := ofVal ((a : R) • x.val + (1 - (a : R)) • y.val)
  invAct y x := ofVal ((↑a⁻¹ : R) • x.val + (1 - (↑a⁻¹ : R)) • y.val)
  self_distrib := by
    intro z y x; ext; dsimp; module
  left_inv x y := by
    ext; dsimp
    have h : (↑a⁻¹ : R) * (a : R) = 1 := Units.inv_mul a
    calc (↑a⁻¹ : R) • ((a : R) • y.val + (1 - (a : R)) • x.val) + (1 - (↑a⁻¹ : R)) • x.val
        = ((↑a⁻¹ : R) * (a : R)) • y.val + (1 - (↑a⁻¹ : R) * (a : R)) • x.val := by module
      _ = y.val := by rw [h]; module
  right_inv x y := by
    ext; dsimp
    have h : (a : R) * (↑a⁻¹ : R) = 1 := Units.mul_inv a
    calc (a : R) • ((↑a⁻¹ : R) • y.val + (1 - (↑a⁻¹ : R)) • x.val) + (1 - (a : R)) • x.val
        = ((a : R) * (↑a⁻¹ : R)) • y.val + (1 - (a : R) * (↑a⁻¹ : R)) • x.val := by module
      _ = y.val := by rw [h]; module
  fix := AffineStuquandle.ext (by dsimp; module)

/-- Canonical `Singquandle` instance on `AffineStuquandle R M a b e`. -/
instance instSingquandle : Singquandle (AffineStuquandle R M a b e) where
  R₁ x y := ofVal (b • x.val + (1 - b) • y.val)
  R₂ x y := ofVal ((a * (1 - b)) • x.val + (1 - a * (1 - b)) • y.val)
  sing_ax₁ := by
    intro x y z; ext
    change (a : R) • (b • ((↑a⁻¹ : R) • x.val + (1 - (↑a⁻¹ : R)) • y.val) + (1 - b) • z.val) +
      (1 - (a : R)) • y.val =
      b • x.val + (1 - b) • ((a : R) • z.val + (1 - (a : R)) • y.val)
    have h : (a : R) * (↑a⁻¹ : R) = 1 := Units.mul_inv a
    calc (a : R) • (b • ((↑a⁻¹ : R) • x.val + (1 - (↑a⁻¹ : R)) • y.val) + (1 - b) • z.val) +
          (1 - (a : R)) • y.val
        = (b * ((a : R) * (↑a⁻¹ : R))) • x.val +
            (b * ((a : R) - (a : R) * (↑a⁻¹ : R)) + (1 - (a : R))) • y.val +
            ((1 - b) * (a : R)) • z.val := by module
      _ = b • x.val + (1 - b) • ((a : R) • z.val + (1 - (a : R)) • y.val) := by
            rw [h]; module
  sing_ax₂ := by
    intro x y z; ext
    change ((a : R) * (1 - b)) • ((↑a⁻¹ : R) • x.val + (1 - (↑a⁻¹ : R)) • y.val) +
      (1 - (a : R) * (1 - b)) • z.val =
      (↑a⁻¹ : R) • (((a : R) * (1 - b)) • x.val +
        (1 - (a : R) * (1 - b)) • ((a : R) • z.val + (1 - (a : R)) • y.val)) +
      (1 - (↑a⁻¹ : R)) • y.val
    have h : (↑a⁻¹ : R) * (a : R) = 1 := Units.inv_mul a
    have hy : (a : R) * (1 - b) * (1 - (↑a⁻¹ : R)) =
        (↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (1 - (a : R))) + (1 - (↑a⁻¹ : R)) := by
      calc (a : R) * (1 - b) * (1 - (↑a⁻¹ : R))
          = (1 - b) * ((a : R) - (↑a⁻¹ : R) * (a : R)) := by ring
        _ = (1 - b) * ((a : R) - 1) := by rw [h]
        _ = ((↑a⁻¹ : R) * (a : R)) * ((1 - b) * ((a : R) - 1)) := by rw [h, one_mul]
        _ = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (1 - (a : R))) +
              (1 - (↑a⁻¹ : R)) - (1 - (↑a⁻¹ : R) * (a : R)) := by ring
        _ = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (1 - (a : R))) + (1 - (↑a⁻¹ : R)) := by
              rw [h]; ring
    have hz : 1 - (a : R) * (1 - b) = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (a : R)) := by
      calc 1 - (a : R) * (1 - b) = ((↑a⁻¹ : R) * (a : R)) * (1 - (a : R) * (1 - b)) := by
            rw [h, one_mul]
        _ = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (a : R)) := by ring
    calc ((a : R) * (1 - b)) • ((↑a⁻¹ : R) • x.val + (1 - (↑a⁻¹ : R)) • y.val) +
          (1 - (a : R) * (1 - b)) • z.val
        = ((↑a⁻¹ : R) * ((a : R) * (1 - b))) • x.val +
            ((a : R) * (1 - b) * (1 - (↑a⁻¹ : R))) • y.val +
            (1 - (a : R) * (1 - b)) • z.val := by module
      _ = ((↑a⁻¹ : R) * ((a : R) * (1 - b))) • x.val +
            ((↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (1 - (a : R))) + (1 - (↑a⁻¹ : R))) • y.val +
            ((↑a⁻¹ : R) * ((1 - (a : R) * (1 - b)) * (a : R))) • z.val := by
          congr 1
          · congr 1; exact congrArg (· • y.val) hy
          · exact congrArg (· • z.val) hz
      _ = (↑a⁻¹ : R) • (((a : R) * (1 - b)) • x.val +
            (1 - (a : R) * (1 - b)) • ((a : R) • z.val + (1 - (a : R)) • y.val)) +
            (1 - (↑a⁻¹ : R)) • y.val := by module
  sing_ax₃ := by
    intro x y z; ext
    change (a : R) • ((↑a⁻¹ : R) • y.val + (1 - (↑a⁻¹ : R)) • (b • x.val + (1 - b) • z.val)) +
      (1 - (a : R)) • x.val =
      (↑a⁻¹ : R) • ((a : R) • y.val +
        (1 - (a : R)) • (((a : R) * (1 - b)) • x.val + (1 - (a : R) * (1 - b)) • z.val)) +
      (1 - (↑a⁻¹ : R)) • z.val
    have h : (↑a⁻¹ : R) * (a : R) = 1 := Units.inv_mul a
    have hx : (a : R) * ((1 - (↑a⁻¹ : R)) * b) + (1 - (a : R)) =
        (↑a⁻¹ : R) * ((1 - (a : R)) * ((a : R) * (1 - b))) := by
      calc (a : R) * ((1 - (↑a⁻¹ : R)) * b) + (1 - (a : R))
          = ((a : R) - (↑a⁻¹ : R) * (a : R)) * b + (1 - (a : R)) := by ring
        _ = ((a : R) - 1) * b + (1 - (a : R)) := by rw [h]
        _ = ((↑a⁻¹ : R) * (a : R)) * ((1 - (a : R)) * (1 - b)) := by rw [h]; ring
        _ = (↑a⁻¹ : R) * ((1 - (a : R)) * ((a : R) * (1 - b))) := by ring
    have hz : (a : R) * ((1 - (↑a⁻¹ : R)) * (1 - b)) =
        (↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - b))) + (1 - (↑a⁻¹ : R)) := by
      calc (a : R) * ((1 - (↑a⁻¹ : R)) * (1 - b))
          = ((a : R) - (↑a⁻¹ : R) * (a : R)) * (1 - b) := by ring
        _ = ((a : R) - 1) * (1 - b) := by rw [h]
        _ = ((↑a⁻¹ : R) * (a : R)) * (((a : R) - 1) * (1 - b)) := by rw [h, one_mul]
        _ = (↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - b))) +
              (1 - (↑a⁻¹ : R)) - (1 - (↑a⁻¹ : R) * (a : R)) := by ring
        _ = (↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - b))) + (1 - (↑a⁻¹ : R)) := by
              rw [h]; ring
    calc (a : R) • ((↑a⁻¹ : R) • y.val + (1 - (↑a⁻¹ : R)) • (b • x.val + (1 - b) • z.val)) +
          (1 - (a : R)) • x.val
        = ((a : R) * ((1 - (↑a⁻¹ : R)) * b) + (1 - (a : R))) • x.val +
            ((a : R) * (↑a⁻¹ : R)) • y.val +
            ((a : R) * ((1 - (↑a⁻¹ : R)) * (1 - b))) • z.val := by module
      _ = ((↑a⁻¹ : R) * ((1 - (a : R)) * ((a : R) * (1 - b)))) • x.val +
            ((a : R) * (↑a⁻¹ : R)) • y.val +
            ((↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - b))) + (1 - (↑a⁻¹ : R))) • z.val :=
          by rw [hx, hz]
      _ = (↑a⁻¹ : R) • ((a : R) • y.val +
            (1 - (a : R)) • (((a : R) * (1 - b)) • x.val + (1 - (a : R) * (1 - b)) • z.val)) +
            (1 - (↑a⁻¹ : R)) • z.val := by module
  sing_ax₄ := by
    intro x y; ext
    change ((a : R) * (1 - b)) • x.val + (1 - (a : R) * (1 - b)) • y.val =
      b • y.val + (1 - b) • ((a : R) • x.val + (1 - (a : R)) • y.val)
    module
  sing_ax₅ := by
    intro x y; ext
    change (a : R) • (b • x.val + (1 - b) • y.val) +
      (1 - (a : R)) • (((a : R) * (1 - b)) • x.val + (1 - (a : R) * (1 - b)) • y.val) =
      ((a : R) * (1 - b)) • y.val +
        (1 - (a : R) * (1 - b)) • ((a : R) • x.val + (1 - (a : R)) • y.val)
    module

/-- Canonical `Stuquandle` instance on `AffineStuquandle R M a b e` (generalizing Examples 4.7
and 4.8). -/
instance instStuquandle : Stuquandle (AffineStuquandle R M a b e) where
  R₃ x y := ofVal ((1 - e) • x.val + e • y.val)
  R₄ x y := ofVal ((1 - a * (1 - e)) • x.val + (a * (1 - e)) • y.val)
  stu_ax₆ := by
    intro x y; ext
    change (a : R) • ((1 - e) • y.val + e • x.val) +
      (1 - (a : R)) • ((1 - (a : R) * (1 - e)) • y.val + ((a : R) * (1 - e)) • x.val) =
      (1 - (a : R) * (1 - e)) • ((a : R) • x.val + (1 - (a : R)) • y.val) +
        ((a : R) * (1 - e)) • y.val
    module
  stu_ax₇ := by
    intro x y; ext
    change (1 - (a : R) * (1 - e)) • y.val + ((a : R) * (1 - e)) • x.val =
      (1 - e) • ((a : R) • x.val + (1 - (a : R)) • y.val) + e • y.val
    module
  stu_ax₈ := by
    intro x y z; ext
    change (1 - e) • ((a : R) • y.val + (1 - (a : R)) • x.val) + e • z.val =
      (a : R) • ((1 - e) • y.val + e • ((↑a⁻¹ : R) • z.val + (1 - (↑a⁻¹ : R)) • x.val)) +
        (1 - (a : R)) • x.val
    have h : (a : R) * (↑a⁻¹ : R) = 1 := Units.mul_inv a
    have hx : (1 - e) * (1 - (a : R)) = (a : R) * (e * (1 - (↑a⁻¹ : R))) + (1 - (a : R)) := by
      calc (1 - e) * (1 - (a : R)) = e * ((a : R) - 1) + (1 - (a : R)) := by ring
        _ = e * ((a : R) - (a : R) * (↑a⁻¹ : R)) + (1 - (a : R)) := by rw [h]
        _ = (a : R) * (e * (1 - (↑a⁻¹ : R))) + (1 - (a : R)) := by ring
    have hz : e = (a : R) * (e * (↑a⁻¹ : R)) := by
      calc e = e * ((a : R) * (↑a⁻¹ : R)) := by rw [h, mul_one]
        _ = (a : R) * (e * (↑a⁻¹ : R)) := by ring
    calc (1 - e) • ((a : R) • y.val + (1 - (a : R)) • x.val) + e • z.val
        = ((1 - e) * (a : R)) • y.val + ((1 - e) * (1 - (a : R))) • x.val + e • z.val := by module
      _ = ((1 - e) * (a : R)) • y.val +
            ((a : R) * (e * (1 - (↑a⁻¹ : R))) + (1 - (a : R))) • x.val +
            ((a : R) * (e * (↑a⁻¹ : R))) • z.val := by
          congr 1
          · congr 1; exact congrArg (· • x.val) hx
          · exact congrArg (· • z.val) hz
      _ = (a : R) • ((1 - e) • y.val + e • ((↑a⁻¹ : R) • z.val + (1 - (↑a⁻¹ : R)) • x.val)) +
            (1 - (a : R)) • x.val := by module
  stu_ax₉ := by
    intro x y z; ext
    change (1 - (a : R) * (1 - e)) • y.val +
      ((a : R) * (1 - e)) • ((↑a⁻¹ : R) • z.val + (1 - (↑a⁻¹ : R)) • x.val) =
      (↑a⁻¹ : R) • ((1 - (a : R) * (1 - e)) • ((a : R) • y.val + (1 - (a : R)) • x.val) +
        ((a : R) * (1 - e)) • z.val) + (1 - (↑a⁻¹ : R)) • x.val
    have h : (↑a⁻¹ : R) * (a : R) = 1 := Units.inv_mul a
    have hx : (a : R) * (1 - e) * (1 - (↑a⁻¹ : R)) =
        (↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (1 - (a : R))) + (1 - (↑a⁻¹ : R)) := by
      calc (a : R) * (1 - e) * (1 - (↑a⁻¹ : R))
          = (1 - e) * ((a : R) - (↑a⁻¹ : R) * (a : R)) := by ring
        _ = (1 - e) * ((a : R) - 1) := by rw [h]
        _ = ((↑a⁻¹ : R) * (a : R)) * ((1 - e) * ((a : R) - 1)) := by rw [h, one_mul]
        _ = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (1 - (a : R))) +
              (1 - (↑a⁻¹ : R)) - (1 - (↑a⁻¹ : R) * (a : R)) := by ring
        _ = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (1 - (a : R))) + (1 - (↑a⁻¹ : R)) := by
              rw [h]; ring
    have hy : 1 - (a : R) * (1 - e) = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (a : R)) := by
      calc 1 - (a : R) * (1 - e) = ((↑a⁻¹ : R) * (a : R)) * (1 - (a : R) * (1 - e)) := by
            rw [h, one_mul]
        _ = (↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (a : R)) := by ring
    calc (1 - (a : R) * (1 - e)) • y.val +
          ((a : R) * (1 - e)) • ((↑a⁻¹ : R) • z.val + (1 - (↑a⁻¹ : R)) • x.val)
        = ((a : R) * (1 - e) * (1 - (↑a⁻¹ : R))) • x.val +
            (1 - (a : R) * (1 - e)) • y.val +
            ((↑a⁻¹ : R) * ((a : R) * (1 - e))) • z.val := by module
      _ = ((↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (1 - (a : R))) + (1 - (↑a⁻¹ : R))) • x.val +
            ((↑a⁻¹ : R) * ((1 - (a : R) * (1 - e)) * (a : R))) • y.val +
            ((↑a⁻¹ : R) * ((a : R) * (1 - e))) • z.val := by
          congr 1; congr 1
          · exact congrArg (· • x.val) hx
          · exact congrArg (· • y.val) hy
      _ = (↑a⁻¹ : R) • ((1 - (a : R) * (1 - e)) • ((a : R) • y.val + (1 - (a : R)) • x.val) +
            ((a : R) * (1 - e)) • z.val) + (1 - (↑a⁻¹ : R)) • x.val := by module
  stu_ax₁₀ := by
    intro x y z; ext
    change (↑a⁻¹ : R) • ((a : R) • x.val +
        (1 - (a : R)) • ((1 - (a : R) * (1 - e)) • y.val + ((a : R) * (1 - e)) • z.val)) +
      (1 - (↑a⁻¹ : R)) • y.val =
      (a : R) • ((↑a⁻¹ : R) • x.val +
        (1 - (↑a⁻¹ : R)) • ((1 - e) • y.val + e • z.val)) + (1 - (a : R)) • z.val
    have h : (↑a⁻¹ : R) * (a : R) = 1 := Units.inv_mul a
    have hy : (↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - e))) + (1 - (↑a⁻¹ : R)) =
        (a : R) * ((1 - (↑a⁻¹ : R)) * (1 - e)) := by
      calc (↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - e))) + (1 - (↑a⁻¹ : R))
          = (1 - (↑a⁻¹ : R) * (a : R)) - ((↑a⁻¹ : R) * (a : R)) * (1 - (a : R)) * (1 - e) := by
            ring
        _ = ((a : R) - 1) * (1 - e) := by rw [h]; ring
        _ = ((a : R) - (↑a⁻¹ : R) * (a : R)) * (1 - e) := by rw [h]
        _ = (a : R) * ((1 - (↑a⁻¹ : R)) * (1 - e)) := by ring
    have hz : (↑a⁻¹ : R) * ((1 - (a : R)) * ((a : R) * (1 - e))) =
        (a : R) * ((1 - (↑a⁻¹ : R)) * e) + (1 - (a : R)) := by
      calc (↑a⁻¹ : R) * ((1 - (a : R)) * ((a : R) * (1 - e)))
          = ((↑a⁻¹ : R) * (a : R)) * ((1 - (a : R)) * (1 - e)) := by ring
        _ = ((a : R) - 1) * e + (1 - (a : R)) := by rw [h]; ring
        _ = ((a : R) - (↑a⁻¹ : R) * (a : R)) * e + (1 - (a : R)) := by rw [h]
        _ = (a : R) * ((1 - (↑a⁻¹ : R)) * e) + (1 - (a : R)) := by ring
    calc (↑a⁻¹ : R) • ((a : R) • x.val +
            (1 - (a : R)) • ((1 - (a : R) * (1 - e)) • y.val + ((a : R) * (1 - e)) • z.val)) +
          (1 - (↑a⁻¹ : R)) • y.val
        = ((↑a⁻¹ : R) * (a : R)) • x.val +
            ((↑a⁻¹ : R) * ((1 - (a : R)) * (1 - (a : R) * (1 - e))) + (1 - (↑a⁻¹ : R))) • y.val +
            ((↑a⁻¹ : R) * ((1 - (a : R)) * ((a : R) * (1 - e)))) • z.val := by module
      _ = ((↑a⁻¹ : R) * (a : R)) • x.val +
            ((a : R) * ((1 - (↑a⁻¹ : R)) * (1 - e))) • y.val +
            ((a : R) * ((1 - (↑a⁻¹ : R)) * e) + (1 - (a : R))) • z.val := by rw [hy, hz]
      _ = (a : R) • ((↑a⁻¹ : R) • x.val +
            (1 - (↑a⁻¹ : R)) • ((1 - e) • y.val + e • z.val)) + (1 - (a : R)) • z.val := by module

/-- Formula for `y ◃ x` (`x * y`) in `AffineStuquandle R M a b e`. -/
@[simp, grind =] theorem act_eq (y x : AffineStuquandle R M a b e) :
    y ◃ x = ofVal ((a : R) • x.val + (1 - (a : R)) • y.val) := by rfl

/-- Formula for `y ◃⁻¹ x` (`x \bar{*} y`) in `AffineStuquandle R M a b e`. -/
@[simp, grind =] theorem invAct_eq (y x : AffineStuquandle R M a b e) :
    y ◃⁻¹ x = ofVal ((↑a⁻¹ : R) • x.val + (1 - (↑a⁻¹ : R)) • y.val) := by rfl

/-- Formula for `R₁ x y` in `AffineStuquandle R M a b e`. -/
@[simp, grind =] theorem R₁_eq (x y : AffineStuquandle R M a b e) :
    Singquandle.R₁ x y = ofVal (b • x.val + (1 - b) • y.val) := by rfl

/-- Formula for `R₂ x y` in `AffineStuquandle R M a b e`. -/
@[simp, grind =] theorem R₂_eq (x y : AffineStuquandle R M a b e) :
    Singquandle.R₂ x y = ofVal ((a * (1 - b)) • x.val + (1 - a * (1 - b)) • y.val) := by rfl

/-- Formula for `R₃ x y` in `AffineStuquandle R M a b e`. -/
@[simp, grind =] theorem R₃_eq (x y : AffineStuquandle R M a b e) :
    Stuquandle.R₃ x y = ofVal ((1 - e) • x.val + e • y.val) := by rfl

/-- Formula for `R₄ x y` in `AffineStuquandle R M a b e`. -/
@[simp, grind =] theorem R₄_eq (x y : AffineStuquandle R M a b e) :
    Stuquandle.R₄ x y = ofVal ((1 - a * (1 - e)) • x.val + (a * (1 - e)) • y.val) := by rfl

end AffineStuquandle

/-- The generalized affine oriented stuquandle on `ZMod n` with invertible `a : (ZMod n)ˣ` and
arbitrary `b, e : ZMod n` (Example 4.7). -/
abbrev ZModAffineStuquandle (n : ℕ) (a : (ZMod n)ˣ) (b e : ZMod n) :=
  AffineStuquandle (ZMod n) (ZMod n) a b e

/-- The Laurent-polynomial ring `Λ = ℤ[t^{±1}, v]` modeled as polynomials in `v` over
`LaurentPolynomial ℤ` (Example 4.8). -/
abbrev AlexanderRing := Polynomial (LaurentPolynomial ℤ)

/-- The invertible indeterminate `t` in `Λ = ℤ[t^{±1}, v]`. -/
noncomputable def alexanderT : AlexanderRingˣ :=
  Units.map Polynomial.C.toMonoidHom (LaurentPolynomial.genericUnit ℤ)

/-- The indeterminate `v` in `Λ = ℤ[t^{±1}, v]`. -/
noncomputable def alexanderV : AlexanderRing := Polynomial.X

/-- The element `α(a, b, c) = a t + b v + c t v ∈ ℤ[t^{±1}, v]` from Example 4.8. -/
noncomputable def alexanderAlpha (a b c : ℤ) : AlexanderRing :=
  (a : AlexanderRing) * (alexanderT : AlexanderRing) +
  (b : AlexanderRing) * alexanderV +
  (c : AlexanderRing) * (alexanderT : AlexanderRing) * alexanderV

/-- The element `α'(d, e, f) = d t + f v + e t v ∈ ℤ[t^{±1}, v]` from Example 4.8. -/
noncomputable def alexanderAlpha' (d e f : ℤ) : AlexanderRing :=
  (d : AlexanderRing) * (alexanderT : AlexanderRing) +
  (f : AlexanderRing) * alexanderV +
  (e : AlexanderRing) * (alexanderT : AlexanderRing) * alexanderV

/-- The Alexander oriented stuquandle on a `ℤ[t^{±1}, v]`-module `M` with integer parameters
`(a, b, c, d, e, f)` (Example 4.8). -/
abbrev AlexanderStuquandle (M : Type*) [AddCommGroup M] [Module AlexanderRing M]
    (a b c d e f : ℤ) :=
  AffineStuquandle AlexanderRing M alexanderT (alexanderAlpha a b c) (alexanderAlpha' d e f)

/-- Operations of `AlexanderStuquandle` match Example 4.8 verbatim. -/
theorem alexanderStuquandle_act_eq {M : Type*} [AddCommGroup M] [Module AlexanderRing M]
    (a b c d e f : ℤ) (y x : AlexanderStuquandle M a b c d e f) :
    y ◃ x = AffineStuquandle.ofVal
      ((alexanderT : AlexanderRing) • x.val + (1 - (alexanderT : AlexanderRing)) • y.val) := by
  rfl

/-! ### Decidable Stuquandle Predicate and Builder -/

/-- Prop-valued predicate asserting that six binary operations `(star, invStar, r₁, r₂, r₃, r₄)`
(in the paper's right-action order `x * y = star x y`, `x \bar{*} y = invStar x y`) satisfy all
quandle, oriented singquandle (axioms (1)–(5)), and oriented stuquandle (axioms (6)–(10)) laws. -/
@[expose] def IsStuquandleOps {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X) : Prop :=
  (∀ x y z : X, star (star x y) z = star (star x z) (star y z)) ∧
  (∀ y x : X, invStar (star x y) y = x) ∧
  (∀ y x : X, star (invStar x y) y = x) ∧
  (∀ x : X, star x x = x) ∧
  (∀ x y z : X, star (r₁ (invStar x y) z) y = r₁ x (star z y)) ∧
  (∀ x y z : X, r₂ (invStar x y) z = invStar (r₂ x (star z y)) y) ∧
  (∀ x y z : X, star (invStar y (r₁ x z)) x = invStar (star y (r₂ x z)) z) ∧
  (∀ x y : X, r₂ x y = r₁ y (star x y)) ∧
  (∀ x y : X, star (r₁ x y) (r₂ x y) = r₂ y (star x y)) ∧
  (∀ x y : X, star (r₃ y x) (r₄ y x) = r₄ (star x y) y) ∧
  (∀ x y : X, r₄ y x = r₃ (star x y) y) ∧
  (∀ x y z : X, r₃ (star y x) z = star (r₃ y (invStar z x)) x) ∧
  (∀ x y z : X, r₄ y (invStar z x) = invStar (r₄ (star y x) z) x) ∧
  (∀ x y z : X, invStar (star x (r₄ y z)) y = star (invStar x (r₃ y z)) z)

/-- Definitional unfolding of `IsStuquandleOps`. -/
theorem isStuquandleOps_def {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X) :
    IsStuquandleOps star invStar r₁ r₂ r₃ r₄ =
      ((∀ x y z : X, star (star x y) z = star (star x z) (star y z)) ∧
       (∀ y x : X, invStar (star x y) y = x) ∧
       (∀ y x : X, star (invStar x y) y = x) ∧
       (∀ x : X, star x x = x) ∧
       (∀ x y z : X, star (r₁ (invStar x y) z) y = r₁ x (star z y)) ∧
       (∀ x y z : X, r₂ (invStar x y) z = invStar (r₂ x (star z y)) y) ∧
       (∀ x y z : X, star (invStar y (r₁ x z)) x = invStar (star y (r₂ x z)) z) ∧
       (∀ x y : X, r₂ x y = r₁ y (star x y)) ∧
       (∀ x y : X, star (r₁ x y) (r₂ x y) = r₂ y (star x y)) ∧
       (∀ x y : X, star (r₃ y x) (r₄ y x) = r₄ (star x y) y) ∧
       (∀ x y : X, r₄ y x = r₃ (star x y) y) ∧
       (∀ x y z : X, r₃ (star y x) z = star (r₃ y (invStar z x)) x) ∧
       (∀ x y z : X, r₄ y (invStar z x) = invStar (r₄ (star y x) z) x) ∧
       (∀ x y z : X, invStar (star x (r₄ y z)) y = star (invStar x (r₃ y z)) z)) := rfl

/-- Decidable instance for `IsStuquandleOps` on finite types. -/
instance instDecidableIsStuquandleOps {X : Type*} [Fintype X] [DecidableEq X]
    (star invStar r₁ r₂ r₃ r₄ : X → X → X) :
    Decidable (IsStuquandleOps star invStar r₁ r₂ r₃ r₄) := by
  unfold IsStuquandleOps; infer_instance

/-- Transport `IsStuquandleOps` along a bijection `e : Y ≃ X`. -/
theorem IsStuquandleOps.of_equiv {X Y : Type*} {star invStar r₁ r₂ r₃ r₄ : X → X → X}
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (e : Y ≃ X) :
    IsStuquandleOps
      (fun x y : Y ↦ e.symm (star (e x) (e y)))
      (fun x y : Y ↦ e.symm (invStar (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₁ (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₂ (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₃ (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₄ (e x) (e y))) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h1 _ _ _)
  · intro y x; simp only [Equiv.apply_symm_apply, h2, Equiv.symm_apply_apply]
  · intro y x; simp only [Equiv.apply_symm_apply, h3, Equiv.symm_apply_apply]
  · intro x; simp only [h4, Equiv.symm_apply_apply]
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h5 _ _ _)
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h6 _ _ _)
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h7 _ _ _)
  · intro x y; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h8 _ _)
  · intro x y; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h9 _ _)
  · intro x y; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h10 _ _)
  · intro x y; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h11 _ _)
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h12 _ _ _)
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h13 _ _ _)
  · intro x y z; simp only [Equiv.apply_symm_apply]; exact congrArg e.symm (h14 _ _ _)

/-- Construct a `Stuquandle X` instance directly from verified `IsStuquandleOps`. -/
@[expose, instance_reducible]
def Stuquandle.ofOps {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) : Stuquandle X where
  act y x := star x y
  invAct y x := invStar x y
  self_distrib := h.1 _ _ _
  left_inv := h.2.1
  right_inv := h.2.2.1
  fix := h.2.2.2.1 _
  R₁ := r₁
  R₂ := r₂
  sing_ax₁ := h.2.2.2.2.1
  sing_ax₂ := h.2.2.2.2.2.1
  sing_ax₃ := h.2.2.2.2.2.2.1
  sing_ax₄ := h.2.2.2.2.2.2.2.1
  sing_ax₅ := h.2.2.2.2.2.2.2.2.1
  R₃ := r₃
  R₄ := r₄
  stu_ax₆ := h.2.2.2.2.2.2.2.2.2.1
  stu_ax₇ := h.2.2.2.2.2.2.2.2.2.2.1
  stu_ax₈ := h.2.2.2.2.2.2.2.2.2.2.2.1
  stu_ax₉ := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  stu_ax₁₀ := h.2.2.2.2.2.2.2.2.2.2.2.2.2

@[simp] theorem Stuquandle.ofOps_act {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (y x : X) :
    @Shelf.act X (Stuquandle.ofOps star invStar r₁ r₂ r₃ r₄ h).toShelf y x = star x y := rfl

@[simp] theorem Stuquandle.ofOps_invAct {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (y x : X) :
    @Rack.invAct X (Stuquandle.ofOps star invStar r₁ r₂ r₃ r₄ h).toRack y x = invStar x y := rfl

@[simp] theorem Stuquandle.ofOps_R₁ {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (x y : X) :
    @Singquandle.R₁ X (Stuquandle.ofOps star invStar r₁ r₂ r₃ r₄ h).toSingquandle x y = r₁ x y :=
  rfl

@[simp] theorem Stuquandle.ofOps_R₂ {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (x y : X) :
    @Singquandle.R₂ X (Stuquandle.ofOps star invStar r₁ r₂ r₃ r₄ h).toSingquandle x y = r₂ x y :=
  rfl

@[simp] theorem Stuquandle.ofOps_R₃ {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (x y : X) :
    @Stuquandle.R₃ X (Stuquandle.ofOps star invStar r₁ r₂ r₃ r₄ h) x y = r₃ x y := rfl

@[simp] theorem Stuquandle.ofOps_R₄ {X : Type*} (star invStar r₁ r₂ r₃ r₄ : X → X → X)
    (h : IsStuquandleOps star invStar r₁ r₂ r₃ r₄) (x y : X) :
    @Stuquandle.R₄ X (Stuquandle.ofOps star invStar r₁ r₂ r₃ r₄ h) x y = r₄ x y := rfl

end Papers.arxiv_2408_07695
