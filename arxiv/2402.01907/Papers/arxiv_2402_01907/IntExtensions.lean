module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekalign Regasa Ashale, Girum Aklilu Abebe,
   Kolluru Venkateswarlu, "Geometry of Autometrized Lattice Ordered Monoids", arXiv:2402.01907
   (v1, 2024-02-02), https://arxiv.org/abs/2402.01907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.WithBot
public import Papers.arxiv_2402_01907.Defs
public import Papers.arxiv_2402_01907.Examples

/-!
# Integer Extension Counterexamples and Axiom Independence for AL-Monoids

This module formalizes the one-point and two-point integer extension examples from Section 2
(`\section{preliminaries}`, lines 130–132 and 140–143) of Tekalign Regasa Ashale, Girum Aklilu
Abebe, and Kolluru Venkateswarlu, *Geometry of Autometrized Lattice Ordered Monoids*
(`arXiv:2402.01907v1`), under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2402_01907`.

## Main declarations

* `Papers.arxiv_2402_01907.instHasAutometricWithTopInt` and
  `Papers.arxiv_2402_01907.instALMonoidWithTopInt`: equips `WithTop ℤ` (`ℤ ∪ {u}`) with an
  `ALMonoid` structure while proving that no compatible dual residuation exists
  (`Papers.arxiv_2402_01907.not_exists_isLeast_add_top_withTopInt`,
  `Papers.arxiv_2402_01907.not_exists_dsub_withTopInt`, and
  `Papers.arxiv_2402_01907.not_exists_drlSemigroup_withTopInt`).
* `Papers.arxiv_2402_01907.TwoPointIntExt`: two-point extension `ℤ ∪ {u, v}` (`u < a < v`)
  satisfying Axioms (1), (3), and (4) (`TwoPointIntExt.instIsCommLatticeMonoid`,
  `TwoPointIntExt.instRepresentableAutometrizedAlgebra`,
  `TwoPointIntExt.autometric_sup_inf_eq_zero`) while failing Axiom (2)
  (`TwoPointIntExt.not_forall_autometric_inf_add`, `TwoPointIntExt.not_exists_alMonoid`).

## Source correspondence

* `main.tex`, lines 130–132 (Example 2.7):
  `instHasAutometricWithTopInt`, `instALMonoidWithTopInt`,
  `not_exists_isLeast_add_top_withTopInt`, `not_exists_dsub_withTopInt`, and
  `not_exists_drlSemigroup_withTopInt`.
* `main.tex`, lines 140–143 (Example 2.10): `TwoPointIntExt` and
  `TwoPointIntExt.not_forall_autometric_inf_add`.

## Formalization Notes

* Line 131 omits the diagonal value `u * u = 0` on `ℤ ∪ {u}`, which is required by
  the metric axiom `x ⋆ x = 0`.
* Lines 141–142 write `\mathbb{Z} \vee \{u, v\}` for `\mathbb{Z} \cup \{u, v\}`, and write
  `a + u = v = v + a`, `a + v = v = v + a`, and `u * y = 0` where `a * u = v = u * a`,
  `a * v = v = v * a`, and `u * u = 0` are intended; the displayed check evaluates
  `(v ⋆ (v ⊓ u)) + (v ⊓ u) = u ≠ v` (the meet form of Axiom (2)), while Axiom (2) itself fails
  as `(v ⋆ (v ⊓ u)) + u = u ≠ v ⊔ u`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01907

/-! ### The AL-monoid `ℤ ∪ {u}` (`WithTop ℤ`) failing to be a DRl-semigroup -/

section WithTopInt

/-- Autometric on `WithTop ℤ` extending `|a - b|` on `ℤ` with `a ⋆ ⊤ = ⊤`, `⊤ ⋆ a = ⊤`, and
`⊤ ⋆ ⊤ = 0`. -/
instance instHasAutometricWithTopInt : HasAutometric (WithTop ℤ) where
  autometric x y :=
    match x, y with
    | some a, some b => ((|a - b| : ℤ) : WithTop ℤ)
    | some _, none => ⊤ | none, some _ => ⊤ | none, none => 0

/-- Autometric distance between finite integers in `WithTop ℤ` is `|a - b|`. -/
@[simp, grind =] theorem withTopInt_autometric_coe_coe (a b : ℤ) :
    (a : WithTop ℤ) ⋆ (b : WithTop ℤ) = ((|a - b| : ℤ) : WithTop ℤ) := rfl
/-- Autometric distance between an integer and `⊤` in `WithTop ℤ` is `⊤`. -/
@[simp, grind =] theorem withTopInt_autometric_coe_top (a : ℤ) : (a : WithTop ℤ) ⋆ ⊤ = ⊤ := rfl
/-- Autometric distance between `⊤` and an integer in `WithTop ℤ` is `⊤`. -/
@[simp, grind =] theorem withTopInt_autometric_top_coe (a : ℤ) :
    (⊤ : WithTop ℤ) ⋆ (a : WithTop ℤ) = ⊤ := rfl
/-- Self-distance of `⊤` in `WithTop ℤ` is `0`. -/
@[simp, grind =] theorem withTopInt_autometric_top_top :
    (⊤ : WithTop ℤ) ⋆ (⊤ : WithTop ℤ) = 0 := rfl

/-- `WithTop ℤ` equipped with its usual addition and order and the extended absolute-difference
autometric forms an `ALMonoid`. -/
instance instALMonoidWithTopInt : ALMonoid (WithTop ℤ) :=
  ALMonoid.ofLinearOrder
    (fun a => by cases a <;> simp)
    (fun a b => by cases a <;> cases b <;> simp [abs_nonneg])
    (fun a b => by cases a <;> cases b <;> simp [abs_sub_comm])
    (fun {a b} hba => by
      cases a with
      | top => cases b <;> simp
      | coe a =>
        cases b with
        | top => exact absurd hba (not_le_of_gt (WithTop.coe_lt_top a))
        | coe b =>
          rw [withTopInt_autometric_coe_coe, ← WithTop.coe_add, WithTop.coe_eq_coe,
            abs_of_nonneg (sub_nonneg.mpr (WithTop.coe_le_coe.mp hba)), sub_add_cancel])
    (fun a x y => by
      change (a + x) ⋆ (a + y) ≤ x ⋆ y
      cases a with
      | top => cases x <;> cases y <;> first | exact le_rfl | simp [abs_nonneg]
      | coe a => cases x <;> cases y <;> simp [← WithTop.coe_add, add_sub_add_left_eq_sub])
    (fun {x a y} hxa hay => by
      cases y with
      | top =>
        cases x with
        | top => have ha : a = ⊤ := top_le_iff.mp hxa; subst ha; exact le_rfl
        | coe _ => simp
      | coe y =>
        cases a with
        | top => exact absurd hay (not_le_of_gt (WithTop.coe_lt_top y))
        | coe a =>
          cases x with
          | top => exact absurd (hxa.trans hay) (not_le_of_gt (WithTop.coe_lt_top y))
          | coe x =>
            have hxay : x ≤ a ∧ a ≤ y := ⟨WithTop.coe_le_coe.mp hxa, WithTop.coe_le_coe.mp hay⟩
            rw [withTopInt_autometric_coe_coe, withTopInt_autometric_coe_coe,
              WithTop.coe_le_coe, abs_sub_comm x a, abs_sub_comm x y,
              abs_of_nonneg (sub_nonneg.mpr hxay.1),
              abs_of_nonneg (sub_nonneg.mpr (hxay.1.trans hxay.2))]
            exact sub_le_sub_right hxay.2 x)
    (fun {x a y} hxa hay => by
      cases y with
      | top => cases a <;> cases x <;>
          first | exact absurd hxa (not_le_of_gt (WithTop.coe_lt_top _)) | simp
      | coe y =>
        cases a with
        | top => exact absurd hay (not_le_of_gt (WithTop.coe_lt_top y))
        | coe a =>
          cases x with
          | top => exact absurd (hxa.trans hay) (not_le_of_gt (WithTop.coe_lt_top y))
          | coe x =>
            have hxay : x ≤ a ∧ a ≤ y := ⟨WithTop.coe_le_coe.mp hxa, WithTop.coe_le_coe.mp hay⟩
            rw [withTopInt_autometric_coe_coe, withTopInt_autometric_coe_coe,
              WithTop.coe_le_coe, abs_sub_comm a y, abs_sub_comm x y,
              abs_of_nonneg (sub_nonneg.mpr hxay.2),
              abs_of_nonneg (sub_nonneg.mpr (hxay.1.trans hxay.2))]
            exact sub_le_sub_left hxay.1 y)
    (fun a x y => by
      change (a ⋆ x) ⋆ (a ⋆ y) ≤ x ⋆ y
      cases a with
      | top =>
        cases x <;> cases y <;> first | exact le_rfl | simp [abs_nonneg]
      | coe a =>
        cases x with
        | top => cases y <;> simp
        | coe x =>
          cases y with
          | top => simp
          | coe y =>
            simp only [withTopInt_autometric_coe_coe, WithTop.coe_le_coe]
            calc
              |(|a - x| - |a - y|)| ≤ |(a - x) - (a - y)| :=
                abs_abs_sub_abs_le (a - x) (a - y)
              _ = |y - x| := by rw [sub_sub_sub_cancel_left]
              _ = |x - y| := abs_sub_comm y x)

/-- For every integer `a : ℤ`, there is no least element in `{x : WithTop ℤ | (a : WithTop ℤ) ≤
x + ⊤}`. -/
theorem not_exists_isLeast_add_top_withTopInt (a : ℤ) :
    ¬ ∃ m : WithTop ℤ, IsLeast {x : WithTop ℤ | (a : WithTop ℤ) ≤ x + ⊤} m := by
  rintro ⟨m, _, hm⟩
  cases m with
  | top =>
    exact absurd (hm (a := ((0 : ℤ) : WithTop ℤ)) (by simp))
      (not_le_of_gt (WithTop.coe_lt_top 0))
  | coe k =>
    have hk : k ≤ k - 1 :=
      WithTop.coe_le_coe.mp (hm (a := ((k - 1 : ℤ) : WithTop ℤ)) (by simp))
    omega

/-- There is no dual residuation operation `dsub` on `WithTop ℤ` compatible with its canonical
addition and linear order. -/
theorem not_exists_dsub_withTopInt :
    ¬ ∃ dsub : WithTop ℤ → WithTop ℤ → WithTop ℤ,
      ∀ a b x : WithTop ℤ, dsub a b ≤ x ↔ a ≤ x + b := by
  rintro ⟨dsub, hd⟩
  refine not_exists_isLeast_add_top_withTopInt 0 ⟨dsub (0 : ℤ) ⊤, by simp, fun x hx => ?_⟩
  exact (hd (0 : ℤ) ⊤ x).mpr hx

/-- No `DRlSemigroup (WithTop ℤ)` structure can extend the canonical addition and order of
`WithTop ℤ`. -/
theorem not_exists_drlSemigroup_withTopInt :
    ¬ ∃ D : DRlSemigroup (WithTop ℤ),
      (∀ a b : WithTop ℤ, @HAdd.hAdd _ _ _ (@instHAdd _ D.toAddCommMonoid.toAdd) a b = a + b) ∧
        (∀ a b : WithTop ℤ, @LE.le _ D.toLattice.toLE a b ↔ a ≤ b) := by
  rintro ⟨D, hadd, hle⟩
  refine not_exists_dsub_withTopInt ⟨D.dsub, fun a b x => ?_⟩
  rw [← hle (D.dsub a b) x, D.dsub_le_iff a b x, hle a _, hadd x b]

end WithTopInt

/-! ### Independence of Axiom (2): the two-point extension `ℤ ∪ {u, v}` -/

/-- Two-point extension `ℤ ∪ {u, v}` of the integers with `u` (`bot`) below all integers and `v`
(`top`) above all integers, used to show independence of Axiom (2) from Axioms (1), (3), and
(4). -/
inductive TwoPointIntExt : Type where
  /-- Bottom element `u` strictly below all integers. -/
  | bot : TwoPointIntExt
  /-- Embedded integer `n : ℤ`. -/
  | ofInt (n : ℤ) : TwoPointIntExt
  /-- Top element `v` strictly above all integers. -/
  | top : TwoPointIntExt
  deriving DecidableEq

namespace TwoPointIntExt

/-- Canonical equivalence between `WithBot (WithTop ℤ)` and `TwoPointIntExt`. -/
def equivWithBotWithTop : WithBot (WithTop ℤ) ≃ TwoPointIntExt where
  toFun | none => .bot | some none => .top | some (some n) => .ofInt n
  invFun | .bot => none | .ofInt n => some (some n) | .top => some none
  left_inv x := by rcases x with _ | (_ | _) <;> rfl
  right_inv x := by cases x <;> rfl

/-- Forward evaluation of `equivWithBotWithTop` at `⊥`. -/
@[simp, grind =] theorem equivWithBotWithTop_bot : equivWithBotWithTop ⊥ = .bot := rfl
/-- Forward evaluation of `equivWithBotWithTop` at an integer. -/
@[simp, grind =] theorem equivWithBotWithTop_coe (n : ℤ) :
    equivWithBotWithTop ((n : WithTop ℤ) : WithBot (WithTop ℤ)) = .ofInt n := rfl
/-- Forward evaluation of `equivWithBotWithTop` at `⊤`. -/
@[simp, grind =] theorem equivWithBotWithTop_top :
    equivWithBotWithTop (⊤ : WithBot (WithTop ℤ)) = .top := rfl
/-- Inverse evaluation of `equivWithBotWithTop` at `bot`. -/
@[simp, grind =] theorem equivWithBotWithTop_symm_bot : equivWithBotWithTop.symm .bot = ⊥ := rfl
/-- Inverse evaluation of `equivWithBotWithTop` at `ofInt n`. -/
@[simp, grind =] theorem equivWithBotWithTop_symm_ofInt (n : ℤ) :
    equivWithBotWithTop.symm (.ofInt n) = ((n : WithTop ℤ) : WithBot (WithTop ℤ)) := rfl
/-- Inverse evaluation of `equivWithBotWithTop` at `top`. -/
@[simp, grind =] theorem equivWithBotWithTop_symm_top :
    equivWithBotWithTop.symm .top = ((⊤ : WithTop ℤ) : WithBot (WithTop ℤ)) := rfl

/-- Linear order on `TwoPointIntExt` lifted from `WithBot (WithTop ℤ)`. -/
instance instLinearOrder : LinearOrder TwoPointIntExt :=
  LinearOrder.lift' equivWithBotWithTop.symm equivWithBotWithTop.symm.injective

/-- Bottom element instance on `TwoPointIntExt`. -/
instance instOrderBot : OrderBot TwoPointIntExt where
  bot := .bot
  bot_le x := by
    change equivWithBotWithTop.symm .bot ≤ equivWithBotWithTop.symm x
    rw [equivWithBotWithTop_symm_bot]; exact _root_.bot_le

/-- Top element instance on `TwoPointIntExt`. -/
instance instOrderTop : OrderTop TwoPointIntExt where
  top := .top
  le_top x := by
    change equivWithBotWithTop.symm x ≤ equivWithBotWithTop.symm .top
    rw [equivWithBotWithTop_symm_top]
    cases x with
    | bot => exact _root_.bot_le
    | ofInt _ => exact WithBot.coe_le_coe.mpr le_top
    | top => exact le_rfl

/-- Bounded order instance on `TwoPointIntExt`. -/
instance instBoundedOrder : BoundedOrder TwoPointIntExt where

/-- `⊥` coincides with `TwoPointIntExt.bot`. -/
@[simp, grind =] theorem bot_eq : (⊥ : TwoPointIntExt) = .bot := rfl
/-- `⊤` coincides with `TwoPointIntExt.top`. -/
@[simp, grind =] theorem top_eq : (⊤ : TwoPointIntExt) = .top := rfl
/-- `TwoPointIntExt.bot` is below every element. -/
@[simp] theorem bot_le (x : TwoPointIntExt) : TwoPointIntExt.bot ≤ x := _root_.bot_le
/-- Every element is below `TwoPointIntExt.top`. -/
@[simp] theorem le_top (x : TwoPointIntExt) : x ≤ TwoPointIntExt.top := _root_.le_top
/-- Order comparison on embedded integers in `TwoPointIntExt`. -/
@[simp, grind =] theorem ofInt_le_ofInt {a b : ℤ} : ofInt a ≤ ofInt b ↔ a ≤ b := by
  change equivWithBotWithTop.symm (ofInt a) ≤ equivWithBotWithTop.symm (ofInt b) ↔ a ≤ b; simp
/-- Strict order comparison on embedded integers in `TwoPointIntExt`. -/
@[simp, grind =] theorem ofInt_lt_ofInt {a b : ℤ} : ofInt a < ofInt b ↔ a < b := by
  change equivWithBotWithTop.symm (ofInt a) < equivWithBotWithTop.symm (ofInt b) ↔ a < b; simp
/-- `bot` is strictly below every embedded integer. -/
@[simp] theorem bot_lt_ofInt (a : ℤ) : TwoPointIntExt.bot < ofInt a := by
  change equivWithBotWithTop.symm .bot < equivWithBotWithTop.symm (ofInt a); simp
/-- Every embedded integer is strictly below `top`. -/
@[simp] theorem ofInt_lt_top (a : ℤ) : ofInt a < TwoPointIntExt.top := by
  change equivWithBotWithTop.symm (ofInt a) < equivWithBotWithTop.symm .top
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top a)
/-- `bot` is strictly below `top`. -/
@[simp] theorem bot_lt_top : TwoPointIntExt.bot < TwoPointIntExt.top := by
  change equivWithBotWithTop.symm .bot < equivWithBotWithTop.symm .top; simp

/-- Zero element `ofInt 0` in `TwoPointIntExt`. -/
instance instZero : Zero TwoPointIntExt where zero := ofInt 0
/-- `0` in `TwoPointIntExt` equals `ofInt 0`. -/
@[simp, grind =] theorem zero_eq : (0 : TwoPointIntExt) = ofInt 0 := rfl

/-- Addition on `TwoPointIntExt`: integer sum on `ofInt`, `bot` absorbing everything, and `top`
absorbing `ofInt` and `top`. -/
instance instAdd : Add TwoPointIntExt where
  add x y :=
    match x, y with
    | .bot, _ => .bot | _, .bot => .bot
    | .ofInt a, .ofInt b => .ofInt (a + b)
    | .top, .ofInt _ => .top | .ofInt _, .top => .top | .top, .top => .top

/-- `bot` is left-absorbing for addition in `TwoPointIntExt`. -/
@[simp, grind =] theorem bot_add (x : TwoPointIntExt) : TwoPointIntExt.bot + x = .bot := rfl
/-- `bot` is right-absorbing for addition in `TwoPointIntExt`. -/
@[simp, grind =] theorem add_bot (x : TwoPointIntExt) : x + TwoPointIntExt.bot = .bot := by
  cases x <;> rfl
/-- Addition of embedded integers in `TwoPointIntExt`. -/
@[simp, grind =] theorem ofInt_add_ofInt (a b : ℤ) : ofInt a + ofInt b = ofInt (a + b) := rfl
/-- `top + ofInt a = top` in `TwoPointIntExt`. -/
@[simp, grind =] theorem top_add_ofInt (a : ℤ) : TwoPointIntExt.top + ofInt a = .top := rfl
/-- `ofInt a + top = top` in `TwoPointIntExt`. -/
@[simp, grind =] theorem ofInt_add_top (a : ℤ) : ofInt a + TwoPointIntExt.top = .top := rfl
/-- `top + top = top` in `TwoPointIntExt`. -/
@[simp, grind =] theorem top_add_top : TwoPointIntExt.top + TwoPointIntExt.top = .top := rfl

/-- `TwoPointIntExt` forms a commutative additive monoid with identity `ofInt 0`. -/
instance instAddCommMonoid : AddCommMonoid TwoPointIntExt where
  nsmul := nsmulRec
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [add_assoc]
  zero_add x := by cases x <;> simp
  add_zero x := by cases x <;> simp
  add_comm x y := by cases x <;> cases y <;> simp [add_comm]

/-- Addition on `TwoPointIntExt` is monotone with respect to `≤`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid TwoPointIntExt where
  add_le_add_left x y hxy a := by
    cases x with
    | bot => cases a <;> simp
    | top => have hy : y = .top := top_le_iff.mp hxy; subst hy; cases a <;> simp
    | ofInt x' =>
      cases y with
      | bot => exact absurd hxy (not_le_of_gt (bot_lt_ofInt x'))
      | top => cases a <;> simp
      | ofInt y' =>
        cases a with
        | bot => simp
        | top => simp
        | ofInt m => exact ofInt_le_ofInt.mpr (by have := ofInt_le_ofInt.mp hxy; omega)

/-- Axiom (1): `TwoPointIntExt` is a commutative lattice-ordered monoid. -/
instance instIsCommLatticeMonoid : IsCommLatticeMonoid TwoPointIntExt where
  add_sup a b c := by
    rcases le_total b c with hbc | hcb
    · rw [sup_eq_right.mpr hbc, sup_eq_right.mpr (add_le_add_right hbc a)]
    · rw [sup_eq_left.mpr hcb, sup_eq_left.mpr (add_le_add_right hcb a)]
  add_inf a b c := by
    rcases le_total b c with hbc | hcb
    · rw [inf_eq_left.mpr hbc, inf_eq_left.mpr (add_le_add_right hbc a)]
    · rw [inf_eq_right.mpr hcb, inf_eq_right.mpr (add_le_add_right hcb a)]

/-- Autometric on `TwoPointIntExt`: `|a - b|` on integers, `0` on equal endpoints, and `top` for
all distinct pairs involving `bot` or `top`. -/
instance instHasAutometric : HasAutometric TwoPointIntExt where
  autometric x y :=
    match x, y with
    | .ofInt a, .ofInt b => .ofInt |a - b|
    | .bot, .bot => .ofInt 0
    | .top, .top => .ofInt 0
    | _, _ => .top

/-- Autometric distance between embedded integers in `TwoPointIntExt`. -/
@[simp, grind =] theorem ofInt_autometric_ofInt (a b : ℤ) :
    ofInt a ⋆ ofInt b = ofInt |a - b| := rfl
/-- Self-distance of `bot` in `TwoPointIntExt` is `0`. -/
@[simp, grind =] theorem bot_autometric_bot : TwoPointIntExt.bot ⋆ TwoPointIntExt.bot = 0 := rfl
/-- Self-distance of `top` in `TwoPointIntExt` is `0`. -/
@[simp, grind =] theorem top_autometric_top : TwoPointIntExt.top ⋆ TwoPointIntExt.top = 0 := rfl
/-- Autometric distance between `bot` and an integer is `top`. -/
@[simp, grind =] theorem bot_autometric_ofInt (a : ℤ) : TwoPointIntExt.bot ⋆ ofInt a = .top := rfl
/-- Autometric distance between an integer and `bot` is `top`. -/
@[simp, grind =] theorem ofInt_autometric_bot (a : ℤ) : ofInt a ⋆ TwoPointIntExt.bot = .top := rfl
/-- Autometric distance between `top` and an integer is `top`. -/
@[simp, grind =] theorem top_autometric_ofInt (a : ℤ) : TwoPointIntExt.top ⋆ ofInt a = .top := rfl
/-- Autometric distance between an integer and `top` is `top`. -/
@[simp, grind =] theorem ofInt_autometric_top (a : ℤ) : ofInt a ⋆ TwoPointIntExt.top = .top := rfl
/-- Autometric distance between `bot` and `top` is `top`. -/
@[simp, grind =] theorem bot_autometric_top : TwoPointIntExt.bot ⋆ TwoPointIntExt.top = .top := rfl
/-- Autometric distance between `top` and `bot` is `top`. -/
@[simp, grind =] theorem top_autometric_bot : TwoPointIntExt.top ⋆ TwoPointIntExt.bot = .top := rfl
/-- Self-distance vanishes in `TwoPointIntExt`. -/
@[simp, grind =] theorem autometric_self (x : TwoPointIntExt) : x ⋆ x = 0 := by cases x <;> simp

/-- Every autometric distance in `TwoPointIntExt` is nonnegative. -/
theorem autometric_nonneg (x y : TwoPointIntExt) : 0 ≤ x ⋆ y := by
  cases x <;> cases y <;> first | exact le_top _ | simp [abs_nonneg]
/-- Vanishing autometric distance characterizes equality in `TwoPointIntExt`. -/
theorem autometric_eq_zero_iff (x y : TwoPointIntExt) : x ⋆ y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [zero_eq, sub_eq_zero]
/-- Symmetry of the autometric operation on `TwoPointIntExt`. -/
theorem autometric_comm (x y : TwoPointIntExt) : x ⋆ y = y ⋆ x := by
  cases x <;> cases y <;> simp [abs_sub_comm]
/-- Triangle inequality on `TwoPointIntExt`. -/
theorem autometric_triangle (x y z : TwoPointIntExt) : x ⋆ y ≤ (x ⋆ z) + (z ⋆ y) := by
  cases x <;> cases y <;> cases z <;> first | exact le_top _ | simp [abs_sub_le]

/-- Semiregularity `0 ≤ x → x ⋆ 0 = x` in `TwoPointIntExt`. -/
theorem autometric_zero_of_nonneg {x : TwoPointIntExt} (hx : 0 ≤ x) : x ⋆ 0 = x := by
  cases x with
  | bot => exact absurd hx (not_le_of_gt (bot_lt_ofInt 0))
  | ofInt a => simp [zero_eq, abs_of_nonneg (ofInt_le_ofInt.mp hx)]
  | top => simp [zero_eq]

/-- Axiom (3a): left addition is an autometric contraction in `TwoPointIntExt`. -/
theorem isContraction_add_left (a : TwoPointIntExt) : IsAutometricContraction (a + ·) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rw [autometric_self, autometric_self]
  · cases x <;> cases y
    all_goals try exact absurd rfl hxy
    all_goals try exact le_top _
    case ofInt.ofInt x' y' => cases a <;> simp [abs_nonneg, add_sub_add_left_eq_sub]

/-- Axiom (3b): left join is an autometric contraction in `TwoPointIntExt`. -/
theorem isContraction_sup_left (a : TwoPointIntExt) : IsAutometricContraction (a ⊔ ·) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rw [autometric_self, autometric_self]
  · cases x <;> cases y
    all_goals try exact absurd rfl hxy
    all_goals try exact le_top _
    case ofInt.ofInt x' y' =>
      cases a with
      | bot => simp
      | top => simp [abs_nonneg]
      | ofInt m =>
        have hsup : ∀ z : ℤ, ofInt m ⊔ ofInt z = ofInt (m ⊔ z) := fun z => by
          rcases le_total m z with h | h
          · rw [sup_eq_right.mpr (ofInt_le_ofInt.mpr h), sup_eq_right.mpr h]
          · rw [sup_eq_left.mpr (ofInt_le_ofInt.mpr h), sup_eq_left.mpr h]
        change (ofInt m ⊔ ofInt x') ⋆ (ofInt m ⊔ ofInt y') ≤ ofInt x' ⋆ ofInt y'
        rw [hsup x', hsup y', ofInt_autometric_ofInt, ofInt_autometric_ofInt, ofInt_le_ofInt,
          sup_comm m x', sup_comm m y']
        exact abs_sup_sub_sup_le_abs x' y' m

/-- Axiom (3c): left meet is an autometric contraction in `TwoPointIntExt`. -/
theorem isContraction_inf_left (a : TwoPointIntExt) : IsAutometricContraction (a ⊓ ·) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rw [autometric_self, autometric_self]
  · cases x <;> cases y
    all_goals try exact absurd rfl hxy
    all_goals try exact le_top _
    case ofInt.ofInt x' y' =>
      cases a with
      | bot => simp [abs_nonneg]
      | top => simp
      | ofInt m =>
        have hinf : ∀ z : ℤ, ofInt m ⊓ ofInt z = ofInt (m ⊓ z) := fun z => by
          rcases le_total m z with h | h
          · rw [inf_eq_left.mpr (ofInt_le_ofInt.mpr h), inf_eq_left.mpr h]
          · rw [inf_eq_right.mpr (ofInt_le_ofInt.mpr h), inf_eq_right.mpr h]
        change (ofInt m ⊓ ofInt x') ⋆ (ofInt m ⊓ ofInt y') ≤ ofInt x' ⋆ ofInt y'
        rw [hinf x', hinf y', ofInt_autometric_ofInt, ofInt_autometric_ofInt, ofInt_le_ofInt,
          inf_comm m x', inf_comm m y']
        exact abs_inf_sub_inf_le_abs x' y' m

/-- Axiom (3d): left autometric translation is an autometric contraction in `TwoPointIntExt`. -/
theorem isContraction_autometric_left (a : TwoPointIntExt) : IsAutometricContraction (a ⋆ ·) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rw [autometric_self, autometric_self]
  · cases x <;> cases y
    all_goals try exact absurd rfl hxy
    all_goals try exact le_top _
    case ofInt.ofInt x' y' =>
      cases a with
      | bot => simp [abs_nonneg]
      | top => simp [abs_nonneg]
      | ofInt m =>
        change (ofInt m ⋆ ofInt x') ⋆ (ofInt m ⋆ ofInt y') ≤ ofInt x' ⋆ ofInt y'
        simp only [ofInt_autometric_ofInt, ofInt_le_ofInt]
        calc
          |(|m - x'| - |m - y'|)| ≤ |(m - x') - (m - y')| := abs_abs_sub_abs_le (m - x') (m - y')
          _ = |y' - x'| := by rw [sub_sub_sub_cancel_left]
          _ = |x' - y'| := abs_sub_comm y' x'

/-- `TwoPointIntExt` is a representable autometrized algebra. -/
instance instRepresentableAutometrizedAlgebra :
    RepresentableAutometrizedAlgebra TwoPointIntExt where
  __ := instAddCommMonoid
  __ := (inferInstance : Lattice TwoPointIntExt)
  __ := instHasAutometric
  add_sup := IsCommLatticeMonoid.add_sup
  add_inf := IsCommLatticeMonoid.add_inf
  autometric_nonneg := autometric_nonneg
  autometric_eq_zero_iff := autometric_eq_zero_iff
  autometric_comm := autometric_comm
  autometric_triangle := autometric_triangle
  autometric_zero_of_nonneg _ hx := autometric_zero_of_nonneg hx
  isContraction_add_left := isContraction_add_left
  isContraction_sup_left := isContraction_sup_left
  isContraction_inf_left := isContraction_inf_left
  isContraction_autometric_left := isContraction_autometric_left

/-- Axiom (4) holds in `TwoPointIntExt`: `(a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0`. -/
theorem autometric_sup_inf_eq_zero (a b : TwoPointIntExt) :
    (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0 := by
  rcases le_total a b with hab | hba
  · rw [sup_eq_right.mpr hab, autometric_self, inf_eq_right.mpr (autometric_nonneg a b)]
  · rw [sup_eq_left.mpr hba, autometric_self, inf_eq_left.mpr (autometric_nonneg b a)]

/-- Explicit Axiom (2) failure witness in `TwoPointIntExt`:
`(top ⋆ (top ⊓ bot)) + (top ⊓ bot) = bot` with `bot ≠ top`. -/
theorem top_autometric_inf_bot_add_inf :
    (TwoPointIntExt.top ⋆ (TwoPointIntExt.top ⊓ TwoPointIntExt.bot)) +
      (TwoPointIntExt.top ⊓ TwoPointIntExt.bot) = TwoPointIntExt.bot ∧
      TwoPointIntExt.bot ≠ TwoPointIntExt.top := by
  refine ⟨?_, bot_lt_top.ne⟩
  rw [inf_eq_right.mpr bot_lt_top.le, top_autometric_bot, add_bot]

/-- Explicit Axiom (2) failure in `TwoPointIntExt`:
`(top ⋆ (top ⊓ bot)) + bot ≠ top ⊔ bot`. -/
theorem top_autometric_inf_bot_add_bot_ne_sup :
    (TwoPointIntExt.top ⋆ (TwoPointIntExt.top ⊓ TwoPointIntExt.bot)) + TwoPointIntExt.bot ≠
      TwoPointIntExt.top ⊔ TwoPointIntExt.bot := by
  rw [add_bot, sup_eq_left.mpr bot_lt_top.le]
  exact bot_lt_top.ne

/-- Axiom (2) is independent of Axioms (1), (3), and (4): `TwoPointIntExt` satisfies Axioms (1),
(3), and (4), yet fails Axiom (2). -/
theorem not_forall_autometric_inf_add :
    ¬ ∀ a b : TwoPointIntExt, (a ⋆ (a ⊓ b)) + b = a ⊔ b := fun h =>
  top_autometric_inf_bot_add_bot_ne_sup (h .top .bot)

/-- No `ALMonoid TwoPointIntExt` structure can share the canonical addition, order, and autometric
of `TwoPointIntExt`. -/
theorem not_exists_alMonoid :
    ¬ ∃ M : ALMonoid TwoPointIntExt,
      (∀ a b : TwoPointIntExt,
        @HAdd.hAdd _ _ _ (@instHAdd _ M.toAddCommMonoid.toAdd) a b = a + b) ∧
        (∀ a b : TwoPointIntExt, @LE.le _ M.toLattice.toLE a b ↔ a ≤ b) ∧
        (∀ a b : TwoPointIntExt, @HasAutometric.autometric _ M.toHasAutometric a b = a ⋆ b) := by
  rintro ⟨M, hadd, hle, hstar⟩
  obtain ⟨hsup, hinf, _⟩ := alMonoid_agree_sup_inf_zero
    instRepresentableAutometrizedAlgebra.toLattice 0 (autometric_self 0) M
    (fun a b => hle a b) hstar
  refine not_forall_autometric_inf_add fun a b => ?_
  have hm := M.autometric_inf_add a b
  change @HAdd.hAdd _ _ _ (@instHAdd _ M.toAddCommMonoid.toAdd)
    (@HasAutometric.autometric _ M.toHasAutometric a (@Min.min _ M.toLattice.toMin a b)) b =
    @Max.max _ M.toLattice.toMax a b at hm
  rwa [hinf, hstar, hadd, hsup] at hm

end TwoPointIntExt

end Papers.arxiv_2402_01907
