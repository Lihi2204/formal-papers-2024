module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.ModelTheory.Complexity
public import Papers.arxiv_2410_13053.Defs
public import TauCeti.RingTheory.Polynomial.Subresultant.Signed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Ordered-Ring Formulas and Iterated Integer Polynomials

This module provides computable syntax constructors for `langOR` terms and formulas together with
computable iterated multivariate integer polynomials `IPoly n` and their univariate operations
(addition, multiplication, derivative, monic normalization, monic polynomial division, and signed
principal subresultant coefficients), bridged to Mathlib's `MvPolynomial`/`Polynomial` and
TauCeti's `Polynomial.signedPsc`.

## Main definitions

* `orZero`, `orOne`, `orAdd`, `orMul`, `orNeg`, `orSub`, `orIntCast`, `orPow`: computable
  `langOR.Term` constructors.
* `orEq`, `orLe`, `orLt`, `orGt`, `orSign`, `orAnd`, `orOr`, `orNot`, `orEx`, `orAll`,
  `orAndList`, `orOrList`: computable `langOR.BoundedFormula` constructors.
* `IPoly`: computable multivariate integer polynomials in `n` variables, represented iteratively
  as dense univariate coefficient lists over `IPoly (n - 1)`.
* `upModByMonic`, `upMonicNorm`, `upScaleEven`, `cDet`, `upSignedPsc`: computable polynomial
  division, normalization, and signed principal subresultant coefficients.
-/

public section

open FirstOrder FirstOrder.Language MvPolynomial Polynomial

namespace Papers.arxiv_2410_13053

/-! ### Computable `langOR` term and formula constructors -/

/-- The zero constant term in `langOR`. -/
def orZero {α : Type*} : langOR.Term α :=
  Term.func (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0

/-- The one constant term in `langOR`. -/
def orOne {α : Type*} : langOR.Term α :=
  Term.func (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0

/-- Negation term in `langOR`. -/
def orNeg {α : Type*} (t : langOR.Term α) : langOR.Term α :=
  Term.func (Sum.inl FirstOrder.Ring.negFunc) (fun _ ↦ t)

/-- Addition term in `langOR`. -/
def orAdd {α : Type*} (t₁ t₂ : langOR.Term α) : langOR.Term α :=
  Term.func (Sum.inl FirstOrder.Ring.addFunc) (fun i : Fin 2 ↦ if i.val = 0 then t₁ else t₂)

/-- Subtraction term in `langOR`. -/
def orSub {α : Type*} (t₁ t₂ : langOR.Term α) : langOR.Term α :=
  orAdd t₁ (orNeg t₂)

/-- Multiplication term in `langOR`. -/
def orMul {α : Type*} (t₁ t₂ : langOR.Term α) : langOR.Term α :=
  Term.func (Sum.inl FirstOrder.Ring.mulFunc) (fun i : Fin 2 ↦ if i.val = 0 then t₁ else t₂)

/-- Natural-number constant term in `langOR`. -/
def orNatCast {α : Type*} : ℕ → langOR.Term α
  | 0 => orZero
  | k + 1 => orAdd (orNatCast k) orOne

/-- Integer constant term in `langOR`. -/
def orIntCast {α : Type*} : ℤ → langOR.Term α
  | Int.ofNat n => orNatCast n
  | Int.negSucc n => orNeg (orNatCast (n + 1))

/-- Natural-number power term in `langOR`. -/
def orPow {α : Type*} (t : langOR.Term α) : ℕ → langOR.Term α
  | 0 => orOne
  | k + 1 => orMul (orPow t k) t

@[simp]
theorem realizeTermOR_orZero {α : Type*} (v : α → ℝ) :
    RealizeTermOR (orZero : langOR.Term α) v = 0 :=
  realizeTermOR_zero v Fin.elim0

@[simp]
theorem realizeTermOR_orOne {α : Type*} (v : α → ℝ) :
    RealizeTermOR (orOne : langOR.Term α) v = 1 :=
  realizeTermOR_one v Fin.elim0

@[simp]
theorem realizeTermOR_orNeg {α : Type*} (t : langOR.Term α) (v : α → ℝ) :
    RealizeTermOR (orNeg t) v = -RealizeTermOR t v :=
  realizeTermOR_neg v (fun _ ↦ t)

@[simp]
theorem realizeTermOR_orAdd {α : Type*} (t₁ t₂ : langOR.Term α) (v : α → ℝ) :
    RealizeTermOR (orAdd t₁ t₂) v = RealizeTermOR t₁ v + RealizeTermOR t₂ v := by
  simp [orAdd]

@[simp]
theorem realizeTermOR_orSub {α : Type*} (t₁ t₂ : langOR.Term α) (v : α → ℝ) :
    RealizeTermOR (orSub t₁ t₂) v = RealizeTermOR t₁ v - RealizeTermOR t₂ v := by
  simp only [orSub, realizeTermOR_orAdd, realizeTermOR_orNeg, sub_eq_add_neg]

@[simp]
theorem realizeTermOR_orMul {α : Type*} (t₁ t₂ : langOR.Term α) (v : α → ℝ) :
    RealizeTermOR (orMul t₁ t₂) v = RealizeTermOR t₁ v * RealizeTermOR t₂ v := by
  simp [orMul]

@[simp]
theorem realizeTermOR_orNatCast {α : Type*} (k : ℕ) (v : α → ℝ) :
    RealizeTermOR (orNatCast k : langOR.Term α) v = (k : ℝ) := by
  induction k with
  | zero => simp [orNatCast]
  | succ k ih =>
    simp only [orNatCast, realizeTermOR_orAdd, realizeTermOR_orOne, ih]
    push_cast
    ring

@[simp]
theorem realizeTermOR_orIntCast {α : Type*} (c : ℤ) (v : α → ℝ) :
    RealizeTermOR (orIntCast c : langOR.Term α) v = (c : ℝ) := by
  cases c with
  | ofNat n => simp [orIntCast]
  | negSucc n =>
    simp only [orIntCast, realizeTermOR_orNeg, realizeTermOR_orNatCast, Int.cast_negSucc]

@[simp]
theorem realizeTermOR_orPow {α : Type*} (t : langOR.Term α) (k : ℕ) (v : α → ℝ) :
    RealizeTermOR (orPow t k) v = (RealizeTermOR t v) ^ k := by
  induction k with
  | zero => simp [orPow]
  | succ k ih =>
    simp only [orPow, realizeTermOR_orMul, ih, pow_succ]

/-- Computable falsum bounded formula. -/
def orBot {α : Type*} {n : ℕ} : langOR.BoundedFormula α n :=
  BoundedFormula.falsum

/-- Computable implication bounded formula. -/
def orImp {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n) :
    langOR.BoundedFormula α n :=
  BoundedFormula.imp φ ψ

/-- Computable negation bounded formula. -/
def orNot {α : Type*} {n : ℕ} (φ : langOR.BoundedFormula α n) : langOR.BoundedFormula α n :=
  orImp φ orBot

/-- Computable truth bounded formula. -/
def orTop {α : Type*} {n : ℕ} : langOR.BoundedFormula α n :=
  orNot orBot

/-- Computable disjunction bounded formula. -/
def orOr {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n) : langOR.BoundedFormula α n :=
  orImp (orNot φ) ψ

/-- Computable conjunction bounded formula. -/
def orAnd {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n) : langOR.BoundedFormula α n :=
  orNot (orImp φ (orNot ψ))

/-- Computable biconditional bounded formula. -/
def orIff {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n) : langOR.BoundedFormula α n :=
  orAnd (orImp φ ψ) (orImp ψ φ)

/-- Computable equality atomic formula. -/
def orEq {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n)) : langOR.BoundedFormula α n :=
  BoundedFormula.equal t₁ t₂

/-- Computable `≤` atomic formula. -/
def orLe {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n)) : langOR.BoundedFormula α n :=
  BoundedFormula.rel (Sum.inr FirstOrder.Language.orderRel.le)
    (fun i : Fin 2 ↦ if i.val = 0 then t₁ else t₂)

/-- Computable `<` formula (`¬ (t₂ ≤ t₁)`). -/
def orLt {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n)) : langOR.BoundedFormula α n :=
  orNot (orLe t₂ t₁)

/-- Computable `>` formula (`¬ (t₁ ≤ t₂)`). -/
def orGt {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n)) : langOR.BoundedFormula α n :=
  orNot (orLe t₁ t₂)

/-- Computable sign formula saying `SignType.sign (t) = s`. -/
def orSign {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) :
    SignType → langOR.BoundedFormula α n
  | .zero => orEq t orZero
  | .neg => orLt t orZero
  | .pos => orGt t orZero

/-- Computable universal quantifier. -/
def orAll {α : Type*} {n : ℕ} (φ : langOR.BoundedFormula α (n + 1)) :
    langOR.BoundedFormula α n :=
  BoundedFormula.all φ

/-- Computable existential quantifier. -/
def orEx {α : Type*} {n : ℕ} (φ : langOR.BoundedFormula α (n + 1)) :
    langOR.BoundedFormula α n :=
  orNot (orAll (orNot φ))

/-- Computable conjunction of a list of formulas. -/
def orAndList {α : Type*} {n : ℕ} : List (langOR.BoundedFormula α n) → langOR.BoundedFormula α n
  | [] => orTop
  | φ :: rest => orAnd φ (orAndList rest)

/-- Computable disjunction of a list of formulas. -/
def orOrList {α : Type*} {n : ℕ} : List (langOR.BoundedFormula α n) → langOR.BoundedFormula α n
  | [] => orBot
  | φ :: rest => orOr φ (orOrList rest)

@[simp]
theorem realizeBoundedOR_orBot {α : Type*} {n : ℕ} (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orBot : langOR.BoundedFormula α n) v xs ↔ False :=
  realizeBoundedOR_falsum v xs

@[simp]
theorem realizeBoundedOR_orImp {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orImp φ ψ) v xs ↔
      (RealizeBoundedOR φ v xs → RealizeBoundedOR ψ v xs) :=
  realizeBoundedOR_imp φ ψ v xs

@[simp]
theorem realizeBoundedOR_orNot {α : Type*} {n : ℕ} (φ : langOR.BoundedFormula α n)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orNot φ) v xs ↔ ¬ RealizeBoundedOR φ v xs := by
  simp [orNot]

@[simp]
theorem realizeBoundedOR_orTop {α : Type*} {n : ℕ} (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orTop : langOR.BoundedFormula α n) v xs ↔ True := by
  simp [orTop]

@[simp]
theorem realizeBoundedOR_orOr {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orOr φ ψ) v xs ↔
      (RealizeBoundedOR φ v xs ∨ RealizeBoundedOR ψ v xs) := by
  simp only [orOr, realizeBoundedOR_orImp, realizeBoundedOR_orNot]
  tauto

@[simp]
theorem realizeBoundedOR_orAnd {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orAnd φ ψ) v xs ↔
      (RealizeBoundedOR φ v xs ∧ RealizeBoundedOR ψ v xs) := by
  simp only [orAnd, realizeBoundedOR_orNot, realizeBoundedOR_orImp]
  tauto

@[simp]
theorem realizeBoundedOR_orIff {α : Type*} {n : ℕ} (φ ψ : langOR.BoundedFormula α n)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orIff φ ψ) v xs ↔
      (RealizeBoundedOR φ v xs ↔ RealizeBoundedOR ψ v xs) := by
  simp only [orIff, realizeBoundedOR_orAnd, realizeBoundedOR_orImp]
  tauto

@[simp]
theorem realizeBoundedOR_orEq {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orEq t₁ t₂) v xs ↔
      RealizeTermOR t₁ (Sum.elim v xs) = RealizeTermOR t₂ (Sum.elim v xs) :=
  realizeBoundedOR_equal t₁ t₂ v xs

@[simp]
theorem realizeBoundedOR_orLe {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orLe t₁ t₂) v xs ↔
      RealizeTermOR t₁ (Sum.elim v xs) ≤ RealizeTermOR t₂ (Sum.elim v xs) := by
  simp [orLe]

@[simp]
theorem realizeBoundedOR_orLt {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orLt t₁ t₂) v xs ↔
      RealizeTermOR t₁ (Sum.elim v xs) < RealizeTermOR t₂ (Sum.elim v xs) := by
  simp [orLt]

@[simp]
theorem realizeBoundedOR_orGt {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orGt t₁ t₂) v xs ↔
      RealizeTermOR t₂ (Sum.elim v xs) < RealizeTermOR t₁ (Sum.elim v xs) := by
  simp [orGt]

@[simp]
theorem realizeBoundedOR_orSign {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n))
    (s : SignType) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orSign t s) v xs ↔
      SignType.sign (RealizeTermOR t (Sum.elim v xs)) = s := by
  cases s <;> simp [orSign, sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff]

@[simp]
theorem realizeBoundedOR_orAll {α : Type*} {n : ℕ} (φ : langOR.BoundedFormula α (n + 1))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orAll φ) v xs ↔ ∀ a : ℝ, RealizeBoundedOR φ v (Fin.snoc xs a) :=
  realizeBoundedOR_all φ v xs

@[simp]
theorem realizeBoundedOR_orEx {α : Type*} {n : ℕ} (φ : langOR.BoundedFormula α (n + 1))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orEx φ) v xs ↔ ∃ a : ℝ, RealizeBoundedOR φ v (Fin.snoc xs a) := by
  simp [orEx]

@[simp]
theorem realizeBoundedOR_orAndList {α : Type*} {n : ℕ}
    (l : List (langOR.BoundedFormula α n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orAndList l) v xs ↔ ∀ φ ∈ l, RealizeBoundedOR φ v xs := by
  induction l with
  | nil => simp [orAndList]
  | cons φ rest ih => simp [orAndList, ih]

@[simp]
theorem realizeBoundedOR_orOrList {α : Type*} {n : ℕ}
    (l : List (langOR.BoundedFormula α n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orOrList l) v xs ↔ ∃ φ ∈ l, RealizeBoundedOR φ v xs := by
  induction l with
  | nil => simp [orOrList]
  | cons φ rest ih => simp [orOrList, ih]

@[simp]
theorem realizeOR_orBot {α : Type*} (v : α → ℝ) :
    RealizeOR (orBot : langOR.Formula α) v ↔ False := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orBot v default

@[simp]
theorem realizeOR_orTop {α : Type*} (v : α → ℝ) :
    RealizeOR (orTop : langOR.Formula α) v ↔ True := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orTop v default

@[simp]
theorem realizeOR_orImp {α : Type*} (φ ψ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR (orImp φ ψ) v ↔ (RealizeOR φ v → RealizeOR ψ v) := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orImp φ ψ v default

@[simp]
theorem realizeOR_orNot {α : Type*} (φ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR (orNot φ) v ↔ ¬ RealizeOR φ v := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orNot φ v default

@[simp]
theorem realizeOR_orOr {α : Type*} (φ ψ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR (orOr φ ψ) v ↔ (RealizeOR φ v ∨ RealizeOR ψ v) := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orOr φ ψ v default

@[simp]
theorem realizeOR_orAnd {α : Type*} (φ ψ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR (orAnd φ ψ) v ↔ (RealizeOR φ v ∧ RealizeOR ψ v) := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orAnd φ ψ v default

@[simp]
theorem realizeOR_orIff {α : Type*} (φ ψ : langOR.Formula α) (v : α → ℝ) :
    RealizeOR (orIff φ ψ) v ↔ (RealizeOR φ v ↔ RealizeOR ψ v) := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orIff φ ψ v default

@[simp]
theorem realizeOR_orEq {α : Type*} (t₁ t₂ : langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orEq t₁ t₂) v ↔
      RealizeTermOR t₁ (Sum.elim v default) = RealizeTermOR t₂ (Sum.elim v default) := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orEq t₁ t₂ v default

@[simp]
theorem realizeOR_orLe {α : Type*} (t₁ t₂ : langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orLe t₁ t₂) v ↔
      RealizeTermOR t₁ (Sum.elim v default) ≤ RealizeTermOR t₂ (Sum.elim v default) := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orLe t₁ t₂ v default

@[simp]
theorem realizeOR_orLt {α : Type*} (t₁ t₂ : langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orLt t₁ t₂) v ↔
      RealizeTermOR t₁ (Sum.elim v default) < RealizeTermOR t₂ (Sum.elim v default) := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orLt t₁ t₂ v default

@[simp]
theorem realizeOR_orGt {α : Type*} (t₁ t₂ : langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orGt t₁ t₂) v ↔
      RealizeTermOR t₂ (Sum.elim v default) < RealizeTermOR t₁ (Sum.elim v default) := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orGt t₁ t₂ v default

@[simp]
theorem realizeOR_orSign {α : Type*} (t : langOR.Term (α ⊕ Fin 0)) (s : SignType) (v : α → ℝ) :
    RealizeOR (orSign t s) v ↔ SignType.sign (RealizeTermOR t (Sum.elim v default)) = s := by
  rw [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orSign t s v default

@[simp]
theorem realizeOR_orAndList {α : Type*} (l : List (langOR.Formula α)) (v : α → ℝ) :
    RealizeOR (orAndList l) v ↔ ∀ φ ∈ l, RealizeOR φ v := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orAndList l v default

@[simp]
theorem realizeOR_orOrList {α : Type*} (l : List (langOR.Formula α)) (v : α → ℝ) :
    RealizeOR (orOrList l) v ↔ ∃ φ ∈ l, RealizeOR φ v := by
  simp only [realizeOR_iff_realizeBoundedOR]; exact realizeBoundedOR_orOrList l v default

/-- Quantifier-freeness preservation lemmas for computable formula builders. -/
theorem isQF_orBot {α : Type*} {n : ℕ} : (orBot : langOR.BoundedFormula α n).IsQF :=
  BoundedFormula.isQF_bot

theorem isQF_orImp {α : Type*} {n : ℕ} {φ ψ : langOR.BoundedFormula α n}
    (hφ : φ.IsQF) (hψ : ψ.IsQF) : (orImp φ ψ).IsQF :=
  BoundedFormula.IsQF.imp hφ hψ

theorem isQF_orNot {α : Type*} {n : ℕ} {φ : langOR.BoundedFormula α n}
    (hφ : φ.IsQF) : (orNot φ).IsQF :=
  isQF_orImp hφ isQF_orBot

theorem isQF_orTop {α : Type*} {n : ℕ} : (orTop : langOR.BoundedFormula α n).IsQF :=
  isQF_orNot isQF_orBot

theorem isQF_orOr {α : Type*} {n : ℕ} {φ ψ : langOR.BoundedFormula α n}
    (hφ : φ.IsQF) (hψ : ψ.IsQF) : (orOr φ ψ).IsQF :=
  isQF_orImp (isQF_orNot hφ) hψ

theorem isQF_orAnd {α : Type*} {n : ℕ} {φ ψ : langOR.BoundedFormula α n}
    (hφ : φ.IsQF) (hψ : ψ.IsQF) : (orAnd φ ψ).IsQF :=
  isQF_orNot (isQF_orImp hφ (isQF_orNot hψ))

theorem isQF_orEq {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n)) :
    (orEq t₁ t₂).IsQF :=
  (BoundedFormula.IsAtomic.equal t₁ t₂).isQF

theorem isQF_orLe {α : Type*} {n : ℕ} (t₁ t₂ : langOR.Term (α ⊕ Fin n)) :
    (orLe t₁ t₂).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem isQF_orSign {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (s : SignType) :
    (orSign t s).IsQF := by
  cases s
  · exact isQF_orEq _ _
  · exact isQF_orNot (isQF_orLe _ _)
  · exact isQF_orNot (isQF_orLe _ _)

theorem isQF_orAndList {α : Type*} {n : ℕ} {l : List (langOR.BoundedFormula α n)}
    (hl : ∀ φ ∈ l, φ.IsQF) : (orAndList l).IsQF := by
  induction l with
  | nil => exact isQF_orTop
  | cons φ rest ih =>
    exact isQF_orAnd (hl φ (by simp)) (ih fun ψ hψ ↦ hl ψ (by simp [hψ]))

theorem isQF_orOrList {α : Type*} {n : ℕ} {l : List (langOR.BoundedFormula α n)}
    (hl : ∀ φ ∈ l, φ.IsQF) : (orOrList l).IsQF := by
  induction l with
  | nil => exact isQF_orBot
  | cons φ rest ih =>
    exact isQF_orOr (hl φ (by simp)) (ih fun ψ hψ ↦ hl ψ (by simp [hψ]))

/-! ### Computable iterated multivariate integer polynomials `IPoly n` -/

/-- Computable multivariate integer polynomials in `n` variables, stored iteratively as dense
coefficient lists in variable `0` over `IPoly (n - 1)`. -/
@[expose] def IPoly : ℕ → Type
  | 0 => ℤ
  | n + 1 => List (IPoly n)

/-- Extract the underlying coefficient list of `p : IPoly (n + 1)`. -/
def IPoly.coeffs {n : ℕ} (p : IPoly (n + 1)) : List (IPoly n) :=
  p

/-- Construct `IPoly (n + 1)` from a coefficient list. -/
def IPoly.ofCoeffs {n : ℕ} (cs : List (IPoly n)) : IPoly (n + 1) :=
  cs

/-- Extract the integer value of a 0-variable polynomial. -/
def IPoly.valZero (p : IPoly 0) : ℤ :=
  p

/-- Zero polynomial in `IPoly n`. -/
def ipZero : (n : ℕ) → IPoly n
  | 0 => (0 : ℤ)
  | _ + 1 => []

/-- Constant `1` polynomial in `IPoly n`. -/
def ipOne : (n : ℕ) → IPoly n
  | 0 => (1 : ℤ)
  | n + 1 => [ipOne n]

/-- Constant integer polynomial in `IPoly n`. -/
def ipInt : (n : ℕ) → ℤ → IPoly n
  | 0, c => c
  | n + 1, c => [ipInt n c]

/-- Embed `IPoly n` as a constant polynomial in `IPoly (n + 1)`. -/
def ipConst {n : ℕ} (p : IPoly n) : IPoly (n + 1) :=
  [p]

/-- Coordinate variable `X_i` in `IPoly n`. -/
def ipVar : {n : ℕ} → Fin n → IPoly n
  | _ + 1, ⟨0, _⟩ => [ipZero _, ipOne _]
  | _ + 1, ⟨k + 1, h⟩ => [ipVar ⟨k, Nat.lt_of_succ_lt_succ h⟩]

/-- Listwise addition on univariate coefficient lists. -/
def listAdd {α : Type*} (add : α → α → α) : List α → List α → List α
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => add p q :: listAdd add ps qs

/-- Scale a coefficient list by a scalar. -/
def listScale {α : Type*} (mul : α → α → α) (c : α) : List α → List α
  | [] => []
  | p :: ps => mul c p :: listScale mul c ps

/-- Convolution multiplication on coefficient lists. -/
def listMul {α : Type*} (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | p :: ps, qs => listAdd add (listScale mul p qs) (zero :: listMul zero add mul ps qs)

/-- Addition in `IPoly n`. -/
def ipAdd : {n : ℕ} → IPoly n → IPoly n → IPoly n
  | 0, a, b => Int.add a b
  | _ + 1, ps, qs => listAdd ipAdd ps qs

/-- Negation in `IPoly n`. -/
def ipNeg : {n : ℕ} → IPoly n → IPoly n
  | 0, a => Int.neg a
  | _ + 1, ps => List.map ipNeg ps

/-- Subtraction in `IPoly n`. -/
def ipSub {n : ℕ} (p q : IPoly n) : IPoly n :=
  ipAdd p (ipNeg q)

/-- Multiplication in `IPoly n`. -/
def ipMul : {n : ℕ} → IPoly n → IPoly n → IPoly n
  | 0, a, b => Int.mul a b
  | n + 1, ps, qs => listMul (ipZero n) ipAdd ipMul ps qs

/-- Natural-number power in `IPoly n`. -/
def ipPow {n : ℕ} (p : IPoly n) : ℕ → IPoly n
  | 0 => ipOne n
  | k + 1 => ipMul (ipPow p k) p

/-- Evaluate a list of `IPoly n` coefficients as a polynomial in `v 0`. -/
def evalListR {n : ℕ} (evalCoeff : IPoly n → (Fin n → ℝ) → ℝ) :
    List (IPoly n) → (Fin (n + 1) → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, v => evalCoeff c (v ∘ Fin.succ) + v 0 * evalListR evalCoeff cs v

/-- Evaluate an `IPoly n` at a real tuple `v : Fin n → ℝ`. -/
def ipEvalR : {n : ℕ} → IPoly n → (Fin n → ℝ) → ℝ
  | 0, a, _ => (IPoly.valZero a : ℝ)
  | _ + 1, cs, v => evalListR ipEvalR cs v

/-- Convert a coefficient list into a Mathlib `MvPolynomial (Fin (n + 1)) ℤ`. -/
noncomputable def listToMvPoly {n : ℕ} (toMv : IPoly n → MvPolynomial (Fin n) ℤ) :
    List (IPoly n) → MvPolynomial (Fin (n + 1)) ℤ
  | [] => 0
  | c :: cs => MvPolynomial.rename Fin.succ (toMv c) + MvPolynomial.X 0 * listToMvPoly toMv cs

/-- Convert an `IPoly n` into a Mathlib `MvPolynomial (Fin n) ℤ`. -/
noncomputable def ipToMvPoly : {n : ℕ} → IPoly n → MvPolynomial (Fin n) ℤ
  | 0, a => MvPolynomial.C (IPoly.valZero a)
  | _ + 1, cs => listToMvPoly ipToMvPoly cs

/-- Convert a coefficient list `cs : List (IPoly n)` into a `Polynomial (MvPolynomial (Fin n) ℤ)`.
-/
noncomputable def listToPoly {n : ℕ} : List (IPoly n) → Polynomial (MvPolynomial (Fin n) ℤ)
  | [] => 0
  | c :: cs => Polynomial.C (ipToMvPoly c) + Polynomial.X * listToPoly cs

/-- Convert `p : IPoly (n + 1)` into a `Polynomial (MvPolynomial (Fin n) ℤ)`. -/
noncomputable def upToPoly {n : ℕ} (p : IPoly (n + 1)) : Polynomial (MvPolynomial (Fin n) ℤ) :=
  listToPoly p.coeffs

/-- Convert a coefficient list into a computable `langOR.Term (Fin (n + 1))`. -/
def listToTerm {n : ℕ} (toT : IPoly n → langOR.Term (Fin n)) :
    List (IPoly n) → langOR.Term (Fin (n + 1))
  | [] => orZero
  | c :: cs => orAdd ((toT c).relabel Fin.succ) (orMul (Term.var 0) (listToTerm toT cs))

/-- Convert an `IPoly n` into a computable `langOR.Term (Fin n)`. -/
def ipToTerm : {n : ℕ} → IPoly n → langOR.Term (Fin n)
  | 0, a => orIntCast (IPoly.valZero a)
  | _ + 1, cs => listToTerm ipToTerm cs

/-- Convert an `IPoly n` into a `langOR.Term (Fin n ⊕ Fin 0)` for `Formula (Fin n)`. -/
def ipToFormulaTerm {n : ℕ} (p : IPoly n) : langOR.Term (Fin n ⊕ Fin 0) :=
  (ipToTerm p).relabel Sum.inl

/-- Convert a `langOR.Term (Fin n)` into an `IPoly n`. -/
def termToIPoly {n : ℕ} : langOR.Term (Fin n) → IPoly n
  | Term.var i => ipVar i
  | Term.func f ts =>
    match f with
    | Sum.inl FirstOrder.ringFunc.zero => ipZero n
    | Sum.inl FirstOrder.ringFunc.one => ipOne n
    | Sum.inl FirstOrder.ringFunc.neg => ipNeg (termToIPoly (ts 0))
    | Sum.inl FirstOrder.ringFunc.add => ipAdd (termToIPoly (ts 0)) (termToIPoly (ts 1))
    | Sum.inl FirstOrder.ringFunc.mul => ipMul (termToIPoly (ts 0)) (termToIPoly (ts 1))
    | Sum.inr r => Empty.elim r

/-! ### Homomorphism properties of `ipToMvPoly`, `upToPoly`, `ipEvalR`, and `ipToTerm` -/

@[simp]
theorem ipToMvPoly_zero (n : ℕ) : ipToMvPoly (ipZero n) = 0 := by
  cases n <;> simp [ipZero, ipToMvPoly, IPoly.valZero, listToMvPoly]

@[simp]
theorem ipToMvPoly_one (n : ℕ) : ipToMvPoly (ipOne n) = 1 := by
  induction n with
  | zero => simp [ipOne, ipToMvPoly, IPoly.valZero]
  | succ n ih => simp [ipOne, ipToMvPoly, listToMvPoly, ih]

@[simp]
theorem ipToMvPoly_int (n : ℕ) (c : ℤ) : ipToMvPoly (ipInt n c) = MvPolynomial.C c := by
  induction n with
  | zero => simp [ipInt, ipToMvPoly, IPoly.valZero]
  | succ n ih => simp [ipInt, ipToMvPoly, listToMvPoly, ih]

@[simp]
theorem ipToMvPoly_var {n : ℕ} (i : Fin n) : ipToMvPoly (ipVar i) = MvPolynomial.X i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h0 : ipVar (0 : Fin (n + 1)) = ([ipZero n, ipOne n] : IPoly (n + 1)) := rfl
      rw [h0]
      simp [ipToMvPoly, listToMvPoly]
    | succ j =>
      have hj : ipVar j.succ = ([ipVar j] : IPoly (n + 1)) := rfl
      rw [hj]
      simp [ipToMvPoly, listToMvPoly, ih j]

private theorem listToMvPoly_listAdd {n : ℕ}
    (ih : ∀ a b : IPoly n, ipToMvPoly (ipAdd a b) = ipToMvPoly a + ipToMvPoly b)
    (ps qs : List (IPoly n)) :
    listToMvPoly ipToMvPoly (listAdd ipAdd ps qs) =
      listToMvPoly ipToMvPoly ps + listToMvPoly ipToMvPoly qs := by
  induction ps generalizing qs with
  | nil => simp [listAdd, listToMvPoly]
  | cons a as iha =>
    cases qs with
    | nil => simp [listAdd, listToMvPoly]
    | cons b bs =>
      simp only [listAdd, listToMvPoly, ih, iha, map_add]
      ring

@[simp]
theorem ipToMvPoly_add {n : ℕ} (p q : IPoly n) :
    ipToMvPoly (ipAdd p q) = ipToMvPoly p + ipToMvPoly q := by
  induction n with
  | zero =>
    change MvPolynomial.C ((p.valZero : ℤ) + q.valZero) =
      MvPolynomial.C p.valZero + MvPolynomial.C q.valZero
    exact map_add _ _ _
  | succ n ih => exact listToMvPoly_listAdd ih p q

@[simp]
theorem ipToMvPoly_neg {n : ℕ} (p : IPoly n) :
    ipToMvPoly (ipNeg p) = -ipToMvPoly p := by
  induction n with
  | zero =>
    change MvPolynomial.C (-p.valZero) = -MvPolynomial.C p.valZero
    exact map_neg _ _
  | succ n ih =>
    change listToMvPoly ipToMvPoly (List.map ipNeg (p : List (IPoly n))) =
      -listToMvPoly ipToMvPoly (p : List (IPoly n))
    induction (p : List (IPoly n)) with
    | nil => simp [listToMvPoly]
    | cons a as iha =>
      simp only [List.map_cons, listToMvPoly, ih, iha, map_neg]
      ring

@[simp]
theorem ipToMvPoly_sub {n : ℕ} (p q : IPoly n) :
    ipToMvPoly (ipSub p q) = ipToMvPoly p - ipToMvPoly q := by
  simp [ipSub, sub_eq_add_neg]

private theorem listToMvPoly_listScale {n : ℕ}
    (ihm : ∀ a b : IPoly n, ipToMvPoly (ipMul a b) = ipToMvPoly a * ipToMvPoly b)
    (c : IPoly n) (qs : List (IPoly n)) :
    listToMvPoly ipToMvPoly (listScale ipMul c qs) =
      MvPolynomial.rename Fin.succ (ipToMvPoly c) * listToMvPoly ipToMvPoly qs := by
  induction qs with
  | nil => simp [listScale, listToMvPoly]
  | cons b bs ihb =>
    simp only [listScale, listToMvPoly, ihm, ihb, map_mul]
    ring

private theorem listToMvPoly_listMul {n : ℕ}
    (ihm : ∀ a b : IPoly n, ipToMvPoly (ipMul a b) = ipToMvPoly a * ipToMvPoly b)
    (ps qs : List (IPoly n)) :
    listToMvPoly ipToMvPoly (listMul (ipZero n) ipAdd ipMul ps qs) =
      listToMvPoly ipToMvPoly ps * listToMvPoly ipToMvPoly qs := by
  induction ps with
  | nil => simp [listMul, listToMvPoly]
  | cons a as iha =>
    simp only [listMul]
    rw [listToMvPoly_listAdd ipToMvPoly_add, listToMvPoly_listScale ihm]
    simp only [listToMvPoly, ipToMvPoly_zero, map_zero, zero_add, iha]
    ring

@[simp]
theorem ipToMvPoly_mul {n : ℕ} (p q : IPoly n) :
    ipToMvPoly (ipMul p q) = ipToMvPoly p * ipToMvPoly q := by
  induction n with
  | zero =>
    change MvPolynomial.C (p.valZero * q.valZero) =
      MvPolynomial.C p.valZero * MvPolynomial.C q.valZero
    exact map_mul _ _ _
  | succ n ih => exact listToMvPoly_listMul ih p q

@[simp]
theorem ipToMvPoly_pow {n : ℕ} (p : IPoly n) (k : ℕ) :
    ipToMvPoly (ipPow p k) = ipToMvPoly p ^ k := by
  induction k with
  | zero => simp [ipPow]
  | succ k ih => simp [ipPow, ih, pow_succ]

/-- Real evaluation of `IPoly n` agrees with `MvPolynomial.aeval` of `ipToMvPoly`. -/
theorem ipEvalR_eq_aeval {n : ℕ} (p : IPoly n) (v : Fin n → ℝ) :
    ipEvalR p v = MvPolynomial.aeval v (ipToMvPoly p) := by
  induction n with
  | zero => simp [ipEvalR, ipToMvPoly]
  | succ n ih =>
    change evalListR ipEvalR (p : List (IPoly n)) v =
      MvPolynomial.aeval v (listToMvPoly ipToMvPoly (p : List (IPoly n)))
    induction (p : List (IPoly n)) with
    | nil => simp [evalListR, listToMvPoly]
    | cons c cs ihcs =>
      simp only [evalListR, listToMvPoly, map_add, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_rename, ih, ihcs]

/-- Realization of `ipToTerm p` equals `ipEvalR p`. -/
theorem realizeTermOR_ipToTerm {n : ℕ} (p : IPoly n) (v : Fin n → ℝ) :
    RealizeTermOR (ipToTerm p) v = ipEvalR p v := by
  induction n with
  | zero => simp [ipToTerm, ipEvalR]
  | succ n ih =>
    change RealizeTermOR (listToTerm ipToTerm (p : List (IPoly n))) v =
      evalListR ipEvalR (p : List (IPoly n)) v
    induction (p : List (IPoly n)) with
    | nil => simp [listToTerm, evalListR]
    | cons c cs ihcs =>
      simp only [listToTerm, evalListR, realizeTermOR_orAdd, realizeTermOR_orMul,
        realizeTermOR_var, realizeTermOR_relabel, ih, ihcs]

/-- Realization of `ipToFormulaTerm p` equals `ipEvalR p`. -/
@[simp]
theorem realizeTermOR_ipToFormulaTerm {n : ℕ} (p : IPoly n) (v : Fin n → ℝ) (xs : Fin 0 → ℝ) :
    RealizeTermOR (ipToFormulaTerm p) (Sum.elim v xs) = ipEvalR p v := by
  simp only [ipToFormulaTerm, realizeTermOR_relabel]
  have hcomp : Sum.elim v xs ∘ Sum.inl = v := rfl
  rw [hcomp, realizeTermOR_ipToTerm]

/-- `termToIPoly` preserves real evaluation. -/
theorem ipEvalR_termToIPoly {n : ℕ} (t : langOR.Term (Fin n)) (v : Fin n → ℝ) :
    ipEvalR (termToIPoly t) v = RealizeTermOR t v := by
  induction t with
  | var i =>
    rw [termToIPoly, ipEvalR_eq_aeval, ipToMvPoly_var, MvPolynomial.aeval_X, realizeTermOR_var]
  | func f ts ih =>
    rcases f with f | r
    · cases f with
      | add =>
        rw [termToIPoly, realizeTermOR_add, ipEvalR_eq_aeval, ipToMvPoly_add, map_add,
          ← ipEvalR_eq_aeval, ← ipEvalR_eq_aeval, ih 0, ih 1]
      | mul =>
        rw [termToIPoly, realizeTermOR_mul, ipEvalR_eq_aeval, ipToMvPoly_mul, map_mul,
          ← ipEvalR_eq_aeval, ← ipEvalR_eq_aeval, ih 0, ih 1]
      | neg =>
        rw [termToIPoly, realizeTermOR_neg, ipEvalR_eq_aeval, ipToMvPoly_neg, map_neg,
          ← ipEvalR_eq_aeval, ih 0]
      | zero =>
        rw [termToIPoly, realizeTermOR_zero, ipEvalR_eq_aeval, ipToMvPoly_zero, map_zero]
      | one =>
        rw [termToIPoly, realizeTermOR_one, ipEvalR_eq_aeval, ipToMvPoly_one, map_one]
    · exact Empty.elim r

/-! ### Univariate operations on `IPoly (n + 1)` and bridges to `Polynomial` -/

/-- The `k`-th coefficient of `p : IPoly (n + 1)`, defaulting to `ipZero n`. -/
def upCoeff {n : ℕ} (p : IPoly (n + 1)) (k : ℕ) : IPoly n :=
  p.coeffs.getD k (ipZero n)

/-- Length of the coefficient list of `p : IPoly (n + 1)`. -/
def upLen {n : ℕ} (p : IPoly (n + 1)) : ℕ :=
  p.coeffs.length

/-- Evaluation of `IPoly 0` is its integer value cast to `ℝ`. -/
@[simp]
theorem ipEvalR_zero_dim (a : IPoly 0) (v : Fin 0 → ℝ) :
    ipEvalR a v = (a.valZero : ℝ) := by
  rfl

/-- `upLen` equals the length of `p.coeffs`. -/
theorem upLen_eq_length_coeffs {n : ℕ} (p : IPoly (n + 1)) :
    upLen p = p.coeffs.length := by
  rfl

/-- `upCoeff p k` equals `ipZero n` whenever `upLen p ≤ k`. -/
theorem upCoeff_eq_zero_of_ge {n : ℕ} (p : IPoly (n + 1)) {k : ℕ} (hk : upLen p ≤ k) :
    upCoeff p k = ipZero n := by
  rw [upCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]

/-- `upCoeff p k` is the `k`-th entry of `p.coeffs` when `k < p.coeffs.length`. -/
theorem upCoeff_of_lt {n : ℕ} (p : IPoly (n + 1)) {k : ℕ} (hk : k < p.coeffs.length) :
    upCoeff p k = p.coeffs[k]'hk := by
  rw [upCoeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- `upToPoly (ipOne (n + 1)) = 1`. -/
@[simp]
theorem upToPoly_one (n : ℕ) : upToPoly (ipOne (n + 1)) = 1 := by
  simp [ipOne, upToPoly, IPoly.coeffs, listToPoly]

/-- `upCoeff (ipOne (n + 1)) 0 = ipOne n`. -/
@[simp]
theorem upCoeff_ipOne_zero (n : ℕ) : upCoeff (ipOne (n + 1)) 0 = ipOne n := by
  rfl

/-- `ipToMvPoly` of `ipZero` evaluated at `y` is `0`. -/
@[simp]
theorem ipEvalR_zero (n : ℕ) (v : Fin n → ℝ) : ipEvalR (ipZero n) v = 0 := by
  rw [ipEvalR_eq_aeval, ipToMvPoly_zero, map_zero]

/-- `ipEvalR` of `ipOne` evaluated at `y` is `1`. -/
@[simp]
theorem ipEvalR_one (n : ℕ) (v : Fin n → ℝ) : ipEvalR (ipOne n) v = 1 := by
  rw [ipEvalR_eq_aeval, ipToMvPoly_one, map_one]

/-- `ipEvalR` preserves negation. -/
@[simp]
theorem ipEvalR_neg {n : ℕ} (p : IPoly n) (v : Fin n → ℝ) :
    ipEvalR (ipNeg p) v = -ipEvalR p v := by
  rw [ipEvalR_eq_aeval, ipToMvPoly_neg, map_neg, ← ipEvalR_eq_aeval]

/-- `ipEvalR` preserves subtraction. -/
@[simp]
theorem ipEvalR_sub {n : ℕ} (p q : IPoly n) (v : Fin n → ℝ) :
    ipEvalR (ipSub p q) v = ipEvalR p v - ipEvalR q v := by
  rw [ipEvalR_eq_aeval, ipToMvPoly_sub, map_sub, ← ipEvalR_eq_aeval, ← ipEvalR_eq_aeval]

/-- `ipToMvPoly` of a 0-variable polynomial is `MvPolynomial.C a.valZero`. -/
theorem ipToMvPoly_zero_dim (a : IPoly 0) :
    ipToMvPoly a = MvPolynomial.C a.valZero := by
  rfl

/-- Coefficients of `upToPoly p` are `ipToMvPoly (upCoeff p k)`. -/
@[simp]
theorem coeff_upToPoly {n : ℕ} (p : IPoly (n + 1)) (k : ℕ) :
    (upToPoly p).coeff k = ipToMvPoly (upCoeff p k) := by
  change (listToPoly (p : List (IPoly n))).coeff k =
    ipToMvPoly ((p : List (IPoly n)).getD k (ipZero n))
  induction (p : List (IPoly n)) generalizing k with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k => simp [listToPoly, ih]

/-- Evaluating `upToPoly p` at `x` after specializing parameters `y` agrees with `ipEvalR`. -/
theorem eval_map_upToPoly {n : ℕ} (p : IPoly (n + 1)) (x : ℝ) (y : Fin n → ℝ) :
    ((upToPoly p).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).eval x =
      ipEvalR p (Fin.cons x y) := by
  change ((listToPoly (p : List (IPoly n))).map
      (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).eval x =
    evalListR ipEvalR (p : List (IPoly n)) (Fin.cons x y)
  induction (p : List (IPoly n)) with
  | nil => simp [listToPoly, evalListR]
  | cons c cs ih =>
    simp only [listToPoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih, evalListR, Fin.cons_zero]
    have hcomp : Fin.cons x y ∘ Fin.succ = y := by
      ext i
      simp
    rw [hcomp, ipEvalR_eq_aeval]
    rfl

/-- `upToPoly` preserves addition. -/
theorem upToPoly_add {n : ℕ} (p q : IPoly (n + 1)) :
    upToPoly (ipAdd p q) = upToPoly p + upToPoly q := by
  change listToPoly (listAdd ipAdd (p : List (IPoly n)) (q : List (IPoly n))) =
    listToPoly (p : List (IPoly n)) + listToPoly (q : List (IPoly n))
  induction (p : List (IPoly n)) generalizing q with
  | nil => simp [listAdd, listToPoly]
  | cons a as iha =>
    cases (q : List (IPoly n)) with
    | nil => simp [listAdd, listToPoly]
    | cons b bs =>
      simp only [listAdd, listToPoly, ipToMvPoly_add, map_add, iha bs]
      ring

/-- `upToPoly` preserves negation. -/
theorem upToPoly_neg {n : ℕ} (p : IPoly (n + 1)) :
    upToPoly (ipNeg p) = -upToPoly p := by
  change listToPoly (List.map ipNeg (p : List (IPoly n))) = -listToPoly (p : List (IPoly n))
  induction (p : List (IPoly n)) with
  | nil => simp [listToPoly]
  | cons a as ih =>
    simp only [List.map_cons, listToPoly, ipToMvPoly_neg, map_neg, ih]
    ring

/-- `upToPoly` preserves subtraction. -/
theorem upToPoly_sub {n : ℕ} (p q : IPoly (n + 1)) :
    upToPoly (ipSub p q) = upToPoly p - upToPoly q := by
  simp [ipSub, upToPoly_add, upToPoly_neg, sub_eq_add_neg]

private theorem listToPoly_listScale {n : ℕ} (c : IPoly n) (qs : List (IPoly n)) :
    listToPoly (listScale ipMul c qs) = Polynomial.C (ipToMvPoly c) * listToPoly qs := by
  induction qs with
  | nil => simp [listScale, listToPoly]
  | cons b bs ih =>
    simp only [listScale, listToPoly, ipToMvPoly_mul, map_mul, ih]
    ring

/-- Scale a univariate `IPoly (n + 1)` by a scalar `c : IPoly n`. -/
def upScale {n : ℕ} (c : IPoly n) (p : IPoly (n + 1)) : IPoly (n + 1) :=
  listScale ipMul c p.coeffs

/-- `upToPoly` of `upScale c p` is `C (ipToMvPoly c) * upToPoly p`. -/
theorem upToPoly_scale {n : ℕ} (c : IPoly n) (p : IPoly (n + 1)) :
    upToPoly (upScale c p) = Polynomial.C (ipToMvPoly c) * upToPoly p :=
  listToPoly_listScale c p.coeffs

/-- `upToPoly` preserves multiplication. -/
theorem upToPoly_mul {n : ℕ} (p q : IPoly (n + 1)) :
    upToPoly (ipMul p q) = upToPoly p * upToPoly q := by
  change listToPoly (listMul (ipZero n) ipAdd ipMul (p : List (IPoly n)) (q : List (IPoly n))) =
    listToPoly (p : List (IPoly n)) * listToPoly (q : List (IPoly n))
  induction (p : List (IPoly n)) with
  | nil => simp [listMul, listToPoly]
  | cons a as ih =>
    simp only [listMul]
    have hadd := upToPoly_add (listScale ipMul a (q : List (IPoly n)) : IPoly (n + 1))
      ((ipZero n :: listMul (ipZero n) ipAdd ipMul as (q : List (IPoly n))) : IPoly (n + 1))
    change listToPoly (listAdd ipAdd _ _) = _ at hadd
    rw [hadd]
    have hs : upToPoly (listScale ipMul a (q : List (IPoly n)) : IPoly (n + 1)) =
        Polynomial.C (ipToMvPoly a) * listToPoly (q : List (IPoly n)) :=
      listToPoly_listScale a (q : List (IPoly n))
    rw [hs]
    simp only [upToPoly, IPoly.coeffs, listToPoly, ipToMvPoly_zero, map_zero, zero_add, ih]
    ring

/-- `upToPoly` preserves natural-number powers. -/
theorem upToPoly_pow {n : ℕ} (p : IPoly (n + 1)) (k : ℕ) :
    upToPoly (ipPow p k) = upToPoly p ^ k := by
  induction k with
  | zero => simp [ipPow, ipOne, upToPoly, IPoly.coeffs, listToPoly]
  | succ k ih => rw [ipPow, upToPoly_mul, ih, pow_succ]

/-- Degree bound `natDegree (upToPoly p) ≤ upLen p`. -/
theorem natDegree_upToPoly_le {n : ℕ} (p : IPoly (n + 1)) :
    (upToPoly p).natDegree ≤ upLen p := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_upToPoly, upCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (Nat.le_of_lt hk), Option.getD_none, ipToMvPoly_zero]

/-- Formal derivative helper on a coefficient list. -/
def upDerivAux {n : ℕ} : ℕ → List (IPoly n) → List (IPoly n)
  | _, [] => []
  | k, c :: cs => ipMul (ipInt n k) c :: upDerivAux (k + 1) cs

/-- Formal derivative in variable `0` of `p : IPoly (n + 1)`. -/
def upDeriv {n : ℕ} (p : IPoly (n + 1)) : IPoly (n + 1) :=
  match p.coeffs with
  | [] => []
  | _ :: cs => upDerivAux 1 cs

private theorem coeff_upDerivAux {n : ℕ} (k m : ℕ) (cs : List (IPoly n)) :
    (listToPoly (upDerivAux k cs)).coeff m =
      ((k + m : ℕ) : MvPolynomial (Fin n) ℤ) * (listToPoly cs).coeff m := by
  induction cs generalizing k m with
  | nil => simp [upDerivAux, listToPoly]
  | cons c cs ih =>
    cases m with
    | zero =>
      simp [upDerivAux, listToPoly, ipToMvPoly_mul, ipToMvPoly_int]
    | succ m =>
      simp only [upDerivAux, listToPoly, coeff_add, coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]
      have h : k + 1 + m = k + (m + 1) := by omega
      rw [h]

/-- `upToPoly` commutes with formal derivative. -/
theorem upToPoly_deriv {n : ℕ} (p : IPoly (n + 1)) :
    upToPoly (upDeriv p) = (upToPoly p).derivative := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  change (listToPoly (match p.coeffs with | [] => [] | _ :: cs => upDerivAux 1 cs)).coeff m =
    (listToPoly p.coeffs).derivative.coeff m
  cases p.coeffs with
  | nil => simp [listToPoly]
  | cons c cs =>
    rw [coeff_upDerivAux, coeff_derivative]
    simp only [listToPoly, coeff_add, coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
    rw [add_comm 1 m, mul_comm]
    push_cast
    rfl

/-- Computable truncation `p.coeffs.take k` corresponding to `Polynomial.reductum`. -/
def upTake {n : ℕ} (p : IPoly (n + 1)) (k : ℕ) : IPoly (n + 1) :=
  p.coeffs.take k

/-- `upTake p k` agrees with `(upToPoly p).reductum k`. -/
theorem coeff_upTake {n : ℕ} (p : IPoly (n + 1)) (k j : ℕ) :
    (upToPoly (upTake p k)).coeff j = if j < k then (upToPoly p).coeff j else 0 := by
  rw [coeff_upToPoly, coeff_upToPoly, upCoeff, upCoeff]
  have ht : (upTake p k).coeffs = p.coeffs.take k := rfl
  rw [ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

/-- Computable monic normalization of `p` at formal degree `d ≥ 1`: replaces `X^d` with `1`
and scales `X^k` (`k < d`) by `a ^ (d - 1 - k)` where `a = upCoeff p d`. -/
def upMonicNorm {n : ℕ} (p : IPoly (n + 1)) (d : ℕ) : IPoly (n + 1) :=
  let a := upCoeff p d
  (List.range d).map (fun k ↦ ipMul (upCoeff p k) (ipPow a (d - 1 - k))) ++ [ipOne n]

/-- `upToPoly (upMonicNorm p d)` is monic of degree `d`. -/
theorem monic_upMonicNorm {n : ℕ} (p : IPoly (n + 1)) (d : ℕ) :
    (upToPoly (upMonicNorm p d)).Monic ∧ (upToPoly (upMonicNorm p d)).natDegree = d := by
  have hm : (upMonicNorm p d).coeffs =
      (List.range d).map (fun k ↦ ipMul (upCoeff p k) (ipPow (upCoeff p d) (d - 1 - k))) ++
        [ipOne n] := rfl
  have hlen : (upMonicNorm p d).coeffs.length = d + 1 := by simp [hm]
  have hcoeff_d : (upToPoly (upMonicNorm p d)).coeff d = 1 := by
    rw [coeff_upToPoly, upCoeff, hm, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp
  have hcoeff_gt : ∀ k, d < k → (upToPoly (upMonicNorm p d)).coeff k = 0 := by
    intro k hk
    rw [coeff_upToPoly, upCoeff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none, ipToMvPoly_zero]
  have hdeg : (upToPoly (upMonicNorm p d)).natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hcoeff_gt k hk
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]

/-- Specialization identity for `upMonicNorm` at `a * x` when `deg(p(y)) = d ≥ 1`. -/
theorem eval_map_upMonicNorm {n : ℕ} (p : IPoly (n + 1)) {d : ℕ} (hd : 1 ≤ d)
    (y : Fin n → ℝ) (x : ℝ)
    (hhi : ∀ k, d < k → ipEvalR (upCoeff p k) y = 0) :
    ((upToPoly (upMonicNorm p d)).map
        (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).eval
        (ipEvalR (upCoeff p d) y * x) =
      (ipEvalR (upCoeff p d) y) ^ (d - 1) *
        ((upToPoly p).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).eval x := by
  set a := ipEvalR (upCoeff p d) y
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  have hL : ((upToPoly (upMonicNorm p d)).map φ).eval (a * x) =
      ∑ k ∈ Finset.range (d + 1),
        (φ ((upToPoly (upMonicNorm p d)).coeff k)) * (a * x) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (by rw [(monic_upMonicNorm p d).2]; exact Nat.lt_succ_self d))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_map]
  rw [hL, Finset.sum_range_succ]
  have htop : φ ((upToPoly (upMonicNorm p d)).coeff d) * (a * x) ^ d =
      a ^ (d - 1) * (a * x ^ d) := by
    have hcd : (upToPoly (upMonicNorm p d)).coeff d = 1 := by
      have hm := monic_upMonicNorm p d
      have h1 := hm.1.leadingCoeff
      rw [Polynomial.leadingCoeff, hm.2] at h1
      exact h1
    rw [hcd, map_one, one_mul, mul_pow]
    have hd1 : d = (d - 1) + 1 := by omega
    calc a ^ d * x ^ d
        = (a ^ (d - 1) * a) * x ^ d := by
          conv_lhs =>
            lhs
            rw [hd1, pow_succ]
      _ = a ^ (d - 1) * (a * x ^ d) := by ring
  rw [htop]
  have hsum : ∑ k ∈ Finset.range d,
      φ ((upToPoly (upMonicNorm p d)).coeff k) * (a * x) ^ k =
      a ^ (d - 1) * ∑ k ∈ Finset.range d, ipEvalR (upCoeff p k) y * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < d := Finset.mem_range.mp hk
    have hm : (upMonicNorm p d).coeffs =
        (List.range d).map (fun j ↦ ipMul (upCoeff p j) (ipPow (upCoeff p d) (d - 1 - j))) ++
          [ipOne n] := rfl
    have hck : (upToPoly (upMonicNorm p d)).coeff k =
        ipToMvPoly (ipMul (upCoeff p k) (ipPow (upCoeff p d) (d - 1 - k))) := by
      rw [coeff_upToPoly, upCoeff, hm, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hk'])]
      simp [hk']
    rw [hck, ipToMvPoly_mul, ipToMvPoly_pow, map_mul, map_pow]
    change MvPolynomial.aeval y (ipToMvPoly (upCoeff p k)) *
        (MvPolynomial.aeval y (ipToMvPoly (upCoeff p d))) ^ (d - 1 - k) * (a * x) ^ k = _
    rw [← ipEvalR_eq_aeval, ← ipEvalR_eq_aeval, mul_pow]
    have hexp : d - 1 - k + k = d - 1 := by omega
    calc ipEvalR (upCoeff p k) y * a ^ (d - 1 - k) * (a ^ k * x ^ k)
        = (a ^ (d - 1 - k) * a ^ k) * (ipEvalR (upCoeff p k) y * x ^ k) := by ring
      _ = a ^ (d - 1) * (ipEvalR (upCoeff p k) y * x ^ k) := by rw [← pow_add, hexp]
  rw [hsum, ← mul_add]
  congr 1
  have hR : ((upToPoly p).map φ).eval x =
      ∑ k ∈ Finset.range (d + 1), ipEvalR (upCoeff p k) y * x ^ k := by
    set N := max (d + 1) (upLen p + 1)
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (lt_of_le_of_lt (natDegree_upToPoly_le p) (by omega : upLen p < N)))]
    have hcongr : ∑ k ∈ Finset.range N, ((upToPoly p).map φ).coeff k * x ^ k =
        ∑ k ∈ Finset.range N, ipEvalR (upCoeff p k) y * x ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_map, coeff_upToPoly]
      change MvPolynomial.aeval y (ipToMvPoly (upCoeff p k)) * x ^ k = _
      rw [← ipEvalR_eq_aeval]
    rw [hcongr]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hkn ↦ ?_
    have hdk : d < k := by
      rw [Finset.mem_range] at hkn
      omega
    rw [hhi k hdk, zero_mul]
  rw [hR, Finset.sum_range_succ]

/-- Even-power scaling of `r : IPoly (n + 1)` by `a : IPoly n`: multiplying `r_k` by
`a ^ (2 * upLen r - k)` so that evaluating at `a * x` multiplies `r(x)` by `(a ^ upLen r)^2`. -/
def upScaleEven {n : ℕ} (r : IPoly (n + 1)) (a : IPoly n) : IPoly (n + 1) :=
  (List.range (upLen r)).map (fun k ↦ ipMul (upCoeff r k) (ipPow a (2 * upLen r - k)))

/-- Specialization identity for `upScaleEven`: `(upScaleEven r a)(a * x) = (a ^ M)^2 * r(x)`. -/
theorem eval_map_upScaleEven {n : ℕ} (r : IPoly (n + 1)) (a : IPoly n)
    (y : Fin n → ℝ) (x : ℝ) :
    ((upToPoly (upScaleEven r a)).map
        (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).eval
        (ipEvalR a y * x) =
      (ipEvalR a y ^ upLen r) ^ 2 *
        ((upToPoly r).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).eval x := by
  set M := upLen r
  set av := ipEvalR a y
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  have hs : (upScaleEven r a).coeffs =
      (List.range M).map (fun k ↦ ipMul (upCoeff r k) (ipPow a (2 * M - k))) := rfl
  have hlen : upLen (upScaleEven r a) = M := by simp [upLen, hs]
  have hL : ((upToPoly (upScaleEven r a)).map φ).eval (av * x) =
      ∑ k ∈ Finset.range M,
        φ ((upToPoly (upScaleEven r a)).coeff k) * (av * x) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (lt_of_le_of_lt (natDegree_upToPoly_le _) (by omega : upLen (upScaleEven r a) < M + 1)))]
    rw [Finset.sum_range_succ]
    have hM0 : ((upToPoly (upScaleEven r a)).map φ).coeff M = 0 := by
      rw [Polynomial.coeff_map, coeff_upToPoly, upCoeff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa [upLen] using hlen.le), Option.getD_none,
        ipToMvPoly_zero, map_zero]
    rw [hM0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_map]
  have hR : ((upToPoly r).map φ).eval x =
      ∑ k ∈ Finset.range M, ipEvalR (upCoeff r k) y * x ^ k := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (lt_of_le_of_lt (natDegree_upToPoly_le r) (Nat.lt_succ_self M)))]
    rw [Finset.sum_range_succ]
    have hM0 : ((upToPoly r).map φ).coeff M = 0 := by
      have hMle : r.coeffs.length ≤ M := le_rfl
      rw [Polynomial.coeff_map, coeff_upToPoly, upCoeff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hMle, Option.getD_none, ipToMvPoly_zero, map_zero]
    rw [hM0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.coeff_map, coeff_upToPoly]
      change MvPolynomial.aeval y (ipToMvPoly (upCoeff r k)) * x ^ k = _
      rw [← ipEvalR_eq_aeval]
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < M := Finset.mem_range.mp hk
  have hck : (upToPoly (upScaleEven r a)).coeff k =
      ipToMvPoly (ipMul (upCoeff r k) (ipPow a (2 * M - k))) := by
    rw [coeff_upToPoly, upCoeff, hs, List.getD_eq_getElem?_getD]
    simp [hk']
  rw [hck, ipToMvPoly_mul, ipToMvPoly_pow, map_mul, map_pow]
  change MvPolynomial.aeval y (ipToMvPoly (upCoeff r k)) *
      (MvPolynomial.aeval y (ipToMvPoly a)) ^ (2 * M - k) * (av * x) ^ k = _
  rw [← ipEvalR_eq_aeval, ← ipEvalR_eq_aeval, mul_pow]
  have hexp : 2 * M - k + k = 2 * M := by omega
  calc ipEvalR (upCoeff r k) y * av ^ (2 * M - k) * (av ^ k * x ^ k)
      = (av ^ (2 * M - k) * av ^ k) * (ipEvalR (upCoeff r k) y * x ^ k) := by ring
    _ = av ^ (2 * M) * (ipEvalR (upCoeff r k) y * x ^ k) := by rw [← pow_add, hexp]
    _ = (av ^ M) ^ 2 * (ipEvalR (upCoeff r k) y * x ^ k) := by rw [← pow_mul, mul_comm M 2]

/-- Shift a univariate polynomial `p` by `X ^ k` (prepend `k` zeros). -/
def upShift {n : ℕ} (k : ℕ) (p : IPoly (n + 1)) : IPoly (n + 1) :=
  List.replicate k (ipZero n) ++ p.coeffs

/-- `upToPoly` of `upShift k p` is `X ^ k * upToPoly p`. -/
theorem upToPoly_shift {n : ℕ} (k : ℕ) (p : IPoly (n + 1)) :
    upToPoly (upShift k p) = Polynomial.X ^ k * upToPoly p := by
  change listToPoly (List.replicate k (ipZero n) ++ p.coeffs) =
    Polynomial.X ^ k * listToPoly p.coeffs
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly, ipToMvPoly_zero,
      map_zero, zero_add] at *
    rw [ih, pow_succ']
    ring

/-- Computable remainder helper of `q` modulo a monic polynomial `p` of formal degree `d`. -/
def upModByMonicAux {n : ℕ} (p : IPoly (n + 1)) (d : ℕ) : ℕ → IPoly (n + 1) → IPoly (n + 1)
  | 0, q => upTake q d
  | s + 1, q =>
    let k := d + s
    let c := upCoeff q k
    let q' := ipSub q (upShift s (upScale c p))
    upModByMonicAux p d s (upTake q' k)

/-- Computable remainder of `q` modulo a monic polynomial `p` of formal degree `d`. -/
def upModByMonic {n : ℕ} (q p : IPoly (n + 1)) (d : ℕ) : IPoly (n + 1) :=
  upModByMonicAux p d (upLen q - d) q

private theorem upToPoly_modByMonicAux {n : ℕ} (p : IPoly (n + 1)) {d : ℕ}
    (hp : (upToPoly p).Monic) (hpd : (upToPoly p).natDegree = d)
    (s : ℕ) (q : IPoly (n + 1)) (hq : ∀ j, d + s ≤ j → (upToPoly q).coeff j = 0) :
    upToPoly (upModByMonicAux p d s q) = upToPoly q %ₘ upToPoly p := by
  induction s generalizing q with
  | zero =>
    have hq_take : upToPoly (upTake q d) = upToPoly q := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [coeff_upTake]
      split_ifs with hj
      · rfl
      · exact (hq j (by omega)).symm
    rw [upModByMonicAux, hq_take]
    symm
    refine (Polynomial.modByMonic_eq_self_iff hp).mpr ?_
    by_cases hq0 : upToPoly q = 0
    · rw [hq0, Polynomial.degree_zero]
      exact (WithBot.bot_lt_coe _).trans_eq (Polynomial.degree_eq_natDegree hp.ne_zero).symm
    · rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hp.ne_zero, hpd]
      have hlt : (upToPoly q).natDegree < d := lt_of_le_of_ne
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ hq j (by omega))
        fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hq0
          (by rw [Polynomial.leadingCoeff, heq]; exact hq d (by omega))
      exact WithBot.coe_lt_coe.mpr hlt
  | succ s ih =>
    simp only [upModByMonicAux]
    set k := d + s
    set c := upCoeff q k
    set q' := ipSub q (upShift s (upScale c p))
    have hq'_eq : upToPoly q' =
        upToPoly q - Polynomial.X ^ s * Polynomial.C (ipToMvPoly c) * upToPoly p := by
      simp only [q', upToPoly_sub, upToPoly_shift, upToPoly_scale, mul_assoc]
    have hq'_hi : ∀ j, k ≤ j → (upToPoly q').coeff j = 0 := by
      intro j hj
      rw [hq'_eq, Polynomial.coeff_sub, mul_assoc, coeff_X_pow_mul']
      split_ifs with hsj
      · rw [Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hj with rfl | hkj
        · have hks : k - s = d := by omega
          rw [hks, ← hpd, ← Polynomial.leadingCoeff, hp.leadingCoeff, mul_one,
            coeff_upToPoly, sub_self]
        · have hqd : (upToPoly q).coeff j = 0 := hq j (by omega)
          have hpd' : (upToPoly p).coeff (j - s) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hqd, hpd']
      · omega
    have htake : upToPoly (upTake q' k) = upToPoly q' := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [coeff_upTake]
      split_ifs with hjk
      · rfl
      · exact (hq'_hi j (by omega)).symm
    have hrec := ih (upTake q' k) (fun j hj ↦ by rw [htake]; exact hq'_hi j hj)
    rw [hrec, htake, hq'_eq, sub_eq_add_neg, ← neg_mul, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hp).mpr (dvd_mul_left _ _), add_zero]

/-- `upModByMonic` computes the exact monic polynomial remainder `%ₘ`. -/
theorem upToPoly_modByMonic {n : ℕ} (q p : IPoly (n + 1)) {d : ℕ}
    (hp : (upToPoly p).Monic) (hpd : (upToPoly p).natDegree = d) :
    upToPoly (upModByMonic q p d) = upToPoly q %ₘ upToPoly p := by
  refine upToPoly_modByMonicAux p hp hpd (upLen q - d) q fun j hj ↦ ?_
  rw [coeff_upToPoly, upCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by unfold upLen at hj; omega), Option.getD_none, ipToMvPoly_zero]

/-! ### Computable determinant and signed principal subresultant coefficients -/

/-- Computable determinant of a `k × k` matrix over `IPoly n` by cofactor expansion along row 0. -/
def cDet {n : ℕ} : {k : ℕ} → Matrix (Fin k) (Fin k) (IPoly n) → IPoly n
  | 0, _ => ipOne n
  | k + 1, M =>
    (List.finRange (k + 1)).foldl (fun acc j ↦
      let minor : Matrix (Fin k) (Fin k) (IPoly n) :=
        fun r c ↦ M r.succ (j.succAbove c)
      let term := ipMul (M 0 j) (cDet minor)
      if j.val % 2 = 0 then ipAdd acc term else ipSub acc term) (ipZero n)

/-- `cDet` agrees with `Matrix.det` after mapping entries through `ipToMvPoly`. -/
theorem ipToMvPoly_cDet {n : ℕ} :
    ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) (IPoly n)),
      ipToMvPoly (cDet M) = (M.map ipToMvPoly).det
  | 0, M => by simp [cDet]
  | k + 1, M => by
    rw [Matrix.det_succ_row_zero]
    have hfold : ∀ (l : List (Fin (k + 1))) (init : IPoly n),
        ipToMvPoly (l.foldl (fun acc j ↦
          let minor : Matrix (Fin k) (Fin k) (IPoly n) :=
            fun r c ↦ M r.succ (j.succAbove c)
          let term := ipMul (M 0 j) (cDet minor)
          if j.val % 2 = 0 then ipAdd acc term else ipSub acc term) init) =
        ipToMvPoly init + (l.map fun (j : Fin (k + 1)) ↦
          (-1 : MvPolynomial (Fin n) ℤ) ^ j.val *
            ipToMvPoly (M 0 j) *
            (Matrix.submatrix (M.map ipToMvPoly) Fin.succ j.succAbove).det).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons j js ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        let minor : Matrix (Fin k) (Fin k) (IPoly n) := fun r c ↦ M r.succ (j.succAbove c)
        have hminor : ipToMvPoly (cDet minor) =
            (Matrix.submatrix (M.map ipToMvPoly) Fin.succ j.succAbove).det := by
          rw [ipToMvPoly_cDet minor]
          rfl
        split_ifs with hpar
        · have hev : Even j.val := Nat.even_iff.mpr hpar
          rw [ipToMvPoly_add, ipToMvPoly_mul, hminor, hev.neg_one_pow]
          ring
        · have hodd : Odd j.val := Nat.odd_iff.mpr (by omega)
          rw [ipToMvPoly_sub, ipToMvPoly_mul, hminor, hodd.neg_one_pow]
          ring
    change ipToMvPoly ((List.finRange (k + 1)).foldl _ (ipZero n)) = _
    rw [hfold, ipToMvPoly_zero, zero_add]
    have hsum : ((List.finRange (k + 1)).map fun (j : Fin (k + 1)) ↦
        (-1 : MvPolynomial (Fin n) ℤ) ^ j.val *
          ipToMvPoly (M 0 j) *
          (Matrix.submatrix (M.map ipToMvPoly) Fin.succ j.succAbove).det).sum =
        ∑ j : Fin (k + 1),
          (-1 : MvPolynomial (Fin n) ℤ) ^ j.val *
            (M.map ipToMvPoly) 0 j *
            (Matrix.submatrix (M.map ipToMvPoly) Fin.succ j.succAbove).det := by
      rw [← Fin.sum_univ_def]
      rfl
    exact hsum

/-- Computable subresultant matrix over `IPoly n`, matching `Polynomial.subresultantMatrix`. -/
def upSubresultantMatrix {n : ℕ} (p q : IPoly (n + 1)) (m r j : ℕ) :
    Matrix (Fin ((m - j) + (r - j))) (Fin ((m - j) + (r - j))) (IPoly n) :=
  Matrix.of fun i k ↦
    Fin.addCases
      (fun l : Fin (m - j) ↦
        if l.val ≤ i.val + j ∧ i.val + j ≤ l.val + r then upCoeff q (i.val + j - l.val)
        else ipZero n)
      (fun l : Fin (r - j) ↦
        if l.val ≤ i.val + j ∧ i.val + j ≤ l.val + m then upCoeff p (i.val + j - l.val)
        else ipZero n)
      k

/-- Computable signed principal subresultant coefficient over `IPoly n`. -/
def upSignedPsc {n : ℕ} (p q : IPoly (n + 1)) (m r j : ℕ) : IPoly n :=
  if j ≤ min m r then
    let detVal := cDet (upSubresultantMatrix p q m r j)
    if (m - j).choose 2 % 2 = 0 then detVal else ipNeg detVal
  else if j = m then upCoeff p m
  else if j = r then upCoeff q r
  else ipZero n

/-- `upSubresultantMatrix` maps under `ipToMvPoly` to `Polynomial.subresultantMatrix`. -/
theorem map_upSubresultantMatrix {n : ℕ} (p q : IPoly (n + 1)) (m r j : ℕ) :
    (upSubresultantMatrix p q m r j).map ipToMvPoly =
      Polynomial.subresultantMatrix (upToPoly p) (upToPoly q) m r j := by
  ext i k
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
  · simp only [Matrix.map_apply, upSubresultantMatrix, Matrix.of_apply, Fin.addCases_left,
      Polynomial.subresultantMatrix_castAdd]
    split_ifs <;> simp [coeff_upToPoly]
  · simp only [Matrix.map_apply, upSubresultantMatrix, Matrix.of_apply, Fin.addCases_right,
      Polynomial.subresultantMatrix_natAdd]
    split_ifs <;> simp [coeff_upToPoly]

/-- `upSignedPsc` maps under `ipToMvPoly` to `Polynomial.signedPsc`. -/
theorem ipToMvPoly_upSignedPsc {n : ℕ} (p q : IPoly (n + 1)) (m r j : ℕ) :
    ipToMvPoly (upSignedPsc p q m r j) =
      Polynomial.signedPsc (upToPoly p) (upToPoly q) m r j := by
  unfold upSignedPsc
  by_cases hj : j ≤ min m r
  · simp only [hj, ↓reduceIte]
    rw [Polynomial.signedPsc_of_le _ _ hj, Polynomial.psc_def,
      ← map_upSubresultantMatrix, ← ipToMvPoly_cDet]
    split_ifs with hpar
    · have hev : Even ((m - j).choose 2) := Nat.even_iff.mpr hpar
      rw [hev.neg_one_pow, one_mul]
    · have hodd : Odd ((m - j).choose 2) := Nat.odd_iff.mpr (by omega)
      rw [ipToMvPoly_neg, hodd.neg_one_pow, neg_one_mul]
  · simp only [hj, ↓reduceIte]
    rw [Polynomial.signedPsc_of_lt _ _ (lt_of_not_ge hj)]
    split_ifs <;> simp [coeff_upToPoly]

end Papers.arxiv_2410_13053
