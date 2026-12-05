module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Marin, Paaras Padhiar, "Nested
   Sequents for Quasi-transitive Modal Logics", arXiv:2406.09300 (v1),
   https://arxiv.org/abs/2406.09300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.Data.Multiset.AddSub

import Mathlib.Data.Multiset.Sum

/-!
# Negation-Normal-Form Modal Syntax and Finite-Multiset Nested Sequents

This module defines the negation-normal-form modal syntax and nested sequent carrier from
Section 2 of Sonia Marin and Paaras Padhiar, *"Nested Sequents for
Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`):

- Negation-normal-form modal formulas `Formula Atm` with De Morgan negation `Formula.neg`,
  defined constants `Formula.bot` and `Formula.top` (fixing `default : Atm`), material
  implication `Formula.imp`, iterated modalities `Formula.boxIter` and `Formula.diaIter`, the
  paper's modal degree `Formula.degree`, and strict structural connective size `Formula.size`.
- Classical propositional Boolean evaluation `Formula.propEval`, propositional tautologies
  `Formula.IsPropTautology`, and canonical embeddings `Formula.toModalFormula`,
  `Formula.toMultiModal`, and `Formula.fromMultiModal`.
- Finite-multiset nested sequents `NestedSequent Atm` (constructed as a quotient of ordered
  rose trees by recursive multiset permutation), with `AddCommMonoid`, top-level multiset
  accessors `NestedSequent.formulas` and `NestedSequent.boxes`, extensionality, and structural
  induction.

## Main declarations

- `Formula`, `Formula.neg`, `Formula.bot`, `Formula.top`, `Formula.imp`, `Formula.boxIter`,
  `Formula.diaIter`, `Formula.degree`, `Formula.size`, `Formula.propEval`,
  `Formula.IsPropTautology`, `Formula.toModalFormula`, `Formula.toMultiModal`,
  `Formula.fromMultiModal`.
- `NestedSequent`, `NestedSequent.empty`, `NestedSequent.singleton`, `NestedSequent.box`,
  `NestedSequent.formulas`, `NestedSequent.boxes`, `NestedSequent.weight`,
  `NestedSequent.induction`.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, lines 114–158):
  - Definition 1 (lines 115–121): `Formula`, `Formula.neg`, `Formula.bot`, `Formula.top`,
    `Formula.imp`.
  - Definition 2 (lines 123–130): `Formula.degree`.
  - Definition 3 (lines 147–157): `NestedSequent`.

## Formalization Notes

- Definition 2 (`main.tex:127`) defines `deg(B ∧ C) = deg(B ∨ C) = deg B + deg C` without `+ 1`,
  under which compound conjunctions/disjunctions of atomic formulas have `degree = 0` and
  subformula degrees need not strictly decrease; `Formula.degree` reproduces Definition 2 verbatim,
  while `Formula.size` records the strict structural complexity used in termination proofs.
-/

namespace Papers.arxiv_2406_09300

universe u

@[expose] public section

/-! ### Negation-Normal-Form Modal Formulas -/

/-- Modal formulas in negation normal form over propositional variable type `Atm`. -/
inductive Formula (Atm : Type u) : Type u
  /-- Propositional variable `p`. -/
  | var (p : Atm) : Formula Atm
  /-- Negated propositional variable `\bar{p}`. -/
  | negVar (p : Atm) : Formula Atm
  /-- Conjunction `A ∧ B`. -/
  | and (A B : Formula Atm) : Formula Atm
  /-- Disjunction `A ∨ B`. -/
  | or (A B : Formula Atm) : Formula Atm
  /-- Necessity `□ A`. -/
  | box (A : Formula Atm) : Formula Atm
  /-- Possibility `◇ A`. -/
  | dia (A : Formula Atm) : Formula Atm
  deriving DecidableEq

namespace Formula

section Core

variable {Atm : Type u}

/-- Default formula `var default` when `[Inhabited Atm]`. -/
instance instInhabited [Inhabited Atm] : Inhabited (Formula Atm) := ⟨.var default⟩

/-- De Morgan negation `\bar{A}` defined inductively on NNF formulas. -/
def neg : Formula Atm → Formula Atm
  | .var p => .negVar p
  | .negVar p => .var p
  | .and A B => .or A.neg B.neg
  | .or A B => .and A.neg B.neg
  | .box A => .dia A.neg
  | .dia A => .box A.neg

/-- Definitional expansion of `Formula.neg`. -/
lemma neg_def (A : Formula Atm) :
    A.neg = match A with
      | .var p => .negVar p | .negVar p => .var p
      | .and B C => .or B.neg C.neg | .or B C => .and B.neg C.neg
      | .box B => .dia B.neg | .dia B => .box B.neg := by
  cases A <;> rfl

@[simp, grind =] theorem neg_var (p : Atm) : (var p).neg = negVar p := rfl
@[simp, grind =] theorem neg_negVar (p : Atm) : (negVar p).neg = var p := rfl
@[simp, grind =] theorem neg_and (A B : Formula Atm) : (and A B).neg = or A.neg B.neg := rfl
@[simp, grind =] theorem neg_or (A B : Formula Atm) : (or A B).neg = and A.neg B.neg := rfl
@[simp, grind =] theorem neg_box (A : Formula Atm) : (box A).neg = dia A.neg := rfl
@[simp, grind =] theorem neg_dia (A : Formula Atm) : (dia A).neg = box A.neg := rfl

/-- De Morgan negation is an involution: `\bar{\bar{A}} = A`. -/
@[simp, grind =]
theorem neg_neg (A : Formula Atm) : A.neg.neg = A := by
  induction A <;> simp [*]

/-- De Morgan negation is injective. -/
@[simp, grind =]
theorem neg_inj {A B : Formula Atm} : A.neg = B.neg ↔ A = B :=
  ⟨fun h ↦ by simpa using congrArg neg h, fun h ↦ congrArg neg h⟩

/-- Fixed falsum `⊥ := p₀ ∧ \bar{p₀}` using `p₀ := default : Atm`. -/
def bot [Inhabited Atm] : Formula Atm := (var default).and (negVar default)

/-- Definitional expansion of `Formula.bot`. -/
lemma bot_def [Inhabited Atm] : (bot : Formula Atm) = (var default).and (negVar default) := rfl

/-- Fixed verum `⊤ := p₀ ∨ \bar{p₀}` using `p₀ := default : Atm`. -/
def top [Inhabited Atm] : Formula Atm := (var default).or (negVar default)

/-- Definitional expansion of `Formula.top`. -/
lemma top_def [Inhabited Atm] : (top : Formula Atm) = (var default).or (negVar default) := rfl

/-- Material implication `A ⊃ B := \bar{A} ∨ B`. -/
def imp (A B : Formula Atm) : Formula Atm := .or A.neg B

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (A B : Formula Atm) : A.imp B = .or A.neg B := rfl

/-- Iterated necessity `□^n A`. -/
def boxIter : ℕ → Formula Atm → Formula Atm
  | 0, A => A
  | n + 1, A => .box (boxIter n A)

/-- Definitional expansion of `Formula.boxIter`. -/
lemma boxIter_def (n : ℕ) (A : Formula Atm) :
    boxIter n A = match n with | 0 => A | m + 1 => .box (boxIter m A) := by
  cases n <;> rfl

@[simp, grind =] theorem boxIter_zero (A : Formula Atm) : boxIter 0 A = A := rfl
@[simp, grind =] theorem boxIter_succ (n : ℕ) (A : Formula Atm) :
    boxIter (n + 1) A = .box (boxIter n A) := rfl

/-- Iterated possibility `◇^n A`. -/
def diaIter : ℕ → Formula Atm → Formula Atm
  | 0, A => A
  | n + 1, A => .dia (diaIter n A)

/-- Definitional expansion of `Formula.diaIter`. -/
lemma diaIter_def (n : ℕ) (A : Formula Atm) :
    diaIter n A = match n with | 0 => A | m + 1 => .dia (diaIter m A) := by
  cases n <;> rfl

@[simp, grind =] theorem diaIter_zero (A : Formula Atm) : diaIter 0 A = A := rfl
@[simp, grind =] theorem diaIter_succ (n : ℕ) (A : Formula Atm) :
    diaIter (n + 1) A = .dia (diaIter n A) := rfl

/-- De Morgan negation of `◇^n A` equals `□^n \bar{A}`. -/
@[simp, grind =]
theorem neg_diaIter (n : ℕ) (A : Formula Atm) : (diaIter n A).neg = boxIter n A.neg := by
  induction n <;> simp [*]

/-- De Morgan negation of `□^n A` equals `◇^n \bar{A}`. -/
@[simp, grind =]
theorem neg_boxIter (n : ℕ) (A : Formula Atm) : (boxIter n A).neg = diaIter n A.neg := by
  induction n <;> simp [*]

/-- Modal degree `deg(A)` as defined in Definition 2 of the paper. -/
def degree : Formula Atm → ℕ
  | .var _ => 0
  | .negVar _ => 0
  | .and A B => A.degree + B.degree
  | .or A B => A.degree + B.degree
  | .box A => 1 + A.degree
  | .dia A => 1 + A.degree

/-- Definitional expansion of `Formula.degree`. -/
lemma degree_def (A : Formula Atm) :
    A.degree = match A with
      | .var _ | .negVar _ => 0
      | .and B C | .or B C => B.degree + C.degree
      | .box B | .dia B => 1 + B.degree := by
  cases A <;> rfl

@[simp, grind =] theorem degree_var (p : Atm) : (var p).degree = 0 := rfl
@[simp, grind =] theorem degree_negVar (p : Atm) : (negVar p).degree = 0 := rfl
@[simp, grind =] theorem degree_and (A B : Formula Atm) :
    (and A B).degree = A.degree + B.degree := rfl
@[simp, grind =] theorem degree_or (A B : Formula Atm) :
    (or A B).degree = A.degree + B.degree := rfl
@[simp, grind =] theorem degree_box (A : Formula Atm) : (box A).degree = 1 + A.degree := rfl
@[simp, grind =] theorem degree_dia (A : Formula Atm) : (dia A).degree = 1 + A.degree := rfl

/-- De Morgan negation preserves `Formula.degree`. -/
@[simp, grind =]
theorem degree_neg (A : Formula Atm) : A.neg.degree = A.degree := by
  induction A <;> simp [*]

/-- Strict structural connective size of `A : Formula Atm`. -/
def size : Formula Atm → ℕ
  | .var _ => 1
  | .negVar _ => 1
  | .and A B => 1 + A.size + B.size
  | .or A B => 1 + A.size + B.size
  | .box A => 1 + A.size
  | .dia A => 1 + A.size

/-- Definitional expansion of `Formula.size`. -/
lemma size_def (A : Formula Atm) :
    A.size = match A with
      | .var _ | .negVar _ => 1
      | .and B C | .or B C => 1 + B.size + C.size
      | .box B | .dia B => 1 + B.size := by
  cases A <;> rfl

@[simp, grind =] theorem size_var (p : Atm) : (var p).size = 1 := rfl
@[simp, grind =] theorem size_negVar (p : Atm) : (negVar p).size = 1 := rfl
@[simp, grind =] theorem size_and (A B : Formula Atm) :
    (and A B).size = 1 + A.size + B.size := rfl
@[simp, grind =] theorem size_or (A B : Formula Atm) :
    (or A B).size = 1 + A.size + B.size := rfl
@[simp, grind =] theorem size_box (A : Formula Atm) : (box A).size = 1 + A.size := rfl
@[simp, grind =] theorem size_dia (A : Formula Atm) : (dia A).size = 1 + A.size := rfl

/-- Every formula has strictly positive structural size. -/
theorem size_pos (A : Formula Atm) : 0 < A.size := by
  cases A <;> simp <;> omega

/-- De Morgan negation preserves structural size `Formula.size`. -/
@[simp, grind =]
theorem size_neg (A : Formula Atm) : A.neg.size = A.size := by
  induction A <;> simp [*]

/-- Simultaneous variable-substitution map on `Formula Atm`. -/
def subst {Atm' : Type*} (σ : Atm → Formula Atm') : Formula Atm → Formula Atm'
  | .var p => σ p
  | .negVar p => (σ p).neg
  | .and A B => .and (A.subst σ) (B.subst σ)
  | .or A B => .or (A.subst σ) (B.subst σ)
  | .box A => .box (A.subst σ)
  | .dia A => .dia (A.subst σ)

/-- Definitional expansion of `Formula.subst`. -/
lemma subst_def {Atm' : Type*} (σ : Atm → Formula Atm') (A : Formula Atm) :
    A.subst σ = match A with
      | .var p => σ p | .negVar p => (σ p).neg
      | .and B C => .and (B.subst σ) (C.subst σ)
      | .or B C => .or (B.subst σ) (C.subst σ)
      | .box B => .box (B.subst σ) | .dia B => .dia (B.subst σ) := by
  cases A <;> rfl

@[simp, grind =] theorem subst_var {Atm' : Type*} (σ : Atm → Formula Atm') (p : Atm) :
    (var p).subst σ = σ p := rfl
@[simp, grind =] theorem subst_negVar {Atm' : Type*} (σ : Atm → Formula Atm') (p : Atm) :
    (negVar p).subst σ = (σ p).neg := rfl
@[simp, grind =] theorem subst_and {Atm' : Type*} (σ : Atm → Formula Atm') (A B : Formula Atm) :
    (and A B).subst σ = .and (A.subst σ) (B.subst σ) := rfl
@[simp, grind =] theorem subst_or {Atm' : Type*} (σ : Atm → Formula Atm') (A B : Formula Atm) :
    (or A B).subst σ = .or (A.subst σ) (B.subst σ) := rfl
@[simp, grind =] theorem subst_box {Atm' : Type*} (σ : Atm → Formula Atm') (A : Formula Atm) :
    (box A).subst σ = .box (A.subst σ) := rfl
@[simp, grind =] theorem subst_dia {Atm' : Type*} (σ : Atm → Formula Atm') (A : Formula Atm) :
    (dia A).subst σ = .dia (A.subst σ) := rfl

/-- Substitution commutes with De Morgan negation. -/
@[simp, grind =]
theorem subst_neg {Atm' : Type*} (σ : Atm → Formula Atm') (A : Formula Atm) :
    A.neg.subst σ = (A.subst σ).neg := by
  induction A <;> simp [*]

/-- Substitution commutes with implication `imp`. -/
@[simp, grind =]
theorem subst_imp {Atm' : Type*} (σ : Atm → Formula Atm') (A B : Formula Atm) :
    (A.imp B).subst σ = (A.subst σ).imp (B.subst σ) := by
  simp [imp_def]

/-- Classical propositional Boolean evaluation of an NNF formula under variable assignment
`v : Atm → Bool` and boxed-formula assignment `bBox : Formula Atm → Bool` (interpreting `◇ A`
as `!bBox A.neg` so De Morgan duality holds identically). -/
def propEval (v : Atm → Bool) (bBox : Formula Atm → Bool) : Formula Atm → Bool
  | .var p => v p
  | .negVar p => !(v p)
  | .and A B => A.propEval v bBox && B.propEval v bBox
  | .or A B => A.propEval v bBox || B.propEval v bBox
  | .box A => bBox A
  | .dia A => !(bBox A.neg)

/-- Definitional expansion of `Formula.propEval`. -/
lemma propEval_def (v : Atm → Bool) (bBox : Formula Atm → Bool) (A : Formula Atm) :
    A.propEval v bBox = match A with
      | .var p => v p | .negVar p => !(v p)
      | .and B C => B.propEval v bBox && C.propEval v bBox
      | .or B C => B.propEval v bBox || C.propEval v bBox
      | .box B => bBox B | .dia B => !(bBox B.neg) := by
  cases A <;> rfl

@[simp, grind =] theorem propEval_var (v : Atm → Bool) (bBox : Formula Atm → Bool) (p : Atm) :
    (var p).propEval v bBox = v p := rfl
@[simp, grind =] theorem propEval_negVar (v : Atm → Bool) (bBox : Formula Atm → Bool) (p : Atm) :
    (negVar p).propEval v bBox = !(v p) := rfl
@[simp, grind =] theorem propEval_and (v : Atm → Bool) (bBox : Formula Atm → Bool)
    (A B : Formula Atm) :
    (and A B).propEval v bBox = (A.propEval v bBox && B.propEval v bBox) := rfl
@[simp, grind =] theorem propEval_or (v : Atm → Bool) (bBox : Formula Atm → Bool)
    (A B : Formula Atm) :
    (or A B).propEval v bBox = (A.propEval v bBox || B.propEval v bBox) := rfl
@[simp, grind =] theorem propEval_box (v : Atm → Bool) (bBox : Formula Atm → Bool)
    (A : Formula Atm) : (box A).propEval v bBox = bBox A := rfl
@[simp, grind =] theorem propEval_dia (v : Atm → Bool) (bBox : Formula Atm → Bool)
    (A : Formula Atm) : (dia A).propEval v bBox = !(bBox A.neg) := rfl

/-- De Morgan negation flips classical propositional truth value. -/
@[simp, grind =]
theorem propEval_neg (v : Atm → Bool) (bBox : Formula Atm → Bool) (A : Formula Atm) :
    A.neg.propEval v bBox = !(A.propEval v bBox) := by
  induction A <;> simp [Bool.not_and, Bool.not_or, *]

/-- Evaluation of `bot` under `propEval` is always `false`. -/
@[simp, grind =]
theorem propEval_bot [Inhabited Atm] (v : Atm → Bool) (bBox : Formula Atm → Bool) :
    (bot : Formula Atm).propEval v bBox = false := by
  simp [bot_def]

/-- Evaluation of `top` under `propEval` is always `true`. -/
@[simp, grind =]
theorem propEval_top [Inhabited Atm] (v : Atm → Bool) (bBox : Formula Atm → Bool) :
    (top : Formula Atm).propEval v bBox = true := by
  simp [top_def]

/-- Evaluation of implication `A ⊃ B` under `propEval`. -/
@[simp, grind =]
theorem propEval_imp (v : Atm → Bool) (bBox : Formula Atm → Bool) (A B : Formula Atm) :
    (A.imp B).propEval v bBox = (!(A.propEval v bBox) || B.propEval v bBox) := by
  simp [imp_def]

/-- A formula is a classical propositional tautology if it evaluates to `true` under every Boolean
assignment `(v, bBox)` treating modal subformulas atomically up to `◇ A ↔ ¬□\bar{A}`. -/
def IsPropTautology (A : Formula Atm) : Prop :=
  ∀ (v : Atm → Bool) (bBox : Formula Atm → Bool), A.propEval v bBox = true

/-- Definitional expansion of `Formula.IsPropTautology`. -/
lemma isPropTautology_def (A : Formula Atm) :
    A.IsPropTautology = ∀ (v : Atm → Bool) (bBox : Formula Atm → Bool), A.propEval v bBox = true :=
  rfl

/-- Characterization of `Formula.IsPropTautology`. -/
@[simp, grind =]
theorem isPropTautology_iff {A : Formula Atm} :
    A.IsPropTautology ↔
      ∀ (v : Atm → Bool) (bBox : Formula Atm → Bool), A.propEval v bBox = true :=
  Iff.rfl

/-- Classical propositional tautologies are preserved under simultaneous substitution. -/
theorem IsPropTautology.subst {Atm' : Type*} {A : Formula Atm} (h : A.IsPropTautology)
    (σ : Atm → Formula Atm') : (A.subst σ).IsPropTautology := by
  intro v bBox
  have heval : ∀ B : Formula Atm,
      (B.subst σ).propEval v bBox =
        B.propEval (fun p ↦ (σ p).propEval v bBox) (fun C ↦ bBox (C.subst σ)) := by
    intro B
    induction B <;> simp [*]
  rw [heval A]
  exact h _ _

/-- Canonical embedding into `ModalFormula Atm` (`PaperLib.Logic.Modal.Defs`). -/
def toModalFormula : Formula Atm → ModalFormula Atm
  | .var p => .var p
  | .negVar p => .neg (.var p)
  | .and A B => .and A.toModalFormula B.toModalFormula
  | .or A B => .or A.toModalFormula B.toModalFormula
  | .box A => .box A.toModalFormula
  | .dia A => .dia A.toModalFormula

/-- Definitional expansion of `Formula.toModalFormula`. -/
lemma toModalFormula_def (A : Formula Atm) :
    A.toModalFormula = match A with
      | .var p => .var p | .negVar p => .neg (.var p)
      | .and B C => .and B.toModalFormula C.toModalFormula
      | .or B C => .or B.toModalFormula C.toModalFormula
      | .box B => .box B.toModalFormula | .dia B => .dia B.toModalFormula := by
  cases A <;> rfl

@[simp, grind =] theorem toModalFormula_var (p : Atm) :
    (var p).toModalFormula = .var p := rfl
@[simp, grind =] theorem toModalFormula_negVar (p : Atm) :
    (negVar p).toModalFormula = .neg (.var p) := rfl
@[simp, grind =] theorem toModalFormula_and (A B : Formula Atm) :
    (and A B).toModalFormula = .and A.toModalFormula B.toModalFormula := rfl
@[simp, grind =] theorem toModalFormula_or (A B : Formula Atm) :
    (or A B).toModalFormula = .or A.toModalFormula B.toModalFormula := rfl
@[simp, grind =] theorem toModalFormula_box (A : Formula Atm) :
    (box A).toModalFormula = .box A.toModalFormula := rfl
@[simp, grind =] theorem toModalFormula_dia (A : Formula Atm) :
    (dia A).toModalFormula = .dia A.toModalFormula := rfl

/-- De Morgan negation translates to classical semantic negation on any Kripke model. -/
theorem satisfies_toModalFormula_neg {W : Type*} (R : SetRel W W) (V : Atm → Set W) (w : W)
    (A : Formula Atm) :
    A.neg.toModalFormula.Satisfies R V w ↔ ¬ A.toModalFormula.Satisfies R V w := by
  induction A generalizing w with
  | var _ | negVar _ => simp
  | and A B ihA ihB =>
    simp only [neg_and, toModalFormula_or, ModalFormula.satisfies_or, toModalFormula_and,
      ModalFormula.satisfies_and, ihA w, ihB w, not_and_or]
  | or A B ihA ihB =>
    simp only [neg_or, toModalFormula_and, ModalFormula.satisfies_and, toModalFormula_or,
      ModalFormula.satisfies_or, ihA w, ihB w, not_or]
  | box A ihA =>
    simp only [neg_box, toModalFormula_dia, ModalFormula.satisfies_dia, toModalFormula_box,
      ModalFormula.satisfies_box]
    constructor
    · rintro ⟨v, hv, hn⟩ h
      exact (ihA v).mp hn (h v hv)
    · intro h
      by_contra hno
      apply h
      intro v hv
      by_contra hna
      exact hno ⟨v, hv, (ihA v).mpr hna⟩
  | dia A ihA =>
    simp only [neg_dia, toModalFormula_box, ModalFormula.satisfies_box, toModalFormula_dia,
      ModalFormula.satisfies_dia]
    constructor
    · rintro h ⟨v, hv, ha⟩
      exact (ihA v).mp (h v hv) ha
    · intro h v hv
      exact (ihA v).mpr fun ha ↦ h ⟨v, hv, ha⟩

/-- Canonical embedding into `MultiModal.Formula Unit Atm`
(`PaperLib.Logic.NeighborhoodModal.Syntax`). -/
def toMultiModal : Formula Atm → MultiModal.Formula Unit Atm
  | .var p => .var p
  | .negVar p => .neg (.var p)
  | .and A B => .and A.toMultiModal B.toMultiModal
  | .or A B => .or A.toMultiModal B.toMultiModal
  | .box A => .box () A.toMultiModal
  | .dia A => .dia () A.toMultiModal

/-- Definitional expansion of `Formula.toMultiModal`. -/
lemma toMultiModal_def (A : Formula Atm) :
    A.toMultiModal = match A with
      | .var p => .var p | .negVar p => .neg (.var p)
      | .and B C => .and B.toMultiModal C.toMultiModal
      | .or B C => .or B.toMultiModal C.toMultiModal
      | .box B => .box () B.toMultiModal | .dia B => .dia () B.toMultiModal := by
  cases A <;> rfl

@[simp, grind =] theorem toMultiModal_var (p : Atm) : (var p).toMultiModal = .var p := rfl
@[simp, grind =] theorem toMultiModal_negVar (p : Atm) :
    (negVar p).toMultiModal = .neg (.var p) := rfl
@[simp, grind =] theorem toMultiModal_and (A B : Formula Atm) :
    (and A B).toMultiModal = .and A.toMultiModal B.toMultiModal := rfl
@[simp, grind =] theorem toMultiModal_or (A B : Formula Atm) :
    (or A B).toMultiModal = .or A.toMultiModal B.toMultiModal := rfl
@[simp, grind =] theorem toMultiModal_box (A : Formula Atm) :
    (box A).toMultiModal = .box () A.toMultiModal := rfl
@[simp, grind =] theorem toMultiModal_dia (A : Formula Atm) :
    (dia A).toMultiModal = .dia () A.toMultiModal := rfl

/-- Canonical negation-normal-form translation from `MultiModal.Formula Unit Atm`. -/
def fromMultiModal [Inhabited Atm] : MultiModal.Formula Unit Atm → Formula Atm
  | .bot => bot
  | .var p => .var p
  | .neg φ => (fromMultiModal φ).neg
  | .and φ ψ => .and (fromMultiModal φ) (fromMultiModal ψ)
  | .box _ φ => .box (fromMultiModal φ)

/-- Definitional expansion of `Formula.fromMultiModal`. -/
lemma fromMultiModal_def [Inhabited Atm] (φ : MultiModal.Formula Unit Atm) :
    fromMultiModal φ = match φ with
      | .bot => bot | .var p => .var p | .neg ψ => (fromMultiModal ψ).neg
      | .and ψ χ => .and (fromMultiModal ψ) (fromMultiModal χ)
      | .box _ ψ => .box (fromMultiModal ψ) := by
  cases φ <;> rfl

@[simp, grind =] theorem fromMultiModal_bot [Inhabited Atm] :
    (fromMultiModal (.bot : MultiModal.Formula Unit Atm)) = bot := rfl
@[simp, grind =] theorem fromMultiModal_var [Inhabited Atm] (p : Atm) :
    fromMultiModal (.var p : MultiModal.Formula Unit Atm) = .var p := rfl
@[simp, grind =] theorem fromMultiModal_neg [Inhabited Atm] (φ : MultiModal.Formula Unit Atm) :
    fromMultiModal φ.neg = (fromMultiModal φ).neg := rfl
@[simp, grind =] theorem fromMultiModal_and [Inhabited Atm]
    (φ ψ : MultiModal.Formula Unit Atm) :
    fromMultiModal (φ.and ψ) = .and (fromMultiModal φ) (fromMultiModal ψ) := rfl
@[simp, grind =] theorem fromMultiModal_box [Inhabited Atm]
    (φ : MultiModal.Formula Unit Atm) :
    fromMultiModal (.box () φ) = .box (fromMultiModal φ) := rfl

@[simp, grind =] theorem fromMultiModal_or [Inhabited Atm]
    (φ ψ : MultiModal.Formula Unit Atm) :
    fromMultiModal (φ.or ψ) = .or (fromMultiModal φ) (fromMultiModal ψ) := by
  simp [MultiModal.Formula.or_def]

@[simp, grind =] theorem fromMultiModal_imp [Inhabited Atm]
    (φ ψ : MultiModal.Formula Unit Atm) :
    fromMultiModal (φ.imp ψ) = (fromMultiModal φ).imp (fromMultiModal ψ) := by
  simp [MultiModal.Formula.imp_def, imp_def]

@[simp, grind =] theorem fromMultiModal_dia [Inhabited Atm]
    (φ : MultiModal.Formula Unit Atm) :
    fromMultiModal (MultiModal.Formula.dia () φ) = .dia (fromMultiModal φ) := by
  simp [MultiModal.Formula.dia_def]

/-- `fromMultiModal` is a strict left inverse to `toMultiModal`. -/
@[simp, grind =]
theorem fromMultiModal_toMultiModal [Inhabited Atm] (A : Formula Atm) :
    fromMultiModal A.toMultiModal = A := by
  induction A <;> simp [*]

end Core

end Formula

/-! ### Nested Sequents as Finite Multiset Trees -/

/-- Ordered rose-tree representation of nested sequents prior to multiset quotienting. -/
inductive RawSequent (Atm : Type u) : Type u
  | mk : List (Formula Atm) → List (RawSequent Atm) → RawSequent Atm

/-- Top-level formula list of a `RawSequent`. -/
def RawSequent.formulas {Atm : Type u} : RawSequent Atm → List (Formula Atm)
  | .mk fs _ => fs

/-- Top-level boxed child list of a `RawSequent`. -/
def RawSequent.boxes {Atm : Type u} : RawSequent Atm → List (RawSequent Atm)
  | .mk _ bs => bs

mutual
  /-- Recursive multiset-permutation equivalence on `RawSequent Atm`. -/
  inductive RawPerm {Atm : Type u} : RawSequent Atm → RawSequent Atm → Prop
    | mk {f₁ f₂ : List (Formula Atm)} {b₁ b₂ : List (RawSequent Atm)} :
        List.Perm f₁ f₂ → RawListPerm b₁ b₂ → RawPerm (.mk f₁ b₁) (.mk f₂ b₂)

  /-- Recursive multiset-permutation equivalence on lists of `RawSequent Atm`. -/
  inductive RawListPerm {Atm : Type u} :
      List (RawSequent Atm) → List (RawSequent Atm) → Prop
    | nil : RawListPerm [] []
    | cons {x y : RawSequent Atm} {l₁ l₂ : List (RawSequent Atm)} :
        RawPerm x y → RawListPerm l₁ l₂ → RawListPerm (x :: l₁) (y :: l₂)
    | swap (x y : RawSequent Atm) (l : List (RawSequent Atm)) :
        RawListPerm (y :: x :: l) (x :: y :: l)
    | trans {l₁ l₂ l₃ : List (RawSequent Atm)} :
        RawListPerm l₁ l₂ → RawListPerm l₂ l₃ → RawListPerm l₁ l₃
end

mutual
  /-- Reflexivity of `RawPerm`. -/
  theorem rawPermRefl {Atm : Type u} : (r : RawSequent Atm) → RawPerm r r
    | .mk f b => .mk (.refl f) (rawListPermRefl b)

  /-- Reflexivity of `RawListPerm`. -/
  theorem rawListPermRefl {Atm : Type u} : (l : List (RawSequent Atm)) → RawListPerm l l
    | [] => .nil
    | x :: xs => .cons (rawPermRefl x) (rawListPermRefl xs)
end

mutual
  /-- Symmetry of `RawPerm`. -/
  theorem rawPermSymm {Atm : Type u} {r₁ r₂ : RawSequent Atm} :
      RawPerm r₁ r₂ → RawPerm r₂ r₁
    | .mk hf hb => .mk hf.symm (rawListPermSymm hb)

  /-- Symmetry of `RawListPerm`. -/
  theorem rawListPermSymm {Atm : Type u} {l₁ l₂ : List (RawSequent Atm)} :
      RawListPerm l₁ l₂ → RawListPerm l₂ l₁
    | .nil => .nil
    | .cons h₁ h₂ => .cons (rawPermSymm h₁) (rawListPermSymm h₂)
    | .swap x y l => .swap y x l
    | .trans h₁ h₂ => .trans (rawListPermSymm h₂) (rawListPermSymm h₁)
end

/-- Transitivity of `RawPerm`. -/
theorem rawPermTrans {Atm : Type u} {r₁ r₂ r₃ : RawSequent Atm}
    (h₁ : RawPerm r₁ r₂) (h₂ : RawPerm r₂ r₃) : RawPerm r₁ r₃ :=
  match h₁, h₂ with
  | .mk hf₁ hb₁, .mk hf₂ hb₂ => .mk (hf₁.trans hf₂) (.trans hb₁ hb₂)

/-- Setoid of `RawSequent Atm` modulo recursive multiset permutation. -/
def rawSequentSetoid (Atm : Type u) : Setoid (RawSequent Atm) where
  r := RawPerm
  iseqv := ⟨rawPermRefl, rawPermSymm, rawPermTrans⟩

theorem rawListPermAppendLeft {Atm : Type u} {l₁ l₂ : List (RawSequent Atm)}
    (h : RawListPerm l₁ l₂) (l₃ : List (RawSequent Atm)) :
    RawListPerm (l₁ ++ l₃) (l₂ ++ l₃) := by
  match h with
  | .nil => exact rawListPermRefl l₃
  | .cons hx hl => exact .cons hx (rawListPermAppendLeft hl l₃)
  | .swap x y l => exact .swap x y (l ++ l₃)
  | .trans h₁ h₂ => exact .trans (rawListPermAppendLeft h₁ l₃) (rawListPermAppendLeft h₂ l₃)

theorem rawListPermAppendRight {Atm : Type u} (l₁ : List (RawSequent Atm))
    {l₂ l₃ : List (RawSequent Atm)} (h : RawListPerm l₂ l₃) :
    RawListPerm (l₁ ++ l₂) (l₁ ++ l₃) := by
  induction l₁ with
  | nil => exact h
  | cons x xs ih => exact .cons (rawPermRefl x) ih

theorem rawListPermAppend {Atm : Type u} {l₁ l₂ l₃ l₄ : List (RawSequent Atm)}
    (h₁ : RawListPerm l₁ l₂) (h₂ : RawListPerm l₃ l₄) :
    RawListPerm (l₁ ++ l₃) (l₂ ++ l₄) :=
  .trans (rawListPermAppendLeft h₁ l₃) (rawListPermAppendRight l₂ h₂)

theorem rawListPermAppendComm {Atm : Type u} (l₁ l₂ : List (RawSequent Atm)) :
    RawListPerm (l₁ ++ l₂) (l₂ ++ l₁) := by
  induction l₁ generalizing l₂ with
  | nil => simpa using rawListPermRefl l₂
  | cons x xs ih =>
    have step : RawListPerm (x :: (l₂ ++ xs)) (l₂ ++ x :: xs) := by
      clear ih
      induction l₂ with
      | nil => exact rawListPermRefl _
      | cons y ys ihy =>
        exact .trans (.swap y x (ys ++ xs)) (.cons (rawPermRefl y) ihy)
    exact .trans (.cons (rawPermRefl x) (ih l₂)) step

mutual
  /-- Syntactic node-and-formula weight of a `RawSequent`. -/
  def rawWeight {Atm : Type u} : RawSequent Atm → ℕ
    | .mk fs bs => fs.length + rawListWeight bs

  /-- Syntactic node-and-formula weight of a list of `RawSequent`s. -/
  def rawListWeight {Atm : Type u} : List (RawSequent Atm) → ℕ
    | [] => 0
    | b :: bs => 1 + rawWeight b + rawListWeight bs
end

mutual
  /-- Invariance of `rawWeight` under `RawPerm`. -/
  theorem rawWeight_eq_of_perm {Atm : Type u} {r₁ r₂ : RawSequent Atm} (h : RawPerm r₁ r₂) :
      rawWeight r₁ = rawWeight r₂ := by
    match h with
    | .mk hf hb =>
      simp only [rawWeight, hf.length_eq, rawListWeight_eq_of_perm hb]

  /-- Invariance of `rawListWeight` under `RawListPerm`. -/
  theorem rawListWeight_eq_of_perm {Atm : Type u} {l₁ l₂ : List (RawSequent Atm)}
      (h : RawListPerm l₁ l₂) : rawListWeight l₁ = rawListWeight l₂ := by
    match h with
    | .nil => rfl
    | .cons h₁ h₂ =>
      simp only [rawListWeight, rawWeight_eq_of_perm h₁, rawListWeight_eq_of_perm h₂]
    | .swap x y l =>
      simp only [rawListWeight]
      omega
    | .trans h₁ h₂ =>
      exact (rawListWeight_eq_of_perm h₁).trans (rawListWeight_eq_of_perm h₂)
end

/-- Additivity of `rawListWeight` over list append. -/
theorem rawListWeight_append {Atm : Type u} (l₁ l₂ : List (RawSequent Atm)) :
    rawListWeight (l₁ ++ l₂) = rawListWeight l₁ + rawListWeight l₂ := by
  induction l₁ with
  | nil => simp [rawListWeight]
  | cons x xs ih => simp [rawListWeight, ih]; omega

/-- A nested sequent is a finite multiset of formulas and boxed nested sequents `[Γ]`. -/
def NestedSequent (Atm : Type u) : Type u := Quotient (rawSequentSetoid Atm)

namespace NestedSequent

section Basic

variable {Atm : Type u}

/-- Empty nested sequent `∅`. -/
def empty : NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm) (.mk [] [])

/-- Singleton formula sequent `{A}`. -/
def singleton (A : Formula Atm) : NestedSequent Atm :=
  Quotient.mk (rawSequentSetoid Atm) (.mk [A] [])

/-- Boxed nested sequent `[Γ]`. -/
def box (Γ : NestedSequent Atm) : NestedSequent Atm :=
  Quotient.liftOn Γ (fun r ↦ Quotient.mk (rawSequentSetoid Atm) (.mk [] [r]))
    (fun _ _ h ↦ Quotient.sound (.mk .nil (.cons h .nil)))

/-- Multiset combination `Γ₁, Γ₂` of two nested sequents. -/
def add (Γ₁ Γ₂ : NestedSequent Atm) : NestedSequent Atm :=
  Quotient.liftOn₂ Γ₁ Γ₂
    (fun r₁ r₂ ↦ Quotient.mk (rawSequentSetoid Atm)
      (.mk (r₁.formulas ++ r₂.formulas) (r₁.boxes ++ r₂.boxes)))
    (fun _ _ _ _ h₁ h₂ ↦ match h₁, h₂ with
      | .mk hf₁ hb₁, .mk hf₂ hb₂ =>
        Quotient.sound (.mk (hf₁.append hf₂) (rawListPermAppend hb₁ hb₂)))

/-- Zero instance `0 = ∅` on nested sequents. -/
instance instZero : Zero (NestedSequent Atm) := ⟨empty⟩

/-- Addition instance `Γ₁ + Γ₂` (multiset combination) on nested sequents. -/
instance instAdd : Add (NestedSequent Atm) := ⟨add⟩

/-- Additive commutative monoid structure on nested sequents (`0 = ∅`, `+ = ,`). -/
instance instAddCommMonoid : AddCommMonoid (NestedSequent Atm) where
  zero := 0
  add := (· + ·)
  zero_add Γ := Quotient.inductionOn Γ fun ⟨fs, bs⟩ ↦ by
    change Quotient.mk (rawSequentSetoid Atm) (.mk ([] ++ fs) ([] ++ bs)) = _
    rfl
  add_zero Γ := Quotient.inductionOn Γ fun ⟨fs, bs⟩ ↦ by
    change Quotient.mk (rawSequentSetoid Atm) (.mk (fs ++ []) (bs ++ [])) = _
    simp
  add_assoc Γ₁ Γ₂ Γ₃ := Quotient.inductionOn₃ Γ₁ Γ₂ Γ₃ fun ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ ⟨f₃, b₃⟩ ↦ by
    change Quotient.mk (rawSequentSetoid Atm) (.mk ((f₁ ++ f₂) ++ f₃) ((b₁ ++ b₂) ++ b₃)) =
      Quotient.mk (rawSequentSetoid Atm) (.mk (f₁ ++ (f₂ ++ f₃)) (b₁ ++ (b₂ ++ b₃)))
    simp [List.append_assoc]
  add_comm Γ₁ Γ₂ := Quotient.inductionOn₂ Γ₁ Γ₂ fun ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ ↦
    Quotient.sound (.mk List.perm_append_comm (rawListPermAppendComm b₁ b₂))
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- `NestedSequent.empty` equals `0`. -/
lemma empty_eq_zero : (empty : NestedSequent Atm) = 0 := rfl

/-- Inhabited instance `0 : NestedSequent Atm`. -/
instance instInhabited : Inhabited (NestedSequent Atm) := ⟨0⟩

/-- Multiset of top-level formulas in a nested sequent. -/
def formulas (Γ : NestedSequent Atm) : Multiset (Formula Atm) :=
  Quotient.liftOn Γ (fun r ↦ (r.formulas : Multiset (Formula Atm)))
    (fun _ _ h ↦ match h with | .mk hf _ => Quotient.sound hf)

theorem rawListPerm_map_perm {l₁ l₂ : List (RawSequent Atm)}
    (hl : RawListPerm l₁ l₂) :
    List.Perm (l₁.map (Quotient.mk (rawSequentSetoid Atm)))
      (l₂.map (Quotient.mk (rawSequentSetoid Atm))) := by
  match hl with
  | .nil => exact List.Perm.nil
  | .cons hxy hl' =>
    have heq : Quotient.mk (rawSequentSetoid Atm) _ = Quotient.mk (rawSequentSetoid Atm) _ :=
      Quotient.sound hxy
    simp only [List.map_cons, heq]
    exact List.Perm.cons _ (rawListPerm_map_perm hl')
  | .swap x y l => exact List.Perm.swap _ _ _
  | .trans h₁ h₂ => exact (rawListPerm_map_perm h₁).trans (rawListPerm_map_perm h₂)

/-- Multiset of top-level boxed child sequents in a nested sequent. -/
def boxes (Γ : NestedSequent Atm) : Multiset (NestedSequent Atm) :=
  Quotient.liftOn Γ
    (fun r ↦ ((r.boxes.map (Quotient.mk (rawSequentSetoid Atm)) : List (NestedSequent Atm)) :
      Multiset (NestedSequent Atm)))
    (fun _ _ h ↦ match h with
      | .mk _ hb => Quotient.sound (rawListPerm_map_perm hb))

@[simp, grind =] theorem formulas_zero : (0 : NestedSequent Atm).formulas = 0 := rfl
@[simp, grind =] theorem boxes_zero : (0 : NestedSequent Atm).boxes = 0 := rfl

@[simp, grind =] theorem formulas_singleton (A : Formula Atm) :
    (singleton A).formulas = {A} := rfl
@[simp, grind =] theorem boxes_singleton (A : Formula Atm) :
    (singleton A).boxes = 0 := rfl

@[simp, grind =] theorem formulas_box (Γ : NestedSequent Atm) :
    (box Γ).formulas = 0 :=
  Quotient.inductionOn Γ fun _ ↦ rfl

@[simp, grind =] theorem boxes_box (Γ : NestedSequent Atm) :
    (box Γ).boxes = {Γ} :=
  Quotient.inductionOn Γ fun _ ↦ rfl

@[simp, grind =] theorem formulas_add (Γ₁ Γ₂ : NestedSequent Atm) :
    (Γ₁ + Γ₂).formulas = Γ₁.formulas + Γ₂.formulas :=
  Quotient.inductionOn₂ Γ₁ Γ₂ fun ⟨f₁, _⟩ ⟨f₂, _⟩ ↦ by
    change ((f₁ ++ f₂ : List (Formula Atm)) : Multiset (Formula Atm)) =
      (f₁ : Multiset (Formula Atm)) + (f₂ : Multiset (Formula Atm))
    simp

@[simp, grind =] theorem boxes_add (Γ₁ Γ₂ : NestedSequent Atm) :
    (Γ₁ + Γ₂).boxes = Γ₁.boxes + Γ₂.boxes :=
  Quotient.inductionOn₂ Γ₁ Γ₂ fun ⟨_, b₁⟩ ⟨_, b₂⟩ ↦ by
    let q : RawSequent Atm → NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm)
    change (((b₁ ++ b₂).map q : List (NestedSequent Atm)) : Multiset (NestedSequent Atm)) =
      ((b₁.map q : List (NestedSequent Atm)) : Multiset (NestedSequent Atm)) +
      ((b₂.map q : List (NestedSequent Atm)) : Multiset (NestedSequent Atm))
    rw [List.map_append]
    simp

private theorem rawListPerm_of_map_perm {l₁ l₂ : List (RawSequent Atm)}
    (hp : List.Perm (l₁.map (Quotient.mk (rawSequentSetoid Atm)))
      (l₂.map (Quotient.mk (rawSequentSetoid Atm)))) :
    RawListPerm l₁ l₂ := by
  let q : RawSequent Atm → NestedSequent Atm := Quotient.mk (rawSequentSetoid Atm)
  change List.Perm (l₁.map q) (l₂.map q) at hp
  generalize hxs : l₁.map q = xs at hp
  generalize hys : l₂.map q = ys at hp
  induction hp generalizing l₁ l₂ with
  | nil =>
    cases l₁ <;> cases l₂ <;> simp at hxs hys
    exact .nil
  | @cons a xs' ys' h ih =>
    cases l₁ with
    | nil => simp at hxs
    | cons r₁ t₁ =>
      cases l₂ with
      | nil => simp at hys
      | cons r₂ t₂ =>
        simp only [List.map_cons, List.cons.injEq] at hxs hys
        exact .cons (Quotient.exact (hxs.1.trans hys.1.symm)) (ih hxs.2 hys.2)
  | @swap x y l =>
    cases l₁ with
    | nil => simp at hxs
    | cons r₁ t₁ =>
      cases t₁ with
      | nil => simp at hxs
      | cons r₂ t₁' =>
        cases l₂ with
        | nil => simp at hys
        | cons s₁ t₂ =>
          cases t₂ with
          | nil => simp at hys
          | cons s₂ t₂' =>
            simp only [List.map_cons, List.cons.injEq] at hxs hys
            have h1 : RawPerm r₁ s₂ := Quotient.exact (hxs.1.trans hys.2.1.symm)
            have h2 : RawPerm r₂ s₁ := Quotient.exact (hxs.2.1.trans hys.1.symm)
            have ht : RawListPerm t₁' t₂' := by
              have hmap : t₁'.map q = t₂'.map q := hxs.2.2.trans hys.2.2.symm
              clear h1 h2 hxs hys
              induction t₁' generalizing t₂' with
              | nil =>
                cases t₂' with
                | nil => exact .nil
                | cons _ _ => simp at hmap
              | cons u us ihu =>
                cases t₂' with
                | nil => simp at hmap
                | cons v vs =>
                  simp only [List.map_cons, List.cons.injEq] at hmap
                  exact .cons (Quotient.exact hmap.1) (ihu (t₂' := vs) hmap.2)
            exact .trans (.swap r₂ r₁ t₁') (.cons h2 (.cons h1 ht))
  | @trans xs' zs' ys' _ _ ih₁ ih₂ =>
    let lm : List (RawSequent Atm) := zs'.map (fun z : NestedSequent Atm ↦ Quotient.out z)
    have hlm : lm.map q = zs' := by
      dsimp [lm]
      rw [List.map_map]
      have hcomp : (q ∘ fun z : NestedSequent Atm ↦ Quotient.out z) = id := by
        funext z; exact Quotient.out_eq z
      rw [hcomp, List.map_id]
    exact .trans (ih₁ hxs hlm) (ih₂ hlm hys)

/-- Extensionality of nested sequents via their top-level formula and box multisets. -/
@[ext]
theorem ext {Γ₁ Γ₂ : NestedSequent Atm}
    (hf : Γ₁.formulas = Γ₂.formulas) (hb : Γ₁.boxes = Γ₂.boxes) : Γ₁ = Γ₂ := by
  induction Γ₁ using Quotient.inductionOn with
  | _ r₁ =>
    induction Γ₂ using Quotient.inductionOn with
    | _ r₂ =>
      rcases r₁ with ⟨f₁, b₁⟩
      rcases r₂ with ⟨f₂, b₂⟩
      have hf' : List.Perm f₁ f₂ := Quotient.exact hf
      have hb' : List.Perm
          ((b₁.map (Quotient.mk (rawSequentSetoid Atm)) : List (NestedSequent Atm)))
          ((b₂.map (Quotient.mk (rawSequentSetoid Atm)) : List (NestedSequent Atm))) :=
        Quotient.exact hb
      exact Quotient.sound (.mk hf' (rawListPerm_of_map_perm hb'))

private lemma formulas_sum_map_singleton (fs : Multiset (Formula Atm)) :
    (fs.map singleton).sum.formulas = fs := by
  induction fs using Multiset.induction_on with
  | empty => simp
  | @cons A fs ih => simp [ih]

private lemma boxes_sum_map_singleton (fs : Multiset (Formula Atm)) :
    (fs.map singleton).sum.boxes = 0 := by
  induction fs using Multiset.induction_on with
  | empty => simp
  | @cons A fs ih => simp [ih]

private lemma formulas_sum_map_box (bs : Multiset (NestedSequent Atm)) :
    (bs.map box).sum.formulas = 0 := by
  induction bs using Multiset.induction_on with
  | empty => simp
  | @cons Γ bs ih => simp [ih]

private lemma boxes_sum_map_box (bs : Multiset (NestedSequent Atm)) :
    (bs.map box).sum.boxes = bs := by
  induction bs using Multiset.induction_on with
  | empty => simp
  | @cons Γ bs ih => simp [ih]

/-- Reconstruction of a nested sequent from its formula and box multisets. -/
theorem eq_sum_formulas_boxes (Γ : NestedSequent Atm) :
    Γ = (Γ.formulas.map singleton).sum + (Γ.boxes.map box).sum := by
  apply ext
  · simp [formulas_sum_map_singleton, formulas_sum_map_box]
  · simp [boxes_sum_map_singleton, boxes_sum_map_box]

/-- Total syntactic node-and-formula weight of a nested sequent. -/
def weight (Γ : NestedSequent Atm) : ℕ :=
  Quotient.liftOn Γ rawWeight (fun _ _ h ↦ rawWeight_eq_of_perm h)

@[simp, grind =] theorem weight_zero : (0 : NestedSequent Atm).weight = 0 := rfl
@[simp, grind =] theorem weight_singleton (A : Formula Atm) :
    (singleton A).weight = 1 := rfl
@[simp, grind =] theorem weight_box (Γ : NestedSequent Atm) :
    (box Γ).weight = 1 + Γ.weight :=
  Quotient.inductionOn Γ fun r ↦ by
    change rawWeight (.mk [] [r]) = 1 + rawWeight r
    simp [rawWeight, rawListWeight]

@[simp, grind =] theorem weight_add (Γ₁ Γ₂ : NestedSequent Atm) :
    (Γ₁ + Γ₂).weight = Γ₁.weight + Γ₂.weight :=
  Quotient.inductionOn₂ Γ₁ Γ₂ fun ⟨f₁, b₁⟩ ⟨f₂, b₂⟩ ↦ by
    change rawWeight (.mk (f₁ ++ f₂) (b₁ ++ b₂)) =
      rawWeight (.mk f₁ b₁) + rawWeight (.mk f₂ b₂)
    simp [rawWeight, rawListWeight_append]
    omega

/-- Injectivity of `NestedSequent.singleton`. -/
@[simp, grind =]
theorem singleton_inj {A B : Formula Atm} : singleton A = singleton B ↔ A = B :=
  ⟨fun h ↦ by simpa using congrArg formulas h, fun h ↦ congrArg singleton h⟩

/-- Injectivity of `NestedSequent.box`. -/
@[simp, grind =]
theorem box_inj {Γ₁ Γ₂ : NestedSequent Atm} : box Γ₁ = box Γ₂ ↔ Γ₁ = Γ₂ :=
  ⟨fun h ↦ by simpa using congrArg boxes h, fun h ↦ congrArg box h⟩

/-- Structural distinctness: a singleton formula is never a boxed sequent. -/
theorem singleton_ne_box (A : Formula Atm) (Γ : NestedSequent Atm) :
    singleton A ≠ box Γ := fun h ↦ by
  have hf := congrArg formulas h
  simp at hf

/-- A singleton formula cannot equal `0`. -/
theorem singleton_ne_zero (A : Formula Atm) : singleton A ≠ 0 := fun h ↦ by
  have hf := congrArg formulas h
  simp at hf

/-- A boxed sequent cannot equal `0`. -/
theorem box_ne_zero (Γ : NestedSequent Atm) : box Γ ≠ 0 := fun h ↦ by
  have hb := congrArg boxes h
  simp at hb

private theorem multiset_add_eq_zero {α : Type*} {m₁ m₂ : Multiset α} :
    m₁ + m₂ = 0 ↔ m₁ = 0 ∧ m₂ = 0 := by
  induction m₁ using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp

/-- A sum of nested sequents vanishes iff both summands vanish. -/
@[simp]
theorem add_eq_zero_iff {Γ₁ Γ₂ : NestedSequent Atm} : Γ₁ + Γ₂ = 0 ↔ Γ₁ = 0 ∧ Γ₂ = 0 := by
  constructor
  · intro h
    have hf : Γ₁.formulas + Γ₂.formulas = 0 := by simpa using congrArg formulas h
    have hb : Γ₁.boxes + Γ₂.boxes = 0 := by simpa using congrArg boxes h
    rw [multiset_add_eq_zero] at hf hb
    exact ⟨ext hf.1 hb.1, ext hf.2 hb.2⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- A formula lies in `Γ.formulas` iff `Γ` splits as `singleton A + Δ`. -/
theorem mem_formulas_iff {A : Formula Atm} {Γ : NestedSequent Atm} :
    A ∈ Γ.formulas ↔ ∃ Δ : NestedSequent Atm, Γ = singleton A + Δ := by
  constructor
  · intro hA
    obtain ⟨fs, hfs⟩ := Multiset.exists_cons_of_mem hA
    refine ⟨(fs.map singleton).sum + (Γ.boxes.map box).sum, ?_⟩
    apply ext
    · simp [hfs, formulas_sum_map_singleton, formulas_sum_map_box]
    · simp [boxes_sum_map_singleton, boxes_sum_map_box]
  · rintro ⟨Δ, rfl⟩
    simp

/-- A sequent lies in `Γ.boxes` iff `Γ` splits as `box Σ + Δ`. -/
theorem mem_boxes_iff {Γ' Γ : NestedSequent Atm} :
    Γ' ∈ Γ.boxes ↔ ∃ Δ : NestedSequent Atm, Γ = box Γ' + Δ := by
  constructor
  · intro hΓ'
    obtain ⟨bs, hbs⟩ := Multiset.exists_cons_of_mem hΓ'
    refine ⟨(Γ.formulas.map singleton).sum + (bs.map box).sum, ?_⟩
    apply ext
    · simp [formulas_sum_map_singleton, formulas_sum_map_box]
    · simp [hbs, boxes_sum_map_singleton, boxes_sum_map_box]
  · rintro ⟨Δ, rfl⟩
    simp

/-- Overlap decomposition for `singleton A + Γ₁ = singleton B + Γ₂`. -/
theorem singleton_add_eq_singleton_add {A B : Formula Atm} {Γ₁ Γ₂ : NestedSequent Atm}
    (h : singleton A + Γ₁ = singleton B + Γ₂) :
    (A = B ∧ Γ₁ = Γ₂) ∨
      ∃ Γ : NestedSequent Atm, Γ₁ = singleton B + Γ ∧ Γ₂ = singleton A + Γ := by
  have hf : A ::ₘ Γ₁.formulas = B ::ₘ Γ₂.formulas := by
    simpa [Multiset.singleton_add] using congrArg formulas h
  have hb : Γ₁.boxes = Γ₂.boxes := by simpa using congrArg boxes h
  have hmem : A ∈ B ::ₘ Γ₂.formulas := hf ▸ Multiset.mem_cons_self A Γ₁.formulas
  rcases Multiset.mem_cons.mp hmem with rfl | hA
  · exact Or.inl ⟨rfl, ext ((Multiset.cons_inj_right A).mp hf) hb⟩
  · obtain ⟨fs, hfs₂⟩ := Multiset.exists_cons_of_mem hA
    have hfs₁ : Γ₁.formulas = B ::ₘ fs := by
      have hf' : A ::ₘ Γ₁.formulas = A ::ₘ (B ::ₘ fs) := by
        rw [hf, hfs₂, Multiset.cons_swap]
      exact (Multiset.cons_inj_right A).mp hf'
    refine Or.inr ⟨(fs.map singleton).sum + (Γ₁.boxes.map box).sum, ?_, ?_⟩
    · apply ext
      · simp [hfs₁, formulas_sum_map_singleton, formulas_sum_map_box]
      · simp [boxes_sum_map_singleton, boxes_sum_map_box]
    · apply ext
      · simp [hfs₂, formulas_sum_map_singleton, formulas_sum_map_box]
      · simp [hb, boxes_sum_map_singleton, boxes_sum_map_box]

/-- Overlap decomposition for `box Σ₁ + Γ₁ = box Σ₂ + Γ₂`. -/
theorem box_add_eq_box_add {Γ'₁ Γ'₂ Γ₁ Γ₂ : NestedSequent Atm}
    (h : box Γ'₁ + Γ₁ = box Γ'₂ + Γ₂) :
    (Γ'₁ = Γ'₂ ∧ Γ₁ = Γ₂) ∨
      ∃ Γ : NestedSequent Atm, Γ₁ = box Γ'₂ + Γ ∧ Γ₂ = box Γ'₁ + Γ := by
  have hf : Γ₁.formulas = Γ₂.formulas := by simpa using congrArg formulas h
  have hb : Γ'₁ ::ₘ Γ₁.boxes = Γ'₂ ::ₘ Γ₂.boxes := by
    simpa [Multiset.singleton_add] using congrArg boxes h
  have hmem : Γ'₁ ∈ Γ'₂ ::ₘ Γ₂.boxes := hb ▸ Multiset.mem_cons_self Γ'₁ Γ₁.boxes
  rcases Multiset.mem_cons.mp hmem with rfl | hΓ'
  · exact Or.inl ⟨rfl, ext hf ((Multiset.cons_inj_right Γ'₁).mp hb)⟩
  · obtain ⟨bs, hbs₂⟩ := Multiset.exists_cons_of_mem hΓ'
    have hbs₁ : Γ₁.boxes = Γ'₂ ::ₘ bs := by
      have hb' : Γ'₁ ::ₘ Γ₁.boxes = Γ'₁ ::ₘ (Γ'₂ ::ₘ bs) := by
        rw [hb, hbs₂, Multiset.cons_swap]
      exact (Multiset.cons_inj_right Γ'₁).mp hb'
    refine Or.inr ⟨(Γ₁.formulas.map singleton).sum + (bs.map box).sum, ?_, ?_⟩
    · apply ext
      · simp [formulas_sum_map_singleton, formulas_sum_map_box]
      · simp [hbs₁, boxes_sum_map_singleton, boxes_sum_map_box]
    · apply ext
      · simp [hf, formulas_sum_map_singleton, formulas_sum_map_box]
      · simp [hbs₂, boxes_sum_map_singleton, boxes_sum_map_box]

/-- Disjoint-head decomposition for `singleton A + Γ₁ = box Σ + Γ₂`. -/
theorem singleton_add_eq_box_add {A : Formula Atm} {Γ' Γ₁ Γ₂ : NestedSequent Atm}
    (h : singleton A + Γ₁ = box Γ' + Γ₂) :
    ∃ Γ : NestedSequent Atm, Γ₁ = box Γ' + Γ ∧ Γ₂ = singleton A + Γ := by
  have hf : A ::ₘ Γ₁.formulas = Γ₂.formulas := by
    simpa [Multiset.singleton_add] using congrArg formulas h
  have hb : Γ₁.boxes = Γ' ::ₘ Γ₂.boxes := by
    simpa [Multiset.singleton_add] using congrArg boxes h
  refine ⟨(Γ₁.formulas.map singleton).sum + (Γ₂.boxes.map box).sum, ?_, ?_⟩
  · apply ext
    · simp [formulas_sum_map_singleton, formulas_sum_map_box]
    · simp [hb, boxes_sum_map_singleton, boxes_sum_map_box]
  · apply ext
    · simp [← hf, formulas_sum_map_singleton, formulas_sum_map_box]
    · simp [boxes_sum_map_singleton, boxes_sum_map_box]

/-- Cancellation of a shared summand on the right (`Γ₁ + Δ = Γ₂ + Δ → Γ₁ = Γ₂`). -/
theorem add_right_cancel {Γ₁ Γ₂ Δ : NestedSequent Atm} (h : Γ₁ + Δ = Γ₂ + Δ) :
    Γ₁ = Γ₂ := by
  have hf : Γ₁.formulas + Δ.formulas = Γ₂.formulas + Δ.formulas := by
    simpa using congrArg formulas h
  have hb : Γ₁.boxes + Δ.boxes = Γ₂.boxes + Δ.boxes := by
    simpa using congrArg boxes h
  exact ext (_root_.add_right_cancel hf) (_root_.add_right_cancel hb)

/-- Cancellation of a shared summand on the left (`Δ + Γ₁ = Δ + Γ₂ → Γ₁ = Γ₂`). -/
theorem add_left_cancel {Δ Γ₁ Γ₂ : NestedSequent Atm} (h : Δ + Γ₁ = Δ + Γ₂) :
    Γ₁ = Γ₂ :=
  add_right_cancel (by rw [add_comm Γ₁ Δ, add_comm Γ₂ Δ]; exact h)

/-- Structural induction principle for `NestedSequent Atm`. -/
theorem induction {P : NestedSequent Atm → Prop}
    (hzero : P 0)
    (hsingleton : ∀ (A : Formula Atm) (Γ : NestedSequent Atm), P Γ → P (singleton A + Γ))
    (hbox : ∀ (Γ' Γ : NestedSequent Atm), P Γ' → P Γ → P (box Γ' + Γ))
    (Γ : NestedSequent Atm) : P Γ := by
  have hstrong : ∀ n : ℕ, ∀ Δ : NestedSequent Atm, Δ.weight ≤ n → P Δ := by
    intro n
    induction n with
    | zero =>
      intro Δ hΔ
      have hw : Δ.weight = 0 := Nat.eq_zero_of_le_zero hΔ
      have h0 : Δ = 0 := Quotient.inductionOn Δ (fun ⟨fs, bs⟩ h ↦ by
        change rawWeight (.mk fs bs) = 0 at h
        have hf : fs = [] := by
          rw [rawWeight, Nat.add_eq_zero_iff] at h
          exact List.eq_nil_of_length_eq_zero h.1
        have hb : bs = [] := by
          rw [rawWeight, Nat.add_eq_zero_iff] at h
          cases bs with
          | nil => rfl
          | cons b bs' =>
            simp [rawListWeight] at h
        subst hf; subst hb; rfl) hw
      simpa [h0] using hzero
    | succ k ih =>
      intro Δ hΔ
      by_cases hf : Δ.formulas = 0
      · by_cases hb : Δ.boxes = 0
        · have h0 : Δ = 0 := ext hf hb
          simpa [h0] using hzero
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_mem_of_ne_zero hb
          obtain ⟨Δ', rfl⟩ := mem_boxes_iff.mp hΓ'
          simp only [weight_add, weight_box] at hΔ
          exact hbox Γ' Δ' (ih Γ' (by omega)) (ih Δ' (by omega))
      · obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hf
        obtain ⟨Δ', rfl⟩ := mem_formulas_iff.mp hA
        simp only [weight_add, weight_singleton] at hΔ
        exact hsingleton A Δ' (ih Δ' (by omega))
  exact hstrong Γ.weight Γ le_rfl

end Basic

end NestedSequent

end

end Papers.arxiv_2406_09300
