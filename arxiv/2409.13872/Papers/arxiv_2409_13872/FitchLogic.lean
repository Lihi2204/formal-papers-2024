module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Liam Verter, Tomas Petricek, "Don't
   Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for
   Programming Language Theory", arXiv:2409.13872, https://arxiv.org/abs/2409.13872. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics

import Papers.arxiv_2409_13872.Unification

/-!
# First-Order Natural Deduction Calculus and Semantics (Sections 1, 2.1, 2.3)

Formalizes the first-order predicate logic syntax (with explicit connectives `∧`, `∨`, `⇒`,
`∀`, `∃` over any `FirstOrder.Language`), its semantic equivalence with Mathlib's
`FirstOrder.Language.BoundedFormula`, inductive datatype signatures (`Zero`, `S`), rule schemas,
and the first-order natural deduction calculus (`FONatDed`) registered as a
`Cslib.Logic.InferenceSystem`, matching the proof assistant described in Verter and Petricek
(`arXiv:2409.13872`, `main.tex:280–283, 305–327, 356–410`).

## Main definitions

- `Papers.arxiv_2409_13872.FOFormula`: locally-nameless first-order formulas with explicit
  connectives over `FirstOrder.Language.Term (α ⊕ Fin d)`.
- `Papers.arxiv_2409_13872.FOFormula.toBoundedFormula`: canonical translation into Mathlib's
  `FirstOrder.Language.BoundedFormula`.
- `Papers.arxiv_2409_13872.InductiveNatSig` and `Papers.arxiv_2409_13872.InductiveNatModel`:
  signature and semantic induction principle for Peano-style inductive data types.
- `Papers.arxiv_2409_13872.RuleSchema`, `Papers.arxiv_2409_13872.NamedTheorem`, and
  `Papers.arxiv_2409_13872.TheoryEnv`: rule schemas and closed theorems in scope.
- `Papers.arxiv_2409_13872.FONatDed` and `Papers.arxiv_2409_13872.FOND`: first-order natural
  deduction with structural induction and case analysis, registered as a
  `Cslib.Logic.InferenceSystem`.

## Main results

- `Papers.arxiv_2409_13872.FOFormula.realize_iff_toBoundedFormula`: semantic equivalence
  between `FOFormula.Realize` and `FirstOrder.Language.BoundedFormula.Realize`.
- `Papers.arxiv_2409_13872.FONatDed.sound`: semantic soundness of first-order natural
  deduction (with optional Peano induction/case analysis) in any sound `FirstOrder.Language`
  structure.
- `Papers.arxiv_2409_13872.FONatDed.sound_toBoundedFormula`: soundness transferred directly to
  `FirstOrder.Language.BoundedFormula.Realize`.
-/

public section

namespace Papers.arxiv_2409_13872

open FirstOrder FirstOrder.Language Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

universe u v w

/-! ### Explicit-Connective First-Order Formulas -/

/-- First-order formulas over `L` with free variables in `α` and `d` bound variables indexed
by `Fin d`, retaining explicit `∧`, `∨`, `⇒`, `∀`, `∃` syntax for natural deduction and
syntax-directed proof search. -/
inductive FOFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type max u v w where
  /-- Atomic relational literal `R(t₁, …, tₗ)`. -/
  | lit {d l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin d)) : FOFormula L α d
  /-- Conjunction `φ ∧ ψ`. -/
  | and {d : ℕ} (φ ψ : FOFormula L α d) : FOFormula L α d
  /-- Disjunction `φ ∨ ψ`. -/
  | or {d : ℕ} (φ ψ : FOFormula L α d) : FOFormula L α d
  /-- Implication `φ ⇒ ψ`. -/
  | imp {d : ℕ} (φ ψ : FOFormula L α d) : FOFormula L α d
  /-- Universal quantification `∀ x, φ`. -/
  | all {d : ℕ} (φ : FOFormula L α (d + 1)) : FOFormula L α d
  /-- Existential quantification `∃ x, φ`. -/
  | ex {d : ℕ} (φ : FOFormula L α (d + 1)) : FOFormula L α d

namespace FOFormula

section Decidable

variable {L : Language.{u, v}} {α : Type w}
  [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]

/-- Computable decidable equality for `FOFormula L α d`. -/
@[expose] def decEq : ∀ {d : ℕ} (φ ψ : FOFormula L α d), Decidable (φ = ψ)
  | _, .lit (l := l₁) R₁ ts₁, .lit (l := l₂) R₂ ts₂ =>
      if hl : l₁ = l₂ then
        decidable_of_iff (hl ▸ R₁ = R₂ ∧ ∀ i : Fin l₁, ts₁ i = ts₂ (Fin.cast hl i)) <| by
          subst hl
          simp [funext_iff]
      else
        .isFalse <| by simp [hl]
  | _, .and φ₁ ψ₁, .and φ₂ ψ₂ =>
      match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (by subst h₁; subst h₂; rfl)
      | .isFalse h₁, _ => .isFalse (by intro h; cases h; exact h₁ rfl)
      | _, .isFalse h₂ => .isFalse (by intro h; cases h; exact h₂ rfl)
  | _, .or φ₁ ψ₁, .or φ₂ ψ₂ =>
      match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (by subst h₁; subst h₂; rfl)
      | .isFalse h₁, _ => .isFalse (by intro h; cases h; exact h₁ rfl)
      | _, .isFalse h₂ => .isFalse (by intro h; cases h; exact h₂ rfl)
  | _, .imp φ₁ ψ₁, .imp φ₂ ψ₂ =>
      match decEq φ₁ φ₂, decEq ψ₁ ψ₂ with
      | .isTrue h₁, .isTrue h₂ => .isTrue (by subst h₁; subst h₂; rfl)
      | .isFalse h₁, _ => .isFalse (by intro h; cases h; exact h₁ rfl)
      | _, .isFalse h₂ => .isFalse (by intro h; cases h; exact h₂ rfl)
  | _, .all φ₁, .all φ₂ =>
      match decEq φ₁ φ₂ with
      | .isTrue h => .isTrue (by subst h; rfl)
      | .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | _, .ex φ₁, .ex φ₂ =>
      match decEq φ₁ φ₂ with
      | .isTrue h => .isTrue (by subst h; rfl)
      | .isFalse h => .isFalse (by intro heq; cases heq; exact h rfl)
  | _, .lit _ _, .and _ _ | _, .lit _ _, .or _ _ | _, .lit _ _, .imp _ _
  | _, .lit _ _, .all _ | _, .lit _ _, .ex _
  | _, .and _ _, .lit _ _ | _, .and _ _, .or _ _ | _, .and _ _, .imp _ _
  | _, .and _ _, .all _ | _, .and _ _, .ex _
  | _, .or _ _, .lit _ _ | _, .or _ _, .and _ _ | _, .or _ _, .imp _ _
  | _, .or _ _, .all _ | _, .or _ _, .ex _
  | _, .imp _ _, .lit _ _ | _, .imp _ _, .and _ _ | _, .imp _ _, .or _ _
  | _, .imp _ _, .all _ | _, .imp _ _, .ex _
  | _, .all _, .lit _ _ | _, .all _, .and _ _ | _, .all _, .or _ _
  | _, .all _, .imp _ _ | _, .all _, .ex _
  | _, .ex _, .lit _ _ | _, .ex _, .and _ _ | _, .ex _, .or _ _
  | _, .ex _, .imp _ _ | _, .ex _, .all _ => .isFalse (by intro h; cases h)

instance instDecidableEq {d : ℕ} : DecidableEq (FOFormula L α d) := decEq

end Decidable

section Semantics

variable {L : Language.{u, v}} {α : Type w}

/-- Canonical translation from explicit-connective `FOFormula` into Mathlib's
`FirstOrder.Language.BoundedFormula`. -/
@[expose] def toBoundedFormula : ∀ {d : ℕ}, FOFormula L α d → L.BoundedFormula α d
  | _, .lit R ts => BoundedFormula.rel R ts
  | _, .and φ ψ => φ.toBoundedFormula ⊓ ψ.toBoundedFormula
  | _, .or φ ψ => φ.toBoundedFormula ⊔ ψ.toBoundedFormula
  | _, .imp φ ψ => φ.toBoundedFormula ⟹ ψ.toBoundedFormula
  | _, .all φ => φ.toBoundedFormula.all
  | _, .ex φ => φ.toBoundedFormula.ex

/-- Tarskian realization of `FOFormula L α d` in an `L`-structure `M`. -/
def Realize {M : Type*} [L.Structure M] :
    ∀ {d : ℕ}, FOFormula L α d → (α → M) → (Fin d → M) → Prop
  | _, .lit R ts, v, xs => Structure.RelMap R (fun i => (ts i).realize (Sum.elim v xs))
  | _, .and φ ψ, v, xs => φ.Realize v xs ∧ ψ.Realize v xs
  | _, .or φ ψ, v, xs => φ.Realize v xs ∨ ψ.Realize v xs
  | _, .imp φ ψ, v, xs => φ.Realize v xs → ψ.Realize v xs
  | _, .all φ, v, xs => ∀ x : M, φ.Realize v (Fin.snoc xs x)
  | _, .ex φ, v, xs => ∃ x : M, φ.Realize v (Fin.snoc xs x)

@[simp]
theorem realize_lit {M : Type*} [L.Structure M] {d l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin d)) (v : α → M) (xs : Fin d → M) :
    (FOFormula.lit R ts).Realize v xs ↔
      Structure.RelMap R (fun i => (ts i).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem realize_and {M : Type*} [L.Structure M] {d : ℕ} (φ ψ : FOFormula L α d)
    (v : α → M) (xs : Fin d → M) :
    (FOFormula.and φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := Iff.rfl

@[simp]
theorem realize_or {M : Type*} [L.Structure M] {d : ℕ} (φ ψ : FOFormula L α d)
    (v : α → M) (xs : Fin d → M) :
    (FOFormula.or φ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := Iff.rfl

@[simp]
theorem realize_imp {M : Type*} [L.Structure M] {d : ℕ} (φ ψ : FOFormula L α d)
    (v : α → M) (xs : Fin d → M) :
    (FOFormula.imp φ ψ).Realize v xs ↔ (φ.Realize v xs → ψ.Realize v xs) := Iff.rfl

@[simp]
theorem realize_all {M : Type*} [L.Structure M] {d : ℕ} (φ : FOFormula L α (d + 1))
    (v : α → M) (xs : Fin d → M) :
    (FOFormula.all φ).Realize v xs ↔ ∀ x : M, φ.Realize v (Fin.snoc xs x) := Iff.rfl

@[simp]
theorem realize_ex {M : Type*} [L.Structure M] {d : ℕ} (φ : FOFormula L α (d + 1))
    (v : α → M) (xs : Fin d → M) :
    (FOFormula.ex φ).Realize v xs ↔ ∃ x : M, φ.Realize v (Fin.snoc xs x) := Iff.rfl

/-- `FOFormula.Realize` agrees identically with Mathlib's `BoundedFormula.Realize` via
`toBoundedFormula`. -/
theorem realize_iff_toBoundedFormula {M : Type*} [L.Structure M] :
    ∀ {d : ℕ} (φ : FOFormula L α d) (v : α → M) (xs : Fin d → M),
      φ.Realize v xs ↔ φ.toBoundedFormula.Realize v xs
  | _, .lit _ _, _, _ => Iff.rfl
  | _, .and φ ψ, v, xs => by
      simp only [realize_and, toBoundedFormula, BoundedFormula.realize_inf,
        realize_iff_toBoundedFormula φ, realize_iff_toBoundedFormula ψ]
  | _, .or φ ψ, v, xs => by
      simp only [realize_or, toBoundedFormula, BoundedFormula.realize_sup,
        realize_iff_toBoundedFormula φ, realize_iff_toBoundedFormula ψ]
  | _, .imp φ ψ, v, xs => by
      simp only [realize_imp, toBoundedFormula, BoundedFormula.realize_imp,
        realize_iff_toBoundedFormula φ, realize_iff_toBoundedFormula ψ]
  | _, .all φ, v, xs => by
      simp only [realize_all, toBoundedFormula, BoundedFormula.realize_all,
        realize_iff_toBoundedFormula φ]
  | _, .ex φ, v, xs => by
      simp only [realize_ex, toBoundedFormula, BoundedFormula.realize_ex,
        realize_iff_toBoundedFormula φ]

/-! ### Operations: Opening Quantifiers, Free Substitution, and Freshness -/

/-- Substitutes the outermost bound variable (index `0` in `Fin (d + 1)`) in a term with the
free term `t : L.Term α`, shifting remaining bound indices down by `1`. -/
@[expose] def openBoundTerm (t : L.Term α) {d : ℕ} (u : L.Term (α ⊕ Fin (d + 1))) :
    L.Term (α ⊕ Fin d) :=
  u.subst fun
    | .inl a => .var (.inl a)
    | .inr i => Fin.cases (t.relabel Sum.inl) (fun j => .var (.inr j)) i

@[simp]
theorem openBoundTerm_var_inl (t : L.Term α) {d : ℕ} (a : α) :
    openBoundTerm (d := d) t (.var (.inl a)) = .var (.inl a) := rfl

@[simp]
theorem openBoundTerm_var_inr_zero (t : L.Term α) {d : ℕ} :
    openBoundTerm (d := d) t (.var (.inr 0)) = t.relabel Sum.inl := rfl

@[simp]
theorem openBoundTerm_var_inr_succ (t : L.Term α) {d : ℕ} (j : Fin d) :
    openBoundTerm t (.var (.inr j.succ)) = .var (.inr j) := rfl

@[simp]
theorem openBoundTerm_func (t : L.Term α) {d l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin (d + 1))) :
    openBoundTerm t (.func f ts) = .func f (fun i => openBoundTerm t (ts i)) := rfl

/-- Substitutes the outermost bound variable in `φ : FOFormula L α (d + 1)` with `t`. -/
@[expose] def openBound (t : L.Term α) : ∀ {d : ℕ}, FOFormula L α (d + 1) → FOFormula L α d
  | _, .lit R ts => .lit R (fun i => openBoundTerm t (ts i))
  | _, .and φ ψ => .and (φ.openBound t) (ψ.openBound t)
  | _, .or φ ψ => .or (φ.openBound t) (ψ.openBound t)
  | _, .imp φ ψ => .imp (φ.openBound t) (ψ.openBound t)
  | _, .all φ => .all (φ.openBound t)
  | _, .ex φ => .ex (φ.openBound t)

@[simp]
theorem openBound_lit (t : L.Term α) {d l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin (d + 1))) :
    (FOFormula.lit R ts).openBound t = .lit R (fun i => openBoundTerm t (ts i)) := by
  simp [openBound]

@[simp]
theorem openBound_and (t : L.Term α) {d : ℕ} (φ ψ : FOFormula L α (d + 1)) :
    (FOFormula.and φ ψ).openBound t = .and (φ.openBound t) (ψ.openBound t) := by
  simp [openBound]

@[simp]
theorem openBound_or (t : L.Term α) {d : ℕ} (φ ψ : FOFormula L α (d + 1)) :
    (FOFormula.or φ ψ).openBound t = .or (φ.openBound t) (ψ.openBound t) := by
  simp [openBound]

@[simp]
theorem openBound_imp (t : L.Term α) {d : ℕ} (φ ψ : FOFormula L α (d + 1)) :
    (FOFormula.imp φ ψ).openBound t = .imp (φ.openBound t) (ψ.openBound t) := by
  simp [openBound]

@[simp]
theorem openBound_all (t : L.Term α) {d : ℕ} (φ : FOFormula L α (d + 2)) :
    (FOFormula.all φ).openBound t = .all (φ.openBound t) := by
  simp [openBound]

@[simp]
theorem openBound_ex (t : L.Term α) {d : ℕ} (φ : FOFormula L α (d + 2)) :
    (FOFormula.ex φ).openBound t = .ex (φ.openBound t) := by
  simp [openBound]

/-- Semantic evaluation of `openBoundTerm`. -/
theorem realize_openBoundTerm {M : Type*} [L.Structure M] {d : ℕ}
    (t : L.Term α) (u : L.Term (α ⊕ Fin (d + 1))) (v : α → M) (ys : Fin d → M) :
    (openBoundTerm t u).realize (Sum.elim v ys) =
      u.realize (Sum.elim v (Fin.cons (t.realize v) ys)) := by
  simp only [openBoundTerm, Term.realize_subst]
  congr 1
  funext x
  cases x with
  | inl a => rfl
  | inr i =>
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp

/-- Helper: `Fin.cons` commutes with `Fin.snoc`. -/
private theorem fin_cons_snoc {M : Type*} {d : ℕ} (a : M) (ys : Fin d → M) (x : M) :
    Fin.cons a (Fin.snoc (α := fun _ => M) ys x) =
      Fin.snoc (α := fun _ => M) (Fin.cons a ys) x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.snoc]
  · intro j
    simp only [Fin.cons_succ, Fin.snoc]
    by_cases hj : j.val < d
    · simp only [hj, Nat.add_lt_add_iff_right, dite_true, Fin.val_succ]
      rfl
    · simp [hj]

/-- Semantic realization of `openBound`: opening the outermost quantifier with `t` prepends
`t.realize v` to the bound-variable tuple. -/
theorem realize_openBound {M : Type*} [L.Structure M] :
    ∀ {d : ℕ} (t : L.Term α) (φ : FOFormula L α (d + 1)) (v : α → M) (ys : Fin d → M),
      (φ.openBound t).Realize v ys ↔ φ.Realize v (Fin.cons (t.realize v) ys)
  | _, t, .lit R ts, v, ys => by
      simp only [openBound, realize_lit, realize_openBoundTerm]
  | _, t, .and φ ψ, v, ys => by
      simp only [openBound, realize_and, realize_openBound t φ, realize_openBound t ψ]
  | _, t, .or φ ψ, v, ys => by
      simp only [openBound, realize_or, realize_openBound t φ, realize_openBound t ψ]
  | _, t, .imp φ ψ, v, ys => by
      simp only [openBound, realize_imp, realize_openBound t φ, realize_openBound t ψ]
  | _, t, .all φ, v, ys => by
      simp only [openBound, realize_all]
      refine forall_congr' fun x => ?_
      rw [realize_openBound t φ v (Fin.snoc ys x), fin_cons_snoc]
  | _, t, .ex φ, v, ys => by
      simp only [openBound, realize_ex]
      refine exists_congr fun x => ?_
      rw [realize_openBound t φ v (Fin.snoc ys x), fin_cons_snoc]

/-- Specialized realization of `openBound` at bound depth `0`. -/
theorem realize_openBound_zero {M : Type*} [L.Structure M]
    (t : L.Term α) (φ : FOFormula L α 1) (v : α → M) :
    (φ.openBound t).Realize v ![] ↔ φ.Realize v (Fin.snoc ![] (t.realize v)) := by
  rw [realize_openBound]
  have h : Fin.cons (t.realize v) (![] : Fin 0 → M) =
      Fin.snoc (α := fun _ => M) ![] (t.realize v) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [h]

/-- Capture-avoiding simultaneous substitution on free variables `α → L.Term β`. -/
@[expose] def substFreeTerm {β : Type*} (σ : α → L.Term β) {d : ℕ}
    (u : L.Term (α ⊕ Fin d)) : L.Term (β ⊕ Fin d) :=
  u.subst fun
    | .inl a => (σ a).relabel Sum.inl
    | .inr i => .var (.inr i)

/-- Applies free-variable substitution `σ : α → L.Term β` to a formula. -/
@[expose] def substFree {β : Type*} (σ : α → L.Term β) :
    ∀ {d : ℕ}, FOFormula L α d → FOFormula L β d
  | _, .lit R ts => .lit R (fun i => substFreeTerm σ (ts i))
  | _, .and φ ψ => .and (φ.substFree σ) (ψ.substFree σ)
  | _, .or φ ψ => .or (φ.substFree σ) (ψ.substFree σ)
  | _, .imp φ ψ => .imp (φ.substFree σ) (ψ.substFree σ)
  | _, .all φ => .all (φ.substFree σ)
  | _, .ex φ => .ex (φ.substFree σ)

@[simp]
theorem substFreeTerm_var_inl {β : Type*} {d : ℕ} (σ : α → L.Term β) (a : α) :
    substFreeTerm (d := d) σ (.var (.inl a)) = (σ a).relabel Sum.inl := rfl

@[simp]
theorem substFreeTerm_var_inr {β : Type*} {d : ℕ} (σ : α → L.Term β) (i : Fin d) :
    substFreeTerm σ (.var (.inr i)) = .var (.inr i) := rfl

@[simp]
theorem substFreeTerm_func {β : Type*} {d l : ℕ} (σ : α → L.Term β) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin d)) :
    substFreeTerm σ (.func f ts) = .func f (fun i => substFreeTerm σ (ts i)) := rfl

/-- `substFreeTerm` expressed via `Term.subst`. -/
theorem substFreeTerm_eq_subst {β : Type*} {d : ℕ} (σ : α → L.Term β) (u : L.Term (α ⊕ Fin d)) :
    substFreeTerm σ u =
      u.subst (fun | .inl a => (σ a).relabel Sum.inl | .inr i => .var (.inr i)) := rfl

@[simp]
theorem substFree_lit {β : Type*} {d l : ℕ} (σ : α → L.Term β) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin d)) :
    (FOFormula.lit R ts).substFree σ = .lit R (fun i => substFreeTerm σ (ts i)) := rfl

@[simp]
theorem substFree_and {β : Type*} {d : ℕ} (σ : α → L.Term β) (φ ψ : FOFormula L α d) :
    (FOFormula.and φ ψ).substFree σ = .and (φ.substFree σ) (ψ.substFree σ) := rfl

@[simp]
theorem substFree_or {β : Type*} {d : ℕ} (σ : α → L.Term β) (φ ψ : FOFormula L α d) :
    (FOFormula.or φ ψ).substFree σ = .or (φ.substFree σ) (ψ.substFree σ) := rfl

@[simp]
theorem substFree_imp {β : Type*} {d : ℕ} (σ : α → L.Term β) (φ ψ : FOFormula L α d) :
    (FOFormula.imp φ ψ).substFree σ = .imp (φ.substFree σ) (ψ.substFree σ) := rfl

@[simp]
theorem substFree_all {β : Type*} {d : ℕ} (σ : α → L.Term β) (φ : FOFormula L α (d + 1)) :
    (FOFormula.all φ).substFree σ = .all (φ.substFree σ) := rfl

@[simp]
theorem substFree_ex {β : Type*} {d : ℕ} (σ : α → L.Term β) (φ : FOFormula L α (d + 1)) :
    (FOFormula.ex φ).substFree σ = .ex (φ.substFree σ) := rfl

/-- Semantic realization of `substFreeTerm`. -/
theorem realize_substFreeTerm {M : Type*} [L.Structure M] {β : Type*} {d : ℕ}
    (σ : α → L.Term β) (u : L.Term (α ⊕ Fin d)) (v : β → M) (xs : Fin d → M) :
    (substFreeTerm σ u).realize (Sum.elim v xs) =
      u.realize (Sum.elim (fun a => (σ a).realize v) xs) := by
  simp only [substFreeTerm, Term.realize_subst]
  congr 1
  funext x
  cases x with
  | inl a => simp
  | inr i => rfl

/-- Semantic realization of `substFree`. -/
theorem realize_substFree {M : Type*} [L.Structure M] {β : Type*} :
    ∀ {d : ℕ} (σ : α → L.Term β) (φ : FOFormula L α d) (v : β → M) (xs : Fin d → M),
      (φ.substFree σ).Realize v xs ↔ φ.Realize (fun a => (σ a).realize v) xs
  | _, σ, .lit R ts, v, xs => by
      simp only [substFree, realize_lit, realize_substFreeTerm]
  | _, σ, .and φ ψ, v, xs => by
      simp only [substFree, realize_and, realize_substFree σ φ, realize_substFree σ ψ]
  | _, σ, .or φ ψ, v, xs => by
      simp only [substFree, realize_or, realize_substFree σ φ, realize_substFree σ ψ]
  | _, σ, .imp φ ψ, v, xs => by
      simp only [substFree, realize_imp, realize_substFree σ φ, realize_substFree σ ψ]
  | _, σ, .all φ, v, xs => by
      simp only [substFree, realize_all, realize_substFree σ φ]
  | _, σ, .ex φ, v, xs => by
      simp only [substFree, realize_ex, realize_substFree σ φ]

/-- Composition law for `substFreeTerm`. -/
theorem substFreeTerm_comp {β γ : Type*} {d : ℕ} (σ : α → L.Term β) (τ : β → L.Term γ)
    (u : L.Term (α ⊕ Fin d)) :
    substFreeTerm τ (substFreeTerm σ u) = substFreeTerm (fun a => (σ a).subst τ) u := by
  simp only [substFreeTerm, term_subst_comp]
  congr 1
  funext x
  cases x with
  | inl a =>
      dsimp only
      rw [term_relabel_eq_subst, term_subst_comp, term_relabel_eq_subst, term_subst_comp]
      congr 1
      funext b
      exact term_relabel_eq_subst Sum.inl (τ b)
  | inr i => rfl

/-- Composition law for `substFree`. -/
theorem substFree_comp {β γ : Type*} :
    ∀ {d : ℕ} (σ : α → L.Term β) (τ : β → L.Term γ) (φ : FOFormula L α d),
      (φ.substFree σ).substFree τ = φ.substFree (fun a => (σ a).subst τ)
  | _, σ, τ, .lit R ts => by
      simp only [substFree, substFreeTerm_comp]
  | _, σ, τ, .and φ ψ => by
      simp only [substFree, substFree_comp σ τ φ, substFree_comp σ τ ψ]
  | _, σ, τ, .or φ ψ => by
      simp only [substFree, substFree_comp σ τ φ, substFree_comp σ τ ψ]
  | _, σ, τ, .imp φ ψ => by
      simp only [substFree, substFree_comp σ τ φ, substFree_comp σ τ ψ]
  | _, σ, τ, .all φ => by
      simp only [substFree, substFree_comp σ τ φ]
  | _, σ, τ, .ex φ => by
      simp only [substFree, substFree_comp σ τ φ]

/-- Identity law for `substFreeTerm`. -/
theorem substFreeTerm_var {d : ℕ} (u : L.Term (α ⊕ Fin d)) :
    substFreeTerm Term.var u = u := by
  have hfn :
      (fun x : α ⊕ Fin d =>
        match x with
        | .inl a => (Term.var a : L.Term α).relabel Sum.inl
        | .inr i => Term.var (.inr i)) = Term.var := by
    funext x
    cases x <;> rfl
  simp only [substFreeTerm, hfn]
  exact term_subst_var u

/-- Identity law for `substFree`. -/
theorem substFree_var : ∀ {d : ℕ} (φ : FOFormula L α d), φ.substFree Term.var = φ
  | _, .lit R ts => by
      simp only [substFree, substFreeTerm_var]
  | _, .and φ ψ => by simp only [substFree, substFree_var φ, substFree_var ψ]
  | _, .or φ ψ => by simp only [substFree, substFree_var φ, substFree_var ψ]
  | _, .imp φ ψ => by simp only [substFree, substFree_var φ, substFree_var ψ]
  | _, .all φ => by simp only [substFree, substFree_var φ]
  | _, .ex φ => by simp only [substFree, substFree_var φ]

/-- `substFree` commutes with `openBound`. -/
theorem substFree_openBound {β : Type*} :
    ∀ {d : ℕ} (σ : α → L.Term β) (t : L.Term α) (φ : FOFormula L α (d + 1)),
      (φ.openBound t).substFree σ = (φ.substFree σ).openBound (t.subst σ)
  | _, σ, t, .lit R ts => by
      simp only [openBound, substFree]
      congr 1
      funext k
      simp only [substFreeTerm, openBoundTerm, term_subst_comp]
      congr 1
      funext x
      cases x with
      | inl a =>
          dsimp only
          rw [Term.subst, term_relabel_eq_subst, term_subst_comp]
          dsimp only
          exact (term_relabel_eq_subst Sum.inl (σ a)).trans rfl
      | inr i =>
          refine Fin.cases ?_ ?_ i
          · dsimp only [Fin.cases_zero]
            rw [term_relabel_eq_subst, term_subst_comp, term_relabel_eq_subst, term_subst_comp]
            congr 1
            funext a
            exact term_relabel_eq_subst Sum.inl (σ a)
          · intro j
            simp
  | _, σ, t, .and φ ψ => by
      simp only [openBound, substFree, substFree_openBound σ t φ, substFree_openBound σ t ψ]
  | _, σ, t, .or φ ψ => by
      simp only [openBound, substFree, substFree_openBound σ t φ, substFree_openBound σ t ψ]
  | _, σ, t, .imp φ ψ => by
      simp only [openBound, substFree, substFree_openBound σ t φ, substFree_openBound σ t ψ]
  | _, σ, t, .all φ => by
      simp only [openBound, substFree, substFree_openBound σ t φ]
  | _, σ, t, .ex φ => by
      simp only [openBound, substFree, substFree_openBound σ t φ]

/-- Lift a closed formula (`α = Empty`) into any free-variable type `α`. -/
@[expose] def openClosed {d : ℕ} (φ : FOFormula L Empty d) : FOFormula L α d :=
  φ.substFree Empty.elim

@[simp]
theorem openClosed_lit {d l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin d)) :
    ((FOFormula.lit R ts).openClosed : FOFormula L α d) =
      .lit R (fun i => substFreeTerm Empty.elim (ts i)) := rfl

@[simp]
theorem openClosed_and {d : ℕ} (φ ψ : FOFormula L Empty d) :
    ((FOFormula.and φ ψ).openClosed : FOFormula L α d) = .and φ.openClosed ψ.openClosed := rfl

@[simp]
theorem openClosed_or {d : ℕ} (φ ψ : FOFormula L Empty d) :
    ((FOFormula.or φ ψ).openClosed : FOFormula L α d) = .or φ.openClosed ψ.openClosed := rfl

@[simp]
theorem openClosed_imp {d : ℕ} (φ ψ : FOFormula L Empty d) :
    ((FOFormula.imp φ ψ).openClosed : FOFormula L α d) = .imp φ.openClosed ψ.openClosed := rfl

@[simp]
theorem openClosed_all {d : ℕ} (φ : FOFormula L Empty (d + 1)) :
    ((FOFormula.all φ).openClosed : FOFormula L α d) = .all φ.openClosed := rfl

@[simp]
theorem openClosed_ex {d : ℕ} (φ : FOFormula L Empty (d + 1)) :
    ((FOFormula.ex φ).openClosed : FOFormula L α d) = .ex φ.openClosed := rfl

/-- Semantic realization of `openClosed` is independent of the free-variable assignment. -/
theorem realize_openClosed {M : Type*} [L.Structure M] {d : ℕ}
    (φ : FOFormula L Empty d) (v : α → M) (xs : Fin d → M) :
    (φ.openClosed : FOFormula L α d).Realize v xs ↔ φ.Realize Empty.elim xs := by
  rw [openClosed, realize_substFree]
  have h : (fun a : Empty => (Empty.elim a : L.Term α).realize v) = Empty.elim := by
    funext a
    exact Empty.elim a
  rw [h]

/-- Substituting free variables into a lifted closed formula leaves it unchanged. -/
theorem substFree_openClosed {β : Type*} {d : ℕ} (σ : α → L.Term β)
    (φ : FOFormula L Empty d) :
    (φ.openClosed : FOFormula L α d).substFree σ = φ.openClosed := by
  rw [openClosed, substFree_comp, openClosed]
  congr 1
  funext a
  exact Empty.elim a

/-- Single free-variable substitution replacing free variable `x` by term `t`. -/
@[expose] def substSingleFree [DecidableEq α] (x : α) (t : L.Term α) {d : ℕ}
    (φ : FOFormula L α d) : FOFormula L α d :=
  φ.substFree (fun y => if y = x then t else .var y)

/-- Semantic realization of `substSingleFree`. -/
theorem realize_substSingleFree [DecidableEq α] {M : Type*} [L.Structure M] {d : ℕ}
    (x : α) (t : L.Term α) (φ : FOFormula L α d) (v : α → M) (xs : Fin d → M) :
    (substSingleFree x t φ).Realize v xs ↔ φ.Realize (Function.update v x (t.realize v)) xs := by
  rw [substSingleFree, realize_substFree]
  have hfn : (fun y => (if y = x then t else Term.var y).realize v) =
      Function.update v x (t.realize v) := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  rw [hfn]

/-- Computable occurrence check for free variable `a : α` in a term over `α ⊕ Fin d`. -/
@[expose] def freeOccursTerm [DecidableEq α] {d : ℕ} (a : α) : L.Term (α ⊕ Fin d) → Bool
  | .var (.inl b) => decide (b = a)
  | .var (.inr _) => false
  | .func (l := l) _ ts => (List.finRange l).any fun i => freeOccursTerm a (ts i)

@[simp]
theorem freeOccursTerm_var_inl [DecidableEq α] {d : ℕ} (a b : α) :
    freeOccursTerm (L := L) (d := d) a (.var (.inl b)) = decide (b = a) := rfl

@[simp]
theorem freeOccursTerm_var_inr [DecidableEq α] {d : ℕ} (a : α) (i : Fin d) :
    freeOccursTerm (L := L) a (.var (.inr i)) = false := rfl

@[simp]
theorem freeOccursTerm_func [DecidableEq α] {d l : ℕ} (a : α) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin d)) :
    freeOccursTerm a (.func f ts) =
      (List.finRange l).any (fun i => freeOccursTerm a (ts i)) := rfl

/-- Computable occurrence check for free variable `a : α` in `FOFormula L α d`. -/
@[expose] def freeOccurs [DecidableEq α] (a : α) : ∀ {d : ℕ}, FOFormula L α d → Bool
  | _, .lit (l := l) _ ts => (List.finRange l).any fun i => freeOccursTerm a (ts i)
  | _, .and φ ψ => φ.freeOccurs a || ψ.freeOccurs a
  | _, .or φ ψ => φ.freeOccurs a || ψ.freeOccurs a
  | _, .imp φ ψ => φ.freeOccurs a || ψ.freeOccurs a
  | _, .all φ => φ.freeOccurs a
  | _, .ex φ => φ.freeOccurs a

@[simp]
theorem freeOccurs_lit [DecidableEq α] {d l : ℕ} (a : α) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin d)) :
    (FOFormula.lit R ts).freeOccurs a =
      (List.finRange l).any (fun i => freeOccursTerm a (ts i)) := rfl

@[simp]
theorem freeOccurs_and [DecidableEq α] {d : ℕ} (a : α) (φ ψ : FOFormula L α d) :
    (FOFormula.and φ ψ).freeOccurs a = (φ.freeOccurs a || ψ.freeOccurs a) := rfl

@[simp]
theorem freeOccurs_or [DecidableEq α] {d : ℕ} (a : α) (φ ψ : FOFormula L α d) :
    (FOFormula.or φ ψ).freeOccurs a = (φ.freeOccurs a || ψ.freeOccurs a) := rfl

@[simp]
theorem freeOccurs_imp [DecidableEq α] {d : ℕ} (a : α) (φ ψ : FOFormula L α d) :
    (FOFormula.imp φ ψ).freeOccurs a = (φ.freeOccurs a || ψ.freeOccurs a) := rfl

@[simp]
theorem freeOccurs_all [DecidableEq α] {d : ℕ} (a : α) (φ : FOFormula L α (d + 1)) :
    (FOFormula.all φ).freeOccurs a = φ.freeOccurs a := rfl

@[simp]
theorem freeOccurs_ex [DecidableEq α] {d : ℕ} (a : α) (φ : FOFormula L α (d + 1)) :
    (FOFormula.ex φ).freeOccurs a = φ.freeOccurs a := rfl

/-- If `freeOccursTerm a u = false`, then modifying `v` at `a` does not change `u.realize`. -/
theorem realize_term_congr_of_freeOccursTerm_false [DecidableEq α] {M : Type*} [L.Structure M]
    {d : ℕ} {a : α} {u : L.Term (α ⊕ Fin d)} {v₁ v₂ : α → M} {xs : Fin d → M}
    (h : freeOccursTerm a u = false) (hv : ∀ b, b ≠ a → v₁ b = v₂ b) :
    u.realize (Sum.elim v₁ xs) = u.realize (Sum.elim v₂ xs) := by
  induction u with
  | var x =>
      cases x with
      | inl b =>
          simp only [freeOccursTerm, decide_eq_false_iff_not] at h
          exact hv b h
      | inr i => rfl
  | func f ts ih =>
      simp only [freeOccursTerm, List.any_eq_false] at h
      simp only [Term.realize_func]
      congr 1
      funext i
      exact ih i (by simpa using h i (List.mem_finRange i))

/-- Coincidence lemma: if `φ.freeOccurs a = false`, then `φ.Realize` is unaffected by
changing the assignment at `a`. -/
theorem realize_congr_of_freeOccurs_false [DecidableEq α] {M : Type*} [L.Structure M] :
    ∀ {d : ℕ} {a : α} {φ : FOFormula L α d} {v₁ v₂ : α → M} {xs : Fin d → M},
      φ.freeOccurs a = false → (∀ b, b ≠ a → v₁ b = v₂ b) →
        (φ.Realize v₁ xs ↔ φ.Realize v₂ xs)
  | _, a, .lit R ts, v₁, v₂, xs, h, hv => by
      simp only [freeOccurs, List.any_eq_false] at h
      have hts :
          (fun i => (ts i).realize (Sum.elim v₁ xs)) =
            (fun i => (ts i).realize (Sum.elim v₂ xs)) := by
        funext i
        exact realize_term_congr_of_freeOccursTerm_false
          (by simpa using h i (List.mem_finRange i)) hv
      simp only [realize_lit, hts]
  | _, a, .and φ ψ, v₁, v₂, xs, h, hv => by
      simp only [freeOccurs, Bool.or_eq_false_iff] at h
      exact and_congr (realize_congr_of_freeOccurs_false h.1 hv)
        (realize_congr_of_freeOccurs_false h.2 hv)
  | _, a, .or φ ψ, v₁, v₂, xs, h, hv => by
      simp only [freeOccurs, Bool.or_eq_false_iff] at h
      exact or_congr (realize_congr_of_freeOccurs_false h.1 hv)
        (realize_congr_of_freeOccurs_false h.2 hv)
  | _, a, .imp φ ψ, v₁, v₂, xs, h, hv => by
      simp only [freeOccurs, Bool.or_eq_false_iff] at h
      exact imp_congr (realize_congr_of_freeOccurs_false h.1 hv)
        (realize_congr_of_freeOccurs_false h.2 hv)
  | _, a, .all φ, v₁, v₂, xs, h, hv => by
      simp only [realize_all]
      exact forall_congr' fun x => realize_congr_of_freeOccurs_false h hv
  | _, a, .ex φ, v₁, v₂, xs, h, hv => by
      simp only [realize_ex]
      exact exists_congr fun x => realize_congr_of_freeOccurs_false h hv

/-- A lifted closed formula has no free occurrences of any variable. -/
theorem freeOccurs_openClosed [DecidableEq α] {d : ℕ} (a : α) (φ : FOFormula L Empty d) :
    (φ.openClosed : FOFormula L α d).freeOccurs a = false := by
  induction φ with
  | @lit d' _ R ts =>
      simp only [openClosed, substFree, freeOccurs, List.any_eq_false]
      intro i _
      suffices hterm : ∀ u : L.Term (Empty ⊕ Fin d'),
          freeOccursTerm a (substFreeTerm (Empty.elim : Empty → L.Term α) u) = false by
        simp [hterm (ts i)]
      intro u
      induction u with
      | var x =>
          cases x with
          | inl e => exact Empty.elim e
          | inr _ => rfl
      | func f us ih =>
          simp only [substFreeTerm, Term.subst, freeOccursTerm, List.any_eq_false]
          intro j _
          exact Bool.eq_false_iff.mp (ih j)
  | and φ ψ ih₁ ih₂ =>
      change (φ.openClosed.freeOccurs a || ψ.openClosed.freeOccurs a) = false
      simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
      change (φ.openClosed.freeOccurs a || ψ.openClosed.freeOccurs a) = false
      simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      change (φ.openClosed.freeOccurs a || ψ.openClosed.freeOccurs a) = false
      simp [ih₁, ih₂]
  | all _ ih => exact ih
  | ex _ ih => exact ih

end Semantics

end FOFormula

/-! ### Inductive Datatype Signatures and Theory Environments -/

/-- Peano-style inductive datatype signature (`Zero` and unary `S`) inside a first-order
language `L`. -/
@[ext] structure InductiveNatSig (L : Language.{u, v}) where
  /-- Base constructor constant (`Zero`). -/
  zero : L.Constants
  /-- Unary successor constructor (`S`). -/
  succ : L.Functions 1

namespace InductiveNatSig

variable {L : Language.{u, v}}

/-- The constant term `Zero` in `L.Term α`. -/
@[expose] def zeroTerm {α : Type*} (sig : InductiveNatSig L) : L.Term α :=
  sig.zero.term

/-- The successor application `S(t)` in `L.Term α`. -/
@[expose] def succTerm {α : Type*} (sig : InductiveNatSig L) (t : L.Term α) : L.Term α :=
  sig.succ.apply₁ t

/-- `zeroTerm` as a 0-ary `FirstOrder.Language.Term.func`. -/
theorem zeroTerm_eq_func {α : Type*} (sig : InductiveNatSig L) :
    (sig.zeroTerm : L.Term α) = .func sig.zero Fin.elim0 := rfl

/-- `succTerm` as a 1-ary `FirstOrder.Language.Term.func`. -/
theorem succTerm_eq_func {α : Type*} (sig : InductiveNatSig L) (t : L.Term α) :
    sig.succTerm t = .func sig.succ ![t] := rfl

/-- Relabeling variables leaves `zeroTerm` invariant. -/
theorem relabel_zeroTerm {α β : Type*} (sig : InductiveNatSig L) (f : α → β) :
    (sig.zeroTerm : L.Term α).relabel f = sig.zeroTerm := by
  rw [zeroTerm_eq_func, zeroTerm_eq_func, Term.relabel]
  congr 1; funext i; exact Fin.elim0 i

/-- Relabeling variables commutes with `succTerm`. -/
theorem relabel_succTerm {α β : Type*} (sig : InductiveNatSig L) (f : α → β) (t : L.Term α) :
    (sig.succTerm t).relabel f = sig.succTerm (t.relabel f) := by
  rw [succTerm_eq_func, succTerm_eq_func, Term.relabel]
  congr 1; funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl

/-- Term substitution leaves `zeroTerm` invariant. -/
theorem subst_zeroTerm {α β : Type*} (sig : InductiveNatSig L) (σ : α → L.Term β) :
    (sig.zeroTerm : L.Term α).subst σ = sig.zeroTerm := by
  rw [zeroTerm_eq_func, zeroTerm_eq_func, Term.subst]
  congr 1; funext i; exact Fin.elim0 i

/-- Term substitution commutes with `succTerm`. -/
theorem subst_succTerm {α β : Type*} (sig : InductiveNatSig L) (σ : α → L.Term β) (t : L.Term α) :
    (sig.succTerm t).subst σ = sig.succTerm (t.subst σ) := by
  rw [succTerm_eq_func, succTerm_eq_func, Term.subst]
  congr 1; funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl

/-- `succTerm` is injective. -/
theorem succTerm_injective {α : Type*} (sig : InductiveNatSig L) {t₁ t₂ : L.Term α}
    (h : sig.succTerm t₁ = sig.succTerm t₂) : t₁ = t₂ := by
  rw [succTerm_eq_func, succTerm_eq_func] at h
  injection h with _ _ hts
  simpa using congrFun hts 0

/-- `zeroTerm` is distinct from `succTerm t`. -/
theorem zeroTerm_ne_succTerm {α : Type*} (sig : InductiveNatSig L) (t : L.Term α) :
    (sig.zeroTerm : L.Term α) ≠ sig.succTerm t := by
  rw [zeroTerm_eq_func, succTerm_eq_func]
  intro h; cases h

/-- `zeroTerm` is distinct from any variable term. -/
theorem zeroTerm_ne_var {α : Type*} (sig : InductiveNatSig L) (a : α) :
    (sig.zeroTerm : L.Term α) ≠ .var a := by
  rw [zeroTerm_eq_func]
  intro h; cases h

/-- `succTerm t` is distinct from any variable term. -/
theorem succTerm_ne_var {α : Type*} (sig : InductiveNatSig L) (t : L.Term α) (a : α) :
    sig.succTerm t ≠ .var a := by
  rw [succTerm_eq_func]
  intro h; cases h

/-- Semantic induction principle for `(sig.zero, sig.succ)` on an `L`-structure `M`. -/
@[expose] def Model (M : Type*) [L.Structure M] (sig : InductiveNatSig L) : Prop :=
  ∀ P : M → Prop,
    P (Structure.funMap sig.zero ![]) →
    (∀ x : M, P x → P (Structure.funMap sig.succ ![x])) →
    ∀ x : M, P x

/-- Every element of an `InductiveNatSig.Model` is either `Zero` or `S(y)` for some `y`. -/
theorem cases_of_model {M : Type*} [L.Structure M] {sig : InductiveNatSig L}
    (h : sig.Model M) (x : M) :
    x = Structure.funMap sig.zero ![] ∨ ∃ y : M, x = Structure.funMap sig.succ ![y] :=
  h (fun z => z = Structure.funMap sig.zero ![] ∨ ∃ y : M, z = Structure.funMap sig.succ ![y])
    (Or.inl rfl) (fun y _ => Or.inr ⟨y, rfl⟩) x

end InductiveNatSig

/-- An inference rule schema `premises ⊢ conclusion` parametrized over schematic variables
`0, …, numVars - 1` (`main.tex:327, 497`). -/
structure RuleSchema (L : Language.{u, v}) where
  /-- Rule name (e.g. `"sum-zero"`, `"sum-s"`). -/
  name : String
  /-- Number of schematic metavariables `0, …, numVars - 1`. -/
  numVars : ℕ
  /-- List of premise formulas. -/
  premises : List (FOFormula L ℕ 0)
  /-- Conclusion formula. -/
  conclusion : FOFormula L ℕ 0

/-- Semantic soundness of a `RuleSchema` in an `L`-structure `M`. -/
@[expose] def RuleSchema.Sound {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (r : RuleSchema L) : Prop :=
  ∀ ρ : ℕ → M, (∀ p ∈ r.premises, p.Realize ρ ![]) → r.conclusion.Realize ρ ![]

/-- A named closed theorem available for citation in proofs (`main.tex:395, 498`). -/
structure NamedTheorem (L : Language.{u, v}) where
  /-- Theorem identifier (e.g. `"sum-zero-rhs"`, `"sum-s-rhs"`). -/
  name : String
  /-- Closed first-order statement. -/
  formula : FOFormula L Empty 0

/-- A theory environment containing rule schemas and named theorems. -/
structure TheoryEnv (L : Language.{u, v}) where
  /-- Inference rule schemas in scope. -/
  rules : List (RuleSchema L)
  /-- Named closed theorems in scope. -/
  theorems : List (NamedTheorem L)

/-- Semantic soundness of a `TheoryEnv` in an `L`-structure `M`. -/
@[expose] def TheoryEnv.Sound {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (env : TheoryEnv L) : Prop :=
  (∀ r ∈ env.rules, r.Sound M) ∧
    (∀ t ∈ env.theorems, t.formula.Realize (M := M) Empty.elim ![])

/-! ### First-Order Natural Deduction Calculus (`FONatDed`) -/

/-- First-order natural deduction derivations (`main.tex:280–283, 305–401`) over a theory
environment `env` and optional Peano inductive signature `ind`. -/
inductive FONatDed {L : Language.{u, v}} (env : TheoryEnv L)
    (ind : Option (InductiveNatSig L)) :
    List (FOFormula L ℕ 0) → FOFormula L ℕ 0 → Type (max u v) where
  /-- Assumption from the active context `Γ`. -/
  | ass {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 0} (h : φ ∈ Γ) :
      FONatDed env ind Γ φ
  /-- Recall of a named closed theorem in `env.theorems` (`by theorem ...`). -/
  | thm {Γ : List (FOFormula L ℕ 0)} {t : NamedTheorem L} (h : t ∈ env.theorems) :
      FONatDed env ind Γ t.formula.openClosed
  /-- Application of a rule schema in `env.rules` (`by rule ...`). -/
  | rule {Γ : List (FOFormula L ℕ 0)} {r : RuleSchema L} (hr : r ∈ env.rules)
      (inst : ℕ → L.Term ℕ)
      (hprems : ∀ p ∈ r.premises, FONatDed env ind Γ (p.substFree inst)) :
      FONatDed env ind Γ (r.conclusion.substFree inst)
  /-- Conjunction introduction (`∧-intro`). -/
  | andIntro {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind Γ φ → FONatDed env ind Γ ψ → FONatDed env ind Γ (.and φ ψ)
  /-- Left conjunction elimination (`∧-elim`). -/
  | andElimL {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind Γ (.and φ ψ) → FONatDed env ind Γ φ
  /-- Right conjunction elimination (`∧-elim`). -/
  | andElimR {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind Γ (.and φ ψ) → FONatDed env ind Γ ψ
  /-- Left disjunction introduction (`∨-intro`). -/
  | orIntroL {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind Γ φ → FONatDed env ind Γ (.or φ ψ)
  /-- Right disjunction introduction (`∨-intro`). -/
  | orIntroR {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind Γ ψ → FONatDed env ind Γ (.or φ ψ)
  /-- Disjunction elimination (`∨-elim`). -/
  | orElim {Γ : List (FOFormula L ℕ 0)} {φ ψ θ : FOFormula L ℕ 0} :
      FONatDed env ind Γ (.or φ ψ) →
      FONatDed env ind (φ :: Γ) θ →
      FONatDed env ind (ψ :: Γ) θ →
      FONatDed env ind Γ θ
  /-- Implication introduction (`⇒-intro`). -/
  | impIntro {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind (φ :: Γ) ψ → FONatDed env ind Γ (.imp φ ψ)
  /-- Implication elimination (`⇒-elim`). -/
  | impElim {Γ : List (FOFormula L ℕ 0)} {φ ψ : FOFormula L ℕ 0} :
      FONatDed env ind Γ (.imp φ ψ) → FONatDed env ind Γ φ → FONatDed env ind Γ ψ
  /-- Universal introduction (`∀-intro`, `for any c`) with freshness side conditions. -/
  | allIntro {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 1} (c : ℕ)
      (hcΓ : ∀ γ ∈ Γ, γ.freeOccurs c = false)
      (hcφ : (FOFormula.all φ).freeOccurs c = false) :
      FONatDed env ind Γ (φ.openBound (.var c)) → FONatDed env ind Γ (.all φ)
  /-- Universal elimination (`∀-elim`). -/
  | allElim {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 1} (t : L.Term ℕ) :
      FONatDed env ind Γ (.all φ) → FONatDed env ind Γ (φ.openBound t)
  /-- Existential introduction (`∃-intro`). -/
  | exIntro {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 1} (t : L.Term ℕ) :
      FONatDed env ind Γ (φ.openBound t) → FONatDed env ind Γ (.ex φ)
  /-- Existential elimination (`∃-elim`, `for some c`) with freshness side conditions. -/
  | exElim {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 1} {ψ : FOFormula L ℕ 0} (c : ℕ)
      (hcΓ : ∀ γ ∈ Γ, γ.freeOccurs c = false)
      (hcφ : (FOFormula.ex φ).freeOccurs c = false)
      (hcψ : ψ.freeOccurs c = false) :
      FONatDed env ind Γ (.ex φ) →
      FONatDed env ind (φ.openBound (.var c) :: Γ) ψ →
      FONatDed env ind Γ ψ
  /-- Structural induction on a Peano-style inductive signature (`by induction`). -/
  | natInd {Γ : List (FOFormula L ℕ 0)} {sig : InductiveNatSig L} (hsig : ind = some sig)
      {φ : FOFormula L ℕ 1} (m : ℕ)
      (hmΓ : ∀ γ ∈ Γ, γ.freeOccurs m = false)
      (hmφ : (FOFormula.all φ).freeOccurs m = false) :
      FONatDed env ind Γ (φ.openBound sig.zeroTerm) →
      FONatDed env ind (φ.openBound (.var m) :: Γ)
        (φ.openBound (sig.succTerm (.var m))) →
      FONatDed env ind Γ (.all φ)
  /-- Case analysis on a free variable `x` (`by case analysis on x`). -/
  | natCases {Γ : List (FOFormula L ℕ 0)} {sig : InductiveNatSig L} (hsig : ind = some sig)
      {ψ : FOFormula L ℕ 0} (x m : ℕ)
      (hmΓ : ∀ γ ∈ Γ, γ.freeOccurs m = false)
      (hmψ : ψ.freeOccurs m = false)
      (hxm : m ≠ x) :
      FONatDed env ind (Γ.map (FOFormula.substSingleFree x sig.zeroTerm))
        (FOFormula.substSingleFree x sig.zeroTerm ψ) →
      FONatDed env ind (Γ.map (FOFormula.substSingleFree x (sig.succTerm (.var m))))
        (FOFormula.substSingleFree x (sig.succTerm (.var m)) ψ) →
      FONatDed env ind Γ ψ

/-- Inference-system tag for first-order natural deduction `FONatDed`. -/
inductive FOND {L : Language.{u, v}} (_env : TheoryEnv L)
    (_ind : Option (InductiveNatSig L)) : Type where

/-- Registers `FONatDed` as an upstream `Cslib.Logic.InferenceSystem`. -/
instance instInferenceSystemFOND {L : Language.{u, v}} (env : TheoryEnv L)
    (ind : Option (InductiveNatSig L)) :
    InferenceSystem (FOND env ind) (List (FOFormula L ℕ 0) × FOFormula L ℕ 0) where
  derivation s := FONatDed env ind s.1 s.2

/-- Derived cut rule for `FONatDed`: from `Γ ⊢ φ` and `φ :: Γ ⊢ ψ`, derive `Γ ⊢ ψ`. -/
def FONatDed.cut {L : Language.{u, v}} {env : TheoryEnv L}
    {ind : Option (InductiveNatSig L)} {Γ : List (FOFormula L ℕ 0)}
    {φ ψ : FOFormula L ℕ 0} (d₁ : FONatDed env ind Γ φ)
    (d₂ : FONatDed env ind (φ :: Γ) ψ) : FONatDed env ind Γ ψ :=
  FONatDed.impElim (FONatDed.impIntro d₂) d₁

/-- Context-subset weakening for `FONatDed` (proof-irrelevant, via soundness/direct cut or
direct structural induction — here proved cleanly for `DerivableIn`). -/
theorem FONatDed.sound_derivation {L : Language.{u, v}} {env : TheoryEnv L}
    {ind : Option (InductiveNatSig L)} {M : Type*} [L.Structure M]
    (henv : env.Sound M)
    (hind : ∀ sig, ind = some sig → sig.Model M) :
    ∀ {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 0},
      FONatDed env ind Γ φ →
        ∀ v : ℕ → M, (∀ γ ∈ Γ, γ.Realize v ![]) → φ.Realize v ![]
  | _, _, .ass h, v, hΓ => hΓ _ h
  | _, _, .thm ht, v, _ => (FOFormula.realize_openClosed _ v ![]).mpr (henv.2 _ ht)
  | _, _, .rule hr inst hprems, v, hΓ => by
      rw [FOFormula.realize_substFree]
      refine henv.1 _ hr (fun n => (inst n).realize v) ?_
      intro p hp
      exact (FOFormula.realize_substFree inst p v ![]).mp
        (FONatDed.sound_derivation henv hind (hprems p hp) v hΓ)
  | _, _, .andIntro d₁ d₂, v, hΓ =>
      ⟨FONatDed.sound_derivation henv hind d₁ v hΓ,
        FONatDed.sound_derivation henv hind d₂ v hΓ⟩
  | _, _, .andElimL d, v, hΓ => (FONatDed.sound_derivation henv hind d v hΓ).1
  | _, _, .andElimR d, v, hΓ => (FONatDed.sound_derivation henv hind d v hΓ).2
  | _, _, .orIntroL d, v, hΓ => Or.inl (FONatDed.sound_derivation henv hind d v hΓ)
  | _, _, .orIntroR d, v, hΓ => Or.inr (FONatDed.sound_derivation henv hind d v hΓ)
  | _, _, .orElim d d₁ d₂, v, hΓ => by
      rcases FONatDed.sound_derivation henv hind d v hΓ with hφ | hψ
      · refine FONatDed.sound_derivation henv hind d₁ v ?_
        intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hmem
        · exact hφ
        · exact hΓ γ hmem
      · refine FONatDed.sound_derivation henv hind d₂ v ?_
        intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hmem
        · exact hψ
        · exact hΓ γ hmem
  | _, _, .impIntro d, v, hΓ => by
      intro hφ
      refine FONatDed.sound_derivation henv hind d v ?_
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hmem
      · exact hφ
      · exact hΓ γ hmem
  | _, _, .impElim d₁ d₂, v, hΓ =>
      FONatDed.sound_derivation henv hind d₁ v hΓ
        (FONatDed.sound_derivation henv hind d₂ v hΓ)
  | Γ, _, .allIntro (φ := φ) c hcΓ hcφ d, v, hΓ => by
      intro x
      let v' : ℕ → M := Function.update v c x
      have hΓ' : ∀ γ ∈ Γ, γ.Realize v' ![] := by
        intro γ hγ
        exact (FOFormula.realize_congr_of_freeOccurs_false (hcΓ γ hγ)
          (fun b hb => (Function.update_of_ne hb x v).symm)).mp (hΓ γ hγ)
      have hbody := FONatDed.sound_derivation henv hind d v' hΓ'
      rw [FOFormula.realize_openBound_zero] at hbody
      have hv'c : (Term.var c : L.Term ℕ).realize v' = x := by simp [v']
      rw [hv'c] at hbody
      exact (FOFormula.realize_congr_of_freeOccurs_false (φ := φ) hcφ
        (fun b hb => Function.update_of_ne hb x v)).mp hbody
  | _, _, .allElim t d, v, hΓ => by
      rw [FOFormula.realize_openBound_zero]
      exact FONatDed.sound_derivation henv hind d v hΓ (t.realize v)
  | _, _, .exIntro t d, v, hΓ => by
      refine ⟨t.realize v, ?_⟩
      exact (FOFormula.realize_openBound_zero t _ v).mp
        (FONatDed.sound_derivation henv hind d v hΓ)
  | Γ, ψ, .exElim (φ := φ) c hcΓ hcφ hcψ d₁ d₂, v, hΓ => by
      obtain ⟨x, hx⟩ := FONatDed.sound_derivation henv hind d₁ v hΓ
      let v' : ℕ → M := Function.update v c x
      have hx' : (φ.openBound (.var c)).Realize v' ![] := by
        rw [FOFormula.realize_openBound_zero]
        have hv'c : (Term.var c : L.Term ℕ).realize v' = x := by simp [v']
        rw [hv'c]
        exact (FOFormula.realize_congr_of_freeOccurs_false (φ := φ) hcφ
          (fun b hb => (Function.update_of_ne hb x v).symm)).mp hx
      have hψ' := FONatDed.sound_derivation henv hind d₂ v' (by
        intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hmem
        · exact hx'
        · exact (FOFormula.realize_congr_of_freeOccurs_false (hcΓ γ hmem)
            (fun b hb => (Function.update_of_ne hb x v).symm)).mp (hΓ γ hmem))
      exact (FOFormula.realize_congr_of_freeOccurs_false hcψ
        (fun b hb => Function.update_of_ne hb x v)).mp hψ'
  | Γ, _, .natInd (sig := sig) hsig (φ := φ) m hmΓ hmφ d₀ dₛ, v, hΓ => by
      have hmod := hind sig hsig
      refine hmod (fun x => φ.Realize v (Fin.snoc ![] x)) ?_ ?_
      · have h0 := FONatDed.sound_derivation henv hind d₀ v hΓ
        rw [FOFormula.realize_openBound_zero] at h0
        have hzero : (sig.zeroTerm : L.Term ℕ).realize v =
            Structure.funMap sig.zero ![] := by
          simp only [InductiveNatSig.zeroTerm, Constants.term, Term.realize_func]
          congr 1
          funext i
          exact Fin.elim0 i
        simpa [hzero] using h0
      · intro x hx
        let v' : ℕ → M := Function.update v m x
        have hih : (φ.openBound (.var m)).Realize v' ![] := by
          rw [FOFormula.realize_openBound_zero]
          have hv'm : (Term.var m : L.Term ℕ).realize v' = x := by simp [v']
          rw [hv'm]
          exact (FOFormula.realize_congr_of_freeOccurs_false (φ := φ) hmφ
            (fun b hb => (Function.update_of_ne hb x v).symm)).mp hx
        have hstep := FONatDed.sound_derivation henv hind dₛ v' (by
          intro γ hγ
          rcases List.mem_cons.mp hγ with rfl | hmem
          · exact hih
          · exact (FOFormula.realize_congr_of_freeOccurs_false (hmΓ γ hmem)
              (fun b hb => (Function.update_of_ne hb x v).symm)).mp (hΓ γ hmem))
        rw [FOFormula.realize_openBound_zero] at hstep
        have hsucc : (sig.succTerm (.var m) : L.Term ℕ).realize v' =
            Structure.funMap sig.succ ![x] := by
          simp [InductiveNatSig.succTerm, v']
        rw [hsucc] at hstep
        exact (FOFormula.realize_congr_of_freeOccurs_false (φ := φ) hmφ
          (fun b hb => Function.update_of_ne hb x v)).mp hstep
  | Γ, ψ, .natCases (sig := sig) hsig x m hmΓ hmψ hxm d₀ dₛ, v, hΓ => by
      have hmod := hind sig hsig
      rcases InductiveNatSig.cases_of_model hmod (v x) with hx0 | ⟨y, hxy⟩
      · have hzero : (sig.zeroTerm : L.Term ℕ).realize v =
            Structure.funMap sig.zero ![] := by
          simp only [InductiveNatSig.zeroTerm, Constants.term, Term.realize_func]
          congr 1
          funext i
          exact Fin.elim0 i
        have hupd : Function.update v x ((sig.zeroTerm : L.Term ℕ).realize v) = v := by
          funext b
          by_cases hb : b = x
          · subst hb
            simp [hzero, hx0]
          · simp [hb]
        have h0 := FONatDed.sound_derivation henv hind d₀ v (by
          intro γ' hγ'
          rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
          rw [FOFormula.realize_substSingleFree, hupd]
          exact hΓ γ hγ)
        rwa [FOFormula.realize_substSingleFree, hupd] at h0
      · let v' : ℕ → M := Function.update v m y
        have hsucc : (sig.succTerm (.var m) : L.Term ℕ).realize v' = v x := by
          simp [InductiveNatSig.succTerm, v', hxy]
        have hupd : Function.update v' x
            ((sig.succTerm (.var m) : L.Term ℕ).realize v') = v' := by
          funext b
          by_cases hb : b = x
          · subst hb
            simp [hsucc, v', Ne.symm hxm]
          · simp [hb]
        have hs := FONatDed.sound_derivation henv hind dₛ v' (by
          intro γ' hγ'
          rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
          rw [FOFormula.realize_substSingleFree, hupd]
          exact (FOFormula.realize_congr_of_freeOccurs_false (hmΓ γ hγ)
            (fun b hb => (Function.update_of_ne hb y v).symm)).mp (hΓ γ hγ))
        rw [FOFormula.realize_substSingleFree, hupd] at hs
        exact (FOFormula.realize_congr_of_freeOccurs_false hmψ
          (fun b hb => Function.update_of_ne hb y v)).mp hs

/-- **Semantic soundness of `FOND`**: every derivable sequent `Γ ⊢ φ` is semantically valid
in every sound `L`-structure `M` satisfying the optional inductive datatype principle. -/
theorem FONatDed.sound {L : Language.{u, v}} {env : TheoryEnv L}
    {ind : Option (InductiveNatSig L)} {M : Type*} [L.Structure M]
    (henv : env.Sound M)
    (hind : ∀ sig, ind = some sig → sig.Model M)
    {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 0}
    (hder : InferenceSystem.DerivableIn (FOND env ind) (Γ, φ)) :
    ∀ v : ℕ → M, (∀ γ ∈ Γ, γ.Realize v ![]) → φ.Realize v ![] :=
  FONatDed.sound_derivation henv hind (Classical.choice hder)

/-- **Soundness via Mathlib `BoundedFormula.Realize`**: every derivable sequent `Γ ⊢ φ` holds
in Mathlib's `FirstOrder.Language.BoundedFormula.Realize` semantics. -/
theorem FONatDed.sound_toBoundedFormula {L : Language.{u, v}} {env : TheoryEnv L}
    {ind : Option (InductiveNatSig L)} {M : Type*} [L.Structure M]
    (henv : env.Sound M)
    (hind : ∀ sig, ind = some sig → sig.Model M)
    {Γ : List (FOFormula L ℕ 0)} {φ : FOFormula L ℕ 0}
    (hder : InferenceSystem.DerivableIn (FOND env ind) (Γ, φ))
    (v : ℕ → M) (hΓ : ∀ γ ∈ Γ, γ.toBoundedFormula.Realize v ![]) :
    φ.toBoundedFormula.Realize v ![] := by
  refine (FOFormula.realize_iff_toBoundedFormula φ v ![]).mp ?_
  refine FONatDed.sound henv hind hder v ?_
  intro γ hγ
  exact (FOFormula.realize_iff_toBoundedFormula γ v ![]).mpr (hΓ γ hγ)

end Papers.arxiv_2409_13872
