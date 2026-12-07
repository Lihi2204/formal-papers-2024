module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "First-order Logic with
   Being a Thesis Modal Operator", arXiv:2406.16133, https://arxiv.org/abs/2406.16133. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Syntax of First-Order Logic with the Thesis Modal Operator

This module formalizes the syntax $\mathcal{L}(\forall, \BOX)$ of first-order logic with
identity and the modal thesis operator $\BOX$, together with $\forall\BOX$-free occurrences,
substitutability, $\forall\BOX$-free substitution, partial substitution for identity,
propositional tautology evaluation, and translation of the $\BOX$-free fragment into
`FirstOrder.Language.Formula`.

## Main declarations

- `Papers.arxiv_2406_16133.ModalFOFormula`: formulas of $\mathcal{L}(\forall, \BOX)$ built
  from atomic predicate applications, equality, negation, implication, universal quantification,
  and $\BOX$.
- `Papers.arxiv_2406_16133.ModalFOFormula.IsBoxFree`: predicate identifying $\BOX$-free
  formulas.
- `Papers.arxiv_2406_16133.ModalFOFormula.hasFreeOcc`, `occurs`, `IsSubstitutable`,
  `substFree`, `substFreeSim`: $\forall\BOX$-free variable occurrences, capture avoidance, and
  substitution.
- `Papers.arxiv_2406_16133.ModalFOFormula.IsPartialFreeSubst`: capture-free partial replacement
  for the identity schema.
- `Papers.arxiv_2406_16133.ModalFOFormula.toFOLFormula`: canonical translation of $\BOX$-free
  formulas into Mathlib's `FirstOrder.Language.Formula`.
- `Papers.arxiv_2406_16133.ModalFOFormula.IsClassicalTaut`: classical propositional tautology
  instantiations.

## Source correspondence

- `main.tex` (`arXiv:2406.16133v2`): Section 2 (language
  $\mathcal{L}(\forall, \BOX)$ and $\BOX$-free formulas) and Section 3 ($\forall\BOX$-bound/free
  occurrences and $\forall\BOX$-free substitution, lines 128–140). Verified under standard Lean
  axioms.

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

namespace Papers.arxiv_2406_16133

open FirstOrder

universe u v w

/-- Formulas of the first-order modal language $\mathcal{L}(\forall, \BOX)$ over relational
signature `L` and variable type `Var`. -/
inductive ModalFOFormula (L : FirstOrder.Language.{u, v}) (Var : Type w) :
    Type (max v w) where
  | rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) : ModalFOFormula L Var
  | equal (x y : Var) : ModalFOFormula L Var
  | neg (A : ModalFOFormula L Var) : ModalFOFormula L Var
  | imp (A B : ModalFOFormula L Var) : ModalFOFormula L Var
  | all (x : Var) (A : ModalFOFormula L Var) : ModalFOFormula L Var
  | box (A : ModalFOFormula L Var) : ModalFOFormula L Var

namespace ModalFOFormula

section Connectives

variable {L : FirstOrder.Language.{u, v}} {Var : Type w}

/-- The dual possibility (consistency) operator $\POS A := \neg \BOX \neg A$. -/
def dia (A : ModalFOFormula L Var) : ModalFOFormula L Var :=
  .neg (.box (.neg A))

/-- Definitional unfolding of `dia`. -/
theorem dia_def (A : ModalFOFormula L Var) : A.dia = .neg (.box (.neg A)) := rfl

/-- Existential quantification $\exists x A := \neg \forall x \neg A$. -/
def ex (x : Var) (A : ModalFOFormula L Var) : ModalFOFormula L Var :=
  .neg (.all x (.neg A))

/-- Definitional unfolding of `ex`. -/
theorem ex_def (x : Var) (A : ModalFOFormula L Var) : A.ex x = .neg (.all x (.neg A)) := rfl

/-- Disjunction $A \lor B := \neg A \to B$. -/
def or (A B : ModalFOFormula L Var) : ModalFOFormula L Var :=
  .imp (.neg A) B

/-- Definitional unfolding of `or`. -/
theorem or_def (A B : ModalFOFormula L Var) : A.or B = .imp (.neg A) B := rfl

/-- Conjunction $A \land B := \neg (A \to \neg B)$. -/
def and (A B : ModalFOFormula L Var) : ModalFOFormula L Var :=
  .neg (.imp A (.neg B))

/-- Definitional unfolding of `and`. -/
theorem and_def (A B : ModalFOFormula L Var) : A.and B = .neg (.imp A (.neg B)) := rfl

/-- Biconditional $A \leftrightarrow B := (A \to B) \land (B \to A)$. -/
def iff (A B : ModalFOFormula L Var) : ModalFOFormula L Var :=
  (A.imp B).and (B.imp A)

/-- Definitional unfolding of `iff`. -/
theorem iff_def (A B : ModalFOFormula L Var) :
    A.iff B = (A.imp B).and (B.imp A) := rfl

/-- Closed falsity formula $\exists x (x \neq x)$ parameterized by a witness variable `x₀`. -/
def botWith (x₀ : Var) : ModalFOFormula L Var :=
  .neg (.all x₀ (.equal x₀ x₀))

/-- Definitional unfolding of `botWith`. -/
theorem botWith_def (x₀ : Var) :
    (botWith x₀ : ModalFOFormula L Var) = .neg (.all x₀ (.equal x₀ x₀)) := rfl

/-- Closed truth formula $\neg \bot$ parameterized by `x₀`. -/
def topWith (x₀ : Var) : ModalFOFormula L Var :=
  .neg (botWith x₀)

/-- Definitional unfolding of `topWith`. -/
theorem topWith_def (x₀ : Var) :
    (topWith x₀ : ModalFOFormula L Var) = .neg (botWith x₀) := rfl

/-- Conjunction of a list of formulas, defaulting to `topWith x₀` on the empty list. -/
def conjList (x₀ : Var) : List (ModalFOFormula L Var) → ModalFOFormula L Var
  | [] => topWith x₀
  | A :: l => A.and (conjList x₀ l)

@[simp]
theorem conjList_nil (x₀ : Var) :
    (conjList x₀ [] : ModalFOFormula L Var) = topWith x₀ := rfl

@[simp]
theorem conjList_cons (x₀ : Var) (A : ModalFOFormula L Var) (l : List (ModalFOFormula L Var)) :
    conjList x₀ (A :: l) = A.and (conjList x₀ l) := rfl

/-- Disjunction of a list of formulas, defaulting to `botWith x₀` on the empty list. -/
def disjList (x₀ : Var) : List (ModalFOFormula L Var) → ModalFOFormula L Var
  | [] => botWith x₀
  | A :: l => A.or (disjList x₀ l)

@[simp]
theorem disjList_nil (x₀ : Var) :
    (disjList x₀ [] : ModalFOFormula L Var) = botWith x₀ := rfl

@[simp]
theorem disjList_cons (x₀ : Var) (A : ModalFOFormula L Var) (l : List (ModalFOFormula L Var)) :
    disjList x₀ (A :: l) = A.or (disjList x₀ l) := rfl

/-- Syntactic size of a formula, invariant under variable substitution. -/
def size : ModalFOFormula L Var → ℕ
  | .rel _ _ => 1
  | .equal _ _ => 1
  | .neg A => A.size + 1
  | .imp A B => A.size + B.size + 1
  | .all _ A => A.size + 1
  | .box A => A.size + 1

@[simp]
theorem size_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).size = 1 := rfl

@[simp]
theorem size_equal (x y : Var) : (ModalFOFormula.equal x y : ModalFOFormula L Var).size = 1 := rfl

@[simp]
theorem size_neg (A : ModalFOFormula L Var) : A.neg.size = A.size + 1 := rfl

@[simp]
theorem size_imp (A B : ModalFOFormula L Var) : (A.imp B).size = A.size + B.size + 1 := rfl

@[simp]
theorem size_all (x : Var) (A : ModalFOFormula L Var) : (A.all x).size = A.size + 1 := rfl

@[simp]
theorem size_box (A : ModalFOFormula L Var) : A.box.size = A.size + 1 := rfl

theorem size_pos (A : ModalFOFormula L Var) : 0 < A.size := by
  cases A <;> simp [size]

end Connectives

section BoxFreeAndOccurrences

variable {L : FirstOrder.Language.{u, v}} {Var : Type w}

/-- A formula is $\BOX$-free if it contains no occurrences of the modal operator $\BOX$. -/
def IsBoxFree : ModalFOFormula L Var → Prop
  | .rel _ _ => True
  | .equal _ _ => True
  | .neg A => IsBoxFree A
  | .imp A B => IsBoxFree A ∧ IsBoxFree B
  | .all _ A => IsBoxFree A
  | .box _ => False

@[simp]
theorem isBoxFree_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).IsBoxFree := trivial

@[simp]
theorem isBoxFree_equal (x y : Var) :
    (ModalFOFormula.equal x y : ModalFOFormula L Var).IsBoxFree := trivial

@[simp]
theorem isBoxFree_neg (A : ModalFOFormula L Var) : A.neg.IsBoxFree ↔ A.IsBoxFree := Iff.rfl

@[simp]
theorem isBoxFree_imp (A B : ModalFOFormula L Var) :
    (A.imp B).IsBoxFree ↔ A.IsBoxFree ∧ B.IsBoxFree := Iff.rfl

@[simp]
theorem isBoxFree_all (x : Var) (A : ModalFOFormula L Var) :
    (A.all x).IsBoxFree ↔ A.IsBoxFree := Iff.rfl

@[simp]
theorem isBoxFree_box (A : ModalFOFormula L Var) : ¬ A.box.IsBoxFree := id

@[simp]
theorem isBoxFree_or (A B : ModalFOFormula L Var) :
    (A.or B).IsBoxFree ↔ A.IsBoxFree ∧ B.IsBoxFree := by
  rw [or_def, isBoxFree_imp, isBoxFree_neg]

@[simp]
theorem isBoxFree_and (A B : ModalFOFormula L Var) :
    (A.and B).IsBoxFree ↔ A.IsBoxFree ∧ B.IsBoxFree := by
  rw [and_def, isBoxFree_neg, isBoxFree_imp, isBoxFree_neg]

@[simp]
theorem isBoxFree_ex (x : Var) (A : ModalFOFormula L Var) :
    (A.ex x).IsBoxFree ↔ A.IsBoxFree := by
  rw [ex_def, isBoxFree_neg, isBoxFree_all, isBoxFree_neg]

@[simp]
theorem isBoxFree_botWith (x₀ : Var) :
    (botWith x₀ : ModalFOFormula L Var).IsBoxFree := trivial

@[simp]
theorem isBoxFree_topWith (x₀ : Var) :
    (topWith x₀ : ModalFOFormula L Var).IsBoxFree := trivial

/-- `hasFreeOcc x A` holds iff `x` has a $\forall\BOX$-free occurrence in `A` (outside the scope of
quantifiers binding `x` and outside the scope of $\BOX$). -/
def hasFreeOcc (x : Var) : ModalFOFormula L Var → Prop
  | .rel _ xs => ∃ i, xs i = x
  | .equal a b => a = x ∨ b = x
  | .neg A => hasFreeOcc x A
  | .imp A B => hasFreeOcc x A ∨ hasFreeOcc x B
  | .all z A => z ≠ x ∧ hasFreeOcc x A
  | .box _ => False

@[simp]
theorem hasFreeOcc_rel (x : Var) {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).hasFreeOcc x ↔ ∃ i, xs i = x := Iff.rfl

@[simp]
theorem hasFreeOcc_equal (x a b : Var) :
    (ModalFOFormula.equal a b : ModalFOFormula L Var).hasFreeOcc x ↔ a = x ∨ b = x := Iff.rfl

@[simp]
theorem hasFreeOcc_neg (x : Var) (A : ModalFOFormula L Var) :
    A.neg.hasFreeOcc x ↔ A.hasFreeOcc x := Iff.rfl

@[simp]
theorem hasFreeOcc_imp (x : Var) (A B : ModalFOFormula L Var) :
    (A.imp B).hasFreeOcc x ↔ A.hasFreeOcc x ∨ B.hasFreeOcc x := Iff.rfl

@[simp]
theorem hasFreeOcc_all (x z : Var) (A : ModalFOFormula L Var) :
    (A.all z).hasFreeOcc x ↔ z ≠ x ∧ A.hasFreeOcc x := Iff.rfl

@[simp]
theorem hasFreeOcc_box (x : Var) (A : ModalFOFormula L Var) :
    ¬ A.box.hasFreeOcc x := id

@[simp]
theorem hasFreeOcc_dia (x : Var) (A : ModalFOFormula L Var) :
    ¬ A.dia.hasFreeOcc x := by
  rw [dia_def, hasFreeOcc_neg]; exact hasFreeOcc_box x A.neg

@[simp]
theorem hasFreeOcc_botWith (x x₀ : Var) :
    ¬ (botWith x₀ : ModalFOFormula L Var).hasFreeOcc x := by
  rw [botWith_def, hasFreeOcc_neg, hasFreeOcc_all, hasFreeOcc_equal]
  intro ⟨hne, h⟩; cases h <;> exact hne ‹_›

@[simp]
theorem hasFreeOcc_topWith (x x₀ : Var) :
    ¬ (topWith x₀ : ModalFOFormula L Var).hasFreeOcc x := by
  rw [topWith_def, hasFreeOcc_neg]; exact hasFreeOcc_botWith x x₀

/-- `occurs x A` holds iff `x` occurs anywhere in `A` (free, bound, or inside $\BOX$). -/
def occurs (x : Var) : ModalFOFormula L Var → Prop
  | .rel _ xs => ∃ i, xs i = x
  | .equal a b => a = x ∨ b = x
  | .neg A => occurs x A
  | .imp A B => occurs x A ∨ occurs x B
  | .all z A => z = x ∨ occurs x A
  | .box A => occurs x A

@[simp]
theorem occurs_rel (x : Var) {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).occurs x ↔ ∃ i, xs i = x := Iff.rfl

@[simp]
theorem occurs_equal (x a b : Var) :
    (ModalFOFormula.equal a b : ModalFOFormula L Var).occurs x ↔ a = x ∨ b = x := Iff.rfl

@[simp]
theorem occurs_neg (x : Var) (A : ModalFOFormula L Var) :
    A.neg.occurs x ↔ A.occurs x := Iff.rfl

@[simp]
theorem occurs_imp (x : Var) (A B : ModalFOFormula L Var) :
    (A.imp B).occurs x ↔ A.occurs x ∨ B.occurs x := Iff.rfl

@[simp]
theorem occurs_all (x z : Var) (A : ModalFOFormula L Var) :
    (A.all z).occurs x ↔ z = x ∨ A.occurs x := Iff.rfl

@[simp]
theorem occurs_box (x : Var) (A : ModalFOFormula L Var) :
    A.box.occurs x ↔ A.occurs x := Iff.rfl

theorem occurs_of_hasFreeOcc {x : Var} {A : ModalFOFormula L Var} (h : A.hasFreeOcc x) :
    A.occurs x := by
  induction A with
  | rel R xs => exact h
  | equal a b => exact h
  | neg A ih => exact ih h
  | imp A B ihA ihB => exact h.elim (fun h1 ↦ Or.inl (ihA h1)) (fun h2 ↦ Or.inr (ihB h2))
  | all z A ih => exact Or.inr (ih h.2)
  | box A _ => exact h.elim

/-- Finite set of all variables occurring in `A`. -/
noncomputable def allVars (A : ModalFOFormula L Var) : Finset Var :=
  let : DecidableEq Var := Classical.decEq Var
  match A with
  | .rel _ xs => Finset.univ.image xs
  | .equal a b => {a, b}
  | .neg A => A.allVars
  | .imp A B => A.allVars ∪ B.allVars
  | .all z A => insert z A.allVars
  | .box A => A.allVars

@[simp]
theorem mem_allVars_iff (x : Var) (A : ModalFOFormula L Var) :
    x ∈ A.allVars ↔ A.occurs x := by
  classical
  induction A with
  | rel R xs => simp [allVars]
  | equal a b => simp [allVars, eq_comm]
  | neg A ih => exact ih
  | imp A B ihA ihB => simp [allVars, ihA, ihB]
  | all z A ih => simp [allVars, ih, eq_comm]
  | box A ih => exact ih

/-- Finite set of $\forall\BOX$-free variables of `A`. -/
noncomputable def freeVars (A : ModalFOFormula L Var) : Finset Var :=
  let : DecidableEq Var := Classical.decEq Var
  match A with
  | .rel _ xs => Finset.univ.image xs
  | .equal a b => {a, b}
  | .neg A => A.freeVars
  | .imp A B => A.freeVars ∪ B.freeVars
  | .all z A => A.freeVars.erase z
  | .box _ => ∅

@[simp]
theorem mem_freeVars_iff (x : Var) (A : ModalFOFormula L Var) :
    x ∈ A.freeVars ↔ A.hasFreeOcc x := by
  classical
  induction A with
  | rel R xs => simp [freeVars]
  | equal a b => simp [freeVars, eq_comm]
  | neg A ih => exact ih
  | imp A B ihA ihB => simp [freeVars, ihA, ihB]
  | all z A ih => simp [freeVars, ih, ne_comm]
  | box _ => simp [freeVars]

end BoxFreeAndOccurrences

section Substitution

variable {L : FirstOrder.Language.{u, v}} {Var : Type w}

/-- `IsSubstitutable y x A` holds iff replacing every $\forall\BOX$-free occurrence of `x` in `A`
by `y` does not capture `y` under any quantifier. -/
def IsSubstitutable (y x : Var) : ModalFOFormula L Var → Prop
  | .rel _ _ => True
  | .equal _ _ => True
  | .neg A => IsSubstitutable y x A
  | .imp A B => IsSubstitutable y x A ∧ IsSubstitutable y x B
  | .all z A => z ≠ x → hasFreeOcc x A → z ≠ y ∧ IsSubstitutable y x A
  | .box _ => True

@[simp]
theorem isSubstitutable_rel (y x : Var) {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).IsSubstitutable y x := trivial

@[simp]
theorem isSubstitutable_equal (y x a b : Var) :
    (ModalFOFormula.equal a b : ModalFOFormula L Var).IsSubstitutable y x := trivial

@[simp]
theorem isSubstitutable_neg (y x : Var) (A : ModalFOFormula L Var) :
    A.neg.IsSubstitutable y x ↔ A.IsSubstitutable y x := Iff.rfl

@[simp]
theorem isSubstitutable_imp (y x : Var) (A B : ModalFOFormula L Var) :
    (A.imp B).IsSubstitutable y x ↔ A.IsSubstitutable y x ∧ B.IsSubstitutable y x := Iff.rfl

@[simp]
theorem isSubstitutable_all (y x z : Var) (A : ModalFOFormula L Var) :
    (A.all z).IsSubstitutable y x ↔
      (z ≠ x → A.hasFreeOcc x → z ≠ y ∧ A.IsSubstitutable y x) := Iff.rfl

@[simp]
theorem isSubstitutable_box (y x : Var) (A : ModalFOFormula L Var) :
    A.box.IsSubstitutable y x := trivial

theorem isSubstitutable_self (x : Var) (A : ModalFOFormula L Var) : A.IsSubstitutable x x := by
  induction A with
  | rel _ _ => trivial
  | equal _ _ => trivial
  | neg _ ih => exact ih
  | imp _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | all z _ ih => intro hzx _; exact ⟨hzx, ih⟩
  | box _ => trivial

theorem isSubstitutable_of_not_occurs {y x : Var} {A : ModalFOFormula L Var}
    (hy : ¬ A.occurs y) : A.IsSubstitutable y x := by
  induction A with
  | rel _ _ => trivial
  | equal _ _ => trivial
  | neg _ ih => exact ih hy
  | imp _ _ ihA ihB => exact ⟨ihA fun h ↦ hy (Or.inl h), ihB fun h ↦ hy (Or.inr h)⟩
  | all z A ih =>
    intro _ _
    exact ⟨fun h ↦ hy (Or.inl h), ih fun h ↦ hy (Or.inr h)⟩
  | box _ => trivial

theorem isSubstitutable_of_not_hasFreeOcc {y x : Var} {A : ModalFOFormula L Var}
    (hx : ¬ A.hasFreeOcc x) : A.IsSubstitutable y x := by
  induction A with
  | rel _ _ => trivial
  | equal _ _ => trivial
  | neg _ ih => exact ih hx
  | imp _ _ ihA ihB => exact ⟨ihA fun h ↦ hx (Or.inl h), ihB fun h ↦ hx (Or.inr h)⟩
  | all z A ih =>
    intro hzx hocc
    exact False.elim (hx ⟨hzx, hocc⟩)
  | box _ => trivial

/-- Simultaneous $\forall\BOX$-free substitution along `σ : Var → Var`. Variables inside quantifiers
and inside $\BOX$ are not replaced. -/
noncomputable def substFreeSim (σ : Var → Var) :
    ModalFOFormula L Var → ModalFOFormula L Var
  | .rel R xs => .rel R (σ ∘ xs)
  | .equal a b => .equal (σ a) (σ b)
  | .neg A => .neg (substFreeSim σ A)
  | .imp A B => .imp (substFreeSim σ A) (substFreeSim σ B)
  | .all z A =>
      let : DecidableEq Var := Classical.decEq Var
      .all z (substFreeSim (fun w ↦ if w = z then z else σ w) A)
  | .box A => .box A

/-- Single-variable $\forall\BOX$-free substitution $A(y/x)$ replacing all $\forall\BOX$-free
occurrences of `x` in `A` by `y`. -/
noncomputable def substFree (y x : Var) (A : ModalFOFormula L Var) : ModalFOFormula L Var :=
  let : DecidableEq Var := Classical.decEq Var
  match A with
  | .rel R xs => .rel R (fun i ↦ if xs i = x then y else xs i)
  | .equal a b => .equal (if a = x then y else a) (if b = x then y else b)
  | .neg A => .neg (substFree y x A)
  | .imp A B => .imp (substFree y x A) (substFree y x B)
  | .all z A => if z = x then .all z A else .all z (substFree y x A)
  | .box A => .box A

@[simp]
theorem substFree_rel (y x : Var) {n : ℕ} (R : L.Relations n) (xs : Fin n → Var) :
    (ModalFOFormula.rel R xs).substFree y x =
      let : DecidableEq Var := Classical.decEq Var
      .rel R (fun i ↦ if xs i = x then y else xs i) := rfl

@[simp]
theorem substFree_equal (y x a b : Var) :
    (ModalFOFormula.equal a b : ModalFOFormula L Var).substFree y x =
      let : DecidableEq Var := Classical.decEq Var
      .equal (if a = x then y else a) (if b = x then y else b) := rfl

@[simp]
theorem substFree_neg (y x : Var) (A : ModalFOFormula L Var) :
    A.neg.substFree y x = (A.substFree y x).neg := rfl

@[simp]
theorem substFree_imp (y x : Var) (A B : ModalFOFormula L Var) :
    (A.imp B).substFree y x = (A.substFree y x).imp (B.substFree y x) := rfl

theorem substFree_all_of_eq (y x : Var) (A : ModalFOFormula L Var) :
    (A.all x).substFree y x = A.all x := by
  classical
  change (let : DecidableEq Var := Classical.decEq Var
    if x = x then A.all x else .all x (A.substFree y x)) = A.all x
  simp

theorem substFree_all_of_ne {y x z : Var} (hzx : z ≠ x) (A : ModalFOFormula L Var) :
    (A.all z).substFree y x = (A.substFree y x).all z := by
  classical
  change (let : DecidableEq Var := Classical.decEq Var
    if z = x then A.all z else .all z (A.substFree y x)) = (A.substFree y x).all z
  simp [hzx]

@[simp]
theorem substFree_box (y x : Var) (A : ModalFOFormula L Var) :
    A.box.substFree y x = A.box := rfl

@[simp]
theorem size_substFree (y x : Var) (A : ModalFOFormula L Var) :
    (A.substFree y x).size = A.size := by
  classical
  induction A with
  | rel _ _ => rfl
  | equal _ _ => rfl
  | neg _ ih => simp [ih]
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | all z A ih =>
    by_cases h : z = x
    · subst h; rw [substFree_all_of_eq]
    · rw [substFree_all_of_ne h]; simp [ih]
  | box _ => rfl

@[simp]
theorem isBoxFree_substFree (y x : Var) (A : ModalFOFormula L Var) :
    (A.substFree y x).IsBoxFree ↔ A.IsBoxFree := by
  classical
  induction A with
  | rel _ _ => rfl
  | equal _ _ => rfl
  | neg _ ih => exact ih
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | all z A ih =>
    by_cases h : z = x
    · subst h; rw [substFree_all_of_eq]
    · rw [substFree_all_of_ne h]; exact ih
  | box _ => rfl

theorem substFree_self (x : Var) (A : ModalFOFormula L Var) : A.substFree x x = A := by
  classical
  induction A with
  | rel R xs =>
    rw [substFree_rel]; dsimp only []; congr 1; funext i; split_ifs with h <;> simp [h]
  | equal a b =>
    rw [substFree_equal]; dsimp only []; congr 1 <;> split_ifs with h <;> simp [h]
  | neg A ih => rw [substFree_neg, ih]
  | imp A B ihA ihB => rw [substFree_imp, ihA, ihB]
  | all z A ih =>
    by_cases h : z = x
    · subst h; rw [substFree_all_of_eq]
    · rw [substFree_all_of_ne h, ih]
  | box A => rw [substFree_box]

theorem substFree_of_not_hasFreeOcc {y x : Var} {A : ModalFOFormula L Var}
    (hx : ¬ A.hasFreeOcc x) : A.substFree y x = A := by
  classical
  induction A with
  | rel R xs =>
    rw [substFree_rel]; dsimp only []; congr 1; funext i
    have hi : xs i ≠ x := fun h ↦ hx ⟨i, h⟩
    simp [hi]
  | equal a b =>
    rw [substFree_equal]; dsimp only []
    have ha : a ≠ x := fun h ↦ hx (Or.inl h)
    have hb : b ≠ x := fun h ↦ hx (Or.inr h)
    simp [ha, hb]
  | neg A ih => rw [substFree_neg, ih hx]
  | imp A B ihA ihB =>
    rw [substFree_imp, ihA fun h ↦ hx (Or.inl h), ihB fun h ↦ hx (Or.inr h)]
  | all z A ih =>
    by_cases h : z = x
    · subst h; rw [substFree_all_of_eq]
    · rw [substFree_all_of_ne h, ih fun hocc ↦ hx ⟨h, hocc⟩]
  | box A => rw [substFree_box]

theorem substFree_cancel {y x : Var} {A : ModalFOFormula L Var} (hy : ¬ A.occurs y) :
    (A.substFree y x).substFree x y = A := by
  classical
  induction A with
  | rel R xs =>
    rw [substFree_rel, substFree_rel]; dsimp only []; congr 1; funext i
    have hne : xs i ≠ y := fun h ↦ hy ⟨i, h⟩
    split_ifs with h1 h2 <;> simp_all
  | equal a b =>
    rw [substFree_equal, substFree_equal]; dsimp only []
    have ha : a ≠ y := fun h ↦ hy (Or.inl h)
    have hb : b ≠ y := fun h ↦ hy (Or.inr h)
    congr 1 <;> split_ifs <;> simp_all
  | neg A ih => rw [substFree_neg, substFree_neg, ih hy]
  | imp A B ihA ihB =>
    rw [substFree_imp, substFree_imp, ihA fun h ↦ hy (Or.inl h), ihB fun h ↦ hy (Or.inr h)]
  | all z A ih =>
    have hzy : z ≠ y := fun h ↦ hy (Or.inl h)
    have hyA : ¬ A.occurs y := fun h ↦ hy (Or.inr h)
    by_cases h : z = x
    · subst h
      rw [substFree_all_of_eq, substFree_all_of_ne hzy, substFree_of_not_hasFreeOcc]
      exact fun hocc ↦ hyA (occurs_of_hasFreeOcc hocc)
    · rw [substFree_all_of_ne h, substFree_all_of_ne hzy, ih hyA]
  | box A => rw [substFree_box, substFree_box]

theorem isSubstitutable_cancel {y x : Var} {A : ModalFOFormula L Var} (hy : ¬ A.occurs y) :
    (A.substFree y x).IsSubstitutable x y := by
  classical
  induction A with
  | rel _ _ => simp
  | equal _ _ => simp
  | neg A ih => exact ih hy
  | imp A B ihA ihB => exact ⟨ihA fun h ↦ hy (Or.inl h), ihB fun h ↦ hy (Or.inr h)⟩
  | all z A ih =>
    have hzy : z ≠ y := fun h ↦ hy (Or.inl h)
    have hyA : ¬ A.occurs y := fun h ↦ hy (Or.inr h)
    by_cases h : z = x
    · subst h; rw [substFree_all_of_eq]
      intro _ hocc
      exact False.elim (hyA (occurs_of_hasFreeOcc hocc))
    · rw [substFree_all_of_ne h]; intro _ _
      exact ⟨h, ih hyA⟩
  | box _ => simp

theorem not_hasFreeOcc_substFree_of_ne {y x : Var} (hyx : y ≠ x) (A : ModalFOFormula L Var) :
    ¬ (A.substFree y x).hasFreeOcc x := by
  classical
  induction A with
  | rel R xs =>
    rw [substFree_rel, hasFreeOcc_rel]
    rintro ⟨i, hi⟩
    split_ifs at hi
    · exact hyx hi
    · contradiction
  | equal a b =>
    rw [substFree_equal, hasFreeOcc_equal]
    rintro (h | h) <;> split_ifs at h <;> first | exact hyx h | contradiction
  | neg A ih => exact ih
  | imp A B ihA ihB =>
    rw [substFree_imp, hasFreeOcc_imp]
    exact fun h ↦ h.elim ihA ihB
  | all z A ih =>
    by_cases h : z = x
    · subst h; rw [substFree_all_of_eq, hasFreeOcc_all]; exact fun ⟨hne, _⟩ ↦ hne rfl
    · rw [substFree_all_of_ne h, hasFreeOcc_all]; exact fun ⟨_, hocc⟩ ↦ ih hocc
  | box A => rw [substFree_box]; exact hasFreeOcc_box x A

theorem not_occurs_substFree_of_ne {y x z : Var} (hyz : y ≠ z) (hxz : x ≠ z)
    {A : ModalFOFormula L Var} (hz : ¬ A.occurs z) : ¬ (A.substFree y x).occurs z := by
  classical
  induction A with
  | rel R xs =>
    rw [substFree_rel, occurs_rel]; rintro ⟨i, hi⟩
    split_ifs at hi
    · exact hyz hi
    · exact hz ⟨i, hi⟩
  | equal a b =>
    rw [substFree_equal, occurs_equal]; rintro (h | h) <;> split_ifs at h
    · exact hyz h
    · exact hz (Or.inl h)
    · exact hyz h
    · exact hz (Or.inr h)
  | neg A ih => exact ih hz
  | imp A B ihA ihB =>
    rw [substFree_imp, occurs_imp]
    exact fun h ↦ h.elim (ihA fun h' ↦ hz (Or.inl h')) (ihB fun h' ↦ hz (Or.inr h'))
  | all w A ih =>
    have hwz : w ≠ z := fun h ↦ hz (Or.inl h)
    have hzA : ¬ A.occurs z := fun h ↦ hz (Or.inr h)
    by_cases h : w = x
    · subst h; rw [substFree_all_of_eq, occurs_all]
      exact fun h' ↦ h'.elim (fun h1 ↦ hxz h1) hzA
    · rw [substFree_all_of_ne h, occurs_all]
      exact fun h' ↦ h'.elim hwz (ih hzA)
  | box A => exact hz

/-- Partial capture-free substitution $A(y // x)$ replacing zero or more $\forall$-free
occurrences of `x` by `y` (used for the identity substitution axiom `(=)`). -/
inductive IsPartialFreeSubst (x y : Var) :
    ModalFOFormula L Var → ModalFOFormula L Var → Prop
  | refl (A : ModalFOFormula L Var) : IsPartialFreeSubst x y A A
  | rel {n : ℕ} (R : L.Relations n) (xs ys : Fin n → Var) :
      (∀ i, ys i = xs i ∨ (xs i = x ∧ ys i = y)) →
      IsPartialFreeSubst x y (.rel R xs) (.rel R ys)
  | equal (a b a' b' : Var) :
      (a' = a ∨ (a = x ∧ a' = y)) →
      (b' = b ∨ (b = x ∧ b' = y)) →
      IsPartialFreeSubst x y (.equal a b) (.equal a' b')
  | neg {A A' : ModalFOFormula L Var} :
      IsPartialFreeSubst x y A A' → IsPartialFreeSubst x y (.neg A) (.neg A')
  | imp {A B A' B' : ModalFOFormula L Var} :
      IsPartialFreeSubst x y A A' → IsPartialFreeSubst x y B B' →
      IsPartialFreeSubst x y (.imp A B) (.imp A' B')
  | all {z : Var} {A A' : ModalFOFormula L Var} :
      z ≠ x → z ≠ y → IsPartialFreeSubst x y A A' →
      IsPartialFreeSubst x y (.all z A) (.all z A')

theorem IsPartialFreeSubst.isBoxFree {x y : Var} {A A' : ModalFOFormula L Var}
    (hsub : IsPartialFreeSubst x y A A') (hbf : A.IsBoxFree) : A'.IsBoxFree := by
  induction hsub with
  | refl _ => exact hbf
  | rel _ _ _ _ => trivial
  | equal _ _ _ _ _ _ => trivial
  | neg _ ih => exact ih hbf
  | imp _ _ ih1 ih2 => exact ⟨ih1 hbf.1, ih2 hbf.2⟩
  | all _ _ _ ih => exact ih hbf

theorem substFree_cancel_of_not_hasFreeOcc {y x : Var} {A : ModalFOFormula L Var}
    (hy : ¬ A.hasFreeOcc y) (hsub : A.IsSubstitutable y x) :
    (A.substFree y x).IsSubstitutable x y ∧ (A.substFree y x).substFree x y = A := by
  classical
  induction A with
  | rel R xs =>
    refine ⟨trivial, ?_⟩
    rw [substFree_rel, substFree_rel]; dsimp only []; congr 1; funext i
    have hne : xs i ≠ y := fun h ↦ hy ⟨i, h⟩
    split_ifs <;> simp_all
  | equal a b =>
    refine ⟨trivial, ?_⟩
    rw [substFree_equal, substFree_equal]; dsimp only []
    have ha : a ≠ y := fun h ↦ hy (Or.inl h)
    have hb : b ≠ y := fun h ↦ hy (Or.inr h)
    congr 1 <;> split_ifs <;> simp_all
  | neg A ih =>
    obtain ⟨h1, h2⟩ := ih hy hsub
    exact ⟨h1, by rw [substFree_neg, substFree_neg, h2]⟩
  | imp A B ih1 ih2 =>
    obtain ⟨h1a, h2a⟩ := ih1 (fun h ↦ hy (Or.inl h)) hsub.1
    obtain ⟨h1b, h2b⟩ := ih2 (fun h ↦ hy (Or.inr h)) hsub.2
    exact ⟨⟨h1a, h1b⟩, by rw [substFree_imp, substFree_imp, h2a, h2b]⟩
  | all z A ih =>
    by_cases hzx : z = x
    · subst hzx
      rw [substFree_all_of_eq]
      by_cases hxy : z = y
      · subst hxy
        exact ⟨isSubstitutable_self z (A.all z), substFree_self z (A.all z)⟩
      · have hyA : ¬ A.hasFreeOcc y := fun h ↦ hy ⟨hxy, h⟩
        have hno : ¬ (A.all z).hasFreeOcc y := fun ⟨_, h⟩ ↦ hyA h
        exact ⟨isSubstitutable_of_not_hasFreeOcc hno, substFree_of_not_hasFreeOcc hno⟩
    · by_cases hx : A.hasFreeOcc x
      · obtain ⟨hzy, hsubA⟩ := hsub hzx hx
        have hyA : ¬ A.hasFreeOcc y := fun h ↦ hy ⟨hzy, h⟩
        obtain ⟨ihSub, ihEq⟩ := ih hyA hsubA
        rw [substFree_all_of_ne hzx, substFree_all_of_ne hzy, ihEq]
        exact ⟨fun _ _ ↦ ⟨hzx, ihSub⟩, rfl⟩
      · have hno : ¬ (A.all z).hasFreeOcc x := fun ⟨_, hc⟩ ↦ hx hc
        rw [substFree_of_not_hasFreeOcc hno]
        exact ⟨isSubstitutable_of_not_hasFreeOcc hy, substFree_of_not_hasFreeOcc hy⟩
  | box A =>
    exact ⟨trivial, rfl⟩

theorem isPartialFreeSubst_substFree {x y : Var} {A : ModalFOFormula L Var}
    (hbf : A.IsBoxFree) (hsub : A.IsSubstitutable y x) :
    IsPartialFreeSubst x y A (A.substFree y x) := by
  classical
  induction A with
  | rel R xs =>
    rw [substFree_rel]
    refine IsPartialFreeSubst.rel R xs _ fun i ↦ ?_
    split_ifs with h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl rfl
  | equal a b =>
    rw [substFree_equal]
    refine IsPartialFreeSubst.equal a b _ _ ?_ ?_
    · split_ifs with h
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl rfl
    · split_ifs with h
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl rfl
  | neg A ih =>
    exact IsPartialFreeSubst.neg (ih hbf hsub)
  | imp A B ih1 ih2 =>
    exact IsPartialFreeSubst.imp (ih1 hbf.1 hsub.1) (ih2 hbf.2 hsub.2)
  | all z A ih =>
    by_cases hzx : z = x
    · subst hzx
      rw [substFree_all_of_eq]
      exact IsPartialFreeSubst.refl _
    · by_cases hx : A.hasFreeOcc x
      · obtain ⟨hzy, hsubA⟩ := hsub hzx hx
        rw [substFree_all_of_ne hzx]
        exact IsPartialFreeSubst.all hzx hzy (ih hbf hsubA)
      · have hno : ¬ (A.all z).hasFreeOcc x := fun ⟨_, hc⟩ ↦ hx hc
        rw [substFree_of_not_hasFreeOcc hno]
        exact IsPartialFreeSubst.refl _
  | box _ => exact False.elim hbf

/-- In $\neg \BOX P(x) \land \exists x P(x)$, both occurrences of `x` are $\forall\BOX$-bound. -/
theorem not_hasFreeOcc_example_bound (P : L.Relations 1) (x : Var) :
    ¬ (((ModalFOFormula.rel P ![x]).box.neg).and
      ((ModalFOFormula.rel P ![x]).ex x)).hasFreeOcc x := by
  simp [and_def, ex_def]

/-- In $P(x) \land \POS \neg P(x)$, `x` has a $\forall\BOX$-free occurrence (from the first
conjunct) while the modal conjunct has no $\forall\BOX$-free occurrences. -/
theorem hasFreeOcc_example_mixed (P : L.Relations 1) (x : Var) :
    (((ModalFOFormula.rel P ![x]).and ((ModalFOFormula.rel P ![x]).neg.dia)).hasFreeOcc x) ∧
      ¬ ((ModalFOFormula.rel P ![x]).neg.dia).hasFreeOcc x := by
  simp [and_def]

/-- For $A = P(x) \land \POS (P(x) \land \neg P(y))$, $\forall\BOX$-free substitution replaces
only the outer occurrence of `x`, leaving `x` inside $\POS$ untouched. -/
theorem substFree_example_dia (P : L.Relations 1) (x y z : Var) :
    let A := (ModalFOFormula.rel P ![x]).and
      (((ModalFOFormula.rel P ![x]).and (ModalFOFormula.rel P ![y]).neg).dia)
    A.IsSubstitutable z x ∧
      A.substFree z x = (ModalFOFormula.rel P ![z]).and
        (((ModalFOFormula.rel P ![x]).and (ModalFOFormula.rel P ![y]).neg).dia) := by
  classical
  refine ⟨by simp [and_def, dia_def], ?_⟩
  simp only [and_def, dia_def, substFree_neg, substFree_imp, substFree_box, substFree_rel]
  have hfun : (fun i : Fin 1 ↦ if (![x] i) = x then z else ![x] i) = ![z] := by
    funext i; simp
  change ModalFOFormula.neg _ = _
  rw [hfun]

end Substitution

section FOLTranslation

variable {L : FirstOrder.Language.{u, v}} {Var : Type w}

/-- Translates a $\BOX$-free formula under a variable environment `Var → Var ⊕ Fin n` to a
Mathlib `FirstOrder.Language.BoundedFormula Var n`. -/
noncomputable def toBoundedFormula {n : ℕ} (env : Var → Var ⊕ Fin n) :
    (A : ModalFOFormula L Var) → A.IsBoxFree → L.BoundedFormula Var n
  | .rel R xs, _ => .rel R (fun i ↦ .var (env (xs i)))
  | .equal x y, _ => .equal (.var (env x)) (.var (env y))
  | .neg A, h => (toBoundedFormula env A h).not
  | .imp A B, h => (toBoundedFormula env A h.1).imp (toBoundedFormula env B h.2)
  | .all x A, h =>
      let : DecidableEq Var := Classical.decEq Var
      let env' : Var → Var ⊕ Fin (n + 1) :=
        fun z ↦ if z = x then Sum.inr (Fin.last n) else Sum.map id Fin.castSucc (env z)
      (toBoundedFormula env' A h).all
  | .box _, h => False.elim h

@[simp]
theorem toBoundedFormula_rel {n : ℕ} (env : Var → Var ⊕ Fin n)
    {k : ℕ} (R : L.Relations k) (xs : Fin k → Var)
    (h : (ModalFOFormula.rel R xs : ModalFOFormula L Var).IsBoxFree) :
    toBoundedFormula env (.rel R xs) h =
      .rel R (fun i ↦ .var (env (xs i))) := rfl

@[simp]
theorem toBoundedFormula_equal {n : ℕ} (env : Var → Var ⊕ Fin n) (x y : Var)
    (h : (ModalFOFormula.equal x y : ModalFOFormula L Var).IsBoxFree) :
    toBoundedFormula env (.equal x y) h =
      .equal (.var (env x)) (.var (env y)) := rfl

@[simp]
theorem toBoundedFormula_neg {n : ℕ} (env : Var → Var ⊕ Fin n)
    (A : ModalFOFormula L Var) (h : A.neg.IsBoxFree) :
    toBoundedFormula env A.neg h = (toBoundedFormula env A h).not := rfl

@[simp]
theorem toBoundedFormula_imp {n : ℕ} (env : Var → Var ⊕ Fin n)
    (A B : ModalFOFormula L Var) (h : (A.imp B).IsBoxFree) :
    toBoundedFormula env (A.imp B) h =
      (toBoundedFormula env A h.1).imp (toBoundedFormula env B h.2) := rfl

@[simp]
theorem toBoundedFormula_all {n : ℕ} (env : Var → Var ⊕ Fin n)
    (x : Var) (A : ModalFOFormula L Var) (h : (A.all x).IsBoxFree) :
    toBoundedFormula env (A.all x) h =
      let : DecidableEq Var := Classical.decEq Var
      (toBoundedFormula
        (fun z ↦ if z = x then Sum.inr (Fin.last n) else Sum.map id Fin.castSucc (env z))
        A h).all := rfl

/-- Translates a $\BOX$-free formula to a Mathlib `FirstOrder.Language.Formula Var`. -/
noncomputable def toFOLFormula (A : ModalFOFormula L Var) (h : A.IsBoxFree) : L.Formula Var :=
  toBoundedFormula Sum.inl A h

/-- Definitional unfolding of `toFOLFormula`. -/
theorem toFOLFormula_def (A : ModalFOFormula L Var) (h : A.IsBoxFree) :
    toFOLFormula A h = toBoundedFormula Sum.inl A h := rfl

end FOLTranslation

section Tautologies

variable {L : FirstOrder.Language.{u, v}} {Var : Type w}

/-- Propositional evaluation of a formula `A` relative to an assignment `v` of truth values to
atomic, quantified, and modal subformulas. -/
def propEval (v : ModalFOFormula L Var → Bool) : ModalFOFormula L Var → Bool
  | .neg A => !(propEval v A)
  | .imp A B => !(propEval v A) || propEval v B
  | A => v A

@[simp]
theorem propEval_rel (v : ModalFOFormula L Var → Bool) {n : ℕ} (R : L.Relations n)
    (xs : Fin n → Var) : propEval v (.rel R xs) = v (.rel R xs) := rfl

@[simp]
theorem propEval_equal (v : ModalFOFormula L Var → Bool) (x y : Var) :
    propEval v (.equal x y) = v (.equal x y) := rfl

@[simp]
theorem propEval_neg (v : ModalFOFormula L Var → Bool) (A : ModalFOFormula L Var) :
    propEval v (.neg A) = !(propEval v A) := rfl

@[simp]
theorem propEval_imp (v : ModalFOFormula L Var → Bool) (A B : ModalFOFormula L Var) :
    propEval v (.imp A B) = (!(propEval v A) || propEval v B) := rfl

@[simp]
theorem propEval_all (v : ModalFOFormula L Var → Bool) (x : Var) (A : ModalFOFormula L Var) :
    propEval v (.all x A) = v (.all x A) := rfl

@[simp]
theorem propEval_box (v : ModalFOFormula L Var → Bool) (A : ModalFOFormula L Var) :
    propEval v (.box A) = v (.box A) := rfl

@[simp]
theorem propEval_or (v : ModalFOFormula L Var → Bool) (A B : ModalFOFormula L Var) :
    propEval v (A.or B) = (propEval v A || propEval v B) := by
  rw [or_def, propEval_imp, propEval_neg, Bool.not_not]

@[simp]
theorem propEval_and (v : ModalFOFormula L Var → Bool) (A B : ModalFOFormula L Var) :
    propEval v (A.and B) = (propEval v A && propEval v B) := by
  rw [and_def, propEval_neg, propEval_imp, propEval_neg]
  cases propEval v A <;> cases propEval v B <;> rfl

@[simp]
theorem propEval_iff (v : ModalFOFormula L Var → Bool) (A B : ModalFOFormula L Var) :
    propEval v (A.iff B) = (propEval v A == propEval v B) := by
  rw [iff_def, propEval_and, propEval_imp, propEval_imp]
  cases propEval v A <;> cases propEval v B <;> rfl

/-- `IsClassicalTaut A` holds iff `A` is an instantiation of a classical propositional tautology. -/
def IsClassicalTaut (A : ModalFOFormula L Var) : Prop :=
  ∀ v : ModalFOFormula L Var → Bool, propEval v A = true

/-- Definitional unfolding of `IsClassicalTaut`. -/
theorem isClassicalTaut_def (A : ModalFOFormula L Var) :
    A.IsClassicalTaut = ∀ v : ModalFOFormula L Var → Bool, propEval v A = true := rfl

/-- Characterization of `IsClassicalTaut`. -/
theorem isClassicalTaut_iff {A : ModalFOFormula L Var} :
    A.IsClassicalTaut ↔ ∀ v : ModalFOFormula L Var → Bool, propEval v A = true := Iff.rfl

end Tautologies

end ModalFOFormula

end Papers.arxiv_2406_16133
