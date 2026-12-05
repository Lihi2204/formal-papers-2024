module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Carnielli, Lorenzzo Frade, Abilio
   Rodrigues, "Analytic proofs for logics of evidence and truth", arXiv:2412.10588,
   https://arxiv.org/abs/2412.10588. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Defs

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# Valuation Semantics for $LET_F$

This module formalizes the syntax, derived connectives, literals, formula complexity, valuation
semantics, semantic consequence, semantic compactness, free-choice valuation builder, and
introductory / quasi-matrix semantic examples for the logic of evidence and truth $LET_F$.

## Main declarations

- `Formula`, `Formula.instInhabited`, `Formula.imp`, `Formula.sneg`, `Formula.wapprox`,
  `Formula.botAt`, `Formula.topAt`: inductive syntax of the propositional language $\mathcal{L}$ of
  $LET_F$ and derived connectives.
- `Formula.IsLiteral`, `Formula.complexity`: literal predicate and structural complexity measure.
- `IsLETFValuation`, `SemanticEntails`: $LET_F$-valuations `(v1)`–`(v7)` and semantic consequence.
- `semanticEntails_iff_exists_finset_subset`, `semanticEntails_iff_exists_finite_subset`:
  semantic compactness of $LET_F$ via Tychonoff compactness of the Cantor-cube valuation space.
- `mkLETFValuation`, `isLETFValuation_mkLETFValuation`: general well-founded builder of
  $LET_F$-valuations from free independent choices on literals, classicality markers, and
  negated ball operators.
- `quasiMatrixVal`, `isLETFValuation_quasiMatrixVal`: the 12-column non-deterministic quasi-matrix
  valuations and semantic validity / counterexample laws.

## Source correspondence

- `letf.tableaux.final.tex`:
  - Section 1, items (1)–(6): `semanticEntails_cons_incon`, `semanticEntails_or_cons_incon`,
    `semanticEntails_cons_and_neg`, `semanticEntails_cons_or_neg`, `semanticEntails_or_neg_incon`,
    `semanticEntails_and_neg_incon`.
  - Section 2, `\label{val.sem.letf}`: `Formula`, `IsLETFValuation`.
  - Section 2, Semantic consequence definition: `SemanticEntails`.
  - Section 2, `\label{ex.valuations.letf}`: `semanticEntails_cons_or_neg_atom`,
    `not_semanticEntails_or_neg_cons_atom`, `not_semanticEntails_cons_or_neg_cons_atom`,
    `quasiMatrixVal`, `isLETFValuation_quasiMatrixVal`, and exact quasi-matrix evaluation equations.
  - Section 4, `\label{def-complexity}`: `Formula.complexity`.
  - Section 4.2, `\label{semi.val}`: `Formula.IsLiteral`.
  - Section 5: `Formula.botAt`, `Formula.topAt`, `Formula.imp`,
    `Formula.sneg`, `Formula.wapprox`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2412_10588

universe u

section Syntax

/-- Formulas of the propositional language $\mathcal{L}$ of $LET_F$ over atomic letters `α`. -/
inductive Formula (α : Type u) : Type u
  /-- Propositional atom `p`. -/
  | atom (a : α) : Formula α
  /-- Classicality operator `◦ A`. -/
  | cons (A : Formula α) : Formula α
  /-- Non-classicality operator `• A`. -/
  | incon (A : Formula α) : Formula α
  /-- Weak negation `¬ A`. -/
  | neg (A : Formula α) : Formula α
  /-- Conjunction `A ∧ B`. -/
  | and (A B : Formula α) : Formula α
  /-- Disjunction `A ∨ B`. -/
  | or (A B : Formula α) : Formula α
  deriving DecidableEq

/-- Default formula `Formula.atom default` when the atom type `α` is inhabited. -/
instance Formula.instInhabited (α : Type u) [Inhabited α] : Inhabited (Formula α) :=
  ⟨.atom default⟩

namespace Formula

variable {α : Type u}

/-- Derived material implication `A → B`, defined as `¬ A ∨ B`. -/
def imp (A B : Formula α) : Formula α := A.neg.or B

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (A B : Formula α) : imp A B = A.neg.or B := rfl

/-- Syntactic simp equation for `Formula.imp`. -/
@[simp, grind =] theorem imp_eq (A B : Formula α) : A.imp B = A.neg.or B := rfl

/-- Derived supplementing quasi-negation `∼ A`, defined as `◦ A ∧ ¬ A`. -/
def sneg (A : Formula α) : Formula α := A.cons.and A.neg

/-- Definitional expansion of `Formula.sneg`. -/
lemma sneg_def (A : Formula α) : sneg A = A.cons.and A.neg := rfl

/-- Syntactic simp equation for `Formula.sneg`. -/
@[simp, grind =] theorem sneg_eq (A : Formula α) : A.sneg = A.cons.and A.neg := rfl

/-- Derived complementing quasi-negation `≈ A`, defined as `• A ∨ ¬ A`. -/
def wapprox (A : Formula α) : Formula α := A.incon.or A.neg

/-- Definitional expansion of `Formula.wapprox`. -/
lemma wapprox_def (A : Formula α) : wapprox A = A.incon.or A.neg := rfl

/-- Syntactic simp equation for `Formula.wapprox`. -/
@[simp, grind =] theorem wapprox_eq (A : Formula α) : A.wapprox = A.incon.or A.neg := rfl

/-- Derived bottom particle at atom `p`, defined as `(p ∧ ¬ p) ∧ ◦ p`. -/
def botAt (p : α) : Formula α := ((atom p).and (atom p).neg).and (atom p).cons

/-- Definitional expansion of `Formula.botAt`. -/
lemma botAt_def (p : α) :
    botAt p = ((atom p).and (atom p).neg).and (atom p).cons := rfl

/-- Syntactic simp equation for `Formula.botAt`. -/
@[simp, grind =] theorem botAt_eq (p : α) :
    botAt p = ((atom p).and (atom p).neg).and (atom p).cons := rfl

/-- Derived top particle at atom `p`, defined as `(p ∨ ¬ p) ∨ • p`. -/
def topAt (p : α) : Formula α := ((atom p).or (atom p).neg).or (atom p).incon

/-- Definitional expansion of `Formula.topAt`. -/
lemma topAt_def (p : α) :
    topAt p = ((atom p).or (atom p).neg).or (atom p).incon := rfl

/-- Syntactic simp equation for `Formula.topAt`. -/
@[simp, grind =] theorem topAt_eq (p : α) :
    topAt p = ((atom p).or (atom p).neg).or (atom p).incon := rfl

/-- Predicate identifying literals: an atomic formula `p` or its weak negation `¬ p`. -/
def IsLiteral : Formula α → Prop
  | .atom _ => True
  | .neg (.atom _) => True
  | _ => False

/-- Definitional expansion of `Formula.IsLiteral`. -/
lemma isLiteral_def (A : Formula α) :
    A.IsLiteral = match A with
      | .atom _ => True
      | .neg (.atom _) => True
      | _ => False := rfl

/-- Characterization of literals as atoms or negated atoms. -/
@[simp, grind =] theorem isLiteral_iff {A : Formula α} :
    A.IsLiteral ↔ (∃ p, A = .atom p) ∨ (∃ p, A = .neg (.atom p)) := by
  cases A with
  | atom p => simp [IsLiteral]
  | neg B =>
    cases B with
    | atom p => simp [IsLiteral]
    | cons _ | incon _ | neg _ | and _ _ | or _ _ => simp [IsLiteral]
  | cons _ | incon _ | and _ _ | or _ _ => simp [IsLiteral]

/-- Decidability of `Formula.IsLiteral`. -/
instance decidablePred_isLiteral : DecidablePred (IsLiteral (α := α)) := fun A ↦
  match A with
  | .atom _ => isTrue trivial
  | .neg (.atom _) => isTrue trivial
  | .cons _ | .incon _ | .and _ _ | .or _ _
  | .neg (.cons _) | .neg (.incon _) | .neg (.neg _) | .neg (.and _ _) | .neg (.or _ _) =>
      isFalse id

/-- Structural complexity $\mathcal{C}(F)$ of a formula $F$ in $LET_F$. -/
def complexity : Formula α → ℕ
  | .atom _ => 0
  | .neg A => A.complexity + 1
  | .and A B => A.complexity + B.complexity + 1
  | .or A B => A.complexity + B.complexity + 1
  | .cons A => A.complexity + 2
  | .incon A => A.complexity + 3

/-- Definitional expansion of `Formula.complexity`. -/
lemma complexity_def (F : Formula α) :
    F.complexity = match F with
      | .atom _ => 0
      | .neg A => A.complexity + 1
      | .and A B => A.complexity + B.complexity + 1
      | .or A B => A.complexity + B.complexity + 1
      | .cons A => A.complexity + 2
      | .incon A => A.complexity + 3 := by
  cases F <;> rfl

/-- Complexity of an atomic formula is `0`. -/
@[simp, grind =] theorem complexity_atom (p : α) : (atom p).complexity = 0 := rfl

/-- Complexity of `¬ A` is `A.complexity + 1`. -/
@[simp, grind =] theorem complexity_neg (A : Formula α) :
    A.neg.complexity = A.complexity + 1 := rfl

/-- Complexity of `A ∧ B` is `A.complexity + B.complexity + 1`. -/
@[simp, grind =] theorem complexity_and (A B : Formula α) :
    (A.and B).complexity = A.complexity + B.complexity + 1 := rfl

/-- Complexity of `A ∨ B` is `A.complexity + B.complexity + 1`. -/
@[simp, grind =] theorem complexity_or (A B : Formula α) :
    (A.or B).complexity = A.complexity + B.complexity + 1 := rfl

/-- Complexity of `◦ A` is `A.complexity + 2`. -/
@[simp, grind =] theorem complexity_cons (A : Formula α) :
    A.cons.complexity = A.complexity + 2 := rfl

/-- Complexity of `• A` is `A.complexity + 3`. -/
@[simp, grind =] theorem complexity_incon (A : Formula α) :
    A.incon.complexity = A.complexity + 3 := rfl

end Formula

end Syntax

section Semantics

variable {α : Type u}

/-- A Boolean function `v : Formula α → Bool` is a **$LET_F$-valuation** when it satisfies clauses
`(v1)`–`(v7)`. -/
def IsLETFValuation (v : Formula α → Bool) : Prop :=
  (∀ A B, v (.and A B) = true ↔ v A = true ∧ v B = true) ∧
  (∀ A B, v (.or A B) = true ↔ v A = true ∨ v B = true) ∧
  (∀ A B, v (.neg (.and A B)) = true ↔ v (.neg A) = true ∨ v (.neg B) = true) ∧
  (∀ A B, v (.neg (.or A B)) = true ↔ v (.neg A) = true ∧ v (.neg B) = true) ∧
  (∀ A, v A = true ↔ v (.neg (.neg A)) = true) ∧
  (∀ A, v (.cons A) = true → (v A = true ↔ v (.neg A) = false)) ∧
  (∀ A, v (.incon A) = true ↔ v (.cons A) = false)

/-- Definitional expansion of `IsLETFValuation`. -/
lemma isLETFValuation_def (v : Formula α → Bool) :
    IsLETFValuation v =
      ((∀ A B, v (.and A B) = true ↔ v A = true ∧ v B = true) ∧
      (∀ A B, v (.or A B) = true ↔ v A = true ∨ v B = true) ∧
      (∀ A B, v (.neg (.and A B)) = true ↔ v (.neg A) = true ∨ v (.neg B) = true) ∧
      (∀ A B, v (.neg (.or A B)) = true ↔ v (.neg A) = true ∧ v (.neg B) = true) ∧
      (∀ A, v A = true ↔ v (.neg (.neg A)) = true) ∧
      (∀ A, v (.cons A) = true → (v A = true ↔ v (.neg A) = false)) ∧
      (∀ A, v (.incon A) = true ↔ v (.cons A) = false)) := rfl

/-- Characterization of `IsLETFValuation`. -/
@[simp, grind =] theorem isLETFValuation_iff {v : Formula α → Bool} :
    IsLETFValuation v ↔
      (∀ A B, v (.and A B) = true ↔ v A = true ∧ v B = true) ∧
      (∀ A B, v (.or A B) = true ↔ v A = true ∨ v B = true) ∧
      (∀ A B, v (.neg (.and A B)) = true ↔ v (.neg A) = true ∨ v (.neg B) = true) ∧
      (∀ A B, v (.neg (.or A B)) = true ↔ v (.neg A) = true ∧ v (.neg B) = true) ∧
      (∀ A, v A = true ↔ v (.neg (.neg A)) = true) ∧
      (∀ A, v (.cons A) = true → (v A = true ↔ v (.neg A) = false)) ∧
      (∀ A, v (.incon A) = true ↔ v (.cons A) = false) := Iff.rfl

namespace IsLETFValuation

variable {v : Formula α → Bool}

/-- Clause `(v1)` projection: `v (A ∧ B) = true ↔ v A = true ∧ v B = true`. -/
theorem and_iff (hv : IsLETFValuation v) (A B : Formula α) :
    v (.and A B) = true ↔ v A = true ∧ v B = true := hv.1 A B

/-- Clause `(v1)` in Boolean equation form: `v (A ∧ B) = (v A && v B)`. -/
theorem and_eq (hv : IsLETFValuation v) (A B : Formula α) :
    v (.and A B) = (v A && v B) := by
  have h := hv.1 A B
  cases hAB : v (.and A B) <;> cases hA : v A <;> cases hB : v B <;>
    simp [hAB, hA, hB] at h ⊢

/-- Clause `(v2)` projection: `v (A ∨ B) = true ↔ v A = true ∨ v B = true`. -/
theorem or_iff (hv : IsLETFValuation v) (A B : Formula α) :
    v (.or A B) = true ↔ v A = true ∨ v B = true := hv.2.1 A B

/-- Clause `(v2)` in Boolean equation form: `v (A ∨ B) = (v A || v B)`. -/
theorem or_eq (hv : IsLETFValuation v) (A B : Formula α) :
    v (.or A B) = (v A || v B) := by
  have h := hv.2.1 A B
  cases hAB : v (.or A B) <;> cases hA : v A <;> cases hB : v B <;>
    simp [hAB, hA, hB] at h ⊢

/-- Clause `(v3)` projection: `v (¬ (A ∧ B)) = true ↔ v (¬ A) = true ∨ v (¬ B) = true`. -/
theorem neg_and_iff (hv : IsLETFValuation v) (A B : Formula α) :
    v (.neg (.and A B)) = true ↔ v (.neg A) = true ∨ v (.neg B) = true := hv.2.2.1 A B

/-- Clause `(v3)` in Boolean equation form: `v (¬ (A ∧ B)) = (v (¬ A) || v (¬ B))`. -/
theorem neg_and_eq (hv : IsLETFValuation v) (A B : Formula α) :
    v (.neg (.and A B)) = (v (.neg A) || v (.neg B)) := by
  have h := hv.2.2.1 A B
  cases hAB : v (.neg (.and A B)) <;> cases hA : v (.neg A) <;>
    cases hB : v (.neg B) <;> simp [hAB, hA, hB] at h ⊢

/-- Clause `(v4)` projection: `v (¬ (A ∨ B)) = true ↔ v (¬ A) = true ∧ v (¬ B) = true`. -/
theorem neg_or_iff (hv : IsLETFValuation v) (A B : Formula α) :
    v (.neg (.or A B)) = true ↔ v (.neg A) = true ∧ v (.neg B) = true := hv.2.2.2.1 A B

/-- Clause `(v4)` in Boolean equation form: `v (¬ (A ∨ B)) = (v (¬ A) && v (¬ B))`. -/
theorem neg_or_eq (hv : IsLETFValuation v) (A B : Formula α) :
    v (.neg (.or A B)) = (v (.neg A) && v (.neg B)) := by
  have h := hv.2.2.2.1 A B
  cases hAB : v (.neg (.or A B)) <;> cases hA : v (.neg A) <;>
    cases hB : v (.neg B) <;> simp [hAB, hA, hB] at h ⊢

/-- Clause `(v5)` projection: `v A = true ↔ v (¬ ¬ A) = true`. -/
theorem neg_neg_iff (hv : IsLETFValuation v) (A : Formula α) :
    v A = true ↔ v (.neg (.neg A)) = true := hv.2.2.2.2.1 A

/-- Clause `(v5)` in Boolean equation form: `v (¬ ¬ A) = v A`. -/
theorem neg_neg_eq (hv : IsLETFValuation v) (A : Formula α) :
    v (.neg (.neg A)) = v A := by
  have h := hv.2.2.2.2.1 A
  cases hA : v A <;> cases hnnA : v (.neg (.neg A)) <;>
    simp [hA, hnnA] at h ⊢

/-- Clause `(v6)` projection: if `v (◦ A) = true`, then `v (¬ A) = !(v A)`. -/
theorem cons_imp (hv : IsLETFValuation v) {A : Formula α} (hc : v (.cons A) = true) :
    v (.neg A) = !(v A) := by
  have h := hv.2.2.2.2.2.1 A hc
  cases hA : v A <;> cases hnA : v (.neg A) <;>
    simp [hA, hnA] at h ⊢

/-- Clause `(v6)` iff projection: if `v (◦ A) = true`, then `v A = true ↔ v (¬ A) = false`. -/
theorem cons_iff (hv : IsLETFValuation v) {A : Formula α} (hc : v (.cons A) = true) :
    v A = true ↔ v (.neg A) = false := hv.2.2.2.2.2.1 A hc

/-- Contrapositive of `(v6)`: if `v A = v (¬ A)`, then `v (◦ A) = false`. -/
theorem cons_eq_false_of_eq (hv : IsLETFValuation v) {A : Formula α}
    (heq : v A = v (.neg A)) : v (.cons A) = false := by
  cases hc : v (.cons A)
  · rfl
  · have h := hv.cons_imp hc
    rw [heq] at h
    cases hn : v (.neg A) <;> simp [hn] at h

/-- Clause `(v7)` projection: `v (• A) = true ↔ v (◦ A) = false`. -/
theorem incon_iff (hv : IsLETFValuation v) (A : Formula α) :
    v (.incon A) = true ↔ v (.cons A) = false := hv.2.2.2.2.2.2 A

/-- Clause `(v7)` in Boolean equation form: `v (• A) = !(v (◦ A))`. -/
theorem incon_eq (hv : IsLETFValuation v) (A : Formula α) :
    v (.incon A) = !(v (.cons A)) := by
  have h := hv.2.2.2.2.2.2 A
  cases hi : v (.incon A) <;> cases hc : v (.cons A) <;>
    simp [hi, hc] at h ⊢

/-- Evaluation of derived material implication `v (A → B) = (v (¬ A) || v B)`. -/
theorem imp_eq (hv : IsLETFValuation v) (A B : Formula α) :
    v (A.imp B) = (v (.neg A) || v B) := by
  rw [Formula.imp_def, hv.or_eq]

/-- Evaluation of derived supplementing negation `v (∼ A) = (v (◦ A) && v (¬ A))`. -/
theorem sneg_eq (hv : IsLETFValuation v) (A : Formula α) :
    v A.sneg = (v (.cons A) && v (.neg A)) := by
  rw [Formula.sneg_def, hv.and_eq]

/-- Evaluation of derived complementing negation `v (≈ A) = (!(v (◦ A)) || v (¬ A))`. -/
theorem wapprox_eq (hv : IsLETFValuation v) (A : Formula α) :
    v A.wapprox = (!(v (.cons A)) || v (.neg A)) := by
  rw [Formula.wapprox_def, hv.or_eq, hv.incon_eq]

/-- Bottom particle `botAt p` always evaluates to `false` under any $LET_F$-valuation. -/
theorem botAt_eq_false (hv : IsLETFValuation v) (p : α) :
    v (Formula.botAt p) = false := by
  rw [Formula.botAt_def, hv.and_eq, hv.and_eq]
  cases hc : v (.cons (.atom p))
  · simp
  · have h := hv.cons_imp hc
    cases ha : v (.atom p) <;> simp [h, ha]

/-- Top particle `topAt p` always evaluates to `true` under any $LET_F$-valuation. -/
theorem topAt_eq_true (hv : IsLETFValuation v) (p : α) :
    v (Formula.topAt p) = true := by
  rw [Formula.topAt_def, hv.or_eq, hv.or_eq, hv.incon_eq]
  cases hc : v (.cons (.atom p))
  · simp
  · have h := hv.cons_imp hc
    cases ha : v (.atom p) <;> simp [h, ha]

end IsLETFValuation

/-- **Semantic consequence** in $LET_F$: `Γ ⊨ A` holds when every $LET_F$-valuation `v` that sends
every formula in `Γ` to `true` also sends `A` to `true`. -/
def SemanticEntails (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∀ v : Formula α → Bool, IsLETFValuation v → (∀ B ∈ Γ, v B = true) → v A = true

/-- Definitional expansion of `SemanticEntails`. -/
lemma semanticEntails_def (Γ : Set (Formula α)) (A : Formula α) :
    SemanticEntails Γ A =
      (∀ v : Formula α → Bool, IsLETFValuation v → (∀ B ∈ Γ, v B = true) → v A = true) :=
  rfl

/-- Characterization of `SemanticEntails`. -/
@[simp, grind =] theorem semanticEntails_iff {Γ : Set (Formula α)} {A : Formula α} :
    SemanticEntails Γ A ↔
      ∀ v : Formula α → Bool, IsLETFValuation v → (∀ B ∈ Γ, v B = true) → v A = true :=
  Iff.rfl

/-- Reflexivity of semantic consequence: `A ∈ Γ → Γ ⊨ A`. -/
theorem semanticEntails_refl {Γ : Set (Formula α)} {A : Formula α} (hA : A ∈ Γ) :
    SemanticEntails Γ A := fun _ _ hvΓ ↦ hvΓ A hA

/-- Monotonicity of semantic consequence: `Γ ⊆ Δ → Γ ⊨ A → Δ ⊨ A`. -/
theorem semanticEntails_mono {Γ Δ : Set (Formula α)} {A : Formula α}
    (hsub : Γ ⊆ Δ) (h : SemanticEntails Γ A) : SemanticEntails Δ A :=
  fun v hv hvΔ ↦ h v hv fun B hB ↦ hvΔ B (hsub hB)

/-- Cut (transitivity) for semantic consequence. -/
theorem semanticEntails_cut {Γ Δ : Set (Formula α)} {A : Formula α}
    (hΔ : ∀ B ∈ Δ, SemanticEntails Γ B) (hA : SemanticEntails Δ A) :
    SemanticEntails Γ A :=
  fun v hv hvΓ ↦ hA v hv fun B hB ↦ hΔ B hB v hv hvΓ

end Semantics

section Compactness

variable {α : Type u}

private theorem isClosed_clopen_apply (F : Formula α) (b : Bool) :
    IsClosed {v : Formula α → Bool | v F = b} := by
  have heq : {v : Formula α → Bool | v F = b} = (fun v : Formula α → Bool ↦ v F) ⁻¹' {b} := by
    ext v; simp
  rw [heq]
  exact (isClosed_discrete ({b} : Set Bool)).preimage (continuous_apply F)

private theorem isOpen_clopen_apply (F : Formula α) (b : Bool) :
    IsOpen {v : Formula α → Bool | v F = b} := by
  have heq : {v : Formula α → Bool | v F = b} = (fun v : Formula α → Bool ↦ v F) ⁻¹' {b} := by
    ext v; simp
  rw [heq]
  exact (isOpen_discrete ({b} : Set Bool)).preimage (continuous_apply F)

private theorem isClopen_apply_true (F : Formula α) :
    IsClosed {v : Formula α → Bool | v F = true} ∧
      IsOpen {v : Formula α → Bool | v F = true} :=
  ⟨isClosed_clopen_apply F true, isOpen_clopen_apply F true⟩

private theorem isClosed_iff_sets {S T : Set (Formula α → Bool)}
    (hSc : IsClosed S) (hSo : IsOpen S) (hTc : IsClosed T) (hTo : IsOpen T) :
    IsClosed {v | v ∈ S ↔ v ∈ T} := by
  have heq : {v | v ∈ S ↔ v ∈ T} = (S ∩ T) ∪ (Sᶜ ∩ Tᶜ) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [heq]
  exact (hSc.inter hTc).union ((isClosed_compl_iff.mpr hSo).inter (isClosed_compl_iff.mpr hTo))

private theorem isClosed_union_sets {S T : Set (Formula α → Bool)}
    (hSc : IsClosed S) (hTc : IsClosed T) :
    IsClosed {v | v ∈ S ∨ v ∈ T} := by
  have heq : {v | v ∈ S ∨ v ∈ T} = S ∪ T := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union]
  rw [heq]
  exact hSc.union hTc

private theorem isOpen_union_sets {S T : Set (Formula α → Bool)}
    (hSo : IsOpen S) (hTo : IsOpen T) :
    IsOpen {v | v ∈ S ∨ v ∈ T} := by
  have heq : {v | v ∈ S ∨ v ∈ T} = S ∪ T := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union]
  rw [heq]
  exact hSo.union hTo

private theorem isClosed_inter_sets {S T : Set (Formula α → Bool)}
    (hSc : IsClosed S) (hTc : IsClosed T) :
    IsClosed {v | v ∈ S ∧ v ∈ T} := by
  have heq : {v | v ∈ S ∧ v ∈ T} = S ∩ T := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [heq]
  exact hSc.inter hTc

private theorem isOpen_inter_sets {S T : Set (Formula α → Bool)}
    (hSo : IsOpen S) (hTo : IsOpen T) :
    IsOpen {v | v ∈ S ∧ v ∈ T} := by
  have heq : {v | v ∈ S ∧ v ∈ T} = S ∩ T := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [heq]
  exact hSo.inter hTo

private theorem isClosed_setOfPred_isLETFValuation :
    IsClosed {v : Formula α → Bool | IsLETFValuation v} := by
  have heq : {v : Formula α → Bool | IsLETFValuation v} =
      (⋂ p : Formula α × Formula α,
        {v | v (.and p.1 p.2) = true ↔ v p.1 = true ∧ v p.2 = true}) ∩
      (⋂ p : Formula α × Formula α,
        {v | v (.or p.1 p.2) = true ↔ v p.1 = true ∨ v p.2 = true}) ∩
      (⋂ p : Formula α × Formula α,
        {v | v (.neg (.and p.1 p.2)) = true ↔ v (.neg p.1) = true ∨ v (.neg p.2) = true}) ∩
      (⋂ p : Formula α × Formula α,
        {v | v (.neg (.or p.1 p.2)) = true ↔ v (.neg p.1) = true ∧ v (.neg p.2) = true}) ∩
      (⋂ A : Formula α,
        {v | v A = true ↔ v (.neg (.neg A)) = true}) ∩
      (⋂ A : Formula α,
        {v | v (.cons A) = true → (v A = true ↔ v (.neg A) = false)}) ∩
      (⋂ A : Formula α,
        {v | v (.incon A) = true ↔ v (.cons A) = false}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isLETFValuation_iff,
      Prod.forall]
    tauto
  rw [heq]
  have hcl : ∀ F : Formula α, IsClosed {v : Formula α → Bool | v F = true} := fun F ↦
    (isClopen_apply_true F).1
  have hop : ∀ F : Formula α, IsOpen {v : Formula α → Bool | v F = true} := fun F ↦
    (isClopen_apply_true F).2
  have hclF : ∀ F : Formula α, IsClosed {v : Formula α → Bool | v F = false} := fun F ↦
    isClosed_clopen_apply F false
  have hopF : ∀ F : Formula α, IsOpen {v : Formula α → Bool | v F = false} := fun F ↦
    isOpen_clopen_apply F false
  refine ((((((isClosed_iInter fun p ↦ ?_).inter (isClosed_iInter fun p ↦ ?_)).inter
    (isClosed_iInter fun p ↦ ?_)).inter (isClosed_iInter fun p ↦ ?_)).inter
    (isClosed_iInter fun A ↦ ?_)).inter (isClosed_iInter fun A ↦ ?_)).inter
    (isClosed_iInter fun A ↦ ?_)
  · exact isClosed_iff_sets (hcl (.and p.1 p.2)) (hop (.and p.1 p.2))
      (isClosed_inter_sets (hcl p.1) (hcl p.2)) (isOpen_inter_sets (hop p.1) (hop p.2))
  · exact isClosed_iff_sets (hcl (.or p.1 p.2)) (hop (.or p.1 p.2))
      (isClosed_union_sets (hcl p.1) (hcl p.2)) (isOpen_union_sets (hop p.1) (hop p.2))
  · exact isClosed_iff_sets (hcl (.neg (.and p.1 p.2))) (hop (.neg (.and p.1 p.2)))
      (isClosed_union_sets (hcl (.neg p.1)) (hcl (.neg p.2)))
      (isOpen_union_sets (hop (.neg p.1)) (hop (.neg p.2)))
  · exact isClosed_iff_sets (hcl (.neg (.or p.1 p.2))) (hop (.neg (.or p.1 p.2)))
      (isClosed_inter_sets (hcl (.neg p.1)) (hcl (.neg p.2)))
      (isOpen_inter_sets (hop (.neg p.1)) (hop (.neg p.2)))
  · exact isClosed_iff_sets (hcl A) (hop A) (hcl (.neg (.neg A))) (hop (.neg (.neg A)))
  · have himp : {v : Formula α → Bool |
        v (.cons A) = true → (v A = true ↔ v (.neg A) = false)} =
        {v | v (.cons A) = true}ᶜ ∪ {v | v A = true ↔ v (.neg A) = false} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [himp]
    exact (isClosed_compl_iff.mpr (hop (.cons A))).union
      (isClosed_iff_sets (hcl A) (hop A) (hclF (.neg A)) (hopF (.neg A)))
  · exact isClosed_iff_sets (hcl (.incon A)) (hop (.incon A))
      (hclF (.cons A)) (hopF (.cons A))

/-- **Semantic compactness** of $LET_F$ (finset form): `Γ ⊨ A` if and only if `Δ ⊨ A` for some
finite subset `Δ : Finset (Formula α)` of `Γ`, proved by Tychonoff compactness of the Cantor
cube `Formula α → Bool`. -/
theorem semanticEntails_iff_exists_finset_subset {Γ : Set (Formula α)} {A : Formula α} :
    SemanticEntails Γ A ↔
      ∃ Δ : Finset (Formula α), ↑Δ ⊆ Γ ∧ SemanticEntails ↑Δ A := by
  constructor
  · intro h
    classical
    let F : Γ → Set (Formula α → Bool) := fun B ↦ {v | v B.1 = true}
    have hF_closed : ∀ B : Γ, IsClosed (F B) := fun B ↦ isClosed_clopen_apply B.1 true
    let K : Set (Formula α → Bool) :=
      {v | IsLETFValuation v} ∩ {v | v A = false}
    have hK_comp : IsCompact K :=
      (isClosed_setOfPred_isLETFValuation.inter (isClosed_clopen_apply A false)).isCompact
    have hdisj : Disjoint K (⋂ B : Γ, F B) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, K, F]
      rintro ⟨⟨hv, hvA⟩, hvΓ⟩
      have hvt : v A = true := h v hv fun B hB ↦ hvΓ ⟨B, hB⟩
      rw [hvt] at hvA
      exact Bool.true_eq_false_eq_False hvA
    obtain ⟨u, hu⟩ := hK_comp.elim_finite_subfamily_closed F hF_closed hdisj
    refine ⟨u.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
    · intro B hB
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hB
      rcases hB with ⟨⟨B, hBΓ⟩, _, rfl⟩
      exact hBΓ
    · intro v hv hvΔ
      cases hvA : v A
      · exfalso
        have hmem : v ∈ K ∩ ⋂ B ∈ u, F B := by
          refine ⟨⟨hv, hvA⟩, Set.mem_iInter₂.mpr fun B hBu ↦ ?_⟩
          refine hvΔ B.1 ?_
          simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨B, hBu, rfl⟩
        rw [Set.disjoint_iff_inter_eq_empty.mp hu] at hmem
        exact Set.notMem_empty v hmem
      · rfl
  · rintro ⟨Δ, hsub, hΔ⟩
    exact semanticEntails_mono hsub hΔ

/-- **Semantic compactness** of $LET_F$ (set-finite form): `Γ ⊨ A` if and only if `Δ ⊨ A` for
some finite subset `Δ ⊆ Γ`. -/
theorem semanticEntails_iff_exists_finite_subset {Γ : Set (Formula α)} {A : Formula α} :
    SemanticEntails Γ A ↔
      ∃ Δ : Set (Formula α), Δ.Finite ∧ Δ ⊆ Γ ∧ SemanticEntails Δ A := by
  rw [semanticEntails_iff_exists_finset_subset]
  constructor
  · rintro ⟨Δ, hsub, hΔ⟩
    exact ⟨↑Δ, Δ.finite_toSet, hsub, hΔ⟩
  · rintro ⟨Δ, hfin, hsub, hΔ⟩
    obtain ⟨Δ', rfl⟩ := hfin.exists_finset_coe
    exact ⟨Δ', hsub, hΔ⟩

end Compactness

section Builder

variable {α : Type u}

/-- Construct a $LET_F$-valuation by well-founded recursion on `F.complexity` from arbitrary free
choices on atoms (`valAtom`), negated atoms (`valNegAtom`), classicality markers (`forceCons`,
automatically gated by `v A != v (.neg A)` to guarantee `(v6)`), negated classicality markers
(`valNegCons`), and negated non-classicality markers (`valNegIncon`). -/
def mkLETFValuation (valAtom valNegAtom : α → Bool)
    (forceCons valNegCons valNegIncon : Formula α → Bool) (F : Formula α) : Bool :=
  match F with
  | .atom p => valAtom p
  | .and A B =>
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A &&
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon B
  | .or A B =>
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A ||
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon B
  | .cons A =>
      forceCons A &&
      (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A !=
        mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A))
  | .incon A =>
      !(mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.cons A))
  | .neg (.atom p) => valNegAtom p
  | .neg (.and A B) =>
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A) ||
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg B)
  | .neg (.or A B) =>
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A) &&
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg B)
  | .neg (.neg A) =>
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A
  | .neg (.cons A) => valNegCons A
  | .neg (.incon A) => valNegIncon A
termination_by F.complexity
decreasing_by
  all_goals dsimp [Formula.complexity]; omega

section BuilderLemmas

variable (valAtom valNegAtom : α → Bool)
  (forceCons valNegCons valNegIncon : Formula α → Bool)

/-- Evaluation of `mkLETFValuation` on an atomic formula. -/
@[simp, grind =] theorem mkLETFValuation_atom (p : α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.atom p) =
      valAtom p := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on a negated atom. -/
@[simp, grind =] theorem mkLETFValuation_neg_atom (p : α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg (.atom p)) =
      valNegAtom p := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on a conjunction. -/
@[simp, grind =] theorem mkLETFValuation_and (A B : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.and A B) =
      (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A &&
       mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon B) := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on a disjunction. -/
@[simp, grind =] theorem mkLETFValuation_or (A B : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.or A B) =
      (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A ||
       mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon B) := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on `◦ A`. -/
@[simp, grind =] theorem mkLETFValuation_cons (A : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.cons A) =
      (forceCons A &&
       (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A !=
        mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A))) := by
  rw [mkLETFValuation]

/-- When `v A ≠ v (¬ A)`, `mkLETFValuation` evaluates `◦ A` to `forceCons A`. -/
theorem mkLETFValuation_cons_of_ne {A : Formula α}
    (hne : mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A ≠
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A)) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.cons A) =
      forceCons A := by
  rw [mkLETFValuation_cons]
  have hbne :
      (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A !=
        mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A)) = true :=
    bne_iff_ne.mpr hne
  rw [hbne, Bool.and_true]

/-- Evaluation of `mkLETFValuation` on `• A`. -/
@[simp, grind =] theorem mkLETFValuation_incon (A : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.incon A) =
      !(mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.cons A)) := by
  conv_lhs => rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on `¬ (A ∧ B)`. -/
@[simp, grind =] theorem mkLETFValuation_neg_and (A B : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg (.and A B)) =
      (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A) ||
       mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg B)) := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on `¬ (A ∨ B)`. -/
@[simp, grind =] theorem mkLETFValuation_neg_or (A B : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg (.or A B)) =
      (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A) &&
       mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg B)) := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on `¬ ¬ A`. -/
@[simp, grind =] theorem mkLETFValuation_neg_neg (A : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg (.neg A)) =
      mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on `¬ ◦ A`. -/
@[simp, grind =] theorem mkLETFValuation_neg_cons (A : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg (.cons A)) =
      valNegCons A := by
  rw [mkLETFValuation]

/-- Evaluation of `mkLETFValuation` on `¬ • A`. -/
@[simp, grind =] theorem mkLETFValuation_neg_incon (A : Formula α) :
    mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg (.incon A)) =
      valNegIncon A := by
  rw [mkLETFValuation]

/-- Every valuation constructed by `mkLETFValuation` is a valid $LET_F$-valuation. -/
theorem isLETFValuation_mkLETFValuation :
    IsLETFValuation (mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon) := by
  refine ⟨fun A B ↦ ?_, fun A B ↦ ?_, fun A B ↦ ?_, fun A B ↦ ?_, fun A ↦ ?_,
    fun A hc ↦ ?_, fun A ↦ ?_⟩
  · rw [mkLETFValuation_and]; simp
  · rw [mkLETFValuation_or]; simp
  · rw [mkLETFValuation_neg_and]; simp
  · rw [mkLETFValuation_neg_or]; simp
  · rw [mkLETFValuation_neg_neg]
  · rw [mkLETFValuation_cons] at hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    cases hA : mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon A <;>
      cases hnA : mkLETFValuation valAtom valNegAtom forceCons valNegCons valNegIncon (.neg A) <;>
      simp_all
  · rw [mkLETFValuation_incon]; cases mkLETFValuation valAtom valNegAtom forceCons valNegCons
      valNegIncon (.cons A) <;> simp

end BuilderLemmas

end Builder

section Examples

variable {α : Type u}

/-- Gentle explosion for `◦` and `•`: `◦ A, • A ⊨ B`. -/
theorem semanticEntails_cons_incon (A B : Formula α) :
    SemanticEntails ({A.cons, A.incon} : Set (Formula α)) B := by
  intro v hv hvΓ
  have hcons := hvΓ A.cons (Set.mem_insert _ _)
  have hincon := hvΓ A.incon (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [hv.incon_eq, hcons] at hincon
  exact absurd hincon (by decide)

/-- Exhaustiveness of `◦` and `•`: `⊨ ◦ A ∨ • A`. -/
theorem semanticEntails_or_cons_incon (A : Formula α) :
    SemanticEntails (∅ : Set (Formula α)) (A.cons.or A.incon) := by
  intro v hv _
  rw [hv.or_eq, hv.incon_eq]
  cases v A.cons <;> simp

/-- Gentle explosion principle: `◦ A, A, ¬ A ⊨ B`. -/
theorem semanticEntails_cons_and_neg (A B : Formula α) :
    SemanticEntails ({A.cons, A, A.neg} : Set (Formula α)) B := by
  intro v hv hvΓ
  have hcons := hvΓ A.cons (Set.mem_insert _ _)
  have hA := hvΓ A (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hnA := hvΓ A.neg (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have heq := hv.cons_imp hcons
  rw [hA, hnA] at heq
  exact absurd heq (by decide)

/-- Gentle excluded middle: `◦ A ⊨ A ∨ ¬ A`. -/
theorem semanticEntails_cons_or_neg (A : Formula α) :
    SemanticEntails ({A.cons} : Set (Formula α)) (A.or A.neg) := by
  intro v hv hvΓ
  have hcons := hvΓ A.cons (Set.mem_singleton _)
  rw [hv.or_eq, hv.cons_imp hcons]
  cases v A <;> simp

/-- Dual gentle explosion: `⊨ (A ∨ ¬ A) ∨ • A`. -/
theorem semanticEntails_or_neg_incon (A : Formula α) :
    SemanticEntails (∅ : Set (Formula α)) ((A.or A.neg).or A.incon) := by
  intro v hv _
  rw [hv.or_eq, hv.or_eq, hv.incon_eq]
  cases hc : v A.cons
  · simp
  · rw [hv.cons_imp hc]
    cases v A <;> simp

/-- Dual gentle excluded middle: `A, ¬ A ⊨ • A`. -/
theorem semanticEntails_and_neg_incon (A : Formula α) :
    SemanticEntails ({A, A.neg} : Set (Formula α)) A.incon := by
  intro v hv hvΓ
  have hA := hvΓ A (Set.mem_insert _ _)
  have hnA := hvΓ A.neg (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [hv.incon_eq, hv.cons_eq_false_of_eq (hA.trans hnA.symm)]
  rfl

/-- Classicality of an atom `p` entails excluded middle for `p`: `◦ p ⊨ p ∨ ¬ p`. -/
theorem semanticEntails_cons_or_neg_atom (p : α) :
    SemanticEntails ({(Formula.atom p).cons} : Set (Formula α))
      ((Formula.atom p).or (Formula.atom p).neg) :=
  semanticEntails_cons_or_neg (.atom p)

/-- The 12 quasi-matrix valuations `v₁`–`v₁₂` (indexed by `Fin 12`, so `0` corresponds to `v₁` and
`11` corresponds to `v₁₂`) for an atom `p` (constant across other atoms). -/
def quasiMatrixVal (k : Fin 12) : Formula α → Bool :=
  mkLETFValuation
    (fun _ ↦ decide (6 ≤ k.1))
    (fun _ ↦ decide (k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5 ∨ k.1 = 10 ∨ k.1 = 11))
    (fun _ ↦ decide (k.1 = 4 ∨ k.1 = 5 ∨ k.1 = 8 ∨ k.1 = 9))
    (fun _ ↦ decide (k.1 % 2 = 1))
    (fun _ ↦ false)

/-- Definitional expansion of `quasiMatrixVal`. -/
lemma quasiMatrixVal_def (k : Fin 12) :
    quasiMatrixVal (α := α) k =
      mkLETFValuation
        (fun _ ↦ decide (6 ≤ k.1))
        (fun _ ↦ decide (k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5 ∨ k.1 = 10 ∨ k.1 = 11))
        (fun _ ↦ decide (k.1 = 4 ∨ k.1 = 5 ∨ k.1 = 8 ∨ k.1 = 9))
        (fun _ ↦ decide (k.1 % 2 = 1))
        (fun _ ↦ false) := rfl

/-- Each of the 12 quasi-matrix columns is a valid $LET_F$-valuation. -/
theorem isLETFValuation_quasiMatrixVal (k : Fin 12) :
    IsLETFValuation (quasiMatrixVal (α := α) k) :=
  isLETFValuation_mkLETFValuation _ _ _ _ _

/-- Quasi-matrix truth table evaluation on an atom `p`. -/
@[simp, grind =] theorem quasiMatrixVal_atom (k : Fin 12) (p : α) :
    quasiMatrixVal k (.atom p) = decide (6 ≤ k.1) := by
  rw [quasiMatrixVal_def, mkLETFValuation_atom]

/-- Quasi-matrix truth table evaluation on a negated atom `¬ p`. -/
@[simp, grind =] theorem quasiMatrixVal_neg_atom (k : Fin 12) (p : α) :
    quasiMatrixVal k (.neg (.atom p)) =
      decide (k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5 ∨ k.1 = 10 ∨ k.1 = 11) := by
  rw [quasiMatrixVal_def, mkLETFValuation_neg_atom]

/-- Quasi-matrix truth table evaluation on `p ∨ ¬ p`. -/
@[simp, grind =] theorem quasiMatrixVal_or_atom_neg (k : Fin 12) (p : α) :
    quasiMatrixVal k ((Formula.atom p).or (Formula.atom p).neg) = decide (2 ≤ k.1) := by
  rw [(isLETFValuation_quasiMatrixVal k).or_eq, quasiMatrixVal_atom, quasiMatrixVal_neg_atom]
  fin_cases k <;> decide

/-- Quasi-matrix truth table evaluation on `◦ p`. -/
@[simp, grind =] theorem quasiMatrixVal_cons_atom (k : Fin 12) (p : α) :
    quasiMatrixVal k (.cons (.atom p)) =
      decide (k.1 = 4 ∨ k.1 = 5 ∨ k.1 = 8 ∨ k.1 = 9) := by
  rw [quasiMatrixVal_def, mkLETFValuation_cons, mkLETFValuation_atom, mkLETFValuation_neg_atom]
  fin_cases k <;> decide

/-- Quasi-matrix truth table evaluation on `¬ ◦ p`. -/
@[simp, grind =] theorem quasiMatrixVal_neg_cons_atom (k : Fin 12) (p : α) :
    quasiMatrixVal k (.neg (.cons (.atom p))) = decide (k.1 % 2 = 1) := by
  rw [quasiMatrixVal_def, mkLETFValuation_neg_cons]

/-- Complete verification of all five rows `(p, ¬ p, p ∨ ¬ p, ◦ p, ¬ ◦ p)` across all 12
columns of the non-deterministic quasi-matrix. -/
theorem quasiMatrixVal_table (k : Fin 12) (p : α) :
    (quasiMatrixVal k (.atom p),
      quasiMatrixVal k (.neg (.atom p)),
      quasiMatrixVal k ((Formula.atom p).or (Formula.atom p).neg),
      quasiMatrixVal k (.cons (.atom p)),
      quasiMatrixVal k (.neg (.cons (.atom p)))) =
      match k with
      | 0  => (false, false, false, false, false)
      | 1  => (false, false, false, false, true)
      | 2  => (false, true,  true,  false, false)
      | 3  => (false, true,  true,  false, true)
      | 4  => (false, true,  true,  true,  false)
      | 5  => (false, true,  true,  true,  true)
      | 6  => (true,  false, true,  false, false)
      | 7  => (true,  false, true,  false, true)
      | 8  => (true,  false, true,  true,  false)
      | 9  => (true,  false, true,  true,  true)
      | 10 => (true,  true,  true,  false, false)
      | 11 => (true,  true,  true,  false, true) := by
  simp only [quasiMatrixVal_atom, quasiMatrixVal_neg_atom, quasiMatrixVal_or_atom_neg,
    quasiMatrixVal_cons_atom, quasiMatrixVal_neg_cons_atom]
  fin_cases k <;> rfl

/-- Failure of excluded middle to entail classicality: `p ∨ ¬ p ⊭ ◦ p`, witnessed by `v₃`
(`k = 2`). -/
theorem not_semanticEntails_or_neg_cons_atom (p : α) :
    ¬ SemanticEntails ({(Formula.atom p).or (Formula.atom p).neg} : Set (Formula α))
      (Formula.atom p).cons := by
  intro h
  have hv := h (quasiMatrixVal 2) (isLETFValuation_quasiMatrixVal 2) (fun B hB ↦ by
    rw [Set.mem_singleton_iff.mp hB, quasiMatrixVal_or_atom_neg]; rfl)
  rw [quasiMatrixVal_cons_atom] at hv
  exact Bool.false_eq_true_eq_False hv

/-- Failure of excluded middle for `◦ p`: `⊭ ◦ p ∨ ¬ ◦ p`, witnessed by `v₃` (`k = 2`). -/
theorem not_semanticEntails_cons_or_neg_cons_atom (p : α) :
    ¬ SemanticEntails (∅ : Set (Formula α))
      ((Formula.atom p).cons.or (Formula.atom p).cons.neg) := by
  intro h
  have hv := h (quasiMatrixVal 2) (isLETFValuation_quasiMatrixVal 2) (fun _ hB ↦ absurd hB id)
  rw [(isLETFValuation_quasiMatrixVal 2).or_eq, quasiMatrixVal_cons_atom,
    quasiMatrixVal_neg_cons_atom] at hv
  exact Bool.false_eq_true_eq_False hv

end Examples

end Papers.arxiv_2412_10588
