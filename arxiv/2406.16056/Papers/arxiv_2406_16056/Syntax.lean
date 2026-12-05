module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Laura Bussi, Vincenzo
   Ciancia, David Fernández-Duque, David Gabelaia, "Logics of polyhedral reachability",
   arXiv:2406.16056, https://arxiv.org/abs/2406.16056. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Syntax and Proof Systems for Polyhedral Reachability Logics

This module defines the spatial reachability language `ℒ_γ` (`Formula`), its derived Boolean and
modal connectives, subformula sets, and the Hilbert-style axiom systems `ALR` (Alexandroff logic of
reachability, built over `S4`) and `PLR` (polyhedral logic of reachability, extending `ALR` with
the Grzegorczyk axiom `Grz`), corresponding to Sections 3.1 and 5 of
*Logics of polyhedral reachability* (`arXiv:2406.16056`).

## Main definitions

- `Formula`: formulas of `ℒ_γ` generated from propositional variables by `¬`, `∧`, `□`, and `γ`.
- `Formula.subformulas`: the set of subformulas of a formula.
- `Formula.IsTautology`: classical propositional tautologies over `ℒ_γ`.
- `Logic` and `Provable`: the proof systems `ALR` and `PLR`.

## Main results

- `Formula.subformulas_finite`: every formula has finitely many subformulas.
- `Provable.reach_imp_diamond`: Lemma `lem:diamU` (`main.tex:648`), `ALR ⊢ γ(φ, ψ) → ◇ φ`.
- `Provable.grz_diamond` and `Provable.grz_box_contra`: Grzegorczyk witness schemas in `PLR`.
-/

public section

namespace Papers.arxiv_2406_16056

/-- Formulas of the spatial reachability language `ℒ_γ` (`main.tex:305`) over a type `α` of
propositional variables. -/
inductive Formula (α : Type*) where
  /-- Propositional variable `p ∈ ℙ`. -/
  | atom (p : α)
  /-- Negation `¬ φ`. -/
  | neg (φ : Formula α)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula α)
  /-- Interior / box modality `□ φ`. -/
  | box (φ : Formula α)
  /-- Spatial reachability modality `γ(φ, ψ)`. -/
  | reach (φ ψ : Formula α)
  deriving DecidableEq

namespace Formula

variable {α : Type*}

/-- Disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
@[expose] def or (φ ψ : Formula α) : Formula α :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Implication `φ → ψ := ¬ (φ ∧ ¬ ψ)`. -/
@[expose] def imp (φ ψ : Formula α) : Formula α :=
  .neg (.and φ (.neg ψ))

/-- Bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : Formula α) : Formula α :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Closure / diamond modality `◇ φ := ¬ □ ¬ φ`. -/
@[expose] def diamond (φ : Formula α) : Formula α :=
  .neg (.box (.neg φ))

/-- A canonical propositional tautology built from a formula `φ`. -/
@[expose] def topOf (φ : Formula α) : Formula α :=
  φ.or (.neg φ)

/-- A canonical propositional contradiction built from a formula `φ`. -/
@[expose] def botOf (φ : Formula α) : Formula α :=
  .and φ (.neg φ)

/-- Extract a propositional variable occurring in `φ`. -/
def someAtom : Formula α → α
  | .atom p => p
  | .neg φ => φ.someAtom
  | .and φ _ => φ.someAtom
  | .box φ => φ.someAtom
  | .reach φ _ => φ.someAtom

/-- Conjunction of a list of formulas, defaulting to `d` on the empty list. -/
def conjList (d : Formula α) : List (Formula α) → Formula α
  | [] => d
  | [φ] => φ
  | φ :: ψ :: l => .and φ (conjList d (ψ :: l))

/-- Disjunction of a list of formulas, defaulting to `d` on the empty list. -/
def disjList (d : Formula α) : List (Formula α) → Formula α
  | [] => d
  | [φ] => φ
  | φ :: ψ :: l => φ.or (disjList d (ψ :: l))

@[simp] theorem conjList_nil (d : Formula α) : conjList d [] = d := by rfl

@[simp] theorem conjList_singleton (d φ : Formula α) : conjList d [φ] = φ := by rfl

@[simp] theorem conjList_cons_cons (d φ ψ : Formula α) (l : List (Formula α)) :
    conjList d (φ :: ψ :: l) = .and φ (conjList d (ψ :: l)) := by rfl

@[simp] theorem disjList_nil (d : Formula α) : disjList d [] = d := by rfl

@[simp] theorem disjList_singleton (d φ : Formula α) : disjList d [φ] = φ := by rfl

@[simp] theorem disjList_cons_cons (d φ ψ : Formula α) (l : List (Formula α)) :
    disjList d (φ :: ψ :: l) = φ.or (disjList d (ψ :: l)) := by rfl

/-- The set of all subformulas of `φ` (`Sub(φ)`, `main.tex:674`). -/
def subformulas : Formula α → Set (Formula α)
  | .atom p => {.atom p}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .box φ => insert (.box φ) φ.subformulas
  | .reach φ ψ => insert (.reach φ ψ) (φ.subformulas ∪ ψ.subformulas)

@[simp] theorem subformulas_atom (p : α) : (atom p).subformulas = {atom p} := by rfl

@[simp] theorem subformulas_neg (φ : Formula α) :
    (neg φ).subformulas = insert (neg φ) φ.subformulas := by rfl

@[simp] theorem subformulas_and (φ ψ : Formula α) :
    (and φ ψ).subformulas = insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

@[simp] theorem subformulas_box (φ : Formula α) :
    (box φ).subformulas = insert (box φ) φ.subformulas := by rfl

@[simp] theorem subformulas_reach (φ ψ : Formula α) :
    (reach φ ψ).subformulas = insert (reach φ ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Subformulas of an implication `φ → ψ`. -/
theorem subformulas_imp (φ ψ : Formula α) :
    (φ.imp ψ).subformulas =
      insert (φ.imp ψ) (insert (φ.and ψ.neg) (φ.subformulas ∪ insert ψ.neg ψ.subformulas)) := by
  rfl

/-- Subformulas of a diamond formula `◇ φ`. -/
theorem subformulas_diamond (φ : Formula α) :
    φ.diamond.subformulas =
      insert φ.diamond (insert φ.neg.box (insert φ.neg φ.subformulas)) := by
  rfl

/-- Every formula is a subformula of itself. -/
theorem self_mem_subformulas (φ : Formula α) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- `□ ¬ φ` is a subformula of `◇ φ`. -/
theorem box_neg_mem_subformulas_diamond (φ : Formula α) :
    φ.neg.box ∈ φ.diamond.subformulas := by
  rw [subformulas_diamond]
  exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- `φ` is a subformula of `◇ φ`. -/
theorem mem_subformulas_diamond (φ : Formula α) :
    φ ∈ φ.diamond.subformulas := by
  rw [subformulas_diamond]
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ φ.self_mem_subformulas))

/-- `◇ φ` is distinct from `¬ □ p` for an atomic proposition `p`. -/
theorem diamond_ne_neg_box_atom (φ : Formula α) (p : α) :
    φ.diamond ≠ (Formula.atom p).box.neg := by
  intro h; cases h

/-- `◇ φ` is distinct from `¬ p` for an atomic proposition `p`. -/
theorem diamond_ne_neg_atom (φ : Formula α) (p : α) :
    φ.diamond ≠ (Formula.atom p).neg := by
  intro h; cases h

/-- Every formula has finitely many subformulas. -/
theorem subformulas_finite (φ : Formula α) : φ.subformulas.Finite := by
  induction φ with
  | atom p => exact Set.finite_singleton _
  | neg φ ih => exact ih.insert _
  | and φ ψ ih₁ ih₂ => exact (ih₁.union ih₂).insert _
  | box φ ih => exact ih.insert _
  | reach φ ψ ih₁ ih₂ => exact (ih₁.union ih₂).insert _

/-- The subformula relation is transitive. -/
theorem subformulas_subset_of_mem {φ ψ : Formula α} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom p =>
    simp only [subformulas_atom, Set.mem_singleton_iff] at h
    rw [h]
  | neg φ ih =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact (ih h).trans (Set.subset_insert _ _)
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact Set.Subset.rfl
    · exact (ih₁ h).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
    · exact (ih₂ h).trans (Set.subset_union_right.trans (Set.subset_insert _ _))
  | box φ ih =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · exact (ih h).trans (Set.subset_insert _ _)
  | reach φ₁ φ₂ ih₁ ih₂ =>
    rcases h with rfl | h | h
    · exact Set.Subset.rfl
    · exact (ih₁ h).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
    · exact (ih₂ h).trans (Set.subset_union_right.trans (Set.subset_insert _ _))

/-- Predicate asserting that `φ` is not a negation formula (`φ ≠ ¬ ψ`). -/
def IsNotNeg : Formula α → Prop
  | .neg _ => False
  | _ => True

@[simp] theorem isNotNeg_atom (p : α) : (atom p).IsNotNeg := by trivial
@[simp] theorem isNotNeg_neg (φ : Formula α) : ¬ (neg φ).IsNotNeg := by exact id
@[simp] theorem isNotNeg_and (φ ψ : Formula α) : (and φ ψ).IsNotNeg := by trivial
@[simp] theorem isNotNeg_box (φ : Formula α) : (box φ).IsNotNeg := by trivial
@[simp] theorem isNotNeg_reach (φ ψ : Formula α) : (reach φ ψ).IsNotNeg := by trivial

/-- Classical propositional tautologies in `ℒ_γ`: formulas evaluating to `true` under every
Boolean valuation respecting `¬` and `∧`. -/
def IsTautology (φ : Formula α) : Prop :=
  ∀ v : Formula α → Bool,
    (∀ ψ, v (.neg ψ) = !v ψ) →
    (∀ ψ χ, v (.and ψ χ) = (v ψ && v χ)) →
    v φ = true

/-- Construct a proof that `φ` is a propositional tautology from Boolean evaluation. -/
theorem IsTautology.mk {φ : Formula α}
    (h : ∀ v : Formula α → Bool,
      (∀ ψ, v (.neg ψ) = !v ψ) →
      (∀ ψ χ, v (.and ψ χ) = (v ψ && v χ)) →
      v φ = true) : φ.IsTautology :=
  h

/-- Evaluate a propositional tautology under a Boolean valuation respecting `¬` and `∧`. -/
theorem IsTautology.apply {φ : Formula α} (h : φ.IsTautology) (v : Formula α → Bool)
    (hneg : ∀ ψ, v (.neg ψ) = !v ψ) (hand : ∀ ψ χ, v (.and ψ χ) = (v ψ && v χ)) :
    v φ = true :=
  h v hneg hand

/-- Boolean evaluation of disjunction `φ ∨ ψ`. -/
theorem bool_eval_or {v : Formula α → Bool}
    (hneg : ∀ ψ, v (.neg ψ) = !v ψ) (hand : ∀ ψ χ, v (.and ψ χ) = (v ψ && v χ))
    (φ ψ : Formula α) : v (φ.or ψ) = (v φ || v ψ) := by
  simp [or, hneg, hand]

/-- Boolean evaluation of implication `φ → ψ`. -/
theorem bool_eval_imp {v : Formula α → Bool}
    (hneg : ∀ ψ, v (.neg ψ) = !v ψ) (hand : ∀ ψ χ, v (.and ψ χ) = (v ψ && v χ))
    (φ ψ : Formula α) : v (φ.imp ψ) = (!v φ || v ψ) := by
  simp [imp, hneg, hand]

/-- Boolean evaluation of bi-implication `φ ↔ ψ`. -/
theorem bool_eval_iff {v : Formula α → Bool}
    (hneg : ∀ ψ, v (.neg ψ) = !v ψ) (hand : ∀ ψ χ, v (.and ψ χ) = (v ψ && v χ))
    (φ ψ : Formula α) : v (φ.iff ψ) = (v φ == v ψ) := by
  simp only [iff, hand, bool_eval_imp hneg hand]
  cases v φ <;> cases v ψ <;> rfl

/-- Boolean evaluation of diamond `◇ φ`. -/
theorem bool_eval_diamond {v : Formula α → Bool}
    (hneg : ∀ ψ, v (.neg ψ) = !v ψ) (φ : Formula α) :
    v φ.diamond = !v φ.neg.box :=
  hneg φ.neg.box

/-- Boolean evaluation of `conjList`. -/
theorem bool_eval_conjList {v : Formula α → Bool}
    (hand : ∀ ψ χ, v (.and ψ χ) = (v ψ && v χ))
    (d : Formula α) (l : List (Formula α)) (hl : l ≠ []) :
    v (conjList d l) = true ↔ ∀ φ ∈ l, v φ = true := by
  match l with
  | [] => exact absurd rfl hl
  | [φ] => simp
  | φ :: ψ :: rest =>
    rw [conjList_cons_cons, hand, Bool.and_eq_true,
      bool_eval_conjList hand d (ψ :: rest) (List.cons_ne_nil _ _)]
    simp

/-- Boolean evaluation of `disjList`. -/
theorem bool_eval_disjList {v : Formula α → Bool}
    (hneg : ∀ ψ, v (.neg ψ) = !v ψ) (hand : ∀ ψ χ, v (.and ψ χ) = (v ψ && v χ))
    (d : Formula α) (l : List (Formula α)) (hl : l ≠ []) :
    v (disjList d l) = true ↔ ∃ φ ∈ l, v φ = true := by
  match l with
  | [] => exact absurd rfl hl
  | [φ] => simp
  | φ :: ψ :: rest =>
    rw [disjList_cons_cons, bool_eval_or hneg hand, Bool.or_eq_true,
      bool_eval_disjList hneg hand d (ψ :: rest) (List.cons_ne_nil _ _)]
    simp

end Formula

/-- The two target reachability logics of Section 5 (`main.tex:549-570`):
Alexandroff reachability logic `ALR` and polyhedral reachability logic `PLR`. -/
inductive Logic where
  /-- Alexandroff reachability logic (`S4` + Axiom 1, Axiom 2, Rule 1, Rule 2). -/
  | ALR
  /-- Polyhedral reachability logic (`ALR` + Grzegorczyk axiom `Grz`). -/
  | PLR
  deriving DecidableEq

/-- Hilbert-style derivability `Λ ⊢ φ` for `Λ ∈ {ALR, PLR}` (`main.tex:549-570`). -/
inductive Provable {α : Type*} (Λ : Logic) : Formula α → Prop where
  /-- All classical propositional tautologies. -/
  | taut {φ : Formula α} : φ.IsTautology → Provable Λ φ
  /-- Modus Ponens. -/
  | mp {φ ψ : Formula α} : Provable Λ (φ.imp ψ) → Provable Λ φ → Provable Λ ψ
  /-- Modal distribution axiom `K`: `□ (φ → ψ) → (□ φ → □ ψ)`. -/
  | axK (φ ψ : Formula α) :
      Provable Λ ((Formula.box (φ.imp ψ)).imp ((Formula.box φ).imp (Formula.box ψ)))
  /-- Reflexivity axiom `T`: `□ φ → φ`. -/
  | axT (φ : Formula α) : Provable Λ ((Formula.box φ).imp φ)
  /-- Transitivity axiom `4`: `□ φ → □ □ φ`. -/
  | ax4 (φ : Formula α) : Provable Λ ((Formula.box φ).imp (Formula.box (Formula.box φ)))
  /-- Necessitation rule `Nec`: from `⊢ φ` infer `⊢ □ φ`. -/
  | nec {φ : Formula α} : Provable Λ φ → Provable Λ (.box φ)
  /-- Reachability Axiom 1 (`main.tex:555`): `ψ ∨ (φ ∧ γ(φ, ψ)) → □ (φ → γ(φ, ψ))`. -/
  | ax1 (φ ψ : Formula α) :
      Provable Λ ((ψ.or (φ.and (φ.reach ψ))).imp (φ.imp (φ.reach ψ)).box)
  /-- Reachability Axiom 2 (`main.tex:557`): `◇ (φ ∧ γ(φ, ψ)) → γ(φ, ψ)`. -/
  | ax2 (φ ψ : Formula α) :
      Provable Λ ((φ.and (φ.reach ψ)).diamond.imp (φ.reach ψ))
  /-- Reachability Rule 1 (`main.tex:559-560`): monotonicity of `γ`. -/
  | rule1 {φ φ' ψ ψ' : Formula α} :
      Provable Λ (φ.imp φ') → Provable Λ (ψ.imp ψ') →
      Provable Λ ((φ.reach ψ).imp (φ'.reach ψ'))
  /-- Reachability Rule 2 (`main.tex:563-564`): induction rule for `γ`. -/
  | rule2 {φ ψ : Formula α} :
      Provable Λ (ψ.imp (φ.imp ψ).box) →
      Provable Λ ((φ.and (φ.and ψ).diamond).imp ψ) →
      Provable Λ ((φ.reach ψ).imp (φ.and ψ).diamond)
  /-- Grzegorczyk axiom `Grz` (`main.tex:569`), present in `PLR`:
  `□ (□ (φ → □ φ) → φ) → □ φ`. -/
  | axGrz (φ : Formula α) :
      Λ = .PLR →
      Provable Λ ((((φ.imp φ.box).box.imp φ).box).imp φ.box)

namespace Provable

variable {α : Type*} {Λ : Logic}

/-- Convenience constructor for provable propositional tautologies from Boolean evaluation. -/
theorem taut_of_eval {φ : Formula α}
    (h : ∀ v : Formula α → Bool,
      (∀ ψ, v (.neg ψ) = !v ψ) →
      (∀ ψ χ, v (.and ψ χ) = (v ψ && v χ)) →
      v φ = true) : Provable Λ φ :=
  .taut (.mk h)

/-- Every theorem of `ALR` is a theorem of `PLR`. -/
theorem of_alr {φ : Formula α} (h : Provable .ALR φ) : Provable Λ φ := by
  induction h with
  | taut ht => exact .taut ht
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axK φ ψ => exact .axK φ ψ
  | axT φ => exact .axT φ
  | ax4 φ => exact .ax4 φ
  | nec _ ih => exact .nec ih
  | ax1 φ ψ => exact .ax1 φ ψ
  | ax2 φ ψ => exact .ax2 φ ψ
  | rule1 _ _ ih₁ ih₂ => exact .rule1 ih₁ ih₂
  | rule2 _ _ ih₁ ih₂ => exact .rule2 ih₁ ih₂
  | axGrz _ h => cases h

/-- Implication transitivity. -/
theorem imp_trans {φ ψ χ : Formula α}
    (h₁ : Provable Λ (φ.imp ψ)) (h₂ : Provable Λ (ψ.imp χ)) :
    Provable Λ (φ.imp χ) := by
  have ht : Provable Λ ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) := .taut fun v hn ha => by
    simp only [Formula.imp, hn, ha]
    cases v φ <;> cases v ψ <;> cases v χ <;> rfl
  exact .mp (.mp ht h₁) h₂

/-- Identity implication `⊢ φ → φ`. -/
theorem imp_refl (φ : Formula α) : Provable Λ (φ.imp φ) :=
  .taut fun v hn ha => by simp only [Formula.imp, hn, ha]; cases v φ <;> rfl

/-- Contraposition: `⊢ φ → ψ` implies `⊢ ¬ ψ → ¬ φ`. -/
theorem contrapose {φ ψ : Formula α} (h : Provable Λ (φ.imp ψ)) :
    Provable Λ (ψ.neg.imp φ.neg) := by
  have ht : Provable Λ ((φ.imp ψ).imp (ψ.neg.imp φ.neg)) := .taut fun v hn ha => by
    simp only [Formula.imp, hn, ha]
    cases v φ <;> cases v ψ <;> rfl
  exact .mp ht h

/-- Monotonicity of `□`: `⊢ φ → ψ` implies `⊢ □ φ → □ ψ`. -/
theorem box_mono {φ ψ : Formula α} (h : Provable Λ (φ.imp ψ)) :
    Provable Λ (φ.box.imp ψ.box) :=
  .mp (.axK φ ψ) (.nec h)

/-- Monotonicity of `◇`: `⊢ φ → ψ` implies `⊢ ◇ φ → ◇ ψ`. -/
theorem diamond_mono {φ ψ : Formula α} (h : Provable Λ (φ.imp ψ)) :
    Provable Λ (φ.diamond.imp ψ.diamond) :=
  contrapose (box_mono (contrapose h))

/-- Distribution of `□` over conjunction (converse): `⊢ □ φ ∧ □ ψ → □ (φ ∧ ψ)`. -/
theorem box_and_intro (φ ψ : Formula α) :
    Provable Λ ((φ.box.and ψ.box).imp (φ.and ψ).box) := by
  have h1 : Provable Λ (φ.imp (ψ.imp (φ.and ψ))) := .taut fun v hn ha => by
    simp only [Formula.imp, hn, ha]
    cases v φ <;> cases v ψ <;> rfl
  have h2 : Provable Λ (φ.box.imp (ψ.imp (φ.and ψ)).box) := box_mono h1
  have h3 : Provable Λ ((ψ.imp (φ.and ψ)).box.imp (ψ.box.imp (φ.and ψ).box)) :=
    .axK ψ (φ.and ψ)
  have h4 : Provable Λ (φ.box.imp (ψ.box.imp (φ.and ψ).box)) := imp_trans h2 h3
  have ht : Provable Λ ((φ.box.imp (ψ.box.imp (φ.and ψ).box)).imp
      ((φ.box.and ψ.box).imp (φ.and ψ).box)) := .taut fun v hn ha => by
    simp only [Formula.imp, hn, ha]
    cases v φ.box <;> cases v ψ.box <;> cases v (φ.and ψ).box <;> rfl
  exact .mp ht h4

/-- If `⊢ φ₁ ∧ ... ∧ φₙ → ψ`, then `⊢ □ φ₁ ∧ ... ∧ □ φₙ → □ ψ` (in list form). -/
theorem box_conjList_imp_box {d : Formula α} {l : List (Formula α)} {ψ : Formula α}
    (hl : l ≠ []) (h : Provable Λ ((Formula.conjList d l).imp ψ)) :
    Provable Λ ((Formula.conjList d.box (l.map Formula.box)).imp ψ.box) := by
  match l with
  | [] => exact absurd rfl hl
  | [φ] => exact box_mono h
  | φ :: χ :: rest =>
    have hcur : Provable Λ (φ.imp ((Formula.conjList d (χ :: rest)).imp ψ)) := by
      have ht : Provable Λ (((φ.and (Formula.conjList d (χ :: rest))).imp ψ).imp
          (φ.imp ((Formula.conjList d (χ :: rest)).imp ψ))) := .taut fun v hn ha => by
        simp only [Formula.imp, hn, ha]
        cases v φ <;> cases v (Formula.conjList d (χ :: rest)) <;> cases v ψ <;> rfl
      exact .mp ht h
    have hbox1 : Provable Λ (φ.box.imp ((Formula.conjList d (χ :: rest)).imp ψ).box) :=
      box_mono hcur
    have hbox2 : Provable Λ (((Formula.conjList d (χ :: rest)).imp ψ).box.imp
        ((Formula.conjList d (χ :: rest)).box.imp ψ.box)) :=
      .axK _ _
    have hih : Provable Λ ((Formula.conjList d.box ((χ :: rest).map Formula.box)).imp
        (Formula.conjList d (χ :: rest)).box) :=
      box_conjList_imp_box (List.cons_ne_nil _ _) (imp_refl _)
    have hcomb : Provable Λ (φ.box.imp
        ((Formula.conjList d (χ :: rest)).box.imp ψ.box)) :=
      imp_trans hbox1 hbox2
    have ht : Provable Λ (
        (φ.box.imp ((Formula.conjList d (χ :: rest)).box.imp ψ.box)).imp
        (((Formula.conjList d.box ((χ :: rest).map Formula.box)).imp
            (Formula.conjList d (χ :: rest)).box).imp
          ((φ.box.and (Formula.conjList d.box ((χ :: rest).map Formula.box))).imp
            ψ.box))) := .taut fun v hn ha => by
      simp only [Formula.imp, hn, ha]
      cases v φ.box <;>
        cases v (Formula.conjList d.box ((χ :: rest).map Formula.box)) <;>
        cases v (Formula.conjList d (χ :: rest)).box <;>
        cases v ψ.box <;> rfl
    simpa [List.map, Formula.conjList_cons_cons] using .mp (.mp ht hcomb) hih

/-- **Lemma `lem:diamU`** (`main.tex:648-654`): `γ(φ, ψ) → ◇ φ` is a theorem of `ALR`
(and hence of `PLR`). -/
theorem reach_imp_diamond (φ ψ : Formula α) :
    Provable Λ ((φ.reach ψ).imp φ.diamond) := by
  let top : Formula α := φ.topOf
  have hψ_top : Provable Λ (ψ.imp top) := .taut fun v hn ha => by
    simp only [top, Formula.topOf, Formula.or, Formula.imp, hn, ha]
    cases v ψ <;> cases v φ <;> rfl
  have hr1 : Provable Λ ((φ.reach ψ).imp (φ.reach top)) :=
    .rule1 (imp_refl φ) hψ_top
  have hprem1 : Provable Λ (top.imp (φ.imp top).box) := by
    have hnec : Provable Λ (φ.imp top).box := .nec (.taut fun v hn ha => by
      simp only [top, Formula.topOf, Formula.or, Formula.imp, hn, ha]
      cases v φ <;> rfl)
    have ht : Provable Λ ((φ.imp top).box.imp (top.imp (φ.imp top).box)) :=
      .taut fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha]
        cases v (φ.imp top).box <;> cases v top <;> rfl
    exact .mp ht hnec
  have hprem2 : Provable Λ ((φ.and (φ.and top).diamond).imp top) :=
    .taut fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha, ha]
      have htop : v top = true := by
        simp only [top, Formula.topOf, Formula.bool_eval_or hn ha, hn]
        cases v φ <;> rfl
      simp [htop]
  have hr2 : Provable Λ ((φ.reach top).imp (φ.and top).diamond) :=
    .rule2 hprem1 hprem2
  have hproj : Provable Λ ((φ.and top).diamond.imp φ.diamond) :=
    diamond_mono (.taut fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha, ha]
      cases v φ <;> cases v top <;> rfl)
  exact imp_trans hr1 (imp_trans hr2 hproj)

/-- Derived Grzegorczyk diamond schema in `PLR` (`main.tex:862`):
`PLR ⊢ ◇ φ → ◇ (φ ∧ ¬ ◇ (¬ φ ∧ ◇ φ))`. -/
theorem grz_diamond (φ : Formula α) :
    Provable .PLR (φ.diamond.imp
      (φ.and (φ.neg.and φ.diamond).diamond.neg).diamond) := by
  set ψ : Formula α := φ.neg
  have hgrz : Provable .PLR
      ((((ψ.imp ψ.box).box.imp ψ).box).imp ψ.box) := .axGrz ψ rfl
  have hstep1 : Provable .PLR
      ((ψ.imp ψ.box).imp (φ.neg.and φ.diamond).neg) := .taut fun v hn ha => by
    simp only [Formula.bool_eval_imp hn ha, Formula.diamond, ψ, hn, ha]
    cases v φ <;> cases v φ.neg.box <;> rfl
  have hstep2 : Provable .PLR
      ((ψ.imp ψ.box).box.imp (φ.neg.and φ.diamond).neg.box) :=
    box_mono hstep1
  have hstep3 : Provable .PLR
      ((φ.and (φ.neg.and φ.diamond).diamond.neg).neg.imp
        ((ψ.imp ψ.box).box.imp ψ)) := by
    have ht : Provable .PLR (
        ((ψ.imp ψ.box).box.imp (φ.neg.and φ.diamond).neg.box).imp
        ((φ.and (φ.neg.and φ.diamond).diamond.neg).neg.imp
          ((ψ.imp ψ.box).box.imp ψ))) := .taut fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha, Formula.diamond, ψ, hn, ha]
      cases v φ <;>
        cases v (φ.neg.and φ.neg.box.neg).neg.box <;>
        cases v (φ.neg.imp φ.neg.box).box <;> rfl
    exact .mp ht hstep2
  have hstep4 : Provable .PLR
      ((φ.and (φ.neg.and φ.diamond).diamond.neg).neg.box.imp ψ.box) :=
    imp_trans (box_mono hstep3) hgrz
  exact contrapose hstep4

/-- Derived Grzegorczyk box-contrapositive schema in `PLR`:
`PLR ⊢ ¬ □ φ → ◇ (□ (φ → □ φ) ∧ ¬ φ)`. -/
theorem grz_box_contra (φ : Formula α) :
    Provable .PLR (φ.box.neg.imp
      ((φ.imp φ.box).box.and φ.neg).diamond) := by
  have hgrz : Provable .PLR
      ((((φ.imp φ.box).box.imp φ).box).imp φ.box) := .axGrz φ rfl
  have heq : Provable .PLR
      (((φ.imp φ.box).box.and φ.neg).neg.imp
        ((φ.imp φ.box).box.imp φ)) := .taut fun v hn ha => by
    simp only [Formula.bool_eval_imp hn ha, hn, ha]
    cases v (φ.imp φ.box).box <;> cases v φ <;> rfl
  exact contrapose (imp_trans (box_mono heq) hgrz)

end Provable

end Papers.arxiv_2406_16056
