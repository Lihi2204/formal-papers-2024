module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Pezlar, "A logic of judgmental
   existence and its relation to proof irrelevance", arXiv:2405.14481 (v1),
   https://arxiv.org/abs/2405.14481v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs

import Mathlib.Tactic.SplitIfs

/-!
# Computational Proof Expressions, Proof Terms, and Capture-Avoiding Substitution

Formalization of the named proof-expression syntax, the proof-term subgrammar, free-variable
calculi, fresh-variable bounds, size-preserving variable renaming, and capture-avoiding single
substitution $[u/x]e$ from Ivo Pezlar, *A logic of judgmental existence and its relation to
proof irrelevance* (`arXiv:2405.14481v1`), verified under standard Lean axioms.

## Main declarations

- `Expr`, `Expr.size`, `Expr.IsTerm`, `Expr.isTermBool`: proof expressions, syntactic size, and
  the decidable proof-term subgrammar predicate.
- `Expr.freeVars`, `Expr.FreeVar`, `Expr.maxVar`: free-variable lists, free-occurrence predicate,
  and upper variable-index bounds.
- `Expr.renameVar`, `Expr.subst`, `Expr.IsTerm.subst`: size-preserving variable renaming,
  capture-avoiding term substitution $[u/x]e$ with full binder unfolding equations, and
  preservation of `Expr.IsTerm`.

## Source correspondence

- `main.tex`, Section 3.1 (lines 911–921): `Expr`, `Expr.size`,
  `Expr.isTermBool`, `Expr.IsTerm`.
- `main.tex`, Section 3.2.1 (lines 1126–1140): `Expr.freeVars`,
  `Expr.FreeVar`, `Expr.maxVar`, `Expr.renameVar`, `Expr.subst`, `Expr.IsTerm.subst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14481

/-! ### Named Proof Expressions and the Proof-Term Subgrammar -/

/-- Named proof expressions of the computational calculus, comprising proof terms (`var`, `lam`,
`ap`, `box`) and proof-irrelevant existential expressions (`letBox`, `lamJ`, `apJ`, `boxJ`,
`letBoxJ`). -/
inductive Expr : Type
  /-- Proof variable $x$. -/
  | var (x : Nat) : Expr
  /-- Proof-relevant abstraction $\lambda x.\, t$. -/
  | lam (x : Nat) (t : Expr) : Expr
  /-- Proof-relevant application $\mathsf{ap}(e_1, e_2)$. -/
  | ap (e₁ e₂ : Expr) : Expr
  /-- Proof-relevant modality witness $\langle e \rangle$. -/
  | box (e : Expr) : Expr
  /-- Modality elimination $\mathsf{let}\;\langle x \rangle\;\mathsf{be}\;t\;\mathsf{in}\;e$. -/
  | letBox (x : Nat) (t e : Expr) : Expr
  /-- Proof-irrelevant abstraction $\lambda_{\mathrm{j}} x.\, e$. -/
  | lamJ (x : Nat) (e : Expr) : Expr
  /-- Proof-irrelevant application $\mathsf{ap}_{\mathrm{j}}(e_1, e_2)$. -/
  | apJ (e₁ e₂ : Expr) : Expr
  /-- Proof-irrelevant modality witness $\langle e \rangle_{\mathrm{j}}$. -/
  | boxJ (e : Expr) : Expr
  /-- Proof-irrelevant modality elimination
  $\mathsf{let}\;\langle x \rangle_{\mathrm{j}}\;\mathsf{be}\;e_1\;\mathsf{in}\;e_2$. -/
  | letBoxJ (x : Nat) (e₁ e₂ : Expr) : Expr
  deriving DecidableEq

namespace Expr

/-- Default expression `.var 0`. -/
instance instInhabited : Inhabited Expr := ⟨.var 0⟩

/-- `Expr` has distinct variables `.var 0` and `.var 1`. -/
instance instNontrivial : Nontrivial Expr := ⟨⟨.var 0, .var 1, by simp⟩⟩

/-- Syntactic node count of an expression. -/
def size : Expr → Nat
  | .var _ => 1
  | .lam _ t | .box t | .lamJ _ t | .boxJ t => t.size + 1
  | .ap e₁ e₂ | .letBox _ e₁ e₂ | .apJ e₁ e₂ | .letBoxJ _ e₁ e₂ => e₁.size + e₂.size + 1

/-- Definitional unfolding of `Expr.size`. -/
theorem size_def (e : Expr) :
    e.size = match e with
      | .var _ => 1
      | .lam _ t | .box t | .lamJ _ t | .boxJ t => t.size + 1
      | .ap e₁ e₂ | .letBox _ e₁ e₂ | .apJ e₁ e₂ | .letBoxJ _ e₁ e₂ =>
          e₁.size + e₂.size + 1 := by cases e <;> rfl

/-- Size of `.var x`. -/
@[simp, grind =] theorem size_var (x : Nat) : (var x).size = 1 := by rfl
/-- Size of `.lam x t`. -/
@[simp, grind =] theorem size_lam (x : Nat) (t : Expr) : (lam x t).size = t.size + 1 := by rfl
/-- Size of `.ap e₁ e₂`. -/
@[simp, grind =] theorem size_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).size = e₁.size + e₂.size + 1 := by rfl
/-- Size of `.box e`. -/
@[simp, grind =] theorem size_box (e : Expr) : (box e).size = e.size + 1 := by rfl
/-- Size of `.letBox x t e`. -/
@[simp, grind =] theorem size_letBox (x : Nat) (t e : Expr) :
    (letBox x t e).size = t.size + e.size + 1 := by rfl
/-- Size of `.lamJ x e`. -/
@[simp, grind =] theorem size_lamJ (x : Nat) (e : Expr) : (lamJ x e).size = e.size + 1 := by rfl
/-- Size of `.apJ e₁ e₂`. -/
@[simp, grind =] theorem size_apJ (e₁ e₂ : Expr) :
    (apJ e₁ e₂).size = e₁.size + e₂.size + 1 := by rfl
/-- Size of `.boxJ e`. -/
@[simp, grind =] theorem size_boxJ (e : Expr) : (boxJ e).size = e.size + 1 := by rfl
/-- Size of `.letBoxJ x e₁ e₂`. -/
@[simp, grind =] theorem size_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).size = e₁.size + e₂.size + 1 := by rfl

/-- Every expression has positive syntactic size. -/
@[simp] theorem size_pos (e : Expr) : 0 < e.size := by cases e <;> simp

/-- Boolean recognizer for the subgrammar of proof terms $t ::= x \mid \lambda x.t \mid
\mathsf{ap}(t,t') \mid \langle e \rangle$. -/
def isTermBool : Expr → Bool
  | .var _ | .box _ => true
  | .lam _ t => t.isTermBool
  | .ap e₁ e₂ => e₁.isTermBool && e₂.isTermBool
  | .letBox _ _ _ | .lamJ _ _ | .apJ _ _ | .boxJ _ | .letBoxJ _ _ _ => false

/-- `isTermBool` on `.var x`. -/
@[simp] theorem isTermBool_var (x : Nat) : (var x).isTermBool = true := by rfl
/-- `isTermBool` on `.lam x t`. -/
@[simp] theorem isTermBool_lam (x : Nat) (t : Expr) :
    (lam x t).isTermBool = t.isTermBool := by rfl
/-- `isTermBool` on `.ap e₁ e₂`. -/
@[simp] theorem isTermBool_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).isTermBool = (e₁.isTermBool && e₂.isTermBool) := by rfl
/-- `isTermBool` on `.box e`. -/
@[simp] theorem isTermBool_box (e : Expr) : (box e).isTermBool = true := by rfl
/-- `isTermBool` on `.letBox x t e`. -/
@[simp] theorem isTermBool_letBox (x : Nat) (t e : Expr) :
    (letBox x t e).isTermBool = false := by rfl
/-- `isTermBool` on `.lamJ x e`. -/
@[simp] theorem isTermBool_lamJ (x : Nat) (e : Expr) : (lamJ x e).isTermBool = false := by rfl
/-- `isTermBool` on `.apJ e₁ e₂`. -/
@[simp] theorem isTermBool_apJ (e₁ e₂ : Expr) : (apJ e₁ e₂).isTermBool = false := by rfl
/-- `isTermBool` on `.boxJ e`. -/
@[simp] theorem isTermBool_boxJ (e : Expr) : (boxJ e).isTermBool = false := by rfl
/-- `isTermBool` on `.letBoxJ x e₁ e₂`. -/
@[simp] theorem isTermBool_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).isTermBool = false := by rfl

/-- Proposition-valued predicate carving out proof terms within `Expr`. -/
def IsTerm : Expr → Prop
  | .var _ | .box _ => True
  | .lam _ t => t.IsTerm
  | .ap e₁ e₂ => e₁.IsTerm ∧ e₂.IsTerm
  | .letBox _ _ _ | .lamJ _ _ | .apJ _ _ | .boxJ _ | .letBoxJ _ _ _ => False

/-- Definitional unfolding of `Expr.IsTerm`. -/
theorem isTerm_def (e : Expr) :
    e.IsTerm = match e with
      | .var _ | .box _ => True
      | .lam _ t => t.IsTerm
      | .ap e₁ e₂ => e₁.IsTerm ∧ e₂.IsTerm
      | .letBox _ _ _ | .lamJ _ _ | .apJ _ _ | .boxJ _ | .letBoxJ _ _ _ => False := by
  cases e <;> rfl

/-- Variables are proof terms. -/
@[simp] theorem isTerm_var (x : Nat) : (var x).IsTerm := by trivial
/-- Proof-relevant abstractions are proof terms iff their bodies are proof terms. -/
@[simp] theorem isTerm_lam (x : Nat) (t : Expr) : (lam x t).IsTerm ↔ t.IsTerm := by rfl
/-- Proof-relevant applications are proof terms iff both subexpressions are proof terms. -/
@[simp] theorem isTerm_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).IsTerm ↔ e₁.IsTerm ∧ e₂.IsTerm := by rfl
/-- Boxed expressions $\langle e \rangle$ are proof terms. -/
@[simp] theorem isTerm_box (e : Expr) : (box e).IsTerm := by trivial
/-- `letBox` expressions are not proof terms. -/
@[simp] theorem not_isTerm_letBox (x : Nat) (t e : Expr) : ¬ (letBox x t e).IsTerm := by
  rw [isTerm_def]; exact False.elim
/-- `lamJ` expressions are not proof terms. -/
@[simp] theorem not_isTerm_lamJ (x : Nat) (e : Expr) : ¬ (lamJ x e).IsTerm := by
  rw [isTerm_def]; exact False.elim
/-- `apJ` expressions are not proof terms. -/
@[simp] theorem not_isTerm_apJ (e₁ e₂ : Expr) : ¬ (apJ e₁ e₂).IsTerm := by
  rw [isTerm_def]; exact False.elim
/-- `boxJ` expressions are not proof terms. -/
@[simp] theorem not_isTerm_boxJ (e : Expr) : ¬ (boxJ e).IsTerm := by
  rw [isTerm_def]; exact False.elim
/-- `letBoxJ` expressions are not proof terms. -/
@[simp] theorem not_isTerm_letBoxJ (x : Nat) (e₁ e₂ : Expr) : ¬ (letBoxJ x e₁ e₂).IsTerm := by
  rw [isTerm_def]; exact False.elim

/-- `Expr.isTermBool` reflects `Expr.IsTerm`. -/
@[simp] theorem isTermBool_eq_true_iff (e : Expr) : e.isTermBool = true ↔ e.IsTerm := by
  induction e <;> simp [*]

/-- `Expr.isTermBool = false` characterizes non-term expressions. -/
@[simp] theorem isTermBool_eq_false_iff (e : Expr) : e.isTermBool = false ↔ ¬ e.IsTerm := by
  rw [← isTermBool_eq_true_iff, Bool.eq_false_iff]

/-- Decidability of `Expr.IsTerm` via `Expr.isTermBool`. -/
instance instDecidablePredIsTerm : DecidablePred Expr.IsTerm :=
  fun e ↦ decidable_of_iff (e.isTermBool = true) e.isTermBool_eq_true_iff

/-! ### Free Variables, Variable Bounds, Renaming, and Capture-Avoiding Substitution -/

/-- List of free variable indices occurring in an expression. -/
def freeVars : Expr → List Nat
  | .var x => [x]
  | .lam x t | .lamJ x t => t.freeVars.filter (· != x)
  | .ap e₁ e₂ | .apJ e₁ e₂ => e₁.freeVars ++ e₂.freeVars
  | .box e | .boxJ e => e.freeVars
  | .letBox x e₁ e₂ | .letBoxJ x e₁ e₂ => e₁.freeVars ++ e₂.freeVars.filter (· != x)

/-- Definitional unfolding of `Expr.freeVars`. -/
theorem freeVars_def (e : Expr) :
    e.freeVars = match e with
      | .var x => [x]
      | .lam x t | .lamJ x t => t.freeVars.filter (· != x)
      | .ap e₁ e₂ | .apJ e₁ e₂ => e₁.freeVars ++ e₂.freeVars
      | .box e | .boxJ e => e.freeVars
      | .letBox x e₁ e₂ | .letBoxJ x e₁ e₂ =>
          e₁.freeVars ++ e₂.freeVars.filter (· != x) := by cases e <;> rfl

/-- Free variables of `.var x`. -/
@[simp] theorem freeVars_var (x : Nat) : (var x).freeVars = [x] := by rfl
/-- Free variables of `.lam x t`. -/
@[simp] theorem freeVars_lam (x : Nat) (t : Expr) :
    (lam x t).freeVars = t.freeVars.filter (· != x) := by rfl
/-- Free variables of `.ap e₁ e₂`. -/
@[simp] theorem freeVars_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).freeVars = e₁.freeVars ++ e₂.freeVars := by rfl
/-- Free variables of `.box e`. -/
@[simp] theorem freeVars_box (e : Expr) : (box e).freeVars = e.freeVars := by rfl
/-- Free variables of `.letBox x t e`. -/
@[simp] theorem freeVars_letBox (x : Nat) (t e : Expr) :
    (letBox x t e).freeVars = t.freeVars ++ e.freeVars.filter (· != x) := by rfl
/-- Free variables of `.lamJ x e`. -/
@[simp] theorem freeVars_lamJ (x : Nat) (e : Expr) :
    (lamJ x e).freeVars = e.freeVars.filter (· != x) := by rfl
/-- Free variables of `.apJ e₁ e₂`. -/
@[simp] theorem freeVars_apJ (e₁ e₂ : Expr) :
    (apJ e₁ e₂).freeVars = e₁.freeVars ++ e₂.freeVars := by rfl
/-- Free variables of `.boxJ e`. -/
@[simp] theorem freeVars_boxJ (e : Expr) : (boxJ e).freeVars = e.freeVars := by rfl
/-- Free variables of `.letBoxJ x e₁ e₂`. -/
@[simp] theorem freeVars_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).freeVars = e₁.freeVars ++ e₂.freeVars.filter (· != x) := by rfl

/-- Predicate asserting that `x` occurs free in `e`. -/
def FreeVar (e : Expr) (x : Nat) : Prop := x ∈ e.freeVars

/-- Definitional equality for `Expr.FreeVar`. -/
theorem freeVar_def (e : Expr) (x : Nat) : e.FreeVar x = (x ∈ e.freeVars) := by rfl

/-- Membership characterization of `Expr.FreeVar`. -/
@[simp, grind =] theorem freeVar_iff {e : Expr} {x : Nat} :
    e.FreeVar x ↔ x ∈ e.freeVars := by rfl

/-- Maximum variable index occurring (free or bound) anywhere in an expression. -/
def maxVar : Expr → Nat
  | .var x => x
  | .lam x t | .lamJ x t => max x t.maxVar
  | .ap e₁ e₂ | .apJ e₁ e₂ => max e₁.maxVar e₂.maxVar
  | .box e | .boxJ e => e.maxVar
  | .letBox x e₁ e₂ | .letBoxJ x e₁ e₂ => max x (max e₁.maxVar e₂.maxVar)

/-- Definitional unfolding of `Expr.maxVar`. -/
theorem maxVar_def (e : Expr) :
    e.maxVar = match e with
      | .var x => x
      | .lam x t | .lamJ x t => max x t.maxVar
      | .ap e₁ e₂ | .apJ e₁ e₂ => max e₁.maxVar e₂.maxVar
      | .box e | .boxJ e => e.maxVar
      | .letBox x e₁ e₂ | .letBoxJ x e₁ e₂ =>
          max x (max e₁.maxVar e₂.maxVar) := by cases e <;> rfl

/-- `maxVar` of `.var x`. -/
@[simp] theorem maxVar_var (x : Nat) : (var x).maxVar = x := by rfl
/-- `maxVar` of `.lam x t`. -/
@[simp] theorem maxVar_lam (x : Nat) (t : Expr) :
    (lam x t).maxVar = max x t.maxVar := by rfl
/-- `maxVar` of `.ap e₁ e₂`. -/
@[simp] theorem maxVar_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).maxVar = max e₁.maxVar e₂.maxVar := by rfl
/-- `maxVar` of `.box e`. -/
@[simp] theorem maxVar_box (e : Expr) : (box e).maxVar = e.maxVar := by rfl
/-- `maxVar` of `.letBox x t e`. -/
@[simp] theorem maxVar_letBox (x : Nat) (t e : Expr) :
    (letBox x t e).maxVar = max x (max t.maxVar e.maxVar) := by rfl
/-- `maxVar` of `.lamJ x e`. -/
@[simp] theorem maxVar_lamJ (x : Nat) (e : Expr) :
    (lamJ x e).maxVar = max x e.maxVar := by rfl
/-- `maxVar` of `.apJ e₁ e₂`. -/
@[simp] theorem maxVar_apJ (e₁ e₂ : Expr) :
    (apJ e₁ e₂).maxVar = max e₁.maxVar e₂.maxVar := by rfl
/-- `maxVar` of `.boxJ e`. -/
@[simp] theorem maxVar_boxJ (e : Expr) : (boxJ e).maxVar = e.maxVar := by rfl
/-- `maxVar` of `.letBoxJ x e₁ e₂`. -/
@[simp] theorem maxVar_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).maxVar = max x (max e₁.maxVar e₂.maxVar) := by rfl

/-- Every free variable of `e` is bounded above by `e.maxVar`. -/
theorem le_maxVar_of_mem_freeVars {e : Expr} {x : Nat} (hx : x ∈ e.freeVars) :
    x ≤ e.maxVar := by
  induction e with
  | var y => simp at hx ⊢; omega
  | lam y t ih | lamJ y t ih =>
      simp only [freeVars_lam, freeVars_lamJ, List.mem_filter] at hx
      exact Nat.le_trans (ih hx.1) (Nat.le_max_right _ _)
  | ap e₁ e₂ ih₁ ih₂ | apJ e₁ e₂ ih₁ ih₂ =>
      simp only [freeVars_ap, freeVars_apJ, List.mem_append] at hx
      exact hx.elim (fun h₁ ↦ Nat.le_trans (ih₁ h₁) (Nat.le_max_left _ _))
        (fun h₂ ↦ Nat.le_trans (ih₂ h₂) (Nat.le_max_right _ _))
  | box _ ih | boxJ _ ih => exact ih hx
  | letBox y e₁ e₂ ih₁ ih₂ | letBoxJ y e₁ e₂ ih₁ ih₂ =>
      simp only [freeVars_letBox, freeVars_letBoxJ, List.mem_append, List.mem_filter] at hx
      rcases hx with h₁ | ⟨h₂, _⟩
      · exact Nat.le_trans (ih₁ h₁) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (ih₂ h₂) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Any variable strictly greater than `e.maxVar` cannot occur free in `e`. -/
theorem not_mem_freeVars_of_maxVar_lt {e : Expr} {z : Nat} (hz : e.maxVar < z) :
    z ∉ e.freeVars :=
  fun hmem ↦ Nat.not_lt.mpr (le_maxVar_of_mem_freeVars hmem) hz

/-- Size-preserving replacement of free occurrences of `old` by `new` (capture-free whenever
`e.maxVar < new`). -/
def renameVar (old new : Nat) : Expr → Expr
  | .var x => if x = old then .var new else .var x
  | .lam y t => if y = old then .lam y t else .lam y (t.renameVar old new)
  | .ap e₁ e₂ => .ap (e₁.renameVar old new) (e₂.renameVar old new)
  | .box e => .box (e.renameVar old new)
  | .letBox y t e => .letBox y (t.renameVar old new) (if y = old then e else e.renameVar old new)
  | .lamJ y e => if y = old then .lamJ y e else .lamJ y (e.renameVar old new)
  | .apJ e₁ e₂ => .apJ (e₁.renameVar old new) (e₂.renameVar old new)
  | .boxJ e => .boxJ (e.renameVar old new)
  | .letBoxJ y e₁ e₂ =>
      .letBoxJ y (e₁.renameVar old new) (if y = old then e₂ else e₂.renameVar old new)

/-- Renaming a matching variable `.var x`. -/
@[simp] theorem renameVar_var_self (x new : Nat) :
    (var x).renameVar x new = var new := by simp [renameVar]
/-- Renaming a distinct variable `.var x`. -/
@[simp] theorem renameVar_var_ne {x old new : Nat} (h : x ≠ old) :
    (var x).renameVar old new = var x := by simp [renameVar, h]
/-- `renameVar` on `.ap`. -/
@[simp] theorem renameVar_ap (old new : Nat) (e₁ e₂ : Expr) :
    (ap e₁ e₂).renameVar old new = ap (e₁.renameVar old new) (e₂.renameVar old new) := by rfl
/-- `renameVar` on `.box`. -/
@[simp] theorem renameVar_box (old new : Nat) (e : Expr) :
    (box e).renameVar old new = box (e.renameVar old new) := by rfl
/-- `renameVar` on `.apJ`. -/
@[simp] theorem renameVar_apJ (old new : Nat) (e₁ e₂ : Expr) :
    (apJ e₁ e₂).renameVar old new = apJ (e₁.renameVar old new) (e₂.renameVar old new) := by rfl
/-- `renameVar` on `.boxJ`. -/
@[simp] theorem renameVar_boxJ (old new : Nat) (e : Expr) :
    (boxJ e).renameVar old new = boxJ (e.renameVar old new) := by rfl
/-- `renameVar` shadowed by `.lam x`. -/
@[simp] theorem renameVar_lam_self (x new : Nat) (t : Expr) :
    (lam x t).renameVar x new = lam x t := by simp [renameVar]
/-- `renameVar` under a distinct binder `.lam y`. -/
@[simp] theorem renameVar_lam_ne {y old new : Nat} (h : y ≠ old) (t : Expr) :
    (lam y t).renameVar old new = lam y (t.renameVar old new) := by simp [renameVar, h]
/-- `renameVar` shadowed by `.lamJ x`. -/
@[simp] theorem renameVar_lamJ_self (x new : Nat) (e : Expr) :
    (lamJ x e).renameVar x new = lamJ x e := by simp [renameVar]
/-- `renameVar` under a distinct binder `.lamJ y`. -/
@[simp] theorem renameVar_lamJ_ne {y old new : Nat} (h : y ≠ old) (e : Expr) :
    (lamJ y e).renameVar old new = lamJ y (e.renameVar old new) := by simp [renameVar, h]
/-- `renameVar` shadowed in the body of `.letBox x`. -/
@[simp] theorem renameVar_letBox_self (x new : Nat) (t e : Expr) :
    (letBox x t e).renameVar x new = letBox x (t.renameVar x new) e := by simp [renameVar]
/-- `renameVar` under a distinct binder `.letBox y`. -/
@[simp] theorem renameVar_letBox_ne {y old new : Nat} (h : y ≠ old) (t e : Expr) :
    (letBox y t e).renameVar old new =
      letBox y (t.renameVar old new) (e.renameVar old new) := by simp [renameVar, h]
/-- `renameVar` shadowed in the body of `.letBoxJ x`. -/
@[simp] theorem renameVar_letBoxJ_self (x new : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).renameVar x new =
      letBoxJ x (e₁.renameVar x new) e₂ := by simp [renameVar]
/-- `renameVar` under a distinct binder `.letBoxJ y`. -/
@[simp] theorem renameVar_letBoxJ_ne {y old new : Nat} (h : y ≠ old) (e₁ e₂ : Expr) :
    (letBoxJ y e₁ e₂).renameVar old new =
      letBoxJ y (e₁.renameVar old new) (e₂.renameVar old new) := by simp [renameVar, h]

/-- `Expr.renameVar` preserves syntactic size. -/
@[simp] theorem size_renameVar (old new : Nat) (e : Expr) :
    (e.renameVar old new).size = e.size := by
  induction e with
  | var x => by_cases h : x = old <;> simp [h]
  | lam y t ih | lamJ y t ih => by_cases h : y = old <;> simp [h, ih]
  | ap _ _ ih₁ ih₂ | apJ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | boxJ _ ih => simp [ih]
  | letBox y _ _ ih₁ ih₂ | letBoxJ y _ _ ih₁ ih₂ =>
      by_cases h : y = old <;> simp [h, ih₁, ih₂]

/-- `Expr.renameVar` preserves `Expr.IsTerm`. -/
@[simp] theorem isTerm_renameVar (old new : Nat) (e : Expr) :
    (e.renameVar old new).IsTerm ↔ e.IsTerm := by
  induction e with
  | var x => by_cases h : x = old <;> simp [h]
  | lam y t ih => by_cases h : y = old <;> simp [h, ih]
  | ap _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ | apJ _ _ | boxJ _ => simp
  | letBox y _ _ | letBoxJ y _ _ | lamJ y _ => by_cases h : y = old <;> simp [h]

/-- Capture-avoiding substitution `e.subst u x` ($[u / x] e$), replacing free occurrences of `x`
in `e` by `u` while $\alpha$-renaming clashing binders to a fresh variable. -/
def subst (e u : Expr) (x : Nat) : Expr :=
  match e with
  | .var y => if y = x then u else .var y
  | .ap e₁ e₂ => .ap (e₁.subst u x) (e₂.subst u x)
  | .box e₁ => .box (e₁.subst u x)
  | .apJ e₁ e₂ => .apJ (e₁.subst u x) (e₂.subst u x)
  | .boxJ e₁ => .boxJ (e₁.subst u x)
  | .lam y body =>
      if y = x ∨ x ∉ body.freeVars then .lam y body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .lam z ((body.renameVar y z).subst u x)
      else .lam y (body.subst u x)
  | .lamJ y body =>
      if y = x ∨ x ∉ body.freeVars then .lamJ y body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .lamJ z ((body.renameVar y z).subst u x)
      else .lamJ y (body.subst u x)
  | .letBox y t body =>
      let t' := t.subst u x
      if y = x ∨ x ∉ body.freeVars then .letBox y t' body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .letBox z t' ((body.renameVar y z).subst u x)
      else .letBox y t' (body.subst u x)
  | .letBoxJ y e₁ body =>
      let e₁' := e₁.subst u x
      if y = x ∨ x ∉ body.freeVars then .letBoxJ y e₁' body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .letBoxJ z e₁' ((body.renameVar y z).subst u x)
      else .letBoxJ y e₁' (body.subst u x)
termination_by e.size

/-- Full binder-unfolding equation for `Expr.subst` on `.lam y body`. -/
theorem subst_lam_eq (y : Nat) (body u : Expr) (x : Nat) :
    (lam y body).subst u x =
      if y = x ∨ x ∉ body.freeVars then .lam y body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .lam z ((body.renameVar y z).subst u x)
      else .lam y (body.subst u x) := by
  rw [subst]

/-- Full binder-unfolding equation for `Expr.subst` on `.lamJ y body`. -/
theorem subst_lamJ_eq (y : Nat) (body u : Expr) (x : Nat) :
    (lamJ y body).subst u x =
      if y = x ∨ x ∉ body.freeVars then .lamJ y body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .lamJ z ((body.renameVar y z).subst u x)
      else .lamJ y (body.subst u x) := by
  rw [subst]

/-- Full binder-unfolding equation for `Expr.subst` on `.letBox y t body`. -/
theorem subst_letBox_eq (y : Nat) (t body u : Expr) (x : Nat) :
    (letBox y t body).subst u x =
      let t' := t.subst u x
      if y = x ∨ x ∉ body.freeVars then .letBox y t' body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .letBox z t' ((body.renameVar y z).subst u x)
      else .letBox y t' (body.subst u x) := by
  rw [subst]

/-- Full binder-unfolding equation for `Expr.subst` on `.letBoxJ y e₁ body`. -/
theorem subst_letBoxJ_eq (y : Nat) (e₁ body u : Expr) (x : Nat) :
    (letBoxJ y e₁ body).subst u x =
      let e₁' := e₁.subst u x
      if y = x ∨ x ∉ body.freeVars then .letBoxJ y e₁' body
      else if y ∈ u.freeVars then
        let z := max body.maxVar (max u.maxVar x) + 1
        .letBoxJ z e₁' ((body.renameVar y z).subst u x)
      else .letBoxJ y e₁' (body.subst u x) := by
  rw [subst]

/-- Substituting for a variable not free in `e` leaves `e` unchanged. -/
theorem subst_of_not_mem_freeVars {e u : Expr} {x : Nat} (hx : x ∉ e.freeVars) :
    e.subst u x = e := by
  induction e with
  | var y => simp only [freeVars_var, List.mem_singleton] at hx; rw [subst]; simp [Ne.symm hx]
  | ap e₁ e₂ ih₁ ih₂ | apJ e₁ e₂ ih₁ ih₂ =>
      simp only [freeVars_ap, freeVars_apJ, List.mem_append, not_or] at hx
      rw [subst]; simp [ih₁ hx.1, ih₂ hx.2]
  | box e₀ ih | boxJ e₀ ih => rw [subst]; simp [ih hx]
  | lam y body _ | lamJ y body _ =>
      have hcond : y = x ∨ x ∉ body.freeVars :=
        if hy : y = x then Or.inl hy else Or.inr fun hm ↦
          hx (List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr (Ne.symm hy)⟩)
      rw [subst]; simp [hcond]
  | letBox y t body iht _ | letBoxJ y t body iht _ =>
      simp only [freeVars_letBox, freeVars_letBoxJ, List.mem_append, List.mem_filter,
        bne_iff_ne, not_or, not_and] at hx
      have hcond : y = x ∨ x ∉ body.freeVars :=
        if hy : y = x then Or.inl hy else Or.inr fun hm ↦ hx.2 hm (Ne.symm hy)
      rw [subst]; simp [iht hx.1, hcond]

/-- Substituting at `.var x` returns `u`. -/
@[simp] theorem subst_var_self (u : Expr) (x : Nat) : (var x).subst u x = u := by simp [subst]
/-- Substituting at `.var y` with `y ≠ x` leaves `.var y`. -/
@[simp] theorem subst_var_ne {y x : Nat} (u : Expr) (h : y ≠ x) :
    (var y).subst u x = var y := by simp [subst, h]
/-- `subst` distributes over `.ap`. -/
@[simp] theorem subst_ap (e₁ e₂ u : Expr) (x : Nat) :
    (ap e₁ e₂).subst u x = ap (e₁.subst u x) (e₂.subst u x) := by simp [subst]
/-- `subst` commutes with `.box`. -/
@[simp] theorem subst_box (e u : Expr) (x : Nat) :
    (box e).subst u x = box (e.subst u x) := by simp [subst]
/-- `subst` distributes over `.apJ`. -/
@[simp] theorem subst_apJ (e₁ e₂ u : Expr) (x : Nat) :
    (apJ e₁ e₂).subst u x = apJ (e₁.subst u x) (e₂.subst u x) := by simp [subst]
/-- `subst` commutes with `.boxJ`. -/
@[simp] theorem subst_boxJ (e u : Expr) (x : Nat) :
    (boxJ e).subst u x = boxJ (e.subst u x) := by simp [subst]
/-- Shadowed substitution at `.lam x body`. -/
@[simp] theorem subst_lam_self (x : Nat) (body u : Expr) :
    (lam x body).subst u x = lam x body := by simp [subst]
/-- Capture-free substitution under `.lam y body` when `y ≠ x` and `y ∉ u.freeVars`. -/
@[simp] theorem subst_lam_of_not_mem {y x : Nat} (body u : Expr) (hyx : y ≠ x)
    (hyu : y ∉ u.freeVars) :
    (lam y body).subst u x = lam y (body.subst u x) := by
  rw [subst]; by_cases hxb : x ∈ body.freeVars <;> simp [hyx, hxb, hyu, subst_of_not_mem_freeVars]
/-- Shadowed substitution at `.lamJ x body`. -/
@[simp] theorem subst_lamJ_self (x : Nat) (body u : Expr) :
    (lamJ x body).subst u x = lamJ x body := by simp [subst]
/-- Capture-free substitution under `.lamJ y body` when `y ≠ x` and `y ∉ u.freeVars`. -/
@[simp] theorem subst_lamJ_of_not_mem {y x : Nat} (body u : Expr) (hyx : y ≠ x)
    (hyu : y ∉ u.freeVars) :
    (lamJ y body).subst u x = lamJ y (body.subst u x) := by
  rw [subst]; by_cases hxb : x ∈ body.freeVars <;> simp [hyx, hxb, hyu, subst_of_not_mem_freeVars]
/-- Shadowed substitution in the body of `.letBox x t body`. -/
@[simp] theorem subst_letBox_self (x : Nat) (t body u : Expr) :
    (letBox x t body).subst u x = letBox x (t.subst u x) body := by simp [subst]
/-- Capture-free substitution under `.letBox y t body` when `y ≠ x` and `y ∉ u.freeVars`. -/
@[simp] theorem subst_letBox_of_not_mem {y x : Nat} (t body u : Expr) (hyx : y ≠ x)
    (hyu : y ∉ u.freeVars) :
    (letBox y t body).subst u x = letBox y (t.subst u x) (body.subst u x) := by
  rw [subst]; by_cases hxb : x ∈ body.freeVars <;> simp [hyx, hxb, hyu, subst_of_not_mem_freeVars]
/-- Shadowed substitution in the body of `.letBoxJ x e₁ body`. -/
@[simp] theorem subst_letBoxJ_self (x : Nat) (e₁ body u : Expr) :
    (letBoxJ x e₁ body).subst u x = letBoxJ x (e₁.subst u x) body := by simp [subst]
/-- Capture-free substitution under `.letBoxJ y e₁ body` when `y ≠ x` and `y ∉ u.freeVars`. -/
@[simp] theorem subst_letBoxJ_of_not_mem {y x : Nat} (e₁ body u : Expr) (hyx : y ≠ x)
    (hyu : y ∉ u.freeVars) :
    (letBoxJ y e₁ body).subst u x = letBoxJ y (e₁.subst u x) (body.subst u x) := by
  rw [subst]; by_cases hxb : x ∈ body.freeVars <;> simp [hyx, hxb, hyu, subst_of_not_mem_freeVars]

private theorem isTerm_subst_aux (u : Expr) (x : Nat) (hu : u.IsTerm) :
    ∀ n (e : Expr), e.size = n → e.IsTerm → (e.subst u x).IsTerm := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro e hn he
      subst hn
      match e with
      | .var y => rw [subst]; split_ifs <;> simp [hu]
      | .ap e₁ e₂ =>
          simp only [isTerm_ap] at he
          rw [subst_ap, isTerm_ap]
          exact ⟨ih e₁.size (by simp; omega) e₁ rfl he.1,
            ih e₂.size (by simp; omega) e₂ rfl he.2⟩
      | .box _ => simp
      | .lam y body =>
          simp only [isTerm_lam] at he
          rw [subst]
          split_ifs with h₁ h₂
          · simpa using he
          · simp only [isTerm_lam]
            exact ih (body.renameVar y _).size (by simp) (body.renameVar y _) rfl
              ((isTerm_renameVar y _ body).mpr he)
          · simp only [isTerm_lam]
            exact ih body.size (by simp) body rfl he
      | .letBox _ _ _ | .lamJ _ _ | .apJ _ _ | .boxJ _ | .letBoxJ _ _ _ => simp at he

/-- Substituting a proof term into a proof term yields a proof term. -/
theorem IsTerm.subst {u e : Expr} {x : Nat} (hu : u.IsTerm) (he : e.IsTerm) :
    (e.subst u x).IsTerm :=
  isTerm_subst_aux u x hu e.size e rfl he

end Expr

end Papers.arxiv_2405_14481
