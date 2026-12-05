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
public import Papers.arxiv_2409_13872.Unification
public import Papers.arxiv_2409_13872.FitchLogic

/-!
# Metavariable-Enriched Formulas, Bounds, and Theorem Peeling (Section 3)

Supporting infrastructure for the goal-directed proof search strategy of Section 3
(`main.tex:486–511`) of Verter and Petricek (`arXiv:2409.13872`): formulas with rigid
eigen-variables (`Sum.inl`) and flexible unification metavariables (`Sum.inr`), substitution
and grounding laws, rigid/metavariable upper bounds, literal unification (`unifyLit`), and
backward-chaining theorem peeling (`peelTheorem`).

## Main definitions

- `Papers.arxiv_2409_13872.MFormula`: formulas over `ℕ ⊕ ℕ` with bound depth `0`.
- `Papers.arxiv_2409_13872.liftRigidFormula`, `applySubstFormula`, `groundFormula`,
  `freshenRuleFormula`: core formula transformations.
- `Papers.arxiv_2409_13872.unifyLit`: literal unification via `unifyFuel`.
- `Papers.arxiv_2409_13872.peelTheorem`: peels leading `∀` and `⇒` from closed theorems.

## Main results

- `Papers.arxiv_2409_13872.unifyLit_sound`: soundness of literal unification.
- `Papers.arxiv_2409_13872.peelTheorem_spec`: variable-bound preservation and natural
  deduction derivability for `peelTheorem`.
-/

public section

namespace Papers.arxiv_2409_13872

open FirstOrder FirstOrder.Language Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

universe u v

section MetaFormulas

variable {L : Language.{u, v}}

/-- Closed-bound formula with rigid variables (`Sum.inl`) and unification metavariables
(`Sum.inr`). -/
abbrev MFormula (L : Language.{u, v}) := FOFormula L (ℕ ⊕ ℕ) 0

/-- Syntactic size of a `FOFormula` (invariant under `openBound` and `substFree`). -/
@[expose] def FOFormula.size {α : Type*} : ∀ {d : ℕ}, FOFormula L α d → ℕ
  | _, .lit _ _ => 1
  | _, .and φ ψ => φ.size + ψ.size + 1
  | _, .or φ ψ => φ.size + ψ.size + 1
  | _, .imp φ ψ => φ.size + ψ.size + 1
  | _, .all φ => φ.size + 1
  | _, .ex φ => φ.size + 1

/-- Opening a bound variable preserves formula size. -/
theorem FOFormula.size_openBound {α : Type*} (t : L.Term α) :
    ∀ {d : ℕ} (φ : FOFormula L α (d + 1)), (φ.openBound t).size = φ.size
  | _, .lit _ _ => by simp [FOFormula.size]
  | _, .and φ ψ => by simp [FOFormula.size, size_openBound t φ, size_openBound t ψ]
  | _, .or φ ψ => by simp [FOFormula.size, size_openBound t φ, size_openBound t ψ]
  | _, .imp φ ψ => by simp [FOFormula.size, size_openBound t φ, size_openBound t ψ]
  | _, .all φ => by simp [FOFormula.size, size_openBound t φ]
  | _, .ex φ => by simp [FOFormula.size, size_openBound t φ]

/-- Embed a rigid formula (`FOFormula L ℕ d`) into `FOFormula L (ℕ ⊕ ℕ) d`. -/
@[expose] def liftRigidFormula {d : ℕ} (φ : FOFormula L ℕ d) : FOFormula L (ℕ ⊕ ℕ) d :=
  φ.substFree (fun r => .var (.inl r))

@[simp]
theorem liftRigidFormula_lit {d l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (ℕ ⊕ Fin d)) :
    liftRigidFormula (FOFormula.lit R ts) =
      .lit R (fun i => FOFormula.substFreeTerm (fun r => .var (.inl r)) (ts i)) := rfl

@[simp]
theorem liftRigidFormula_and {d : ℕ} (φ ψ : FOFormula L ℕ d) :
    liftRigidFormula (FOFormula.and φ ψ) = .and (liftRigidFormula φ) (liftRigidFormula ψ) := rfl

@[simp]
theorem liftRigidFormula_or {d : ℕ} (φ ψ : FOFormula L ℕ d) :
    liftRigidFormula (FOFormula.or φ ψ) = .or (liftRigidFormula φ) (liftRigidFormula ψ) := rfl

@[simp]
theorem liftRigidFormula_imp {d : ℕ} (φ ψ : FOFormula L ℕ d) :
    liftRigidFormula (FOFormula.imp φ ψ) = .imp (liftRigidFormula φ) (liftRigidFormula ψ) := rfl

@[simp]
theorem liftRigidFormula_all {d : ℕ} (φ : FOFormula L ℕ (d + 1)) :
    liftRigidFormula (FOFormula.all φ) = .all (liftRigidFormula φ) := rfl

@[simp]
theorem liftRigidFormula_ex {d : ℕ} (φ : FOFormula L ℕ (d + 1)) :
    liftRigidFormula (FOFormula.ex φ) = .ex (liftRigidFormula φ) := rfl

/-- `liftRigidFormula` fixes any lifted closed formula. -/
theorem liftRigidFormula_openClosed {d : ℕ} (φ : FOFormula L Empty d) :
    liftRigidFormula (φ.openClosed : FOFormula L ℕ d) = φ.openClosed :=
  FOFormula.substFree_openClosed _ φ

/-- Apply a triangular metavariable substitution `σ` to a formula with metavariables. -/
@[expose] def applySubstFormula (σ : Subst L ℕ) {d : ℕ} (φ : FOFormula L (ℕ ⊕ ℕ) d) :
    FOFormula L (ℕ ⊕ ℕ) d :=
  φ.substFree (Sum.elim (fun r => .var (.inl r)) (fun m => applySubst σ (.var (.inr m))))

@[simp]
theorem applySubstFormula_lit (σ : Subst L ℕ) {d l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term ((ℕ ⊕ ℕ) ⊕ Fin d)) :
    applySubstFormula σ (FOFormula.lit R ts) =
      .lit R (fun i => FOFormula.substFreeTerm
        (Sum.elim (fun r => .var (.inl r)) (fun m => applySubst σ (.var (.inr m)))) (ts i)) := rfl

@[simp]
theorem applySubstFormula_and (σ : Subst L ℕ) {d : ℕ} (φ ψ : FOFormula L (ℕ ⊕ ℕ) d) :
    applySubstFormula σ (FOFormula.and φ ψ) =
      .and (applySubstFormula σ φ) (applySubstFormula σ ψ) := rfl

@[simp]
theorem applySubstFormula_or (σ : Subst L ℕ) {d : ℕ} (φ ψ : FOFormula L (ℕ ⊕ ℕ) d) :
    applySubstFormula σ (FOFormula.or φ ψ) =
      .or (applySubstFormula σ φ) (applySubstFormula σ ψ) := rfl

@[simp]
theorem applySubstFormula_imp (σ : Subst L ℕ) {d : ℕ} (φ ψ : FOFormula L (ℕ ⊕ ℕ) d) :
    applySubstFormula σ (FOFormula.imp φ ψ) =
      .imp (applySubstFormula σ φ) (applySubstFormula σ ψ) := rfl

@[simp]
theorem applySubstFormula_all (σ : Subst L ℕ) {d : ℕ} (φ : FOFormula L (ℕ ⊕ ℕ) (d + 1)) :
    applySubstFormula σ (FOFormula.all φ) = .all (applySubstFormula σ φ) := rfl

@[simp]
theorem applySubstFormula_ex (σ : Subst L ℕ) {d : ℕ} (φ : FOFormula L (ℕ ⊕ ℕ) (d + 1)) :
    applySubstFormula σ (FOFormula.ex φ) = .ex (applySubstFormula σ φ) := rfl

/-- Ground all metavariables in a formula via `g : ℕ → L.Term ℕ`. -/
@[expose] def groundFormula (g : ℕ → L.Term ℕ) {d : ℕ} (φ : FOFormula L (ℕ ⊕ ℕ) d) :
    FOFormula L ℕ d :=
  φ.substFree (Sum.elim Term.var g)

/-- `groundFormula` fixes any lifted closed formula. -/
theorem groundFormula_openClosed (g : ℕ → L.Term ℕ) {d : ℕ} (φ : FOFormula L Empty d) :
    groundFormula g (φ.openClosed : FOFormula L (ℕ ⊕ ℕ) d) = φ.openClosed :=
  FOFormula.substFree_openClosed _ φ

/-- Freshly instantiate a schematic rule formula `FOFormula L ℕ d` with metavariables shifted
by `base`. -/
@[expose] def freshenRuleFormula (base : ℕ) {d : ℕ} (φ : FOFormula L ℕ d) :
    FOFormula L (ℕ ⊕ ℕ) d :=
  φ.substFree (fun k => .var (.inr (base + k)))

@[simp]
theorem freshenRuleFormula_lit (base : ℕ) {d l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (ℕ ⊕ Fin d)) :
    freshenRuleFormula base (FOFormula.lit R ts) =
      .lit R (fun i => FOFormula.substFreeTerm (fun k => .var (.inr (base + k))) (ts i)) := rfl

/-- `applySubstFormula` preserves `[]`. -/
theorem applySubstFormula_nil {d : ℕ} (φ : FOFormula L (ℕ ⊕ ℕ) d) :
    applySubstFormula [] φ = φ := by
  have hfn :
      Sum.elim (fun r : ℕ => (Term.var (.inl r) : L.Term (ℕ ⊕ ℕ)))
        (fun m : ℕ => applySubst ([] : Subst L ℕ) (.var (.inr m))) = Term.var := by
    funext x
    cases x <;> rfl
  simp only [applySubstFormula, hfn]
  exact FOFormula.substFree_var φ

/-- `applySubstFormula` distributes over substitution append. -/
theorem applySubstFormula_append (σ₁ σ₂ : Subst L ℕ) {d : ℕ} (φ : FOFormula L (ℕ ⊕ ℕ) d) :
    applySubstFormula σ₂ (applySubstFormula σ₁ φ) = applySubstFormula (σ₁ ++ σ₂) φ := by
  simp only [applySubstFormula, FOFormula.substFree_comp]
  congr 1
  funext x
  cases x with
  | inl r => rfl
  | inr m =>
      simp only [Sum.elim_inr]
      rw [applySubst_append, applySubst_eq_substMeta σ₂]
      rfl

/-- `groundFormula` after `applySubstFormula` equals grounding with the composed map. -/
theorem groundFormula_applySubstFormula (g : ℕ → L.Term ℕ) (σ : Subst L ℕ) {d : ℕ}
    (φ : FOFormula L (ℕ ⊕ ℕ) d) :
    groundFormula g (applySubstFormula σ φ) =
      groundFormula (fun m => groundTerm g (applySubst σ (.var (.inr m)))) φ := by
  simp only [groundFormula, applySubstFormula, FOFormula.substFree_comp]
  congr 1
  funext x
  cases x <;> rfl

/-- `groundFormula` cancels `liftRigidFormula`. -/
theorem groundFormula_liftRigidFormula (g : ℕ → L.Term ℕ) {d : ℕ} (φ : FOFormula L ℕ d) :
    groundFormula g (liftRigidFormula φ) = φ := by
  simp only [groundFormula, liftRigidFormula, FOFormula.substFree_comp]
  exact FOFormula.substFree_var φ

/-- `applySubstFormula` leaves `liftRigidFormula` unchanged. -/
theorem applySubstFormula_liftRigidFormula (σ : Subst L ℕ) {d : ℕ} (φ : FOFormula L ℕ d) :
    applySubstFormula σ (liftRigidFormula φ) = liftRigidFormula φ := by
  simp only [applySubstFormula, liftRigidFormula, FOFormula.substFree_comp]
  rfl

/-- `groundFormula` commutes with `openBound`. -/
theorem groundFormula_openBound (g : ℕ → L.Term ℕ) (t : L.Term (ℕ ⊕ ℕ))
    (φ : FOFormula L (ℕ ⊕ ℕ) 1) :
    groundFormula g (φ.openBound t) = (groundFormula g φ).openBound (groundTerm g t) :=
  FOFormula.substFree_openBound _ t φ

/-- `applySubstFormula` commutes with `openBound`. -/
theorem applySubstFormula_openBound (σ : Subst L ℕ) (t : L.Term (ℕ ⊕ ℕ))
    (φ : FOFormula L (ℕ ⊕ ℕ) 1) :
    applySubstFormula σ (φ.openBound t) =
      (applySubstFormula σ φ).openBound (applySubst σ t) := by
  rw [applySubstFormula, FOFormula.substFree_openBound, applySubstFormula]
  congr 1
  exact (applySubst_eq_substMeta σ t).symm

/-- `groundFormula` on `freshenRuleFormula` equals `substFree` with shifted grounding. -/
theorem groundFormula_freshenRuleFormula (g : ℕ → L.Term ℕ) (base : ℕ)
    (φ : FOFormula L ℕ 0) :
    groundFormula g (freshenRuleFormula base φ) =
      φ.substFree (fun k => g (base + k)) := by
  simp only [groundFormula, freshenRuleFormula, FOFormula.substFree_comp]
  rfl

/-! ### Variable-Bound Invariants -/

/-- Check whether rigid variable `r` occurs in a `L.Term ℕ`. -/
@[expose] def termRigidOccurs (r : ℕ) : L.Term ℕ → Bool
  | .var k => k == r
  | .func (l := l) _ ts => (List.finRange l).any fun i => termRigidOccurs r (ts i)

/-- Every rigid variable in `t : L.Term (ℕ ⊕ ℕ)` is strictly below `bound`. -/
def TermRigidBelow (bound : ℕ) (t : L.Term (ℕ ⊕ ℕ)) : Prop :=
  ∀ r : ℕ, bound ≤ r → rigidOccurs r t = false

/-- Every metavariable in `t : L.Term (ℕ ⊕ ℕ)` is strictly below `bound`. -/
def TermMetaBelow (bound : ℕ) (t : L.Term (ℕ ⊕ ℕ)) : Prop :=
  ∀ m : ℕ, bound ≤ m → metaOccurs m t = false

/-- Every variable in a rigid term `t : L.Term ℕ` is strictly below `bound`. -/
def GroundTermBelow (bound : ℕ) (t : L.Term ℕ) : Prop :=
  ∀ r : ℕ, bound ≤ r → termRigidOccurs r t = false

/-- Every term produced by grounding `g` uses only rigid variables `< bound`. -/
def GroundingBelow (bound : ℕ) (g : ℕ → L.Term ℕ) : Prop :=
  ∀ m : ℕ, GroundTermBelow bound (g m)

/-- Every rigid variable occurring in `φ : FOFormula L (ℕ ⊕ ℕ) d` is `< bound`. -/
@[expose] def FormulaRigidBelow (bound : ℕ) : ∀ {d : ℕ}, FOFormula L (ℕ ⊕ ℕ) d → Prop
  | _, .lit _ ts => ∀ i, ∀ r, bound ≤ r → FOFormula.freeOccursTerm (.inl r) (ts i) = false
  | _, .and φ ψ => FormulaRigidBelow bound φ ∧ FormulaRigidBelow bound ψ
  | _, .or φ ψ => FormulaRigidBelow bound φ ∧ FormulaRigidBelow bound ψ
  | _, .imp φ ψ => FormulaRigidBelow bound φ ∧ FormulaRigidBelow bound ψ
  | _, .all φ => FormulaRigidBelow bound φ
  | _, .ex φ => FormulaRigidBelow bound φ

/-- Every metavariable occurring in `φ : FOFormula L (ℕ ⊕ ℕ) d` is `< bound`. -/
@[expose] def FormulaMetaBelow (bound : ℕ) : ∀ {d : ℕ}, FOFormula L (ℕ ⊕ ℕ) d → Prop
  | _, .lit _ ts => ∀ i, ∀ m, bound ≤ m → FOFormula.freeOccursTerm (.inr m) (ts i) = false
  | _, .and φ ψ => FormulaMetaBelow bound φ ∧ FormulaMetaBelow bound ψ
  | _, .or φ ψ => FormulaMetaBelow bound φ ∧ FormulaMetaBelow bound ψ
  | _, .imp φ ψ => FormulaMetaBelow bound φ ∧ FormulaMetaBelow bound ψ
  | _, .all φ => FormulaMetaBelow bound φ
  | _, .ex φ => FormulaMetaBelow bound φ

/-- Substitution invariant: `applySubst σ` maps every metavariable `< nm` into terms with
rigid variables `< nr` and metavariables `< nm'`. -/
def SubstBelow (nr nm nm' : ℕ) (σ : Subst L ℕ) : Prop :=
  ∀ m < nm, TermRigidBelow nr (applySubst σ (.var (.inr m))) ∧
    TermMetaBelow nm' (applySubst σ (.var (.inr m)))

/-- Strict upper bound on free variables occurring in a term over `ℕ ⊕ Fin d`. -/
@[expose] def nextRigidOfTerm {d : ℕ} : L.Term (ℕ ⊕ Fin d) → ℕ
  | .var (.inl r) => r + 1
  | .var (.inr _) => 0
  | .func (l := l) _ ts =>
      (List.finRange l).foldl (fun acc i => max acc (nextRigidOfTerm (ts i))) 0

/-- Strict upper bound on all rigid variables occurring in `φ : FOFormula L ℕ d`. -/
@[expose] def nextRigidOfFormula : ∀ {d : ℕ}, FOFormula L ℕ d → ℕ
  | _, .lit (l := l) _ ts =>
      (List.finRange l).foldl (fun acc i => max acc (nextRigidOfTerm (ts i))) 0
  | _, .and φ ψ => max (nextRigidOfFormula φ) (nextRigidOfFormula ψ)
  | _, .or φ ψ => max (nextRigidOfFormula φ) (nextRigidOfFormula ψ)
  | _, .imp φ ψ => max (nextRigidOfFormula φ) (nextRigidOfFormula ψ)
  | _, .all φ => nextRigidOfFormula φ
  | _, .ex φ => nextRigidOfFormula φ

/-- Strict upper bound on rigid variables in a context list `Γ`. -/
@[expose] def nextRigidOfCtx (Γ : List (FOFormula L ℕ 0)) : ℕ :=
  Γ.foldl (fun acc φ => max acc (nextRigidOfFormula φ)) 0

/-- Computable maximum schematic variable count across a `RuleSchema`. -/
@[expose] def ruleVarSpan (r : RuleSchema L) : ℕ :=
  max r.numVars (max (nextRigidOfFormula r.conclusion) (nextRigidOfCtx r.premises))

/-- Helper: `foldl max` is at least its initial accumulator. -/
theorem foldl_max_ge {β : Type*} (f : β → ℕ) (xs : List β) (init : ℕ) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      exact le_trans (le_max_left init (f x)) (ih (max init (f x)))

/-- Helper: `foldl max` bounds `f x` for every `x ∈ xs`. -/
theorem le_foldl_max_of_mem {β : Type*} (f : β → ℕ) {xs : List β} {x : β}
    (hx : x ∈ xs) (init : ℕ) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init (f x)) (foldl_max_ge f ys (max init (f x)))
      · exact ih hmem (max init (f y))

/-- Helper: `nextRigidOfTerm` bounds all free rigid variables of a term. -/
theorem freeOccursTerm_false_of_nextRigidOfTerm_le {d : ℕ}
    (u : L.Term (ℕ ⊕ Fin d)) {r : ℕ} (hr : nextRigidOfTerm u ≤ r) :
    FOFormula.freeOccursTerm r u = false := by
  induction u with
  | var x =>
      cases x with
      | inl k =>
          simp only [nextRigidOfTerm] at hr
          simp only [FOFormula.freeOccursTerm_var_inl, decide_eq_false_iff_not]
          omega
      | inr _ => rfl
  | func f ts ih =>
      simp only [FOFormula.freeOccursTerm_func, List.any_eq_false]
      intro i hi
      have hle : nextRigidOfTerm (ts i) ≤ r :=
        le_trans (le_foldl_max_of_mem (fun j => nextRigidOfTerm (ts j)) hi 0) hr
      exact Bool.eq_false_iff.mp (ih i hle)

/-- `nextRigidOfFormula` bounds all free variables of a rigid formula. -/
theorem freeOccurs_false_of_nextRigidOfFormula_le :
    ∀ {d : ℕ} (φ : FOFormula L ℕ d) {r : ℕ}, nextRigidOfFormula φ ≤ r →
      φ.freeOccurs r = false
  | _, .lit R ts, r, hr => by
      simp only [FOFormula.freeOccurs_lit, List.any_eq_false]
      intro i hi
      have hle : nextRigidOfTerm (ts i) ≤ r :=
        le_trans (le_foldl_max_of_mem (fun j => nextRigidOfTerm (ts j)) hi 0) hr
      exact Bool.eq_false_iff.mp (freeOccursTerm_false_of_nextRigidOfTerm_le (ts i) hle)
  | _, .and φ ψ, r, hr => by
      simp only [nextRigidOfFormula, Nat.max_le] at hr
      simp [FOFormula.freeOccurs_and, freeOccurs_false_of_nextRigidOfFormula_le φ hr.1,
        freeOccurs_false_of_nextRigidOfFormula_le ψ hr.2]
  | _, .or φ ψ, r, hr => by
      simp only [nextRigidOfFormula, Nat.max_le] at hr
      simp [FOFormula.freeOccurs_or, freeOccurs_false_of_nextRigidOfFormula_le φ hr.1,
        freeOccurs_false_of_nextRigidOfFormula_le ψ hr.2]
  | _, .imp φ ψ, r, hr => by
      simp only [nextRigidOfFormula, Nat.max_le] at hr
      simp [FOFormula.freeOccurs_imp, freeOccurs_false_of_nextRigidOfFormula_le φ hr.1,
        freeOccurs_false_of_nextRigidOfFormula_le ψ hr.2]
  | _, .all φ, r, hr => freeOccurs_false_of_nextRigidOfFormula_le φ hr
  | _, .ex φ, r, hr => freeOccurs_false_of_nextRigidOfFormula_le φ hr

/-- A lifted closed formula has `nextRigidOfFormula = 0`. -/
theorem nextRigidOfFormula_openClosed :
    ∀ {d : ℕ} (φ : FOFormula L Empty d),
      nextRigidOfFormula (φ.openClosed : FOFormula L ℕ d) = 0
  | _, .lit (d := d') R us => by
      simp only [FOFormula.openClosed_lit, nextRigidOfFormula]
      have hterm0 : ∀ u : L.Term (Empty ⊕ Fin d'),
          nextRigidOfTerm (FOFormula.substFreeTerm (Empty.elim : Empty → L.Term ℕ) u) = 0 := by
        intro u
        induction u with
        | var x =>
            cases x with
            | inl e => exact Empty.elim e
            | inr _ => rfl
        | @func l' f vs ihv =>
            simp only [FOFormula.substFreeTerm_func, nextRigidOfTerm]
            suffices ∀ (ys : List (Fin l')),
                ys.foldl (fun acc j => max acc (nextRigidOfTerm
                  (FOFormula.substFreeTerm Empty.elim (vs j)))) 0 = 0 from
              this (List.finRange l')
            intro ys
            induction ys with
            | nil => rfl
            | cons y ys' ihy =>
                change ys'.foldl (fun acc j => max acc (nextRigidOfTerm
                  (FOFormula.substFreeTerm Empty.elim (vs j))))
                  (max 0 (nextRigidOfTerm (FOFormula.substFreeTerm Empty.elim (vs y)))) = 0
                rw [ihv y]
                exact ihy
      suffices ∀ (xs : List (Fin _)),
          xs.foldl (fun acc i => max acc (nextRigidOfTerm
            (FOFormula.substFreeTerm (Empty.elim : Empty → L.Term ℕ) (us i)))) 0 = 0 from
        this (List.finRange _)
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs' ihx =>
          change xs'.foldl (fun acc i => max acc (nextRigidOfTerm
            (FOFormula.substFreeTerm Empty.elim (us i))))
            (max 0 (nextRigidOfTerm (FOFormula.substFreeTerm Empty.elim (us x)))) = 0
          rw [hterm0 (us x)]
          exact ihx
  | _, .and φ ψ => by
      change max (nextRigidOfFormula φ.openClosed) (nextRigidOfFormula ψ.openClosed) = 0
      rw [nextRigidOfFormula_openClosed φ, nextRigidOfFormula_openClosed ψ]
      rfl
  | _, .or φ ψ => by
      change max (nextRigidOfFormula φ.openClosed) (nextRigidOfFormula ψ.openClosed) = 0
      rw [nextRigidOfFormula_openClosed φ, nextRigidOfFormula_openClosed ψ]
      rfl
  | _, .imp φ ψ => by
      change max (nextRigidOfFormula φ.openClosed) (nextRigidOfFormula ψ.openClosed) = 0
      rw [nextRigidOfFormula_openClosed φ, nextRigidOfFormula_openClosed ψ]
      rfl
  | _, .all φ => nextRigidOfFormula_openClosed φ
  | _, .ex φ => nextRigidOfFormula_openClosed φ

/-- `liftRigidFormula` satisfies `FormulaRigidBelow b` whenever `nextRigidOfFormula φ ≤ b`. -/
theorem formulaRigidBelow_liftRigidFormula {d : ℕ} (φ : FOFormula L ℕ d) {b : ℕ}
    (hb : nextRigidOfFormula φ ≤ b) : FormulaRigidBelow b (liftRigidFormula φ) := by
  induction φ with
  | @lit d' _ R ts =>
      intro i r hr
      have hle : nextRigidOfTerm (ts i) ≤ r :=
        le_trans (le_trans (le_foldl_max_of_mem (fun j => nextRigidOfTerm (ts j))
          (List.mem_finRange i) 0) hb) hr
      have hocc := freeOccursTerm_false_of_nextRigidOfTerm_le (ts i) hle
      suffices ∀ u : L.Term (ℕ ⊕ Fin d'), FOFormula.freeOccursTerm r u = false →
          FOFormula.freeOccursTerm (.inl r)
            (FOFormula.substFreeTerm (fun k => (Term.var (.inl k) : L.Term (ℕ ⊕ ℕ))) u) = false by
        exact this (ts i) hocc
      intro u hu
      induction u with
      | var x =>
          cases x with
          | inl k =>
              simp only [FOFormula.freeOccursTerm_var_inl, decide_eq_false_iff_not] at hu
              simp [FOFormula.substFreeTerm_var_inl, hu]
          | inr _ => rfl
      | func f us ih =>
          simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at hu
          simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func, List.any_eq_false]
          intro j hj
          exact Bool.eq_false_iff.mp (ih j (Bool.eq_false_iff.mpr (hu j hj)))
  | and φ ψ ih₁ ih₂ =>
      simp only [nextRigidOfFormula, Nat.max_le] at hb
      exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | or φ ψ ih₁ ih₂ =>
      simp only [nextRigidOfFormula, Nat.max_le] at hb
      exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | imp φ ψ ih₁ ih₂ =>
      simp only [nextRigidOfFormula, Nat.max_le] at hb
      exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | all _ ih => exact ih hb
  | ex _ ih => exact ih hb

/-- `liftRigidFormula` has no metavariables (hence satisfies `FormulaMetaBelow b` for any `b`). -/
theorem formulaMetaBelow_liftRigidFormula {d : ℕ} (φ : FOFormula L ℕ d) (b : ℕ) :
    FormulaMetaBelow b (liftRigidFormula φ) := by
  induction φ with
  | @lit d' _ R ts =>
      intro i m _
      suffices ∀ u : L.Term (ℕ ⊕ Fin d'),
          FOFormula.freeOccursTerm (.inr m)
            (FOFormula.substFreeTerm (fun k => (Term.var (.inl k) : L.Term (ℕ ⊕ ℕ))) u) = false by
        exact this (ts i)
      intro u
      induction u with
      | var x =>
          cases x with
          | inl _ => simp [FOFormula.substFreeTerm_var_inl]
          | inr _ => rfl
      | func f us ih =>
          simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func, List.any_eq_false]
          intro j _
          exact Bool.eq_false_iff.mp (ih j)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | all _ ih => exact ih
  | ex _ ih => exact ih

/-- Monotonic weakening of `TermRigidBelow`. -/
theorem TermRigidBelow.mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {t : L.Term (ℕ ⊕ ℕ)}
    (ht : TermRigidBelow b₁ t) : TermRigidBelow b₂ t :=
  fun r hr => ht r (le_trans h hr)

/-- Monotonic weakening of `TermMetaBelow`. -/
theorem TermMetaBelow.mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {t : L.Term (ℕ ⊕ ℕ)}
    (ht : TermMetaBelow b₁ t) : TermMetaBelow b₂ t :=
  fun m hm => ht m (le_trans h hm)

/-- Monotonic weakening of `GroundTermBelow`. -/
theorem GroundTermBelow.mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {t : L.Term ℕ}
    (ht : GroundTermBelow b₁ t) : GroundTermBelow b₂ t :=
  fun r hr => ht r (le_trans h hr)

/-- Monotonic weakening of `GroundingBelow`. -/
theorem GroundingBelow.mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {g : ℕ → L.Term ℕ}
    (hg : GroundingBelow b₁ g) : GroundingBelow b₂ g :=
  fun m => (hg m).mono h

/-- Monotonic weakening of `FormulaRigidBelow`. -/
theorem FormulaRigidBelow.mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {d : ℕ}
    {φ : FOFormula L (ℕ ⊕ ℕ) d} (hφ : FormulaRigidBelow b₁ φ) : FormulaRigidBelow b₂ φ := by
  induction φ with
  | lit _ _ => exact fun i r hr => hφ i r (le_trans h hr)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | all _ ih => exact ih hφ
  | ex _ ih => exact ih hφ

/-- Monotonic weakening of `FormulaMetaBelow`. -/
theorem FormulaMetaBelow.mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {d : ℕ}
    {φ : FOFormula L (ℕ ⊕ ℕ) d} (hφ : FormulaMetaBelow b₁ φ) : FormulaMetaBelow b₂ φ := by
  induction φ with
  | lit _ _ => exact fun i m hm => hφ i m (le_trans h hm)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | all _ ih => exact ih hφ
  | ex _ ih => exact ih hφ

/-- Grounding two functions agreeing on all metavariables `< nm` gives identical results on
any formula with `FormulaMetaBelow nm`. -/
theorem groundFormula_congr_of_metaBelow {nm : ℕ} {g₁ g₂ : ℕ → L.Term ℕ}
    (hagree : ∀ m < nm, g₁ m = g₂ m) :
    ∀ {d : ℕ} {φ : FOFormula L (ℕ ⊕ ℕ) d}, FormulaMetaBelow nm φ →
      groundFormula g₁ φ = groundFormula g₂ φ
  | _, .lit (d := d') R ts, hφ => by
      simp only [groundFormula, FOFormula.substFree]
      congr 1
      funext i
      suffices ∀ u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin d'),
          (∀ m, nm ≤ m → FOFormula.freeOccursTerm (.inr m) u = false) →
          FOFormula.substFreeTerm (Sum.elim Term.var g₁) u =
            FOFormula.substFreeTerm (Sum.elim Term.var g₂) u by
        exact this (ts i) (hφ i)
      intro u hu
      induction u with
      | var x =>
          cases x with
          | inl v =>
              cases v with
              | inl r => rfl
              | inr m =>
                  by_cases hm : m < nm
                  · simp [FOFormula.substFreeTerm_var_inl, hagree m hm]
                  · have hfalse := hu m (Nat.le_of_not_lt hm)
                    simp [FOFormula.freeOccursTerm_var_inl] at hfalse
          | inr j => rfl
      | func f us ih =>
          simp only [FOFormula.substFreeTerm_func]
          congr 1
          funext j
          refine ih j fun m hm => ?_
          have hfalse := hu m hm
          simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at hfalse
          exact Bool.eq_false_iff.mpr (hfalse j (List.mem_finRange j))
  | _, .and _ _, hφ => by
      simp only [groundFormula, FOFormula.substFree_and]
      exact congrArg₂ FOFormula.and (groundFormula_congr_of_metaBelow hagree hφ.1)
        (groundFormula_congr_of_metaBelow hagree hφ.2)
  | _, .or _ _, hφ => by
      simp only [groundFormula, FOFormula.substFree_or]
      exact congrArg₂ FOFormula.or (groundFormula_congr_of_metaBelow hagree hφ.1)
        (groundFormula_congr_of_metaBelow hagree hφ.2)
  | _, .imp _ _, hφ => by
      simp only [groundFormula, FOFormula.substFree_imp]
      exact congrArg₂ FOFormula.imp (groundFormula_congr_of_metaBelow hagree hφ.1)
        (groundFormula_congr_of_metaBelow hagree hφ.2)
  | _, .all _, hφ => by
      simp only [groundFormula, FOFormula.substFree_all]
      exact congrArg FOFormula.all (groundFormula_congr_of_metaBelow hagree hφ)
  | _, .ex _, hφ => by
      simp only [groundFormula, FOFormula.substFree_ex]
      exact congrArg FOFormula.ex (groundFormula_congr_of_metaBelow hagree hφ)

/-- Grounding a term with `TermRigidBelow nr` under `GroundingBelow nr g` yields
`GroundTermBelow nr`. -/
theorem groundTerm_below {nr : ℕ} {g : ℕ → L.Term ℕ} (hg : GroundingBelow nr g)
    {t : L.Term (ℕ ⊕ ℕ)} (ht : TermRigidBelow nr t) :
    GroundTermBelow nr (groundTerm g t) := by
  induction t with
  | var x =>
      cases x with
      | inl k =>
          intro r hr
          have hk := ht r hr
          simp only [rigidOccurs_var_inl, decide_eq_false_iff_not] at hk
          simp [groundTerm_var_inl, termRigidOccurs, hk]
      | inr m => exact hg m
  | func f ts ih =>
      intro r hr
      simp only [groundTerm_func, termRigidOccurs, List.any_eq_false]
      intro i hi
      refine Bool.eq_false_iff.mp (ih i ?_ r hr)
      intro r' hr'
      have h' := ht r' hr'
      simp only [rigidOccurs_func, List.any_eq_false] at h'
      exact Bool.eq_false_iff.mpr (h' i hi)

/-- Grounding a formula with `FormulaRigidBelow nr` under `GroundingBelow nr g` has no free
occurrences of any rigid variable `r ≥ nr`. -/
theorem freeOccurs_groundFormula_false {nr : ℕ} {g : ℕ → L.Term ℕ}
    (hg : GroundingBelow nr g) {d : ℕ} {φ : FOFormula L (ℕ ⊕ ℕ) d}
    (hφ : FormulaRigidBelow nr φ) (r : ℕ) (hr : nr ≤ r) :
    (groundFormula g φ).freeOccurs r = false := by
  induction φ with
  | @lit d' _ R ts =>
      simp only [groundFormula, FOFormula.substFree_lit, FOFormula.freeOccurs_lit,
        List.any_eq_false]
      intro i _
      suffices ∀ u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin d'),
          FOFormula.freeOccursTerm (.inl r) u = false →
          FOFormula.freeOccursTerm r (FOFormula.substFreeTerm (Sum.elim Term.var g) u) = false by
        exact Bool.eq_false_iff.mp (this (ts i) (hφ i r hr))
      intro u hu
      induction u with
      | var x =>
          cases x with
          | inl v =>
              cases v with
              | inl k =>
                  simp only [FOFormula.freeOccursTerm_var_inl, decide_eq_false_iff_not] at hu
                  have hne : k ≠ r := fun h => hu (congrArg Sum.inl h)
                  simp [FOFormula.substFreeTerm_var_inl, hne]
              | inr m =>
                  have hgm := hg m r hr
                  suffices ∀ w : L.Term ℕ, termRigidOccurs r w = false →
                      FOFormula.freeOccursTerm r
                        (w.relabel Sum.inl : L.Term (ℕ ⊕ Fin d')) = false by
                    exact this (g m) hgm
                  intro w hw
                  induction w with
                  | var k =>
                      simp only [termRigidOccurs, beq_eq_false_iff_ne] at hw
                      simp [hw]
                  | func f ws ihw =>
                      simp only [termRigidOccurs, List.any_eq_false] at hw
                      simp only [Term.relabel, FOFormula.freeOccursTerm_func, List.any_eq_false]
                      intro j hj
                      exact Bool.eq_false_iff.mp (ihw j (Bool.eq_false_iff.mpr (hw j hj)))
          | inr _ => rfl
      | func f us ih =>
          simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at hu
          simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func, List.any_eq_false]
          intro j hj
          exact Bool.eq_false_iff.mp (ih j (Bool.eq_false_iff.mpr (hu j hj)))
  | and φ ψ ih₁ ih₂ =>
      change ((groundFormula g φ).freeOccurs r || (groundFormula g ψ).freeOccurs r) = false
      simp [ih₁ hφ.1, ih₂ hφ.2]
  | or φ ψ ih₁ ih₂ =>
      change ((groundFormula g φ).freeOccurs r || (groundFormula g ψ).freeOccurs r) = false
      simp [ih₁ hφ.1, ih₂ hφ.2]
  | imp φ ψ ih₁ ih₂ =>
      change ((groundFormula g φ).freeOccurs r || (groundFormula g ψ).freeOccurs r) = false
      simp [ih₁ hφ.1, ih₂ hφ.2]
  | all _ ih => exact ih hφ
  | ex _ ih => exact ih hφ

/-- Preserving `TermRigidBelow` under `applySingle`. -/
private theorem termRigidBelow_applySingle {nr x : ℕ} {s t : L.Term (ℕ ⊕ ℕ)}
    (hs : TermRigidBelow nr s) (ht : TermRigidBelow nr t) :
    TermRigidBelow nr (applySingle x s t) := by
  induction t with
  | var v =>
      cases v with
      | inl _ => exact ht
      | inr y =>
          by_cases hy : y = x
          · subst hy
            simpa using hs
          · simp [applySingle_var_inr_of_ne hy, TermRigidBelow]
  | func f ts ih =>
      intro r hr
      simp only [applySingle_func, rigidOccurs_func, List.any_eq_false]
      intro i hi
      refine Bool.eq_false_iff.mp (ih i ?_ r hr)
      intro r' hr'
      have h' := ht r' hr'
      simp only [rigidOccurs_func, List.any_eq_false] at h'
      exact Bool.eq_false_iff.mpr (h' i hi)

/-- Preserving `TermMetaBelow` under `applySingle`. -/
private theorem termMetaBelow_applySingle {nm x : ℕ} {s t : L.Term (ℕ ⊕ ℕ)}
    (hs : TermMetaBelow nm s) (ht : TermMetaBelow nm t) :
    TermMetaBelow nm (applySingle x s t) := by
  induction t with
  | var v =>
      cases v with
      | inl _ => intro _ _; rfl
      | inr y =>
          by_cases hy : y = x
          · subst hy
            simpa using hs
          · simpa [applySingle_var_inr_of_ne hy] using ht
  | func f ts ih =>
      intro m hm
      simp only [applySingle_func, metaOccurs_func, List.any_eq_false]
      intro i hi
      refine Bool.eq_false_iff.mp (ih i ?_ m hm)
      intro m' hm'
      have h' := ht m' hm'
      simp only [metaOccurs_func, List.any_eq_false] at h'
      exact Bool.eq_false_iff.mpr (h' i hi)

/-- Preserving `TermRigidBelow` and `TermMetaBelow` under `applySubst`. -/
theorem applySubst_term_below {nr nm nm' : ℕ} {σ : Subst L ℕ}
    (hσ : SubstBelow nr nm nm' σ) {t : L.Term (ℕ ⊕ ℕ)}
    (hr : TermRigidBelow nr t) (hm : TermMetaBelow nm t) :
    TermRigidBelow nr (applySubst σ t) ∧ TermMetaBelow nm' (applySubst σ t) := by
  rw [applySubst_eq_substMeta]
  induction t with
  | var v =>
      cases v with
      | inl _ => exact ⟨hr, fun _ _ => rfl⟩
      | inr x =>
          by_cases hx : x < nm
          · exact hσ x hx
          · have hfalse := hm x (Nat.le_of_not_lt hx)
            simp [metaOccurs_var_inr] at hfalse
  | func f ts ih =>
      have hsub : ∀ i,
          TermRigidBelow nr (substMeta (fun x => applySubst σ (.var (.inr x))) (ts i)) ∧
          TermMetaBelow nm' (substMeta (fun x => applySubst σ (.var (.inr x))) (ts i)) := by
        intro i
        refine ih i ?_ ?_
        · intro r hrr
          have h' := hr r hrr
          simp only [rigidOccurs_func, List.any_eq_false] at h'
          exact Bool.eq_false_iff.mpr (h' i (List.mem_finRange i))
        · intro m hmm
          have h' := hm m hmm
          simp only [metaOccurs_func, List.any_eq_false] at h'
          exact Bool.eq_false_iff.mpr (h' i (List.mem_finRange i))
      constructor
      · intro r hrr
        simp only [substMeta_func, rigidOccurs_func, List.any_eq_false]
        intro i _
        exact Bool.eq_false_iff.mp ((hsub i).1 r hrr)
      · intro m hmm
        simp only [substMeta_func, metaOccurs_func, List.any_eq_false]
        intro i _
        exact Bool.eq_false_iff.mp ((hsub i).2 m hmm)

/-- `SubstBelow` composes cleanly under substitution append. -/
theorem substBelow_append {nr nm₁ nm₂ nm₃ : ℕ} {σ₁ σ₂ : Subst L ℕ}
    (h₁ : SubstBelow nr nm₁ nm₂ σ₁) (h₂ : SubstBelow nr nm₂ nm₃ σ₂) :
    SubstBelow nr nm₁ nm₃ (σ₁ ++ σ₂) := by
  intro m hm
  rw [applySubst_append]
  exact applySubst_term_below h₂ (h₁ m hm).1 (h₁ m hm).2

/-- Empty substitution satisfies `SubstBelow nr nm nm []`. -/
theorem substBelow_nil (nr nm : ℕ) : SubstBelow (L := L) nr nm nm [] := by
  intro m hm
  refine ⟨fun _ _ => rfl, fun m' hm' => ?_⟩
  simp only [applySubst_nil, metaOccurs_var_inr, beq_eq_false_iff_ne]
  omega

/-- Restricting the metavariable domain of `SubstBelow`. -/
theorem SubstBelow.mono_dom {nr nm₁ nm₂ nm' : ℕ} (h : nm₁ ≤ nm₂) {σ : Subst L ℕ}
    (hσ : SubstBelow nr nm₂ nm' σ) : SubstBelow nr nm₁ nm' σ :=
  fun m hm => hσ m (Nat.lt_of_lt_of_le hm h)

/-- Tightening the rigid bound of `SubstBelow` from `nr + 1` to `nr` when `nr` does not occur. -/
theorem SubstBelow.of_not_rigidOccurs {nr nm nm' : ℕ} {σ : Subst L ℕ}
    (hsub : SubstBelow (nr + 1) nm nm' σ)
    (hchk : ∀ m < nm, rigidOccurs nr (applySubst σ (.var (.inr m))) = false) :
    SubstBelow nr nm nm' σ := by
  intro m hm
  refine ⟨fun r hr => ?_, (hsub m hm).2⟩
  by_cases hreq : r = nr
  · subst hreq
    exact hchk m hm
  · exact (hsub m hm).1 r (by omega)

/-- Composing a `GroundingBelow` with a `SubstBelow` clipped at `nm`. -/
theorem GroundingBelow.compose_subst {nr nm nm' : ℕ} {σ : Subst L ℕ} {g : ℕ → L.Term ℕ}
    (hσ : SubstBelow nr nm nm' σ) (hg : GroundingBelow nr g) :
    GroundingBelow nr
      (fun m => if m < nm then groundTerm g (applySubst σ (.var (.inr m))) else g m) := by
  intro m
  by_cases hm : m < nm
  · simp only [hm, ite_true]
    exact groundTerm_below hg (hσ m hm).1
  · simp only [hm, ite_false]
    exact hg m

/-- Constant grounding at rigid variable `0` satisfies `GroundingBelow nr` whenever `0 < nr`. -/
theorem GroundingBelow.const_var_zero {nr : ℕ} (h : 0 < nr) :
    GroundingBelow (L := L) nr (fun _ => Term.var 0) := by
  intro _ r hr
  simp only [termRigidOccurs, beq_eq_false_iff_ne]
  omega

/-- Rigid bound for `.var (.inl k)` when `k < nr`. -/
theorem TermRigidBelow.var_inl {nr k : ℕ} (hk : k < nr) :
    TermRigidBelow (L := L) nr (.var (.inl k)) := fun r hr => by
  simp only [rigidOccurs_var_inl, decide_eq_false_iff_not]
  omega

/-- Rigid bound for any flexible metavariable `.var (.inr m)`. -/
theorem TermRigidBelow.var_inr (nr m : ℕ) :
    TermRigidBelow (L := L) nr (.var (.inr m)) := fun _ _ => rfl

/-- Rigid bound for `sig.zeroTerm`. -/
theorem TermRigidBelow.zeroTerm (nr : ℕ) (sig : InductiveNatSig L) :
    TermRigidBelow nr (sig.zeroTerm : L.Term (ℕ ⊕ ℕ)) := fun _ _ => by
  simp [InductiveNatSig.zeroTerm_eq_func]

/-- Rigid bound for `sig.succTerm (.var (.inl k))` when `k < nr`. -/
theorem TermRigidBelow.succTerm_var_inl {nr k : ℕ} (hk : k < nr) (sig : InductiveNatSig L) :
    TermRigidBelow nr (sig.succTerm (.var (.inl k))) := by
  intro r hr
  simp only [InductiveNatSig.succTerm_eq_func, rigidOccurs_func, List.any_eq_false]
  intro i _
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [Matrix.cons_val_zero, rigidOccurs_var_inl]
  intro heq
  have := decide_eq_true_eq.mp heq
  omega

/-- Metavariable bound for any rigid variable `.var (.inl r)`. -/
theorem TermMetaBelow.var_inl (nm r : ℕ) :
    TermMetaBelow (L := L) nm (.var (.inl r)) := fun _ _ => rfl

/-- Metavariable bound for `.var (.inr m)` when `m < nm`. -/
theorem TermMetaBelow.var_inr {nm m : ℕ} (hm : m < nm) :
    TermMetaBelow (L := L) nm (.var (.inr m)) := fun m' hm' => by
  simp only [metaOccurs_var_inr, beq_eq_false_iff_ne]
  omega

/-- Metavariable bound for `sig.zeroTerm`. -/
theorem TermMetaBelow.zeroTerm (nm : ℕ) (sig : InductiveNatSig L) :
    TermMetaBelow nm (sig.zeroTerm : L.Term (ℕ ⊕ ℕ)) := fun _ _ => by
  simp [InductiveNatSig.zeroTerm_eq_func]

/-- Metavariable bound for `sig.succTerm (.var (.inl r))`. -/
theorem TermMetaBelow.succTerm_var_inl (nm r : ℕ) (sig : InductiveNatSig L) :
    TermMetaBelow nm (sig.succTerm (.var (.inl r))) := by
  intro m _
  simp only [InductiveNatSig.succTerm_eq_func, metaOccurs_func, List.any_eq_false]
  intro i _
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp

/-- Shared variable-elimination step for `unifyFuel_substBelow`. -/
private theorem substBelow_cons_of_varElim {nr nm x : ℕ} {s : L.Term (ℕ ⊕ ℕ)} {σ' : Subst L ℕ}
    (hsr : TermRigidBelow nr s) (hsm : TermMetaBelow nm s) (hσ' : SubstBelow nr nm nm σ') :
    SubstBelow nr nm nm ((x, s) :: σ') := by
  intro m hm
  rw [applySubst_cons]
  refine applySubst_term_below hσ' ?_ ?_
  · exact termRigidBelow_applySingle hsr (fun _ _ => rfl)
  · exact termMetaBelow_applySingle hsm
      (fun m' hm' => by simp only [metaOccurs_var_inr, beq_eq_false_iff_ne]; omega)

private theorem rest_below_applySingle {nr nm x : ℕ} {s : L.Term (ℕ ⊕ ℕ)}
    {rest : List (L.Term (ℕ ⊕ ℕ) × L.Term (ℕ ⊕ ℕ))}
    (hsr : TermRigidBelow nr s) (hsm : TermMetaBelow nm s)
    (hrest : ∀ p ∈ rest, TermRigidBelow nr p.1 ∧ TermRigidBelow nr p.2 ∧
      TermMetaBelow nm p.1 ∧ TermMetaBelow nm p.2) :
    ∀ p ∈ rest.map (fun p => (applySingle x s p.1, applySingle x s p.2)),
      TermRigidBelow nr p.1 ∧ TermRigidBelow nr p.2 ∧
        TermMetaBelow nm p.1 ∧ TermMetaBelow nm p.2 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  obtain ⟨hr1, hr2, hm1, hm2⟩ := hrest q hq
  exact ⟨termRigidBelow_applySingle hsr hr1, termRigidBelow_applySingle hsr hr2,
    termMetaBelow_applySingle hsm hm1, termMetaBelow_applySingle hsm hm2⟩

/-- `unifyFuel` preserves rigid and metavariable bounds for all metavariables `< nm`. -/
theorem unifyFuel_substBelow [∀ n, DecidableEq (L.Functions n)] :
    ∀ {fuel nr nm : ℕ} {eqs : List (L.Term (ℕ ⊕ ℕ) × L.Term (ℕ ⊕ ℕ))} {σ : Subst L ℕ},
      unifyFuel fuel eqs = some σ →
      (∀ p ∈ eqs, TermRigidBelow nr p.1 ∧ TermRigidBelow nr p.2 ∧
        TermMetaBelow nm p.1 ∧ TermMetaBelow nm p.2) →
        SubstBelow nr nm nm σ
  | 0, _, _, _, _, h, _ => by simp at h
  | _ + 1, nr, nm, [], σ, h, _ => by
      simp only [unifyFuel_succ_nil, Option.some.injEq] at h
      subst h
      exact substBelow_nil nr nm
  | fuel + 1, nr, nm, (t₁, t₂) :: rest, σ, h, hbd => by
      have hhead := hbd _ List.mem_cons_self
      have hrest : ∀ p ∈ rest, TermRigidBelow nr p.1 ∧ TermRigidBelow nr p.2 ∧
          TermMetaBelow nm p.1 ∧ TermMetaBelow nm p.2 :=
        fun p hp => hbd p (List.mem_cons_of_mem _ hp)
      rw [unifyFuel_succ_cons] at h
      split_ifs at h with heq
      · exact unifyFuel_substBelow h hrest
      · cases t₁ with
        | var v₁ =>
            cases v₁ with
            | inl a =>
                cases t₂ with
                | var v₂ =>
                    cases v₂ with
                    | inl b => simp at h
                    | inr x =>
                        dsimp only at h
                        split_ifs at h with hocc
                        cases hrec : unifyFuel fuel
                            (rest.map fun p => (applySingle x (.var (.inl a)) p.1,
                              applySingle x (.var (.inl a)) p.2)) with
                        | none => simp [hrec] at h
                        | some σ' =>
                            simp only [hrec, Option.some.injEq] at h
                            subst h
                            exact substBelow_cons_of_varElim hhead.1 hhead.2.2.1
                              (unifyFuel_substBelow hrec
                                (rest_below_applySingle hhead.1 hhead.2.2.1 hrest))
                | func f₂ ts₂ => simp at h
            | inr x =>
                dsimp only at h
                split_ifs at h with hocc
                cases hrec : unifyFuel fuel
                    (rest.map fun p => (applySingle x t₂ p.1, applySingle x t₂ p.2)) with
                | none => simp [hrec] at h
                | some σ' =>
                    simp only [hrec, Option.some.injEq] at h
                    subst h
                    exact substBelow_cons_of_varElim hhead.2.1 hhead.2.2.2
                      (unifyFuel_substBelow hrec
                        (rest_below_applySingle hhead.2.1 hhead.2.2.2 hrest))
        | @func l₁ f₁ ts₁ =>
            cases t₂ with
            | var v₂ =>
                cases v₂ with
                | inl b => simp at h
                | inr x =>
                    dsimp only at h
                    split_ifs at h with hocc
                    cases hrec : unifyFuel fuel
                        (rest.map fun p => (applySingle x (.func f₁ ts₁) p.1,
                          applySingle x (.func f₁ ts₁) p.2)) with
                    | none => simp [hrec] at h
                    | some σ' =>
                        simp only [hrec, Option.some.injEq] at h
                        subst h
                        exact substBelow_cons_of_varElim hhead.1 hhead.2.2.1
                          (unifyFuel_substBelow hrec
                            (rest_below_applySingle hhead.1 hhead.2.2.1 hrest))
            | @func l₂ f₂ ts₂ =>
                dsimp only at h
                split_ifs at h with hl hf
                subst hl
                subst hf
                refine unifyFuel_substBelow h ?_
                intro p hp
                rcases List.mem_append.mp hp with h1 | h2
                · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro r hrr
                    have h' := hhead.1 r hrr
                    simp only [rigidOccurs_func, List.any_eq_false] at h'
                    exact Bool.eq_false_iff.mpr (h' i hi)
                  · intro r hrr
                    have h' := hhead.2.1 r hrr
                    simp only [rigidOccurs_func, List.any_eq_false] at h'
                    exact Bool.eq_false_iff.mpr (h' i hi)
                  · intro m hmm
                    have h' := hhead.2.2.1 m hmm
                    simp only [metaOccurs_func, List.any_eq_false] at h'
                    exact Bool.eq_false_iff.mpr (h' i hi)
                  · intro m hmm
                    have h' := hhead.2.2.2 m hmm
                    simp only [metaOccurs_func, List.any_eq_false] at h'
                    exact Bool.eq_false_iff.mpr (h' i hi)
                · exact hrest p h2

/-- Convert a term with `Fin 0` bound variables to `L.Term (ℕ ⊕ ℕ)`. -/
@[expose] def termOfBound0 (u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) : L.Term (ℕ ⊕ ℕ) :=
  u.relabel (Sum.elim id Fin.elim0)

/-- Embed `L.Term (ℕ ⊕ ℕ)` back into `L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)`. -/
@[expose] def termToBound0 (u : L.Term (ℕ ⊕ ℕ)) : L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0) :=
  u.relabel Sum.inl

/-- `termOfBound0` is left-inverse to `Term.relabel Sum.inl`. -/
theorem termOfBound0_relabel_inl (u : L.Term (ℕ ⊕ ℕ)) :
    termOfBound0 (u.relabel Sum.inl : L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) = u := by
  induction u with
  | var _ => rfl
  | func _ _ ih =>
      simp only [Term.relabel, termOfBound0]
      congr 1
      funext i
      exact ih i

private theorem substFreeTerm_applySubst_bound0 (σ : Subst L ℕ)
    (u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) :
    FOFormula.substFreeTerm
        (Sum.elim (fun r => .var (.inl r)) (fun m => applySubst σ (.var (.inr m)))) u =
      termToBound0 (applySubst σ (termOfBound0 u)) := by
  rw [applySubst_eq_substMeta, termToBound0, termOfBound0, term_relabel_eq_subst,
    term_relabel_eq_subst, substMeta_eq_subst, term_subst_comp, term_subst_comp,
    FOFormula.substFreeTerm_eq_subst]
  congr 1
  funext x
  cases x with
  | inl v =>
      cases v with
      | inl r => rfl
      | inr m =>
          dsimp only [Sum.elim_inl, id_eq]
          exact term_relabel_eq_subst Sum.inl (applySubst σ (.var (.inr m)))
  | inr i => exact Fin.elim0 i

private theorem rigidOccurs_termOfBound0 (r : ℕ) (u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) :
    rigidOccurs r (termOfBound0 u) = FOFormula.freeOccursTerm (.inl r) u := by
  induction u with
  | var x =>
      cases x with
      | inl v =>
          cases v with
          | inl k => simp [termOfBound0]
          | inr _ => simp [termOfBound0]
      | inr i => exact Fin.elim0 i
  | func f ts ih =>
      simp only [termOfBound0, Term.relabel, rigidOccurs_func, FOFormula.freeOccursTerm_func]
      congr 1
      funext i
      exact ih i

private theorem metaOccurs_termOfBound0 (m : ℕ) (u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) :
    metaOccurs m (termOfBound0 u) = FOFormula.freeOccursTerm (.inr m) u := by
  induction u with
  | var x =>
      cases x with
      | inl v =>
          cases v with
          | inl _ => simp [termOfBound0]
          | inr k =>
              simp only [termOfBound0, Term.relabel, Sum.elim_inl, id_eq, metaOccurs_var_inr,
                FOFormula.freeOccursTerm_var_inl, Sum.inr.injEq]
              by_cases h : k = m
              · subst h
                simp
              · simp [h]
      | inr i => exact Fin.elim0 i
  | func f ts ih =>
      simp only [termOfBound0, Term.relabel, metaOccurs_func, FOFormula.freeOccursTerm_func]
      congr 1
      funext i
      exact ih i

private theorem freeOccursTerm_relabel_inl_rigid {nr d : ℕ} {w : L.Term (ℕ ⊕ ℕ)}
    (hw : TermRigidBelow nr w) (r : ℕ) (hr : nr ≤ r) :
    FOFormula.freeOccursTerm (.inl r) (w.relabel Sum.inl : L.Term ((ℕ ⊕ ℕ) ⊕ Fin d)) = false := by
  induction w with
  | var z =>
      cases z with
      | inl k =>
          have hk := hw r hr
          simp only [rigidOccurs_var_inl, decide_eq_false_iff_not] at hk
          simp [hk]
      | inr _ => simp
  | func f ws ihw =>
      simp only [Term.relabel, FOFormula.freeOccursTerm_func, List.any_eq_false]
      intro j hj
      refine Bool.eq_false_iff.mp (ihw j ?_)
      intro r' hr'
      have h' := hw r' hr'
      simp only [rigidOccurs_func, List.any_eq_false] at h'
      exact Bool.eq_false_iff.mpr (h' j hj)

private theorem freeOccursTerm_relabel_inl_meta {nm d : ℕ} {w : L.Term (ℕ ⊕ ℕ)}
    (hw : TermMetaBelow nm w) (m : ℕ) (hm : nm ≤ m) :
    FOFormula.freeOccursTerm (.inr m) (w.relabel Sum.inl : L.Term ((ℕ ⊕ ℕ) ⊕ Fin d)) = false := by
  induction w with
  | var z =>
      cases z with
      | inl _ => simp
      | inr k =>
          have hk := hw m hm
          simp only [metaOccurs_var_inr, beq_eq_false_iff_ne] at hk
          simp [hk]
  | func f ws ihw =>
      simp only [Term.relabel, FOFormula.freeOccursTerm_func, List.any_eq_false]
      intro j hj
      refine Bool.eq_false_iff.mp (ihw j ?_)
      intro m' hm'
      have h' := hw m' hm'
      simp only [metaOccurs_func, List.any_eq_false] at h'
      exact Bool.eq_false_iff.mpr (h' j hj)

/-- Preserving `FormulaRigidBelow` and `FormulaMetaBelow` under `applySubstFormula`. -/
theorem applySubstFormula_below {nr nm nm' : ℕ} {σ : Subst L ℕ}
    (hσ : SubstBelow nr nm nm' σ) {d : ℕ} {φ : FOFormula L (ℕ ⊕ ℕ) d}
    (hrig : FormulaRigidBelow nr φ) (hmeta : FormulaMetaBelow nm φ) :
    FormulaRigidBelow nr (applySubstFormula σ φ) ∧
      FormulaMetaBelow nm' (applySubstFormula σ φ) := by
  induction φ with
  | @lit d' _ R ts =>
      let σMap : ℕ ⊕ ℕ → L.Term (ℕ ⊕ ℕ) :=
        Sum.elim (fun k => .var (.inl k)) (fun m => applySubst σ (.var (.inr m)))
      have hterm : ∀ (u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin d')),
          (∀ r, nr ≤ r → FOFormula.freeOccursTerm (.inl r) u = false) →
          (∀ m, nm ≤ m → FOFormula.freeOccursTerm (.inr m) u = false) →
          (∀ r, nr ≤ r →
            FOFormula.freeOccursTerm (.inl r) (FOFormula.substFreeTerm σMap u) = false) ∧
          (∀ m, nm' ≤ m →
            FOFormula.freeOccursTerm (.inr m) (FOFormula.substFreeTerm σMap u) = false) := by
        intro u hur hum
        induction u with
        | var x =>
            cases x with
            | inl v =>
                cases v with
                | inl k =>
                    refine ⟨fun r hr => ?_, fun _ _ => by simp [σMap]⟩
                    have hk := hur r hr
                    simp only [FOFormula.freeOccursTerm_var_inl, decide_eq_false_iff_not] at hk
                    simp [σMap, hk]
                | inr y =>
                    by_cases hy : y < nm
                    · obtain ⟨hrig', hmeta'⟩ := hσ y hy
                      exact ⟨freeOccursTerm_relabel_inl_rigid hrig',
                        freeOccursTerm_relabel_inl_meta hmeta'⟩
                    · have hfalse := hum y (Nat.le_of_not_lt hy)
                      simp at hfalse
            | inr _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        | func f us ih =>
            have hsub : ∀ j,
                (∀ r, nr ≤ r →
                  FOFormula.freeOccursTerm (.inl r)
                    (FOFormula.substFreeTerm σMap (us j)) = false) ∧
                (∀ m, nm' ≤ m →
                  FOFormula.freeOccursTerm (.inr m)
                    (FOFormula.substFreeTerm σMap (us j)) = false) := by
              intro j
              refine ih j ?_ ?_
              · intro r hr
                have h' := hur r hr
                simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at h'
                exact Bool.eq_false_iff.mpr (h' j (List.mem_finRange j))
              · intro m hm
                have h' := hum m hm
                simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at h'
                exact Bool.eq_false_iff.mpr (h' j (List.mem_finRange j))
            refine ⟨fun r hr => ?_, fun m hm => ?_⟩
            · simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func,
                List.any_eq_false]
              intro j _
              exact Bool.eq_false_iff.mp ((hsub j).1 r hr)
            · simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func,
                List.any_eq_false]
              intro j _
              exact Bool.eq_false_iff.mp ((hsub j).2 m hm)
      exact ⟨fun i => (hterm (ts i) (hrig i) (hmeta i)).1,
        fun i => (hterm (ts i) (hrig i) (hmeta i)).2⟩
  | and _ _ ih₁ ih₂ =>
      exact ⟨⟨(ih₁ hrig.1 hmeta.1).1, (ih₂ hrig.2 hmeta.2).1⟩,
        ⟨(ih₁ hrig.1 hmeta.1).2, (ih₂ hrig.2 hmeta.2).2⟩⟩
  | or _ _ ih₁ ih₂ =>
      exact ⟨⟨(ih₁ hrig.1 hmeta.1).1, (ih₂ hrig.2 hmeta.2).1⟩,
        ⟨(ih₁ hrig.1 hmeta.1).2, (ih₂ hrig.2 hmeta.2).2⟩⟩
  | imp _ _ ih₁ ih₂ =>
      exact ⟨⟨(ih₁ hrig.1 hmeta.1).1, (ih₂ hrig.2 hmeta.2).1⟩,
        ⟨(ih₁ hrig.1 hmeta.1).2, (ih₂ hrig.2 hmeta.2).2⟩⟩
  | all _ ih => exact ih hrig hmeta
  | ex _ ih => exact ih hrig hmeta

/-- Preserving `FormulaRigidBelow` and `FormulaMetaBelow` under `openBound`. -/
theorem openBound_below {nr nm : ℕ} {t : L.Term (ℕ ⊕ ℕ)}
    (htr : TermRigidBelow nr t) (htm : TermMetaBelow nm t)
    {d : ℕ} {φ : FOFormula L (ℕ ⊕ ℕ) (d + 1)}
    (hrig : FormulaRigidBelow nr φ) (hmeta : FormulaMetaBelow nm φ) :
    FormulaRigidBelow nr (φ.openBound t) ∧ FormulaMetaBelow nm (φ.openBound t) := by
  match φ with
  | .lit R ts =>
      have hterm : ∀ (u : L.Term ((ℕ ⊕ ℕ) ⊕ Fin (d + 1))),
          (∀ r, nr ≤ r → FOFormula.freeOccursTerm (.inl r) u = false) →
          (∀ m, nm ≤ m → FOFormula.freeOccursTerm (.inr m) u = false) →
          (∀ r, nr ≤ r →
            FOFormula.freeOccursTerm (.inl r) (FOFormula.openBoundTerm t u) = false) ∧
          (∀ m, nm ≤ m →
            FOFormula.freeOccursTerm (.inr m) (FOFormula.openBoundTerm t u) = false) := by
        intro u hur hum
        induction u with
        | var x =>
            cases x with
            | inl _ => exact ⟨fun r hr => hur r hr, fun m hm => hum m hm⟩
            | inr i =>
                refine Fin.cases ?_ (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) i
                exact ⟨freeOccursTerm_relabel_inl_rigid htr, freeOccursTerm_relabel_inl_meta htm⟩
        | func f us ih =>
            have hsub : ∀ j,
                (∀ r, nr ≤ r →
                  FOFormula.freeOccursTerm (.inl r)
                    (FOFormula.openBoundTerm t (us j)) = false) ∧
                (∀ m, nm ≤ m →
                  FOFormula.freeOccursTerm (.inr m)
                    (FOFormula.openBoundTerm t (us j)) = false) := by
              intro j
              refine ih j ?_ ?_
              · intro r hr
                have h' := hur r hr
                simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at h'
                exact Bool.eq_false_iff.mpr (h' j (List.mem_finRange j))
              · intro m hm
                have h' := hum m hm
                simp only [FOFormula.freeOccursTerm_func, List.any_eq_false] at h'
                exact Bool.eq_false_iff.mpr (h' j (List.mem_finRange j))
            refine ⟨fun r hr => ?_, fun m hm => ?_⟩
            · simp only [FOFormula.openBoundTerm_func, FOFormula.freeOccursTerm_func,
                List.any_eq_false]
              intro j _
              exact Bool.eq_false_iff.mp ((hsub j).1 r hr)
            · simp only [FOFormula.openBoundTerm_func, FOFormula.freeOccursTerm_func,
                List.any_eq_false]
              intro j _
              exact Bool.eq_false_iff.mp ((hsub j).2 m hm)
      simp only [FOFormula.openBound_lit]
      exact ⟨fun i => (hterm (ts i) (hrig i) (hmeta i)).1,
        fun i => (hterm (ts i) (hrig i) (hmeta i)).2⟩
  | .and ψ θ =>
      simp only [FOFormula.openBound_and]
      have h₁ := openBound_below htr htm (φ := ψ) hrig.1 hmeta.1
      have h₂ := openBound_below htr htm (φ := θ) hrig.2 hmeta.2
      exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  | .or ψ θ =>
      simp only [FOFormula.openBound_or]
      have h₁ := openBound_below htr htm (φ := ψ) hrig.1 hmeta.1
      have h₂ := openBound_below htr htm (φ := θ) hrig.2 hmeta.2
      exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  | .imp ψ θ =>
      simp only [FOFormula.openBound_imp]
      have h₁ := openBound_below htr htm (φ := ψ) hrig.1 hmeta.1
      have h₂ := openBound_below htr htm (φ := θ) hrig.2 hmeta.2
      exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  | .all ψ =>
      simp only [FOFormula.openBound_all]
      exact openBound_below htr htm (φ := ψ) hrig hmeta
  | .ex ψ =>
      simp only [FOFormula.openBound_ex]
      exact openBound_below htr htm (φ := ψ) hrig hmeta
termination_by φ.size
decreasing_by
  all_goals simp [FOFormula.size]
  all_goals omega

/-- Variable bounds for `freshenRuleFormula`. -/
theorem freshenRuleFormula_below {base k : ℕ} :
    ∀ {d : ℕ} (φ : FOFormula L ℕ d), nextRigidOfFormula φ ≤ k → ∀ nr : ℕ,
      FormulaRigidBelow nr (freshenRuleFormula base φ) ∧
        FormulaMetaBelow (base + k) (freshenRuleFormula base φ)
  | _, .lit (d := d') R ts, hk, nr => by
      constructor
      · intro i r _
        suffices ∀ u : L.Term (ℕ ⊕ Fin d'),
            FOFormula.freeOccursTerm (.inl r)
              (FOFormula.substFreeTerm (fun j => (Term.var (.inr (base + j)) : L.Term (ℕ ⊕ ℕ))) u) =
              false by
          exact this (ts i)
        intro u
        induction u with
        | var x =>
            cases x with
            | inl _ => simp
            | inr _ => rfl
        | func f us ih =>
            simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func,
              List.any_eq_false]
            intro j _
            exact Bool.eq_false_iff.mp (ih j)
      · intro i m hm
        have hle : nextRigidOfTerm (ts i) ≤ k :=
          le_trans (le_foldl_max_of_mem (fun j => nextRigidOfTerm (ts j))
            (List.mem_finRange i) 0) hk
        suffices ∀ u : L.Term (ℕ ⊕ Fin d'), nextRigidOfTerm u ≤ k →
            FOFormula.freeOccursTerm (.inr m)
              (FOFormula.substFreeTerm (fun j => (Term.var (.inr (base + j)) : L.Term (ℕ ⊕ ℕ))) u) =
              false by
          exact this (ts i) hle
        intro u hu
        induction u with
        | var x =>
            cases x with
            | inl j =>
                simp only [nextRigidOfTerm] at hu
                simp only [FOFormula.substFreeTerm_var_inl, Term.relabel,
                  FOFormula.freeOccursTerm_var_inl, decide_eq_false_iff_not]
                intro heq
                have := Sum.inr.inj heq
                omega
            | inr _ => rfl
        | func f us ih =>
            simp only [FOFormula.substFreeTerm_func, FOFormula.freeOccursTerm_func,
              List.any_eq_false]
            intro j hj
            have hlj : nextRigidOfTerm (us j) ≤ k :=
              le_trans (le_foldl_max_of_mem (fun j' => nextRigidOfTerm (us j')) hj 0) hu
            exact Bool.eq_false_iff.mp (ih j hlj)
  | _, .and φ ψ, hk, nr => by
      simp only [nextRigidOfFormula, Nat.max_le] at hk
      exact ⟨⟨(freshenRuleFormula_below φ hk.1 nr).1, (freshenRuleFormula_below ψ hk.2 nr).1⟩,
        ⟨(freshenRuleFormula_below φ hk.1 nr).2, (freshenRuleFormula_below ψ hk.2 nr).2⟩⟩
  | _, .or φ ψ, hk, nr => by
      simp only [nextRigidOfFormula, Nat.max_le] at hk
      exact ⟨⟨(freshenRuleFormula_below φ hk.1 nr).1, (freshenRuleFormula_below ψ hk.2 nr).1⟩,
        ⟨(freshenRuleFormula_below φ hk.1 nr).2, (freshenRuleFormula_below ψ hk.2 nr).2⟩⟩
  | _, .imp φ ψ, hk, nr => by
      simp only [nextRigidOfFormula, Nat.max_le] at hk
      exact ⟨⟨(freshenRuleFormula_below φ hk.1 nr).1, (freshenRuleFormula_below ψ hk.2 nr).1⟩,
        ⟨(freshenRuleFormula_below φ hk.1 nr).2, (freshenRuleFormula_below ψ hk.2 nr).2⟩⟩
  | _, .all φ, hk, nr => freshenRuleFormula_below φ hk nr
  | _, .ex φ, hk, nr => freshenRuleFormula_below φ hk nr

/-! ### Literal Unification and Theorem Peeling -/

/-- Unify two `MFormula` literals using Robinson unification (`unifyFuel`). -/
@[expose] def unifyLit [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    (fuel : ℕ) : MFormula L → MFormula L → Option (Subst L ℕ)
  | .lit (l := l₁) R₁ ts₁, .lit (l := l₂) R₂ ts₂ =>
      if h : l₁ = l₂ then
        if h ▸ R₁ = R₂ then
          unifyFuel fuel ((List.finRange l₁).map fun i =>
            (termOfBound0 (ts₁ i), termOfBound0 (ts₂ (Fin.cast h i))))
        else none
      else none
  | _, _ => none

/-- Soundness of `unifyLit`: returns a substitution making the two literals equal. -/
theorem unifyLit_sound [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]
    {fuel : ℕ} {φ ψ : MFormula L} {σ : Subst L ℕ} (h : unifyLit fuel φ ψ = some σ) :
    applySubstFormula σ φ = applySubstFormula σ ψ := by
  cases φ with
  | lit R₁ ts₁ =>
      cases ψ with
      | lit R₂ ts₂ =>
          simp only [unifyLit] at h
          split_ifs at h with hl hR
          subst hl
          subst hR
          have hsound := unifyFuel_sound h
          simp only [applySubstFormula_lit]
          congr 1
          funext i
          rw [substFreeTerm_applySubst_bound0, substFreeTerm_applySubst_bound0]
          congr 1
          exact hsound _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | _ => simp [unifyLit] at h
  | _ => simp [unifyLit] at h

/-- `unifyLit` preserves rigid and metavariable bounds. -/
theorem unifyLit_substBelow [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)]
    {fuel nr nm : ℕ} {φ ψ : MFormula L} {σ : Subst L ℕ}
    (h : unifyLit fuel φ ψ = some σ)
    (hr₁ : FormulaRigidBelow nr φ) (hm₁ : FormulaMetaBelow nm φ)
    (hr₂ : FormulaRigidBelow nr ψ) (hm₂ : FormulaMetaBelow nm ψ) :
    SubstBelow nr nm nm σ := by
  cases φ with
  | lit R₁ ts₁ =>
      cases ψ with
      | lit R₂ ts₂ =>
          simp only [unifyLit] at h
          split_ifs at h with hl hR
          subst hl
          subst hR
          refine unifyFuel_substBelow h ?_
          intro p hp
          rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro r hrr
            rw [rigidOccurs_termOfBound0]
            exact hr₁ i r hrr
          · intro r hrr
            rw [rigidOccurs_termOfBound0]
            exact hr₂ i r hrr
          · intro m hmm
            rw [metaOccurs_termOfBound0]
            exact hm₁ i m hmm
          · intro m hmm
            rw [metaOccurs_termOfBound0]
            exact hm₂ i m hmm
      | _ => simp [unifyLit] at h
  | _ => simp [unifyLit] at h

/-- Peel leading `∀` quantifiers (allocating fresh metavariables starting at `nextMeta`) and
leading `⇒` implications into a list of premise subgoals and a head conclusion. -/
@[expose] def peelTheorem (nextMeta : ℕ) (φ : MFormula L) :
    List (MFormula L) × MFormula L × ℕ :=
  match φ with
  | .all ψ => peelTheorem (nextMeta + 1) (ψ.openBound (.var (.inr nextMeta)))
  | .imp ψ θ =>
      let (ps, head, nm') := peelTheorem nextMeta θ
      (ψ :: ps, head, nm')
  | ψ => ([], ψ, nextMeta)
termination_by φ.size
decreasing_by
  · simp [FOFormula.size, FOFormula.size_openBound]
  · simp [FOFormula.size]
    omega

@[simp]
theorem peelTheorem_all (nextMeta : ℕ) (ψ : FOFormula L (ℕ ⊕ ℕ) 1) :
    peelTheorem nextMeta (.all ψ) =
      peelTheorem (nextMeta + 1) (ψ.openBound (.var (.inr nextMeta))) := by
  simp [peelTheorem]

@[simp]
theorem peelTheorem_imp (nextMeta : ℕ) (ψ θ : MFormula L) :
    peelTheorem nextMeta (.imp ψ θ) =
      let (ps, head, nm') := peelTheorem nextMeta θ
      (ψ :: ps, head, nm') := by
  simp [peelTheorem]

@[simp]
theorem peelTheorem_lit (nextMeta : ℕ) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) :
    peelTheorem nextMeta (.lit R ts) = ([], .lit R ts, nextMeta) := by
  simp [peelTheorem]

/-- Variable bounds and natural-deduction derivability for `peelTheorem`. -/
theorem peelTheorem_spec {env : TheoryEnv L} {ind : Option (InductiveNatSig L)}
    {nr : ℕ} (φ : MFormula L) (nm : ℕ)
    (hr : FormulaRigidBelow nr φ) (hm : FormulaMetaBelow nm φ) :
    nm ≤ (peelTheorem nm φ).2.2 ∧
    (∀ p ∈ (peelTheorem nm φ).1,
      FormulaRigidBelow nr p ∧ FormulaMetaBelow (peelTheorem nm φ).2.2 p) ∧
    FormulaRigidBelow nr (peelTheorem nm φ).2.1 ∧
    FormulaMetaBelow (peelTheorem nm φ).2.2 (peelTheorem nm φ).2.1 ∧
    (∀ (Γ : List (FOFormula L ℕ 0)) (g : ℕ → L.Term ℕ),
      InferenceSystem.DerivableIn (FOND env ind) (Γ, groundFormula g φ) →
      (∀ p ∈ (peelTheorem nm φ).1,
        InferenceSystem.DerivableIn (FOND env ind) (Γ, groundFormula g p)) →
      InferenceSystem.DerivableIn (FOND env ind) (Γ, groundFormula g (peelTheorem nm φ).2.1)) := by
  match φ with
  | .all ψ =>
      have htr : TermRigidBelow (L := L) nr (.var (.inr nm)) := fun _ _ => rfl
      have htm : TermMetaBelow (L := L) (nm + 1) (.var (.inr nm)) := fun m hmm => by
        simp only [metaOccurs_var_inr, beq_eq_false_iff_ne]
        omega
      have hop := openBound_below htr htm hr (hm.mono (Nat.le_succ nm))
      have ih := peelTheorem_spec (env := env) (ind := ind)
        (ψ.openBound (.var (.inr nm))) (nm + 1) hop.1 hop.2
      simp only [peelTheorem]
      refine ⟨le_trans (Nat.le_succ nm) ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_⟩
      intro Γ g ⟨d⟩ hps
      have dinst : FONatDed env ind Γ (groundFormula g (ψ.openBound (.var (.inr nm)))) := by
        rw [groundFormula_openBound]
        exact FONatDed.allElim (g nm) d
      exact ih.2.2.2.2 Γ g ⟨dinst⟩ hps
  | .imp ψ θ =>
      have ih := peelTheorem_spec (env := env) (ind := ind) θ nm hr.2 hm.2
      simp only [peelTheorem]
      refine ⟨ih.1, ?_, ih.2.2.1, ih.2.2.2.1, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨hr.1, hm.1.mono ih.1⟩
        · exact ih.2.1 p hmem
      · intro Γ g ⟨d⟩ hps
        have ⟨dψ⟩ := hps ψ List.mem_cons_self
        have dθ : FONatDed env ind Γ (groundFormula g θ) := FONatDed.impElim d dψ
        exact ih.2.2.2.2 Γ g ⟨dθ⟩ (fun p hp => hps p (List.mem_cons_of_mem _ hp))
  | .lit R ts =>
      simp only [peelTheorem]
      exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), hr, hm, fun _ _ h _ => h⟩
  | .and ψ θ =>
      simp only [peelTheorem]
      exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), hr, hm, fun _ _ h _ => h⟩
  | .or ψ θ =>
      simp only [peelTheorem]
      exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), hr, hm, fun _ _ h _ => h⟩
  | .ex ψ =>
      simp only [peelTheorem]
      exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), hr, hm, fun _ _ h _ => h⟩
termination_by φ.size
decreasing_by
  · simp [FOFormula.size, FOFormula.size_openBound]
  · simp [FOFormula.size]
    omega

end MetaFormulas

end Papers.arxiv_2409_13872
