module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Fold
import Mathlib.Tactic.Linarith

/-!
# Core Syntax Definitions and Semantic Equation API

This module defines the two-tier locally nameless syntax `L^=` and `L_ι^=` from Section 2
(`main.tex:136-159`) of Indrzejczak and Petrukhin (`arXiv:2412.01712`), bisequents
(`main.tex:343-348`), parameter substitution, binder opening, complexity measures, and Lambert's
principles `(L→)` and `(L←)` (`main.tex:120-122`), together with constructor-indexed `@[simp]`
equation lemmas for downstream modules.

## Main definitions

- `KleeneVariant`: selects strong Kleene (`K₃`) or weak Kleene (`K₃^w`) connectives.
- `BaseTerm`, `BaseFormula`: terms and formulas of the description-free language `L^=`.
- `Term`, `Formula`: terms and formulas of `L_ι^=` with non-nested closed descriptions.
- `Bisequent`: ordered pair of finite multisets `Γ ⇒ Δ | Π ⇒ Σ`.
- `lambertImp`, `lambertConv`: the Lambert principles `(L→)` and `(L←)`.
-/

public section

namespace Papers.arxiv_2412_01712

/-- Selection between the strong Kleene (`K₃`) and weak Kleene (`K₃^w`) variants of
neutral free logic (`main.tex:190-255`). -/
inductive KleeneVariant : Type
  | strong
  | weak
  deriving DecidableEq, Repr

/-- Terms of the description-free language `L^=` with `n` bound variables in scope
(`main.tex:138-154`). Free individual variables (parameters) are indexed by `ℕ`, and
bound variables use de Bruijn indices `Fin n`. -/
inductive BaseTerm : ℕ → Type
  | param {n : ℕ} (a : ℕ) : BaseTerm n
  | bvar {n : ℕ} (i : Fin n) : BaseTerm n
  deriving DecidableEq

/-- Formulas of the description-free language `L^=` with `n` bound variables in scope
(`main.tex:138-154`). Predicate symbols of arity `k` are indexed by `(k, p) : ℕ × ℕ`. -/
inductive BaseFormula : ℕ → Type
  | pred {n : ℕ} (k : ℕ) (p : ℕ) (ts : Fin k → BaseTerm n) : BaseFormula n
  | existsE {n : ℕ} (t : BaseTerm n) : BaseFormula n
  | eq {n : ℕ} (t₁ t₂ : BaseTerm n) : BaseFormula n
  | neg {n : ℕ} (φ : BaseFormula n) : BaseFormula n
  | and {n : ℕ} (φ ψ : BaseFormula n) : BaseFormula n
  | imp {n : ℕ} (φ ψ : BaseFormula n) : BaseFormula n
  | all {n : ℕ} (φ : BaseFormula (n + 1)) : BaseFormula n

/-- Terms of the extended language `L_ι^=` with `n` bound variables in scope
(`main.tex:152-156`). Definite descriptions `Term.iota φ` bind a single variable in a
description-free body `φ : BaseFormula 1`, reflecting the paper's restriction that
definite descriptions are closed (no free bound variables) and contain no nested
descriptions (`main.tex:115, 125, 183`). -/
inductive Term : ℕ → Type
  | param {n : ℕ} (a : ℕ) : Term n
  | bvar {n : ℕ} (i : Fin n) : Term n
  | iota {n : ℕ} (φ : BaseFormula 1) : Term n

/-- Formulas of the extended language `L_ι^=` with `n` bound variables in scope
(`main.tex:152-156`). Sequent formulas and sentences live at level `n = 0`. -/
inductive Formula : ℕ → Type
  | pred {n : ℕ} (k : ℕ) (p : ℕ) (ts : Fin k → Term n) : Formula n
  | existsE {n : ℕ} (t : Term n) : Formula n
  | eq {n : ℕ} (t₁ t₂ : Term n) : Formula n
  | neg {n : ℕ} (φ : Formula n) : Formula n
  | and {n : ℕ} (φ ψ : Formula n) : Formula n
  | imp {n : ℕ} (φ ψ : Formula n) : Formula n
  | all {n : ℕ} (φ : Formula (n + 1)) : Formula n

/-- A closed term (no free bound variables; may contain parameters or a description). -/
abbrev ClosedTerm : Type := Term 0

/-- A closed formula (no free bound variables; may contain free parameters). -/
abbrev Sentence : Type := Formula 0

/-- Embed a description-free term into `Term n`. -/
@[expose]
def BaseTerm.toTerm {n : ℕ} : BaseTerm n → Term n
  | .param a => .param a
  | .bvar i => .bvar i

@[simp] theorem BaseTerm.toTerm_param {n : ℕ} (a : ℕ) :
    (BaseTerm.param (n := n) a).toTerm = .param a := rfl
@[simp] theorem BaseTerm.toTerm_bvar {n : ℕ} (i : Fin n) :
    (BaseTerm.bvar i).toTerm = .bvar i := rfl

/-- Embed a description-free formula into `Formula n`. -/
@[expose]
def BaseFormula.toFormula {n : ℕ} : BaseFormula n → Formula n
  | .pred k p ts => .pred k p (fun i ↦ (ts i).toTerm)
  | .existsE t => .existsE t.toTerm
  | .eq t₁ t₂ => .eq t₁.toTerm t₂.toTerm
  | .neg φ => .neg φ.toFormula
  | .and φ ψ => .and φ.toFormula ψ.toFormula
  | .imp φ ψ => .imp φ.toFormula ψ.toFormula
  | .all φ => .all φ.toFormula

@[simp] theorem BaseFormula.toFormula_pred {n k p : ℕ} (ts : Fin k → BaseTerm n) :
    (BaseFormula.pred k p ts).toFormula = .pred k p (fun i ↦ (ts i).toTerm) := rfl
@[simp] theorem BaseFormula.toFormula_existsE {n : ℕ} (t : BaseTerm n) :
    (BaseFormula.existsE t).toFormula = .existsE t.toTerm := rfl
@[simp] theorem BaseFormula.toFormula_eq {n : ℕ} (t₁ t₂ : BaseTerm n) :
    (BaseFormula.eq t₁ t₂).toFormula = .eq t₁.toTerm t₂.toTerm := rfl
@[simp] theorem BaseFormula.toFormula_neg {n : ℕ} (φ : BaseFormula n) :
    (BaseFormula.neg φ).toFormula = .neg φ.toFormula := rfl
@[simp] theorem BaseFormula.toFormula_and {n : ℕ} (φ ψ : BaseFormula n) :
    (BaseFormula.and φ ψ).toFormula = .and φ.toFormula ψ.toFormula := rfl
@[simp] theorem BaseFormula.toFormula_imp {n : ℕ} (φ ψ : BaseFormula n) :
    (BaseFormula.imp φ ψ).toFormula = .imp φ.toFormula ψ.toFormula := rfl
@[simp] theorem BaseFormula.toFormula_all {n : ℕ} (φ : BaseFormula (n + 1)) :
    (BaseFormula.all φ).toFormula = .all φ.toFormula := rfl

/-- Lift a bound variable index under a quantifier binder. -/
@[expose]
def BaseTerm.lift {n : ℕ} : BaseTerm n → BaseTerm (n + 1)
  | .param a => .param a
  | .bvar i => .bvar i.succ

@[simp] theorem BaseTerm.lift_param {n : ℕ} (a : ℕ) :
    (BaseTerm.param (n := n) a).lift = .param a := rfl
@[simp] theorem BaseTerm.lift_bvar {n : ℕ} (i : Fin n) :
    (BaseTerm.bvar i).lift = .bvar i.succ := rfl

/-- Apply a bound-variable substitution `ρ : Fin n → BaseTerm m` to a `BaseTerm n`. -/
@[expose]
def BaseTerm.bind {n m : ℕ} (ρ : Fin n → BaseTerm m) : BaseTerm n → BaseTerm m
  | .param a => .param a
  | .bvar i => ρ i

@[simp] theorem BaseTerm.bind_param {n m : ℕ} (ρ : Fin n → BaseTerm m) (a : ℕ) :
    (BaseTerm.param a).bind ρ = .param a := rfl
@[simp] theorem BaseTerm.bind_bvar {n m : ℕ} (ρ : Fin n → BaseTerm m) (i : Fin n) :
    (BaseTerm.bvar i).bind ρ = ρ i := rfl

/-- Lift a bound-variable environment under one `∀` binder. -/
@[expose]
def BaseTerm.liftEnv {n m : ℕ} (ρ : Fin n → BaseTerm m) : Fin (n + 1) → BaseTerm (m + 1) :=
  Fin.cases (.bvar 0) (fun i ↦ (ρ i).lift)

@[simp] theorem BaseTerm.liftEnv_zero {n m : ℕ} (ρ : Fin n → BaseTerm m) :
    BaseTerm.liftEnv ρ 0 = .bvar 0 := rfl
@[simp] theorem BaseTerm.liftEnv_succ {n m : ℕ} (ρ : Fin n → BaseTerm m) (i : Fin n) :
    BaseTerm.liftEnv ρ i.succ = (ρ i).lift := rfl

/-- Apply a bound-variable substitution `ρ` to a description-free formula. -/
@[expose]
def BaseFormula.bind {n m : ℕ} (ρ : Fin n → BaseTerm m) : BaseFormula n → BaseFormula m
  | .pred k p ts => .pred k p (fun i ↦ (ts i).bind ρ)
  | .existsE t => .existsE (t.bind ρ)
  | .eq t₁ t₂ => .eq (t₁.bind ρ) (t₂.bind ρ)
  | .neg φ => .neg (φ.bind ρ)
  | .and φ ψ => .and (φ.bind ρ) (ψ.bind ρ)
  | .imp φ ψ => .imp (φ.bind ρ) (ψ.bind ρ)
  | .all φ => .all (φ.bind (BaseTerm.liftEnv ρ))

@[simp] theorem BaseFormula.bind_pred {n m k p : ℕ} (ρ : Fin n → BaseTerm m)
    (ts : Fin k → BaseTerm n) :
    (BaseFormula.pred k p ts).bind ρ = .pred k p (fun i ↦ (ts i).bind ρ) := rfl
@[simp] theorem BaseFormula.bind_existsE {n m : ℕ} (ρ : Fin n → BaseTerm m) (t : BaseTerm n) :
    (BaseFormula.existsE t).bind ρ = .existsE (t.bind ρ) := rfl
@[simp] theorem BaseFormula.bind_eq {n m : ℕ} (ρ : Fin n → BaseTerm m) (t₁ t₂ : BaseTerm n) :
    (BaseFormula.eq t₁ t₂).bind ρ = .eq (t₁.bind ρ) (t₂.bind ρ) := rfl
@[simp] theorem BaseFormula.bind_neg {n m : ℕ} (ρ : Fin n → BaseTerm m) (φ : BaseFormula n) :
    (BaseFormula.neg φ).bind ρ = .neg (φ.bind ρ) := rfl
@[simp] theorem BaseFormula.bind_and {n m : ℕ} (ρ : Fin n → BaseTerm m) (φ ψ : BaseFormula n) :
    (BaseFormula.and φ ψ).bind ρ = .and (φ.bind ρ) (ψ.bind ρ) := rfl
@[simp] theorem BaseFormula.bind_imp {n m : ℕ} (ρ : Fin n → BaseTerm m) (φ ψ : BaseFormula n) :
    (BaseFormula.imp φ ψ).bind ρ = .imp (φ.bind ρ) (ψ.bind ρ) := rfl
@[simp] theorem BaseFormula.bind_all {n m : ℕ} (ρ : Fin n → BaseTerm m)
    (φ : BaseFormula (n + 1)) :
    (BaseFormula.all φ).bind ρ = .all (φ.bind (BaseTerm.liftEnv ρ)) := rfl

/-- Open a 1-variable description-free formula `φ : BaseFormula 1` with a parameter `a`. -/
@[expose]
def BaseFormula.openParam (φ : BaseFormula 1) (a : ℕ) : BaseFormula 0 :=
  φ.bind (fun _ ↦ .param a)

/-- Characterization of `BaseFormula.openParam` in terms of `BaseFormula.bind`. -/
theorem BaseFormula.openParam_eq_bind (φ : BaseFormula 1) (a : ℕ) :
    φ.openParam a = φ.bind (fun _ ↦ .param a) := rfl

@[simp] theorem BaseFormula.openParam_pred {k p : ℕ} (ts : Fin k → BaseTerm 1) (a : ℕ) :
    (BaseFormula.pred k p ts).openParam a = .pred k p (fun i ↦ (ts i).bind (fun _ ↦ .param a)) :=
  rfl
@[simp] theorem BaseFormula.openParam_existsE (t : BaseTerm 1) (a : ℕ) :
    (BaseFormula.existsE t).openParam a = .existsE (t.bind (fun _ ↦ .param a)) := rfl
@[simp] theorem BaseFormula.openParam_eq (t₁ t₂ : BaseTerm 1) (a : ℕ) :
    (BaseFormula.eq t₁ t₂).openParam a =
      .eq (t₁.bind (fun _ ↦ .param a)) (t₂.bind (fun _ ↦ .param a)) := rfl
@[simp] theorem BaseFormula.openParam_neg (φ : BaseFormula 1) (a : ℕ) :
    (BaseFormula.neg φ).openParam a = .neg (φ.openParam a) := rfl
@[simp] theorem BaseFormula.openParam_and (φ ψ : BaseFormula 1) (a : ℕ) :
    (BaseFormula.and φ ψ).openParam a = .and (φ.openParam a) (ψ.openParam a) := rfl
@[simp] theorem BaseFormula.openParam_imp (φ ψ : BaseFormula 1) (a : ℕ) :
    (BaseFormula.imp φ ψ).openParam a = .imp (φ.openParam a) (ψ.openParam a) := rfl
@[simp] theorem BaseFormula.openParam_all (φ : BaseFormula 2) (a : ℕ) :
    (BaseFormula.all φ).openParam a = .all (φ.bind (BaseTerm.liftEnv (fun _ ↦ .param a))) := rfl

/-- Lift a `Term n` under one `∀` binder. -/
@[expose]
def Term.lift {n : ℕ} : Term n → Term (n + 1)
  | .param a => .param a
  | .bvar i => .bvar i.succ
  | .iota φ => .iota φ

@[simp] theorem Term.lift_param {n : ℕ} (a : ℕ) : (Term.param (n := n) a).lift = .param a := rfl
@[simp] theorem Term.lift_bvar {n : ℕ} (i : Fin n) : (Term.bvar i).lift = .bvar i.succ := rfl
@[simp] theorem Term.lift_iota {n : ℕ} (φ : BaseFormula 1) :
    (Term.iota (n := n) φ).lift = .iota φ := rfl

/-- Apply a bound-variable substitution `ρ : Fin n → Term m` to a `Term n`. -/
@[expose]
def Term.bind {n m : ℕ} (ρ : Fin n → Term m) : Term n → Term m
  | .param a => .param a
  | .bvar i => ρ i
  | .iota φ => .iota φ

@[simp] theorem Term.bind_param {n m : ℕ} (ρ : Fin n → Term m) (a : ℕ) :
    (Term.param a).bind ρ = .param a := rfl
@[simp] theorem Term.bind_bvar {n m : ℕ} (ρ : Fin n → Term m) (i : Fin n) :
    (Term.bvar i).bind ρ = ρ i := rfl
@[simp] theorem Term.bind_iota {n m : ℕ} (ρ : Fin n → Term m) (φ : BaseFormula 1) :
    (Term.iota φ).bind ρ = .iota φ := rfl

/-- Lift a bound-variable environment `Fin n → Term m` under one `∀` binder. -/
@[expose]
def Term.liftEnv {n m : ℕ} (ρ : Fin n → Term m) : Fin (n + 1) → Term (m + 1) :=
  Fin.cases (.bvar 0) (fun i ↦ (ρ i).lift)

@[simp] theorem Term.liftEnv_zero {n m : ℕ} (ρ : Fin n → Term m) :
    Term.liftEnv ρ 0 = .bvar 0 := rfl
@[simp] theorem Term.liftEnv_succ {n m : ℕ} (ρ : Fin n → Term m) (i : Fin n) :
    Term.liftEnv ρ i.succ = (ρ i).lift := rfl

/-- Apply a bound-variable substitution `ρ : Fin n → Term m` to a `Formula n`. -/
@[expose]
def Formula.bind {n m : ℕ} (ρ : Fin n → Term m) : Formula n → Formula m
  | .pred k p ts => .pred k p (fun i ↦ (ts i).bind ρ)
  | .existsE t => .existsE (t.bind ρ)
  | .eq t₁ t₂ => .eq (t₁.bind ρ) (t₂.bind ρ)
  | .neg φ => .neg (φ.bind ρ)
  | .and φ ψ => .and (φ.bind ρ) (ψ.bind ρ)
  | .imp φ ψ => .imp (φ.bind ρ) (ψ.bind ρ)
  | .all φ => .all (φ.bind (Term.liftEnv ρ))

@[simp] theorem Formula.bind_pred {n m k p : ℕ} (ρ : Fin n → Term m) (ts : Fin k → Term n) :
    (Formula.pred k p ts).bind ρ = .pred k p (fun i ↦ (ts i).bind ρ) := rfl
@[simp] theorem Formula.bind_existsE {n m : ℕ} (ρ : Fin n → Term m) (t : Term n) :
    (Formula.existsE t).bind ρ = .existsE (t.bind ρ) := rfl
@[simp] theorem Formula.bind_eq {n m : ℕ} (ρ : Fin n → Term m) (t₁ t₂ : Term n) :
    (Formula.eq t₁ t₂).bind ρ = .eq (t₁.bind ρ) (t₂.bind ρ) := rfl
@[simp] theorem Formula.bind_neg {n m : ℕ} (ρ : Fin n → Term m) (φ : Formula n) :
    (Formula.neg φ).bind ρ = .neg (φ.bind ρ) := rfl
@[simp] theorem Formula.bind_and {n m : ℕ} (ρ : Fin n → Term m) (φ ψ : Formula n) :
    (Formula.and φ ψ).bind ρ = .and (φ.bind ρ) (ψ.bind ρ) := rfl
@[simp] theorem Formula.bind_imp {n m : ℕ} (ρ : Fin n → Term m) (φ ψ : Formula n) :
    (Formula.imp φ ψ).bind ρ = .imp (φ.bind ρ) (ψ.bind ρ) := rfl
@[simp] theorem Formula.bind_all {n m : ℕ} (ρ : Fin n → Term m) (φ : Formula (n + 1)) :
    (Formula.all φ).bind ρ = .all (φ.bind (Term.liftEnv ρ)) := rfl

/-- Open a 1-variable formula `φ : Formula 1` with an arbitrary closed term `t : Term 0`
(`φ[x/t]` in `main.tex:157`). -/
@[expose]
def Formula.open₀ (φ : Formula 1) (t : ClosedTerm) : Sentence :=
  φ.bind (fun _ ↦ t)

/-- Characterization of `Formula.open₀` in terms of `Formula.bind`. -/
theorem Formula.open₀_eq_bind (φ : Formula 1) (t : ClosedTerm) :
    φ.open₀ t = φ.bind (fun _ ↦ t) := rfl

@[simp] theorem Formula.open₀_pred {k p : ℕ} (ts : Fin k → Term 1) (t : ClosedTerm) :
    (Formula.pred k p ts).open₀ t = .pred k p (fun i ↦ (ts i).bind (fun _ ↦ t)) := rfl
@[simp] theorem Formula.open₀_existsE (s : Term 1) (t : ClosedTerm) :
    (Formula.existsE s).open₀ t = .existsE (s.bind (fun _ ↦ t)) := rfl
@[simp] theorem Formula.open₀_eq (s₁ s₂ : Term 1) (t : ClosedTerm) :
    (Formula.eq s₁ s₂).open₀ t = .eq (s₁.bind (fun _ ↦ t)) (s₂.bind (fun _ ↦ t)) := rfl
@[simp] theorem Formula.open₀_neg (φ : Formula 1) (t : ClosedTerm) :
    (Formula.neg φ).open₀ t = .neg (φ.open₀ t) := rfl
@[simp] theorem Formula.open₀_and (φ ψ : Formula 1) (t : ClosedTerm) :
    (Formula.and φ ψ).open₀ t = .and (φ.open₀ t) (ψ.open₀ t) := rfl
@[simp] theorem Formula.open₀_imp (φ ψ : Formula 1) (t : ClosedTerm) :
    (Formula.imp φ ψ).open₀ t = .imp (φ.open₀ t) (ψ.open₀ t) := rfl
@[simp] theorem Formula.open₀_all (φ : Formula 2) (t : ClosedTerm) :
    (Formula.all φ).open₀ t = .all (φ.bind (Term.liftEnv (fun _ ↦ t))) := rfl

/-- Open a 1-variable formula `φ : Formula 1` with a parameter `a`. -/
@[expose]
def Formula.openParam (φ : Formula 1) (a : ℕ) : Sentence :=
  φ.open₀ (.param a)

/-- Characterization of `Formula.openParam` in terms of `Formula.open₀`. -/
theorem Formula.openParam_eq_open₀ (φ : Formula 1) (a : ℕ) :
    φ.openParam a = φ.open₀ (.param a) := rfl

@[simp] theorem Formula.openParam_pred {k p : ℕ} (ts : Fin k → Term 1) (a : ℕ) :
    (Formula.pred k p ts).openParam a = .pred k p (fun i ↦ (ts i).bind (fun _ ↦ .param a)) := rfl
@[simp] theorem Formula.openParam_existsE (s : Term 1) (a : ℕ) :
    (Formula.existsE s).openParam a = .existsE (s.bind (fun _ ↦ .param a)) := rfl
@[simp] theorem Formula.openParam_eq (s₁ s₂ : Term 1) (a : ℕ) :
    (Formula.eq s₁ s₂).openParam a =
      .eq (s₁.bind (fun _ ↦ .param a)) (s₂.bind (fun _ ↦ .param a)) := rfl
@[simp] theorem Formula.openParam_neg (φ : Formula 1) (a : ℕ) :
    (Formula.neg φ).openParam a = .neg (φ.openParam a) := rfl
@[simp] theorem Formula.openParam_and (φ ψ : Formula 1) (a : ℕ) :
    (Formula.and φ ψ).openParam a = .and (φ.openParam a) (ψ.openParam a) := rfl
@[simp] theorem Formula.openParam_imp (φ ψ : Formula 1) (a : ℕ) :
    (Formula.imp φ ψ).openParam a = .imp (φ.openParam a) (ψ.openParam a) := rfl
@[simp] theorem Formula.openParam_all (φ : Formula 2) (a : ℕ) :
    (Formula.all φ).openParam a = .all (φ.bind (Term.liftEnv (fun _ ↦ .param a))) := rfl

/-- Rename/map parameters across a `BaseTerm n` by a function `f : ℕ → ℕ`. -/
@[expose]
def BaseTerm.mapParam {n : ℕ} (f : ℕ → ℕ) : BaseTerm n → BaseTerm n
  | .param a => .param (f a)
  | .bvar i => .bvar i

@[simp] theorem BaseTerm.mapParam_param {n : ℕ} (f : ℕ → ℕ) (a : ℕ) :
    (BaseTerm.param (n := n) a).mapParam f = .param (f a) := rfl
@[simp] theorem BaseTerm.mapParam_bvar {n : ℕ} (f : ℕ → ℕ) (i : Fin n) :
    (BaseTerm.bvar i).mapParam f = .bvar i := rfl

/-- Rename/map parameters across a `BaseFormula n` by a function `f : ℕ → ℕ`. -/
@[expose]
def BaseFormula.mapParam {n : ℕ} (f : ℕ → ℕ) : BaseFormula n → BaseFormula n
  | .pred k p ts => .pred k p (fun i ↦ (ts i).mapParam f)
  | .existsE t => .existsE (t.mapParam f)
  | .eq t₁ t₂ => .eq (t₁.mapParam f) (t₂.mapParam f)
  | .neg φ => .neg (φ.mapParam f)
  | .and φ ψ => .and (φ.mapParam f) (ψ.mapParam f)
  | .imp φ ψ => .imp (φ.mapParam f) (ψ.mapParam f)
  | .all φ => .all (φ.mapParam f)

@[simp] theorem BaseFormula.mapParam_pred {n k p : ℕ} (f : ℕ → ℕ) (ts : Fin k → BaseTerm n) :
    (BaseFormula.pred k p ts).mapParam f = .pred k p (fun i ↦ (ts i).mapParam f) := rfl
@[simp] theorem BaseFormula.mapParam_existsE {n : ℕ} (f : ℕ → ℕ) (t : BaseTerm n) :
    (BaseFormula.existsE t).mapParam f = .existsE (t.mapParam f) := rfl
@[simp] theorem BaseFormula.mapParam_eq {n : ℕ} (f : ℕ → ℕ) (t₁ t₂ : BaseTerm n) :
    (BaseFormula.eq t₁ t₂).mapParam f = .eq (t₁.mapParam f) (t₂.mapParam f) := rfl
@[simp] theorem BaseFormula.mapParam_neg {n : ℕ} (f : ℕ → ℕ) (φ : BaseFormula n) :
    (BaseFormula.neg φ).mapParam f = .neg (φ.mapParam f) := rfl
@[simp] theorem BaseFormula.mapParam_and {n : ℕ} (f : ℕ → ℕ) (φ ψ : BaseFormula n) :
    (BaseFormula.and φ ψ).mapParam f = .and (φ.mapParam f) (ψ.mapParam f) := rfl
@[simp] theorem BaseFormula.mapParam_imp {n : ℕ} (f : ℕ → ℕ) (φ ψ : BaseFormula n) :
    (BaseFormula.imp φ ψ).mapParam f = .imp (φ.mapParam f) (ψ.mapParam f) := rfl
@[simp] theorem BaseFormula.mapParam_all {n : ℕ} (f : ℕ → ℕ) (φ : BaseFormula (n + 1)) :
    (BaseFormula.all φ).mapParam f = .all (φ.mapParam f) := rfl

/-- Rename/map parameters across a `Term n` by a function `f : ℕ → ℕ`. -/
@[expose]
def Term.mapParam {n : ℕ} (f : ℕ → ℕ) : Term n → Term n
  | .param a => .param (f a)
  | .bvar i => .bvar i
  | .iota φ => .iota (φ.mapParam f)

@[simp] theorem Term.mapParam_param {n : ℕ} (f : ℕ → ℕ) (a : ℕ) :
    (Term.param (n := n) a).mapParam f = .param (f a) := rfl
@[simp] theorem Term.mapParam_bvar {n : ℕ} (f : ℕ → ℕ) (i : Fin n) :
    (Term.bvar i).mapParam f = .bvar i := rfl
@[simp] theorem Term.mapParam_iota {n : ℕ} (f : ℕ → ℕ) (φ : BaseFormula 1) :
    (Term.iota (n := n) φ).mapParam f = .iota (φ.mapParam f) := rfl

/-- Rename/map parameters across a `Formula n` by a function `f : ℕ → ℕ`. -/
@[expose]
def Formula.mapParam {n : ℕ} (f : ℕ → ℕ) : Formula n → Formula n
  | .pred k p ts => .pred k p (fun i ↦ (ts i).mapParam f)
  | .existsE t => .existsE (t.mapParam f)
  | .eq t₁ t₂ => .eq (t₁.mapParam f) (t₂.mapParam f)
  | .neg φ => .neg (φ.mapParam f)
  | .and φ ψ => .and (φ.mapParam f) (ψ.mapParam f)
  | .imp φ ψ => .imp (φ.mapParam f) (ψ.mapParam f)
  | .all φ => .all (φ.mapParam f)

@[simp] theorem Formula.mapParam_pred {n k p : ℕ} (f : ℕ → ℕ) (ts : Fin k → Term n) :
    (Formula.pred k p ts).mapParam f = .pred k p (fun i ↦ (ts i).mapParam f) := rfl
@[simp] theorem Formula.mapParam_existsE {n : ℕ} (f : ℕ → ℕ) (t : Term n) :
    (Formula.existsE t).mapParam f = .existsE (t.mapParam f) := rfl
@[simp] theorem Formula.mapParam_eq {n : ℕ} (f : ℕ → ℕ) (t₁ t₂ : Term n) :
    (Formula.eq t₁ t₂).mapParam f = .eq (t₁.mapParam f) (t₂.mapParam f) := rfl
@[simp] theorem Formula.mapParam_neg {n : ℕ} (f : ℕ → ℕ) (φ : Formula n) :
    (Formula.neg φ).mapParam f = .neg (φ.mapParam f) := rfl
@[simp] theorem Formula.mapParam_and {n : ℕ} (f : ℕ → ℕ) (φ ψ : Formula n) :
    (Formula.and φ ψ).mapParam f = .and (φ.mapParam f) (ψ.mapParam f) := rfl
@[simp] theorem Formula.mapParam_imp {n : ℕ} (f : ℕ → ℕ) (φ ψ : Formula n) :
    (Formula.imp φ ψ).mapParam f = .imp (φ.mapParam f) (ψ.mapParam f) := rfl
@[simp] theorem Formula.mapParam_all {n : ℕ} (f : ℕ → ℕ) (φ : Formula (n + 1)) :
    (Formula.all φ).mapParam f = .all (φ.mapParam f) := rfl

/-- Single-parameter replacement function `a[b/c]`. -/
@[expose]
def replaceParam (b c : ℕ) : ℕ → ℕ :=
  fun a ↦ if a = b then c else a

@[simp] theorem replaceParam_self (b c : ℕ) : replaceParam b c b = c := by simp [replaceParam]
@[simp] theorem replaceParam_of_ne {b c a : ℕ} (h : a ≠ b) : replaceParam b c a = a := by
  simp [replaceParam, h]

/-- Explicit conditional characterization of `replaceParam`. -/
theorem replaceParam_apply (b c a : ℕ) : replaceParam b c a = if a = b then c else a := rfl

/-- Substitute parameter `c` for parameter `b` in a term (`t[b/c]`). -/
@[expose]
def Term.substParam {n : ℕ} (b c : ℕ) (t : Term n) : Term n :=
  t.mapParam (replaceParam b c)

/-- Characterization of `Term.substParam` via `Term.mapParam`. -/
theorem Term.substParam_eq_mapParam {n : ℕ} (b c : ℕ) (t : Term n) :
    t.substParam b c = t.mapParam (replaceParam b c) := rfl

/-- Substitute parameter `c` for parameter `b` in a formula (`φ[b/c]`, `main.tex:616`). -/
@[expose]
def Formula.substParam {n : ℕ} (b c : ℕ) (φ : Formula n) : Formula n :=
  φ.mapParam (replaceParam b c)

/-- Characterization of `Formula.substParam` via `Formula.mapParam`. -/
theorem Formula.substParam_eq_mapParam {n : ℕ} (b c : ℕ) (φ : Formula n) :
    φ.substParam b c = φ.mapParam (replaceParam b c) := rfl

/-- Parameters occurring in a `BaseTerm n`. -/
def BaseTerm.params {n : ℕ} : BaseTerm n → Finset ℕ
  | .param a => {a}
  | .bvar _ => ∅

@[simp] theorem BaseTerm.params_param {n : ℕ} (a : ℕ) :
    (BaseTerm.param (n := n) a).params = {a} := by rfl
@[simp] theorem BaseTerm.params_bvar {n : ℕ} (i : Fin n) :
    (BaseTerm.bvar i).params = ∅ := by rfl

/-- Parameters occurring in a `BaseFormula n`. -/
def BaseFormula.params {n : ℕ} : BaseFormula n → Finset ℕ
  | .pred _ _ ts => Finset.univ.biUnion (fun i ↦ (ts i).params)
  | .existsE t => t.params
  | .eq t₁ t₂ => t₁.params ∪ t₂.params
  | .neg φ => φ.params
  | .and φ ψ => φ.params ∪ ψ.params
  | .imp φ ψ => φ.params ∪ ψ.params
  | .all φ => φ.params

@[simp] theorem BaseFormula.params_pred {n k p : ℕ} (ts : Fin k → BaseTerm n) :
    (BaseFormula.pred k p ts).params = Finset.univ.biUnion (fun i ↦ (ts i).params) := by rfl
@[simp] theorem BaseFormula.params_existsE {n : ℕ} (t : BaseTerm n) :
    (BaseFormula.existsE t).params = t.params := by rfl
@[simp] theorem BaseFormula.params_eq {n : ℕ} (t₁ t₂ : BaseTerm n) :
    (BaseFormula.eq t₁ t₂).params = t₁.params ∪ t₂.params := by rfl
@[simp] theorem BaseFormula.params_neg {n : ℕ} (φ : BaseFormula n) :
    (BaseFormula.neg φ).params = φ.params := by rfl
@[simp] theorem BaseFormula.params_and {n : ℕ} (φ ψ : BaseFormula n) :
    (BaseFormula.and φ ψ).params = φ.params ∪ ψ.params := by rfl
@[simp] theorem BaseFormula.params_imp {n : ℕ} (φ ψ : BaseFormula n) :
    (BaseFormula.imp φ ψ).params = φ.params ∪ ψ.params := by rfl
@[simp] theorem BaseFormula.params_all {n : ℕ} (φ : BaseFormula (n + 1)) :
    (BaseFormula.all φ).params = φ.params := by rfl

/-- Parameters occurring in a `Term n`. -/
def Term.params {n : ℕ} : Term n → Finset ℕ
  | .param a => {a}
  | .bvar _ => ∅
  | .iota φ => φ.params

@[simp] theorem Term.params_param {n : ℕ} (a : ℕ) :
    (Term.param (n := n) a).params = {a} := by rfl
@[simp] theorem Term.params_bvar {n : ℕ} (i : Fin n) :
    (Term.bvar i).params = ∅ := by rfl
@[simp] theorem Term.params_iota {n : ℕ} (φ : BaseFormula 1) :
    (Term.iota (n := n) φ).params = φ.params := by rfl

/-- Parameters occurring in a `Formula n`. -/
def Formula.params {n : ℕ} : Formula n → Finset ℕ
  | .pred _ _ ts => Finset.univ.biUnion (fun i ↦ (ts i).params)
  | .existsE t => t.params
  | .eq t₁ t₂ => t₁.params ∪ t₂.params
  | .neg φ => φ.params
  | .and φ ψ => φ.params ∪ ψ.params
  | .imp φ ψ => φ.params ∪ ψ.params
  | .all φ => φ.params

@[simp] theorem Formula.params_pred {n k p : ℕ} (ts : Fin k → Term n) :
    (Formula.pred k p ts).params = Finset.univ.biUnion (fun i ↦ (ts i).params) := by rfl
@[simp] theorem Formula.params_existsE {n : ℕ} (t : Term n) :
    (Formula.existsE t).params = t.params := by rfl
@[simp] theorem Formula.params_eq {n : ℕ} (t₁ t₂ : Term n) :
    (Formula.eq t₁ t₂).params = t₁.params ∪ t₂.params := by rfl
@[simp] theorem Formula.params_neg {n : ℕ} (φ : Formula n) :
    (Formula.neg φ).params = φ.params := by rfl
@[simp] theorem Formula.params_and {n : ℕ} (φ ψ : Formula n) :
    (Formula.and φ ψ).params = φ.params ∪ ψ.params := by rfl
@[simp] theorem Formula.params_imp {n : ℕ} (φ ψ : Formula n) :
    (Formula.imp φ ψ).params = φ.params ∪ ψ.params := by rfl
@[simp] theorem Formula.params_all {n : ℕ} (φ : Formula (n + 1)) :
    (Formula.all φ).params = φ.params := by rfl

/-- Complexity of a description-free formula (`main.tex:156`: number of logical and
atomic predicate symbols, strictly positive for every formula). -/
def BaseFormula.complexity {n : ℕ} : BaseFormula n → ℕ
  | .pred _ _ _ => 1
  | .existsE _ => 1
  | .eq _ _ => 1
  | .neg φ => φ.complexity + 1
  | .and φ ψ => φ.complexity + ψ.complexity + 1
  | .imp φ ψ => φ.complexity + ψ.complexity + 1
  | .all φ => φ.complexity + 1

@[simp] theorem BaseFormula.complexity_pred {n k p : ℕ} (ts : Fin k → BaseTerm n) :
    (BaseFormula.pred k p ts).complexity = 1 := by rfl
@[simp] theorem BaseFormula.complexity_existsE {n : ℕ} (t : BaseTerm n) :
    (BaseFormula.existsE t).complexity = 1 := by rfl
@[simp] theorem BaseFormula.complexity_eq {n : ℕ} (t₁ t₂ : BaseTerm n) :
    (BaseFormula.eq t₁ t₂).complexity = 1 := by rfl
@[simp] theorem BaseFormula.complexity_neg {n : ℕ} (φ : BaseFormula n) :
    (BaseFormula.neg φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem BaseFormula.complexity_and {n : ℕ} (φ ψ : BaseFormula n) :
    (BaseFormula.and φ ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
@[simp] theorem BaseFormula.complexity_imp {n : ℕ} (φ ψ : BaseFormula n) :
    (BaseFormula.imp φ ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
@[simp] theorem BaseFormula.complexity_all {n : ℕ} (φ : BaseFormula (n + 1)) :
    (BaseFormula.all φ).complexity = φ.complexity + 1 := by rfl

/-- Complexity of a term in `L_ι^=`: `0` for variables/parameters, and
`φ.complexity + 1` for a definite description `ιx φ`. -/
def Term.complexity {n : ℕ} : Term n → ℕ
  | .param _ => 0
  | .bvar _ => 0
  | .iota φ => φ.complexity + 1

@[simp] theorem Term.complexity_param {n : ℕ} (a : ℕ) :
    (Term.param (n := n) a).complexity = 0 := by rfl
@[simp] theorem Term.complexity_bvar {n : ℕ} (i : Fin n) :
    (Term.bvar i).complexity = 0 := by rfl
@[simp] theorem Term.complexity_iota {n : ℕ} (φ : BaseFormula 1) :
    (Term.iota (n := n) φ).complexity = φ.complexity + 1 := by rfl

/-- Complexity of a formula in `L_ι^=` (`main.tex:156`). -/
def Formula.complexity {n : ℕ} : Formula n → ℕ
  | .pred _ _ ts => 1 + ∑ i, (ts i).complexity
  | .existsE t => 1 + t.complexity
  | .eq t₁ t₂ => 1 + t₁.complexity + t₂.complexity
  | .neg φ => φ.complexity + 1
  | .and φ ψ => φ.complexity + ψ.complexity + 1
  | .imp φ ψ => φ.complexity + ψ.complexity + 1
  | .all φ => φ.complexity + 1

@[simp] theorem Formula.complexity_pred {n k p : ℕ} (ts : Fin k → Term n) :
    (Formula.pred k p ts).complexity = 1 + ∑ i, (ts i).complexity := by rfl
@[simp] theorem Formula.complexity_existsE {n : ℕ} (t : Term n) :
    (Formula.existsE t).complexity = 1 + t.complexity := by rfl
@[simp] theorem Formula.complexity_eq {n : ℕ} (t₁ t₂ : Term n) :
    (Formula.eq t₁ t₂).complexity = 1 + t₁.complexity + t₂.complexity := by rfl
@[simp] theorem Formula.complexity_neg {n : ℕ} (φ : Formula n) :
    (Formula.neg φ).complexity = φ.complexity + 1 := by rfl
@[simp] theorem Formula.complexity_and {n : ℕ} (φ ψ : Formula n) :
    (Formula.and φ ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
@[simp] theorem Formula.complexity_imp {n : ℕ} (φ ψ : Formula n) :
    (Formula.imp φ ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
@[simp] theorem Formula.complexity_all {n : ℕ} (φ : Formula (n + 1)) :
    (Formula.all φ).complexity = φ.complexity + 1 := by rfl

/-- Top-level closed terms occurring directly as arguments of atomic subformulas
(`pred`, `existsE`, `eq`) of a formula (`main.tex:626`). -/
@[expose]
def Formula.topTerms {n : ℕ} : Formula n → List (Term n)
  | .pred _ _ ts => List.ofFn ts
  | .existsE t => [t]
  | .eq t₁ t₂ => [t₁, t₂]
  | .neg φ => φ.topTerms
  | .and φ ψ => φ.topTerms ++ ψ.topTerms
  | .imp φ ψ => φ.topTerms ++ ψ.topTerms
  | .all φ => φ.topTerms.filterMap (fun
      | .param a => some (.param a)
      | .bvar i =>
          if h : i.val = 0 then none
          else some (.bvar ⟨i.val - 1, by omega⟩)
      | .iota ψ => some (.iota ψ))

@[simp] theorem Formula.topTerms_pred {n k p : ℕ} (ts : Fin k → Term n) :
    (Formula.pred k p ts).topTerms = List.ofFn ts := rfl
@[simp] theorem Formula.topTerms_existsE {n : ℕ} (t : Term n) :
    (Formula.existsE t).topTerms = [t] := rfl
@[simp] theorem Formula.topTerms_eq {n : ℕ} (t₁ t₂ : Term n) :
    (Formula.eq t₁ t₂).topTerms = [t₁, t₂] := rfl
@[simp] theorem Formula.topTerms_neg {n : ℕ} (φ : Formula n) :
    (Formula.neg φ).topTerms = φ.topTerms := rfl
@[simp] theorem Formula.topTerms_and {n : ℕ} (φ ψ : Formula n) :
    (Formula.and φ ψ).topTerms = φ.topTerms ++ ψ.topTerms := rfl
@[simp] theorem Formula.topTerms_imp {n : ℕ} (φ ψ : Formula n) :
    (Formula.imp φ ψ).topTerms = φ.topTerms ++ ψ.topTerms := rfl
@[simp] theorem Formula.topTerms_all {n : ℕ} (φ : Formula (n + 1)) :
    (Formula.all φ).topTerms = φ.topTerms.filterMap (fun
      | .param a => some (.param a)
      | .bvar i =>
          if h : i.val = 0 then none
          else some (.bvar ⟨i.val - 1, by omega⟩)
      | .iota ψ => some (.iota ψ)) := rfl

/-- A formula is atomic if it is a predicate application, an existence assertion `E t`,
or an identity `t₁ = t₂` (`main.tex:346`). -/
@[expose]
def Formula.IsAtomic {n : ℕ} : Formula n → Prop
  | .pred _ _ _ => True
  | .existsE _ => True
  | .eq _ _ => True
  | _ => False

@[simp] theorem Formula.isAtomic_pred {n k p : ℕ} (ts : Fin k → Term n) :
    (Formula.pred k p ts).IsAtomic := trivial
@[simp] theorem Formula.isAtomic_existsE {n : ℕ} (t : Term n) :
    (Formula.existsE t).IsAtomic := trivial
@[simp] theorem Formula.isAtomic_eq {n : ℕ} (t₁ t₂ : Term n) :
    (Formula.eq t₁ t₂).IsAtomic := trivial
@[simp] theorem Formula.not_isAtomic_neg {n : ℕ} (φ : Formula n) :
    ¬ (Formula.neg φ).IsAtomic := id
@[simp] theorem Formula.not_isAtomic_and {n : ℕ} (φ ψ : Formula n) :
    ¬ (Formula.and φ ψ).IsAtomic := id
@[simp] theorem Formula.not_isAtomic_imp {n : ℕ} (φ ψ : Formula n) :
    ¬ (Formula.imp φ ψ).IsAtomic := id
@[simp] theorem Formula.not_isAtomic_all {n : ℕ} (φ : Formula (n + 1)) :
    ¬ (Formula.all φ).IsAtomic := id

/-- A formula is a predicate atom or identity, excluding `E t` and excluding identities
of the form `b = ιx φ` (`main.tex:449`). -/
@[expose]
def Formula.IsRegularAtom : Sentence → Prop
  | .pred _ _ _ => True
  | .eq (.param _) (.iota _) => False
  | .eq _ _ => True
  | _ => False

@[simp] theorem Formula.isRegularAtom_pred {k p : ℕ} (ts : Fin k → ClosedTerm) :
    (Formula.pred k p ts).IsRegularAtom := trivial
@[simp] theorem Formula.not_isRegularAtom_existsE (t : ClosedTerm) :
    ¬ (Formula.existsE t).IsRegularAtom := id
@[simp] theorem Formula.not_isRegularAtom_eq_param_iota (c : ℕ) (φ : BaseFormula 1) :
    ¬ (Formula.eq (.param c) (.iota φ)).IsRegularAtom := id
@[simp] theorem Formula.isRegularAtom_eq_param_param (a b : ℕ) :
    (Formula.eq (.param a) (.param b)).IsRegularAtom := trivial
@[simp] theorem Formula.isRegularAtom_eq_iota (φ : BaseFormula 1) (t : ClosedTerm) :
    (Formula.eq (.iota φ) t).IsRegularAtom := trivial
@[simp] theorem Formula.not_isRegularAtom_neg (φ : Sentence) :
    ¬ (Formula.neg φ).IsRegularAtom := id
@[simp] theorem Formula.not_isRegularAtom_and (φ ψ : Sentence) :
    ¬ (Formula.and φ ψ).IsRegularAtom := id
@[simp] theorem Formula.not_isRegularAtom_imp (φ ψ : Sentence) :
    ¬ (Formula.imp φ ψ).IsRegularAtom := id
@[simp] theorem Formula.not_isRegularAtom_all (φ : Formula 1) :
    ¬ (Formula.all φ).IsRegularAtom := id

/-- The argument terms of a predicate or identity atom (used in Axiom 4 and Fig. 3). -/
@[expose]
def Formula.atomArgs : Sentence → List ClosedTerm
  | .pred _ _ ts => List.ofFn ts
  | .eq t₁ t₂ => [t₁, t₂]
  | _ => []

@[simp] theorem Formula.atomArgs_pred {k p : ℕ} (ts : Fin k → ClosedTerm) :
    (Formula.pred k p ts).atomArgs = List.ofFn ts := rfl
@[simp] theorem Formula.atomArgs_existsE (t : ClosedTerm) :
    (Formula.existsE t).atomArgs = [] := rfl
@[simp] theorem Formula.atomArgs_eq (t₁ t₂ : ClosedTerm) :
    (Formula.eq t₁ t₂).atomArgs = [t₁, t₂] := rfl
@[simp] theorem Formula.atomArgs_neg (φ : Sentence) :
    (Formula.neg φ).atomArgs = [] := rfl
@[simp] theorem Formula.atomArgs_and (φ ψ : Sentence) :
    (Formula.and φ ψ).atomArgs = [] := rfl
@[simp] theorem Formula.atomArgs_imp (φ ψ : Sentence) :
    (Formula.imp φ ψ).atomArgs = [] := rfl
@[simp] theorem Formula.atomArgs_all (φ : Formula 1) :
    (Formula.all φ).atomArgs = [] := rfl

/-- Predicate characterizing atoms (or identities, or `E t`) with a designated hole
variable `bvar 0` used in the identity rule `(| ⇒ =)` (`main.tex:491`). -/
@[expose]
def Formula.IsAtomicTemplate (A : Formula 1) : Prop :=
  A.IsAtomic

/-- A bisequent `Γ ⇒ Δ | Π ⇒ Σ` is an ordered pair of sequents built from four finite
multisets of sentences (`main.tex:343-344`). -/
@[ext]
structure Bisequent : Type where
  /-- Antecedent of the left sequent (`Γ`). -/
  gamma : Multiset Sentence
  /-- Succedent of the left sequent (`Δ`). -/
  delta : Multiset Sentence
  /-- Antecedent of the right sequent (`Π`). -/
  pi : Multiset Sentence
  /-- Succedent of the right sequent (`Σ`). -/
  sigma : Multiset Sentence

namespace Bisequent

/-- Union of parameter sets across a multiset of sentences. -/
def multisetParams (S : Multiset Sentence) : Finset ℕ :=
  (S.map Formula.params).fold (· ∪ ·) ∅

/-- Membership characterization for `multisetParams`. -/
theorem mem_multisetParams {a : ℕ} {S : Multiset Sentence} :
    a ∈ multisetParams S ↔ ∃ φ ∈ S, a ∈ φ.params := by
  induction S using Multiset.induction with
  | empty => simp [multisetParams]
  | cons ψ S ih =>
      simp only [multisetParams, Multiset.map_cons, Multiset.fold_cons_left, Finset.mem_union,
        Multiset.mem_cons] at ih ⊢
      constructor
      · rintro (h | h)
        · exact ⟨ψ, Or.inl rfl, h⟩
        · rcases ih.mp h with ⟨φ, hφ, ha⟩
          exact ⟨φ, Or.inr hφ, ha⟩
      · rintro ⟨φ, rfl | hφ, ha⟩
        · exact Or.inl ha
        · exact Or.inr (ih.mpr ⟨φ, hφ, ha⟩)

/-- Parameters occurring anywhere in a bisequent. -/
def params (B : Bisequent) : Finset ℕ :=
  multisetParams B.gamma ∪ multisetParams B.delta ∪
  multisetParams B.pi ∪ multisetParams B.sigma

/-- Apply a parameter map `f : ℕ → ℕ` uniformly to all four multisets of a bisequent. -/
@[expose]
def mapParam (f : ℕ → ℕ) (B : Bisequent) : Bisequent where
  gamma := B.gamma.map (Formula.mapParam f)
  delta := B.delta.map (Formula.mapParam f)
  pi := B.pi.map (Formula.mapParam f)
  sigma := B.sigma.map (Formula.mapParam f)

@[simp] theorem mapParam_mk (f : ℕ → ℕ) (Γ Δ Λ Θ : Multiset Sentence) :
    (Bisequent.mk Γ Δ Λ Θ).mapParam f =
      ⟨Γ.map (Formula.mapParam f), Δ.map (Formula.mapParam f),
       Λ.map (Formula.mapParam f), Θ.map (Formula.mapParam f)⟩ := rfl
@[simp] theorem mapParam_gamma (f : ℕ → ℕ) (B : Bisequent) :
    (B.mapParam f).gamma = B.gamma.map (Formula.mapParam f) := rfl
@[simp] theorem mapParam_delta (f : ℕ → ℕ) (B : Bisequent) :
    (B.mapParam f).delta = B.delta.map (Formula.mapParam f) := rfl
@[simp] theorem mapParam_pi (f : ℕ → ℕ) (B : Bisequent) :
    (B.mapParam f).pi = B.pi.map (Formula.mapParam f) := rfl
@[simp] theorem mapParam_sigma (f : ℕ → ℕ) (B : Bisequent) :
    (B.mapParam f).sigma = B.sigma.map (Formula.mapParam f) := rfl

/-- Uniform parameter substitution `B[b/c]` (`main.tex:619`). -/
@[expose]
def substParam (b c : ℕ) (B : Bisequent) : Bisequent :=
  B.mapParam (replaceParam b c)

/-- Characterization of `Bisequent.substParam` via `Bisequent.mapParam`. -/
theorem substParam_eq_mapParam (b c : ℕ) (B : Bisequent) :
    B.substParam b c = B.mapParam (replaceParam b c) := rfl

@[simp] theorem substParam_mk (b c : ℕ) (Γ Δ Λ Θ : Multiset Sentence) :
    (Bisequent.mk Γ Δ Λ Θ).substParam b c =
      ⟨Γ.map (Formula.mapParam (replaceParam b c)),
       Δ.map (Formula.mapParam (replaceParam b c)),
       Λ.map (Formula.mapParam (replaceParam b c)),
       Θ.map (Formula.mapParam (replaceParam b c))⟩ := rfl

/-- Componentwise multiset union of two bisequents (used in cut rules). -/
@[expose]
def union (B₁ B₂ : Bisequent) : Bisequent where
  gamma := B₁.gamma + B₂.gamma
  delta := B₁.delta + B₂.delta
  pi := B₁.pi + B₂.pi
  sigma := B₁.sigma + B₂.sigma

/-- Freshness of a parameter `a` with respect to a bisequent `B`. -/
@[expose]
def Fresh (a : ℕ) (B : Bisequent) : Prop :=
  (∀ φ ∈ B.gamma, a ∉ φ.params) ∧
  (∀ φ ∈ B.delta, a ∉ φ.params) ∧
  (∀ φ ∈ B.pi, a ∉ φ.params) ∧
  (∀ φ ∈ B.sigma, a ∉ φ.params)

end Bisequent

/-- Lift a `BaseFormula 1` (with bound variable `x`) under an outer binder `∀ y`,
producing a `Formula 2` in which `x` is `bvar 0` and `y` is `bvar 1` (not occurring in `φ`). -/
@[expose]
def liftUnderOuter (φ : BaseFormula 1) : Formula 2 :=
  (φ.bind (fun _ ↦ .bvar 0)).toFormula

/-- Explicit formula representation of `liftUnderOuter`. -/
theorem liftUnderOuter_eq (φ : BaseFormula 1) :
    liftUnderOuter φ = (φ.bind (fun _ ↦ .bvar 0)).toFormula := rfl

/-- Forward half of Lambert's principle `(L→)` (`main.tex:120-121`):
`∀ y (y = ιx φ → φ[x/y] ∧ ∀ x (φ → y = x))`. -/
@[expose]
def lambertImp (φ : BaseFormula 1) : Sentence :=
  .all (.imp
    (.eq (.bvar 0) (.iota φ))
    (.and
      (φ.toFormula)
      (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0))))))

/-- Explicit formula representation of `lambertImp`. -/
theorem lambertImp_eq (φ : BaseFormula 1) :
    lambertImp φ = .all (.imp (.eq (.bvar 0) (.iota φ))
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))) := rfl

/-- Converse half of Lambert's principle `(L←)` (`main.tex:122`):
`∀ y (φ[x/y] ∧ ∀ x (φ → y = x) → y = ιx φ)`. -/
@[expose]
def lambertConv (φ : BaseFormula 1) : Sentence :=
  .all (.imp
    (.and
      (φ.toFormula)
      (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))
    (.eq (.bvar 0) (.iota φ)))

/-- Explicit formula representation of `lambertConv`. -/
theorem lambertConv_eq (φ : BaseFormula 1) :
    lambertConv φ = .all (.imp
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))
      (.eq (.bvar 0) (.iota φ))) := rfl

/-- Every finite set of parameters admits a fresh parameter outside it. -/
theorem exists_fresh_param (s : Finset ℕ) : ∃ a : ℕ, a ∉ s := by
  by_cases h : s.Nonempty
  · refine ⟨s.max' h + 1, fun hmem ↦ ?_⟩
    have hle := Finset.le_max' s _ hmem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    exact ⟨0, by simp [h]⟩

/-- Freshness in terms of `Bisequent.params`. -/
theorem Bisequent.fresh_iff_not_mem_params {a : ℕ} {B : Bisequent} :
    B.Fresh a ↔ a ∉ B.params := by
  simp only [Bisequent.Fresh, Bisequent.params, Finset.mem_union, Bisequent.mem_multisetParams]
  push Not
  tauto

/-- Every bisequent and extra finite set of forbidden parameters admits a fresh parameter. -/
theorem Bisequent.exists_fresh (B : Bisequent) (avoid : Finset ℕ) :
    ∃ a : ℕ, B.Fresh a ∧ a ∉ avoid := by
  obtain ⟨a, ha⟩ := exists_fresh_param (B.params ∪ avoid)
  rw [Finset.mem_union, not_or] at ha
  exact ⟨a, Bisequent.fresh_iff_not_mem_params.mpr ha.1, ha.2⟩

end Papers.arxiv_2412_01712

end
