module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Bhayat, Martin Suda, "A Higher-Order
   Vampire (Short Paper)", arXiv:2407.05208, https://arxiv.org/abs/2407.05208. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.List.GetD

/-!
# Syntax of Rank-1 Polymorphic Clausal Higher-Order Logic

This module formalizes the syntax, typing, substitutions, β-reduction, first-order subterm
contexts, literals, and clauses of the rank-1 polymorphic higher-order logic described in
Sections 2–3 of Ahmed Bhayat and Martin Suda, *A Higher-Order Vampire (Short Paper)*
(`arXiv:2407.05208`, `main.tex:130-310`).

## Main definitions

* `GroundTy`, `PolyTy`, `PolyScheme`: monomorphic and rank-1 polymorphic higher-order types built
  on `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty`.
* `Term`: higher-order terms with typed free variables, De Bruijn bound variables, polymorphic
  constants, applications, and typed λ-abstractions.
* `HasType`: typing judgment for `Term` over a polymorphic constant signature.
* `FOCtx`: first-order subterm contexts (non-prefix subterms not below a λ-abstraction,
  `main.tex:224-225`).
* `Literal`, `Clause`: equality/disequality literals, flex-flex literals (`main.tex:206-207`),
  and higher-order clauses.

## Main results

* `HasType.unique`: uniqueness of inferred types.
* `HasType.substTy`, `HasType.subst`, `HasType.betaStep`: type preservation under type
  substitution, term substitution, and β-reduction.
* `FOCtx.hasType_replace`: type preservation for first-order subterm replacement `s⟨u⟩ ↦ s⟨v⟩`.
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.LambdaCalculus.LocallyNameless.Stlc

/-! ### Rank-1 Polymorphic Higher-Order Types -/

/-- Ground (monomorphic) higher-order types over base type constructors `Base`. -/
public abbrev GroundTy (Base : Type*) := Ty Base

/-- Rank-1 polymorphic higher-order monotypes over base types `Base` and type variables `TVar`. -/
public abbrev PolyTy (Base TVar : Type*) := Ty (Base ⊕ TVar)

/-- Embed a base type constructor into `PolyTy`. -/
@[expose] public def tyBase {Base TVar : Type*} (b : Base) : PolyTy Base TVar :=
  .base (.inl b)

/-- Embed a type variable into `PolyTy`. -/
@[expose] public def tyVar {Base TVar : Type*} (α : TVar) : PolyTy Base TVar :=
  .base (.inr α)

/-- Lift a ground type into a polymorphic type with no type variables. -/
@[expose] public def GroundTy.toPoly {Base TVar : Type*} :
    GroundTy Base → PolyTy Base TVar
  | .base b => tyBase b
  | .arrow τ₁ τ₂ => .arrow (GroundTy.toPoly τ₁) (GroundTy.toPoly τ₂)

/-- Apply a type substitution `θ` to a polymorphic type. -/
@[expose] public def tySubst {Base TVar₁ TVar₂ : Type*}
    (θ : TVar₁ → PolyTy Base TVar₂) : PolyTy Base TVar₁ → PolyTy Base TVar₂
  | .base (.inl b) => tyBase b
  | .base (.inr α) => θ α
  | .arrow τ₁ τ₂ => .arrow (tySubst θ τ₁) (tySubst θ τ₂)

/-- Ground a polymorphic type via a type-variable assignment `θ : TVar → GroundTy Base`. -/
@[expose] public def tyGround {Base TVar : Type*}
    (θ : TVar → GroundTy Base) : PolyTy Base TVar → GroundTy Base
  | .base (.inl b) => .base b
  | .base (.inr α) => θ α
  | .arrow τ₁ τ₂ => .arrow (tyGround θ τ₁) (tyGround θ τ₂)

/-- Right-associated curried function type `τ₁ → τ₂ → ⋯ → τₙ → ret`. -/
@[expose] public def arrowList {α : Type*} : List (Ty α) → Ty α → Ty α
  | [], ret => ret
  | τ :: τs, ret => .arrow τ (arrowList τs ret)

@[simp]
theorem GroundTy.toPoly_base {Base TVar : Type*} (b : Base) :
    (GroundTy.toPoly (TVar := TVar) (.base b)) = tyBase b := rfl

@[simp]
theorem GroundTy.toPoly_arrow {Base TVar : Type*} (τ₁ τ₂ : GroundTy Base) :
    (GroundTy.toPoly (TVar := TVar) (.arrow τ₁ τ₂)) =
      .arrow (GroundTy.toPoly τ₁) (GroundTy.toPoly τ₂) := rfl

@[simp]
theorem tySubst_tyBase {Base TVar₁ TVar₂ : Type*} (θ : TVar₁ → PolyTy Base TVar₂) (b : Base) :
    tySubst θ (tyBase b) = tyBase b := rfl

@[simp]
theorem tySubst_tyVar {Base TVar₁ TVar₂ : Type*} (θ : TVar₁ → PolyTy Base TVar₂) (α : TVar₁) :
    tySubst θ (tyVar α) = θ α := rfl

@[simp]
theorem tySubst_arrow {Base TVar₁ TVar₂ : Type*} (θ : TVar₁ → PolyTy Base TVar₂)
    (τ₁ τ₂ : PolyTy Base TVar₁) :
    tySubst θ (.arrow τ₁ τ₂) = .arrow (tySubst θ τ₁) (tySubst θ τ₂) := rfl

@[simp]
theorem tyGround_tyBase {Base TVar : Type*} (θ : TVar → GroundTy Base) (b : Base) :
    tyGround θ (tyBase b) = .base b := rfl

@[simp]
theorem tyGround_tyVar {Base TVar : Type*} (θ : TVar → GroundTy Base) (α : TVar) :
    tyGround θ (tyVar α) = θ α := rfl

@[simp]
theorem tyGround_arrow {Base TVar : Type*} (θ : TVar → GroundTy Base)
    (τ₁ τ₂ : PolyTy Base TVar) :
    tyGround θ (.arrow τ₁ τ₂) = .arrow (tyGround θ τ₁) (tyGround θ τ₂) := rfl

@[simp]
theorem arrowList_nil {α : Type*} (ret : Ty α) : arrowList [] ret = ret := rfl

@[simp]
theorem arrowList_cons {α : Type*} (τ : Ty α) (τs : List (Ty α)) (ret : Ty α) :
    arrowList (τ :: τs) ret = .arrow τ (arrowList τs ret) := rfl

/-- `arrowList` distributes over list concatenation. -/
theorem arrowList_append {α : Type*} (τs₁ τs₂ : List (Ty α)) (ret : Ty α) :
    arrowList (τs₁ ++ τs₂) ret = arrowList τs₁ (arrowList τs₂ ret) := by
  induction τs₁ with
  | nil => rfl
  | cons τ τs ih => simp [ih]

/-- Identity type substitution leaves every polymorphic type fixed. -/
@[simp]
theorem tySubst_id {Base TVar : Type*} (τ : PolyTy Base TVar) :
    tySubst (tyVar (Base := Base)) τ = τ := by
  induction τ with
  | base x => cases x <;> rfl
  | arrow τ₁ τ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Composition law for polymorphic type substitutions. -/
theorem tySubst_comp {Base TVar₁ TVar₂ TVar₃ : Type*}
    (θ₂ : TVar₂ → PolyTy Base TVar₃) (θ₁ : TVar₁ → PolyTy Base TVar₂)
    (τ : PolyTy Base TVar₁) :
    tySubst θ₂ (tySubst θ₁ τ) = tySubst (fun α ↦ tySubst θ₂ (θ₁ α)) τ := by
  induction τ with
  | base x => cases x <;> rfl
  | arrow τ₁ τ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Grounding a type-substituted polymorphic type equals grounding under the composed map. -/
theorem tyGround_tySubst {Base TVar₁ TVar₂ : Type*}
    (θ : TVar₂ → GroundTy Base) (φ : TVar₁ → PolyTy Base TVar₂)
    (τ : PolyTy Base TVar₁) :
    tyGround θ (tySubst φ τ) = tyGround (fun α ↦ tyGround θ (φ α)) τ := by
  induction τ with
  | base x => cases x <;> rfl
  | arrow τ₁ τ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Grounding a lifted ground type recovers the original ground type. -/
@[simp]
theorem tyGround_toPoly {Base TVar : Type*} (θ : TVar → GroundTy Base) (τ : GroundTy Base) :
    tyGround θ (τ.toPoly (TVar := TVar)) = τ := by
  induction τ with
  | base b => rfl
  | arrow τ₁ τ₂ ih₁ ih₂ => simp [GroundTy.toPoly, ih₁, ih₂]

/-- Substituting into a lifted ground type leaves it unchanged. -/
@[simp]
theorem tySubst_toPoly {Base TVar₁ TVar₂ : Type*} (θ : TVar₁ → PolyTy Base TVar₂)
    (τ : GroundTy Base) :
    tySubst θ (τ.toPoly (TVar := TVar₁)) = τ.toPoly (TVar := TVar₂) := by
  induction τ with
  | base b => rfl
  | arrow τ₁ τ₂ ih₁ ih₂ => simp [GroundTy.toPoly, ih₁, ih₂]

/-- `tySubst` commutes with `arrowList`. -/
theorem tySubst_arrowList {Base TVar₁ TVar₂ : Type*} (θ : TVar₁ → PolyTy Base TVar₂)
    (τs : List (PolyTy Base TVar₁)) (ret : PolyTy Base TVar₁) :
    tySubst θ (arrowList τs ret) = arrowList (τs.map (tySubst θ)) (tySubst θ ret) := by
  induction τs with
  | nil => rfl
  | cons τ τs ih => simp [ih]

/-- `tyGround` commutes with `arrowList`. -/
theorem tyGround_arrowList {Base TVar : Type*} (θ : TVar → GroundTy Base)
    (τs : List (PolyTy Base TVar)) (ret : PolyTy Base TVar) :
    tyGround θ (arrowList τs ret) = arrowList (τs.map (tyGround θ)) (tyGround θ ret) := by
  induction τs with
  | nil => rfl
  | cons τ τs ih => simp [ih]

/-- A rank-1 polymorphic type scheme `Π α₁ ... αₙ. body`. -/
@[ext]
public structure PolyScheme (Base : Type*) where
  /-- Number of universally quantified type variables. -/
  arity : ℕ
  /-- Body monotype over type variables `Fin arity`. -/
  body : PolyTy Base (Fin arity)

/-- Construct a monomorphic type scheme (`arity = 0`) from a ground type. -/
@[expose] public def PolyScheme.mono {Base : Type*} (τ : GroundTy Base) : PolyScheme Base where
  arity := 0
  body := τ.toPoly

/-- Instantiate a polymorphic type scheme with polymorphic type arguments of matching arity. -/
@[expose] public def PolyScheme.inst {Base TVar : Type*} (sc : PolyScheme Base)
    (args : List (PolyTy Base TVar)) (h : args.length = sc.arity) : PolyTy Base TVar :=
  tySubst (fun i ↦ args[i.val]'(h.symm ▸ i.isLt)) sc.body

/-- Instantiate a polymorphic type scheme with ground type arguments of matching arity. -/
@[expose] public def PolyScheme.instGround {Base : Type*} (sc : PolyScheme Base)
    (args : List (GroundTy Base)) (h : args.length = sc.arity) : GroundTy Base :=
  tyGround (fun i ↦ args[i.val]'(h.symm ▸ i.isLt)) sc.body

/-- Type substitution commutes with scheme instantiation. -/
theorem PolyScheme.tySubst_inst {Base TVar₁ TVar₂ : Type*} (sc : PolyScheme Base)
    (θ : TVar₁ → PolyTy Base TVar₂) (args : List (PolyTy Base TVar₁))
    (h : args.length = sc.arity) :
    tySubst θ (sc.inst args h) =
      sc.inst (args.map (tySubst θ)) (by simp [h]) := by
  unfold PolyScheme.inst
  rw [tySubst_comp]
  congr 1
  funext i
  simp

/-- Grounding commutes with scheme instantiation. -/
theorem PolyScheme.tyGround_inst {Base TVar : Type*} (sc : PolyScheme Base)
    (θ : TVar → GroundTy Base) (args : List (PolyTy Base TVar))
    (h : args.length = sc.arity) :
    tyGround θ (sc.inst args h) =
      sc.instGround (args.map (tyGround θ)) (by simp [h]) := by
  unfold PolyScheme.inst PolyScheme.instGround
  rw [tyGround_tySubst]
  congr 1
  funext i
  simp

@[simp]
theorem PolyScheme.mono_arity {Base : Type*} (τ : GroundTy Base) :
    (PolyScheme.mono τ).arity = 0 := rfl

@[simp]
theorem PolyScheme.mono_body {Base : Type*} (τ : GroundTy Base) :
    (PolyScheme.mono τ).body = τ.toPoly := rfl

/-- Instantiating a monomorphic scheme yields its underlying ground type lifted to `PolyTy`. -/
@[simp]
theorem PolyScheme.inst_mono {Base TVar : Type*} (τ : GroundTy Base)
    (h : ([] : List (PolyTy Base TVar)).length = (PolyScheme.mono τ).arity) :
    (PolyScheme.mono τ).inst [] h = τ.toPoly := by
  unfold PolyScheme.inst PolyScheme.mono
  exact tySubst_toPoly _ τ

/-- Ground-instantiating a monomorphic scheme yields its underlying ground type. -/
@[simp]
theorem PolyScheme.instGround_mono {Base : Type*} (τ : GroundTy Base)
    (h : ([] : List (GroundTy Base)).length = (PolyScheme.mono τ).arity) :
    (PolyScheme.mono τ).instGround [] h = τ := by
  unfold PolyScheme.instGround PolyScheme.mono
  exact tyGround_toPoly _ τ

/-! ### Higher-Order Terms -/

/-- Higher-order terms in rank-1 polymorphic clausal HOL (`main.tex:138-148`).

Free term variables carry their polymorphic type, bound variables use De Bruijn indices,
and constants carry explicit polymorphic type arguments matching their signature scheme. -/
public inductive Term (Base TVar Const Var : Type*) where
  /-- A free term variable with its polymorphic type. -/
  | fvar (x : Var) (τ : PolyTy Base TVar)
  /-- A λ-bound variable represented by its De Bruijn index. -/
  | bvar (i : ℕ)
  /-- A polymorphic constant symbol applied to type arguments. -/
  | const (c : Const) (tyArgs : List (PolyTy Base TVar))
  /-- Higher-order term application `s t`. -/
  | app (s t : Term Base TVar Const Var)
  /-- Typed λ-abstraction `λ x : τ. body`. -/
  | lam (τ : PolyTy Base TVar) (body : Term Base TVar Const Var)

namespace Term

variable {Base TVar TVar₁ TVar₂ Const Var : Type*}

/-- Left-associated curried application `h a₁ a₂ ⋯ aₙ`. -/
@[expose] public def appSpine (h : Term Base TVar Const Var) :
    List (Term Base TVar Const Var) → Term Base TVar Const Var
  | [] => h
  | a :: as => appSpine (.app h a) as

/-- Iterated λ-abstraction `λ (x₁ : τ₁) ⋯ (xₙ : τₙ). body`. -/
@[expose] public def lamList :
    List (PolyTy Base TVar) → Term Base TVar Const Var → Term Base TVar Const Var
  | [], body => body
  | τ :: τs, body => .lam τ (lamList τs body)

/-- Extract the head symbol of an application spine. -/
@[expose] public def headTerm : Term Base TVar Const Var → Term Base TVar Const Var
  | .app s _ => s.headTerm
  | t => t

/-- Extract the argument list of an application spine from left to right. -/
@[expose] public def spineArgs : Term Base TVar Const Var → List (Term Base TVar Const Var)
  | .app s t => s.spineArgs ++ [t]
  | _ => []

@[simp]
theorem appSpine_nil (h : Term Base TVar Const Var) : appSpine h [] = h := rfl

@[simp]
theorem appSpine_cons (h a : Term Base TVar Const Var) (as : List (Term Base TVar Const Var)) :
    appSpine h (a :: as) = appSpine (.app h a) as := rfl

/-- `appSpine` distributes over list concatenation. -/
theorem appSpine_append (h : Term Base TVar Const Var)
    (as bs : List (Term Base TVar Const Var)) :
    appSpine h (as ++ bs) = appSpine (appSpine h as) bs := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Applying a single argument at the end of an application spine. -/
theorem appSpine_snoc (h : Term Base TVar Const Var) (as : List (Term Base TVar Const Var))
    (a : Term Base TVar Const Var) :
    appSpine h (as ++ [a]) = .app (appSpine h as) a := by
  rw [appSpine_append]
  rfl

/-- Every term reconstructs from its head and spine arguments. -/
theorem appSpine_headTerm_spineArgs (t : Term Base TVar Const Var) :
    appSpine t.headTerm t.spineArgs = t := by
  induction t with
  | app s u ihs _ =>
    simp only [headTerm, spineArgs, appSpine_snoc, ihs]
  | fvar _ _ | bvar _ | const _ _ | lam _ _ => rfl

/-- Head of `appSpine h args` is the head of `h`. -/
theorem headTerm_appSpine (h : Term Base TVar Const Var)
    (args : List (Term Base TVar Const Var)) :
    (appSpine h args).headTerm = h.headTerm := by
  induction args generalizing h with
  | nil => rfl
  | cons a as ih => simp [ih, headTerm]

/-- Spine arguments of `appSpine h args` are `h.spineArgs ++ args`. -/
theorem spineArgs_appSpine (h : Term Base TVar Const Var)
    (args : List (Term Base TVar Const Var)) :
    (appSpine h args).spineArgs = h.spineArgs ++ args := by
  induction args generalizing h with
  | nil => simp
  | cons a as ih =>
    simp [ih, spineArgs, List.append_assoc]

@[simp]
theorem lamList_nil (body : Term Base TVar Const Var) : lamList [] body = body := rfl

@[simp]
theorem lamList_cons (τ : PolyTy Base TVar) (τs : List (PolyTy Base TVar))
    (body : Term Base TVar Const Var) :
    lamList (τ :: τs) body = .lam τ (lamList τs body) := rfl

/-- Predicate that `t` is a bare free variable (used in the `Sup` side condition,
`main.tex:228`). -/
public def IsVar (t : Term Base TVar Const Var) : Prop :=
  ∃ x τ, t = .fvar x τ

/-- Predicate that `t` has a free variable head `x s₁ ⋯ sₙ` (used for flex-flex literals and
imitation/projection, `main.tex:206-207`). -/
public def IsVarHeaded (t : Term Base TVar Const Var) : Prop :=
  ∃ x τ, t.headTerm = .fvar x τ

/-- Predicate that `t` has a constant head `f t₁ ⋯ tₘ`. -/
public def IsConstHeaded (t : Term Base TVar Const Var) : Prop :=
  ∃ c args, t.headTerm = .const c args

theorem isVar_iff {t : Term Base TVar Const Var} :
    t.IsVar ↔ ∃ x τ, t = .fvar x τ := Iff.rfl

theorem isVarHeaded_iff {t : Term Base TVar Const Var} :
    t.IsVarHeaded ↔ ∃ x τ, t.headTerm = .fvar x τ := Iff.rfl

theorem isConstHeaded_iff {t : Term Base TVar Const Var} :
    t.IsConstHeaded ↔ ∃ c args, t.headTerm = .const c args := Iff.rfl

theorem isVarHeaded_app_iff {s t : Term Base TVar Const Var} :
    (Term.app s t).IsVarHeaded ↔ s.IsVarHeaded := Iff.rfl

theorem not_isVarHeaded_bvar (i : ℕ) :
    ¬ (Term.bvar i : Term Base TVar Const Var).IsVarHeaded := by
  rintro ⟨_, _, h⟩; cases h

theorem not_isVarHeaded_const (c : Const) (args : List (PolyTy Base TVar)) :
    ¬ (Term.const c args : Term Base TVar Const Var).IsVarHeaded := by
  rintro ⟨_, _, h⟩; cases h

theorem not_isVarHeaded_lam (τ : PolyTy Base TVar) (body : Term Base TVar Const Var) :
    ¬ (Term.lam τ body).IsVarHeaded := by
  rintro ⟨_, _, h⟩; cases h

/-- An application spine headed by a free variable is variable-headed. -/
theorem isVarHeaded_appSpine_fvar (x : Var) (τ : PolyTy Base TVar)
    (args : List (Term Base TVar Const Var)) :
    (appSpine (.fvar x τ) args).IsVarHeaded :=
  ⟨x, τ, by rw [headTerm_appSpine]; rfl⟩

/-- An application spine headed by a constant is constant-headed. -/
theorem isConstHeaded_appSpine_const (c : Const) (tyArgs : List (PolyTy Base TVar))
    (args : List (Term Base TVar Const Var)) :
    (appSpine (.const c tyArgs) args).IsConstHeaded :=
  ⟨c, tyArgs, by rw [headTerm_appSpine]; rfl⟩

/-- `p` is a strict prefix subterm of `t` (e.g. `f` and `f a` inside `f a c`,
`main.tex:141-143`). -/
public def IsPrefixSubterm (p t : Term Base TVar Const Var) : Prop :=
  ∃ a as, t = appSpine (.app p a) as

/-- Set of free typed variables occurring in a term. -/
public def freeVars : Term Base TVar Const Var → Set (Var × PolyTy Base TVar)
  | .fvar x τ => {(x, τ)}
  | .bvar _ => ∅
  | .const _ _ => ∅
  | .app s t => s.freeVars ∪ t.freeVars
  | .lam _ body => body.freeVars

@[simp]
theorem freeVars_fvar (x : Var) (τ : PolyTy Base TVar) :
    (Term.fvar x τ : Term Base TVar Const Var).freeVars = {(x, τ)} := by
  simp [freeVars]

@[simp]
theorem freeVars_bvar (i : ℕ) :
    (Term.bvar i : Term Base TVar Const Var).freeVars = ∅ := by
  simp [freeVars]

@[simp]
theorem freeVars_const (c : Const) (tyArgs : List (PolyTy Base TVar)) :
    (Term.const c tyArgs : Term Base TVar Const Var).freeVars = ∅ := by
  simp [freeVars]

@[simp]
theorem freeVars_app (s t : Term Base TVar Const Var) :
    (Term.app s t).freeVars = s.freeVars ∪ t.freeVars := by
  simp [freeVars]

@[simp]
theorem freeVars_lam (τ : PolyTy Base TVar) (body : Term Base TVar Const Var) :
    (Term.lam τ body).freeVars = body.freeVars := by
  simp [freeVars]

/-- De Bruijn index shift: increment bound variables `i ≥ cutoff` by `delta`. -/
@[expose] public def shift (delta cutoff : ℕ) :
    Term Base TVar Const Var → Term Base TVar Const Var
  | .fvar x τ => .fvar x τ
  | .bvar i => .bvar (if cutoff ≤ i then i + delta else i)
  | .const c args => .const c args
  | .app s t => .app (s.shift delta cutoff) (t.shift delta cutoff)
  | .lam τ body => .lam τ (body.shift delta (cutoff + 1))

/-- Substitute De Bruijn index `k` with term `u`, decrementing bound variables `> k`. -/
@[expose] public def substBVar :
    Term Base TVar Const Var → ℕ → Term Base TVar Const Var → Term Base TVar Const Var
  | .fvar x τ, _, _ => .fvar x τ
  | .bvar i, k, u =>
    if i = k then u
    else if k < i then .bvar (i - 1)
    else .bvar i
  | .const c args, _, _ => .const c args
  | .app s t, k, u => .app (s.substBVar k u) (t.substBVar k u)
  | .lam τ body, k, u => .lam τ (body.substBVar (k + 1) (u.shift 1 0))

/-- Apply a type substitution `θ` throughout a term. -/
@[expose] public def substTy (θ : TVar₁ → PolyTy Base TVar₂) :
    Term Base TVar₁ Const Var → Term Base TVar₂ Const Var
  | .fvar x τ => .fvar x (tySubst θ τ)
  | .bvar i => .bvar i
  | .const c args => .const c (args.map (tySubst θ))
  | .app s t => .app (s.substTy θ) (t.substTy θ)
  | .lam τ body => .lam (tySubst θ τ) (body.substTy θ)

/-- A term substitution maps each typed free variable `(x, τ)` to a term. -/
public abbrev Subst (Base TVar Const Var : Type*) :=
  Var → PolyTy Base TVar → Term Base TVar Const Var

/-- The identity term substitution. -/
@[expose] public def idSubst : Subst Base TVar Const Var :=
  fun x τ ↦ .fvar x τ

/-- Apply a (locally closed) term substitution `σ` to all free variables of a term. -/
@[expose] public def subst (σ : Subst Base TVar Const Var) :
    Term Base TVar Const Var → Term Base TVar Const Var
  | .fvar x τ => σ x τ
  | .bvar i => .bvar i
  | .const c args => .const c args
  | .app s t => .app (s.subst σ) (t.subst σ)
  | .lam τ body => .lam τ (body.subst σ)

/-- Compose two term substitutions: `(compSubst τ σ) x α = (σ x α).subst τ`. -/
@[expose] public def compSubst (τ σ : Subst Base TVar Const Var) :
    Subst Base TVar Const Var :=
  fun x α ↦ (σ x α).subst τ

@[simp]
theorem shift_fvar (delta cutoff : ℕ) (x : Var) (τ : PolyTy Base TVar) :
    (Term.fvar x τ : Term Base TVar Const Var).shift delta cutoff = .fvar x τ := rfl

@[simp]
theorem shift_bvar (delta cutoff i : ℕ) :
    (Term.bvar i : Term Base TVar Const Var).shift delta cutoff =
      .bvar (if cutoff ≤ i then i + delta else i) := rfl

@[simp]
theorem shift_const (delta cutoff : ℕ) (c : Const) (args : List (PolyTy Base TVar)) :
    (Term.const c args : Term Base TVar Const Var).shift delta cutoff = .const c args := rfl

@[simp]
theorem shift_app (delta cutoff : ℕ) (s t : Term Base TVar Const Var) :
    (Term.app s t).shift delta cutoff = .app (s.shift delta cutoff) (t.shift delta cutoff) := rfl

@[simp]
theorem shift_lam (delta cutoff : ℕ) (τ : PolyTy Base TVar) (body : Term Base TVar Const Var) :
    (Term.lam τ body).shift delta cutoff = .lam τ (body.shift delta (cutoff + 1)) := rfl

@[simp]
theorem substBVar_fvar (x : Var) (τ : PolyTy Base TVar) (k : ℕ) (u : Term Base TVar Const Var) :
    (Term.fvar x τ).substBVar k u = .fvar x τ := rfl

@[simp]
theorem substBVar_bvar (i k : ℕ) (u : Term Base TVar Const Var) :
    (Term.bvar i).substBVar k u =
      if i = k then u else if k < i then .bvar (i - 1) else .bvar i := rfl

@[simp]
theorem substBVar_const (c : Const) (args : List (PolyTy Base TVar)) (k : ℕ)
    (u : Term Base TVar Const Var) :
    (Term.const c args).substBVar k u = .const c args := rfl

@[simp]
theorem substBVar_app (s t : Term Base TVar Const Var) (k : ℕ) (u : Term Base TVar Const Var) :
    (Term.app s t).substBVar k u = .app (s.substBVar k u) (t.substBVar k u) := rfl

@[simp]
theorem substBVar_lam (τ : PolyTy Base TVar) (body : Term Base TVar Const Var) (k : ℕ)
    (u : Term Base TVar Const Var) :
    (Term.lam τ body).substBVar k u = .lam τ (body.substBVar (k + 1) (u.shift 1 0)) := rfl

@[simp]
theorem substTy_fvar (θ : TVar₁ → PolyTy Base TVar₂) (x : Var) (τ : PolyTy Base TVar₁) :
    (Term.fvar x τ : Term Base TVar₁ Const Var).substTy θ = .fvar x (tySubst θ τ) := rfl

@[simp]
theorem substTy_bvar (θ : TVar₁ → PolyTy Base TVar₂) (i : ℕ) :
    (Term.bvar i : Term Base TVar₁ Const Var).substTy θ = .bvar i := rfl

@[simp]
theorem substTy_const (θ : TVar₁ → PolyTy Base TVar₂) (c : Const)
    (args : List (PolyTy Base TVar₁)) :
    (Term.const c args : Term Base TVar₁ Const Var).substTy θ =
      .const c (args.map (tySubst θ)) := rfl

@[simp]
theorem substTy_app (θ : TVar₁ → PolyTy Base TVar₂) (s t : Term Base TVar₁ Const Var) :
    (Term.app s t).substTy θ = .app (s.substTy θ) (t.substTy θ) := rfl

@[simp]
theorem substTy_lam (θ : TVar₁ → PolyTy Base TVar₂) (τ : PolyTy Base TVar₁)
    (body : Term Base TVar₁ Const Var) :
    (Term.lam τ body).substTy θ = .lam (tySubst θ τ) (body.substTy θ) := rfl

@[simp]
theorem compSubst_idSubst_right (σ : Subst Base TVar Const Var) :
    compSubst σ idSubst = σ := rfl

@[simp]
theorem subst_fvar (σ : Subst Base TVar Const Var) (x : Var) (τ : PolyTy Base TVar) :
    (Term.fvar x τ).subst σ = σ x τ := rfl

@[simp]
theorem subst_bvar (σ : Subst Base TVar Const Var) (i : ℕ) :
    (Term.bvar i : Term Base TVar Const Var).subst σ = .bvar i := rfl

@[simp]
theorem subst_const (σ : Subst Base TVar Const Var) (c : Const)
    (args : List (PolyTy Base TVar)) :
    (Term.const c args : Term Base TVar Const Var).subst σ = .const c args := rfl

@[simp]
theorem subst_app (σ : Subst Base TVar Const Var) (s t : Term Base TVar Const Var) :
    (Term.app s t).subst σ = .app (s.subst σ) (t.subst σ) := rfl

@[simp]
theorem subst_lam (σ : Subst Base TVar Const Var) (τ : PolyTy Base TVar)
    (body : Term Base TVar Const Var) :
    (Term.lam τ body).subst σ = .lam τ (body.subst σ) := rfl

@[simp]
theorem subst_id (t : Term Base TVar Const Var) : t.subst idSubst = t := by
  induction t with
  | fvar _ _ | bvar _ | const _ _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ _ ih => simp [ih]

/-- Substitution composition law `(t.subst σ).subst τ = t.subst (compSubst τ σ)`. -/
theorem subst_comp (τ σ : Subst Base TVar Const Var) (t : Term Base TVar Const Var) :
    (t.subst σ).subst τ = t.subst (compSubst τ σ) := by
  induction t with
  | fvar _ _ | bvar _ | const _ _ => rfl
  | app _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ _ ih => simp [ih]

/-- `subst` distributes over `appSpine`. -/
theorem subst_appSpine (σ : Subst Base TVar Const Var) (h : Term Base TVar Const Var)
    (args : List (Term Base TVar Const Var)) :
    (appSpine h args).subst σ = appSpine (h.subst σ) (args.map (Term.subst σ)) := by
  induction args generalizing h with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- `substTy` distributes over `appSpine`. -/
theorem substTy_appSpine (θ : TVar₁ → PolyTy Base TVar₂) (h : Term Base TVar₁ Const Var)
    (args : List (Term Base TVar₁ Const Var)) :
    (appSpine h args).substTy θ = appSpine (h.substTy θ) (args.map (Term.substTy θ)) := by
  induction args generalizing h with
  | nil => rfl
  | cons a as ih => simp [ih, substTy]

/-- Type substitution composition on terms. -/
theorem substTy_comp {TVar₃ : Type*} (θ₂ : TVar₂ → PolyTy Base TVar₃)
    (θ₁ : TVar₁ → PolyTy Base TVar₂) (t : Term Base TVar₁ Const Var) :
    (t.substTy θ₁).substTy θ₂ = t.substTy (fun α ↦ tySubst θ₂ (θ₁ α)) := by
  induction t with
  | fvar x τ => simp [substTy, tySubst_comp]
  | bvar i => rfl
  | const c args =>
    simp only [substTy, List.map_map]
    congr 1
    apply List.map_congr_left
    intro τ _
    exact tySubst_comp θ₂ θ₁ τ
  | app s u ih₁ ih₂ => simp [substTy, ih₁, ih₂]
  | lam τ body ih => simp [substTy, tySubst_comp, ih]

/-- Single-step full β-reduction on higher-order terms. -/
public inductive BetaStep :
    Term Base TVar Const Var → Term Base TVar Const Var → Prop
  /-- Top-level β-contraction `(λ τ. body) u ⟶ body[0 := u]`. -/
  | beta (τ : PolyTy Base TVar) (body u : Term Base TVar Const Var) :
      BetaStep (.app (.lam τ body) u) (body.substBVar 0 u)
  /-- Left congruence under application. -/
  | appL {s s' : Term Base TVar Const Var} (t : Term Base TVar Const Var) :
      BetaStep s s' → BetaStep (.app s t) (.app s' t)
  /-- Right congruence under application. -/
  | appR (s : Term Base TVar Const Var) {t t' : Term Base TVar Const Var} :
      BetaStep t t' → BetaStep (.app s t) (.app s t')
  /-- Congruence under λ-abstraction. -/
  | lam (τ : PolyTy Base TVar) {body body' : Term Base TVar Const Var} :
      BetaStep body body' → BetaStep (.lam τ body) (.lam τ body')

/-- Multi-step β-reduction (reflexive-transitive closure of `BetaStep`). -/
public abbrev BetaRed {Base TVar Const Var : Type*} :=
  Relation.ReflTransGen (BetaStep (Base := Base) (TVar := TVar) (Const := Const) (Var := Var))

/-- β-equivalence (equivalence closure of `BetaStep`). -/
public abbrev BetaEquiv {Base TVar Const Var : Type*} :=
  Relation.EqvGen (BetaStep (Base := Base) (TVar := TVar) (Const := Const) (Var := Var))

/-- Left congruence of multi-step β-reduction. -/
theorem betaRed_appL {s s' t : Term Base TVar Const Var} (h : BetaRed s s') :
    BetaRed (.app s t) (.app s' t) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.appL t step)

/-- Right congruence of multi-step β-reduction. -/
theorem betaRed_appR {s t t' : Term Base TVar Const Var} (h : BetaRed t t') :
    BetaRed (.app s t) (.app s t') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.appR s step)

/-- Congruence of multi-step β-reduction under λ-abstraction. -/
theorem betaRed_lam (τ : PolyTy Base TVar) {b b' : Term Base TVar Const Var} (h : BetaRed b b') :
    BetaRed (.lam τ b) (.lam τ b') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.lam τ step)

/-- Multi-step β-reduction implies β-equivalence. -/
theorem betaEquiv_of_betaRed {s t : Term Base TVar Const Var} (h : BetaRed s t) :
    BetaEquiv s t := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)

end Term

/-! ### Typing Judgment -/

/-- Typing judgment `Γ ⊢ t : τ` for rank-1 polymorphic higher-order terms over signature `sig`. -/
public inductive HasType {Base TVar Const Var : Type*} (sig : Const → PolyScheme Base) :
    List (PolyTy Base TVar) → Term Base TVar Const Var → PolyTy Base TVar → Prop
  /-- A free variable has its annotated polymorphic type. -/
  | fvar (Γ : List (PolyTy Base TVar)) (x : Var) (τ : PolyTy Base TVar) :
      HasType sig Γ (.fvar x τ) τ
  /-- A De Bruijn bound variable has the type at index `i` in `Γ`. -/
  | bvar {Γ : List (PolyTy Base TVar)} {i : ℕ} {τ : PolyTy Base TVar}
      (h : Γ[i]? = some τ) : HasType sig Γ (.bvar i) τ
  /-- A polymorphic constant instantiated with `tyArgs` of matching arity. -/
  | const {Γ : List (PolyTy Base TVar)} {c : Const} {tyArgs : List (PolyTy Base TVar)}
      (hlen : tyArgs.length = (sig c).arity) :
      HasType sig Γ (.const c tyArgs) ((sig c).inst tyArgs hlen)
  /-- Well-typed higher-order application. -/
  | app {Γ : List (PolyTy Base TVar)} {s t : Term Base TVar Const Var}
      {τ₁ τ₂ : PolyTy Base TVar}
      (hs : HasType sig Γ s (.arrow τ₁ τ₂)) (ht : HasType sig Γ t τ₁) :
      HasType sig Γ (.app s t) τ₂
  /-- Well-typed λ-abstraction. -/
  | lam {Γ : List (PolyTy Base TVar)} {τ₁ τ₂ : PolyTy Base TVar}
      {body : Term Base TVar Const Var}
      (hbody : HasType sig (τ₁ :: Γ) body τ₂) :
      HasType sig Γ (.lam τ₁ body) (.arrow τ₁ τ₂)

namespace HasType

variable {Base TVar TVar₁ TVar₂ Const Var : Type*} {sig : Const → PolyScheme Base}

/-- Types of well-typed higher-order terms are unique. -/
theorem unique {Γ : List (PolyTy Base TVar)} {t : Term Base TVar Const Var}
    {τ₁ τ₂ : PolyTy Base TVar}
    (h₁ : HasType sig Γ t τ₁) (h₂ : HasType sig Γ t τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | fvar => cases h₂; rfl
  | bvar h =>
    cases h₂ with
    | bvar h' => exact Option.some.inj (h.symm.trans h')
  | const hlen =>
    cases h₂ with
    | const hlen' => rfl
  | app hs _ ihs _ =>
    cases h₂ with
    | app hs' _ =>
      have heq := ihs hs'
      cases heq
      rfl
  | lam _ ih =>
    cases h₂ with
    | lam hbody' => rw [ih hbody']

/-- Type substitution preserves typing. -/
theorem substTy (θ : TVar₁ → PolyTy Base TVar₂) {Γ : List (PolyTy Base TVar₁)}
    {t : Term Base TVar₁ Const Var} {τ : PolyTy Base TVar₁}
    (h : HasType sig Γ t τ) :
    HasType sig (Γ.map (tySubst θ)) (t.substTy θ) (tySubst θ τ) := by
  induction h with
  | fvar Γ x τ => exact .fvar _ x _
  | bvar hb =>
    apply HasType.bvar
    simp [hb]
  | const hlen =>
    rw [PolyScheme.tySubst_inst]
    exact .const (by simp [hlen])
  | app _ _ ihs iht => exact .app ihs iht
  | lam _ ih => exact .lam ih

/-- Context weakening: inserting `Δ` at position `Γ₁.length` shifts bound variables by
`Δ.length`. -/
theorem weaken_insert {Γ₁ Δ Γ₂ : List (PolyTy Base TVar)}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (h : HasType sig (Γ₁ ++ Γ₂) t τ) :
    HasType sig (Γ₁ ++ Δ ++ Γ₂) (t.shift Δ.length Γ₁.length) τ := by
  generalize hctx : Γ₁ ++ Γ₂ = Γ at h
  induction h generalizing Γ₁ with
  | fvar _ x τ => exact .fvar _ x τ
  | bvar hb =>
    subst hctx
    rename_i i τ'
    dsimp only [Term.shift]
    apply HasType.bvar
    by_cases hle : Γ₁.length ≤ i
    · rw [ite_eq_left hle]
      have h1 : (Γ₁ ++ Γ₂)[i]? = Γ₂[i - Γ₁.length]? :=
        List.getElem?_append_right hle
      have hle' : (Γ₁ ++ Δ).length ≤ i + Δ.length := by simp; omega
      rw [List.getElem?_append_right hle']
      simp only [List.length_append]
      have hsub : i + Δ.length - (Γ₁.length + Δ.length) = i - Γ₁.length := by omega
      rw [hsub, ← h1, hb]
    · rw [ite_eq_right hle]
      have hlt : i < Γ₁.length := by omega
      rw [List.getElem?_append_left hlt] at hb
      rw [List.append_assoc, List.getElem?_append_left hlt, hb]
  | const hlen => exact .const hlen
  | app _ _ ihs iht => exact .app (ihs hctx) (iht hctx)
  | lam _ ih =>
    subst hctx
    exact .lam (ih (Γ₁ := _ :: Γ₁) rfl)

/-- A term well-typed in the empty bound-variable context has no dangling De Bruijn indices,
so shifting at cutoff `0` is a no-op. -/
theorem shift_eq_self_of_hasType_nil {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (h : HasType sig [] t τ) (d : ℕ) : t.shift d 0 = t := by
  suffices ∀ Γ t τ, HasType sig Γ t τ → t.shift d Γ.length = t from this [] t τ h
  intro Γ t τ ht
  induction ht with
  | fvar => rfl
  | bvar hb =>
    rename_i Γ' i τ'
    have hlt : i < Γ'.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
    simp [Term.shift, Nat.not_le.mpr hlt]
  | const => rfl
  | app _ _ ihs iht => simp [Term.shift, ihs, iht]
  | lam _ ih => simpa [Term.shift] using ih

/-- Any term well-typed in the empty bound-variable context is well-typed in every context `Γ`. -/
theorem weaken_nil {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (h : HasType sig [] t τ) (Γ : List (PolyTy Base TVar)) :
    HasType sig Γ t τ := by
  have hw := weaken_insert (Γ₁ := []) (Δ := Γ) (Γ₂ := []) h
  simp only [List.nil_append, List.append_nil, List.length_nil] at hw
  rwa [shift_eq_self_of_hasType_nil h Γ.length] at hw

/-- Well-typedness of a term substitution: every `(x, τ)` maps to a closed term of type `τ`. -/
public def WellTypedSubst (sig : Const → PolyScheme Base)
    (σ : Term.Subst Base TVar Const Var) : Prop :=
  ∀ x τ, HasType sig [] (σ x τ) τ

theorem WellTypedSubst.apply {σ : Term.Subst Base TVar Const Var}
    (hσ : WellTypedSubst sig σ) (x : Var) (τ : PolyTy Base TVar) :
    HasType sig [] (σ x τ) τ := hσ x τ

theorem wellTypedSubst_iff {σ : Term.Subst Base TVar Const Var} :
    WellTypedSubst sig σ ↔ ∀ x τ, HasType sig [] (σ x τ) τ := Iff.rfl

/-- The identity substitution is well-typed. -/
theorem wellTypedSubst_id : WellTypedSubst sig (Term.idSubst (TVar := TVar) (Var := Var)) :=
  fun x τ ↦ .fvar [] x τ

/-- Applying a well-typed term substitution preserves typing. -/
theorem subst {σ : Term.Subst Base TVar Const Var} (hσ : WellTypedSubst sig σ)
    {Γ : List (PolyTy Base TVar)} {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) : HasType sig Γ (t.subst σ) τ := by
  induction ht with
  | fvar Γ x τ => exact (hσ x τ).weaken_nil Γ
  | bvar hb => exact .bvar hb
  | const hlen => exact .const hlen
  | app _ _ ihs iht => exact .app ihs iht
  | lam _ ih => exact .lam ih

/-- Composition of well-typed term substitutions is well-typed. -/
theorem wellTypedSubst_comp {τ σ : Term.Subst Base TVar Const Var}
    (hτ : WellTypedSubst sig τ) (hσ : WellTypedSubst sig σ) :
    WellTypedSubst sig (Term.compSubst τ σ) :=
  fun x α ↦ (hσ x α).subst hτ

/-- Substituting a well-typed term for a bound variable preserves typing. -/
theorem substBVar {Γ₁ Γ₂ : List (PolyTy Base TVar)} {σ₀ τ : PolyTy Base TVar}
    {t u : Term Base TVar Const Var}
    (ht : HasType sig (Γ₁ ++ σ₀ :: Γ₂) t τ)
    (hu : HasType sig (Γ₁ ++ Γ₂) u σ₀) :
    HasType sig (Γ₁ ++ Γ₂) (t.substBVar Γ₁.length u) τ := by
  generalize hctx : Γ₁ ++ σ₀ :: Γ₂ = Γ at ht
  induction ht generalizing Γ₁ u with
  | fvar _ x τ => exact .fvar _ x τ
  | bvar hb =>
    subst hctx
    rename_i i τ'
    dsimp only [Term.substBVar]
    by_cases heq : i = Γ₁.length
    · subst heq
      rw [ite_eq_left rfl]
      rw [List.getElem?_append_right (le_refl _)] at hb
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
      exact hb ▸ hu
    · rw [ite_eq_right heq]
      by_cases hgt : Γ₁.length < i
      · rw [ite_eq_left hgt]
        apply HasType.bvar
        rw [List.getElem?_append_right (le_of_lt hgt)] at hb
        have hpos : 0 < i - Γ₁.length := by omega
        obtain ⟨j, hj⟩ : ∃ j, i - Γ₁.length = j + 1 := ⟨i - Γ₁.length - 1, by omega⟩
        rw [hj, List.getElem?_cons_succ] at hb
        rw [List.getElem?_append_right (by omega)]
        have hj' : i - 1 - Γ₁.length = j := by omega
        rw [hj', hb]
      · rw [ite_eq_right hgt]
        have hlt : i < Γ₁.length := by omega
        rw [List.getElem?_append_left hlt] at hb
        apply HasType.bvar
        rw [List.getElem?_append_left hlt, hb]
  | const hlen => exact .const hlen
  | app _ _ ihs iht => exact .app (ihs hu hctx) (iht hu hctx)
  | lam _ ih =>
    subst hctx
    rename_i τ₁ τ₂ body _
    apply HasType.lam
    have hu' : HasType sig (τ₁ :: (Γ₁ ++ Γ₂)) (u.shift 1 0) σ₀ := by
      have hw := weaken_insert (Γ₁ := []) (Δ := [τ₁]) (Γ₂ := Γ₁ ++ Γ₂) hu
      exact hw
    exact ih (Γ₁ := τ₁ :: Γ₁) hu' rfl

/-- Subject reduction: single-step β-reduction preserves typing. -/
theorem betaStep {Γ : List (PolyTy Base TVar)} {t t' : Term Base TVar Const Var}
    {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) (hstep : Term.BetaStep t t') :
    HasType sig Γ t' τ := by
  induction hstep generalizing Γ τ with
  | beta τ₁ body u =>
    cases ht with
    | app hs hu =>
      cases hs with
      | lam hbody =>
        exact substBVar (Γ₁ := []) hbody hu
  | appL _ _ ih =>
    cases ht with
    | app hs hu => exact .app (ih hs) hu
  | appR _ _ ih =>
    cases ht with
    | app hs hu => exact .app hs (ih hu)
  | lam _ _ ih =>
    cases ht with
    | lam hbody => exact .lam (ih hbody)

/-- Subject reduction for multi-step β-reduction. -/
theorem betaRed {Γ : List (PolyTy Base TVar)} {t t' : Term Base TVar Const Var}
    {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) (hred : Term.BetaRed t t') :
    HasType sig Γ t' τ := by
  induction hred with
  | refl => exact ht
  | tail _ step ih => exact ih.betaStep step

/-- Typing for curried application spines `appSpine h args`. -/
theorem appSpine {Γ : List (PolyTy Base TVar)} {h : Term Base TVar Const Var}
    {args : List (Term Base TVar Const Var)} {τs : List (PolyTy Base TVar)}
    {ret : PolyTy Base TVar}
    (hh : HasType sig Γ h (arrowList τs ret))
    (hargs : List.Forall₂ (HasType sig Γ) args τs) :
    HasType sig Γ (Term.appSpine h args) ret := by
  induction hargs generalizing h with
  | nil => exact hh
  | cons ha _ ih => exact ih (.app hh ha)

/-- Typing for iterated λ-abstractions `lamList τs body`. -/
theorem lamList {Γ : List (PolyTy Base TVar)} {τs : List (PolyTy Base TVar)}
    {body : Term Base TVar Const Var} {ret : PolyTy Base TVar}
    (hbody : HasType sig (τs.reverse ++ Γ) body ret) :
    HasType sig Γ (Term.lamList τs body) (arrowList τs ret) := by
  induction τs generalizing Γ with
  | nil => exact hbody
  | cons τ τs ih =>
    apply HasType.lam
    apply ih
    simpa [List.append_assoc] using hbody

/-- Extract the type of the head from a well-typed `appSpine`. -/
public theorem appSpine_head {Γ : List (PolyTy Base TVar)}
    {h : Term Base TVar Const Var} {args : List (Term Base TVar Const Var)}
    {τ_res : PolyTy Base TVar}
    (hs : HasType sig Γ (Term.appSpine h args) τ_res) :
    ∃ τ_h, HasType sig Γ h τ_h := by
  induction args generalizing h with
  | nil => exact ⟨τ_res, hs⟩
  | cons a as ih =>
    obtain ⟨τ_ha, hha⟩ := ih hs
    cases hha with
    | app hh _ => exact ⟨_, hh⟩

end HasType

/-! ### First-Order Subterm Contexts (`s⟨u⟩`, `main.tex:224-225`) -/

/-- A first-order subterm context `s⟨·⟩`: identifies a non-prefix subterm position that does not
occur beneath any λ-abstraction (`main.tex:141-143`, `main.tex:224-225`). -/
public inductive FOCtx (Base TVar Const Var : Type*) where
  /-- The root position `⟨·⟩`. -/
  | hole
  /-- Inside an argument of an application `fn (argCtx⟨·⟩) a₁ ⋯ aₖ` (never in the prefix `fn`
  and never underneath a `λ`). -/
  | appArg (fn : Term Base TVar Const Var) (argCtx : FOCtx Base TVar Const Var)
      (trailingArgs : List (Term Base TVar Const Var))

namespace FOCtx

variable {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}

/-- Plug a term `u` into a first-order context `ctx`, producing `s⟨u⟩`. -/
@[expose] public def plug :
    FOCtx Base TVar Const Var → Term Base TVar Const Var → Term Base TVar Const Var
  | .hole, u => u
  | .appArg fn argCtx trailing, u => Term.appSpine (.app fn (argCtx.plug u)) trailing

/-- Apply a term substitution `σ` to the surrounding terms of a first-order context. -/
@[expose] public def subst (σ : Term.Subst Base TVar Const Var) :
    FOCtx Base TVar Const Var → FOCtx Base TVar Const Var
  | .hole => .hole
  | .appArg fn argCtx trailing =>
    .appArg (fn.subst σ) (argCtx.subst σ) (trailing.map (Term.subst σ))

@[simp]
theorem plug_hole (u : Term Base TVar Const Var) :
    (FOCtx.hole : FOCtx Base TVar Const Var).plug u = u := rfl

@[simp]
theorem plug_appArg (fn : Term Base TVar Const Var) (argCtx : FOCtx Base TVar Const Var)
    (trailing : List (Term Base TVar Const Var)) (u : Term Base TVar Const Var) :
    (FOCtx.appArg fn argCtx trailing).plug u = Term.appSpine (.app fn (argCtx.plug u)) trailing :=
  rfl

/-- Term substitution commutes with plugging into a first-order context. -/
theorem plug_subst (ctx : FOCtx Base TVar Const Var) (u : Term Base TVar Const Var)
    (σ : Term.Subst Base TVar Const Var) :
    (ctx.plug u).subst σ = (ctx.subst σ).plug (u.subst σ) := by
  induction ctx with
  | hole => rfl
  | appArg fn argCtx trailing ih =>
    simp [plug, subst, Term.subst_appSpine, ih]

/-- Replacing an `appSpine` head preserves typing when the replacement has the same type. -/
private theorem hasType_appSpine_replace {Γ : List (PolyTy Base TVar)}
    {h h' : Term Base TVar Const Var} {args : List (Term Base TVar Const Var)}
    {τ_h τ_res : PolyTy Base TVar}
    (hs : HasType sig Γ (Term.appSpine h args) τ_res)
    (hh : HasType sig Γ h τ_h) (hh' : HasType sig Γ h' τ_h) :
    HasType sig Γ (Term.appSpine h' args) τ_res := by
  induction args generalizing h h' τ_h with
  | nil =>
    have heq := hh.unique hs
    exact heq ▸ hh'
  | cons a as ih =>
    obtain ⟨τ_app, happ⟩ := HasType.appSpine_head (h := .app h a) (args := as) hs
    cases happ with
    | app hh1 ha1 =>
      have heq := hh.unique hh1
      rw [heq] at hh'
      exact ih hs (.app hh1 ha1) (.app hh' ha1)

/-- If `s⟨u⟩` is well-typed, then the plugged first-order subterm `u` is well-typed. -/
theorem hasType_subterm {Γ : List (PolyTy Base TVar)}
    (ctx : FOCtx Base TVar Const Var) {u : Term Base TVar Const Var} {τ_s : PolyTy Base TVar}
    (hs : HasType sig Γ (ctx.plug u) τ_s) :
    ∃ τ_u, HasType sig Γ u τ_u := by
  induction ctx generalizing τ_s with
  | hole => exact ⟨τ_s, hs⟩
  | appArg fn argCtx trailing ih =>
    obtain ⟨_, hhead⟩ := HasType.appSpine_head hs
    cases hhead with
    | app _ harg => exact ih harg

/-- Replacing a well-typed first-order subterm `u` by a term `v` of the same type preserves the
type of `s⟨·⟩`. -/
theorem hasType_replace {Γ : List (PolyTy Base TVar)}
    (ctx : FOCtx Base TVar Const Var) {u v : Term Base TVar Const Var}
    {τ_s τ_u : PolyTy Base TVar}
    (hs : HasType sig Γ (ctx.plug u) τ_s)
    (hu : HasType sig Γ u τ_u) (hv : HasType sig Γ v τ_u) :
    HasType sig Γ (ctx.plug v) τ_s := by
  induction ctx generalizing τ_s with
  | hole =>
    have heq := hu.unique hs
    exact heq ▸ hv
  | appArg fn argCtx trailing ih =>
    obtain ⟨τ_h, hhead⟩ := HasType.appSpine_head hs
    cases hhead with
    | app hfn harg =>
      have harg' := ih harg
      exact hasType_appSpine_replace hs (.app hfn harg) (.app hfn harg')

end FOCtx

/-! ### Literals and Clauses (`main.tex:204-285`) -/

/-- A clausal equality or disequality literal: `s ≈ t` (`polarity = true`) or `s ≉ t`
(`polarity = false`). -/
@[ext]
public structure Literal (Base TVar Const Var : Type*) where
  /-- Left-hand side term. -/
  lhs : Term Base TVar Const Var
  /-- Right-hand side term. -/
  rhs : Term Base TVar Const Var
  /-- Polarity: `true` for positive equality `≈`, `false` for negative equality `≉`. -/
  polarity : Bool

namespace Literal

variable {Base TVar TVar₁ TVar₂ Const Var : Type*} {sig : Const → PolyScheme Base}

/-- Construct a positive equality literal `s ≈ t`. -/
@[expose] public def pos (s t : Term Base TVar Const Var) : Literal Base TVar Const Var :=
  ⟨s, t, true⟩

/-- Construct a negative equality literal `s ≉ t`. -/
@[expose] public def neg (s t : Term Base TVar Const Var) : Literal Base TVar Const Var :=
  ⟨s, t, false⟩

@[simp]
theorem pos_lhs (s t : Term Base TVar Const Var) : (Literal.pos s t).lhs = s := rfl

@[simp]
theorem pos_rhs (s t : Term Base TVar Const Var) : (Literal.pos s t).rhs = t := rfl

@[simp]
theorem pos_polarity (s t : Term Base TVar Const Var) : (Literal.pos s t).polarity = true := rfl

@[simp]
theorem neg_lhs (s t : Term Base TVar Const Var) : (Literal.neg s t).lhs = s := rfl

@[simp]
theorem neg_rhs (s t : Term Base TVar Const Var) : (Literal.neg s t).rhs = t := rfl

@[simp]
theorem neg_polarity (s t : Term Base TVar Const Var) : (Literal.neg s t).polarity = false := rfl

/-- A literal is well-typed when both sides are closed in bound variables and share a type. -/
public def WellTyped (sig : Const → PolyScheme Base) (L : Literal Base TVar Const Var) : Prop :=
  ∃ τ, HasType sig [] L.lhs τ ∧ HasType sig [] L.rhs τ

theorem wellTyped_iff {L : Literal Base TVar Const Var} :
    L.WellTyped sig ↔ ∃ τ, HasType sig [] L.lhs τ ∧ HasType sig [] L.rhs τ := Iff.rfl

/-- A literal `s ≉ t` is flex-flex if it is negative and both sides have variable heads
(`main.tex:206-207`). -/
public def IsFlexFlex (L : Literal Base TVar Const Var) : Prop :=
  L.polarity = false ∧ L.lhs.IsVarHeaded ∧ L.rhs.IsVarHeaded

theorem isFlexFlex_iff {L : Literal Base TVar Const Var} :
    L.IsFlexFlex ↔ L.polarity = false ∧ L.lhs.IsVarHeaded ∧ L.rhs.IsVarHeaded := Iff.rfl

/-- Free variables occurring in a literal. -/
public def freeVars (L : Literal Base TVar Const Var) : Set (Var × PolyTy Base TVar) :=
  L.lhs.freeVars ∪ L.rhs.freeVars

theorem mem_freeVars_iff {L : Literal Base TVar Const Var} {v : Var × PolyTy Base TVar} :
    v ∈ L.freeVars ↔ v ∈ L.lhs.freeVars ∨ v ∈ L.rhs.freeVars := Iff.rfl

/-- Apply a term substitution `σ` to a literal. -/
@[expose] public def subst (σ : Term.Subst Base TVar Const Var)
    (L : Literal Base TVar Const Var) : Literal Base TVar Const Var :=
  ⟨L.lhs.subst σ, L.rhs.subst σ, L.polarity⟩

/-- Apply a type substitution `θ` to a literal. -/
@[expose] public def substTy (θ : TVar₁ → PolyTy Base TVar₂)
    (L : Literal Base TVar₁ Const Var) : Literal Base TVar₂ Const Var :=
  ⟨L.lhs.substTy θ, L.rhs.substTy θ, L.polarity⟩

@[simp]
theorem subst_pos (σ : Term.Subst Base TVar Const Var) (s t : Term Base TVar Const Var) :
    (Literal.pos s t).subst σ = Literal.pos (s.subst σ) (t.subst σ) := rfl

@[simp]
theorem subst_neg (σ : Term.Subst Base TVar Const Var) (s t : Term Base TVar Const Var) :
    (Literal.neg s t).subst σ = Literal.neg (s.subst σ) (t.subst σ) := rfl

@[simp]
theorem subst_id (L : Literal Base TVar Const Var) : L.subst Term.idSubst = L := by
  ext <;> simp [subst]

theorem WellTyped.subst {σ : Term.Subst Base TVar Const Var}
    (hσ : HasType.WellTypedSubst sig σ) {L : Literal Base TVar Const Var}
    (hL : L.WellTyped sig) : (L.subst σ).WellTyped sig := by
  obtain ⟨τ, hl, hr⟩ := hL
  exact ⟨τ, hl.subst hσ, hr.subst hσ⟩

theorem WellTyped.substTy (θ : TVar₁ → PolyTy Base TVar₂) {L : Literal Base TVar₁ Const Var}
    (hL : L.WellTyped sig) : (L.substTy θ).WellTyped sig := by
  obtain ⟨τ, hl, hr⟩ := hL
  exact ⟨tySubst θ τ, hl.substTy θ, hr.substTy θ⟩

end Literal

/-- A higher-order clause, represented as a finite disjunction (list) of literals. -/
public abbrev Clause (Base TVar Const Var : Type*) :=
  List (Literal Base TVar Const Var)

namespace Clause

variable {Base TVar TVar₁ TVar₂ Const Var : Type*} {sig : Const → PolyScheme Base}

/-- The empty clause `⊥`. -/
public abbrev empty : Clause Base TVar Const Var := []

/-- A clause is well-typed when every literal in it is well-typed. -/
public def WellTyped (sig : Const → PolyScheme Base) (C : Clause Base TVar Const Var) : Prop :=
  ∀ L ∈ C, L.WellTyped sig

theorem wellTyped_iff {C : Clause Base TVar Const Var} :
    Clause.WellTyped sig C ↔ ∀ L ∈ C, L.WellTyped sig := Iff.rfl

/-- Predicate that a clause contains only flex-flex literals (`FlexFlexSimp`,
`main.tex:263-264`). -/
public def AllFlexFlex (C : Clause Base TVar Const Var) : Prop :=
  ∀ L ∈ C, L.IsFlexFlex

theorem allFlexFlex_iff {C : Clause Base TVar Const Var} :
    Clause.AllFlexFlex C ↔ ∀ L ∈ C, L.IsFlexFlex := Iff.rfl

/-- Free variables occurring in a clause. -/
public def freeVars (C : Clause Base TVar Const Var) : Set (Var × PolyTy Base TVar) :=
  ⋃ L ∈ C, L.freeVars

theorem mem_freeVars_iff {C : Clause Base TVar Const Var} {v : Var × PolyTy Base TVar} :
    v ∈ C.freeVars ↔ ∃ L ∈ C, v ∈ L.freeVars := by
  simp [freeVars]

/-- Apply a term substitution `σ` to every literal of a clause. -/
@[expose] public def subst (σ : Term.Subst Base TVar Const Var)
    (C : Clause Base TVar Const Var) : Clause Base TVar Const Var :=
  C.map (Literal.subst σ)

/-- Apply a type substitution `θ` to every literal of a clause. -/
@[expose] public def substTy (θ : TVar₁ → PolyTy Base TVar₂)
    (C : Clause Base TVar₁ Const Var) : Clause Base TVar₂ Const Var :=
  C.map (Literal.substTy θ)

@[simp]
theorem subst_nil (σ : Term.Subst Base TVar Const Var) :
    Clause.subst σ ([] : Clause Base TVar Const Var) = [] := rfl

@[simp]
theorem subst_cons (σ : Term.Subst Base TVar Const Var)
    (L : Literal Base TVar Const Var) (C : Clause Base TVar Const Var) :
    Clause.subst σ (L :: C) = L.subst σ :: Clause.subst σ C := rfl

@[simp]
theorem substTy_nil (θ : TVar₁ → PolyTy Base TVar₂) :
    Clause.substTy θ ([] : Clause Base TVar₁ Const Var) = [] := rfl

@[simp]
theorem substTy_cons (θ : TVar₁ → PolyTy Base TVar₂)
    (L : Literal Base TVar₁ Const Var) (C : Clause Base TVar₁ Const Var) :
    Clause.substTy θ (L :: C) = L.substTy θ :: Clause.substTy θ C := rfl

theorem mem_subst_iff {σ : Term.Subst Base TVar Const Var}
    {C : Clause Base TVar Const Var} {L : Literal Base TVar Const Var} :
    L ∈ Clause.subst σ C ↔ ∃ L' ∈ C, L'.subst σ = L :=
  List.mem_map

theorem mem_substTy_iff {θ : TVar₁ → PolyTy Base TVar₂}
    {C : Clause Base TVar₁ Const Var} {L : Literal Base TVar₂ Const Var} :
    L ∈ Clause.substTy θ C ↔ ∃ L' ∈ C, L'.substTy θ = L :=
  List.mem_map

theorem subst_append (σ : Term.Subst Base TVar Const Var)
    (C₁ C₂ : Clause Base TVar Const Var) :
    Clause.subst σ (C₁ ++ C₂) = Clause.subst σ C₁ ++ Clause.subst σ C₂ :=
  List.map_append

@[simp]
theorem subst_id (C : Clause Base TVar Const Var) : Clause.subst Term.idSubst C = C := by
  induction C with
  | nil => rfl
  | cons L C ih => simp [Literal.subst_id, ih]

theorem WellTyped.subst {σ : Term.Subst Base TVar Const Var}
    (hσ : HasType.WellTypedSubst sig σ) {C : Clause Base TVar Const Var}
    (hC : Clause.WellTyped sig C) : Clause.WellTyped sig (Clause.subst σ C) := by
  intro L hL
  rw [Clause.subst, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  exact (hC L' hL').subst hσ

theorem WellTyped.substTy (θ : TVar₁ → PolyTy Base TVar₂) {C : Clause Base TVar₁ Const Var}
    (hC : Clause.WellTyped sig C) : Clause.WellTyped sig (Clause.substTy θ C) := by
  intro L hL
  rw [Clause.substTy, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  exact (hC L' hL').substTy θ

end Clause

end Papers.arxiv_2407_05208
