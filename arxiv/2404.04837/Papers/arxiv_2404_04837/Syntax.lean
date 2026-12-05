module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Kris Brown, James Fairbanks,
   Evan Patterson, "GATlab: Modeling and Programming with Generalized Algebraic Theories",
   arXiv:2404.04837, https://arxiv.org/abs/2404.04837, DOI:
   https://doi.org/10.46298/entics.14666. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Nodup

/-!
# Syntax, Typing, and Sort Inference for Type-Equality-Free GATs

This module formalizes Section 2.1 of Lynch, Brown, Fairbanks, and Patterson,
*GATlab: Modeling and Programming with Generalized Algebraic Theories* (`arXiv:2404.04837`,
`main.tex:352-484`).

Following GATlab and Taylor (1999), generalized algebraic theories (GATs) here consist of three
kinds of judgments—type constructors, term constructors, and term equalities—excluding explicit
type-equality judgments (`main.tex:446-460`). We formalize:

* contexts, type expressions, term expressions, substitutions, and GAT signatures;
* context well-formedness (`Context.WellFormed`), including the paper's valid and invalid
  examples for the theory of categories (`main.tex:414-423`);
* the mutual deductive system for dependent typing (`HasType`), argument-wise type equality
  (`TypeEq`), and equational derivability (`DerivesEq`);
* computable sort-inference (`inferSort`), proving its soundness and completeness for
  well-sorted terms, uniqueness of sorts, and invariance of sorts under equational derivability
  (`main.tex:455-460`).
-/

public section

namespace Papers.arxiv_2404_04837

/-- A term expression in a generalized algebraic theory: either a named variable or an
application of a term constructor to a list of argument terms (`main.tex:433-435`). -/
inductive TermExpr : Type
  | var (name : String) : TermExpr
  | app (head : String) (args : List TermExpr) : TermExpr
  deriving Repr, Inhabited

/-- Structural induction principle for nested inductive `TermExpr`. -/
theorem TermExpr.ind {P : TermExpr → Prop}
    (hvar : ∀ x, P (.var x))
    (happ : ∀ f args, (∀ a ∈ args, P a) → P (.app f args)) :
    ∀ t, P t := by
  intro t
  have hstrong : ∀ n t, sizeOf t ≤ n → P t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      cases t <;> simp at ht
    | succ n ih =>
      intro t ht
      cases t with
      | var x => exact hvar x
      | app f args =>
        refine happ f args (fun a ha ↦ ih a ?_)
        have hlt : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        simp only [TermExpr.app.sizeOf_spec] at ht
        omega
  exact hstrong (sizeOf t) t (Nat.le_refl _)

/-- Computable boolean equality on `TermExpr`. -/
def TermExpr.beq : TermExpr → TermExpr → Bool
  | .var x, .var y => x == y
  | .app f xs, .app g ys => (f == g) && beqList xs ys
  | _, _ => false
where
  /-- Listwise boolean equality on argument lists of `TermExpr`. -/
  beqList : List TermExpr → List TermExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => TermExpr.beq x y && beqList xs ys
    | _, _ => false

/-- Correctness of computable boolean equality on `TermExpr`. -/
theorem TermExpr.beq_eq_true_iff (t₁ t₂ : TermExpr) :
    TermExpr.beq t₁ t₂ = true ↔ t₁ = t₂ := by
  refine TermExpr.ind (P := fun t₁ ↦ ∀ t₂, TermExpr.beq t₁ t₂ = true ↔ t₁ = t₂) ?_ ?_ t₁ t₂
  · intro x t₂
    cases t₂ with
    | var y => simp [TermExpr.beq]
    | app _ _ => simp [TermExpr.beq]
  · intro f xs ih t₂
    cases t₂ with
    | var _ => simp [TermExpr.beq]
    | app g ys =>
      simp only [TermExpr.beq, Bool.and_eq_true, beq_iff_eq, TermExpr.app.injEq]
      suffices hlist : TermExpr.beq.beqList xs ys = true ↔ xs = ys by rw [hlist]
      induction xs generalizing ys with
      | nil =>
        cases ys <;> simp [TermExpr.beq.beqList]
      | cons x xs ihxs =>
        cases ys with
        | nil => simp [TermExpr.beq.beqList]
        | cons y ys =>
          simp only [TermExpr.beq.beqList, Bool.and_eq_true, List.cons.injEq]
          rw [ih x List.mem_cons_self y,
            ihxs (fun a ha ↦ ih a (List.mem_cons_of_mem x ha)) ys]

instance instDecidableEqTermExpr : DecidableEq TermExpr := fun t₁ t₂ ↦
  if h : TermExpr.beq t₁ t₂ = true then
    isTrue ((TermExpr.beq_eq_true_iff t₁ t₂).mp h)
  else
    isFalse (fun heq ↦ h ((TermExpr.beq_eq_true_iff t₁ t₂).mpr heq))

/-- A type expression in a generalized algebraic theory: an application of a type constructor to
a list of argument terms (`main.tex:430-432`). -/
@[ext]
structure TypeExpr : Type where
  /-- Head type constructor name (the sort of the type expression). -/
  head : String
  /-- Term arguments on which the type depends. -/
  args : List TermExpr
  deriving DecidableEq, Repr, Inhabited

/-- A single variable binding `name : ty` inside a GAT context (`main.tex:414-416`). -/
@[ext]
structure CtxEntry : Type where
  /-- Variable name introduced by this binding. -/
  name : String
  /-- Dependent type of the variable, which may mention earlier variables in the context. -/
  ty : TypeExpr
  deriving DecidableEq, Repr, Inhabited

/-- A GAT context is a finite ordered list of typed variable declarations (`main.tex:414-423`). -/
abbrev Context : Type := List CtxEntry

/-- A type constructor judgment `name(ctx) : TYPE` (`main.tex:430-432`, Table 1). -/
@[ext]
structure TypeDecl : Type where
  /-- Name of the type constructor. -/
  name : String
  /-- Context of parameter variables on which the type depends. -/
  ctx : Context
  deriving DecidableEq, Repr, Inhabited

/-- A term constructor judgment `name(ctx) : retTy` (`main.tex:433-435`, Table 1). -/
@[ext]
structure TermDecl : Type where
  /-- Name of the term constructor. -/
  name : String
  /-- Context of parameter variables of the term constructor. -/
  ctx : Context
  /-- Return type expression, which may depend on variables in `ctx`. -/
  retTy : TypeExpr
  deriving DecidableEq, Repr, Inhabited

/-- A term equality judgment `lhs = rhs : ty ⊣ ctx` (`main.tex:436-438`, Table 1). -/
@[ext]
structure EqDecl : Type where
  /-- Optional label/name of the axiom (`main.tex:362`). -/
  name : String
  /-- Context of universally quantified variables in the equation. -/
  ctx : Context
  /-- Left-hand side term expression. -/
  lhs : TermExpr
  /-- Right-hand side term expression. -/
  rhs : TermExpr
  /-- Common type of both sides in `ctx`. -/
  ty : TypeExpr
  deriving DecidableEq, Repr, Inhabited

/-- A generalized algebraic theory (without explicit type equalities, `main.tex:425-453`):
a collection of type constructors, term constructors, and term equalities. -/
@[ext]
structure GAT : Type where
  /-- Type constructor judgments. -/
  typeDecls : List TypeDecl
  /-- Term constructor judgments. -/
  termDecls : List TermDecl
  /-- Term equality axioms. -/
  eqDecls : List EqDecl
  deriving DecidableEq, Repr, Inhabited

/-! ### Free Variables and Syntactic Substitution -/

/-- List of variable names occurring in a term expression. -/
def TermExpr.vars : TermExpr → List String
  | .var x => [x]
  | .app _ args => args.flatMap TermExpr.vars

/-- List of variable names occurring in a type expression. -/
def TypeExpr.vars (A : TypeExpr) : List String :=
  A.args.flatMap TermExpr.vars

/-- Simultaneous substitution of term expressions for variables in a `TermExpr`. -/
def TermExpr.subst (σ : String → TermExpr) : TermExpr → TermExpr
  | .var x => σ x
  | .app f args => .app f (args.map (TermExpr.subst σ))

/-- Simultaneous substitution of term expressions for variables in a `TypeExpr`. -/
def TypeExpr.subst (σ : String → TermExpr) (A : TypeExpr) : TypeExpr :=
  ⟨A.head, A.args.map (TermExpr.subst σ)⟩

/-- Extract the head type constructor (sort) of a type expression (`main.tex:455-458`). -/
abbrev TypeExpr.sort (A : TypeExpr) : String := A.head

@[simp]
theorem TermExpr.vars_var (x : String) : (TermExpr.var x).vars = [x] := by
  simp [TermExpr.vars]

@[simp]
theorem TermExpr.vars_app (f : String) (args : List TermExpr) :
    (TermExpr.app f args).vars = args.flatMap TermExpr.vars := by
  simp [TermExpr.vars]

@[simp]
theorem TypeExpr.vars_mk (head : String) (args : List TermExpr) :
    (TypeExpr.mk head args).vars = args.flatMap TermExpr.vars := by
  simp [TypeExpr.vars]

@[simp]
theorem TermExpr.subst_var (σ : String → TermExpr) (x : String) :
    (TermExpr.var x).subst σ = σ x := by
  simp [TermExpr.subst]

@[simp]
theorem TermExpr.subst_app (σ : String → TermExpr) (f : String) (args : List TermExpr) :
    (TermExpr.app f args).subst σ = .app f (args.map (TermExpr.subst σ)) := by
  simp [TermExpr.subst]

@[simp]
theorem TypeExpr.subst_head (σ : String → TermExpr) (A : TypeExpr) :
    (A.subst σ).head = A.head := by
  simp [TypeExpr.subst]

@[simp]
theorem TypeExpr.subst_args (σ : String → TermExpr) (A : TypeExpr) :
    (A.subst σ).args = A.args.map (TermExpr.subst σ) := by
  simp [TypeExpr.subst]

@[simp]
theorem TypeExpr.subst_mk (σ : String → TermExpr) (head : String) (args : List TermExpr) :
    (TypeExpr.mk head args).subst σ = ⟨head, args.map (TermExpr.subst σ)⟩ := by
  simp [TypeExpr.subst]

/-- Substituting the identity variable map leaves any term unchanged. -/
@[simp]
theorem TermExpr.subst_id (t : TermExpr) : t.subst TermExpr.var = t := by
  refine TermExpr.ind (P := fun t ↦ t.subst TermExpr.var = t) ?_ ?_ t
  · intro x; simp
  · intro f args ih
    simp only [TermExpr.subst_app, TermExpr.app.injEq, true_and]
    calc
      args.map (TermExpr.subst TermExpr.var) = args.map id :=
        List.map_congr_left ih
      _ = args := List.map_id args

/-- Substituting the identity variable map leaves any type expression unchanged. -/
@[simp]
theorem TypeExpr.subst_id (A : TypeExpr) : A.subst TermExpr.var = A := by
  cases A with
  | mk head args =>
    simp only [TypeExpr.subst, TypeExpr.mk.injEq, true_and]
    calc
      args.map (TermExpr.subst TermExpr.var) = args.map id :=
        List.map_congr_left (fun a _ ↦ TermExpr.subst_id a)
      _ = args := List.map_id args

/-- Substitution composition (Kleisli composition on `TermExpr`). -/
theorem TermExpr.subst_comp (τ σ : String → TermExpr) (t : TermExpr) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  refine TermExpr.ind
    (P := fun t ↦ (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ)) ?_ ?_ t
  · intro x; simp
  · intro f args ih
    simp only [TermExpr.subst_app, List.map_map, TermExpr.app.injEq, true_and]
    apply List.map_congr_left
    intro a ha
    exact ih a ha

/-- Substitution composition on `TypeExpr`. -/
theorem TypeExpr.subst_comp (τ σ : String → TermExpr) (A : TypeExpr) :
    (A.subst σ).subst τ = A.subst (fun x ↦ (σ x).subst τ) := by
  cases A with
  | mk head args =>
    simp only [TypeExpr.subst, List.map_map, TypeExpr.mk.injEq, true_and]
    apply List.map_congr_left
    intro a _
    exact TermExpr.subst_comp τ σ a

/-- Two substitutions agreeing on all variables of `t` produce the same substituted term. -/
theorem TermExpr.subst_congr {σ τ : String → TermExpr} {t : TermExpr}
    (h : ∀ x ∈ t.vars, σ x = τ x) : t.subst σ = t.subst τ := by
  refine TermExpr.ind
    (P := fun t ↦ (∀ x ∈ t.vars, σ x = τ x) → t.subst σ = t.subst τ) ?_ ?_ t h
  · intro x hx
    simp only [TermExpr.subst_var]
    exact hx x (by simp)
  · intro f args ih hvars
    simp only [TermExpr.subst_app, TermExpr.app.injEq, true_and]
    apply List.map_congr_left
    intro a ha
    exact ih a ha (fun x hx ↦ hvars x (by
      simp only [TermExpr.vars_app, List.mem_flatMap]
      exact ⟨a, ha, hx⟩))

/-- Two substitutions agreeing on all variables of `A` produce the same substituted type. -/
theorem TypeExpr.subst_congr {σ τ : String → TermExpr} {A : TypeExpr}
    (h : ∀ x ∈ A.vars, σ x = τ x) : A.subst σ = A.subst τ := by
  cases A with
  | mk head args =>
    simp only [TypeExpr.subst, TypeExpr.mk.injEq, true_and]
    apply List.map_congr_left
    intro a ha
    exact TermExpr.subst_congr (fun x hx ↦ h x (by
      simp only [TypeExpr.vars_mk, List.mem_flatMap]
      exact ⟨a, ha, hx⟩))

/-- Build a variable substitution mapping the `i`-th variable of `ctx` to `args[i]` (and leaving
variables outside `ctx` unchanged). -/
def substOfArgs (ctx : Context) (args : List TermExpr) (x : String) : TermExpr :=
  match ctx, args with
  | e :: es, a :: as => if x = e.name then a else substOfArgs es as x
  | _, _ => .var x

@[simp]
theorem substOfArgs_nil_left (args : List TermExpr) (x : String) :
    substOfArgs [] args x = .var x := by
  simp [substOfArgs]

@[simp]
theorem substOfArgs_nil_right (ctx : Context) (x : String) :
    substOfArgs ctx [] x = .var x := by
  cases ctx <;> simp [substOfArgs]

@[simp]
theorem substOfArgs_cons (e : CtxEntry) (es : Context) (a : TermExpr) (as : List TermExpr)
    (x : String) :
    substOfArgs (e :: es) (a :: as) x = if x = e.name then a else substOfArgs es as x := by
  simp [substOfArgs]

/-- On a context with distinct variable names, `substOfArgs ctx args` maps `ctx[i].name` to
`args[i]`. -/
theorem substOfArgs_getElem {ctx : Context} {args : List TermExpr}
    (hnodup : (ctx.map CtxEntry.name).Nodup) (hlen : args.length = ctx.length)
    (i : Nat) (hi : i < ctx.length) :
    substOfArgs ctx args ctx[i].name = args[i]'(hlen.symm ▸ hi) := by
  induction ctx generalizing args i with
  | nil => simp at hi
  | cons e es ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases i with
      | zero => simp [substOfArgs]
      | succ j =>
        have hj : j < es.length := Nat.lt_of_succ_lt_succ hi
        simp only [List.getElem_cons_succ, substOfArgs]
        have hne : es[j].name ≠ e.name := by
          intro heq
          apply hnodup.1
          rw [← heq]
          exact List.mem_map.mpr ⟨es[j], List.getElem_mem hj, rfl⟩
        simp only [hne, ↓reduceIte]
        exact ih hnodup.2 hlen j hj

/-- Variables not in `ctx` are fixed by `substOfArgs ctx args`. -/
theorem substOfArgs_of_not_mem {ctx : Context} {args : List TermExpr} {x : String}
    (hx : x ∉ ctx.map CtxEntry.name) :
    substOfArgs ctx args x = .var x := by
  induction ctx generalizing args with
  | nil => simp
  | cons e es ih =>
    cases args with
    | nil => simp
    | cons a as =>
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      simp only [substOfArgs, hx.1, ↓reduceIte]
      exact ih hx.2

/-- Substituting after `substOfArgs` distributes into the argument list when all variables of
`t` lie in `ctx` and `args.length = ctx.length`. -/
theorem subst_substOfArgs_comp {ctx : Context} {args : List TermExpr}
    {τ : String → TermExpr} {t : TermExpr}
    (hlen : args.length = ctx.length)
    (ht : ∀ x ∈ t.vars, x ∈ ctx.map CtxEntry.name) :
    (t.subst (substOfArgs ctx args)).subst τ =
      t.subst (substOfArgs ctx (args.map (TermExpr.subst τ))) := by
  rw [TermExpr.subst_comp]
  apply TermExpr.subst_congr
  intro x hx
  have hmem : x ∈ ctx.map CtxEntry.name := ht x hx
  clear ht hx
  induction ctx generalizing args with
  | nil => simp at hmem
  | cons e es ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, substOfArgs]
      by_cases hxe : x = e.name
      · simp [hxe]
      · simp only [hxe, ↓reduceIte]
        simp only [List.map_cons, List.mem_cons] at hmem
        exact ih hlen (hmem.resolve_left hxe)

/-- Substituting after `substOfArgs` on a `TypeExpr` distributes into the argument list when all
variables of `A` lie in `ctx` and `args.length = ctx.length`. -/
theorem TypeExpr.subst_substOfArgs_comp {ctx : Context} {args : List TermExpr}
    {τ : String → TermExpr} {A : TypeExpr}
    (hlen : args.length = ctx.length)
    (hA : ∀ x ∈ A.vars, x ∈ ctx.map CtxEntry.name) :
    (A.subst (substOfArgs ctx args)).subst τ =
      A.subst (substOfArgs ctx (args.map (TermExpr.subst τ))) := by
  cases A with
  | mk head tyArgs =>
    simp only [TypeExpr.subst, List.map_map, TypeExpr.mk.injEq, true_and]
    apply List.map_congr_left
    intro a ha
    exact _root_.Papers.arxiv_2404_04837.subst_substOfArgs_comp hlen (fun x hx ↦
      hA x (by simp only [TypeExpr.vars_mk, List.mem_flatMap]; exact ⟨a, ha, hx⟩))

/-! ### Lookup Helpers, Context Well-Formedness, and Sort Inference -/

/-- Look up a type constructor declaration by name in a GAT. -/
@[expose] def GAT.findTypeDecl (T : GAT) (name : String) : Option TypeDecl :=
  T.typeDecls.find? (fun d ↦ d.name == name)

/-- Look up a term constructor declaration by name in a GAT. -/
@[expose] def GAT.findTermDecl (T : GAT) (name : String) : Option TermDecl :=
  T.termDecls.find? (fun d ↦ d.name == name)

/-- Look up the type of a variable in a context. -/
@[expose] def Context.lookup (Γ : Context) (x : String) : Option TypeExpr :=
  (Γ.find? (fun e ↦ e.name == x)).map CtxEntry.ty

/-- List of variable names bound in a context. -/
@[expose] def Context.names (Γ : Context) : List String :=
  Γ.map CtxEntry.name

@[simp]
theorem GAT.findTypeDecl_mk (tys : List TypeDecl) (tms : List TermDecl) (eqs : List EqDecl)
    (name : String) :
    (GAT.mk tys tms eqs).findTypeDecl name = tys.find? (fun d ↦ d.name == name) := rfl

@[simp]
theorem GAT.findTermDecl_mk (tys : List TypeDecl) (tms : List TermDecl) (eqs : List EqDecl)
    (name : String) :
    (GAT.mk tys tms eqs).findTermDecl name = tms.find? (fun d ↦ d.name == name) := rfl

@[simp]
theorem Context.lookup_nil (x : String) : Context.lookup [] x = none := rfl

@[simp]
theorem Context.lookup_cons (e : CtxEntry) (Γ : Context) (x : String) :
    Context.lookup (e :: Γ) x = if e.name == x then some e.ty else Context.lookup Γ x := by
  simp only [Context.lookup, List.find?_cons]
  cases e.name == x <;> rfl

@[simp]
theorem Context.names_nil : Context.names [] = [] := rfl

@[simp]
theorem Context.names_cons (e : CtxEntry) (Γ : Context) :
    Context.names (e :: Γ) = e.name :: Context.names Γ := rfl

/-- A term expression has valid constructor arities in `T` if every constructor application
`app f args` refers to a declared term constructor of `T` with `args.length = td.ctx.length`,
and recursively for all arguments. -/
def TermExpr.ArityOk (T : GAT) : TermExpr → Prop
  | .var _ => True
  | .app f args =>
    (∃ td, T.findTermDecl f = some td ∧ args.length = td.ctx.length) ∧
    ∀ a ∈ args, TermExpr.ArityOk T a

/-- A type expression has valid constructor arities in `T` if its head is a declared type
constructor of `T` with matching arity and all its term arguments satisfy `TermExpr.ArityOk`. -/
def TypeExpr.ArityOk (T : GAT) (A : TypeExpr) : Prop :=
  (∃ td, T.findTypeDecl A.head = some td ∧ A.args.length = td.ctx.length) ∧
  ∀ a ∈ A.args, TermExpr.ArityOk T a

@[simp]
theorem TermExpr.arityOk_var (T : GAT) (x : String) : TermExpr.ArityOk T (.var x) := by
  simp [TermExpr.ArityOk]

/-- Characterization of `TermExpr.ArityOk` on constructor applications. -/
theorem TermExpr.arityOk_app_iff (T : GAT) (f : String) (args : List TermExpr) :
    TermExpr.ArityOk T (.app f args) ↔
      (∃ td, T.findTermDecl f = some td ∧ args.length = td.ctx.length) ∧
      ∀ a ∈ args, TermExpr.ArityOk T a := by
  simp [TermExpr.ArityOk]

/-- Characterization of `TypeExpr.ArityOk`. -/
theorem TypeExpr.arityOk_iff (T : GAT) (A : TypeExpr) :
    TypeExpr.ArityOk T A ↔
      (∃ td, T.findTypeDecl A.head = some td ∧ A.args.length = td.ctx.length) ∧
      ∀ a ∈ A.args, TermExpr.ArityOk T a :=
  Iff.rfl

/-- Substitution preserves `TermExpr.ArityOk`. -/
theorem TermExpr.ArityOk.subst {T : GAT} {t : TermExpr} {σ : String → TermExpr}
    (ht : t.ArityOk T) (hσ : ∀ x ∈ t.vars, (σ x).ArityOk T) :
    (t.subst σ).ArityOk T := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk T → (∀ x ∈ t.vars, (σ x).ArityOk T) → (t.subst σ).ArityOk T)
    ?_ ?_ t ht hσ
  · intro x _ hx
    simpa using hx x (by simp)
  · intro f args ih hok hvars
    rw [TermExpr.arityOk_app_iff] at hok
    rw [TermExpr.subst_app, TermExpr.arityOk_app_iff]
    refine ⟨?_, ?_⟩
    · rcases hok.1 with ⟨td, hfind, hlen⟩
      exact ⟨td, hfind, by simp [hlen]⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact ih a ha (hok.2 a ha) (fun x hx ↦ hvars x (by
        simp only [TermExpr.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩))

/-- Substitution preserves `TypeExpr.ArityOk`. -/
theorem TypeExpr.ArityOk.subst {T : GAT} {A : TypeExpr} {σ : String → TermExpr}
    (hA : A.ArityOk T) (hσ : ∀ x ∈ A.vars, (σ x).ArityOk T) :
    (A.subst σ).ArityOk T := by
  cases A with
  | mk head args =>
    rw [TypeExpr.arityOk_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · rcases hA.1 with ⟨td, hfind, hlen⟩
      exact ⟨td, hfind, by simp [hlen]⟩
    · intro b hb
      simp only [TypeExpr.subst_args, List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      exact (hA.2 a ha).subst (fun x hx ↦ hσ x (by
        simp only [TypeExpr.vars_mk, List.mem_flatMap]; exact ⟨a, ha, hx⟩))

/-- A type expression is scope-well-formed in `T` under the list of already-introduced variables
`seen` if its head is a declared type constructor of `T` with matching arity, all its term
arguments have valid constructor arities in `T`, and all free variables occurring in its
arguments belong to `seen` (`main.tex:414-423`). -/
def TypeExpr.WellScoped (T : GAT) (seen : List String) (A : TypeExpr) : Prop :=
  (∃ td ∈ T.typeDecls, td.name = A.head ∧ td.ctx.length = A.args.length) ∧
    (∀ a ∈ A.args, a.ArityOk T) ∧
    ∀ x ∈ A.vars, x ∈ seen

/-- Characterization of `TypeExpr.WellScoped`. -/
theorem TypeExpr.wellScoped_iff (T : GAT) (seen : List String) (A : TypeExpr) :
    A.WellScoped T seen ↔
      (∃ td ∈ T.typeDecls, td.name = A.head ∧ td.ctx.length = A.args.length) ∧
        (∀ a ∈ A.args, a.ArityOk T) ∧
        ∀ x ∈ A.vars, x ∈ seen :=
  Iff.rfl

/-- A context is well-formed in `T` if variable names are distinct and each entry's type uses
only variables introduced strictly earlier in the context (`main.tex:414-423`). -/
def Context.WellFormed (T : GAT) (Γ : Context) : Prop :=
  Γ.names.Nodup ∧
    ∀ (i : Nat) (hi : i < Γ.length),
      Γ[i].ty.WellScoped T ((Γ.take i).map CtxEntry.name)

/-- Characterization of `Context.WellFormed`. -/
theorem Context.wellFormed_iff (T : GAT) (Γ : Context) :
    Γ.WellFormed T ↔
      Γ.names.Nodup ∧
        ∀ (i : Nat) (hi : i < Γ.length),
          Γ[i].ty.WellScoped T ((Γ.take i).map CtxEntry.name) :=
  Iff.rfl

/-- A GAT has distinct constructor names if type constructor names and term constructor names
each have no duplicates. -/
def GAT.HasUniqueNames (T : GAT) : Prop :=
  (T.typeDecls.map TypeDecl.name).Nodup ∧ (T.termDecls.map TermDecl.name).Nodup

/-- Characterization of `GAT.HasUniqueNames`. -/
theorem GAT.hasUniqueNames_iff (T : GAT) :
    T.HasUniqueNames ↔
      (T.typeDecls.map TypeDecl.name).Nodup ∧ (T.termDecls.map TermDecl.name).Nodup :=
  Iff.rfl

/-- Computable sort-inference for terms in a type-equality-free GAT (`main.tex:455-460`).
Determines the unique head type constructor of a term without checking dependent type
indices or deciding term equalities. -/
def inferSort (T : GAT) (Γ : Context) : TermExpr → Option String
  | .var x => (Γ.lookup x).map TypeExpr.sort
  | .app f args =>
    match T.findTermDecl f with
    | none => none
    | some td =>
      if checkArgSorts args td.ctx then
        some td.retTy.sort
      else
        none
where
  /-- Check that `args` has the same length as `ctx` and each argument infers to the head sort
  of the corresponding context entry. -/
  checkArgSorts : List TermExpr → Context → Bool
    | [], [] => true
    | a :: as, e :: es => (inferSort T Γ a == some e.ty.sort) && checkArgSorts as es
    | _, _ => false

/-- Declarative well-sortedness judgment for a term expression in context `Γ` of a GAT `T`
(`main.tex:455-460`). -/
inductive WellSortedTerm (T : GAT) (Γ : Context) : TermExpr → String → Prop
  | var {x : String} {A : TypeExpr} (h : Γ.lookup x = some A) :
      WellSortedTerm T Γ (.var x) A.sort
  | app {f : String} {td : TermDecl} {args : List TermExpr}
      (hfind : T.findTermDecl f = some td)
      (hlen : args.length = td.ctx.length)
      (hargs : ∀ (i : Nat) (hi : i < td.ctx.length),
        WellSortedTerm T Γ (args[i]'(hlen.symm ▸ hi)) td.ctx[i].ty.sort) :
      WellSortedTerm T Γ (.app f args) td.retTy.sort

/-- Declarative well-sortedness judgment for a type expression in context `Γ`. -/
def WellSortedType (T : GAT) (Γ : Context) (A : TypeExpr) : Prop :=
  ∃ (td : TypeDecl) (_ : T.findTypeDecl A.head = some td) (hlen : A.args.length = td.ctx.length),
    ∀ (i : Nat) (hi : i < td.ctx.length),
      WellSortedTerm T Γ (A.args[i]'(hlen.symm ▸ hi)) td.ctx[i].ty.sort

/-- A GAT is sort-consistent if every term equality axiom has well-sorted left- and right-hand
sides matching the declared axiom type's sort (`main.tex:455-460`). -/
def GAT.SortConsistent (T : GAT) : Prop :=
  ∀ eqd ∈ T.eqDecls,
    WellSortedTerm T eqd.ctx eqd.lhs eqd.ty.sort ∧
    WellSortedTerm T eqd.ctx eqd.rhs eqd.ty.sort

/-- A GAT is well-formed if its constructor names are distinct, all declaration contexts and
return types are well-scoped, and all axioms are well-scoped and sort-consistent. -/
def GAT.WellFormed (T : GAT) : Prop :=
  T.HasUniqueNames ∧
  (∀ td ∈ T.typeDecls, td.ctx.WellFormed T) ∧
  (∀ td ∈ T.termDecls, td.ctx.WellFormed T ∧ td.retTy.WellScoped T td.ctx.names) ∧
  (∀ eqd ∈ T.eqDecls,
    eqd.ctx.WellFormed T ∧
    eqd.ty.WellScoped T eqd.ctx.names ∧
    (∀ x ∈ eqd.lhs.vars, x ∈ eqd.ctx.names) ∧
    (∀ x ∈ eqd.rhs.vars, x ∈ eqd.ctx.names) ∧
    WellSortedTerm T eqd.ctx eqd.lhs eqd.ty.sort ∧
    WellSortedTerm T eqd.ctx eqd.rhs eqd.ty.sort)

/-- Every well-formed GAT is sort-consistent. -/
theorem GAT.WellFormed.sortConsistent {T : GAT} (hT : T.WellFormed) : T.SortConsistent := by
  intro eqd hmem
  have h := hT.2.2.2 eqd hmem
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Characterization of `GAT.WellFormed`. -/
theorem GAT.wellFormed_iff (T : GAT) :
    T.WellFormed ↔
      T.HasUniqueNames ∧
      (∀ td ∈ T.typeDecls, td.ctx.WellFormed T) ∧
      (∀ td ∈ T.termDecls, td.ctx.WellFormed T ∧ td.retTy.WellScoped T td.ctx.names) ∧
      (∀ eqd ∈ T.eqDecls,
        eqd.ctx.WellFormed T ∧
        eqd.ty.WellScoped T eqd.ctx.names ∧
        (∀ x ∈ eqd.lhs.vars, x ∈ eqd.ctx.names) ∧
        (∀ x ∈ eqd.rhs.vars, x ∈ eqd.ctx.names) ∧
        WellSortedTerm T eqd.ctx eqd.lhs eqd.ty.sort ∧
        WellSortedTerm T eqd.ctx eqd.rhs eqd.ty.sort) :=
  Iff.rfl

/-- Characterization of `GAT.SortConsistent`. -/
theorem GAT.sortConsistent_iff (T : GAT) :
    T.SortConsistent ↔
      ∀ eqd ∈ T.eqDecls,
        WellSortedTerm T eqd.ctx eqd.lhs eqd.ty.sort ∧
        WellSortedTerm T eqd.ctx eqd.rhs eqd.ty.sort :=
  Iff.rfl

/-- Extract uniqueness of constructor names from `GAT.WellFormed`. -/
theorem GAT.WellFormed.hasUniqueNames {T : GAT} (hT : T.WellFormed) : T.HasUniqueNames :=
  hT.1

/-- Extract context well-formedness for a type declaration from `GAT.WellFormed`. -/
theorem GAT.WellFormed.typeDecl_ctx {T : GAT} (hT : T.WellFormed) {td : TypeDecl}
    (hmem : td ∈ T.typeDecls) : td.ctx.WellFormed T :=
  hT.2.1 td hmem

/-- Extract context well-formedness for a term declaration from `GAT.WellFormed`. -/
theorem GAT.WellFormed.termDecl_ctx {T : GAT} (hT : T.WellFormed) {td : TermDecl}
    (hmem : td ∈ T.termDecls) : td.ctx.WellFormed T :=
  (hT.2.2.1 td hmem).1

/-- Extract return-type well-scopedness for a term declaration from `GAT.WellFormed`. -/
theorem GAT.WellFormed.termDecl_retTy {T : GAT} (hT : T.WellFormed) {td : TermDecl}
    (hmem : td ∈ T.termDecls) : td.retTy.WellScoped T td.ctx.names :=
  (hT.2.2.1 td hmem).2

/-- Extract context well-formedness for an axiom from `GAT.WellFormed`. -/
theorem GAT.WellFormed.eqDecl_ctx {T : GAT} (hT : T.WellFormed) {eqd : EqDecl}
    (hmem : eqd ∈ T.eqDecls) : eqd.ctx.WellFormed T :=
  (hT.2.2.2 eqd hmem).1

/-! ### Mutual Dependent Typing and Equational Derivability -/

mutual
  /-- Dependent typing judgment `HasType T Γ t A` for type-equality-free GATs
  (`main.tex:425-460`). Type conversion (`conv`) applies only between two applications of the
  same type constructor whose term arguments are provably equal (`main.tex:446-453`). -/
  inductive HasType (T : GAT) (Γ : Context) : TermExpr → TypeExpr → Prop
    | var {x : String} {A : TypeExpr} (h : Γ.lookup x = some A) :
        HasType T Γ (.var x) A
    | app {f : String} {td : TermDecl} {args : List TermExpr}
        (hfind : T.findTermDecl f = some td)
        (hlen : args.length = td.ctx.length)
        (hargs : ∀ (i : Nat) (hi : i < td.ctx.length),
          HasType T Γ (args[i]'(hlen.symm ▸ hi))
            (td.ctx[i].ty.subst (substOfArgs td.ctx args))) :
        HasType T Γ (.app f args) (td.retTy.subst (substOfArgs td.ctx args))
    | conv {t : TermExpr} {head : String} {args₁ args₂ : List TermExpr}
        (ht : HasType T Γ t ⟨head, args₁⟩)
        (hlen : args₁.length = args₂.length)
        (heq : ∀ (i : Nat) (hi : i < args₁.length),
          DerivesEq T Γ args₁[i] (args₂[i]'(hlen ▸ hi))) :
        HasType T Γ t ⟨head, args₂⟩

  /-- Equational derivability `DerivesEq T Γ t₁ t₂` in context `Γ` of a GAT `T`
  (`main.tex:436-438`, `main.tex:896-897`). -/
  inductive DerivesEq (T : GAT) (Γ : Context) : TermExpr → TermExpr → Prop
    | refl (t : TermExpr) : DerivesEq T Γ t t
    | symm {t₁ t₂ : TermExpr} (h : DerivesEq T Γ t₁ t₂) : DerivesEq T Γ t₂ t₁
    | trans {t₁ t₂ t₃ : TermExpr} (h₁ : DerivesEq T Γ t₁ t₂) (h₂ : DerivesEq T Γ t₂ t₃) :
        DerivesEq T Γ t₁ t₃
    | congr {f : String} {args₁ args₂ : List TermExpr}
        (hlen : args₁.length = args₂.length)
        (hargs : ∀ (i : Nat) (hi : i < args₁.length),
          DerivesEq T Γ args₁[i] (args₂[i]'(hlen ▸ hi))) :
        DerivesEq T Γ (.app f args₁) (.app f args₂)
    | ax {eqd : EqDecl} (hmem : eqd ∈ T.eqDecls) (σ : String → TermExpr)
        (hσ : ∀ (i : Nat) (hi : i < eqd.ctx.length),
          HasType T Γ (σ eqd.ctx[i].name) (eqd.ctx[i].ty.subst σ)) :
        DerivesEq T Γ (eqd.lhs.subst σ) (eqd.rhs.subst σ)
end

/-- Two type expressions are provably equal in a type-equality-free GAT iff they share the same
head type constructor and their term arguments are provably equal (`main.tex:446-453`). -/
def TypeEq (T : GAT) (Γ : Context) (A B : TypeExpr) : Prop :=
  A.head = B.head ∧
    ∃ hlen : A.args.length = B.args.length,
      ∀ (i : Nat) (hi : i < A.args.length),
        DerivesEq T Γ A.args[i] (B.args[i]'(hlen ▸ hi))

private theorem checkArgSorts_eq_true_iff (T : GAT) (Γ : Context)
    (args : List TermExpr) (ctx : Context) :
    inferSort.checkArgSorts T Γ args ctx = true ↔
      ∃ hlen : args.length = ctx.length,
        ∀ (i : Nat) (hi : i < ctx.length),
          inferSort T Γ (args[i]'(hlen.symm ▸ hi)) = some ctx[i].ty.sort := by
  induction args generalizing ctx with
  | nil =>
    cases ctx with
    | nil => simp [inferSort.checkArgSorts]
    | cons _ _ => simp [inferSort.checkArgSorts]
  | cons a as ih =>
    cases ctx with
    | nil => simp [inferSort.checkArgSorts]
    | cons e es =>
      simp only [inferSort.checkArgSorts, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨ha, hlen, hrest⟩
        refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
        cases i with
        | zero => simpa using ha
        | succ j =>
          have hj : j < es.length := Nat.lt_of_succ_lt_succ hi
          simpa using hrest j hj
      · rintro ⟨hlen, hall⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), hlen, fun j hj ↦ ?_⟩
        simpa using hall (j + 1) (Nat.succ_lt_succ hj)

/-- Soundness and completeness of GATlab's computable sort-inference algorithm
(`main.tex:455-460`): `inferSort T Γ t = some s` iff `WellSortedTerm T Γ t s`. -/
theorem inferSort_eq_some_iff (T : GAT) (Γ : Context) (t : TermExpr) (s : String) :
    inferSort T Γ t = some s ↔ WellSortedTerm T Γ t s := by
  refine TermExpr.ind
    (P := fun t ↦ ∀ s, inferSort T Γ t = some s ↔ WellSortedTerm T Γ t s) ?_ ?_ t s
  · intro x s
    simp only [inferSort, Option.map_eq_some_iff]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact WellSortedTerm.var hA
    · intro h
      cases h with
      | var hA => exact ⟨_, hA, rfl⟩
  · intro f args ih s
    constructor
    · intro h
      simp only [inferSort] at h
      cases hfind : T.findTermDecl f with
      | none => simp [hfind] at h
      | some td =>
        simp only [hfind] at h
        split_ifs at h with hcheck
        · cases h
          rcases (checkArgSorts_eq_true_iff T Γ args td.ctx).mp hcheck with ⟨hlen, hargs⟩
          refine WellSortedTerm.app hfind hlen (fun i hi ↦ ?_)
          exact (ih _ (List.getElem_mem _) _).mp (hargs i hi)
    · intro h
      cases h with
      | app hfind hlen hargs =>
        rename_i td
        have hcheck : inferSort.checkArgSorts T Γ args td.ctx = true :=
          (checkArgSorts_eq_true_iff T Γ args td.ctx).mpr
            ⟨hlen, fun i hi ↦ (ih _ (List.getElem_mem _) _).mpr (hargs i hi)⟩
        simp [inferSort, hfind, hcheck]

/-- Every well-sorted term has a unique sort (`main.tex:455-460`). -/
theorem wellSortedTerm_unique {T : GAT} {Γ : Context} {t : TermExpr} {s₁ s₂ : String}
    (h₁ : WellSortedTerm T Γ t s₁) (h₂ : WellSortedTerm T Γ t s₂) : s₁ = s₂ := by
  have hs₁ := (inferSort_eq_some_iff T Γ t s₁).mpr h₁
  have hs₂ := (inferSort_eq_some_iff T Γ t s₂).mpr h₂
  rw [hs₁] at hs₂
  exact Option.some.inj hs₂

/-- Dependent typing always implies well-sortedness with the head sort of the type
(`main.tex:455-460`). Because GATlab omits explicit type equalities, type conversion preserves
head sorts unconditionally. -/
theorem HasType.wellSortedTerm {T : GAT} {Γ : Context} {t : TermExpr} {A : TypeExpr}
    (ht : HasType T Γ t A) : WellSortedTerm T Γ t A.sort :=
  @HasType.rec T Γ
    (fun t A _ ↦ WellSortedTerm T Γ t A.sort)
    (fun _ _ _ ↦ True)
    (fun h ↦ WellSortedTerm.var h)
    (fun hfind hlen _ ih ↦ by
      simpa [TypeExpr.sort, TypeExpr.subst_head] using WellSortedTerm.app hfind hlen ih)
    (fun _ _ _ ih _ ↦ by simpa [TypeExpr.sort] using ih)
    (fun _ ↦ trivial)
    (fun _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial)
    t A ht

/-- Dependent typing determines `inferSort` uniquely (`main.tex:455-460`). -/
theorem HasType.inferSort_eq {T : GAT} {Γ : Context} {t : TermExpr} {A : TypeExpr}
    (ht : HasType T Γ t A) : inferSort T Γ t = some A.sort :=
  (inferSort_eq_some_iff T Γ t A.sort).mpr ht.wellSortedTerm

/-- Substituting well-sorted terms matching a context's variable sorts preserves well-sortedness. -/
theorem WellSortedTerm.subst {T : GAT} {Γ Δ : Context} {σ : String → TermExpr}
    {t : TermExpr} {s : String}
    (ht : WellSortedTerm T Δ t s)
    (hσ : ∀ {x : String} {A : TypeExpr}, Δ.lookup x = some A → WellSortedTerm T Γ (σ x) A.sort) :
    WellSortedTerm T Γ (t.subst σ) s := by
  induction ht with
  | var h => simpa using hσ h
  | app hfind hlen _ ih =>
    simp only [TermExpr.subst_app]
    refine WellSortedTerm.app hfind (by simp [hlen]) (fun i hi ↦ ?_)
    simpa using ih i hi

/-- Look up the `i`-th entry in a context with distinct variable names. -/
theorem Context.lookup_getElem {Γ : Context} (hnodup : Γ.names.Nodup)
    (i : Nat) (hi : i < Γ.length) :
    Γ.lookup Γ[i].name = some Γ[i].ty := by
  induction Γ generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    simp only [Context.names, List.map_cons, List.nodup_cons] at hnodup
    cases i with
    | zero => simp [Context.lookup]
    | succ j =>
      have hj : j < es.length := Nat.lt_of_succ_lt_succ hi
      simp only [Context.lookup, List.find?_cons, List.getElem_cons_succ]
      have hne : (e.name == es[j].name) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨es[j], List.getElem_mem hj, rfl⟩
      simp only [hne]
      exact ih hnodup.2 j hj

/-- Look up a variable present in a context yields some entry index with that name and type. -/
theorem Context.lookup_eq_some_iff_exists {Γ : Context} (hnodup : Γ.names.Nodup)
    {x : String} {A : TypeExpr} :
    Γ.lookup x = some A ↔ ∃ (i : Nat) (hi : i < Γ.length), Γ[i].name = x ∧ Γ[i].ty = A := by
  constructor
  · intro h
    simp only [Context.lookup, Option.map_eq_some_iff] at h
    rcases h with ⟨e, hfind, rfl⟩
    have hmem : e ∈ Γ := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    simp only [beq_iff_eq] at hbeq
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, rfl⟩
    exact ⟨i, hi, hbeq, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact Context.lookup_getElem hnodup i hi

/-- Equational derivability preserves inferred sorts in any sort-consistent GAT whose axioms
have distinct context variable names (`main.tex:455-460`). -/
theorem derivesEq_preserves_inferSort {T : GAT} {Γ : Context} {t₁ t₂ : TermExpr}
    (hcons : T.SortConsistent)
    (hctx : ∀ eqd ∈ T.eqDecls, eqd.ctx.names.Nodup)
    (heq : DerivesEq T Γ t₁ t₂) :
    inferSort T Γ t₁ = inferSort T Γ t₂ :=
  @DerivesEq.rec T Γ
    (fun _ _ _ ↦ True)
    (fun t₁ t₂ _ ↦ inferSort T Γ t₁ = inferSort T Γ t₂)
    (fun _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    (fun {f args₁ args₂} hlen _ ih ↦ by
      simp only [inferSort]
      cases hfind : T.findTermDecl f with
      | none => rfl
      | some td =>
        simp only
        have hcheck :
            inferSort.checkArgSorts T Γ args₁ td.ctx =
            inferSort.checkArgSorts T Γ args₂ td.ctx := by
          apply Bool.eq_iff_iff.mpr
          rw [checkArgSorts_eq_true_iff, checkArgSorts_eq_true_iff]
          constructor
          · rintro ⟨h1, hall⟩
            refine ⟨hlen.symm.trans h1, fun i hi ↦ ?_⟩
            rw [← ih i (h1.symm ▸ hi)]
            exact hall i hi
          · rintro ⟨h2, hall⟩
            refine ⟨hlen.trans h2, fun i hi ↦ ?_⟩
            rw [ih i ((hlen.trans h2).symm ▸ hi)]
            exact hall i hi
        rw [hcheck])
    (fun {eqd} hmem σ hσ _ ↦ by
      have ⟨hlhs, hrhs⟩ := hcons eqd hmem
      have hnodup := hctx eqd hmem
      have hσ_sort : ∀ {x : String} {A : TypeExpr},
          eqd.ctx.lookup x = some A → WellSortedTerm T Γ (σ x) A.sort := by
        intro x A hlook
        rcases (Context.lookup_eq_some_iff_exists hnodup).mp hlook with ⟨i, hi, rfl, rfl⟩
        simpa [TypeExpr.sort, TypeExpr.subst_head] using (hσ i hi).wellSortedTerm
      have hs1 := (inferSort_eq_some_iff T Γ _ eqd.ty.sort).mpr (hlhs.subst hσ_sort)
      have hs2 := (inferSort_eq_some_iff T Γ _ eqd.ty.sort).mpr (hrhs.subst hσ_sort)
      rw [hs1, hs2])
    t₁ t₂ heq

/-- Pointwise equational congruence of substitution on a term expression. -/
theorem derivesEq_subst_congr {T : GAT} {Γ : Context} {σ τ : String → TermExpr} (t : TermExpr)
    (h : ∀ x ∈ t.vars, DerivesEq T Γ (σ x) (τ x)) :
    DerivesEq T Γ (t.subst σ) (t.subst τ) := by
  refine TermExpr.ind
    (P := fun t ↦ (∀ x ∈ t.vars, DerivesEq T Γ (σ x) (τ x)) →
      DerivesEq T Γ (t.subst σ) (t.subst τ)) ?_ ?_ t h
  · intro x hx
    simp only [TermExpr.subst_var]
    exact hx x (by simp)
  · intro f args ih hvars
    simp only [TermExpr.subst_app]
    refine DerivesEq.congr (by simp) (fun i hi ↦ ?_)
    have hi' : i < args.length := by simpa using hi
    simp only [List.getElem_map]
    exact ih args[i] (List.getElem_mem hi') (fun x hx ↦ hvars x (by
      simp only [TermExpr.vars_app, List.mem_flatMap]
      exact ⟨args[i], List.getElem_mem hi', hx⟩))

/-- Mutual substitution admissibility for dependent typing and equational derivability:
in a well-formed GAT `T`, if `σ` maps every variable of `Δ` to a term of the substituted type in
`Γ`, then substituting `σ` preserves both `HasType` and `DerivesEq`. -/
theorem hasType_and_derivesEq_subst {T : GAT} (hT : T.WellFormed)
    {Γ Δ : Context} {σ : String → TermExpr}
    (hΔ : Δ.names.Nodup)
    (hσ : ∀ (i : Nat) (hi : i < Δ.length),
      HasType T Γ (σ Δ[i].name) (Δ[i].ty.subst σ)) :
    (∀ {t : TermExpr} {A : TypeExpr}, HasType T Δ t A → HasType T Γ (t.subst σ) (A.subst σ)) ∧
    (∀ {t₁ t₂ : TermExpr}, DerivesEq T Δ t₁ t₂ → DerivesEq T Γ (t₁.subst σ) (t₂.subst σ)) := by
  have hvar : ∀ {x : String} {A : TypeExpr}, Δ.lookup x = some A →
      HasType T Γ ((TermExpr.var x).subst σ) (A.subst σ) := by
    intro x A hlook
    rcases (Context.lookup_eq_some_iff_exists hΔ).mp hlook with ⟨i, hi, rfl, rfl⟩
    simpa using hσ i hi
  have happ : ∀ {f : String} {td : TermDecl} {args : List TermExpr}
      (hfind : T.findTermDecl f = some td) (hlen : args.length = td.ctx.length),
      (∀ (i : Nat) (hi : i < td.ctx.length),
        HasType T Γ ((args[i]'(hlen.symm ▸ hi)).subst σ)
          ((td.ctx[i].ty.subst (substOfArgs td.ctx args)).subst σ)) →
      HasType T Γ ((TermExpr.app f args).subst σ)
        ((td.retTy.subst (substOfArgs td.ctx args)).subst σ) := by
    intro f td args hfind hlen ih
    have hmem_td : td ∈ T.termDecls := List.mem_of_find?_eq_some hfind
    have ⟨hwf_ctx, hwf_ret⟩ := hT.2.2.1 td hmem_td
    have hret_eq : (td.retTy.subst (substOfArgs td.ctx args)).subst σ =
        td.retTy.subst (substOfArgs td.ctx (args.map (TermExpr.subst σ))) :=
      TypeExpr.subst_substOfArgs_comp hlen hwf_ret.2.2
    rw [TermExpr.subst_app, hret_eq]
    refine HasType.app hfind (by simp [hlen]) (fun i hi ↦ ?_)
    have hty_vars : ∀ x ∈ td.ctx[i].ty.vars, x ∈ td.ctx.names := by
      intro x hx
      have htake := (hwf_ctx.2 i hi).2.2 x hx
      rcases List.mem_map.mp htake with ⟨e, he, rfl⟩
      exact List.mem_map.mpr ⟨e, List.mem_of_mem_take he, rfl⟩
    have hty_eq : (td.ctx[i].ty.subst (substOfArgs td.ctx args)).subst σ =
        td.ctx[i].ty.subst (substOfArgs td.ctx (args.map (TermExpr.subst σ))) :=
      TypeExpr.subst_substOfArgs_comp hlen hty_vars
    simpa [hty_eq] using ih i hi
  have hconv : ∀ {t : TermExpr} {head : String} {args₁ args₂ : List TermExpr}
      (hlen : args₁.length = args₂.length),
      HasType T Γ (t.subst σ) ((TypeExpr.mk head args₁).subst σ) →
      (∀ (i : Nat) (hi : i < args₁.length),
        DerivesEq T Γ (args₁[i].subst σ) ((args₂[i]'(hlen ▸ hi)).subst σ)) →
      HasType T Γ (t.subst σ) ((TypeExpr.mk head args₂).subst σ) := by
    intro t head args₁ args₂ hlen ih_t ih_eq
    refine HasType.conv ih_t (by simp [hlen]) (fun i hi ↦ ?_)
    have hi' : i < args₁.length := by simpa using hi
    simpa only [List.getElem_map] using ih_eq i hi'
  have hcongr : ∀ {f : String} {args₁ args₂ : List TermExpr}
      (hlen : args₁.length = args₂.length),
      (∀ (i : Nat) (hi : i < args₁.length),
        DerivesEq T Γ (args₁[i].subst σ) ((args₂[i]'(hlen ▸ hi)).subst σ)) →
      DerivesEq T Γ ((TermExpr.app f args₁).subst σ) ((TermExpr.app f args₂).subst σ) := by
    intro f args₁ args₂ hlen ih
    simp only [TermExpr.subst_app]
    refine DerivesEq.congr (by simp [hlen]) (fun i hi ↦ ?_)
    have hi' : i < args₁.length := by simpa using hi
    simpa only [List.getElem_map] using ih i hi'
  have hax : ∀ {eqd : EqDecl} (hmem : eqd ∈ T.eqDecls) (τ : String → TermExpr),
      (∀ (i : Nat) (hi : i < eqd.ctx.length),
        HasType T Γ ((τ eqd.ctx[i].name).subst σ) ((eqd.ctx[i].ty.subst τ).subst σ)) →
      DerivesEq T Γ ((eqd.lhs.subst τ).subst σ) ((eqd.rhs.subst τ).subst σ) := by
    intro eqd hmem τ ih
    rw [TermExpr.subst_comp, TermExpr.subst_comp]
    refine DerivesEq.ax hmem (fun x ↦ (τ x).subst σ) (fun i hi ↦ ?_)
    simpa [TypeExpr.subst_comp] using ih i hi
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact @HasType.rec T Δ
      (fun t A _ ↦ HasType T Γ (t.subst σ) (A.subst σ))
      (fun t₁ t₂ _ ↦ DerivesEq T Γ (t₁.subst σ) (t₂.subst σ))
      (fun hlook ↦ hvar hlook)
      (fun hfind hlen _ ih ↦ happ hfind hlen ih)
      (fun _ hlen _ ih_t ih_eq ↦ hconv hlen ih_t ih_eq)
      (fun t ↦ DerivesEq.refl (t.subst σ))
      (fun _ ih ↦ DerivesEq.symm ih)
      (fun _ _ ih₁ ih₂ ↦ DerivesEq.trans ih₁ ih₂)
      (fun hlen _ ih ↦ hcongr hlen ih)
      (fun hmem τ _ ih ↦ hax hmem τ ih)
      _ _ h
  · exact @DerivesEq.rec T Δ
      (fun t A _ ↦ HasType T Γ (t.subst σ) (A.subst σ))
      (fun t₁ t₂ _ ↦ DerivesEq T Γ (t₁.subst σ) (t₂.subst σ))
      (fun hlook ↦ hvar hlook)
      (fun hfind hlen _ ih ↦ happ hfind hlen ih)
      (fun _ hlen _ ih_t ih_eq ↦ hconv hlen ih_t ih_eq)
      (fun t ↦ DerivesEq.refl (t.subst σ))
      (fun _ ih ↦ DerivesEq.symm ih)
      (fun _ _ ih₁ ih₂ ↦ DerivesEq.trans ih₁ ih₂)
      (fun hlen _ ih ↦ hcongr hlen ih)
      (fun hmem τ _ ih ↦ hax hmem τ ih)
      _ _ h

/-- Context weakening / substitution admissibility specialized to `HasType`. -/
theorem HasType.subst {T : GAT} (hT : T.WellFormed)
    {Γ Δ : Context} {σ : String → TermExpr} {t : TermExpr} {A : TypeExpr}
    (hΔ : Δ.names.Nodup)
    (hσ : ∀ (i : Nat) (hi : i < Δ.length),
      HasType T Γ (σ Δ[i].name) (Δ[i].ty.subst σ))
    (ht : HasType T Δ t A) :
    HasType T Γ (t.subst σ) (A.subst σ) :=
  (hasType_and_derivesEq_subst hT hΔ hσ).1 ht

/-- Context weakening / substitution admissibility specialized to `DerivesEq`. -/
theorem DerivesEq.subst {T : GAT} (hT : T.WellFormed)
    {Γ Δ : Context} {σ : String → TermExpr} {t₁ t₂ : TermExpr}
    (hΔ : Δ.names.Nodup)
    (hσ : ∀ (i : Nat) (hi : i < Δ.length),
      HasType T Γ (σ Δ[i].name) (Δ[i].ty.subst σ))
    (heq : DerivesEq T Δ t₁ t₂) :
    DerivesEq T Γ (t₁.subst σ) (t₂.subst σ) :=
  (hasType_and_derivesEq_subst hT hΔ hσ).2 heq

private theorem find?_eq_some_of_mem_nodup {α : Type*} (key : α → String)
    {l : List α} (hnodup : (l.map key).Nodup) {a : α} (hmem : a ∈ l) :
    l.find? (fun d ↦ key d == key a) = some a := by
  induction l with
  | nil => simp at hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have hne : (key d == key a) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨a, htail, rfl⟩
      simp only [hne]
      exact ih hnodup.2 htail

/-- Lookup of a type declaration in a GAT with unique names returns the unique declaration. -/
theorem GAT.findTypeDecl_eq_some_of_mem {T : GAT} (huniq : T.HasUniqueNames)
    {td : TypeDecl} (hmem : td ∈ T.typeDecls) :
    T.findTypeDecl td.name = some td :=
  find?_eq_some_of_mem_nodup TypeDecl.name huniq.1 hmem

/-- Lookup of a term declaration in a GAT with unique names returns the unique declaration. -/
theorem GAT.findTermDecl_eq_some_of_mem {T : GAT} (huniq : T.HasUniqueNames)
    {td : TermDecl} (hmem : td ∈ T.termDecls) :
    T.findTermDecl td.name = some td :=
  find?_eq_some_of_mem_nodup TermDecl.name huniq.2 hmem

/-- Every well-scoped type expression in a GAT with unique names satisfies `TypeExpr.ArityOk`. -/
theorem TypeExpr.WellScoped.arityOk {T : GAT} (huniq : T.HasUniqueNames)
    {seen : List String} {A : TypeExpr} (hws : A.WellScoped T seen) :
    A.ArityOk T := by
  rcases hws with ⟨⟨td, hmem, hhd, hlen⟩, hargs, _⟩
  refine ⟨⟨td, ?_, hlen.symm⟩, hargs⟩
  rw [← hhd]
  exact GAT.findTypeDecl_eq_some_of_mem huniq hmem

/-- Well-sorted terms always satisfy `TermExpr.ArityOk`. -/
theorem WellSortedTerm.arityOk {T : GAT} {Γ : Context} {t : TermExpr} {s : String}
    (ht : WellSortedTerm T Γ t s) : t.ArityOk T := by
  induction ht with
  | var _ => exact TermExpr.arityOk_var T _
  | app hfind hlen _ ih =>
    rw [TermExpr.arityOk_app_iff]
    refine ⟨⟨_, hfind, hlen⟩, fun a ha ↦ ?_⟩
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    exact ih i (hlen ▸ hi)

/-- Well-typed terms always satisfy `TermExpr.ArityOk`. -/
theorem HasType.arityOk {T : GAT} {Γ : Context} {t : TermExpr} {A : TypeExpr}
    (ht : HasType T Γ t A) : t.ArityOk T :=
  ht.wellSortedTerm.arityOk

/-- Generic term of a term declaration `td` in its own context (`main.tex:851-855`):
`td.name(x₁, ..., xₙ)`. -/
@[expose] def TermDecl.genericTerm (td : TermDecl) : TermExpr :=
  .app td.name (td.ctx.map (fun e ↦ .var e.name))

/-- Generic type of a type declaration `td` in its own context (`main.tex:851-855`):
`td.name(x₁, ..., xₙ)`. -/
@[expose] def TypeDecl.genericType (td : TypeDecl) : TypeExpr :=
  ⟨td.name, td.ctx.map (fun e ↦ .var e.name)⟩

/-- Substituting `substOfArgs ctx (ctx.map (fun e ↦ .var e.name))` is the identity on variables. -/
theorem substOfArgs_generic (ctx : Context) (x : String) :
    substOfArgs ctx (ctx.map (fun e ↦ .var e.name)) x = .var x := by
  induction ctx with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, substOfArgs]
    split_ifs with h
    · subst h; rfl
    · exact ih

/-- The generic term of a term declaration `td` in a well-formed GAT has type `td.retTy` in
`td.ctx` (`main.tex:851-855`). -/
theorem TermDecl.genericTerm_hasType {T : GAT} (hT : T.WellFormed)
    {td : TermDecl} (hmem : td ∈ T.termDecls) :
    HasType T td.ctx td.genericTerm td.retTy := by
  have hfind := GAT.findTermDecl_eq_some_of_mem hT.1 hmem
  have hnodup := (hT.2.2.1 td hmem).1.1
  have hsub : substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
    funext x
    exact substOfArgs_generic td.ctx x
  have hret : td.retTy.subst (substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name))) =
      td.retTy := by
    rw [hsub, TypeExpr.subst_id]
  rw [TermDecl.genericTerm, ← hret]
  refine HasType.app hfind (by simp) (fun i hi ↦ ?_)
  rw [hsub, TypeExpr.subst_id]
  simpa using HasType.var (Context.lookup_getElem hnodup i hi)

end Papers.arxiv_2404_04837
