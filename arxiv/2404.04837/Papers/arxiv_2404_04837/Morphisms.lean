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

public import Papers.arxiv_2404_04837.Syntax
public import Papers.arxiv_2404_04837.Models

/-!
# Morphisms of GATs, Subclasses, Category `GAT`, and Model Migration

This module formalizes Sections 4.1–4.3 of Lynch, Brown, Fairbanks, and Patterson,
*GATlab: Modeling and Programming with Generalized Algebraic Theories* (`arXiv:2404.04837`,
`main.tex:780-1060`).

We formalize:

* the four subclasses of GAT morphisms (`IdTheoryMap`, `InclTheoryMap`, `SimpleTheoryMap`,
  `TheoryMap`) and their casting chain (`main.tex:906-950`);
* pushforward of terms, types, and contexts (`pushTerm`, `pushType`, `pushCtx`) and Kleisli
  substitution composition (`TheoryMap.comp`, `main.tex:851-868`, `main.tex:997-1010`);
* well-typedness and validity-preservation (`TheoryMap.IsWellTyped`, `TheoryMap.PreservesEq`,
  `TheoryMap.IsValid`), proving pushforward preserves both `HasType` and `DerivesEq` and that
  composition preserves validity (`main.tex:896-905`);
* decidable validity/typing checkers for `InclTheoryMap` and `SimpleTheoryMap` (up to variable
  renaming), proved sound for general `TheoryMap` validity (`main.tex:1033-1055`);
* the Mathlib `CategoryTheory.Category` structure on well-formed GATs (`WellFormedGAT`,
  `GATHom`, `main.tex:868`);
* declarative model migration / pullback (`migrateModel`) along any valid GAT morphism,
  together with soundness and contravariant functoriality (`main.tex:1010-1031`).
-/

public section

namespace Papers.arxiv_2404_04837

open CategoryTheory

universe u

/-! ### Four Subclasses of GAT Morphisms (§4.2, `main.tex:906-950`) -/

/-- Identity GAT morphism (`struct IdTheoryMap`, `main.tex:917-919`). -/
@[ext]
structure IdTheoryMap : Type where
  /-- Underlying generalized algebraic theory. -/
  gat : GAT
  deriving DecidableEq, Repr

/-- Inclusion GAT morphism (`struct InclTheoryMap`, `main.tex:930-932`). -/
@[ext]
structure InclTheoryMap : Type where
  /-- Domain sub-theory. -/
  dom : GAT
  /-- Codomain super-theory. -/
  codom : GAT
  deriving DecidableEq, Repr

/-- Simple GAT morphism renaming type and term constructors (`struct SimpleTheoryMap`,
`main.tex:921-925`). -/
@[ext]
structure SimpleTheoryMap : Type where
  /-- Domain theory. -/
  dom : GAT
  /-- Codomain theory. -/
  codom : GAT
  /-- Map from domain type constructor names to codomain type constructor names. -/
  typeMap : String → String
  /-- Map from domain term constructor names to codomain term constructor names. -/
  termMap : String → String

/-- General GAT morphism (interpretation) sending type constructors to types in context and
term constructors to terms in context (`struct TheoryMap`, `main.tex:934-938`). -/
@[ext]
structure TheoryMap : Type where
  /-- Domain theory. -/
  dom : GAT
  /-- Codomain theory. -/
  codom : GAT
  /-- Assignment of each domain type constructor `c(x₁,…,xₙ)` to a `TypeExpr` in `codom`
  over variables `x₁,…,xₙ`. -/
  typeMap : String → TypeExpr
  /-- Assignment of each domain term constructor `f(x₁,…,xₙ)` to a `TermExpr` in `codom`
  over variables `x₁,…,xₙ`. -/
  termMap : String → TermExpr

/-- Cast an `IdTheoryMap` to an `InclTheoryMap` (`main.tex:942-946`). -/
@[expose] def IdTheoryMap.toIncl (I : IdTheoryMap) : InclTheoryMap :=
  ⟨I.gat, I.gat⟩

/-- Cast an `InclTheoryMap` to a `SimpleTheoryMap` (`main.tex:942-949`). -/
@[expose] def InclTheoryMap.toSimple (I : InclTheoryMap) : SimpleTheoryMap :=
  ⟨I.dom, I.codom, id, id⟩

/-- Cast a `SimpleTheoryMap` to a general `TheoryMap` (`main.tex:942-950`). -/
@[expose] def SimpleTheoryMap.toTheoryMap (I : SimpleTheoryMap) : TheoryMap where
  dom := I.dom
  codom := I.codom
  typeMap c :=
    match I.dom.findTypeDecl c with
    | some td => ⟨I.typeMap c, td.ctx.map (fun e ↦ .var e.name)⟩
    | none => ⟨I.typeMap c, []⟩
  termMap f :=
    match I.dom.findTermDecl f with
    | some td => .app (I.termMap f) (td.ctx.map (fun e ↦ .var e.name))
    | none => .app (I.termMap f) []

/-- Cast an `IdTheoryMap` directly to a general `TheoryMap`. -/
@[expose] def IdTheoryMap.toTheoryMap (I : IdTheoryMap) : TheoryMap :=
  I.toIncl.toSimple.toTheoryMap

/-- Cast an `InclTheoryMap` directly to a general `TheoryMap`. -/
@[expose] def InclTheoryMap.toTheoryMap (I : InclTheoryMap) : TheoryMap :=
  I.toSimple.toTheoryMap

@[simp] theorem SimpleTheoryMap.toTheoryMap_dom (I : SimpleTheoryMap) :
    I.toTheoryMap.dom = I.dom := rfl
@[simp] theorem SimpleTheoryMap.toTheoryMap_codom (I : SimpleTheoryMap) :
    I.toTheoryMap.codom = I.codom := rfl
@[simp] theorem SimpleTheoryMap.toTheoryMap_typeMap (I : SimpleTheoryMap) (c : String) :
    I.toTheoryMap.typeMap c = match I.dom.findTypeDecl c with
      | some td => ⟨I.typeMap c, td.ctx.map (fun e ↦ .var e.name)⟩
      | none => ⟨I.typeMap c, []⟩ := rfl
@[simp] theorem SimpleTheoryMap.toTheoryMap_termMap (I : SimpleTheoryMap) (f : String) :
    I.toTheoryMap.termMap f = match I.dom.findTermDecl f with
      | some td => .app (I.termMap f) (td.ctx.map (fun e ↦ .var e.name))
      | none => .app (I.termMap f) [] := rfl
@[simp] theorem InclTheoryMap.toTheoryMap_dom (I : InclTheoryMap) :
    I.toTheoryMap.dom = I.dom := rfl
@[simp] theorem InclTheoryMap.toTheoryMap_codom (I : InclTheoryMap) :
    I.toTheoryMap.codom = I.codom := rfl
@[simp] theorem InclTheoryMap.toTheoryMap_typeMap (I : InclTheoryMap) (c : String) :
    I.toTheoryMap.typeMap c = match I.dom.findTypeDecl c with
      | some td => ⟨c, td.ctx.map (fun e ↦ .var e.name)⟩
      | none => ⟨c, []⟩ := rfl
@[simp] theorem InclTheoryMap.toTheoryMap_termMap (I : InclTheoryMap) (f : String) :
    I.toTheoryMap.termMap f = match I.dom.findTermDecl f with
      | some td => .app f (td.ctx.map (fun e ↦ .var e.name))
      | none => .app f [] := rfl
@[simp] theorem IdTheoryMap.toTheoryMap_typeMap (I : IdTheoryMap) (c : String) :
    I.toTheoryMap.typeMap c = match I.gat.findTypeDecl c with
      | some td => ⟨c, td.ctx.map (fun e ↦ .var e.name)⟩
      | none => ⟨c, []⟩ := rfl
@[simp] theorem IdTheoryMap.toTheoryMap_termMap (I : IdTheoryMap) (f : String) :
    I.toTheoryMap.termMap f = match I.gat.findTermDecl f with
      | some td => .app f (td.ctx.map (fun e ↦ .var e.name))
      | none => .app f [] := rfl

/-! ### Pushforward and Kleisli Composition (§4.1 & §4.3, `main.tex:855-868`, `999-1010`) -/

/-- Push a term expression forward along a `TheoryMap` by recursively substituting translated
constructor bodies (`main.tex:856-858`, `main.tex:1008-1010`). -/
def TheoryMap.pushTerm (I : TheoryMap) : TermExpr → TermExpr
  | .var x => .var x
  | .app f args =>
    match I.dom.findTermDecl f with
    | some td => (I.termMap f).subst (substOfArgs td.ctx (args.map I.pushTerm))
    | none => .app f (args.map I.pushTerm)

/-- Push a type expression forward along a `TheoryMap` (`main.tex:856-858`). -/
def TheoryMap.pushType (I : TheoryMap) (A : TypeExpr) : TypeExpr :=
  match I.dom.findTypeDecl A.head with
  | some td => (I.typeMap A.head).subst (substOfArgs td.ctx (A.args.map I.pushTerm))
  | none => ⟨A.head, A.args.map I.pushTerm⟩

/-- Push a context forward along a `TheoryMap` (`main.tex:855-858`). -/
def TheoryMap.pushCtx (I : TheoryMap) (Γ : Context) : Context :=
  Γ.map (fun e ↦ ⟨e.name, I.pushType e.ty⟩)

@[simp]
theorem TheoryMap.pushTerm_var (I : TheoryMap) (x : String) :
    I.pushTerm (.var x) = .var x := by
  simp [TheoryMap.pushTerm]

@[simp]
theorem TheoryMap.pushTerm_app (I : TheoryMap) (f : String) (args : List TermExpr) :
    I.pushTerm (.app f args) =
      match I.dom.findTermDecl f with
      | some td => (I.termMap f).subst (substOfArgs td.ctx (args.map I.pushTerm))
      | none => .app f (args.map I.pushTerm) := by
  simp [TheoryMap.pushTerm]

@[simp]
theorem TheoryMap.pushType_eq (I : TheoryMap) (A : TypeExpr) :
    I.pushType A =
      match I.dom.findTypeDecl A.head with
      | some td => (I.typeMap A.head).subst (substOfArgs td.ctx (A.args.map I.pushTerm))
      | none => ⟨A.head, A.args.map I.pushTerm⟩ := by
  simp [TheoryMap.pushType]

@[simp]
theorem TheoryMap.pushCtx_nil (I : TheoryMap) :
    I.pushCtx [] = [] := by
  simp [TheoryMap.pushCtx]

@[simp]
theorem TheoryMap.pushCtx_cons (I : TheoryMap) (e : CtxEntry) (Γ : Context) :
    I.pushCtx (e :: Γ) = ⟨e.name, I.pushType e.ty⟩ :: I.pushCtx Γ := by
  simp [TheoryMap.pushCtx]

@[simp]
theorem TheoryMap.pushCtx_length (I : TheoryMap) (Γ : Context) :
    (I.pushCtx Γ).length = Γ.length := by
  simp [TheoryMap.pushCtx]

@[simp]
theorem TheoryMap.pushCtx_names (I : TheoryMap) (Γ : Context) :
    (I.pushCtx Γ).names = Γ.names := by
  induction Γ with
  | nil => simp
  | cons e es ih => simp [ih]

@[simp]
theorem TheoryMap.pushCtx_getElem (I : TheoryMap) (Γ : Context) (i : Nat)
    (hi : i < (I.pushCtx Γ).length) :
    (I.pushCtx Γ)[i] = ⟨(Γ[i]'(by simpa using hi)).name,
      I.pushType (Γ[i]'(by simpa using hi)).ty⟩ := by
  simp [TheoryMap.pushCtx]

/-- Pushing forward a context commutes with `Context.lookup`. -/
theorem TheoryMap.pushCtx_lookup (I : TheoryMap) (Γ : Context) (x : String) :
    (I.pushCtx Γ).lookup x = (Γ.lookup x).map I.pushType := by
  induction Γ with
  | nil => simp
  | cons e es ih =>
    simp only [TheoryMap.pushCtx_cons, Context.lookup_cons]
    cases e.name == x
    · simp [ih]
    · rfl

/-- Kleisli-style composition of general `TheoryMap`s (`main.tex:1004-1006`):
`(F.comp G)` maps `F.dom → G.codom` by pushing `F`'s constructor images forward along `G`. -/
@[expose] def TheoryMap.comp (F G : TheoryMap) : TheoryMap where
  dom := F.dom
  codom := G.codom
  typeMap c := G.pushType (F.typeMap c)
  termMap f := G.pushTerm (F.termMap f)

/-- Composition of `SimpleTheoryMap`s is composition of the underlying identifier maps
(`main.tex:1003-1004`). -/
@[expose] def SimpleTheoryMap.comp (F G : SimpleTheoryMap) : SimpleTheoryMap where
  dom := F.dom
  codom := G.codom
  typeMap := G.typeMap ∘ F.typeMap
  termMap := G.termMap ∘ F.termMap

/-- Composition of `InclTheoryMap`s (`main.tex:1002`). -/
@[expose] def InclTheoryMap.comp (F G : InclTheoryMap) : InclTheoryMap where
  dom := F.dom
  codom := G.codom

/-- A `TheoryMap` is well-scoped if every domain type/term constructor image uses only variables
from that constructor's context and has valid arities in `codom`. -/
def TheoryMap.IsWellScoped (I : TheoryMap) : Prop :=
  (∀ td ∈ I.dom.typeDecls,
    (∀ x ∈ (I.typeMap td.name).vars, x ∈ td.ctx.names) ∧
    (I.typeMap td.name).ArityOk I.codom) ∧
  (∀ td ∈ I.dom.termDecls,
    (∀ x ∈ (I.termMap td.name).vars, x ∈ td.ctx.names) ∧
    (I.termMap td.name).ArityOk I.codom)

/-- Characterization of `TheoryMap.IsWellScoped`. -/
theorem TheoryMap.isWellScoped_iff (I : TheoryMap) :
    I.IsWellScoped ↔
      (∀ td ∈ I.dom.typeDecls,
        (∀ x ∈ (I.typeMap td.name).vars, x ∈ td.ctx.names) ∧
        (I.typeMap td.name).ArityOk I.codom) ∧
      (∀ td ∈ I.dom.termDecls,
        (∀ x ∈ (I.termMap td.name).vars, x ∈ td.ctx.names) ∧
        (I.termMap td.name).ArityOk I.codom) :=
  Iff.rfl

/-- Well-typedness of a `TheoryMap` (`main.tex:795-797`, `main.tex:900-904`):
well-scoped and every domain term constructor `f(ctx) : retTy` maps to a term `I.termMap f`
having type `I.pushType retTy` in context `I.pushCtx ctx`. -/
def TheoryMap.IsWellTyped (I : TheoryMap) : Prop :=
  I.IsWellScoped ∧
  ∀ td ∈ I.dom.termDecls,
    HasType I.codom (I.pushCtx td.ctx) (I.termMap td.name) (I.pushType td.retTy)

/-- Characterization of `TheoryMap.IsWellTyped`. -/
theorem TheoryMap.isWellTyped_iff (I : TheoryMap) :
    I.IsWellTyped ↔
      I.IsWellScoped ∧
      ∀ td ∈ I.dom.termDecls,
        HasType I.codom (I.pushCtx td.ctx) (I.termMap td.name) (I.pushType td.retTy) :=
  Iff.rfl

/-- Validity-preservation of a `TheoryMap` (`main.tex:896-897`):
for every equational axiom `eqd` of `I.dom`, the pushed-forward equation
`I.pushTerm eqd.lhs = I.pushTerm eqd.rhs` is derivable in `I.codom` under `I.pushCtx eqd.ctx`. -/
def TheoryMap.PreservesEq (I : TheoryMap) : Prop :=
  ∀ eqd ∈ I.dom.eqDecls,
    DerivesEq I.codom (I.pushCtx eqd.ctx) (I.pushTerm eqd.lhs) (I.pushTerm eqd.rhs)

/-- Characterization of `TheoryMap.PreservesEq`. -/
theorem TheoryMap.preservesEq_iff (I : TheoryMap) :
    I.PreservesEq ↔
      ∀ eqd ∈ I.dom.eqDecls,
        DerivesEq I.codom (I.pushCtx eqd.ctx) (I.pushTerm eqd.lhs) (I.pushTerm eqd.rhs) :=
  Iff.rfl

/-- A `TheoryMap` is valid iff it is both well-typed and validity-preserving
(`main.tex:795-797`, `main.tex:896-905`). -/
def TheoryMap.IsValid (I : TheoryMap) : Prop :=
  I.IsWellTyped ∧ I.PreservesEq

/-- Characterization of `TheoryMap.IsValid`. -/
theorem TheoryMap.isValid_iff (I : TheoryMap) :
    I.IsValid ↔ I.IsWellTyped ∧ I.PreservesEq :=
  Iff.rfl

/-- Type-constructor scoping condition extracted from `TheoryMap.IsWellScoped`. -/
theorem TheoryMap.IsWellScoped.type_ok {I : TheoryMap} (h : I.IsWellScoped) {td : TypeDecl}
    (hmem : td ∈ I.dom.typeDecls) :
    (∀ x ∈ (I.typeMap td.name).vars, x ∈ td.ctx.names) ∧ (I.typeMap td.name).ArityOk I.codom :=
  h.1 td hmem

/-- Term-constructor scoping condition extracted from `TheoryMap.IsWellScoped`. -/
theorem TheoryMap.IsWellScoped.term_ok {I : TheoryMap} (h : I.IsWellScoped) {td : TermDecl}
    (hmem : td ∈ I.dom.termDecls) :
    (∀ x ∈ (I.termMap td.name).vars, x ∈ td.ctx.names) ∧ (I.termMap td.name).ArityOk I.codom :=
  h.2 td hmem

/-- Well-scopedness extracted from `TheoryMap.IsWellTyped`. -/
theorem TheoryMap.IsWellTyped.isWellScoped {I : TheoryMap} (h : I.IsWellTyped) : I.IsWellScoped :=
  h.1

/-- Term-typing condition extracted from `TheoryMap.IsWellTyped`. -/
theorem TheoryMap.IsWellTyped.term_hasType {I : TheoryMap} (h : I.IsWellTyped) {td : TermDecl}
    (hmem : td ∈ I.dom.termDecls) :
    HasType I.codom (I.pushCtx td.ctx) (I.termMap td.name) (I.pushType td.retTy) :=
  h.2 td hmem

/-- Well-typedness extracted from `TheoryMap.IsValid`. -/
theorem TheoryMap.IsValid.isWellTyped {I : TheoryMap} (h : I.IsValid) : I.IsWellTyped :=
  h.1

/-- Well-scopedness extracted from `TheoryMap.IsValid`. -/
theorem TheoryMap.IsValid.isWellScoped {I : TheoryMap} (h : I.IsValid) : I.IsWellScoped :=
  h.1.1

/-- Equational validity preservation extracted from `TheoryMap.IsValid`. -/
theorem TheoryMap.IsValid.preservesEq {I : TheoryMap} (h : I.IsValid) : I.PreservesEq :=
  h.2

/-! ### Pushforward Properties: Variables, Arities, Substitution, Identity, Composition -/

private theorem mem_vars_subst {u : TermExpr} {σ : String → TermExpr} {z : String}
    (hz : z ∈ (u.subst σ).vars) :
    ∃ y ∈ u.vars, z ∈ (σ y).vars := by
  refine TermExpr.ind
    (P := fun u ↦ z ∈ (u.subst σ).vars → ∃ y ∈ u.vars, z ∈ (σ y).vars) ?_ ?_ u hz
  · intro y hy; exact ⟨y, by simp, by simpa using hy⟩
  · intro g as ih hw
    simp only [TermExpr.subst_app, TermExpr.vars_app, List.mem_flatMap, List.mem_map] at hw
    rcases hw with ⟨_, ⟨a, ha, rfl⟩, hza⟩
    rcases ih a ha hza with ⟨y, hya, hzy⟩
    exact ⟨y, by simp only [TermExpr.vars_app, List.mem_flatMap]; exact ⟨a, ha, hya⟩, hzy⟩

private theorem mem_vars_substOfArgs {ctx : Context} {args : List TermExpr} {y z : String}
    (hlen : args.length = ctx.length) (hy : y ∈ ctx.names)
    (hz : z ∈ (substOfArgs ctx args y).vars) :
    ∃ a ∈ args, z ∈ a.vars := by
  induction ctx generalizing args with
  | nil => simp at hy
  | cons e es ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [substOfArgs_cons] at hz
      by_cases hye : y = e.name
      · simp only [hye, ↓reduceIte] at hz
        exact ⟨a, List.mem_cons_self, hz⟩
      · simp only [hye, ↓reduceIte] at hz
        simp only [Context.names_cons, List.mem_cons] at hy
        rcases ih hlen (hy.resolve_left hye) hz with ⟨b, hb, hzb⟩
        exact ⟨b, List.mem_cons_of_mem a hb, hzb⟩

/-- Free variables of `I.pushTerm t` are contained in `t.vars` for well-scoped `I` and
arity-valid `t`. -/
theorem TheoryMap.vars_pushTerm_subset {I : TheoryMap} (hws : I.IsWellScoped)
    {t : TermExpr} (hok : t.ArityOk I.dom) :
    ∀ x ∈ (I.pushTerm t).vars, x ∈ t.vars := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk I.dom → ∀ x ∈ (I.pushTerm t).vars, x ∈ t.vars) ?_ ?_ t hok
  · intro y _ x hx; simpa using hx
  · intro f args ih hok_app x hx
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ I.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have htvars : ∀ y ∈ (I.termMap f).vars, y ∈ td.ctx.names := by
      rw [← hname]; exact (hws.2 td hmem).1
    rw [TheoryMap.pushTerm_app, hfind] at hx
    rcases mem_vars_subst hx with ⟨y, hy_body, hx_img⟩
    rcases mem_vars_substOfArgs (by simp [hlen]) (htvars y hy_body) hx_img with ⟨b, hb, hxb⟩
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    simp only [TermExpr.vars_app, List.mem_flatMap]
    exact ⟨a, ha, ih a ha (hok_app.2 a ha) x hxb⟩

/-- Free variables of `I.pushType A` are contained in `A.vars` for well-scoped `I` and
arity-valid `A`. -/
theorem TheoryMap.vars_pushType_subset {I : TheoryMap} (hws : I.IsWellScoped)
    {A : TypeExpr} (hok : A.ArityOk I.dom) :
    ∀ x ∈ (I.pushType A).vars, x ∈ A.vars := by
  intro x hx
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have hmem : td ∈ I.dom.typeDecls := List.mem_of_find?_eq_some hfind
  have hname : td.name = A.head := by simpa [beq_iff_eq] using List.find?_some hfind
  have hvars : ∀ y ∈ (I.typeMap A.head).vars, y ∈ td.ctx.names := by
    rw [← hname]; exact (hws.1 td hmem).1
  rw [TheoryMap.pushType_eq, hfind] at hx
  cases hty : I.typeMap A.head with
  | mk hd bargs =>
    rw [hty] at hx hvars
    simp only [TypeExpr.subst_mk, TypeExpr.vars_mk, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, ⟨b, hb, rfl⟩, hxb⟩
    rcases mem_vars_subst hxb with ⟨y, hyb, hxy⟩
    have hy_ctx : y ∈ td.ctx.names := hvars y (by
      simp only [TypeExpr.vars_mk, List.mem_flatMap]; exact ⟨b, hb, hyb⟩)
    rcases mem_vars_substOfArgs (by simp [hlen]) hy_ctx hxy with ⟨c, hc, hxc⟩
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    cases A with
    | mk _ _ =>
      simp only [TypeExpr.vars_mk, List.mem_flatMap]
      exact ⟨a, ha, I.vars_pushTerm_subset hws (hok.2 a ha) x hxc⟩

private theorem substOfArgs_arityOk {T : GAT} {ctx : Context} {args : List TermExpr}
    (hlen : args.length = ctx.length) (hargs : ∀ a ∈ args, a.ArityOk T)
    {x : String} (hx : x ∈ ctx.names) :
    (substOfArgs ctx args x).ArityOk T := by
  induction ctx generalizing args with
  | nil => simp at hx
  | cons e es ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [substOfArgs_cons]
      by_cases hxe : x = e.name
      · simp only [hxe, ↓reduceIte]
        exact hargs a List.mem_cons_self
      · simp only [hxe, ↓reduceIte]
        simp only [Context.names_cons, List.mem_cons] at hx
        exact ih hlen (fun b hb ↦ hargs b (List.mem_cons_of_mem a hb)) (hx.resolve_left hxe)

/-- Pushing forward an arity-valid term along a well-scoped `TheoryMap` produces an arity-valid
term in `I.codom`. -/
theorem TheoryMap.pushTerm_arityOk {I : TheoryMap} (hws : I.IsWellScoped)
    {t : TermExpr} (hok : t.ArityOk I.dom) :
    (I.pushTerm t).ArityOk I.codom := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk I.dom → (I.pushTerm t).ArityOk I.codom) ?_ ?_ t hok
  · intro x _; rw [TheoryMap.pushTerm_var]; exact TermExpr.arityOk_var I.codom x
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ I.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have hbody_ok : (I.termMap f).ArityOk I.codom := by rw [← hname]; exact (hws.2 td hmem).2
    have hbody_vars : ∀ x ∈ (I.termMap f).vars, x ∈ td.ctx.names := by
      rw [← hname]; exact (hws.2 td hmem).1
    rw [TheoryMap.pushTerm_app, hfind]
    refine hbody_ok.subst (fun x hx ↦ substOfArgs_arityOk (by simp [hlen]) (fun b hb ↦ ?_)
      (hbody_vars x hx))
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact ih a ha (hok_app.2 a ha)

/-- Pushing forward an arity-valid type along a well-scoped `TheoryMap` produces an arity-valid
type in `I.codom`. -/
theorem TheoryMap.pushType_arityOk {I : TheoryMap} (hws : I.IsWellScoped)
    {A : TypeExpr} (hok : A.ArityOk I.dom) :
    (I.pushType A).ArityOk I.codom := by
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have hmem : td ∈ I.dom.typeDecls := List.mem_of_find?_eq_some hfind
  have hname : td.name = A.head := by simpa [beq_iff_eq] using List.find?_some hfind
  have hbody_ok : (I.typeMap A.head).ArityOk I.codom := by rw [← hname]; exact (hws.1 td hmem).2
  have hbody_vars : ∀ x ∈ (I.typeMap A.head).vars, x ∈ td.ctx.names := by
    rw [← hname]; exact (hws.1 td hmem).1
  rw [TheoryMap.pushType_eq, hfind]
  refine hbody_ok.subst (fun x hx ↦ substOfArgs_arityOk (by simp [hlen]) (fun b hb ↦ ?_)
    (hbody_vars x hx))
  rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
  exact I.pushTerm_arityOk hws (hok.2 a ha)

/-- Pushforward of terms commutes with syntactic substitution (`main.tex:1008-1010`). -/
theorem TheoryMap.pushTerm_subst {I : TheoryMap} (hws : I.IsWellScoped)
    (σ : String → TermExpr) {t : TermExpr} (hok : t.ArityOk I.dom) :
    I.pushTerm (t.subst σ) = (I.pushTerm t).subst (fun x ↦ I.pushTerm (σ x)) := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk I.dom →
      I.pushTerm (t.subst σ) = (I.pushTerm t).subst (fun x ↦ I.pushTerm (σ x))) ?_ ?_ t hok
  · intro x _; simp
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ I.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have hbody_vars : ∀ x ∈ (I.termMap f).vars, x ∈ td.ctx.names := by
      rw [← hname]; exact (hws.2 td hmem).1
    simp only [TermExpr.subst_app, TheoryMap.pushTerm_app, hfind]
    rw [subst_substOfArgs_comp (by simp [hlen]) hbody_vars]
    congr 2
    simp only [List.map_map]
    apply List.map_congr_left
    intro a ha
    exact ih a ha (hok_app.2 a ha)

/-- Pushforward of types commutes with syntactic substitution (`main.tex:1008-1010`). -/
theorem TheoryMap.pushType_subst {I : TheoryMap} (hws : I.IsWellScoped)
    (σ : String → TermExpr) {A : TypeExpr} (hok : A.ArityOk I.dom) :
    I.pushType (A.subst σ) = (I.pushType A).subst (fun x ↦ I.pushTerm (σ x)) := by
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have hmem : td ∈ I.dom.typeDecls := List.mem_of_find?_eq_some hfind
  have hname : td.name = A.head := by simpa [beq_iff_eq] using List.find?_some hfind
  have hbody_vars : ∀ x ∈ (I.typeMap A.head).vars, x ∈ td.ctx.names := by
    rw [← hname]; exact (hws.1 td hmem).1
  simp only [TheoryMap.pushType_eq, TypeExpr.subst_head, TypeExpr.subst_args, hfind]
  rw [TypeExpr.subst_substOfArgs_comp (by simp [hlen]) hbody_vars]
  congr 2
  simp only [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact I.pushTerm_subst hws σ (hok.2 a ha)

/-- Pushforward along `IdTheoryMap.toTheoryMap` is the identity on arity-valid terms
(`main.tex:1002`). -/
theorem IdTheoryMap.pushTerm_eq {T : GAT} (hT : T.WellFormed) {t : TermExpr} (hok : t.ArityOk T) :
    (IdTheoryMap.mk T).toTheoryMap.pushTerm t = t := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk T → (IdTheoryMap.mk T).toTheoryMap.pushTerm t = t) ?_ ?_ t hok
  · intro x _; simp
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ T.termDecls := List.mem_of_find?_eq_some hfind
    have hnodup : td.ctx.names.Nodup :=
      (Context.wellFormed_iff T td.ctx).mp (hT.termDecl_ctx hmem) |>.1
    simp only [TheoryMap.pushTerm_app, IdTheoryMap.toTheoryMap, IdTheoryMap.toIncl,
      InclTheoryMap.toSimple, SimpleTheoryMap.toTheoryMap, hfind, TermExpr.subst_app, id_eq]
    congr 1
    rw [List.map_map]
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < td.ctx.length := by simpa using h1
    simp only [List.getElem_map, Function.comp_apply, TermExpr.subst_var]
    rw [substOfArgs_getElem hnodup (by simp [hlen]) i hi]
    simp only [List.getElem_map]
    exact ih (args[i]'(hlen.symm ▸ hi)) (List.getElem_mem _) (hok_app.2 _ (List.getElem_mem _))

/-- Pushforward along `IdTheoryMap.toTheoryMap` is the identity on arity-valid types
(`main.tex:1002`). -/
theorem IdTheoryMap.pushType_eq {T : GAT} (hT : T.WellFormed) {A : TypeExpr} (hok : A.ArityOk T) :
    (IdTheoryMap.mk T).toTheoryMap.pushType A = A := by
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have hmem : td ∈ T.typeDecls := List.mem_of_find?_eq_some hfind
  have hnodup : td.ctx.names.Nodup :=
    (Context.wellFormed_iff T td.ctx).mp (hT.typeDecl_ctx hmem) |>.1
  simp only [TheoryMap.pushType_eq, IdTheoryMap.toTheoryMap, IdTheoryMap.toIncl,
    InclTheoryMap.toSimple, SimpleTheoryMap.toTheoryMap, hfind, TypeExpr.subst_mk, id_eq]
  cases A with
  | mk head args =>
    simp only [TypeExpr.mk.injEq, true_and]
    rw [List.map_map]
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < td.ctx.length := by simpa using h1
    simp only [List.getElem_map, Function.comp_apply, TermExpr.subst_var]
    rw [substOfArgs_getElem hnodup (by simp [hlen]) i hi]
    simp only [List.getElem_map]
    exact IdTheoryMap.pushTerm_eq hT (hok.2 _ (List.getElem_mem _))

/-- Pushforward along `IdTheoryMap.toTheoryMap` is the identity on well-formed contexts. -/
theorem IdTheoryMap.pushCtx_eq {T : GAT} (hT : T.WellFormed) {Γ : Context}
    (hΓ : Γ.WellFormed T) :
    (IdTheoryMap.mk T).toTheoryMap.pushCtx Γ = Γ := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [TheoryMap.pushCtx_getElem]
  have hok : Γ[i].ty.ArityOk T :=
    ((Context.wellFormed_iff T Γ).mp hΓ |>.2 i h2).arityOk hT.hasUniqueNames
  rw [IdTheoryMap.pushType_eq hT hok]

/-- Two `TheoryMap`s with the same domain agreeing on all declared constructors push arity-valid
terms identically. -/
theorem TheoryMap.pushTerm_congr {I J : TheoryMap} (hdom : I.dom = J.dom)
    (hterm : ∀ td ∈ I.dom.termDecls, I.termMap td.name = J.termMap td.name)
    {t : TermExpr} (hok : t.ArityOk I.dom) :
    I.pushTerm t = J.pushTerm t := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk I.dom → I.pushTerm t = J.pushTerm t) ?_ ?_ t hok
  · intro x _; simp
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, _⟩
    have hmem : td ∈ I.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have hfindJ : J.dom.findTermDecl f = some td := hdom ▸ hfind
    simp only [TheoryMap.pushTerm_app, hfind, hfindJ]
    rw [← hname, hterm td hmem]
    congr 2
    apply List.map_congr_left
    intro a ha
    exact ih a ha (hok_app.2 a ha)

/-- Two `TheoryMap`s with the same domain agreeing on all declared constructors push arity-valid
types identically. -/
theorem TheoryMap.pushType_congr {I J : TheoryMap} (hdom : I.dom = J.dom)
    (htype : ∀ td ∈ I.dom.typeDecls, I.typeMap td.name = J.typeMap td.name)
    (hterm : ∀ td ∈ I.dom.termDecls, I.termMap td.name = J.termMap td.name)
    {A : TypeExpr} (hok : A.ArityOk I.dom) :
    I.pushType A = J.pushType A := by
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, _⟩
  have hmem : td ∈ I.dom.typeDecls := List.mem_of_find?_eq_some hfind
  have hname : td.name = A.head := by simpa [beq_iff_eq] using List.find?_some hfind
  have hfindJ : J.dom.findTypeDecl A.head = some td := hdom ▸ hfind
  simp only [TheoryMap.pushType_eq, hfind, hfindJ]
  rw [← hname, htype td hmem]
  congr 2
  apply List.map_congr_left
  intro a ha
  exact TheoryMap.pushTerm_congr hdom hterm (hok.2 a ha)

/-- Pushforward along a Kleisli composite `F.comp G` equals composing pushforwards
(`main.tex:1004-1006`). -/
theorem TheoryMap.pushTerm_comp {F G : TheoryMap}
    (hdom : F.dom.WellFormed) (hmatch : F.codom = G.dom)
    (hF : F.IsWellScoped) (hG : G.IsWellScoped)
    {t : TermExpr} (hok : t.ArityOk F.dom) :
    (F.comp G).pushTerm t = G.pushTerm (F.pushTerm t) := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk F.dom → (F.comp G).pushTerm t = G.pushTerm (F.pushTerm t))
    ?_ ?_ t hok
  · intro x _; simp
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ F.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have hnodup : td.ctx.names.Nodup :=
      (Context.wellFormed_iff F.dom td.ctx).mp (hdom.termDecl_ctx hmem) |>.1
    have hbody_ok : (F.termMap f).ArityOk G.dom := by
      rw [← hmatch, ← hname]; exact (hF.2 td hmem).2
    have hbody_vars : ∀ x ∈ (F.termMap f).vars, x ∈ td.ctx.names := by
      rw [← hname]; exact (hF.2 td hmem).1
    simp only [TheoryMap.pushTerm_app, TheoryMap.comp, hfind]
    rw [G.pushTerm_subst hG _ hbody_ok]
    apply TermExpr.subst_congr
    intro x hx
    have hx_body : x ∈ (F.termMap f).vars := G.vars_pushTerm_subset hG hbody_ok x hx
    have hx_ctx : x ∈ td.ctx.names := hbody_vars x hx_body
    rcases List.mem_map.mp hx_ctx with ⟨e, he, rfl⟩
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    rw [substOfArgs_getElem hnodup (by simp [hlen]) i hi,
      substOfArgs_getElem hnodup (by simp [hlen]) i hi]
    simp only [List.getElem_map]
    exact ih (args[i]'(hlen.symm ▸ hi)) (List.getElem_mem _) (hok_app.2 _ (List.getElem_mem _))

/-- Pushforward of types along a Kleisli composite `F.comp G` equals composing pushforwards. -/
theorem TheoryMap.pushType_comp {F G : TheoryMap}
    (hdom : F.dom.WellFormed) (hmatch : F.codom = G.dom)
    (hF : F.IsWellScoped) (hG : G.IsWellScoped)
    {A : TypeExpr} (hok : A.ArityOk F.dom) :
    (F.comp G).pushType A = G.pushType (F.pushType A) := by
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have hmem : td ∈ F.dom.typeDecls := List.mem_of_find?_eq_some hfind
  have hname : td.name = A.head := by simpa [beq_iff_eq] using List.find?_some hfind
  have hnodup : td.ctx.names.Nodup :=
    (Context.wellFormed_iff F.dom td.ctx).mp (hdom.typeDecl_ctx hmem) |>.1
  have hbody_ok : (F.typeMap A.head).ArityOk G.dom := by
    rw [← hmatch, ← hname]; exact (hF.1 td hmem).2
  have hbody_vars : ∀ x ∈ (F.typeMap A.head).vars, x ∈ td.ctx.names := by
    rw [← hname]; exact (hF.1 td hmem).1
  rw [TheoryMap.pushType_eq (F.comp G) A, TheoryMap.pushType_eq F A]
  dsimp only [TheoryMap.comp]
  rw [hfind]
  rw [G.pushType_subst hG _ hbody_ok]
  apply TypeExpr.subst_congr
  intro x hx
  have hx_body : x ∈ (F.typeMap A.head).vars := G.vars_pushType_subset hG hbody_ok x hx
  have hx_ctx : x ∈ td.ctx.names := hbody_vars x hx_body
  rcases List.mem_map.mp hx_ctx with ⟨e, he, rfl⟩
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  rw [substOfArgs_getElem hnodup (by simp [hlen]) i hi,
    substOfArgs_getElem hnodup (by simp [hlen]) i hi]
  simp only [List.getElem_map]
  exact TheoryMap.pushTerm_comp hdom hmatch hF hG (hok.2 _ (List.getElem_mem _))

/-- Pushforward of contexts along `F.comp G` equals composing context pushforwards. -/
theorem TheoryMap.pushCtx_comp {F G : TheoryMap}
    (hdom : F.dom.WellFormed) (hmatch : F.codom = G.dom)
    (hF : F.IsWellScoped) (hG : G.IsWellScoped)
    {Γ : Context} (hΓ : Γ.WellFormed F.dom) :
    (F.comp G).pushCtx Γ = G.pushCtx (F.pushCtx Γ) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [TheoryMap.pushCtx_getElem]
  have hi : i < Γ.length := by simpa using h1
  have hok : Γ[i].ty.ArityOk F.dom :=
    ((Context.wellFormed_iff F.dom Γ).mp hΓ |>.2 i hi).arityOk hdom.hasUniqueNames
  rw [TheoryMap.pushType_comp hdom hmatch hF hG hok]

/-! ### Preservation of Typing, Derivability, and Validity Under Composition -/

private theorem substOfArgs_derivesEq {T : GAT} {Γ : Context} {ctx : Context}
    {args₁ args₂ : List TermExpr} (hlen : args₁.length = args₂.length)
    (hargs : ∀ (i : Nat) (hi : i < args₁.length),
      DerivesEq T Γ args₁[i] (args₂[i]'(hlen ▸ hi))) (x : String) :
    DerivesEq T Γ (substOfArgs ctx args₁ x) (substOfArgs ctx args₂ x) := by
  induction ctx generalizing args₁ args₂ with
  | nil => simp only [substOfArgs_nil_left]; exact DerivesEq.refl _
  | cons e es ih =>
    cases args₁ with
    | nil =>
      cases args₂ with
      | nil => simp only [substOfArgs_nil_right]; exact DerivesEq.refl _
      | cons _ _ => simp at hlen
    | cons a₁ as₁ =>
      cases args₂ with
      | nil => simp at hlen
      | cons a₂ as₂ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [substOfArgs_cons]
        split_ifs
        · exact hargs 0 (Nat.zero_lt_succ _)
        · exact ih hlen (fun i hi ↦ hargs (i + 1) (Nat.succ_lt_succ hi))

/-- Fundamental soundness of GAT morphism pushforward (`main.tex:795-797`, `main.tex:896-905`):
pushing forward along any valid `TheoryMap` preserves both dependent typing `HasType` and
equational derivability `DerivesEq`. -/
theorem TheoryMap.IsValid.push_hasType_and_derivesEq {I : TheoryMap}
    (hdom : I.dom.WellFormed) (hcodom : I.codom.WellFormed) (hI : I.IsValid)
    {Γ : Context} :
    (∀ {t : TermExpr} {A : TypeExpr},
      HasType I.dom Γ t A →
        HasType I.codom (I.pushCtx Γ) (I.pushTerm t) (I.pushType A)) ∧
    (∀ {t₁ t₂ : TermExpr},
      DerivesEq I.dom Γ t₁ t₂ →
        DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm t₁) (I.pushTerm t₂)) := by
  have hws : I.IsWellScoped := hI.1.1
  have hwt := hI.1.2
  have hpeq := hI.2
  have hvar : ∀ {x : String} {A : TypeExpr}, Γ.lookup x = some A →
      HasType I.codom (I.pushCtx Γ) (I.pushTerm (.var x)) (I.pushType A) := by
    intro x A hlook
    rw [TheoryMap.pushTerm_var]
    exact HasType.var (by rw [TheoryMap.pushCtx_lookup, hlook]; rfl)
  have happ : ∀ {f : String} {td : TermDecl} {args : List TermExpr}
      (hfind : I.dom.findTermDecl f = some td) (hlen : args.length = td.ctx.length),
      (∀ (i : Nat) (hi : i < td.ctx.length),
        HasType I.codom (I.pushCtx Γ) (I.pushTerm (args[i]'(hlen.symm ▸ hi)))
          (I.pushType (td.ctx[i].ty.subst (substOfArgs td.ctx args)))) →
      HasType I.codom (I.pushCtx Γ) (I.pushTerm (.app f args))
        (I.pushType (td.retTy.subst (substOfArgs td.ctx args))) := by
    intro f td args hfind hlen ih
    have hmem : td ∈ I.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have hwf_ctx := hdom.termDecl_ctx hmem
    have hnodup : td.ctx.names.Nodup := (Context.wellFormed_iff I.dom td.ctx).mp hwf_ctx |>.1
    have hret_ws := hdom.termDecl_retTy hmem
    have hret_ok : td.retTy.ArityOk I.dom := hret_ws.arityOk hdom.hasUniqueNames
    have hret_vars : ∀ x ∈ td.retTy.vars, x ∈ td.ctx.names :=
      (TypeExpr.wellScoped_iff I.dom td.ctx.names td.retTy).mp hret_ws |>.2.2
    let σ : String → TermExpr := substOfArgs td.ctx (args.map I.pushTerm)
    have hσ_eq : ∀ {A : TypeExpr}, A.ArityOk I.dom → (∀ x ∈ A.vars, x ∈ td.ctx.names) →
        (I.pushType A).subst σ = I.pushType (A.subst (substOfArgs td.ctx args)) := by
      intro A hAok hAvars
      rw [I.pushType_subst hws _ hAok]
      apply TypeExpr.subst_congr
      intro x hx
      have hxA : x ∈ A.vars := I.vars_pushType_subset hws hAok x hx
      have hxctx : x ∈ td.ctx.names := hAvars x hxA
      rcases List.mem_map.mp hxctx with ⟨e, he, rfl⟩
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      dsimp only [σ]
      rw [substOfArgs_getElem hnodup (by simp [hlen]) j hj,
        substOfArgs_getElem hnodup hlen j hj]
      simp
    have hht : HasType I.codom (I.pushCtx td.ctx) (I.termMap f) (I.pushType td.retTy) := by
      rw [← hname]; exact hwt td hmem
    have hsubst := HasType.subst hcodom (Γ := I.pushCtx Γ) (by simpa using hnodup)
      (σ := σ) (fun i hi ↦ ?_) hht
    · rw [TheoryMap.pushTerm_app, hfind]
      rwa [hσ_eq hret_ok hret_vars] at hsubst
    · have hi' : i < td.ctx.length := by simpa using hi
      have hty_ws := (Context.wellFormed_iff I.dom td.ctx).mp hwf_ctx |>.2 i hi'
      have hty_ok : td.ctx[i].ty.ArityOk I.dom := hty_ws.arityOk hdom.hasUniqueNames
      have hty_vars : ∀ x ∈ td.ctx[i].ty.vars, x ∈ td.ctx.names := by
        intro x hx
        have htake := (TypeExpr.wellScoped_iff _ _ _).mp hty_ws |>.2.2 x hx
        rcases List.mem_map.mp htake with ⟨e, he, rfl⟩
        exact List.mem_map.mpr ⟨e, List.mem_of_mem_take he, rfl⟩
      simp only [TheoryMap.pushCtx_getElem]
      rw [hσ_eq hty_ok hty_vars]
      have harg : σ td.ctx[i].name = I.pushTerm (args[i]'(hlen.symm ▸ hi')) := by
        dsimp only [σ]
        rw [substOfArgs_getElem hnodup (by simp [hlen]) i hi']
        simp
      rw [harg]
      exact ih i hi'
  have hconv : ∀ {t : TermExpr} {head : String} {args₁ args₂ : List TermExpr}
      (hlen : args₁.length = args₂.length),
      HasType I.codom (I.pushCtx Γ) (I.pushTerm t) (I.pushType ⟨head, args₁⟩) →
      (∀ (i : Nat) (hi : i < args₁.length),
        DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm args₁[i])
          (I.pushTerm (args₂[i]'(hlen ▸ hi)))) →
      HasType I.codom (I.pushCtx Γ) (I.pushTerm t) (I.pushType ⟨head, args₂⟩) := by
    intro t head args₁ args₂ hlen ih_t ih_eq
    simp only [TheoryMap.pushType_eq] at ih_t ⊢
    cases hfind : I.dom.findTypeDecl head with
    | none =>
      simp only [hfind] at ih_t ⊢
      refine HasType.conv ih_t (by simp [hlen]) (fun i hi ↦ ?_)
      have hi' : i < args₁.length := by simpa using hi
      simpa only [List.getElem_map] using ih_eq i hi'
    | some td =>
      simp only [hfind] at ih_t ⊢
      cases hty : I.typeMap head with
      | mk hd bargs =>
        rw [hty] at ih_t
        simp only [TypeExpr.subst_mk] at ih_t ⊢
        refine HasType.conv ih_t (by simp) (fun i hi ↦ ?_)
        have hi' : i < bargs.length := by simpa using hi
        simp only [List.getElem_map]
        refine derivesEq_subst_congr bargs[i] (fun x _ ↦ ?_)
        refine substOfArgs_derivesEq (by simp [hlen]) (fun j hj ↦ ?_) x
        have hj' : j < args₁.length := by simpa using hj
        simpa only [List.getElem_map] using ih_eq j hj'
  have hcongr : ∀ {f : String} {args₁ args₂ : List TermExpr}
      (hlen : args₁.length = args₂.length),
      (∀ (i : Nat) (hi : i < args₁.length),
        DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm args₁[i])
          (I.pushTerm (args₂[i]'(hlen ▸ hi)))) →
      DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm (.app f args₁)) (I.pushTerm (.app f args₂)) := by
    intro f args₁ args₂ hlen ih
    simp only [TheoryMap.pushTerm_app]
    cases hfind : I.dom.findTermDecl f with
    | none =>
      refine DerivesEq.congr (by simp [hlen]) (fun i hi ↦ ?_)
      have hi' : i < args₁.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi'
    | some td =>
      refine derivesEq_subst_congr (I.termMap f) (fun x _ ↦ ?_)
      refine substOfArgs_derivesEq (by simp [hlen]) (fun j hj ↦ ?_) x
      have hj' : j < args₁.length := by simpa using hj
      simpa only [List.getElem_map] using ih j hj'
  have hax : ∀ {eqd : EqDecl} (hmem : eqd ∈ I.dom.eqDecls) (σ : String → TermExpr),
      (∀ (i : Nat) (hi : i < eqd.ctx.length),
        HasType I.codom (I.pushCtx Γ) (I.pushTerm (σ eqd.ctx[i].name))
          (I.pushType (eqd.ctx[i].ty.subst σ))) →
      DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm (eqd.lhs.subst σ))
        (I.pushTerm (eqd.rhs.subst σ)) := by
    intro eqd hmem σ ih
    have heqd := (GAT.wellFormed_iff I.dom).mp hdom |>.2.2.2 eqd hmem
    have hnodup : eqd.ctx.names.Nodup := (Context.wellFormed_iff I.dom eqd.ctx).mp heqd.1 |>.1
    have hlhs_ok : eqd.lhs.ArityOk I.dom := heqd.2.2.2.2.1.arityOk
    have hrhs_ok : eqd.rhs.ArityOk I.dom := heqd.2.2.2.2.2.arityOk
    rw [I.pushTerm_subst hws σ hlhs_ok, I.pushTerm_subst hws σ hrhs_ok]
    refine DerivesEq.subst hcodom (by simpa using hnodup) (fun i hi ↦ ?_) (hpeq eqd hmem)
    have hi' : i < eqd.ctx.length := by simpa using hi
    have hty_ok : eqd.ctx[i].ty.ArityOk I.dom :=
      ((Context.wellFormed_iff I.dom eqd.ctx).mp heqd.1 |>.2 i hi').arityOk hdom.hasUniqueNames
    simp only [TheoryMap.pushCtx_getElem]
    rw [← I.pushType_subst hws σ hty_ok]
    exact ih i hi'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact @HasType.rec I.dom Γ
      (fun t A _ ↦ HasType I.codom (I.pushCtx Γ) (I.pushTerm t) (I.pushType A))
      (fun t₁ t₂ _ ↦ DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm t₁) (I.pushTerm t₂))
      (fun hlook ↦ hvar hlook)
      (fun hfind hlen _ ih ↦ happ hfind hlen ih)
      (fun _ hlen _ ih_t ih_eq ↦ hconv hlen ih_t ih_eq)
      (fun t ↦ DerivesEq.refl (I.pushTerm t))
      (fun _ ih ↦ DerivesEq.symm ih)
      (fun _ _ ih₁ ih₂ ↦ DerivesEq.trans ih₁ ih₂)
      (fun hlen _ ih ↦ hcongr hlen ih)
      (fun hmem σ _ ih ↦ hax hmem σ ih)
      _ _ h
  · exact @DerivesEq.rec I.dom Γ
      (fun t A _ ↦ HasType I.codom (I.pushCtx Γ) (I.pushTerm t) (I.pushType A))
      (fun t₁ t₂ _ ↦ DerivesEq I.codom (I.pushCtx Γ) (I.pushTerm t₁) (I.pushTerm t₂))
      (fun hlook ↦ hvar hlook)
      (fun hfind hlen _ ih ↦ happ hfind hlen ih)
      (fun _ hlen _ ih_t ih_eq ↦ hconv hlen ih_t ih_eq)
      (fun t ↦ DerivesEq.refl (I.pushTerm t))
      (fun _ ih ↦ DerivesEq.symm ih)
      (fun _ _ ih₁ ih₂ ↦ DerivesEq.trans ih₁ ih₂)
      (fun hlen _ ih ↦ hcongr hlen ih)
      (fun hmem σ _ ih ↦ hax hmem σ ih)
      _ _ h

/-- Composition of valid `TheoryMap`s is valid (`main.tex:999-1006`). -/
theorem TheoryMap.IsValid.comp {F G : TheoryMap}
    (hdom : F.dom.WellFormed) (hmid : G.dom.WellFormed) (hcodom : G.codom.WellFormed)
    (hmatch : F.codom = G.dom) (hF : F.IsValid) (hG : G.IsValid) :
    (F.comp G).IsValid := by
  have hFws := hF.1.1
  have hGws := hG.1.1
  have hws : (F.comp G).IsWellScoped := by
    refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
    · have h1 := hFws.1 td hmem
      have hok : (F.typeMap td.name).ArityOk G.dom := hmatch ▸ h1.2
      exact ⟨fun x hx ↦ h1.1 x (G.vars_pushType_subset hGws hok x hx),
        G.pushType_arityOk hGws hok⟩
    · have h2 := hFws.2 td hmem
      have hok : (F.termMap td.name).ArityOk G.dom := hmatch ▸ h2.2
      exact ⟨fun x hx ↦ h2.1 x (G.vars_pushTerm_subset hGws hok x hx),
        G.pushTerm_arityOk hGws hok⟩
  have hwt : (F.comp G).IsWellTyped := by
    refine ⟨hws, fun td hmem ↦ ?_⟩
    have htd := hF.1.2 td hmem
    have hctx := hdom.termDecl_ctx hmem
    have hret_ok : td.retTy.ArityOk F.dom :=
      (hdom.termDecl_retTy hmem).arityOk hdom.hasUniqueNames
    rw [TheoryMap.pushCtx_comp hdom hmatch hFws hGws hctx,
      TheoryMap.pushType_comp hdom hmatch hFws hGws hret_ok]
    have htd' : HasType G.dom (F.pushCtx td.ctx) (F.termMap td.name) (F.pushType td.retTy) :=
      hmatch ▸ htd
    exact (hG.push_hasType_and_derivesEq hmid hcodom).1 htd'
  have hpeq : (F.comp G).PreservesEq := by
    intro eqd hmem
    have heqd := (GAT.wellFormed_iff F.dom).mp hdom |>.2.2.2 eqd hmem
    have hlhs_ok : eqd.lhs.ArityOk F.dom := heqd.2.2.2.2.1.arityOk
    have hrhs_ok : eqd.rhs.ArityOk F.dom := heqd.2.2.2.2.2.arityOk
    rw [TheoryMap.pushCtx_comp hdom hmatch hFws hGws heqd.1,
      TheoryMap.pushTerm_comp hdom hmatch hFws hGws hlhs_ok,
      TheoryMap.pushTerm_comp hdom hmatch hFws hGws hrhs_ok]
    have hpe : DerivesEq G.dom (F.pushCtx eqd.ctx) (F.pushTerm eqd.lhs) (F.pushTerm eqd.rhs) :=
      hmatch ▸ hF.2 eqd hmem
    exact (hG.push_hasType_and_derivesEq hmid hcodom).2 hpe
  exact ⟨hwt, hpeq⟩

/-! ### Decidable Validity Checkers for `Id`, `Incl`, and `Simple` (§4.3, `main.tex:1033-1059`) -/

/-- Check that `InclTheoryMap` is a literal inclusion of declarations (`main.tex:1034-1036`). -/
@[expose] def InclTheoryMap.checkValid (I : InclTheoryMap) : Bool :=
  I.dom.typeDecls.all (fun d ↦ I.codom.typeDecls.contains d) &&
  I.dom.termDecls.all (fun d ↦ I.codom.termDecls.contains d) &&
  I.dom.eqDecls.all (fun d ↦ I.codom.eqDecls.contains d)

/-- Characterization of `InclTheoryMap.checkValid = true` as declaration-list inclusion. -/
theorem InclTheoryMap.checkValid_eq_true_iff (I : InclTheoryMap) :
    I.checkValid = true ↔
      (∀ d ∈ I.dom.typeDecls, d ∈ I.codom.typeDecls) ∧
      (∀ d ∈ I.dom.termDecls, d ∈ I.codom.termDecls) ∧
      (∀ e ∈ I.dom.eqDecls, e ∈ I.codom.eqDecls) := by
  simp [InclTheoryMap.checkValid, Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- Check that a `SimpleTheoryMap` is structurally well-typed up to variable renaming
(`main.tex:1036-1055`). -/
@[expose] def SimpleTheoryMap.checkWellTyped (I : SimpleTheoryMap) : Bool :=
  let M := I.toTheoryMap
  I.dom.typeDecls.all (fun td ↦
    match I.codom.findTypeDecl (I.typeMap td.name) with
    | some td' => td'.ctx.length == td.ctx.length
    | none => false) &&
  I.dom.termDecls.all (fun td ↦
    match I.codom.findTermDecl (I.termMap td.name) with
    | some td' =>
      let ren := substOfArgs td'.ctx (td.ctx.map (fun e ↦ .var e.name))
      (td'.ctx.length == td.ctx.length) &&
      (td'.ctx.zip (M.pushCtx td.ctx)).all (fun p ↦ p.1.ty.subst ren == p.2.ty) &&
      (td'.retTy.subst ren == M.pushType td.retTy)
    | none => false)

/-- Characterization of `SimpleTheoryMap.checkWellTyped = true`. -/
theorem SimpleTheoryMap.checkWellTyped_eq_true_iff (I : SimpleTheoryMap) :
    I.checkWellTyped = true ↔
      (∀ td ∈ I.dom.typeDecls, ∃ td', I.codom.findTypeDecl (I.typeMap td.name) = some td' ∧
        td'.ctx.length = td.ctx.length) ∧
      (∀ td ∈ I.dom.termDecls, ∃ td', I.codom.findTermDecl (I.termMap td.name) = some td' ∧
        let ren := substOfArgs td'.ctx (td.ctx.map (fun e ↦ .var e.name))
        td'.ctx.length = td.ctx.length ∧
        (∀ p ∈ td'.ctx.zip (I.toTheoryMap.pushCtx td.ctx), p.1.ty.subst ren = p.2.ty) ∧
        td'.retTy.subst ren = I.toTheoryMap.pushType td.retTy) := by
  simp only [SimpleTheoryMap.checkWellTyped, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hty, htm⟩
    refine ⟨fun td hd ↦ ?_, fun td hd ↦ ?_⟩
    · have h := hty td hd
      cases hf : I.codom.findTypeDecl (I.typeMap td.name) with
      | none => simp [hf] at h
      | some td' => exact ⟨td', rfl, by simpa [hf] using h⟩
    · have h := htm td hd
      cases hf : I.codom.findTermDecl (I.termMap td.name) with
      | none => simp [hf] at h
      | some td' =>
        simp only [hf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
        exact ⟨td', rfl, h.1.1, h.1.2, h.2⟩
  · rintro ⟨hty, htm⟩
    refine ⟨fun td hd ↦ ?_, fun td hd ↦ ?_⟩
    · rcases hty td hd with ⟨td', hf, hlen⟩; simp [hf, hlen]
    · rcases htm td hd with ⟨td', hf, hlen, hzip, hret⟩
      simp only [hf, hlen, hret, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, true_and, and_true]
      exact fun p hp ↦ hzip p hp

/-- Decidable check that a `SimpleTheoryMap` is well-typed and maps every domain axiom
syntactically (up to variable renaming) to a codomain axiom (`main.tex:1036-1055`). -/
@[expose] def SimpleTheoryMap.checkValid (I : SimpleTheoryMap) : Bool :=
  let M := I.toTheoryMap
  I.checkWellTyped &&
  I.dom.eqDecls.all (fun eqd ↦
    I.codom.eqDecls.any (fun eqd' ↦
      let ren := substOfArgs eqd'.ctx (eqd.ctx.map (fun e ↦ .var e.name))
      (eqd'.ctx.length == eqd.ctx.length) &&
      (eqd'.ctx.zip (M.pushCtx eqd.ctx)).all (fun p ↦ p.1.ty.subst ren == p.2.ty) &&
      (eqd'.lhs.subst ren == M.pushTerm eqd.lhs) &&
      (eqd'.rhs.subst ren == M.pushTerm eqd.rhs)))

/-- Characterization of `SimpleTheoryMap.checkValid = true`. -/
theorem SimpleTheoryMap.checkValid_eq_true_iff (I : SimpleTheoryMap) :
    I.checkValid = true ↔
      I.checkWellTyped = true ∧
      ∀ eqd ∈ I.dom.eqDecls, ∃ eqd' ∈ I.codom.eqDecls,
        let ren := substOfArgs eqd'.ctx (eqd.ctx.map (fun e ↦ .var e.name))
        eqd'.ctx.length = eqd.ctx.length ∧
        (∀ p ∈ eqd'.ctx.zip (I.toTheoryMap.pushCtx eqd.ctx), p.1.ty.subst ren = p.2.ty) ∧
        eqd'.lhs.subst ren = I.toTheoryMap.pushTerm eqd.lhs ∧
        eqd'.rhs.subst ren = I.toTheoryMap.pushTerm eqd.rhs := by
  simp [SimpleTheoryMap.checkValid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq, and_assoc]

/-- Soundness of `SimpleTheoryMap.checkWellTyped` (`main.tex:1036-1055`). -/
theorem SimpleTheoryMap.checkWellTyped_sound {I : SimpleTheoryMap}
    (hdom : I.dom.WellFormed)
    (hcheck : I.checkWellTyped = true) :
    I.toTheoryMap.IsWellTyped := by
  rcases (SimpleTheoryMap.checkWellTyped_eq_true_iff I).mp hcheck with ⟨hty_chk, htm_chk⟩
  have hws : I.toTheoryMap.IsWellScoped := by
    refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
    · have hfind_dom := GAT.findTypeDecl_eq_some_of_mem hdom.hasUniqueNames hmem
      rcases hty_chk td hmem with ⟨td', hfind_cod, hlen⟩
      simp only [SimpleTheoryMap.toTheoryMap_typeMap, hfind_dom]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [TypeExpr.vars_mk, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨_, ⟨e, he, rfl⟩, hxe⟩
        simp only [TermExpr.vars_var, List.mem_singleton] at hxe
        exact hxe ▸ List.mem_map.mpr ⟨e, he, rfl⟩
      · rw [TypeExpr.arityOk_iff]
        refine ⟨⟨td', hfind_cod, by simp [hlen]⟩, fun a ha ↦ ?_⟩
        rcases List.mem_map.mp ha with ⟨e, _, rfl⟩
        exact TermExpr.arityOk_var _ _
    · have hfind_dom := GAT.findTermDecl_eq_some_of_mem hdom.hasUniqueNames hmem
      rcases htm_chk td hmem with ⟨td', hfind_cod, hlen, _, _⟩
      simp only [SimpleTheoryMap.toTheoryMap_termMap, hfind_dom]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [TermExpr.vars_app, List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨_, ⟨e, he, rfl⟩, hxe⟩
        simp only [TermExpr.vars_var, List.mem_singleton] at hxe
        exact hxe ▸ List.mem_map.mpr ⟨e, he, rfl⟩
      · rw [TermExpr.arityOk_app_iff]
        refine ⟨⟨td', hfind_cod, by simp [hlen]⟩, fun a ha ↦ ?_⟩
        rcases List.mem_map.mp ha with ⟨e, _, rfl⟩
        exact TermExpr.arityOk_var _ _
  refine ⟨hws, fun td hmem ↦ ?_⟩
  have hfind_dom := GAT.findTermDecl_eq_some_of_mem hdom.hasUniqueNames hmem
  have hnodup_dom : td.ctx.names.Nodup :=
    (Context.wellFormed_iff I.dom td.ctx).mp (hdom.termDecl_ctx hmem) |>.1
  rcases htm_chk td hmem with ⟨td', hfind_cod, hlen, hzip, hret⟩
  have htm_eq : I.toTheoryMap.termMap td.name =
      .app (I.termMap td.name) (td.ctx.map (fun e ↦ .var e.name)) := by
    simp [hfind_dom]
  rw [htm_eq, ← hret]
  refine HasType.app hfind_cod (by simp [hlen]) (fun i hi ↦ ?_)
  have hi_dom : i < td.ctx.length := hlen ▸ hi
  have hmem_zip : (td'.ctx[i], (I.toTheoryMap.pushCtx td.ctx)[i]'(by simp [hi_dom])) ∈
      td'.ctx.zip (I.toTheoryMap.pushCtx td.ctx) :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi_dom], by simp⟩
  rw [hzip _ hmem_zip]
  simp only [List.getElem_map]
  have hlook := Context.lookup_getElem (Γ := I.toTheoryMap.pushCtx td.ctx)
    (by simpa using hnodup_dom) i (by simp [hi_dom])
  simp only [TheoryMap.pushCtx_getElem] at hlook ⊢
  exact HasType.var hlook

/-- Soundness of `SimpleTheoryMap.checkValid` (`main.tex:1036-1055`). -/
theorem SimpleTheoryMap.checkValid_sound {I : SimpleTheoryMap}
    (hdom : I.dom.WellFormed) (hcodom : I.codom.WellFormed)
    (hcheck : I.checkValid = true) :
    I.toTheoryMap.IsValid := by
  rcases (SimpleTheoryMap.checkValid_eq_true_iff I).mp hcheck with ⟨hwt, heqs⟩
  refine ⟨I.checkWellTyped_sound hdom hwt, fun eqd hmem ↦ ?_⟩
  have hnodup_dom : eqd.ctx.names.Nodup :=
    (Context.wellFormed_iff I.dom eqd.ctx).mp (hdom.eqDecl_ctx hmem) |>.1
  rcases heqs eqd hmem with ⟨eqd', hmem', hlen, hzip, hlhs, hrhs⟩
  have hnodup_cod : eqd'.ctx.names.Nodup :=
    (Context.wellFormed_iff I.codom eqd'.ctx).mp (hcodom.eqDecl_ctx hmem') |>.1
  rw [← hlhs, ← hrhs]
  refine DerivesEq.ax hmem'
    (substOfArgs eqd'.ctx (eqd.ctx.map (fun e ↦ .var e.name))) (fun i hi ↦ ?_)
  have hi_dom : i < eqd.ctx.length := hlen ▸ hi
  have hmem_zip : (eqd'.ctx[i], (I.toTheoryMap.pushCtx eqd.ctx)[i]'(by simp [hi_dom])) ∈
      eqd'.ctx.zip (I.toTheoryMap.pushCtx eqd.ctx) :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi_dom], by simp⟩
  rw [substOfArgs_getElem hnodup_cod (by simp [hlen]) i hi, hzip _ hmem_zip]
  simp only [List.getElem_map]
  have hlook := Context.lookup_getElem (Γ := I.toTheoryMap.pushCtx eqd.ctx)
    (by simpa using hnodup_dom) i (by simp [hi_dom])
  simp only [TheoryMap.pushCtx_getElem] at hlook ⊢
  exact HasType.var hlook

/-- Soundness of `InclTheoryMap.checkValid` (`main.tex:1034-1036`): any literal inclusion of
declarations between well-formed GATs yields a valid `TheoryMap`. -/
theorem InclTheoryMap.checkValid_sound {I : InclTheoryMap}
    (hdom : I.dom.WellFormed) (hcodom : I.codom.WellFormed)
    (hcheck : I.checkValid = true) :
    I.toTheoryMap.IsValid := by
  simp only [InclTheoryMap.checkValid, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at hcheck
  rcases hcheck with ⟨⟨hty_sub, htm_sub⟩, heq_sub⟩
  have hpushTerm_eq : ∀ t, t.ArityOk I.dom → I.toTheoryMap.pushTerm t = t := by
    intro t hok
    have h1 := IdTheoryMap.pushTerm_eq hdom hok
    have h2 : (IdTheoryMap.mk I.dom).toTheoryMap.pushTerm t = I.toTheoryMap.pushTerm t :=
      TheoryMap.pushTerm_congr (I := (IdTheoryMap.mk I.dom).toTheoryMap) (J := I.toTheoryMap)
        rfl (fun _ _ ↦ rfl) hok
    exact h2.symm.trans h1
  have hpushType_eq : ∀ A, A.ArityOk I.dom → I.toTheoryMap.pushType A = A := by
    intro A hok
    have h1 := IdTheoryMap.pushType_eq hdom hok
    have h2 : (IdTheoryMap.mk I.dom).toTheoryMap.pushType A = I.toTheoryMap.pushType A :=
      TheoryMap.pushType_congr (I := (IdTheoryMap.mk I.dom).toTheoryMap) (J := I.toTheoryMap)
        rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hok
    exact h2.symm.trans h1
  have hpushCtx_eq : ∀ Γ, Γ.WellFormed I.dom → I.toTheoryMap.pushCtx Γ = Γ := by
    intro Γ hΓ
    have h1 := IdTheoryMap.pushCtx_eq hdom hΓ
    have h2 : (IdTheoryMap.mk I.dom).toTheoryMap.pushCtx Γ = I.toTheoryMap.pushCtx Γ := by
      apply List.ext_getElem (by simp)
      intro i h1i h2i
      simp only [TheoryMap.pushCtx_getElem]
      have hi : i < Γ.length := by simpa using h1i
      have hok := ((Context.wellFormed_iff I.dom Γ).mp hΓ |>.2 i hi).arityOk hdom.hasUniqueNames
      congr 1
      exact TheoryMap.pushType_congr (I := (IdTheoryMap.mk I.dom).toTheoryMap) (J := I.toTheoryMap)
        rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hok
    exact h2.symm.trans h1
  apply SimpleTheoryMap.checkValid_sound hdom hcodom
  simp only [SimpleTheoryMap.checkValid, SimpleTheoryMap.checkWellTyped, InclTheoryMap.toSimple,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, id_eq]
  refine ⟨⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩, fun eqd hmem ↦ ?_⟩
  · have hmem' := hty_sub td hmem
    have hfind' := GAT.findTypeDecl_eq_some_of_mem hcodom.hasUniqueNames hmem'
    simp [hfind']
  · have hmem' := htm_sub td hmem
    have hfind' := GAT.findTermDecl_eq_some_of_mem hcodom.hasUniqueNames hmem'
    have hsub : substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
      funext x; exact substOfArgs_generic td.ctx x
    have hctx_eq := hpushCtx_eq td.ctx (hdom.termDecl_ctx hmem)
    have hret_eq := hpushType_eq td.retTy ((hdom.termDecl_retTy hmem).arityOk hdom.hasUniqueNames)
    simp only [hfind', hsub, TypeExpr.subst_id, beq_self_eq_true, Bool.and_eq_true,
      List.all_eq_true, beq_iff_eq, true_and]
    refine ⟨?_, ?_⟩
    · intro p hp
      change p ∈ td.ctx.zip (I.toTheoryMap.pushCtx td.ctx) at hp
      rw [hctx_eq] at hp
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      simp
    · change td.retTy = I.toTheoryMap.pushType td.retTy
      exact hret_eq.symm
  · have hmem' := heq_sub eqd hmem
    have heqd := (GAT.wellFormed_iff I.dom).mp hdom |>.2.2.2 eqd hmem
    have hsub : substOfArgs eqd.ctx (eqd.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
      funext x; exact substOfArgs_generic eqd.ctx x
    have hctx_eq := hpushCtx_eq eqd.ctx heqd.1
    have hlhs_eq := hpushTerm_eq eqd.lhs heqd.2.2.2.2.1.arityOk
    have hrhs_eq := hpushTerm_eq eqd.rhs heqd.2.2.2.2.2.arityOk
    refine ⟨eqd, hmem', ?_⟩
    simp only [hsub, TypeExpr.subst_id, TermExpr.subst_id, beq_self_eq_true, beq_iff_eq, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      change p ∈ eqd.ctx.zip (I.toTheoryMap.pushCtx eqd.ctx) at hp
      rw [hctx_eq] at hp
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      simp
    · change eqd.lhs = I.toTheoryMap.pushTerm eqd.lhs
      exact hlhs_eq.symm
    · change eqd.rhs = I.toTheoryMap.pushTerm eqd.rhs
      exact hrhs_eq.symm

/-- Every `IdTheoryMap` on a well-formed GAT is valid (`main.tex:1002`, `main.tex:1033`). -/
theorem IdTheoryMap.isValid {T : GAT} (hT : T.WellFormed) :
    (IdTheoryMap.mk T).toTheoryMap.IsValid := by
  apply InclTheoryMap.checkValid_sound hT hT
  simp [InclTheoryMap.checkValid, IdTheoryMap.toIncl]

/-! ### Category `GAT` of Well-Formed GATs and Valid Morphisms (§4.1 & §4.3, `main.tex:868`) -/

/-- A well-formed generalized algebraic theory (object of the category `GAT`,
`main.tex:868`). -/
@[ext]
structure WellFormedGAT : Type where
  /-- Underlying GAT syntax. -/
  gat : GAT
  /-- Well-formedness proof. -/
  wf : gat.WellFormed

/-- A canonicalized valid morphism in the category `GAT` (`main.tex:867-868`).
Values outside declared domain constructors are normalized to `default`, making identity and
associativity laws hold by strict equality. -/
@[ext]
structure GATHom (A B : WellFormedGAT) : Type where
  /-- Assignment of domain type constructors to codomain type expressions. -/
  typeMap : String → TypeExpr
  /-- Assignment of domain term constructors to codomain term expressions. -/
  termMap : String → TermExpr
  /-- Validity (well-typedness and axiom preservation) of the underlying `TheoryMap`. -/
  valid : (TheoryMap.mk A.gat B.gat typeMap termMap).IsValid
  /-- Normalization outside declared domain type constructors. -/
  typeMap_outside : ∀ c, A.gat.findTypeDecl c = none → typeMap c = default
  /-- Normalization outside declared domain term constructors. -/
  termMap_outside : ∀ f, A.gat.findTermDecl f = none → termMap f = default

/-- Underlying `TheoryMap` of a `GATHom`. -/
@[expose] def GATHom.toTheoryMap {A B : WellFormedGAT} (F : GATHom A B) : TheoryMap :=
  ⟨A.gat, B.gat, F.typeMap, F.termMap⟩

@[simp] theorem GATHom.toTheoryMap_dom {A B : WellFormedGAT} (F : GATHom A B) :
    F.toTheoryMap.dom = A.gat := rfl
@[simp] theorem GATHom.toTheoryMap_typeMap {A B : WellFormedGAT} (F : GATHom A B) (c : String) :
    F.toTheoryMap.typeMap c = F.typeMap c := rfl
@[simp] theorem GATHom.toTheoryMap_termMap {A B : WellFormedGAT} (F : GATHom A B) (f : String) :
    F.toTheoryMap.termMap f = F.termMap f := rfl

/-- Canonicalize any valid `TheoryMap` into a `GATHom A B` by setting values outside declared
domain constructors to `default`. -/
def GATHom.ofValid {A B : WellFormedGAT} (I : TheoryMap)
    (hdom : I.dom = A.gat) (hcodom : I.codom = B.gat) (hvalid : I.IsValid) :
    GATHom A B where
  typeMap c := if (A.gat.findTypeDecl c).isSome then I.typeMap c else default
  termMap f := if (A.gat.findTermDecl f).isSome then I.termMap f else default
  valid := by
    let J : TheoryMap :=
      ⟨A.gat, B.gat,
        fun c ↦ if (A.gat.findTypeDecl c).isSome then I.typeMap c else default,
        fun f ↦ if (A.gat.findTermDecl f).isSome then I.termMap f else default⟩
    have htype_eq : ∀ td ∈ I.dom.typeDecls, I.typeMap td.name = J.typeMap td.name := by
      intro td hmem
      have hfind := GAT.findTypeDecl_eq_some_of_mem A.wf.hasUniqueNames (hdom ▸ hmem)
      simp [J, hfind]
    have hterm_eq : ∀ td ∈ I.dom.termDecls, I.termMap td.name = J.termMap td.name := by
      intro td hmem
      have hfind := GAT.findTermDecl_eq_some_of_mem A.wf.hasUniqueNames (hdom ▸ hmem)
      simp [J, hfind]
    have hpushCtx : ∀ Γ, Γ.WellFormed A.gat → J.pushCtx Γ = I.pushCtx Γ := by
      intro Γ hΓ
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [TheoryMap.pushCtx_getElem]
      have hi : i < Γ.length := by simpa using h1
      have hok := ((Context.wellFormed_iff A.gat Γ).mp hΓ |>.2 i hi).arityOk A.wf.hasUniqueNames
      congr 1
      exact (TheoryMap.pushType_congr hdom htype_eq hterm_eq (hdom.symm ▸ hok)).symm
    have hws : J.IsWellScoped := by
      refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
      · have hmemI : td ∈ I.dom.typeDecls := hdom.symm ▸ hmem
        rw [← htype_eq td hmemI]
        have h1 := hvalid.1.1.1 td hmemI
        exact ⟨h1.1, by simpa [J, ← hcodom] using h1.2⟩
      · have hmemI : td ∈ I.dom.termDecls := hdom.symm ▸ hmem
        rw [← hterm_eq td hmemI]
        have h2 := hvalid.1.1.2 td hmemI
        exact ⟨h2.1, by simpa [J, ← hcodom] using h2.2⟩
    refine ⟨⟨hws, fun td hmem ↦ ?_⟩, fun eqd hmem ↦ ?_⟩
    · have hmemI : td ∈ I.dom.termDecls := hdom.symm ▸ hmem
      have hret_ok := (A.wf.termDecl_retTy hmem).arityOk A.wf.hasUniqueNames
      rw [← hterm_eq td hmemI, hpushCtx td.ctx (A.wf.termDecl_ctx hmem),
        ← TheoryMap.pushType_congr hdom htype_eq hterm_eq (hdom.symm ▸ hret_ok)]
      exact hcodom ▸ hvalid.1.2 td hmemI
    · have hmemI : eqd ∈ I.dom.eqDecls := hdom.symm ▸ hmem
      have heqd := (GAT.wellFormed_iff A.gat).mp A.wf |>.2.2.2 eqd hmem
      rw [hpushCtx eqd.ctx heqd.1,
        ← TheoryMap.pushTerm_congr hdom hterm_eq (hdom.symm ▸ heqd.2.2.2.2.1.arityOk),
        ← TheoryMap.pushTerm_congr hdom hterm_eq (hdom.symm ▸ heqd.2.2.2.2.2.arityOk)]
      exact hcodom ▸ hvalid.2 eqd hmemI
  typeMap_outside c hc := by simp [hc]
  termMap_outside f hf := by simp [hf]

@[simp]
theorem GATHom.ofValid_typeMap {A B : WellFormedGAT} (I : TheoryMap)
    (hdom : I.dom = A.gat) (hcodom : I.codom = B.gat) (hvalid : I.IsValid) (c : String) :
    (GATHom.ofValid (A := A) (B := B) I hdom hcodom hvalid).typeMap c =
      if (A.gat.findTypeDecl c).isSome then I.typeMap c else default := by
  simp [GATHom.ofValid]

@[simp]
theorem GATHom.ofValid_termMap {A B : WellFormedGAT} (I : TheoryMap)
    (hdom : I.dom = A.gat) (hcodom : I.codom = B.gat) (hvalid : I.IsValid) (f : String) :
    (GATHom.ofValid (A := A) (B := B) I hdom hcodom hvalid).termMap f =
      if (A.gat.findTermDecl f).isSome then I.termMap f else default := by
  simp [GATHom.ofValid]

/-- The category `GAT` of well-formed generalized algebraic theories and valid theory morphisms
(`main.tex:868`, `main.tex:999-1006`). -/
instance instCategoryWellFormedGAT : SmallCategory WellFormedGAT where
  Hom A B := GATHom A B
  id A := GATHom.ofValid (IdTheoryMap.mk A.gat).toTheoryMap rfl rfl (IdTheoryMap.isValid A.wf)
  comp {A B C} F G :=
    GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl
      (F.valid.comp A.wf B.wf C.wf rfl G.valid)
  id_comp {A B} F := by
    apply GATHom.ext
    · funext c
      change (if (A.gat.findTypeDecl c).isSome then _ else default) = F.typeMap c
      cases hfind : A.gat.findTypeDecl c with
      | none => simp [F.typeMap_outside c hfind]
      | some td =>
        simp only [Option.isSome_some, ↓reduceIte, TheoryMap.comp]
        have hsub : substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
          funext x; exact substOfArgs_generic td.ctx x
        have hmap : td.ctx.map (F.toTheoryMap.pushTerm ∘ fun e ↦ TermExpr.var e.name) =
            td.ctx.map (fun e ↦ TermExpr.var e.name) := by
          apply List.map_congr_left; intro e _; simp
        have hid : (GATHom.ofValid (IdTheoryMap.mk A.gat).toTheoryMap rfl rfl
            (IdTheoryMap.isValid A.wf)).toTheoryMap.typeMap c =
            ⟨c, td.ctx.map (fun e ↦ .var e.name)⟩ := by
          simp [GATHom.toTheoryMap, GATHom.ofValid, hfind, IdTheoryMap.toTheoryMap,
            IdTheoryMap.toIncl, InclTheoryMap.toSimple, SimpleTheoryMap.toTheoryMap]
        rw [hid, TheoryMap.pushType_eq, show F.toTheoryMap.dom = A.gat from rfl, hfind]
        dsimp only
        rw [List.map_map, hmap, hsub, TypeExpr.subst_id]
        rfl
    · funext f
      change (if (A.gat.findTermDecl f).isSome then _ else default) = F.termMap f
      cases hfind : A.gat.findTermDecl f with
      | none => simp [F.termMap_outside f hfind]
      | some td =>
        simp only [Option.isSome_some, ↓reduceIte, TheoryMap.comp]
        have hsub : substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
          funext x; exact substOfArgs_generic td.ctx x
        have hmap : td.ctx.map (F.toTheoryMap.pushTerm ∘ fun e ↦ TermExpr.var e.name) =
            td.ctx.map (fun e ↦ TermExpr.var e.name) := by
          apply List.map_congr_left; intro e _; simp
        have hid : (GATHom.ofValid (IdTheoryMap.mk A.gat).toTheoryMap rfl rfl
            (IdTheoryMap.isValid A.wf)).toTheoryMap.termMap f =
            .app f (td.ctx.map (fun e ↦ .var e.name)) := by
          simp [GATHom.toTheoryMap, GATHom.ofValid, hfind, IdTheoryMap.toTheoryMap,
            IdTheoryMap.toIncl, InclTheoryMap.toSimple, SimpleTheoryMap.toTheoryMap]
        rw [hid, TheoryMap.pushTerm_app, show F.toTheoryMap.dom = A.gat from rfl, hfind]
        dsimp only
        rw [List.map_map, hmap, hsub, TermExpr.subst_id]
        rfl
  comp_id {A B} F := by
    apply GATHom.ext
    · funext c
      change (if (A.gat.findTypeDecl c).isSome then _ else default) = F.typeMap c
      cases hfind : A.gat.findTypeDecl c with
      | none => simp [F.typeMap_outside c hfind]
      | some td =>
        have hmem : td ∈ A.gat.typeDecls := List.mem_of_find?_eq_some hfind
        have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfind
        have hok : (F.typeMap c).ArityOk B.gat := by rw [← hname]; exact (F.valid.1.1.1 td hmem).2
        simp only [Option.isSome_some, ↓reduceIte, TheoryMap.comp]
        have hcongr := TheoryMap.pushType_congr
          (I := (GATHom.ofValid (IdTheoryMap.mk B.gat).toTheoryMap rfl rfl
            (IdTheoryMap.isValid B.wf)).toTheoryMap)
          (J := (IdTheoryMap.mk B.gat).toTheoryMap)
          rfl
          (fun d hd ↦ by
            simp [GATHom.toTheoryMap, GATHom.ofValid,
              GAT.findTypeDecl_eq_some_of_mem B.wf.hasUniqueNames hd])
          (fun d hd ↦ by
            simp [GATHom.toTheoryMap, GATHom.ofValid,
              GAT.findTermDecl_eq_some_of_mem B.wf.hasUniqueNames hd])
          hok
        exact hcongr.trans (IdTheoryMap.pushType_eq B.wf hok)
    · funext f
      change (if (A.gat.findTermDecl f).isSome then _ else default) = F.termMap f
      cases hfind : A.gat.findTermDecl f with
      | none => simp [F.termMap_outside f hfind]
      | some td =>
        have hmem : td ∈ A.gat.termDecls := List.mem_of_find?_eq_some hfind
        have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
        have hok : (F.termMap f).ArityOk B.gat := by rw [← hname]; exact (F.valid.1.1.2 td hmem).2
        simp only [Option.isSome_some, ↓reduceIte, TheoryMap.comp]
        have hcongr := TheoryMap.pushTerm_congr
          (I := (GATHom.ofValid (IdTheoryMap.mk B.gat).toTheoryMap rfl rfl
            (IdTheoryMap.isValid B.wf)).toTheoryMap)
          (J := (IdTheoryMap.mk B.gat).toTheoryMap)
          rfl
          (fun d hd ↦ by
            simp [GATHom.toTheoryMap, GATHom.ofValid,
              GAT.findTermDecl_eq_some_of_mem B.wf.hasUniqueNames hd])
          hok
        exact hcongr.trans (IdTheoryMap.pushTerm_eq B.wf hok)
  assoc {A B C D} F G H := by
    apply GATHom.ext
    · funext c
      change (if (A.gat.findTypeDecl c).isSome then _ else default) =
        (if (A.gat.findTypeDecl c).isSome then _ else default)
      cases hfind : A.gat.findTypeDecl c with
      | none => simp
      | some td =>
        have hmem : td ∈ A.gat.typeDecls := List.mem_of_find?_eq_some hfind
        have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfind
        have hok : (F.typeMap c).ArityOk B.gat := by rw [← hname]; exact (F.valid.1.1.1 td hmem).2
        simp only [Option.isSome_some, ↓reduceIte]
        have hfg : (GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl
            (F.valid.comp A.wf B.wf C.wf rfl G.valid)).toTheoryMap.typeMap c =
            G.toTheoryMap.pushType (F.typeMap c) := by
          simp [GATHom.toTheoryMap, GATHom.ofValid, hfind, TheoryMap.comp]
        have hcongr := TheoryMap.pushType_congr
          (I := (GATHom.ofValid (G.toTheoryMap.comp H.toTheoryMap) rfl rfl
            (G.valid.comp B.wf C.wf D.wf rfl H.valid)).toTheoryMap)
          (J := G.toTheoryMap.comp H.toTheoryMap)
          rfl
          (fun d hd ↦ by
            simp [GATHom.toTheoryMap, GATHom.ofValid,
              GAT.findTypeDecl_eq_some_of_mem B.wf.hasUniqueNames hd])
          (fun d hd ↦ by
            simp [GATHom.toTheoryMap, GATHom.ofValid,
              GAT.findTermDecl_eq_some_of_mem B.wf.hasUniqueNames hd])
          hok
        change H.toTheoryMap.pushType
            ((GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl
              (F.valid.comp A.wf B.wf C.wf rfl G.valid)).toTheoryMap.typeMap c) =
          (GATHom.ofValid (G.toTheoryMap.comp H.toTheoryMap) rfl rfl
            (G.valid.comp B.wf C.wf D.wf rfl H.valid)).toTheoryMap.pushType (F.typeMap c)
        rw [hfg, hcongr]
        exact (TheoryMap.pushType_comp (F := G.toTheoryMap) (G := H.toTheoryMap)
          B.wf rfl G.valid.1.1 H.valid.1.1 hok).symm
    · funext f
      change (if (A.gat.findTermDecl f).isSome then _ else default) =
        (if (A.gat.findTermDecl f).isSome then _ else default)
      cases hfind : A.gat.findTermDecl f with
      | none => simp
      | some td =>
        have hmem : td ∈ A.gat.termDecls := List.mem_of_find?_eq_some hfind
        have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
        have hok : (F.termMap f).ArityOk B.gat := by rw [← hname]; exact (F.valid.1.1.2 td hmem).2
        simp only [Option.isSome_some, ↓reduceIte]
        have hfg : (GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl
            (F.valid.comp A.wf B.wf C.wf rfl G.valid)).toTheoryMap.termMap f =
            G.toTheoryMap.pushTerm (F.termMap f) := by
          simp [GATHom.toTheoryMap, GATHom.ofValid, hfind, TheoryMap.comp]
        have hcongr := TheoryMap.pushTerm_congr
          (I := (GATHom.ofValid (G.toTheoryMap.comp H.toTheoryMap) rfl rfl
            (G.valid.comp B.wf C.wf D.wf rfl H.valid)).toTheoryMap)
          (J := G.toTheoryMap.comp H.toTheoryMap)
          rfl
          (fun d hd ↦ by
            simp [GATHom.toTheoryMap, GATHom.ofValid,
              GAT.findTermDecl_eq_some_of_mem B.wf.hasUniqueNames hd])
          hok
        change H.toTheoryMap.pushTerm
            ((GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl
              (F.valid.comp A.wf B.wf C.wf rfl G.valid)).toTheoryMap.termMap f) =
          (GATHom.ofValid (G.toTheoryMap.comp H.toTheoryMap) rfl rfl
            (G.valid.comp B.wf C.wf D.wf rfl H.valid)).toTheoryMap.pushTerm (F.termMap f)
        rw [hfg, hcongr]
        exact (TheoryMap.pushTerm_comp (F := G.toTheoryMap) (G := H.toTheoryMap)
          B.wf rfl G.valid.1.1 H.valid.1.1 hok).symm

@[simp]
theorem GATHom.comp_typeMap {A B C : WellFormedGAT} (F : A ⟶ B) (G : B ⟶ C) (c : String) :
    (F ≫ G).typeMap c =
      if (A.gat.findTypeDecl c).isSome then G.toTheoryMap.pushType (F.typeMap c) else default := by
  change (GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl _).typeMap c = _
  simp [TheoryMap.comp, GATHom.toTheoryMap]

@[simp]
theorem GATHom.comp_termMap {A B C : WellFormedGAT} (F : A ⟶ B) (G : B ⟶ C) (f : String) :
    (F ≫ G).termMap f =
      if (A.gat.findTermDecl f).isSome then G.toTheoryMap.pushTerm (F.termMap f) else default := by
  change (GATHom.ofValid (F.toTheoryMap.comp G.toTheoryMap) rfl rfl _).termMap f = _
  simp [TheoryMap.comp, GATHom.toTheoryMap]

end Papers.arxiv_2404_04837
