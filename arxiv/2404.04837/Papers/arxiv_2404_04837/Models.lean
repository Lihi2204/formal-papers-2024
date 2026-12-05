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
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Semantics and Models of Generalized Algebraic Theories

This module formalizes Sections 2.2, 3.1, and 3.2 of Lynch, Brown, Fairbanks, and Patterson,
*GATlab: Modeling and Programming with Generalized Algebraic Theories* (`arXiv:2404.04837`,
`main.tex:485-756`).

We formalize:

* **General set-theoretic (indexed) models** `GATModel T` of any GAT `T`, together with the
  soundness theorem (`GATModel.sound`) proving that both dependent typing (`HasType`) and
  equational derivability (`DerivesEq`) are sound in every model (`main.tex:485-514`);
* **ML-module-style algebraic models** (`MonoidModel`), including multiple distinct models on
  the same carrier (`intPlusMonoid`, `intTimesMonoid` on `ℤ`), `stringMonoid`, and the
  parametric modular arithmetic model `modularPlusMonoid n` on `ZMod n` (`main.tex:546-651`);
* **Fibered vs. indexed dependent-type models of `ThCategory`** (`FiberedCategoryModel` and
  `IndexedCategoryModel`), the concrete `FinSet`/`FinFunction` fibered model, categorical
  equivalences with Mathlib `CategoryTheory.SmallCategory`, recovery of fibered models from
  indexed models (`toFibered`), strict non-bijectivity on overlapping hom-unions, and the
  Grothendieck equivalence `(B → Type u) ≌ Over B` (`main.tex:652-703`);
* **Parametric slice category model `SliceC`** (`SliceOb`, `sliceC`), proving it is a valid
  indexed model of `ThCategory` and establishing a canonical categorical equivalence with
  Mathlib's `CategoryTheory.Over` (`main.tex:704-756`).
-/

public section

namespace Papers.arxiv_2404_04837

open CategoryTheory

universe u

/-! ### General Set-Theoretic Semantics of GATs (§2.2) -/

/-- Evaluate a `TermExpr` in an environment `ρ` using an interpretation `termFun` of term
constructors (`main.tex:487-493`). -/
def evalTermRaw {Val : Type u} (termFun : String → List Val → Val)
    (ρ : String → Val) : TermExpr → Val
  | .var x => ρ x
  | .app f args => termFun f (args.map (evalTermRaw termFun ρ))

/-- Evaluate a `TypeExpr` as a membership predicate on `Val` in environment `ρ`
(`main.tex:487-493`). -/
def evalTypeRaw {Val : Type u} (typePred : String → List Val → Val → Prop)
    (termFun : String → List Val → Val) (ρ : String → Val) (A : TypeExpr) (v : Val) : Prop :=
  typePred A.head (A.args.map (evalTermRaw termFun ρ)) v

/-- An environment `ρ` satisfies a context `Γ` if every variable `x : ty` in `Γ` is mapped to
a value satisfying the interpreted type `ty` (`main.tex:487-493`). -/
def evalCtxRaw {Val : Type u} (typePred : String → List Val → Val → Prop)
    (termFun : String → List Val → Val) (Γ : Context) (ρ : String → Val) : Prop :=
  ∀ (i : Nat) (hi : i < Γ.length), evalTypeRaw typePred termFun ρ Γ[i].ty (ρ Γ[i].name)

@[simp]
theorem evalTermRaw_var {Val : Type u} (termFun : String → List Val → Val)
    (ρ : String → Val) (x : String) :
    evalTermRaw termFun ρ (.var x) = ρ x := by
  simp [evalTermRaw]

@[simp]
theorem evalTermRaw_app {Val : Type u} (termFun : String → List Val → Val)
    (ρ : String → Val) (f : String) (args : List TermExpr) :
    evalTermRaw termFun ρ (.app f args) = termFun f (args.map (evalTermRaw termFun ρ)) := by
  simp [evalTermRaw]

/-- Characterization of `evalTypeRaw`. -/
theorem evalTypeRaw_iff {Val : Type u} (typePred : String → List Val → Val → Prop)
    (termFun : String → List Val → Val) (ρ : String → Val) (A : TypeExpr) (v : Val) :
    evalTypeRaw typePred termFun ρ A v ↔
      typePred A.head (A.args.map (evalTermRaw termFun ρ)) v :=
  Iff.rfl

/-- Characterization of `evalCtxRaw`. -/
theorem evalCtxRaw_iff {Val : Type u} (typePred : String → List Val → Val → Prop)
    (termFun : String → List Val → Val) (Γ : Context) (ρ : String → Val) :
    evalCtxRaw typePred termFun Γ ρ ↔
      ∀ (i : Nat) (hi : i < Γ.length), evalTypeRaw typePred termFun ρ Γ[i].ty (ρ Γ[i].name) :=
  Iff.rfl

/-- Evaluation of a substituted term equals evaluation in the evaluated substitution
environment. -/
theorem evalTermRaw_subst {Val : Type u} (termFun : String → List Val → Val)
    (ρ : String → Val) (σ : String → TermExpr) (t : TermExpr) :
    evalTermRaw termFun ρ (t.subst σ) =
      evalTermRaw termFun (fun x ↦ evalTermRaw termFun ρ (σ x)) t := by
  refine TermExpr.ind
    (P := fun t ↦ evalTermRaw termFun ρ (t.subst σ) =
      evalTermRaw termFun (fun x ↦ evalTermRaw termFun ρ (σ x)) t) ?_ ?_ t
  · intro x; simp
  · intro f args ih
    simp only [TermExpr.subst_app, evalTermRaw_app, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha

/-- Evaluation of a substituted type equals evaluation in the evaluated substitution
environment. -/
theorem evalTypeRaw_subst {Val : Type u} (typePred : String → List Val → Val → Prop)
    (termFun : String → List Val → Val) (ρ : String → Val) (σ : String → TermExpr)
    (A : TypeExpr) (v : Val) :
    evalTypeRaw typePred termFun ρ (A.subst σ) v ↔
      evalTypeRaw typePred termFun (fun x ↦ evalTermRaw termFun ρ (σ x)) A v := by
  simp only [evalTypeRaw_iff, TypeExpr.subst_head, TypeExpr.subst_args, List.map_map]
  have hmap : A.args.map (evalTermRaw termFun ρ ∘ TermExpr.subst σ) =
      A.args.map (evalTermRaw termFun (fun x ↦ evalTermRaw termFun ρ (σ x))) := by
    apply List.map_congr_left
    intro a _
    exact evalTermRaw_subst termFun ρ σ a
  rw [hmap]

/-- Two environments agreeing on all variables occurring in `t` evaluate `t` identically. -/
theorem evalTermRaw_congr {Val : Type u} (termFun : String → List Val → Val)
    {ρ₁ ρ₂ : String → Val} {t : TermExpr} (h : ∀ x ∈ t.vars, ρ₁ x = ρ₂ x) :
    evalTermRaw termFun ρ₁ t = evalTermRaw termFun ρ₂ t := by
  refine TermExpr.ind
    (P := fun t ↦ (∀ x ∈ t.vars, ρ₁ x = ρ₂ x) →
      evalTermRaw termFun ρ₁ t = evalTermRaw termFun ρ₂ t) ?_ ?_ t h
  · intro x hx
    simp only [evalTermRaw_var]
    exact hx x (by simp)
  · intro f args ih hvars
    simp only [evalTermRaw_app]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha (fun x hx ↦ hvars x (by
      simp only [TermExpr.vars_app, List.mem_flatMap]
      exact ⟨a, ha, hx⟩))

/-- Two environments agreeing on all variables occurring in `A` give the same type predicate. -/
theorem evalTypeRaw_congr {Val : Type u} (typePred : String → List Val → Val → Prop)
    (termFun : String → List Val → Val) {ρ₁ ρ₂ : String → Val} {A : TypeExpr}
    (h : ∀ x ∈ A.vars, ρ₁ x = ρ₂ x) (v : Val) :
    evalTypeRaw typePred termFun ρ₁ A v ↔ evalTypeRaw typePred termFun ρ₂ A v := by
  simp only [evalTypeRaw_iff]
  have hmap : A.args.map (evalTermRaw termFun ρ₁) = A.args.map (evalTermRaw termFun ρ₂) := by
    apply List.map_congr_left
    intro a ha
    exact evalTermRaw_congr termFun (fun x hx ↦ h x (by
      cases A with
      | mk head args =>
        simp only [TypeExpr.vars_mk, List.mem_flatMap]
        exact ⟨a, ha, hx⟩))
  rw [hmap]

/-- Bind the variables of `ctx` to the corresponding values in `vals` (falling back to `base`
outside `ctx`). -/
def bindEnv {Val : Type u} (ctx : Context) (vals : List Val) (base : String → Val)
    (x : String) : Val :=
  match ctx, vals with
  | e :: es, v :: vs => if x = e.name then v else bindEnv es vs base x
  | _, _ => base x

/-- On a context with distinct variable names, `bindEnv ctx vals base` maps `ctx[i].name` to
`vals[i]`. -/
theorem bindEnv_getElem {Val : Type u} {ctx : Context} {vals : List Val} {base : String → Val}
    (hnodup : ctx.names.Nodup) (hlen : vals.length = ctx.length)
    (i : Nat) (hi : i < ctx.length) :
    bindEnv ctx vals base ctx[i].name = vals[i]'(hlen.symm ▸ hi) := by
  induction ctx generalizing vals i with
  | nil => simp at hi
  | cons e es ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [Context.names_cons, List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases i with
      | zero => simp [bindEnv]
      | succ j =>
        have hj : j < es.length := Nat.lt_of_succ_lt_succ hi
        simp only [List.getElem_cons_succ, bindEnv]
        have hne : es[j].name ≠ e.name := by
          intro heq
          apply hnodup.1
          rw [← heq]
          exact List.mem_map.mpr ⟨es[j], List.getElem_mem hj, rfl⟩
        simp only [hne, ↓reduceIte]
        exact ih hnodup.2 hlen j hj

/-- A set-theoretic (indexed) model of a generalized algebraic theory `T` (`main.tex:485-514`).
Type constructors are interpreted as dependent membership predicates on `Val`, term constructors
as functions on `Val`, and all term-typing and term-equality judgments of `T` hold on valid
environments. -/
structure GATModel (T : GAT) : Type (u + 1) where
  /-- Ambient carrier universe of values. -/
  Val : Type u
  /-- Dependent membership predicate `typePred c args v` interpreting `v ∈ M(c)(args)`. -/
  typePred : String → List Val → Val → Prop
  /-- Interpretation `termFun f args` of term constructor `f`. -/
  termFun : String → List Val → Val
  /-- Soundness of every term constructor declaration in `T`. -/
  term_sound : ∀ td ∈ T.termDecls, ∀ (ρ : String → Val),
    evalCtxRaw typePred termFun td.ctx ρ →
      evalTypeRaw typePred termFun ρ td.retTy
        (termFun td.name (td.ctx.map (fun e ↦ ρ e.name)))
  /-- Soundness of every equational axiom in `T`. -/
  eq_sound : ∀ eqd ∈ T.eqDecls, ∀ (ρ : String → Val),
    evalCtxRaw typePred termFun eqd.ctx ρ →
      evalTermRaw termFun ρ eqd.lhs = evalTermRaw termFun ρ eqd.rhs

/-- Evaluate a term in a `GATModel`. -/
abbrev GATModel.evalTerm {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val) (t : TermExpr) :
    M.Val :=
  evalTermRaw M.termFun ρ t

/-- Evaluate a type expression predicate in a `GATModel`. -/
abbrev GATModel.evalType {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val) (A : TypeExpr)
    (v : M.Val) : Prop :=
  evalTypeRaw M.typePred M.termFun ρ A v

/-- Evaluate context satisfaction in a `GATModel`. -/
abbrev GATModel.evalCtx {T : GAT} (M : GATModel.{u} T) (Γ : Context) (ρ : String → M.Val) :
    Prop :=
  evalCtxRaw M.typePred M.termFun Γ ρ

/-- Evaluating a variable in a `GATModel` returns its environment binding. -/
theorem GATModel.evalTerm_var {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val) (x : String) :
    M.evalTerm ρ (.var x) = ρ x :=
  evalTermRaw_var M.termFun ρ x

/-- Evaluating a constructor application in a `GATModel` applies `M.termFun`. -/
theorem GATModel.evalTerm_app {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val)
    (f : String) (args : List TermExpr) :
    M.evalTerm ρ (.app f args) = M.termFun f (args.map (M.evalTerm ρ)) :=
  evalTermRaw_app M.termFun ρ f args

/-- Term evaluation in a `GATModel` commutes with syntactic substitution. -/
theorem GATModel.evalTerm_subst {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val)
    (σ : String → TermExpr) (t : TermExpr) :
    M.evalTerm ρ (t.subst σ) = M.evalTerm (fun x ↦ M.evalTerm ρ (σ x)) t :=
  evalTermRaw_subst M.termFun ρ σ t

/-- Characterization of `GATModel.evalType`. -/
theorem GATModel.evalType_iff {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val)
    (A : TypeExpr) (v : M.Val) :
    M.evalType ρ A v ↔ M.typePred A.head (A.args.map (M.evalTerm ρ)) v :=
  evalTypeRaw_iff M.typePred M.termFun ρ A v

/-- Type evaluation in a `GATModel` commutes with syntactic substitution. -/
theorem GATModel.evalType_subst {T : GAT} (M : GATModel.{u} T) (ρ : String → M.Val)
    (σ : String → TermExpr) (A : TypeExpr) (v : M.Val) :
    M.evalType ρ (A.subst σ) v ↔ M.evalType (fun x ↦ M.evalTerm ρ (σ x)) A v :=
  evalTypeRaw_subst M.typePred M.termFun ρ σ A v

/-- Characterization of `GATModel.evalCtx`. -/
theorem GATModel.evalCtx_iff {T : GAT} (M : GATModel.{u} T) (Γ : Context) (ρ : String → M.Val) :
    M.evalCtx Γ ρ ↔ ∀ (i : Nat) (hi : i < Γ.length), M.evalType ρ Γ[i].ty (ρ Γ[i].name) :=
  evalCtxRaw_iff M.typePred M.termFun Γ ρ

/-- Semantic soundness of dependent typing and equational derivability in every `GATModel`
(`main.tex:487-493`, `main.tex:896-900`): for any well-formed GAT `T`, context `Γ` with distinct
variable names, model `M`, and environment `ρ` satisfying `Γ`, derivable typings and equalities
hold in `M`. -/
theorem GATModel.sound {T : GAT} (hT : T.WellFormed) (M : GATModel.{u} T)
    {Γ : Context} (hΓ : Γ.names.Nodup) {ρ : String → M.Val} (hρ : M.evalCtx Γ ρ) :
    (∀ {t : TermExpr} {A : TypeExpr}, HasType T Γ t A → M.evalType ρ A (M.evalTerm ρ t)) ∧
    (∀ {t₁ t₂ : TermExpr}, DerivesEq T Γ t₁ t₂ → M.evalTerm ρ t₁ = M.evalTerm ρ t₂) := by
  have hvar : ∀ {x : String} {A : TypeExpr}, Γ.lookup x = some A →
      M.evalType ρ A (M.evalTerm ρ (.var x)) := by
    intro x A hlook
    rcases (Context.lookup_eq_some_iff_exists hΓ).mp hlook with ⟨i, hi, rfl, rfl⟩
    simpa using hρ i hi
  have happ : ∀ {f : String} {td : TermDecl} {args : List TermExpr}
      (hfind : T.findTermDecl f = some td) (hlen : args.length = td.ctx.length),
      (∀ (i : Nat) (hi : i < td.ctx.length),
        M.evalType ρ (td.ctx[i].ty.subst (substOfArgs td.ctx args))
          (M.evalTerm ρ (args[i]'(hlen.symm ▸ hi)))) →
      M.evalType ρ (td.retTy.subst (substOfArgs td.ctx args))
        (M.evalTerm ρ (.app f args)) := by
    intro f td args hfind hlen ih
    have hmem_td : td ∈ T.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by
      have hbeq := List.find?_some hfind
      simpa [beq_iff_eq] using hbeq
    have hwf_ctx := hT.termDecl_ctx hmem_td
    have hnodup_td : td.ctx.names.Nodup := (Context.wellFormed_iff T td.ctx).mp hwf_ctx |>.1
    let ρ' : String → M.Val := fun x ↦ M.evalTerm ρ (substOfArgs td.ctx args x)
    have hctx' : M.evalCtx td.ctx ρ' := by
      intro i hi
      have hval : ρ' td.ctx[i].name = M.evalTerm ρ (args[i]'(hlen.symm ▸ hi)) := by
        simp only [ρ', substOfArgs_getElem hnodup_td hlen i hi]
      rw [hval]
      exact (evalTypeRaw_subst M.typePred M.termFun ρ (substOfArgs td.ctx args)
        td.ctx[i].ty _).mp (ih i hi)
    have hts := M.term_sound td hmem_td ρ' hctx'
    have hargs_eq : td.ctx.map (fun e ↦ ρ' e.name) = args.map (M.evalTerm ρ) := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      have hi : i < td.ctx.length := by simpa using h1
      simp only [List.getElem_map, ρ', substOfArgs_getElem hnodup_td hlen i hi]
    rw [hname, hargs_eq] at hts
    rw [GATModel.evalTerm, evalTermRaw_app]
    exact (evalTypeRaw_subst M.typePred M.termFun ρ (substOfArgs td.ctx args)
      td.retTy _).mpr hts
  have hconv : ∀ {t : TermExpr} {head : String} {args₁ args₂ : List TermExpr}
      (hlen : args₁.length = args₂.length),
      M.evalType ρ ⟨head, args₁⟩ (M.evalTerm ρ t) →
      (∀ (i : Nat) (hi : i < args₁.length),
        M.evalTerm ρ args₁[i] = M.evalTerm ρ (args₂[i]'(hlen ▸ hi))) →
      M.evalType ρ ⟨head, args₂⟩ (M.evalTerm ρ t) := by
    intro t head args₁ args₂ hlen ht heq
    have hmap : args₁.map (M.evalTerm ρ) = args₂.map (M.evalTerm ρ) := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      have hi : i < args₁.length := by simpa using h1
      simpa only [List.getElem_map] using heq i hi
    simpa [evalTypeRaw_iff, hmap] using ht
  have hcongr : ∀ {f : String} {args₁ args₂ : List TermExpr}
      (hlen : args₁.length = args₂.length),
      (∀ (i : Nat) (hi : i < args₁.length),
        M.evalTerm ρ args₁[i] = M.evalTerm ρ (args₂[i]'(hlen ▸ hi))) →
      M.evalTerm ρ (.app f args₁) = M.evalTerm ρ (.app f args₂) := by
    intro f args₁ args₂ hlen heq
    simp only [evalTermRaw_app]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < args₁.length := by simpa using h1
    simpa only [List.getElem_map] using heq i hi
  have hax : ∀ {eqd : EqDecl} (hmem : eqd ∈ T.eqDecls) (σ : String → TermExpr),
      (∀ (i : Nat) (hi : i < eqd.ctx.length),
        M.evalType ρ (eqd.ctx[i].ty.subst σ) (M.evalTerm ρ (σ eqd.ctx[i].name))) →
      M.evalTerm ρ (eqd.lhs.subst σ) = M.evalTerm ρ (eqd.rhs.subst σ) := by
    intro eqd hmem σ ih
    let ρ' : String → M.Val := fun x ↦ M.evalTerm ρ (σ x)
    have hctx' : M.evalCtx eqd.ctx ρ' := by
      intro i hi
      exact (evalTypeRaw_subst M.typePred M.termFun ρ σ eqd.ctx[i].ty _).mp (ih i hi)
    dsimp only [GATModel.evalTerm]
    rw [evalTermRaw_subst, evalTermRaw_subst]
    exact M.eq_sound eqd hmem ρ' hctx'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact @HasType.rec T Γ
      (fun t A _ ↦ M.evalType ρ A (M.evalTerm ρ t))
      (fun t₁ t₂ _ ↦ M.evalTerm ρ t₁ = M.evalTerm ρ t₂)
      (fun hlook ↦ hvar hlook)
      (fun hfind hlen _ ih ↦ happ hfind hlen ih)
      (fun _ hlen _ ih_t ih_eq ↦ hconv hlen ih_t ih_eq)
      (fun _ ↦ rfl)
      (fun _ ih ↦ ih.symm)
      (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
      (fun hlen _ ih ↦ hcongr hlen ih)
      (fun hmem σ _ ih ↦ hax hmem σ ih)
      _ _ h
  · exact @DerivesEq.rec T Γ
      (fun t A _ ↦ M.evalType ρ A (M.evalTerm ρ t))
      (fun t₁ t₂ _ ↦ M.evalTerm ρ t₁ = M.evalTerm ρ t₂)
      (fun hlook ↦ hvar hlook)
      (fun hfind hlen _ ih ↦ happ hfind hlen ih)
      (fun _ hlen _ ih_t ih_eq ↦ hconv hlen ih_t ih_eq)
      (fun _ ↦ rfl)
      (fun _ ih ↦ ih.symm)
      (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
      (fun hlen _ ih ↦ hcongr hlen ih)
      (fun hmem σ _ ih ↦ hax hmem σ ih)
      _ _ h

/-- Soundness of equational derivability in a `GATModel` (`main.tex:487-493`,
`main.tex:896-900`). -/
theorem GATModel.sound_eq {T : GAT} (hT : T.WellFormed) (M : GATModel.{u} T)
    {Γ : Context} (hΓ : Γ.names.Nodup) {ρ : String → M.Val} (hρ : M.evalCtx Γ ρ)
    {t₁ t₂ : TermExpr} (heq : DerivesEq T Γ t₁ t₂) :
    M.evalTerm ρ t₁ = M.evalTerm ρ t₂ :=
  (M.sound hT hΓ hρ).2 heq

/-! ### Algebraic Theory Models in ML-Module Style (§3.1) -/

/-- A reified ML-module-style model of the theory of monoids (`main.tex:546-651`).
Unlike typeclasses, multiple distinct `MonoidModel` values can share the same carrier type. -/
structure MonoidModel : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- Identity element `e()`. -/
  unit : Carrier
  /-- Binary associative operation `x ⋅ y`. -/
  mul : Carrier → Carrier → Carrier
  /-- Associativity axiom `(x ⋅ y) ⋅ z = x ⋅ (y ⋅ z)`. -/
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)
  /-- Left unit axiom `e() ⋅ x = x`. -/
  one_mul : ∀ x : Carrier, mul unit x = x
  /-- Right unit axiom `x ⋅ e() = x`. -/
  mul_one : ∀ x : Carrier, mul x unit = x

/-- Construct a `MonoidModel` from any Mathlib `Monoid`. -/
@[expose] def MonoidModel.ofMonoid (α : Type u) [Monoid α] : MonoidModel.{u} where
  Carrier := α
  unit := 1
  mul := (· * ·)
  mul_assoc := _root_.mul_assoc
  one_mul := _root_.one_mul
  mul_one := _root_.mul_one

/-- Construct a `MonoidModel` from any Mathlib `AddMonoid`. -/
@[expose] def MonoidModel.ofAddMonoid (α : Type u) [AddMonoid α] : MonoidModel.{u} where
  Carrier := α
  unit := 0
  mul := (· + ·)
  mul_assoc := _root_.add_assoc
  one_mul := _root_.zero_add
  mul_one := _root_.add_zero

/-- The additive monoid model on `ℤ` (`IntPlusMonoid`, `main.tex:550-555`, `main.tex:581-589`). -/
@[expose] def intPlusMonoid : MonoidModel.{0} :=
  MonoidModel.ofAddMonoid ℤ

/-- The multiplicative monoid model on `ℤ` (`IntTimesMonoid`, `main.tex:556-560`). -/
@[expose] def intTimesMonoid : MonoidModel.{0} :=
  MonoidModel.ofMonoid ℤ

@[simp]
theorem intPlusMonoid_unit : intPlusMonoid.unit = (0 : ℤ) := rfl

@[simp]
theorem intPlusMonoid_mul (x y : ℤ) : intPlusMonoid.mul x y = x + y := rfl

@[simp]
theorem intTimesMonoid_unit : intTimesMonoid.unit = (1 : ℤ) := rfl

@[simp]
theorem intTimesMonoid_mul (x y : ℤ) : intTimesMonoid.mul x y = x * y := rfl

/-- The free monoid model on `String` under concatenation (`main.tex:568-574`). -/
@[expose] def stringMonoid : MonoidModel.{0} where
  Carrier := String
  unit := ""
  mul := (· ++ ·)
  mul_assoc x y z := by simp [String.append_assoc]
  one_mul x := by simp
  mul_one x := by simp

/-- Parametric modular addition monoid model `ℤ/nℤ` (`ModularPlusMonoid`,
`main.tex:629-650`). -/
@[expose] def modularPlusMonoid (n : ℕ) : MonoidModel.{0} :=
  MonoidModel.ofAddMonoid (ZMod n)

/-- Witness that `intPlusMonoid` and `intTimesMonoid` implement two distinct monoid models on the
exact same carrier type `ℤ` (`main.tex:550-563`). -/
theorem intPlusMonoid_and_intTimesMonoid_eval :
    intPlusMonoid.Carrier = ℤ ∧
    intTimesMonoid.Carrier = ℤ ∧
    intPlusMonoid.mul (1 : ℤ) (2 : ℤ) = (3 : ℤ) ∧
    intTimesMonoid.mul (1 : ℤ) (2 : ℤ) = (2 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Verification of the string concatenation example `"a" ⋅ "b" = "ab"` (`main.tex:573`). -/
theorem stringMonoid_eval : stringMonoid.mul "a" "b" = "ab" := rfl

/-- Verification of the parametric modular arithmetic example `3 ⋅ 4 = e()` in `ℤ/7ℤ`
(`main.tex:645-647`). -/
theorem modularPlusMonoid_seven_eval :
    (modularPlusMonoid 7).mul (3 : ZMod 7) (4 : ZMod 7) = (modularPlusMonoid 7).unit := by
  change (3 : ZMod 7) + 4 = 0
  decide

/-! ### Fibered vs. Indexed Dependent-Type Models of Categories (§3.2) -/

/-- A fibered (essentially algebraic / span) model of the theory of categories
(`main.tex:656-690`). Dependent hom-sets are represented via a non-dependent span
`Ob ←dom— Hom —codom→ Ob` and partial composition `compose f g (codom f = dom g)`. -/
structure FiberedCategoryModel : Type (u + 1) where
  /-- Type of objects. -/
  Ob : Type u
  /-- Total type of all morphisms (carrying their domain and codomain). -/
  Hom : Type u
  /-- Domain projection `dom : Hom → Ob`. -/
  dom : Hom → Ob
  /-- Codomain projection `codom : Hom → Ob`. -/
  codom : Hom → Ob
  /-- Identity morphism on an object. -/
  id : Ob → Hom
  /-- Partial composition of composable morphisms (`codom f = dom g`). -/
  compose : (f g : Hom) → codom f = dom g → Hom
  /-- Domain of an identity morphism. -/
  dom_id : ∀ x : Ob, dom (id x) = x
  /-- Codomain of an identity morphism. -/
  codom_id : ∀ x : Ob, codom (id x) = x
  /-- Domain of a composite morphism. -/
  dom_comp : ∀ (f g : Hom) (h : codom f = dom g), dom (compose f g h) = dom f
  /-- Codomain of a composite morphism. -/
  codom_comp : ∀ (f g : Hom) (h : codom f = dom g), codom (compose f g h) = codom g
  /-- Associativity of partial composition. -/
  comp_assoc : ∀ (f g k : Hom) (hfg : codom f = dom g) (hgk : codom g = dom k),
    compose (compose f g hfg) k (by rw [codom_comp]; exact hgk) =
      compose f (compose g k hgk) (by rw [dom_comp]; exact hfg)
  /-- Left unit law. -/
  id_comp : ∀ (f : Hom), compose (id (dom f)) f (codom_id (dom f)) = f
  /-- Right unit law. -/
  comp_id : ∀ (f : Hom), compose f (id (codom f)) (dom_id (codom f)).symm = f

/-- Wrapper type carrying the Mathlib `SmallCategory` instance associated to a
`FiberedCategoryModel` (`main.tex:656-690`). -/
@[ext]
structure FiberedCat (F : FiberedCategoryModel.{u}) : Type u where
  /-- Underlying object in `F.Ob`. -/
  ob : F.Ob

/-- Morphism in `FiberedCat F` between objects `a` and `b`. -/
@[ext]
structure FiberedCatHom (F : FiberedCategoryModel.{u}) (a b : FiberedCat F) : Type u where
  /-- Underlying morphism in `F.Hom`. -/
  hom : F.Hom
  /-- Domain matches `a.ob`. -/
  hdom : F.dom hom = a.ob
  /-- Codomain matches `b.ob`. -/
  hcodom : F.codom hom = b.ob

instance instSmallCategoryFiberedCat (F : FiberedCategoryModel.{u}) :
    SmallCategory (FiberedCat F) where
  Hom a b := FiberedCatHom F a b
  id a := ⟨F.id a.ob, F.dom_id a.ob, F.codom_id a.ob⟩
  comp f g := ⟨F.compose f.hom g.hom (f.hcodom.trans g.hdom.symm),
    by rw [F.dom_comp]; exact f.hdom,
    by rw [F.codom_comp]; exact g.hcodom⟩
  id_comp {a b} f := by
    cases a with | mk a_ob =>
    cases f with | mk hom hdom hcodom =>
    dsimp only at hdom
    subst hdom
    exact FiberedCatHom.ext (F.id_comp hom)
  comp_id {a b} f := by
    cases b with | mk b_ob =>
    cases f with | mk hom hdom hcodom =>
    dsimp only at hcodom
    subst hcodom
    exact FiberedCatHom.ext (F.comp_id hom)
  assoc f g k := by
    exact FiberedCatHom.ext (F.comp_assoc f.hom g.hom k.hom _ _)

@[simp]
theorem FiberedCat.id_hom {F : FiberedCategoryModel.{u}} (a : FiberedCat F) :
    (𝟙 a : a ⟶ a).hom = F.id a.ob := rfl

@[simp]
theorem FiberedCat.comp_hom {F : FiberedCategoryModel.{u}} {a b c : FiberedCat F}
    (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).hom = F.compose f.hom g.hom (f.hcodom.trans g.hdom.symm) := rfl

/-- Convert any Mathlib `SmallCategory C` into a `FiberedCategoryModel` by taking the total
sigma type `Σ (a b : C), (a ⟶ b)` of morphisms (`main.tex:494-510`, `main.tex:656`). -/
@[expose] def FiberedCategoryModel.ofSmallCategory (C : Type u) [SmallCategory C] :
    FiberedCategoryModel.{u} where
  Ob := C
  Hom := Σ (p : C × C), (p.1 ⟶ p.2)
  dom f := f.1.1
  codom f := f.1.2
  id x := ⟨(x, x), 𝟙 x⟩
  compose f g h :=
    ⟨(f.1.1, g.1.2), f.2 ≫ eqToHom h ≫ g.2⟩
  dom_id _ := rfl
  codom_id _ := rfl
  dom_comp _ _ _ := rfl
  codom_comp _ _ _ := rfl
  comp_assoc f g k hfg hgk := by
    cases f with | mk p₁ f =>
    cases g with | mk p₂ g =>
    cases k with | mk p₃ k =>
    cases p₁; cases p₂; cases p₃
    dsimp only at hfg hgk
    subst hfg; subst hgk
    simp
  id_comp f := by
    cases f with | mk p f =>
    cases p
    simp
  comp_id f := by
    cases f with | mk p f =>
    cases p
    simp

@[simp]
theorem FiberedCategoryModel.ofSmallCategory_dom {C : Type u} [SmallCategory C]
    (f : (FiberedCategoryModel.ofSmallCategory C).Hom) :
    (FiberedCategoryModel.ofSmallCategory C).dom f = f.1.1 := rfl

@[simp]
theorem FiberedCategoryModel.ofSmallCategory_codom {C : Type u} [SmallCategory C]
    (f : (FiberedCategoryModel.ofSmallCategory C).Hom) :
    (FiberedCategoryModel.ofSmallCategory C).codom f = f.1.2 := rfl

@[simp]
theorem FiberedCategoryModel.ofSmallCategory_compose {C : Type u} [SmallCategory C]
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (FiberedCategoryModel.ofSmallCategory C).compose ⟨(a, b), f⟩ ⟨(b, c), g⟩ rfl =
      ⟨(a, c), f ≫ g⟩ := by
  change (⟨(a, c), f ≫ eqToHom rfl ≫ g⟩ : Σ p : C × C, p.1 ⟶ p.2) = ⟨(a, c), f ≫ g⟩
  simp

/-- Categorical equivalence between any Mathlib `SmallCategory C` and the category induced by its
fibered model `FiberedCategoryModel.ofSmallCategory C` (`main.tex:656-690`). -/
def smallCategoryEquivFiberedCat (C : Type u) [SmallCategory C] :
    C ≌ FiberedCat (FiberedCategoryModel.ofSmallCategory C) where
  functor :=
    { obj := fun x ↦ ⟨x⟩
      map := fun {a b} f ↦ ⟨⟨(a, b), f⟩, rfl, rfl⟩
      map_id := fun _ ↦ rfl
      map_comp := fun {a b c} f g ↦ by
        apply FiberedCatHom.ext
        change (⟨(a, c), f ≫ g⟩ : Σ p : C × C, p.1 ⟶ p.2) =
          ⟨(a, c), f ≫ eqToHom rfl ≫ g⟩
        simp }
  inverse :=
    { obj := fun x ↦ x.ob
      map := fun {a b} f ↦ eqToHom f.hdom.symm ≫ f.hom.2 ≫ eqToHom f.hcodom
      map_id := fun x ↦ by
        let y : C := x.ob
        change eqToHom (rfl : y = y) ≫ 𝟙 y ≫ eqToHom (rfl : y = y) = 𝟙 y
        simp
      map_comp := fun {a b c} f g ↦ by
        cases a; cases b; cases c
        rcases f with ⟨⟨⟨a₁, a₂⟩, f⟩, hfd, hfc⟩
        rcases g with ⟨⟨⟨b₁, b₂⟩, g⟩, hgd, hgc⟩
        dsimp only [FiberedCategoryModel.ofSmallCategory] at hfd hfc hgd hgc
        subst hfd; subst hfc; subst hgd; subst hgc
        change eqToHom rfl ≫ (f ≫ eqToHom rfl ≫ g) ≫ eqToHom rfl =
          (eqToHom rfl ≫ f ≫ eqToHom rfl) ≫ (eqToHom rfl ≫ g ≫ eqToHom rfl)
        simp }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {a b} f ↦ by
    simp only [Functor.id_obj, Functor.id_map, Iso.refl_hom, Category.comp_id, Category.id_comp,
      Functor.comp_map]
    change f = eqToHom rfl ≫ f ≫ eqToHom rfl
    simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {a b} f ↦ by
    cases a; cases b
    rcases f with ⟨⟨⟨a₁, a₂⟩, f⟩, hfd, hfc⟩
    dsimp only [FiberedCategoryModel.ofSmallCategory] at hfd hfc
    subst hfd; subst hfc
    simp only [Functor.comp_obj, Functor.id_obj, Iso.refl_hom, Category.comp_id, Category.id_comp,
      Functor.comp_map, Functor.id_map]
    apply FiberedCatHom.ext
    change (⟨(a₁, a₂), eqToHom rfl ≫ f ≫ eqToHom rfl⟩ : Σ p : C × C, p.1 ⟶ p.2) = ⟨(a₁, a₂), f⟩
    simp)

/-! #### Concrete Fibered Model: Skeleton of Finite Sets (`FinSet` / `FinFunction`) -/

/-- Object of the skeleton of `FinSet` (`struct FinSet`, `main.tex:661-663`). -/
@[ext]
structure FinSetObj : Type where
  /-- Cardinality `n` representing the finite set `Fin n`. -/
  n : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Morphism of the skeleton of `FinSet` (`struct FinFunction`, `main.tex:665-669`). -/
@[ext]
structure FinFunc : Type where
  /-- Domain object. -/
  dom : FinSetObj
  /-- Codomain object. -/
  codom : FinSetObj
  /-- Underlying function `Fin dom.n → Fin codom.n`. -/
  values : Fin dom.n → Fin codom.n

/-- Fibered model of `ThCategory` for the skeleton of finite sets (`main.tex:675-685`). -/
@[expose] def finSetFiberedModel : FiberedCategoryModel.{0} where
  Ob := FinSetObj
  Hom := FinFunc
  dom f := f.dom
  codom f := f.codom
  id x := ⟨x, x, id⟩
  compose f g h :=
    ⟨f.dom, g.codom, fun i ↦ g.values (Fin.cast (congrArg FinSetObj.n h) (f.values i))⟩
  dom_id _ := rfl
  codom_id _ := rfl
  dom_comp _ _ _ := rfl
  codom_comp _ _ _ := rfl
  comp_assoc f g k hfg hgk := by
    cases f; cases g; cases k
    dsimp only at hfg hgk
    subst hfg; subst hgk
    rfl
  id_comp f := by
    cases f
    rfl
  comp_id f := by
    cases f
    rfl

/-! #### Indexed Category Models and Recovery of Fibered Models (§3.2) -/

/-- An indexed (erased) model of the theory of categories (`main.tex:692-755`).
`Hom` is a union (not necessarily disjoint) of all hom-sets, validity is checked by predicates
`IsOb` and `IsHom`, and `compose` operates directly on `Hom` without carrying object arguments. -/
structure IndexedCategoryModel : Type (u + 1) where
  /-- Underlying non-dependent type of objects. -/
  Ob : Type u
  /-- Underlying non-dependent type of morphisms (union of hom-sets). -/
  Hom : Type u
  /-- Object validity predicate. -/
  IsOb : Ob → Prop
  /-- Morphism typing predicate `IsHom f a b` (`main.tex:692`). -/
  IsHom : Hom → Ob → Ob → Prop
  /-- Identity morphism constructor. -/
  id : Ob → Hom
  /-- Erased binary composition operation. -/
  compose : Hom → Hom → Hom
  /-- Identity on a valid object is a valid endomorphism. -/
  isHom_id : ∀ {a : Ob}, IsOb a → IsHom (id a) a a
  /-- Composition of valid composable morphisms is a valid morphism. -/
  isHom_comp : ∀ {a b c : Ob} {f g : Hom},
    IsOb a → IsOb b → IsOb c → IsHom f a b → IsHom g b c → IsHom (compose f g) a c
  /-- Associativity on valid composable triples. -/
  comp_assoc : ∀ {a b c d : Ob} {f g k : Hom},
    IsOb a → IsOb b → IsOb c → IsOb d →
    IsHom f a b → IsHom g b c → IsHom k c d →
    compose (compose f g) k = compose f (compose g k)
  /-- Left identity law on valid morphisms. -/
  id_comp : ∀ {a b : Ob} {f : Hom},
    IsOb a → IsOb b → IsHom f a b → compose (id a) f = f
  /-- Right identity law on valid morphisms. -/
  comp_id : ∀ {a b : Ob} {f : Hom},
    IsOb a → IsOb b → IsHom f a b → compose f (id b) = f

/-- Wrapper type carrying the Mathlib `SmallCategory` structure of an `IndexedCategoryModel`. -/
@[ext]
structure IndexedCat (M : IndexedCategoryModel.{u}) : Type u where
  /-- Underlying object value. -/
  ob : M.Ob
  /-- Proof that `ob` is a valid object of `M`. -/
  isOb : M.IsOb ob

/-- Morphism in `IndexedCat M` between valid objects `a` and `b`. -/
@[ext]
structure IndexedCatHom (M : IndexedCategoryModel.{u}) (a b : IndexedCat M) : Type u where
  /-- Underlying erased morphism value. -/
  hom : M.Hom
  /-- Proof that `hom` is a valid morphism from `a.ob` to `b.ob`. -/
  isHom : M.IsHom hom a.ob b.ob

instance instSmallCategoryIndexedCat (M : IndexedCategoryModel.{u}) :
    SmallCategory (IndexedCat M) where
  Hom a b := IndexedCatHom M a b
  id a := ⟨M.id a.ob, M.isHom_id a.isOb⟩
  comp {a b c} f g := ⟨M.compose f.hom g.hom, M.isHom_comp a.isOb b.isOb c.isOb f.isHom g.isHom⟩
  id_comp {a b} f := by
    ext
    exact M.id_comp a.isOb b.isOb f.isHom
  comp_id {a b} f := by
    ext
    exact M.comp_id a.isOb b.isOb f.isHom
  assoc {a b c d} f g k := by
    ext
    exact M.comp_assoc a.isOb b.isOb c.isOb d.isOb f.isHom g.isHom k.isHom

@[simp]
theorem IndexedCat.id_hom {M : IndexedCategoryModel.{u}} (a : IndexedCat M) :
    (𝟙 a : a ⟶ a).hom = M.id a.ob := rfl

@[simp]
theorem IndexedCat.comp_hom {M : IndexedCategoryModel.{u}} {a b c : IndexedCat M}
    (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).hom = M.compose f.hom g.hom := rfl

/-- Valid morphism triple `(dom, codom, hom)` representing $\Hom' = \IsHom^{-1}(\mathbf{true})$
used to recover a fibered model from an indexed model (`main.tex:702`). -/
@[ext]
structure IndexedHomTriple (M : IndexedCategoryModel.{u}) : Type u where
  /-- Domain object. -/
  dom : IndexedCat M
  /-- Codomain object. -/
  codom : IndexedCat M
  /-- Underlying morphism value. -/
  hom : M.Hom
  /-- Witness that `hom` is a valid morphism from `dom` to `codom`. -/
  isHom : M.IsHom hom dom.ob codom.ob

/-- Recover a fibered category model from any indexed category model by setting
$\Hom' = \IsHom^{-1}(\mathbf{true})$ (`main.tex:702`). -/
def IndexedCategoryModel.toFibered (M : IndexedCategoryModel.{u}) :
    FiberedCategoryModel.{u} where
  Ob := IndexedCat M
  Hom := IndexedHomTriple M
  dom t := t.dom
  codom t := t.codom
  id a := ⟨a, a, M.id a.ob, M.isHom_id a.isOb⟩
  compose f g h :=
    ⟨f.dom, g.codom, M.compose f.hom g.hom,
      M.isHom_comp f.dom.isOb f.codom.isOb g.codom.isOb f.isHom (by rw [h]; exact g.isHom)⟩
  dom_id _ := rfl
  codom_id _ := rfl
  dom_comp _ _ _ := rfl
  codom_comp _ _ _ := rfl
  comp_assoc f g k hfg hgk := by
    apply IndexedHomTriple.ext <;> try rfl
    exact M.comp_assoc f.dom.isOb f.codom.isOb g.codom.isOb k.codom.isOb
      f.isHom (by rw [hfg]; exact g.isHom) (by rw [hgk]; exact k.isHom)
  id_comp f := by
    apply IndexedHomTriple.ext <;> try rfl
    exact M.id_comp f.dom.isOb f.codom.isOb f.isHom
  comp_id f := by
    apply IndexedHomTriple.ext <;> try rfl
    exact M.comp_id f.dom.isOb f.codom.isOb f.isHom

/-- The recovered fibered model `M.toFibered` induces a category canonically equivalent to
`IndexedCat M` (`main.tex:702`). -/
def indexedCatEquivFiberedCat (M : IndexedCategoryModel.{u}) :
    IndexedCat M ≌ FiberedCat M.toFibered where
  functor :=
    { obj := fun a ↦ ⟨a⟩
      map := fun {a b} f ↦ ⟨⟨a, b, f.hom, f.isHom⟩, rfl, rfl⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun a ↦ a.ob
      map := fun {a b} f ↦ ⟨f.hom.hom, by rw [← f.hdom, ← f.hcodom]; exact f.hom.isHom⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {a b} f ↦ by
    rcases f with ⟨⟨d, c, hom, hh⟩, hd, hc⟩
    dsimp only [IndexedCategoryModel.toFibered] at hd hc
    subst hd; subst hc
    simp)

/-- Embed a fibered category model into an indexed category model (using `Option F.Hom` to
represent partial composition constructively without dropping domain/codomain data). -/
@[expose] def FiberedCategoryModel.toIndexed (F : FiberedCategoryModel.{u}) [DecidableEq F.Ob] :
    IndexedCategoryModel.{u} where
  Ob := F.Ob
  Hom := Option F.Hom
  IsOb _ := True
  IsHom f a b :=
    match f with
    | some h => F.dom h = a ∧ F.codom h = b
    | none => False
  id a := some (F.id a)
  compose f g :=
    match f, g with
    | some f', some g' =>
      if h : F.codom f' = F.dom g' then some (F.compose f' g' h) else none
    | _, _ => none
  isHom_id {a} _ := ⟨F.dom_id a, F.codom_id a⟩
  isHom_comp {a b c f g} _ _ _ hf hg := by
    cases f with
    | none => exact False.elim hf
    | some f' =>
      cases g with
      | none => exact False.elim hg
      | some g' =>
        have hmatch : F.codom f' = F.dom g' := hf.2.trans hg.1.symm
        simp only [hmatch, ↓reduceDIte]
        exact ⟨by rw [F.dom_comp]; exact hf.1, by rw [F.codom_comp]; exact hg.2⟩
  comp_assoc {a b c d f g k} _ _ _ _ hf hg hk := by
    cases f with
    | none => exact False.elim hf
    | some f' =>
      cases g with
      | none => exact False.elim hg
      | some g' =>
        cases k with
        | none => exact False.elim hk
        | some k' =>
          have hfg : F.codom f' = F.dom g' := hf.2.trans hg.1.symm
          have hgk : F.codom g' = F.dom k' := hg.2.trans hk.1.symm
          have h1 : F.codom (F.compose f' g' hfg) = F.dom k' := by rw [F.codom_comp]; exact hgk
          have h2 : F.codom f' = F.dom (F.compose g' k' hgk) := by rw [F.dom_comp]; exact hfg
          dsimp only
          split_ifs
          dsimp only
          split_ifs
          exact congrArg some (F.comp_assoc f' g' k' hfg hgk)
  id_comp {a b f} _ _ hf := by
    cases f with
    | none => exact False.elim hf
    | some f' =>
      have hmatch : F.codom (F.id a) = F.dom f' := (F.codom_id a).trans hf.1.symm
      simp only [hmatch, ↓reduceDIte]
      rcases hf with ⟨hfd, _⟩
      subst hfd
      exact congrArg some (F.id_comp f')
  comp_id {a b f} _ _ hf := by
    cases f with
    | none => exact False.elim hf
    | some f' =>
      have hmatch : F.codom f' = F.dom (F.id b) := hf.2.trans (F.dom_id b).symm
      simp only [hmatch, ↓reduceDIte]
      rcases hf with ⟨_, hfc⟩
      subst hfc
      exact congrArg some (F.comp_id f')

/-- Characterization of `IsHom` on `some h` in `F.toIndexed`. -/
theorem FiberedCategoryModel.toIndexed_isHom_some (F : FiberedCategoryModel.{u}) [DecidableEq F.Ob]
    (h : F.Hom) (a b : F.Ob) :
    F.toIndexed.IsHom (some h) a b ↔ F.dom h = a ∧ F.codom h = b :=
  Iff.rfl

@[simp]
theorem FiberedCategoryModel.toIndexed_compose_some (F : FiberedCategoryModel.{u})
    [DecidableEq F.Ob] (f g : F.Hom) :
    F.toIndexed.compose (some f) (some g) =
      if h : F.codom f = F.dom g then some (F.compose f g h) else none := rfl

/-- Composition in `(FiberedCategoryModel.ofSmallCategory C).toIndexed` matches `≫` in `C`. -/
theorem FiberedCategoryModel.toIndexed_ofSmallCategory_compose {C : Type u} [SmallCategory C]
    [DecidableEq C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (@FiberedCategoryModel.toIndexed (FiberedCategoryModel.ofSmallCategory C)
      ‹DecidableEq C›).compose (some ⟨(a, b), f⟩) (some ⟨(b, c), g⟩) = some ⟨(a, c), f ≫ g⟩ := by
  simp [FiberedCategoryModel.toIndexed, FiberedCategoryModel.ofSmallCategory]

/-- Categorical equivalence between `FiberedCat F` and `IndexedCat F.toIndexed`. -/
def fiberedCatEquivIndexedCat (F : FiberedCategoryModel.{u}) [DecidableEq F.Ob] :
    FiberedCat F ≌ IndexedCat F.toIndexed where
  functor :=
    { obj := fun a ↦ ⟨a.ob, trivial⟩
      map := fun {a b} f ↦ ⟨some f.hom, ⟨f.hdom, f.hcodom⟩⟩
      map_id := fun _ ↦ rfl
      map_comp := fun {a b c} f g ↦ by
        apply IndexedCatHom.ext
        have hmatch : F.codom f.hom = F.dom g.hom := f.hcodom.trans g.hdom.symm
        change some (F.compose f.hom g.hom hmatch) =
          if h : F.codom f.hom = F.dom g.hom then some (F.compose f.hom g.hom h) else none
        split_ifs
        rfl }
  inverse :=
    { obj := fun a ↦ ⟨a.ob⟩
      map := fun {a b} f ↦
        match hhom : f.hom, f.isHom with
        | some h, ⟨hd, hc⟩ => ⟨h, hd, hc⟩
      map_id := fun _ ↦ rfl
      map_comp := fun {a b c} f g ↦ by
        rcases f with ⟨fopt, hf⟩
        rcases g with ⟨gopt, hg⟩
        cases fopt with
        | none => exact False.elim hf
        | some f' =>
          cases gopt with
          | none => exact False.elim hg
          | some g' =>
            have hmatch : F.codom f' = F.dom g' := hf.2.trans hg.1.symm
            apply FiberedCatHom.ext
            let fm : a ⟶ b := ⟨some f', hf⟩
            let gm : b ⟶ c := ⟨some g', hg⟩
            have hcomp : (fm ≫ gm).hom = some (F.compose f' g' hmatch) := by
              change (if h : F.codom f' = F.dom g' then some (F.compose f' g' h) else none) = _
              split_ifs
              rfl
            have hlhs : (match hhom : (fm ≫ gm).hom, (fm ≫ gm).isHom with
                | some h, ⟨hd, hc⟩ => (⟨h, hd, hc⟩ : FiberedCatHom F ⟨a.ob⟩ ⟨c.ob⟩)).hom =
                F.compose f' g' hmatch := by
              generalize_proofs hproof
              revert hproof
              rw [hcomp]
              intro _
              rfl
            exact hlhs }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {a b} f ↦ by
    rcases f with ⟨fopt, hf⟩
    cases fopt with
    | none => exact False.elim hf
    | some f' => simp)

/-- Concrete indexed category model (the indiscrete category on `Bool`) where all four hom-sets
overlap into a single morphism value `Unit.unit` (`main.tex:692`, `main.tex:702`). -/
@[expose] def overlappingIndexedModel : IndexedCategoryModel.{0} where
  Ob := Bool
  Hom := Unit
  IsOb _ := True
  IsHom _ _ _ := True
  id _ := ()
  compose _ _ := ()
  isHom_id _ := trivial
  isHom_comp _ _ _ _ _ := trivial
  comp_assoc _ _ _ _ _ _ _ := rfl
  id_comp _ _ _ := rfl
  comp_id _ _ _ := rfl

/-- Witness confirming `main.tex:702`: recovering a fibered model from an indexed model via
$\Hom' = \IsHom^{-1}(\mathbf{true})$ strictly increases the morphism carrier cardinality when
hom-sets overlap (`|Hom| = 1 < 4 = |Hom'|`). -/
theorem overlappingIndexedModel_card_lt_toFibered :
    Nonempty (overlappingIndexedModel.Hom ≃ Unit) ∧
      Nonempty (overlappingIndexedModel.toFibered.Hom ≃ Bool × Bool) ∧
      Fintype.card Unit < Fintype.card (Bool × Bool) := by
  let e : overlappingIndexedModel.toFibered.Hom ≃ Bool × Bool :=
    { toFun := fun t ↦ (t.dom.ob, t.codom.ob)
      invFun := fun p ↦ ⟨⟨p.1, trivial⟩, ⟨p.2, trivial⟩, (), trivial⟩
      left_inv := fun ⟨⟨d, _⟩, ⟨c, _⟩, u, _⟩ ↦ by cases u; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact ⟨⟨Equiv.refl Unit⟩, ⟨e⟩, by decide⟩

/-! #### Grothendieck Construction Equivalence (`Family B ≌ Over B`, `main.tex:702`) -/

/-- Category of indexed families of sets `B → Type u` over a fixed base type `B`
(`main.tex:702`). -/
@[ext]
structure Family (B : Type u) : Type (u + 1) where
  /-- Fiber family assigning a type `fiber b` to each `b : B`. -/
  fiber : B → Type u

/-- Morphism of indexed families over `B`: a fiberwise map `∀ b, X.fiber b → Y.fiber b`. -/
@[ext]
structure FamilyHom {B : Type u} (X Y : Family B) : Type u where
  /-- Fiberwise function over each `b : B`. -/
  app : ∀ b : B, X.fiber b → Y.fiber b

instance instCategoryFamily (B : Type u) : Category.{u} (Family B) where
  Hom X Y := FamilyHom X Y
  id X := ⟨fun _ x ↦ x⟩
  comp f g := ⟨fun b x ↦ g.app b (f.app b x)⟩

/-- The Grothendieck construction equivalence `Family B ≌ Over B` between indexed families of
sets over `B` and bundles (maps into `B`) in `Type u` (`main.tex:702`). -/
def grothendieckFamilyEquiv (B : Type u) : Family B ≌ Over B where
  functor :=
    { obj := fun X ↦ Over.mk (TypeCat.ofHom (Sigma.fst : (Σ b : B, X.fiber b) → B))
      map := fun {X Y} f ↦
        Over.homMk (TypeCat.ofHom (fun p ↦ ⟨p.1, f.app p.1 p.2⟩)) (by
          ext ⟨b, x⟩
          rfl)
      map_id := fun X ↦ by
        apply Over.OverMorphism.ext
        ext ⟨b, x⟩
        rfl
      map_comp := fun {X Y Z} f g ↦ by
        apply Over.OverMorphism.ext
        ext ⟨b, x⟩
        rfl }
  inverse :=
    { obj := fun p ↦ ⟨fun b ↦ { e : p.left // p.hom e = b }⟩
      map := fun {p q} f ↦
        ⟨fun b e ↦ ⟨f.left e.1, by
          have hw := congrArg (fun (k : p.left ⟶ B) ↦ k e.1) f.w
          exact hw.trans e.2⟩⟩
      map_id := fun p ↦ by
        apply FamilyHom.ext
        funext b e
        rfl
      map_comp := fun {p q r} f g ↦ by
        apply FamilyHom.ext
        funext b e
        rfl }
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        { hom := ⟨fun b x ↦ ⟨⟨b, x⟩, rfl⟩⟩
          inv := ⟨fun b e ↦ e.2 ▸ e.1.2⟩
          hom_inv_id := by
            apply FamilyHom.ext
            funext b x
            rfl
          inv_hom_id := by
            apply FamilyHom.ext
            funext b ⟨⟨b', x⟩, hb⟩
            dsimp only at hb
            subst hb
            rfl })
      (fun {X Y} f ↦ by
        apply FamilyHom.ext
        funext b x
        rfl)
  counitIso :=
    NatIso.ofComponents
      (fun p ↦
        Over.isoMk
          { hom := TypeCat.ofHom (fun q ↦ q.2.1)
            inv := TypeCat.ofHom (fun e ↦ ⟨p.hom e, ⟨e, rfl⟩⟩)
            hom_inv_id := by
              ext ⟨b, ⟨e, he⟩⟩
              dsimp only at he
              subst he
              rfl
            inv_hom_id := by
              ext e
              rfl }
          (by
            ext ⟨b, ⟨e, he⟩⟩
            exact he))
      (fun {p q} f ↦ by
        apply Over.OverMorphism.ext
        ext ⟨b, ⟨e, he⟩⟩
        rfl)

/-! ### Parametric Slice Category Model `SliceC` (§3.2, `main.tex:704-756`) -/

/-- Object of the slice category model `SliceC(cat, over)` (`struct SliceOb`,
`main.tex:707-710`). -/
@[ext]
structure SliceOb (ObT HomT : Type u) : Type u where
  /-- Underlying object in the base category. -/
  ob : ObT
  /-- Structure morphism `ob → over` in the base category. -/
  hom : HomT
  deriving DecidableEq, Repr

/-- Parametric indexed model of the slice category `SliceC(cat, over)` (`main.tex:712-755`).
Dynamic validity checks enforce that `x.ob` is valid in `cat`, `x.hom : x.ob → over`, and each
morphism `f : x.ob → y.ob` makes the slice triangle `f ⋅ y.hom = x.hom` commute. -/
@[expose] def sliceC (cat : IndexedCategoryModel.{u}) (over : cat.Ob) (hover : cat.IsOb over) :
    IndexedCategoryModel.{u} where
  Ob := SliceOb cat.Ob cat.Hom
  Hom := cat.Hom
  IsOb x := cat.IsOb x.ob ∧ cat.IsHom x.hom x.ob over
  IsHom f x y := cat.IsHom f x.ob y.ob ∧ cat.compose f y.hom = x.hom
  id x := cat.id x.ob
  compose f g := cat.compose f g
  isHom_id {x} hx :=
    ⟨cat.isHom_id hx.1, cat.id_comp hx.1 hover hx.2⟩
  isHom_comp {x y z f g} hx hy hz hf hg :=
    ⟨cat.isHom_comp hx.1 hy.1 hz.1 hf.1 hg.1, by
      rw [cat.comp_assoc hx.1 hy.1 hz.1 hover hf.1 hg.1 hz.2, hg.2, hf.2]⟩
  comp_assoc {x y z w f g k} hx hy hz hw hf hg hk :=
    cat.comp_assoc hx.1 hy.1 hz.1 hw.1 hf.1 hg.1 hk.1
  id_comp {x y f} hx hy hf :=
    cat.id_comp hx.1 hy.1 hf.1
  comp_id {x y f} hx hy hf :=
    cat.comp_id hx.1 hy.1 hf.1

/-- Canonical categorical equivalence between GATlab's parametric slice category model
`IndexedCat (sliceC cat over hover)` and Mathlib's slice category
`CategoryTheory.Over (⟨over, hover⟩ : IndexedCat cat)` (`main.tex:704-756`). -/
def sliceCEquivOver (cat : IndexedCategoryModel.{u}) (over : cat.Ob) (hover : cat.IsOb over) :
    IndexedCat (sliceC cat over hover) ≌ Over (IndexedCat.mk over hover) where
  functor :=
    { obj := fun x ↦
        Over.mk (⟨x.ob.hom, x.isOb.2⟩ : IndexedCat.mk x.ob.ob x.isOb.1 ⟶ ⟨over, hover⟩)
      map := fun {x y} f ↦
        Over.homMk (⟨f.hom, f.isHom.1⟩ : IndexedCat.mk x.ob.ob x.isOb.1 ⟶ ⟨y.ob.ob, y.isOb.1⟩) (by
          apply IndexedCatHom.ext
          exact f.isHom.2)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun p ↦ ⟨⟨p.left.ob, p.hom.hom⟩, ⟨p.left.isOb, p.hom.isHom⟩⟩
      map := fun {p q} f ↦ ⟨f.left.hom, ⟨f.left.isHom, congrArg IndexedCatHom.hom f.w⟩⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) (fun {x y} f ↦ by
    apply IndexedCatHom.ext
    exact (cat.comp_id x.isOb.1 y.isOb.1 f.isHom.1).trans
      (cat.id_comp x.isOb.1 y.isOb.1 f.isHom.1).symm)
  counitIso := NatIso.ofComponents
    (fun p ↦ Over.isoMk (Iso.refl p.left) (by
      apply IndexedCatHom.ext
      exact cat.id_comp p.left.isOb hover p.hom.isHom))
    (fun {p q} f ↦ by
      apply Over.OverMorphism.ext
      apply IndexedCatHom.ext
      dsimp only [Over.isoMk]
      have h1 := cat.id_comp p.left.isOb q.left.isOb f.left.isHom
      have h2 := cat.comp_id p.left.isOb q.left.isOb f.left.isHom
      exact h2.trans h1.symm)
  functor_unitIso_comp := fun x ↦ by
    apply Over.OverMorphism.ext
    apply IndexedCatHom.ext
    exact cat.id_comp x.isOb.1 x.isOb.1 (cat.isHom_id x.isOb.1)

/-- Joint non-vacuity witness for `sliceC` and `sliceCEquivOver` on the concrete `FinSet`
model sliced over the 2-element set `Fin 2` (`main.tex:660-756`). -/
@[expose] def finSetSliceOverTwo : IndexedCategoryModel.{0} :=
  sliceC (@FiberedCategoryModel.toIndexed finSetFiberedModel
    (inferInstanceAs (DecidableEq FinSetObj))) ⟨2⟩ trivial

/-- Witness that `finSetSliceOverTwo` has a non-trivial object (a non-constant map
`Fin 3 → Fin 2`). -/
theorem finSetSliceOverTwo_nonvacuous :
    ∃ x : IndexedCat finSetSliceOverTwo, x.ob.ob = ⟨3⟩ := by
  let f : FinFunc := ⟨⟨3⟩, ⟨2⟩, fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩⟩
  refine ⟨⟨⟨⟨3⟩, some f⟩, trivial, rfl, rfl⟩, rfl⟩

end Papers.arxiv_2404_04837
