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

public import Papers.arxiv_2407_05208.Syntax
import Mathlib.Data.List.Forall2

/-!
# Henkin Semantics for Rank-1 Polymorphic Clausal Higher-Order Logic

This module formalizes general extensional Henkin models (`HenkinModel`) for the rank-1
polymorphic higher-order logic of `arXiv:2407.05208` (Section 3, `main.tex:332-342`),
including standard full frames (`fullHenkinModel`), combinator-based λ-term denotation (`eval`),
substitution lemmas, β-soundness, first-order subterm congruence, and the constant-function
hierarchy that falsifies any all-flex-flex clause (`FlexFlexSimp`).

## Main definitions

* `HenkinModel`: general extensional comprehension-closed Henkin frame over a polymorphic
  signature `sig`.
* `fullHenkinModel`: canonical full (standard) Henkin model built from arbitrary nonempty base
  type domains and constant interpretations.
* `eval`, `evalClosed`: denotation of higher-order terms in a Henkin model via bracket
  abstraction.
* `HenkinModel.SatisfiesClause`, `HenkinModel.SatisfiesSet`, `Unsatisfiable`: Henkin
  satisfaction and unsatisfiability for clauses and clause sets.

## Main results

* `eval_eq_some`: every well-typed term denotes a value in its ground type domain.
* `eval_substTy`, `eval_subst`: semantic substitution lemmas for type and term substitutions.
* `eval_betaStep`, `eval_betaEquiv`: β-reduction and β-equivalence preserve Henkin denotation.
* `eval_foCtx_congr`: first-order subterm replacement congruence in Henkin models.
* `HenkinModel.not_satisfiedAt_constAssign_of_allFlexFlex`: every all-flex-flex well-typed
  clause is falsified by the constant-function assignment `constAssign`.
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe uB uT uC uV uM

/-! ### General Henkin Models -/

/-- A general extensional Henkin model for a rank-1 polymorphic higher-order signature `sig`.

Each ground type `τ` has a nonempty domain predicate `InDom τ` inside an ambient universe `Val`,
application preserves typing and satisfies function extensionality, and combinatory
completeness (`combK`, `combS`) ensures every well-typed λ-term has a denotation in `Val`. -/
public structure HenkinModel (Base : Type uB) (Const : Type uC)
    (sig : Const → PolyScheme Base) where
  /-- Ambient semantic universe containing the domains of all ground types. -/
  Val : Type uM
  /-- Membership predicate for the domain `D_τ` of ground type `τ`. -/
  InDom : GroundTy Base → Val → Prop
  /-- Every ground type has a nonempty domain. -/
  nonempty : ∀ τ, ∃ d, InDom τ d
  /-- Semantic function application. -/
  app : Val → Val → Val
  /-- Application respects function types. -/
  app_mem : ∀ {τ₁ τ₂ f x}, InDom (.arrow τ₁ τ₂) f → InDom τ₁ x → InDom τ₂ (app f x)
  /-- Function extensionality on each arrow domain. -/
  ext : ∀ {τ₁ τ₂ f g}, InDom (.arrow τ₁ τ₂) f → InDom (.arrow τ₁ τ₂) g →
      (∀ x, InDom τ₁ x → app f x = app g x) → f = g
  /-- Semantic `K` combinator (constant functions) at every pair of ground types. -/
  combK : GroundTy Base → GroundTy Base → Val
  /-- Typing of `combK`. -/
  combK_mem : ∀ τ₁ τ₂, InDom (.arrow τ₁ (.arrow τ₂ τ₁)) (combK τ₁ τ₂)
  /-- Reduction law for `combK`. -/
  app_combK : ∀ {τ₁ τ₂ x y}, InDom τ₁ x → InDom τ₂ y →
      app (app (combK τ₁ τ₂) x) y = x
  /-- Semantic `S` combinator at every triple of ground types. -/
  combS : GroundTy Base → GroundTy Base → GroundTy Base → Val
  /-- Typing of `combS`. -/
  combS_mem : ∀ τ₁ τ₂ τ₃,
      InDom (.arrow (.arrow τ₁ (.arrow τ₂ τ₃)) (.arrow (.arrow τ₁ τ₂) (.arrow τ₁ τ₃)))
        (combS τ₁ τ₂ τ₃)
  /-- Reduction law for `combS`. -/
  app_combS : ∀ {τ₁ τ₂ τ₃ f g x},
      InDom (.arrow τ₁ (.arrow τ₂ τ₃)) f → InDom (.arrow τ₁ τ₂) g → InDom τ₁ x →
      app (app (app (combS τ₁ τ₂ τ₃) f) g) x = app (app f x) (app g x)
  /-- Interpretation of each polymorphic constant at ground type arguments of matching arity. -/
  constVal : (c : Const) → (tyArgs : List (GroundTy Base)) →
      tyArgs.length = (sig c).arity → Val
  /-- Constant interpretations inhabit their instantiated ground type domains. -/
  constVal_mem : ∀ c tyArgs h, InDom ((sig c).instGround tyArgs h) (constVal c tyArgs h)

/-! ### Canonical Full (Standard) Henkin Frame -/

/-- Recursive type family of full function spaces over base domains `BaseDom`. -/
@[expose] public def FullDom {Base : Type uB} (BaseDom : Base → Type uM) :
    GroundTy Base → Type uM
  | .base b => BaseDom b
  | .arrow τ₁ τ₂ => FullDom BaseDom τ₁ → FullDom BaseDom τ₂

/-- Every full function space over nonempty base domains is nonempty. -/
theorem fullDom_nonempty {Base : Type uB} {BaseDom : Base → Type uM}
    (hne : ∀ b, Nonempty (BaseDom b)) : ∀ τ, Nonempty (FullDom BaseDom τ)
  | .base b => hne b
  | .arrow _ τ₂ =>
    let ⟨d⟩ := fullDom_nonempty hne τ₂
    ⟨fun _ ↦ d⟩

/-- Application on `Sigma (FullDom BaseDom)`. -/
public noncomputable def fullApp {Base : Type uB} (BaseDom : Base → Type uM)
    (f x : Sigma (FullDom BaseDom)) : Sigma (FullDom BaseDom) :=
  match f with
  | ⟨.arrow τ₁ τ₂, fn⟩ =>
    @dite _ (x.1 = τ₁) (Classical.propDecidable _) (fun h ↦ ⟨τ₂, fn (h ▸ x.2)⟩) (fun _ ↦ x)
  | _ => x

private theorem fullApp_mk {Base : Type uB} (BaseDom : Base → Type uM)
    {τ₁ τ₂ : GroundTy Base} (fn : FullDom BaseDom (.arrow τ₁ τ₂))
    (a : FullDom BaseDom τ₁) :
    fullApp BaseDom ⟨.arrow τ₁ τ₂, fn⟩ ⟨τ₁, a⟩ = ⟨τ₂, fn a⟩ := by
  simp [fullApp]

/-- Build the canonical full (standard) Henkin model from nonempty base domains and constant
interpretations. -/
@[expose] public noncomputable def fullHenkinModel {Base : Type uB} {Const : Type uC}
    {sig : Const → PolyScheme Base}
    (BaseDom : Base → Type uM) (hne : ∀ b, Nonempty (BaseDom b))
    (interp : (c : Const) → (tyArgs : List (GroundTy Base)) →
      (h : tyArgs.length = (sig c).arity) →
      FullDom BaseDom ((sig c).instGround tyArgs h)) :
    HenkinModel Base Const sig :=
  { Val := Sigma (FullDom BaseDom)
    InDom := fun τ v ↦ v.1 = τ
    nonempty := fun τ ↦
      let ⟨d⟩ := fullDom_nonempty hne τ
      ⟨⟨τ, d⟩, rfl⟩
    app := fullApp BaseDom
    app_mem := by
      intro τ₁ τ₂ f x hf hx
      rcases f with ⟨τf, fv⟩
      rcases x with ⟨τx, xv⟩
      dsimp only at hf hx
      subst hf; subst hx
      rw [fullApp_mk]
    ext := by
      intro τ₁ τ₂ f g hf hg hext
      rcases f with ⟨τf, fv⟩
      rcases g with ⟨τg, gv⟩
      dsimp only at hf hg
      subst hf; subst hg
      congr 1
      funext a
      have ha := hext ⟨τ₁, a⟩ rfl
      rw [fullApp_mk, fullApp_mk] at ha
      exact eq_of_heq (Sigma.mk.inj ha).2
    combK := fun τ₁ τ₂ ↦ ⟨.arrow τ₁ (.arrow τ₂ τ₁), fun x _ ↦ x⟩
    combK_mem := fun _ _ ↦ rfl
    app_combK := by
      intro τ₁ τ₂ x y hx hy
      rcases x with ⟨τx, xv⟩
      rcases y with ⟨τy, yv⟩
      dsimp only at hx hy
      subst hx; subst hy
      have h1 : fullApp BaseDom ⟨.arrow τx (.arrow τy τx), fun x _ ↦ x⟩ ⟨τx, xv⟩ =
          ⟨.arrow τy τx, fun _ ↦ xv⟩ :=
        fullApp_mk BaseDom (τ₁ := τx) (τ₂ := .arrow τy τx) (fun x _ ↦ x) xv
      have h2 : fullApp BaseDom ⟨.arrow τy τx, fun _ ↦ xv⟩ ⟨τy, yv⟩ = ⟨τx, xv⟩ :=
        fullApp_mk BaseDom (τ₁ := τy) (τ₂ := τx) (fun _ ↦ xv) yv
      exact (congrArg (fun z ↦ fullApp BaseDom z ⟨τy, yv⟩) h1).trans h2
    combS := fun τ₁ τ₂ τ₃ ↦
      ⟨.arrow (.arrow τ₁ (.arrow τ₂ τ₃)) (.arrow (.arrow τ₁ τ₂) (.arrow τ₁ τ₃)),
        fun f g x ↦ f x (g x)⟩
    combS_mem := fun _ _ _ ↦ rfl
    app_combS := by
      intro τ₁ τ₂ τ₃ f g x hf hg hx
      rcases f with ⟨τf, fv⟩
      rcases g with ⟨τg, gv⟩
      rcases x with ⟨τx, xv⟩
      dsimp only at hf hg hx
      subst hf; subst hg; subst hx
      have h1 :
          fullApp BaseDom
            ⟨.arrow (.arrow τx (.arrow τ₂ τ₃)) (.arrow (.arrow τx τ₂) (.arrow τx τ₃)),
              fun f g x ↦ f x (g x)⟩
            ⟨.arrow τx (.arrow τ₂ τ₃), fv⟩ =
          ⟨.arrow (.arrow τx τ₂) (.arrow τx τ₃), fun g x ↦ fv x (g x)⟩ :=
        fullApp_mk BaseDom
          (τ₁ := .arrow τx (.arrow τ₂ τ₃)) (τ₂ := .arrow (.arrow τx τ₂) (.arrow τx τ₃))
          (fun f g x ↦ f x (g x)) fv
      have h2 :
          fullApp BaseDom ⟨.arrow (.arrow τx τ₂) (.arrow τx τ₃), fun g x ↦ fv x (g x)⟩
            ⟨.arrow τx τ₂, gv⟩ =
          ⟨.arrow τx τ₃, fun x ↦ fv x (gv x)⟩ :=
        fullApp_mk BaseDom (τ₁ := .arrow τx τ₂) (τ₂ := .arrow τx τ₃)
          (fun g x ↦ fv x (g x)) gv
      have h3 :
          fullApp BaseDom ⟨.arrow τx τ₃, fun x ↦ fv x (gv x)⟩ ⟨τx, xv⟩ =
          ⟨τ₃, fv xv (gv xv)⟩ :=
        fullApp_mk BaseDom (τ₁ := τx) (τ₂ := τ₃) (fun x ↦ fv x (gv x)) xv
      have hr1 : fullApp BaseDom ⟨.arrow τx (.arrow τ₂ τ₃), fv⟩ ⟨τx, xv⟩ =
          ⟨.arrow τ₂ τ₃, fv xv⟩ := fullApp_mk BaseDom fv xv
      have hr2 : fullApp BaseDom ⟨.arrow τx τ₂, gv⟩ ⟨τx, xv⟩ = ⟨τ₂, gv xv⟩ :=
        fullApp_mk BaseDom gv xv
      have hr3 : fullApp BaseDom ⟨.arrow τ₂ τ₃, fv xv⟩ ⟨τ₂, gv xv⟩ = ⟨τ₃, fv xv (gv xv)⟩ :=
        fullApp_mk BaseDom (τ₁ := τ₂) (τ₂ := τ₃) (fv xv) (gv xv)
      rw [h1, h2, h3, hr1, hr2, hr3]
    constVal := fun c tyArgs h ↦ ⟨(sig c).instGround tyArgs h, interp c tyArgs h⟩
    constVal_mem := fun _ _ _ ↦ rfl }

/-- Application in `fullHenkinModel` agrees with ordinary Lean function application. -/
theorem fullHenkinModel_app {Base : Type uB} {Const : Type uC}
    {sig : Const → PolyScheme Base}
    (BaseDom : Base → Type uM) (hne : ∀ b, Nonempty (BaseDom b))
    (interp : (c : Const) → (tyArgs : List (GroundTy Base)) →
      (h : tyArgs.length = (sig c).arity) →
      FullDom BaseDom ((sig c).instGround tyArgs h))
    {τ₁ τ₂ : GroundTy Base} (f : FullDom BaseDom (.arrow τ₁ τ₂)) (x : FullDom BaseDom τ₁) :
    (fullHenkinModel BaseDom hne interp).app ⟨.arrow τ₁ τ₂, f⟩ ⟨τ₁, x⟩ = ⟨τ₂, f x⟩ :=
  fullApp_mk BaseDom f x

/-! ### Variable Assignments and Constant-Function Hierarchy -/

/-- A variable assignment mapping each typed free variable `(x, τ)` to a value in `M.Val`. -/
public abbrev VarAssign {Base : Type uB} {Const : Type uC} {sig : Const → PolyScheme Base}
    (M : HenkinModel Base Const sig) (TVar : Type uT) (Var : Type uV) :=
  Var → PolyTy Base TVar → M.Val

/-- A variable assignment `ρ` is well-typed with respect to ground type assignment `θ` when every
`ρ x τ` inhabits `M.InDom (tyGround θ τ)`. -/
public def VarAssign.WellTyped {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    {M : HenkinModel Base Const sig} (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) : Prop :=
  ∀ x τ, M.InDom (tyGround θ τ) (ρ x τ)

theorem VarAssign.wellTyped_iff {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} :
    ρ.WellTyped θ ↔ ∀ x τ, M.InDom (tyGround θ τ) (ρ x τ) := Iff.rfl

namespace HenkinModel

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- Canonical constant-function hierarchy `K_τ ∈ D_τ`: returns a fixed witness at base types
and constant functions `λ _. K_{τ₂}` at arrow types. -/
public noncomputable def constElem (M : HenkinModel Base Const sig) : GroundTy Base → M.Val
  | .base b => (M.nonempty (.base b)).choose
  | .arrow τ₁ τ₂ => M.app (M.combK τ₂ τ₁) (M.constElem τ₂)

/-- `constElem τ` inhabits `M.InDom τ`. -/
theorem constElem_mem (M : HenkinModel Base Const sig) :
    ∀ τ, M.InDom τ (M.constElem τ)
  | .base b => (M.nonempty (.base b)).choose_spec
  | .arrow τ₁ τ₂ => M.app_mem (M.combK_mem τ₂ τ₁) (M.constElem_mem τ₂)

/-- Applying `constElem (τ₁ → τ₂)` to any argument in `D_{τ₁}` yields `constElem τ₂`. -/
theorem app_constElem (M : HenkinModel Base Const sig) {τ₁ τ₂ : GroundTy Base} {x : M.Val}
    (hx : M.InDom τ₁ x) :
    M.app (M.constElem (.arrow τ₁ τ₂)) x = M.constElem τ₂ := by
  exact M.app_combK (M.constElem_mem τ₂) hx

/-- Constant-function variable assignment sending every `(x, τ)` to `constElem (tyGround θ τ)`. -/
public noncomputable def constAssign (M : HenkinModel Base Const sig)
    (θ : TVar → GroundTy Base) : VarAssign M TVar Var :=
  fun _ τ ↦ M.constElem (tyGround θ τ)

/-- `constAssign M θ` is well-typed with respect to `θ`. -/
theorem constAssign_wellTyped (M : HenkinModel Base Const sig) (θ : TVar → GroundTy Base) :
    (M.constAssign (Var := Var) θ).WellTyped θ :=
  fun _ τ ↦ M.constElem_mem (tyGround θ τ)

end HenkinModel

/-! ### Combinator Bracket Abstraction and Term Evaluation -/

/-- Internal typed combinator expressions used to construct `eval` from `combK` and `combS`. -/
private inductive CombTerm (Base : Type uB) (TVar : Type uT) (Const : Type uC) (Var : Type uV)
  | fvar (x : Var) (polyTy : PolyTy Base TVar) (groundTy : GroundTy Base)
  | bvar (i : ℕ) (groundTy : GroundTy Base)
  | const (c : Const) (tyArgs : List (GroundTy Base)) (groundTy : GroundTy Base)
  | app (s t : CombTerm Base TVar Const Var) (argTy resTy : GroundTy Base)
  | combK (τ₁ τ₂ : GroundTy Base)
  | combS (τ₁ τ₂ τ₃ : GroundTy Base)

namespace CombTerm

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- Ground type annotated on a `CombTerm`. -/
private def ty : CombTerm Base TVar Const Var → GroundTy Base
  | .fvar _ _ gty => gty
  | .bvar _ gty => gty
  | .const _ _ gty => gty
  | .app _ _ _ resTy => resTy
  | .combK τ₁ τ₂ => .arrow τ₁ (.arrow τ₂ τ₁)
  | .combS τ₁ τ₂ τ₃ =>
    .arrow (.arrow τ₁ (.arrow τ₂ τ₃)) (.arrow (.arrow τ₁ τ₂) (.arrow τ₁ τ₃))

/-- Well-typedness of a combinator term in ground context `Γ`. -/
private inductive WellTyped (sig : Const → PolyScheme Base) (θ : TVar → GroundTy Base) :
    List (GroundTy Base) → CombTerm Base TVar Const Var → Prop
  | fvar (Γ x pty) : WellTyped sig θ Γ (.fvar x pty (tyGround θ pty))
  | bvar {Γ i gty} (h : Γ[i]? = some gty) : WellTyped sig θ Γ (.bvar i gty)
  | const {Γ c args} (hlen : args.length = (sig c).arity) :
      WellTyped sig θ Γ (.const c args ((sig c).instGround args hlen))
  | app {Γ s t τ₁ τ₂} (hs : WellTyped sig θ Γ s) (ht : WellTyped sig θ Γ t)
      (hty_s : s.ty = .arrow τ₁ τ₂) (hty_t : t.ty = τ₁) :
      WellTyped sig θ Γ (.app s t τ₁ τ₂)
  | combK (Γ τ₁ τ₂) : WellTyped sig θ Γ (.combK τ₁ τ₂)
  | combS (Γ τ₁ τ₂ τ₃) : WellTyped sig θ Γ (.combS τ₁ τ₂ τ₃)

/-- Identity combinator `I_{τ₀} = S K K : τ₀ → τ₀`. -/
private def combI (τ₀ : GroundTy Base) : CombTerm Base TVar Const Var :=
  .app
    (.app (.combS τ₀ (.arrow τ₀ τ₀) τ₀) (.combK τ₀ (.arrow τ₀ τ₀))
      (.arrow τ₀ (.arrow (.arrow τ₀ τ₀) τ₀))
      (.arrow (.arrow τ₀ (.arrow τ₀ τ₀)) (.arrow τ₀ τ₀)))
    (.combK τ₀ τ₀)
    (.arrow τ₀ (.arrow τ₀ τ₀))
    (.arrow τ₀ τ₀)

/-- Bracket abstraction eliminating De Bruijn index `0` of ground type `τ₀`. -/
private def abstract (τ₀ : GroundTy Base) :
    CombTerm Base TVar Const Var → CombTerm Base TVar Const Var
  | .fvar x pty gty => .app (.combK gty τ₀) (.fvar x pty gty) gty (.arrow τ₀ gty)
  | .bvar 0 _ => combI τ₀
  | .bvar (i + 1) gty => .app (.combK gty τ₀) (.bvar i gty) gty (.arrow τ₀ gty)
  | .const c args gty => .app (.combK gty τ₀) (.const c args gty) gty (.arrow τ₀ gty)
  | .combK τ₁ τ₂ =>
    let gty := .arrow τ₁ (.arrow τ₂ τ₁)
    .app (.combK gty τ₀) (.combK τ₁ τ₂) gty (.arrow τ₀ gty)
  | .combS τ₁ τ₂ τ₃ =>
    let gty := .arrow (.arrow τ₁ (.arrow τ₂ τ₃)) (.arrow (.arrow τ₁ τ₂) (.arrow τ₁ τ₃))
    .app (.combK gty τ₀) (.combS τ₁ τ₂ τ₃) gty (.arrow τ₀ gty)
  | .app s t τ₁ τ₂ =>
    .app
      (.app (.combS τ₀ τ₁ τ₂) (abstract τ₀ s)
        (.arrow τ₀ (.arrow τ₁ τ₂)) (.arrow (.arrow τ₀ τ₁) (.arrow τ₀ τ₂)))
      (abstract τ₀ t)
      (.arrow τ₀ τ₁)
      (.arrow τ₀ τ₂)

private theorem abstract_ty {θ : TVar → GroundTy Base} {Γ : List (GroundTy Base)}
    {τ₀ : GroundTy Base} {e : CombTerm Base TVar Const Var}
    (he : WellTyped sig θ (τ₀ :: Γ) e) :
    (abstract τ₀ e).ty = .arrow τ₀ e.ty := by
  cases he with
  | bvar hb =>
    rename_i i gty
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      rfl
    | succ j => rfl
  | fvar | const | app | combK | combS => rfl

private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  induction h generalizing i with
  | nil => cases h₁
  | cons hr _ ih =>
    cases i with
    | zero => exact hr
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private theorem forall₂_append {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

private theorem abstract_wellTyped {θ : TVar → GroundTy Base} {Γ : List (GroundTy Base)}
    {τ₀ : GroundTy Base} {e : CombTerm Base TVar Const Var}
    (he : WellTyped sig θ (τ₀ :: Γ) e) :
    WellTyped sig θ Γ (abstract τ₀ e) := by
  induction he with
  | fvar x pty => exact .app (.combK _ _ _) (.fvar _ x pty) rfl rfl
  | bvar hb =>
    rename_i i gty
    cases i with
    | zero =>
      exact .app (.app (.combS _ _ _ _) (.combK _ _ _) rfl rfl) (.combK _ _ _) rfl rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at hb
      exact .app (.combK _ _ _) (.bvar hb) rfl rfl
  | const hlen => exact .app (.combK _ _ _) (.const hlen) rfl rfl
  | app hs ht hty_s hty_t ihs iht =>
    rename_i s t τ₁ τ₂
    have hs_ty : (abstract τ₀ s).ty = .arrow τ₀ (.arrow τ₁ τ₂) := by
      rw [abstract_ty hs, hty_s]
    have ht_ty : (abstract τ₀ t).ty = .arrow τ₀ τ₁ := by
      rw [abstract_ty ht, hty_t]
    exact .app (.app (.combS _ _ _ _) ihs rfl hs_ty) iht rfl ht_ty
  | combK τ₁ τ₂ => exact .app (.combK _ _ _) (.combK _ τ₁ τ₂) rfl rfl
  | combS τ₁ τ₂ τ₃ => exact .app (.combK _ _ _) (.combS _ τ₁ τ₂ τ₃) rfl rfl

/-- Evaluate a combinator term in Henkin model `M`. -/
private def evalComb (M : HenkinModel Base Const sig)
    (ρ : VarAssign M TVar Var) (γ : List M.Val) :
    CombTerm Base TVar Const Var → Option M.Val
  | .fvar x pty _ => some (ρ x pty)
  | .bvar i _ => γ[i]?
  | .const c args _ =>
    if h : args.length = (sig c).arity then some (M.constVal c args h) else none
  | .app s t _ _ =>
    match evalComb M ρ γ s, evalComb M ρ γ t with
    | some vs, some vt => some (M.app vs vt)
    | _, _ => none
  | .combK τ₁ τ₂ => some (M.combK τ₁ τ₂)
  | .combS τ₁ τ₂ τ₃ => some (M.combS τ₁ τ₂ τ₃)

private theorem evalComb_spec {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {Γ : List (GroundTy Base)} {γ : List M.Val}
    {e : CombTerm Base TVar Const Var}
    (he : WellTyped sig θ Γ e) (hρ : ρ.WellTyped θ) (hγ : List.Forall₂ M.InDom Γ γ) :
    ∃ v, evalComb M ρ γ e = some v ∧ M.InDom e.ty v := by
  induction he with
  | fvar x pty => exact ⟨ρ x pty, rfl, hρ x pty⟩
  | bvar hb =>
    rename_i i gty
    have hlt : i < Γ.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
    have hlt' : i < γ.length := hγ.length_eq ▸ hlt
    refine ⟨γ[i], List.getElem?_eq_getElem hlt', ?_⟩
    have hdom := forall₂_getElem hγ i hlt hlt'
    have hge_eq : Γ[i] = gty := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb)
    exact hge_eq ▸ hdom
  | const hlen =>
    exact ⟨M.constVal _ _ hlen, dite_eq_left hlen, M.constVal_mem _ _ hlen⟩
  | app hs ht hty_s hty_t ihs iht =>
    obtain ⟨vs, hvs, hms⟩ := ihs
    obtain ⟨vt, hvt, hmt⟩ := iht
    rw [hty_s] at hms
    rw [hty_t] at hmt
    exact ⟨M.app vs vt, by simp [evalComb, hvs, hvt], M.app_mem hms hmt⟩
  | combK τ₁ τ₂ => exact ⟨M.combK τ₁ τ₂, rfl, M.combK_mem τ₁ τ₂⟩
  | combS τ₁ τ₂ τ₃ => exact ⟨M.combS τ₁ τ₂ τ₃, rfl, M.combS_mem τ₁ τ₂ τ₃⟩

private theorem evalComb_abstract {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {Γ : List (GroundTy Base)} {γ : List M.Val}
    {τ₀ : GroundTy Base} {d : M.Val} {e : CombTerm Base TVar Const Var}
    (he : WellTyped sig θ (τ₀ :: Γ) e) (hρ : ρ.WellTyped θ) (hγ : List.Forall₂ M.InDom Γ γ)
    (hd : M.InDom τ₀ d) :
    ∀ v, evalComb M ρ γ (abstract τ₀ e) = some v →
      evalComb M ρ (d :: γ) e = some (M.app v d) := by
  induction he with
  | fvar x pty =>
    intro v hv
    simp only [abstract, evalComb, Option.some.injEq] at hv ⊢
    rw [← hv, M.app_combK (hρ x pty) hd]
  | bvar hb =>
    rename_i i gty
    intro v hv
    cases i with
    | zero =>
      simp only [abstract, combI, evalComb, Option.some.injEq] at hv
      simp only [evalComb, List.getElem?_cons_zero, Option.some.injEq]
      rw [← hv, M.app_combS (M.combK_mem τ₀ (.arrow τ₀ τ₀)) (M.combK_mem τ₀ τ₀) hd,
        M.app_combK hd (M.app_mem (M.combK_mem τ₀ τ₀) hd)]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hb
      have hlt : j < Γ.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hb
        cases hb
      have hlt' : j < γ.length := hγ.length_eq ▸ hlt
      have hdom : M.InDom gty γ[j] := by
        have hmem := forall₂_getElem hγ j hlt hlt'
        have hge_eq : Γ[j] = gty := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb)
        exact hge_eq ▸ hmem
      simp only [abstract, evalComb, List.getElem?_eq_getElem hlt', Option.some.injEq] at hv
      simp only [evalComb, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt',
        Option.some.injEq]
      rw [← hv, M.app_combK hdom hd]
  | const hlen =>
    intro v hv
    simp only [abstract, evalComb, dite_eq_left hlen, Option.some.injEq] at hv ⊢
    rw [← hv, M.app_combK (M.constVal_mem _ _ hlen) hd]
  | app hs ht hty_s hty_t ihs iht =>
    intro v hv
    rename_i s t τ₁ τ₂
    have hs_wt := abstract_wellTyped hs
    have ht_wt := abstract_wellTyped ht
    obtain ⟨vs, hvs, hms⟩ := evalComb_spec hs_wt hρ hγ
    obtain ⟨vt, hvt, hmt⟩ := evalComb_spec ht_wt hρ hγ
    have hs_ty : (abstract τ₀ s).ty = .arrow τ₀ (.arrow τ₁ τ₂) := by
      rw [abstract_ty hs, hty_s]
    have ht_ty : (abstract τ₀ t).ty = .arrow τ₀ τ₁ := by
      rw [abstract_ty ht, hty_t]
    rw [hs_ty] at hms
    rw [ht_ty] at hmt
    simp only [abstract, evalComb, hvs, hvt, Option.some.injEq] at hv
    have hbody_s := ihs vs hvs
    have hbody_t := iht vt hvt
    simp only [evalComb, hbody_s, hbody_t, Option.some.injEq]
    rw [← hv, M.app_combS hms hmt hd]
  | combK τ₁ τ₂ =>
    intro v hv
    simp only [abstract, evalComb, Option.some.injEq] at hv ⊢
    rw [← hv, M.app_combK (M.combK_mem τ₁ τ₂) hd]
  | combS τ₁ τ₂ τ₃ =>
    intro v hv
    simp only [abstract, evalComb, Option.some.injEq] at hv ⊢
    rw [← hv, M.app_combK (M.combS_mem τ₁ τ₂ τ₃) hd]

/-- Compile a higher-order term to a `CombTerm` under ground type assignment `θ` and ground
bound-variable context `Γ`. -/
private noncomputable def toComb (sig : Const → PolyScheme Base) (θ : TVar → GroundTy Base)
    (Γ : List (GroundTy Base)) : Term Base TVar Const Var → Option (CombTerm Base TVar Const Var)
  | .fvar x τ => some (.fvar x τ (tyGround θ τ))
  | .bvar i => (Γ[i]?).map (.bvar i)
  | .const c args =>
    if h : args.length = (sig c).arity then
      let gargs := args.map (tyGround θ)
      some (.const c gargs ((sig c).instGround gargs (by simp [gargs, h])))
    else none
  | .app s t =>
    match toComb sig θ Γ s, toComb sig θ Γ t with
    | some cs, some ct =>
      match cs.ty with
      | .arrow τ₁ τ₂ =>
        @ite _ (ct.ty = τ₁) (Classical.propDecidable _) (some (.app cs ct τ₁ τ₂)) none
      | _ => none
    | _, _ => none
  | .lam τ body =>
    let τ' := tyGround θ τ
    (toComb sig θ (τ' :: Γ) body).map (abstract τ')

private theorem toComb_spec {θ : TVar → GroundTy Base} {Γ : List (PolyTy Base TVar)}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) :
    ∃ e, toComb sig θ (Γ.map (tyGround θ)) t = some e ∧
      WellTyped sig θ (Γ.map (tyGround θ)) e ∧ e.ty = tyGround θ τ := by
  induction ht with
  | fvar _ x τ => exact ⟨_, rfl, .fvar _ x τ, rfl⟩
  | bvar hb =>
    rename_i Γ' i τ'
    refine ⟨.bvar i (tyGround θ τ'), ?_, .bvar (by simp [hb]), rfl⟩
    simp [toComb, hb]
  | const hlen =>
    rename_i Γ' c args
    have hlen' : (args.map (tyGround θ)).length = (sig c).arity := by simp [hlen]
    refine ⟨.const c (args.map (tyGround θ)) ((sig c).instGround _ hlen'), ?_, .const hlen', ?_⟩
    · dsimp only [toComb]
      rw [dite_eq_left hlen]
    · exact (PolyScheme.tyGround_inst (sig c) θ args hlen).symm
  | app hs ht ihs iht =>
    obtain ⟨cs, hcs, hws, htys⟩ := ihs
    obtain ⟨ct, hct, hwt, htyt⟩ := iht
    refine ⟨.app cs ct _ _, ?_, .app hws hwt htys htyt, rfl⟩
    simp [toComb, hcs, hct, htys, htyt]
  | lam hbody ih =>
    obtain ⟨cb, hcb, hwb, htyb⟩ := ih
    simp only [List.map_cons] at hcb hwb
    refine ⟨abstract (tyGround θ _) cb, ?_, abstract_wellTyped hwb, ?_⟩
    · simp only [toComb, hcb, Option.map_some]
    · rw [abstract_ty hwb, htyb]
      rfl

end CombTerm

/-! ### Public Evaluation API and Fundamental Semantic Laws -/

/-- Evaluate a higher-order term `t` in Henkin model `M` under ground type assignment `θ`,
free-variable assignment `ρ`, ground bound-variable context `Γ`, and bound-variable values `γ`. -/
public noncomputable def eval {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    (M : HenkinModel Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) (Γ : List (GroundTy Base)) (γ : List M.Val)
    (t : Term Base TVar Const Var) : Option M.Val :=
  match CombTerm.toComb sig θ Γ t with
  | some e => CombTerm.evalComb M ρ γ e
  | none => none

/-- Evaluate a bound-closed term in Henkin model `M` under `(θ, ρ)`. -/
public noncomputable abbrev evalClosed {Base : Type uB} {TVar : Type uT} {Const : Type uC}
    {Var : Type uV} {sig : Const → PolyScheme Base}
    (M : HenkinModel Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) (t : Term Base TVar Const Var) : Option M.Val :=
  eval M θ ρ [] [] t

section EvalLaws

variable {Base : Type uB} {TVar TVar₁ TVar₂ : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base} {M : HenkinModel Base Const sig}

/-- Every well-typed term evaluates to `some v` with `M.InDom (tyGround θ τ) v`. -/
theorem eval_eq_some {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) (hρ : ρ.WellTyped θ)
    (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ) :
    ∃ v, eval M θ ρ (Γ.map (tyGround θ)) γ t = some v ∧ M.InDom (tyGround θ τ) v := by
  obtain ⟨e, he, hwe, hty⟩ := CombTerm.toComb_spec (θ := θ) ht
  obtain ⟨v, hv, hdom⟩ := CombTerm.evalComb_spec hwe hρ hγ
  exact ⟨v, by simp [eval, he, hv], hty ▸ hdom⟩

/-- Closed well-typed terms evaluate to `some v` with `M.InDom (tyGround θ τ) v`. -/
theorem evalClosed_eq_some {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig [] t τ) (hρ : ρ.WellTyped θ) :
    ∃ v, evalClosed M θ ρ t = some v ∧ M.InDom (tyGround θ τ) v :=
  eval_eq_some ht hρ List.Forall₂.nil

@[simp]
theorem eval_fvar (θ : TVar → GroundTy Base) (ρ : VarAssign M TVar Var)
    (Γ : List (GroundTy Base)) (γ : List M.Val) (x : Var) (τ : PolyTy Base TVar) :
    eval M θ ρ Γ γ (.fvar x τ) = some (ρ x τ) := by
  simp [eval, CombTerm.toComb, CombTerm.evalComb]

theorem eval_bvar {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (GroundTy Base)} {γ : List M.Val} {i : ℕ} {gty : GroundTy Base}
    (h : Γ[i]? = some gty) :
    eval M θ ρ Γ γ (.bvar i) = γ[i]? := by
  simp [eval, CombTerm.toComb, h, CombTerm.evalComb]

theorem eval_const {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (GroundTy Base)} {γ : List M.Val} {c : Const}
    {args : List (PolyTy Base TVar)} (hlen : args.length = (sig c).arity) :
    eval M θ ρ Γ γ (.const c args) =
      some (M.constVal c (args.map (tyGround θ)) (by simp [hlen])) := by
  simp [eval, CombTerm.toComb, hlen, CombTerm.evalComb]

theorem eval_app {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {s t : Term Base TVar Const Var} {τ₁ τ₂ : PolyTy Base TVar}
    (hs : HasType sig Γ s (.arrow τ₁ τ₂)) (ht : HasType sig Γ t τ₁)
    (hρ : ρ.WellTyped θ) (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ) :
    ∃ vs vt,
      eval M θ ρ (Γ.map (tyGround θ)) γ s = some vs ∧
      eval M θ ρ (Γ.map (tyGround θ)) γ t = some vt ∧
      M.InDom (tyGround θ (.arrow τ₁ τ₂)) vs ∧
      M.InDom (tyGround θ τ₁) vt ∧
      eval M θ ρ (Γ.map (tyGround θ)) γ (.app s t) = some (M.app vs vt) := by
  obtain ⟨cs, hcs, hws, htys⟩ := CombTerm.toComb_spec (θ := θ) hs
  obtain ⟨ct, hct, hwt, htyt⟩ := CombTerm.toComb_spec (θ := θ) ht
  obtain ⟨vs, hvs, hms⟩ := CombTerm.evalComb_spec hws hρ hγ
  obtain ⟨vt, hvt, hmt⟩ := CombTerm.evalComb_spec hwt hρ hγ
  refine ⟨vs, vt, by simp [eval, hcs, hvs], by simp [eval, hct, hvt],
    htys ▸ hms, htyt ▸ hmt, ?_⟩
  simp [eval, CombTerm.toComb, hcs, hct, htys, htyt, CombTerm.evalComb, hvs, hvt]

/-- Evaluation of a well-typed closed application `s t` applies `M.app` to the denotations of `s`
and `t`. -/
theorem evalClosed_app {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {s t : Term Base TVar Const Var} {τ₁ τ₂ : PolyTy Base TVar}
    (hs : HasType sig [] s (.arrow τ₁ τ₂)) (ht : HasType sig [] t τ₁)
    (hρ : ρ.WellTyped θ) :
    ∃ vs vt,
      evalClosed M θ ρ s = some vs ∧
      evalClosed M θ ρ t = some vt ∧
      M.InDom (tyGround θ (.arrow τ₁ τ₂)) vs ∧
      M.InDom (tyGround θ τ₁) vt ∧
      evalClosed M θ ρ (.app s t) = some (M.app vs vt) := by
  simpa [evalClosed] using eval_app hs ht hρ List.Forall₂.nil

theorem eval_lam_app {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {τ₁ τ₂ : PolyTy Base TVar} {body : Term Base TVar Const Var}
    (hbody : HasType sig (τ₁ :: Γ) body τ₂)
    (hρ : ρ.WellTyped θ) (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ)
    {v d : M.Val}
    (hlam : eval M θ ρ (Γ.map (tyGround θ)) γ (.lam τ₁ body) = some v)
    (hd : M.InDom (tyGround θ τ₁) d) :
    eval M θ ρ ((τ₁ :: Γ).map (tyGround θ)) (d :: γ) body = some (M.app v d) := by
  obtain ⟨cb, hcb, hwb, _⟩ := CombTerm.toComb_spec (θ := θ) hbody
  simp only [List.map_cons] at hcb hwb ⊢
  simp only [eval, CombTerm.toComb, hcb, Option.map_some] at hlam
  have happ := CombTerm.evalComb_abstract hwb hρ hγ hd v hlam
  simpa [eval, hcb] using happ

/-- Weakening preserves term denotation when bound variables are shifted accordingly. -/
theorem eval_shift {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ₁ Δ Γ₂ : List (PolyTy Base TVar)} {γ₁ δ γ₂ : List M.Val}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig (Γ₁ ++ Γ₂) t τ) (hρ : ρ.WellTyped θ)
    (hγ₁ : List.Forall₂ M.InDom (Γ₁.map (tyGround θ)) γ₁)
    (hδ : List.Forall₂ M.InDom (Δ.map (tyGround θ)) δ)
    (hγ₂ : List.Forall₂ M.InDom (Γ₂.map (tyGround θ)) γ₂) :
    eval M θ ρ ((Γ₁ ++ Δ ++ Γ₂).map (tyGround θ)) (γ₁ ++ δ ++ γ₂)
      (t.shift Δ.length Γ₁.length) =
      eval M θ ρ ((Γ₁ ++ Γ₂).map (tyGround θ)) (γ₁ ++ γ₂) t := by
  generalize hctx : Γ₁ ++ Γ₂ = Γ at ht
  induction ht generalizing Γ₁ γ₁ with
  | fvar _ x τ => simp
  | bvar hb =>
    subst hctx
    rename_i i τ'
    have hΓ₁ : (Γ₁.map (tyGround θ)).length = γ₁.length := hγ₁.length_eq
    have hΔ : (Δ.map (tyGround θ)).length = δ.length := hδ.length_eq
    simp only [List.length_map] at hΓ₁ hΔ
    rw [Term.shift_bvar]
    have hb_map : ((Γ₁ ++ Γ₂).map (tyGround θ))[i]? = some (tyGround θ τ') := by
      rw [List.getElem?_map, hb]; rfl
    rw [eval_bvar hb_map]
    by_cases hle : Γ₁.length ≤ i
    · rw [ite_eq_left hle]
      have h1 : (Γ₁ ++ Γ₂)[i]? = Γ₂[i - Γ₁.length]? := List.getElem?_append_right hle
      have hb' : ((Γ₁ ++ Δ ++ Γ₂).map (tyGround θ))[i + Δ.length]? = some (tyGround θ τ') := by
        rw [List.getElem?_map, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append]
        have hsub : i + Δ.length - (Γ₁.length + Δ.length) = i - Γ₁.length := by omega
        rw [hsub, ← h1, hb]
        rfl
      rw [eval_bvar hb']
      rw [List.getElem?_append_right (by simp [← hΓ₁, ← hΔ]; omega)]
      rw [List.getElem?_append_right (by omega)]
      simp only [List.length_append, ← hΓ₁, ← hΔ]
      congr 1; omega
    · rw [ite_eq_right hle]
      have hlt : i < Γ₁.length := by omega
      have hb' : ((Γ₁ ++ Δ ++ Γ₂).map (tyGround θ))[i]? = some (tyGround θ τ') := by
        rw [List.getElem?_map, List.append_assoc, List.getElem?_append_left hlt]
        rw [List.getElem?_append_left hlt] at hb
        rw [hb]; rfl
      rw [eval_bvar hb']
      rw [List.append_assoc, List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega)]
  | const hlen =>
    rw [Term.shift_const, eval_const hlen, eval_const hlen]
  | app hs ht ihs iht =>
    subst hctx
    have hγ_old := CombTerm.forall₂_append hγ₁ hγ₂
    have hγ_new := CombTerm.forall₂_append (CombTerm.forall₂_append hγ₁ hδ) hγ₂
    rw [← List.map_append] at hγ_old
    rw [← List.map_append, ← List.map_append] at hγ_new
    obtain ⟨vs, vt, hvs, hvt, _, _, happ⟩ := eval_app hs ht hρ hγ_old
    obtain ⟨vs', vt', hvs', hvt', _, _, happ'⟩ :=
      eval_app (hs.weaken_insert (Δ := Δ)) (ht.weaken_insert (Δ := Δ)) hρ hγ_new
    have hs_eq : vs' = vs :=
      Option.some.inj (hvs'.symm.trans ((ihs hγ₁ rfl).trans hvs))
    have ht_eq : vt' = vt :=
      Option.some.inj (hvt'.symm.trans ((iht hγ₁ rfl).trans hvt))
    rw [Term.shift_app, happ', happ, hs_eq, ht_eq]
  | lam hbody ih =>
    subst hctx
    rename_i τ₁ τ₂ body
    have hγ_old := CombTerm.forall₂_append hγ₁ hγ₂
    have hγ_new := CombTerm.forall₂_append (CombTerm.forall₂_append hγ₁ hδ) hγ₂
    rw [← List.map_append] at hγ_old
    rw [← List.map_append, ← List.map_append] at hγ_new
    obtain ⟨v_old, hv_old, hm_old⟩ := eval_eq_some (.lam hbody) hρ hγ_old
    obtain ⟨v_new, hv_new, hm_new⟩ :=
      eval_eq_some ((HasType.lam hbody).weaken_insert (Δ := Δ)) hρ hγ_new
    rw [Term.shift_lam] at hv_new ⊢
    rw [hv_old, hv_new]
    congr 1
    apply M.ext hm_new hm_old
    intro d hd
    have h1 := eval_lam_app (hbody.weaken_insert (Γ₁ := τ₁ :: Γ₁) (Δ := Δ))
      hρ hγ_new hv_new hd
    have h2 := eval_lam_app hbody hρ hγ_old hv_old hd
    have hstep := ih (Γ₁ := τ₁ :: Γ₁) (γ₁ := d :: γ₁) (List.Forall₂.cons hd hγ₁) rfl
    exact Option.some.inj (h1.symm.trans (hstep.trans h2))

/-- Denotation of a bound-closed term is invariant under arbitrary bound-variable environments. -/
theorem eval_closed_env {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig [] t τ) (hρ : ρ.WellTyped θ)
    (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ) :
    eval M θ ρ (Γ.map (tyGround θ)) γ t = evalClosed M θ ρ t := by
  have hsh := eval_shift (Γ₁ := []) (Δ := Γ) (Γ₂ := []) (γ₁ := []) (δ := γ) (γ₂ := [])
    ht hρ List.Forall₂.nil hγ List.Forall₂.nil
  simp only [List.nil_append, List.append_nil, List.length_nil] at hsh
  rwa [ht.shift_eq_self_of_hasType_nil Γ.length] at hsh

/-- Semantic substitution for De Bruijn bound variables. -/
theorem eval_substBVar {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ₁ Γ₂ : List (PolyTy Base TVar)} {γ₁ γ₂ : List M.Val}
    {σ₀ τ : PolyTy Base TVar} {t u : Term Base TVar Const Var} {vu : M.Val}
    (ht : HasType sig (Γ₁ ++ σ₀ :: Γ₂) t τ)
    (hu : HasType sig (Γ₁ ++ Γ₂) u σ₀)
    (hρ : ρ.WellTyped θ)
    (hγ₁ : List.Forall₂ M.InDom (Γ₁.map (tyGround θ)) γ₁)
    (hγ₂ : List.Forall₂ M.InDom (Γ₂.map (tyGround θ)) γ₂)
    (hvu : eval M θ ρ ((Γ₁ ++ Γ₂).map (tyGround θ)) (γ₁ ++ γ₂) u = some vu)
    (hvu_dom : M.InDom (tyGround θ σ₀) vu) :
    eval M θ ρ ((Γ₁ ++ Γ₂).map (tyGround θ)) (γ₁ ++ γ₂) (t.substBVar Γ₁.length u) =
      eval M θ ρ ((Γ₁ ++ σ₀ :: Γ₂).map (tyGround θ)) (γ₁ ++ vu :: γ₂) t := by
  generalize hctx : Γ₁ ++ σ₀ :: Γ₂ = Γ at ht
  induction ht generalizing Γ₁ γ₁ u vu with
  | fvar _ x τ => simp
  | bvar hb =>
    subst hctx
    rename_i i τ'
    have hΓ₁ : (Γ₁.map (tyGround θ)).length = γ₁.length := hγ₁.length_eq
    simp only [List.length_map] at hΓ₁
    have hb_map : ((Γ₁ ++ σ₀ :: Γ₂).map (tyGround θ))[i]? = some (tyGround θ τ') := by
      rw [List.getElem?_map, hb]; rfl
    rw [eval_bvar hb_map, Term.substBVar_bvar]
    by_cases heq : i = Γ₁.length
    · subst heq
      rw [ite_eq_left rfl, hvu, List.getElem?_append_right (by omega)]
      simp [hΓ₁]
    · rw [ite_eq_right heq]
      by_cases hgt : Γ₁.length < i
      · rw [ite_eq_left hgt]
        have hpos : 0 < i - Γ₁.length := by omega
        obtain ⟨j, hj⟩ : ∃ j, i - Γ₁.length = j + 1 := ⟨i - Γ₁.length - 1, by omega⟩
        rw [List.getElem?_append_right (le_of_lt hgt), hj, List.getElem?_cons_succ] at hb
        have hb' : ((Γ₁ ++ Γ₂).map (tyGround θ))[i - 1]? = some (tyGround θ τ') := by
          rw [List.getElem?_map, List.getElem?_append_right (by omega)]
          have hj' : i - 1 - Γ₁.length = j := by omega
          rw [hj', hb]; rfl
        rw [eval_bvar hb']
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hj1 : i - 1 - γ₁.length = j := by omega
        have hj2 : i - γ₁.length = j + 1 := by omega
        rw [hj1, hj2, List.getElem?_cons_succ]
      · rw [ite_eq_right hgt]
        have hlt : i < Γ₁.length := by omega
        rw [List.getElem?_append_left hlt] at hb
        have hb' : ((Γ₁ ++ Γ₂).map (tyGround θ))[i]? = some (tyGround θ τ') := by
          rw [List.getElem?_map, List.getElem?_append_left hlt, hb]; rfl
        rw [eval_bvar hb']
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | const hlen =>
    rw [Term.substBVar_const, eval_const hlen, eval_const hlen]
  | app hs ht ihs iht =>
    subst hctx
    have hγ_sub := CombTerm.forall₂_append hγ₁ hγ₂
    have hγ_orig := CombTerm.forall₂_append hγ₁ (List.Forall₂.cons hvu_dom hγ₂)
    rw [← List.map_append] at hγ_sub
    have hmap : (Γ₁ ++ σ₀ :: Γ₂).map (tyGround θ) =
        Γ₁.map (tyGround θ) ++ tyGround θ σ₀ :: Γ₂.map (tyGround θ) := by simp
    rw [← hmap] at hγ_orig
    obtain ⟨vs, vt, hvs, hvt, _, _, happ⟩ := eval_app hs ht hρ hγ_orig
    obtain ⟨vs', vt', hvs', hvt', _, _, happ'⟩ :=
      eval_app (hs.substBVar hu) (ht.substBVar hu) hρ hγ_sub
    have hs_eq : vs' = vs :=
      Option.some.inj (hvs'.symm.trans ((ihs hu hγ₁ hvu hvu_dom rfl).trans hvs))
    have ht_eq : vt' = vt :=
      Option.some.inj (hvt'.symm.trans ((iht hu hγ₁ hvu hvu_dom rfl).trans hvt))
    rw [Term.substBVar_app, happ', happ, hs_eq, ht_eq]
  | lam hbody ih =>
    subst hctx
    rename_i τ₁ τ₂ body
    have hγ_sub := CombTerm.forall₂_append hγ₁ hγ₂
    have hγ_orig := CombTerm.forall₂_append hγ₁ (List.Forall₂.cons hvu_dom hγ₂)
    rw [← List.map_append] at hγ_sub
    have hmap : (Γ₁ ++ σ₀ :: Γ₂).map (tyGround θ) =
        Γ₁.map (tyGround θ) ++ tyGround θ σ₀ :: Γ₂.map (tyGround θ) := by simp
    rw [← hmap] at hγ_orig
    obtain ⟨v_orig, hv_orig, hm_orig⟩ := eval_eq_some (.lam hbody) hρ hγ_orig
    obtain ⟨v_sub, hv_sub, hm_sub⟩ :=
      eval_eq_some ((HasType.lam hbody).substBVar hu) hρ hγ_sub
    rw [Term.substBVar_lam] at hv_sub ⊢
    rw [hv_orig, hv_sub]
    congr 1
    apply M.ext hm_sub hm_orig
    intro d hd
    have hu' : HasType sig (τ₁ :: (Γ₁ ++ Γ₂)) (u.shift 1 0) σ₀ :=
      hu.weaken_insert (Γ₁ := []) (Δ := [τ₁])
    have hvu' : eval M θ ρ ((τ₁ :: (Γ₁ ++ Γ₂)).map (tyGround θ)) (d :: (γ₁ ++ γ₂))
        (u.shift 1 0) = some vu := by
      have hsh := eval_shift (Γ₁ := []) (Δ := [τ₁]) (Γ₂ := Γ₁ ++ Γ₂)
        (γ₁ := []) (δ := [d]) (γ₂ := γ₁ ++ γ₂) hu hρ
        List.Forall₂.nil (List.Forall₂.cons hd List.Forall₂.nil) hγ_sub
      simpa using hsh.trans hvu
    have h1 := eval_lam_app (hbody.substBVar (Γ₁ := τ₁ :: Γ₁) hu') hρ hγ_sub hv_sub hd
    have h2 := eval_lam_app hbody hρ hγ_orig hv_orig hd
    have hstep := ih (Γ₁ := τ₁ :: Γ₁) (γ₁ := d :: γ₁) hu' (List.Forall₂.cons hd hγ₁)
      hvu' hvu_dom rfl
    exact Option.some.inj (h1.symm.trans (hstep.trans h2))

/-- Single-step β-reduction preserves Henkin denotation. -/
theorem eval_betaStep {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {s t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (hs : HasType sig Γ s τ) (hstep : Term.BetaStep s t)
    (hρ : ρ.WellTyped θ) (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ) :
    eval M θ ρ (Γ.map (tyGround θ)) γ s = eval M θ ρ (Γ.map (tyGround θ)) γ t := by
  induction hstep generalizing Γ γ τ with
  | beta τ₁ body u =>
    cases hs with
    | app hlam hu =>
      cases hlam with
      | lam hbody =>
        obtain ⟨vl, vu, hvl, hvu, _, hmu, happ⟩ := eval_app (.lam hbody) hu hρ hγ
        rw [happ]
        have h1 := eval_lam_app hbody hρ hγ hvl hmu
        have h2 := eval_substBVar (Γ₁ := []) (Γ₂ := Γ) (γ₁ := []) (γ₂ := γ)
          hbody hu hρ List.Forall₂.nil hγ hvu hmu
        exact h1.symm.trans h2.symm
  | appL u _ ih =>
    cases hs with
    | app hs₁ hu =>
      have ht₁ := hs₁.betaStep (by assumption)
      obtain ⟨vs, vu, hvs, hvu, _, _, happ⟩ := eval_app hs₁ hu hρ hγ
      obtain ⟨vs', vu', hvs', hvu', _, _, happ'⟩ := eval_app ht₁ hu hρ hγ
      have h1 : vs = vs' := Option.some.inj (hvs.symm.trans ((ih hs₁ hγ).trans hvs'))
      have h2 : vu = vu' := Option.some.inj (hvu.symm.trans hvu')
      rw [happ, happ', h1, h2]
  | appR s₀ _ ih =>
    cases hs with
    | app hs₀ hu =>
      have hu' := hu.betaStep (by assumption)
      obtain ⟨vs, vu, hvs, hvu, _, _, happ⟩ := eval_app hs₀ hu hρ hγ
      obtain ⟨vs', vu', hvs', hvu', _, _, happ'⟩ := eval_app hs₀ hu' hρ hγ
      have h1 : vs = vs' := Option.some.inj (hvs.symm.trans hvs')
      have h2 : vu = vu' := Option.some.inj (hvu.symm.trans ((ih hu hγ).trans hvu'))
      rw [happ, happ', h1, h2]
  | lam τ₁ _ ih =>
    cases hs with
    | lam hbody =>
      have hbody' := hbody.betaStep (by assumption)
      obtain ⟨v₁, hv₁, hm₁⟩ := eval_eq_some (.lam hbody) hρ hγ
      obtain ⟨v₂, hv₂, hm₂⟩ := eval_eq_some (.lam hbody') hρ hγ
      rw [hv₁, hv₂]
      congr 1
      apply M.ext hm₁ hm₂
      intro d hd
      have h1 := eval_lam_app hbody hρ hγ hv₁ hd
      have h2 := eval_lam_app hbody' hρ hγ hv₂ hd
      have h3 := ih hbody (List.Forall₂.cons hd hγ)
      exact Option.some.inj (h1.symm.trans (h3.trans h2))

/-- Multi-step β-reduction preserves Henkin denotation. -/
theorem eval_betaRed {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {s t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (hs : HasType sig Γ s τ) (hred : Term.BetaRed s t)
    (hρ : ρ.WellTyped θ) (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ) :
    eval M θ ρ (Γ.map (tyGround θ)) γ s = eval M θ ρ (Γ.map (tyGround θ)) γ t := by
  induction hred with
  | refl => rfl
  | tail hprev step ih =>
    exact ih.trans (eval_betaStep (hs.betaRed hprev) step hρ hγ)

/-- Semantic substitution lemma for polymorphic type substitutions `φ`. -/
theorem eval_substTy {θ : TVar₂ → GroundTy Base} {φ : TVar₁ → PolyTy Base TVar₂}
    {ρ : VarAssign M TVar₂ Var} {Γ : List (PolyTy Base TVar₁)} {γ : List M.Val}
    {t : Term Base TVar₁ Const Var} {τ : PolyTy Base TVar₁}
    (ht : HasType sig Γ t τ) (hρ : ρ.WellTyped θ)
    (hγ : List.Forall₂ M.InDom (Γ.map (tyGround (fun α ↦ tyGround θ (φ α)))) γ) :
    eval M θ ρ ((Γ.map (tySubst φ)).map (tyGround θ)) γ (t.substTy φ) =
      eval M (fun α ↦ tyGround θ (φ α)) (fun x τ' ↦ ρ x (tySubst φ τ'))
        (Γ.map (tyGround (fun α ↦ tyGround θ (φ α)))) γ t := by
  let θ' : TVar₁ → GroundTy Base := fun α ↦ tyGround θ (φ α)
  let ρ' : VarAssign M TVar₁ Var := fun x τ' ↦ ρ x (tySubst φ τ')
  have hρ' : ρ'.WellTyped θ' := by
    intro x τ'
    have h := hρ x (tySubst φ τ')
    rwa [tyGround_tySubst] at h
  have hmap_eq : ∀ Δ : List (PolyTy Base TVar₁),
      (Δ.map (tySubst φ)).map (tyGround θ) = Δ.map (tyGround θ') := by
    intro Δ
    rw [List.map_map]
    apply List.map_congr_left
    intro τ' _
    exact tyGround_tySubst θ φ τ'
  induction ht generalizing γ with
  | fvar _ x τ' => simp
  | bvar hb =>
    rename_i Γ' i τ'
    have hb₁ : ((Γ'.map (tySubst φ)).map (tyGround θ))[i]? = some (tyGround θ (tySubst φ τ')) := by
      simp [hb]
    have hb₂ : (Γ'.map (tyGround θ'))[i]? = some (tyGround θ' τ') := by simp [hb]
    rw [Term.substTy_bvar, eval_bvar hb₁, eval_bvar hb₂]
  | const hlen =>
    rename_i Γ' c args
    rw [Term.substTy_const, eval_const (by simp [hlen]), eval_const hlen]
    have hargs : (args.map (tySubst φ)).map (tyGround θ) = args.map (tyGround θ') := hmap_eq args
    have hval : ∀ {l₁ l₂ : List (GroundTy Base)}
        (h₁ : l₁.length = (sig c).arity) (h₂ : l₂.length = (sig c).arity),
        l₁ = l₂ → M.constVal c l₁ h₁ = M.constVal c l₂ h₂ := by
      rintro l _ h₁ h₂ rfl; rfl
    exact congrArg some (hval _ _ hargs)
  | app hs ht ihs iht =>
    rename_i Γ' s' t' τ₁' τ₂'
    have hγ' : List.Forall₂ M.InDom ((Γ'.map (tySubst φ)).map (tyGround θ)) γ := by
      simpa [hmap_eq] using hγ
    obtain ⟨vs, vt, hvs, hvt, _, _, happ⟩ := eval_app hs ht hρ' hγ
    obtain ⟨vs', vt', hvs', hvt', _, _, happ'⟩ :=
      eval_app (hs.substTy φ) (ht.substTy φ) hρ hγ'
    have h1 : vs' = vs := Option.some.inj (hvs'.symm.trans ((ihs hγ).trans hvs))
    have h2 : vt' = vt := Option.some.inj (hvt'.symm.trans ((iht hγ).trans hvt))
    rw [Term.substTy_app, happ', happ, h1, h2]
  | lam hbody ih =>
    rename_i Γ' τ₁ τ₂ body
    have hγ' : List.Forall₂ M.InDom ((Γ'.map (tySubst φ)).map (tyGround θ)) γ := by
      simpa [hmap_eq] using hγ
    obtain ⟨v_orig, hv_orig, hm_orig⟩ := eval_eq_some (.lam hbody) hρ' hγ
    obtain ⟨v_sub, hv_sub, hm_sub⟩ := eval_eq_some ((HasType.lam hbody).substTy φ) hρ hγ'
    rw [Term.substTy_lam] at hv_sub ⊢
    rw [hv_orig, hv_sub]
    congr 1
    have hty_eq : tyGround θ (tySubst φ (.arrow τ₁ τ₂)) = tyGround θ' (.arrow τ₁ τ₂) :=
      tyGround_tySubst θ φ (.arrow τ₁ τ₂)
    rw [hty_eq] at hm_sub
    apply M.ext hm_sub hm_orig
    intro d hd
    have hd' : M.InDom (tyGround θ (tySubst φ τ₁)) d := by
      rwa [tyGround_tySubst]
    have h1 := eval_lam_app (hbody.substTy φ) hρ hγ' hv_sub hd'
    have h2 := eval_lam_app hbody hρ' hγ hv_orig hd
    have hstep := ih (List.Forall₂.cons hd hγ)
    exact Option.some.inj (h1.symm.trans (hstep.trans h2))

/-- Pull back a variable assignment `ρ` along a well-typed term substitution `σ`. -/
public noncomputable def pullAssign (M : HenkinModel Base Const sig)
    (θ : TVar → GroundTy Base) (ρ : VarAssign M TVar Var)
    (σ : Term.Subst Base TVar Const Var) : VarAssign M TVar Var :=
  fun x τ ↦ (evalClosed M θ ρ (σ x τ)).getD (M.constElem (tyGround θ τ))

/-- Pulling back a well-typed assignment along a well-typed substitution yields a well-typed
assignment. -/
theorem pullAssign_wellTyped {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {σ : Term.Subst Base TVar Const Var}
    (hρ : ρ.WellTyped θ) (hσ : HasType.WellTypedSubst sig σ) :
    (pullAssign M θ ρ σ).WellTyped θ := by
  intro x τ
  obtain ⟨v, hv, hdom⟩ := evalClosed_eq_some (hσ.apply x τ) hρ
  simpa [pullAssign, hv] using hdom

/-- Semantic substitution lemma for well-typed term substitutions `σ`. -/
theorem eval_subst {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {σ : Term.Subst Base TVar Const Var}
    {Γ : List (PolyTy Base TVar)} {γ : List M.Val}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) (hρ : ρ.WellTyped θ) (hσ : HasType.WellTypedSubst sig σ)
    (hγ : List.Forall₂ M.InDom (Γ.map (tyGround θ)) γ) :
    eval M θ ρ (Γ.map (tyGround θ)) γ (t.subst σ) =
      eval M θ (pullAssign M θ ρ σ) (Γ.map (tyGround θ)) γ t := by
  have hρ' := pullAssign_wellTyped hρ hσ
  induction ht generalizing γ with
  | fvar Γ' x τ' =>
    simp only [Term.subst_fvar, eval_fvar, pullAssign]
    rw [eval_closed_env (hσ.apply x τ') hρ hγ]
    obtain ⟨v, hv, _⟩ := evalClosed_eq_some (hσ.apply x τ') hρ
    simp [hv]
  | bvar hb =>
    rename_i Γ' i τ'
    have hb_map : (Γ'.map (tyGround θ))[i]? = some (tyGround θ τ') := by
      rw [List.getElem?_map, hb]; rfl
    simp only [Term.subst_bvar]
    rw [eval_bvar hb_map, eval_bvar hb_map]
  | const hlen =>
    simp only [Term.subst_const]
    rw [eval_const hlen, eval_const hlen]
  | app hs ht ihs iht =>
    obtain ⟨vs, vt, hvs, hvt, _, _, happ⟩ := eval_app hs ht hρ' hγ
    obtain ⟨vs', vt', hvs', hvt', _, _, happ'⟩ := eval_app (hs.subst hσ) (ht.subst hσ) hρ hγ
    have h1 : vs' = vs := Option.some.inj (hvs'.symm.trans ((ihs hγ).trans hvs))
    have h2 : vt' = vt := Option.some.inj (hvt'.symm.trans ((iht hγ).trans hvt))
    rw [Term.subst_app, happ', happ, h1, h2]
  | lam hbody ih =>
    obtain ⟨v_orig, hv_orig, hm_orig⟩ := eval_eq_some (.lam hbody) hρ' hγ
    obtain ⟨v_sub, hv_sub, hm_sub⟩ := eval_eq_some ((HasType.lam hbody).subst hσ) hρ hγ
    simp only [Term.subst_lam] at hv_sub ⊢
    rw [hv_orig, hv_sub]
    congr 1
    apply M.ext hm_sub hm_orig
    intro d hd
    have h1 := eval_lam_app (hbody.subst hσ) hρ hγ hv_sub hd
    have h2 := eval_lam_app hbody hρ' hγ hv_orig hd
    have hstep := ih (List.Forall₂.cons hd hγ)
    exact Option.some.inj (h1.symm.trans (hstep.trans h2))

/-! ### First-Order Subterm Congruence (`Sup` semantic foundation) -/

/-- Congruence for curried application spines: replacing the head by a semantically equal
well-typed term preserves denotation. -/
private theorem evalClosed_appSpine_congr {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    {h h' : Term Base TVar Const Var} {args : List (Term Base TVar Const Var)}
    {τ_h τ_res : PolyTy Base TVar}
    (hs : HasType sig [] (Term.appSpine h args) τ_res)
    (hh : HasType sig [] h τ_h) (hh' : HasType sig [] h' τ_h)
    (heq : evalClosed M θ ρ h = evalClosed M θ ρ h')
    (hρ : ρ.WellTyped θ) :
    evalClosed M θ ρ (Term.appSpine h args) = evalClosed M θ ρ (Term.appSpine h' args) := by
  induction args generalizing h h' τ_h with
  | nil => exact heq
  | cons a as ih =>
    obtain ⟨τ_app, happ⟩ := HasType.appSpine_head (h := .app h a) (args := as) hs
    cases happ with
    | app hh1 ha1 =>
      have hτ := hh.unique hh1
      rw [hτ] at hh'
      obtain ⟨vh, va, hvh, hva, _, _, hev⟩ := eval_app hh1 ha1 hρ List.Forall₂.nil
      obtain ⟨vh', va', hvh', hva', _, _, hev'⟩ := eval_app hh' ha1 hρ List.Forall₂.nil
      have hveq : vh = vh' := Option.some.inj (hvh.symm.trans (heq.trans hvh'))
      have hva_eq : va = va' := Option.some.inj (hva.symm.trans hva')
      have happ_eq : evalClosed M θ ρ (.app h a) = evalClosed M θ ρ (.app h' a) := by
        rw [hveq, hva_eq] at hev
        exact hev.trans hev'.symm
      exact ih hs (.app hh1 ha1) (.app hh' ha1) happ_eq

/-- First-order subterm replacement congruence: if `u` and `v` have equal denotations of the same
type, then `s⟨u⟩` and `s⟨v⟩` have equal denotations in every Henkin model. -/
theorem evalClosed_foCtx_congr {θ : TVar → GroundTy Base} {ρ : VarAssign M TVar Var}
    (ctx : FOCtx Base TVar Const Var) {u v : Term Base TVar Const Var}
    {τ_s τ_u : PolyTy Base TVar}
    (hs : HasType sig [] (ctx.plug u) τ_s)
    (hu : HasType sig [] u τ_u) (hv : HasType sig [] v τ_u)
    (heq : evalClosed M θ ρ u = evalClosed M θ ρ v)
    (hρ : ρ.WellTyped θ) :
    evalClosed M θ ρ (ctx.plug u) = evalClosed M θ ρ (ctx.plug v) := by
  induction ctx generalizing τ_s with
  | hole => exact heq
  | appArg fn argCtx trailing ih =>
    obtain ⟨τ_h, hha⟩ := HasType.appSpine_head hs
    cases hha with
    | app hfn harg =>
      have harg_v := argCtx.hasType_replace harg hu hv
      have harg_eq := ih harg
      obtain ⟨vfn, varg, hvfn, hvarg, _, _, hev1⟩ := eval_app hfn harg hρ List.Forall₂.nil
      obtain ⟨vfn', varg', hvfn', hvarg', _, _, hev2⟩ := eval_app hfn harg_v hρ List.Forall₂.nil
      have h1 : vfn = vfn' := Option.some.inj (hvfn.symm.trans hvfn')
      have h2 : varg = varg' := Option.some.inj (hvarg.symm.trans (harg_eq.trans hvarg'))
      have happ_eq : evalClosed M θ ρ (.app fn (argCtx.plug u)) =
          evalClosed M θ ρ (.app fn (argCtx.plug v)) := by
        rw [h1, h2] at hev1
        exact hev1.trans hev2.symm
      exact evalClosed_appSpine_congr hs (.app hfn harg) (.app hfn harg_v) happ_eq hρ

/-! ### Variable-Headed Terms under `constAssign` (`FlexFlexSimp` foundation) -/

/-- Under the constant-function assignment `M.constAssign θ`, every well-typed variable-headed
term of type `τ` evaluates to `M.constElem (tyGround θ τ)`. -/
theorem evalClosed_constAssign_of_isVarHeaded {θ : TVar → GroundTy Base}
    {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig [] t τ) (hvh : t.IsVarHeaded) :
    evalClosed M θ (M.constAssign θ) t = some (M.constElem (tyGround θ τ)) := by
  induction t generalizing τ with
  | fvar x τ' =>
    cases ht
    simp [evalClosed, HenkinModel.constAssign]
  | bvar i => exact absurd hvh (Term.not_isVarHeaded_bvar i)
  | const c args => exact absurd hvh (Term.not_isVarHeaded_const c args)
  | lam τ' body => exact absurd hvh (Term.not_isVarHeaded_lam τ' body)
  | app s u ihs _ =>
    cases ht with
    | app hs hu =>
      have hvh_s : s.IsVarHeaded := Term.isVarHeaded_app_iff.mp hvh
      have hs_eq := ihs hs hvh_s
      obtain ⟨vs, vu, hvs, _, _, hmu, happ⟩ :=
        eval_app hs hu (M.constAssign_wellTyped θ) List.Forall₂.nil
      simp only [List.map_nil] at hvs happ
      have hvs_eq : vs = M.constElem (.arrow (tyGround θ _) (tyGround θ τ)) :=
        Option.some.inj (hvs.symm.trans hs_eq)
      rw [evalClosed, happ, hvs_eq, M.app_constElem hmu]

/-! ### Literal, Clause, and Clause-Set Satisfaction -/

namespace Literal

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- Truth of a literal `L` in Henkin model `M` under `(θ, ρ)`. -/
public def Satisfied (M : HenkinModel Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) (L : Literal Base TVar Const Var) : Prop :=
  if L.polarity then
    ∃ v, evalClosed M θ ρ L.lhs = some v ∧ evalClosed M θ ρ L.rhs = some v
  else
    ∃ v₁ v₂, evalClosed M θ ρ L.lhs = some v₁ ∧ evalClosed M θ ρ L.rhs = some v₂ ∧ v₁ ≠ v₂

theorem satisfied_pos_iff {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {s t : Term Base TVar Const Var} :
    (Literal.pos s t).Satisfied M θ ρ ↔
      ∃ v, evalClosed M θ ρ s = some v ∧ evalClosed M θ ρ t = some v := Iff.rfl

theorem satisfied_neg_iff {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {s t : Term Base TVar Const Var} :
    (Literal.neg s t).Satisfied M θ ρ ↔
      ∃ v₁ v₂, evalClosed M θ ρ s = some v₁ ∧ evalClosed M θ ρ t = some v₂ ∧ v₁ ≠ v₂ :=
  Iff.rfl

/-- Semantic congruence for literal satisfaction under equal term denotations. -/
theorem satisfied_congr {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {s s' t t' : Term Base TVar Const Var} {pol : Bool}
    (hs : evalClosed M θ ρ s = evalClosed M θ ρ s')
    (ht : evalClosed M θ ρ t = evalClosed M θ ρ t') :
    (Literal.mk s t pol).Satisfied M θ ρ ↔ (Literal.mk s' t' pol).Satisfied M θ ρ := by
  unfold Satisfied
  cases pol <;> simp [hs, ht]

/-- Substitution transfer for literal satisfaction under well-typed term substitution `σ`. -/
theorem satisfied_subst_iff {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {σ : Term.Subst Base TVar Const Var}
    {L : Literal Base TVar Const Var}
    (hL : L.WellTyped sig) (hρ : ρ.WellTyped θ) (hσ : HasType.WellTypedSubst sig σ) :
    (L.subst σ).Satisfied M θ ρ ↔ L.Satisfied M θ (pullAssign M θ ρ σ) := by
  obtain ⟨τ, hl, hr⟩ := Literal.wellTyped_iff.mp hL
  have hel := eval_subst hl hρ hσ List.Forall₂.nil
  have her := eval_subst hr hρ hσ List.Forall₂.nil
  simp only [List.map_nil] at hel her
  unfold Satisfied subst
  cases L.polarity <;> simp [evalClosed, hel, her]

/-- Substitution transfer for literal satisfaction under polymorphic type substitution `φ`. -/
theorem satisfied_substTy_iff {TVar₁ TVar₂ : Type uT} {M : HenkinModel Base Const sig}
    {θ : TVar₂ → GroundTy Base} {φ : TVar₁ → PolyTy Base TVar₂}
    {ρ : VarAssign M TVar₂ Var} {L : Literal Base TVar₁ Const Var}
    (hL : L.WellTyped sig) (hρ : ρ.WellTyped θ) :
    (L.substTy φ).Satisfied M θ ρ ↔
      L.Satisfied M (fun α ↦ tyGround θ (φ α)) (fun x τ' ↦ ρ x (tySubst φ τ')) := by
  obtain ⟨τ, hl, hr⟩ := Literal.wellTyped_iff.mp hL
  have hel := eval_substTy (φ := φ) hl hρ List.Forall₂.nil
  have her := eval_substTy (φ := φ) hr hρ List.Forall₂.nil
  simp only [List.map_nil] at hel her
  unfold Satisfied substTy
  cases L.polarity <;> simp [evalClosed, hel, her]

/-- Every well-typed flex-flex literal is false under `M.constAssign θ`. -/
theorem not_satisfied_constAssign_of_isFlexFlex {M : HenkinModel Base Const sig}
    (θ : TVar → GroundTy Base) {L : Literal Base TVar Const Var}
    (hL : L.WellTyped sig) (hff : L.IsFlexFlex) :
    ¬ L.Satisfied M θ (M.constAssign θ) := by
  obtain ⟨τ, hl, hr⟩ := Literal.wellTyped_iff.mp hL
  obtain ⟨hpol, hvl, hvr⟩ := Literal.isFlexFlex_iff.mp hff
  unfold Satisfied
  rw [hpol]
  simp only [Bool.false_eq_true, ↓reduceIte, not_exists, not_and]
  intro v₁ v₂ hv₁ hv₂
  have e₁ := evalClosed_constAssign_of_isVarHeaded (M := M) (θ := θ) hl hvl
  have e₂ := evalClosed_constAssign_of_isVarHeaded (M := M) (θ := θ) hr hvr
  have h1 : v₁ = M.constElem (tyGround θ τ) := Option.some.inj (hv₁.symm.trans e₁)
  have h2 : v₂ = M.constElem (tyGround θ τ) := Option.some.inj (hv₂.symm.trans e₂)
  exact fun hne ↦ hne (h1.trans h2.symm)

end Literal

namespace Clause

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- A clause is satisfied at `(θ, ρ)` when at least one of its literals is satisfied. -/
public def SatisfiedAt (M : HenkinModel Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) (C : Clause Base TVar Const Var) : Prop :=
  ∃ L ∈ C, L.Satisfied M θ ρ

theorem satisfiedAt_iff {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {C : Clause Base TVar Const Var} :
    Clause.SatisfiedAt M θ ρ C ↔ ∃ L ∈ C, L.Satisfied M θ ρ := Iff.rfl

/-- The empty clause `⊥` is never satisfied. -/
theorem not_satisfiedAt_empty (M : HenkinModel Base Const sig) (θ : TVar → GroundTy Base)
    (ρ : VarAssign M TVar Var) :
    ¬ Clause.SatisfiedAt M θ ρ (Clause.empty : Clause Base TVar Const Var) := by
  rintro ⟨L, hL, _⟩
  cases hL

theorem satisfiedAt_append {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {C₁ C₂ : Clause Base TVar Const Var} :
    Clause.SatisfiedAt M θ ρ (C₁ ++ C₂) ↔
      Clause.SatisfiedAt M θ ρ C₁ ∨ Clause.SatisfiedAt M θ ρ C₂ := by
  constructor
  · rintro ⟨L, hL, hsat⟩
    rcases List.mem_append.mp hL with h1 | h2
    · exact Or.inl ⟨L, h1, hsat⟩
    · exact Or.inr ⟨L, h2, hsat⟩
  · rintro (⟨L, h1, hsat⟩ | ⟨L, h2, hsat⟩)
    · exact ⟨L, List.mem_append_left C₂ h1, hsat⟩
    · exact ⟨L, List.mem_append_right C₁ h2, hsat⟩

theorem satisfiedAt_subst_iff {M : HenkinModel Base Const sig} {θ : TVar → GroundTy Base}
    {ρ : VarAssign M TVar Var} {σ : Term.Subst Base TVar Const Var}
    {C : Clause Base TVar Const Var}
    (hC : Clause.WellTyped sig C) (hρ : ρ.WellTyped θ) (hσ : HasType.WellTypedSubst sig σ) :
    Clause.SatisfiedAt M θ ρ (Clause.subst σ C) ↔
      Clause.SatisfiedAt M θ (pullAssign M θ ρ σ) C := by
  have hC' := Clause.wellTyped_iff.mp hC
  constructor
  · rintro ⟨L, hL, hsat⟩
    obtain ⟨L', hL', rfl⟩ := Clause.mem_subst_iff.mp hL
    exact ⟨L', hL', (Literal.satisfied_subst_iff (hC' L' hL') hρ hσ).mp hsat⟩
  · rintro ⟨L', hL', hsat⟩
    exact ⟨L'.subst σ, Clause.mem_subst_iff.mpr ⟨L', hL', rfl⟩,
      (Literal.satisfied_subst_iff (hC' L' hL') hρ hσ).mpr hsat⟩

theorem satisfiedAt_substTy_iff {TVar₁ TVar₂ : Type uT} {M : HenkinModel Base Const sig}
    {θ : TVar₂ → GroundTy Base} {φ : TVar₁ → PolyTy Base TVar₂}
    {ρ : VarAssign M TVar₂ Var} {C : Clause Base TVar₁ Const Var}
    (hC : Clause.WellTyped sig C) (hρ : ρ.WellTyped θ) :
    Clause.SatisfiedAt M θ ρ (Clause.substTy φ C) ↔
      Clause.SatisfiedAt M (fun α ↦ tyGround θ (φ α)) (fun x τ' ↦ ρ x (tySubst φ τ')) C := by
  have hC' := Clause.wellTyped_iff.mp hC
  constructor
  · rintro ⟨L, hL, hsat⟩
    obtain ⟨L', hL', rfl⟩ := Clause.mem_substTy_iff.mp hL
    exact ⟨L', hL', (Literal.satisfied_substTy_iff (hC' L' hL') hρ).mp hsat⟩
  · rintro ⟨L', hL', hsat⟩
    exact ⟨L'.substTy φ, Clause.mem_substTy_iff.mpr ⟨L', hL', rfl⟩,
      (Literal.satisfied_substTy_iff (hC' L' hL') hρ).mpr hsat⟩

end Clause

namespace HenkinModel

variable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
  {sig : Const → PolyScheme Base}

/-- A Henkin model `M` satisfies a universally quantified clause `C` when `C` holds under every
ground type assignment `θ` and well-typed variable assignment `ρ`. -/
public def SatisfiesClause (M : HenkinModel Base Const sig)
    (C : Clause Base TVar Const Var) : Prop :=
  ∀ (θ : TVar → GroundTy Base) (ρ : VarAssign M TVar Var),
    ρ.WellTyped θ → Clause.SatisfiedAt M θ ρ C

theorem satisfiesClause_iff {M : HenkinModel Base Const sig} {C : Clause Base TVar Const Var} :
    M.SatisfiesClause C ↔
      ∀ (θ : TVar → GroundTy Base) (ρ : VarAssign M TVar Var),
        ρ.WellTyped θ → Clause.SatisfiedAt M θ ρ C := Iff.rfl

/-- A Henkin model `M` satisfies a clause set `Γ` when it satisfies every clause in `Γ`. -/
public def SatisfiesSet (M : HenkinModel Base Const sig)
    (Γ : Set (Clause Base TVar Const Var)) : Prop :=
  ∀ C ∈ Γ, M.SatisfiesClause C

theorem satisfiesSet_iff {M : HenkinModel Base Const sig} {Γ : Set (Clause Base TVar Const Var)} :
    M.SatisfiesSet Γ ↔ ∀ C ∈ Γ, M.SatisfiesClause C := Iff.rfl

/-- No Henkin model satisfies the empty clause `⊥` (provided `TVar → GroundTy Base` is
inhabited, i.e., either `Base` is nonempty or `TVar` is empty). -/
theorem not_satisfiesClause_empty (M : HenkinModel Base Const sig)
    (hθ : Nonempty (TVar → GroundTy Base)) :
    ¬ M.SatisfiesClause (Clause.empty : Clause Base TVar Const Var) := by
  intro h
  obtain ⟨θ⟩ := hθ
  exact Clause.not_satisfiedAt_empty M θ (M.constAssign θ)
    (h θ (M.constAssign θ) (M.constAssign_wellTyped θ))

/-- Every all-flex-flex well-typed clause is falsified under `M.constAssign θ`. -/
theorem not_satisfiedAt_constAssign_of_allFlexFlex (M : HenkinModel Base Const sig)
    (θ : TVar → GroundTy Base) {C : Clause Base TVar Const Var}
    (hC : Clause.WellTyped sig C) (hff : Clause.AllFlexFlex C) :
    ¬ Clause.SatisfiedAt M θ (M.constAssign θ) C := by
  have hC' := Clause.wellTyped_iff.mp hC
  have hff' := Clause.allFlexFlex_iff.mp hff
  rintro ⟨L, hL, hsat⟩
  exact Literal.not_satisfied_constAssign_of_isFlexFlex θ (hC' L hL) (hff' L hL) hsat

/-- Therefore no Henkin model satisfies a well-typed all-flex-flex clause (provided
`TVar → GroundTy Base` is inhabited). -/
theorem not_satisfiesClause_of_allFlexFlex (M : HenkinModel Base Const sig)
    (hθ : Nonempty (TVar → GroundTy Base))
    {C : Clause Base TVar Const Var}
    (hC : Clause.WellTyped sig C) (hff : Clause.AllFlexFlex C) :
    ¬ M.SatisfiesClause C := by
  intro h
  obtain ⟨θ⟩ := hθ
  exact M.not_satisfiedAt_constAssign_of_allFlexFlex θ hC hff
    (h θ (M.constAssign θ) (M.constAssign_wellTyped θ))

end HenkinModel

/-- A clause set `Γ` is Henkin-unsatisfiable (at universe `uM`) if no Henkin model satisfies
every clause in `Γ`. -/
public def Unsatisfiable {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
    (sig : Const → PolyScheme Base) (Γ : Set (Clause Base TVar Const Var)) : Prop :=
  ∀ M : HenkinModel.{uB, uC, uM} Base Const sig, ¬ M.SatisfiesSet Γ

theorem unsatisfiable_iff {Base : Type uB} {TVar : Type uT} {Const : Type uC} {Var : Type uV}
    {sig : Const → PolyScheme Base} {Γ : Set (Clause Base TVar Const Var)} :
    Unsatisfiable.{uB, uT, uC, uV, uM} sig Γ ↔
      ∀ M : HenkinModel.{uB, uC, uM} Base Const sig, ¬ M.SatisfiesSet Γ := Iff.rfl

end EvalLaws

end Papers.arxiv_2407_05208
