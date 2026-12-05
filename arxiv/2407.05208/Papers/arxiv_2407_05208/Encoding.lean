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

/-!
# Applicative De Bruijn Encoding into Rank-1 Polymorphic First-Order Logic

This module formalizes Section 4 (*Implementation*, `main.tex:381-402`) of Ahmed Bhayat and Martin
Suda, *A Higher-Order Vampire (Short Paper)* (`arXiv:2407.05208`), translating higher-order terms
into rank-1 polymorphic first-order terms via the applicative encoding with De Bruijn indices.

## Main definitions

* `FOFuncScheme`, `FOTerm`, `FOHasType`: rank-1 polymorphic first-order function schemes
  `Π α₁ ... αₙ. (τ₁ × ⋯ × τₖ) ↦ ρ`, terms, and typing judgment, distinguishing the first-order
  argument-to-return separator `↦` from the higher-order type constructor `→` (`main.tex:384-388`).
* `AppFOSym`, `appFOSig`: the applicative signature adding polymorphic symbols
  `app : Π α₁, α₂. ((α₁ → α₂) × α₁) ↦ α₂`, `lam : Π α₁, α₂. α₂ ↦ (α₁ → α₂)`, and
  `d_i : Π α. α` (`main.tex:389-398`).
* `inferType`, `encodeTerm?`, `decodeTerm`: computable type inference, applicative encoding, and
  decoding between higher-order `Term` and polymorphic first-order `FOTerm`.
* `UntypedAppTerm`, `encodeUntyped`, `eraseTypes`: type-erased applicative terms matching the
  paper's abbreviated notation (`main.tex:400-401`).

## Main results

* `encodeTerm?_sound`: every well-typed higher-order term `Γ ⊢ t : τ` encodes to a well-typed
  polymorphic first-order term of the same type `τ` that respects De Bruijn scoping.
* `decodeTerm_encodeTerm?`, `encodeTerm?_injective`: decoding is a left inverse to encoding, so
  the applicative encoding is lossless on well-typed terms.
* `hasType_of_foHasType_dbScoped`: converse typing soundness for De Bruijn-scoped applicative
  first-order terms.
* `encode_identity_example`, `encode_nested_lambda_example`: exact formalizations of the paper's
  two encoding examples `λ x : τ. x ↦ lam(τ, τ, d_0(τ))` and
  `λ x. f (λ z. x) ↦ lam(app(f, lam(d_1)))` (`main.tex:399-401`).
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.LambdaCalculus.LocallyNameless.Stlc

/-! ### Rank-1 Polymorphic First-Order Logic -/

/-- A rank-1 polymorphic first-order function symbol type `Π α₁ ... αₙ. (τ₁ × ⋯ × τₖ) ↦ ρ`
(`main.tex:384-388`).

The separator `↦` between `argTys` and `retTy` is distinct from the binary higher-order function
type constructor `.arrow` occurring inside `PolyTy`. -/
@[ext]
public structure FOFuncScheme (Base : Type*) where
  /-- Number of universally quantified type variables. -/
  tyArity : ℕ
  /-- Argument types `(τ₁, ..., τₖ)`. -/
  argTys : List (PolyTy Base (Fin tyArity))
  /-- Return type `ρ`. -/
  retTy : PolyTy Base (Fin tyArity)

/-- Instantiate the argument types of a first-order function scheme. -/
@[expose] public def FOFuncScheme.instArgTys {Base TVar : Type*} (sc : FOFuncScheme Base)
    (tyArgs : List (PolyTy Base TVar)) (h : tyArgs.length = sc.tyArity) :
    List (PolyTy Base TVar) :=
  sc.argTys.map (tySubst (fun i ↦ tyArgs[i.val]'(h.symm ▸ i.isLt)))

/-- Instantiate the return type of a first-order function scheme. -/
@[expose] public def FOFuncScheme.instRetTy {Base TVar : Type*} (sc : FOFuncScheme Base)
    (tyArgs : List (PolyTy Base TVar)) (h : tyArgs.length = sc.tyArity) :
    PolyTy Base TVar :=
  tySubst (fun i ↦ tyArgs[i.val]'(h.symm ▸ i.isLt)) sc.retTy

/-- Terms of rank-1 polymorphic first-order logic over function symbols `Sym` and variables
`Var`. -/
public inductive FOTerm (Base TVar Sym Var : Type*) where
  /-- A typed first-order variable. -/
  | var (x : Var) (τ : PolyTy Base TVar)
  /-- A polymorphic first-order function symbol applied to type and term arguments. -/
  | func (f : Sym) (tyArgs : List (PolyTy Base TVar)) (args : List (FOTerm Base TVar Sym Var))

/-- Typing judgment `⊢_{FO} e : τ` for rank-1 polymorphic first-order terms. -/
public inductive FOHasType {Base TVar Sym Var : Type*} (fosig : Sym → FOFuncScheme Base) :
    FOTerm Base TVar Sym Var → PolyTy Base TVar → Prop
  /-- A typed first-order variable has its annotated type. -/
  | var (x : Var) (τ : PolyTy Base TVar) : FOHasType fosig (.var x τ) τ
  /-- A function application matching the scheme's type arity and instantiated argument types. -/
  | func {f : Sym} {tyArgs : List (PolyTy Base TVar)} {args : List (FOTerm Base TVar Sym Var)}
      (hlen : tyArgs.length = (fosig f).tyArity)
      (hargs : List.Forall₂ (FOHasType fosig) args ((fosig f).instArgTys tyArgs hlen)) :
      FOHasType fosig (.func f tyArgs args) ((fosig f).instRetTy tyArgs hlen)

/-- Types of well-typed polymorphic first-order terms are unique. -/
theorem FOHasType.unique {Base TVar Sym Var : Type*} {fosig : Sym → FOFuncScheme Base}
    {e : FOTerm Base TVar Sym Var} {τ₁ τ₂ : PolyTy Base TVar}
    (h₁ : FOHasType fosig e τ₁) (h₂ : FOHasType fosig e τ₂) : τ₁ = τ₂ := by
  cases h₁ with
  | var => cases h₂; rfl
  | func hlen₁ _ =>
    cases h₂ with
    | func hlen₂ _ => rfl

/-! ### Applicative Signature (`app`, `lam`, `d_i`) -/

/-- First-order function symbols for Vampire's applicative De Bruijn encoding
(`main.tex:389-398`). -/
public inductive AppFOSym (Const : Type*) where
  /-- A constant symbol inherited from the higher-order signature. -/
  | const (c : Const)
  /-- Polymorphic application symbol `app : Π α₁, α₂. ((α₁ → α₂) × α₁) ↦ α₂`. -/
  | app
  /-- Polymorphic λ-abstraction symbol `lam : Π α₁, α₂. α₂ ↦ (α₁ → α₂)`. -/
  | lam
  /-- Polymorphic De Bruijn index symbol `d_i : Π α. α`. -/
  | db (i : ℕ)

/-- Lift a higher-order constant signature `sig` to the rank-1 polymorphic first-order applicative
signature (`main.tex:389-398`). -/
@[expose] public def appFOSig {Base Const : Type*} (sig : Const → PolyScheme Base) :
    AppFOSym Const → FOFuncScheme Base
  | .const c =>
    { tyArity := (sig c).arity
      argTys := []
      retTy := (sig c).body }
  | .app =>
    { tyArity := 2
      argTys := [.arrow (tyVar ⟨0, by decide⟩) (tyVar ⟨1, by decide⟩), tyVar ⟨0, by decide⟩]
      retTy := tyVar ⟨1, by decide⟩ }
  | .lam =>
    { tyArity := 2
      argTys := [tyVar ⟨1, by decide⟩]
      retTy := .arrow (tyVar ⟨0, by decide⟩) (tyVar ⟨1, by decide⟩) }
  | .db _ =>
    { tyArity := 1
      argTys := []
      retTy := tyVar ⟨0, by decide⟩ }

/-- Applicative first-order term representing a higher-order constant `c(τ₁, ..., τₙ)`. -/
@[expose] public def foConst {Base TVar Const Var : Type*}
    (c : Const) (tyArgs : List (PolyTy Base TVar)) :
    FOTerm Base TVar (AppFOSym Const) Var :=
  .func (.const c) tyArgs []

/-- Applicative first-order term `app(α₁, α₂, s, t)` (`main.tex:390`). -/
@[expose] public def foApp {Base TVar Const Var : Type*}
    (α₁ α₂ : PolyTy Base TVar) (s t : FOTerm Base TVar (AppFOSym Const) Var) :
    FOTerm Base TVar (AppFOSym Const) Var :=
  .func .app [α₁, α₂] [s, t]

/-- Applicative first-order term `lam(α₁, α₂, body)` (`main.tex:397`). -/
@[expose] public def foLam {Base TVar Const Var : Type*}
    (α₁ α₂ : PolyTy Base TVar) (body : FOTerm Base TVar (AppFOSym Const) Var) :
    FOTerm Base TVar (AppFOSym Const) Var :=
  .func .lam [α₁, α₂] [body]

/-- Applicative first-order term `d_i(α)` (`main.tex:398`). -/
@[expose] public def foDB {Base TVar Const Var : Type*}
    (i : ℕ) (α : PolyTy Base TVar) :
    FOTerm Base TVar (AppFOSym Const) Var :=
  .func (.db i) [α] []

/-- Derived typing rule for `app : Π α₁, α₂. ((α₁ → α₂) × α₁) ↦ α₂` (`main.tex:390`). -/
theorem FOHasType.foApp {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {α₁ α₂ : PolyTy Base TVar} {s t : FOTerm Base TVar (AppFOSym Const) Var}
    (hs : FOHasType (appFOSig sig) s (.arrow α₁ α₂))
    (ht : FOHasType (appFOSig sig) t α₁) :
    FOHasType (appFOSig sig) (Papers.arxiv_2407_05208.foApp α₁ α₂ s t) α₂ := by
  have h := FOHasType.func (fosig := appFOSig sig) (f := .app) (tyArgs := [α₁, α₂])
    (args := [s, t]) rfl (.cons hs (.cons ht .nil))
  simpa [Papers.arxiv_2407_05208.foApp, FOFuncScheme.instRetTy, appFOSig] using h

/-- Derived typing rule for `lam : Π α₁, α₂. α₂ ↦ (α₁ → α₂)` (`main.tex:397`). -/
theorem FOHasType.foLam {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {α₁ α₂ : PolyTy Base TVar} {body : FOTerm Base TVar (AppFOSym Const) Var}
    (hbody : FOHasType (appFOSig sig) body α₂) :
    FOHasType (appFOSig sig) (Papers.arxiv_2407_05208.foLam α₁ α₂ body) (.arrow α₁ α₂) := by
  have h := FOHasType.func (fosig := appFOSig sig) (f := .lam) (tyArgs := [α₁, α₂])
    (args := [body]) rfl (.cons hbody .nil)
  simpa [Papers.arxiv_2407_05208.foLam, FOFuncScheme.instRetTy, appFOSig] using h

/-- Derived typing rule for `d_i : Π α. α` (`main.tex:398`). -/
theorem FOHasType.foDB {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    (i : ℕ) (α : PolyTy Base TVar) :
    FOHasType (appFOSig sig) (Papers.arxiv_2407_05208.foDB (Var := Var) i α) α := by
  have h := FOHasType.func (Var := Var) (fosig := appFOSig sig) (f := .db i) (tyArgs := [α])
    (args := []) rfl .nil
  simpa [Papers.arxiv_2407_05208.foDB, FOFuncScheme.instRetTy, appFOSig] using h

private theorem appFOSig_const_instRetTy {Base TVar Const : Type*}
    (sig : Const → PolyScheme Base) (c : Const) (tyArgs : List (PolyTy Base TVar))
    (hlen : tyArgs.length = (sig c).arity) :
    (appFOSig sig (.const c)).instRetTy tyArgs hlen = (sig c).inst tyArgs hlen := rfl

/-- Derived typing rule for inherited polymorphic constants in the applicative signature. -/
theorem FOHasType.foConst {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {c : Const} {tyArgs : List (PolyTy Base TVar)} (hlen : tyArgs.length = (sig c).arity) :
    FOHasType (appFOSig sig) (Papers.arxiv_2407_05208.foConst (Var := Var) c tyArgs)
      ((sig c).inst tyArgs hlen) := by
  have h := FOHasType.func (Var := Var) (fosig := appFOSig sig) (f := .const c) (tyArgs := tyArgs)
    (args := []) hlen .nil
  rw [appFOSig_const_instRetTy] at h
  exact h

/-! ### Computable Type Inference, Encoding, and Decoding -/

/-- Infer the type of a higher-order term in De Bruijn binder context `Γ` without requiring
decidable equality on types. -/
@[expose] public def inferType {Base TVar Const Var : Type*} (sig : Const → PolyScheme Base) :
    List (PolyTy Base TVar) → Term Base TVar Const Var → Option (PolyTy Base TVar)
  | _, .fvar _ τ => some τ
  | Γ, .bvar i => Γ[i]?
  | _, .const c tyArgs =>
    if h : tyArgs.length = (sig c).arity then some ((sig c).inst tyArgs h) else none
  | Γ, .app s _ =>
    match inferType sig Γ s with
    | some (.arrow _ τ₂) => some τ₂
    | _ => none
  | Γ, .lam τ body => (inferType sig (τ :: Γ) body).map (.arrow τ)

/-- Type inference agrees with `HasType` on all well-typed higher-order terms. -/
theorem inferType_of_hasType {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {Γ : List (PolyTy Base TVar)} {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) : inferType sig Γ t = some τ := by
  induction ht with
  | fvar _ _ _ => rfl
  | bvar hb => exact hb
  | const hlen => simp [inferType, hlen]
  | app _ _ ihs _ => simp [inferType, ihs]
  | lam _ ih => simp [inferType, ih]

/-- Translate a higher-order term in binder context `Γ` into a rank-1 polymorphic first-order
applicative term (`main.tex:389-401`). -/
@[expose] public def encodeTerm? {Base TVar Const Var : Type*} (sig : Const → PolyScheme Base) :
    List (PolyTy Base TVar) → Term Base TVar Const Var →
      Option (FOTerm Base TVar (AppFOSym Const) Var)
  | _, .fvar x τ => some (.var x τ)
  | Γ, .bvar i => (Γ[i]?).map (foDB i)
  | _, .const c tyArgs =>
    if tyArgs.length = (sig c).arity then some (foConst c tyArgs) else none
  | Γ, .app s t =>
    match inferType sig Γ s, encodeTerm? sig Γ s, encodeTerm? sig Γ t with
    | some (.arrow α₁ α₂), some s', some t' => some (foApp α₁ α₂ s' t')
    | _, _, _ => none
  | Γ, .lam α₁ body =>
    match inferType sig (α₁ :: Γ) body, encodeTerm? sig (α₁ :: Γ) body with
    | some α₂, some b' => some (foLam α₁ α₂ b')
    | _, _ => none

/-- Decode an applicative first-order term back to a higher-order `Term`. -/
@[expose] public def decodeTerm {Base TVar Const Var : Type*} :
    FOTerm Base TVar (AppFOSym Const) Var → Option (Term Base TVar Const Var)
  | .var x τ => some (.fvar x τ)
  | .func (.const c) tyArgs [] => some (.const c tyArgs)
  | .func (.db i) [_] [] => some (.bvar i)
  | .func .app [_, _] [s, t] =>
    match decodeTerm s, decodeTerm t with
    | some s', some t' => some (.app s' t')
    | _, _ => none
  | .func .lam [α₁, _] [b] =>
    match decodeTerm b with
    | some b' => some (.lam α₁ b')
    | none => none
  | .func _ _ _ => none

/-- De Bruijn binder-scope invariant on applicative first-order terms: every occurrence of `d_i(α)`
matches the `i`-th enclosing `lam` binder type in `Γ`. -/
public inductive DBScoped {Base TVar Const Var : Type*} :
    List (PolyTy Base TVar) → FOTerm Base TVar (AppFOSym Const) Var → Prop
  | var (Γ : List (PolyTy Base TVar)) (x : Var) (τ : PolyTy Base TVar) :
      DBScoped Γ (.var x τ)
  | const (Γ : List (PolyTy Base TVar)) (c : Const) (tyArgs : List (PolyTy Base TVar)) :
      DBScoped Γ (foConst c tyArgs)
  | db {Γ : List (PolyTy Base TVar)} {i : ℕ} {α : PolyTy Base TVar}
      (h : Γ[i]? = some α) :
      DBScoped Γ (foDB i α)
  | app {Γ : List (PolyTy Base TVar)} {α₁ α₂ : PolyTy Base TVar}
      {s t : FOTerm Base TVar (AppFOSym Const) Var}
      (hs : DBScoped Γ s) (ht : DBScoped Γ t) :
      DBScoped Γ (foApp α₁ α₂ s t)
  | lam {Γ : List (PolyTy Base TVar)} {α₁ α₂ : PolyTy Base TVar}
      {b : FOTerm Base TVar (AppFOSym Const) Var}
      (hb : DBScoped (α₁ :: Γ) b) :
      DBScoped Γ (foLam α₁ α₂ b)

/-- Every well-typed higher-order term `Γ ⊢ t : τ` encodes to a well-typed, De Bruijn-scoped
rank-1 polymorphic first-order term of the exact same type `τ`. -/
theorem encodeTerm?_sound {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {Γ : List (PolyTy Base TVar)} {t : Term Base TVar Const Var} {τ : PolyTy Base TVar}
    (ht : HasType sig Γ t τ) :
    ∃ e, encodeTerm? sig Γ t = some e ∧ FOHasType (appFOSig sig) e τ ∧ DBScoped Γ e := by
  induction ht with
  | fvar Γ x τ =>
    exact ⟨.var x τ, rfl, .var x τ, .var Γ x τ⟩
  | bvar hb =>
    exact ⟨foDB _ _, by simp [encodeTerm?, hb], .foDB _ _, .db hb⟩
  | const hlen =>
    exact ⟨foConst _ _, by simp [encodeTerm?, hlen], .foConst hlen, .const _ _ _⟩
  | app hs ht ihs iht =>
    obtain ⟨es, hes, hfoS, hscS⟩ := ihs
    obtain ⟨et, het, hfoT, hscT⟩ := iht
    refine ⟨foApp _ _ es et, ?_, .foApp hfoS hfoT, .app hscS hscT⟩
    simp [encodeTerm?, inferType_of_hasType hs, hes, het]
  | lam hbody ih =>
    obtain ⟨eb, heb, hfoB, hscB⟩ := ih
    refine ⟨foLam _ _ eb, ?_, .foLam hfoB, .lam hscB⟩
    simp [encodeTerm?, inferType_of_hasType hbody, heb]

/-- Decoding is a left inverse to `encodeTerm?`. -/
theorem decodeTerm_encodeTerm? {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {Γ : List (PolyTy Base TVar)} {t : Term Base TVar Const Var}
    {e : FOTerm Base TVar (AppFOSym Const) Var}
    (he : encodeTerm? sig Γ t = some e) :
    decodeTerm e = some t := by
  induction t generalizing Γ e with
  | fvar x τ =>
    simp only [encodeTerm?, Option.some.injEq] at he
    subst he
    rfl
  | bvar i =>
    simp only [encodeTerm?, Option.map_eq_some_iff] at he
    obtain ⟨α, _, rfl⟩ := he
    rfl
  | const c tyArgs =>
    simp only [encodeTerm?] at he
    split_ifs at he with hlen
    simp only [Option.some.injEq] at he
    subst he
    rfl
  | app s t ihs iht =>
    simp only [encodeTerm?] at he
    cases hs : inferType sig Γ s with
    | none => simp [hs] at he
    | some τs =>
      cases τs with
      | base _ => simp [hs] at he
      | arrow α₁ α₂ =>
        cases hes : encodeTerm? sig Γ s with
        | none => simp [hs, hes] at he
        | some es =>
          cases het : encodeTerm? sig Γ t with
          | none => simp [hs, hes, het] at he
          | some et =>
            simp only [hs, hes, het, Option.some.injEq] at he
            subst he
            simp [decodeTerm, foApp, ihs hes, iht het]
  | lam α₁ body ih =>
    simp only [encodeTerm?] at he
    cases hb : inferType sig (α₁ :: Γ) body with
    | none => simp [hb] at he
    | some α₂ =>
      cases heb : encodeTerm? sig (α₁ :: Γ) body with
      | none => simp [hb, heb] at he
      | some eb =>
        simp only [hb, heb, Option.some.injEq] at he
        subst he
        simp [decodeTerm, foLam, ih heb]

/-- The applicative encoding is injective: distinct higher-order terms never produce the same
polymorphic first-order term. -/
theorem encodeTerm?_injective {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {Γ : List (PolyTy Base TVar)} {t₁ t₂ : Term Base TVar Const Var}
    {e : FOTerm Base TVar (AppFOSym Const) Var}
    (h₁ : encodeTerm? sig Γ t₁ = some e) (h₂ : encodeTerm? sig Γ t₂ = some e) :
    t₁ = t₂ := by
  have hd₁ := decodeTerm_encodeTerm? h₁
  have hd₂ := decodeTerm_encodeTerm? h₂
  exact Option.some.inj (hd₁.symm.trans hd₂)

/-- Converse typing soundness: every well-typed, De Bruijn-scoped applicative first-order term
decodes to a well-typed higher-order term of the same type whose encoding recovers the original
first-order term. -/
theorem hasType_of_foHasType_dbScoped {Base TVar Const Var : Type*}
    {sig : Const → PolyScheme Base} {Γ : List (PolyTy Base TVar)}
    {e : FOTerm Base TVar (AppFOSym Const) Var} {τ : PolyTy Base TVar}
    (hfo : FOHasType (appFOSig sig) e τ) (hsc : DBScoped Γ e) :
    ∃ t, decodeTerm e = some t ∧ HasType sig Γ t τ ∧ encodeTerm? sig Γ t = some e := by
  induction hsc generalizing τ with
  | var Γ x σ =>
    cases hfo
    exact ⟨.fvar x σ, rfl, .fvar Γ x σ, rfl⟩
  | const Γ c tyArgs =>
    cases hfo with
    | func hlen hargs =>
      have hlen' : tyArgs.length = (sig c).arity := hlen
      refine ⟨.const c tyArgs, rfl, ?_, by simp [encodeTerm?, hlen']⟩
      rw [appFOSig_const_instRetTy sig c tyArgs hlen']
      exact HasType.const (sig := sig) (Γ := Γ) (c := c) (tyArgs := tyArgs) hlen'
  | db hb =>
    cases hfo with
    | func hlen hargs =>
      refine ⟨.bvar _, rfl, ?_, by simp [encodeTerm?, hb]⟩
      simpa [FOFuncScheme.instRetTy, appFOSig] using HasType.bvar (sig := sig) hb
  | app hs ht ihs iht =>
    cases hfo with
    | func hlen hargs =>
      simp only [FOFuncScheme.instArgTys, appFOSig, List.map_cons, List.map_nil, tySubst_arrow,
        tySubst_tyVar, List.getElem_cons_zero, List.getElem_cons_succ] at hargs
      cases hargs with
      | cons hfoS hargs' =>
        cases hargs' with
        | cons hfoT hnil =>
          cases hnil
          obtain ⟨s', hds, hts, hes⟩ := ihs hfoS
          obtain ⟨t', hdt, htt, het⟩ := iht hfoT
          refine ⟨.app s' t', by simp [decodeTerm, foApp, hds, hdt], ?_, ?_⟩
          · simpa [FOFuncScheme.instRetTy, appFOSig] using HasType.app hts htt
          · simp [encodeTerm?, inferType_of_hasType hts, hes, het]
  | @lam _ α₁ _ _ hb ih =>
    cases hfo with
    | func hlen hargs =>
      simp only [FOFuncScheme.instArgTys, appFOSig, List.map_cons, List.map_nil,
        tySubst_tyVar, List.getElem_cons_succ, List.getElem_cons_zero] at hargs
      cases hargs with
      | cons hfoB hnil =>
        cases hnil
        obtain ⟨b', hdb, htb, heb⟩ := ih hfoB
        refine ⟨.lam α₁ b', by simp [decodeTerm, foLam, hdb], ?_, ?_⟩
        · simpa [FOFuncScheme.instRetTy, appFOSig] using HasType.lam htb
        · simp [encodeTerm?, inferType_of_hasType htb, heb]

/-! ### Type-Erased Applicative Representation -/

/-- Type-erased applicative first-order terms matching the abbreviated notation of
`main.tex:400-401`. -/
public inductive UntypedAppTerm (Const Var : Type*) where
  | var (x : Var)
  | const (c : Const)
  | db (i : ℕ)
  | app (s t : UntypedAppTerm Const Var)
  | lam (body : UntypedAppTerm Const Var)

/-- Direct type-erased applicative encoding of a higher-order term. -/
@[expose] public def encodeUntyped {Base TVar Const Var : Type*} :
    Term Base TVar Const Var → UntypedAppTerm Const Var
  | .fvar x _ => .var x
  | .bvar i => .db i
  | .const c _ => .const c
  | .app s t => .app (encodeUntyped s) (encodeUntyped t)
  | .lam _ body => .lam (encodeUntyped body)

/-- Erase explicit type arguments from an applicative first-order term. -/
@[expose] public def eraseTypes {Base TVar Const Var : Type*} :
    FOTerm Base TVar (AppFOSym Const) Var → Option (UntypedAppTerm Const Var)
  | .var x _ => some (.var x)
  | .func (.const c) _ [] => some (.const c)
  | .func (.db i) [_] [] => some (.db i)
  | .func .app [_, _] [s, t] =>
    match eraseTypes s, eraseTypes t with
    | some s', some t' => some (.app s' t')
    | _, _ => none
  | .func .lam [_, _] [b] =>
    match eraseTypes b with
    | some b' => some (.lam b')
    | none => none
  | .func _ _ _ => none

/-- Erasing type arguments from `encodeTerm?` recovers `encodeUntyped`. -/
theorem eraseTypes_encodeTerm? {Base TVar Const Var : Type*} {sig : Const → PolyScheme Base}
    {Γ : List (PolyTy Base TVar)} {t : Term Base TVar Const Var}
    {e : FOTerm Base TVar (AppFOSym Const) Var}
    (he : encodeTerm? sig Γ t = some e) :
    eraseTypes e = some (encodeUntyped t) := by
  induction t generalizing Γ e with
  | fvar x τ =>
    simp only [encodeTerm?, Option.some.injEq] at he
    subst he
    rfl
  | bvar i =>
    simp only [encodeTerm?, Option.map_eq_some_iff] at he
    obtain ⟨α, _, rfl⟩ := he
    rfl
  | const c tyArgs =>
    simp only [encodeTerm?] at he
    split_ifs at he with hlen
    simp only [Option.some.injEq] at he
    subst he
    rfl
  | app s t ihs iht =>
    simp only [encodeTerm?] at he
    cases hs : inferType sig Γ s with
    | none => simp [hs] at he
    | some τs =>
      cases τs with
      | base _ => simp [hs] at he
      | arrow α₁ α₂ =>
        cases hes : encodeTerm? sig Γ s with
        | none => simp [hs, hes] at he
        | some es =>
          cases het : encodeTerm? sig Γ t with
          | none => simp [hs, hes, het] at he
          | some et =>
            simp only [hs, hes, het, Option.some.injEq] at he
            subst he
            simp [eraseTypes, foApp, encodeUntyped, ihs hes, iht het]
  | lam α₁ body ih =>
    simp only [encodeTerm?] at he
    cases hb : inferType sig (α₁ :: Γ) body with
    | none => simp [hb] at he
    | some α₂ =>
      cases heb : encodeTerm? sig (α₁ :: Γ) body with
      | none => simp [hb, heb] at he
      | some eb =>
        simp only [hb, heb, Option.some.injEq] at he
        subst he
        simp [eraseTypes, foLam, encodeUntyped, ih heb]

/-! ### Paper Encoding Examples (`main.tex:399-401`) -/

/-- First encoding example (`main.tex:399`): the identity `λ x : τ. x` is represented internally as
`lam(τ, τ, d_0(τ))`, which is well-typed of type `τ → τ` under `appFOSig`. -/
theorem encode_identity_example {Base TVar Const Var : Type*} (sig : Const → PolyScheme Base)
    (τ : PolyTy Base TVar) :
    encodeTerm? sig [] (.lam τ (.bvar 0) : Term Base TVar Const Var) =
        some (foLam τ τ (foDB 0 τ)) ∧
      FOHasType (appFOSig sig) (foLam τ τ (foDB 0 τ) : FOTerm Base TVar (AppFOSym Const) Var)
        (.arrow τ τ) := by
  refine ⟨by simp [encodeTerm?, inferType], .foLam (.foDB 0 τ)⟩

/-- Second encoding example (`main.tex:400-401`): for a constant `f : (τ₂ → τ₁) → τ₃`, the term
`λ (x : τ₁). f (λ (z : τ₂). x)` encodes to `lam(τ₁, τ₃, app(τ₂ → τ₁, τ₃, f, lam(τ₂, τ₁, d_1(τ₁))))`,
is well-typed of type `τ₁ → τ₃`, and erases types to `lam(app(f, lam(d_1)))`. -/
theorem encode_nested_lambda_example {Base TVar Const Var : Type*}
    (sig : Const → PolyScheme Base) (f : Const)
    (τ₁ τ₂ τ₃ : GroundTy Base)
    (hf : sig f = PolyScheme.mono (.arrow (.arrow τ₂ τ₁) τ₃)) :
    let t : Term Base TVar Const Var :=
      .lam τ₁.toPoly (.app (.const f []) (.lam τ₂.toPoly (.bvar 1)))
    let e : FOTerm Base TVar (AppFOSym Const) Var :=
      foLam τ₁.toPoly τ₃.toPoly
        (foApp (.arrow τ₂.toPoly τ₁.toPoly) τ₃.toPoly
          (foConst f []) (foLam τ₂.toPoly τ₁.toPoly (foDB 1 τ₁.toPoly)))
    encodeTerm? sig [] t = some e ∧
      FOHasType (appFOSig sig) e (.arrow τ₁.toPoly τ₃.toPoly) ∧
      eraseTypes e = some (.lam (.app (.const f) (.lam (.db 1)))) := by
  intro t e
  have hlen : ([] : List (PolyTy Base TVar)).length = (sig f).arity := by simp [hf]
  have hinst : (sig f).inst [] hlen = .arrow (.arrow τ₂.toPoly τ₁.toPoly) τ₃.toPoly := by
    have h0 : ∀ (sc : PolyScheme Base) (h : ([] : List (PolyTy Base TVar)).length = sc.arity),
        sc = PolyScheme.mono (.arrow (.arrow τ₂ τ₁) τ₃) →
        sc.inst [] h = .arrow (.arrow τ₂.toPoly τ₁.toPoly) τ₃.toPoly := by
      rintro sc h rfl
      simp
    exact h0 (sig f) hlen hf
  have hf_ht : HasType sig [τ₁.toPoly] (.const f [] : Term Base TVar Const Var)
      (.arrow (.arrow τ₂.toPoly τ₁.toPoly) τ₃.toPoly) := by
    simpa [hinst] using HasType.const (sig := sig) (Γ := [τ₁.toPoly]) (c := f) (tyArgs := []) hlen
  have hlam_inner : HasType sig [τ₁.toPoly] (.lam τ₂.toPoly (.bvar 1) : Term Base TVar Const Var)
      (.arrow τ₂.toPoly τ₁.toPoly) :=
    .lam (.bvar rfl)
  have hbody : HasType sig [τ₁.toPoly]
      (.app (.const f []) (.lam τ₂.toPoly (.bvar 1)) : Term Base TVar Const Var) τ₃.toPoly :=
    .app hf_ht hlam_inner
  have ht : HasType sig [] t (.arrow τ₁.toPoly τ₃.toPoly) := .lam hbody
  have henc : encodeTerm? sig [] t = some e := by
    simp [t, e, encodeTerm?, inferType, hlen, hinst]
  refine ⟨henc, ?_, ?_⟩
  · obtain ⟨e', he', hfo', _⟩ := encodeTerm?_sound ht
    rw [henc] at he'
    cases he'
    exact hfo'
  · exact eraseTypes_encodeTerm? henc

end Papers.arxiv_2407_05208
