module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cynthia Kop, "A weakly monotonic, logically
   constrained, HORPO-variant", arXiv:2406.18493, https://arxiv.org/abs/2406.18493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Forall2

import Mathlib.Data.List.Induction

/-!
# Simply Typed Curried Terms, Type Structures, and Contexts

Core syntactic definitions for curried simply typed rewriting systems (STRSs) and
logically constrained simply typed rewriting systems (LCSTRSs), following
Cynthia Kop, *A weakly monotonic, logically constrained, HORPO-variant*
(`arXiv:2406.18493`, Sections 1–3).

## Main definitions

* `Papers.arxiv_2406_18493.SimpleType`: simple types over a carrier of base sorts,
  reusing `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty`.
* `Papers.arxiv_2406_18493.TypeStruct`: collapsed type structures (base types
  collapsed to a single sort `Unit`, `main.tex:150-152`).
* `Papers.arxiv_2406_18493.RawTerm`: curried applicative terms built from variables,
  function symbols, and application.
* `Papers.arxiv_2406_18493.HasType`: typing judgment for curried applicative terms.
* `Papers.arxiv_2406_18493.RawContext` and `Papers.arxiv_2406_18493.HasContextType`:
  single-hole applicative contexts and context typing.
-/

public section

namespace Papers.arxiv_2406_18493

universe u v w

/-! ### Simple types and collapsed type structures -/

/-- Simple types over a carrier `Base` of base sorts, reusing Cslib's `Stlc.Ty`. -/
public abbrev SimpleType (Base : Type u) : Type u :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty Base

/-- Collapsed type structures, obtained by identifying all base sorts (`main.tex:150-152`). -/
public abbrev TypeStruct : Type :=
  SimpleType PUnit.{1}

/-- Collapse all base sorts of a simple type to the single sort `PUnit.unit`. -/
@[expose] public def eraseType {Base : Type u} : SimpleType Base → TypeStruct
  | .base _ => .base PUnit.unit
  | .arrow σ τ => .arrow (eraseType σ) (eraseType τ)

/-- Argument types `σ₁, …, σₘ` of a simple type `σ₁ ⇒ … ⇒ σₘ ⇒ ι`. -/
@[expose] public def argTypes {Base : Type u} : SimpleType Base → List (SimpleType Base)
  | .base _ => []
  | .arrow σ τ => σ :: argTypes τ

/-- Return sort `ι` of a simple type `σ₁ ⇒ … ⇒ σₘ ⇒ ι`. -/
@[expose] public def retSort {Base : Type u} : SimpleType Base → Base
  | .base ι => ι
  | .arrow _ τ => retSort τ

/-- Maximal arity `m` of a simple type `σ₁ ⇒ … ⇒ σₘ ⇒ ι` (`main.tex:146-147`). -/
@[expose] public def arity {Base : Type u} (τ : SimpleType Base) : ℕ :=
  (argTypes τ).length

/-- Build the curried arrow type `σ₁ ⇒ … ⇒ σₙ ⇒ τ` from a list of argument types `σs`
and a result type `τ`. -/
@[expose] public def mkArrowList {Base : Type u} :
    List (SimpleType Base) → SimpleType Base → SimpleType Base
  | [], τ => τ
  | σ :: σs, τ => .arrow σ (mkArrowList σs τ)

/-- Structural size of a simple type, strictly decreasing from `σ ⇒ τ` to both `σ` and `τ`. -/
@[expose] public def typeSize {Base : Type u} : SimpleType Base → ℕ
  | .base _ => 0
  | .arrow σ τ => 1 + typeSize σ + typeSize τ

@[simp] public theorem eraseType_base {Base : Type u} (ι : Base) :
    eraseType (.base ι) = .base PUnit.unit := rfl

@[simp] public theorem eraseType_arrow {Base : Type u} (σ τ : SimpleType Base) :
    eraseType (.arrow σ τ) = .arrow (eraseType σ) (eraseType τ) := rfl

@[simp] public theorem argTypes_base {Base : Type u} (ι : Base) :
    argTypes (.base ι) = [] := rfl

@[simp] public theorem argTypes_arrow {Base : Type u} (σ τ : SimpleType Base) :
    argTypes (.arrow σ τ) = σ :: argTypes τ := rfl

@[simp] public theorem retSort_base {Base : Type u} (ι : Base) :
    retSort (.base ι) = ι := rfl

@[simp] public theorem retSort_arrow {Base : Type u} (σ τ : SimpleType Base) :
    retSort (.arrow σ τ) = retSort τ := rfl

@[simp] public theorem arity_base {Base : Type u} (ι : Base) :
    arity (.base ι) = 0 := rfl

@[simp] public theorem arity_arrow {Base : Type u} (σ τ : SimpleType Base) :
    arity (.arrow σ τ) = arity τ + 1 := rfl

/-- The length of `argTypes τ` equals `arity τ`. -/
public theorem length_argTypes {Base : Type u} (τ : SimpleType Base) :
    (argTypes τ).length = arity τ := rfl

@[simp] public theorem mkArrowList_nil {Base : Type u} (τ : SimpleType Base) :
    mkArrowList [] τ = τ := rfl

@[simp] public theorem mkArrowList_cons {Base : Type u} (σ : SimpleType Base)
    (σs : List (SimpleType Base)) (τ : SimpleType Base) :
    mkArrowList (σ :: σs) τ = .arrow σ (mkArrowList σs τ) := rfl

/-- Appending two argument type lists composes `mkArrowList`. -/
public theorem mkArrowList_append {Base : Type u} (σs₁ σs₂ : List (SimpleType Base))
    (τ : SimpleType Base) :
    mkArrowList (σs₁ ++ σs₂) τ = mkArrowList σs₁ (mkArrowList σs₂ τ) := by
  induction σs₁ with
  | nil => rfl
  | cons σ σs ih => simp [ih]

/-- Reconstructing a type from its `argTypes` and `retSort` recovers the type. -/
public theorem mkArrowList_argTypes_retSort {Base : Type u} (τ : SimpleType Base) :
    mkArrowList (argTypes τ) (.base (retSort τ)) = τ := by
  induction τ with
  | base ι => rfl
  | arrow σ τ _ ih => simp [ih]

/-- `argTypes` of a curried arrow list decomposes as a list concatenation. -/
public theorem argTypes_mkArrowList {Base : Type u} (σs : List (SimpleType Base))
    (τ : SimpleType Base) :
    argTypes (mkArrowList σs τ) = σs ++ argTypes τ := by
  induction σs with
  | nil => rfl
  | cons σ σs ih => simp [ih]

/-- Maximal arity of a curried arrow list is additive. -/
public theorem arity_mkArrowList {Base : Type u} (σs : List (SimpleType Base))
    (τ : SimpleType Base) :
    arity (mkArrowList σs τ) = σs.length + arity τ := by
  simp [arity, argTypes_mkArrowList]

/-- Return sort of a curried arrow list equals the return sort of the codomain. -/
public theorem retSort_mkArrowList {Base : Type u} (σs : List (SimpleType Base))
    (τ : SimpleType Base) :
    retSort (mkArrowList σs τ) = retSort τ := by
  induction σs with
  | nil => rfl
  | cons σ σs ih => simp [ih]

/-- Erasing base sorts commutes with `argTypes`. -/
public theorem argTypes_eraseType {Base : Type u} (τ : SimpleType Base) :
    argTypes (eraseType τ) = (argTypes τ).map eraseType := by
  induction τ with
  | base _ => rfl
  | arrow σ τ _ ih => simp [ih]

/-- Erasing base sorts preserves maximal arity. -/
@[simp] public theorem arity_eraseType {Base : Type u} (τ : SimpleType Base) :
    arity (eraseType τ) = arity τ := by
  simp [arity, argTypes_eraseType]

/-- Erasing base sorts commutes with `mkArrowList`. -/
public theorem eraseType_mkArrowList {Base : Type u} (σs : List (SimpleType Base))
    (τ : SimpleType Base) :
    eraseType (mkArrowList σs τ) = mkArrowList (σs.map eraseType) (eraseType τ) := by
  induction σs with
  | nil => rfl
  | cons σ σs ih => simp [ih]

/-- Erasing an already collapsed `TypeStruct` is the identity. -/
@[simp] public theorem eraseType_typeStruct (τ : TypeStruct) :
    eraseType τ = τ := by
  induction τ with
  | base u => cases u; rfl
  | arrow σ τ ih₁ ih₂ => simp [ih₁, ih₂]

/-- A simple type has arity `0` if and only if it is a base sort. -/
public theorem arity_eq_zero_iff {Base : Type u} {τ : SimpleType Base} :
    arity τ = 0 ↔ ∃ ι, τ = .base ι := by
  cases τ with
  | base ι => exact ⟨fun _ ↦ ⟨ι, rfl⟩, fun _ ↦ rfl⟩
  | arrow σ τ => simp

/-- Every argument type in `argTypes τ` has strictly smaller `typeSize` than `τ`. -/
public theorem typeSize_lt_of_mem_argTypes {Base : Type u} {τ σ : SimpleType Base}
    (h : σ ∈ argTypes τ) : typeSize σ < typeSize τ := by
  induction τ with
  | base _ => simp at h
  | arrow σ₁ τ₁ _ ih =>
    simp only [argTypes_arrow, List.mem_cons] at h
    rcases h with rfl | hmem
    · simp only [typeSize]; omega
    · have := ih hmem
      simp only [typeSize]; omega

/-- The `typeSize` of a codomain is strictly smaller than that of an arrow type. -/
public theorem typeSize_arrow_right_lt {Base : Type u} (σ τ : SimpleType Base) :
    typeSize τ < typeSize (.arrow σ τ) := by
  simp only [typeSize]; omega

/-- The `typeSize` of a domain is strictly smaller than that of an arrow type. -/
public theorem typeSize_arrow_left_lt {Base : Type u} (σ τ : SimpleType Base) :
    typeSize σ < typeSize (.arrow σ τ) := by
  simp only [typeSize]; omega

/-- `mkArrowList` is injective when the argument lists have equal length. -/
public theorem mkArrowList_inj_of_length_eq {Base : Type u}
    {σs₁ σs₂ : List (SimpleType Base)} {τ₁ τ₂ : SimpleType Base}
    (hlen : σs₁.length = σs₂.length)
    (heq : mkArrowList σs₁ τ₁ = mkArrowList σs₂ τ₂) :
    σs₁ = σs₂ ∧ τ₁ = τ₂ := by
  induction σs₁ generalizing σs₂ with
  | nil =>
    cases σs₂ with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons σ₁ σs₁ ih =>
    cases σs₂ with
    | nil => simp at hlen
    | cons σ₂ σs₂ =>
      simp only [mkArrowList_cons, Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty.arrow.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨rfl, rfl⟩ := ih hlen hrest
      exact ⟨rfl, rfl⟩

/-! ### Curried applicative terms -/

/-- Curried applicative terms built from variables, function symbols, and application
(without `λ`-abstraction, `main.tex:75,133-135`). -/
inductive RawTerm (Sym : Type u) (Var : Type v) : Type max u v where
  /-- A variable `x`. -/
  | var : Var → RawTerm Sym Var
  /-- A function symbol (constant) `f`. -/
  | sym : Sym → RawTerm Sym Var
  /-- Curried application `s t`. -/
  | app : RawTerm Sym Var → RawTerm Sym Var → RawTerm Sym Var

/-- Apply a head term `h` to a list of arguments `[s₁, …, sₙ]`, yielding `h s₁ ⋯ sₙ`. -/
@[expose] public def applyList {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (args : List (RawTerm Sym Var)) : RawTerm Sym Var :=
  args.foldl RawTerm.app h

/-- Head atom (variable or function symbol) of a curried term. -/
@[expose] public def termHead {Sym : Type u} {Var : Type v} : RawTerm Sym Var → Sum Var Sym
  | .var x => .inl x
  | .sym f => .inr f
  | .app s _ => termHead s

/-- Head term (`RawTerm.var x` or `RawTerm.sym f`) of a curried term. -/
@[expose] public def headAtom {Sym : Type u} {Var : Type v} : RawTerm Sym Var → RawTerm Sym Var
  | .var x => .var x
  | .sym f => .sym f
  | .app s _ => headAtom s

/-- Argument spine `[s₁, …, sₙ]` of a curried term `a s₁ ⋯ sₙ`. -/
@[expose] public def termArgs {Sym : Type u} {Var : Type v} :
    RawTerm Sym Var → List (RawTerm Sym Var)
  | .var _ => []
  | .sym _ => []
  | .app s t => termArgs s ++ [t]

/-- Structural size of a curried term (used for induction in Lemma 1, `main.tex:176`). -/
@[expose] public def termSize {Sym : Type u} {Var : Type v} : RawTerm Sym Var → ℕ
  | .var _ => 1
  | .sym _ => 1
  | .app s t => 1 + termSize s + termSize t

/-- Variables occurring in a curried term (`\Var(s)` in `main.tex:26`). -/
@[expose] public def termVars {Sym : Type u} {Var : Type v} : RawTerm Sym Var → Set Var
  | .var x => {x}
  | .sym _ => ∅
  | .app s t => termVars s ∪ termVars t

/-- Homomorphic substitution `sγ` of a curried term. -/
@[expose] public def subst {Sym : Type u} {Var : Type v}
    (γ : Var → RawTerm Sym Var) : RawTerm Sym Var → RawTerm Sym Var
  | .var x => γ x
  | .sym f => .sym f
  | .app s t => .app (subst γ s) (subst γ t)

@[simp] public theorem termVars_var {Sym : Type u} {Var : Type v} (x : Var) :
    termVars (Sym := Sym) (.var x) = {x} := rfl

@[simp] public theorem termVars_sym {Sym : Type u} {Var : Type v} (f : Sym) :
    termVars (Var := Var) (.sym f) = ∅ := rfl

@[simp] public theorem termVars_app {Sym : Type u} {Var : Type v} (s t : RawTerm Sym Var) :
    termVars (.app s t) = termVars s ∪ termVars t := rfl

@[simp] public theorem applyList_nil {Sym : Type u} {Var : Type v} (h : RawTerm Sym Var) :
    applyList h [] = h := rfl

@[simp] public theorem applyList_cons {Sym : Type u} {Var : Type v}
    (h a : RawTerm Sym Var) (args : List (RawTerm Sym Var)) :
    applyList h (a :: args) = applyList (.app h a) args := rfl

/-- Concatenating argument spines corresponds to iterated `applyList`. -/
public theorem applyList_append {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (xs ys : List (RawTerm Sym Var)) :
    applyList h (xs ++ ys) = applyList (applyList h xs) ys :=
  List.foldl_append

/-- Appending a single argument to a spine equals outer application. -/
@[simp] public theorem applyList_concat {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (xs : List (RawTerm Sym Var)) (a : RawTerm Sym Var) :
    applyList h (xs ++ [a]) = .app (applyList h xs) a := by
  simp [applyList_append]

/-- Every curried term reconstructs from its head atom and argument spine. -/
public theorem applyList_headAtom_termArgs {Sym : Type u} {Var : Type v}
    (t : RawTerm Sym Var) :
    applyList (headAtom t) (termArgs t) = t := by
  induction t with
  | var x => rfl
  | sym f => rfl
  | app s u ihs _ => simp [headAtom, termArgs, ihs]

@[simp] public theorem termHead_applyList {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (xs : List (RawTerm Sym Var)) :
    termHead (applyList h xs) = termHead h := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => simp [ih, termHead]

@[simp] public theorem headAtom_applyList {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (xs : List (RawTerm Sym Var)) :
    headAtom (applyList h xs) = headAtom h := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => simp [ih, headAtom]

@[simp] public theorem termArgs_applyList {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (xs : List (RawTerm Sym Var)) :
    termArgs (applyList h xs) = termArgs h ++ xs := by
  induction xs generalizing h with
  | nil => simp
  | cons a xs ih => simp [ih, termArgs]

/-- Head-spine decomposition is injective on variable-headed terms. -/
public theorem applyList_var_inj {Sym : Type u} {Var : Type v}
    {x y : Var} {xs ys : List (RawTerm Sym Var)}
    (h : applyList (.var x) xs = applyList (.var y) ys) :
    x = y ∧ xs = ys := by
  have hHead := congrArg termHead h
  simp only [termHead_applyList, termHead, Sum.inl.injEq] at hHead
  have hArgs := congrArg termArgs h
  simp only [termArgs_applyList, termArgs, List.nil_append] at hArgs
  exact ⟨hHead, hArgs⟩

/-- Head-spine decomposition is injective on symbol-headed terms. -/
public theorem applyList_sym_inj {Sym : Type u} {Var : Type v}
    {f g : Sym} {xs ys : List (RawTerm Sym Var)}
    (h : applyList (.sym f) xs = applyList (.sym g) ys) :
    f = g ∧ xs = ys := by
  have hHead := congrArg termHead h
  simp only [termHead_applyList, termHead, Sum.inr.injEq] at hHead
  have hArgs := congrArg termArgs h
  simp only [termArgs_applyList, termArgs, List.nil_append] at hArgs
  exact ⟨hHead, hArgs⟩

/-- A variable-headed term can never equal a symbol-headed term. -/
public theorem applyList_var_ne_sym {Sym : Type u} {Var : Type v}
    (x : Var) (f : Sym) (xs ys : List (RawTerm Sym Var)) :
    applyList (.var x) xs ≠ applyList (.sym f) ys := by
  intro h
  have hHead := congrArg termHead h
  simp [termHead] at hHead

/-- Every curried term is either variable-headed or symbol-headed. -/
public theorem eq_applyList_var_or_sym {Sym : Type u} {Var : Type v}
    (t : RawTerm Sym Var) :
    (∃ x xs, t = applyList (.var x) xs) ∨ (∃ f xs, t = applyList (.sym f) xs) := by
  induction t with
  | var x => exact Or.inl ⟨x, [], rfl⟩
  | sym f => exact Or.inr ⟨f, [], rfl⟩
  | app s u ihs _ =>
    rcases ihs with ⟨x, xs, rfl⟩ | ⟨f, xs, rfl⟩
    · exact Or.inl ⟨x, xs ++ [u], by simp⟩
    · exact Or.inr ⟨f, xs ++ [u], by simp⟩

/-- Substitution distributes over `applyList`. -/
public theorem subst_applyList {Sym : Type u} {Var : Type v}
    (γ : Var → RawTerm Sym Var) (h : RawTerm Sym Var) (xs : List (RawTerm Sym Var)) :
    subst γ (applyList h xs) = applyList (subst γ h) (xs.map (subst γ)) := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => simp [ih, subst]

/-- Every argument in a spine has strictly smaller `termSize` than the full term. -/
public theorem termSize_lt_applyList {Sym : Type u} {Var : Type v}
    {h : RawTerm Sym Var} {xs : List (RawTerm Sym Var)} {a : RawTerm Sym Var}
    (ha : a ∈ xs) :
    termSize a < termSize (applyList h xs) := by
  induction xs generalizing h with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · suffices ∀ (u : RawTerm Sym Var) (ys : List (RawTerm Sym Var)),
          termSize u ≤ termSize (applyList u ys) by
        have hle := this (.app h a) xs
        simp only [applyList_cons, termSize] at hle ⊢
        omega
      intro u ys
      induction ys generalizing u with
      | nil => exact le_refl _
      | cons y ys ihy =>
        have hstep := ihy (.app u y)
        simp only [applyList_cons, termSize] at hstep ⊢
        omega
    · exact ih hmem

/-- `termVars` of a spine application is the union of head and argument variables. -/
public theorem termVars_applyList {Sym : Type u} {Var : Type v}
    (h : RawTerm Sym Var) (xs : List (RawTerm Sym Var)) :
    termVars (applyList h xs) = termVars h ∪ ⋃ a ∈ xs, termVars a := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    ext x
    simp only [applyList_concat, termVars, Set.mem_union, ih, Set.mem_iUnion,
      List.mem_append, List.mem_singleton]
    constructor
    · rintro ((hx | ⟨b, hb, hbx⟩) | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨b, ⟨Or.inl hb, hbx⟩⟩
      · exact Or.inr ⟨a, ⟨Or.inr rfl, hx⟩⟩
    · rintro (hx | ⟨b, ⟨hb | rfl, hbx⟩⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨b, hb, hbx⟩)
      · exact Or.inr hbx

/-- Substitution agrees on terms whose variables agree under two substitutions. -/
public theorem subst_congr {Sym : Type u} {Var : Type v}
    {γ₁ γ₂ : Var → RawTerm Sym Var} {s : RawTerm Sym Var}
    (h : ∀ x ∈ termVars s, γ₁ x = γ₂ x) :
    subst γ₁ s = subst γ₂ s := by
  induction s with
  | var x => exact h x rfl
  | sym f => rfl
  | app s t ihs iht =>
    simp only [subst]
    rw [ihs (fun x hx ↦ h x (Or.inl hx)), iht (fun x hx ↦ h x (Or.inr hx))]

/-- Variables of a substituted term come from substituted images of occurring variables. -/
public theorem mem_termVars_subst {Sym : Type u} {Var : Type v}
    {γ : Var → RawTerm Sym Var} {s : RawTerm Sym Var} {y : Var} :
    y ∈ termVars (subst γ s) ↔ ∃ x ∈ termVars s, y ∈ termVars (γ x) := by
  induction s with
  | var x => simp [subst, termVars]
  | sym f => simp [subst, termVars]
  | app s t ihs iht =>
    simp only [subst, termVars, Set.mem_union, ihs, iht]
    constructor
    · rintro (⟨x, hx, hy⟩ | ⟨x, hx, hy⟩)
      · exact ⟨x, Or.inl hx, hy⟩
      · exact ⟨x, Or.inr hx, hy⟩
    · rintro ⟨x, hx | hx, hy⟩
      · exact Or.inl ⟨x, hx, hy⟩
      · exact Or.inr ⟨x, hx, hy⟩

/-! ### Typing of curried terms -/

/-- Typing judgment `s :: τ` for curried applicative terms with fixed symbol and variable types. -/
inductive HasType {Base : Type u} {Sym : Type v} {Var : Type w}
    (symType : Sym → SimpleType Base) (varType : Var → SimpleType Base) :
    RawTerm Sym Var → SimpleType Base → Prop where
  | var (x : Var) : HasType symType varType (.var x) (varType x)
  | sym (f : Sym) : HasType symType varType (.sym f) (symType f)
  | app {s t : RawTerm Sym Var} {σ τ : SimpleType Base} :
      HasType symType varType s (.arrow σ τ) →
      HasType symType varType t σ →
      HasType symType varType (.app s t) τ

/-- A term is well-typed if it possesses some simple type. -/
public def WellTyped {Base : Type u} {Sym : Type v} {Var : Type w}
    (symType : Sym → SimpleType Base) (varType : Var → SimpleType Base)
    (s : RawTerm Sym Var) : Prop :=
  ∃ τ, HasType symType varType s τ

/-- A typing derivation witnesses `WellTyped`. -/
public theorem HasType.wellTyped {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {s : RawTerm Sym Var} {τ : SimpleType Base}
    (ht : HasType symType varType s τ) :
    WellTyped symType varType s :=
  ⟨τ, ht⟩

/-- Extracting a typing derivation from `WellTyped`. -/
public theorem WellTyped.exists_type {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {s : RawTerm Sym Var} (h : WellTyped symType varType s) :
    ∃ τ, HasType symType varType s τ :=
  h

/-- Well-typed curried terms as a subtype. -/
public abbrev TypedTerm {Base : Type u} {Sym : Type v} {Var : Type w}
    (symType : Sym → SimpleType Base) (varType : Var → SimpleType Base) :
    Type max v w :=
  { s : RawTerm Sym Var // WellTyped symType varType s }

/-- Every curried term has at most one simple type. -/
public theorem HasType.unique {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {s : RawTerm Sym Var} {τ₁ τ₂ : SimpleType Base}
    (h₁ : HasType symType varType s τ₁) (h₂ : HasType symType varType s τ₂) :
    τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | var x => cases h₂; rfl
  | sym f => cases h₂; rfl
  | app hs ht ihs _ =>
    cases h₂ with
    | app hs' _ =>
      have heq := ihs hs'
      injection heq

private theorem forall₂_append_singleton_iff {α β : Type*} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β} {b : β} :
    List.Forall₂ R (xs ++ [a]) (ys ++ [b]) ↔ List.Forall₂ R xs ys ∧ R a b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys =>
      constructor
      · intro h
        have hlen := h.length_eq
        simp at hlen
      · rintro ⟨h, _⟩
        cases h
  | cons x xs ih =>
    cases ys with
    | nil =>
      constructor
      · intro h
        have hlen := h.length_eq
        simp at hlen
      · rintro ⟨h, _⟩
        cases h
    | cons y ys =>
      constructor
      · intro h
        cases h with
        | cons hxy hrest =>
          obtain ⟨hxs, hab⟩ := ih.mp hrest
          exact ⟨.cons hxy hxs, hab⟩
      · rintro ⟨h, hab⟩
        cases h with
        | cons hxy hxs => exact .cons hxy (ih.mpr ⟨hxs, hab⟩)

/-- Characterization of typing for an iterated spine application `h s₁ ⋯ sₙ`. -/
public theorem hasType_applyList_iff {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {h : RawTerm Sym Var} {args : List (RawTerm Sym Var)} {τ : SimpleType Base} :
    HasType symType varType (applyList h args) τ ↔
      ∃ σs, HasType symType varType h (mkArrowList σs τ) ∧
        List.Forall₂ (HasType symType varType) args σs := by
  induction args using List.reverseRecOn generalizing τ with
  | nil =>
    constructor
    · intro ht; exact ⟨[], ht, .nil⟩
    · rintro ⟨σs, hh, hfa⟩
      cases hfa
      exact hh
  | append_singleton xs a ih =>
    constructor
    · intro ht
      rw [applyList_concat] at ht
      cases ht with
      | app hxs ha =>
        obtain ⟨σs, hh, hfa⟩ := ih.mp hxs
        refine ⟨σs ++ [_], ?_, forall₂_append_singleton_iff.mpr ⟨hfa, ha⟩⟩
        simpa [mkArrowList_append] using hh
    · rintro ⟨σs, hh, hfa⟩
      rw [applyList_concat]
      have hlen : σs.length = xs.length + 1 := by
        simpa using hfa.length_eq.symm
      obtain ⟨σs', σ, rfl⟩ : ∃ σs' σ, σs = σs' ++ [σ] := by
        rcases List.eq_nil_or_concat σs with rfl | ⟨σs', σ, rfl⟩
        · simp at hlen
        · exact ⟨σs', σ, by simp⟩
      obtain ⟨hfa_xs, ha⟩ := forall₂_append_singleton_iff.mp hfa
      rw [mkArrowList_append, mkArrowList_cons, mkArrowList_nil] at hh
      exact .app (ih.mpr ⟨σs', hh, hfa_xs⟩) ha

/-- Every argument of a well-typed spine application is well-typed with the corresponding
prefix of `argTypes` of the head's type. -/
public theorem hasType_applyList_arg {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {h : RawTerm Sym Var} {args : List (RawTerm Sym Var)} {τ τh : SimpleType Base}
    (ht : HasType symType varType (applyList h args) τ)
    (hh : HasType symType varType h τh) :
    args.length + arity τ = arity τh ∧
      ∀ (i : ℕ) (hi : i < args.length),
        ∃ (hτ : i < (argTypes τh).length),
          HasType symType varType args[i] (argTypes τh)[i] := by
  obtain ⟨σs, hh', hfa⟩ := hasType_applyList_iff.mp ht
  have heq : τh = mkArrowList σs τ := hh.unique hh'
  subst heq
  have hlen : args.length = σs.length := hfa.length_eq
  refine ⟨by rw [arity_mkArrowList, hlen], fun i hi ↦ ?_⟩
  have hiσ : i < σs.length := hlen ▸ hi
  have hτ : i < (argTypes (mkArrowList σs τ)).length := by
    rw [argTypes_mkArrowList, List.length_append]
    omega
  refine ⟨hτ, ?_⟩
  have hget := List.forall₂_iff_get.mp hfa |>.2 i hi hiσ
  have harg : (argTypes (mkArrowList σs τ))[i] = σs[i] := by
    simp [argTypes_mkArrowList, List.getElem_append_left hiσ]
  rw [harg]
  exact hget

/-- Erasing base sorts preserves typing of any curried term without modifying the syntax. -/
public theorem HasType.erase {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {s : RawTerm Sym Var} {τ : SimpleType Base}
    (ht : HasType symType varType s τ) :
    HasType (eraseType ∘ symType) (eraseType ∘ varType) s (eraseType τ) := by
  induction ht with
  | var x => exact .var x
  | sym f => exact .sym f
  | app _ _ ihs iht => exact .app ihs iht

/-- A well-typed substitution preserves typing of every curried term. -/
public theorem HasType.subst {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {γ : Var → RawTerm Sym Var}
    (hγ : ∀ x, HasType symType varType (γ x) (varType x))
    {s : RawTerm Sym Var} {τ : SimpleType Base}
    (ht : HasType symType varType s τ) :
    HasType symType varType (subst γ s) τ := by
  induction ht with
  | var x => exact hγ x
  | sym f => exact .sym f
  | app _ _ ihs iht => exact .app ihs iht

/-! ### Single-hole applicative contexts -/

/-- Single-hole applicative contexts `C[·]` (`main.tex:113-114`). -/
inductive RawContext (Sym : Type u) (Var : Type v) : Type max u v where
  /-- Empty context `□`. -/
  | hole : RawContext Sym Var
  /-- Left application context `C[·] t`. -/
  | appLeft : RawContext Sym Var → RawTerm Sym Var → RawContext Sym Var
  /-- Right application context `s C[·]`. -/
  | appRight : RawTerm Sym Var → RawContext Sym Var → RawContext Sym Var

/-- Fill the hole of a context `C` with a term `s`, yielding `C[s]`. -/
@[expose] public def RawContext.fill {Sym : Type u} {Var : Type v} :
    RawContext Sym Var → RawTerm Sym Var → RawTerm Sym Var
  | .hole, s => s
  | .appLeft C t, s => .app (C.fill s) t
  | .appRight t C, s => .app t (C.fill s)

/-- Appropriately-typed context judgment: `HasContextType symType varType C σ τ` holds when
placing any term of type `σ` in the hole of `C` produces a term of type `τ`. -/
inductive HasContextType {Base : Type u} {Sym : Type v} {Var : Type w}
    (symType : Sym → SimpleType Base) (varType : Var → SimpleType Base) :
    RawContext Sym Var → SimpleType Base → SimpleType Base → Prop where
  | hole (σ : SimpleType Base) : HasContextType symType varType .hole σ σ
  | appLeft {C : RawContext Sym Var} {t : RawTerm Sym Var} {σ α β : SimpleType Base} :
      HasContextType symType varType C σ (.arrow α β) →
      HasType symType varType t α →
      HasContextType symType varType (.appLeft C t) σ β
  | appRight {t : RawTerm Sym Var} {C : RawContext Sym Var} {σ α β : SimpleType Base} :
      HasType symType varType t (.arrow α β) →
      HasContextType symType varType C σ α →
      HasContextType symType varType (.appRight t C) σ β

/-- Filling an appropriately-typed context with a term of the hole type yields a term
of the result type. -/
public theorem HasContextType.fill {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {C : RawContext Sym Var} {s : RawTerm Sym Var} {σ τ : SimpleType Base}
    (hC : HasContextType symType varType C σ τ)
    (hs : HasType symType varType s σ) :
    HasType symType varType (C.fill s) τ := by
  induction hC with
  | hole _ => exact hs
  | appLeft _ ht ih => exact .app (ih hs) ht
  | appRight ht _ ih => exact .app ht (ih hs)

/-- Erasing base sorts preserves context typing. -/
public theorem HasContextType.erase {Base : Type u} {Sym : Type v} {Var : Type w}
    {symType : Sym → SimpleType Base} {varType : Var → SimpleType Base}
    {C : RawContext Sym Var} {σ τ : SimpleType Base}
    (hC : HasContextType symType varType C σ τ) :
    HasContextType (eraseType ∘ symType) (eraseType ∘ varType) C
      (eraseType σ) (eraseType τ) := by
  induction hC with
  | hole _ => exact .hole _
  | appLeft _ ht ih => exact .appLeft ih ht.erase
  | appRight ht _ ih => exact .appRight ht.erase ih

end Papers.arxiv_2406_18493
