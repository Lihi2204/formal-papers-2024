module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Rewriting.LTerm
public import Papers.arxiv_2405_00440.Rewriting.Term
public import Papers.arxiv_2405_00440.Rewriting.NonConfluence
public import PaperLib.Logic.ProofTheory.Rewriting

import Mathlib.Data.Nat.Notation

/-!
# Rewriting on `Syntax`, Non-Confluence (`thm:confluence`), Normal Forms, and Strong Normalization

This module extends $\beta$- and $\underline{\beta}$-reduction across `Decl`, `Context`, `RDecl`,
`RContext`, and `Syntax`. Under standard Lean axioms it completes the Case-2 refutation of
`thm:confluence` (`not_thm_confluence` and the corresponding non-confluence theorems on `Decl`,
`Context`, `RDecl`, and `RContext`), preserves $\underline{\beta}$-confluence
(`Syntax.confluent_lbetaStep`), proves uniqueness of $\beta$-normal forms across all syntactic
categories (`Syntax.normalForm_unique`), and formalizes normal forms (`IsNF`, `IsNFOf`, `nf?`)
and strong normalization (`IsSN`) along with the non-normalizing witness
$(\lambda x\diamond:y.\,x\,x)(\lambda x\diamond:y.\,x\,x)$.

## Main declarations

- `Papers.arxiv_2405_00440.Decl.BetaStep`, `Papers.arxiv_2405_00440.Context.BetaStep`,
  `Papers.arxiv_2405_00440.RDecl.BetaStep`, `Papers.arxiv_2405_00440.RContext.BetaStep`:
  compatible one-step $\beta$-reduction on declarations and contexts.
- `Papers.arxiv_2405_00440.Syntax.BetaStep`,
  `Papers.arxiv_2405_00440.Syntax.LBetaStep`: compatible $\beta$- and
  $\underline{\beta}$-reduction on `Syntax`.
- `Papers.arxiv_2405_00440.not_thm_confluence` (plus `Decl.not_confluent_betaStep`,
  `Context.not_confluent_betaStep`, `RDecl.not_confluent_betaStep`,
  `RContext.not_confluent_betaStep`): Case-2 refutation of `thm:confluence`
  (`¬ Relation.IsConfluent Syntax.BetaStep`).
- `Papers.arxiv_2405_00440.Syntax.confluent_lbetaStep`: confluence of
  $\underline{\beta}$-reduction on `Syntax`.
- `Papers.arxiv_2405_00440.Syntax.normalForm_unique` (plus `Decl.normalForm_unique`,
  `Context.normalForm_unique`, `RDecl.normalForm_unique`, `RContext.normalForm_unique`,
  `nf?_eq_some_iff_of_normalForm_unique`, `nf?_syntax_eq_some_iff`): uniqueness of
  $\beta$-normal forms across `Syntax`.
- `Papers.arxiv_2405_00440.IsNF`, `Papers.arxiv_2405_00440.IsNFOf`,
  `Papers.arxiv_2405_00440.nf?`, `Papers.arxiv_2405_00440.IsSN`: normal forms and strong
  normalization (`def:nf-sn`).
- `Papers.arxiv_2405_00440.Syntax.betaStep_nonvacuous`: non-vacuity witness for
  `Syntax.BetaStep` reaching a normal form.
- `Papers.arxiv_2405_00440.omegaTerm`, `Papers.arxiv_2405_00440.not_isSN_omegaTerm`,
  `Papers.arxiv_2405_00440.not_hasNormalForm_omegaTerm`: non-normalizing witness from
  `def:nf-sn`.

## Source correspondence

Corresponds to `main.tex`.
-/

namespace Papers.arxiv_2405_00440

public section

lemma restrBetaStep_nonempty {ρ ρ' : Restriction} (h : Term.RestrBetaStep ρ ρ') : ρ'.Nonempty := by
  classical
  cases h with
  | eraseInsert _ _ => exact ⟨_, Finset.mem_insert_self _ _⟩

lemma restrMultiBeta_nonempty {ρ ρ' : Restriction} (h : Term.RestrMultiBeta ρ ρ')
    (hne : ρ.Nonempty) : ρ'.Nonempty := by
  induction h with
  | refl => exact hne
  | tail _ hstep _ => exact restrBetaStep_nonempty hstep

/-- One-step elementwise compatible reduction on a `List`. -/
inductive ListBetaStep {α : Type} (r : α → α → Prop) : List α → List α → Prop
  /-- Reduce the head element. -/
  | head {a a' : α} (l : List α) : r a a' → ListBetaStep r (a :: l) (a' :: l)
  /-- Reduce inside the tail list. -/
  | tail (a : α) {l l' : List α} : ListBetaStep r l l' → ListBetaStep r (a :: l) (a :: l')

private lemma reflTransGen_listBetaStep_nil {α : Type} {r : α → α → Prop} {ys : List α}
    (h : Relation.ReflTransGen (ListBetaStep r) [] ys) : ys = [] := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; cases hstep

private lemma reflTransGen_listBetaStep_cons {α : Type} {r : α → α → Prop} {a : α} {as ys : List α}
    (h : Relation.ReflTransGen (ListBetaStep r) (a :: as) ys) :
    ∃ b bs, ys = b :: bs ∧ Relation.ReflTransGen r a b ∧
      Relation.ReflTransGen (ListBetaStep r) as bs := by
  induction h with
  | refl => exact ⟨a, as, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨b, bs, rfl, hab, has⟩
    cases hstep with
    | head _ ha => exact ⟨_, bs, rfl, hab.tail ha, has⟩
    | tail _ hs => exact ⟨b, _, rfl, hab, has.tail hs⟩

private lemma reflTransGen_listBetaStep_head {α : Type} {r : α → α → Prop}
    {a b : α} (l : List α) (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen (ListBetaStep r) (a :: l) (b :: l) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.head l hstep)

private lemma not_isConfluent_listBetaStep {α : Type} {r : α → α → Prop}
    (hr : ¬ Relation.IsConfluent r) : ¬ Relation.IsConfluent (ListBetaStep r) := by
  intro hconf
  apply hr
  intro a b₁ b₂ h₁ h₂
  rcases hconf [a] [b₁] [b₂] (reflTransGen_listBetaStep_head [] h₁)
      (reflTransGen_listBetaStep_head [] h₂) with ⟨l, hl₁, hl₂⟩
  rcases reflTransGen_listBetaStep_cons hl₁ with ⟨c₁, cs₁, rfl, h1c, _⟩
  rcases reflTransGen_listBetaStep_cons hl₂ with ⟨c₂, cs₂, heq, h2c, _⟩
  cases heq
  exact ⟨c₁, h1c, h2c⟩

private lemma normalForm_unique_listBetaStep {α : Type} {r : α → α → Prop}
    (huniq : ∀ {a b c : α},
      Relation.HasNormalForm r a b → Relation.HasNormalForm r a c → b = c)
    {l l₁ l₂ : List α}
    (h₁ : Relation.HasNormalForm (ListBetaStep r) l l₁)
    (h₂ : Relation.HasNormalForm (ListBetaStep r) l l₂) : l₁ = l₂ := by
  induction l generalizing l₁ l₂ with
  | nil =>
    rw [reflTransGen_listBetaStep_nil h₁.1, reflTransGen_listBetaStep_nil h₂.1]
  | cons a as ih =>
    rcases reflTransGen_listBetaStep_cons h₁.1 with ⟨b₁, bs₁, rfl, hb₁, hbs₁⟩
    rcases reflTransGen_listBetaStep_cons h₂.1 with ⟨b₂, bs₂, rfl, hb₂, hbs₂⟩
    have hnf_b₁ : Relation.IsNormalForm r b₁ := fun x hx ↦ h₁.2 _ (.head bs₁ hx)
    have hnf_b₂ : Relation.IsNormalForm r b₂ := fun x hx ↦ h₂.2 _ (.head bs₂ hx)
    have hnf_bs₁ : Relation.IsNormalForm (ListBetaStep r) bs₁ :=
      fun xs hxs ↦ h₁.2 _ (.tail b₁ hxs)
    have hnf_bs₂ : Relation.IsNormalForm (ListBetaStep r) bs₂ :=
      fun xs hxs ↦ h₂.2 _ (.tail b₂ hxs)
    rw [huniq ⟨hb₁, hnf_b₁⟩ ⟨hb₂, hnf_b₂⟩, ih ⟨hbs₁, hnf_bs₁⟩ ⟨hbs₂, hnf_bs₂⟩]

namespace Decl

/-- Compatible one-step $\beta$-reduction on declarations $x\,\rho : A$. -/
inductive BetaStep : Decl → Decl → Prop
  /-- Reduce inside the restriction set $\rho$. -/
  | restr (x : Var) {ρ ρ' : Restriction} (A : Term) :
      Term.RestrBetaStep ρ ρ' → BetaStep ⟨x, ρ, A⟩ ⟨x, ρ', A⟩
  /-- Reduce inside the declared type $A$. -/
  | type (x : Var) (ρ : Restriction) {A A' : Term} :
      Term.BetaStep A A' → BetaStep ⟨x, ρ, A⟩ ⟨x, ρ, A'⟩

/-- Multi-step $\beta$-reduction on declarations. -/
abbrev MultiBeta : Decl → Decl → Prop := Relation.ReflTransGen BetaStep

/-- $\beta$-conversion on declarations. -/
abbrev BetaConv : Decl → Decl → Prop := Relation.EqvGen BetaStep

private lemma multiBeta_inv {δ₁ δ₂ : Decl} (h : MultiBeta δ₁ δ₂) :
    δ₁.var = δ₂.var ∧ Term.RestrMultiBeta δ₁.restr δ₂.restr ∧
      Term.MultiBeta δ₁.type δ₂.type := by
  induction h with
  | refl => exact ⟨rfl, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hv, hr, ht⟩
    cases hstep with
    | restr _ _ hs => exact ⟨hv, hr.tail hs, ht⟩
    | type _ _ hs => exact ⟨hv, hr, ht.tail hs⟩

private lemma multiBeta_mk {x : Var} {ρ ρ' : Restriction} {A A' : Term}
    (hρ : Term.RestrMultiBeta ρ ρ') (hA : Term.MultiBeta A A') :
    MultiBeta ⟨x, ρ, A⟩ ⟨x, ρ', A'⟩ := by
  have h1 : MultiBeta ⟨x, ρ, A⟩ ⟨x, ρ', A⟩ := by
    induction hρ with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.restr x A hstep)
  have h2 : MultiBeta ⟨x, ρ', A⟩ ⟨x, ρ', A'⟩ := by
    induction hA with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.type x ρ' hstep)
  exact h1.trans h2

/-- Non-confluence of $\to_\beta$ on declarations. -/
theorem not_confluent_betaStep : ¬ Relation.IsConfluent BetaStep := by
  intro hconf
  rcases Term.nonConfluent_witness with ⟨A, N₁, N₂, _, h1, h2, hnj⟩
  rcases hconf ⟨.star 0, ∅, A⟩ ⟨.star 0, ∅, N₁⟩ ⟨.star 0, ∅, N₂⟩
      (multiBeta_mk .refl h1) (multiBeta_mk .refl h2) with ⟨δ', h₁', h₂'⟩
  exact hnj ⟨δ'.type, (multiBeta_inv h₁').2.2, (multiBeta_inv h₂').2.2⟩

/-- Uniqueness of `BetaStep` normal forms on declarations. -/
theorem normalForm_unique {δ δ₁ δ₂ : Decl}
    (h₁ : Relation.HasNormalForm BetaStep δ δ₁)
    (h₂ : Relation.HasNormalForm BetaStep δ δ₂) : δ₁ = δ₂ := by
  rcases multiBeta_inv h₁.1 with ⟨hv₁, hr₁, ht₁⟩
  rcases multiBeta_inv h₂.1 with ⟨hv₂, hr₂, ht₂⟩
  have hnf_r₁ : Relation.IsNormalForm Term.RestrBetaStep δ₁.restr :=
    fun _ hρ ↦ h₁.2 _ (.restr δ₁.var δ₁.type hρ)
  have hnf_r₂ : Relation.IsNormalForm Term.RestrBetaStep δ₂.restr :=
    fun _ hρ ↦ h₂.2 _ (.restr δ₂.var δ₂.type hρ)
  have hnf_t₁ : Relation.IsNormalForm Term.BetaStep δ₁.type :=
    fun _ hA ↦ h₁.2 _ (.type δ₁.var δ₁.restr hA)
  have hnf_t₂ : Relation.IsNormalForm Term.BetaStep δ₂.type :=
    fun _ hA ↦ h₂.2 _ (.type δ₂.var δ₂.restr hA)
  have hr : δ₁.restr = δ₂.restr := Term.normalForm_unique_restr ⟨hr₁, hnf_r₁⟩ ⟨hr₂, hnf_r₂⟩
  have ht : δ₁.type = δ₂.type := Term.normalForm_unique ⟨ht₁, hnf_t₁⟩ ⟨ht₂, hnf_t₂⟩
  cases δ₁; cases δ₂
  simp only at hv₁ hv₂ hr ht
  have hv := hv₁.symm.trans hv₂
  subst hv; subst hr; subst ht; rfl

end Decl

namespace Context

/-- Compatible one-step $\beta$-reduction on typing contexts $\Delta$. -/
abbrev BetaStep : Context → Context → Prop := ListBetaStep Decl.BetaStep

/-- Multi-step $\beta$-reduction on typing contexts. -/
abbrev MultiBeta : Context → Context → Prop := Relation.ReflTransGen BetaStep

/-- $\beta$-conversion on typing contexts. -/
abbrev BetaConv : Context → Context → Prop := Relation.EqvGen BetaStep

/-- Non-confluence of $\to_\beta$ on typing contexts. -/
theorem not_confluent_betaStep : ¬ Relation.IsConfluent BetaStep :=
  not_isConfluent_listBetaStep Decl.not_confluent_betaStep

/-- Uniqueness of `BetaStep` normal forms on typing contexts. -/
theorem normalForm_unique {Δ Δ₁ Δ₂ : Context}
    (h₁ : Relation.HasNormalForm BetaStep Δ Δ₁)
    (h₂ : Relation.HasNormalForm BetaStep Δ Δ₂) : Δ₁ = Δ₂ :=
  normalForm_unique_listBetaStep Decl.normalForm_unique h₁ h₂

end Context

namespace RDecl

/-- Compatible one-step $\beta$-reduction on restricted declarations $x\,\rho$. -/
inductive BetaStep : RDecl → RDecl → Prop
  /-- Reduce inside the nonempty restriction set $\rho$. -/
  | restr (x : Var) {ρ ρ' : Restriction} (hne : ρ.Nonempty) (hne' : ρ'.Nonempty) :
      Term.RestrBetaStep ρ ρ' → BetaStep ⟨x, ρ, hne⟩ ⟨x, ρ', hne'⟩

/-- Multi-step $\beta$-reduction on restricted declarations. -/
abbrev MultiBeta : RDecl → RDecl → Prop := Relation.ReflTransGen BetaStep

/-- $\beta$-conversion on restricted declarations. -/
abbrev BetaConv : RDecl → RDecl → Prop := Relation.EqvGen BetaStep

private lemma multiBeta_inv {γ₁ γ₂ : RDecl} (h : MultiBeta γ₁ γ₂) :
    γ₁.var = γ₂.var ∧ Term.RestrMultiBeta γ₁.restr γ₂.restr := by
  induction h with
  | refl => exact ⟨rfl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hv, hr⟩
    cases hstep with
    | restr _ _ _ hs => exact ⟨hv, hr.tail hs⟩

private lemma multiBeta_mk {x : Var} {ρ ρ' : Restriction}
    (hne : ρ.Nonempty) (hne' : ρ'.Nonempty) (h : Term.RestrMultiBeta ρ ρ') :
    MultiBeta ⟨x, ρ, hne⟩ ⟨x, ρ', hne'⟩ := by
  have aux : ∀ {s' : Restriction} (hs : Term.RestrMultiBeta ρ s'),
      ∀ hne'' : s'.Nonempty, MultiBeta ⟨x, ρ, hne⟩ ⟨x, s', hne''⟩ := by
    intro s' hs
    induction hs with
    | refl => intro hne''; exact .refl
    | @tail s₁ s₂ _ hstep ih =>
      intro hne₂
      have hne₁ : s₁.Nonempty := by
        cases hstep with
        | eraseInsert ha _ => exact ⟨_, ha⟩
      exact (ih hne₁).tail (.restr x hne₁ hne₂ hstep)
  exact aux h hne'

private lemma restrMultiBeta_empty_inv {ρ : Restriction} (h : Term.RestrMultiBeta ∅ ρ) :
    ρ = ∅ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    cases hstep with
    | eraseInsert ha _ => exact absurd ha (Finset.notMem_empty _)

/-- Non-confluence of $\to_\beta$ on restricted declarations. -/
theorem not_confluent_betaStep : ¬ Relation.IsConfluent BetaStep := by
  intro hconf
  apply Term.not_confluent_restrBetaStep
  intro ρ ρ₁ ρ₂ h₁ h₂
  rcases ρ.eq_empty_or_nonempty with rfl | hne
  · rw [restrMultiBeta_empty_inv h₁, restrMultiBeta_empty_inv h₂]
    exact ⟨∅, .refl, .refl⟩
  · have hne₁ := restrMultiBeta_nonempty h₁ hne
    have hne₂ := restrMultiBeta_nonempty h₂ hne
    rcases hconf ⟨.star 0, ρ, hne⟩ ⟨.star 0, ρ₁, hne₁⟩ ⟨.star 0, ρ₂, hne₂⟩
        (multiBeta_mk hne hne₁ h₁) (multiBeta_mk hne hne₂ h₂) with ⟨γ', h₁', h₂'⟩
    exact ⟨γ'.restr, (multiBeta_inv h₁').2, (multiBeta_inv h₂').2⟩

/-- Uniqueness of `BetaStep` normal forms on restricted declarations. -/
theorem normalForm_unique {γ γ₁ γ₂ : RDecl}
    (h₁ : Relation.HasNormalForm BetaStep γ γ₁)
    (h₂ : Relation.HasNormalForm BetaStep γ γ₂) : γ₁ = γ₂ := by
  rcases multiBeta_inv h₁.1 with ⟨hv₁, hr₁⟩
  rcases multiBeta_inv h₂.1 with ⟨hv₂, hr₂⟩
  have hnf_r₁ : Relation.IsNormalForm Term.RestrBetaStep γ₁.restr :=
    fun _ hρ ↦ h₁.2 _ (.restr γ₁.var γ₁.nonempty (restrBetaStep_nonempty hρ) hρ)
  have hnf_r₂ : Relation.IsNormalForm Term.RestrBetaStep γ₂.restr :=
    fun _ hρ ↦ h₂.2 _ (.restr γ₂.var γ₂.nonempty (restrBetaStep_nonempty hρ) hρ)
  have hr : γ₁.restr = γ₂.restr := Term.normalForm_unique_restr ⟨hr₁, hnf_r₁⟩ ⟨hr₂, hnf_r₂⟩
  cases γ₁; cases γ₂
  simp only at hv₁ hv₂ hr
  have hv := hv₁.symm.trans hv₂
  subst hv; subst hr; rfl

end RDecl

namespace RContext

/-- Compatible one-step $\beta$-reduction on restriction contexts $\Gamma$. -/
abbrev BetaStep : RContext → RContext → Prop := ListBetaStep RDecl.BetaStep

/-- Multi-step $\beta$-reduction on restriction contexts. -/
abbrev MultiBeta : RContext → RContext → Prop := Relation.ReflTransGen BetaStep

/-- $\beta$-conversion on restriction contexts. -/
abbrev BetaConv : RContext → RContext → Prop := Relation.EqvGen BetaStep

/-- Non-confluence of $\to_\beta$ on restriction contexts. -/
theorem not_confluent_betaStep : ¬ Relation.IsConfluent BetaStep :=
  not_isConfluent_listBetaStep RDecl.not_confluent_betaStep

/-- Uniqueness of `BetaStep` normal forms on restriction contexts. -/
theorem normalForm_unique {Γ Γ₁ Γ₂ : RContext}
    (h₁ : Relation.HasNormalForm BetaStep Γ Γ₁)
    (h₂ : Relation.HasNormalForm BetaStep Γ Γ₂) : Γ₁ = Γ₂ :=
  normalForm_unique_listBetaStep RDecl.normalForm_unique h₁ h₂

end RContext

namespace Syntax

/-- Compatible one-step $\beta$-reduction across all entities in `Syntax`. -/
inductive BetaStep : Syntax → Syntax → Prop
  /-- Reduce inside a finite-set restriction. -/
  | restr {ρ ρ' : Restriction} : Term.RestrBetaStep ρ ρ' → BetaStep (.restr ρ) (.restr ρ')
  /-- Reduce inside a declaration. -/
  | decl {δ δ' : Decl} : Decl.BetaStep δ δ' → BetaStep (.decl δ) (.decl δ')
  /-- Reduce inside a typing context. -/
  | ctx {Δ Δ' : Context} : Context.BetaStep Δ Δ' → BetaStep (.ctx Δ) (.ctx Δ')
  /-- Reduce inside a restricted declaration. -/
  | rdecl {γ γ' : RDecl} : RDecl.BetaStep γ γ' → BetaStep (.rdecl γ) (.rdecl γ')
  /-- Reduce inside a restriction context. -/
  | rctx {Γ Γ' : RContext} : RContext.BetaStep Γ Γ' → BetaStep (.rctx Γ) (.rctx Γ')
  /-- Reduce inside an $\mathsf{f}$-cube term. -/
  | term {A A' : Term} : Term.BetaStep A A' → BetaStep (.term A) (.term A')

/-- Compatible one-step $\underline{\beta}$-reduction across `Syntax` (acting on `LTerm`). -/
inductive LBetaStep : Syntax → Syntax → Prop
  /-- Reduce inside a pure untyped $\lambda$-term. -/
  | lterm {M M' : LTerm} : LTerm.BetaStep M M' → LBetaStep (.lterm M) (.lterm M')

/-- Multi-step $\beta$-reduction $\chi_1 \rrightarrow_\beta \chi_2$ on `Syntax`. -/
abbrev MultiBeta : Syntax → Syntax → Prop := Relation.ReflTransGen BetaStep

/-- $\beta$-conversion $\chi_1 =_\beta \chi_2$ on `Syntax`. -/
abbrev BetaConv : Syntax → Syntax → Prop := Relation.EqvGen BetaStep

/-- Multi-step $\underline{\beta}$-reduction on `Syntax`. -/
abbrev LMultiBeta : Syntax → Syntax → Prop := Relation.ReflTransGen LBetaStep

/-- $\underline{\beta}$-conversion on `Syntax`. -/
abbrev LBetaConv : Syntax → Syntax → Prop := Relation.EqvGen LBetaStep

private lemma multiBeta_restr_inv {ρ : Restriction} {χ : Syntax}
    (h : MultiBeta (.restr ρ) χ) :
    ∃ ρ' : Restriction, χ = .restr ρ' ∧ Term.RestrMultiBeta ρ ρ' := by
  have aux : ∀ χ₀ χ : Syntax, MultiBeta χ₀ χ → ∀ ρ, χ₀ = .restr ρ →
      ∃ ρ', χ = .restr ρ' ∧ Term.RestrMultiBeta ρ ρ' := by
    intro χ₀ χ h
    induction h with
    | refl => rintro ρ rfl; exact ⟨ρ, rfl, .refl⟩
    | tail _ hstep ih =>
      intro ρ h₀
      rcases ih ρ h₀ with ⟨ρ₁, rfl, hρ₁⟩
      cases hstep with
      | restr hs => exact ⟨_, rfl, hρ₁.tail hs⟩
  exact aux (.restr ρ) χ h ρ rfl

private lemma multiBeta_decl_inv {δ : Decl} {χ : Syntax} (h : MultiBeta (.decl δ) χ) :
    ∃ δ' : Decl, χ = .decl δ' ∧ Decl.MultiBeta δ δ' := by
  have aux : ∀ χ₀ χ : Syntax, MultiBeta χ₀ χ → ∀ δ, χ₀ = .decl δ →
      ∃ δ', χ = .decl δ' ∧ Decl.MultiBeta δ δ' := by
    intro χ₀ χ h
    induction h with
    | refl => rintro δ rfl; exact ⟨δ, rfl, .refl⟩
    | tail _ hstep ih =>
      intro δ h₀
      rcases ih δ h₀ with ⟨δ₁, rfl, hδ₁⟩
      cases hstep with
      | decl hs => exact ⟨_, rfl, hδ₁.tail hs⟩
  exact aux (.decl δ) χ h δ rfl

private lemma multiBeta_ctx_inv {Δ : Context} {χ : Syntax} (h : MultiBeta (.ctx Δ) χ) :
    ∃ Δ' : Context, χ = .ctx Δ' ∧ Context.MultiBeta Δ Δ' := by
  have aux : ∀ χ₀ χ : Syntax, MultiBeta χ₀ χ → ∀ Δ, χ₀ = .ctx Δ →
      ∃ Δ', χ = .ctx Δ' ∧ Context.MultiBeta Δ Δ' := by
    intro χ₀ χ h
    induction h with
    | refl => rintro Δ rfl; exact ⟨Δ, rfl, .refl⟩
    | tail _ hstep ih =>
      intro Δ h₀
      rcases ih Δ h₀ with ⟨Δ₁, rfl, hΔ₁⟩
      cases hstep with
      | ctx hs => exact ⟨_, rfl, hΔ₁.tail hs⟩
  exact aux (.ctx Δ) χ h Δ rfl

private lemma multiBeta_rdecl_inv {γ : RDecl} {χ : Syntax} (h : MultiBeta (.rdecl γ) χ) :
    ∃ γ' : RDecl, χ = .rdecl γ' ∧ RDecl.MultiBeta γ γ' := by
  have aux : ∀ χ₀ χ : Syntax, MultiBeta χ₀ χ → ∀ γ, χ₀ = .rdecl γ →
      ∃ γ', χ = .rdecl γ' ∧ RDecl.MultiBeta γ γ' := by
    intro χ₀ χ h
    induction h with
    | refl => rintro γ rfl; exact ⟨γ, rfl, .refl⟩
    | tail _ hstep ih =>
      intro γ h₀
      rcases ih γ h₀ with ⟨γ₁, rfl, hγ₁⟩
      cases hstep with
      | rdecl hs => exact ⟨_, rfl, hγ₁.tail hs⟩
  exact aux (.rdecl γ) χ h γ rfl

private lemma multiBeta_rctx_inv {Γ : RContext} {χ : Syntax} (h : MultiBeta (.rctx Γ) χ) :
    ∃ Γ' : RContext, χ = .rctx Γ' ∧ RContext.MultiBeta Γ Γ' := by
  have aux : ∀ χ₀ χ : Syntax, MultiBeta χ₀ χ → ∀ Γ, χ₀ = .rctx Γ →
      ∃ Γ', χ = .rctx Γ' ∧ RContext.MultiBeta Γ Γ' := by
    intro χ₀ χ h
    induction h with
    | refl => rintro Γ rfl; exact ⟨Γ, rfl, .refl⟩
    | tail _ hstep ih =>
      intro Γ h₀
      rcases ih Γ h₀ with ⟨Γ₁, rfl, hΓ₁⟩
      cases hstep with
      | rctx hs => exact ⟨_, rfl, hΓ₁.tail hs⟩
  exact aux (.rctx Γ) χ h Γ rfl

private lemma multiBeta_term_inv {A : Term} {χ : Syntax} (h : MultiBeta (.term A) χ) :
    ∃ A' : Term, χ = .term A' ∧ Term.MultiBeta A A' := by
  have aux : ∀ χ₀ χ : Syntax, MultiBeta χ₀ χ → ∀ A, χ₀ = .term A →
      ∃ A', χ = .term A' ∧ Term.MultiBeta A A' := by
    intro χ₀ χ h
    induction h with
    | refl => rintro A rfl; exact ⟨A, rfl, .refl⟩
    | tail _ hstep ih =>
      intro A h₀
      rcases ih A h₀ with ⟨A₁, rfl, hA₁⟩
      cases hstep with
      | term hs => exact ⟨_, rfl, hA₁.tail hs⟩
  exact aux (.term A) χ h A rfl

private lemma multiBeta_atomic_inv {χ₁ χ₂ : Syntax}
    (hstep_false : ∀ χ', ¬ BetaStep χ₁ χ') (h : MultiBeta χ₁ χ₂) : χ₂ = χ₁ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; exact absurd hstep (hstep_false _)

private lemma multiBeta_lift {α : Type} {r : α → α → Prop} (f : α → Syntax)
    (hf : ∀ {a b}, r a b → BetaStep (f a) (f b)) {a b : α}
    (h : Relation.ReflTransGen r a b) : MultiBeta (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hf hstep)

/-- Confluence of $\underline{\beta}$-reduction on `Syntax`. -/
theorem confluent_lbetaStep : Relation.IsConfluent LBetaStep := by
  intro χ₁ χ₂ χ₃ h₁ h₂
  have aux : ∀ a b : Syntax, LMultiBeta a b →
      (∀ M, a = .lterm M → ∃ M', b = .lterm M' ∧ LTerm.MultiBeta M M') ∧
      ((∀ M, a ≠ .lterm M) → b = a) := by
    intro a b h
    induction h with
    | refl => exact ⟨fun M hM ↦ ⟨M, hM, .refl⟩, fun _ ↦ rfl⟩
    | tail _ hstep ih =>
      refine ⟨?_, ?_⟩
      · intro M hM
        rcases ih.1 M hM with ⟨M₁, rfl, hM₁⟩
        cases hstep with
        | lterm hs => exact ⟨_, rfl, hM₁.tail hs⟩
      · intro hne
        have heq := ih.2 hne
        subst heq
        cases hstep with
        | lterm hs => exact absurd rfl (hne _)
  cases χ₁ with
  | lterm M =>
    rcases (aux _ _ h₁).1 M rfl with ⟨M₁, rfl, hM₁⟩
    rcases (aux _ _ h₂).1 M rfl with ⟨M₂, rfl, hM₂⟩
    rcases LTerm.confluent_betaStep M M₁ M₂ hM₁ hM₂ with ⟨M', h₁', h₂'⟩
    have lift : ∀ {A B : LTerm}, LTerm.MultiBeta A B → LMultiBeta (.lterm A) (.lterm B) := by
      intro A B h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (.lterm hstep)
    exact ⟨.lterm M', lift h₁', lift h₂'⟩
  | nat _ | sort _ | var _ | binder _ | restr _ | decl _ | ctx _ | rdecl _ | rctx _
  | term _ | rule _ | ruleSet _ =>
    rw [(aux _ _ h₁).2 (fun _ h ↦ by cases h), (aux _ _ h₂).2 (fun _ h ↦ by cases h)]
    exact ⟨_, .refl, .refl⟩

/-- Uniqueness of `BetaStep` normal forms across all entities in `Syntax`. -/
theorem normalForm_unique {χ χ₁ χ₂ : Syntax}
    (h₁ : Relation.HasNormalForm BetaStep χ χ₁)
    (h₂ : Relation.HasNormalForm BetaStep χ χ₂) : χ₁ = χ₂ := by
  cases χ with
  | restr ρ =>
    rcases multiBeta_restr_inv h₁.1 with ⟨ρ₁, rfl, hρ₁⟩
    rcases multiBeta_restr_inv h₂.1 with ⟨ρ₂, rfl, hρ₂⟩
    have hnf₁ : Relation.IsNormalForm Term.RestrBetaStep ρ₁ :=
      fun _ hs ↦ h₁.2 _ (.restr hs)
    have hnf₂ : Relation.IsNormalForm Term.RestrBetaStep ρ₂ :=
      fun _ hs ↦ h₂.2 _ (.restr hs)
    exact congrArg Syntax.restr (Term.normalForm_unique_restr ⟨hρ₁, hnf₁⟩ ⟨hρ₂, hnf₂⟩)
  | decl δ =>
    rcases multiBeta_decl_inv h₁.1 with ⟨δ₁, rfl, hδ₁⟩
    rcases multiBeta_decl_inv h₂.1 with ⟨δ₂, rfl, hδ₂⟩
    have hnf₁ : Relation.IsNormalForm Decl.BetaStep δ₁ := fun _ hs ↦ h₁.2 _ (.decl hs)
    have hnf₂ : Relation.IsNormalForm Decl.BetaStep δ₂ := fun _ hs ↦ h₂.2 _ (.decl hs)
    exact congrArg Syntax.decl (Decl.normalForm_unique ⟨hδ₁, hnf₁⟩ ⟨hδ₂, hnf₂⟩)
  | ctx Δ =>
    rcases multiBeta_ctx_inv h₁.1 with ⟨Δ₁, rfl, hΔ₁⟩
    rcases multiBeta_ctx_inv h₂.1 with ⟨Δ₂, rfl, hΔ₂⟩
    have hnf₁ : Relation.IsNormalForm Context.BetaStep Δ₁ := fun _ hs ↦ h₁.2 _ (.ctx hs)
    have hnf₂ : Relation.IsNormalForm Context.BetaStep Δ₂ := fun _ hs ↦ h₂.2 _ (.ctx hs)
    exact congrArg Syntax.ctx (Context.normalForm_unique ⟨hΔ₁, hnf₁⟩ ⟨hΔ₂, hnf₂⟩)
  | rdecl γ =>
    rcases multiBeta_rdecl_inv h₁.1 with ⟨γ₁, rfl, hγ₁⟩
    rcases multiBeta_rdecl_inv h₂.1 with ⟨γ₂, rfl, hγ₂⟩
    have hnf₁ : Relation.IsNormalForm RDecl.BetaStep γ₁ := fun _ hs ↦ h₁.2 _ (.rdecl hs)
    have hnf₂ : Relation.IsNormalForm RDecl.BetaStep γ₂ := fun _ hs ↦ h₂.2 _ (.rdecl hs)
    exact congrArg Syntax.rdecl (RDecl.normalForm_unique ⟨hγ₁, hnf₁⟩ ⟨hγ₂, hnf₂⟩)
  | rctx Γ =>
    rcases multiBeta_rctx_inv h₁.1 with ⟨Γ₁, rfl, hΓ₁⟩
    rcases multiBeta_rctx_inv h₂.1 with ⟨Γ₂, rfl, hΓ₂⟩
    have hnf₁ : Relation.IsNormalForm RContext.BetaStep Γ₁ := fun _ hs ↦ h₁.2 _ (.rctx hs)
    have hnf₂ : Relation.IsNormalForm RContext.BetaStep Γ₂ := fun _ hs ↦ h₂.2 _ (.rctx hs)
    exact congrArg Syntax.rctx (RContext.normalForm_unique ⟨hΓ₁, hnf₁⟩ ⟨hΓ₂, hnf₂⟩)
  | term A =>
    rcases multiBeta_term_inv h₁.1 with ⟨A₁, rfl, hA₁⟩
    rcases multiBeta_term_inv h₂.1 with ⟨A₂, rfl, hA₂⟩
    have hnf₁ : Relation.IsNormalForm Term.BetaStep A₁ := fun _ hs ↦ h₁.2 _ (.term hs)
    have hnf₂ : Relation.IsNormalForm Term.BetaStep A₂ := fun _ hs ↦ h₂.2 _ (.term hs)
    exact congrArg Syntax.term (Term.normalForm_unique ⟨hA₁, hnf₁⟩ ⟨hA₂, hnf₂⟩)
  | nat _ | sort _ | var _ | lterm _ | binder _ | rule _ | ruleSet _ =>
    rw [multiBeta_atomic_inv (fun _ h ↦ by cases h) h₁.1,
      multiBeta_atomic_inv (fun _ h ↦ by cases h) h₂.1]

/-- Standing-hypothesis non-vacuity witness for `Syntax.BetaStep`: the closed term
$(\lambda (x^*\,\diamond : *).\,x^*)\,*$ reduces in one $\beta$-step to the distinct normal form
$*$. -/
theorem betaStep_nonvacuous :
    ∃ A B : Term, A.freeVars = ∅ ∧ Syntax.term A ≠ Syntax.term B ∧
      BetaStep (.term A) (.term B) ∧ Relation.IsNormalForm BetaStep (.term B) := by
  let idStar : Term := Term.bind .lam (.star 0) ∅ (Term.sort .star) (Term.var (.star 0))
  let redex : Term := Term.app idStar (Term.sort .star)
  refine ⟨redex, Term.sort .star, ?_, ?_, ?_, ?_⟩
  · ext u
    simp [redex, idStar, Term.mem_freeVars_bind_iff]
  · intro heq
    exact Term.sort_ne_app .star idStar (Term.sort .star) (Syntax.term.inj heq).symm
  · have hstep := Term.BetaStep.beta (.star 0) ∅ (Term.sort .star)
      (Term.var (.star 0)) (Term.sort .star)
    simpa [redex, idStar] using BetaStep.term hstep
  · intro χ hstep
    cases hstep with
    | term ht =>
      have aux : ∀ A B : Term, Term.BetaStep A B → A = Term.sort .star → False := by
        intro A B hs hA
        cases hs with
        | beta _ _ _ _ _ | appL _ _ | appR _ _ => exact absurd hA.symm (Term.sort_ne_app _ _ _)
        | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
          exact absurd hA.symm (Term.sort_ne_bind _ _ _ _ _ _)
      exact aux (Term.sort .star) _ ht rfl

end Syntax

/-- Case-2 refutation of Theorem 1 (`thm:confluence`, `main.tex`,
`arXiv:2405.00440v1`): compatible one-step $\beta$-reduction `Syntax.BetaStep` is not confluent. -/
theorem not_thm_confluence : ¬ Relation.IsConfluent Syntax.BetaStep := by
  intro hconf
  apply Term.not_confluent_betaStep
  intro A A₁ A₂ h₁ h₂
  rcases hconf (.term A) (.term A₁) (.term A₂)
      (Syntax.multiBeta_lift .term (fun h ↦ .term h) h₁)
      (Syntax.multiBeta_lift .term (fun h ↦ .term h) h₂) with ⟨χ', h₁', h₂'⟩
  rcases Syntax.multiBeta_term_inv h₁' with ⟨A₁', rfl, hA₁'⟩
  rcases Syntax.multiBeta_term_inv h₂' with ⟨A₂', heq, hA₂'⟩
  cases heq
  exact ⟨A₁', hA₁', hA₂'⟩

/-! ### Normal Forms and Strong Normalization (`def:nf-sn`) -/

/-- A syntactic entity $\chi$ is in normal form (`isnf`) wrt `r` iff no $\chi'$ has `r χ χ'`. -/
abbrev IsNF {α : Type} (r : α → α → Prop) (χ : α) : Prop := Relation.IsNormalForm r χ

/-- $\chi'$ is a normal form of $\chi$ wrt `r` iff $\chi \rrightarrow_r \chi'$ and
$\mathrm{isnf}(\chi')$. -/
abbrev IsNFOf {α : Type} (r : α → α → Prop) (χ χ' : α) : Prop := Relation.HasNormalForm r χ χ'

/-- Partial normal form $\mathrm{nf}_r(\chi)$ as an `Option α`, `some χ'` when a unique normal
form exists and `none` otherwise. -/
noncomputable def nf? {α : Type} (r : α → α → Prop) (χ : α) : Option α := by
  classical
  exact if h : ∃ χ', Relation.HasNormalForm r χ χ' then some (Classical.choose h) else none

lemma nf?_eq_some_iff_of_normalForm_unique {α : Type} {r : α → α → Prop}
    (huniq : ∀ {a b c : α},
      Relation.HasNormalForm r a b → Relation.HasNormalForm r a c → b = c)
    {χ χ' : α} : nf? r χ = some χ' ↔ Relation.HasNormalForm r χ χ' := by
  classical
  dsimp only [nf?]
  split_ifs with h
  · constructor
    · intro heq
      obtain rfl : Classical.choose h = χ' := Option.some.inj heq
      exact Classical.choose_spec h
    · intro hnf
      congr 1
      exact huniq (Classical.choose_spec h) hnf
  · constructor
    · intro heq; cases heq
    · intro hnf; exact absurd ⟨χ', hnf⟩ h

lemma nf?_eq_some_iff {α : Type} {r : α → α → Prop} (hconf : Relation.IsConfluent r)
    {χ χ' : α} : nf? r χ = some χ' ↔ Relation.HasNormalForm r χ χ' :=
  nf?_eq_some_iff_of_normalForm_unique
    (fun h₁ h₂ ↦ Relation.normalForm_unique_of_isConfluent hconf h₁ h₂)

lemma nf?_syntax_eq_some_iff {χ χ' : Syntax} :
    nf? Syntax.BetaStep χ = some χ' ↔ Relation.HasNormalForm Syntax.BetaStep χ χ' :=
  nf?_eq_some_iff_of_normalForm_unique Syntax.normalForm_unique

lemma nf?_term_eq_some_iff {A B : Term} :
    nf? Term.BetaStep A = some B ↔ Relation.HasNormalForm Term.BetaStep A B :=
  nf?_eq_some_iff_of_normalForm_unique Term.normalForm_unique

/-- Strong normalization `SN(χ)`: no infinite `r`-reduction sequence starts from `χ`. -/
abbrev IsSN {α : Type} (r : α → α → Prop) (χ : α) : Prop :=
  χ ∈ Relation.wellFoundedPart (flip r)

lemma isSN_iff_forall {α : Type} {r : α → α → Prop} {χ : α} :
    IsSN r χ ↔ ∀ χ', r χ χ' → IsSN r χ' :=
  Relation.mem_wellFoundedPart_iff_forall

/-- Body $(\lambda (x\,\diamond : y).\,x\,x)$ of the untyped self-application witness in
`def:nf-sn`. -/
noncomputable def omegaSub : Term :=
  Term.bind .lam (.star 0) diamond (Term.var (.star 1))
    (Term.app (Term.var (.star 0)) (Term.var (.star 0)))

/-- Non-normalizing term $(\lambda x\diamond:y.\,x\,x)(\lambda x\diamond:y.\,x\,x)$ from
`def:nf-sn`. -/
noncomputable def omegaTerm : Term :=
  Term.app omegaSub omegaSub

lemma betaStep_omegaTerm_self : Term.BetaStep omegaTerm omegaTerm := by
  have hstep := Term.BetaStep.beta (.star 0) diamond (Term.var (.star 1))
    (Term.app (Term.var (.star 0)) (Term.var (.star 0))) omegaSub
  simpa [omegaTerm, omegaSub] using hstep

private lemma betaStep_var_false (v : Var) (N : Term) : ¬ Term.BetaStep (Term.var v) N := by
  intro h
  have aux : ∀ A B : Term, Term.BetaStep A B → A = Term.var v → False := by
    intro A B h hA
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ => exact absurd hA.symm (Term.var_ne_app _ _ _)
    | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hA.symm (Term.var_ne_bind _ _ _ _ _ _)
  exact aux (Term.var v) N h rfl

private lemma isNormalForm_app_var_var (u v : Var) :
    IsNF Term.BetaStep (Term.app (Term.var u) (Term.var v)) := by
  intro M h
  have aux : ∀ A B : Term, Term.BetaStep A B → A = Term.app (Term.var u) (Term.var v) → False := by
    intro A B h hA
    cases h with
    | @beta x ρ T U C =>
      obtain ⟨heq, _⟩ := Term.app_inj.mp hA
      exact absurd heq.symm (Term.var_ne_bind u .lam x ρ T U)
    | appL _ hstep =>
      obtain ⟨heq, _⟩ := Term.app_inj.mp hA
      rw [heq] at hstep
      exact betaStep_var_false u _ hstep
    | appR _ hstep =>
      obtain ⟨_, heq⟩ := Term.app_inj.mp hA
      rw [heq] at hstep
      exact betaStep_var_false v _ hstep
    | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hA (Term.bind_ne_app _ _ _ _ _ _ _)
  exact aux _ M h rfl

private lemma isNormalForm_omegaSub : IsNF Term.BetaStep omegaSub := by
  intro M h
  have aux : ∀ A B : Term, Term.BetaStep A B → A = omegaSub → False := by
    intro A B h hA
    cases h with
    | beta _ _ _ _ _ | appL _ _ | appR _ _ =>
      exact absurd hA.symm (Term.bind_ne_app _ _ _ _ _ _ _)
    | @bindRestrErase b x ρ a a' T U ha _ =>
      obtain ⟨_, _, hρ, _⟩ := Term.bind_inj_head hA.symm
      rw [← hρ] at ha
      exact Finset.notMem_empty _ ha
    | @bindType b x ρ T T' U hT =>
      obtain ⟨_, _, _, hT_eq⟩ := Term.bind_inj_head hA.symm
      rw [← hT_eq] at hT
      exact betaStep_var_false (.star 1) T' hT
    | @bindBody b x ρ T U U' hU =>
      obtain ⟨rfl, hxs, rfl, _⟩ := Term.bind_inj_head hA.symm
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar .star (insert x (insert (.star 0) U.freeVars))
      have hzU : z ∉ U.freeVars := fun hm ↦ hz (by simp [hm])
      have hne : z ≠ .star 0 := fun hm ↦ hz (by simp [hm])
      have hsw := Term.bind_inj_of_fresh (z := z) hA.symm hzs
        (Or.inr (by simp [hne])) (Or.inr hzU)
      have hsw' : Term.swapVar x z U = Term.app (Term.var z) (Term.var z) := by
        rw [← hsw, Term.swapVar_app, Term.swapVar_var,
          VarPerm.swap_apply_left (x := .star 0) (y := z) hzs.symm]
      have hstep := Term.betaStep_swapVar x z hU
      rw [hsw'] at hstep
      exact isNormalForm_app_var_var z z _ hstep
  exact aux omegaSub M h rfl

private lemma betaStep_omegaTerm_eq {M : Term} (h : Term.BetaStep omegaTerm M) :
    M = omegaTerm := by
  have aux : ∀ A B : Term, Term.BetaStep A B → A = omegaTerm → B = omegaTerm := by
    intro A B h hA
    cases h with
    | @beta x ρ T U C =>
      obtain ⟨heq1, rfl⟩ := Term.app_inj.mp hA
      obtain ⟨_, hxs, _, _⟩ := Term.bind_inj_head heq1
      obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar .star (insert x (insert (.star 0) U.freeVars))
      have hzU : z ∉ U.freeVars := fun hm ↦ hz (by simp [hm])
      have hne : z ≠ .star 0 := fun hm ↦ hz (by simp [hm])
      have heqU := Term.bind_inj_of_fresh (z := z) heq1 (hzs.trans hxs.symm)
        (Or.inr hzU) (Or.inr (by simp [hne]))
      rw [← Term.subst_swapVar_fresh (hzs.trans hxs.symm) U omegaSub hzU]
      have hsw2 : Term.swapVar x z U = Term.app (Term.var z) (Term.var z) := by
        rw [heqU, Term.swapVar_app, Term.swapVar_var,
          VarPerm.swap_apply_left (x := .star 0) (y := z) hzs.symm]
      rw [hsw2]
      simp [Term.subst_app, Term.subst_var_self, omegaTerm]
    | appL _ hA' =>
      obtain ⟨heq, _⟩ := Term.app_inj.mp hA
      rw [heq] at hA'
      exact absurd hA' (isNormalForm_omegaSub _)
    | appR _ hB' =>
      obtain ⟨_, heq⟩ := Term.app_inj.mp hA
      rw [heq] at hB'
      exact absurd hB' (isNormalForm_omegaSub _)
    | bindRestrErase _ _ _ _ _ _ | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
      exact absurd hA (Term.bind_ne_app _ _ _ _ _ _ _)
  exact aux omegaTerm M h rfl

theorem not_isSN_omegaTerm : ¬ IsSN Term.BetaStep omegaTerm := by
  intro hacc
  have aux : ∀ x : Term, Acc (flip Term.BetaStep) x → x = omegaTerm → False := by
    intro x h
    induction h with
    | intro y _ ih =>
      intro hy
      subst hy
      exact ih omegaTerm betaStep_omegaTerm_self rfl
  exact aux omegaTerm hacc rfl

theorem not_hasNormalForm_omegaTerm :
    ¬ ∃ N : Term, Relation.HasNormalForm Term.BetaStep omegaTerm N := by
  rintro ⟨N, hmulti, hnf⟩
  have heq : ∀ {M : Term}, Term.MultiBeta omegaTerm M → M = omegaTerm := by
    intro M hm
    induction hm with
    | refl => rfl
    | tail _ hstep ih => subst ih; exact betaStep_omegaTerm_eq hstep
  have hN := heq hmulti
  subst hN
  exact hnf omegaTerm betaStep_omegaTerm_self

end

end Papers.arxiv_2405_00440
