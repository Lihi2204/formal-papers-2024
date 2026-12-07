module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Pezlar, "A logic of judgmental
   existence and its relation to proof irrelevance", arXiv:2405.14481 (v1),
   https://arxiv.org/abs/2405.14481v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import Papers.arxiv_2405_14481.CompSyntax

import Mathlib.Tactic.SplitIfs

/-!
# Operational Reduction, Local Expansion, and Subject Reduction

Formalization of neutral and canonical proof expressions, weak-head operational reduction
($\Longrightarrow$), typed contextual reduction (`CtxRedStep`), local $\eta$/modal expansion
($\Longrightarrow_E$), determinism, local confluence, and subject reduction from Ivo Pezlar,
*A logic of judgmental existence and its relation to proof irrelevance* (`arXiv:2405.14481v1`),
verified under standard Lean axioms.

## Main declarations

- `Expr.IsNeutral`, `Expr.IsCanonical`, `Expr.IsSubstitutable.hereditarySubst`: neutral and
  canonical proof expressions and closure of `Expr.IsSubstitutable` under `hereditarySubst`.
- `RedStep`, `CtxRedStep`, `CtxRedStar`, `CtxExpandStep`: weak-head operational reduction,
  typed contextual reduction, reflexive-transitive contextual reduction, and local $\eta$/modal
  expansion, together with determinism (`RedStep.deterministic`, `CtxRedStep.deterministic`),
  local confluence (`isLocallyConfluent_redStep`, `isLocallyConfluent_ctxRedStep`), equivalence on
  well-typed expressions (`ctxRedStep_iff_redStep`, `ctxRedStar_iff_redStar`), and typing
  preservation of expansion (`CtxExpandStep.preserves_hasType`).
- `HasType.of_redStep`, `subject_reduction`, `subject_reduction_star`,
  `raw_exiC_breaks_subject_reduction`, `unguarded_exiC_self_loop`: preservation of typing under
  reduction and counterexamples justifying the `Expr.IsSubstitutable` guard on modal reduction.

## Source correspondence

- `main.tex`, Section 3.1 (lines 941–1105): `Expr.IsNeutral`,
  `Expr.IsCanonical`, `RedStep`, `CtxRedStep`, `CtxRedStar`, `CtxExpandStep`,
  `CtxExpandStep.preserves_hasType`.
- `main.tex`, Section 3.2.2, Lemma 6 (lines 1194–1221):
  `HasType.of_redStep`, `subject_reduction`, `subject_reduction_star`.

## Formalization Notes

In `arXiv:2405.14481v1`, Section 3.1 (lines 1018–1022 and 1087–1091), the modal computation rules
$\triangle\mathrm{C}$ and $\triangle\mathrm{Cj}$ contract
$\mathsf{let}\;\langle x \rangle\;\mathsf{be}\;\langle e' \rangle\;\mathsf{in}\;e \Longrightarrow
\llbracket e' / x \rrbracket e$ for arbitrary $e' \therefore \varphi$, and the recursive rules
$\mathsf{letC}$ / $\mathsf{letCj}$ reducing the scrutinee of `letBox` / `letBoxJ` are used
implicitly in Section 3.2.3 (lines 1314–1322) though omitted from the rule display in Section 3.1.
With the verbatim `Expr.paperHereditarySubst`, `raw_exiC` violates subject reduction
(`raw_exiC_breaks_subject_reduction`); with the type-preserving `Expr.hereditarySubst`,
contracting non-substitutable witnesses $e' = \lambda_{\mathrm{j}} y.\, e_0$ produces a one-step
self-loop (`unguarded_exiC_self_loop`). Guarding $\triangle\mathrm{C}$ and $\triangle\mathrm{Cj}$
by `e'.IsSubstitutable` and including scrutinee congruence `letCongr`/`letCongrJ` restores both
subject reduction and strong normalization.

Additionally, `CtxExpandStep` (`main.tex`, lines 991–995, 1028–1032, 1060–1064, 1096–1100)
explicitly includes the standard named-syntax freshness guard `x ∉ e.freeVars` (reflecting
Barendregt's variable convention). Dropping this guard breaks typing preservation
(`CtxExpandStep.preserves_hasType`): for instance, expanding $0 : p \to p$ in $\Gamma = [(0, p
\to p)]$ at bound variable $x = 0$ yields $\lambda 0.\, \mathsf{ap}(0, 0)$, which is ill-typed
because the inner binder shadows $0 : p \to p$ with $0 : p$.
-/

public section

namespace Papers.arxiv_2405_14481

universe u

/-! ### Neutral and Canonical Proof Expressions -/

namespace Expr

/-- Neutral (non-introduction) expressions: variables, applications, and modal `let`-eliminations.
-/
def IsNeutral : Expr → Prop
  | .var _ | .ap _ _ | .letBox _ _ _ | .apJ _ _ | .letBoxJ _ _ _ => True
  | .lam _ _ | .box _ | .lamJ _ _ | .boxJ _ => False

/-- Definitional unfolding of `Expr.IsNeutral`. -/
theorem isNeutral_def (e : Expr) :
    e.IsNeutral = match e with
      | .var _ | .ap _ _ | .letBox _ _ _ | .apJ _ _ | .letBoxJ _ _ _ => True
      | .lam _ _ | .box _ | .lamJ _ _ | .boxJ _ => False := by
  cases e <;> rfl

/-- Variables are neutral. -/
@[simp] theorem isNeutral_var (x : Nat) : (var x).IsNeutral := trivial
/-- Proof-relevant applications are neutral. -/
@[simp] theorem isNeutral_ap (e₁ e₂ : Expr) : (ap e₁ e₂).IsNeutral := trivial
/-- `letBox` expressions are neutral. -/
@[simp] theorem isNeutral_letBox (x : Nat) (t e : Expr) : (letBox x t e).IsNeutral := trivial
/-- Proof-irrelevant applications are neutral. -/
@[simp] theorem isNeutral_apJ (e₁ e₂ : Expr) : (apJ e₁ e₂).IsNeutral := trivial
/-- `letBoxJ` expressions are neutral. -/
@[simp] theorem isNeutral_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    (letBoxJ x e₁ e₂).IsNeutral := trivial
/-- `.lam` abstractions are not neutral. -/
@[simp] theorem not_isNeutral_lam (x : Nat) (t : Expr) : ¬ (lam x t).IsNeutral :=
  fun h ↦ by rw [isNeutral_def] at h; exact h
/-- `.box` witnesses are not neutral. -/
@[simp] theorem not_isNeutral_box (e : Expr) : ¬ (box e).IsNeutral :=
  fun h ↦ by rw [isNeutral_def] at h; exact h
/-- `.lamJ` abstractions are not neutral. -/
@[simp] theorem not_isNeutral_lamJ (x : Nat) (e : Expr) : ¬ (lamJ x e).IsNeutral :=
  fun h ↦ by rw [isNeutral_def] at h; exact h
/-- `.boxJ` witnesses are not neutral. -/
@[simp] theorem not_isNeutral_boxJ (e : Expr) : ¬ (boxJ e).IsNeutral :=
  fun h ↦ by rw [isNeutral_def] at h; exact h

/-- Canonical (introduction-form) proof expressions: $\lambda$, $\langle \cdot \rangle$,
$\lambda_{\mathrm{j}}$, and $\langle \cdot \rangle_{\mathrm{j}}$. -/
def IsCanonical : Expr → Prop
  | .lam _ _ | .box _ | .lamJ _ _ | .boxJ _ => True
  | .var _ | .ap _ _ | .letBox _ _ _ | .apJ _ _ | .letBoxJ _ _ _ => False

/-- Definitional unfolding of `Expr.IsCanonical`. -/
theorem isCanonical_def (e : Expr) :
    e.IsCanonical = match e with
      | .lam _ _ | .box _ | .lamJ _ _ | .boxJ _ => True
      | .var _ | .ap _ _ | .letBox _ _ _ | .apJ _ _ | .letBoxJ _ _ _ => False := by
  cases e <;> rfl

/-- `.lam` abstractions are canonical. -/
@[simp] theorem isCanonical_lam (x : Nat) (t : Expr) : (lam x t).IsCanonical := trivial
/-- `.box` witnesses are canonical. -/
@[simp] theorem isCanonical_box (e : Expr) : (box e).IsCanonical := trivial
/-- `.lamJ` abstractions are canonical. -/
@[simp] theorem isCanonical_lamJ (x : Nat) (e : Expr) : (lamJ x e).IsCanonical := trivial
/-- `.boxJ` witnesses are canonical. -/
@[simp] theorem isCanonical_boxJ (e : Expr) : (boxJ e).IsCanonical := trivial
/-- Variables are not canonical. -/
@[simp] theorem not_isCanonical_var (x : Nat) : ¬ (var x).IsCanonical :=
  fun h ↦ by rw [isCanonical_def] at h; exact h
/-- Proof-relevant applications are not canonical. -/
@[simp] theorem not_isCanonical_ap (e₁ e₂ : Expr) : ¬ (ap e₁ e₂).IsCanonical :=
  fun h ↦ by rw [isCanonical_def] at h; exact h
/-- `letBox` expressions are not canonical. -/
@[simp] theorem not_isCanonical_letBox (x : Nat) (t e : Expr) : ¬ (letBox x t e).IsCanonical :=
  fun h ↦ by rw [isCanonical_def] at h; exact h
/-- Proof-irrelevant applications are not canonical. -/
@[simp] theorem not_isCanonical_apJ (e₁ e₂ : Expr) : ¬ (apJ e₁ e₂).IsCanonical :=
  fun h ↦ by rw [isCanonical_def] at h; exact h
/-- `letBoxJ` expressions are not canonical. -/
@[simp] theorem not_isCanonical_letBoxJ (x : Nat) (e₁ e₂ : Expr) :
    ¬ (letBoxJ x e₁ e₂).IsCanonical :=
  fun h ↦ by rw [isCanonical_def] at h; exact h

/-- An expression is canonical if and only if it is not neutral. -/
theorem isCanonical_iff_not_isNeutral (e : Expr) : e.IsCanonical ↔ ¬ e.IsNeutral := by
  cases e <;> simp

/-- An expression is neutral if and only if it is not canonical. -/
theorem isNeutral_iff_not_isCanonical (e : Expr) : e.IsNeutral ↔ ¬ e.IsCanonical := by
  cases e <;> simp

private theorem isSubstitutable_hereditarySubst_aux (x : Nat) {e₂ : Expr}
    (h₂ : e₂.IsSubstitutable) :
    ∀ n (e₁ : Expr), e₁.size = n → e₁.IsSubstitutable →
      (e₁.hereditarySubst x e₂).IsSubstitutable := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro e₁ hn h₁
      subst hn
      by_cases ht : e₁.IsTerm
      · rw [hereditarySubst_of_isTerm ht]
        exact h₂.subst ht
      · cases e₁ with
        | var _ | box _ => simp at ht
        | lam _ _ | ap _ _ => exact (ht (by simpa using h₁)).elim
        | lamJ _ _ | apJ _ _ => simp at h₁
        | boxJ a =>
            rw [hereditarySubst_boxJ]
            exact h₂.subst (by simp)
        | letBox y t b =>
            simp only [isSubstitutable_letBox] at h₁
            rw [hereditarySubst_letBox_eq]
            split_ifs
            · simp only [isSubstitutable_letBox]
              exact ih b.size (by simp; omega) b rfl h₁
            · simp only [isSubstitutable_letBox]
              exact ih (b.renameVar y _).size (by simp; omega) _ rfl
                ((isSubstitutable_renameVar y _ b).mpr h₁)
        | letBoxJ y s b =>
            simp only [isSubstitutable_letBoxJ] at h₁
            rw [hereditarySubst_letBoxJ_eq]
            split_ifs
            · simp only [isSubstitutable_letBoxJ]
              exact ih b.size (by simp; omega) b rfl h₁
            · simp only [isSubstitutable_letBoxJ]
              exact ih (b.renameVar y _).size (by simp; omega) _ rfl
                ((isSubstitutable_renameVar y _ b).mpr h₁)

/-- `Expr.hereditarySubst` preserves `Expr.IsSubstitutable` whenever both arguments are
substitutable. -/
theorem IsSubstitutable.hereditarySubst {e₁ e₂ : Expr} (h₁ : e₁.IsSubstitutable)
    (h₂ : e₂.IsSubstitutable) (x : Nat) : (e₁.hereditarySubst x e₂).IsSubstitutable :=
  isSubstitutable_hereditarySubst_aux x h₂ e₁.size e₁ rfl h₁

end Expr

/-! ### Operational Reduction, Contextual Reduction, and Local Expansion -/

/-- Single-step weak-head operational reduction $e \Longrightarrow e'$ on proof expressions. -/
inductive RedStep : Expr → Expr → Prop
  /-- Proof-relevant $\beta$-reduction ($\to\mathrm{C}$). -/
  | impBeta (x : Nat) (t t' : Expr) (ht' : t'.IsTerm) :
      RedStep (.ap (.lam x t) t') (t.subst t' x)
  /-- Congruence in the function position of $\mathsf{ap}$ ($\mathsf{apC}$). -/
  | apCongr {e e' : Expr} (e'' : Expr) :
      RedStep e e' → RedStep (.ap e e'') (.ap e' e'')
  /-- Modal $\beta$-reduction on a proof-relevant box ($\triangle\mathrm{C}$). -/
  | exiBeta (x : Nat) (e' e : Expr) (hs : e'.IsSubstitutable) :
      RedStep (.letBox x (.box e') e) (e'.hereditarySubst x e)
  /-- Congruence in the scrutinee of `letBox` ($\mathsf{letC}$). -/
  | letCongr (x : Nat) {t t' : Expr} (e : Expr) :
      RedStep t t' → RedStep (.letBox x t e) (.letBox x t' e)
  /-- Proof-irrelevant $\beta$-reduction ($\to\mathrm{Cj}$). -/
  | impBetaJ (x : Nat) (e t : Expr) (ht : t.IsTerm) :
      RedStep (.apJ (.lamJ x e) t) (e.subst t x)
  /-- Congruence in the function position of $\mathsf{ap}_{\mathrm{j}}$ ($\mathsf{apCj}$). -/
  | apCongrJ {e e' : Expr} (e'' : Expr) :
      RedStep e e' → RedStep (.apJ e e'') (.apJ e' e'')
  /-- Modal $\beta$-reduction on a proof-irrelevant box ($\triangle\mathrm{Cj}$). -/
  | exiBetaJ (x : Nat) (e' e : Expr) (hs : e'.IsSubstitutable) :
      RedStep (.letBoxJ x (.boxJ e') e) (e'.hereditarySubst x e)
  /-- Congruence in the scrutinee of `letBoxJ` ($\mathsf{letCj}$). -/
  | letCongrJ (x : Nat) {e₁ e₁' : Expr} (e₂ : Expr) :
      RedStep e₁ e₁' → RedStep (.letBoxJ x e₁ e₂) (.letBoxJ x e₁' e₂)

/-- Every expression admitting a `RedStep` is neutral. -/
theorem RedStep.isNeutral_left {e e' : Expr} (h : RedStep e e') : e.IsNeutral := by
  cases h <;> simp

/-- Canonical expressions are normal forms with respect to `RedStep`. -/
theorem Expr.IsCanonical.isNormalForm_redStep {e : Expr} (h : e.IsCanonical) :
    Relation.IsNormalForm RedStep e := by
  rw [Relation.isNormalForm_iff]
  intro e' hr
  exact ((Expr.isCanonical_iff_not_isNeutral e).mp h) hr.isNeutral_left

/-- Weak-head operational reduction `RedStep` is deterministic. -/
theorem RedStep.deterministic {e e₁ e₂ : Expr} (h₁ : RedStep e e₁) (h₂ : RedStep e e₂) :
    e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | impBeta =>
      cases h₂ with
      | impBeta => rfl
      | apCongr _ hr => exact (Expr.not_isNeutral_lam _ _ hr.isNeutral_left).elim
  | apCongr _ hr₁ ih =>
      cases h₂ with
      | impBeta => exact (Expr.not_isNeutral_lam _ _ hr₁.isNeutral_left).elim
      | apCongr _ hr₂ => rw [ih hr₂]
  | exiBeta =>
      cases h₂ with
      | exiBeta => rfl
      | letCongr _ _ hr => exact (Expr.not_isNeutral_box _ hr.isNeutral_left).elim
  | letCongr _ _ hr₁ ih =>
      cases h₂ with
      | exiBeta => exact (Expr.not_isNeutral_box _ hr₁.isNeutral_left).elim
      | letCongr _ _ hr₂ => rw [ih hr₂]
  | impBetaJ =>
      cases h₂ with
      | impBetaJ => rfl
      | apCongrJ _ hr => exact (Expr.not_isNeutral_lamJ _ _ hr.isNeutral_left).elim
  | apCongrJ _ hr₁ ih =>
      cases h₂ with
      | impBetaJ => exact (Expr.not_isNeutral_lamJ _ _ hr₁.isNeutral_left).elim
      | apCongrJ _ hr₂ => rw [ih hr₂]
  | exiBetaJ =>
      cases h₂ with
      | exiBetaJ => rfl
      | letCongrJ _ _ hr => exact (Expr.not_isNeutral_boxJ _ hr.isNeutral_left).elim
  | letCongrJ _ _ hr₁ ih =>
      cases h₂ with
      | exiBetaJ => exact (Expr.not_isNeutral_boxJ _ hr₁.isNeutral_left).elim
      | letCongrJ _ _ hr₂ => rw [ih hr₂]

/-- `RedStep` is locally confluent as an immediate consequence of determinism. -/
theorem isLocallyConfluent_redStep : Relation.IsLocallyConfluent RedStep := by
  rw [Relation.isLocallyConfluent_iff]
  intro a b c hab hac
  exact hab.deterministic hac ▸ Relation.Joinable.refl RedStep b

/-- Operational reduction preserves the proof-term subgrammar `Expr.IsTerm`. -/
theorem RedStep.preserves_isTerm {e e' : Expr} (hr : RedStep e e') (ht : e.IsTerm) :
    e'.IsTerm := by
  induction hr with
  | impBeta _ _ _ ht' =>
      simp only [Expr.isTerm_ap, Expr.isTerm_lam] at ht
      exact ht'.subst ht.1
  | apCongr _ _ ih =>
      simp only [Expr.isTerm_ap] at ht ⊢
      exact ⟨ih ht.1, ht.2⟩
  | exiBeta | letCongr | impBetaJ | apCongrJ | exiBetaJ | letCongrJ =>
      simp at ht

/-- Operational reduction preserves `Expr.IsSubstitutable`. -/
theorem RedStep.preserves_isSubstitutable {e e' : Expr} (hr : RedStep e e')
    (hs : e.IsSubstitutable) : e'.IsSubstitutable := by
  induction hr with
  | impBeta _ _ _ ht' =>
      simp only [Expr.isSubstitutable_ap, Expr.isTerm_lam] at hs
      exact (ht'.subst hs.1).isSubstitutable
  | apCongr _ hr₁ _ =>
      simp only [Expr.isSubstitutable_ap] at hs ⊢
      exact ⟨hr₁.preserves_isTerm hs.1, hs.2⟩
  | exiBeta _ _ _ hs' =>
      simp only [Expr.isSubstitutable_letBox] at hs
      exact hs'.hereditarySubst hs _
  | letCongr =>
      simpa using hs
  | impBetaJ | apCongrJ =>
      simp at hs
  | exiBetaJ _ _ _ hs' =>
      simp only [Expr.isSubstitutable_letBoxJ] at hs
      exact hs'.hereditarySubst hs _
  | letCongrJ =>
      simpa using hs

/-- Contextual reduction judgment $\Gamma \vdash e \Longrightarrow e'$ equipped with typing
premises on redexes. -/
inductive CtxRedStep {P : Type u} (Γ : CompCtx P) : Expr → Expr → Prop
  /-- Contextual proof-relevant $\beta$-reduction ($\to\mathrm{C}$). -/
  | impC {x : Nat} {t t' : Expr} {φ ψ : PropForm P} :
      HasType ((x, φ) :: Γ) t .rel ψ → HasType Γ t' .rel φ →
      CtxRedStep Γ (.ap (.lam x t) t') (t.subst t' x)
  /-- Contextual congruence in the function position of $\mathsf{ap}$ ($\mathsf{apC}$). -/
  | apC {e e' : Expr} (e'' : Expr) :
      CtxRedStep Γ e e' → CtxRedStep Γ (.ap e e'') (.ap e' e'')
  /-- Contextual modal $\beta$-reduction on $\langle e' \rangle$ ($\triangle\mathrm{C}$). -/
  | exiC {x : Nat} {e' e : Expr} {φ γ : PropForm P} :
      HasType ((x, φ) :: Γ) e .irr γ → HasType Γ e' .irr φ → e'.IsSubstitutable →
      CtxRedStep Γ (.letBox x (.box e') e) (e'.hereditarySubst x e)
  /-- Contextual congruence in the scrutinee of `letBox` ($\mathsf{letC}$). -/
  | letC (x : Nat) {t t' : Expr} (e : Expr) :
      CtxRedStep Γ t t' → CtxRedStep Γ (.letBox x t e) (.letBox x t' e)
  /-- Contextual proof-irrelevant $\beta$-reduction ($\to\mathrm{Cj}$). -/
  | impCJ {x : Nat} {e t : Expr} {φ ψ : PropForm P} :
      HasType ((x, φ) :: Γ) e .irr ψ → HasType Γ t .rel φ →
      CtxRedStep Γ (.apJ (.lamJ x e) t) (e.subst t x)
  /-- Contextual congruence in the function position of $\mathsf{ap}_{\mathrm{j}}$
  ($\mathsf{apCj}$). -/
  | apCJ {e e' : Expr} (e'' : Expr) :
      CtxRedStep Γ e e' → CtxRedStep Γ (.apJ e e'') (.apJ e' e'')
  /-- Contextual modal $\beta$-reduction on $\langle e' \rangle_{\mathrm{j}}$
  ($\triangle\mathrm{Cj}$). -/
  | exiCJ {x : Nat} {e' e : Expr} {φ γ : PropForm P} :
      HasType ((x, φ) :: Γ) e .irr γ → HasType Γ e' .irr φ → e'.IsSubstitutable →
      CtxRedStep Γ (.letBoxJ x (.boxJ e') e) (e'.hereditarySubst x e)
  /-- Contextual congruence in the scrutinee of `letBoxJ` ($\mathsf{letCj}$). -/
  | letCJ (x : Nat) {e₁ e₁' : Expr} (e₂ : Expr) :
      CtxRedStep Γ e₁ e₁' → CtxRedStep Γ (.letBoxJ x e₁ e₂) (.letBoxJ x e₁' e₂)

/-- Reflexive-transitive contextual reduction $\Gamma \vdash e \Longrightarrow^* e'$. -/
abbrev CtxRedStar {P : Type u} (Γ : CompCtx P) : Expr → Expr → Prop :=
  Relation.ReflTransGen (CtxRedStep Γ)

/-- Type-erasure of a contextual reduction step `CtxRedStep Γ e e'` to `RedStep e e'`. -/
theorem CtxRedStep.toRedStep {P : Type u} {Γ : CompCtx P} {e e' : Expr}
    (h : CtxRedStep Γ e e') : RedStep e e' := by
  induction h with
  | impC _ ht' => exact .impBeta _ _ _ ht'.isTerm_of_rel
  | apC e'' _ ih => exact .apCongr e'' ih
  | exiC _ _ hs => exact .exiBeta _ _ _ hs
  | letC x e _ ih => exact .letCongr x e ih
  | impCJ _ ht => exact .impBetaJ _ _ _ ht.isTerm_of_rel
  | apCJ e'' _ ih => exact .apCongrJ e'' ih
  | exiCJ _ _ hs => exact .exiBetaJ _ _ _ hs
  | letCJ x e₂ _ ih => exact .letCongrJ x e₂ ih

/-- Every expression admitting a `CtxRedStep` is neutral. -/
theorem CtxRedStep.isNeutral_left {P : Type u} {Γ : CompCtx P} {e e' : Expr}
    (h : CtxRedStep Γ e e') : e.IsNeutral :=
  h.toRedStep.isNeutral_left

/-- Canonical expressions are normal forms with respect to `CtxRedStep Γ`. -/
theorem Expr.IsCanonical.isNormalForm_ctxRedStep {P : Type u} (Γ : CompCtx P) {e : Expr}
    (h : e.IsCanonical) : Relation.IsNormalForm (CtxRedStep Γ) e := by
  rw [Relation.isNormalForm_iff]
  exact fun _ hr ↦ h.isNormalForm_redStep _ hr.toRedStep

/-- Contextual reduction `CtxRedStep Γ` is deterministic. -/
theorem CtxRedStep.deterministic {P : Type u} {Γ : CompCtx P} {e e₁ e₂ : Expr}
    (h₁ : CtxRedStep Γ e e₁) (h₂ : CtxRedStep Γ e e₂) : e₁ = e₂ :=
  h₁.toRedStep.deterministic h₂.toRedStep

/-- `CtxRedStep Γ` is locally confluent. -/
theorem isLocallyConfluent_ctxRedStep {P : Type u} (Γ : CompCtx P) :
    Relation.IsLocallyConfluent (CtxRedStep Γ) := by
  rw [Relation.isLocallyConfluent_iff]
  intro a b c hab hac
  exact hab.deterministic hac ▸ Relation.Joinable.refl (CtxRedStep Γ) b

/-- Multi-step contextual reduction erases to `Relation.ReflTransGen RedStep`. -/
theorem CtxRedStar.toRedStar {P : Type u} {Γ : CompCtx P} {e e' : Expr}
    (h : CtxRedStar Γ e e') : Relation.ReflTransGen RedStep e e' := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.toRedStep

/-- On well-typed expressions `HasType Γ e m φ`, any operational step `RedStep e e'` lifts to
`CtxRedStep Γ e e'`. -/
theorem HasType.ctxRedStep_of_redStep {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hr : RedStep e e') : CtxRedStep Γ e e' := by
  induction hr generalizing m φ with
  | impBeta x t t' _ =>
      have hrel : HasType Γ (.ap (.lam x t) t') .rel φ := by
        cases m with
        | rel => exact ht
        | irr =>
            cases ht with
            | just hrel => exact hrel
      cases hrel with
      | impElim hlam ht' =>
          cases hlam with
          | impIntro hbody => exact .impC hbody ht'
  | @apCongr e₁ _ e₂ _ ih =>
      have hrel : HasType Γ (.ap e₁ e₂) .rel φ := by
        cases m with
        | rel => exact ht
        | irr =>
            cases ht with
            | just hrel => exact hrel
      cases hrel with
      | impElim he₁ _ => exact .apC e₂ (ih he₁)
  | exiBeta x a b hs =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBox _ _ _ hrel.isTerm_of_rel).elim
      | exiElim hbox hb =>
          cases hbox with
          | exiIntro ha => exact .exiC hb ha hs
  | letCongr x b _ ih =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBox _ _ _ hrel.isTerm_of_rel).elim
      | exiElim ht₀ _ => exact .letC x b (ih ht₀)
  | impBetaJ x b t _ =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_apJ _ _ hrel.isTerm_of_rel).elim
      | impElimJ hlamJ ht₀ =>
          cases hlamJ with
          | just hrel => exact (Expr.not_isTerm_lamJ _ _ hrel.isTerm_of_rel).elim
          | impIntroJ hb => exact .impCJ hb ht₀
  | apCongrJ e₂ _ ih =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_apJ _ _ hrel.isTerm_of_rel).elim
      | impElimJ he₁ _ => exact .apCJ e₂ (ih he₁)
  | exiBetaJ x a b hs =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBoxJ _ _ _ hrel.isTerm_of_rel).elim
      | exiElimJ hboxJ hb =>
          cases hboxJ with
          | just hrel => exact (Expr.not_isTerm_boxJ _ hrel.isTerm_of_rel).elim
          | exiIntroJ ha => exact .exiCJ hb ha hs
  | letCongrJ x b _ ih =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBoxJ _ _ _ hrel.isTerm_of_rel).elim
      | exiElimJ he₁ _ => exact .letCJ x b (ih he₁)

/-- For any well-typed expression `HasType Γ e m φ`, contextual reduction `CtxRedStep Γ e e'`
coincides with operational reduction `RedStep e e'`. -/
theorem ctxRedStep_iff_redStep {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) : CtxRedStep Γ e e' ↔ RedStep e e' :=
  ⟨CtxRedStep.toRedStep, ht.ctxRedStep_of_redStep⟩

/-- Contextual local expansion judgment $\Gamma \vdash e \Longrightarrow_E e'$ for fresh bound
variable `x ∉ e.freeVars`. -/
inductive CtxExpandStep {P : Type u} (Γ : CompCtx P) : Expr → Expr → Prop
  /-- Proof-relevant implication $\eta$-expansion ($\to\mathrm{CE}$). -/
  | impCE {t : Expr} {φ ψ : PropForm P} (x : Nat) :
      HasType Γ t .rel (.imp φ ψ) → x ∉ t.freeVars →
      CtxExpandStep Γ t (.lam x (.ap t (.var x)))
  /-- Proof-relevant modality expansion ($\triangle\mathrm{CE}$). -/
  | exiCE {t : Expr} {φ : PropForm P} (x : Nat) :
      HasType Γ t .rel (.exi φ) → x ∉ t.freeVars →
      CtxExpandStep Γ t (.box (.letBox x t (.var x)))
  /-- Proof-irrelevant implication $\eta$-expansion ($\to\mathrm{CEj}$). -/
  | impCEJ {e : Expr} {φ ψ : PropForm P} (x : Nat) :
      HasType Γ e .irr (.imp φ ψ) → x ∉ e.freeVars →
      CtxExpandStep Γ e (.lamJ x (.apJ e (.var x)))
  /-- Proof-irrelevant modality expansion ($\triangle\mathrm{CEj}$). -/
  | exiCEJ {e : Expr} {φ : PropForm P} (x : Nat) :
      HasType Γ e .irr (.exi φ) → x ∉ e.freeVars →
      CtxExpandStep Γ e (.box (.letBoxJ x e (.var x)))

/-- Every contextual local expansion step preserves the typing judgment witnessing the expansion. -/
theorem CtxExpandStep.preserves_hasType {P : Type u} {Γ : CompCtx P} {e e' : Expr}
    (h : CtxExpandStep Γ e e') :
    ∃ (m : TypingMode) (φ : PropForm P), HasType Γ e m φ ∧ HasType Γ e' m φ := by
  cases h with
  | @impCE φ ψ x ht hx =>
      exact ⟨.rel, .imp φ ψ, ht,
        .impIntro (.impElim (ht.weaken_fresh hx) (.hyp (CompCtx.lookup_cons_self Γ x φ)))⟩
  | @exiCE φ x ht _ =>
      exact ⟨.rel, .exi φ, ht,
        .exiIntro (.exiElim ht (.just (.hyp (CompCtx.lookup_cons_self Γ x φ))))⟩
  | @impCEJ φ ψ x he hx =>
      exact ⟨.irr, .imp φ ψ, he,
        .impIntroJ (.impElimJ (he.weaken_fresh hx) (.hyp (CompCtx.lookup_cons_self Γ x φ)))⟩
  | @exiCEJ φ x he _ =>
      exact ⟨.irr, .exi φ, he,
        .just (.exiIntro (.exiElimJ he (.just (.hyp (CompCtx.lookup_cons_self Γ x φ)))))⟩

/-! ### Subject Reduction (Lemma 6) and Modal Reduction Counterexamples -/

/-- Operational single-step reduction preserves `HasType`. -/
theorem HasType.of_redStep {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hr : RedStep e e') : HasType Γ e' m φ := by
  induction hr generalizing m φ with
  | impBeta x t t' _ =>
      cases m with
      | rel =>
          cases ht with
          | impElim hlam ht' =>
              cases hlam with
              | impIntro hbody => exact comp_sub1_rel ht' hbody
      | irr =>
          cases ht with
          | just hrel =>
              cases hrel with
              | impElim hlam ht' =>
                  cases hlam with
                  | impIntro hbody => exact .just (comp_sub1_rel ht' hbody)
  | apCongr e₂ _ ih =>
      cases m with
      | rel =>
          cases ht with
          | impElim he₁ he₂ => exact .impElim (ih he₁) he₂
      | irr =>
          cases ht with
          | just hrel =>
              cases hrel with
              | impElim he₁ he₂ => exact .just (.impElim (ih he₁) he₂)
  | exiBeta x a b _ =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBox _ _ _ hrel.isTerm_of_rel).elim
      | exiElim hbox hb =>
          cases hbox with
          | exiIntro ha => exact comp_sub1 ha hb
  | letCongr x b _ ih =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBox _ _ _ hrel.isTerm_of_rel).elim
      | exiElim ht₀ hb => exact .exiElim (ih ht₀) hb
  | impBetaJ x b t _ =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_apJ _ _ hrel.isTerm_of_rel).elim
      | impElimJ hlamJ ht₀ =>
          cases hlamJ with
          | just hrel => exact (Expr.not_isTerm_lamJ _ _ hrel.isTerm_of_rel).elim
          | impIntroJ hb => exact comp_sub2 ht₀ hb
  | apCongrJ e₂ _ ih =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_apJ _ _ hrel.isTerm_of_rel).elim
      | impElimJ he₁ ht₂ => exact .impElimJ (ih he₁) ht₂
  | exiBetaJ x a b _ =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBoxJ _ _ _ hrel.isTerm_of_rel).elim
      | exiElimJ hboxJ hb =>
          cases hboxJ with
          | just hrel => exact (Expr.not_isTerm_boxJ _ hrel.isTerm_of_rel).elim
          | exiIntroJ ha => exact comp_sub1 ha hb
  | letCongrJ x b _ ih =>
      cases ht with
      | just hrel => exact (Expr.not_isTerm_letBoxJ _ _ _ hrel.isTerm_of_rel).elim
      | exiElimJ he₁ hb => exact .exiElimJ (ih he₁) hb

/-- **Subject reduction**: if $\Gamma \vdash e \star \varphi$ and $\Gamma \vdash e \Longrightarrow
e'$, then $\Gamma \vdash e' \star \varphi$. -/
theorem subject_reduction {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hr : CtxRedStep Γ e e') : HasType Γ e' m φ :=
  ht.of_redStep hr.toRedStep

/-- Multi-step subject reduction along `CtxRedStar Γ`. -/
theorem subject_reduction_star {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hr : CtxRedStar Γ e e') : HasType Γ e' m φ := by
  induction hr with
  | refl => exact ht
  | tail _ hstep ih => exact subject_reduction ih hstep

/-- On well-typed expressions, multi-step contextual reduction `CtxRedStar Γ` coincides with
`Relation.ReflTransGen RedStep`. -/
theorem ctxRedStar_iff_redStar {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) :
    CtxRedStar Γ e e' ↔ Relation.ReflTransGen RedStep e e' := by
  refine ⟨CtxRedStar.toRedStar, fun hr ↦ ?_⟩
  induction hr using Relation.ReflTransGen.head_induction_on generalizing m with
  | refl => exact .refl
  | head hstep _ ih => exact .head (ht.ctxRedStep_of_redStep hstep) (ih (ht.of_redStep hstep))

/-- On well-typed expressions, `Relation.IsNormalForm` for `CtxRedStep Γ` coincides with
`Relation.IsNormalForm` for `RedStep`. -/
theorem isNormalForm_ctxRedStep_iff_redStep {P : Type u} {Γ : CompCtx P} {e : Expr}
    {m : TypingMode} {φ : PropForm P} (ht : HasType Γ e m φ) :
    Relation.IsNormalForm (CtxRedStep Γ) e ↔ Relation.IsNormalForm RedStep e := by
  simp only [Relation.isNormalForm_iff, ctxRedStep_iff_redStep ht]

/-- Counterexample showing that unconstrained $\triangle\mathrm{C}$ evaluated via the verbatim
`Expr.paperHereditarySubst` breaks subject reduction on
`let ⟨2⟩ be ⟨⟨0⟩_j⟩ in ap(1, 2)`. -/
theorem raw_exiC_breaks_subject_reduction {P : Type u} (p q : P) :
    let Γ : CompCtx P := [(0, .atom p), (1, .imp (.exi (.atom p)) (.atom q))]
    let redex : Expr := .letBox 2 (.box (.boxJ (.var 0))) (.ap (.var 1) (.var 2))
    let reduct : Expr := (Expr.boxJ (.var 0)).paperHereditarySubst 2 (.ap (.var 1) (.var 2))
    HasType Γ redex .irr (.atom q) ∧ ¬ HasType Γ reduct .irr (.atom q) := by
  have hce := paperHereditarySubst_counterexample_boxJ p q
  exact ⟨.exiElim (.exiIntro hce.1) hce.2.1, hce.2.2⟩

/-- Counterexample showing why `Expr.IsSubstitutable` is required in $\triangle\mathrm{C}$ even
with type-preserving `Expr.hereditarySubst`: on the closed well-typed expression
`let ⟨1⟩ be ⟨λ_j 0. 0⟩ in 1`, `(λ_j 0. 0).hereditarySubst 1 1` equals the redex itself. -/
theorem unguarded_exiC_self_loop {P : Type u} (p : P) :
    let loopExpr : Expr := .letBox 1 (.box (.lamJ 0 (.var 0))) (.var 1)
    HasType ([] : CompCtx P) loopExpr .irr (.imp (.atom p) (.atom p)) ∧
      (Expr.lamJ 0 (.var 0)).hereditarySubst 1 (.var 1) = loopExpr := by
  dsimp only
  refine ⟨.exiElim (φ := .imp (.atom p) (.atom p))
    (.exiIntro (.impIntroJ (.just (.hyp (by simp))))) (.just (.hyp (by simp))), by simp⟩

end Papers.arxiv_2405_14481
