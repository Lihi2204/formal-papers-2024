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
public import Papers.arxiv_2405_14481.ParallelSubst

/-!
# Tait–Girard Reducibility and Strong Normalization

Formalization of strong normalization via Tait–Girard reducibility ($\in \mathbf{R}$) for the
computational calculus from Ivo Pezlar, *A logic of judgmental existence and its relation to proof
irrelevance* (`arXiv:2405.14481v1`), verified under standard Lean axioms.

We formalize accessibility-based strong normalization (`SN`), the type-indexed reducibility
predicate (`Red` and `InR`), forward and backward preservation along operational and typed
contextual reduction (Lemmas 9 and 10), reducibility of neutral normal forms and invariance under
$\alpha$-equivalence, existence of normal forms and closed proof-relevant canonical values
(Lemma 7), the fundamental lemma of reducibility (Lemma 8), strong normalization, global
termination, confluence, and the Church–Rosser property for `CtxRedStep` via Newman's Lemma
(Theorem 1), and explicit closed counterexamples documenting why reducibility at $\triangle \varphi$
and proof-irrelevant $\varphi \to \psi$ must include atomic strong normalization, proof-irrelevant
witnesses, and `apJ`.

## Main declarations

- `SN`, `Red`, `InR`: accessibility-based strong normalization and Tait–Girard reducibility
  ($\Gamma \vdash e \star \varphi \in \mathbf{R}$).
- `red_backward_preservation`, `inR_backward_preservation`, `inR_preservation`,
  `inR_preservation_star`: backward and forward preservation of reducibility under reduction
  (Lemmas 9 and 10).
- `existence_of_value`, `closed_rel_imp_canonical`, `closed_rel_exi_canonical`: termination of
  reducible expressions to well-typed normal forms and closed proof-relevant canonical forms
  (Lemma 7).
- `fundamental_lemma`, `fundamental_lemma_same_ctx`, `HasType.inR`: fundamental lemma of
  reducibility under parallel substitution (Lemma 8).
- `strong_normalization_acc`, `isTerminating_ctxRedStep`, `isConfluent_ctxRedStep`,
  `isChurchRosser_ctxRedStep`, `strong_normalization`, `strong_normalization_closed`: strong
  normalization, global termination/confluence/Church–Rosser via Newman's Lemma, and closed
  canonical normalization (Theorem 1).
- `paper_inR_exi_counterexample`, `paper_inR_imp_irr_counterexample`,
  `closed_irr_neutral_normalForm`: closed counterexamples documenting the prose `InR` clauses and
  neutral closed proof-irrelevant normal forms.
- `lemma9_fails_without_hasType_rel`, `lemma9_fails_without_hasType_irr`: counterexamples showing
  that Lemma 9 (`inR_backward_preservation`) requires the `HasType Γ e m φ` premise in both
  `.rel` and `.irr` typing modes.

## Source correspondence

- `main.tex`, Section 3.2.3 (lines 1223–1255): `SN`, `Red`, `InR`.
- `main.tex`, Section 3.2.3, Lemma 7 (lines 1257–1263):
  `existence_of_value`, `closed_rel_imp_canonical`, `closed_rel_exi_canonical`.
- `main.tex`, Section 3.2.3, Lemma 8 (lines 1265–1375):
  `fundamental_lemma`, `fundamental_lemma_same_ctx`, `HasType.inR`.
- `main.tex`, Section 3.2.3, Theorem 1 (lines 1377–1383):
  `strong_normalization_acc`, `isTerminating_ctxRedStep`, `isConfluent_ctxRedStep`,
  `isChurchRosser_ctxRedStep`, `strong_normalization`, `strong_normalization_closed`.
- `main.tex`, Section 3.2.3, Lemma 9 (lines 1385–1430):
  `red_backward_preservation`, `inR_backward_preservation`.
- `main.tex`, Section 3.2.3, Lemma 10 (lines 1432–1478):
  `inR_preservation`, `inR_preservation_star`.

## Formalization Notes

In `arXiv:2405.14481v1`, Section 3.2.3 (lines 1233–1252), the prose definition of
$\Gamma \vdash e \star \triangle \varphi \in \mathbf{R}$ requires $e \Longrightarrow \langle a
\rangle$ for a proof term $\Gamma \vdash a : \varphi \in \mathbf{R}$, and the definition of
$\Gamma \vdash e \star \varphi \to \psi \in \mathbf{R}$ requires $e \Longrightarrow \lambda x.\,
t$ for a proof term $t$ even when $\star = \mathord{\therefore}$, omitting the atomic base case.
As witnessed by `paper_inR_exi_counterexample` ($\cdot \vdash \langle \lambda_{\mathrm{j}} x.\,
\mathsf{let}\;\langle y \rangle\;\mathsf{be}\;x\;\mathsf{in}\;y \rangle : \triangle(\triangle p
\to p)$ where $\cdot \nvdash a : \triangle p \to p$ for every $a$) and
`paper_inR_imp_irr_counterexample` ($\cdot \vdash \lambda_{\mathrm{j}} x.\, x \therefore p \to
p$ which is normal and never reduces to $\lambda x.\, t$), the fundamental lemma requires `Red` to
include atomic strong normalization, allow reducible proof-irrelevant witnesses inside
$\langle e_0 \rangle$ and $\langle e_0 \rangle_{\mathrm{j}}$, and test implication reducibility
against both $\mathsf{ap}$ and $\mathsf{ap}_{\mathrm{j}}$. Moreover, as shown by
`closed_irr_neutral_normalForm`, closed proof-irrelevant expressions such as
$\mathsf{ap}_{\mathrm{j}}(\lambda 0.\, 0, \lambda 1.\, 1)$ can be neutral normal forms, so
reduction to canonical introduction values holds generally for closed proof-relevant terms
(`closed_rel_imp_canonical`, `closed_rel_exi_canonical`, `strong_normalization_closed`) while
arbitrary well-typed expressions normalize to typed normal forms (`existence_of_value`,
`strong_normalization`).

Additionally, Lemma 9 (`main.tex`, lines 1385–1387) states backward preservation
($\Gamma \vdash e' \star \varphi \in \mathbf{R}$ and $\Gamma \vdash e \Longrightarrow e'$ imply
$\Gamma \vdash e \star \varphi \in \mathbf{R}$) without an explicit well-typedness assumption on
$e$. Because $\Gamma \vdash e \Longrightarrow e'$ (`CtxRedStep`) carries neither a typing mode nor
a type and the congruence rule $\mathsf{apC}$ (`main.tex`, lines 998–1000) is untyped on the
function position, subject expansion fails in both modes:
- in `.rel` mode, `lemma9_fails_without_hasType_rel` reduces
  $\mathsf{ap}_{\mathrm{j}}(\lambda_{\mathrm{j}} 1.\, 0, 0) \Longrightarrow 0$ in
  $\Gamma = [(0, p)]$, where $0$ is reducible at mode `.rel` while the redex is not a proof term;
- in `.irr` mode, `lemma9_fails_without_hasType_irr` reduces
  $\mathsf{ap}(\mathsf{ap}_{\mathrm{j}}(\lambda_{\mathrm{j}} 1.\, 0, 2), 2) \Longrightarrow
  \mathsf{ap}(0, 2)$ in $\Gamma = [(0, p \to p), (2, p)]$, where $\mathsf{ap}(0, 2)$ is reducible
  at mode `.irr` while the redex places a non-term in the function position of `.ap`.
Hence `inR_backward_preservation` explicitly requires `(ht : HasType Γ e m φ)`.
-/

public section

namespace Papers.arxiv_2405_14481

universe u

/-! ### Strong Normalization Accessibility and Reduction Closure Helpers -/

/-- Strong normalization predicate `SN e`, defined as accessibility under converse single-step
operational reduction `RedStep`. -/
def SN (e : Expr) : Prop := Acc (fun e' e ↦ RedStep e e') e

/-- Definitional unfolding of `SN`. -/
theorem sn_def (e : Expr) : SN e = Acc (fun e' e ↦ RedStep e e') e := by rfl

namespace SN

/-- Single-step reduction preserves `SN`. -/
theorem step {e e' : Expr} (h : SN e) (hr : RedStep e e') : SN e' := h.inv hr

/-- Multi-step reduction preserves `SN`. -/
theorem stepStar {e e' : Expr} (h : SN e) (hr : Relation.ReflTransGen RedStep e e') : SN e' := by
  induction hr with
  | refl => exact h
  | tail _ hstep ih => exact ih.step hstep

/-- Every normal form with respect to `RedStep` is strongly normalizing. -/
theorem of_isNormalForm {e : Expr} (h : Relation.IsNormalForm RedStep e) : SN e :=
  Acc.intro e fun e' hr ↦ False.elim (h e' hr)

/-- Every canonical expression is strongly normalizing. -/
theorem of_isCanonical {e : Expr} (h : e.IsCanonical) : SN e :=
  of_isNormalForm h.isNormalForm_redStep

/-- Backward preservation of `SN` along a deterministic single `RedStep`. -/
theorem of_redStep {e e' : Expr} (hr : RedStep e e') (h : SN e') : SN e :=
  Acc.intro e fun _ hr' ↦ hr'.deterministic hr ▸ h

/-- Backward preservation of `SN` along multi-step `Relation.ReflTransGen RedStep`. -/
theorem of_redStar {e e' : Expr} (hr : Relation.ReflTransGen RedStep e e') (h : SN e') : SN e := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head hstep _ ih => exact of_redStep hstep ih

/-- `SN` is invariant under `Expr.AlphaEquiv`. -/
theorem alphaEquiv {e₁ e₂ : Expr} (hα : e₁.AlphaEquiv e₂) (h : SN e₁) : SN e₂ := by
  induction h generalizing e₂ with
  | intro x _ ih =>
      refine Acc.intro e₂ fun e₂' hr₂ ↦ ?_
      rcases hα.symm.redStep_bisim hr₂ with ⟨x', hr₁, hα'⟩
      exact ih x' hr₁ hα'.symm

/-- Every strongly normalizing expression reduces to a `RedStep`-normal form. -/
theorem exists_normalForm {e : Expr} (h : SN e) :
    ∃ v : Expr, Relation.ReflTransGen RedStep e v ∧ Relation.IsNormalForm RedStep v := by
  induction h with
  | intro x _ ih =>
      by_cases hred : ∃ y, RedStep x y
      · rcases hred with ⟨y, hxy⟩
        rcases ih y hxy with ⟨v, hstar, hnf⟩
        exact ⟨v, .head hxy hstar, hnf⟩
      · exact ⟨x, .refl, (Relation.isNormalForm_iff (r := RedStep)).mpr fun y hy ↦ hred ⟨y, hy⟩⟩

private theorem letBox_scrutinee {x : Nat} {t b : Expr} (h : SN (.letBox x t b)) : SN t := by
  generalize he : Expr.letBox x t b = e at h
  induction h generalizing t with
  | intro _ _ ih =>
      subst he
      exact Acc.intro t fun t' hrt ↦ ih _ (.letCongr x b hrt) rfl

private theorem letBoxJ_scrutinee {x : Nat} {e₁ b : Expr} (h : SN (.letBoxJ x e₁ b)) : SN e₁ := by
  generalize he : Expr.letBoxJ x e₁ b = e at h
  induction h generalizing e₁ with
  | intro _ _ ih =>
      subst he
      exact Acc.intro e₁ fun e₁' hre ↦ ih _ (.letCongrJ x b hre) rfl

end SN

private theorem sn_ind_plus {P : Expr → Prop}
    (ih_step : ∀ e, SN e → (∀ e', Relation.TransGen RedStep e e' → P e') → P e) :
    ∀ e, SN e → P e := by
  suffices H : ∀ e, SN e → P e ∧ ∀ e', Relation.TransGen RedStep e e' → P e' from
    fun e he ↦ (H e he).1
  intro e he
  induction he with
  | intro e he_acc ih =>
      have htrans : ∀ e', Relation.TransGen RedStep e e' → P e' := by
        intro e' hplus
        cases hplus using Relation.TransGen.head_induction_on with
        | single hstep => exact (ih e' hstep).1
        | head hstep htail => exact (ih _ hstep).2 e' htail
      exact ⟨ih_step e ⟨e, he_acc⟩ htrans, htrans⟩

private theorem transGen_of_reflTransGen_step {r : Expr → Expr → Prop} {a b c : Expr}
    (hab : Relation.ReflTransGen r a b) (hbc : r b c) : Relation.TransGen r a c := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact .single hbc
  | head h _ ih => exact .head h ih

private theorem redStar_letCongr {x : Nat} {t₁ t₂ : Expr} (b : Expr)
    (hr : Relation.ReflTransGen RedStep t₁ t₂) :
    Relation.ReflTransGen RedStep (.letBox x t₁ b) (.letBox x t₂ b) := by
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.letCongr x b hstep)

private theorem redStar_letCongrJ {x : Nat} {e₁ e₂ : Expr} (b : Expr)
    (hr : Relation.ReflTransGen RedStep e₁ e₂) :
    Relation.ReflTransGen RedStep (.letBoxJ x e₁ b) (.letBoxJ x e₂ b) := by
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.letCongrJ x b hstep)

private theorem hasType_of_redStar {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hr : Relation.ReflTransGen RedStep e e') :
    HasType Γ e' m φ := by
  induction hr with
  | refl => exact ht
  | tail _ hstep ih => exact ih.of_redStep hstep

private theorem isSubstitutable_of_redPlus {e e' : Expr}
    (hr : Relation.TransGen RedStep e e') (hs : e.IsSubstitutable) : e'.IsSubstitutable := by
  induction hr with
  | single hstep => exact hstep.preserves_isSubstitutable hs
  | tail _ hstep ih => exact hstep.preserves_isSubstitutable ih

private theorem HasType.toIrr {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) : HasType Γ e .irr φ := by
  cases m with
  | rel => exact .just ht
  | irr => exact ht

private theorem HasType.toRel {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hterm : e.IsTerm) : HasType Γ e .rel φ := by
  cases m with
  | rel => exact ht
  | irr => exact ht.rel_of_irr_isTerm hterm

/-! ### Tait–Girard Reducibility (`Red` and `InR`) -/

/-- Type-indexed Tait–Girard reducibility predicate `Red Γ m φ e`: well-typedness at `(Γ, m, φ)`,
strong normalization (`SN e`), functional behavior under `apJ` and `ap` (after reducing to a proof
term) for implications, and reducible modal witnesses for `.box`/`.boxJ` reducts. -/
def Red {P : Type u} (Γ : CompCtx P) (m : TypingMode) : PropForm P → Expr → Prop
  | .atom p, e => HasType Γ e m (.atom p) ∧ SN e
  | .imp φ₁ φ₂, e =>
      HasType Γ e m (.imp φ₁ φ₂) ∧ SN e ∧
        (∀ a, Red Γ .rel φ₁ a → Red Γ .irr φ₂ (.apJ e a)) ∧
        (∀ t, Relation.ReflTransGen RedStep e t → t.IsTerm →
          ∀ a, Red Γ .rel φ₁ a → Red Γ .rel φ₂ (.ap t a))
  | .exi φ, e =>
      HasType Γ e m (.exi φ) ∧ SN e ∧
        (∀ e₀, Relation.ReflTransGen RedStep e (.box e₀) → Red Γ .irr φ e₀) ∧
        (∀ e₀, Relation.ReflTransGen RedStep e (.boxJ e₀) → Red Γ .irr φ e₀)

/-- Characterization of `Red` at atomic propositions. -/
@[simp] theorem red_atom_iff {P : Type u} (Γ : CompCtx P) (m : TypingMode) (p : P) (e : Expr) :
    Red Γ m (.atom p) e ↔ HasType Γ e m (.atom p) ∧ SN e := by rfl

/-- Characterization of `Red` at implications. -/
@[simp] theorem red_imp_iff {P : Type u} (Γ : CompCtx P) (m : TypingMode) (φ₁ φ₂ : PropForm P)
    (e : Expr) :
    Red Γ m (.imp φ₁ φ₂) e ↔
      HasType Γ e m (.imp φ₁ φ₂) ∧ SN e ∧
        (∀ a, Red Γ .rel φ₁ a → Red Γ .irr φ₂ (.apJ e a)) ∧
        (∀ t, Relation.ReflTransGen RedStep e t → t.IsTerm →
          ∀ a, Red Γ .rel φ₁ a → Red Γ .rel φ₂ (.ap t a)) := by rfl

/-- Characterization of `Red` at existence modalities. -/
@[simp] theorem red_exi_iff {P : Type u} (Γ : CompCtx P) (m : TypingMode) (φ : PropForm P)
    (e : Expr) :
    Red Γ m (.exi φ) e ↔
      HasType Γ e m (.exi φ) ∧ SN e ∧
        (∀ e₀, Relation.ReflTransGen RedStep e (.box e₀) → Red Γ .irr φ e₀) ∧
        (∀ e₀, Relation.ReflTransGen RedStep e (.boxJ e₀) → Red Γ .irr φ e₀) := by rfl

/-- Judgmental reducibility $\Gamma \vdash e \star \varphi \in \mathbf{R}$. -/
def InR {P : Type u} (Γ : CompCtx P) (e : Expr) (m : TypingMode) (φ : PropForm P) : Prop :=
  Red Γ m φ e

/-- Definitional unfolding of `InR`. -/
theorem inR_def {P : Type u} (Γ : CompCtx P) (e : Expr) (m : TypingMode) (φ : PropForm P) :
    InR Γ e m φ = Red Γ m φ e := by rfl

/-- Equivalence characterization of `InR`. -/
@[simp] theorem inR_iff {P : Type u} (Γ : CompCtx P) (e : Expr) (m : TypingMode)
    (φ : PropForm P) : InR Γ e m φ ↔ Red Γ m φ e := by rfl

namespace Red

/-- Every reducible expression is well-typed. -/
theorem hasType {P : Type u} {Γ : CompCtx P} {m : TypingMode} {φ : PropForm P} {e : Expr}
    (h : Red Γ m φ e) : HasType Γ e m φ := by
  cases φ with
  | atom _ => exact h.1
  | imp _ _ => exact h.1
  | exi _ => exact h.1

/-- Every reducible expression is strongly normalizing. -/
theorem sn {P : Type u} {Γ : CompCtx P} {m : TypingMode} {φ : PropForm P} {e : Expr}
    (h : Red Γ m φ e) : SN e := by
  cases φ with
  | atom _ => exact h.2
  | imp _ _ => exact h.2.1
  | exi _ => exact h.2.1

/-- Lifting proof-relevant reducibility `Red Γ .rel φ e` to proof-irrelevant reducibility
`Red Γ .irr φ e`. -/
theorem irr_of_rel {P : Type u} {Γ : CompCtx P} {φ : PropForm P} {e : Expr}
    (h : Red Γ .rel φ e) : Red Γ .irr φ e := by
  cases φ with
  | atom _ => exact ⟨.just h.1, h.2⟩
  | imp _ _ => exact ⟨.just h.1, h.2⟩
  | exi _ => exact ⟨.just h.1, h.2⟩

/-- Strengthening proof-irrelevant reducibility `Red Γ .irr φ e` on a proof term `e.IsTerm` to
`Red Γ .rel φ e`. -/
theorem rel_of_irr_isTerm {P : Type u} {Γ : CompCtx P} {φ : PropForm P} {e : Expr}
    (h : Red Γ .irr φ e) (hterm : e.IsTerm) : Red Γ .rel φ e := by
  cases φ with
  | atom _ => exact ⟨h.1.rel_of_irr_isTerm hterm, h.2⟩
  | imp _ _ => exact ⟨h.1.rel_of_irr_isTerm hterm, h.2⟩
  | exi _ => exact ⟨h.1.rel_of_irr_isTerm hterm, h.2⟩

end Red

/-! ### Preservation, Backward Preservation, $\alpha$-Invariance, and Neutral Normal Forms -/

/-- Forward preservation along `RedStep`: if `Red Γ m φ e` and `RedStep e e'`, then
`Red Γ m φ e'`. -/
theorem red_preservation_redStep {P : Type u} {Γ : CompCtx P} {m : TypingMode} {φ : PropForm P}
    {e e' : Expr} (h : Red Γ m φ e) (hr : RedStep e e') : Red Γ m φ e' := by
  induction φ generalizing m e e' with
  | atom _ => exact ⟨h.hasType.of_redStep hr, h.sn.step hr⟩
  | imp _ _ _ ih₂ =>
      refine ⟨h.1.of_redStep hr, h.2.1.step hr, ?_, ?_⟩
      · intro a ha
        exact ih₂ (h.2.2.1 a ha) (.apCongrJ a hr)
      · intro t hstar ht a ha
        exact h.2.2.2 t (.head hr hstar) ht a ha
  | exi _ _ =>
      refine ⟨h.1.of_redStep hr, h.2.1.step hr, ?_, ?_⟩
      · intro e₀ hstar
        exact h.2.2.1 e₀ (.head hr hstar)
      · intro e₀ hstar
        exact h.2.2.2 e₀ (.head hr hstar)

private theorem red_preservation_transGen {P : Type u} {Γ : CompCtx P} {m : TypingMode}
    {φ : PropForm P} {e e' : Expr} (h : Red Γ m φ e) (hr : Relation.TransGen RedStep e e') :
    Red Γ m φ e' := by
  induction hr with
  | single hstep => exact red_preservation_redStep h hstep
  | tail _ hstep ih => exact red_preservation_redStep ih hstep

/-- **Preservation (Lemma 10)**: if $\Gamma \vdash e \star \varphi \in \mathbf{R}$ and
$\Gamma \vdash e \Longrightarrow e'$, then $\Gamma \vdash e' \star \varphi \in \mathbf{R}$. -/
theorem inR_preservation {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (h : InR Γ e m φ) (hr : CtxRedStep Γ e e') : InR Γ e' m φ :=
  red_preservation_redStep h hr.toRedStep

/-- Multi-step preservation of `InR` along `CtxRedStar Γ`. -/
theorem inR_preservation_star {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (h : InR Γ e m φ) (hr : CtxRedStar Γ e e') : InR Γ e' m φ := by
  induction hr with
  | refl => exact h
  | tail _ hstep ih => exact inR_preservation ih hstep

/-- Backward preservation along `RedStep`: if `HasType Γ e m φ`, `RedStep e e'`, and
`Red Γ m φ e'`, then `Red Γ m φ e`. -/
theorem red_backward_preservation {P : Type u} {Γ : CompCtx P} {m : TypingMode}
    {φ : PropForm P} {e e' : Expr} (ht : HasType Γ e m φ) (hr : RedStep e e')
    (hred : Red Γ m φ e') : Red Γ m φ e := by
  induction φ generalizing m e e' with
  | atom _ => exact ⟨ht, hred.sn.of_redStep hr⟩
  | imp φ₁ φ₂ _ ih₂ =>
      refine ⟨ht, hred.sn.of_redStep hr, ?_, ?_⟩
      · intro a ha
        exact ih₂ (.impElimJ ht.toIrr ha.hasType) (.apCongrJ a hr) (hred.2.2.1 a ha)
      · intro t hstar hterm a ha
        rcases hstar.cases_head with rfl | ⟨d, hd, hdt⟩
        · exact ih₂ (.impElim (ht.toRel hterm) ha.hasType) (.apCongr a hr)
            (hred.2.2.2 e' .refl (hr.preserves_isTerm hterm) a ha)
        · cases hd.deterministic hr
          exact hred.2.2.2 t hdt hterm a ha
  | exi φ₀ _ =>
      refine ⟨ht, hred.sn.of_redStep hr, ?_, ?_⟩
      · intro e₀ hstar
        rcases hstar.cases_head with heq | ⟨d, hd, hdt⟩
        · rw [heq] at hr
          exact (Expr.not_isNeutral_box e₀ hr.isNeutral_left).elim
        · cases hd.deterministic hr
          exact hred.2.2.1 e₀ hdt
      · intro e₀ hstar
        rcases hstar.cases_head with heq | ⟨d, hd, hdt⟩
        · rw [heq] at hr
          exact (Expr.not_isNeutral_boxJ e₀ hr.isNeutral_left).elim
        · cases hd.deterministic hr
          exact hred.2.2.2 e₀ hdt

private theorem red_backward_preservation_star {P : Type u} {Γ : CompCtx P} {m : TypingMode}
    {φ : PropForm P} {e e' : Expr} (ht : HasType Γ e m φ)
    (hr : Relation.ReflTransGen RedStep e e') (hred : Red Γ m φ e') : Red Γ m φ e := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact hred
  | head hstep _ ih => exact red_backward_preservation ht hstep (ih (ht.of_redStep hstep))

/-- **Backward preservation (Lemma 9)**: if $\Gamma \vdash e \star \varphi$,
$\Gamma \vdash e' \star \varphi \in \mathbf{R}$, and $\Gamma \vdash e \Longrightarrow e'$,
then $\Gamma \vdash e \star \varphi \in \mathbf{R}$. -/
theorem inR_backward_preservation {P : Type u} {Γ : CompCtx P} {e e' : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) (hred : InR Γ e' m φ) (hr : CtxRedStep Γ e e') :
    InR Γ e m φ :=
  red_backward_preservation ht hr.toRedStep hred

private theorem red_alphaEquiv {P : Type u} {Γ : CompCtx P} {m : TypingMode} {φ : PropForm P}
    {e₁ e₂ : Expr} (hα : e₁.AlphaEquiv e₂) (ht₂ : HasType Γ e₂ m φ) (hred : Red Γ m φ e₁) :
    Red Γ m φ e₂ := by
  induction φ generalizing m e₁ e₂ with
  | atom _ => exact ⟨ht₂, hred.sn.alphaEquiv hα⟩
  | imp φ₁ φ₂ _ ih₂ =>
      refine ⟨ht₂, hred.sn.alphaEquiv hα, ?_, ?_⟩
      · intro a ha
        exact ih₂ (hα.apJ (.refl a)) (.impElimJ ht₂.toIrr ha.hasType) (hred.2.2.1 a ha)
      · intro t₂ ht₂star ht₂term a ha
        rcases hα.symm.redStar_bisim ht₂star with ⟨t₁, ht₁star, htα⟩
        have ht₁term : t₁.IsTerm := (htα.isTerm_iff).mp ht₂term
        have ht₂' := (hasType_of_redStar ht₂ ht₂star).toRel ht₂term
        exact ih₂ (htα.symm.ap (.refl a)) (.impElim ht₂' ha.hasType)
          (hred.2.2.2 t₁ ht₁star ht₁term a ha)
  | exi φ₀ ih₀ =>
      refine ⟨ht₂, hred.sn.alphaEquiv hα, ?_, ?_⟩
      · intro e₀ hstar
        rcases hα.symm.redStar_bisim hstar with ⟨d₁, hd₁star, hbox⟩
        rcases Expr.AlphaEquiv.toLN_eq_box_iff.mp hbox.symm with ⟨d₀, rfl, hd₀⟩
        have ht_box := hasType_of_redStar ht₂ hstar
        have ht_e₀ : HasType Γ e₀ .irr φ₀ := by
          cases ht_box with
          | just hrel =>
              cases hrel with
              | exiIntro he₀ => exact he₀
          | exiIntro he₀ => exact he₀
        exact ih₀ hd₀ ht_e₀ (hred.2.2.1 d₀ hd₁star)
      · intro e₀ hstar
        rcases hα.symm.redStar_bisim hstar with ⟨d₁, hd₁star, hboxJ⟩
        rcases Expr.AlphaEquiv.toLN_eq_boxJ_iff.mp hboxJ.symm with ⟨d₀, rfl, hd₀⟩
        have ht_box := hasType_of_redStar ht₂ hstar
        have ht_e₀ : HasType Γ e₀ .irr φ₀ := by
          cases ht_box with
          | just hrel => exact (Expr.not_isTerm_boxJ _ hrel.isTerm_of_rel).elim
          | exiIntroJ he₀ => exact he₀
        exact ih₀ hd₀ ht_e₀ (hred.2.2.2 d₀ hd₁star)

private theorem neutral_normal_inR {P : Type u} {Γ : CompCtx P} {m : TypingMode}
    {φ : PropForm P} {e : Expr} (ht : HasType Γ e m φ) (hn : e.IsNeutral)
    (hnf : Relation.IsNormalForm RedStep e) : Red Γ m φ e := by
  induction φ generalizing m e with
  | atom _ => exact ⟨ht, SN.of_isNormalForm hnf⟩
  | imp φ₁ φ₂ _ ih₂ =>
      refine ⟨ht, SN.of_isNormalForm hnf, ?_, ?_⟩
      · intro a ha
        refine ih₂ (.impElimJ ht.toIrr ha.hasType) (by simp) fun d hr ↦ ?_
        cases hr with
        | impBetaJ => exact Expr.not_isNeutral_lamJ _ _ hn
        | apCongrJ _ hr' => exact hnf _ hr'
      · intro t hstar hterm a ha
        obtain rfl : e = t := Relation.eq_of_isNormalForm_of_reflTransGen hnf hstar
        refine ih₂ (.impElim (ht.toRel hterm) ha.hasType) (by simp) fun d hr ↦ ?_
        cases hr with
        | impBeta => exact Expr.not_isNeutral_lam _ _ hn
        | apCongr _ hr' => exact hnf _ hr'
  | exi _ _ =>
      refine ⟨ht, SN.of_isNormalForm hnf, ?_, ?_⟩
      · intro e₀ hstar
        have heq := Relation.eq_of_isNormalForm_of_reflTransGen hnf hstar
        exact (Expr.not_isNeutral_box e₀ (heq ▸ hn)).elim
      · intro e₀ hstar
        have heq := Relation.eq_of_isNormalForm_of_reflTransGen hnf hstar
        exact (Expr.not_isNeutral_boxJ e₀ (heq ▸ hn)).elim

/-! ### Fundamental Lemma of Reducibility (Lemma 8) -/

private theorem hereditarySubst_inR {P : Type u} {Δ : CompCtx P} {z : Nat} {body' : Expr}
    {φ₁ γ : PropForm P} (hbody' : HasType ((z, φ₁) :: Δ) body' .irr γ)
    (hsub_rel : ∀ a, Red Δ .rel φ₁ a → Red Δ .irr γ (body'.subst a z))
    {d : Expr} (hd : Red Δ .irr φ₁ d) (hsd : d.IsSubstitutable) :
    Red Δ .irr γ (d.hereditarySubst z body') := by
  refine sn_ind_plus (P := fun d ↦ Red Δ .irr φ₁ d → d.IsSubstitutable →
    Red Δ .irr γ (d.hereditarySubst z body')) ?_ d hd.sn hd hsd
  intro c hsn_c ih hc hsc
  by_cases hterm : c.IsTerm
  · rw [Expr.hereditarySubst_of_isTerm hterm]
    exact hsub_rel c (hc.rel_of_irr_isTerm hterm)
  · cases c with
    | var _ | box _ => simp at hterm
    | lam _ _ | ap _ _ => exact (hterm (by simpa using hsc)).elim
    | lamJ _ _ | apJ _ _ => simp at hsc
    | boxJ e₀ =>
        rw [Expr.hereditarySubst_boxJ]
        have htc := hc.hasType
        cases htc with
        | just hrel => exact (Expr.not_isTerm_boxJ _ hrel.isTerm_of_rel).elim
        | @exiIntroJ _ _ ψ he₀ =>
            have hbox : Red Δ .rel (.exi ψ) (.box e₀) := by
              refine ⟨.exiIntro he₀, SN.of_isCanonical (Expr.isCanonical_box e₀), ?_, ?_⟩
              · intro d₀ hstar
                have heq := Relation.eq_of_isNormalForm_of_reflTransGen
                  (Expr.isCanonical_box e₀).isNormalForm_redStep hstar
                cases heq
                exact hc.2.2.2 e₀ .refl
              · intro d₀ hstar
                have heq := Relation.eq_of_isNormalForm_of_reflTransGen
                  (Expr.isCanonical_box e₀).isNormalForm_redStep hstar
                cases heq
            exact hsub_rel (.box e₀) hbox
    | letBox u s d₀ =>
        have hsd₀ : d₀.IsSubstitutable := by simpa using hsc
        have ht_res : HasType Δ ((Expr.letBox u s d₀).hereditarySubst z body') .irr γ :=
          comp_sub1 hc.hasType hbody'
        rw [Expr.hereditarySubst_letBox_eq] at ht_res ⊢
        obtain ⟨u', d₀', hEq, hsd₀', hu'b, hcl⟩ :
            ∃ (u' : Nat) (d₀' : Expr),
              (if u ≠ z ∧ u ∉ body'.freeVars then Expr.letBox u s (d₀.hereditarySubst z body')
               else let w := max d₀.maxVar (max body'.maxVar z) + 1
                 Expr.letBox w s ((d₀.renameVar u w).hereditarySubst z body')) =
                Expr.letBox u' s (d₀'.hereditarySubst z body') ∧
              d₀'.IsSubstitutable ∧ u' ∉ body'.freeVars ∧
              d₀'.toLN.closeFVar 0 u' = d₀.toLN.closeFVar 0 u := by
          split_ifs with hcond
          · exact ⟨u, d₀, rfl, hsd₀, hcond.2, rfl⟩
          · let w := max d₀.maxVar (max body'.maxVar z) + 1
            refine ⟨w, d₀.renameVar u w, rfl, (Expr.isSubstitutable_renameVar u w d₀).mpr hsd₀,
              Expr.not_mem_freeVars_of_maxVar_lt (by omega), ?_⟩
            have hrb : d₀.maxVar < w := by omega
            rw [Expr.toLN_renameVar hrb]
            exact LNExpr.closeFVar_substFVar_self
              (mt Expr.mem_fvars_toLN.mp (Expr.not_mem_freeVars_of_maxVar_lt hrb)) 0
        rw [hEq] at ht_res ⊢
        rcases hsn_c.letBox_scrutinee.exists_normalForm with ⟨v, hsv, hnf_v⟩
        have hstar_let := redStar_letCongr (x := u') (d₀'.hereditarySubst z body') hsv
        have ht_v := hasType_of_redStar ht_res hstar_let
        refine red_backward_preservation_star ht_res hstar_let ?_
        by_cases hredex : ∃ d₁, v = .box d₁ ∧ d₁.IsSubstitutable
        · rcases hredex with ⟨d₁, rfl, hsd₁⟩
          have hplus : Relation.TransGen RedStep (.letBox u s d₀) (d₁.hereditarySubst u d₀) :=
            transGen_of_reflTransGen_step (redStar_letCongr (x := u) d₀ hsv)
              (.exiBeta u d₁ d₀ hsd₁)
          have hd' := red_preservation_transGen hc hplus
          have hsd' := isSubstitutable_of_redPlus hplus hsc
          have hred_d' := ih _ hplus hd' hsd'
          have hstep : RedStep (.letBox u' (.box d₁) (d₀'.hereditarySubst z body'))
              (d₁.hereditarySubst u' (d₀'.hereditarySubst z body')) := .exiBeta u' d₁ _ hsd₁
          have ht_rhs := ht_v.of_redStep hstep
          have hα₁ : (d₁.hereditarySubst u d₀).AlphaEquiv (d₁.hereditarySubst u' d₀') :=
            Expr.alphaEquiv_iff.mpr (Expr.toLN_hereditarySubst_congr hsd₁ rfl hcl.symm)
          have hα₂ : ((d₁.hereditarySubst u d₀).hereditarySubst z body').AlphaEquiv
              ((d₁.hereditarySubst u' d₀').hereditarySubst z body') :=
            Expr.AlphaEquiv.hereditarySubst (hsd₁.hereditarySubst hsd₀ _) hα₁ (.refl body')
          have hα₃ : ((d₁.hereditarySubst u' d₀').hereditarySubst z body').AlphaEquiv
              (d₁.hereditarySubst u' (d₀'.hereditarySubst z body')) :=
            Expr.alphaEquiv_hereditarySubst_assoc hsd₁ hsd₀' hu'b
          exact red_backward_preservation ht_v hstep
            (red_alphaEquiv (hα₂.trans hα₃) ht_rhs hred_d')
        · refine neutral_normal_inR ht_v (by simp) fun e'' hr ↦ ?_
          cases hr with
          | exiBeta _ d₁ _ hsd₁ => exact hredex ⟨d₁, rfl, hsd₁⟩
          | letCongr _ _ hrv => exact hnf_v _ hrv
    | letBoxJ u s d₀ =>
        have hsd₀ : d₀.IsSubstitutable := by simpa using hsc
        have ht_res : HasType Δ ((Expr.letBoxJ u s d₀).hereditarySubst z body') .irr γ :=
          comp_sub1 hc.hasType hbody'
        rw [Expr.hereditarySubst_letBoxJ_eq] at ht_res ⊢
        obtain ⟨u', d₀', hEq, hsd₀', hu'b, hcl⟩ :
            ∃ (u' : Nat) (d₀' : Expr),
              (if u ≠ z ∧ u ∉ body'.freeVars then Expr.letBoxJ u s (d₀.hereditarySubst z body')
               else let w := max d₀.maxVar (max body'.maxVar z) + 1
                 Expr.letBoxJ w s ((d₀.renameVar u w).hereditarySubst z body')) =
                Expr.letBoxJ u' s (d₀'.hereditarySubst z body') ∧
              d₀'.IsSubstitutable ∧ u' ∉ body'.freeVars ∧
              d₀'.toLN.closeFVar 0 u' = d₀.toLN.closeFVar 0 u := by
          split_ifs with hcond
          · exact ⟨u, d₀, rfl, hsd₀, hcond.2, rfl⟩
          · let w := max d₀.maxVar (max body'.maxVar z) + 1
            refine ⟨w, d₀.renameVar u w, rfl, (Expr.isSubstitutable_renameVar u w d₀).mpr hsd₀,
              Expr.not_mem_freeVars_of_maxVar_lt (by omega), ?_⟩
            have hrb : d₀.maxVar < w := by omega
            rw [Expr.toLN_renameVar hrb]
            exact LNExpr.closeFVar_substFVar_self
              (mt Expr.mem_fvars_toLN.mp (Expr.not_mem_freeVars_of_maxVar_lt hrb)) 0
        rw [hEq] at ht_res ⊢
        rcases hsn_c.letBoxJ_scrutinee.exists_normalForm with ⟨v, hsv, hnf_v⟩
        have hstar_let := redStar_letCongrJ (x := u') (d₀'.hereditarySubst z body') hsv
        have ht_v := hasType_of_redStar ht_res hstar_let
        refine red_backward_preservation_star ht_res hstar_let ?_
        by_cases hredex : ∃ d₁, v = .boxJ d₁ ∧ d₁.IsSubstitutable
        · rcases hredex with ⟨d₁, rfl, hsd₁⟩
          have hplus : Relation.TransGen RedStep (.letBoxJ u s d₀) (d₁.hereditarySubst u d₀) :=
            transGen_of_reflTransGen_step (redStar_letCongrJ (x := u) d₀ hsv)
              (.exiBetaJ u d₁ d₀ hsd₁)
          have hd' := red_preservation_transGen hc hplus
          have hsd' := isSubstitutable_of_redPlus hplus hsc
          have hred_d' := ih _ hplus hd' hsd'
          have hstep : RedStep (.letBoxJ u' (.boxJ d₁) (d₀'.hereditarySubst z body'))
              (d₁.hereditarySubst u' (d₀'.hereditarySubst z body')) := .exiBetaJ u' d₁ _ hsd₁
          have ht_rhs := ht_v.of_redStep hstep
          have hα₁ : (d₁.hereditarySubst u d₀).AlphaEquiv (d₁.hereditarySubst u' d₀') :=
            Expr.alphaEquiv_iff.mpr (Expr.toLN_hereditarySubst_congr hsd₁ rfl hcl.symm)
          have hα₂ : ((d₁.hereditarySubst u d₀).hereditarySubst z body').AlphaEquiv
              ((d₁.hereditarySubst u' d₀').hereditarySubst z body') :=
            Expr.AlphaEquiv.hereditarySubst (hsd₁.hereditarySubst hsd₀ _) hα₁ (.refl body')
          have hα₃ : ((d₁.hereditarySubst u' d₀').hereditarySubst z body').AlphaEquiv
              (d₁.hereditarySubst u' (d₀'.hereditarySubst z body')) :=
            Expr.alphaEquiv_hereditarySubst_assoc hsd₁ hsd₀' hu'b
          exact red_backward_preservation ht_v hstep
            (red_alphaEquiv (hα₂.trans hα₃) ht_rhs hred_d')
        · refine neutral_normal_inR ht_v (by simp) fun e'' hr ↦ ?_
          cases hr with
          | exiBetaJ _ d₁ _ hsd₁ => exact hredex ⟨d₁, rfl, hsd₁⟩
          | letCongrJ _ _ hrv => exact hnf_v _ hrv

private theorem psubst_extend_rel {P : Type u} {Γ Δ : CompCtx P} {x y : Nat} {φ ψ : PropForm P}
    {σ : Nat → Expr} {a : Expr}
    (hσ : ∀ w ψ₀, CompCtx.lookup Γ w = some ψ₀ → Red Δ .rel ψ₀ (σ w))
    (ha : Red Δ .rel φ a) (hl : CompCtx.lookup ((y, φ) :: Γ) x = some ψ) :
    Red Δ .rel ψ (if x = y then a else σ x) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [CompCtx.lookup_cons_self, Option.some.injEq] at hl
    subst hl; simpa using ha
  · simp only [CompCtx.lookup_cons_ne _ _ hxy] at hl
    simpa [hxy] using hσ x ψ hl

/-- **Fundamental lemma of reducibility (Lemma 8)**: if $\Gamma \vdash e \star \varphi$ and
$\sigma$ maps every assumption $x : \gamma$ in $\Gamma$ to a proof-relevant reducible term
$\Delta \vdash \sigma(x) : \gamma \in \mathbf{R}$, then
$\Delta \vdash e[\sigma] \star \varphi \in \mathbf{R}$. -/
theorem fundamental_lemma {P : Type u} {Γ Δ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} {σ : Nat → Expr} (ht : HasType Γ e m φ)
    (hσ : ∀ x γ, CompCtx.lookup Γ x = some γ → InR Δ (σ x) .rel γ) :
    InR Δ (e.psubst (CompCtx.domVars Γ) σ) m φ := by
  have hσ_aux : ∀ {Γ Δ : CompCtx P} {e : Expr} {m : TypingMode} {φ : PropForm P}
      {σ : Nat → Expr}, HasType Γ e m φ →
      (∀ x γ, CompCtx.lookup Γ x = some γ → Red Δ .rel γ (σ x)) →
      Red Δ m φ (e.psubst (CompCtx.domVars Γ) σ) := by
    intro Γ Δ e m φ σ ht' hσ'
    have hσt : ∀ {Γ' Δ' : CompCtx P} {σ' : Nat → Expr},
        (∀ x γ, CompCtx.lookup Γ' x = some γ → Red Δ' .rel γ (σ' x)) →
        ∀ x γ, CompCtx.lookup Γ' x = some γ → HasType Δ' (σ' x) .rel γ :=
      fun hs x γ hl ↦ (hs x γ hl).hasType
    induction ht' generalizing Δ σ with
    | @hyp Γ x φ hl =>
        rw [Expr.psubst_var]
        simp only [CompCtx.mem_domVars_of_lookup hl, ↓reduceIte]
        exact hσ' x φ hl
    | just _ ih => exact (ih hσ').irr_of_rel
    | @impIntro Γ y body φ₁ φ₂ hbody ih =>
        obtain ⟨z, body', heq_lam⟩ :
            ∃ z body', (Expr.lam y body).psubst (CompCtx.domVars Γ) σ = .lam z body' := by
          rw [Expr.psubst_lam_eq]; dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩
        rw [heq_lam]
        have hlam_t : HasType Δ (.lam z body') .rel (.imp φ₁ φ₂) :=
          heq_lam ▸ (HasType.impIntro hbody).psubst (hσt hσ')
        refine ⟨hlam_t, SN.of_isCanonical (Expr.isCanonical_lam z body'), ?_, ?_⟩
        · intro a ha
          refine neutral_normal_inR (.impElimJ (.just hlam_t) ha.hasType) (by simp) fun d hr ↦ ?_
          cases hr with
          | apCongrJ _ hr' => exact (Expr.not_isNeutral_lam _ _ hr'.isNeutral_left).elim
        · intro t hstar _ a ha
          obtain rfl : Expr.lam z body' = t := Relation.eq_of_isNormalForm_of_reflTransGen
            (Expr.isCanonical_lam z body').isNormalForm_redStep hstar
          have hstep : RedStep (.ap (.lam z body') a) (body'.subst a z) :=
            .impBeta z body' a ha.hasType.isTerm_of_rel
          have hbody' := HasType.psubst_lam_body hbody (hσt hσ') heq_lam
          have ht_sub := comp_sub1_rel ha.hasType hbody'
          have ih_body := ih (fun _ _ hl ↦ psubst_extend_rel hσ' ha hl)
          rw [CompCtx.domVars_cons] at ih_body
          have hα := (Expr.psubst_lam_subst_alphaEquiv heq_lam a).symm
          exact red_backward_preservation (.impElim hlam_t ha.hasType) hstep
            (red_alphaEquiv hα ht_sub ih_body)
    | impElim _ _ ih₁ ih₂ =>
        rw [Expr.psubst_ap]
        have h₁ := ih₁ hσ'
        have h₂ := ih₂ hσ'
        exact h₁.2.2.2 _ .refl h₁.hasType.isTerm_of_rel _ h₂
    | exiIntro _ ih =>
        rw [Expr.psubst_box]
        have h₀ := ih hσ'
        refine ⟨.exiIntro h₀.hasType, SN.of_isCanonical (Expr.isCanonical_box _), ?_, ?_⟩
        · intro d hstar
          have heq := Relation.eq_of_isNormalForm_of_reflTransGen
            (Expr.isCanonical_box _).isNormalForm_redStep hstar
          cases heq; exact h₀
        · intro d hstar
          have heq := Relation.eq_of_isNormalForm_of_reflTransGen
            (Expr.isCanonical_box _).isNormalForm_redStep hstar
          cases heq
    | @exiElim Γ y t body φ₁ γ ht₀ hbody iht ihb =>
        obtain ⟨z, t', body', heq_let, rfl⟩ :
            ∃ z t' body',
              (Expr.letBox y t body).psubst (CompCtx.domVars Γ) σ = .letBox z t' body' ∧
              t' = t.psubst (CompCtx.domVars Γ) σ := by
          rw [Expr.psubst_letBox_eq]; dsimp only; split_ifs <;> exact ⟨_, _, _, rfl, rfl⟩
        rw [heq_let]
        have hred_t := iht hσ'
        have hbody' := HasType.psubst_letBox_body hbody (hσt hσ') heq_let
        have hsub_rel : ∀ a, Red Δ .rel φ₁ a → Red Δ .irr γ (body'.subst a z) := by
          intro a ha
          have ht_sub := comp_sub2 ha.hasType hbody'
          have ih_body := ihb (fun _ _ hl ↦ psubst_extend_rel hσ' ha hl)
          rw [CompCtx.domVars_cons] at ih_body
          exact red_alphaEquiv (Expr.psubst_letBox_subst_alphaEquiv heq_let a).symm ht_sub ih_body
        have hlet_t : HasType Δ (.letBox z (t.psubst (CompCtx.domVars Γ) σ) body') .irr γ :=
          heq_let ▸ (HasType.exiElim ht₀ hbody).psubst (hσt hσ')
        rcases hred_t.sn.exists_normalForm with ⟨v, hsv, hnf_v⟩
        have hstar_let := redStar_letCongr (x := z) body' hsv
        have ht_v := hasType_of_redStar hlet_t hstar_let
        refine red_backward_preservation_star hlet_t hstar_let ?_
        by_cases hredex : ∃ d, v = .box d ∧ d.IsSubstitutable
        · rcases hredex with ⟨d, rfl, hsd⟩
          have hstep : RedStep (.letBox z (.box d) body') (d.hereditarySubst z body') :=
            .exiBeta z d body' hsd
          exact red_backward_preservation ht_v hstep
            (hereditarySubst_inR hbody' hsub_rel (hred_t.2.2.1 d hsv) hsd)
        · refine neutral_normal_inR ht_v (by simp) fun d hr ↦ ?_
          cases hr with
          | exiBeta _ d₁ _ hsd => exact hredex ⟨d₁, rfl, hsd⟩
          | letCongr _ _ hrv => exact hnf_v _ hrv
    | @impIntroJ Γ y body φ₁ φ₂ hbody ih =>
        obtain ⟨z, body', heq_lam⟩ :
            ∃ z body', (Expr.lamJ y body).psubst (CompCtx.domVars Γ) σ = .lamJ z body' := by
          rw [Expr.psubst_lamJ_eq]; dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩
        rw [heq_lam]
        have hlam_t : HasType Δ (.lamJ z body') .irr (.imp φ₁ φ₂) :=
          heq_lam ▸ (HasType.impIntroJ hbody).psubst (hσt hσ')
        refine ⟨hlam_t, SN.of_isCanonical (Expr.isCanonical_lamJ z body'), ?_, ?_⟩
        · intro a ha
          have hstep : RedStep (.apJ (.lamJ z body') a) (body'.subst a z) :=
            .impBetaJ z body' a ha.hasType.isTerm_of_rel
          have hbody' := HasType.psubst_lamJ_body hbody (hσt hσ') heq_lam
          have ht_sub := comp_sub2 ha.hasType hbody'
          have ih_body := ih (fun _ _ hl ↦ psubst_extend_rel hσ' ha hl)
          rw [CompCtx.domVars_cons] at ih_body
          have hα := (Expr.psubst_lamJ_subst_alphaEquiv heq_lam a).symm
          exact red_backward_preservation (.impElimJ hlam_t ha.hasType) hstep
            (red_alphaEquiv hα ht_sub ih_body)
        · intro t hstar hterm
          have heq := Relation.eq_of_isNormalForm_of_reflTransGen
            (Expr.isCanonical_lamJ z body').isNormalForm_redStep hstar
          subst heq; simp at hterm
    | impElimJ _ _ ih₁ ih₂ =>
        rw [Expr.psubst_apJ]
        exact (ih₁ hσ').2.2.1 _ (ih₂ hσ')
    | exiIntroJ _ ih =>
        rw [Expr.psubst_boxJ]
        have h₀ := ih hσ'
        refine ⟨.exiIntroJ h₀.hasType, SN.of_isCanonical (Expr.isCanonical_boxJ _), ?_, ?_⟩
        · intro d hstar
          have heq := Relation.eq_of_isNormalForm_of_reflTransGen
            (Expr.isCanonical_boxJ _).isNormalForm_redStep hstar
          cases heq
        · intro d hstar
          have heq := Relation.eq_of_isNormalForm_of_reflTransGen
            (Expr.isCanonical_boxJ _).isNormalForm_redStep hstar
          cases heq; exact h₀
    | @exiElimJ Γ y e₁ body φ₁ γ he₁ hbody ih₁ ihb =>
        obtain ⟨z, e₁', body', heq_let, rfl⟩ :
            ∃ z e₁' body',
              (Expr.letBoxJ y e₁ body).psubst (CompCtx.domVars Γ) σ = .letBoxJ z e₁' body' ∧
              e₁' = e₁.psubst (CompCtx.domVars Γ) σ := by
          rw [Expr.psubst_letBoxJ_eq]; dsimp only; split_ifs <;> exact ⟨_, _, _, rfl, rfl⟩
        rw [heq_let]
        have hred_e₁ := ih₁ hσ'
        have hbody' := HasType.psubst_letBoxJ_body hbody (hσt hσ') heq_let
        have hsub_rel : ∀ a, Red Δ .rel φ₁ a → Red Δ .irr γ (body'.subst a z) := by
          intro a ha
          have ht_sub := comp_sub2 ha.hasType hbody'
          have ih_body := ihb (fun _ _ hl ↦ psubst_extend_rel hσ' ha hl)
          rw [CompCtx.domVars_cons] at ih_body
          exact red_alphaEquiv (Expr.psubst_letBoxJ_subst_alphaEquiv heq_let a).symm ht_sub ih_body
        have hlet_t : HasType Δ (.letBoxJ z (e₁.psubst (CompCtx.domVars Γ) σ) body') .irr γ :=
          heq_let ▸ (HasType.exiElimJ he₁ hbody).psubst (hσt hσ')
        rcases hred_e₁.sn.exists_normalForm with ⟨v, hsv, hnf_v⟩
        have hstar_let := redStar_letCongrJ (x := z) body' hsv
        have ht_v := hasType_of_redStar hlet_t hstar_let
        refine red_backward_preservation_star hlet_t hstar_let ?_
        by_cases hredex : ∃ d, v = .boxJ d ∧ d.IsSubstitutable
        · rcases hredex with ⟨d, rfl, hsd⟩
          have hstep : RedStep (.letBoxJ z (.boxJ d) body') (d.hereditarySubst z body') :=
            .exiBetaJ z d body' hsd
          exact red_backward_preservation ht_v hstep
            (hereditarySubst_inR hbody' hsub_rel (hred_e₁.2.2.2 d hsv) hsd)
        · refine neutral_normal_inR ht_v (by simp) fun d hr ↦ ?_
          cases hr with
          | exiBetaJ _ d₁ _ hsd => exact hredex ⟨d₁, rfl, hsd⟩
          | letCongrJ _ _ hrv => exact hnf_v _ hrv
  exact hσ_aux ht hσ

/-- Instantiation of `fundamental_lemma` in the same context `Γ` via the identity substitution. -/
theorem fundamental_lemma_same_ctx {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) : InR Γ e m φ := by
  have hid := fundamental_lemma ht (Δ := Γ) (σ := Expr.var) fun x γ hl ↦
    neutral_normal_inR (.hyp hl) (by simp) fun _ hr ↦ by cases hr
  rwa [Expr.psubst_var_id] at hid

/-- Dot-notation alias of `fundamental_lemma_same_ctx`: every typed expression belongs to
`InR Γ e m φ`. -/
theorem HasType.inR {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode} {φ : PropForm P}
    (ht : HasType Γ e m φ) : InR Γ e m φ :=
  fundamental_lemma_same_ctx ht

/-! ### Existence of Values (Lemma 7) and Strong Normalization (Theorem 1) -/

/-- **Existence of normal form / value (Lemma 7)**: every reducible expression $\Gamma \vdash e
\star \varphi \in \mathbf{R}$ reduces via `CtxRedStar Γ` to a well-typed normal form. -/
theorem existence_of_value {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} (h : InR Γ e m φ) :
    ∃ v : Expr, CtxRedStar Γ e v ∧ Relation.IsNormalForm (CtxRedStep Γ) v ∧ HasType Γ v m φ := by
  rcases h.sn.exists_normalForm with ⟨v, hstar, hnf⟩
  have hctx : CtxRedStar Γ e v := (ctxRedStar_iff_redStar h.hasType).mpr hstar
  have htv : HasType Γ v m φ := subject_reduction_star h.hasType hctx
  exact ⟨v, hctx, (isNormalForm_ctxRedStep_iff_redStep htv).mpr hnf, htv⟩

private theorem closed_rel_isCanonical_of_isNormalForm_aux {P : Type u} :
    ∀ n {v : Expr} {φ : PropForm P},
      v.size = n → HasType ([] : CompCtx P) v .rel φ →
      Relation.IsNormalForm RedStep v → v.IsCanonical := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro v φ hn ht hnf; subst hn
      cases v with
      | lam _ _ | box _ => simp
      | letBox _ _ _ | lamJ _ _ | apJ _ _ | boxJ _ | letBoxJ _ _ _ =>
          have hterm := ht.isTerm_of_rel
          simp at hterm
      | var x =>
          cases ht with
          | hyp hl => simp at hl
      | ap e₁ e₂ =>
          cases ht with
          | @impElim _ _ _ ψ _ he₁ he₂ =>
              have hnf₁ : Relation.IsNormalForm RedStep e₁ := fun d hr ↦ hnf _ (.apCongr e₂ hr)
              have hcan := ih e₁.size (by simp; omega) rfl he₁ hnf₁
              cases e₁ with
              | lam x t => exact (hnf _ (.impBeta x t e₂ he₂.isTerm_of_rel)).elim
              | box _ | lamJ _ _ | boxJ _ => cases he₁
              | var _ | ap _ _ | letBox _ _ _ | apJ _ _ | letBoxJ _ _ _ => simp at hcan

private theorem closed_rel_isCanonical_of_isNormalForm {P : Type u} {v : Expr} {φ : PropForm P}
    (ht : HasType ([] : CompCtx P) v .rel φ) (hnf : Relation.IsNormalForm RedStep v) :
    v.IsCanonical :=
  closed_rel_isCanonical_of_isNormalForm_aux v.size rfl ht hnf

/-- **Closed canonical form for proof-relevant implication (Lemma 7, $\to$ case)**: every closed
reducible proof-relevant expression of type $\varphi \to \psi$ reduces to $\lambda x.\, t$ with
$x : \varphi \vdash t : \psi$. -/
theorem closed_rel_imp_canonical {P : Type u} {e : Expr} {φ ψ : PropForm P}
    (h : InR ([] : CompCtx P) e .rel (.imp φ ψ)) :
    ∃ (x : Nat) (t : Expr), CtxRedStar ([] : CompCtx P) e (.lam x t) ∧
      HasType [(x, φ)] t .rel ψ := by
  rcases existence_of_value h with ⟨v, hstar, hnf, htv⟩
  have hcan := closed_rel_isCanonical_of_isNormalForm htv
    ((isNormalForm_ctxRedStep_iff_redStep htv).mp hnf)
  cases v with
  | lam x t =>
      cases htv with
      | impIntro ht => exact ⟨x, t, hstar, ht⟩
  | box _ | lamJ _ _ | boxJ _ => cases htv
  | var _ | ap _ _ | letBox _ _ _ | apJ _ _ | letBoxJ _ _ _ => simp at hcan

/-- **Closed canonical form for proof-relevant modality (Lemma 7, $\triangle$ case)**: every
closed reducible proof-relevant expression of type $\triangle \varphi$ reduces to $\langle e_0
\rangle$ with $\cdot \vdash e_0 \therefore \varphi$ and $\cdot \vdash e_0 \therefore \varphi \in
\mathbf{R}$. -/
theorem closed_rel_exi_canonical {P : Type u} {e : Expr} {φ : PropForm P}
    (h : InR ([] : CompCtx P) e .rel (.exi φ)) :
    ∃ e₀ : Expr, CtxRedStar ([] : CompCtx P) e (.box e₀) ∧
      HasType ([] : CompCtx P) e₀ .irr φ ∧ InR ([] : CompCtx P) e₀ .irr φ := by
  rcases existence_of_value h with ⟨v, hstar, hnf, htv⟩
  have hcan := closed_rel_isCanonical_of_isNormalForm htv
    ((isNormalForm_ctxRedStep_iff_redStep htv).mp hnf)
  cases v with
  | box e₀ =>
      cases htv with
      | exiIntro he₀ =>
          exact ⟨e₀, hstar, he₀, (inR_preservation_star h hstar).2.2.1 e₀ .refl⟩
  | lam _ _ | lamJ _ _ | boxJ _ => cases htv
  | var _ | ap _ _ | letBox _ _ _ | apJ _ _ | letBoxJ _ _ _ => simp at hcan

/-- Every well-typed expression is accessible (`SN`) under `RedStep`. -/
theorem strong_normalization_acc {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) : SN e :=
  ht.inR.sn

/-- Global termination of contextual reduction `CtxRedStep Γ` on all proof expressions. -/
theorem isTerminating_ctxRedStep {P : Type u} (Γ : CompCtx P) :
    Relation.IsTerminating (CtxRedStep Γ) := by
  rw [Relation.isTerminating_iff]
  refine WellFounded.intro fun e ↦ ?_
  have hsn_sub : ∀ {e₀ : Expr}, SN e₀ → Acc (fun b a ↦ CtxRedStep Γ a b) e₀ := fun h ↦
    Subrelation.accessible (fun hstep ↦ CtxRedStep.toRedStep hstep) h
  induction e with
  | var _ | lam _ _ | box _ | lamJ _ _ | boxJ _ =>
      exact Acc.intro _ fun _ h ↦ by cases h
  | ap e₁ e₂ ih₁ _ =>
      induction ih₁ with
      | intro e₁ _ ih_acc =>
          refine Acc.intro _ fun e' hr ↦ ?_
          cases hr with
          | impC hbody ht₂ =>
              exact hsn_sub (strong_normalization_acc
                (subject_reduction (.impElim (.impIntro hbody) ht₂) (.impC hbody ht₂)))
          | apC _ hr₁ => exact ih_acc _ hr₁
  | letBox x t b iht _ =>
      induction iht with
      | intro t _ ih_acc =>
          refine Acc.intro _ fun e' hr ↦ ?_
          cases hr with
          | exiC hbody ht' hs =>
              exact hsn_sub (strong_normalization_acc
                (subject_reduction (.exiElim (.exiIntro ht') hbody) (.exiC hbody ht' hs)))
          | letC _ _ hrt => exact ih_acc _ hrt
  | apJ e₁ e₂ ih₁ _ =>
      induction ih₁ with
      | intro e₁ _ ih_acc =>
          refine Acc.intro _ fun e' hr ↦ ?_
          cases hr with
          | impCJ hbody ht₂ =>
              exact hsn_sub (strong_normalization_acc
                (subject_reduction (.impElimJ (.impIntroJ hbody) ht₂) (.impCJ hbody ht₂)))
          | apCJ _ hr₁ => exact ih_acc _ hr₁
  | letBoxJ x e₁ b ih₁ _ =>
      induction ih₁ with
      | intro e₁ _ ih_acc =>
          refine Acc.intro _ fun e' hr ↦ ?_
          cases hr with
          | exiCJ hbody he' hs =>
              exact hsn_sub (strong_normalization_acc
                (subject_reduction (.exiElimJ (.exiIntroJ he') hbody) (.exiCJ hbody he' hs)))
          | letCJ _ _ hre => exact ih_acc _ hre

/-- Contextual reduction `CtxRedStep Γ` is globally confluent by Newman's Lemma. -/
theorem isConfluent_ctxRedStep {P : Type u} (Γ : CompCtx P) :
    Relation.IsConfluent (CtxRedStep Γ) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    (isTerminating_ctxRedStep Γ) (isLocallyConfluent_ctxRedStep Γ)

/-- Contextual reduction `CtxRedStep Γ` satisfies the Church–Rosser property. -/
theorem isChurchRosser_ctxRedStep {P : Type u} (Γ : CompCtx P) :
    Relation.IsChurchRosser (CtxRedStep Γ) :=
  Relation.isChurchRosser_of_isTerminating_of_isLocallyConfluent
    (isTerminating_ctxRedStep Γ) (isLocallyConfluent_ctxRedStep Γ)

/-- **Strong normalization (Theorem 1)**: every typed expression $\Gamma \vdash e \star \varphi$
terminates in a well-typed normal form $v$. -/
theorem strong_normalization {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ : PropForm P} (ht : HasType Γ e m φ) :
    ∃ v : Expr, CtxRedStar Γ e v ∧ Relation.IsNormalForm (CtxRedStep Γ) v ∧ HasType Γ v m φ :=
  existence_of_value ht.inR

/-- **Strong normalization for closed proof terms (Theorem 1, closed case)**: every closed typed
proof term $\cdot \vdash t : \varphi$ reduces to a canonical proof expression $v$. -/
theorem strong_normalization_closed {P : Type u} {t : Expr} {φ : PropForm P}
    (ht : HasType ([] : CompCtx P) t .rel φ) :
    ∃ v : Expr, CtxRedStar ([] : CompCtx P) t v ∧ v.IsCanonical ∧
      HasType ([] : CompCtx P) v .rel φ := by
  rcases strong_normalization ht with ⟨v, hstar, hnf, htv⟩
  exact ⟨v, hstar,
    closed_rel_isCanonical_of_isNormalForm htv ((isNormalForm_ctxRedStep_iff_redStep htv).mp hnf),
    htv⟩

/-! ### Counterexamples to Prose `InR` Clauses and Proof-Irrelevant Normal Forms -/

/-- Closed counterexample refuting the prose term-only witness clause of
$\Gamma \vdash e \star \triangle \varphi \in \mathbf{R}$: the well-typed closed expression
`⟨λ_j 0. let ⟨1⟩ be 0 in 1⟩` has type $\triangle(\triangle p \to p)$ (and satisfies `InR`), yet
no proof term `a` satisfies $\cdot \vdash a : \triangle p \to p$. -/
theorem paper_inR_exi_counterexample {P : Type u} (p : P) :
    let e : Expr := .box (.lamJ 0 (.letBox 1 (.var 0) (.var 1)))
    let φ : PropForm P := .imp (.exi (.atom p)) (.atom p)
    HasType ([] : CompCtx P) e .rel (.exi φ) ∧ InR ([] : CompCtx P) e .rel (.exi φ) ∧
      ¬ ∃ a : Expr, CtxRedStar ([] : CompCtx P) e (.box a) ∧
        HasType ([] : CompCtx P) a .rel φ := by
  dsimp only
  have hty : HasType ([] : CompCtx P) (.box (.lamJ 0 (.letBox 1 (.var 0) (.var 1)))) .rel
      (.exi (.imp (.exi (.atom p)) (.atom p))) :=
    .exiIntro (.impIntroJ (.exiElim (.hyp (CompCtx.lookup_cons_self [] 0 _))
      (.just (.hyp (CompCtx.lookup_cons_self _ 1 _)))))
  refine ⟨hty, hty.inR, ?_⟩
  rintro ⟨a, _, ha⟩
  have hlog := ha.toLogicalDerives
  rw [CompCtx.toLogicalCtx_nil, TypingMode.toJudgmentKind_rel] at hlog
  exact not_logicalDerives_exi_imp_self p hlog

/-- Closed counterexample refuting the prose $\lambda$-reduction clause of
$\Gamma \vdash e \therefore \varphi \to \psi \in \mathbf{R}$: `λ_j 0. 0` has type
$p \to p$ in mode $\therefore$ (and satisfies `InR`), yet is a normal form and never reduces to
any proof-relevant $\lambda x.\, t$. -/
theorem paper_inR_imp_irr_counterexample {P : Type u} (p : P) :
    let e : Expr := .lamJ 0 (.var 0)
    let φ : PropForm P := .imp (.atom p) (.atom p)
    HasType ([] : CompCtx P) e .irr φ ∧ InR ([] : CompCtx P) e .irr φ ∧
      ¬ ∃ (x : Nat) (t : Expr), CtxRedStar ([] : CompCtx P) e (.lam x t) := by
  dsimp only
  have hty : HasType ([] : CompCtx P) (.lamJ 0 (.var 0)) .irr (.imp (.atom p) (.atom p)) :=
    .impIntroJ (.just (.hyp (CompCtx.lookup_cons_self [] 0 (.atom p))))
  refine ⟨hty, hty.inR, ?_⟩
  rintro ⟨x, t, hstar⟩
  have heq := Relation.eq_of_isNormalForm_of_reflTransGen
    ((Expr.isCanonical_lamJ 0 (.var 0)).isNormalForm_ctxRedStep ([] : CompCtx P)) hstar
  cases heq

/-- Closed neutral normal form in proof-irrelevant mode: `ap_j(λ 0. 0, λ 1. 1)` has closed type
$(p \to p) \to (p \to p)$ eliminated on $(p \to p)$ in mode $\therefore$, is normal under
`CtxRedStep []`, yet is not canonical. -/
theorem closed_irr_neutral_normalForm {P : Type u} (p : P) :
    let ψ : PropForm P := .imp (.atom p) (.atom p)
    let e : Expr := .apJ (.lam 0 (.var 0)) (.lam 1 (.var 1))
    HasType ([] : CompCtx P) e .irr ψ ∧
      Relation.IsNormalForm (CtxRedStep ([] : CompCtx P)) e ∧ ¬ e.IsCanonical := by
  dsimp only
  let ψ : PropForm P := .imp (.atom p) (.atom p)
  have ht : HasType ([] : CompCtx P) (.apJ (.lam 0 (.var 0)) (.lam 1 (.var 1))) .irr ψ :=
    .impElimJ (.just (.impIntro (.hyp (CompCtx.lookup_cons_self [] 0 ψ))))
      (.impIntro (.hyp (CompCtx.lookup_cons_self [] 1 (.atom p))))
  refine ⟨ht, fun d hr ↦ ?_, by simp⟩
  cases hr with
  | apCJ _ hr₁ => exact (Expr.not_isNeutral_lam _ _ hr₁.isNeutral_left)

/-- Counterexample showing that Lemma 9 (`inR_backward_preservation`) fails in `.rel` mode
without the explicit `HasType Γ e .rel φ` premise: `ap_j(λ_j 1. 0, 0) ⟹ 0` in `Γ = [(0, p)]`,
where `0` satisfies `InR Γ (.var 0) .rel (.atom p)` yet the redex is not a proof term. -/
theorem lemma9_fails_without_hasType_rel {P : Type u} (p : P) :
    let Γ : CompCtx P := [(0, .atom p)]
    let e : Expr := .apJ (.lamJ 1 (.var 0)) (.var 0)
    let e' : Expr := .var 0
    InR Γ e' .rel (.atom p) ∧ CtxRedStep Γ e e' ∧ ¬ InR Γ e .rel (.atom p) := by
  dsimp only
  let Γ : CompCtx P := [(0, .atom p)]
  have hvar : HasType Γ (.var 0) .rel (.atom p) := .hyp (CompCtx.lookup_cons_self [] 0 _)
  have hred_var : InR Γ (.var 0) .rel (.atom p) :=
    ⟨hvar, SN.of_isNormalForm fun _ hr ↦ by cases hr⟩
  have hstep : CtxRedStep Γ (.apJ (.lamJ 1 (.var 0)) (.var 0)) (.var 0) := by
    have hbody : HasType ((1, .atom p) :: Γ) (.var 0) .irr (.atom p) :=
      .just (.hyp (by simp [Γ]))
    simpa using CtxRedStep.impCJ hbody hvar
  refine ⟨hred_var, hstep, fun h ↦ ?_⟩
  exact Expr.not_isTerm_apJ _ _ h.hasType.isTerm_of_rel

/-- Counterexample showing that Lemma 9 (`inR_backward_preservation`) fails in `.irr` mode
without the explicit `HasType Γ e .irr φ` premise: `ap(ap_j(λ_j 1. 0, 2), 2) ⟹ ap(0, 2)` in
`Γ = [(0, p → p), (2, p)]`, where `ap(0, 2)` satisfies `InR Γ (.ap (.var 0) (.var 2)) .irr
(.atom p)` yet the redex places a non-term in the function position of `ap`. -/
theorem lemma9_fails_without_hasType_irr {P : Type u} (p : P) :
    let Γ : CompCtx P := [(0, .imp (.atom p) (.atom p)), (2, .atom p)]
    let e : Expr := .ap (.apJ (.lamJ 1 (.var 0)) (.var 2)) (.var 2)
    let e' : Expr := .ap (.var 0) (.var 2)
    InR Γ e' .irr (.atom p) ∧ CtxRedStep Γ e e' ∧ ¬ InR Γ e .irr (.atom p) := by
  dsimp only
  let Γ : CompCtx P := [(0, .imp (.atom p) (.atom p)), (2, .atom p)]
  have h0 : HasType Γ (.var 0) .rel (.imp (.atom p) (.atom p)) :=
    .hyp (CompCtx.lookup_cons_self _ 0 _)
  have h2 : HasType Γ (.var 2) .rel (.atom p) := .hyp (by simp [Γ])
  have hred_e' : InR Γ (.ap (.var 0) (.var 2)) .irr (.atom p) := by
    refine ⟨.just (.impElim h0 h2), SN.of_isNormalForm fun _ hr ↦ ?_⟩
    cases hr with
    | apCongr _ hr₁ => cases hr₁
  have hstep : CtxRedStep Γ (.ap (.apJ (.lamJ 1 (.var 0)) (.var 2)) (.var 2))
      (.ap (.var 0) (.var 2)) := by
    have hbody : HasType ((1, .atom p) :: Γ) (.var 0) .irr (.imp (.atom p) (.atom p)) :=
      .just (.hyp (by simp [Γ]))
    simpa using CtxRedStep.apC (.var 2) (CtxRedStep.impCJ hbody h2)
  refine ⟨hred_e', hstep, fun h ↦ ?_⟩
  cases h.hasType with
  | just hrel =>
      cases hrel with
      | impElim hf _ => exact Expr.not_isTerm_apJ _ _ hf.isTerm_of_rel

end Papers.arxiv_2405_14481
