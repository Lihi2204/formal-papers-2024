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

public import Papers.arxiv_2405_14481.CompExpr
public import Papers.arxiv_2405_14481.LogicalSystem

import Mathlib.Tactic.SplitIfs

/-!
# Computational Variant: Typing Judgments, Curry–Howard Equivalence, and Hereditary Substitution

Formalization of the computational Curry–Howard typing system ($t : \varphi$ and
$e \therefore \varphi$), bidirectional Curry–Howard correspondence with `LogicalDerives`, and
computational hereditary substitution ($\llbracket e/x \rrbracket e'$) from Ivo Pezlar,
*A logic of judgmental existence and its relation to proof irrelevance* (`arXiv:2405.14481v1`),
verified under standard Lean axioms.

## Main declarations

- `TypingMode`, `CompCtx`, `CompCtx.lookup`, `CompCtx.toLogicalCtx`, `LogicalCtx.toCompCtx`,
  `HasType`: typing modes (`rel`, `irr`), contexts, and the ten typing rules, together with
  `HasType.isTerm_of_rel`, `HasType.congr_ctx`, `HasType.weaken_fresh`, `HasType.exchange`,
  `HasType.contract_shadow`, `HasType.contract_var`, `HasType.renameVar_fresh`,
  `HasType.toLogicalDerives`, and `hasType_nil_iff_logicalDerives`.
- `Expr.IsSubstitutable`, `Expr.isSubstitutableBool`, `Expr.hereditarySubst`, `comp_sub1_rel`,
  `comp_sub2`, `comp_sub1`: substitutability predicate, sound existential substitution, and
  computational substitution theorems.
- `Expr.paperHereditarySubst`, `paperHereditarySubst_counterexample_boxJ`,
  `paperHereditarySubst_counterexample_closed_lamJ`,
  `paperHereditarySubst_counterexample_closed_apJ`: verbatim six-clause transcription and
  genuine-carrier counterexamples.

## Source correspondence

- `main.tex`, Section 3.1 (lines 906, 924–939, 951–1083):
  `TypingMode`, `CompCtx`, `HasType`, `HasType.isTerm_of_rel`, `HasType.weaken_fresh`,
  `HasType.exchange`, `HasType.contract_shadow`, `HasType.contract_var`,
  `HasType.toLogicalDerives`, `hasType_nil_iff_logicalDerives`.
- `main.tex`, Section 3.2.1 (lines 1109–1163):
  `Expr.IsSubstitutable`, `Expr.hereditarySubst`, `Expr.paperHereditarySubst`.
- `main.tex`, Section 3.2.1, Lemma 5 (lines 1169–1191):
  `comp_sub1`, `comp_sub1_rel`, `comp_sub2`.

## Formalization Notes

In `arXiv:2405.14481v1`, Section 3.2.1 (lines 1133–1135), Clauses 4–6 of the recursive definition
of $\llbracket e / x \rrbracket e'$ wrap the recursive result $\llbracket e'' / x \rrbracket e'$
inside the outer constructor of $e$ ($\langle \llbracket e'' / x \rrbracket e' \rangle$,
$\lambda_{\mathrm{j}} y.\, \llbracket e'' / x \rrbracket e'$, and
$\mathsf{ap}_{\mathrm{j}}(\llbracket e'' / x \rrbracket e', t)$), which alters the target type
$\gamma$ of $e'$ to the constructor form of $\varphi$ instead of preserving $\gamma$.
`paperHereditarySubst_counterexample_boxJ`, `paperHereditarySubst_counterexample_closed_lamJ`, and
`paperHereditarySubst_counterexample_closed_apJ` exhibit typed derivations on `PropForm P` and
`Expr` (including in the empty context) refuting Clauses 4, 5, and 6 respectively. In
`Expr.hereditarySubst`, Clause 4 substitutes the internalized term $\langle e'' \rangle$ via
$[\langle e'' \rangle / x]e'$ and non-eliminative $\lambda_{\mathrm{j}}$ /
$\mathsf{ap}_{\mathrm{j}}$ expressions internalize via
$\mathsf{let}\;\langle x \rangle\;\mathsf{be}\;\langle e \rangle\;\mathsf{in}\;e'$, restoring
unconditional validity of Lemma 5 (`comp_sub1`).
-/

public section

namespace Papers.arxiv_2405_14481

universe u

/-! ### Typing Modes, Contexts, and Typing Judgments -/

/-- Computational typing modes: proof-relevant (`rel`, written $t : \varphi$) and
proof-irrelevant (`irr`, written $e \therefore \varphi$). -/
inductive TypingMode : Type
  /-- Proof-relevant typing mode $:$. -/
  | rel : TypingMode
  /-- Proof-irrelevant existential typing mode $\therefore$. -/
  | irr : TypingMode
  deriving DecidableEq

namespace TypingMode

/-- Default typing mode is `TypingMode.rel`. -/
instance instInhabited : Inhabited TypingMode := ⟨.rel⟩

/-- `rel` and `irr` are distinct typing modes. -/
instance instNontrivial : Nontrivial TypingMode := ⟨⟨.rel, .irr, by simp⟩⟩

/-- Erasure of a computational typing mode to the corresponding logical judgment kind. -/
def toJudgmentKind : TypingMode → JudgmentKind
  | .rel => .trueJ
  | .irr => .justTrueJ

/-- Definitional unfolding of `TypingMode.toJudgmentKind`. -/
theorem toJudgmentKind_def (m : TypingMode) :
    m.toJudgmentKind = match m with | .rel => .trueJ | .irr => .justTrueJ := by
  cases m <;> rfl

/-- `.rel` erases to `.trueJ`. -/
@[simp, grind =] theorem toJudgmentKind_rel : rel.toJudgmentKind = .trueJ := by rfl
/-- `.irr` erases to `.justTrueJ`. -/
@[simp, grind =] theorem toJudgmentKind_irr : irr.toJudgmentKind = .justTrueJ := by rfl

end TypingMode

/-- Inverse mapping from `JudgmentKind` to `TypingMode`. -/
def JudgmentKind.toTypingMode : JudgmentKind → TypingMode
  | .trueJ => .rel
  | .justTrueJ => .irr

/-- `.trueJ` maps to `.rel`. -/
@[simp] theorem JudgmentKind.toTypingMode_trueJ : JudgmentKind.trueJ.toTypingMode = .rel := by rfl
/-- `.justTrueJ` maps to `.irr`. -/
@[simp] theorem JudgmentKind.toTypingMode_justTrueJ :
    JudgmentKind.justTrueJ.toTypingMode = .irr := by rfl
/-- Round-trip `m.toJudgmentKind.toTypingMode = m`. -/
@[simp] theorem TypingMode.toJudgmentKind_toTypingMode (m : TypingMode) :
    m.toJudgmentKind.toTypingMode = m := by cases m <;> simp

/-- Computational contexts $\Gamma$ of variable-annotated proof-relevant assumptions
$x : \varphi$, with most-recent bindings at the head `(x, φ) :: Γ`. -/
abbrev CompCtx (P : Type u) : Type u := List (Nat × PropForm P)

/-- Most-recent binding lookup in a computational context `CompCtx P`. -/
def CompCtx.lookup {P : Type u} : CompCtx P → Nat → Option (PropForm P)
  | [], _ => none
  | (y, φ) :: Γ, x => if x = y then some φ else CompCtx.lookup Γ x

/-- Definitional unfolding of `CompCtx.lookup`. -/
theorem CompCtx.lookup_def {P : Type u} (Γ : CompCtx P) (x : Nat) :
    CompCtx.lookup Γ x = match Γ with
      | [] => none
      | (y, φ) :: Δ => if x = y then some φ else CompCtx.lookup Δ x := by
  cases Γ <;> rfl

/-- Lookup in the empty context returns `none`. -/
@[simp, grind =] theorem CompCtx.lookup_nil {P : Type u} (x : Nat) :
    CompCtx.lookup ([] : CompCtx P) x = none := by rfl

/-- Lookup of the head binding `(x, φ)` returns `some φ`. -/
@[simp, grind =] theorem CompCtx.lookup_cons_self {P : Type u} (Γ : CompCtx P) (x : Nat)
    (φ : PropForm P) :
    CompCtx.lookup ((x, φ) :: Γ) x = some φ := by
  rw [lookup_def]; simp

/-- Lookup of `x` past a distinct head binding `(y, φ)` delegates to `CompCtx.lookup Γ x`. -/
@[simp, grind =] theorem CompCtx.lookup_cons_ne {P : Type u} (Γ : CompCtx P) {x y : Nat}
    (φ : PropForm P) (h : x ≠ y) :
    CompCtx.lookup ((y, φ) :: Γ) x = CompCtx.lookup Γ x := by
  rw [lookup_def]; simp [h]

/-- Erasure of variable names from `CompCtx P` to `LogicalCtx P`. -/
def CompCtx.toLogicalCtx {P : Type u} (Γ : CompCtx P) : LogicalCtx P :=
  Γ.map Prod.snd

/-- Definitional equality for `CompCtx.toLogicalCtx`. -/
theorem CompCtx.toLogicalCtx_def {P : Type u} (Γ : CompCtx P) :
    CompCtx.toLogicalCtx Γ = Γ.map Prod.snd := by rfl

/-- Empty computational context erases to `[]`. -/
@[simp, grind =] theorem CompCtx.toLogicalCtx_nil {P : Type u} :
    CompCtx.toLogicalCtx ([] : CompCtx P) = [] := by rfl

/-- Cons computational context `(x, φ) :: Γ` erases to `φ :: CompCtx.toLogicalCtx Γ`. -/
@[simp, grind =] theorem CompCtx.toLogicalCtx_cons {P : Type u} (x : Nat) (φ : PropForm P)
    (Γ : CompCtx P) :
    CompCtx.toLogicalCtx ((x, φ) :: Γ) = φ :: CompCtx.toLogicalCtx Γ := by rfl

/-- Fresh-variable lifting of a `LogicalCtx P` to a `CompCtx P` assigning distinct variable
indices `0, 1, ..., Γ.length - 1` from tail to head. -/
def LogicalCtx.toCompCtx {P : Type u} : LogicalCtx P → CompCtx P
  | [] => []
  | φ :: Γ => (Γ.length, φ) :: LogicalCtx.toCompCtx Γ

/-- Empty logical context lifts to `[]`. -/
@[simp] theorem LogicalCtx.toCompCtx_nil {P : Type u} :
    LogicalCtx.toCompCtx ([] : LogicalCtx P) = [] := by rfl

/-- Cons logical context `φ :: Γ` lifts to `(Γ.length, φ) :: LogicalCtx.toCompCtx Γ`. -/
@[simp] theorem LogicalCtx.toCompCtx_cons {P : Type u} (φ : PropForm P) (Γ : LogicalCtx P) :
    LogicalCtx.toCompCtx (φ :: Γ) = (Γ.length, φ) :: LogicalCtx.toCompCtx Γ := by rfl

/-- Erasing `LogicalCtx.toCompCtx Γ` recovers `Γ` identically. -/
@[simp] theorem LogicalCtx.toCompCtx_toLogicalCtx {P : Type u} (Γ : LogicalCtx P) :
    CompCtx.toLogicalCtx (LogicalCtx.toCompCtx Γ) = Γ := by
  induction Γ with
  | nil => simp
  | cons φ Δ ih => simp [ih]

/-- Typing judgment $\Gamma \vdash e \star \varphi$ for proof-relevant (`rel`) and
proof-irrelevant (`irr`) proof expressions. -/
inductive HasType {P : Type u} : CompCtx P → Expr → TypingMode → PropForm P → Prop
  /-- Hypothesis rule (`hyp`): $\Gamma(x) = \varphi$ derives $\Gamma \vdash x : \varphi$. -/
  | hyp {Γ : CompCtx P} {x : Nat} {φ : PropForm P} (h : CompCtx.lookup Γ x = some φ) :
      HasType Γ (.var x) .rel φ
  /-- Proof-irrelevance rule (`just`): $\Gamma \vdash t : \varphi$ derives
  $\Gamma \vdash t \therefore \varphi$. -/
  | just {Γ : CompCtx P} {t : Expr} {φ : PropForm P} :
      HasType Γ t .rel φ → HasType Γ t .irr φ
  /-- Proof-relevant implication introduction ($\to\mathrm{I}$). -/
  | impIntro {Γ : CompCtx P} {x : Nat} {t : Expr} {φ ψ : PropForm P} :
      HasType ((x, φ) :: Γ) t .rel ψ → HasType Γ (.lam x t) .rel (.imp φ ψ)
  /-- Proof-relevant implication elimination ($\to\mathrm{E}$). -/
  | impElim {Γ : CompCtx P} {t t' : Expr} {φ ψ : PropForm P} :
      HasType Γ t .rel (.imp φ ψ) → HasType Γ t' .rel φ → HasType Γ (.ap t t') .rel ψ
  /-- Proof-relevant modality introduction ($\triangle\mathrm{I}$). -/
  | exiIntro {Γ : CompCtx P} {e : Expr} {φ : PropForm P} :
      HasType Γ e .irr φ → HasType Γ (.box e) .rel (.exi φ)
  /-- Modality elimination from a proof-relevant witness ($\triangle\mathrm{E}$). -/
  | exiElim {Γ : CompCtx P} {x : Nat} {t e : Expr} {φ γ : PropForm P} :
      HasType Γ t .rel (.exi φ) → HasType ((x, φ) :: Γ) e .irr γ →
      HasType Γ (.letBox x t e) .irr γ
  /-- Proof-irrelevant implication introduction ($\to\mathrm{Ij}$). -/
  | impIntroJ {Γ : CompCtx P} {x : Nat} {e : Expr} {φ ψ : PropForm P} :
      HasType ((x, φ) :: Γ) e .irr ψ → HasType Γ (.lamJ x e) .irr (.imp φ ψ)
  /-- Proof-irrelevant implication elimination ($\to\mathrm{Ej}$). -/
  | impElimJ {Γ : CompCtx P} {e t : Expr} {φ ψ : PropForm P} :
      HasType Γ e .irr (.imp φ ψ) → HasType Γ t .rel φ → HasType Γ (.apJ e t) .irr ψ
  /-- Proof-irrelevant modality introduction ($\triangle\mathrm{Ij}$). -/
  | exiIntroJ {Γ : CompCtx P} {e : Expr} {φ : PropForm P} :
      HasType Γ e .irr φ → HasType Γ (.boxJ e) .irr (.exi φ)
  /-- Modality elimination from a proof-irrelevant witness ($\triangle\mathrm{Ej}$). -/
  | exiElimJ {Γ : CompCtx P} {x : Nat} {e' e : Expr} {φ γ : PropForm P} :
      HasType Γ e' .irr (.exi φ) → HasType ((x, φ) :: Γ) e .irr γ →
      HasType Γ (.letBoxJ x e' e) .irr γ

namespace HasType

variable {P : Type u}

/-- Every proof-relevantly typed expression `HasType Γ t .rel φ` belongs to the proof-term
subgrammar `t.IsTerm`. -/
theorem isTerm_of_rel {Γ : CompCtx P} {t : Expr} {φ : PropForm P}
    (h : HasType Γ t .rel φ) : t.IsTerm := by
  generalize hm : TypingMode.rel = m at h
  induction h with
  | hyp _ | exiIntro _ => simp
  | impIntro _ ih => simp [ih hm]
  | impElim _ _ ih₁ ih₂ => simp [ih₁ hm, ih₂ hm]
  | just _ | exiElim _ _ | impIntroJ _ | impElimJ _ _ | exiIntroJ _ | exiElimJ _ _ => cases hm

/-- Inversion for proof terms typed in `.irr` mode: any proof term `t.IsTerm` with
`HasType Γ t .irr φ` is already proof-relevantly typed `HasType Γ t .rel φ`. -/
theorem rel_of_irr_isTerm {Γ : CompCtx P} {t : Expr} {φ : PropForm P}
    (h : HasType Γ t .irr φ) (ht : t.IsTerm) : HasType Γ t .rel φ := by
  cases h with
  | just hrel => exact hrel
  | exiElim _ _ | impIntroJ _ | impElimJ _ _ | exiIntroJ _ | exiElimJ _ _ => simp at ht

private theorem lookup_cons_congr {Γ Δ : CompCtx P} {x : Nat} {φ : PropForm P} {body : Expr}
    (h : ∀ z ∈ body.freeVars.filter (· != x), CompCtx.lookup Γ z = CompCtx.lookup Δ z) :
    ∀ z ∈ body.freeVars,
      CompCtx.lookup ((x, φ) :: Γ) z = CompCtx.lookup ((x, φ) :: Δ) z := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; simp
  · simp [hzx, h z (List.mem_filter.mpr ⟨hz, bne_iff_ne.mpr hzx⟩)]

/-- Typing depends only on context lookups at the free variables of `e`. -/
theorem congr_ctx {Γ Δ : CompCtx P} {e : Expr} {m : TypingMode} {γ : PropForm P}
    (h : ∀ z ∈ e.freeVars, CompCtx.lookup Γ z = CompCtx.lookup Δ z) (ht : HasType Γ e m γ) :
    HasType Δ e m γ := by
  induction ht generalizing Δ with
  | hyp hl => exact .hyp ((h _ (by simp)).symm.trans hl)
  | just _ ih => exact .just (ih h)
  | impIntro _ ih =>
      exact .impIntro (ih (lookup_cons_congr fun z hz ↦ h z (by simpa using hz)))
  | impElim _ _ ih₁ ih₂ =>
      exact .impElim (ih₁ fun z hz ↦ h z (by simp [hz])) (ih₂ fun z hz ↦ h z (by simp [hz]))
  | exiIntro _ ih => exact .exiIntro (ih fun z hz ↦ h z (by simpa using hz))
  | exiElim _ _ ih₁ ih₂ =>
      refine .exiElim (ih₁ fun z hz ↦ h z (by simp [hz])) (ih₂ (lookup_cons_congr fun z hz ↦ ?_))
      exact h z (by simp [hz])
  | impIntroJ _ ih =>
      exact .impIntroJ (ih (lookup_cons_congr fun z hz ↦ h z (by simpa using hz)))
  | impElimJ _ _ ih₁ ih₂ =>
      exact .impElimJ (ih₁ fun z hz ↦ h z (by simp [hz])) (ih₂ fun z hz ↦ h z (by simp [hz]))
  | exiIntroJ _ ih => exact .exiIntroJ (ih fun z hz ↦ h z (by simpa using hz))
  | exiElimJ _ _ ih₁ ih₂ =>
      refine .exiElimJ (ih₁ fun z hz ↦ h z (by simp [hz])) (ih₂ (lookup_cons_congr fun z hz ↦ ?_))
      exact h z (by simp [hz])

/-- Weakening by a fresh variable `x ∉ e.freeVars`. -/
theorem weaken_fresh {Γ : CompCtx P} {e : Expr} {m : TypingMode} {φ γ : PropForm P} {x : Nat}
    (hx : x ∉ e.freeVars) (ht : HasType Γ e m γ) :
    HasType ((x, φ) :: Γ) e m γ :=
  ht.congr_ctx fun z hz ↦ by
    have hzx : z ≠ x := fun hEq ↦ hx (hEq ▸ hz)
    simp [hzx]

/-- Exchange of distinct top-level variable bindings `x ≠ y`. -/
theorem exchange {Γ : CompCtx P} {e : Expr} {m : TypingMode} {φ ψ γ : PropForm P} {x y : Nat}
    (hxy : x ≠ y) (ht : HasType ((y, ψ) :: (x, φ) :: Γ) e m γ) :
    HasType ((x, φ) :: (y, ψ) :: Γ) e m γ :=
  ht.congr_ctx fun z _ ↦ by
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [Ne.symm hxy]
      · simp [hzx, hzy]

/-- Contraction of a shadowed duplicate variable binding `(x, φ) :: (x, ψ) :: Γ` to
`(x, φ) :: Γ`. -/
theorem contract_shadow {Γ : CompCtx P} {e : Expr} {m : TypingMode} {φ ψ γ : PropForm P}
    {x : Nat} (ht : HasType ((x, φ) :: (x, ψ) :: Γ) e m γ) :
    HasType ((x, φ) :: Γ) e m γ :=
  ht.congr_ctx fun z _ ↦ by
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx]

private theorem renameVar_shadow_lookup {Γ Δ : CompCtx P} {w : Nat} {φ : PropForm P} {body : Expr}
    (hw : ∀ u ∈ body.freeVars.filter (· != w), w ≠ u → CompCtx.lookup Δ u = CompCtx.lookup Γ u) :
    ∀ u ∈ body.freeVars,
      CompCtx.lookup ((w, φ) :: Γ) u = CompCtx.lookup ((w, φ) :: Δ) u := by
  intro u hu
  by_cases huw : u = w
  · subst huw; simp
  · have hmem : u ∈ body.freeVars.filter (· != w) := List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr huw⟩
    simp [huw, (hw u hmem (Ne.symm huw)).symm]

private theorem renameVar_binder_step {Γ Δ : CompCtx P} {w y z : Nat} {φ ψ : PropForm P}
    {body : Expr} {m : TypingMode}
    (hwz : w < z) (hwy : w ≠ y) (hzb : body.maxVar < z)
    (hy : y ∈ body.freeVars.filter (· != w) → CompCtx.lookup Δ z = CompCtx.lookup Γ y)
    (hw : ∀ u ∈ body.freeVars.filter (· != w), u ≠ y → CompCtx.lookup Δ u = CompCtx.lookup Γ u)
    (ih : ∀ {Δ' : CompCtx P} {y' z' : Nat}, body.maxVar < z' →
      (y' ∈ body.freeVars → CompCtx.lookup Δ' z' = CompCtx.lookup ((w, φ) :: Γ) y') →
      (∀ u ∈ body.freeVars, u ≠ y' → CompCtx.lookup Δ' u = CompCtx.lookup ((w, φ) :: Γ) u) →
      HasType Δ' (body.renameVar y' z') m ψ) :
    HasType ((w, φ) :: Δ) (body.renameVar y z) m ψ :=
  ih hzb
    (fun hyb ↦ by
      simp [Nat.ne_of_gt hwz, Ne.symm hwy,
        hy (List.mem_filter.mpr ⟨hyb, bne_iff_ne.mpr (Ne.symm hwy)⟩)])
    (fun u hub huy ↦ by
      by_cases huw : u = w
      · subst huw; simp
      · simp [huw, hw u (List.mem_filter.mpr ⟨hub, bne_iff_ne.mpr huw⟩) huy])

private theorem renameVar_general {Γ : CompCtx P} {e : Expr} {m : TypingMode} {γ : PropForm P}
    (ht : HasType Γ e m γ) :
    ∀ {Δ : CompCtx P} {y z : Nat}, e.maxVar < z →
      (y ∈ e.freeVars → CompCtx.lookup Δ z = CompCtx.lookup Γ y) →
      (∀ w ∈ e.freeVars, w ≠ y → CompCtx.lookup Δ w = CompCtx.lookup Γ w) →
      HasType Δ (e.renameVar y z) m γ := by
  induction ht with
  | @hyp Γ u φ hl =>
      intro Δ y z _ hy hw
      by_cases huy : u = y
      · subst huy; simp only [Expr.renameVar_var_self]; exact .hyp ((hy (by simp)).trans hl)
      · simp only [Expr.renameVar_var_ne huy]; exact .hyp ((hw u (by simp) huy).trans hl)
  | just _ ih => exact fun hz hy hw ↦ .just (ih hz hy hw)
  | @impIntro Γ w t φ ψ hbody ih =>
      intro Δ y z hz hy hw; simp only [Expr.maxVar_lam, Nat.max_lt] at hz
      by_cases hwy : w = y
      · subst hwy; simp only [Expr.renameVar_lam_self]
        exact .impIntro (hbody.congr_ctx (renameVar_shadow_lookup
          fun u hu hwu ↦ hw u (by simpa using hu) (Ne.symm hwu)))
      · simp only [Expr.renameVar_lam_ne hwy]
        exact .impIntro (renameVar_binder_step hz.1 hwy hz.2
          (fun h ↦ hy (by simpa using h)) (fun u hu ↦ hw u (by simpa using hu)) ih)
  | impElim _ _ ih₁ ih₂ =>
      intro Δ y z hz hy hw; simp only [Expr.maxVar_ap, Nat.max_lt] at hz
      rw [Expr.renameVar_ap]
      exact .impElim
        (ih₁ hz.1 (fun h ↦ hy (by simp [h])) (fun u hu ↦ hw u (by simp [hu])))
        (ih₂ hz.2 (fun h ↦ hy (by simp [h])) (fun u hu ↦ hw u (by simp [hu])))
  | exiIntro _ ih =>
      intro Δ y z hz hy hw
      simp only [Expr.maxVar_box, Expr.freeVars_box] at hz hy hw
      rw [Expr.renameVar_box]
      exact .exiIntro (ih hz hy hw)
  | @exiElim Γ w t body φ γ _ hbody iht ihb =>
      intro Δ y z hz hy hw; simp only [Expr.maxVar_letBox, Nat.max_lt] at hz
      have ht' := iht hz.2.1 (fun h ↦ hy (by simp [h])) (fun u hu ↦ hw u (by simp [hu]))
      by_cases hwy : w = y
      · subst hwy; simp only [Expr.renameVar_letBox_self]
        exact .exiElim ht' (hbody.congr_ctx (renameVar_shadow_lookup
          fun u hu hwu ↦ hw u (by simp [Expr.freeVars_letBox, hu]) (Ne.symm hwu)))
      · simp only [Expr.renameVar_letBox_ne hwy]
        exact .exiElim ht' (renameVar_binder_step hz.1 hwy hz.2.2
          (fun h ↦ hy (by simp [Expr.freeVars_letBox, h]))
          (fun u hu ↦ hw u (by simp [Expr.freeVars_letBox, hu])) ihb)
  | @impIntroJ Γ w body φ ψ hbody ih =>
      intro Δ y z hz hy hw; simp only [Expr.maxVar_lamJ, Nat.max_lt] at hz
      by_cases hwy : w = y
      · subst hwy; simp only [Expr.renameVar_lamJ_self]
        exact .impIntroJ (hbody.congr_ctx (renameVar_shadow_lookup
          fun u hu hwu ↦ hw u (by simpa using hu) (Ne.symm hwu)))
      · simp only [Expr.renameVar_lamJ_ne hwy]
        exact .impIntroJ (renameVar_binder_step hz.1 hwy hz.2
          (fun h ↦ hy (by simpa using h)) (fun u hu ↦ hw u (by simpa using hu)) ih)
  | impElimJ _ _ ih₁ ih₂ =>
      intro Δ y z hz hy hw; simp only [Expr.maxVar_apJ, Nat.max_lt] at hz
      rw [Expr.renameVar_apJ]
      exact .impElimJ
        (ih₁ hz.1 (fun h ↦ hy (by simp [h])) (fun u hu ↦ hw u (by simp [hu])))
        (ih₂ hz.2 (fun h ↦ hy (by simp [h])) (fun u hu ↦ hw u (by simp [hu])))
  | exiIntroJ _ ih =>
      intro Δ y z hz hy hw
      simp only [Expr.maxVar_boxJ, Expr.freeVars_boxJ] at hz hy hw
      rw [Expr.renameVar_boxJ]
      exact .exiIntroJ (ih hz hy hw)
  | @exiElimJ Γ w e₁ body φ γ _ hbody ih₁ ihb =>
      intro Δ y z hz hy hw; simp only [Expr.maxVar_letBoxJ, Nat.max_lt] at hz
      have he₁' := ih₁ hz.2.1 (fun h ↦ hy (by simp [h])) (fun u hu ↦ hw u (by simp [hu]))
      by_cases hwy : w = y
      · subst hwy; simp only [Expr.renameVar_letBoxJ_self]
        exact .exiElimJ he₁' (hbody.congr_ctx (renameVar_shadow_lookup
          fun u hu hwu ↦ hw u (by simp [Expr.freeVars_letBoxJ, hu]) (Ne.symm hwu)))
      · simp only [Expr.renameVar_letBoxJ_ne hwy]
        exact .exiElimJ he₁' (renameVar_binder_step hz.1 hwy hz.2.2
          (fun h ↦ hy (by simp [Expr.freeVars_letBoxJ, h]))
          (fun u hu ↦ hw u (by simp [Expr.freeVars_letBoxJ, hu])) ihb)

/-- Renaming the head bound variable `y` to a fresh variable `z > e.maxVar` preserves typing. -/
theorem renameVar_fresh {Γ : CompCtx P} {e : Expr} {m : TypingMode} {φ γ : PropForm P}
    {y z : Nat} (hz : e.maxVar < z) (ht : HasType ((y, φ) :: Γ) e m γ) :
    HasType ((z, φ) :: Γ) (e.renameVar y z) m γ :=
  ht.renameVar_general hz (fun _ ↦ by simp) fun w hw hwy ↦ by
    have hwz : w ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Expr.le_maxVar_of_mem_freeVars hw) hz)
    simp [hwz, hwy]

/-! ### Bidirectional Curry–Howard Correspondence with Section 2 -/

private theorem mem_toLogicalCtx_of_lookup {Γ : CompCtx P} {x : Nat} {φ : PropForm P}
    (h : CompCtx.lookup Γ x = some φ) : φ ∈ CompCtx.toLogicalCtx Γ := by
  induction Γ with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨y, ψ⟩
      by_cases hxy : x = y
      · subst hxy
        simp only [CompCtx.lookup_cons_self, Option.some.injEq] at h
        subst h; simp
      · simp only [CompCtx.lookup_cons_ne _ _ hxy] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- Type erasure from computational typing judgments `HasType` to logical derivability
`LogicalDerives`. -/
theorem toLogicalDerives {Γ : CompCtx P} {e : Expr} {m : TypingMode} {φ : PropForm P}
    (h : HasType Γ e m φ) : LogicalDerives (CompCtx.toLogicalCtx Γ) φ m.toJudgmentKind := by
  induction h with
  | hyp hl => exact .hyp (mem_toLogicalCtx_of_lookup hl)
  | just _ ih => exact .just ih
  | impIntro _ ih | impIntroJ _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ | impElimJ _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | exiIntro _ ih | exiIntroJ _ ih => exact .exiIntro ih
  | exiElim _ _ ih₁ ih₂ | exiElimJ _ _ ih₁ ih₂ => exact .exiElim ih₁ ih₂

end HasType

private theorem exists_lookup_toCompCtx {P : Type u} :
    ∀ {Γ : LogicalCtx P} {φ : PropForm P}, φ ∈ Γ →
      ∃ x < Γ.length, CompCtx.lookup (LogicalCtx.toCompCtx Γ) x = some φ
  | φ :: Γ, _, .head _ => ⟨Γ.length, Nat.lt_succ_self _, by simp⟩
  | _ :: Γ, _, .tail _ hmem =>
      let ⟨x, hxlt, hxl⟩ := exists_lookup_toCompCtx hmem
      ⟨x, Nat.lt_succ_of_lt hxlt, by simp [Nat.ne_of_lt hxlt, hxl]⟩

/-- Proof-expression synthesis: every logical derivation in `LogicalDeriv Γ φ k` lifts to a
well-typed expression over `LogicalCtx.toCompCtx Γ`. -/
theorem LogicalDeriv.exists_hasType_toCompCtx {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    {k : JudgmentKind} (d : LogicalDeriv Γ φ k) :
    ∃ e : Expr, HasType (LogicalCtx.toCompCtx Γ) e k.toTypingMode φ := by
  induction d with
  | hyp hmem =>
      rcases exists_lookup_toCompCtx hmem with ⟨x, _, hxl⟩; exact ⟨.var x, .hyp hxl⟩
  | just _ ih => rcases ih with ⟨t, ht⟩; exact ⟨t, .just ht⟩
  | @impIntro Γ _ _ k _ ih =>
      rcases ih with ⟨b, hb⟩
      cases k with
      | trueJ => exact ⟨.lam Γ.length b, .impIntro hb⟩
      | justTrueJ => exact ⟨.lamJ Γ.length b, .impIntroJ hb⟩
  | @impElim _ _ _ k _ _ ih₁ ih₂ =>
      rcases ih₁, ih₂ with ⟨⟨e₁, he₁⟩, ⟨t₂, ht₂⟩⟩
      cases k with
      | trueJ => exact ⟨.ap e₁ t₂, .impElim he₁ ht₂⟩
      | justTrueJ => exact ⟨.apJ e₁ t₂, .impElimJ he₁ ht₂⟩
  | @exiIntro _ _ k _ ih =>
      rcases ih with ⟨e₀, he₀⟩
      cases k with
      | trueJ => exact ⟨.box e₀, .exiIntro he₀⟩
      | justTrueJ => exact ⟨.boxJ e₀, .exiIntroJ he₀⟩
  | @exiElim Γ _ _ k _ _ ih₁ ih₂ =>
      rcases ih₁, ih₂ with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
      cases k with
      | trueJ => exact ⟨.letBox Γ.length e₁ e₂, .exiElim he₁ he₂⟩
      | justTrueJ => exact ⟨.letBoxJ Γ.length e₁ e₂, .exiElimJ he₁ he₂⟩

/-- Every logically derivable judgment `LogicalDerives Γ φ k` is witnessed by a typed proof
expression over a computational context erasing to `Γ`. -/
theorem LogicalDerives.exists_compCtx_hasType {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    {k : JudgmentKind} (h : LogicalDerives Γ φ k) :
    ∃ (Δ : CompCtx P) (e : Expr),
      CompCtx.toLogicalCtx Δ = Γ ∧ HasType Δ e k.toTypingMode φ := by
  rcases (logicalDerives_iff.mp h) with ⟨d⟩
  rcases d.exists_hasType_toCompCtx with ⟨e, he⟩
  exact ⟨LogicalCtx.toCompCtx Γ, e, LogicalCtx.toCompCtx_toLogicalCtx Γ, he⟩

/-- Exact Curry–Howard equivalence between typability in `LogicalCtx.toCompCtx Γ` and
`LogicalDerives Γ`. -/
theorem hasType_toCompCtx_iff_logicalDerives {P : Type u} (Γ : LogicalCtx P) (m : TypingMode)
    (φ : PropForm P) :
    (∃ e : Expr, HasType (LogicalCtx.toCompCtx Γ) e m φ) ↔
      LogicalDerives Γ φ m.toJudgmentKind := by
  refine ⟨fun ⟨_, he⟩ ↦ by simpa using he.toLogicalDerives, fun h ↦ ?_⟩
  rcases (logicalDerives_iff.mp h) with ⟨d⟩
  rcases d.exists_hasType_toCompCtx with ⟨e, he⟩
  exact ⟨e, by rwa [TypingMode.toJudgmentKind_toTypingMode] at he⟩

/-- Closed Curry–Howard equivalence in the empty context: an expression of type `φ` in mode `m`
exists iff `[] ⊢ φ` in `LogicalDerives`. -/
theorem hasType_nil_iff_logicalDerives {P : Type u} (m : TypingMode) (φ : PropForm P) :
    (∃ e : Expr, HasType ([] : CompCtx P) e m φ) ↔
      LogicalDerives ([] : LogicalCtx P) φ m.toJudgmentKind :=
  hasType_toCompCtx_iff_logicalDerives [] m φ

/-! ### Existential Substitution, Lemma 5 (`sub1` & `sub2`), and Counterexamples -/

namespace Expr

/-- Boolean recognizer for expressions admitting direct non-trivial existential substitution
(`IsTerm`, `boxJ`, or `letBox`/`letBoxJ` with substitutable body). -/
def isSubstitutableBool : Expr → Bool
  | .var _ | .box _ | .boxJ _ => true
  | .lam _ t => t.isTermBool
  | .ap e₁ e₂ => e₁.isTermBool && e₂.isTermBool
  | .letBox _ _ e'' | .letBoxJ _ _ e'' => e''.isSubstitutableBool
  | .lamJ _ _ | .apJ _ _ => false

/-- Proposition-valued substitutability predicate on expressions: holds on proof terms, `boxJ`,
and eliminative `letBox`/`letBoxJ` expressions whose bodies are substitutable. -/
def IsSubstitutable : Expr → Prop
  | .var _ | .box _ | .boxJ _ => True
  | .lam _ t => t.IsTerm
  | .ap e₁ e₂ => e₁.IsTerm ∧ e₂.IsTerm
  | .letBox _ _ e'' | .letBoxJ _ _ e'' => e''.IsSubstitutable
  | .lamJ _ _ | .apJ _ _ => False

/-- Definitional unfolding of `Expr.IsSubstitutable`. -/
theorem isSubstitutable_def (e : Expr) :
    e.IsSubstitutable = match e with
      | .var _ | .box _ | .boxJ _ => True
      | .lam _ t => t.IsTerm
      | .ap e₁ e₂ => e₁.IsTerm ∧ e₂.IsTerm
      | .letBox _ _ e'' | .letBoxJ _ _ e'' => e''.IsSubstitutable
      | .lamJ _ _ | .apJ _ _ => False := by cases e <;> rfl

/-- Variables are substitutable. -/
@[simp] theorem isSubstitutable_var (x : Nat) : (var x).IsSubstitutable := by trivial
/-- `.lam x t` is substitutable iff `t` is a proof term. -/
@[simp] theorem isSubstitutable_lam (x : Nat) (t : Expr) :
    (lam x t).IsSubstitutable ↔ t.IsTerm := by rfl
/-- `.ap e₁ e₂` is substitutable iff both arguments are proof terms. -/
@[simp] theorem isSubstitutable_ap (e₁ e₂ : Expr) :
    (ap e₁ e₂).IsSubstitutable ↔ e₁.IsTerm ∧ e₂.IsTerm := by rfl
/-- `.box e` is substitutable. -/
@[simp] theorem isSubstitutable_box (e : Expr) : (box e).IsSubstitutable := by trivial
/-- `.boxJ e` is substitutable. -/
@[simp] theorem isSubstitutable_boxJ (e : Expr) : (boxJ e).IsSubstitutable := by trivial
/-- `.letBox x t e''` is substitutable iff `e''` is substitutable. -/
@[simp] theorem isSubstitutable_letBox (x : Nat) (t e'' : Expr) :
    (letBox x t e'').IsSubstitutable ↔ e''.IsSubstitutable := by rfl
/-- `.letBoxJ x e₁ e''` is substitutable iff `e''` is substitutable. -/
@[simp] theorem isSubstitutable_letBoxJ (x : Nat) (e₁ e'' : Expr) :
    (letBoxJ x e₁ e'').IsSubstitutable ↔ e''.IsSubstitutable := by rfl
/-- `.lamJ` expressions are not directly substitutable. -/
@[simp] theorem not_isSubstitutable_lamJ (x : Nat) (e : Expr) :
    ¬ (lamJ x e).IsSubstitutable := by rw [isSubstitutable_def]; exact False.elim
/-- `.apJ` expressions are not directly substitutable. -/
@[simp] theorem not_isSubstitutable_apJ (e₁ e₂ : Expr) :
    ¬ (apJ e₁ e₂).IsSubstitutable := by rw [isSubstitutable_def]; exact False.elim

/-- Every proof term is substitutable. -/
theorem IsTerm.isSubstitutable {t : Expr} (ht : t.IsTerm) : t.IsSubstitutable := by
  cases t <;> simp_all

/-- `Expr.isSubstitutableBool` reflects `Expr.IsSubstitutable`. -/
@[simp] theorem isSubstitutableBool_eq_true_iff (e : Expr) :
    e.isSubstitutableBool = true ↔ e.IsSubstitutable := by
  induction e <;> simp [isSubstitutableBool, *]

/-- Decidability of `Expr.IsSubstitutable`. -/
instance instDecidablePredIsSubstitutable : DecidablePred Expr.IsSubstitutable :=
  fun e ↦ decidable_of_iff (e.isSubstitutableBool = true) e.isSubstitutableBool_eq_true_iff

/-- `Expr.renameVar` preserves `Expr.IsSubstitutable`. -/
@[simp] theorem isSubstitutable_renameVar (old new : Nat) (e : Expr) :
    (e.renameVar old new).IsSubstitutable ↔ e.IsSubstitutable := by
  induction e with
  | var x => by_cases h : x = old <;> simp [h]
  | lam y _ _ | lamJ y _ _ => by_cases h : y = old <;> simp [h]
  | ap _ _ _ _ | box _ _ | boxJ _ _ | apJ _ _ _ _ => simp
  | letBox y _ _ _ ih₂ | letBoxJ y _ _ _ ih₂ => by_cases h : y = old <;> simp [h, ih₂]

private theorem isSubstitutable_subst_aux (u : Expr) (x : Nat) (hu : u.IsTerm) :
    ∀ n (e : Expr), e.size = n → e.IsSubstitutable → (e.subst u x).IsSubstitutable := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro e hn he
      subst hn
      by_cases hterm : e.IsTerm
      · exact (hu.subst hterm).isSubstitutable
      · cases e with
        | var _ | box _ => simp at hterm
        | lam _ _ | ap _ _ => exact (hterm (by simpa using he)).elim
        | lamJ _ _ | apJ _ _ => simp at he
        | boxJ _ => simp
        | letBox y t body =>
            simp only [isSubstitutable_letBox] at he
            rw [subst_letBox_eq]
            split_ifs with h₁ h₂
            · exact he
            · simp only [isSubstitutable_letBox]
              exact ih (body.renameVar y _).size (by simp; omega) (body.renameVar y _) rfl
                ((isSubstitutable_renameVar y _ body).mpr he)
            · simp only [isSubstitutable_letBox]
              exact ih body.size (by simp; omega) body rfl he
        | letBoxJ y e₁ body =>
            simp only [isSubstitutable_letBoxJ] at he
            rw [subst_letBoxJ_eq]
            split_ifs with h₁ h₂
            · exact he
            · simp only [isSubstitutable_letBoxJ]
              exact ih (body.renameVar y _).size (by simp; omega) (body.renameVar y _) rfl
                ((isSubstitutable_renameVar y _ body).mpr he)
            · simp only [isSubstitutable_letBoxJ]
              exact ih body.size (by simp; omega) body rfl he

/-- Substituting a proof term into a substitutable expression preserves substitutability. -/
theorem IsSubstitutable.subst {u e : Expr} {x : Nat} (hu : u.IsTerm)
    (he : e.IsSubstitutable) : (e.subst u x).IsSubstitutable :=
  isSubstitutable_subst_aux u x hu e.size e rfl he

/-- Sound existential substitution `e.hereditarySubst x e'` ($\llbracket e / x \rrbracket e'$),
reducing to `[e / x] e'` on proof terms, commuting eliminative `letBox`/`letBoxJ` bindings
outward, substituting `⟨e''⟩` on `boxJ e''`, and internalizing non-eliminative `lamJ`/`apJ`
expressions via `let ⟨x⟩ be ⟨e⟩ in e'`. -/
def hereditarySubst (e : Expr) (x : Nat) (e' : Expr) : Expr :=
  if e.isTermBool then
    e'.subst e x
  else
    match e with
    | .letBox y t e'' =>
        if y ≠ x ∧ y ∉ e'.freeVars then
          .letBox y t (e''.hereditarySubst x e')
        else
          let z := max e''.maxVar (max e'.maxVar x) + 1
          .letBox z t ((e''.renameVar y z).hereditarySubst x e')
    | .letBoxJ y e₁ e'' =>
        if y ≠ x ∧ y ∉ e'.freeVars then
          .letBoxJ y e₁ (e''.hereditarySubst x e')
        else
          let z := max e''.maxVar (max e'.maxVar x) + 1
          .letBoxJ z e₁ ((e''.renameVar y z).hereditarySubst x e')
    | .boxJ e'' => e'.subst (.box e'') x
    | _ => .letBox x (.box e) e'
termination_by e.size

/-- On proof terms `t.IsTerm`, `t.hereditarySubst x e'` reduces to `e'.subst t x`. -/
theorem hereditarySubst_of_isTerm {t : Expr} (ht : t.IsTerm) (x : Nat) (e' : Expr) :
    t.hereditarySubst x e' = e'.subst t x := by
  rw [hereditarySubst.eq_def]; simp [ht]

/-- `hereditarySubst` on `.var y`. -/
@[simp] theorem hereditarySubst_var (y x : Nat) (e' : Expr) :
    (var y).hereditarySubst x e' = e'.subst (var y) x :=
  hereditarySubst_of_isTerm (by simp) x e'
/-- `hereditarySubst` on `.box e₀`. -/
@[simp] theorem hereditarySubst_box (e₀ : Expr) (x : Nat) (e' : Expr) :
    (box e₀).hereditarySubst x e' = e'.subst (box e₀) x :=
  hereditarySubst_of_isTerm (by simp) x e'
/-- `hereditarySubst` on `.boxJ e''` substitutes `.box e''` into `e'`. -/
@[simp] theorem hereditarySubst_boxJ (e'' : Expr) (x : Nat) (e' : Expr) :
    (boxJ e'').hereditarySubst x e' = e'.subst (box e'') x := by
  rw [hereditarySubst.eq_def]; simp
/-- `hereditarySubst` on `.lamJ y e''` internalizes via `.letBox x (.box (.lamJ y e'')) e'`. -/
@[simp] theorem hereditarySubst_lamJ (y : Nat) (e'' : Expr) (x : Nat) (e' : Expr) :
    (lamJ y e'').hereditarySubst x e' = letBox x (box (lamJ y e'')) e' := by
  rw [hereditarySubst.eq_def]; simp
/-- `hereditarySubst` on `.apJ e₁ e₂` internalizes via `.letBox x (.box (.apJ e₁ e₂)) e'`. -/
@[simp] theorem hereditarySubst_apJ (e₁ e₂ : Expr) (x : Nat) (e' : Expr) :
    (apJ e₁ e₂).hereditarySubst x e' = letBox x (box (apJ e₁ e₂)) e' := by
  rw [hereditarySubst.eq_def]; simp
/-- Full unfolding equation of `hereditarySubst` on `.letBox y t e''`. -/
theorem hereditarySubst_letBox_eq (y x : Nat) (t e'' e' : Expr) :
    (letBox y t e'').hereditarySubst x e' =
      if y ≠ x ∧ y ∉ e'.freeVars then letBox y t (e''.hereditarySubst x e')
      else
        let z := max e''.maxVar (max e'.maxVar x) + 1
        letBox z t ((e''.renameVar y z).hereditarySubst x e') := by
  rw [hereditarySubst.eq_def]; simp
/-- Full unfolding equation of `hereditarySubst` on `.letBoxJ y e₁ e''`. -/
theorem hereditarySubst_letBoxJ_eq (y x : Nat) (e₁ e'' e' : Expr) :
    (letBoxJ y e₁ e'').hereditarySubst x e' =
      if y ≠ x ∧ y ∉ e'.freeVars then letBoxJ y e₁ (e''.hereditarySubst x e')
      else
        let z := max e''.maxVar (max e'.maxVar x) + 1
        letBoxJ z e₁ ((e''.renameVar y z).hereditarySubst x e') := by
  rw [hereditarySubst.eq_def]; simp
/-- Capture-free `hereditarySubst` clause on `.letBox y t e''`. -/
@[simp] theorem hereditarySubst_letBox_of_not_mem {y x : Nat} (t e'' e' : Expr) (hyx : y ≠ x)
    (hye' : y ∉ e'.freeVars) :
    (letBox y t e'').hereditarySubst x e' = letBox y t (e''.hereditarySubst x e') := by
  rw [hereditarySubst_letBox_eq]; simp [hyx, hye']
/-- Capture-free `hereditarySubst` clause on `.letBoxJ y e₁ e''`. -/
@[simp] theorem hereditarySubst_letBoxJ_of_not_mem {y x : Nat} (e₁ e'' e' : Expr) (hyx : y ≠ x)
    (hye' : y ∉ e'.freeVars) :
    (letBoxJ y e₁ e'').hereditarySubst x e' = letBoxJ y e₁ (e''.hereditarySubst x e') := by
  rw [hereditarySubst_letBoxJ_eq]; simp [hyx, hye']

end Expr

/-! ### Computational Substitution Theorem (Lemma 5: `sub1` and `sub2`) -/

private theorem shadow_or_unused_congr {P : Type u} {Γ : CompCtx P} {y x : Nat}
    {ψ₁ φ γ : PropForm P} {body : Expr} {m : TypingMode}
    (h₁ : y = x ∨ x ∉ body.freeVars) (hbody : HasType ((y, ψ₁) :: (x, φ) :: Γ) body m γ) :
    HasType ((y, ψ₁) :: Γ) body m γ := by
  refine hbody.congr_ctx fun w hw ↦ ?_
  rcases h₁ with rfl | hxb
  · by_cases hwy : w = y
    · subst hwy; simp
    · simp [hwy]
  · have hwx : w ≠ x := fun hEq ↦ hxb (hEq ▸ hw)
    by_cases hwy : w = y
    · subst hwy; simp
    · simp [hwy, hwx]

private theorem subst_rel_aux {P : Type u} :
    ∀ n {Γ : CompCtx P} {t e : Expr} {x : Nat} {φ γ : PropForm P} {m : TypingMode},
      2 * e.size + (match m with | .rel => 0 | .irr => 1) = n →
      HasType Γ t .rel φ → HasType ((x, φ) :: Γ) e m γ →
      HasType Γ (e.subst t x) m γ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro Γ t e x φ γ m hn ht he
      subst hn
      cases he with
      | hyp hl =>
          rename_i y
          by_cases hyx : y = x
          · subst hyx
            simp only [CompCtx.lookup_cons_self, Option.some.injEq] at hl
            subst hl; simpa using ht
          · simp only [CompCtx.lookup_cons_ne _ _ hyx] at hl
            simpa [hyx] using HasType.hyp hl
      | just hrel =>
          exact .just (ih (2 * e.size + 0) (by dsimp only; omega) rfl ht hrel)
      | impIntro hbody =>
          rename_i y body ψ₁ ψ₂
          rw [Expr.subst_lam_eq]
          split_ifs with h₁ h₂
          · exact .impIntro (shadow_or_unused_congr h₁ hbody)
          · let z := max body.maxVar (max t.maxVar x) + 1
            exact .impIntro (ih (2 * (body.renameVar y z).size + 0) (by simp) rfl
              (ht.weaken_fresh (Expr.not_mem_freeVars_of_maxVar_lt (by omega)))
              ((hbody.renameVar_fresh (by omega)).exchange (by omega)))
          · exact .impIntro (ih (2 * body.size + 0) (by simp) rfl
              (ht.weaken_fresh h₂) (hbody.exchange fun h ↦ h₁ (Or.inl h.symm)))
      | impElim he₁ he₂ =>
          rename_i e₁ e₂ _
          rw [Expr.subst_ap]
          exact .impElim (ih (2 * e₁.size + 0) (by simp; omega) rfl ht he₁)
            (ih (2 * e₂.size + 0) (by simp; omega) rfl ht he₂)
      | exiIntro he₀ =>
          rename_i e₀ _
          rw [Expr.subst_box]
          exact .exiIntro (ih (2 * e₀.size + 1) (by simp; omega) rfl ht he₀)
      | exiElim ht₀ hbody =>
          rename_i y t₀ body ψ
          have ht₀' := ih (2 * t₀.size + 0) (by simp; omega) rfl ht ht₀
          rw [Expr.subst_letBox_eq]
          split_ifs with h₁ h₂
          · exact .exiElim ht₀' (shadow_or_unused_congr h₁ hbody)
          · let z := max body.maxVar (max t.maxVar x) + 1
            exact .exiElim ht₀' (ih (2 * (body.renameVar y z).size + 1) (by simp; omega) rfl
              (ht.weaken_fresh (Expr.not_mem_freeVars_of_maxVar_lt (by omega)))
              ((hbody.renameVar_fresh (by omega)).exchange (by omega)))
          · exact .exiElim ht₀' (ih (2 * body.size + 1) (by simp; omega) rfl
              (ht.weaken_fresh h₂) (hbody.exchange fun h ↦ h₁ (Or.inl h.symm)))
      | impIntroJ hbody =>
          rename_i y body ψ₁ ψ₂
          rw [Expr.subst_lamJ_eq]
          split_ifs with h₁ h₂
          · exact .impIntroJ (shadow_or_unused_congr h₁ hbody)
          · let z := max body.maxVar (max t.maxVar x) + 1
            exact .impIntroJ (ih (2 * (body.renameVar y z).size + 1) (by simp) rfl
              (ht.weaken_fresh (Expr.not_mem_freeVars_of_maxVar_lt (by omega)))
              ((hbody.renameVar_fresh (by omega)).exchange (by omega)))
          · exact .impIntroJ (ih (2 * body.size + 1) (by simp) rfl
              (ht.weaken_fresh h₂) (hbody.exchange fun h ↦ h₁ (Or.inl h.symm)))
      | impElimJ he₁ ht₂ =>
          rename_i e₁ t₂ _
          rw [Expr.subst_apJ]
          exact .impElimJ (ih (2 * e₁.size + 1) (by simp; omega) rfl ht he₁)
            (ih (2 * t₂.size + 0) (by simp; omega) rfl ht ht₂)
      | exiIntroJ he₀ =>
          rename_i e₀ _
          rw [Expr.subst_boxJ]
          exact .exiIntroJ (ih (2 * e₀.size + 1) (by simp) rfl ht he₀)
      | exiElimJ he₁ hbody =>
          rename_i y e₁ body ψ
          have he₁' := ih (2 * e₁.size + 1) (by simp; omega) rfl ht he₁
          rw [Expr.subst_letBoxJ_eq]
          split_ifs with h₁ h₂
          · exact .exiElimJ he₁' (shadow_or_unused_congr h₁ hbody)
          · let z := max body.maxVar (max t.maxVar x) + 1
            exact .exiElimJ he₁' (ih (2 * (body.renameVar y z).size + 1) (by simp; omega) rfl
              (ht.weaken_fresh (Expr.not_mem_freeVars_of_maxVar_lt (by omega)))
              ((hbody.renameVar_fresh (by omega)).exchange (by omega)))
          · exact .exiElimJ he₁' (ih (2 * body.size + 1) (by simp; omega) rfl
              (ht.weaken_fresh h₂) (hbody.exchange fun h ↦ h₁ (Or.inl h.symm)))

/-- Proof-relevant computational substitution (`sub1` for $\star = \mathord{:}$): from
$\Gamma \vdash t : \varphi$ and $\Gamma, x : \varphi \vdash t' : \gamma$ infer
$\Gamma \vdash [t / x] t' : \gamma$. -/
theorem comp_sub1_rel {P : Type u} {Γ : CompCtx P} {t t' : Expr} {x : Nat}
    {φ γ : PropForm P} (ht : HasType Γ t .rel φ) (ht' : HasType ((x, φ) :: Γ) t' .rel γ) :
    HasType Γ (t'.subst t x) .rel γ :=
  subst_rel_aux _ rfl ht ht'

/-- Mixed computational substitution (`sub2`): from $\Gamma \vdash t : \varphi$ and
$\Gamma, x : \varphi \vdash e \therefore \gamma$ infer
$\Gamma \vdash [t / x] e \therefore \gamma$. -/
theorem comp_sub2 {P : Type u} {Γ : CompCtx P} {t e : Expr} {x : Nat}
    {φ γ : PropForm P} (ht : HasType Γ t .rel φ) (he : HasType ((x, φ) :: Γ) e .irr γ) :
    HasType Γ (e.subst t x) .irr γ :=
  subst_rel_aux _ rfl ht he

/-- Variable contraction on `HasType`: from $\Gamma, x : \varphi, y : \varphi \vdash e \star
\gamma$, identifying `y` with `x` via $[x / y] e$ yields
$\Gamma, x : \varphi \vdash [x / y] e \star \gamma$. -/
theorem HasType.contract_var {P : Type u} {Γ : CompCtx P} {e : Expr} {m : TypingMode}
    {φ γ : PropForm P} {x y : Nat}
    (ht : HasType ((y, φ) :: (x, φ) :: Γ) e m γ) :
    HasType ((x, φ) :: Γ) (e.subst (.var x) y) m γ :=
  subst_rel_aux _ rfl (.hyp (CompCtx.lookup_cons_self Γ x φ)) ht

private theorem comp_sub1_irr_aux {P : Type u} :
    ∀ n {Γ : CompCtx P} {e e' : Expr} {x : Nat} {φ γ : PropForm P},
      e.size = n → HasType Γ e .irr φ → HasType ((x, φ) :: Γ) e' .irr γ →
      HasType Γ (e.hereditarySubst x e') .irr γ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro Γ e e' x φ γ hn he he'
      subst hn
      by_cases hterm : e.IsTerm
      · rw [Expr.hereditarySubst_of_isTerm hterm]
        exact comp_sub2 (he.rel_of_irr_isTerm hterm) he'
      · cases he with
        | just hrel => exact (hterm hrel.isTerm_of_rel).elim
        | exiElim ht he'' =>
            rename_i y t e'' ψ
            rw [Expr.hereditarySubst.eq_def]
            simp only [Expr.isTermBool_letBox, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hcond
            · exact .exiElim ht (ih e''.size (by simp; omega) rfl he''
                ((he'.weaken_fresh hcond.2).exchange hcond.1.symm))
            · let z := max e''.maxVar (max e'.maxVar x) + 1
              exact .exiElim ht (ih (e''.renameVar y z).size (by simp; omega) rfl
                (he''.renameVar_fresh (by omega))
                ((he'.weaken_fresh (Expr.not_mem_freeVars_of_maxVar_lt (by omega))).exchange
                  (by omega)))
        | exiElimJ he₁ he'' =>
            rename_i y e₁ e'' ψ
            rw [Expr.hereditarySubst.eq_def]
            simp only [Expr.isTermBool_letBoxJ, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hcond
            · exact .exiElimJ he₁ (ih e''.size (by simp; omega) rfl he''
                ((he'.weaken_fresh hcond.2).exchange hcond.1.symm))
            · let z := max e''.maxVar (max e'.maxVar x) + 1
              exact .exiElimJ he₁ (ih (e''.renameVar y z).size (by simp; omega) rfl
                (he''.renameVar_fresh (by omega))
                ((he'.weaken_fresh (Expr.not_mem_freeVars_of_maxVar_lt (by omega))).exchange
                  (by omega)))
        | exiIntroJ he'' =>
            rw [Expr.hereditarySubst_boxJ]
            exact comp_sub2 (.exiIntro he'') he'
        | impIntroJ he'' =>
            rw [Expr.hereditarySubst_lamJ]
            exact .exiElim (.exiIntro (.impIntroJ he'')) he'
        | impElimJ he₁ ht₂ =>
            rw [Expr.hereditarySubst_apJ]
            exact .exiElim (.exiIntro (.impElimJ he₁ ht₂)) he'

/-- Uniform computational substitution (`sub1`): from $\Gamma \vdash e \star \varphi$ and
$\Gamma, x : \varphi \vdash e' \star \gamma$ infer
$\Gamma \vdash \llbracket e / x \rrbracket e' \star \gamma$ for both modes
$\star \in \{:, \therefore\}$. -/
theorem comp_sub1 {P : Type u} {Γ : CompCtx P} {e e' : Expr} {x : Nat} {m : TypingMode}
    {φ γ : PropForm P} (he : HasType Γ e m φ) (he' : HasType ((x, φ) :: Γ) e' m γ) :
    HasType Γ (e.hereditarySubst x e') m γ := by
  cases m with
  | rel =>
      rw [Expr.hereditarySubst_of_isTerm he.isTerm_of_rel]
      exact comp_sub1_rel he he'
  | irr => exact comp_sub1_irr_aux e.size rfl he he'

/-! ### Verbatim Six-Clause Hereditary Substitution and Counterexamples -/

/-- Verbatim transcription of the six-clause recursive formula for
$\llbracket e / x \rrbracket e'$, wrapping recursive calls in `.box`, `.lamJ`, and `.apJ` on
Clauses 4–6. -/
def Expr.paperHereditarySubst (e : Expr) (x : Nat) (e' : Expr) : Expr :=
  if e.isTermBool then
    e'.subst e x
  else
    match e with
    | .letBox y t e'' =>
        if y ≠ x ∧ y ∉ e'.freeVars then
          .letBox y t (e''.paperHereditarySubst x e')
        else
          let z := max e''.maxVar (max e'.maxVar x) + 1
          .letBox z t ((e''.renameVar y z).paperHereditarySubst x e')
    | .letBoxJ y e₃ e'' =>
        if y ≠ x ∧ y ∉ e'.freeVars then
          .letBoxJ y e₃ (e''.paperHereditarySubst x e')
        else
          let z := max e''.maxVar (max e'.maxVar x) + 1
          .letBoxJ z e₃ ((e''.renameVar y z).paperHereditarySubst x e')
    | .boxJ e'' => .box (e''.paperHereditarySubst x e')
    | .lamJ y e'' => .lamJ y (e''.paperHereditarySubst x e')
    | .apJ e'' t => .apJ (e''.paperHereditarySubst x e') t
    | .var _ | .lam _ _ | .ap _ _ | .box _ => e'.subst e x
termination_by e.size

/-- Counterexample to Clause 4 of `Expr.paperHereditarySubst`: for `e = .boxJ (.var 0)` of type
$\triangle p$ and `e' = .ap (.var 1) (.var 2)` of type $q$, `e.paperHereditarySubst 2 e'`
evaluates to `.box (.ap (.var 1) (.var 0))` which is not typable at `.atom q`. -/
theorem paperHereditarySubst_counterexample_boxJ {P : Type u} (p q : P) :
    let Γ : CompCtx P := [(0, .atom p), (1, .imp (.exi (.atom p)) (.atom q))]
    let e : Expr := .boxJ (.var 0)
    let e' : Expr := .ap (.var 1) (.var 2)
    HasType Γ e .irr (.exi (.atom p)) ∧
      HasType ((2, .exi (.atom p)) :: Γ) e' .irr (.atom q) ∧
      ¬ HasType Γ (e.paperHereditarySubst 2 e') .irr (.atom q) := by
  dsimp only
  refine ⟨.exiIntroJ (.just (.hyp rfl)),
    .just (.impElim (φ := .exi (.atom p)) (.hyp rfl) (.hyp rfl)), ?_⟩
  have heval : (Expr.boxJ (.var 0)).paperHereditarySubst 2 (.ap (.var 1) (.var 2)) =
      .box (.ap (.var 1) (.var 0)) := by
    rw [Expr.paperHereditarySubst.eq_def]; simp [Expr.paperHereditarySubst.eq_def]
  rw [heval]
  intro hbad
  have hrel := hbad.rel_of_irr_isTerm (by simp)
  cases hrel

/-- Closed counterexample to Clause 5 of `Expr.paperHereditarySubst` in the empty context `[]`:
substituting `e = .lamJ 0 (.letBox 1 (.var 0) (.var 1))` ($\cdot \vdash e \therefore
\triangle p \to p$) into `e' = .lam 2 (.ap (.var 2) (.var 3))` produces an ill-typed expression
at $((\triangle p \to p) \to q) \to q$. -/
theorem paperHereditarySubst_counterexample_closed_lamJ {P : Type u} (p q : P) :
    let φ : PropForm P := .imp (.exi (.atom p)) (.atom p)
    let γ : PropForm P := .imp (.imp φ (.atom q)) (.atom q)
    let e : Expr := .lamJ 0 (.letBox 1 (.var 0) (.var 1))
    let e' : Expr := .lam 2 (.ap (.var 2) (.var 3))
    HasType ([] : CompCtx P) e .irr φ ∧
      HasType [(3, φ)] e' .irr γ ∧
      ¬ HasType ([] : CompCtx P) (e.paperHereditarySubst 3 e') .irr γ := by
  dsimp only
  refine ⟨.impIntroJ (.exiElim (φ := .atom p) (.hyp rfl) (.just (.hyp rfl))),
    .just (.impIntro (.impElim (φ := .imp (.exi (.atom p)) (.atom p)) (.hyp rfl) (.hyp rfl))),
    ?_⟩
  have heval :
      (Expr.lamJ 0 (.letBox 1 (.var 0) (.var 1))).paperHereditarySubst 3
        (.lam 2 (.ap (.var 2) (.var 3))) =
      .lamJ 0 (.letBox 1 (.var 0) (.lam 2 (.ap (.var 2) (.var 1)))) := by
    rw [Expr.paperHereditarySubst.eq_def]
    simp only [Expr.isTermBool_lamJ, Bool.false_eq_true, ↓reduceIte]
    rw [Expr.paperHereditarySubst.eq_def]
    have hcond : 1 ≠ 3 ∧ 1 ∉ (Expr.lam 2 (.ap (.var 2) (.var 3))).freeVars := by simp
    simp only [Expr.isTermBool_letBox, Bool.false_eq_true, ↓reduceIte, hcond]
    rw [Expr.paperHereditarySubst.eq_def]
    simp
  rw [heval]
  intro hbad
  cases hbad with
  | just hrel => exact Expr.not_isTerm_lamJ _ _ hrel.isTerm_of_rel
  | impIntroJ hbody =>
      cases hbody with
      | just hrel => exact Expr.not_isTerm_letBox _ _ _ hrel.isTerm_of_rel
      | exiElim hvar _ =>
          cases hvar with
          | hyp hl => simp [CompCtx.lookup_def] at hl

/-- Closed counterexample to Clause 6 of `Expr.paperHereditarySubst` in the empty context `[]`:
substituting `e = .apJ (.lamJ 0 (.boxJ (.var 0))) (.lam 1 (.var 1))`
($\cdot \vdash e \therefore \triangle(p \to p)$) into
`e' = .letBox 2 (.var 3) (.var 2)` ($3 : \triangle(p \to p) \vdash e' \therefore p \to p$)
produces an ill-typed expression at $p \to p$. -/
theorem paperHereditarySubst_counterexample_closed_apJ {P : Type u} (p : P) :
    let ψ : PropForm P := .imp (.atom p) (.atom p)
    let e : Expr := .apJ (.lamJ 0 (.boxJ (.var 0))) (.lam 1 (.var 1))
    let e' : Expr := .letBox 2 (.var 3) (.var 2)
    HasType ([] : CompCtx P) e .irr (.exi ψ) ∧
      HasType [(3, .exi ψ)] e' .irr ψ ∧
      ¬ HasType ([] : CompCtx P) (e.paperHereditarySubst 3 e') .irr ψ := by
  dsimp only
  refine ⟨.impElimJ (.impIntroJ (.exiIntroJ (.just (.hyp rfl)))) (.impIntro (.hyp rfl)),
    .exiElim (.hyp rfl) (.just (.hyp rfl)), ?_⟩
  have heval :
      (Expr.apJ (.lamJ 0 (.boxJ (.var 0))) (.lam 1 (.var 1))).paperHereditarySubst 3
        (.letBox 2 (.var 3) (.var 2)) =
      .apJ (.lamJ 0 (.box (.letBox 2 (.var 0) (.var 2)))) (.lam 1 (.var 1)) := by
    rw [Expr.paperHereditarySubst.eq_def]
    simp only [Expr.isTermBool_apJ, Bool.false_eq_true, ↓reduceIte]
    rw [Expr.paperHereditarySubst.eq_def]
    simp only [Expr.isTermBool_lamJ, Bool.false_eq_true, ↓reduceIte]
    rw [Expr.paperHereditarySubst.eq_def]
    simp only [Expr.isTermBool_boxJ, Bool.false_eq_true, ↓reduceIte]
    rw [Expr.paperHereditarySubst.eq_def]
    simp
  rw [heval]
  intro hbad
  cases hbad with
  | just hrel => exact Expr.not_isTerm_apJ _ _ hrel.isTerm_of_rel
  | impElimJ hfun _ =>
      cases hfun with
      | just hrel => exact Expr.not_isTerm_lamJ _ _ hrel.isTerm_of_rel
      | impIntroJ hbody =>
          have hrel := hbody.rel_of_irr_isTerm (by simp)
          cases hrel

end Papers.arxiv_2405_14481
