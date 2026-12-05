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

public import PaperLib.Logic.Intuitionistic.LaxLogic
public import Papers.arxiv_2405_14481.LogicalSystem

/-!
# Local Reduction/Expansion Metarules, Modal Equivalences, and Relation to Lax Logic

Formalization of the local reduction and expansion metarules on derivation trees, the modal and
implicational equivalences for proof-irrelevant existence, and the bidirectional correspondence
with Pfenning and Davies's judgmental lax logic from Ivo Pezlar, *A logic of judgmental existence
and its relation to proof irrelevance* (`arXiv:2405.14481v1`), verified under standard Lean
axioms.

We formalize local $\beta$-reduction (`LogicalDerivRed`) and $\eta$-expansion (`LogicalDerivExp`)
on natural deduction derivation trees (`LogicalDeriv`), all modal-implicational equivalences and
distributivity/idempotence laws for $\triangle$ and $\twoheadrightarrow$, the three Fairtlough–
Mendler lax modality laws for $\triangle$, the `j`-free fragment $\vdash_E$ (`FragmentEDerives`),
mutual syntactic translations (`toLax`, `ofLax`, `PropForm.equivLaxFormula`) establishing exact
deductive equivalence between $\vdash_E$ and `LaxLogic.Derives`, the extension $\vdash_{E+R}$
(`FragmentERDerives`) deriving all four proof-irrelevant rules ($\to\mathrm{Ij}$,
$\to\mathrm{Ej}$, $\triangle\mathrm{Ij}$, $\triangle\mathrm{Ej}$) to match `LogicalDerives`, and
the unprovability of $\to\mathrm{Ij}$ (and rule $\mathrm{R}$) in $\vdash_E$ alone.

## Main declarations

- `LogicalDeriv.reduceExi`, `LogicalDerivRed`, `LogicalDeriv.expandExi`, `LogicalDeriv.expandImp`,
  `LogicalDeriv.expandExiImp`, `LogicalDerivExp`: local reduction and expansion operations and
  relations on `LogicalDeriv`.
- `prop1_imp_justTrue_iff`, `exi_imp_true_iff_imp_exi_true`, `imp_true_to_imp_exi_true`,
  `not_imp_exi_true_to_imp_true`, `prop2_imp_exi_iff_exi_imp_exi`,
  `prop3_imp_exi_true_iff_exi_imp_justTrue`, `prop4_imp_justTrue_iff_exi_imp_justTrue`,
  `prop5_exi_distrib_imp`, `prop6_exi_idem`: equivalences between proof-irrelevant implications
  and modal implications, modal distribution over implication, and modal idempotence.
- `prop7_lax_return`, `prop7_lax_join`, `prop7_lax_fmap`, `prop7_exi_is_lax_modality`:
  verification of the three lax modality axioms for $\triangle$.
- `FragmentEDerives`, `PropForm.toLax`, `PropForm.ofLax`, `PropForm.equivLaxFormula`,
  `prop8_lax_correctness`, `prop9_lax_completeness`, `fragmentE_iff_laxDerives`: the `j`-free
  fragment $\vdash_E$ and its deductive equivalence with Pfenning–Davies lax logic.
- `FragmentERDerives`, `FragmentEDerives.impElimJ`, `FragmentEDerives.exiIntroJ`,
  `FragmentEDerives.exiElimJ`, `FragmentERDerives.impIntroJ`,
  `prop10_fragmentER_iff_logicalDerives`, `not_fragmentEDerives_impIntroJ`,
  `not_fragmentEDerives_ruleR`: derivability of proof-irrelevant rules with $\mathrm{R}$, full
  equivalence $\vdash_{E+R} \iff \vdash$, and independence of $\to\mathrm{Ij}$ over $\vdash_E$.

## Source correspondence

- `main.tex`, Section 2.3 (lines 464–599):
  `LogicalDeriv.reduceExi`, `LogicalDerivRed`, `LogicalDeriv.expandExi`,
  `LogicalDeriv.expandImp`, `LogicalDeriv.expandExiImp`, `LogicalDerivExp`.
- `main.tex`, Section 2.3, Proposition 1 and notes
  (lines 603–668): `prop1_imp_justTrue_iff`, `exi_true_iff_justTrue`,
  `exi_imp_true_iff_imp_exi_true`, `imp_true_to_imp_exi_true`, `not_imp_exi_true_to_imp_true`.
- `main.tex`, Section 2.3, Propositions 2–6 (lines 671–897):
  `prop2_imp_exi_iff_exi_imp_exi`, `prop3_imp_exi_true_iff_exi_imp_justTrue`,
  `prop4_imp_justTrue_iff_exi_imp_justTrue`, `prop5_exi_distrib_imp`, `prop6_exi_idem`.
- `main.tex`, Section 5.2, Proposition 7 (lines 1699–1788):
  `prop7_lax_return`, `prop7_lax_join`, `prop7_lax_fmap`, `prop7_exi_is_lax_modality`.
- `main.tex`, Section 5.2, Propositions 8–9 (lines 1792–1825):
  `FragmentEDerives`, `PropForm.toLax`, `LogicalCtx.toLax`, `JudgmentKind.toLax`,
  `PropForm.ofLax`, `LogicalCtx.ofLax`, `JudgmentKind.ofLax`, `PropForm.equivLaxFormula`,
  `prop8_lax_correctness`, `prop8_lax_correctness_true`, `prop8_lax_correctness_justTrue`,
  `prop9_lax_completeness`, `prop9_lax_completeness_true`, `prop9_lax_completeness_lax`,
  `fragmentE_iff_laxDerives`.
- `main.tex`, Section 2.1 comments (lines 275–280) and
  Section 5.2, Proposition 10 (lines 1827–1914): `FragmentEDerives.impElimJ`,
  `FragmentEDerives.exiIntroJ`, `FragmentEDerives.exiElimJ`, `FragmentERDerives`,
  `FragmentERDerives.impIntroJ`, `FragmentERDerives.impElimJ`, `FragmentERDerives.exiIntroJ`,
  `FragmentERDerives.exiElimJ`, `prop10_fragmentER_iff_logicalDerives`,
  `not_fragmentEDerives_impIntroJ`, `not_fragmentEDerives_ruleR`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14481

universe u

/-! ### 1. Local Reduction and Expansion Metarules on Derivation Trees -/

namespace LogicalDeriv

variable {P : Type u}

/-- Local reduction contractum for an existence-modality detour (`△I⋆` followed by `△E⋆`),
substituting `d` into `d'` via `LogicalDeriv.sub1`. -/
noncomputable def reduceExi {Γ : LogicalCtx P} {φ γ : PropForm P}
    (d : LogicalDeriv Γ φ .justTrueJ) (d' : LogicalDeriv (φ :: Γ) γ .justTrueJ) :
    LogicalDeriv Γ γ .justTrueJ :=
  d.sub1 d'

/-- Unapplied definitional equality for `LogicalDeriv.reduceExi`. -/
theorem reduceExi_def {Γ : LogicalCtx P} {φ γ : PropForm P} :
    (@reduceExi P Γ φ γ) = fun d d' ↦ d.sub1 d' := by rfl

@[simp, grind =] theorem reduceExi_apply {Γ : LogicalCtx P} {φ γ : PropForm P}
    (d : LogicalDeriv Γ φ .justTrueJ) (d' : LogicalDeriv (φ :: Γ) γ .justTrueJ) :
    reduceExi d d' = d.sub1 d' := by rfl

/-- Local $\eta$-expansion of a derivation of $\triangle \varphi\;k$ via `exiElim` and
`exiIntro`. -/
def expandExi {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (.exi φ) k) : LogicalDeriv Γ (.exi φ) k :=
  .exiIntro (.exiElim d (.just .hypHead))

/-- Unapplied definitional equality for `LogicalDeriv.expandExi`. -/
theorem expandExi_def {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind} :
    (@expandExi P Γ φ k) = fun d ↦ .exiIntro (.exiElim d (.just .hypHead)) := by rfl

@[simp, grind =] theorem expandExi_apply {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (.exi φ) k) :
    d.expandExi = .exiIntro (.exiElim d (.just .hypHead)) := by rfl

/-- Local $\eta$-expansion of a derivation of $\varphi \to \psi\;k$ via weakening, `impElim`, and
`impIntro`. -/
def expandImp {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (.imp φ ψ) k) : LogicalDeriv Γ (.imp φ ψ) k :=
  .impIntro (.impElim (d.weaken φ) .hypHead)

/-- Unapplied definitional equality for `LogicalDeriv.expandImp`. -/
theorem expandImp_def {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind} :
    (@expandImp P Γ φ ψ k) = fun d ↦ .impIntro (.impElim (d.weaken φ) .hypHead) := by rfl

@[simp, grind =] theorem expandImp_apply {Γ : LogicalCtx P} {φ ψ : PropForm P}
    {k : JudgmentKind} (d : LogicalDeriv Γ (.imp φ ψ) k) :
    d.expandImp = .impIntro (.impElim (d.weaken φ) .hypHead) := by rfl

/-- Local $\eta$-expansion of a derivation of existential implication
$\varphi \twoheadrightarrow \psi\;k$ via weakening, `exiImpElim`, and `exiImpIntro`. -/
def expandExiImp {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (φ.exiImp ψ) k) : LogicalDeriv Γ (φ.exiImp ψ) k :=
  .exiImpIntro (.exiImpElim (d.weaken φ) .hypHead)

/-- Unapplied definitional equality for `LogicalDeriv.expandExiImp`. -/
theorem expandExiImp_def {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind} :
    (@expandExiImp P Γ φ ψ k) = fun d ↦ .exiImpIntro (.exiImpElim (d.weaken φ) .hypHead) := by
  rfl

@[simp, grind =] theorem expandExiImp_apply {Γ : LogicalCtx P} {φ ψ : PropForm P}
    {k : JudgmentKind} (d : LogicalDeriv Γ (φ.exiImp ψ) k) :
    d.expandExiImp = .exiImpIntro (.exiImpElim (d.weaken φ) .hypHead) := by rfl

end LogicalDeriv

/-- Local $\beta$-reduction relation $\Rightarrow_R$ on natural deduction derivation trees
`LogicalDeriv`, contracting introduction-followed-by-elimination detours for $\triangle$, $\to$,
and $\twoheadrightarrow$. -/
inductive LogicalDerivRed {P : Type u} :
    {Γ : LogicalCtx P} → {χ : PropForm P} → {k : JudgmentKind} →
      LogicalDeriv Γ χ k → LogicalDeriv Γ χ k → Prop
  /-- Local reduction for $\triangle \varphi\;k'$: `exiElim (exiIntro d) d'` reduces to
  `d.sub1 d'`. -/
  | exiBeta {Γ : LogicalCtx P} {φ γ : PropForm P} (k' : JudgmentKind)
      (d : LogicalDeriv Γ φ .justTrueJ) (d' : LogicalDeriv (φ :: Γ) γ .justTrueJ) :
      LogicalDerivRed (.exiElim (.exiIntro (k := k') d) d') (d.sub1 d')
  /-- Local reduction for $\varphi \to \psi\;\textit{true}$: `impElim (impIntro d) d'` reduces to
  `d'.sub1 d`. -/
  | impBetaTrue {Γ : LogicalCtx P} {φ ψ : PropForm P}
      (d : LogicalDeriv (φ :: Γ) ψ .trueJ) (d' : LogicalDeriv Γ φ .trueJ) :
      LogicalDerivRed (.impElim (.impIntro d) d') (d'.sub1 d)
  /-- Local reduction for $\varphi \to \psi\;\textit{just true}$: `impElim (impIntro d) d'`
  reduces to `d'.sub2 d`. -/
  | impBetaJust {Γ : LogicalCtx P} {φ ψ : PropForm P}
      (d : LogicalDeriv (φ :: Γ) ψ .justTrueJ) (d' : LogicalDeriv Γ φ .trueJ) :
      LogicalDerivRed (.impElim (.impIntro d) d') (d'.sub2 d)
  /-- Derived local reduction for $\varphi \twoheadrightarrow \psi\;k'$:
  `exiImpElim (exiImpIntro d) d'` reduces to `d'.sub2 d`. -/
  | exiImpBeta {Γ : LogicalCtx P} {φ ψ : PropForm P} (k' : JudgmentKind)
      (d : LogicalDeriv (φ :: Γ) ψ .justTrueJ) (d' : LogicalDeriv Γ φ .trueJ) :
      LogicalDerivRed (.exiImpElim (.exiImpIntro (k := k') d) d') (d'.sub2 d)

/-- Local $\eta$-expansion relation $\Rightarrow_E$ on natural deduction derivation trees
`LogicalDeriv` for $\triangle$, $\to$, and $\twoheadrightarrow$. -/
inductive LogicalDerivExp {P : Type u} :
    {Γ : LogicalCtx P} → {χ : PropForm P} → {k : JudgmentKind} →
      LogicalDeriv Γ χ k → LogicalDeriv Γ χ k → Prop
  /-- Local expansion of any derivation of $\triangle \varphi\;k$. -/
  | exiEta {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
      (d : LogicalDeriv Γ (.exi φ) k) : LogicalDerivExp d d.expandExi
  /-- Local expansion of any derivation of $\varphi \to \psi\;k$. -/
  | impEta {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind}
      (d : LogicalDeriv Γ (.imp φ ψ) k) : LogicalDerivExp d d.expandImp
  /-- Local expansion of any derivation of $\varphi \twoheadrightarrow \psi\;k$. -/
  | exiImpEta {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind}
      (d : LogicalDeriv Γ (φ.exiImp ψ) k) : LogicalDerivExp d d.expandExiImp

namespace LogicalDerivExp

variable {P : Type u}

/-- Every derivation of $\triangle \varphi\;k$ admits a well-typed local $\eta$-expansion. -/
theorem exists_of_exi {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (.exi φ) k) : ∃ d', LogicalDerivExp d d' :=
  ⟨d.expandExi, .exiEta d⟩

/-- Every derivation of $\varphi \to \psi\;k$ admits a well-typed local $\eta$-expansion. -/
theorem exists_of_imp {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (.imp φ ψ) k) : ∃ d', LogicalDerivExp d d' :=
  ⟨d.expandImp, .impEta d⟩

/-- Every derivation of $\varphi \twoheadrightarrow \psi\;k$ admits a well-typed local
$\eta$-expansion. -/
theorem exists_of_exiImp {Γ : LogicalCtx P} {φ ψ : PropForm P} {k : JudgmentKind}
    (d : LogicalDeriv Γ (φ.exiImp ψ) k) : ∃ d', LogicalDerivExp d d' :=
  ⟨d.expandExiImp, .exiImpEta d⟩

end LogicalDerivExp

/-! ### 2. Modal-Implicational Equivalences, Distributivity, and Idempotence -/

section ModalPropositions
variable {P : Type u}

/-- Equivalence between proof-irrelevant implication and proof-relevant existential implication:
$\Gamma \vdash \varphi \to \psi\;\textit{just true} \iff
\Gamma \vdash \varphi \to \triangle \psi\;\textit{true}$. -/
theorem prop1_imp_justTrue_iff (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.imp φ ψ) .justTrueJ ↔ LogicalDerives Γ (.imp φ (.exi ψ)) .trueJ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact LogicalDerives.exiImpIntro
      (LogicalDerives.impElim (logical_weakening h) LogicalDerives.hyp_head)
  · exact LogicalDerives.impIntro
      (LogicalDerives.exiImpElim (logical_weakening h) LogicalDerives.hyp_head)

/-- Internalization equivalence between $\triangle \chi\;\textit{true}$ and
$\chi\;\textit{just true}$. -/
theorem exi_true_iff_justTrue (Γ : LogicalCtx P) (χ : PropForm P) :
    LogicalDerives Γ (.exi χ) .trueJ ↔ LogicalDerives Γ χ .justTrueJ :=
  ⟨fun h ↦ LogicalDerives.exiElim h (LogicalDerives.just LogicalDerives.hyp_head),
    LogicalDerives.exiIntro⟩

/-- Proof-relevant reformulation of proof-irrelevant implication:
$\Gamma \vdash \triangle(\varphi \to \psi)\;\textit{true} \iff
\Gamma \vdash \varphi \to \triangle \psi\;\textit{true}$. -/
theorem exi_imp_true_iff_imp_exi_true (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.exi (.imp φ ψ)) .trueJ ↔ LogicalDerives Γ (.imp φ (.exi ψ)) .trueJ :=
  (exi_true_iff_justTrue Γ (.imp φ ψ)).trans (prop1_imp_justTrue_iff Γ φ ψ)

/-- Proof-relevant implication $\Gamma \vdash \varphi \to \psi\;\textit{true}$ entails
$\Gamma \vdash \varphi \to \triangle \psi\;\textit{true}$. -/
theorem imp_true_to_imp_exi_true {Γ : LogicalCtx P} {φ ψ : PropForm P}
    (h : LogicalDerives Γ (.imp φ ψ) .trueJ) : LogicalDerives Γ (.imp φ (.exi ψ)) .trueJ :=
  .impIntro (.exiIntro (.just (.impElim (logical_weakening h) .hyp_head)))

/-- The converse of `imp_true_to_imp_exi_true` fails: $\cdot \vdash \triangle p \to
\triangle p\;\textit{true}$ holds whereas $\cdot \nvdash \triangle p \to p\;\textit{true}$. -/
theorem not_imp_exi_true_to_imp_true (p : P) :
    LogicalDerives ([] : LogicalCtx P) (.imp (.exi (.atom p)) (.exi (.atom p))) .trueJ ∧
      ¬ LogicalDerives ([] : LogicalCtx P) (.imp (.exi (.atom p)) (.atom p)) .trueJ :=
  ⟨.impIntro .hyp_head, not_logicalDerives_exi_imp_self p⟩

/-- Lifting the antecedent under $\triangle$ when the consequent is modal:
$\Gamma \vdash \varphi \to \triangle \psi\;\textit{true} \iff
\Gamma \vdash \triangle \varphi \to \triangle \psi\;\textit{true}$. -/
theorem prop2_imp_exi_iff_exi_imp_exi (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.imp φ (.exi ψ)) .trueJ ↔
      LogicalDerives Γ (.imp (.exi φ) (.exi ψ)) .trueJ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : LogicalDerives (φ :: Γ) (.exi ψ) .trueJ :=
      .impElim (logical_weakening h) .hyp_head
    have h₂ : LogicalDerives (φ :: Γ) ψ .justTrueJ :=
      .exiElim h₁ (.just .hyp_head)
    have h₃ : LogicalDerives (.exi φ :: Γ) ψ .justTrueJ :=
      .exiElim .hyp_head (logical_exchange (logical_weakening h₂))
    exact .impIntro (.exiIntro h₃)
  · exact .impIntro (.impElim (logical_weakening h) (.exiIntro (.just .hyp_head)))

/-- Equivalence between proof-relevant existential implication and proof-irrelevant implication
from $\triangle \varphi$:
$\Gamma \vdash \varphi \to \triangle \psi\;\textit{true} \iff
\Gamma \vdash \triangle \varphi \to \psi\;\textit{just true}$. -/
theorem prop3_imp_exi_true_iff_exi_imp_justTrue (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.imp φ (.exi ψ)) .trueJ ↔
      LogicalDerives Γ (.imp (.exi φ) ψ) .justTrueJ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : LogicalDerives (φ :: Γ) ψ .justTrueJ :=
      LogicalDerives.exiImpElim (logical_weakening h) LogicalDerives.hyp_head
    have h₂ : LogicalDerives (.exi φ :: Γ) ψ .justTrueJ :=
      .exiElim .hyp_head (logical_exchange (logical_weakening h₁))
    exact .impIntro h₂
  · refine LogicalDerives.exiImpIntro ?_
    exact .impElim (logical_weakening h) (.exiIntro (.just .hyp_head))

/-- Equivalence of $\varphi \to \psi\;\textit{just true}$ and
$\triangle \varphi \to \psi\;\textit{just true}$. -/
theorem prop4_imp_justTrue_iff_exi_imp_justTrue (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.imp φ ψ) .justTrueJ ↔
      LogicalDerives Γ (.imp (.exi φ) ψ) .justTrueJ :=
  (prop1_imp_justTrue_iff Γ φ ψ).trans (prop3_imp_exi_true_iff_exi_imp_justTrue Γ φ ψ)

/-- Distributivity of $\triangle$ over $\to$: if
$\Gamma \vdash \triangle(\varphi \to \psi)\;\textit{true}$, then
$\Gamma \vdash \triangle \varphi \to \triangle \psi\;\textit{true}$. -/
theorem prop5_exi_distrib_imp {Γ : LogicalCtx P} {φ ψ : PropForm P}
    (h : LogicalDerives Γ (.exi (.imp φ ψ)) .trueJ) :
    LogicalDerives Γ (.imp (.exi φ) (.exi ψ)) .trueJ := by
  have hstep : LogicalDerives (.imp φ ψ :: φ :: Γ) ψ .justTrueJ :=
    .just (.impElim .hyp_head (logical_weakening .hyp_head))
  have hφ : LogicalDerives (φ :: Γ) ψ .justTrueJ :=
    .exiElim (logical_weakening h) hstep
  have hex : LogicalDerives (.exi φ :: Γ) ψ .justTrueJ :=
    .exiElim .hyp_head (logical_exchange (logical_weakening hφ))
  exact .impIntro (.exiIntro hex)

/-- Idempotence (join) law for propositional existence:
$\Gamma \vdash \triangle \triangle \varphi \to \triangle \varphi\;\textit{true}$. -/
theorem prop6_exi_idem (Γ : LogicalCtx P) (φ : PropForm P) :
    LogicalDerives Γ (.imp (.exi (.exi φ)) (.exi φ)) .trueJ := by
  have h₁ : LogicalDerives (.exi φ :: Γ) φ .justTrueJ :=
    .exiElim .hyp_head (logical_exchange (logical_weakening (.just .hyp_head)))
  have h₂ : LogicalDerives (.exi (.exi φ) :: Γ) φ .justTrueJ :=
    .exiElim .hyp_head (logical_exchange (logical_weakening h₁))
  exact .impIntro (.exiIntro h₂)

/-! ### 3. Lax Modality Axioms for $\triangle$ -/

/-- Lax modality return law ($\mathrm{i}$):
$\Gamma \vdash \varphi \to \triangle \varphi\;\textit{true}$. -/
theorem prop7_lax_return (Γ : LogicalCtx P) (φ : PropForm P) :
    LogicalDerives Γ (.imp φ (.exi φ)) .trueJ :=
  .impIntro (.exiIntro (.just .hyp_head))

/-- Lax modality multiplication law ($\mathrm{ii}$):
$\Gamma \vdash \triangle \triangle \varphi \to \triangle \varphi\;\textit{true}$. -/
theorem prop7_lax_join (Γ : LogicalCtx P) (φ : PropForm P) :
    LogicalDerives Γ (.imp (.exi (.exi φ)) (.exi φ)) .trueJ :=
  prop6_exi_idem Γ φ

/-- Lax modality functoriality (strength) law ($\mathrm{iii}$):
$\Gamma \vdash (\varphi \to \psi) \to \triangle \varphi \to \triangle \psi\;\textit{true}$. -/
theorem prop7_lax_fmap (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.imp (.imp φ ψ) (.imp (.exi φ) (.exi ψ))) .trueJ := by
  have h₁ : LogicalDerives (φ :: .imp φ ψ :: Γ) ψ .justTrueJ :=
    .just (.impElim (logical_weakening .hyp_head) .hyp_head)
  have h₂ : LogicalDerives (φ :: .imp φ ψ :: .exi φ :: Γ) ψ .justTrueJ :=
    .mono (fun χ hχ ↦ by
      simp only [List.mem_cons] at hχ ⊢
      rcases hχ with rfl | rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hm))) h₁
  have h₃ : LogicalDerives (.imp φ ψ :: .exi φ :: Γ) ψ .justTrueJ :=
    .exiElim (logical_weakening .hyp_head) h₂
  exact .impIntro (.impIntro (.exiIntro (logical_exchange h₃)))

/-- Conjunction of all three Fairtlough–Mendler lax modality axioms for $\triangle$. -/
theorem prop7_exi_is_lax_modality (Γ : LogicalCtx P) (φ ψ : PropForm P) :
    LogicalDerives Γ (.imp φ (.exi φ)) .trueJ ∧
      LogicalDerives Γ (.imp (.exi (.exi φ)) (.exi φ)) .trueJ ∧
      LogicalDerives Γ (.imp (.imp φ ψ) (.imp (.exi φ) (.exi ψ))) .trueJ :=
  ⟨prop7_lax_return Γ φ, prop7_lax_join Γ φ, prop7_lax_fmap Γ φ ψ⟩

end ModalPropositions

/-! ### 4. The `j`-Free Fragment $\vdash_E$ and Translation to Pfenning–Davies Lax Logic -/

/-- The `j`-free fragment $\Gamma \vdash_E \varphi\;k$, omitting the proof-irrelevant introduction
and elimination rules $\to\mathrm{Ij}$, $\to\mathrm{Ej}$, $\triangle\mathrm{Ij}$, and
$\triangle\mathrm{Ej}$. -/
inductive FragmentEDerives {P : Type u} : LogicalCtx P → PropForm P → JudgmentKind → Prop
  /-- Hypothesis rule (`hyp`). -/
  | hyp {Γ : LogicalCtx P} {φ : PropForm P} (h : φ ∈ Γ) : FragmentEDerives Γ φ .trueJ
  /-- Weakening from truth to existence (`just`). -/
  | just {Γ : LogicalCtx P} {φ : PropForm P} :
      FragmentEDerives Γ φ .trueJ → FragmentEDerives Γ φ .justTrueJ
  /-- Proof-relevant implication introduction ($\to\mathrm{I}$). -/
  | impIntro {Γ : LogicalCtx P} {φ ψ : PropForm P} :
      FragmentEDerives (φ :: Γ) ψ .trueJ → FragmentEDerives Γ (.imp φ ψ) .trueJ
  /-- Proof-relevant implication elimination ($\to\mathrm{E}$). -/
  | impElim {Γ : LogicalCtx P} {φ ψ : PropForm P} :
      FragmentEDerives Γ (.imp φ ψ) .trueJ → FragmentEDerives Γ φ .trueJ →
        FragmentEDerives Γ ψ .trueJ
  /-- Proof-relevant existence introduction ($\triangle\mathrm{I}$). -/
  | exiIntro {Γ : LogicalCtx P} {φ : PropForm P} :
      FragmentEDerives Γ φ .justTrueJ → FragmentEDerives Γ (.exi φ) .trueJ
  /-- Proof-relevant existence elimination ($\triangle\mathrm{E}$). -/
  | exiElim {Γ : LogicalCtx P} {φ γ : PropForm P} :
      FragmentEDerives Γ (.exi φ) .trueJ → FragmentEDerives (φ :: Γ) γ .justTrueJ →
        FragmentEDerives Γ γ .justTrueJ

namespace FragmentEDerives

variable {P : Type u}

/-- Head hypothesis $\Gamma, \varphi\;\textit{true} \vdash_E \varphi\;\textit{true}$. -/
theorem hyp_head {Γ : LogicalCtx P} {φ : PropForm P} : FragmentEDerives (φ :: Γ) φ .trueJ :=
  .hyp List.mem_cons_self

/-- Every derivation in $\vdash_E$ is valid in the full system `LogicalDerives`. -/
theorem toLogicalDerives {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (h : FragmentEDerives Γ φ k) : LogicalDerives Γ φ k := by
  induction h with
  | hyp hm => exact .hyp hm
  | just _ ih => exact .just ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | exiIntro _ ih => exact .exiIntro ih
  | exiElim _ _ ih₁ ih₂ => exact .exiElim ih₁ ih₂

/-- Context monotonicity for `FragmentEDerives`. -/
theorem mono {Γ Δ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (hsub : ∀ χ ∈ Γ, χ ∈ Δ) (h : FragmentEDerives Γ φ k) : FragmentEDerives Δ φ k := by
  induction h generalizing Δ with
  | hyp hm => exact .hyp (hsub _ hm)
  | just _ ih => exact .just (ih hsub)
  | impIntro _ ih =>
    refine .impIntro (ih fun χ hχ ↦ ?_)
    simp only [List.mem_cons] at hχ ⊢
    exact hχ.imp_right (hsub χ)
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hsub) (ih₂ hsub)
  | exiIntro _ ih => exact .exiIntro (ih hsub)
  | exiElim _ _ ih₁ ih₂ =>
    refine .exiElim (ih₁ hsub) (ih₂ fun χ hχ ↦ ?_)
    simp only [List.mem_cons] at hχ ⊢
    exact hχ.imp_right (hsub χ)

/-- Weakening admissibility in $\vdash_E$. -/
theorem weaken {Γ : LogicalCtx P} {φ γ : PropForm P} {k : JudgmentKind}
    (h : FragmentEDerives Γ γ k) : FragmentEDerives (φ :: Γ) γ k :=
  h.mono fun _ hm ↦ List.mem_cons_of_mem φ hm

/-- Exchange admissibility in $\vdash_E$. -/
theorem exchange {Γ : LogicalCtx P} {φ ψ γ : PropForm P} {k : JudgmentKind}
    (h : FragmentEDerives (ψ :: φ :: Γ) γ k) : FragmentEDerives (φ :: ψ :: Γ) γ k := by
  refine h.mono fun χ hχ ↦ ?_
  simp only [List.mem_cons] at hχ ⊢
  rcases hχ with rfl | rfl | hm
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hm)

/-- Contraction admissibility in $\vdash_E$. -/
theorem contract {Γ : LogicalCtx P} {φ γ : PropForm P} {k : JudgmentKind}
    (h : FragmentEDerives (φ :: φ :: Γ) γ k) : FragmentEDerives (φ :: Γ) γ k := by
  refine h.mono fun χ hχ ↦ ?_
  simp only [List.mem_cons] at hχ ⊢
  rcases hχ with rfl | rfl | hm <;> simp [*]

/-- Proof-irrelevant implication elimination ($\to\mathrm{Ej}$) is derivable in $\vdash_E$ alone
(without rule $\mathrm{R}$). -/
theorem impElimJ {Γ : LogicalCtx P} {φ ψ : PropForm P}
    (h₁ : FragmentEDerives Γ (.imp φ ψ) .justTrueJ) (h₂ : FragmentEDerives Γ φ .trueJ) :
    FragmentEDerives Γ ψ .justTrueJ :=
  .exiElim (.exiIntro h₁) (.just (.impElim hyp_head h₂.weaken))

/-- Proof-irrelevant existence introduction ($\triangle\mathrm{Ij}$) is derivable in $\vdash_E$
alone (without rule $\mathrm{R}$). -/
theorem exiIntroJ {Γ : LogicalCtx P} {φ : PropForm P}
    (h : FragmentEDerives Γ φ .justTrueJ) : FragmentEDerives Γ (.exi φ) .justTrueJ :=
  .just (.exiIntro h)

/-- Proof-irrelevant existence elimination ($\triangle\mathrm{Ej}$) is derivable in $\vdash_E$
alone (without rule $\mathrm{R}$). -/
theorem exiElimJ {Γ : LogicalCtx P} {φ γ : PropForm P}
    (h₁ : FragmentEDerives Γ (.exi φ) .justTrueJ)
    (h₂ : FragmentEDerives (φ :: Γ) γ .justTrueJ) : FragmentEDerives Γ γ .justTrueJ :=
  .exiElim (.exiIntro h₁) (.exiElim hyp_head h₂.weaken.exchange)

end FragmentEDerives

/-- Forward formula translation $\ell$ from `PropForm P` to `LaxLogic.LaxFormula P`, mapping
$\to$ to $\Rightarrow$ and $\triangle$ to $\bigcirc$. -/
def PropForm.toLax {P : Type u} : PropForm P → LaxLogic.LaxFormula P
  | .atom p => .atom p
  | .imp φ ψ => .imp φ.toLax ψ.toLax
  | .exi φ => .lax φ.toLax

/-- Definitional unfolding of `PropForm.toLax`. -/
theorem PropForm.toLax_def {P : Type u} : (@PropForm.toLax P) = fun φ ↦ match φ with
    | .atom p => .atom p | .imp ψ χ => .imp ψ.toLax χ.toLax | .exi ψ => .lax ψ.toLax := by
  ext (_ | _ | _) <;> rfl

@[simp, grind =] theorem PropForm.toLax_atom {P : Type u} (p : P) :
    (PropForm.atom p).toLax = .atom p := by rfl
@[simp, grind =] theorem PropForm.toLax_imp {P : Type u} (φ ψ : PropForm P) :
    (PropForm.imp φ ψ).toLax = .imp φ.toLax ψ.toLax := by rfl
@[simp, grind =] theorem PropForm.toLax_exi {P : Type u} (φ : PropForm P) :
    (PropForm.exi φ).toLax = .lax φ.toLax := by rfl

/-- Forward context translation $\ell(\Gamma)$ mapping `PropForm.toLax` across a context. -/
def LogicalCtx.toLax {P : Type u} (Γ : LogicalCtx P) : LaxLogic.LaxCtx P :=
  Γ.map PropForm.toLax

/-- Definitional unfolding of `LogicalCtx.toLax`. -/
theorem LogicalCtx.toLax_def {P : Type u} (Γ : LogicalCtx P) :
    LogicalCtx.toLax Γ = Γ.map PropForm.toLax := by rfl

@[simp, grind =] theorem LogicalCtx.toLax_nil {P : Type u} :
    LogicalCtx.toLax ([] : LogicalCtx P) = [] := by rfl
@[simp, grind =] theorem LogicalCtx.toLax_cons {P : Type u} (φ : PropForm P) (Γ : LogicalCtx P) :
    LogicalCtx.toLax (φ :: Γ) = φ.toLax :: LogicalCtx.toLax Γ := by rfl

/-- Forward judgment-kind translation mapping `trueJ` to `trueJ` and `justTrueJ` to `laxJ`. -/
def JudgmentKind.toLax : JudgmentKind → LaxLogic.JudgmentKind
  | .trueJ => .trueJ
  | .justTrueJ => .laxJ

/-- Definitional unfolding of `JudgmentKind.toLax`. -/
theorem JudgmentKind.toLax_def :
    JudgmentKind.toLax = fun k ↦ match k with | .trueJ => .trueJ | .justTrueJ => .laxJ := by
  ext (_ | _) <;> rfl

@[simp, grind =] theorem JudgmentKind.toLax_trueJ : JudgmentKind.trueJ.toLax = .trueJ := by rfl
@[simp, grind =] theorem JudgmentKind.toLax_justTrueJ : JudgmentKind.justTrueJ.toLax = .laxJ := by
  rfl

/-- Inverse formula translation $\varepsilon$ from `LaxLogic.LaxFormula P` to `PropForm P`,
mapping $\Rightarrow$ to $\to$ and $\bigcirc$ to $\triangle$. -/
def PropForm.ofLax {P : Type u} : LaxLogic.LaxFormula P → PropForm P
  | .atom p => .atom p
  | .imp φ ψ => .imp (PropForm.ofLax φ) (PropForm.ofLax ψ)
  | .lax φ => .exi (PropForm.ofLax φ)

/-- Definitional unfolding of `PropForm.ofLax`. -/
theorem PropForm.ofLax_def {P : Type u} : (@PropForm.ofLax P) = fun ψ ↦ match ψ with
    | .atom p => .atom p | .imp φ χ => .imp (PropForm.ofLax φ) (PropForm.ofLax χ)
    | .lax φ => .exi (PropForm.ofLax φ) := by
  ext (_ | _ | _) <;> rfl

@[simp, grind =] theorem PropForm.ofLax_atom {P : Type u} (p : P) :
    PropForm.ofLax (.atom p : LaxLogic.LaxFormula P) = .atom p := by rfl
@[simp, grind =] theorem PropForm.ofLax_imp {P : Type u} (φ ψ : LaxLogic.LaxFormula P) :
    PropForm.ofLax (.imp φ ψ) = .imp (PropForm.ofLax φ) (PropForm.ofLax ψ) := by rfl
@[simp, grind =] theorem PropForm.ofLax_lax {P : Type u} (φ : LaxLogic.LaxFormula P) :
    PropForm.ofLax (.lax φ) = .exi (PropForm.ofLax φ) := by rfl

/-- Inverse context translation $\varepsilon(\Delta)$ mapping `PropForm.ofLax` across a lax
context. -/
def LogicalCtx.ofLax {P : Type u} (Δ : LaxLogic.LaxCtx P) : LogicalCtx P :=
  Δ.map PropForm.ofLax

/-- Definitional unfolding of `LogicalCtx.ofLax`. -/
theorem LogicalCtx.ofLax_def {P : Type u} (Δ : LaxLogic.LaxCtx P) :
    LogicalCtx.ofLax Δ = Δ.map PropForm.ofLax := by rfl

@[simp, grind =] theorem LogicalCtx.ofLax_nil {P : Type u} :
    LogicalCtx.ofLax ([] : LaxLogic.LaxCtx P) = [] := by rfl
@[simp, grind =] theorem LogicalCtx.ofLax_cons {P : Type u} (φ : LaxLogic.LaxFormula P)
    (Δ : LaxLogic.LaxCtx P) :
    LogicalCtx.ofLax (φ :: Δ) = PropForm.ofLax φ :: LogicalCtx.ofLax Δ := by rfl

/-- Inverse judgment-kind translation mapping `trueJ` to `trueJ` and `laxJ` to `justTrueJ`. -/
def JudgmentKind.ofLax : LaxLogic.JudgmentKind → JudgmentKind
  | .trueJ => .trueJ
  | .laxJ => .justTrueJ

/-- Definitional unfolding of `JudgmentKind.ofLax`. -/
theorem JudgmentKind.ofLax_def :
    JudgmentKind.ofLax = fun k ↦ match k with | .trueJ => .trueJ | .laxJ => .justTrueJ := by
  ext (_ | _) <;> rfl

@[simp, grind =] theorem JudgmentKind.ofLax_trueJ : JudgmentKind.ofLax .trueJ = .trueJ := by rfl
@[simp, grind =] theorem JudgmentKind.ofLax_laxJ : JudgmentKind.ofLax .laxJ = .justTrueJ := by rfl

/-- Round-trip identity $\varepsilon(\ell(\varphi)) = \varphi$ on formulas. -/
@[simp] theorem PropForm.ofLax_toLax {P : Type u} (φ : PropForm P) :
    PropForm.ofLax φ.toLax = φ := by
  induction φ with
  | atom _ => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | exi _ ih => simp [ih]

/-- Round-trip identity $\ell(\varepsilon(\psi)) = \psi$ on lax formulas. -/
@[simp] theorem PropForm.toLax_ofLax {P : Type u} (ψ : LaxLogic.LaxFormula P) :
    (PropForm.ofLax ψ).toLax = ψ := by
  induction ψ with
  | atom _ => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lax _ ih => simp [ih]

/-- Canonical syntactic bijection between `PropForm P` and `LaxLogic.LaxFormula P`. -/
def PropForm.equivLaxFormula (P : Type u) : PropForm P ≃ LaxLogic.LaxFormula P where
  toFun := PropForm.toLax
  invFun := PropForm.ofLax
  left_inv := PropForm.ofLax_toLax
  right_inv := PropForm.toLax_ofLax

@[simp] theorem PropForm.equivLaxFormula_apply {P : Type u} (φ : PropForm P) :
    PropForm.equivLaxFormula P φ = φ.toLax := by rfl
@[simp] theorem PropForm.equivLaxFormula_symm_apply {P : Type u} (ψ : LaxLogic.LaxFormula P) :
    (PropForm.equivLaxFormula P).symm ψ = PropForm.ofLax ψ := by rfl

/-- Round-trip identity $\varepsilon(\ell(\Gamma)) = \Gamma$ on contexts. -/
@[simp] theorem LogicalCtx.ofLax_toLax {P : Type u} (Γ : LogicalCtx P) :
    LogicalCtx.ofLax (LogicalCtx.toLax Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [ih]

/-- Round-trip identity $\ell(\varepsilon(\Delta)) = \Delta$ on lax contexts. -/
@[simp] theorem LogicalCtx.toLax_ofLax {P : Type u} (Δ : LaxLogic.LaxCtx P) :
    LogicalCtx.toLax (LogicalCtx.ofLax Δ) = Δ := by
  induction Δ with
  | nil => rfl
  | cons ψ Δ ih => simp [ih]

/-- Round-trip identity on judgment kinds. -/
@[simp] theorem JudgmentKind.ofLax_toLax (k : JudgmentKind) :
    JudgmentKind.ofLax k.toLax = k := by
  cases k <;> rfl

/-- Round-trip identity on lax judgment kinds. -/
@[simp] theorem JudgmentKind.toLax_ofLax (k : LaxLogic.JudgmentKind) :
    (JudgmentKind.ofLax k).toLax = k := by
  cases k <;> rfl

/-- Correctness of the translation $\ell$: every derivation in $\vdash_E$ translates to a
derivation in Pfenning–Davies lax logic `LaxLogic.Derives`. -/
theorem prop8_lax_correctness {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    {k : JudgmentKind} (h : FragmentEDerives Γ φ k) :
    LaxLogic.Derives (LogicalCtx.toLax Γ) φ.toLax k.toLax := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | just _ ih => exact .lax ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | exiIntro _ ih => exact .laxIntro ih
  | exiElim _ _ ih₁ ih₂ => exact .laxElim ih₁ ih₂

/-- Correctness of $\ell$ on proof-relevant `.trueJ` judgments. -/
theorem prop8_lax_correctness_true {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    (h : FragmentEDerives Γ φ .trueJ) :
    LaxLogic.Derives (LogicalCtx.toLax Γ) φ.toLax .trueJ :=
  prop8_lax_correctness h

/-- Correctness of $\ell$ on proof-irrelevant `.justTrueJ` judgments. -/
theorem prop8_lax_correctness_justTrue {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    (h : FragmentEDerives Γ φ .justTrueJ) :
    LaxLogic.Derives (LogicalCtx.toLax Γ) φ.toLax .laxJ :=
  prop8_lax_correctness h

/-- Completeness of the translation via $\varepsilon$: every derivation in Pfenning–Davies lax
logic `LaxLogic.Derives` translates to a derivation in $\vdash_E$. -/
theorem prop9_lax_completeness {P : Type u} {Δ : LaxLogic.LaxCtx P}
    {ψ : LaxLogic.LaxFormula P} {k : LaxLogic.JudgmentKind} (h : LaxLogic.Derives Δ ψ k) :
    FragmentEDerives (LogicalCtx.ofLax Δ) (PropForm.ofLax ψ) (JudgmentKind.ofLax k) := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | lax _ ih => exact .just ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | laxIntro _ ih => exact .exiIntro ih
  | laxElim _ _ ih₁ ih₂ => exact .exiElim ih₁ ih₂

/-- Completeness of $\varepsilon$ on `.trueJ` judgments. -/
theorem prop9_lax_completeness_true {P : Type u} {Δ : LaxLogic.LaxCtx P}
    {ψ : LaxLogic.LaxFormula P} (h : LaxLogic.Derives Δ ψ .trueJ) :
    FragmentEDerives (LogicalCtx.ofLax Δ) (PropForm.ofLax ψ) .trueJ :=
  prop9_lax_completeness h

/-- Completeness of $\varepsilon$ on `.laxJ` judgments. -/
theorem prop9_lax_completeness_lax {P : Type u} {Δ : LaxLogic.LaxCtx P}
    {ψ : LaxLogic.LaxFormula P} (h : LaxLogic.Derives Δ ψ .laxJ) :
    FragmentEDerives (LogicalCtx.ofLax Δ) (PropForm.ofLax ψ) .justTrueJ :=
  prop9_lax_completeness h

/-- Exact deductive equivalence between the `j`-free fragment $\vdash_E$ and Pfenning–Davies
lax logic: $\Gamma \vdash_E \varphi\;k \iff \ell(\Gamma) \vdash_L \ell(\varphi)\;\ell(k)$. -/
theorem fragmentE_iff_laxDerives {P : Type u} (Γ : LogicalCtx P) (φ : PropForm P)
    (k : JudgmentKind) :
    FragmentEDerives Γ φ k ↔ LaxLogic.Derives (LogicalCtx.toLax Γ) φ.toLax k.toLax :=
  ⟨prop8_lax_correctness, fun h ↦ by simpa using prop9_lax_completeness h⟩

/-! ### 5. Extension $\vdash_{E+R}$, Derived `j`-Rules, and Independence of $\to\mathrm{Ij}$ -/

/-- Extension $\Gamma \vdash_{E+R} \varphi\;k$ of the `j`-free fragment $\vdash_E$ by the single
bridge rule $\mathrm{R}$ inferring $\Gamma \vdash \varphi \to \psi\;\textit{just true}$ from
$\Gamma \vdash \varphi \to \triangle \psi\;\textit{true}$. -/
inductive FragmentERDerives {P : Type u} : LogicalCtx P → PropForm P → JudgmentKind → Prop
  /-- Hypothesis rule (`hyp`). -/
  | hyp {Γ : LogicalCtx P} {φ : PropForm P} (h : φ ∈ Γ) : FragmentERDerives Γ φ .trueJ
  /-- Weakening from truth to existence (`just`). -/
  | just {Γ : LogicalCtx P} {φ : PropForm P} :
      FragmentERDerives Γ φ .trueJ → FragmentERDerives Γ φ .justTrueJ
  /-- Proof-relevant implication introduction ($\to\mathrm{I}$). -/
  | impIntro {Γ : LogicalCtx P} {φ ψ : PropForm P} :
      FragmentERDerives (φ :: Γ) ψ .trueJ → FragmentERDerives Γ (.imp φ ψ) .trueJ
  /-- Proof-relevant implication elimination ($\to\mathrm{E}$). -/
  | impElim {Γ : LogicalCtx P} {φ ψ : PropForm P} :
      FragmentERDerives Γ (.imp φ ψ) .trueJ → FragmentERDerives Γ φ .trueJ →
        FragmentERDerives Γ ψ .trueJ
  /-- Proof-relevant existence introduction ($\triangle\mathrm{I}$). -/
  | exiIntro {Γ : LogicalCtx P} {φ : PropForm P} :
      FragmentERDerives Γ φ .justTrueJ → FragmentERDerives Γ (.exi φ) .trueJ
  /-- Proof-relevant existence elimination ($\triangle\mathrm{E}$). -/
  | exiElim {Γ : LogicalCtx P} {φ γ : PropForm P} :
      FragmentERDerives Γ (.exi φ) .trueJ → FragmentERDerives (φ :: Γ) γ .justTrueJ →
        FragmentERDerives Γ γ .justTrueJ
  /-- Bridge rule $\mathrm{R}$: from $\Gamma \vdash \varphi \to \triangle \psi\;\textit{true}$
  infer $\Gamma \vdash \varphi \to \psi\;\textit{just true}$. -/
  | ruleR {Γ : LogicalCtx P} {φ ψ : PropForm P} :
      FragmentERDerives Γ (.imp φ (.exi ψ)) .trueJ → FragmentERDerives Γ (.imp φ ψ) .justTrueJ

/-- Inclusion of $\vdash_E$ into $\vdash_{E+R}$. -/
theorem FragmentEDerives.toFragmentERDerives {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    {k : JudgmentKind} (h : FragmentEDerives Γ φ k) : FragmentERDerives Γ φ k := by
  induction h with
  | hyp hm => exact .hyp hm
  | just _ ih => exact .just ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | exiIntro _ ih => exact .exiIntro ih
  | exiElim _ _ ih₁ ih₂ => exact .exiElim ih₁ ih₂

namespace FragmentERDerives

variable {P : Type u}

/-- Head hypothesis $\Gamma, \varphi\;\textit{true} \vdash_{E+R} \varphi\;\textit{true}$. -/
theorem hyp_head {Γ : LogicalCtx P} {φ : PropForm P} : FragmentERDerives (φ :: Γ) φ .trueJ :=
  .hyp List.mem_cons_self

/-- Context monotonicity for `FragmentERDerives`. -/
theorem mono {Γ Δ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (hsub : ∀ χ ∈ Γ, χ ∈ Δ) (h : FragmentERDerives Γ φ k) : FragmentERDerives Δ φ k := by
  induction h generalizing Δ with
  | hyp hm => exact .hyp (hsub _ hm)
  | just _ ih => exact .just (ih hsub)
  | impIntro _ ih =>
    refine .impIntro (ih fun χ hχ ↦ ?_)
    simp only [List.mem_cons] at hχ ⊢
    exact hχ.imp_right (hsub χ)
  | impElim _ _ ih₁ ih₂ => exact .impElim (ih₁ hsub) (ih₂ hsub)
  | exiIntro _ ih => exact .exiIntro (ih hsub)
  | exiElim _ _ ih₁ ih₂ =>
    refine .exiElim (ih₁ hsub) (ih₂ fun χ hχ ↦ ?_)
    simp only [List.mem_cons] at hχ ⊢
    exact hχ.imp_right (hsub χ)
  | ruleR _ ih => exact .ruleR (ih hsub)

/-- Weakening admissibility in $\vdash_{E+R}$. -/
theorem weaken {Γ : LogicalCtx P} {φ γ : PropForm P} {k : JudgmentKind}
    (h : FragmentERDerives Γ γ k) : FragmentERDerives (φ :: Γ) γ k :=
  h.mono fun _ hm ↦ List.mem_cons_of_mem φ hm

/-- Exchange admissibility in $\vdash_{E+R}$. -/
theorem exchange {Γ : LogicalCtx P} {φ ψ γ : PropForm P} {k : JudgmentKind}
    (h : FragmentERDerives (ψ :: φ :: Γ) γ k) : FragmentERDerives (φ :: ψ :: Γ) γ k := by
  refine h.mono fun χ hχ ↦ ?_
  simp only [List.mem_cons] at hχ ⊢
  rcases hχ with rfl | rfl | hm
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hm)

/-- Contraction admissibility in $\vdash_{E+R}$. -/
theorem contract {Γ : LogicalCtx P} {φ γ : PropForm P} {k : JudgmentKind}
    (h : FragmentERDerives (φ :: φ :: Γ) γ k) : FragmentERDerives (φ :: Γ) γ k := by
  refine h.mono fun χ hχ ↦ ?_
  simp only [List.mem_cons] at hχ ⊢
  rcases hχ with rfl | rfl | hm <;> simp [*]

/-- Derivability of proof-irrelevant implication introduction ($\to\mathrm{Ij}$) in
$\vdash_{E+R}$ via $\triangle\mathrm{I}$, $\to\mathrm{I}$, and rule $\mathrm{R}$. -/
theorem impIntroJ {Γ : LogicalCtx P} {φ ψ : PropForm P}
    (h : FragmentERDerives (φ :: Γ) ψ .justTrueJ) : FragmentERDerives Γ (.imp φ ψ) .justTrueJ :=
  .ruleR (.impIntro (.exiIntro h))

/-- Derivability of proof-irrelevant implication elimination ($\to\mathrm{Ej}$) in
$\vdash_{E+R}$. -/
theorem impElimJ {Γ : LogicalCtx P} {φ ψ : PropForm P}
    (h₁ : FragmentERDerives Γ (.imp φ ψ) .justTrueJ) (h₂ : FragmentERDerives Γ φ .trueJ) :
    FragmentERDerives Γ ψ .justTrueJ :=
  .exiElim (.exiIntro h₁) (.just (.impElim hyp_head h₂.weaken))

/-- Derivability of proof-irrelevant existence introduction ($\triangle\mathrm{Ij}$) in
$\vdash_{E+R}$. -/
theorem exiIntroJ {Γ : LogicalCtx P} {φ : PropForm P}
    (h : FragmentERDerives Γ φ .justTrueJ) : FragmentERDerives Γ (.exi φ) .justTrueJ :=
  .just (.exiIntro h)

/-- Derivability of proof-irrelevant existence elimination ($\triangle\mathrm{Ej}$) in
$\vdash_{E+R}$. -/
theorem exiElimJ {Γ : LogicalCtx P} {φ γ : PropForm P}
    (h₁ : FragmentERDerives Γ (.exi φ) .justTrueJ)
    (h₂ : FragmentERDerives (φ :: Γ) γ .justTrueJ) : FragmentERDerives Γ γ .justTrueJ :=
  .exiElim (.exiIntro h₁) (.exiElim hyp_head h₂.weaken.exchange)

/-- Soundness of $\vdash_{E+R}$ in `LogicalDerives`. -/
theorem toLogicalDerives {Γ : LogicalCtx P} {φ : PropForm P} {k : JudgmentKind}
    (h : FragmentERDerives Γ φ k) : LogicalDerives Γ φ k := by
  induction h with
  | hyp hm => exact .hyp hm
  | just _ ih => exact .just ih
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | exiIntro _ ih => exact .exiIntro ih
  | exiElim _ _ ih₁ ih₂ => exact .exiElim ih₁ ih₂
  | ruleR _ ih => exact (prop1_imp_justTrue_iff _ _ _).mpr ih

end FragmentERDerives

/-- Completeness of $\vdash_{E+R}$ with respect to the full logical system `LogicalDerives`. -/
theorem LogicalDerives.toFragmentERDerives {P : Type u} {Γ : LogicalCtx P} {φ : PropForm P}
    {k : JudgmentKind} (h : LogicalDerives Γ φ k) : FragmentERDerives Γ φ k := by
  rcases logicalDerives_iff.mp h with ⟨d⟩
  clear h
  induction d with
  | hyp hm => exact .hyp hm
  | just _ ih => exact .just ih
  | @impIntro _ _ _ k _ ih =>
    cases k with
    | trueJ => exact .impIntro ih
    | justTrueJ => exact .impIntroJ ih
  | @impElim _ _ _ k _ _ ih₁ ih₂ =>
    cases k with
    | trueJ => exact .impElim ih₁ ih₂
    | justTrueJ => exact .impElimJ ih₁ ih₂
  | @exiIntro _ _ k _ ih =>
    cases k with
    | trueJ => exact .exiIntro ih
    | justTrueJ => exact .exiIntroJ ih
  | @exiElim _ _ _ k _ _ ih₁ ih₂ =>
    cases k with
    | trueJ => exact .exiElim ih₁ ih₂
    | justTrueJ => exact .exiElimJ ih₁ ih₂

/-- Full deductive equivalence between the `j`-free fragment extended with rule $\mathrm{R}$ and
the full logical system: $\Gamma \vdash_{E+R} \varphi\;k \iff \Gamma \vdash \varphi\;k$. -/
theorem prop10_fragmentER_iff_logicalDerives {P : Type u} (Γ : LogicalCtx P) (φ : PropForm P)
    (k : JudgmentKind) : FragmentERDerives Γ φ k ↔ LogicalDerives Γ φ k :=
  ⟨FragmentERDerives.toLogicalDerives, LogicalDerives.toFragmentERDerives⟩

/-- Independence of proof-irrelevant implication introduction ($\to\mathrm{Ij}$) over the
`j`-free fragment $\vdash_E$: $\triangle p \vdash_E p\;\textit{just true}$ holds, whereas
$\cdot \nvdash_E \triangle p \to p\;\textit{just true}$. -/
theorem not_fragmentEDerives_impIntroJ {P : Type u} (p : P) :
    FragmentEDerives [.exi (.atom p)] (.atom p) .justTrueJ ∧
      ¬ FragmentEDerives ([] : LogicalCtx P) (.imp (.exi (.atom p)) (.atom p)) .justTrueJ :=
  ⟨.exiElim .hyp_head (.just .hyp_head), fun h ↦
    LaxLogic.not_derives_lax_imp_self_lax p (by simpa using prop8_lax_correctness_justTrue h)⟩

/-- Independence of bridge rule $\mathrm{R}$ over the `j`-free fragment $\vdash_E$:
$\cdot \vdash_E \triangle p \to \triangle p\;\textit{true}$ holds, whereas
$\cdot \nvdash_E \triangle p \to p\;\textit{just true}$. -/
theorem not_fragmentEDerives_ruleR {P : Type u} (p : P) :
    FragmentEDerives ([] : LogicalCtx P) (.imp (.exi (.atom p)) (.exi (.atom p))) .trueJ ∧
      ¬ FragmentEDerives ([] : LogicalCtx P) (.imp (.exi (.atom p)) (.atom p)) .justTrueJ :=
  ⟨.impIntro .hyp_head, (not_fragmentEDerives_impIntroJ p).2⟩

end Papers.arxiv_2405_14481
