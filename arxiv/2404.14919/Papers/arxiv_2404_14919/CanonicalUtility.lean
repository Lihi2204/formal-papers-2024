module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura P. Gamboa Guzman, Kristin Y. Rozier,
   "Stalnaker's Epistemic Logic in Isabelle/HOL", arXiv:2404.14919,
   https://arxiv.org/abs/2404.14919v1, DOI: https://doi.org/10.4204/EPTCS.402.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14919.SyntaxSemantics
import Mathlib.Order.Zorn

/-!
# Modal Rewriting Utilities, Lindenbaum Maximal Consistent Sets, and Canonical K/S4 Completeness

This module formalizes under standard Lean axioms the propositional and modal rewriting utilities,
consistency and maximal consistent sets, Lindenbaum's extension lemma via Zorn's lemma, the
canonical Kripke model and Truth Lemma, and strong and weak completeness of multi-agent epistemic
logics $\mathrm{K}$ and $\mathrm{S4}$ from Gamboa Guzman and Rozier, *Stalnaker's Epistemic Logic
in Isabelle/HOL* (`arXiv:2404.14919`):

- Propositional and normal-modal rewriting rules for iterated implications (`Formula.imply`),
  finite list conjunctions (`Formula.conjunct`), and nonempty right-associated conjunctions
  (`Formula.conjNonempty`), including currying/uncurrying equivalences, modal distribution over
  binary and finite conjunctions, the modal factoring rule `Derives.know_and_imp_factor`, and the
  mixed knowledge-possibility rule `Derives.know_and_dualKnow` ($(K_i \varphi \land L_i \psi) \to
  L_i (\varphi \land \psi)$).
- Consistency (`IsConsistent`), maximality (`IsMaximal`), maximal consistent sets (`IsMCS`),
  Lindenbaum's extension lemma (`exists_isMCS_superset`) proved universe-polymorphically for
  arbitrary agent and variable types `{I : Type u} {Var : Type v}` without countability hypotheses,
  and full deductive and truth-functional closure properties of maximal consistent sets (including
  closure under binary and finite conjunctions).
- The canonical multi-agent frame (`MCS`, `known`, `canonicalFrame`, `canonicalVal`) and subcarrier
  canonical Kripke structure (`canonicalKripkeModel`), the dual reachability and modal existence
  lemmas (`reach_dualK`, `dual_reach`), the canonical Truth Lemma (`satisfies_canonicalFrame_iff`,
  `satisfies_canonicalKripkeModel_iff`), canonical reflexivity and transitivity under `AxT` and
  `Ax4`, and strong and weak completeness of `SystemK` and `SystemS4`.

## Main declarations

- `Formula.conjNonempty`, `duality_taut`, `imply_conjunct_taut`, `conjunct_imply_taut`.
- `Derives.imp_trans_right`, `Derives.imp_and`, `Derives.and_imp`, `Derives.imp_of_and_imp`,
  `Derives.imply_head`, `Derives.imply_cons_weaken`, `Derives.imply_subset`,
  `Derives.imply_of_neg_bot`, `Derives.conjunct_imp_iff_imply`,
  `Derives.conjNonempty_imp_iff_imply`, `Derives.know_and`, `Derives.and_know`,
  `Derives.know_and_iff`, `Derives.know_conjunct`, `Derives.conjunct_map_know`,
  `Derives.know_conjunct_iff`, `Derives.know_conjNonempty_iff`, `Derives.know_and_imp_factor`,
  `Derives.know_and_dualKnow`.
- `IsConsistent`, `IsMaximal`, `IsMCS`, `exists_isMCS_superset`, `IsMCS.and_mem`,
  `IsMCS.conjunct_mem`, `IsMCS.conjNonempty_mem`.
- `MCS`, `known`, `canonicalFrame`, `canonicalVal`, `canonicalKripkeModel`, `reach_dualK`,
  `dual_reach`, `satisfies_canonicalFrame_iff`, `satisfies_canonicalKripkeModel_iff`,
  `exists_imply_of_canonical_entails`, `isReflexiveFrame_canonicalFrame`,
  `isTransitiveFrame_canonicalFrame`.
- `imply_completeness_systemK`, `completeness_systemK`, `validAllFrames_iff_systemK`,
  `imply_completeness_systemS4`, `completeness_systemS4`, `validS4Frames_iff_systemS4`,
  `validS4KripkeModels_iff_systemS4`.

## Source correspondence

- `document.tex` (§2.2, lines 283–288; §3.2, lines 486–488;
  `\label{fig:dependency}`): `IsConsistent`, `IsMaximal`, `IsMCS`, `exists_isMCS_superset`, `MCS`,
  `known`, `canonicalFrame`, `canonicalVal`, `canonicalKripkeModel`, `reach_dualK`, `dual_reach`,
  `satisfies_canonicalFrame_iff`, `satisfies_canonicalKripkeModel_iff`,
  `imply_completeness_systemK`, `completeness_systemK`, `validAllFrames_iff_systemK`,
  `imply_completeness_systemS4`, `completeness_systemS4`, `validS4Frames_iff_systemS4`,
  `validS4KripkeModels_iff_systemS4`.
- `document.tex` (§3.1 `\label{sec_rewritting}`, lines 338–467;
  `\label{fig:dependency}`, `\SnippetPart{0}{2}{lemma:K-conj-imply-factor}`):
  `Formula.conjNonempty`, `duality_taut`, `imply_conjunct_taut`, `conjunct_imply_taut`,
  `Derives.conjunct_imp_iff_imply`, `Derives.conjNonempty_imp_iff_imply`, `Derives.know_and_iff`,
  `Derives.know_conjunct_iff`, `Derives.know_conjNonempty_iff`, `Derives.know_and_imp_factor`,
  `Derives.know_and_dualKnow`, `IsMCS.and_mem`, `IsMCS.conjunct_mem`, `IsMCS.conjNonempty_mem`.

## Formalization Notes

None in the material formalized in this module. All results here are proved without the Isabelle
formalization's countability assumption on the agent label type `I` (see `document.tex`, §3.1 and
§5, lines 448–453 and 597–598) by deriving `Derives.know_and` syntactically and proving
Lindenbaum's extension lemma via Zorn's lemma (`zorn_subset_nonempty`).
-/

@[expose] public section

namespace Papers.arxiv_2404_14919

universe u v w

/-! ### 1. Nonempty Conjunction Combinator and Propositional Tautologies -/

namespace Formula

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Right-associated nonempty conjunction $\psi_1 \land \dots \land \psi_k$ of a nonempty list of
formulas, without a trailing $\land \top$ conjunct. -/
def conjNonempty : (ps : List (Formula I Var)) → ps ≠ [] → Formula I Var
  | [ψ], _ => ψ
  | ψ :: χ :: ψs, _ => ψ.and (conjNonempty (χ :: ψs) (List.cons_ne_nil _ _))

@[simp, grind =] theorem conjNonempty_singleton (ψ : Formula I Var) :
    conjNonempty [ψ] (List.cons_ne_nil _ _) = ψ := rfl

@[simp, grind =] theorem conjNonempty_cons_cons (ψ χ : Formula I Var) (ψs : List (Formula I Var)) :
    conjNonempty (ψ :: χ :: ψs) (List.cons_ne_nil _ _) =
      ψ.and (conjNonempty (χ :: ψs) (List.cons_ne_nil _ _)) := rfl

/-- Boolean evaluation of `Formula.conjunct` is `true` iff every member evaluates to `true`. -/
@[simp, grind =] theorem propEval_conjunct_eq_true_iff (v : Var → Bool)
    (g : Formula I Var → Bool) (ps : List (Formula I Var)) :
    (conjunct ps).propEval v g = true ↔ ∀ ψ ∈ ps, ψ.propEval v g = true := by
  induction ps with
  | nil => simp
  | cons ψ ψs ih =>
    simp only [conjunct_cons, propEval_and, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Boolean evaluation of `Formula.conjNonempty` agrees with `Formula.conjunct`. -/
@[simp, grind =] theorem propEval_conjNonempty (v : Var → Bool) (g : Formula I Var → Bool) :
    ∀ (ps : List (Formula I Var)) (hps : ps ≠ []),
      (conjNonempty ps hps).propEval v g = (conjunct ps).propEval v g
  | [ψ], _ => by simp
  | ψ :: χ :: ψs, _ => by
    simp only [conjNonempty_cons_cons, conjunct_cons, propEval_and,
      propEval_conjNonempty v g (χ :: ψs) (List.cons_ne_nil _ _)]

/-- Kripke satisfaction of `Formula.conjNonempty` holds iff every formula in `ps` holds at `w`. -/
@[simp, grind =] theorem satisfies_conjNonempty {R : I → SetRel W W} {π : Var → Set W} {w : W} :
    ∀ (ps : List (Formula I Var)) (hps : ps ≠ []),
      (conjNonempty ps hps).Satisfies R π w ↔ ∀ ψ ∈ ps, ψ.Satisfies R π w
  | [ψ], _ => by simp
  | ψ :: χ :: ψs, _ => by
    simp only [conjNonempty_cons_cons, satisfies_and,
      satisfies_conjNonempty (χ :: ψs) (List.cons_ne_nil _ _), List.mem_cons, forall_eq_or_imp]

/-- Subcarrier Kripke satisfaction of `Formula.conjNonempty`. -/
@[simp, grind =] theorem kripkeSatisfies_conjNonempty {M : KripkeModel I Var W} {w : W} :
    ∀ (ps : List (Formula I Var)) (hps : ps ≠ []),
      M.Satisfies w (conjNonempty ps hps) ↔ ∀ ψ ∈ ps, M.Satisfies w ψ
  | [ψ], _ => by simp
  | ψ :: χ :: ψs, _ => by
    simp only [conjNonempty_cons_cons, KripkeModel.satisfies_and,
      kripkeSatisfies_conjNonempty (χ :: ψs) (List.cons_ne_nil _ _), List.mem_cons,
      forall_eq_or_imp]

/-- Boolean evaluation of `Formula.imply ps φ` is `true` iff truth of all formulas in `ps` implies
truth of `φ`. -/
@[simp, grind =] theorem propEval_imply_eq_true_iff (v : Var → Bool) (g : Formula I Var → Bool)
    (ps : List (Formula I Var)) (φ : Formula I Var) :
    (imply ps φ).propEval v g = true ↔
      ((∀ ψ ∈ ps, ψ.propEval v g = true) → φ.propEval v g = true) := by
  induction ps with
  | nil => simp
  | cons ψ ψs ih =>
    simp only [imply_cons, propEval_imp, List.mem_cons, forall_eq_or_imp, and_imp]
    cases ψ.propEval v g <;> simp [ih]

/-- Boolean evaluation of `φ.imp ψ` is `true` iff `φ.propEval v g = true → ψ.propEval v g = true`.
-/
theorem propEval_imp_eq_true_iff (v : Var → Bool) (g : Formula I Var → Bool)
    (φ ψ : Formula I Var) :
    (φ.imp ψ).propEval v g = true ↔ (φ.propEval v g = true → ψ.propEval v g = true) := by
  simp only [propEval_imp]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> simp

end Formula

section RewritingAndDerivedRules

variable {I : Type u} {Var : Type v}

/-- Propositional duality tautology `((K_i φ → K_i ¬ψ) → (L_i ψ → ¬ K_i φ))`. -/
theorem duality_taut (i : I) (φ ψ : Formula I Var) :
    (((Formula.know i φ).imp (.know i ψ.neg)).imp
      ((Formula.dualKnow i ψ).imp (Formula.know i φ).neg)).IsTautology := by
  intro v g
  simp only [Formula.propEval_imp, Formula.propEval_dualKnow, Formula.propEval_neg,
    Formula.propEval_know]
  cases g (.know i φ) <;> cases g (.know i ψ.neg) <;> rfl

/-- Propositional tautology translating `Formula.imply ps φ` into `(Formula.conjunct ps) → φ`. -/
theorem imply_conjunct_taut (ps : List (Formula I Var)) (φ : Formula I Var) :
    ((Formula.imply ps φ).imp ((Formula.conjunct ps).imp φ)).IsTautology := by
  intro v g
  rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imp_eq_true_iff,
    Formula.propEval_imply_eq_true_iff, Formula.propEval_conjunct_eq_true_iff]
  exact fun h₁ h₂ ↦ h₁ h₂

/-- Propositional tautology translating `(Formula.conjunct ps) → φ` into `Formula.imply ps φ`. -/
theorem conjunct_imply_taut (ps : List (Formula I Var)) (φ : Formula I Var) :
    (((Formula.conjunct ps).imp φ).imp (Formula.imply ps φ)).IsTautology := by
  intro v g
  rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imp_eq_true_iff,
    Formula.propEval_conjunct_eq_true_iff, Formula.propEval_imply_eq_true_iff]
  exact fun h₁ h₂ ↦ h₁ h₂

/-- Propositional tautology equating `Formula.conjNonempty ps hps` and `Formula.conjunct ps`. -/
theorem conjNonempty_iff_conjunct_taut (ps : List (Formula I Var)) (hps : ps ≠ []) :
    ((Formula.conjNonempty ps hps).iff (Formula.conjunct ps)).IsTautology := by
  intro v g
  simp only [Formula.propEval_iff, Formula.propEval_conjNonempty, beq_self_eq_true]

namespace Derives

/-- Right-implication monotonicity rule (`K_imp_trans'`): from `A ⊢ ψ → χ` infer
`A ⊢ (φ → ψ) → (φ → χ)`. -/
theorem imp_trans_right {A : Set (Formula I Var)} {ψ χ : Formula I Var} (φ : Formula I Var)
    (h : Derives A (ψ.imp χ)) : Derives A ((φ.imp ψ).imp (φ.imp χ)) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> cases χ.propEval v g <;> rfl

/-- Left-implication contravariance rule: from `A ⊢ φ → ψ` infer `A ⊢ (ψ → χ) → (φ → χ)`. -/
theorem imp_trans_left {A : Set (Formula I Var)} {φ ψ : Formula I Var} (χ : Formula I Var)
    (h : Derives A (φ.imp ψ)) : Derives A ((ψ.imp χ).imp (φ.imp χ)) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> cases χ.propEval v g <;> rfl

/-- Conjunction introduction into the consequent (`K_imply_multi`): from `A ⊢ α → β` and
`A ⊢ α → γ` infer `A ⊢ α → (β ∧ γ)`. -/
theorem imp_and {A : Set (Formula I Var)} {α β γ : Formula I Var}
    (h₁ : Derives A (α.imp β)) (h₂ : Derives A (α.imp γ)) : Derives A (α.imp (β.and γ)) := by
  refine .mp h₂ (.mp h₁ (.taut fun v g ↦ ?_))
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases α.propEval v g <;> cases β.propEval v g <;> cases γ.propEval v g <;> rfl

/-- Uncurrying rule (`K_multi_imply`): from `A ⊢ α → (β → γ)` infer `A ⊢ (α ∧ β) → γ`. -/
theorem and_imp {A : Set (Formula I Var)} {α β γ : Formula I Var}
    (h : Derives A (α.imp (β.imp γ))) : Derives A ((α.and β).imp γ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases α.propEval v g <;> cases β.propEval v g <;> cases γ.propEval v g <;> rfl

/-- Currying rule (converse to `Derives.and_imp`): from `A ⊢ (α ∧ β) → γ` infer
`A ⊢ α → (β → γ)`. -/
theorem imp_of_and_imp {A : Set (Formula I Var)} {α β γ : Formula I Var}
    (h : Derives A ((α.and β).imp γ)) : Derives A (α.imp (β.imp γ)) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases α.propEval v g <;> cases β.propEval v g <;> cases γ.propEval v g <;> rfl

/-- Biconditional introduction from both directions of implication. -/
theorem iff_intro {A : Set (Formula I Var)} {φ ψ : Formula I Var}
    (h₁ : Derives A (φ.imp ψ)) (h₂ : Derives A (ψ.imp φ)) : Derives A (φ.iff ψ) := by
  refine .mp h₂ (.mp h₁ (.taut fun v g ↦ ?_))
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Forward projection from a derivable biconditional. -/
theorem imp_of_iff_left {A : Set (Formula I Var)} {φ ψ : Formula I Var}
    (h : Derives A (φ.iff ψ)) : Derives A (φ.imp ψ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Backward projection from a derivable biconditional. -/
theorem imp_of_iff_right {A : Set (Formula I Var)} {φ ψ : Formula I Var}
    (h : Derives A (φ.iff ψ)) : Derives A (ψ.imp φ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Weakening an iterated implication with a new head premise (`K_imply_Cons`). -/
theorem imply_cons_weaken {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    {φ : Formula I Var} (ψ : Formula I Var) (h : Derives A (Formula.imply ps φ)) :
    Derives A (Formula.imply (ψ :: ps) φ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.imply_cons, Formula.propEval_imp]
  cases (Formula.imply ps φ).propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Projection of any member premise from an iterated implication (`K_imply_head`). -/
theorem imply_head {A : Set (Formula I Var)} {ps : List (Formula I Var)} {φ : Formula I Var}
    (hmem : φ ∈ ps) : Derives A (Formula.imply ps φ) := by
  refine .taut fun v g ↦ ?_
  rw [Formula.propEval_imply_eq_true_iff]
  exact fun h ↦ h φ hmem

/-- Structural subset weakening/contraction/exchange for `Formula.imply` (`K_imply_weaken`):
if every premise of `ps` appears in `qs`, then `A ⊢ imply ps φ` yields `A ⊢ imply qs φ`. -/
theorem imply_subset {A : Set (Formula I Var)} {ps qs : List (Formula I Var)}
    {φ : Formula I Var} (hsub : ∀ ψ ∈ ps, ψ ∈ qs) (hd : Derives A (Formula.imply ps φ)) :
    Derives A (Formula.imply qs φ) := by
  refine .mp hd (.taut fun v g ↦ ?_)
  rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imply_eq_true_iff,
    Formula.propEval_imply_eq_true_iff]
  exact fun h hqs ↦ h fun ψ hψ ↦ hqs ψ (hsub ψ hψ)

/-- Classical reductio rule (`K_Boole`) for `Formula.imply`: from `A ⊢ imply (¬φ :: ps) ⊥` infer
`A ⊢ imply ps φ`. -/
theorem imply_of_neg_bot {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    {φ : Formula I Var} (hd : Derives A (Formula.imply (φ.neg :: ps) .bot)) :
    Derives A (Formula.imply ps φ) := by
  refine .mp hd (.taut fun v g ↦ ?_)
  rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imply_eq_true_iff,
    Formula.propEval_imply_eq_true_iff]
  simp only [List.mem_cons, forall_eq_or_imp, Formula.propEval_neg, Formula.propEval_bot]
  intro h hps
  cases hφ : φ.propEval v g
  · exact False.elim (Bool.false_ne_true (h ⟨by simp [hφ], hps⟩))
  · rfl

/-- Converse to `Derives.imply_of_neg_bot`: from `A ⊢ imply ps φ` infer
`A ⊢ imply (¬φ :: ps) ⊥`. -/
theorem imply_neg_bot_of_imply {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    {φ : Formula I Var} (hd : Derives A (Formula.imply ps φ)) :
    Derives A (Formula.imply (φ.neg :: ps) .bot) := by
  refine .mp hd (.taut fun v g ↦ ?_)
  rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imply_eq_true_iff,
    Formula.propEval_imply_eq_true_iff]
  simp only [List.mem_cons, forall_eq_or_imp, Formula.propEval_neg, Formula.propEval_bot]
  intro h ⟨hφ, hps⟩
  have htrue := h hps
  rw [htrue] at hφ
  exact hφ

/-- Translating an iterated implication into a conjunction implication (`K_imply_conjunct`). -/
theorem imply_to_conjunct {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    {φ : Formula I Var} (h : Derives A (Formula.imply ps φ)) :
    Derives A ((Formula.conjunct ps).imp φ) :=
  .mp h (.taut (imply_conjunct_taut ps φ))

/-- Translating a conjunction implication into an iterated implication (`K_conjunct_imply`). -/
theorem conjunct_to_imply {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    {φ : Formula I Var} (h : Derives A ((Formula.conjunct ps).imp φ)) :
    Derives A (Formula.imply ps φ) :=
  .mp h (.taut (conjunct_imply_taut ps φ))

/-- Equivalence of conjunction implication and iterated implication in any normal modal Hilbert
system (`A ⊢ (conjunct ps → φ) ↔ A ⊢ imply ps φ`). -/
theorem conjunct_imp_iff_imply {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    {φ : Formula I Var} :
    Derives A ((Formula.conjunct ps).imp φ) ↔ Derives A (Formula.imply ps φ) :=
  ⟨conjunct_to_imply, imply_to_conjunct⟩

/-- Equivalence of nonempty conjunction implication and iterated implication (`ps ≠ []`):
`A ⊢ (ψ₁ ∧ ... ∧ ψₖ → φ) ↔ A ⊢ ψ₁ → ... → ψₖ → φ`. -/
theorem conjNonempty_imp_iff_imply {A : Set (Formula I Var)} {ps : List (Formula I Var)}
    (hps : ps ≠ []) {φ : Formula I Var} :
    Derives A ((Formula.conjNonempty ps hps).imp φ) ↔ Derives A (Formula.imply ps φ) := by
  rw [← conjunct_imp_iff_imply]
  have heq := conjNonempty_iff_conjunct_taut ps hps
  constructor
  · exact fun h ↦ imp_trans (imp_of_iff_right (.taut heq)) h
  · exact fun h ↦ imp_trans (imp_of_iff_left (.taut heq)) h

/-- Forward distribution of $K_i$ over binary conjunction (`K_conjunction_in`):
`A ⊢ K_i (φ ∧ ψ) → (K_i φ ∧ K_i ψ)`. -/
theorem know_and {A : Set (Formula I Var)} (i : I) (φ ψ : Formula I Var) :
    Derives A ((Formula.know i (φ.and ψ)).imp ((Formula.know i φ).and (.know i ψ))) := by
  have h₁ : Derives A ((φ.and ψ).imp φ) := .taut fun v g ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]
    cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl
  have h₂ : Derives A ((φ.and ψ).imp ψ) := .taut fun v g ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]
    cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl
  exact imp_and (know_imp i h₁) (know_imp i h₂)

/-- Backward distribution of $K_i$ over binary conjunction (`K_conjunction_out`):
`A ⊢ (K_i φ ∧ K_i ψ) → K_i (φ ∧ ψ)`. -/
theorem and_know {A : Set (Formula I Var)} (i : I) (φ ψ : Formula I Var) :
    Derives A (((Formula.know i φ).and (.know i ψ)).imp (.know i (φ.and ψ))) := by
  have hpair : Derives A (φ.imp (ψ.imp (φ.and ψ))) := .taut fun v g ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]
    cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl
  exact and_imp (imp_trans (know_imp i hpair) (axK_imp i ψ (φ.and ψ)))

/-- Equivalence of $K_i (\varphi \land \psi)$ and $K_i \varphi \land K_i \psi$ in any normal modal
system. -/
theorem know_and_iff {A : Set (Formula I Var)} (i : I) (φ ψ : Formula I Var) :
    Derives A ((Formula.know i (φ.and ψ)).iff ((Formula.know i φ).and (.know i ψ))) :=
  iff_intro (know_and i φ ψ) (and_know i φ ψ)

/-- Forward distribution of $K_i$ over finite list conjunction (`K_conjunction_in_mult`):
`A ⊢ K_i (conjunct ps) → conjunct (ps.map (K_i ·))`. -/
theorem know_conjunct {A : Set (Formula I Var)} (i : I) (ps : List (Formula I Var)) :
    Derives A ((Formula.know i (Formula.conjunct ps)).imp
      (Formula.conjunct (ps.map (Formula.know i)))) := by
  induction ps with
  | nil =>
    exact .taut fun v g ↦ by
      simp only [Formula.conjunct_nil, List.map_nil, Formula.propEval_imp, Formula.propEval_top,
        Bool.or_true]
  | cons ψ ψs ih =>
    simp only [Formula.conjunct_cons, List.map_cons]
    have hfst : Derives A
        (((Formula.know i ψ).and (.know i (Formula.conjunct ψs))).imp (.know i ψ)) :=
      .taut fun v g ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_know]
        cases g (.know i ψ) <;> cases g (.know i (Formula.conjunct ψs)) <;> rfl
    have hsnd : Derives A
        (((Formula.know i ψ).and (.know i (Formula.conjunct ψs))).imp
          (Formula.conjunct (ψs.map (Formula.know i)))) :=
      and_imp (imply_cons_weaken (ps := [Formula.know i (Formula.conjunct ψs)]) (.know i ψ) ih)
    exact imp_trans (know_and i ψ (Formula.conjunct ψs)) (imp_and hfst hsnd)

/-- Backward distribution of $K_i$ over finite list conjunction (`K_conjunction_out_mult`):
`A ⊢ conjunct (ps.map (K_i ·)) → K_i (conjunct ps)`. -/
theorem conjunct_map_know {A : Set (Formula I Var)} (i : I) (ps : List (Formula I Var)) :
    Derives A ((Formula.conjunct (ps.map (Formula.know i))).imp
      (.know i (Formula.conjunct ps))) := by
  induction ps with
  | nil =>
    have htop : Derives A (.know i .top) := .nec i (.taut fun _ _ ↦ rfl)
    exact imply_cons_weaken (ps := []) .top htop
  | cons ψ ψs ih =>
    simp only [List.map_cons, Formula.conjunct_cons]
    have hfst : Derives A
        (((Formula.know i ψ).and (Formula.conjunct (ψs.map (Formula.know i)))).imp
          (.know i ψ)) :=
      .taut fun v g ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_know]
        cases g (.know i ψ) <;>
          cases (Formula.conjunct (ψs.map (Formula.know i))).propEval v g <;> rfl
    have hsnd : Derives A
        (((Formula.know i ψ).and (Formula.conjunct (ψs.map (Formula.know i)))).imp
          (.know i (Formula.conjunct ψs))) :=
      and_imp (imply_cons_weaken (ps := [Formula.conjunct (ψs.map (Formula.know i))])
        (.know i ψ) ih)
    exact imp_trans (imp_and hfst hsnd) (and_know i ψ (Formula.conjunct ψs))

/-- Equivalence of $K_i (\mathrm{conjunct}\; ps)$ and $\mathrm{conjunct} (ps.\mathrm{map}\; K_i)$
in any normal modal logic. -/
theorem know_conjunct_iff {A : Set (Formula I Var)} (i : I) (ps : List (Formula I Var)) :
    Derives A ((Formula.know i (Formula.conjunct ps)).iff
      (Formula.conjunct (ps.map (Formula.know i)))) :=
  iff_intro (know_conjunct i ps) (conjunct_map_know i ps)

/-- Equivalence of $K_i (\psi_1 \land \dots \land \psi_k)$ and
$K_i \psi_1 \land \dots \land K_i \psi_k$ for nonempty `ps` (`ps ≠ []`). -/
theorem know_conjNonempty_iff {A : Set (Formula I Var)} (i : I) (ps : List (Formula I Var))
    (hps : ps ≠ []) :
    Derives A ((Formula.know i (Formula.conjNonempty ps hps)).iff
      (Formula.conjNonempty (ps.map (Formula.know i))
        (fun h ↦ hps (List.map_eq_nil_iff.mp h)))) := by
  have hmap : ps.map (Formula.know i) ≠ [] := fun h ↦ hps (List.map_eq_nil_iff.mp h)
  have h₁ := conjNonempty_iff_conjunct_taut ps hps
  have h₂ := conjNonempty_iff_conjunct_taut (ps.map (Formula.know i)) hmap
  have hleft₁ : Derives A
      ((Formula.know i (Formula.conjNonempty ps hps)).imp
        (.know i (Formula.conjunct ps))) :=
    know_imp i (imp_of_iff_left (.taut h₁))
  have hleft₂ : Derives A
      ((Formula.know i (Formula.conjunct ps)).imp
        (.know i (Formula.conjNonempty ps hps))) :=
    know_imp i (imp_of_iff_right (.taut h₁))
  exact iff_intro
    (imp_trans hleft₁ (imp_trans (know_conjunct i ps) (imp_of_iff_right (.taut h₂))))
    (imp_trans (imp_of_iff_left (.taut h₂)) (imp_trans (conjunct_map_know i ps) hleft₂))

/-- Modal conjunction factoring law (`K_conj_imply_factor`): for arbitrary `I` and `Var`,
`A ⊢ (((K_i φ ∧ K_i ψ) → θ) → (K_i (φ ∧ ψ) → θ))`. -/
theorem know_and_imp_factor {A : Set (Formula I Var)} (i : I) (φ ψ θ : Formula I Var) :
    Derives A ((((Formula.know i φ).and (.know i ψ)).imp θ).imp
      ((Formula.know i (φ.and ψ)).imp θ)) :=
  imp_trans_left θ (know_and i φ ψ)

/-- Mixed knowledge-possibility interaction theorem (`K_thm`):
`A ⊢ (K_i φ ∧ L_i ψ) → L_i (φ ∧ ψ)` in any normal modal logic. -/
theorem know_and_dualKnow {A : Set (Formula I Var)} (i : I) (φ ψ : Formula I Var) :
    Derives A (((Formula.know i φ).and (.dualKnow i ψ)).imp (.dualKnow i (φ.and ψ))) := by
  have htaut : Derives A (φ.imp ((φ.and ψ).neg.imp ψ.neg)) := .taut fun v g ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and]
    cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl
  have h₁ : Derives A ((Formula.know i φ).imp
      ((Formula.know i (φ.and ψ).neg).imp (.know i ψ.neg))) :=
    imp_trans (know_imp i htaut) (axK_imp i (φ.and ψ).neg ψ.neg)
  have h₂ : Derives A ((Formula.know i φ).imp
      ((Formula.dualKnow i ψ).imp (.dualKnow i (φ.and ψ)))) :=
    imp_trans h₁ (.taut (duality_taut i (φ.and ψ).neg ψ))
  exact and_imp h₂

end Derives

end RewritingAndDerivedRules

/-! ### 2. Consistency, Maximal Consistent Sets, and Lindenbaum's Extension Lemma -/

section ConsistencyAndLindenbaum

variable {I : Type u} {Var : Type v}

/-- A set of formulas `Γ` is consistent with respect to axiom set `A` if no finite list of formulas
drawn from `Γ` derives `⊥` via `Formula.imply`. -/
def IsConsistent (A Γ : Set (Formula I Var)) : Prop :=
  ¬ ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps .bot)

lemma isConsistent_def (A Γ : Set (Formula I Var)) :
    IsConsistent A Γ =
      ¬ ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps .bot) := rfl

@[simp, grind =] theorem isConsistent_iff {A Γ : Set (Formula I Var)} :
    IsConsistent A Γ ↔
      ¬ ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps .bot) :=
  Iff.rfl

/-- A set of formulas `Γ` is maximal with respect to `A` if `Γ` contains every formula `φ` whose
insertion into `Γ` remains `A`-consistent. -/
def IsMaximal (A Γ : Set (Formula I Var)) : Prop :=
  ∀ φ : Formula I Var, IsConsistent A (insert φ Γ) → φ ∈ Γ

lemma isMaximal_def (A Γ : Set (Formula I Var)) :
    IsMaximal A Γ = ∀ φ : Formula I Var, IsConsistent A (insert φ Γ) → φ ∈ Γ := rfl

@[simp, grind =] theorem isMaximal_iff {A Γ : Set (Formula I Var)} :
    IsMaximal A Γ ↔ ∀ φ : Formula I Var, IsConsistent A (insert φ Γ) → φ ∈ Γ := Iff.rfl

/-- `Γ` is a maximal `A`-consistent set (`IsMCS A Γ`) if it is both `A`-consistent and
`A`-maximal. -/
def IsMCS (A Γ : Set (Formula I Var)) : Prop := IsConsistent A Γ ∧ IsMaximal A Γ

lemma isMCS_def (A Γ : Set (Formula I Var)) :
    IsMCS A Γ = (IsConsistent A Γ ∧ IsMaximal A Γ) := rfl

@[simp, grind =] theorem isMCS_iff {A Γ : Set (Formula I Var)} :
    IsMCS A Γ ↔ IsConsistent A Γ ∧ IsMaximal A Γ := Iff.rfl

/-- Anti-monotonicity of consistency: any subset of an `A`-consistent set is `A`-consistent. -/
theorem IsConsistent.mono {A Γ₁ Γ₂ : Set (Formula I Var)} (hsub : Γ₁ ⊆ Γ₂)
    (h₂ : IsConsistent A Γ₂) : IsConsistent A Γ₁ :=
  fun ⟨ps, hps, hd⟩ ↦ h₂ ⟨ps, fun ψ hψ ↦ hsub (hps ψ hψ), hd⟩

/-- `insert φ.neg Γ` is `A`-consistent iff no finite list of formulas from `Γ` derives `φ`. -/
theorem isConsistent_insert_neg_iff {A Γ : Set (Formula I Var)} {φ : Formula I Var} :
    IsConsistent A (insert φ.neg Γ) ↔
      ¬ ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps φ) := by
  classical
  constructor
  · rintro hcons ⟨ps, hps, hd⟩
    refine hcons ⟨φ.neg :: ps, ?_, Derives.imply_neg_bot_of_imply hd⟩
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hps ψ hmem)
  · rintro hn ⟨ps, hps, hd⟩
    let qs := ps.filter (fun ψ ↦ decide (ψ ≠ φ.neg))
    have hqs : ∀ ψ ∈ qs, ψ ∈ Γ := by
      intro ψ hψ
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hψ
      rcases Set.mem_insert_iff.mp (hps ψ hmem) with rfl | hΓ
      · exact False.elim (of_decide_eq_true hne rfl)
      · exact hΓ
    have hsub : ∀ ψ ∈ ps, ψ ∈ φ.neg :: qs := by
      intro ψ hψ
      by_cases heq : ψ = φ.neg
      · exact List.mem_cons.mpr (.inl heq)
      · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hψ, decide_eq_true heq⟩))
    exact hn ⟨qs, hqs, Derives.imply_of_neg_bot (Derives.imply_subset hsub hd)⟩

/-- `insert φ Γ` is `A`-consistent iff no finite list of formulas from `Γ` derives `φ.neg`. -/
theorem isConsistent_insert_iff {A Γ : Set (Formula I Var)} {φ : Formula I Var} :
    IsConsistent A (insert φ Γ) ↔
      ¬ ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps φ.neg) := by
  classical
  constructor
  · rintro hcons ⟨ps, hps, hd⟩
    have hd' : Derives A (Formula.imply (φ :: ps) .bot) := by
      refine .mp hd (.taut fun v g ↦ ?_)
      rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imply_eq_true_iff,
        Formula.propEval_imply_eq_true_iff]
      simp only [List.mem_cons, forall_eq_or_imp, Formula.propEval_neg, Formula.propEval_bot]
      intro h ⟨hφ, hps'⟩
      have hfalse := h hps'
      rw [hφ] at hfalse
      exact hfalse
    refine hcons ⟨φ :: ps, ?_, hd'⟩
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hps ψ hmem)
  · rintro hn ⟨ps, hps, hd⟩
    let qs := ps.filter (fun ψ ↦ decide (ψ ≠ φ))
    have hqs : ∀ ψ ∈ qs, ψ ∈ Γ := by
      intro ψ hψ
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hψ
      rcases Set.mem_insert_iff.mp (hps ψ hmem) with rfl | hΓ
      · exact False.elim (of_decide_eq_true hne rfl)
      · exact hΓ
    have hsub : ∀ ψ ∈ ps, ψ ∈ φ :: qs := by
      intro ψ hψ
      by_cases heq : ψ = φ
      · exact List.mem_cons.mpr (.inl heq)
      · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hψ, decide_eq_true heq⟩))
    have hd₁ : Derives A (Formula.imply (φ :: qs) .bot) := Derives.imply_subset hsub hd
    have hd₂ : Derives A (Formula.imply qs φ.neg) := by
      refine .mp hd₁ (.taut fun v g ↦ ?_)
      rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imply_eq_true_iff,
        Formula.propEval_imply_eq_true_iff]
      simp only [List.mem_cons, forall_eq_or_imp, Formula.propEval_neg, Formula.propEval_bot]
      intro h hqs'
      cases hφ : φ.propEval v g
      · rfl
      · exact False.elim (Bool.false_ne_true (h ⟨hφ, hqs'⟩))
    exact hn ⟨qs, hqs, hd₂⟩

private lemma exists_mem_of_subset_sUnion_chain {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ ps : List α, (∀ x ∈ ps, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ ps, x ∈ s
  | [], _ =>
    let ⟨s, hs⟩ := hne
    ⟨s, hs, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | x :: xs, hps => by
    obtain ⟨s₁, hs₁, hx⟩ := hps x List.mem_cons_self
    obtain ⟨s₂, hs₂, hxs⟩ :=
      exists_mem_of_subset_sUnion_chain hc hne xs fun y hy ↦ hps y (List.mem_cons_of_mem x hy)
    rcases hc.total hs₁ hs₂ with h₁₂ | h₂₁
    · exact ⟨s₂, hs₂, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h₁₂ hx
        · exact hxs y hy'⟩
    · exact ⟨s₁, hs₁, fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact h₂₁ (hxs y hy')⟩

/-- **Lindenbaum's Extension Lemma**: every `A`-consistent set of formulas `Γ` over arbitrary
agent and variable types `{I : Type u} {Var : Type v}` extends to a maximal `A`-consistent set
`Δ ⊇ Γ`. -/
theorem exists_isMCS_superset {A Γ : Set (Formula I Var)} (hΓ : IsConsistent A Γ) :
    ∃ Δ : Set (Formula I Var), Γ ⊆ Δ ∧ IsMCS A Δ := by
  let S : Set (Set (Formula I Var)) := {Θ | IsConsistent A Θ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro ⟨ps, hps, hd⟩
    obtain ⟨s, hs, hps_s⟩ := exists_mem_of_subset_sUnion_chain hc hne ps hps
    exact hcS hs ⟨ps, hps_s, hd⟩
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hchain Γ hΓ
  refine ⟨Δ, hΓΔ, hmax.prop, fun φ hcons ↦ ?_⟩
  have hΔeq : insert φ Δ = Δ :=
    (hmax.eq_of_subset hcons (Set.subset_insert φ Δ)).symm
  rw [← hΔeq]
  exact Set.mem_insert φ Δ

namespace IsMCS

/-- Every `A`-consistent set avoids `⊥`; in particular `⊥ ∉ Γ` for any maximal consistent set
`Γ`. -/
theorem not_bot_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) : Formula.bot ∉ Γ :=
  fun hbot ↦ hΓ.1 ⟨[.bot], by simp [hbot], Derives.imp_refl .bot⟩

/-- Every formula derivable in `Derives A` belongs to every maximal `A`-consistent set. -/
theorem mem_of_derives {A Γ : Set (Formula I Var)} {φ : Formula I Var} (hΓ : IsMCS A Γ)
    (hd : Derives A φ) : φ ∈ Γ := by
  refine hΓ.2 φ ?_
  rw [isConsistent_insert_iff]
  rintro ⟨ps, hps, hdneg⟩
  have hbot : Derives A (Formula.imply ps .bot) := by
    refine .mp hd (.mp hdneg (.taut fun v g ↦ ?_))
    rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imp_eq_true_iff,
      Formula.propEval_imply_eq_true_iff, Formula.propEval_imply_eq_true_iff]
    simp only [Formula.propEval_neg, Formula.propEval_bot]
    intro h₁ hφ hps'
    have hfalse := h₁ hps'
    rw [hφ] at hfalse
    exact hfalse
  exact hΓ.1 ⟨ps, hps, hbot⟩

/-- Every extra axiom `φ ∈ A` belongs to every maximal `A`-consistent set. -/
theorem ax_mem {A Γ : Set (Formula I Var)} {φ : Formula I Var} (hΓ : IsMCS A Γ) (hφ : φ ∈ A) :
    φ ∈ Γ :=
  hΓ.mem_of_derives (.ax hφ)

/-- Modus ponens closure of maximal `A`-consistent sets (`consequent_in_maximal`). -/
theorem mp_mem {A Γ : Set (Formula I Var)} {φ ψ : Formula I Var} (hΓ : IsMCS A Γ)
    (hφ : φ ∈ Γ) (himp : φ.imp ψ ∈ Γ) : ψ ∈ Γ := by
  refine hΓ.2 ψ ?_
  rw [isConsistent_insert_iff]
  rintro ⟨ps, hps, hdneg⟩
  have hbot : Derives A (Formula.imply (φ :: φ.imp ψ :: ps) .bot) := by
    refine .mp hdneg (.taut fun v g ↦ ?_)
    rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imply_eq_true_iff,
      Formula.propEval_imply_eq_true_iff]
    simp only [List.mem_cons, forall_eq_or_imp, Formula.propEval_imp, Formula.propEval_neg,
      Formula.propEval_bot]
    intro h ⟨h₁, h₂, hps'⟩
    have hψneg := h hps'
    cases hψ : ψ.propEval v g
    · rw [h₁, hψ] at h₂
      exact h₂
    · rw [hψ] at hψneg
      exact hψneg
  refine hΓ.1 ⟨φ :: φ.imp ψ :: ps, ?_, hbot⟩
  intro χ hχ
  rcases List.mem_cons.mp hχ with rfl | hχ'
  · exact hφ
  · rcases List.mem_cons.mp hχ' with rfl | hχ''
    · exact himp
    · exact hps χ hχ''

/-- `⊤ ∈ Γ` for every maximal consistent set `Γ`. -/
theorem top_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) : Formula.top ∈ Γ :=
  hΓ.mem_of_derives (.taut fun _ _ ↦ rfl)

/-- `φ` and `φ.neg` cannot both belong to a maximal consistent set `Γ`. -/
theorem not_and_neg_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) (φ : Formula I Var) :
    ¬ (φ ∈ Γ ∧ φ.neg ∈ Γ) :=
  fun ⟨hφ, hneg⟩ ↦ hΓ.not_bot_mem (hΓ.mp_mem hφ hneg)

/-- Negation completeness (`exactly_one_in_maximal`): `φ.neg ∈ Γ ↔ φ ∉ Γ`. -/
theorem neg_mem_iff_not_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ : Formula I Var} :
    φ.neg ∈ Γ ↔ φ ∉ Γ := by
  refine ⟨fun hneg hφ ↦ hΓ.not_and_neg_mem φ ⟨hφ, hneg⟩, fun hnφ ↦ hΓ.2 φ.neg ?_⟩
  rw [isConsistent_insert_neg_iff]
  rintro ⟨ps, hps, hd⟩
  have hcons : IsConsistent A (insert φ Γ) := by
    rw [isConsistent_insert_iff]
    rintro ⟨qs, hqs, hdneg⟩
    have hbot : Derives A (Formula.imply (ps ++ qs) .bot) := by
      refine .mp hdneg (.mp hd (.taut fun v g ↦ ?_))
      rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imp_eq_true_iff,
        Formula.propEval_imply_eq_true_iff, Formula.propEval_imply_eq_true_iff,
        Formula.propEval_imply_eq_true_iff]
      simp only [Formula.propEval_neg, Formula.propEval_bot, List.mem_append]
      intro h₁ h₂ hall
      have ht := h₁ fun ψ hψ ↦ hall ψ (.inl hψ)
      have hf := h₂ fun ψ hψ ↦ hall ψ (.inr hψ)
      rw [ht] at hf
      exact hf
    refine hΓ.1 ⟨ps ++ qs, ?_, hbot⟩
    intro ψ hψ
    rcases List.mem_append.mp hψ with h₁ | h₂
    · exact hps ψ h₁
    · exact hqs ψ h₂
  exact hnφ (hΓ.2 φ hcons)

/-- Contraposed negation completeness: `φ ∉ Γ ↔ φ.neg ∈ Γ`. -/
theorem not_mem_iff_neg_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ : Formula I Var} :
    φ ∉ Γ ↔ φ.neg ∈ Γ :=
  (hΓ.neg_mem_iff_not_mem).symm

/-- Closure of maximal consistent sets under binary conjunction (`mcs_conjunction`). -/
theorem and_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ ψ : Formula I Var}
    (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ) : φ.and ψ ∈ Γ := by
  have hpair : φ.imp (ψ.imp (φ.and ψ)) ∈ Γ :=
    hΓ.mem_of_derives (.taut fun v g ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl)
  exact hΓ.mp_mem hψ (hΓ.mp_mem hφ hpair)

/-- Conjunction membership iff both conjuncts belong to `Γ`. -/
theorem and_mem_iff {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ ψ : Formula I Var} :
    φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  refine ⟨fun hand ↦ ⟨?_, ?_⟩, fun ⟨hφ, hψ⟩ ↦ hΓ.and_mem hφ hψ⟩
  · exact hΓ.mp_mem hand (hΓ.mem_of_derives (.taut fun v g ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl))
  · exact hΓ.mp_mem hand (hΓ.mem_of_derives (.taut fun v g ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]
      cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl))

/-- Disjunction membership iff at least one disjunct belongs to `Γ`. -/
theorem or_mem_iff {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ ψ : Formula I Var} :
    φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  constructor
  · intro hor
    by_contra hnor
    push Not at hnor
    have hnegφ : φ.neg ∈ Γ := hΓ.neg_mem_iff_not_mem.mpr hnor.1
    have hnegψ : ψ.neg ∈ Γ := hΓ.neg_mem_iff_not_mem.mpr hnor.2
    have hbot_imp : (φ.or ψ).imp (φ.neg.imp (ψ.neg.imp .bot)) ∈ Γ :=
      hΓ.mem_of_derives (.taut fun v g ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_neg,
          Formula.propEval_bot]
        cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl)
    exact hΓ.not_bot_mem (hΓ.mp_mem hnegψ (hΓ.mp_mem hnegφ (hΓ.mp_mem hor hbot_imp)))
  · rintro (hφ | hψ)
    · exact hΓ.mp_mem hφ (hΓ.mem_of_derives (.taut fun v g ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or]
        cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl))
    · exact hΓ.mp_mem hψ (hΓ.mem_of_derives (.taut fun v g ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or]
        cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl))

/-- Implication membership iff material implication holds on membership in `Γ`. -/
theorem imp_mem_iff {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ ψ : Formula I Var} :
    φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  refine ⟨fun himp hφ ↦ hΓ.mp_mem hφ himp, fun h ↦ ?_⟩
  by_cases hφ : φ ∈ Γ
  · have hψ : ψ ∈ Γ := h hφ
    exact hΓ.mp_mem hψ (hΓ.mem_of_derives (.taut fun v g ↦ by
      simp only [Formula.propEval_imp]
      cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl))
  · have hnegφ : φ.neg ∈ Γ := hΓ.neg_mem_iff_not_mem.mpr hφ
    exact hΓ.mp_mem hnegφ (hΓ.mem_of_derives (.taut fun v g ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg]
      cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl))

/-- Biconditional membership iff `φ ∈ Γ ↔ ψ ∈ Γ`. -/
theorem iff_mem_iff {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {φ ψ : Formula I Var} :
    φ.iff ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  rw [Formula.iff_def, hΓ.and_mem_iff, hΓ.imp_mem_iff, hΓ.imp_mem_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

/-- Dual modality membership: `L_i φ ∈ Γ ↔ K_i (¬φ) ∉ Γ`. -/
theorem dualKnow_mem_iff {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {i : I}
    {φ : Formula I Var} : Formula.dualKnow i φ ∈ Γ ↔ Formula.know i φ.neg ∉ Γ :=
  hΓ.neg_mem_iff_not_mem

/-- Closure of maximal consistent sets under finite list conjunctions (`mcs_conjunction_mult`). -/
theorem conjunct_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {ps : List (Formula I Var)}
    (hps : ∀ ψ ∈ ps, ψ ∈ Γ) : Formula.conjunct ps ∈ Γ := by
  induction ps with
  | nil => exact hΓ.top_mem
  | cons ψ ψs ih =>
    exact hΓ.and_mem (hps ψ List.mem_cons_self)
      (ih fun χ hχ ↦ hps χ (List.mem_cons_of_mem ψ hχ))

/-- Closure of maximal consistent sets under nonempty conjunctions (`ps ≠ []`). -/
theorem conjNonempty_mem {A Γ : Set (Formula I Var)} (hΓ : IsMCS A Γ) {ps : List (Formula I Var)}
    (hne : ps ≠ []) (hps : ∀ ψ ∈ ps, ψ ∈ Γ) : Formula.conjNonempty ps hne ∈ Γ := by
  exact (hΓ.iff_mem_iff.mp
    (hΓ.mem_of_derives (.taut (conjNonempty_iff_conjunct_taut ps hne)))).mpr
    (hΓ.conjunct_mem hps)

end IsMCS

end ConsistencyAndLindenbaum

/-! ### 3. Canonical Model, Truth Lemma, and Completeness of `SystemK` and `SystemS4` -/

section CanonicalModelAndCompleteness

variable {I : Type u} {Var : Type v}

/-- Carrier type of maximal `A`-consistent sets of formulas (`MCS A`). -/
abbrev MCS (A : Set (Formula I Var)) : Type (max u v) :=
  {Γ : Set (Formula I Var) // IsMCS A Γ}

/-- Set of formulas known by agent `i` in `Γ`: `{φ | K_i φ ∈ Γ}`. -/
def known (Γ : Set (Formula I Var)) (i : I) : Set (Formula I Var) :=
  {φ | Formula.know i φ ∈ Γ}

lemma known_def (Γ : Set (Formula I Var)) (i : I) :
    known Γ i = {φ | Formula.know i φ ∈ Γ} := rfl

@[simp, grind =] theorem mem_known_iff {Γ : Set (Formula I Var)} {i : I} {φ : Formula I Var} :
    φ ∈ known Γ i ↔ Formula.know i φ ∈ Γ := Iff.rfl

/-- Canonical multi-agent `SetRel` frame on `MCS A`, relating `(V, W)` under agent `i` iff
`known V.1 i ⊆ W.1`. -/
def canonicalFrame (A : Set (Formula I Var)) : I → SetRel (MCS A) (MCS A) :=
  fun i ↦ {p | known p.1.1 i ⊆ p.2.1}

lemma canonicalFrame_def (A : Set (Formula I Var)) :
    canonicalFrame A = fun i ↦ {p | known p.1.1 i ⊆ p.2.1} := rfl

@[simp, grind =] theorem mem_canonicalFrame_iff {A : Set (Formula I Var)} {i : I}
    {V W : MCS A} : (V, W) ∈ canonicalFrame A i ↔ known V.1 i ⊆ W.1 := Iff.rfl

/-- Canonical propositional valuation on `MCS A`, assigning `x` to `{V | .var x ∈ V.1}`. -/
def canonicalVal (A : Set (Formula I Var)) : Var → Set (MCS A) :=
  fun x ↦ {V | .var x ∈ V.1}

lemma canonicalVal_def (A : Set (Formula I Var)) :
    canonicalVal A = fun x ↦ {V | .var x ∈ V.1} := rfl

@[simp, grind =] theorem mem_canonicalVal_iff {A : Set (Formula I Var)} {x : Var}
    {V : MCS A} : V ∈ canonicalVal A x ↔ .var x ∈ V.1 := Iff.rfl

/-- Subcarrier canonical `KripkeModel` over `Set (Formula I Var)` with active world set
`{Γ | IsMCS A Γ}`, matching Isabelle's `Kripke (mcss A) pi (reach A)`. -/
def canonicalKripkeModel (A : Set (Formula I Var)) :
    KripkeModel I Var (Set (Formula I Var)) where
  worlds := {Γ | IsMCS A Γ}
  val Γ x := .var x ∈ Γ
  acc i Γ := {Δ | known Γ i ⊆ Δ}

@[simp, grind =] theorem canonicalKripkeModel_worlds (A : Set (Formula I Var)) :
    (canonicalKripkeModel A).worlds = {Γ | IsMCS A Γ} := rfl

@[simp, grind =] theorem canonicalKripkeModel_val (A : Set (Formula I Var))
    (Γ : Set (Formula I Var)) (x : Var) :
    (canonicalKripkeModel A).val Γ x ↔ .var x ∈ Γ := Iff.rfl

@[simp, grind =] theorem canonicalKripkeModel_acc (A : Set (Formula I Var)) (i : I)
    (Γ : Set (Formula I Var)) :
    (canonicalKripkeModel A).acc i Γ = {Δ | known Γ i ⊆ Δ} := rfl

/-- `(canonicalKripkeModel A).toFrame` coincides definitionally with `canonicalFrame A`. -/
theorem canonicalKripkeModel_toFrame_eq (A : Set (Formula I Var)) :
    (canonicalKripkeModel A).toFrame = canonicalFrame A := rfl

/-- `(canonicalKripkeModel A).toVal` coincides definitionally with `canonicalVal A`. -/
theorem canonicalKripkeModel_toVal_eq (A : Set (Formula I Var)) :
    (canonicalKripkeModel A).toVal = canonicalVal A := rfl

/-- Canonical dual reachability (`reach_dualK`): if `(V, W) ∈ canonicalFrame A i` and
`φ ∈ W.1`, then `L_i φ ∈ V.1`. -/
theorem reach_dualK {A : Set (Formula I Var)} {i : I} {V W : MCS A}
    (hVW : (V, W) ∈ canonicalFrame A i) {φ : Formula I Var} (hφ : φ ∈ W.1) :
    Formula.dualKnow i φ ∈ V.1 := by
  rw [V.2.dualKnow_mem_iff]
  intro hknow
  exact W.2.not_and_neg_mem φ ⟨hφ, hVW hknow⟩

/-- **Modal Existence Lemma** (`dual_reach`): if `L_i φ ∈ V.1` in `MCS A`, there exists an
`i`-accessible maximal `A`-consistent set `W` containing `φ`. -/
theorem dual_reach {A : Set (Formula I Var)} {i : I} {V : MCS A} {φ : Formula I Var}
    (hL : Formula.dualKnow i φ ∈ V.1) :
    ∃ W : MCS A, (V, W) ∈ canonicalFrame A i ∧ φ ∈ W.1 := by
  have hcons : IsConsistent A (insert φ (known V.1 i)) := by
    rw [isConsistent_insert_iff]
    rintro ⟨qs, hqs, hdneg⟩
    have hconj : Derives A ((Formula.conjunct qs).imp φ.neg) :=
      Derives.imply_to_conjunct hdneg
    have hknow_imp : Derives A
        ((Formula.conjunct (qs.map (Formula.know i))).imp (.know i φ.neg)) :=
      Derives.imp_trans (Derives.conjunct_map_know i qs) (Derives.know_imp i hconj)
    have hmem_map : ∀ χ ∈ qs.map (Formula.know i), χ ∈ V.1 := by
      intro χ hχ
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
      exact hqs ψ hψ
    have hconj_mem : Formula.conjunct (qs.map (Formula.know i)) ∈ V.1 :=
      V.2.conjunct_mem hmem_map
    have hknow_neg : Formula.know i φ.neg ∈ V.1 :=
      V.2.mp_mem hconj_mem (V.2.mem_of_derives hknow_imp)
    exact (V.2.dualKnow_mem_iff.mp hL) hknow_neg
  obtain ⟨Δ, hsub, hΔ⟩ := exists_isMCS_superset hcons
  exact ⟨⟨Δ, hΔ⟩, fun ψ hψ ↦ hsub (Set.mem_insert_of_mem φ hψ), hsub (Set.mem_insert φ _)⟩

/-- Canonical box characterization: `(∀ W, (V, W) ∈ canonicalFrame A i → φ ∈ W.1) ↔ K_i φ ∈ V.1`. -/
theorem forall_canonicalFrame_iff_know_mem {A : Set (Formula I Var)} {i : I} {V : MCS A}
    {φ : Formula I Var} :
    (∀ W : MCS A, (V, W) ∈ canonicalFrame A i → φ ∈ W.1) ↔ Formula.know i φ ∈ V.1 := by
  refine ⟨fun hall ↦ ?_, fun hknow W hVW ↦ hVW hknow⟩
  by_contra hnot
  have hL : Formula.dualKnow i φ.neg ∈ V.1 := by
    rw [V.2.dualKnow_mem_iff]
    intro hknow_neg_neg
    have hknow_φ : Formula.know i φ ∈ V.1 :=
      V.2.mp_mem hknow_neg_neg (V.2.mem_of_derives (Derives.know_imp i (Derives.dne φ)))
    exact hnot hknow_φ
  obtain ⟨W, hVW, hnegφ⟩ := dual_reach hL
  exact W.2.not_and_neg_mem φ ⟨hall W hVW, hnegφ⟩

/-- **Truth Lemma** on `(canonicalFrame A, canonicalVal A)`: a formula holds at a canonical world
`V : MCS A` if and only if it belongs to `V.1`. -/
@[simp, grind =] theorem satisfies_canonicalFrame_iff (A : Set (Formula I Var)) (V : MCS A)
    (φ : Formula I Var) :
    φ.Satisfies (canonicalFrame A) (canonicalVal A) V ↔ φ ∈ V.1 := by
  induction φ generalizing V with
  | bot =>
    simp only [Formula.satisfies_bot, false_iff]
    exact V.2.not_bot_mem
  | var x => rfl
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [Formula.satisfies_or, ih₁, ih₂, V.2.or_mem_iff]
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [Formula.satisfies_and, ih₁, ih₂, V.2.and_mem_iff]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [Formula.satisfies_imp, ih₁, ih₂, V.2.imp_mem_iff]
  | know i ψ ih =>
    simp only [Formula.satisfies_know, ih]
    exact forall_canonicalFrame_iff_know_mem

/-- **Truth Lemma** for the subcarrier Kripke structure `canonicalKripkeModel A`: at any maximal
`A`-consistent world `Γ`, `(canonicalKripkeModel A).Satisfies Γ φ ↔ φ ∈ Γ`. -/
theorem satisfies_canonicalKripkeModel_iff {A : Set (Formula I Var)} {Γ : Set (Formula I Var)}
    (hΓ : IsMCS A Γ) (φ : Formula I Var) :
    (canonicalKripkeModel A).Satisfies Γ φ ↔ φ ∈ Γ := by
  rw [← (canonicalKripkeModel A).satisfies_toFrame_iff ⟨Γ, hΓ⟩ φ]
  exact satisfies_canonicalFrame_iff A ⟨Γ, hΓ⟩ φ

/-- General canonical strong completeness helper: if every `V : MCS A` satisfying all formulas of
`Γ` also satisfies `φ`, then some finite list `ps` of formulas in `Γ` satisfies
`Derives A (Formula.imply ps φ)`. -/
theorem exists_imply_of_canonical_entails {A Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hent : ∀ V : MCS A,
      (∀ ψ ∈ Γ, ψ.Satisfies (canonicalFrame A) (canonicalVal A) V) →
        φ.Satisfies (canonicalFrame A) (canonicalVal A) V) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps φ) := by
  by_contra hno
  have hcons : IsConsistent A (insert φ.neg Γ) := isConsistent_insert_neg_iff.mpr hno
  obtain ⟨Δ, hsub, hΔ⟩ := exists_isMCS_superset hcons
  let V : MCS A := ⟨Δ, hΔ⟩
  have hΓV : ∀ ψ ∈ Γ, ψ.Satisfies (canonicalFrame A) (canonicalVal A) V := by
    intro ψ hψ
    rw [satisfies_canonicalFrame_iff]
    exact hsub (Set.mem_insert_of_mem φ.neg hψ)
  have hφV : φ ∈ Δ := (satisfies_canonicalFrame_iff A V φ).mp (hent V hΓV)
  have hnegV : φ.neg ∈ Δ := hsub (Set.mem_insert φ.neg Γ)
  exact hΔ.not_and_neg_mem φ ⟨hφV, hnegV⟩

/-- Canonical reflexivity under `AxT`: whenever `AxT ⊆ A`, `canonicalFrame A` is reflexive. -/
theorem isReflexiveFrame_canonicalFrame {A : Set (Formula I Var)} (hT : AxT ⊆ A) :
    IsReflexiveFrame (canonicalFrame A) := by
  rw [isReflexiveFrame_iff]
  intro i V φ hknow
  exact V.2.mp_mem hknow (V.2.ax_mem (hT ⟨i, φ, rfl⟩))

/-- Subcarrier canonical Kripke model reflexivity under `AxT` (`mcs_T_reflexive`). -/
theorem isReflexive_canonicalKripkeModel {A : Set (Formula I Var)} (hT : AxT ⊆ A) :
    (canonicalKripkeModel A).IsReflexive :=
  ((canonicalKripkeModel A).isReflexiveFrame_toFrame_iff).mp (isReflexiveFrame_canonicalFrame hT)

/-- Canonical transitivity under `Ax4`: whenever `Ax4 ⊆ A`, `canonicalFrame A` is transitive. -/
theorem isTransitiveFrame_canonicalFrame {A : Set (Formula I Var)} (h4 : Ax4 ⊆ A) :
    IsTransitiveFrame (canonicalFrame A) := by
  rw [isTransitiveFrame_iff]
  intro i V W U hVW hWU φ hknow
  have hkk : Formula.know i (.know i φ) ∈ V.1 :=
    V.2.mp_mem hknow (V.2.ax_mem (h4 ⟨i, φ, rfl⟩))
  exact hWU (hVW hkk)

/-- Subcarrier canonical Kripke model transitivity under `Ax4` (`mcs_K4_transitive`). -/
theorem isTransitive_canonicalKripkeModel {A : Set (Formula I Var)} (h4 : Ax4 ⊆ A) :
    (canonicalKripkeModel A).IsTransitive :=
  ((canonicalKripkeModel A).isTransitiveFrame_toFrame_iff).mp (isTransitiveFrame_canonicalFrame h4)

/-! #### Soundness and Completeness of `SystemK` -/

/-- Strong completeness of `SystemK` over `SetRel` frames: if `Γ` semantically entails `φ` across
all multi-agent frames on universe `max u v`, then `SystemK` derives `Formula.imply ps φ` for some
finite list `ps` of formulas in `Γ`. -/
theorem imply_completeness_systemK {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W) (π : Var → Set W) (w : W),
      (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemK (Formula.imply ps φ) :=
  exists_imply_of_canonical_entails (A := ∅) fun V hΓ ↦
    hvalid (MCS ∅) (canonicalFrame ∅) (canonicalVal ∅) V hΓ

/-- Strong completeness of `SystemK` over subcarrier `KripkeModel`s on `Set (Formula I Var)`. -/
theorem imply_completeness_systemK_kripkeModels {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemK (Formula.imply ps φ) := by
  refine exists_imply_of_canonical_entails (A := ∅) fun V hΓ ↦ ?_
  rw [satisfies_canonicalFrame_iff, ← satisfies_canonicalKripkeModel_iff V.2]
  exact hvalid (canonicalKripkeModel ∅) V.1 V.2 fun ψ hψ ↦
    (satisfies_canonicalKripkeModel_iff V.2 ψ).mpr
      ((satisfies_canonicalFrame_iff ∅ V ψ).mp (hΓ ψ hψ))

/-- Weak completeness of `SystemK` over `SetRel` frames. -/
theorem completeness_systemK {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W), φ.ValidOnFrame R) :
    SystemK φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemK (Γ := ∅) (φ := φ)
    fun W R π w _ ↦ hvalid W R π w
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Weak completeness of `SystemK` over subcarrier `KripkeModel`s. -/
theorem completeness_systemK_kripkeModels {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds, M.Satisfies w φ) :
    SystemK φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemK_kripkeModels (Γ := ∅) (φ := φ)
    fun M w hw _ ↦ hvalid M w hw
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Soundness and completeness of `SystemK` with respect to the class of all multi-agent frames. -/
theorem validAllFrames_iff_systemK {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (R : I → SetRel W W), φ.ValidOnFrame R) ↔ SystemK φ :=
  ⟨completeness_systemK, fun h _ R ↦ h.sound R⟩

/-- Soundness and completeness of `SystemK` with respect to all subcarrier `KripkeModel`s over
`Set (Formula I Var)`. -/
theorem validAllKripkeModels_iff_systemK {φ : Formula I Var} :
    (∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds, M.Satisfies w φ) ↔
      SystemK φ :=
  ⟨completeness_systemK_kripkeModels,
    fun h _ ↦ h.sound_kripkeModel fun _ hχ ↦ False.elim hχ⟩

/-! #### Soundness and Completeness of `SystemS4` -/

/-- Strong completeness of `SystemS4` over reflexive and transitive `SetRel` frames: for arbitrary
`I : Type u` and `Var : Type v`, semantic consequence over reflexive transitive frames implies
finite derivability in `SystemS4`. -/
theorem imply_completeness_systemS4 {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsReflexiveFrame R → IsTransitiveFrame R →
        (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemS4 (Formula.imply ps φ) :=
  exists_imply_of_canonical_entails (A := AxS4) fun V hΓ ↦
    hvalid (MCS AxS4) (canonicalFrame AxS4) (canonicalVal AxS4) V
      (isReflexiveFrame_canonicalFrame Set.subset_union_left)
      (isTransitiveFrame_canonicalFrame Set.subset_union_right)
      hΓ

/-- Strong completeness of `SystemS4` over reflexive and transitive subcarrier `KripkeModel`s on
`Set (Formula I Var)`. -/
theorem imply_completeness_systemS4_kripkeModels {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsReflexive → M.IsTransitive → (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemS4 (Formula.imply ps φ) := by
  refine exists_imply_of_canonical_entails (A := AxS4) fun V hΓ ↦ ?_
  rw [satisfies_canonicalFrame_iff, ← satisfies_canonicalKripkeModel_iff V.2]
  exact hvalid (canonicalKripkeModel AxS4) V.1 V.2
    (isReflexive_canonicalKripkeModel Set.subset_union_left)
    (isTransitive_canonicalKripkeModel Set.subset_union_right)
    fun ψ hψ ↦ (satisfies_canonicalKripkeModel_iff V.2 ψ).mpr
      ((satisfies_canonicalFrame_iff AxS4 V ψ).mp (hΓ ψ hψ))

/-- Weak completeness of `SystemS4` over reflexive and transitive `SetRel` frames. -/
theorem completeness_systemS4 {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsReflexiveFrame R → IsTransitiveFrame R → φ.ValidOnFrame R) :
    SystemS4 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS4 (Γ := ∅) (φ := φ)
    fun W R π w hrefl htrans _ ↦ hvalid W R hrefl htrans π w
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Weak completeness of `SystemS4` over reflexive and transitive subcarrier `KripkeModel`s. -/
theorem completeness_systemS4_kripkeModels {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsReflexive → M.IsTransitive → M.Satisfies w φ) :
    SystemS4 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS4_kripkeModels (Γ := ∅) (φ := φ)
    fun M w hw hrefl htrans _ ↦ hvalid M w hw hrefl htrans
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Soundness and completeness of `SystemS4` with respect to all reflexive and transitive
multi-agent `SetRel` frames. -/
theorem validS4Frames_iff_systemS4 {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsReflexiveFrame R → IsTransitiveFrame R → φ.ValidOnFrame R) ↔ SystemS4 φ :=
  ⟨completeness_systemS4, fun h _ _ hrefl htrans ↦ h.sound hrefl htrans⟩

/-- Soundness and completeness of `SystemS4` with respect to all reflexive and transitive
subcarrier `KripkeModel`s over `Set (Formula I Var)`. -/
theorem validS4KripkeModels_iff_systemS4 {φ : Formula I Var} :
    (∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsReflexive → M.IsTransitive → M.Satisfies w φ) ↔ SystemS4 φ := by
  refine ⟨completeness_systemS4_kripkeModels, fun h M w hw hrefl htrans ↦ ?_⟩
  rw [← M.satisfies_toFrame_iff ⟨w, hw⟩ φ]
  exact h.sound (M.isReflexiveFrame_toFrame_iff.mpr hrefl)
    (M.isTransitiveFrame_toFrame_iff.mpr htrans) M.toVal ⟨w, hw⟩

end CanonicalModelAndCompleteness

end Papers.arxiv_2404_14919
