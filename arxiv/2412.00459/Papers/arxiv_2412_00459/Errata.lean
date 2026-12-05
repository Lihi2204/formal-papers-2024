module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Natural
   Deduction systems for some weak Subintuitionistic Logics", arXiv:2412.00459,
   https://arxiv.org/abs/2412.00459. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00459.Hilbert
public import Papers.arxiv_2412_00459.NatDed
public import Mathlib.Basic.Countable.Defs

import Mathlib.Data.Fintype.EquivFin

/-!
# Formalization Notes Counterexamples and Normalization Refutations for Weak Subintuitionistic
Logics

Formalizes explicit counterexamples for the clerical source discrepancies and full
standard-Lean-axiom
refutations of the claimed normalization theorems in Fatemeh Shirmohammadzadeh Maleki, *Natural
Deduction systems for some weak Subintuitionistic Logics* (`arXiv:2412.00459v1`), over an
arbitrary universe-polymorphic propositional variable carrier `P : Type u`.

## Main declarations

- Part A (Case-1 source discrepancy counterexamples):
  - `NatDedLitOrDeriv`, `not_consistent_natDedLitOrDeriv`.
  - `NatDedLitNDeriv`, `natDedLitNDeriv_le_eval`, `not_hilbert_to_natDedLitN`.
  - `NatDedLitN2Deriv`, `natDedLitN2Deriv_le_eval`, `not_hilbert_to_natDedLitN2`.
  - `not_natDedProves_WFN2_to_hilbertProves_WFN`.
  - `not_natDedProves_WFC_to_hilbertProves_WFD`.
- Part B (Standing-hypothesis non-vacuity and Case-2 refutations of `IsNormal` normalization):
  - `standing_hypotheses_nonvacuous`.
  - `badDisjLeft`, `badDisjRight`, `badPremise`, `badOpenGoal`, `badClosedFormula`.
  - `natDedClosed_badClosedFormula`, `not_normal_natDedDeriv_badOpenGoal`,
    `not_normal_natDedDeriv_badClosedFormula`.
  - `not_closed_normalizable_of_hasImpTr_eq_false`, `not_normalizable_of_hasImpTr_eq_false`.
  - `not_normalizable_WF`, `not_normalizable_WFN`, `not_normalizable_WFN2`,
    `not_normalizable_WFHatC`, `not_normalizable_WFHatD`, `not_normalizable_WFC`,
    `not_normalizable_WFD`, together with `_of_nonempty` and `not_closed_normalizable_*` variants.

## Source correspondence

- `Final-natural_deduction.tex` (`arXiv:2412.00459v1`):
  - Figure 2 (`\label{fig:natded:wf}`, line 222): `NatDedLitOrDeriv`,
    `not_consistent_natDedLitOrDeriv`.
  - Subsection 3.2 (lines 486–510, 516, 534): `NatDedLitNDeriv`, `not_hilbert_to_natDedLitN`.
  - Subsection 3.3 (lines 543–559, 564): `NatDedLitN2Deriv`, `not_hilbert_to_natDedLitN2`.
  - Subsection 3.3 (line 573): `not_natDedProves_WFN2_to_hilbertProves_WFN`.
  - Subsection 3.7 (line 727): `not_natDedProves_WFC_to_hilbertProves_WFD`.
  - Section 4 (Theorems `\ref{normal}` at line 819, `\ref{normm}` at line 872, line 965,
    `\ref{normmm}` at line 975, line 1017, line 1026, line 1102): `standing_hypotheses_nonvacuous`
    and `not_normalizable_*` / `not_closed_normalizable_*` for all seven logics lacking
    `(\to_{tr} I)`.

## Formalization Notes

- Clerical errata (Part A): Figure 2 prints `A_1 \wedge A_2` as the conclusion of `(\vee I)_i`
  (making the literal calculus inconsistent); the rule displays for `(\to_N I)` and `(\to_{N_2} I)`
  omit discharged assumptions `[A]` and `[C]` needed in Theorems `\ref{22}` and its `WF_{N_2}`
  counterpart; and two subsection equivalence statements print `H WF_N` (line 573) and `N WFC`
  (line 727) instead of `H WF_{N_2}` and `N WFD`.
- Normalization refutations (Part B): For every system without `(\to_{tr} I)` (`WF`, `WF_N`,
  `WF_{N_2}`, `WF\widehat{C}`, `WF\widehat{D}`, `WFC`, `WFD`), the Section 4 normalization proofs
  assume the minor premise `A \to B` of a cut at `(\to E)` is derived by `(\to I)` rather than
  projected from an open assumption. The closed theorem `badClosedFormula p` has no normal
  derivation, refuting normalization for all seven systems on any nonempty atom type `P`.
-/

public section

namespace Papers.arxiv_2412_00459

universe u

/-! ### Part A: Case-1 Clerical Source Discrepancy Counterexamples -/

/-- Literal formalization of the printed natural deduction rules for `WF` with the disjunction
introduction conclusion printed as `A.and B` rather than `A.or B`. -/
inductive NatDedLitOrDeriv {P : Type u} : Set (IntFormula P) → IntFormula P → Type u where
  /-- Uncancelled single-formula assumption `A`. -/
  | hyp (A : IntFormula P) : NatDedLitOrDeriv {A} A
  /-- Conjunction introduction `(\wedge I)`. -/
  | andIntro {Δ₁ Δ₂ : Set (IntFormula P)} {A B : IntFormula P} :
      NatDedLitOrDeriv Δ₁ A → NatDedLitOrDeriv Δ₂ B → NatDedLitOrDeriv (Δ₁ ∪ Δ₂) (A.and B)
  /-- Left conjunction elimination `(\wedge E)_1`. -/
  | andElimLeft {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitOrDeriv Δ (A.and B)) : NatDedLitOrDeriv Δ A
  /-- Right conjunction elimination `(\wedge E)_2`. -/
  | andElimRight {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitOrDeriv Δ (A.and B)) : NatDedLitOrDeriv Δ B
  /-- Printed left disjunction introduction concluding `A.and B` from `A`. -/
  | orIntroLeft_typo {Δ : Set (IntFormula P)} {A : IntFormula P} (B : IntFormula P) :
      NatDedLitOrDeriv Δ A → NatDedLitOrDeriv Δ (A.and B)
  /-- Printed right disjunction introduction concluding `A.and B` from `B`. -/
  | orIntroRight_typo {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P} :
      NatDedLitOrDeriv Δ B → NatDedLitOrDeriv Δ (A.and B)
  /-- Disjunction elimination `(\vee E)`. -/
  | orElim {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
      (maj : NatDedLitOrDeriv Δ₀ (A.or B)) (min₁ : NatDedLitOrDeriv Δ₁ C)
      (min₂ : NatDedLitOrDeriv Δ₂ C) : NatDedLitOrDeriv (Δ₀ ∪ (Δ₁ \ {A}) ∪ (Δ₂ \ {B})) C
  /-- Ex falso quodlibet `(\bot)`. -/
  | botElim {Δ : Set (IntFormula P)} (A : IntFormula P) :
      NatDedLitOrDeriv Δ .bot → NatDedLitOrDeriv Δ A
  /-- Restricted implication introduction `(\to I)`. -/
  | impIntro {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P}
      (d : NatDedLitOrDeriv Δ B) (h : Δ ⊆ {A}) : NatDedLitOrDeriv ∅ (A.imp B)
  /-- Restricted implication elimination `(\to E)`. -/
  | impElim {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitOrDeriv ∅ (A.imp B)) (min : NatDedLitOrDeriv Δ A) : NatDedLitOrDeriv Δ B
  /-- Right-congruence implication introduction `(\to I_1)`. -/
  | impIntro1 (A : IntFormula P) {B D : IntFormula P} {Δ₁ Δ₂ : Set (IntFormula P)}
      (d₁ : NatDedLitOrDeriv Δ₁ D) (d₂ : NatDedLitOrDeriv Δ₂ B)
      (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) : NatDedLitOrDeriv ∅ ((A.imp B).imp (A.imp D))
  /-- Left-congruence implication introduction `(\to I_2)`. -/
  | impIntro2 (A : IntFormula P) {B D : IntFormula P} {Δ₁ Δ₂ : Set (IntFormula P)}
      (d₁ : NatDedLitOrDeriv Δ₁ D) (d₂ : NatDedLitOrDeriv Δ₂ B)
      (h₁ : Δ₁ ⊆ {B}) (h₂ : Δ₂ ⊆ {D}) : NatDedLitOrDeriv ∅ ((B.imp A).imp (D.imp A))

/-- Under the literal printed conclusion `A_1 \wedge A_2` for `(\vee I)_i`, `⊥` is derivable from
no assumptions, refuting consistency. -/
theorem not_consistent_natDedLitOrDeriv {P : Type u} :
    Nonempty (NatDedLitOrDeriv (P := P) ∅ .bot) :=
  ⟨.andElimRight (.orIntroLeft_typo .bot (.impIntro .bot (.hyp .bot) Set.Subset.rfl))⟩

/-- Literal formalization of the printed `WF_N` natural deduction calculus where `(\to_N I)` only
permits `{D}` in the second premise and `{B}` in the fourth premise. -/
inductive NatDedLitNDeriv {P : Type u} : Set (IntFormula P) → IntFormula P → Type u where
  /-- Uncancelled single-formula assumption `A`. -/
  | hyp (A : IntFormula P) : NatDedLitNDeriv {A} A
  /-- Conjunction introduction `(\wedge I)`. -/
  | andIntro {Δ₁ Δ₂ : Set (IntFormula P)} {A B : IntFormula P} :
      NatDedLitNDeriv Δ₁ A → NatDedLitNDeriv Δ₂ B → NatDedLitNDeriv (Δ₁ ∪ Δ₂) (A.and B)
  /-- Left conjunction elimination `(\wedge E)_1`. -/
  | andElimLeft {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitNDeriv Δ (A.and B)) : NatDedLitNDeriv Δ A
  /-- Right conjunction elimination `(\wedge E)_2`. -/
  | andElimRight {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitNDeriv Δ (A.and B)) : NatDedLitNDeriv Δ B
  /-- Left disjunction introduction `(\vee I)_1`. -/
  | orIntroLeft {Δ : Set (IntFormula P)} {A : IntFormula P} (B : IntFormula P) :
      NatDedLitNDeriv Δ A → NatDedLitNDeriv Δ (A.or B)
  /-- Right disjunction introduction `(\vee I)_2`. -/
  | orIntroRight {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P} :
      NatDedLitNDeriv Δ B → NatDedLitNDeriv Δ (A.or B)
  /-- Disjunction elimination `(\vee E)`. -/
  | orElim {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
      (maj : NatDedLitNDeriv Δ₀ (A.or B)) (min₁ : NatDedLitNDeriv Δ₁ C)
      (min₂ : NatDedLitNDeriv Δ₂ C) : NatDedLitNDeriv (Δ₀ ∪ (Δ₁ \ {A}) ∪ (Δ₂ \ {B})) C
  /-- Ex falso quodlibet `(\bot)`. -/
  | botElim {Δ : Set (IntFormula P)} (A : IntFormula P) :
      NatDedLitNDeriv Δ .bot → NatDedLitNDeriv Δ A
  /-- Restricted implication introduction `(\to I)`. -/
  | impIntro {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P}
      (d : NatDedLitNDeriv Δ B) (h : Δ ⊆ {A}) : NatDedLitNDeriv ∅ (A.imp B)
  /-- Restricted implication elimination `(\to E)`. -/
  | impElim {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitNDeriv ∅ (A.imp B)) (min : NatDedLitNDeriv Δ A) : NatDedLitNDeriv Δ B
  /-- Literal printed `(\to_N I)` restricting the minor premises to `{D}` and `{B}`. -/
  | impIntroN {A B C D : IntFormula P} {Δ₀ Δ₁ Δ₂ Δ₃ : Set (IntFormula P)}
      (d₀ : NatDedLitNDeriv Δ₀ (C.or B)) (d₁ : NatDedLitNDeriv Δ₁ B)
      (d₂ : NatDedLitNDeriv Δ₂ (A.or D)) (d₃ : NatDedLitNDeriv Δ₃ D)
      (h₀ : Δ₀ ⊆ {A}) (h₁ : Δ₁ ⊆ {D}) (h₂ : Δ₂ ⊆ {C}) (h₃ : Δ₃ ⊆ {B}) :
      NatDedLitNDeriv ∅ ((A.imp B).imp (C.imp D))

private lemma orderWFModel_impOp_le_of_litN (a b c d : Bool × Bool)
    (h₀ : a ≤ c ⊔ b) (h₁ : d ≤ b) (h₂ : c ≤ a ⊔ d) (h₃ : b ≤ d) :
    orderWFModel.impOp a b ≤ orderWFModel.impOp c d := by
  revert a b c d h₀ h₁ h₂ h₃
  simp only [Prod.forall]
  decide

/-- Algebraic soundness of `NatDedLitNDeriv` in the four-element lattice model `orderWFModel`. -/
theorem natDedLitNDeriv_le_eval {P : Type u} (v : P → Bool × Bool) {Δ : Set (IntFormula P)}
    {A : IntFormula P} (d : NatDedLitNDeriv Δ A) :
    ∀ {g : Bool × Bool}, (∀ C ∈ Δ, g ≤ orderWFModel.eval v C) → g ≤ orderWFModel.eval v A := by
  classical
  have impTop : ∀ {X Y : IntFormula P},
      orderWFModel.eval v X ≤ orderWFModel.eval v Y →
      ∀ {g : Bool × Bool}, g ≤ orderWFModel.eval v (X.imp Y) :=
    fun {X Y} hXY _ ↦ le_top.trans_eq ((orderWFModel.eval_imp_eq_top_iff v X Y).mpr hXY).symm
  induction d with
  | hyp C => exact fun hg ↦ hg C (Set.mem_singleton C)
  | andIntro _ _ ih₁ ih₂ =>
    exact fun hg ↦ le_inf (ih₁ fun X hX ↦ hg X (Set.mem_union_left _ hX))
      (ih₂ fun X hX ↦ hg X (Set.mem_union_right _ hX))
  | andElimLeft _ ih => exact fun hg ↦ (ih hg).trans inf_le_left
  | andElimRight _ ih => exact fun hg ↦ (ih hg).trans inf_le_right
  | orIntroLeft _ _ ih => exact fun hg ↦ (ih hg).trans le_sup_left
  | orIntroRight _ _ ih => exact fun hg ↦ (ih hg).trans le_sup_right
  | @orElim _ _ _ U V C _ _ _ ihmaj ih₁ ih₂ =>
    intro g hg
    have hmaj : g ≤ orderWFModel.eval v U ⊔ orderWFModel.eval v V :=
      ihmaj fun X hX ↦ hg X (Set.mem_union_left _ (Set.mem_union_left _ hX))
    have h₁ : g ⊓ orderWFModel.eval v U ≤ orderWFModel.eval v C := by
      refine ih₁ fun X hX ↦ ?_
      by_cases hXU : X = U
      · subst hXU; exact inf_le_right
      · exact inf_le_left.trans (hg X (Set.mem_union_left _ (Set.mem_union_right _ ⟨hX, hXU⟩)))
    have h₂ : g ⊓ orderWFModel.eval v V ≤ orderWFModel.eval v C := by
      refine ih₂ fun X hX ↦ ?_
      by_cases hXV : X = V
      · subst hXV; exact inf_le_right
      · exact inf_le_left.trans (hg X (Set.mem_union_right _ ⟨hX, hXV⟩))
    have hle : g ≤ g ⊓ (orderWFModel.eval v U ⊔ orderWFModel.eval v V) := le_inf le_rfl hmaj
    rw [inf_sup_left] at hle
    exact hle.trans (sup_le h₁ h₂)
  | botElim _ _ ih => exact fun hg ↦ (ih hg).trans bot_le
  | impIntro A _ hsub ih =>
    intro _ _
    exact impTop (ih fun X hX ↦ by rw [Set.mem_singleton_iff.mp (hsub hX)])
  | impElim _ _ ihmaj ihmin =>
    intro g hg
    have hm : orderWFModel.eval v _ ≤ orderWFModel.eval v _ :=
      (orderWFModel.eval_imp_eq_top_iff v _ _).mp
        (top_le_iff.mp (ihmaj fun _ h ↦ (Set.notMem_empty _ h).elim))
    exact (ihmin hg).trans hm
  | @impIntroN A B C D _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃ ih₀ ih₁ ih₂ ih₃ =>
    intro _ _
    exact impTop (X := A.imp B) (Y := C.imp D) (orderWFModel_impOp_le_of_litN _ _ _ _
      (ih₀ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₀ hX)])
      (ih₁ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₁ hX)])
      (ih₂ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₂ hX)])
      (ih₃ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₃ hX)]))

/-- Under the literal printed `{D}`/`{B}` discharge of `(\to_N I)`, `(p → q) → (p → p ∧ q)` is a
Hilbert theorem of `WF_N` yet underivable in `NatDedLitNDeriv` when `p ≠ q`. -/
theorem not_hilbert_to_natDedLitN {P : Type u} {p q : P} (hpq : p ≠ q) :
    HilbertClosed extWFN (((IntFormula.var p).imp (.var q)).imp
        ((IntFormula.var p).imp ((IntFormula.var p).and (.var q)))) ∧
      IsEmpty (NatDedLitNDeriv ∅ (((IntFormula.var p).imp (.var q)).imp
        ((IntFormula.var p).imp ((IntFormula.var p).and (.var q))))) := by
  classical
  refine ⟨(hilbertClosed_extWFN_imp_and_self (.var p) (.var q)).andElimLeft, ⟨fun d ↦ ?_⟩⟩
  let v : P → Bool × Bool := fun x ↦ if x = p then (true, false) else (false, true)
  have hvp : v p = (true, false) := by simp [v]
  have hvq : v q = (false, true) := by simp [v, hpq.symm]
  have hTop : (true, true) ≤ orderWFModel.eval v (((IntFormula.var p).imp (.var q)).imp
      ((IntFormula.var p).imp ((IntFormula.var p).and (.var q)))) :=
    natDedLitNDeriv_le_eval v d fun _ h ↦ (Set.notMem_empty _ h).elim
  simp only [WFModel.eval_imp, WFModel.eval_and, WFModel.eval_var, hvp, hvq] at hTop
  revert hTop; decide

/-- Literal formalization of the printed `WF_{N_2}` natural deduction calculus where `(\to_{N_2} I)`
only permits `{B}` in the second premise. -/
inductive NatDedLitN2Deriv {P : Type u} : Set (IntFormula P) → IntFormula P → Type u where
  /-- Uncancelled single-formula assumption `A`. -/
  | hyp (A : IntFormula P) : NatDedLitN2Deriv {A} A
  /-- Conjunction introduction `(\wedge I)`. -/
  | andIntro {Δ₁ Δ₂ : Set (IntFormula P)} {A B : IntFormula P} :
      NatDedLitN2Deriv Δ₁ A → NatDedLitN2Deriv Δ₂ B → NatDedLitN2Deriv (Δ₁ ∪ Δ₂) (A.and B)
  /-- Left conjunction elimination `(\wedge E)_1`. -/
  | andElimLeft {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitN2Deriv Δ (A.and B)) : NatDedLitN2Deriv Δ A
  /-- Right conjunction elimination `(\wedge E)_2`. -/
  | andElimRight {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitN2Deriv Δ (A.and B)) : NatDedLitN2Deriv Δ B
  /-- Left disjunction introduction `(\vee I)_1`. -/
  | orIntroLeft {Δ : Set (IntFormula P)} {A : IntFormula P} (B : IntFormula P) :
      NatDedLitN2Deriv Δ A → NatDedLitN2Deriv Δ (A.or B)
  /-- Right disjunction introduction `(\vee I)_2`. -/
  | orIntroRight {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P} :
      NatDedLitN2Deriv Δ B → NatDedLitN2Deriv Δ (A.or B)
  /-- Disjunction elimination `(\vee E)`. -/
  | orElim {Δ₀ Δ₁ Δ₂ : Set (IntFormula P)} {A B C : IntFormula P}
      (maj : NatDedLitN2Deriv Δ₀ (A.or B)) (min₁ : NatDedLitN2Deriv Δ₁ C)
      (min₂ : NatDedLitN2Deriv Δ₂ C) : NatDedLitN2Deriv (Δ₀ ∪ (Δ₁ \ {A}) ∪ (Δ₂ \ {B})) C
  /-- Ex falso quodlibet `(\bot)`. -/
  | botElim {Δ : Set (IntFormula P)} (A : IntFormula P) :
      NatDedLitN2Deriv Δ .bot → NatDedLitN2Deriv Δ A
  /-- Restricted implication introduction `(\to I)`. -/
  | impIntro {Δ : Set (IntFormula P)} (A : IntFormula P) {B : IntFormula P}
      (d : NatDedLitN2Deriv Δ B) (h : Δ ⊆ {A}) : NatDedLitN2Deriv ∅ (A.imp B)
  /-- Restricted implication elimination `(\to E)`. -/
  | impElim {Δ : Set (IntFormula P)} {A B : IntFormula P}
      (maj : NatDedLitN2Deriv ∅ (A.imp B)) (min : NatDedLitN2Deriv Δ A) : NatDedLitN2Deriv Δ B
  /-- Literal printed `(\to_{N_2} I)` restricting the second premise to `{B}`. -/
  | impIntroN2 {A B C D : IntFormula P} {Δ₀ Δ₁ : Set (IntFormula P)}
      (d₀ : NatDedLitN2Deriv Δ₀ (A.or D)) (d₁ : NatDedLitN2Deriv Δ₁ D)
      (h₀ : Δ₀ ⊆ {C}) (h₁ : Δ₁ ⊆ {B}) :
      NatDedLitN2Deriv ∅ ((A.imp B).imp (C.imp D))

private lemma orderWFModel_impOp_le_of_litN2 (a b c d : Bool × Bool)
    (h₀ : c ≤ a ⊔ d) (h₁ : b ≤ d) :
    orderWFModel.impOp a b ≤ orderWFModel.impOp c d := by
  revert a b c d h₀ h₁
  simp only [Prod.forall]
  decide

/-- Algebraic soundness of `NatDedLitN2Deriv` in `orderWFModel`. -/
theorem natDedLitN2Deriv_le_eval {P : Type u} (v : P → Bool × Bool) {Δ : Set (IntFormula P)}
    {A : IntFormula P} (d : NatDedLitN2Deriv Δ A) :
    ∀ {g : Bool × Bool}, (∀ C ∈ Δ, g ≤ orderWFModel.eval v C) → g ≤ orderWFModel.eval v A := by
  classical
  have impTop : ∀ {X Y : IntFormula P},
      orderWFModel.eval v X ≤ orderWFModel.eval v Y →
      ∀ {g : Bool × Bool}, g ≤ orderWFModel.eval v (X.imp Y) :=
    fun {X Y} hXY _ ↦ le_top.trans_eq ((orderWFModel.eval_imp_eq_top_iff v X Y).mpr hXY).symm
  induction d with
  | hyp C => exact fun hg ↦ hg C (Set.mem_singleton C)
  | andIntro _ _ ih₁ ih₂ =>
    exact fun hg ↦ le_inf (ih₁ fun X hX ↦ hg X (Set.mem_union_left _ hX))
      (ih₂ fun X hX ↦ hg X (Set.mem_union_right _ hX))
  | andElimLeft _ ih => exact fun hg ↦ (ih hg).trans inf_le_left
  | andElimRight _ ih => exact fun hg ↦ (ih hg).trans inf_le_right
  | orIntroLeft _ _ ih => exact fun hg ↦ (ih hg).trans le_sup_left
  | orIntroRight _ _ ih => exact fun hg ↦ (ih hg).trans le_sup_right
  | @orElim _ _ _ U V C _ _ _ ihmaj ih₁ ih₂ =>
    intro g hg
    have hmaj : g ≤ orderWFModel.eval v U ⊔ orderWFModel.eval v V :=
      ihmaj fun X hX ↦ hg X (Set.mem_union_left _ (Set.mem_union_left _ hX))
    have h₁ : g ⊓ orderWFModel.eval v U ≤ orderWFModel.eval v C := by
      refine ih₁ fun X hX ↦ ?_
      by_cases hXU : X = U
      · subst hXU; exact inf_le_right
      · exact inf_le_left.trans (hg X (Set.mem_union_left _ (Set.mem_union_right _ ⟨hX, hXU⟩)))
    have h₂ : g ⊓ orderWFModel.eval v V ≤ orderWFModel.eval v C := by
      refine ih₂ fun X hX ↦ ?_
      by_cases hXV : X = V
      · subst hXV; exact inf_le_right
      · exact inf_le_left.trans (hg X (Set.mem_union_right _ ⟨hX, hXV⟩))
    have hle : g ≤ g ⊓ (orderWFModel.eval v U ⊔ orderWFModel.eval v V) := le_inf le_rfl hmaj
    rw [inf_sup_left] at hle
    exact hle.trans (sup_le h₁ h₂)
  | botElim _ _ ih => exact fun hg ↦ (ih hg).trans bot_le
  | impIntro A _ hsub ih =>
    intro _ _
    exact impTop (ih fun X hX ↦ by rw [Set.mem_singleton_iff.mp (hsub hX)])
  | impElim _ _ ihmaj ihmin =>
    intro g hg
    have hm : orderWFModel.eval v _ ≤ orderWFModel.eval v _ :=
      (orderWFModel.eval_imp_eq_top_iff v _ _).mp
        (top_le_iff.mp (ihmaj fun _ h ↦ (Set.notMem_empty _ h).elim))
    exact (ihmin hg).trans hm
  | @impIntroN2 A B C D _ _ _ _ h₀ h₁ ih₀ ih₁ =>
    intro _ _
    exact impTop (X := A.imp B) (Y := C.imp D) (orderWFModel_impOp_le_of_litN2 _ _ _ _
      (ih₀ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₀ hX)])
      (ih₁ fun X hX ↦ by rw [Set.mem_singleton_iff.mp (h₁ hX)]))

/-- Under the literal printed `{B}` discharge of `(\to_{N_2} I)`, `(⊤ → p) → (q → p ∧ q)` is a
Hilbert theorem of `WF_{N_2}` yet underivable in `NatDedLitN2Deriv` when `p ≠ q`. -/
theorem not_hilbert_to_natDedLitN2 {P : Type u} {p q : P} (hpq : p ≠ q) :
    HilbertClosed extWFN2 ((IntFormula.top.imp (.var p)).imp
        ((IntFormula.var q).imp ((IntFormula.var p).and (.var q)))) ∧
      IsEmpty (NatDedLitN2Deriv ∅ ((IntFormula.top.imp (.var p)).imp
        ((IntFormula.var q).imp ((IntFormula.var p).and (.var q))))) := by
  classical
  refine ⟨?_, ⟨fun d ↦ ?_⟩⟩
  · exact HilbertClosed.ruleN2 rfl
      ((HilbertClosed.top.af (.var q)).impTrans (.axOrLeft _ _))
      (.and_comm_imp (.var q) (.var p))
  · let v : P → Bool × Bool := fun x ↦ if x = p then (true, false) else (false, true)
    have hvp : v p = (true, false) := by simp [v]
    have hvq : v q = (false, true) := by simp [v, hpq.symm]
    have hTop : (true, true) ≤ orderWFModel.eval v ((IntFormula.top.imp (.var p)).imp
        ((IntFormula.var q).imp ((IntFormula.var p).and (.var q)))) :=
      natDedLitN2Deriv_le_eval v d fun _ h ↦ (Set.notMem_empty _ h).elim
    simp only [WFModel.eval_imp, WFModel.eval_top, WFModel.eval_and, WFModel.eval_var,
      hvp, hvq] at hTop
    revert hTop; decide

/-- Counterexample refuting the printed `N WF_{N_2} → H WF_N` inclusion: for pairwise distinct
`p, q, r`, `(p → q) → ((p ∧ r) → q)` is provable in `N WF_{N_2}` but not in `H WF_N`. -/
theorem not_natDedProves_WFN2_to_hilbertProves_WFN {P : Type u} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    NatDedProves .WFN2 ∅ (((IntFormula.var p).imp (.var q)).imp
        (((IntFormula.var p).and (.var r)).imp (.var q))) ∧
      ¬ HilbertProves extWFN ∅ (((IntFormula.var p).imp (.var q)).imp
        (((IntFormula.var p).and (.var r)).imp (.var q))) := by
  refine ⟨?_, ?_⟩
  · exact natDedClosed_iff_nonempty.mpr ⟨NatDedDeriv.impIntroN2 rfl
      (.orIntroLeft (.var q) (.andElimLeft (.hyp ((IntFormula.var p).and (.var r)))))
      (.hyp (.var q)) Set.Subset.rfl fun _ hx ↦ .inr hx⟩
  · rw [hilbertProves_empty_iff]
    exact not_hilbertClosed_extWFN_imp_and_left hpq hpr hqr

/-- Counterexample refuting the printed `N WFC → H WFD` inclusion: for `p ≠ q`,
`axiomCSchema (var p) (var p) (var q)` is provable in `N WFC` but not in `H WFD`. -/
theorem not_natDedProves_WFC_to_hilbertProves_WFD {P : Type u} {p q : P} (hpq : p ≠ q) :
    NatDedProves .WFC ∅ (axiomCSchema (.var p) (.var p) (.var q)) ∧
      ¬ HilbertProves extWFD ∅ (axiomCSchema (.var p) (.var p) (.var q)) := by
  refine ⟨?_, ?_⟩
  · rw [axiomCSchema_def]
    let H : IntFormula P := ((IntFormula.var p).imp (.var p)).and ((IntFormula.var p).imp (.var q))
    exact natDedClosed_iff_nonempty.mpr ⟨NatDedDeriv.impIntro H
      (.impAndIntro rfl (.andElimLeft (.hyp H)) (.andElimRight (.hyp H))) (by simp)⟩
  · rw [hilbertProves_empty_iff]
    exact not_hilbertClosed_extWFD_axiomC hpq

/-! ### Part B: Non-Vacuity and Case-2 Refutations of Normalization -/

/-- The standing hypotheses of the paper (a countable infinite propositional variable alphabet `ℕ`
and nontrivial, consistent provability in every system `L`) are jointly inhabited. -/
theorem standing_hypotheses_nonvacuous (L : SubintLogic) :
    Countable ℕ ∧ Infinite ℕ ∧ NatDedClosed (P := ℕ) L .top ∧ ¬ NatDedClosed (P := ℕ) L .bot :=
  ⟨inferInstance, inferInstance, natDedClosed_top L, not_natDedClosed_bot L⟩

/-- Left-disjunct witness subformula `((var p → ⊥) ∨ ⊥)`. -/
def badDisjLeft {P : Type u} (p : P) : IntFormula P := ((IntFormula.var p).imp .bot).or .bot
/-- Definitional unfolding of `badDisjLeft`. -/
lemma badDisjLeft_def {P : Type u} (p : P) :
    badDisjLeft p = ((IntFormula.var p).imp .bot).or .bot := by rfl

/-- Right-disjunct witness subformula `(⊥ ∨ (var p → ⊥))`. -/
def badDisjRight {P : Type u} (p : P) : IntFormula P :=
  IntFormula.bot.or ((IntFormula.var p).imp .bot)
/-- Definitional unfolding of `badDisjRight`. -/
lemma badDisjRight_def {P : Type u} (p : P) :
    badDisjRight p = IntFormula.bot.or ((IntFormula.var p).imp .bot) := by rfl

/-- Open-assumption witness formula `((var p → badDisjLeft p) ∧ ⊤)`. -/
def badPremise {P : Type u} (p : P) : IntFormula P :=
  ((IntFormula.var p).imp (badDisjLeft p)).and .top
/-- Definitional unfolding of `badPremise`. -/
lemma badPremise_def {P : Type u} (p : P) :
    badPremise p = ((IntFormula.var p).imp (badDisjLeft p)).and .top := by rfl

/-- Open-goal witness formula `(var p → badDisjRight p)`. -/
def badOpenGoal {P : Type u} (p : P) : IntFormula P := (IntFormula.var p).imp (badDisjRight p)
/-- Definitional unfolding of `badOpenGoal`. -/
lemma badOpenGoal_def {P : Type u} (p : P) :
    badOpenGoal p = (IntFormula.var p).imp (badDisjRight p) := by rfl

/-- Closed counterexample theorem `badPremise p → badOpenGoal p` lacking any normal derivation
whenever `L.hasImpTr = false`. -/
def badClosedFormula {P : Type u} (p : P) : IntFormula P := (badPremise p).imp (badOpenGoal p)
/-- Definitional unfolding of `badClosedFormula`. -/
lemma badClosedFormula_def {P : Type u} (p : P) :
    badClosedFormula p = (badPremise p).imp (badOpenGoal p) := by rfl

/-- In every logic `L` with `L.hasImpTr = false`, `badClosedFormula p` is a closed theorem of
natural deduction. -/
theorem natDedClosed_badClosedFormula {P : Type u} {L : SubintLogic}
    (hTr : L.hasImpTr = false) (p : P) : NatDedClosed L (badClosedFormula p) := by
  have hBD : NatDedProves L {badDisjLeft p} (badDisjRight p) := by
    rw [badDisjLeft_def, badDisjRight_def]
    refine NatDedProves.orElim (.hyp (Set.mem_singleton _)) ?_ ?_
    · exact .orIntroRight .bot (.hyp (Set.mem_insert _ _))
    · exact .orIntroLeft ((IntFormula.var p).imp .bot) (.hyp (Set.mem_insert _ _))
  have hDB : NatDedProves L {badDisjRight p} (badDisjLeft p) := by
    rw [badDisjLeft_def, badDisjRight_def]
    refine NatDedProves.orElim (.hyp (Set.mem_singleton _)) ?_ ?_
    · exact .orIntroRight ((IntFormula.var p).imp .bot) (.hyp (Set.mem_insert _ _))
    · exact .orIntroLeft .bot (.hyp (Set.mem_insert _ _))
  have hImp : NatDedClosed L (((IntFormula.var p).imp (badDisjLeft p)).imp (badOpenGoal p)) := by
    rw [badOpenGoal_def]
    cases L with
    | WF | WFHatC | WFHatD | WFC | WFD =>
      exact NatDedProves.impIntro1 rfl (IntFormula.var p) hBD hDB
    | WFN =>
      refine NatDedProves.impIntroN rfl ?_ ?_ ?_ ?_
      · exact .orIntroLeft (badDisjLeft p) (.hyp (Set.mem_singleton _))
      · exact hDB.mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · exact .orIntroLeft (badDisjRight p) (.hyp (Set.mem_singleton _))
      · exact hBD.mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    | WFN2 =>
      refine NatDedProves.impIntroN2 rfl ?_ ?_
      · exact .orIntroLeft (badDisjRight p) (.hyp (Set.mem_singleton _))
      · exact hBD.mono
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    | WFI | F => simp at hTr
  have hX : NatDedProves L {badPremise p} ((IntFormula.var p).imp (badDisjLeft p)) := by
    rw [badPremise_def]
    exact (NatDedProves.hyp (Set.mem_singleton _)).andElimLeft
  rw [badClosedFormula_def]
  exact NatDedProves.impIntro (NatDedProves.impElim hImp hX)

private lemma not_isAssumptionOrNonOrElim_of_empty {P : Type u} {L : SubintLogic}
    {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A)
    (hΔ : Δ = ∅) (hn : d.IsNormal) (ha : d.IsAssumptionOrNonOrElim) : False := by
  induction d with
  | hyp C => exact Set.singleton_ne_empty C hΔ
  | andElimLeft maj ih =>
    rw [NatDedDeriv.isNormal_andElimLeft] at hn
    exact ih hΔ hn.2 hn.1
  | andElimRight maj ih =>
    rw [NatDedDeriv.isNormal_andElimRight] at hn
    exact ih hΔ hn.2 hn.1
  | impElim maj _ ihmaj _ =>
    rw [NatDedDeriv.isNormal_impElim] at hn
    exact ihmaj rfl hn.2.1 hn.1
  | _ => simp at ha

private lemma concl_mem_of_isAssumptionOrNonOrElim {P : Type u} {L : SubintLogic}
    (p : P) {Δ : Set (IntFormula P)} {A : IntFormula P} (d : NatDedDeriv L Δ A)
    (hΔ : Δ ⊆ {badPremise p}) (hn : d.IsNormal) (ha : d.IsAssumptionOrNonOrElim) :
    A = badPremise p ∨ A = (IntFormula.var p).imp (badDisjLeft p) ∨ A = .top := by
  induction d with
  | hyp C => exact Or.inl (Set.mem_singleton_iff.mp (hΔ (Set.mem_singleton C)))
  | andElimLeft maj ih =>
    rw [NatDedDeriv.isNormal_andElimLeft] at hn
    rcases ih hΔ hn.2 hn.1 with h | h | h
    · rw [badPremise_def] at h
      obtain ⟨rfl, _⟩ := IntFormula.and.inj h
      exact Or.inr (Or.inl rfl)
    · cases h
    · rw [IntFormula.top_def] at h; cases h
  | andElimRight maj ih =>
    rw [NatDedDeriv.isNormal_andElimRight] at hn
    rcases ih hΔ hn.2 hn.1 with h | h | h
    · rw [badPremise_def] at h
      obtain ⟨_, rfl⟩ := IntFormula.and.inj h
      exact Or.inr (Or.inr rfl)
    · cases h
    · rw [IntFormula.top_def] at h; cases h
  | impElim maj _ =>
    rw [NatDedDeriv.isNormal_impElim] at hn
    exact False.elim (not_isAssumptionOrNonOrElim_of_empty maj rfl hn.2.1 hn.1)
  | _ => simp at ha

/-- No normal derivation `d : NatDedDeriv L Δ (badOpenGoal p)` with `Δ ⊆ {badPremise p}` exists
when `L.hasImpTr = false`. -/
theorem not_normal_natDedDeriv_badOpenGoal {P : Type u} {L : SubintLogic}
    (hTr : L.hasImpTr = false) (p : P) {Δ : Set (IntFormula P)} (hΔ : Δ ⊆ {badPremise p})
    (d : NatDedDeriv L Δ (badOpenGoal p)) (hn : d.IsNormal) : False := by
  generalize hG : badOpenGoal p = G at d
  by_cases ha : d.IsAssumptionOrNonOrElim
  · rcases concl_mem_of_isAssumptionOrNonOrElim p d hΔ hn ha with h | h | h
    · rw [← hG, badOpenGoal_def, badPremise_def] at h; cases h
    · rw [← hG, badOpenGoal_def] at h
      obtain ⟨_, hD⟩ := IntFormula.imp.inj h
      rw [badDisjRight_def, badDisjLeft_def] at hD
      obtain ⟨hL, _⟩ := IntFormula.or.inj hD
      cases hL
    · rw [← hG, badOpenGoal_def, IntFormula.top_def] at h; cases h
  · cases d with
    | hyp _ | andElimLeft _ | andElimRight _ | impElim _ _ => exact ha trivial
    | andIntro _ _ | orIntroLeft _ _ | orIntroRight _ _ =>
      rw [badOpenGoal_def] at hG; cases hG
    | @orElim Δ₀ _ _ _ _ _ maj _ _ =>
      rw [NatDedDeriv.isNormal_orElim] at hn
      have hΔ₀ : Δ₀ ⊆ {badPremise p} :=
        Set.Subset.trans (Set.subset_union_left.trans Set.subset_union_left) hΔ
      rcases concl_mem_of_isAssumptionOrNonOrElim p maj hΔ₀ hn.2.1 hn.1 with h | h | h
      · rw [badPremise_def] at h; cases h
      · cases h
      · rw [IntFormula.top_def] at h; cases h
    | botElim _ d₀ =>
      have hbot := d₀.boolEval_eq_true (fun _ ↦ false) fun C hC ↦ by
        rw [Set.mem_singleton_iff.mp (hΔ hC)]
        simp [badPremise_def, badDisjLeft_def, IntFormula.top_def]
      exact Bool.false_ne_true hbot
    | impIntro A d₀ hsub =>
      rw [badOpenGoal_def] at hG
      obtain ⟨rfl, rfl⟩ := IntFormula.imp.inj hG
      have hd := d₀.boolEval_eq_true (fun _ ↦ true) fun C hC ↦ by
        rw [Set.mem_singleton_iff.mp (hsub hC)]; simp
      simp [badDisjRight_def] at hd
    | impIntro1 _ _ _ _ _ _ | impIntro2 _ _ _ _ _ _ | impIntroN _ _ _ _ _ _ _ _ _
    | impIntroN2 _ _ _ _ _ | impIntroHatC _ _ _ _ | impIntroHatD _ _ _ _ | impOrIntro _ _ _ =>
      rw [badOpenGoal_def] at hG
      obtain ⟨hL, _⟩ := IntFormula.imp.inj hG
      cases hL
    | impAndIntro _ _ _ =>
      rw [badOpenGoal_def] at hG
      obtain ⟨_, hR⟩ := IntFormula.imp.inj hG
      rw [badDisjRight_def] at hR
      cases hR
    | impTrIntro hL _ _ =>
      rw [hTr] at hL; cases hL

/-- No normal closed derivation of `badClosedFormula p` exists when `L.hasImpTr = false`. -/
theorem not_normal_natDedDeriv_badClosedFormula {P : Type u} {L : SubintLogic}
    (hTr : L.hasImpTr = false) (p : P) (d : NatDedDeriv L ∅ (badClosedFormula p))
    (hn : d.IsNormal) : False := by
  generalize hΔ : (∅ : Set (IntFormula P)) = Δ at d
  generalize hG : badClosedFormula p = G at d
  by_cases ha : d.IsAssumptionOrNonOrElim
  · exact not_isAssumptionOrNonOrElim_of_empty d hΔ.symm hn ha
  · cases d with
    | hyp _ | andElimLeft _ | andElimRight _ | impElim _ _ => exact ha trivial
    | andIntro _ _ | orIntroLeft _ _ | orIntroRight _ _ =>
      rw [badClosedFormula_def] at hG; cases hG
    | @orElim Δ₀ _ _ _ _ _ maj _ _ =>
      rw [NatDedDeriv.isNormal_orElim] at hn
      have hΔ₀ : Δ₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.notMem_empty x (hΔ ▸ Set.mem_union_left _ (Set.mem_union_left _ hx))
      exact not_isAssumptionOrNonOrElim_of_empty maj hΔ₀ hn.2.1 hn.1
    | botElim _ d₀ =>
      subst hΔ
      exact IsEmpty.false d₀
    | impIntro A d₀ hsub =>
      rw [badClosedFormula_def] at hG
      obtain ⟨rfl, rfl⟩ := IntFormula.imp.inj hG
      rw [NatDedDeriv.isNormal_impIntro] at hn
      exact not_normal_natDedDeriv_badOpenGoal hTr p hsub d₀ hn
    | impIntro1 _ _ _ _ _ _ | impIntro2 _ _ _ _ _ _ | impIntroN _ _ _ _ _ _ _ _ _
    | impIntroN2 _ _ _ _ _ | impIntroHatC _ _ _ _ | impIntroHatD _ _ _ _ | impOrIntro _ _ _ =>
      rw [badClosedFormula_def, badPremise_def] at hG
      obtain ⟨hL, _⟩ := IntFormula.imp.inj hG
      cases hL
    | impAndIntro _ _ _ =>
      rw [badClosedFormula_def, badOpenGoal_def] at hG
      obtain ⟨_, hR⟩ := IntFormula.imp.inj hG
      cases hR
    | impTrIntro hL _ _ =>
      rw [hTr] at hL; cases hL

/-- Closed-theorem normalization fails for every subintuitionistic logic `L` with
`L.hasImpTr = false` over any nonempty propositional variable type `P`. -/
theorem not_closed_normalizable_of_hasImpTr_eq_false {P : Type u} [hP : Nonempty P]
    {L : SubintLogic} (hTr : L.hasImpTr = false) :
    ¬ (∀ {A : IntFormula P}, NatDedClosed L A → ∃ d : NatDedDeriv L ∅ A, d.IsNormal) := by
  intro hNorm
  obtain ⟨p⟩ := hP
  rcases hNorm (natDedClosed_badClosedFormula hTr p) with ⟨d, hd⟩
  exact not_normal_natDedDeriv_badClosedFormula hTr p d hd

/-- General normalization fails for every subintuitionistic logic `L` with `L.hasImpTr = false`
over any nonempty propositional variable type `P`. -/
theorem not_normalizable_of_hasImpTr_eq_false {P : Type u} [Nonempty P] {L : SubintLogic}
    (hTr : L.hasImpTr = false) :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves L Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv L Δ A, d.IsNormal) := by
  refine fun hNorm ↦ not_closed_normalizable_of_hasImpTr_eq_false (P := P) hTr fun {A} hA ↦ ?_
  rcases hNorm hA with ⟨Δ, hΔ, d, hd⟩
  obtain rfl := Set.subset_empty_iff.mp hΔ
  exact ⟨d, hd⟩

/-- Refutation of closed normalization for `WF` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WF_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WF A → ∃ d : NatDedDeriv .WF ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WF

/-- Refutation of closed normalization for `WF` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WF {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WF A → ∃ d : NatDedDeriv .WF ∅ A, d.IsNormal) :=
  not_closed_normalizable_WF_of_nonempty

/-- Refutation of normalization for `WF` over any nonempty alphabet `P`. -/
theorem not_normalizable_WF_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WF Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WF Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WF

/-- Refutation of normalization for `WF` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WF {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WF Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WF Δ A, d.IsNormal) :=
  not_normalizable_WF_of_nonempty

/-- Refutation of closed normalization for `WF_N` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WFN_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFN A → ∃ d : NatDedDeriv .WFN ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFN

/-- Refutation of closed normalization for `WF_N` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WFN {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFN A → ∃ d : NatDedDeriv .WFN ∅ A, d.IsNormal) :=
  not_closed_normalizable_WFN_of_nonempty

/-- Refutation of normalization for `WF_N` over any nonempty alphabet `P`. -/
theorem not_normalizable_WFN_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFN Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFN Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFN

/-- Refutation of normalization for `WF_N` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WFN {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFN Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFN Δ A, d.IsNormal) :=
  not_normalizable_WFN_of_nonempty

/-- Refutation of closed normalization for `WF_{N_2}` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WFN2_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFN2 A → ∃ d : NatDedDeriv .WFN2 ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFN2

/-- Refutation of closed normalization for `WF_{N_2}` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WFN2 {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFN2 A → ∃ d : NatDedDeriv .WFN2 ∅ A, d.IsNormal) :=
  not_closed_normalizable_WFN2_of_nonempty

/-- Refutation of normalization for `WF_{N_2}` over any nonempty alphabet `P`. -/
theorem not_normalizable_WFN2_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFN2 Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFN2 Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFN2

/-- Refutation of normalization for `WF_{N_2}` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WFN2 {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFN2 Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFN2 Δ A, d.IsNormal) :=
  not_normalizable_WFN2_of_nonempty

/-- Refutation of closed normalization for `WF\widehat{C}` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WFHatC_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P},
      NatDedClosed .WFHatC A → ∃ d : NatDedDeriv .WFHatC ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFHatC

/-- Refutation of closed normalization for `WF\widehat{C}` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WFHatC {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P},
      NatDedClosed .WFHatC A → ∃ d : NatDedDeriv .WFHatC ∅ A, d.IsNormal) :=
  not_closed_normalizable_WFHatC_of_nonempty

/-- Refutation of normalization for `WF\widehat{C}` over any nonempty alphabet `P`. -/
theorem not_normalizable_WFHatC_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFHatC Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFHatC Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFHatC

/-- Refutation of normalization for `WF\widehat{C}` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WFHatC {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFHatC Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFHatC Δ A, d.IsNormal) :=
  not_normalizable_WFHatC_of_nonempty

/-- Refutation of closed normalization for `WF\widehat{D}` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WFHatD_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P},
      NatDedClosed .WFHatD A → ∃ d : NatDedDeriv .WFHatD ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFHatD

/-- Refutation of closed normalization for `WF\widehat{D}` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WFHatD {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P},
      NatDedClosed .WFHatD A → ∃ d : NatDedDeriv .WFHatD ∅ A, d.IsNormal) :=
  not_closed_normalizable_WFHatD_of_nonempty

/-- Refutation of normalization for `WF\widehat{D}` over any nonempty alphabet `P`. -/
theorem not_normalizable_WFHatD_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFHatD Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFHatD Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFHatD

/-- Refutation of normalization for `WF\widehat{D}` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WFHatD {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFHatD Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFHatD Δ A, d.IsNormal) :=
  not_normalizable_WFHatD_of_nonempty

/-- Refutation of closed normalization for `WFC` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WFC_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFC A → ∃ d : NatDedDeriv .WFC ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFC

/-- Refutation of closed normalization for `WFC` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WFC {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFC A → ∃ d : NatDedDeriv .WFC ∅ A, d.IsNormal) :=
  not_closed_normalizable_WFC_of_nonempty

/-- Refutation of normalization for `WFC` over any nonempty alphabet `P`. -/
theorem not_normalizable_WFC_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFC Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFC Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFC

/-- Refutation of normalization for `WFC` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WFC {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFC Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFC Δ A, d.IsNormal) :=
  not_normalizable_WFC_of_nonempty

/-- Refutation of closed normalization for `WFD` over any nonempty alphabet `P`. -/
theorem not_closed_normalizable_WFD_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFD A → ∃ d : NatDedDeriv .WFD ∅ A, d.IsNormal) :=
  not_closed_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFD

/-- Refutation of closed normalization for `WFD` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_closed_normalizable_WFD {P : Type u} [Infinite P] :
    ¬ (∀ {A : IntFormula P}, NatDedClosed .WFD A → ∃ d : NatDedDeriv .WFD ∅ A, d.IsNormal) :=
  not_closed_normalizable_WFD_of_nonempty

/-- Refutation of normalization for `WFD` over any nonempty alphabet `P`. -/
theorem not_normalizable_WFD_of_nonempty {P : Type u} [Nonempty P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFD Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFD Δ A, d.IsNormal) :=
  not_normalizable_of_hasImpTr_eq_false SubintLogic.hasImpTr_WFD

/-- Refutation of normalization for `WFD` over any infinite alphabet `P`
(in particular any countably infinite alphabet). -/
theorem not_normalizable_WFD {P : Type u} [Infinite P] :
    ¬ (∀ {Γ : Set (IntFormula P)} {A : IntFormula P},
      NatDedProves .WFD Γ A → ∃ Δ ⊆ Γ, ∃ d : NatDedDeriv .WFD Δ A, d.IsNormal) :=
  not_normalizable_WFD_of_nonempty

end Papers.arxiv_2412_00459
