module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Liam Verter, Tomas Petricek, "Don't
   Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for
   Programming Language Theory", arXiv:2409.13872, https://arxiv.org/abs/2409.13872. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Mathlib.Data.List.Forall2
public import Papers.arxiv_2409_13872.PeanoSum
public import Papers.arxiv_2409_13872.Unification
public import Papers.arxiv_2409_13872.FitchLogic
public import Papers.arxiv_2409_13872.MetaFormula
public import Papers.arxiv_2409_13872.SearchStrategy
public import Papers.arxiv_2409_13872.FitchChecker

import Mathlib.Tactic.FinCases

/-!
# Worked Example: Relational Peano Addition in Checking and Mixed-Initiative Modes

End-to-end formalization of the running example `sum-total-comm` from Verter and Petricek
(`arXiv:2409.13872`, Sections 2.2–2.4 and Section 3, `main.tex:329–511`):

1. **Peano-`Sum` first-order theory**: encodes `Zero`, `S`, `Sum`, the rule schemas `sum-zero`
   and `sum-s`, and the auxiliary theorems `sum-zero-rhs` (`main.tex:343`) and `sum-s-rhs`
   (`main.tex:350, 395`), proving semantic soundness on `ℕ` and deriving `sum-zero-rhs`
   automatically inside `FOND`.
2. **Checking-mode formal proof (Figure 1, `fig:formal`, `main.tex:368–401`)**: encodes the
   paper's semi-manual Fitch proof verbatim (induction on `n₁`, automatic `prove` on `Zero`,
   `for any N₂` + case analysis on `N₂`, automatic `prove` on `S(m₁), Zero`, explicit steps
   3–13 on `S(m₁), S(m₂)`), verified by `checkFitchBlock`.
3. **Unconditional stuck-search theorem (Section 2.4 & Section 3, `main.tex:428–453, 510`)**:
   proves that the five-case automatic search strategy `autoSearch` fails for **every** fuel
   bound `fuel : ℕ` on both the `S(m₁), S(m₂)` subgoal and the top-level theorem
   `sum-total-comm`.
4. **Mixed-initiative execution and completion (Section 2.4, `main.tex:420–485`)**: proves that
   `mixedInitiativeSearch` closes both `Zero` branches automatically, emits the single exact
   stuck prompt for `S(m₁), S(m₂)` with `ind-hyp1` and `ind-hyp2` in scope, and accepts the
   user's steps 3–13 (`main.tex:463–474`) via `plugUserProofs` to yield a complete
   checking-mode proof artifact and `FOND` derivation.

## Main definitions

- `Papers.arxiv_2409_13872.peanoNatSig`, `peanoBaseEnv`, `peanoTheoryEnv`: first-order Peano
  signature and theory environments for `Sum`.
- `Papers.arxiv_2409_13872.sumTotalCommFormula`: object-level formula for `sum-total-comm`.
- `Papers.arxiv_2409_13872.sumTotalCommCheckingProof`: Figure 1 semi-manual checking-mode
  Fitch proof (`main.tex:368–401`).
- `Papers.arxiv_2409_13872.sumTotalCommPartial`, `sumTotalCommUserReply`: Section 2.4
  mixed-initiative partial proof and user-supplied fragment (`main.tex:435–474`).

## Main results

- `Papers.arxiv_2409_13872.peanoTheoryEnv_sound`: semantic soundness on `ℕ`.
- `Papers.arxiv_2409_13872.sumZeroRhs_derivable`: automatic `FOND` derivation of
  `∀ n, Sum(n, Zero, n)` from `[sum-zero, sum-s]`.
- `Papers.arxiv_2409_13872.sumTotalComm_checking_mode_valid` and
  `sumTotalComm_derivable_checking_mode`: verification of Figure 1.
- `Papers.arxiv_2409_13872.sumTotalComm_autoSearch_stuck_on_succ_succ` and
  `sumTotalComm_proveAuto_top_fails`: universal failure of automatic search for all `fuel : ℕ`.
- `Papers.arxiv_2409_13872.sumTotalComm_mixedInitiative_prompts` and
  `sumTotalComm_mixedInitiative_completed`: exact Section 2.4 mixed-initiative trace and
  verified completion.
-/

public section

namespace Papers.arxiv_2409_13872

open FirstOrder FirstOrder.Language Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

/-! ### Peano-`Sum` First-Order Theory Environment -/

/-- Peano inductive datatype signature `(Zero, S)` inside `peanoSumLang`. -/
@[expose] def peanoNatSig : InductiveNatSig peanoSumLang where
  zero := peanoZeroSym
  succ := peanoSuccSym

/-- Standard `ℕ` satisfies the Peano induction principle for `peanoNatSig`. -/
theorem peanoNatSig_model : peanoNatSig.Model ℕ := by
  intro P h0 hs n
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-- Constant term `Zero` in `peanoSumLang`. -/
@[expose] def zeroT {α : Type*} : peanoSumLang.Term α :=
  peanoNatSig.zeroTerm

/-- Successor term `S(t)` in `peanoSumLang`. -/
@[expose] def succT {α : Type*} (t : peanoSumLang.Term α) : peanoSumLang.Term α :=
  peanoNatSig.succTerm t

/-- Atomic relational literal `Sum(t₁, t₂, t₃)` at bound depth `d`. -/
@[expose] def sumLit {α : Type*} {d : ℕ}
    (t₁ t₂ t₃ : peanoSumLang.Term (α ⊕ Fin d)) : FOFormula peanoSumLang α d :=
  .lit peanoSumRelSym ![t₁, t₂, t₃]

/-- Closed-bound atomic literal `Sum(t₁, t₂, t₃)` over free variables `α`. -/
@[expose] def sumLit0 {α : Type*} (t₁ t₂ t₃ : peanoSumLang.Term α) :
    FOFormula peanoSumLang α 0 :=
  sumLit (t₁.relabel Sum.inl) (t₂.relabel Sum.inl) (t₃.relabel Sum.inl)

/-- Rule schema `sum-zero`: `⊢ Sum(Zero, n, n)` (`main.tex:343, 348`). -/
@[expose] def sumZeroRule : RuleSchema peanoSumLang where
  name := "sum-zero"
  numVars := 1
  premises := []
  conclusion := sumLit0 zeroT (.var 0) (.var 0)

/-- Rule schema `sum-s`: `Sum(n₁, n₂, n₃) ⊢ Sum(S(n₁), n₂, S(n₃))` (`main.tex:350, 394`). -/
@[expose] def sumSuccRule : RuleSchema peanoSumLang where
  name := "sum-s"
  numVars := 3
  premises := [sumLit0 (.var 0) (.var 1) (.var 2)]
  conclusion := sumLit0 (succT (.var 0)) (.var 1) (succT (.var 2))

/-- Closed formula for auxiliary lemma `sum-zero-rhs` (`main.tex:343`):
`∀ (n : ℕ), Sum(n, Zero, n)`. -/
@[expose] def sumZeroRhsClosed : FOFormula peanoSumLang Empty 0 :=
  .all (sumLit (.var (.inr 0)) zeroT (.var (.inr 0)))

/-- Closed formula for auxiliary lemma `sum-s-rhs` (`main.tex:350, 395`):
`∀ (n₁ n₂ n₃ : ℕ), Sum(n₁, n₂, n₃) ⇒ Sum(n₁, S(n₂), S(n₃))`. -/
@[expose] def sumSuccRhsClosed : FOFormula peanoSumLang Empty 0 :=
  .all (.all (.all (.imp
    (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
    (sumLit (.var (.inr 0)) (succT (.var (.inr 1))) (succT (.var (.inr 2)))))))

/-- Closed formula for worked-example theorem `sum-total-comm` (`main.tex:335`):
`∀ (n₁ n₂ : ℕ), ∃ (n₃ : ℕ), Sum(n₁, n₂, n₃) ∧ Sum(n₂, n₁, n₃)`. -/
@[expose] def sumTotalCommClosed : FOFormula peanoSumLang Empty 0 :=
  .all (.all (.ex (.and
    (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
    (sumLit (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2))))))

/-- Open-context lifting of `sum-zero-rhs`. -/
@[expose] def sumZeroRhsFormula : FOFormula peanoSumLang ℕ 0 :=
  sumZeroRhsClosed.openClosed

/-- Open-context lifting of `sum-s-rhs`. -/
@[expose] def sumSuccRhsFormula : FOFormula peanoSumLang ℕ 0 :=
  sumSuccRhsClosed.openClosed

/-- Open-context lifting of `sum-total-comm`. -/
@[expose] def sumTotalCommFormula : FOFormula peanoSumLang ℕ 0 :=
  sumTotalCommClosed.openClosed

/-- Base theory environment containing only the two defining rules `sum-zero` and `sum-s`. -/
@[expose] def peanoBaseEnv : TheoryEnv peanoSumLang where
  rules := [sumZeroRule, sumSuccRule]
  theorems := []

/-- Named theorem `sum-zero-rhs` (`main.tex:343`). -/
@[expose] def sumZeroRhsThm : NamedTheorem peanoSumLang where
  name := "sum-zero-rhs"
  formula := sumZeroRhsClosed

/-- Named theorem `sum-s-rhs` (`main.tex:350, 395`). -/
@[expose] def sumSuccRhsThm : NamedTheorem peanoSumLang where
  name := "sum-s-rhs"
  formula := sumSuccRhsClosed

/-- Full worked-example theory environment (`sum-zero`, `sum-s`, `sum-zero-rhs`, `sum-s-rhs`). -/
@[expose] def peanoTheoryEnv : TheoryEnv peanoSumLang where
  rules := [sumZeroRule, sumSuccRule]
  theorems := [sumZeroRhsThm, sumSuccRhsThm]

private theorem realize_zeroT {α : Type*} (v : α → ℕ) :
    (zeroT : peanoSumLang.Term α).realize v = 0 := rfl

private theorem realize_succT {α : Type*} (t : peanoSumLang.Term α) (v : α → ℕ) :
    (succT t).realize v = t.realize v + 1 := rfl

private theorem realize_sumLit {α : Type*} {d : ℕ}
    (t₁ t₂ t₃ : peanoSumLang.Term (α ⊕ Fin d)) (v : α → ℕ) (xs : Fin d → ℕ) :
    (sumLit t₁ t₂ t₃).Realize v xs ↔
      PeanoSum (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
        (t₃.realize (Sum.elim v xs)) := by
  simp [sumLit, FOFormula.realize_lit, relMap_peanoSum]

private theorem realize_sumLit0 {α : Type*} (t₁ t₂ t₃ : peanoSumLang.Term α)
    (v : α → ℕ) :
    (sumLit0 t₁ t₂ t₃).Realize v ![] ↔
      PeanoSum (t₁.realize v) (t₂.realize v) (t₃.realize v) := by
  simp [sumLit0, realize_sumLit, Term.realize_relabel]

/-- Semantic equivalence between `sumTotalCommClosed` in `ℕ` and `sum_total_comm`. -/
theorem sumTotalCommClosed_realize_iff :
    sumTotalCommClosed.Realize (M := ℕ) Empty.elim ![] ↔
      ∀ n₁ n₂ : ℕ, ∃ n₃ : ℕ, PeanoSum n₁ n₂ n₃ ∧ PeanoSum n₂ n₁ n₃ := by
  simp only [sumTotalCommClosed, FOFormula.realize_all, FOFormula.realize_ex,
    FOFormula.realize_and, realize_sumLit]
  rfl

/-- Semantic soundness of `sum-zero` and `sum-s` in `ℕ`. -/
theorem peanoBaseEnv_sound : peanoBaseEnv.Sound ℕ := by
  constructor
  · intro r hr ρ hprems
    simp only [peanoBaseEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [sumZeroRule, realize_sumLit0, realize_zeroT, Term.realize_var]
      exact PeanoSum.sumZero (ρ 0)
    · have hp := hprems _ List.mem_cons_self
      simp only [sumSuccRule, realize_sumLit0, realize_succT, Term.realize_var] at hp ⊢
      exact PeanoSum.sumSucc hp
  · intro t ht
    simp [peanoBaseEnv] at ht

/-- Semantic soundness of the full worked-example theory environment on `ℕ`. -/
theorem peanoTheoryEnv_sound : peanoTheoryEnv.Sound ℕ := by
  refine ⟨peanoBaseEnv_sound.1, ?_⟩
  intro t ht
  simp only [peanoTheoryEnv, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · simp only [sumZeroRhsThm, sumZeroRhsClosed, FOFormula.realize_all, realize_sumLit]
    intro n
    exact peanoSum_zero_right n
  · simp only [sumSuccRhsThm, sumSuccRhsClosed, FOFormula.realize_all, FOFormula.realize_imp,
      realize_sumLit]
    intro n₁ n₂ n₃ h
    exact peanoSum_succ_right h

/-- Automatic proof search derives `sum-zero-rhs` (`∀ n, Sum(n, Zero, n)`) directly from the
base rules `[sum-zero, sum-s]` and Peano induction. -/
theorem sumZeroRhs_auto_proved :
    proveAuto peanoBaseEnv (some peanoNatSig) 6 [] sumZeroRhsFormula = true := by
  decide +kernel

/-- Object-level `FOND` derivability of `sum-zero-rhs` from `[sum-zero, sum-s]`. -/
theorem sumZeroRhs_derivable :
    InferenceSystem.DerivableIn (FOND peanoBaseEnv (some peanoNatSig))
      (([] : List (FOFormula peanoSumLang ℕ 0)), sumZeroRhsFormula) :=
  proveAuto_sound peanoBaseEnv (some peanoNatSig) 6 [] sumZeroRhsFormula sumZeroRhs_auto_proved

/-! ### Worked-Example Subgoals, Hypotheses, and Steps 3–13 -/

/-- Base-case goal `n₁ := Zero` (`main.tex:373`):
`∀ (n₂ : ℕ), ∃ (n₃ : ℕ), Sum(Zero, n₂, n₃) ∧ Sum(n₂, Zero, n₃)`. -/
@[expose] def sumZeroCaseGoal : FOFormula peanoSumLang ℕ 0 :=
  .all (.ex (.and
    (sumLit zeroT (.var (.inr 0)) (.var (.inr 1)))
    (sumLit (.var (.inr 0)) zeroT (.var (.inr 1)))))

/-- Outer induction hypothesis `ind-hyp` / `ind-hyp1` (`main.tex:376, 442`):
`∀ (n₂ : ℕ), ∃ (n₃ : ℕ), Sum(m₁, n₂, n₃) ∧ Sum(n₂, m₁, n₃)`. -/
@[expose] def indHyp1Formula (m₁ : ℕ) : FOFormula peanoSumLang ℕ 0 :=
  .all (.ex (.and
    (sumLit (.var (.inl m₁)) (.var (.inr 0)) (.var (.inr 1)))
    (sumLit (.var (.inr 0)) (.var (.inl m₁)) (.var (.inr 1)))))

/-- Outer inductive-step goal (`main.tex:401, 441`):
`∀ (n₂ : ℕ), ∃ (n₃ : ℕ), Sum(S(m₁), n₂, n₃) ∧ Sum(n₂, S(m₁), n₃)`. -/
@[expose] def indStep1Goal (m₁ : ℕ) : FOFormula peanoSumLang ℕ 0 :=
  .all (.ex (.and
    (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
    (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1)))))

/-- Inner induction hypothesis `ind-hyp2` (`main.tex:449`):
`∃ (n₃ : ℕ), Sum(S(m₁), m₂, n₃) ∧ Sum(m₂, S(m₁), n₃)`. -/
@[expose] def indHyp2Formula (m₁ m₂ : ℕ) : FOFormula peanoSumLang ℕ 0 :=
  .ex (.and
    (sumLit (succT (.var (.inl m₁))) (.var (.inl m₂)) (.var (.inr 0)))
    (sumLit (.var (.inl m₂)) (succT (.var (.inl m₁))) (.var (.inr 0))))

/-- Subgoal `S(m₁), Zero` (`main.tex:384`):
`∃ (n₃ : ℕ), Sum(S(m₁), Zero, n₃) ∧ Sum(Zero, S(m₁), n₃)`. -/
@[expose] def sumSuccZeroGoal (m₁ : ℕ) : FOFormula peanoSumLang ℕ 0 :=
  .ex (.and
    (sumLit (succT (.var (.inl m₁))) zeroT (.var (.inr 0)))
    (sumLit zeroT (succT (.var (.inl m₁))) (.var (.inr 0))))

/-- Subgoal `S(m₁), S(m₂)` (`main.tex:400, 429, 448`):
`∃ (n₃ : ℕ), Sum(S(m₁), S(m₂), n₃) ∧ Sum(S(m₂), S(m₁), n₃)`. -/
@[expose] def sumSuccSuccGoal (m₁ m₂ : ℕ) : FOFormula peanoSumLang ℕ 0 :=
  .ex (.and
    (sumLit (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) (.var (.inr 0)))
    (sumLit (succT (.var (.inl m₂))) (succT (.var (.inl m₁))) (.var (.inr 0))))

/-- Explicit Fitch proof steps **3–13** for the `S(m₁), S(m₂)` subgoal, shared verbatim
between Figure 1 (`main.tex:389–400`, with `ihLbl = "ind-hyp"`) and Section 2.4
(`main.tex:463–474`, with `ihLbl = "ind-hyp1"`). -/
@[expose] def sumSuccSuccSteps (m₁ m₂ n₃ : ℕ) (ihLbl : String) : FitchBlock peanoSumLang :=
  let tm₁ : peanoSumLang.Term ℕ := .var m₁
  let tm₂ : peanoSumLang.Term ℕ := .var m₂
  let tn₃ : peanoSumLang.Term ℕ := .var n₃
  let sm₁ : peanoSumLang.Term ℕ := succT tm₁
  let sm₂ : peanoSumLang.Term ℕ := succT tm₂
  let sn₃ : peanoSumLang.Term ℕ := succT tn₃
  let step3 : FOFormula peanoSumLang ℕ 0 :=
    .ex (.and
      (sumLit (.var (.inl m₁)) (succT (.var (.inl m₂))) (.var (.inr 0)))
      (sumLit (succT (.var (.inl m₂))) (.var (.inl m₁)) (.var (.inr 0))))
  let step5 : FOFormula peanoSumLang ℕ 0 := sumLit0 tm₁ sm₂ tn₃
  let step6 : FOFormula peanoSumLang ℕ 0 := sumLit0 sm₂ tm₁ tn₃
  let step7 : FOFormula peanoSumLang ℕ 0 := sumLit0 sm₁ sm₂ sn₃
  let step8a : FOFormula peanoSumLang ℕ 0 :=
    .all (.all (.imp
      (sumLit (succT (.var (.inl m₂))) (.var (.inr 0)) (.var (.inr 1)))
      (sumLit (succT (.var (.inl m₂))) (succT (.var (.inr 0))) (succT (.var (.inr 1))))))
  let step8b : FOFormula peanoSumLang ℕ 0 :=
    .all (.imp
      (sumLit (succT (.var (.inl m₂))) (.var (.inl m₁)) (.var (.inr 0)))
      (sumLit (succT (.var (.inl m₂))) (succT (.var (.inl m₁))) (succT (.var (.inr 0)))))
  let step9 : FOFormula peanoSumLang ℕ 0 :=
    .imp (sumLit0 sm₂ tm₁ tn₃) (sumLit0 sm₂ sm₁ sn₃)
  let step10 : FOFormula peanoSumLang ℕ 0 := sumLit0 sm₂ sm₁ sn₃
  let step11 : FOFormula peanoSumLang ℕ 0 := .and step7 step10
  let goal := sumSuccSuccGoal m₁ m₂
  let innerBox : FitchBlock peanoSumLang :=
    .step "5" step5 (.byAndElimL "p") <|
    .step "6" step6 (.byAndElimR "p") <|
    .step "7" step7 (.byRule "sum-s" (fun | 0 => tm₁ | 1 => sm₂ | _ => tn₃) ["5"]) <|
    .step "8" sumSuccRhsFormula (.byTheorem "sum-s-rhs") <|
    .step "8a" step8a (.byAllElim "8" sm₂) <|
    .step "8b" step8b (.byAllElim "8a" tm₁) <|
    .step "9" step9 (.byAllElim "8b" tn₃) <|
    .step "10" step10 (.byImpElim "9" "6") <|
    .step "11" step11 (.byAndIntro "7" "10") <|
    .single "12" goal (.byExIntro "11" sn₃)
  .step "3" step3 (.byAllElim ihLbl sm₂) <|
  .single "13" goal (.byExElim "3" n₃ "p" innerBox)

/-! ### Figure 1: Semi-Manual Checking-Mode Proof (`main.tex:368–401`) -/

/-- Complete Figure 1 (`fig:formal`, `main.tex:368–401`) checking-mode Fitch proof of
`sum-total-comm`: induction on `n₁`, automatic `prove` on `Zero`, `for any N₂` + case analysis
on `N₂`, automatic `prove` on `S(m₁), Zero`, and explicit steps 3–13 on `S(m₁), S(m₂)`. -/
@[expose] def sumTotalCommCheckingProof : FitchBlock peanoSumLang :=
  let zeroBranch : FitchBlock peanoSumLang :=
    .single "1" sumZeroCaseGoal (.byProve 6)
  let caseGoal : FOFormula peanoSumLang ℕ 0 :=
    .ex (.and
      (sumLit (succT (.var (.inl 0))) (.var (.inl 1)) (.var (.inr 0)))
      (sumLit (.var (.inl 1)) (succT (.var (.inl 0))) (.var (.inr 0))))
  let zeroSub : FitchBlock peanoSumLang :=
    .single "2" (sumSuccZeroGoal 0) (.byProve 6)
  let succSub : FitchBlock peanoSumLang :=
    sumSuccSuccSteps 0 2 3 "ind-hyp"
  let caseBlock : FitchBlock peanoSumLang :=
    .single "case" caseGoal (.byCaseAnalysis 1 2 zeroSub succSub)
  let succBranch : FitchBlock peanoSumLang :=
    .single "14" (indStep1Goal 0) (.byAllIntro 1 caseBlock)
  .single "sum-total-comm" sumTotalCommFormula
    (.byInduction 0 "ind-hyp" zeroBranch succBranch)

/-- Figure 1's semi-manual checking-mode proof of `sum-total-comm` passes `checkFitchBlock`. -/
theorem sumTotalComm_checking_mode_valid :
    checkFitchBlock peanoTheoryEnv (some peanoNatSig) []
      sumTotalCommCheckingProof sumTotalCommFormula = true := by
  decide +kernel

/-- Object-level `FOND` derivation of `sum-total-comm` certified by Figure 1. -/
theorem sumTotalComm_derivable_checking_mode :
    InferenceSystem.DerivableIn (FOND peanoTheoryEnv (some peanoNatSig))
      (([] : List (FOFormula peanoSumLang ℕ 0)), sumTotalCommFormula) :=
  checkFitchBlock_sound peanoTheoryEnv (some peanoNatSig) []
    sumTotalCommCheckingProof sumTotalCommFormula sumTotalComm_checking_mode_valid

/-- Semantic recovery of `∀ n₁ n₂, ∃ n₃, PeanoSum n₁ n₂ n₃ ∧ PeanoSum n₂ n₁ n₃` directly from
the verified checking-mode proof via `checkFitchBlock_semantically_sound`. -/
theorem sumTotalComm_semantic_from_checking_mode :
    ∀ n₁ n₂ : ℕ, ∃ n₃ : ℕ, PeanoSum n₁ n₂ n₃ ∧ PeanoSum n₂ n₁ n₃ := by
  have hreal := checkFitchBlock_semantically_sound (M := ℕ) peanoTheoryEnv (some peanoNatSig)
    peanoTheoryEnv_sound (fun _ h => by cases h; exact peanoNatSig_model) []
    sumTotalCommCheckingProof sumTotalCommFormula sumTotalComm_checking_mode_valid
    (fun _ => 0) (by simp)
  rw [sumTotalCommFormula, FOFormula.realize_openClosed] at hreal
  exact sumTotalCommClosed_realize_iff.mp hreal

/-! ### Universal Failure of Automatic Proof Search on `S(m₁), S(m₂)` (Section 3) -/

/-- Context predicate asserting no formula in `Γ` is an atomic relational literal. -/
private def NoLitCtx (Γ : List (MFormula peanoSumLang)) : Prop :=
  ∀ γ ∈ Γ, ∀ l (R : peanoSumLang.Relations l) ts, γ ≠ .lit R ts

private theorem noLitCtx_map_applySubst (σ : Subst peanoSumLang ℕ)
    {Γ : List (MFormula peanoSumLang)} (h : NoLitCtx Γ) :
    NoLitCtx (Γ.map (applySubstFormula σ)) := by
  intro γ' hγ' l R ts heq
  rcases List.mem_map.mp hγ' with ⟨γ, hγ, rfl⟩
  cases γ with
  | lit R' ts' => exact h _ hγ _ R' ts' rfl
  | and _ _ | or _ _ | imp _ _ | all _ | ex _ => simp at heq

private theorem tryEnvMatch_eq_none_of_noLit {uFuel : ℕ} {Γ : List (MFormula peanoSumLang)}
    {l : ℕ} {R : peanoSumLang.Relations l} {ts : Fin l → peanoSumLang.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)}
    (h : NoLitCtx Γ) :
    tryEnvMatch uFuel (.lit R ts) Γ = none := by
  induction Γ with
  | nil => rfl
  | cons γ rest ih =>
      have hγ : unifyLit uFuel γ (.lit R ts) = none := by
        cases γ with
        | lit R' ts' => exact False.elim (h _ List.mem_cons_self _ R' ts' rfl)
        | and _ _ | or _ _ | imp _ _ | all _ | ex _ => rfl
      rw [tryEnvMatch_cons, hγ]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem applySubst_zeroT (σ : Subst peanoSumLang ℕ) :
    applySubst σ (zeroT : peanoSumLang.Term (ℕ ⊕ ℕ)) = zeroT := by
  rw [zeroT, InductiveNatSig.zeroTerm_eq_func, applySubst_func]
  congr 1; funext i; exact Fin.elim0 i

private theorem applySubst_succT (σ : Subst peanoSumLang ℕ) (t : peanoSumLang.Term (ℕ ⊕ ℕ)) :
    applySubst σ (succT t) = succT (applySubst σ t) := by
  rw [succT, InductiveNatSig.succTerm_eq_func, applySubst_func]
  congr 1; funext i; fin_cases i; rfl

private theorem substFreeTerm_zeroT {α β : Type*} {d : ℕ} (σ : α → peanoSumLang.Term β) :
    FOFormula.substFreeTerm (d := d) σ peanoNatSig.zeroTerm = peanoNatSig.zeroTerm := by
  rw [InductiveNatSig.zeroTerm_eq_func, FOFormula.substFreeTerm_func]
  congr 1; funext i; exact Fin.elim0 i

private theorem substFreeTerm_succT {α β : Type*} {d : ℕ} (σ : α → peanoSumLang.Term β)
    (t : peanoSumLang.Term (α ⊕ Fin d)) :
    FOFormula.substFreeTerm σ (peanoNatSig.succTerm t) =
      peanoNatSig.succTerm (FOFormula.substFreeTerm σ t) := by
  rw [InductiveNatSig.succTerm_eq_func, FOFormula.substFreeTerm_func]
  congr 1; funext i; fin_cases i; rfl

private theorem openBoundTerm_zeroT {α : Type*} {d : ℕ} (t : peanoSumLang.Term α) :
    FOFormula.openBoundTerm (d := d) t peanoNatSig.zeroTerm = peanoNatSig.zeroTerm := by
  rw [InductiveNatSig.zeroTerm_eq_func, FOFormula.openBoundTerm_func]
  congr 1; funext i; exact Fin.elim0 i

private theorem openBoundTerm_succT {α : Type*} {d : ℕ} (t : peanoSumLang.Term α)
    (u : peanoSumLang.Term (α ⊕ Fin (d + 1))) :
    FOFormula.openBoundTerm t (peanoNatSig.succTerm u) =
      peanoNatSig.succTerm (FOFormula.openBoundTerm t u) := by
  rw [InductiveNatSig.succTerm_eq_func, FOFormula.openBoundTerm_func]
  congr 1; funext i; fin_cases i; rfl

private theorem substFreeTerm_relabel_inl {α β : Type*} (σ : α → peanoSumLang.Term β)
    (t : peanoSumLang.Term α) :
    FOFormula.substFreeTerm (d := 0) σ (t.relabel Sum.inl) = (t.subst σ).relabel Sum.inl := by
  rw [FOFormula.substFreeTerm_eq_subst, term_relabel_eq_subst, term_relabel_eq_subst,
    term_subst_comp, term_subst_comp]
  congr 1; funext a
  change (σ a).relabel Sum.inl = (σ a).subst (fun b => .var (.inl b))
  exact term_relabel_eq_subst Sum.inl (σ a)

private theorem applySubstFormula_sumLit0 (σ : Subst peanoSumLang ℕ)
    (a b c : peanoSumLang.Term (ℕ ⊕ ℕ)) :
    applySubstFormula σ (sumLit0 a b c) =
      sumLit0 (applySubst σ a) (applySubst σ b) (applySubst σ c) := by
  simp only [sumLit0, sumLit, applySubstFormula_lit]
  congr 1; funext i; fin_cases i
  · change FOFormula.substFreeTerm _ (a.relabel Sum.inl) = (applySubst σ a).relabel Sum.inl
    rw [substFreeTerm_relabel_inl, applySubst_eq_substMeta]; rfl
  · change FOFormula.substFreeTerm _ (b.relabel Sum.inl) = (applySubst σ b).relabel Sum.inl
    rw [substFreeTerm_relabel_inl, applySubst_eq_substMeta]; rfl
  · change FOFormula.substFreeTerm _ (c.relabel Sum.inl) = (applySubst σ c).relabel Sum.inl
    rw [substFreeTerm_relabel_inl, applySubst_eq_substMeta]; rfl

private theorem sumLit0_arg_eq {a₁ b₁ c₁ a₂ b₂ c₂ : peanoSumLang.Term (ℕ ⊕ ℕ)}
    (h : sumLit0 a₁ b₁ c₁ = sumLit0 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp only [sumLit0, sumLit] at h
  injection h with _ _ _ hts
  have h0 : a₁.relabel Sum.inl = a₂.relabel Sum.inl := congrFun hts 0
  have h1 : b₁.relabel Sum.inl = b₂.relabel Sum.inl := congrFun hts 1
  have h2 : c₁.relabel Sum.inl = c₂.relabel Sum.inl := congrFun hts 2
  have hinj : ∀ u v : peanoSumLang.Term (ℕ ⊕ ℕ),
      (u.relabel Sum.inl : peanoSumLang.Term ((ℕ ⊕ ℕ) ⊕ Fin 0)) = v.relabel Sum.inl → u = v := by
    intro u v huv
    have := congrArg termOfBound0 huv
    simpa [termOfBound0_relabel_inl] using this
  exact ⟨hinj a₁ a₂ h0, hinj b₁ b₂ h1, hinj c₁ c₂ h2⟩

private theorem unifyLit_sumLit0_eq {uFuel : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : peanoSumLang.Term (ℕ ⊕ ℕ)}
    {σ : Subst peanoSumLang ℕ}
    (h : unifyLit uFuel (sumLit0 a₁ b₁ c₁) (sumLit0 a₂ b₂ c₂) = some σ) :
    applySubst σ a₁ = applySubst σ a₂ ∧
    applySubst σ b₁ = applySubst σ b₂ ∧
    applySubst σ c₁ = applySubst σ c₂ := by
  have hs := unifyLit_sound h
  rw [applySubstFormula_sumLit0, applySubstFormula_sumLit0] at hs
  exact sumLit0_arg_eq hs

private theorem peanoTheoryEnv_rules : peanoTheoryEnv.rules = [sumZeroRule, sumSuccRule] := rfl

private theorem peanoTheoryEnv_theorems :
    peanoTheoryEnv.theorems = [sumZeroRhsThm, sumSuccRhsThm] := rfl

private theorem freshenRuleFormula_sumZeroRule (nm : ℕ) :
    freshenRuleFormula nm sumZeroRule.conclusion =
      sumLit0 zeroT (.var (.inr nm)) (.var (.inr nm)) := by
  simp only [sumZeroRule, sumLit0, sumLit, freshenRuleFormula_lit]
  congr 1; funext i; fin_cases i
  · simp [zeroT, peanoNatSig.relabel_zeroTerm, substFreeTerm_zeroT]
  · rfl
  · rfl

private theorem freshenRuleFormula_sumSuccRule_concl (nm : ℕ) :
    freshenRuleFormula nm sumSuccRule.conclusion =
      sumLit0 (succT (.var (.inr nm))) (.var (.inr (nm + 1))) (succT (.var (.inr (nm + 2)))) := by
  simp only [sumSuccRule, sumLit0, sumLit, freshenRuleFormula_lit]
  congr 1; funext i; fin_cases i
  · simp [succT, peanoNatSig.relabel_succTerm, substFreeTerm_succT]
  · rfl
  · simp [succT, peanoNatSig.relabel_succTerm, substFreeTerm_succT]

private theorem freshenRuleFormula_sumSuccRule_prem (nm : ℕ) :
    freshenRuleFormula nm (sumLit0 (.var 0) (.var 1) (.var 2)) =
      sumLit0 (.var (.inr nm)) (.var (.inr (nm + 1))) (.var (.inr (nm + 2))) := by
  simp only [sumLit0, sumLit, freshenRuleFormula_lit]
  congr 1; funext i; fin_cases i <;> rfl

private theorem peelTheorem_sumZeroRhs (nm : ℕ) :
    peelTheorem nm (sumZeroRhsThm.formula.openClosed : MFormula peanoSumLang) =
      ([], sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)), nm + 1) := by
  simp only [sumZeroRhsThm, sumZeroRhsClosed, FOFormula.openClosed_all, FOFormula.openClosed_lit,
    peelTheorem_all, peelTheorem_lit, FOFormula.openBound_lit, sumLit0, sumLit]
  congr 2; congr 1; funext i; fin_cases i
  · rfl
  · simp [zeroT, peanoNatSig.relabel_zeroTerm, substFreeTerm_zeroT, openBoundTerm_zeroT]
  · rfl

private theorem peelTheorem_sumSuccRhs (nm : ℕ) :
    peelTheorem nm (sumSuccRhsThm.formula.openClosed : MFormula peanoSumLang) =
      ([sumLit0 (.var (.inr nm)) (.var (.inr (nm + 1))) (.var (.inr (nm + 2)))],
        sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))),
        nm + 3) := by
  simp only [sumSuccRhsThm, sumSuccRhsClosed, FOFormula.openClosed_all, FOFormula.openClosed_imp,
    FOFormula.openClosed_lit, peelTheorem_all, peelTheorem_imp, peelTheorem_lit,
    FOFormula.openBound_all, FOFormula.openBound_imp, FOFormula.openBound_lit, sumLit0, sumLit]
  have h1 :
      FOFormula.lit peanoSumRelSym (fun i : Fin 3 =>
        FOFormula.openBoundTerm (Term.var (Sum.inr (nm + 1 + 1)) : peanoSumLang.Term (ℕ ⊕ ℕ))
          (FOFormula.openBoundTerm (Term.var (Sum.inr (nm + 1)) : peanoSumLang.Term (ℕ ⊕ ℕ))
            (FOFormula.openBoundTerm (Term.var (Sum.inr nm) : peanoSumLang.Term (ℕ ⊕ ℕ))
              (FOFormula.substFreeTerm (Empty.elim : Empty → peanoSumLang.Term (ℕ ⊕ ℕ))
                (![Term.var (Sum.inr (0 : Fin 3)), Term.var (Sum.inr 1),
                  Term.var (Sum.inr 2)] i))))) =
      sumLit0 (.var (.inr nm)) (.var (.inr (nm + 1))) (.var (.inr (nm + 2))) := by
    simp only [sumLit0, sumLit]
    congr 1; funext i; fin_cases i <;> rfl
  have h2 :
      FOFormula.lit peanoSumRelSym (fun i : Fin 3 =>
        FOFormula.openBoundTerm (Term.var (Sum.inr (nm + 1 + 1)) : peanoSumLang.Term (ℕ ⊕ ℕ))
          (FOFormula.openBoundTerm (Term.var (Sum.inr (nm + 1)) : peanoSumLang.Term (ℕ ⊕ ℕ))
            (FOFormula.openBoundTerm (Term.var (Sum.inr nm) : peanoSumLang.Term (ℕ ⊕ ℕ))
              (FOFormula.substFreeTerm (Empty.elim : Empty → peanoSumLang.Term (ℕ ⊕ ℕ))
                (![Term.var (Sum.inr (0 : Fin 3)), succT (Term.var (Sum.inr 1)),
                  succT (Term.var (Sum.inr 2))] i))))) =
      sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))) := by
    simp only [sumLit0, sumLit]
    congr 1; funext i; fin_cases i
    · rfl
    · simp [succT, peanoNatSig.relabel_succTerm, substFreeTerm_succT, openBoundTerm_succT]; rfl
    · simp [succT, peanoNatSig.relabel_succTerm, substFreeTerm_succT, openBoundTerm_succT]; rfl
  simp only [sumLit0, sumLit] at h1 h2
  rw [h1, h2]

/-- Shape 0: `autoSearch` fails for every `fuel` on `Sum(m₁, m₂, u)` when `Γ` has no literals. -/
private theorem autoSearch_stuck_var_var (m₁ m₂ : ℕ) :
    ∀ (fuel nr nm : ℕ) (Γ : List (MFormula peanoSumLang)) (u : peanoSumLang.Term (ℕ ⊕ ℕ)),
      NoLitCtx Γ →
      autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ
        (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, nr, nm, Γ, u, hΓ => by
      have henv := tryEnvMatch_eq_none_of_noLit (uFuel := fuel + 16)
        (R := peanoSumRelSym)
        (ts := ![(Term.var (.inl m₁)).relabel Sum.inl,
          (Term.var (.inl m₂)).relabel Sum.inl, u.relabel Sum.inl]) hΓ
      have hzr : unifyLit (fuel + 16) (freshenRuleFormula nm sumZeroRule.conclusion)
          (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) = none := by
        rw [freshenRuleFormula_sumZeroRule]
        cases h : unifyLit (fuel + 16) (sumLit0 zeroT (.var (.inr nm)) (.var (.inr nm)))
            (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h0 := (unifyLit_sumLit0_eq h).1
            rw [applySubst_zeroT, applySubst_var_inl] at h0
            exact False.elim (peanoNatSig.zeroTerm_ne_var (Sum.inl (β := ℕ) m₁) h0)
      have hsr : unifyLit (fuel + 16) (freshenRuleFormula nm sumSuccRule.conclusion)
          (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) = none := by
        rw [freshenRuleFormula_sumSuccRule_concl]
        cases h : unifyLit (fuel + 16)
            (sumLit0 (succT (.var (.inr nm))) (.var (.inr (nm + 1))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h0 := (unifyLit_sumLit0_eq h).1
            rw [applySubst_succT, applySubst_var_inl] at h0
            exact False.elim (peanoNatSig.succTerm_ne_var _ (Sum.inl (β := ℕ) m₁) h0)
      have hzt : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
          (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) = none := by
        cases h : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
            (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h1 := (unifyLit_sumLit0_eq h).2.1
            rw [applySubst_zeroT, applySubst_var_inl] at h1
            exact False.elim (peanoNatSig.zeroTerm_ne_var (Sum.inl (β := ℕ) m₂) h1)
      have hst : unifyLit (fuel + 16)
          (sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))))
          (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) = none := by
        cases h : unifyLit (fuel + 16)
            (sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h1 := (unifyLit_sumLit0_eq h).2.1
            rw [applySubst_succT, applySubst_var_inl] at h1
            exact False.elim (peanoNatSig.succTerm_ne_var _ (Sum.inl (β := ℕ) m₂) h1)
      have hrules :
          tryRuleSchemas (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) [sumZeroRule, sumSuccRule] = none := by
        simp only [tryRuleSchemas_cons, tryRuleSchemas_nil, hzr, hsr]
      have hthms :
          tryNamedTheorems (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (.var (.inl m₁)) (.var (.inl m₂)) u) [sumZeroRhsThm, sumSuccRhsThm] =
            none := by
        simp only [tryNamedTheorems_cons, tryNamedTheorems_nil, peelTheorem_sumZeroRhs,
          peelTheorem_sumSuccRhs, hzt, hst]
      dsimp only [sumLit0, sumLit] at hrules hthms ⊢
      rw [autoSearch_succ_lit, peanoTheoryEnv_rules, peanoTheoryEnv_theorems, henv, hrules, hthms]

/-- Shape 1: `autoSearch` fails for every `fuel` on `Sum(m₁, S(m₂), u)` under `NoLitCtx`. -/
private theorem autoSearch_stuck_var_succ (m₁ m₂ : ℕ) :
    ∀ (fuel nr nm : ℕ) (Γ : List (MFormula peanoSumLang)) (u : peanoSumLang.Term (ℕ ⊕ ℕ)),
      NoLitCtx Γ →
      autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ
        (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, nr, nm, Γ, u, hΓ => by
      have henv := tryEnvMatch_eq_none_of_noLit (uFuel := fuel + 16)
        (R := peanoSumRelSym)
        (ts := ![(Term.var (.inl m₁)).relabel Sum.inl,
          (succT (.var (.inl m₂))).relabel Sum.inl, u.relabel Sum.inl]) hΓ
      have hzr : unifyLit (fuel + 16) (freshenRuleFormula nm sumZeroRule.conclusion)
          (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) = none := by
        rw [freshenRuleFormula_sumZeroRule]
        cases h : unifyLit (fuel + 16) (sumLit0 zeroT (.var (.inr nm)) (.var (.inr nm)))
            (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have h0 := (unifyLit_sumLit0_eq h).1
            rw [applySubst_zeroT, applySubst_var_inl] at h0
            exact False.elim (peanoNatSig.zeroTerm_ne_var (Sum.inl (β := ℕ) m₁) h0)
      have hsr : unifyLit (fuel + 16) (freshenRuleFormula nm sumSuccRule.conclusion)
          (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) = none := by
        rw [freshenRuleFormula_sumSuccRule_concl]
        cases h : unifyLit (fuel + 16)
            (sumLit0 (succT (.var (.inr nm))) (.var (.inr (nm + 1))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have h0 := (unifyLit_sumLit0_eq h).1
            rw [applySubst_succT, applySubst_var_inl] at h0
            exact False.elim (peanoNatSig.succTerm_ne_var _ (Sum.inl (β := ℕ) m₁) h0)
      have hzt : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
          (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) = none := by
        cases h : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
            (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have h1 := (unifyLit_sumLit0_eq h).2.1
            rw [applySubst_zeroT, applySubst_succT, applySubst_var_inl] at h1
            exact False.elim (peanoNatSig.zeroTerm_ne_succTerm _ h1)
      have hrules :
          tryRuleSchemas (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u)
            [sumZeroRule, sumSuccRule] = none := by
        simp only [tryRuleSchemas_cons, tryRuleSchemas_nil, hzr, hsr]
      have hthms :
          tryNamedTheorems (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u)
            [sumZeroRhsThm, sumSuccRhsThm] = none := by
        simp only [tryNamedTheorems_cons, tryNamedTheorems_nil, peelTheorem_sumZeroRhs,
          peelTheorem_sumSuccRhs, hzt]
        cases hu : unifyLit (fuel + 16)
            (sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have ⟨h0, h1, _⟩ := unifyLit_sumLit0_eq hu
            rw [applySubst_var_inl] at h0
            rw [applySubst_succT, applySubst_succT, applySubst_var_inl] at h1
            have h1' := peanoNatSig.succTerm_injective h1
            have hprem :
                applySubstFormula σ
                  (sumLit0 (.var (.inr nm)) (.var (.inr (nm + 1))) (.var (.inr (nm + 2)))) =
                sumLit0 (.var (.inl m₁)) (.var (.inl m₂))
                  (applySubst σ (.var (.inr (nm + 2)))) := by
              rw [applySubstFormula_sumLit0, h0, h1']
            have hsub := autoSearch_stuck_var_var m₁ m₂ fuel nr (nm + 3)
              (Γ.map (applySubstFormula σ)) (applySubst σ (.var (.inr (nm + 2))))
              (noLitCtx_map_applySubst σ hΓ)
            rw [← hprem] at hsub
            simp only [List.map_cons, List.map_nil, searchGoalList_cons]
            rw [hsub]
      dsimp only [sumLit0, sumLit] at hrules hthms ⊢
      rw [autoSearch_succ_lit, peanoTheoryEnv_rules, peanoTheoryEnv_theorems, henv, hrules, hthms]

/-- Shape 2: `autoSearch` fails for every `fuel` on `Sum(S(m₁), m₂, u)` under `NoLitCtx`. -/
private theorem autoSearch_stuck_succ_var (m₁ m₂ : ℕ) :
    ∀ (fuel nr nm : ℕ) (Γ : List (MFormula peanoSumLang)) (u : peanoSumLang.Term (ℕ ⊕ ℕ)),
      NoLitCtx Γ →
      autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ
        (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, nr, nm, Γ, u, hΓ => by
      have henv := tryEnvMatch_eq_none_of_noLit (uFuel := fuel + 16)
        (R := peanoSumRelSym)
        (ts := ![(succT (.var (.inl m₁))).relabel Sum.inl,
          (Term.var (.inl m₂)).relabel Sum.inl, u.relabel Sum.inl]) hΓ
      have hzr : unifyLit (fuel + 16) (freshenRuleFormula nm sumZeroRule.conclusion)
          (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) = none := by
        rw [freshenRuleFormula_sumZeroRule]
        cases h : unifyLit (fuel + 16) (sumLit0 zeroT (.var (.inr nm)) (.var (.inr nm)))
            (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h0 := (unifyLit_sumLit0_eq h).1
            rw [applySubst_zeroT, applySubst_succT, applySubst_var_inl] at h0
            exact False.elim (peanoNatSig.zeroTerm_ne_succTerm _ h0)
      have hzt : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
          (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) = none := by
        cases h : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
            (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h1 := (unifyLit_sumLit0_eq h).2.1
            rw [applySubst_zeroT, applySubst_var_inl] at h1
            exact False.elim (peanoNatSig.zeroTerm_ne_var (Sum.inl (β := ℕ) m₂) h1)
      have hst : unifyLit (fuel + 16)
          (sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))))
          (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) = none := by
        cases h : unifyLit (fuel + 16)
            (sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have h1 := (unifyLit_sumLit0_eq h).2.1
            rw [applySubst_succT, applySubst_var_inl] at h1
            exact False.elim (peanoNatSig.succTerm_ne_var _ (Sum.inl (β := ℕ) m₂) h1)
      have hrules :
          tryRuleSchemas (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u)
            [sumZeroRule, sumSuccRule] = none := by
        simp only [tryRuleSchemas_cons, tryRuleSchemas_nil, hzr]
        rw [freshenRuleFormula_sumSuccRule_concl]
        cases hu : unifyLit (fuel + 16)
            (sumLit0 (succT (.var (.inr nm))) (.var (.inr (nm + 1))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u) with
        | none => rfl
        | some σ =>
            have ⟨h0, h1, _⟩ := unifyLit_sumLit0_eq hu
            rw [applySubst_succT, applySubst_succT, applySubst_var_inl] at h0
            have h0' := peanoNatSig.succTerm_injective h0
            rw [applySubst_var_inl] at h1
            have hprem :
                applySubstFormula σ (freshenRuleFormula nm (sumLit0 (.var 0) (.var 1) (.var 2))) =
                sumLit0 (.var (.inl m₁)) (.var (.inl m₂))
                  (applySubst σ (.var (.inr (nm + 2)))) := by
              rw [freshenRuleFormula_sumSuccRule_prem, applySubstFormula_sumLit0, h0', h1]
            have hsub := autoSearch_stuck_var_var m₁ m₂ fuel nr (nm + ruleVarSpan sumSuccRule)
              (Γ.map (applySubstFormula σ)) (applySubst σ (.var (.inr (nm + 2))))
              (noLitCtx_map_applySubst σ hΓ)
            rw [← hprem] at hsub
            have hps : sumSuccRule.premises = [sumLit0 (.var 0) (.var 1) (.var 2)] := rfl
            rw [hps]
            simp only [List.map_cons, List.map_nil, searchGoalList_cons]
            rw [hsub]
      have hthms :
          tryNamedTheorems (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂)) u)
            [sumZeroRhsThm, sumSuccRhsThm] = none := by
        simp only [tryNamedTheorems_cons, tryNamedTheorems_nil, peelTheorem_sumZeroRhs,
          peelTheorem_sumSuccRhs, hzt, hst]
      dsimp only [sumLit0, sumLit] at hrules hthms ⊢
      rw [autoSearch_succ_lit, peanoTheoryEnv_rules, peanoTheoryEnv_theorems, henv, hrules, hthms]

/-- Shape 3: `autoSearch` fails for every `fuel` on `Sum(S(m₁), S(m₂), u)` under `NoLitCtx`. -/
private theorem autoSearch_stuck_succ_succ_lit (m₁ m₂ : ℕ) :
    ∀ (fuel nr nm : ℕ) (Γ : List (MFormula peanoSumLang)) (u : peanoSumLang.Term (ℕ ⊕ ℕ)),
      NoLitCtx Γ →
      autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ
        (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, nr, nm, Γ, u, hΓ => by
      have henv := tryEnvMatch_eq_none_of_noLit (uFuel := fuel + 16)
        (R := peanoSumRelSym)
        (ts := ![(succT (.var (.inl m₁))).relabel Sum.inl,
          (succT (.var (.inl m₂))).relabel Sum.inl, u.relabel Sum.inl]) hΓ
      have hzr : unifyLit (fuel + 16) (freshenRuleFormula nm sumZeroRule.conclusion)
          (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) = none := by
        rw [freshenRuleFormula_sumZeroRule]
        cases h : unifyLit (fuel + 16) (sumLit0 zeroT (.var (.inr nm)) (.var (.inr nm)))
            (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have h0 := (unifyLit_sumLit0_eq h).1
            rw [applySubst_zeroT, applySubst_succT, applySubst_var_inl] at h0
            exact False.elim (peanoNatSig.zeroTerm_ne_succTerm _ h0)
      have hzt : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
          (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) = none := by
        cases h : unifyLit (fuel + 16) (sumLit0 (.var (.inr nm)) zeroT (.var (.inr nm)))
            (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have h1 := (unifyLit_sumLit0_eq h).2.1
            rw [applySubst_zeroT, applySubst_succT, applySubst_var_inl] at h1
            exact False.elim (peanoNatSig.zeroTerm_ne_succTerm _ h1)
      have hrules :
          tryRuleSchemas (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u)
            [sumZeroRule, sumSuccRule] = none := by
        simp only [tryRuleSchemas_cons, tryRuleSchemas_nil, hzr]
        rw [freshenRuleFormula_sumSuccRule_concl]
        cases hu : unifyLit (fuel + 16)
            (sumLit0 (succT (.var (.inr nm))) (.var (.inr (nm + 1))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have ⟨h0, h1, _⟩ := unifyLit_sumLit0_eq hu
            rw [applySubst_succT, applySubst_succT, applySubst_var_inl] at h0
            have h0' := peanoNatSig.succTerm_injective h0
            rw [applySubst_succT, applySubst_var_inl] at h1
            have hprem :
                applySubstFormula σ (freshenRuleFormula nm (sumLit0 (.var 0) (.var 1) (.var 2))) =
                sumLit0 (.var (.inl m₁)) (succT (.var (.inl m₂)))
                  (applySubst σ (.var (.inr (nm + 2)))) := by
              rw [freshenRuleFormula_sumSuccRule_prem, applySubstFormula_sumLit0, h0', h1]
            have hsub := autoSearch_stuck_var_succ m₁ m₂ fuel nr (nm + ruleVarSpan sumSuccRule)
              (Γ.map (applySubstFormula σ)) (applySubst σ (.var (.inr (nm + 2))))
              (noLitCtx_map_applySubst σ hΓ)
            rw [← hprem] at hsub
            have hps : sumSuccRule.premises = [sumLit0 (.var 0) (.var 1) (.var 2)] := rfl
            rw [hps]
            simp only [List.map_cons, List.map_nil, searchGoalList_cons]
            rw [hsub]
      have hthms :
          tryNamedTheorems (autoSearch peanoTheoryEnv (some peanoNatSig) fuel) (fuel + 16) nr nm Γ
            (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u)
            [sumZeroRhsThm, sumSuccRhsThm] = none := by
        simp only [tryNamedTheorems_cons, tryNamedTheorems_nil, peelTheorem_sumZeroRhs,
          peelTheorem_sumSuccRhs, hzt]
        cases hu : unifyLit (fuel + 16)
            (sumLit0 (.var (.inr nm)) (succT (.var (.inr (nm + 1)))) (succT (.var (.inr (nm + 2)))))
            (sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) u) with
        | none => rfl
        | some σ =>
            have ⟨h0, h1, _⟩ := unifyLit_sumLit0_eq hu
            rw [applySubst_succT, applySubst_var_inl] at h0
            rw [applySubst_succT, applySubst_succT, applySubst_var_inl] at h1
            have h1' := peanoNatSig.succTerm_injective h1
            have hprem :
                applySubstFormula σ
                  (sumLit0 (.var (.inr nm)) (.var (.inr (nm + 1))) (.var (.inr (nm + 2)))) =
                sumLit0 (succT (.var (.inl m₁))) (.var (.inl m₂))
                  (applySubst σ (.var (.inr (nm + 2)))) := by
              rw [applySubstFormula_sumLit0, h0, h1']
            have hsub := autoSearch_stuck_succ_var m₁ m₂ fuel nr (nm + 3)
              (Γ.map (applySubstFormula σ)) (applySubst σ (.var (.inr (nm + 2))))
              (noLitCtx_map_applySubst σ hΓ)
            rw [← hprem] at hsub
            simp only [List.map_cons, List.map_nil, searchGoalList_cons]
            rw [hsub]
      dsimp only [sumLit0, sumLit] at hrules hthms ⊢
      rw [autoSearch_succ_lit, peanoTheoryEnv_rules, peanoTheoryEnv_theorems, henv, hrules, hthms]

/-- **Unconditional Stuck-Search Theorem on `S(m₁), S(m₂)`** (Section 2.4 & Section 3,
`main.tex:428–453, 510`): for **every** fuel bound `fuel : ℕ` and arbitrary non-literal
context `Γ`, the five-case automatic proof search strategy fails (`= none`) on
`∃ n₃, Sum(S(m₁), S(m₂), n₃) ∧ Sum(S(m₂), S(m₁), n₃)`. -/
theorem sumTotalComm_autoSearch_stuck_on_succ_succ (m₁ m₂ fuel nr nm : ℕ)
    (Γ : List (MFormula peanoSumLang))
    (hnoLit : ∀ γ ∈ Γ, ∀ l (R : peanoSumLang.Relations l) ts, γ ≠ .lit R ts) :
    autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ
      (liftRigidFormula (sumSuccSuccGoal m₁ m₂)) = none := by
  match fuel with
  | 0 => rfl
  | 1 => rfl
  | fuel' + 2 =>
      simp only [sumSuccSuccGoal, liftRigidFormula_ex, liftRigidFormula_and,
        autoSearch_succ_ex, FOFormula.openBound_and, autoSearch_succ_and]
      have hleft :
          FOFormula.lit peanoSumRelSym
              (fun i => FOFormula.openBoundTerm (Term.var (Sum.inr nm))
                (FOFormula.substFreeTerm
                  (fun r : ℕ => (Term.var (.inl r) : peanoSumLang.Term (ℕ ⊕ ℕ)))
                  (![succT (.var (.inl m₁)), succT (.var (.inl m₂)), .var (.inr 0)] i))) =
            sumLit0 (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) (.var (.inr nm)) := by
        simp only [sumLit0, sumLit]
        congr 1; funext i; fin_cases i
        · simp [succT, peanoNatSig.relabel_succTerm, substFreeTerm_succT, openBoundTerm_succT]
        · simp [succT, peanoNatSig.relabel_succTerm, substFreeTerm_succT, openBoundTerm_succT]
        · rfl
      rw [show sumLit (succT (.var (.inl m₁))) (succT (.var (.inl m₂))) (.var (.inr 0)) =
        .lit peanoSumRelSym ![succT (.var (.inl m₁)), succT (.var (.inl m₂)), .var (.inr 0)] from
          rfl]
      simp only [liftRigidFormula_lit, FOFormula.openBound_lit]
      rw [hleft, autoSearch_stuck_succ_succ_lit m₁ m₂ fuel' nr (nm + 1) Γ (.var (.inr nm)) hnoLit]

/-- `proveAuto` fails for **every** fuel bound `fuel : ℕ` on the `S(m₁), S(m₂)` stuck prompt
with `[ind-hyp2, ind-hyp1]` in scope (`main.tex:447–452`). -/
theorem sumTotalComm_proveAuto_stuck_on_succ_succ (m₁ m₂ fuel : ℕ) :
    proveAuto peanoTheoryEnv (some peanoNatSig) fuel
      [indHyp2Formula m₁ m₂, indHyp1Formula m₁] (sumSuccSuccGoal m₁ m₂) = false := by
  refine proveAuto_eq_false_of_autoSearch_none _ _ _ _ _ ?_
  have hnoLit : NoLitCtx
      [liftRigidFormula (indHyp2Formula m₁ m₂), liftRigidFormula (indHyp1Formula m₁)] := by
    intro γ hγ l R ts heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl <;>
      simp [indHyp2Formula, indHyp1Formula] at heq
  exact sumTotalComm_autoSearch_stuck_on_succ_succ m₁ m₂ fuel _ 0 _ hnoLit

private theorem openBound_indStep1Body (m₁ m₂ : ℕ) :
    (FOFormula.ex (.and
      (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
      (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1))))).openBound
        (peanoNatSig.succTerm (.var m₂)) = sumSuccSuccGoal m₁ m₂ := by
  simp only [sumSuccSuccGoal, sumLit, FOFormula.openBound_ex, FOFormula.openBound_and,
    FOFormula.openBound_lit]
  congr 1; congr 1
  · congr 1; funext i; fin_cases i
    · simp [succT, openBoundTerm_succT]
    · simp [succT, peanoNatSig.relabel_succTerm]
    · rfl
  · congr 1; funext i; fin_cases i
    · simp [succT, peanoNatSig.relabel_succTerm]
    · simp [succT, openBoundTerm_succT]
    · rfl

private theorem openBound_sumTotalCommBody (m₁ : ℕ) :
    ((FOFormula.all (.ex (.and
      (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
      (sumLit (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2))))) :
        FOFormula peanoSumLang Empty 1).openClosed : FOFormula peanoSumLang ℕ 1).openBound
        (peanoNatSig.succTerm (.var m₁)) = indStep1Goal m₁ := by
  simp only [indStep1Goal, sumLit, FOFormula.openClosed_all, FOFormula.openClosed_ex,
    FOFormula.openClosed_and, FOFormula.openClosed_lit, FOFormula.openBound_all,
    FOFormula.openBound_ex, FOFormula.openBound_and, FOFormula.openBound_lit]
  congr 1; congr 1; congr 1
  · congr 1; funext i; fin_cases i
    · simp [succT, peanoNatSig.relabel_succTerm]
    · rfl
    · rfl
  · congr 1; funext i; fin_cases i
    · rfl
    · simp [succT, peanoNatSig.relabel_succTerm]
    · rfl

/-- `autoSearch` fails for every `fuel` on `indStep1Goal m₁` under any non-literal context. -/
private theorem autoSearch_indStep1_fails (m₁ : ℕ) :
    ∀ (fuel nr nm : ℕ) (Γ : List (MFormula peanoSumLang)),
      NoLitCtx Γ →
      autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ
        (liftRigidFormula (indStep1Goal m₁)) = none
  | 0, _, _, _, _ => rfl
  | fuel + 1, nr, nm, Γ, hΓ => by
      have hgoal : liftRigidFormula (indStep1Goal m₁) =
          .all (liftRigidFormula (.ex (.and
            (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
            (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1)))))) := rfl
      rw [hgoal, autoSearch_succ_all_some]
      cases h0 : autoSearch peanoTheoryEnv (some peanoNatSig) fuel nr nm Γ _ with
      | none => rfl
      | some res₀ =>
          rcases res₀ with ⟨σ₀, nm₀⟩
          dsimp only
          rw [applySubstFormula_liftRigidFormula]
          have hstep :
              (liftRigidFormula (.ex (.and
                (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
                (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1)))))).openBound
                (peanoNatSig.succTerm (.var (.inl nr))) =
              liftRigidFormula (sumSuccSuccGoal m₁ nr) := by
            rw [← openBound_indStep1Body m₁ nr]
            change ((FOFormula.ex _).substFree _).openBound _ =
              ((FOFormula.ex _).openBound _).substFree _
            rw [FOFormula.substFree_openBound, peanoNatSig.subst_succTerm]
            rfl
          rw [hstep]
          have hnoLit : NoLitCtx
              ((liftRigidFormula (.ex (.and
                (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
                (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1)))))).openBound
                  (.var (.inl nr)) :: Γ.map (applySubstFormula σ₀)) := by
            intro γ hγ l R ts heq
            rcases List.mem_cons.mp hγ with rfl | hmem
            · simp at heq
            · exact noLitCtx_map_applySubst σ₀ hΓ γ hmem l R ts heq
          rw [sumTotalComm_autoSearch_stuck_on_succ_succ m₁ nr fuel (nr + 1) nm₀ _ hnoLit]

/-- `proveAuto` fails for **every** fuel bound `fuel : ℕ` on the outer inductive step
`∀ n₂, ∃ n₃, Sum(S(m₁), n₂, n₃) ∧ Sum(n₂, S(m₁), n₃)` under `[ind-hyp1]`. -/
theorem sumTotalComm_proveAuto_indStep1_fails (m₁ fuel : ℕ) :
    proveAuto peanoTheoryEnv (some peanoNatSig) fuel
      [indHyp1Formula m₁] (indStep1Goal m₁) = false := by
  refine proveAuto_eq_false_of_autoSearch_none _ _ _ _ _ ?_
  have hnoLit : NoLitCtx [liftRigidFormula (indHyp1Formula m₁)] := by
    intro γ hγ l R ts heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    subst hγ
    simp [indHyp1Formula] at heq
  exact autoSearch_indStep1_fails m₁ fuel _ 0 _ hnoLit

/-- **Unconditional Top-Level Automatic Search Failure** (`main.tex:510`): the prototype's
simple five-case search strategy `proveAuto` cannot prove `sum-total-comm` on its own for
**any** fuel bound `fuel : ℕ`, necessitating mixed-initiative user intervention. -/
theorem sumTotalComm_proveAuto_top_fails (fuel : ℕ) :
    proveAuto peanoTheoryEnv (some peanoNatSig) fuel [] sumTotalCommFormula = false := by
  refine proveAuto_eq_false_of_autoSearch_none _ _ _ _ _ ?_
  simp only [List.map_nil]
  cases fuel with
  | zero => rfl
  | succ fuel' =>
      let body : FOFormula peanoSumLang ℕ 1 :=
        ((FOFormula.all (.ex (.and
          (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
          (sumLit (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2))))) :
            FOFormula peanoSumLang Empty 1).openClosed)
      have htop : liftRigidFormula sumTotalCommFormula = .all (liftRigidFormula body) := rfl
      rw [htop, autoSearch_succ_all_some]
      cases h0 : autoSearch peanoTheoryEnv (some peanoNatSig) fuel' _ 0 [] _ with
      | none => rfl
      | some res₀ =>
          rcases res₀ with ⟨σ₀, nm₀⟩
          dsimp only
          rw [applySubstFormula_liftRigidFormula]
          let nr₀ := max (nextRigidOfCtx ([] : List (FOFormula peanoSumLang ℕ 0)))
            (nextRigidOfFormula sumTotalCommFormula) + 1
          have hstep :
              (liftRigidFormula body).openBound (peanoNatSig.succTerm (.var (.inl nr₀))) =
                liftRigidFormula (indStep1Goal nr₀) := by
            rw [← openBound_sumTotalCommBody nr₀]
            change (body.substFree _).openBound _ = (body.openBound _).substFree _
            rw [FOFormula.substFree_openBound, peanoNatSig.subst_succTerm]
            rfl
          have hnoLit : NoLitCtx
              [(liftRigidFormula body).openBound (.var (.inl nr₀))] := by
            intro γ hγ l R ts heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
            subst hγ
            simp [body] at heq
          simp only [List.map_nil]
          dsimp only [nr₀] at hstep hnoLit
          rw [hstep, autoSearch_indStep1_fails _ fuel' _ nm₀ _ hnoLit]

/-! ### Section 2.4: Mixed-Initiative Execution and Verified Completion (`main.tex:412–485`) -/

/-- Partial proof constructed automatically by `mixedInitiativeSearch` on `sum-total-comm`
(`main.tex:423–453`). -/
@[expose] def sumTotalCommPartial : PartialProof peanoSumLang :=
  mixedInitiativeSearch peanoTheoryEnv (some peanoNatSig) 6 3 1 [] sumTotalCommFormula

/-- The exact stuck prompt emitted in Section 2.4 (`main.tex:435–453`), with `ind-hyp1`
(`m₁ := 0`) and `ind-hyp2` (`m₂ := 1`) in scope and goal
`∃ n₃, Sum(S(m₁), S(m₂), n₃) ∧ Sum(S(m₂), S(m₁), n₃)`. -/
@[expose] def sumTotalCommExpectedPrompt : StuckPrompt peanoSumLang where
  ctx := [("ind-hyp2", indHyp2Formula 0 1), ("ind-hyp1", indHyp1Formula 0)]
  goal := sumSuccSuccGoal 0 1

/-- User-supplied Fitch proof fragment (steps **3–13**, `main.tex:463–474`) referencing
`ind-hyp1` with fresh existential witness `N₃ := 2`. -/
@[expose] def sumTotalCommUserReply : FitchBlock peanoSumLang :=
  sumSuccSuccSteps 0 1 2 "ind-hyp1"

/-- Automatic proof search closes the `n₁ := Zero` base case of `sum-total-comm`
(`main.tex:373, 428`). -/
theorem sumTotalComm_baseZero_auto :
    proveAuto peanoTheoryEnv (some peanoNatSig) 6 [] sumZeroCaseGoal = true := by
  decide +kernel

/-- Automatic proof search closes the `n₁ := S(m₁), n₂ := Zero` subcase of `sum-total-comm`
(`main.tex:384, 428`). -/
theorem sumTotalComm_succZero_auto :
    proveAuto peanoTheoryEnv (some peanoNatSig) 6
      [indHyp1Formula 0] (sumSuccZeroGoal 0) = true := by
  decide +kernel

private theorem openBound_sumTotalComm_zero :
    ((FOFormula.all (.ex (.and
      (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
      (sumLit (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2))))) :
        FOFormula peanoSumLang Empty 1).openClosed : FOFormula peanoSumLang ℕ 1).openBound
        peanoNatSig.zeroTerm = sumZeroCaseGoal := by
  simp only [sumZeroCaseGoal, sumLit, FOFormula.openClosed_all, FOFormula.openClosed_ex,
    FOFormula.openClosed_and, FOFormula.openClosed_lit, FOFormula.openBound_all,
    FOFormula.openBound_ex, FOFormula.openBound_and, FOFormula.openBound_lit]
  congr 1; congr 1; congr 1
  · congr 1; funext i; fin_cases i
    · simp [zeroT, peanoNatSig.relabel_zeroTerm]
    · rfl
    · rfl
  · congr 1; funext i; fin_cases i
    · rfl
    · simp [zeroT, peanoNatSig.relabel_zeroTerm]
    · rfl

private theorem openBound_sumTotalComm_var (m₁ : ℕ) :
    ((FOFormula.all (.ex (.and
      (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
      (sumLit (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2))))) :
        FOFormula peanoSumLang Empty 1).openClosed : FOFormula peanoSumLang ℕ 1).openBound
        (.var m₁) = indHyp1Formula m₁ := by
  simp only [indHyp1Formula, sumLit, FOFormula.openClosed_all, FOFormula.openClosed_ex,
    FOFormula.openClosed_and, FOFormula.openClosed_lit, FOFormula.openBound_all,
    FOFormula.openBound_ex, FOFormula.openBound_and, FOFormula.openBound_lit]
  congr 1; congr 1; congr 1
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

private theorem openBound_indStep1_zero (m₁ : ℕ) :
    (FOFormula.ex (.and
      (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
      (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1))))).openBound
        peanoNatSig.zeroTerm = sumSuccZeroGoal m₁ := by
  simp only [sumSuccZeroGoal, sumLit, FOFormula.openBound_ex, FOFormula.openBound_and,
    FOFormula.openBound_lit]
  congr 1; congr 1
  · congr 1; funext i; fin_cases i
    · simp [succT, openBoundTerm_succT]
    · simp [zeroT, peanoNatSig.relabel_zeroTerm]
    · rfl
  · congr 1; funext i; fin_cases i
    · simp [zeroT, peanoNatSig.relabel_zeroTerm]
    · simp [succT, openBoundTerm_succT]
    · rfl

private theorem openBound_indStep1_var (m₁ m₂ : ℕ) :
    (FOFormula.ex (.and
      (sumLit (succT (.var (.inl m₁))) (.var (.inr 0)) (.var (.inr 1)))
      (sumLit (.var (.inr 0)) (succT (.var (.inl m₁))) (.var (.inr 1))))).openBound
        (.var m₂) = indHyp2Formula m₁ m₂ := by
  simp only [indHyp2Formula, sumLit, FOFormula.openBound_ex, FOFormula.openBound_and,
    FOFormula.openBound_lit]
  congr 1; congr 1
  · congr 1; funext i; fin_cases i
    · simp [succT, openBoundTerm_succT]
    · rfl
    · rfl
  · congr 1; funext i; fin_cases i
    · rfl
    · simp [succT, openBoundTerm_succT]
    · rfl

/-- **Exact Mixed-Initiative Prompt Trace** (`Section 2.4`, `main.tex:435–453`):
`mixedInitiativeSearch` automatically solves both `Zero` branches and halts with the
singleton prompt list `[sumTotalCommExpectedPrompt]`. -/
theorem sumTotalComm_mixedInitiative_prompts :
    collectHoles (some peanoNatSig) [] sumTotalCommPartial = [sumTotalCommExpectedPrompt] := by
  let topBody : FOFormula peanoSumLang ℕ 1 :=
    ((FOFormula.all (.ex (.and
      (sumLit (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)))
      (sumLit (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2))))) :
        FOFormula peanoSumLang Empty 1).openClosed)
  have htop_eq : sumTotalCommFormula = .all topBody := rfl
  have hfresh0 :
      max (nextRigidOfCtx ([] : List (FOFormula peanoSumLang ℕ 0)))
        (nextRigidOfFormula (.all topBody)) = 0 := by decide +kernel
  have hfresh1 :
      max (nextRigidOfCtx [indHyp1Formula 0]) (nextRigidOfFormula (indStep1Goal 0)) = 1 := by
    decide +kernel
  have htop_f : proveAuto peanoTheoryEnv (some peanoNatSig) 6 [] (.all topBody) = false :=
    sumTotalComm_proveAuto_top_fails 6
  have hstep1_f :
      proveAuto peanoTheoryEnv (some peanoNatSig) 6 [indHyp1Formula 0] (indStep1Goal 0) = false :=
    sumTotalComm_proveAuto_indStep1_fails 0 6
  have hss_f :
      proveAuto peanoTheoryEnv (some peanoNatSig) 6
        [indHyp2Formula 0 1, indHyp1Formula 0] (sumSuccSuccGoal 0 1) = false :=
    sumTotalComm_proveAuto_stuck_on_succ_succ 0 1 6
  have hlbl1 : "ind-hyp" ++ natToString 1 = "ind-hyp1" := by decide +kernel
  have hlbl2 : "ind-hyp" ++ natToString 2 = "ind-hyp2" := by decide +kernel
  unfold sumTotalCommPartial
  rw [htop_eq, mixedInitiativeSearch_succ_all_some peanoTheoryEnv peanoNatSig 6 2 1 [] topBody
    htop_f]
  dsimp only
  rw [List.map_nil, hfresh0, hlbl1, collectHoles_indSplit_some]
  have hz0_eq : topBody.openBound peanoNatSig.zeroTerm = sumZeroCaseGoal :=
    openBound_sumTotalComm_zero
  have hv0_eq : topBody.openBound (.var 0) = indHyp1Formula 0 :=
    openBound_sumTotalComm_var 0
  have hs0_eq : topBody.openBound (peanoNatSig.succTerm (.var 0)) = indStep1Goal 0 :=
    openBound_sumTotalCommBody 0
  rw [hz0_eq, hv0_eq, hs0_eq]
  rw [mixedInitiativeSearch_eq_autoClosed _ _ _ _ _ _ _ sumTotalComm_baseZero_auto,
    collectHoles_autoClosed, List.nil_append]
  let stepBody : FOFormula peanoSumLang ℕ 1 :=
    .ex (.and
      (sumLit (succT (.var (.inl 0))) (.var (.inr 0)) (.var (.inr 1)))
      (sumLit (.var (.inr 0)) (succT (.var (.inl 0))) (.var (.inr 1))))
  have hstep_eq : indStep1Goal 0 = .all stepBody := rfl
  rw [hstep_eq, mixedInitiativeSearch_succ_all_some peanoTheoryEnv peanoNatSig 6 1 2
    [("ind-hyp1", indHyp1Formula 0)] stepBody (by simpa [hstep_eq] using hstep1_f)]
  dsimp only
  simp only [List.map_cons, List.map_nil, ← hstep_eq, hfresh1, hlbl2]
  rw [hstep_eq, collectHoles_indSplit_some]
  have hz1_eq : stepBody.openBound peanoNatSig.zeroTerm = sumSuccZeroGoal 0 :=
    openBound_indStep1_zero 0
  have hv1_eq : stepBody.openBound (.var 1) = indHyp2Formula 0 1 :=
    openBound_indStep1_var 0 1
  have hs1_eq : stepBody.openBound (peanoNatSig.succTerm (.var 1)) = sumSuccSuccGoal 0 1 :=
    openBound_indStep1Body 0 1
  rw [hz1_eq, hv1_eq, hs1_eq]
  rw [mixedInitiativeSearch_eq_autoClosed _ _ _ _ _ _ _ (by simpa using sumTotalComm_succZero_auto),
    collectHoles_autoClosed, List.nil_append]
  let ssBody : FOFormula peanoSumLang ℕ 1 :=
    .and (sumLit (succT (.var (.inl 0))) (succT (.var (.inl 1))) (.var (.inr 0)))
      (sumLit (succT (.var (.inl 1))) (succT (.var (.inl 0))) (.var (.inr 0)))
  have hss_eq : sumSuccSuccGoal 0 1 = .ex ssBody := rfl
  rw [hss_eq, mixedInitiativeSearch_succ_ex_hole peanoTheoryEnv (some peanoNatSig) 6 0 3
    [("ind-hyp2", indHyp2Formula 0 1), ("ind-hyp1", indHyp1Formula 0)] ssBody
    (by simpa [hss_eq] using hss_f), collectHoles_hole]
  rfl

/-- The user-supplied steps 3–13 (`main.tex:463–474`) satisfy `checkFitchBlock` for the emitted
stuck prompt. -/
theorem sumTotalComm_userReply_valid :
    checkFitchBlock peanoTheoryEnv (some peanoNatSig)
      sumTotalCommExpectedPrompt.ctx sumTotalCommUserReply
      sumTotalCommExpectedPrompt.goal = true := by
  decide +kernel

/-- **End-to-End Mixed-Initiative Completion** (`Section 2.4`, `main.tex:480–485`):
plugging `sumTotalCommUserReply` into `sumTotalCommPartial` yields a complete checking-mode
proof artifact accepted by `checkFitchBlock`, certifying `FOND` derivability of
`sum-total-comm`. -/
theorem sumTotalComm_mixedInitiative_completed :
    ∃ blk : FitchBlock peanoSumLang,
      plugUserProofs sumTotalCommPartial [sumTotalCommUserReply] = some blk ∧
      checkFitchBlock peanoTheoryEnv (some peanoNatSig) [] blk sumTotalCommFormula = true ∧
      InferenceSystem.DerivableIn (FOND peanoTheoryEnv (some peanoNatSig))
        (([] : List (FOFormula peanoSumLang ℕ 0)), sumTotalCommFormula) := by
  refine mixedInitiative_plug_sound peanoTheoryEnv (some peanoNatSig) 6 3 1 []
    sumTotalCommFormula [sumTotalCommUserReply] ?_
  change List.Forall₂
    (fun prompt ans =>
      checkFitchBlock peanoTheoryEnv (some peanoNatSig) prompt.ctx ans prompt.goal = true)
    (collectHoles (some peanoNatSig) [] sumTotalCommPartial) [sumTotalCommUserReply]
  rw [sumTotalComm_mixedInitiative_prompts]
  exact List.Forall₂.cons sumTotalComm_userReply_valid List.Forall₂.nil

/-! ### Non-Vacuity and Negative Sharpness Witnesses -/

/-- Positive and negative Robinson unification witnesses over `peanoSumLang`:
unifying `S(?0)` with `S(Zero)` succeeds, while the occurs check (`?0` vs `S(?0)`) and
rigid-vs-constructor mismatch (`m₀` vs `Zero`) both fail. -/
theorem unification_positive_and_negative_witness :
    (unifyTerm 8 (succT (.var (.inr (0 : ℕ)))) (succT (zeroT : peanoSumLang.Term (ℕ ⊕ ℕ))) =
      some [(0, zeroT)]) ∧
    (unifyTerm 8 (.var (.inr (0 : ℕ)))
      (succT (.var (.inr (0 : ℕ)) : peanoSumLang.Term (ℕ ⊕ ℕ))) = none) ∧
    (unifyTerm 8 (.var (.inl (0 : ℕ))) (zeroT : peanoSumLang.Term (ℕ ⊕ ℕ)) = none) := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · exact unifyTerm_occurs_none (L := peanoSumLang) (α := ℕ)
      (x := 0) (s := succT (.var (.inr 0)))
      (fun h => peanoNatSig.succTerm_ne_var _ _ h.symm) (by decide +kernel) 8
  · exact unifyFuel_rigid_func_none (L := peanoSumLang) (α := ℕ)
      (0 : ℕ) peanoZeroSym Fin.elim0 [] 8

/-- Negative soundness witness: **no** Fitch proof block can convince `checkFitchBlock` to
accept the false statement `Sum(Zero, Zero, S(Zero))` under `peanoTheoryEnv`. -/
theorem fitchChecker_rejects_false_sum (blk : FitchBlock peanoSumLang) :
    checkFitchBlock peanoTheoryEnv (some peanoNatSig) [] blk
      (sumLit0 zeroT zeroT (succT zeroT)) = false := by
  cases h : checkFitchBlock peanoTheoryEnv (some peanoNatSig) [] blk
      (sumLit0 zeroT zeroT (succT zeroT)) with
  | false => rfl
  | true =>
      have hreal := checkFitchBlock_semantically_sound (M := ℕ) peanoTheoryEnv (some peanoNatSig)
        peanoTheoryEnv_sound (fun _ hsig => by cases hsig; exact peanoNatSig_model) [] blk
        (sumLit0 zeroT zeroT (succT zeroT)) h (fun _ => 0) (by simp)
      rw [realize_sumLit0, realize_zeroT, realize_succT, realize_zeroT] at hreal
      have hadd := hreal.add_eq
      omega

end Papers.arxiv_2409_13872
