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
public import Papers.arxiv_2409_13872.FitchLogic
public import Papers.arxiv_2409_13872.MetaFormula
public import Papers.arxiv_2409_13872.SearchStrategy

/-!
# Fitch-Style Proof Checker and Mixed-Initiative Proof Engine (Sections 2.3 and 2.4)

Formalizes the two interaction modes of the proof assistant presented in Verter and Petricek
(`arXiv:2409.13872`):

1. **Checking Mode** (Section 2.3, `main.tex:356–410`, Figure 1): explicit Fitch-style proof
   blocks (`FitchBlock`, `FitchJust`) supporting named assertions, natural-deduction rules,
   structural induction, case analysis, theorem/rule citations, and automatic `prove` holes,
   checked by a computable verifier `checkFitchBlock`.
2. **Mixed-Initiative Mode** (Section 2.4, `main.tex:412–485`): runs automatic proof search
   first, constructs proof structure automatically (`PartialProof`), pauses and emits stuck
   subgoal prompts (`StuckPrompt`) whenever automatic search fails, and plugs user-supplied
   Fitch proof fragments (`plugUserProofs`) back into a complete checking-mode proof artifact.

## Main definitions

- `Papers.arxiv_2409_13872.FitchJust` and `Papers.arxiv_2409_13872.FitchBlock`: Fitch
  proof syntax including `prove` holes (`byProve`).
- `Papers.arxiv_2409_13872.checkFitchBlock`: computable checking-mode verifier.
- `Papers.arxiv_2409_13872.PartialProof`, `mixedInitiativeSearch`, `collectHoles`, and
  `plugUserProofs`: mixed-initiative search, stuck-prompt extraction, and completion.

## Main results

- `Papers.arxiv_2409_13872.checkFitchBlock_sound`: checking-mode soundness (accepted Fitch
  proofs yield derivations in `FOND env ind`).
- `Papers.arxiv_2409_13872.checkFitchBlock_semantically_sound`: semantic soundness in every
  sound `FirstOrder.Language` structure.
- `Papers.arxiv_2409_13872.mixedInitiative_plug_sound`: mixed-initiative completion produces
  a verified checking-mode proof artifact (`main.tex:480–485`) and a `FOND` derivation.
-/

public section

namespace Papers.arxiv_2409_13872

open FirstOrder FirstOrder.Language Cslib.Logic
open scoped Cslib.Logic.InferenceSystem

universe u v

/-! ### Checking-Mode Fitch Proof Syntax -/

/-- Named statement context used in Fitch-style proofs (most recently added line first). -/
abbrev FitchCtx (L : Language.{u, v}) := List (String × FOFormula L ℕ 0)

mutual
  /-- Justifications for a single Fitch assertion line (`main.tex:313–401`). -/
  inductive FitchJust (L : Language.{u, v}) : Type max u v where
    /-- Direct reference to an in-scope named statement. -/
    | byAss (label : String)
    /-- Citation of a named closed theorem (`by theorem ...`, `main.tex:395`). -/
    | byTheorem (thmName : String)
    /-- Application of a rule schema (`by rule sum-s on 5`, `main.tex:394`). -/
    | byRule (ruleName : String) (inst : ℕ → L.Term ℕ) (premLabels : List String)
    /-- Conjunction introduction (`by rule ∧-intro on 7, 10`, `main.tex:398`). -/
    | byAndIntro (l₁ l₂ : String)
    /-- Conjunction introduction from two sub-proof blocks (used by mixed-initiative split). -/
    | byAndSplit (b₁ b₂ : FitchBlock L)
    /-- Left conjunction elimination (`by rule ∧-elim on p`, `main.tex:392`). -/
    | byAndElimL (l : String)
    /-- Right conjunction elimination (`by rule ∧-elim on p`, `main.tex:393`). -/
    | byAndElimR (l : String)
    /-- Left disjunction introduction (`∨-intro`). -/
    | byOrIntroL (l : String)
    /-- Right disjunction introduction (`∨-intro`). -/
    | byOrIntroR (l : String)
    /-- Disjunction elimination (`∨-elim`) with two sub-proof boxes. -/
    | byOrElim (lOr l₁ : String) (b₁ : FitchBlock L) (l₂ : String) (b₂ : FitchBlock L)
    /-- Implication introduction (`⇒-intro`) via an assumption sub-proof box. -/
    | byImpIntro (hypLabel : String) (body : FitchBlock L)
    /-- Implication elimination (`by rule ⇒-elim on 9, 6`, `main.tex:317, 397`). -/
    | byImpElim (lImp lArg : String)
    /-- Universal introduction (`for any c | ... | by rule ∀-intro`, `main.tex:378, 401`). -/
    | byAllIntro (eigenVar : ℕ) (body : FitchBlock L)
    /-- Universal elimination (`by rule ∀-elim on ind-hyp`, `main.tex:389, 396`). -/
    | byAllElim (l : String) (t : L.Term ℕ)
    /-- Existential introduction (`by rule ∃-intro on 11`, `main.tex:399`). -/
    | byExIntro (l : String) (t : L.Term ℕ)
    /-- Existential elimination (`p : ... for some c | ... | by rule ∃-elim`,
    `main.tex:390–400`). -/
    | byExElim (lEx : String) (witnessVar : ℕ) (hypLabel : String) (body : FitchBlock L)
    /-- Peano structural induction (`by induction`, `main.tex:369–376`). -/
    | byInduction (m : ℕ) (ihLabel : String) (zeroBody succBody : FitchBlock L)
    /-- Case analysis on a free variable (`by case analysis on N₂`, `main.tex:380–400`). -/
    | byCaseAnalysis (x m : ℕ) (zeroBody succBody : FitchBlock L)
    /-- Automatic search hole (`prove ...`, `main.tex:373, 384`). -/
    | byProve (fuel : ℕ)

  /-- Non-empty Fitch proof block: either a single concluding justified assertion, or a
  named intermediate assertion followed by the remainder of the block. -/
  inductive FitchBlock (L : Language.{u, v}) : Type max u v where
    /-- Final concluding assertion of a Fitch block. -/
    | single (label : String) (formula : FOFormula L ℕ 0) (just : FitchJust L)
    /-- Intermediate justified assertion extending the local Fitch scope. -/
    | step (label : String) (formula : FOFormula L ℕ 0) (just : FitchJust L)
        (rest : FitchBlock L)
end

/-! ### Computable Fitch Proof Checker -/

section LookupHelpers

variable {L : Language.{u, v}}

/-- Look up a named formula in a Fitch context. -/
@[expose] def lookupFitch (lbl : String) : FitchCtx L → Option (FOFormula L ℕ 0)
  | [] => none
  | (k, φ) :: rest => if k == lbl then some φ else lookupFitch lbl rest

/-- Look up a named rule schema in `env.rules`. -/
@[expose] def lookupRule (name : String) : List (RuleSchema L) → Option (RuleSchema L)
  | [] => none
  | r :: rs => if r.name == name then some r else lookupRule name rs

/-- Look up a named theorem in `env.theorems`. -/
@[expose] def lookupTheorem (name : String) : List (NamedTheorem L) → Option (NamedTheorem L)
  | [] => none
  | t :: ts => if t.name == name then some t else lookupTheorem name ts

/-- Check that variable `c` does not occur free in any formula of `ctx`. -/
@[expose] def ctxFreshFor (c : ℕ) (ctx : FitchCtx L) : Bool :=
  ctx.all fun p => !p.2.freeOccurs c

private theorem mem_snd_of_lookupFitch {lbl : String} {ctx : FitchCtx L} {φ : FOFormula L ℕ 0}
    (h : lookupFitch lbl ctx = some φ) : φ ∈ ctx.map Prod.snd := by
  induction ctx with
  | nil => simp [lookupFitch] at h
  | cons p rest ih =>
      simp only [lookupFitch] at h
      split_ifs at h with hk
      · simp only [Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem mem_of_lookupRule {name : String} {rs : List (RuleSchema L)} {r : RuleSchema L}
    (h : lookupRule name rs = some r) : r ∈ rs := by
  induction rs with
  | nil => simp [lookupRule] at h
  | cons r₀ rest ih =>
      simp only [lookupRule] at h
      split_ifs at h with hn
      · simp only [Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem mem_of_lookupTheorem {name : String} {ts : List (NamedTheorem L)}
    {t : NamedTheorem L} (h : lookupTheorem name ts = some t) : t ∈ ts := by
  induction ts with
  | nil => simp [lookupTheorem] at h
  | cons t₀ rest ih =>
      simp only [lookupTheorem] at h
      split_ifs at h with hn
      · simp only [Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem freeOccurs_false_of_ctxFreshFor {c : ℕ} {ctx : FitchCtx L}
    (h : ctxFreshFor c ctx = true) : ∀ γ ∈ ctx.map Prod.snd, γ.freeOccurs c = false := by
  simp only [ctxFreshFor, List.all_eq_true, Bool.not_eq_true'] at h
  intro γ hγ
  rcases List.mem_map.mp hγ with ⟨p, hp, rfl⟩
  exact h p hp

private theorem ctxFreshFor_of_nextRigidOfCtx_le {ctx : FitchCtx L} {fresh : ℕ}
    (h : nextRigidOfCtx (ctx.map Prod.snd) ≤ fresh) : ctxFreshFor fresh ctx = true := by
  simp only [ctxFreshFor, List.all_eq_true, Bool.not_eq_true']
  intro p hp
  refine freeOccurs_false_of_nextRigidOfFormula_le p.2 ?_
  exact le_trans (le_foldl_max_of_mem nextRigidOfFormula (List.mem_map.mpr ⟨p, hp, rfl⟩) 0) h

end LookupHelpers

section Checker

variable {L : Language.{u, v}}
  [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)]

/-- Check that every premise label in `lbls` matches the corresponding instantiated premise
formula in `prems`. -/
@[expose] def checkPremLabels (ctx : FitchCtx L) (inst : ℕ → L.Term ℕ) :
    List String → List (FOFormula L ℕ 0) → Bool
  | [], [] => true
  | lbl :: lbls, p :: ps =>
      (lookupFitch lbl ctx == some (p.substFree inst)) && checkPremLabels ctx inst lbls ps
  | _, _ => false

mutual
  /-- Computable checker for a single Fitch justification deriving `goal` in `ctx`. -/
  @[expose] def checkFitchJust (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
      (ctx : FitchCtx L) (goal : FOFormula L ℕ 0) : FitchJust L → Bool
    | .byAss lbl => lookupFitch lbl ctx == some goal
    | .byTheorem name =>
        match lookupTheorem name env.theorems with
        | none => false
        | some t => t.formula.openClosed == goal
    | .byRule name inst premLbls =>
        match lookupRule name env.rules with
        | none => false
        | some r =>
            (r.conclusion.substFree inst == goal) && checkPremLabels ctx inst premLbls r.premises
    | .byAndIntro l₁ l₂ =>
        match goal with
        | .and φ ψ => (lookupFitch l₁ ctx == some φ) && (lookupFitch l₂ ctx == some ψ)
        | _ => false
    | .byAndSplit b₁ b₂ =>
        match goal with
        | .and φ ψ =>
            checkFitchBlock env ind ctx b₁ φ && checkFitchBlock env ind ctx b₂ ψ
        | _ => false
    | .byAndElimL l =>
        match lookupFitch l ctx with
        | some (.and φ _) => φ == goal
        | _ => false
    | .byAndElimR l =>
        match lookupFitch l ctx with
        | some (.and _ ψ) => ψ == goal
        | _ => false
    | .byOrIntroL l =>
        match goal with
        | .or φ _ => lookupFitch l ctx == some φ
        | _ => false
    | .byOrIntroR l =>
        match goal with
        | .or _ ψ => lookupFitch l ctx == some ψ
        | _ => false
    | .byOrElim lOr l₁ b₁ l₂ b₂ =>
        match lookupFitch lOr ctx with
        | some (.or φ ψ) =>
            checkFitchBlock env ind ((l₁, φ) :: ctx) b₁ goal &&
              checkFitchBlock env ind ((l₂, ψ) :: ctx) b₂ goal
        | _ => false
    | .byImpIntro hypLbl body =>
        match goal with
        | .imp φ ψ => checkFitchBlock env ind ((hypLbl, φ) :: ctx) body ψ
        | _ => false
    | .byImpElim lImp lArg =>
        match lookupFitch lImp ctx with
        | some (.imp φ ψ) => (ψ == goal) && (lookupFitch lArg ctx == some φ)
        | _ => false
    | .byAllIntro c body =>
        match goal with
        | .all φ =>
            ctxFreshFor c ctx && !(FOFormula.all φ).freeOccurs c &&
              checkFitchBlock env ind ctx body (φ.openBound (.var c))
        | _ => false
    | .byAllElim l t =>
        match lookupFitch l ctx with
        | some (.all φ) => φ.openBound t == goal
        | _ => false
    | .byExIntro l t =>
        match goal with
        | .ex φ => lookupFitch l ctx == some (φ.openBound t)
        | _ => false
    | .byExElim lEx c hypLbl body =>
        match lookupFitch lEx ctx with
        | some (.ex φ) =>
            ctxFreshFor c ctx && !(FOFormula.ex φ).freeOccurs c && !goal.freeOccurs c &&
              checkFitchBlock env ind ((hypLbl, φ.openBound (.var c)) :: ctx) body goal
        | _ => false
    | .byInduction m ihLbl zeroBody succBody =>
        match ind, goal with
        | some sig, .all φ =>
            ctxFreshFor m ctx && !(FOFormula.all φ).freeOccurs m &&
              checkFitchBlock env ind ctx zeroBody (φ.openBound sig.zeroTerm) &&
              checkFitchBlock env ind ((ihLbl, φ.openBound (.var m)) :: ctx) succBody
                (φ.openBound (sig.succTerm (.var m)))
        | _, _ => false
    | .byCaseAnalysis x m zeroBody succBody =>
        match ind with
        | some sig =>
            decide (m ≠ x) && ctxFreshFor m ctx && !goal.freeOccurs m &&
              checkFitchBlock env ind
                (ctx.map fun p => (p.1, FOFormula.substSingleFree x sig.zeroTerm p.2))
                zeroBody (FOFormula.substSingleFree x sig.zeroTerm goal) &&
              checkFitchBlock env ind
                (ctx.map fun p => (p.1, FOFormula.substSingleFree x (sig.succTerm (.var m)) p.2))
                succBody (FOFormula.substSingleFree x (sig.succTerm (.var m)) goal)
        | none => false
    | .byProve fuel => proveAuto env ind fuel (ctx.map Prod.snd) goal

  /-- Computable checker for a Fitch proof block deriving `goal` under `ctx`. -/
  @[expose] def checkFitchBlock (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
      (ctx : FitchCtx L) : FitchBlock L → FOFormula L ℕ 0 → Bool
    | .single _ φ just, goal => (φ == goal) && checkFitchJust env ind ctx φ just
    | .step lbl φ just rest, goal =>
        checkFitchJust env ind ctx φ just && checkFitchBlock env ind ((lbl, φ) :: ctx) rest goal
end

/-! ### Soundness of the Fitch Proof Checker -/

private theorem checkPremLabels_mem {ctx : FitchCtx L} {inst : ℕ → L.Term ℕ} :
    ∀ {lbls : List String} {ps : List (FOFormula L ℕ 0)},
      checkPremLabels ctx inst lbls ps = true →
        ∀ p ∈ ps, p.substFree inst ∈ ctx.map Prod.snd
  | [], [], _, _, hp => False.elim (List.not_mem_nil hp)
  | lbl :: lbls, p :: ps, h, q, hq => by
      simp only [checkPremLabels, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact mem_snd_of_lookupFitch h.1
      · exact checkPremLabels_mem h.2 q hmem
  | [], _ :: _, h, _, _ => by simp [checkPremLabels] at h
  | _ :: _, [], h, _, _ => by simp [checkPremLabels] at h

mutual
  /-- Soundness of `checkFitchJust`. -/
  theorem checkFitchJust_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
      (ctx : FitchCtx L) (goal : FOFormula L ℕ 0) :
      ∀ (just : FitchJust L), checkFitchJust env ind ctx goal just = true →
        InferenceSystem.DerivableIn (FOND env ind) (ctx.map Prod.snd, goal)
    | .byAss lbl, h => by
        simp only [checkFitchJust, beq_iff_eq] at h
        exact ⟨FONatDed.ass (mem_snd_of_lookupFitch h)⟩
    | .byTheorem name, h => by
        simp only [checkFitchJust] at h
        cases ht : lookupTheorem name env.theorems with
        | none => simp [ht] at h
        | some t =>
            simp only [ht, beq_iff_eq] at h
            subst h
            exact ⟨FONatDed.thm (mem_of_lookupTheorem ht)⟩
    | .byRule name inst premLbls, h => by
        simp only [checkFitchJust] at h
        cases hr : lookupRule name env.rules with
        | none => simp [hr] at h
        | some r =>
            simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
            rw [← h.1]
            exact ⟨FONatDed.rule (mem_of_lookupRule hr) inst fun p hp =>
              FONatDed.ass (checkPremLabels_mem h.2 p hp)⟩
    | .byAndIntro l₁ l₂, h => by
        cases goal with
        | and φ ψ =>
            simp only [checkFitchJust, Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨FONatDed.andIntro (FONatDed.ass (mem_snd_of_lookupFitch h.1))
              (FONatDed.ass (mem_snd_of_lookupFitch h.2))⟩
        | _ => simp [checkFitchJust] at h
    | .byAndSplit b₁ b₂, h => by
        cases goal with
        | and φ ψ =>
            simp only [checkFitchJust, Bool.and_eq_true] at h
            have d₁ := Classical.choice (checkFitchBlock_sound env ind ctx b₁ φ h.1)
            have d₂ := Classical.choice (checkFitchBlock_sound env ind ctx b₂ ψ h.2)
            exact ⟨FONatDed.andIntro d₁ d₂⟩
        | _ => simp [checkFitchJust] at h
    | .byAndElimL l, h => by
        simp only [checkFitchJust] at h
        cases hl : lookupFitch l ctx with
        | none => simp [hl] at h
        | some f =>
            cases f with
            | and φ ψ =>
                simp only [hl, beq_iff_eq] at h
                subst h
                exact ⟨FONatDed.andElimL (FONatDed.ass (mem_snd_of_lookupFitch hl))⟩
            | _ => simp [hl] at h
    | .byAndElimR l, h => by
        simp only [checkFitchJust] at h
        cases hl : lookupFitch l ctx with
        | none => simp [hl] at h
        | some f =>
            cases f with
            | and φ ψ =>
                simp only [hl, beq_iff_eq] at h
                subst h
                exact ⟨FONatDed.andElimR (FONatDed.ass (mem_snd_of_lookupFitch hl))⟩
            | _ => simp [hl] at h
    | .byOrIntroL l, h => by
        cases goal with
        | or φ ψ =>
            simp only [checkFitchJust, beq_iff_eq] at h
            exact ⟨FONatDed.orIntroL (FONatDed.ass (mem_snd_of_lookupFitch h))⟩
        | _ => simp [checkFitchJust] at h
    | .byOrIntroR l, h => by
        cases goal with
        | or φ ψ =>
            simp only [checkFitchJust, beq_iff_eq] at h
            exact ⟨FONatDed.orIntroR (FONatDed.ass (mem_snd_of_lookupFitch h))⟩
        | _ => simp [checkFitchJust] at h
    | .byOrElim lOr l₁ b₁ l₂ b₂, h => by
        simp only [checkFitchJust] at h
        cases hl : lookupFitch lOr ctx with
        | none => simp [hl] at h
        | some f =>
            cases f with
            | or φ ψ =>
                simp only [hl, Bool.and_eq_true] at h
                have d₁ := Classical.choice
                  (checkFitchBlock_sound env ind ((l₁, φ) :: ctx) b₁ goal h.1)
                have d₂ := Classical.choice
                  (checkFitchBlock_sound env ind ((l₂, ψ) :: ctx) b₂ goal h.2)
                exact ⟨FONatDed.orElim (FONatDed.ass (mem_snd_of_lookupFitch hl)) d₁ d₂⟩
            | _ => simp [hl] at h
    | .byImpIntro hypLbl body, h => by
        cases goal with
        | imp φ ψ =>
            simp only [checkFitchJust] at h
            have d := Classical.choice (checkFitchBlock_sound env ind ((hypLbl, φ) :: ctx) body ψ h)
            exact ⟨FONatDed.impIntro d⟩
        | _ => simp [checkFitchJust] at h
    | .byImpElim lImp lArg, h => by
        simp only [checkFitchJust] at h
        cases hl : lookupFitch lImp ctx with
        | none => simp [hl] at h
        | some f =>
            cases f with
            | imp φ ψ =>
                simp only [hl, Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨h1, h2⟩
                subst h1
                exact ⟨FONatDed.impElim (FONatDed.ass (mem_snd_of_lookupFitch hl))
                  (FONatDed.ass (mem_snd_of_lookupFitch h2))⟩
            | _ => simp [hl] at h
    | .byAllIntro c body, h => by
        cases goal with
        | all φ =>
            simp only [checkFitchJust, Bool.and_eq_true, Bool.not_eq_true'] at h
            have d := Classical.choice
              (checkFitchBlock_sound env ind ctx body (φ.openBound (.var c)) h.2)
            exact ⟨FONatDed.allIntro c (freeOccurs_false_of_ctxFreshFor h.1.1) h.1.2 d⟩
        | _ => simp [checkFitchJust] at h
    | .byAllElim l t, h => by
        simp only [checkFitchJust] at h
        cases hl : lookupFitch l ctx with
        | none => simp [hl] at h
        | some f =>
            cases f with
            | all φ =>
                simp only [hl, beq_iff_eq] at h
                subst h
                exact ⟨FONatDed.allElim t (FONatDed.ass (mem_snd_of_lookupFitch hl))⟩
            | _ => simp [hl] at h
    | .byExIntro l t, h => by
        cases goal with
        | ex φ =>
            simp only [checkFitchJust, beq_iff_eq] at h
            exact ⟨FONatDed.exIntro t (FONatDed.ass (mem_snd_of_lookupFitch h))⟩
        | _ => simp [checkFitchJust] at h
    | .byExElim lEx c hypLbl body, h => by
        simp only [checkFitchJust] at h
        cases hl : lookupFitch lEx ctx with
        | none => simp [hl] at h
        | some f =>
            cases f with
            | ex φ =>
                simp only [hl, Bool.and_eq_true, Bool.not_eq_true'] at h
                have d := Classical.choice
                  (checkFitchBlock_sound env ind
                    ((hypLbl, φ.openBound (.var c)) :: ctx) body goal h.2)
                exact ⟨FONatDed.exElim c (freeOccurs_false_of_ctxFreshFor h.1.1.1) h.1.1.2 h.1.2
                  (FONatDed.ass (mem_snd_of_lookupFitch hl)) d⟩
            | _ => simp [hl] at h
    | .byInduction m ihLbl zeroBody succBody, h => by
        cases hind : ind with
        | none => simp [checkFitchJust, hind] at h
        | some sig =>
            cases goal with
            | all φ =>
                simp only [checkFitchJust, hind, Bool.and_eq_true, Bool.not_eq_true'] at h
                have d₀ := Classical.choice
                  (checkFitchBlock_sound env (some sig) ctx zeroBody
                    (φ.openBound sig.zeroTerm) h.1.2)
                have dₛ := Classical.choice
                  (checkFitchBlock_sound env (some sig) ((ihLbl, φ.openBound (.var m)) :: ctx)
                    succBody (φ.openBound (sig.succTerm (.var m))) h.2)
                exact ⟨FONatDed.natInd rfl m
                  (freeOccurs_false_of_ctxFreshFor h.1.1.1) h.1.1.2 d₀ dₛ⟩
            | _ => simp [checkFitchJust, hind] at h
    | .byCaseAnalysis x m zeroBody succBody, h => by
        cases hind : ind with
        | none => simp [checkFitchJust, hind] at h
        | some sig =>
            simp only [checkFitchJust, hind, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq] at h
            have hctx0 :
                (ctx.map fun p => (p.1, FOFormula.substSingleFree x sig.zeroTerm p.2)).map
                    Prod.snd =
                  (ctx.map Prod.snd).map (FOFormula.substSingleFree x sig.zeroTerm) := by
              simp [List.map_map, Function.comp_def]
            have hctx1 :
                (ctx.map fun p =>
                    (p.1, FOFormula.substSingleFree x (sig.succTerm (.var m)) p.2)).map Prod.snd =
                  (ctx.map Prod.snd).map
                    (FOFormula.substSingleFree x (sig.succTerm (.var m))) := by
              simp [List.map_map, Function.comp_def]
            have d₀ := Classical.choice
              (checkFitchBlock_sound env (some sig) _ zeroBody
                (FOFormula.substSingleFree x sig.zeroTerm goal) h.1.2)
            rw [hctx0] at d₀
            have dₛ := Classical.choice
              (checkFitchBlock_sound env (some sig) _ succBody
                (FOFormula.substSingleFree x (sig.succTerm (.var m)) goal) h.2)
            rw [hctx1] at dₛ
            exact ⟨FONatDed.natCases rfl x m (freeOccurs_false_of_ctxFreshFor h.1.1.1.2)
              h.1.1.2 h.1.1.1.1 d₀ dₛ⟩
    | .byProve fuel, h => by
        simp only [checkFitchJust] at h
        exact proveAuto_sound env ind fuel (ctx.map Prod.snd) goal h

  /-- **Checking-Mode Soundness**: every Fitch proof block accepted by `checkFitchBlock`
  certifies a first-order natural deduction derivation in `FOND env ind`. -/
  theorem checkFitchBlock_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
      (ctx : FitchCtx L) :
      ∀ (blk : FitchBlock L) (goal : FOFormula L ℕ 0),
        checkFitchBlock env ind ctx blk goal = true →
          InferenceSystem.DerivableIn (FOND env ind) (ctx.map Prod.snd, goal)
    | .single _ φ just, goal, h => by
        simp only [checkFitchBlock, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨h1, h2⟩
        subst h1
        exact checkFitchJust_sound env ind ctx φ just h2
    | .step lbl φ just rest, goal, h => by
        simp only [checkFitchBlock, Bool.and_eq_true] at h
        have d₁ := Classical.choice (checkFitchJust_sound env ind ctx φ just h.1)
        have d₂ := Classical.choice (checkFitchBlock_sound env ind ((lbl, φ) :: ctx) rest goal h.2)
        exact ⟨FONatDed.cut d₁ d₂⟩
end

/-- **Semantic Checking-Mode Soundness**: any Fitch proof block accepted by `checkFitchBlock`
is semantically valid in every sound `L`-structure `M`. -/
theorem checkFitchBlock_semantically_sound {M : Type*} [L.Structure M]
    (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (henv : env.Sound M) (hind : ∀ sig, ind = some sig → sig.Model M)
    (ctx : FitchCtx L) (blk : FitchBlock L) (goal : FOFormula L ℕ 0)
    (hchk : checkFitchBlock env ind ctx blk goal = true)
    (v : ℕ → M) (hctx : ∀ p ∈ ctx, p.2.Realize v ![]) :
    goal.Realize v ![] := by
  refine FONatDed.sound henv hind (checkFitchBlock_sound env ind ctx blk goal hchk) v ?_
  intro γ hγ
  rcases List.mem_map.mp hγ with ⟨p, hp, rfl⟩
  exact hctx p hp

/-! ### Mixed-Initiative Proof Search and Completion (Section 2.4) -/

/-- A stuck subgoal prompt presented to the human user in mixed-initiative mode
(`main.tex:435–453`). -/
@[ext] structure StuckPrompt (L : Language.{u, v}) where
  /-- Active named assumptions and induction hypotheses in scope. -/
  ctx : FitchCtx L
  /-- Unsolved goal for which the assistant requests a user proof fragment. -/
  goal : FOFormula L ℕ 0

instance instDecidableEqStuckPrompt : DecidableEq (StuckPrompt L)
  | ⟨c₁, g₁⟩, ⟨c₂, g₂⟩ =>
      decidable_of_iff (c₁ = c₂ ∧ g₁ = g₂) <| by
        constructor
        · rintro ⟨rfl, rfl⟩
          rfl
        · intro h
          cases h
          exact ⟨rfl, rfl⟩

/-- Partial proof skeleton constructed by mixed-initiative search (`main.tex:415–485`). -/
inductive PartialProof (L : Language.{u, v}) : Type max u v where
  /-- Subgoal solved automatically by `proveAuto`. -/
  | autoClosed (goal : FOFormula L ℕ 0) (fuel : ℕ)
  /-- Subgoal where automatic search got stuck and prompts the user. -/
  | hole (goal : FOFormula L ℕ 0)
  /-- Structural induction step generated automatically by mixed-initiative search. -/
  | indSplit (goal : FOFormula L ℕ 0) (m : ℕ) (ihLabel : String)
      (zeroBranch succBranch : PartialProof L)
  /-- Universal introduction box generated automatically when no induction sig is active. -/
  | allBox (goal : FOFormula L ℕ 0) (eigenVar : ℕ) (body : PartialProof L)
  /-- Conjunction split generated automatically. -/
  | andSplit (goal : FOFormula L ℕ 0) (left right : PartialProof L)
  /-- Implication introduction box generated automatically. -/
  | impBox (goal : FOFormula L ℕ 0) (hypLabel : String) (body : PartialProof L)

/-- Decimal digit character for `0, …, 9`. -/
@[expose] def decimalDigitChar : ℕ → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Fuel-bounded decimal digit conversion (kernel-reducible under the `module` system). -/
@[expose] def natToCharsAux : ℕ → ℕ → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let c := decimalDigitChar (n % 10)
      if n < 10 then c :: acc else natToCharsAux fuel (n / 10) (c :: acc)

/-- Exposed decimal string formatter for natural numbers (used for `ind-hyp1`, `ind-hyp2`, …). -/
@[expose] def natToString (n : ℕ) : String :=
  String.ofList (natToCharsAux (n + 1) n [])

/-- Mixed-initiative proof search (`Section 2.4`, `main.tex:412–485`): attempts automatic
proof search first; if stuck, decomposes outer connectives/quantifiers (using induction on
universals when `ind = some sig`) and halts at `.hole` prompts when automatic search cannot
make further progress. -/
@[expose] def mixedInitiativeSearch (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (autoFuel : ℕ) : ℕ → ℕ → FitchCtx L → FOFormula L ℕ 0 → PartialProof L
  | 0, _, ctx, goal =>
      if proveAuto env ind autoFuel (ctx.map Prod.snd) goal then
        .autoClosed goal autoFuel
      else
        .hole goal
  | depth + 1, ihIdx, ctx, goal =>
      if proveAuto env ind autoFuel (ctx.map Prod.snd) goal then
        .autoClosed goal autoFuel
      else
        match goal with
        | .all φ =>
            let fresh := max (nextRigidOfCtx (ctx.map Prod.snd)) (nextRigidOfFormula (.all φ))
            match ind with
            | some sig =>
                let ihLbl := "ind-hyp" ++ natToString ihIdx
                let zeroBranch := mixedInitiativeSearch env ind autoFuel depth (ihIdx + 1)
                  ctx (φ.openBound sig.zeroTerm)
                let succBranch := mixedInitiativeSearch env ind autoFuel depth (ihIdx + 1)
                  ((ihLbl, φ.openBound (.var fresh)) :: ctx)
                  (φ.openBound (sig.succTerm (.var fresh)))
                .indSplit (.all φ) fresh ihLbl zeroBranch succBranch
            | none =>
                let body := mixedInitiativeSearch env ind autoFuel depth (ihIdx + 1)
                  ctx (φ.openBound (.var fresh))
                .allBox (.all φ) fresh body
        | .and φ ψ =>
            let left := mixedInitiativeSearch env ind autoFuel depth ihIdx ctx φ
            let right := mixedInitiativeSearch env ind autoFuel depth ihIdx ctx ψ
            .andSplit (.and φ ψ) left right
        | .imp φ ψ =>
            let hypLbl := "hyp" ++ natToString ihIdx
            let body := mixedInitiativeSearch env ind autoFuel depth (ihIdx + 1)
              ((hypLbl, φ) :: ctx) ψ
            .impBox (.imp φ ψ) hypLbl body
        | _ => .hole goal

/-- Collect all stuck user prompts (context and goal) left open by a `PartialProof`. -/
@[expose] def collectHoles (ind : Option (InductiveNatSig L)) (ctx : FitchCtx L) :
    PartialProof L → List (StuckPrompt L)
  | .autoClosed _ _ => []
  | .hole goal => [⟨ctx, goal⟩]
  | .indSplit goal m ihLbl zeroBranch succBranch =>
      match ind, goal with
      | some _, .all φ =>
          collectHoles ind ctx zeroBranch ++
            collectHoles ind ((ihLbl, φ.openBound (.var m)) :: ctx) succBranch
      | _, _ => []
  | .allBox _ _ body => collectHoles ind ctx body
  | .andSplit _ left right => collectHoles ind ctx left ++ collectHoles ind ctx right
  | .impBox goal hypLbl body =>
      match goal with
      | .imp φ _ => collectHoles ind ((hypLbl, φ) :: ctx) body
      | _ => []

/-- When `proveAuto` succeeds, `mixedInitiativeSearch` immediately returns `.autoClosed`. -/
theorem mixedInitiativeSearch_eq_autoClosed (env : TheoryEnv L)
    (ind : Option (InductiveNatSig L)) (autoFuel depth ihIdx : ℕ)
    (ctx : FitchCtx L) (goal : FOFormula L ℕ 0)
    (h : proveAuto env ind autoFuel (ctx.map Prod.snd) goal = true) :
    mixedInitiativeSearch env ind autoFuel depth ihIdx ctx goal = .autoClosed goal autoFuel := by
  cases depth <;> simp [mixedInitiativeSearch, h]

/-- Induction-split step of `mixedInitiativeSearch` on a universally quantified goal when
`proveAuto` fails and an inductive signature is active. -/
theorem mixedInitiativeSearch_succ_all_some (env : TheoryEnv L) (sig : InductiveNatSig L)
    (autoFuel depth ihIdx : ℕ) (ctx : FitchCtx L) (φ : FOFormula L ℕ 1)
    (h : proveAuto env (some sig) autoFuel (ctx.map Prod.snd) (.all φ) = false) :
    mixedInitiativeSearch env (some sig) autoFuel (depth + 1) ihIdx ctx (.all φ) =
      let fresh := max (nextRigidOfCtx (ctx.map Prod.snd)) (nextRigidOfFormula (.all φ))
      let ihLbl := "ind-hyp" ++ natToString ihIdx
      .indSplit (.all φ) fresh ihLbl
        (mixedInitiativeSearch env (some sig) autoFuel depth (ihIdx + 1) ctx
          (φ.openBound sig.zeroTerm))
        (mixedInitiativeSearch env (some sig) autoFuel depth (ihIdx + 1)
          ((ihLbl, φ.openBound (.var fresh)) :: ctx)
          (φ.openBound (sig.succTerm (.var fresh)))) := by
  simp [mixedInitiativeSearch, h]

/-- Existential stuck-hole step of `mixedInitiativeSearch` when `proveAuto` fails. -/
theorem mixedInitiativeSearch_succ_ex_hole (env : TheoryEnv L)
    (ind : Option (InductiveNatSig L)) (autoFuel depth ihIdx : ℕ)
    (ctx : FitchCtx L) (φ : FOFormula L ℕ 1)
    (h : proveAuto env ind autoFuel (ctx.map Prod.snd) (.ex φ) = false) :
    mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx ctx (.ex φ) = .hole (.ex φ) := by
  simp [mixedInitiativeSearch, h]

omit [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)] in
@[simp]
theorem collectHoles_autoClosed (ind : Option (InductiveNatSig L)) (ctx : FitchCtx L)
    (goal : FOFormula L ℕ 0) (fuel : ℕ) :
    collectHoles ind ctx (.autoClosed goal fuel) = [] := rfl

omit [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)] in
@[simp]
theorem collectHoles_hole (ind : Option (InductiveNatSig L)) (ctx : FitchCtx L)
    (goal : FOFormula L ℕ 0) :
    collectHoles ind ctx (.hole goal) = [⟨ctx, goal⟩] := rfl

omit [∀ n, DecidableEq (L.Functions n)] [∀ n, DecidableEq (L.Relations n)] in
@[simp]
theorem collectHoles_indSplit_some (sig : InductiveNatSig L) (ctx : FitchCtx L)
    (φ : FOFormula L ℕ 1) (m : ℕ) (ihLbl : String) (b₀ bₛ : PartialProof L) :
    collectHoles (some sig) ctx (.indSplit (.all φ) m ihLbl b₀ bₛ) =
      collectHoles (some sig) ctx b₀ ++
        collectHoles (some sig) ((ihLbl, φ.openBound (.var m)) :: ctx) bₛ := rfl

/-- Plug user-supplied Fitch proof blocks into the holes of a `PartialProof` in left-to-right
order, yielding a complete checking-mode `FitchBlock` (`main.tex:480–485`). -/
@[expose] def plugPartialAux :
    PartialProof L → List (FitchBlock L) → Option (FitchBlock L × List (FitchBlock L))
  | .autoClosed goal fuel, answers =>
      some (.single "auto" goal (.byProve fuel), answers)
  | .hole _, [] => none
  | .hole _, ans :: rest => some (ans, rest)
  | .indSplit goal m ihLbl zeroBranch succBranch, answers =>
      match plugPartialAux zeroBranch answers with
      | none => none
      | some (b₀, rem₁) =>
          match plugPartialAux succBranch rem₁ with
          | none => none
          | some (bₛ, rem₂) =>
              some (.single "ind" goal (.byInduction m ihLbl b₀ bₛ), rem₂)
  | .allBox goal c body, answers =>
      match plugPartialAux body answers with
      | none => none
      | some (b, rem) => some (.single "all" goal (.byAllIntro c b), rem)
  | .andSplit goal left right, answers =>
      match plugPartialAux left answers with
      | none => none
      | some (b₁, rem₁) =>
          match plugPartialAux right rem₁ with
          | none => none
          | some (b₂, rem₂) =>
              some (.single "and" goal (.byAndSplit b₁ b₂), rem₂)
  | .impBox goal hypLbl body, answers =>
      match plugPartialAux body answers with
      | none => none
      | some (b, rem) => some (.single "imp" goal (.byImpIntro hypLbl b), rem)

/-- Plug a list of user-supplied proof fragments matching every hole of `p`, returning a
complete checking-mode `FitchBlock` when the number of answers matches the number of holes. -/
@[expose] def plugUserProofs (p : PartialProof L) (answers : List (FitchBlock L)) :
    Option (FitchBlock L) :=
  match plugPartialAux p answers with
  | some (blk, []) => some blk
  | _ => none

/-- Helper for a single `.hole goal` node in `mixedInitiative_plugAux_sound`. -/
private theorem plug_hole_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (ctx : FitchCtx L) (goal : FOFormula L ℕ 0) (answers tail : List (FitchBlock L))
    (hans : List.Forall₂
      (fun prompt ans => checkFitchBlock env ind prompt.ctx ans prompt.goal = true)
      (collectHoles ind ctx (.hole goal)) answers) :
    ∃ blk : FitchBlock L,
      plugPartialAux (.hole goal) (answers ++ tail) = some (blk, tail) ∧
      checkFitchBlock env ind ctx blk goal = true := by
  simp only [collectHoles] at hans
  cases hans with
  | cons hhead htail =>
      cases htail with
      | nil => exact ⟨_, rfl, hhead⟩

/-- Helper for an `.autoClosed goal autoFuel` node in `mixedInitiative_plugAux_sound`. -/
private theorem plug_autoClosed_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (autoFuel : ℕ) (ctx : FitchCtx L) (goal : FOFormula L ℕ 0)
    (hauto : proveAuto env ind autoFuel (ctx.map Prod.snd) goal = true)
    (answers tail : List (FitchBlock L))
    (hans : List.Forall₂
      (fun prompt ans => checkFitchBlock env ind prompt.ctx ans prompt.goal = true)
      (collectHoles ind ctx (.autoClosed goal autoFuel)) answers) :
    ∃ blk : FitchBlock L,
      plugPartialAux (.autoClosed goal autoFuel) (answers ++ tail) = some (blk, tail) ∧
      checkFitchBlock env ind ctx blk goal = true := by
  simp only [collectHoles] at hans
  cases hans with
  | nil =>
      refine ⟨.single "auto" goal (.byProve autoFuel), rfl, ?_⟩
      simp [checkFitchBlock, checkFitchJust, hauto]

/-- Split a `List.Forall₂` witness across a left-hand list concatenation. -/
private theorem forall₂_append_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r : List β}, List.Forall₂ R (l₁ ++ l₂) r →
      ∃ r₁ r₂, r = r₁ ++ r₂ ∧ List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂
  | [], _, r, h => ⟨[], r, rfl, List.Forall₂.nil, h⟩
  | _ :: _, _, _, List.Forall₂.cons hhd htl => by
      obtain ⟨r₁, r₂, hr, h₁, h₂⟩ := forall₂_append_left htl
      exact ⟨_ :: r₁, r₂, by simp [hr], List.Forall₂.cons hhd h₁, h₂⟩

/-- Core invariant linking `mixedInitiativeSearch`, `collectHoles`, and `plugPartialAux` to
the checking-mode verifier `checkFitchBlock`. -/
private theorem mixedInitiative_plugAux_sound (env : TheoryEnv L)
    (ind : Option (InductiveNatSig L)) (autoFuel : ℕ) :
    ∀ (depth ihIdx : ℕ) (ctx : FitchCtx L) (goal : FOFormula L ℕ 0)
      (answers tail : List (FitchBlock L)),
      List.Forall₂
        (fun prompt ans => checkFitchBlock env ind prompt.ctx ans prompt.goal = true)
        (collectHoles ind ctx (mixedInitiativeSearch env ind autoFuel depth ihIdx ctx goal))
        answers →
      ∃ blk : FitchBlock L,
        plugPartialAux (mixedInitiativeSearch env ind autoFuel depth ihIdx ctx goal)
          (answers ++ tail) = some (blk, tail) ∧
        checkFitchBlock env ind ctx blk goal = true
  | 0, ihIdx, ctx, goal, answers, tail, hans => by
      cases hauto : proveAuto env ind autoFuel (ctx.map Prod.snd) goal
      · have hp : mixedInitiativeSearch env ind autoFuel 0 ihIdx ctx goal = .hole goal := by
          simp [mixedInitiativeSearch, hauto]
        rw [hp] at hans ⊢
        exact plug_hole_sound env ind ctx goal answers tail hans
      · have hp : mixedInitiativeSearch env ind autoFuel 0 ihIdx ctx goal =
            .autoClosed goal autoFuel := by
          simp [mixedInitiativeSearch, hauto]
        rw [hp] at hans ⊢
        exact plug_autoClosed_sound env ind autoFuel ctx goal hauto answers tail hans
  | depth + 1, ihIdx, ctx, goal, answers, tail, hans => by
      cases hauto : proveAuto env ind autoFuel (ctx.map Prod.snd) goal
      · cases goal with
        | all φ =>
            let fresh := max (nextRigidOfCtx (ctx.map Prod.snd)) (nextRigidOfFormula (.all φ))
            have hfreshCtx : ctxFreshFor fresh ctx = true :=
              ctxFreshFor_of_nextRigidOfCtx_le (le_max_left _ _)
            have hfreshPhi : (FOFormula.all φ).freeOccurs fresh = false :=
              freeOccurs_false_of_nextRigidOfFormula_le (.all φ) (le_max_right _ _)
            cases hind : ind with
            | some sig =>
                let p₀ := mixedInitiativeSearch env (some sig) autoFuel depth (ihIdx + 1)
                  ctx (φ.openBound sig.zeroTerm)
                let ihLbl := "ind-hyp" ++ natToString ihIdx
                let ctxₛ := (ihLbl, φ.openBound (.var fresh)) :: ctx
                let pₛ := mixedInitiativeSearch env (some sig) autoFuel depth (ihIdx + 1)
                  ctxₛ (φ.openBound (sig.succTerm (.var fresh)))
                have hp : mixedInitiativeSearch env (some sig) autoFuel (depth + 1) ihIdx
                    ctx (.all φ) = .indSplit (.all φ) fresh ihLbl p₀ pₛ := by
                  simp [mixedInitiativeSearch, hind ▸ hauto, fresh, ihLbl, p₀, ctxₛ, pₛ]
                rw [hind] at hans
                rw [hp] at hans ⊢
                simp only [collectHoles] at hans
                obtain ⟨a₀, aₛ, hsplit, hans₀, hansₛ⟩ := forall₂_append_left hans
                obtain ⟨b₀, hplug₀, hchk₀⟩ := mixedInitiative_plugAux_sound env (some sig) autoFuel
                  depth (ihIdx + 1) ctx (φ.openBound sig.zeroTerm) a₀ (aₛ ++ tail) hans₀
                obtain ⟨bₛ, hplugₛ, hchkₛ⟩ := mixedInitiative_plugAux_sound env (some sig) autoFuel
                  depth (ihIdx + 1) ctxₛ (φ.openBound (sig.succTerm (.var fresh))) aₛ tail hansₛ
                refine ⟨.single "ind" (.all φ) (.byInduction fresh ihLbl b₀ bₛ), ?_, ?_⟩
                · rw [hsplit, List.append_assoc]
                  dsimp only [plugPartialAux, p₀, pₛ]
                  rw [hplug₀]
                  dsimp only
                  rw [hplugₛ]
                · simp only [checkFitchBlock, checkFitchJust, hfreshCtx, hfreshPhi, hchk₀,
                    Bool.and_true, beq_self_eq_true, Bool.not_false]
                  exact hchkₛ
            | none =>
                let pBody := mixedInitiativeSearch env none autoFuel depth (ihIdx + 1)
                  ctx (φ.openBound (.var fresh))
                have hp : mixedInitiativeSearch env none autoFuel (depth + 1) ihIdx
                    ctx (.all φ) = .allBox (.all φ) fresh pBody := by
                  simp [mixedInitiativeSearch, hind ▸ hauto, fresh, pBody]
                rw [hind] at hans
                rw [hp] at hans ⊢
                simp only [collectHoles] at hans
                obtain ⟨b, hplug, hchk⟩ := mixedInitiative_plugAux_sound env none autoFuel
                  depth (ihIdx + 1) ctx (φ.openBound (.var fresh)) answers tail hans
                refine ⟨.single "all" (.all φ) (.byAllIntro fresh b), ?_, ?_⟩
                · dsimp only [plugPartialAux, pBody]
                  rw [hplug]
                · simp [checkFitchBlock, checkFitchJust, hfreshCtx, hfreshPhi, hchk]
        | and φ ψ =>
            let p₁ := mixedInitiativeSearch env ind autoFuel depth ihIdx ctx φ
            let p₂ := mixedInitiativeSearch env ind autoFuel depth ihIdx ctx ψ
            have hp : mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx
                ctx (.and φ ψ) = .andSplit (.and φ ψ) p₁ p₂ := by
              simp [mixedInitiativeSearch, hauto, p₁, p₂]
            rw [hp] at hans ⊢
            simp only [collectHoles] at hans
            obtain ⟨a₁, a₂, hsplit, hans₁, hans₂⟩ := forall₂_append_left hans
            obtain ⟨b₁, hplug₁, hchk₁⟩ := mixedInitiative_plugAux_sound env ind autoFuel
              depth ihIdx ctx φ a₁ (a₂ ++ tail) hans₁
            obtain ⟨b₂, hplug₂, hchk₂⟩ := mixedInitiative_plugAux_sound env ind autoFuel
              depth ihIdx ctx ψ a₂ tail hans₂
            refine ⟨.single "and" (.and φ ψ) (.byAndSplit b₁ b₂), ?_, ?_⟩
            · rw [hsplit, List.append_assoc]
              dsimp only [plugPartialAux, p₁, p₂]
              rw [hplug₁]
              dsimp only
              rw [hplug₂]
            · simp [checkFitchBlock, checkFitchJust, hchk₁, hchk₂]
        | imp φ ψ =>
            let hypLbl := "hyp" ++ natToString ihIdx
            let pBody := mixedInitiativeSearch env ind autoFuel depth (ihIdx + 1)
              ((hypLbl, φ) :: ctx) ψ
            have hp : mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx
                ctx (.imp φ ψ) = .impBox (.imp φ ψ) hypLbl pBody := by
              simp [mixedInitiativeSearch, hauto, hypLbl, pBody]
            rw [hp] at hans ⊢
            simp only [collectHoles] at hans
            obtain ⟨b, hplug, hchk⟩ := mixedInitiative_plugAux_sound env ind autoFuel
              depth (ihIdx + 1) ((hypLbl, φ) :: ctx) ψ answers tail hans
            refine ⟨.single "imp" (.imp φ ψ) (.byImpIntro hypLbl b), ?_, ?_⟩
            · dsimp only [plugPartialAux, pBody]
              rw [hplug]
            · simp [checkFitchBlock, checkFitchJust, hchk]
        | lit R ts =>
            have hp : mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx
                ctx (.lit R ts) = .hole (.lit R ts) := by
              simp [mixedInitiativeSearch, hauto]
            rw [hp] at hans ⊢
            exact plug_hole_sound env ind ctx (.lit R ts) answers tail hans
        | or φ ψ =>
            have hp : mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx
                ctx (.or φ ψ) = .hole (.or φ ψ) := by
              simp [mixedInitiativeSearch, hauto]
            rw [hp] at hans ⊢
            exact plug_hole_sound env ind ctx (.or φ ψ) answers tail hans
        | ex φ =>
            have hp : mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx
                ctx (.ex φ) = .hole (.ex φ) := by
              simp [mixedInitiativeSearch, hauto]
            rw [hp] at hans ⊢
            exact plug_hole_sound env ind ctx (.ex φ) answers tail hans
      · have hp : mixedInitiativeSearch env ind autoFuel (depth + 1) ihIdx ctx goal =
            .autoClosed goal autoFuel := by
          simp [mixedInitiativeSearch, hauto]
        rw [hp] at hans ⊢
        exact plug_autoClosed_sound env ind autoFuel ctx goal hauto answers tail hans

/-- **Soundness and Checking-Mode Equivalence of Mixed-Initiative Completion** (`Section 2.4`,
`main.tex:480–485`): if the user supplies a checking-mode-valid Fitch proof fragment for every
stuck prompt produced by `mixedInitiativeSearch`, then `plugUserProofs` produces a complete
checking-mode proof artifact accepted by `checkFitchBlock`, certifying `FOND` derivability. -/
theorem mixedInitiative_plug_sound (env : TheoryEnv L) (ind : Option (InductiveNatSig L))
    (autoFuel depth ihIdx : ℕ) (ctx : FitchCtx L) (goal : FOFormula L ℕ 0)
    (answers : List (FitchBlock L))
    (hans : List.Forall₂
      (fun prompt ans => checkFitchBlock env ind prompt.ctx ans prompt.goal = true)
      (collectHoles ind ctx (mixedInitiativeSearch env ind autoFuel depth ihIdx ctx goal))
      answers) :
    ∃ blk : FitchBlock L,
      plugUserProofs (mixedInitiativeSearch env ind autoFuel depth ihIdx ctx goal) answers =
        some blk ∧
      checkFitchBlock env ind ctx blk goal = true ∧
      InferenceSystem.DerivableIn (FOND env ind) (ctx.map Prod.snd, goal) := by
  obtain ⟨blk, hplug, hchk⟩ := mixedInitiative_plugAux_sound env ind autoFuel depth ihIdx ctx
    goal answers [] hans
  rw [List.append_nil] at hplug
  refine ⟨blk, ?_, hchk, checkFitchBlock_sound env ind ctx blk goal hchk⟩
  simp [plugUserProofs, hplug]

end Checker

end Papers.arxiv_2409_13872
