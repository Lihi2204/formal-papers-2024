# Formalization of *"Don't Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for Programming Language Theory"*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Liam Verter and Tomas Petricek (`arXiv:2409.13872`), built in `namespace Papers.arxiv_2409_13872` on top of Mathlib's `FirstOrder.Language` syntax/semantics and Cslib's `Cslib.Logic.InferenceSystem` and `Cslib.Logic.PL.NaturalDeduction`.

## Source & Attribution

- **Title**: *Don't Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for Programming Language Theory*
- **Author(s)**: Jan Liam Verter, Tomas Petricek
- **Copyright**: Copyright © 2024 Jan Liam Verter, Tomas Petricek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13872 (`arXiv:2409.13872v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Verter and Petricek (`arXiv:2409.13872`) present a prototype mixed-initiative Fitch-style proof assistant for programming language theory, illustrating its checking mode, mixed-initiative mode, and five-case goal-directed proof search strategy via a propositional primer (§2.1) and a relational Peano addition running example `sum-total-comm` (§2.2–§2.4, Figure 1, §3).

This formalization covers **every formal mathematical item in the compiled paper** together with the supporting metatheory verifying soundness of the prototype's unification, natural-deduction calculus, five-case proof search, checking-mode verifier, and mixed-initiative interaction loop:

| Paper Section (`main.tex`) | Paper Content | Lean Module & Key Declarations (`Papers.arxiv_2409_13872.*`) |
| :--- | :--- | :--- |
| §2.1 (`main.tex:305–327`) | `theorem schema modus-ponens` (`P ⇒ K, P ⊢ K`), implicational form `(P ⇒ K) ⇒ P ⇒ K`, turnstile-implication equivalence, parametric schema instantiation | `PropositionalPrimer.lean`: `modusPonens_derivable`, `modusPonensImp_derivable`, `derivable_turnstile_iff_impChain`, `applyTheoremSchema` |
| §2.2 (`main.tex:329–354`) | Relational Peano `Sum` (`sum-zero`, `sum-s`), auxiliary lemmas `∀ n, Sum(n, Zero, n)` & `sum-s-rhs`, theorem `sum-total-comm` | `PeanoSum.lean`: `PeanoSum`, `peanoSum_iff_add_eq`, `peanoSum_zero_right`, `peanoSum_succ_right`, `sum_total_comm`, `peanoSumLang`, `instPeanoSumStructure` |
| §3 (`main.tex:494–508`) | First-order unification with rigid eigen-variables, flexible metavariables, and occurs check | `Unification.lean`: `unifyFuel`, `unifyTerm`, `unifyFuel_sound`, `unifyFuel_mgu`, `unifyTerm_sound`, `unifyTerm_mgu`, `unifyTerm_occurs_none` |
| §1, §2.1, §2.3 (`main.tex:280–401`) | Explicit-connective first-order Fitch natural deduction with rule schemas, closed theorems, Peano induction, and case analysis | `FitchLogic.lean`: `FOFormula`, `FOFormula.realize_iff_toBoundedFormula`, `InductiveNatSig`, `RuleSchema`, `TheoryEnv`, `FONatDed`, `FOND`, `FONatDed.sound`, `FONatDed.sound_toBoundedFormula` |
| §3 (`main.tex:494–499`) | Metavariable formula operations, rigid/meta freshness bounds, literal unification, and theorem peeling (`∀`/`⇒`) | `MetaFormula.lean`: `MFormula`, `liftRigidFormula`, `applySubstFormula`, `groundFormula`, `unifyLit`, `unifyLit_sound`, `peelTheorem`, `peelTheorem_spec` |
| §3 (`main.tex:486–511`) | Five-case goal-directed automatic proof search (`lit` via env/rule/theorem, `∧`/`∨`, `⇒`, `∃`, `∀` induction) | `SearchStrategy.lean`: `autoSearch`, `proveAuto`, `autoSearch_sound`, `proveAuto_sound` |
| §2.3–§2.4 (`main.tex:356–485`) | Checking-mode Fitch proof checker (`prove` holes, induction, case analysis) and mixed-initiative partial-proof search, stuck prompts, and completion | `FitchChecker.lean`: `FitchJust`, `FitchBlock`, `checkFitchBlock`, `checkFitchBlock_sound`, `checkFitchBlock_semantically_sound`, `PartialProof`, `StuckPrompt`, `mixedInitiativeSearch`, `collectHoles`, `plugUserProofs`, `mixedInitiative_plug_sound` |
| §2.3 Fig. 1 (`main.tex:368–401`), §2.4 (`main.tex:412–485`), §3 (`main.tex:510`) | Checking-mode verification of Figure 1; unconditional failure of automatic search on `S(m₁), S(m₂)` and top-level `sum-total-comm` for **all** fuel bounds; exact Section 2.4 prompt trace and verified user completion | `WorkedExample.lean`: `peanoTheoryEnv_sound`, `sumZeroRhs_derivable`, `sumTotalComm_checking_mode_valid`, `sumTotalComm_derivable_checking_mode`, `sumTotalComm_autoSearch_stuck_on_succ_succ`, `sumTotalComm_proveAuto_top_fails`, `sumTotalComm_mixedInitiative_prompts`, `sumTotalComm_mixedInitiative_completed`, `fitchChecker_rejects_false_sum` |

## Upstream Libraries Reused

- **Cslib**:
  - `Cslib.Logic.PL.NaturalDeduction.Derivation` (`Cslib.Logics.Propositional.NaturalDeduction.Basic`, `Cslib.Logics.Propositional.NaturalDeduction.Lemmas`) — directly backs Section 2.1 (`PropositionalPrimer.lean`).
  - `Cslib.Logic.InferenceSystem` (`Cslib.Foundations.Logic.InferenceSystem.Defs`) — registers `FOND env ind` as a first-class `InferenceSystem` in `FitchLogic.lean`, `SearchStrategy.lean`, `FitchChecker.lean`, and `WorkedExample.lean`.
- **Mathlib**:
  - `FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.BoundedFormula`, `FirstOrder.Language.Structure`, and `FirstOrder.Language.BoundedFormula.Realize` (`Mathlib.ModelTheory.Syntax`, `Mathlib.ModelTheory.Semantics`) — canonical carrier for `peanoSumLang`, Robinson unification (`Unification.lean`), and first-order semantics (`FOFormula.realize_iff_toBoundedFormula`, `FONatDed.sound_toBoundedFormula`).

## Scope and Design

- **Reconstructed auxiliary definitions (`main.tex:362`)**: Footnote 2 in Section 2.3 links to an external GitHub Gist for the complete `Sum` module definitions and auxiliary lemma proofs. We encode `sum-zero`, `sum-s`, `sum-zero-rhs` (`main.tex:343`), and `sum-s-rhs` (`main.tex:350, 395`) directly from Sections 2.2–2.3: `sum-zero-rhs` is derived automatically inside `FOND` from `[sum-zero, sum-s]` and Peano induction (`sumZeroRhs_derivable`), while `sum-s-rhs` is proved semantically by structural induction on `PeanoSum` (`peanoSum_succ_right`) and certified in `peanoTheoryEnv_sound`.
- **Checking mode vs. mixed-initiative mode on `n₂` (`main.tex:380, 444–449`)**: Figure 1's checking-mode proof uses `by case analysis on N₂` (no inner induction hypothesis), whereas Section 2.4's mixed-initiative search applies structural induction on `n₂` (emitting `ind-hyp2` alongside `ind-hyp1`, while steps 3–13 use `ind-hyp1`). Both behaviors are captured faithfully: `sumTotalCommCheckingProof` uses `FitchJust.byCaseAnalysis` (`sumTotalComm_checking_mode_valid`), and `sumTotalCommPartial` applies structural induction on `n₂` (`sumTotalComm_mixedInitiative_prompts`).
- **Single-binder `∀-elim` in Figure 1 step 9 (`main.tex:395–396`)**: In Figure 1, step 9 instantiates all three universal quantifiers of `sum-s-rhs` simultaneously; in `sumSuccSuccSteps`, this is expanded into three standard single-binder `FitchJust.byAllElim` steps (`"8a"`, `"8b"`, `"9"`).
- **Non-vacuity and sharpness**: Positive and negative witnesses confirm non-vacuity and soundness sharpness across all components (`propositionalPrimer_nonvacuity`, `peanoSum_nonvacuity`, `unification_positive_and_negative_witness`, `sumTotalComm_proveAuto_top_fails`, and `fitchChecker_rejects_false_sum` proving that no `FitchBlock` can certify `Sum(Zero, Zero, S(Zero))`).
