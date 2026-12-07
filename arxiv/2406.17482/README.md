# The Power of Counting Steps in Quantitative Games (`arXiv:2406.17482`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Power of Counting Steps in Quantitative Games*
- **Author(s)**: Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove
- **Copyright**: Copyright (c) 2024 Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, and Pierre Vandenhove (`\Copyright{Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke and Pierre Vandenhove}`)
- **Source**: https://arxiv.org/abs/2406.17482 (`arXiv:2406.17482v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes *The Power of Counting Steps in Quantitative Games* (`arXiv:2406.17482`) in Lean 4 under `namespace Papers.arxiv_2406_17482`, unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

The formalization settles the strategy complexity of classical quantitative objectives (mean payoff and total payoff) up to the second level of the Borel hierarchy over infinite two-player zero-sum deterministic arenas:

- **Prefix-independent $\Pi^0_2$ upper bounds (`PiTwoStepCounter.lean`)**: uniform step-counter sufficiency for prefix-independent countable intersections of open step-monotonic objectives (`thm:Pi2StepCounter`), yielding uniform step-counter strategies for $\overline{\mathsf{MP}}_{\ge 0}$ and $\overline{\mathsf{TP}}_{=\infty}$ (`cor:MPTPsup`) and for countable-alphabet Büchi intersections (`example:nonQuantObj`).
- **Acyclic refinement (`AcyclicMemoryless.lean`)**: uniform *memoryless* sufficiency over acyclic finitely branching arenas for prefix-independent countable intersections of open length-independently monotonic objectives, applying to both $\overline{\mathsf{TP}}_{=\infty}$ and $\overline{\mathsf{MP}}_{\ge 0}$.
- **Non-prefix-independent $\Pi^0_2$ upper bound (`TotalPayoffOneBit.lean`)**: memoryless winning-region safety (`lem:TPsafeML`), local step-counter + 1-bit open attainment (`lem:TPsupgeHard`, with explicit finite-branching hypothesis), step-counter + 1-bit sufficiency for $\overline{\mathsf{TP}}_{\ge 0}$ (`thm:TPsupge`), and the integer / bounded-denominator extension to $\overline{\mathsf{TP}}_{>0}$.
- **Tight lower bounds (`BitIllustration.lean`, `FiniteMemoryLowerBounds.lean`, `AcyclicAndInfBranchingLB.lean`, `G4LowerBound.lean`)**:
  - Step-counter insufficiency for $\overline{\mathsf{TP}}_{\ge 0}$ and $\overline{\mathsf{TP}}_{>0}$ over acyclic finitely branching arenas with weights in $\{-1, 0, 1\}$ (`ex:bitIllustration`, `lem:noSCforTP`).
  - Non-uniformity of step-counter + finite-memory strategies for $\overline{\mathsf{TP}}_{\ge 0}$ (`fig:nonUniformPiTwo`).
  - Finite-memory insufficiency for $\overline{\mathsf{MP}}_{>0}$, $\overline{\mathsf{MP}}_{\ge 0}$, $\overline{\mathsf{TP}}_{=\infty}$, $\overline{\mathsf{TP}}_{>0}$, and $\overline{\mathsf{TP}}_{\ge 0}$ over cyclic finitely branching arenas, and for $\overline{\mathsf{TP}}_{>0}$ and $\overline{\mathsf{TP}}_{\ge 0}$ over acyclic finitely branching arenas, with weights in $\{-1, 0, 1\}$ (`lem:FMnotSufficient`).
  - Infinitely branching lower bounds against step-counter + finite memory (`lem:infBranchingLB`, `fig:LB-0a` and `fig:LB-0b`) and a counterexample showing that `lem:TPsupgeHard` fails without finite branching.
  - Equal-length lemma (`lem:sameLengthG4`) and infinite Ramsey lower bound showing that step-counter + arbitrary finite memory does not suffice for $\underline{\mathsf{TP}}_{>0}$ or $\underline{\mathsf{TP}}_{\ge 0}$ even over acyclic finitely branching arenas with weights in $\{-1, 0, 1\}$ (`thm:insufficientTPinf`).

Upstream `Cslib` declarations reused directly:
- `Cslib.Foundations.Data.OmegaSequence.Topology`: `Cslib.ωSequence` and its product topology (`ωSequence.isOpen_iff`) for open / $\Pi^0_2$ / $\Sigma^0_2$ objectives.
- `Cslib.Foundations.Combinatorics.InfiniteGraphRamsey`: `Cslib.infinite_graph_ramsey` and `Cslib.infinite_pigeonhole_principle` in the Ramsey lower bound (`G4LowerBound.lean`) and finite-memory lower bounds (`PiTwoStepCounter.lean`, `FiniteMemoryLowerBounds.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2406_17482/Defs.lean) | Arenas, histories, plays, strategies, memory structures, product arenas, prefix preorders, quantitative payoffs and objectives |
| [Payoffs.lean](Papers/arxiv_2406_17482/Payoffs.lean) | Table 1 and eqs. (1)–(2) Borel characterizations, openness, step-monotonicity, length-independent monotonicity, integer scaling |
| [OpenAndUniform.lean](Papers/arxiv_2406_17482/OpenAndUniform.lean) | `lem:konig`, `lem:stepCounterCanBeNotWorse`, `lem:encodingTheStep`, `lem:uniformML`, `lem:uniform` |
| [PiTwoStepCounter.lean](Papers/arxiv_2406_17482/PiTwoStepCounter.lean) | `thm:Pi2StepCounter`, `cor:MPTPsup`, `example:nonQuantObj`, `rem:example:nonQuantObj` |
| [AcyclicMemoryless.lean](Papers/arxiv_2406_17482/AcyclicMemoryless.lean) | Acyclic uniform memoryless sufficiency for length-independently monotonic $\Pi^0_2$ objectives, $\overline{\mathsf{TP}}_{=\infty}$, and $\overline{\mathsf{MP}}_{\ge 0}$ |
| [TotalPayoffOneBit.lean](Papers/arxiv_2406_17482/TotalPayoffOneBit.lean) | `lem:TPsafeML`, repaired `lem:TPsupgeHard`, `thm:TPsupge`, Section 6 integer/bounded-denominator $\overline{\mathsf{TP}}_{>0}$ remark |
| [BitIllustration.lean](Papers/arxiv_2406_17482/BitIllustration.lean) | `ex:bitIllustration` (`fig:bitIllustration`), `lem:noSCforTP` ($\overline{\mathsf{TP}}_{\ge 0}$ and $\overline{\mathsf{TP}}_{>0}$) |
| [FiniteMemoryLowerBounds.lean](Papers/arxiv_2406_17482/FiniteMemoryLowerBounds.lean) | `fig:nonUniformPiTwo` non-uniformity remark, cyclic `lem:FMnotSufficient` ($\overline{\mathsf{MP}}_{>0}$, $\overline{\mathsf{MP}}_{\ge 0}$, $\overline{\mathsf{TP}}_{=\infty}$, $\overline{\mathsf{TP}}_{>0}$, $\overline{\mathsf{TP}}_{\ge 0}$) |
| [AcyclicAndInfBranchingLB.lean](Papers/arxiv_2406_17482/AcyclicAndInfBranchingLB.lean) | Acyclic `lem:FMnotSufficient` for $\overline{\mathsf{TP}}_{>0}$ and $\overline{\mathsf{TP}}_{\ge 0}$, `lem:infBranchingLB` (`fig:LB-0a`/`fig:LB-0b`), unguarded `lem:TPsupgeHard` counterexample |
| [G4LowerBound.lean](Papers/arxiv_2406_17482/G4LowerBound.lean) | `lem:sameLengthG4`, `thm:insufficientTPinf`, and joint non-vacuity witnesses for upper bounds |

## Formalized Results

| Paper reference (`main.tex`) | Lean declaration (`Papers.arxiv_2406_17482.*`) |
| :--- | :--- |
| Table 1 Borel characterizations (`main.tex:360-385`, `main.tex:575-580`, `main.tex:750-766`) | `mem_objMPinfGt_iff`, `mem_objTPinfGtNegInf_iff`, `mem_objTPinfGt_iff`, `mem_objTPinfGe_iff`, `mem_objMPsupGe_iff`, `mem_objTPsupInf_iff`, `mem_objTPsupGe_iff`, `mem_objTPsupGe_iff_open`, `prefixPreorder_objTPsupGeOpen_iff` |
| Lemma `lem:infBranchingLB` (`main.tex:250-288, 632-643`, `fig:LB-0a`–`b`) | `infBranching_lowerBound_tp`, `infBranching_lowerBound_mp_tpSupInf` |
| Lemma `lem:sameLengthG4` (`main.tex:645-656`) | `g4_sameLength`, `g4_sameLength_t` |
| Theorem `thm:insufficientTPinf` (`main.tex:335-336, 368`) | `stepCounterFinMem_insufficient_tpInf` |
| Lemma `lem:FMnotSufficient` (`main.tex:337-338, 342, 371, 377`) | `finMem_insufficient_mpSupGe_tpSupInf_tpSupGe` (cyclic, $\overline{\mathsf{MP}}_{>0}$, $\overline{\mathsf{MP}}_{\ge 0}$, $\overline{\mathsf{TP}}_{=\infty}$, $\overline{\mathsf{TP}}_{>0}$, $\overline{\mathsf{TP}}_{\ge 0}$), `finMem_insufficient_tpSupGe_acyclic` (acyclic, $\overline{\mathsf{TP}}_{>0}$, $\overline{\mathsf{TP}}_{\ge 0}$) |
| Lemma `lem:konig` (`main.tex:663-674`) | `konig_open_winning` |
| Lemma `lem:stepCounterCanBeNotWorse` (`main.tex:676-710`) | `stepCounter_locally_not_worse`, `stepCounter_suffices_open_stepMonotonic` |
| Lemma `lem:encodingTheStep` (`main.tex:537`) | `encoding_the_step_memoryless`, `encoding_the_step_finMem` |
| Lemma `lem:uniformML` (`main.tex:719-722`, `[CN06, Lemma 5]`) | `uniform_memoryless_of_prefixIndependent` |
| Lemma `lem:uniform` (`main.tex:726-738`) | `uniform_stepCounter_of_prefixIndependent` |
| Theorem `thm:Pi2StepCounter` (`main.tex:404-451`) | `piTwo_stepCounter_suffices_uniformly` |
| Corollary `cor:MPTPsup` (`main.tex:455-457, 744-767`) | `stepCounter_suffices_uniformly_mpSupGe`, `stepCounter_suffices_uniformly_tpSupInf` |
| Example `example:nonQuantObj` & Remark `rem:example:nonQuantObj` (`main.tex:461-469, 770-844`) | `allColoursInfOften_stepCounter_suffices_uniformly`, `allColoursInfOften_finMem_insufficient`, `allColoursInfOften_stepCounter_insufficient_infBranching` |
| Example `ex:bitIllustration` & Lemma `lem:noSCforTP` (`main.tex:482, 525-548`) | `bitIllustration_oneBit_wins`, `bitIllustration_no_stepCounter_wins`, `stepCounter_insufficient_tpSupGe_acyclic`, `bitIllustrationGt_oneBit_wins`, `bitIllustrationGt_no_stepCounter_wins`, `stepCounter_insufficient_tpSupGt_acyclic` |
| Lemma `lem:TPsafeML` (`main.tex:566-569, 859-883`) | `tpSupGe_safe_memoryless` |
| Lemma `lem:TPsupgeHard` (`main.tex:582-586, 902-1008`) | `tpSupGe_open_stepCounterBit` (with finite-branching hypothesis; see Formalization Notes) |
| Theorem `thm:TPsupge` (`main.tex:554-556, 1010-1044`) | `stepCounterBit_suffices_tpSupGe` |
| Section 6 Non-Uniformity Remark (`main.tex:603-606, 1046-1092`, `fig:nonUniformPiTwo`) | `tpSupGe_not_uniform_stepCounterFinMem` |
| Section 6 Integer / Bounded-Denominator $\overline{\mathsf{TP}}_{>0}$ Remark (`main.tex:608-614`) | `stepCounterBit_suffices_tpSupGt_int`, `stepCounterBit_suffices_tpSupGt_boundedDenom` |
| Joint non-vacuity witness for upper bounds | `witness_upperBounds_acyclic_twoPlayer` |

## Formalization Notes

1. **Implicit finite-branching hypothesis in `lem:TPsupgeHard` (`main.tex:582-586`, `arXiv:2406.17482`)**:
   The statement of `lem:TPsupgeHard` in `main.tex:584` quantifies over an arbitrary arena $\mathcal{A}$ without explicitly writing "finitely branching", whereas the proof (`main.tex:905, 932, 989`) relies on finite branching three times (when invoking `lem:TPsafeML`, taking a $\preceq_{\mathcal{O}_m}$-minimum over histories of fixed length, and invoking `lem:konig`). Without finite branching the statement does not hold: on the infinitely branching arena $\mathcal{A}_1$ (`infBranchingArena1`, `fig:LB-0a`), `Papers.arxiv_2406_17482.tpSupgeHard_counterexample_infBranching` proves that `InfBranch1V.s ∈ infBranchingArena1.WinningRegion objTPsupGe`, yet for every `m ≥ 1` no `StepCounterMemStrategy` with finite auxiliary memory — and in particular no `StepCounterBitStrategy` — wins `objTPsupGeOpen m` from `s`. Adding `hfb : A.IsFinitelyBranching` yields the repaired lemma `Papers.arxiv_2406_17482.tpSupGe_open_stepCounterBit`, and Theorem `thm:TPsupge` (`Papers.arxiv_2406_17482.stepCounterBit_suffices_tpSupGe`) holds verbatim for all finitely branching arenas.

2. **Acyclic vs. cyclic finitely branching arenas for `lem:FMnotSufficient` (`main.tex:337-338`, `arXiv:2406.17482`)**:
   Table 1 (`main.tex:371, 377`) states `lem:FMnotSufficient` over finitely branching arenas, while the overview bullet in Section 1 (`main.tex:337-338`) states that finite-memory strategies do not suffice for $\overline{\mathsf{MP}}_{\ge 0}$ and $\overline{\mathsf{TP}}_{=\infty}$ *"even over acyclic finitely branching arenas"*. Over *acyclic* finitely branching arenas, memoryless (hence finite-memory) strategies actually **do** suffice uniformly for both $\overline{\mathsf{TP}}_{=\infty}$ and $\overline{\mathsf{MP}}_{\ge 0}$: this is proved unconditionally in `Papers.arxiv_2406_17482.memoryless_suffices_uniformly_tpSupInf_of_acyclic` and `Papers.arxiv_2406_17482.memoryless_suffices_uniformly_mpSupGe_of_acyclic` via `Papers.arxiv_2406_17482.piTwo_lengthIndep_memoryless_suffices_acyclic`, because both objectives decompose as prefix-independent countable intersections of open *length-independently* monotonic sub-objectives (`objTPsupInfOpenOne` and `objMPsupGeOpenWeighted`). Over general (cyclic) finitely branching arenas with weights in $\{-1, 0, 1\}$, finite-memory strategies indeed fail for $\overline{\mathsf{MP}}_{>0}$, $\overline{\mathsf{MP}}_{\ge 0}$, $\overline{\mathsf{TP}}_{=\infty}$, $\overline{\mathsf{TP}}_{>0}$, and $\overline{\mathsf{TP}}_{\ge 0}$ (`Papers.arxiv_2406_17482.finMem_insufficient_mpSupGe_tpSupInf_tpSupGe`). For the non-prefix-independent objectives $\overline{\mathsf{TP}}_{>0}$ and $\overline{\mathsf{TP}}_{\ge 0}$, finite-memory strategies do not suffice even over acyclic finitely branching arenas with weights in $\{-1, 0, 1\}$ (`Papers.arxiv_2406_17482.finMem_insufficient_tpSupGe_acyclic`).

3. **Staged source layout (`main.tex:388-395`, `arXiv:2406_17482`)**:
   In the staged `main.tex`, Sections 2–4 (`sec:prelim`, `sec:lowerBounds`, `sec:openClosed`) contain only section headings, while all definitions, theorem statements, figures, and full proofs appear across Section 1, Table 1, Sections 5–6, and Appendices A–E. All results listed in Table 1 and proved in Sections 5–6 and Appendices A–E are formalized in full, along with the strict-inequality clauses ($\overline{\mathsf{MP}}_{>0}$, $\overline{\mathsf{TP}}_{>0}$) of `lem:FMnotSufficient` and `lem:noSCforTP`.
