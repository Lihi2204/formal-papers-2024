# Imposing Rules in Process Discovery: an Inductive Mining Approach (`arXiv:2408.17326`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, cut-pruning characterizations, strict-IMr
behavioral guarantees, and worked examples of Ali Norouzifar, Marcus Dees, and Wil van der Aalst,
*Imposing Rules in Process Discovery: an Inductive Mining Approach* (`arXiv:2408.17326`).

All definitions, theorems, and examples are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.
The formalization covers the mathematical content of Sections 4, 5, and 7 (Definitions 1–4,
all 112 cells of Tables 1 and 2, cut-pruning soundness and completeness, all eight behavioral
guarantees of strict IMr, and every worked example); Section 6 consists of empirical process-mining
evaluations and plots on synthetic and UWV event logs and is outside the theorem scope.

## Source & Attribution

- **Title**: *Imposing Rules in Process Discovery: an Inductive Mining Approach*
- **Author(s)**: Ali Norouzifar, Marcus Dees, Wil van der Aalst
- **Copyright**: Copyright © 2024 Ali Norouzifar, Marcus Dees, Wil van der Aalst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17326 (`arXiv:2408.17326v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2408_17326` and are re-exported by
[`Papers/arxiv_2408_17326.lean`](Papers/arxiv_2408_17326/). Core mathematical carriers reuse
Mathlib (`Mathlib.Computability.Language`, `Mathlib.Combinatorics.Digraph.Basic`,
`Mathlib.Data.Finset.Basic`, `Mathlib.Data.Multiset.Basic`) and Cslib
(`Cslib.Computability.Languages.Language`).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2408_17326/Defs.lean) | Traces, event logs (`Multiset (List α)`), trace interleaving (`IsInterleaving`) and shuffle languages (`shuffleLang`), process trees (`ProcessTree`) with `Language α` semantics, exact-alphabet tree families (`treesOver`), and directly-follows graphs (`DirectlyFollowsGraph`, `dfg`). |
| [`Rules.lean`](Papers/arxiv_2408_17326/Rules.lean) | Binary cuts (`BinaryCut`), cut-induced tree families (`treesOfCut`), the eight Declare templates (`DeclareRule`) and trace satisfaction (`DeclareRule.Satisfies`), semantic cut violation (`CutViolates`), the 112-cell rejection table (`CutTableRejects`, computable `cutTableRejectsBool`), and rule-based pruning (`pruneCuts`, `pruneCutsWithFallback`). |
| [`CutPruning.lean`](Papers/arxiv_2408_17326/CutPruning.lean) | Individual soundness theorems for every Section 5.2 bullet, exact `iff` characterizations for all eight rule templates covering all 112 cells of Tables 1 and 2, and the master soundness-and-completeness theorems (`cutViolates_iff_cutTableRejects`, `pruneCuts_eq_tablePruneCuts`). |
| [`StrictGuarantees.lean`](Papers/arxiv_2408_17326/StrictGuarantees.lean) | Base cases (`BaseCaseTree`, `NonLoopingBaseCase`, `MandatoryBaseCase`), strict-IMr trees (`StrictIMrTreeWith`, `StrictIMrTree`), modal possibility predicates (`ExistencePossible`, `ResponsePossible`, `PrecedencePossible`), and proofs of all eight Section 7 behavioral guarantees. |
| [`Examples.lean`](Papers/arxiv_2408_17326/Examples.lean) | Formal proofs of the Section 4 process-tree examples, Section 5.1 trace/cut violation examples, Section 7 open-challenge examples (`L₁/R₁`, `L₂/R₂`, `L₅/R₃`), and a five-activity joint non-vacuity witness (`FiveAct.strictIMr_joint_nonvacuity`). |

## Source-to-Lean Correspondence

Line numbers refer to `main.tex` (`arXiv:2408.17326`). All Lean
identifiers below live inside `namespace Papers.arxiv_2408_17326`.

### Preliminaries and Definitions (Sections 4 & 5.1)

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def. 1: Event log & traces (L149–153) | `Trace`, `EventLog` |
| Def. 2: Process tree, operators, $\mathcal{M}_\Sigma$ (L156–165) | `Operator`, `ProcessTree`, `ProcessTree.binary`, `ProcessTree.activities`, `ProcessTree.treesOver` |
| Process-tree language $\phi$ (L167–174) | `IsInterleaving`, `shuffleLang`, `ProcessTree.language`, `ProcessTree.language_tau`, `ProcessTree.language_leaf`, `ProcessTree.language_binary_{seq,xor,par,loop}` |
| Directly-follows graph $\mathcal{G}(L)$ (L178–179) | `DirectlyFollowsGraph`, `dfg`, `dfg_adj_iff`, `dfg_adj_mem_activities` |
| Def. 3: Binary cut $(\oplus, \Sigma_1, \Sigma_2)$ (L187–189) | `BinaryCut`, `BinaryCut.alphabet`, `BinaryCut.IsCutOf`, `BinaryCut.IsNonTrivial` |
| Eight Declare templates & $\sigma \models r$ (L239–250) | `DeclareRule`, `DeclareRule.activities`, `DeclareRule.DistinctParams`, `DeclareRule.Satisfies`, `DeclareRule.LogSatisfies` |
| Def. 4: Constraint violation $c \nvDash r$ and $\mathcal{M}_c$ (L253–255) | `BinaryCut.treesOfCut`, `CutViolates`, `cutViolates_iff` |
| Candidate cut pruning & fallback (L261–262) | `CutTableRejects`, `cutTableRejectsBool`, `cutTableRejectsBool_eq_true_iff`, `pruneCuts`, `pruneCutsWithFallback` |

### Cut Pruning Soundness and Completeness (Section 5.2, Tables 1 & 2)

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Table 1 row 1 & `at-most(a)` bullet (L266–280) | `cutViolates_atMost_of_loop`, `cutViolates_atMost_iff` |
| Table 1 row 2 & `existence(a)` bullets (L281, L317–322) | `cutViolates_existence_of_xor`, `cutViolates_existence_of_loop_right`, `cutViolates_existence_iff` |
| Table 2 row 1 & `response(a, b)` bullets (L295, L307, L326–333) | `cutViolates_response_of_{xor,par,loop,seq}`, `cutViolates_response_iff` |
| Table 2 row 2 & `precedence(a, b)` bullets (L296, L308, L336–343) | `cutViolates_precedence_of_{xor,par,loop,seq}`, `cutViolates_precedence_iff` |
| Table 2 row 3 & `co-existence(a, b)` bullets (L297, L309, L346–351) | `cutViolates_coExistence_of_{xor,loop}`, `cutViolates_coExistence_iff` |
| Table 2 row 4 & `not-co-existence(a, b)` bullets (L298, L310, L354–360) | `cutViolates_notCoExistence_of_{par,loop,seq}`, `cutViolates_notCoExistence_iff` |
| Table 2 row 5 & `not-succession(a, b)` bullets (L299, L311, L363–369) | `cutViolates_notSuccession_of_{par,loop,seq}`, `cutViolates_notSuccession_iff` |
| Table 2 row 6 & `responded-existence(a, b)` bullets (L300, L312, L372–377) | `cutViolates_respondedExistence_of_{xor,loop}`, `cutViolates_respondedExistence_iff` |
| Master equivalence for Tables 1 & 2 (112 cells) and pruning (L261–377) | `cutViolates_iff_cutTableRejects`, `pruneCuts_eq_tablePruneCuts` |

### Strict IMr Behavioral Guarantees (Section 7, Open Challenges)

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Strict-IMr tree model (L538) | `BaseCaseTree`, `NonLoopingBaseCase`, `MandatoryBaseCase`, `StrictIMrTreeWith`, `StrictIMrTree` |
| Guarantee 1: `at-most(a)` (L538) | `strictIMr_atMost`, `strictIMr_atMost_of_nonLooping` |
| Guarantee 2: `existence(a)` (L539) | `ExistencePossible`, `strictIMr_existence_possible`, `strictIMr_existence_mandatory` |
| Guarantee 3: `response(a, b)` (L540) | `ResponsePossible`, `strictIMr_response_possible` |
| Guarantee 4: `precedence(a, b)` (L541) | `PrecedencePossible`, `strictIMr_precedence_possible` |
| Guarantee 5: `co-existence(a, b)` (L542) | `strictIMr_coExistence_possible` |
| Guarantee 6: `not-co-existence(a, b)` (L543) | `strictIMr_notCoExistence` |
| Guarantee 7: `not-succession(a, b)` (L544) | `strictIMr_notSuccession` |
| Guarantee 8: `responded-existence(a, b)` (L545) | `strictIMr_respondedExistence_possible` |

### Worked Examples and Joint Non-Vacuity Witness (Sections 4, 5.1 & 7)

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Binary operator language examples (L170–173) | `example_seq_language`, `example_xor_language`, `example_par_language`, `example_loop_traces` |
| Complex process tree `×(→(a,b), ∧(×(c,τ), d))` (L176) | `example_complex_tree_language` |
| Trace violation `⟨a, b, a, c⟩ ⊭ response(a, b)` (L250) | `example_response_trace_violation` |
| Cut violation `(→, {b}, {a}) ⊭ response(a, b)` (L258) | `example_response_cut_violation` |
| Open challenge `L₁`, `R₁`, six cuts, pruning & fallback (L525–534) | `FiveAct.example_L1_satisfies_R1`, `FiveAct.example_L1_dfg_edges`, `FiveAct.example_L1_zeroDeviationSeqCuts_iff`, `FiveAct.example_L1_pruneCuts_empty`, `FiveAct.example_L1_fallback` |
| Open challenge `L₂`, `R₂`, loop-cut & inner-cut rejection (L536) | `FiveAct.example_L2_satisfies_R2`, `FiveAct.example_L2_outer_cut_allowed`, `FiveAct.example_L2_inner_cut_violates`, `FiveAct.example_L2_unpruned_model_violates` |
| Open challenge `L₅`, `R₃`, `M₅`, trace violation & Guarantee 4 (L538–541) | `FiveAct.example_L5_satisfies_R3`, `FiveAct.example_L5_strictIMr`, `FiveAct.example_L5_trace_violates`, `FiveAct.example_L5_precedencePossible` |
| Joint non-vacuity witness across all eight guarantees | `FiveAct.strictIMr_joint_nonvacuity` |

## Modeling Conventions

- **Exact activity alphabet for $\mathcal{M}_\Sigma$:** Following standard inductive-mining semantics,
  `ProcessTree.treesOver S` consists of process trees whose exact set of occurring activities equals
  `S` (`M.activities = S`). Every process tree has finite `activities`, so binary cuts carry finite
  disjoint `Finset α` partitions (`left` and `right`), guaranteeing nonemptiness of `treesOfCut c`
  without extra finiteness side conditions.
- **Distinct parameters for binary Declare templates:** Following the standard Declare semantics
  for two-activity constraints, `DeclareRule.DistinctParams` requires `a ≠ b` for the six binary
  templates (`response`, `precedence`, `co-existence`, `not-co-existence`, `not-succession`,
  `responded-existence`), under which all 112 cells of Tables 1 and 2 are both sound and complete
  (`cutViolates_iff_cutTableRejects`).
- **Base cases in strict IMr:** `BaseCaseTree` models the five standard single-activity and silent
  base cases of inductive mining (`τ`, `a`, `×(a, τ)`, `↺(a, τ)`, `×(↺(a, τ), τ)`). For `at-most(a)`
  (Guarantee 1), `strictIMr_atMost` requires each base case itself to satisfy `at-most(a)` (with
  corollary `strictIMr_atMost_of_nonLooping` for `NonLoopingBaseCase`); for `existence(a)`
  (Guarantee 2), `strictIMr_existence_possible` holds for all `BaseCaseTree` leaves while
  `strictIMr_existence_mandatory` strengthens this to mandatory occurrence under `MandatoryBaseCase`.
