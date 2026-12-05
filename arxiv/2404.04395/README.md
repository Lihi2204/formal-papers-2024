# A Critique of Du's "A Polynomial-Time Algorithm for 3-SAT" (`arXiv:2404.04395`)

Lean 4 (`v4.36.0`) formalization of Yumeng He, Matan Kotler-Berkowitz, Harry Liuson, and Zeyu Nie,
*"A Critique of Du's 'A Polynomial-Time Algorithm for 3-SAT'"* (`arXiv:2404.04395`), verified
under standard Lean axioms on canonical propositional CNF and complexity carriers from
`CslibFrontier`.

## Source & Attribution

- **Title**: *A Critique of Du's "A Polynomial-Time Algorithm for 3-SAT*
- **Author(s)**: Yumeng He, Matan Kotler-Berkowitz, Harry Liuson, Zeyu Nie
- **Copyright**: Copyright © 2024 Yumeng He, Matan Kotler-Berkowitz, Harry Liuson, Zeyu Nie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04395 (`arXiv:2404.04395`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Overview

All declarations live inside `namespace Papers.arxiv_2404_04395` and reuse upstream
`Cslib.Logic.PL` (`Literal`, `Clause`, `CNF`, `CNF.Satisfiable`) and `Cslib.Complexity`
(`ThreeSAT`, `TwoSAT`, `P`, `NP`, `NPComplete`, `encCNF`) directly:

- **`Papers/arxiv_2404_04395/Defs.lean`** (Sections 2 & 3.1, `main.tex:103-152`):
  - `IsKCNF`, `IsThreeCNF`, `prelimExampleCNF_isThreeCNF_and_satisfiable`, `ThreeSAT`,
    `threeSAT_npComplete`, and `p_eq_np_of_threeSAT_mem_P` (`main.tex:104-109`).
  - Definitions 1–6: `CheckingTree`, `prefixCheckingTree` ($T^{(k)}$), `IsLongPath`,
    `IsDirectContradictionPair`,
    `IsIndirectContradictionPair`,
    `IsContradictionPair`, `StandardCheckingTree`, and
    `destroyTree` ($D(T, S)$) (`main.tex:118-146`).
  - `exists_isLongPath_iff_satisfiable`: long paths correspond exactly to satisfying truth
    assignments (`main.tex:135`).
  - `isContradictionPair_append_singleton_of_forall_destroyTree_unsat` (`main.tex:147`) and
    `StandardCheckingTree.not_satisfiable_iff_exists_layers_subset_contraPairs` /
    `StandardCheckingTree.not_satisfiable_iff_forall_units_mem_contraPairs` (`main.tex:151`).
- **`Papers/arxiv_2404_04395/Algorithm1.lean`** (Section 3.2, `main.tex:153-162`):
  - `layers12` ($\ell_2$), `layers3` ($\ell_3$), and `mem_layers12_destroyTree_iff_deleted`
    (`main.tex:154-155`).
  - `usefulUnits` ($U_x$), computed via `Cslib.Complexity.TwoSAT.solve`, with `twoSAT_mem_P`,
    `mem_usefulUnits_iff_twoSAT`, `mem_usefulUnits_iff_satisfiable`, and
    `mem_usefulUnits_iff_isLongPath` (`main.tex:156`).
  - `AreStep3Compatible`, `alg1Step3`, `alg1Step3Seq`, and schedule-order monotonicity
    `alg1Step3Seq_subset_alg1Step3` (`main.tex:158-161`).
  - Step 7 deletion `HasZeroUsefulUnitLayer`, `alg1PruneWith`, `alg1Prune`,
    `alg1AcceptsDestroyed`, and executable candidate decider `duStepDecide` (`main.tex:190-191`).
- **`Papers/arxiv_2404_04395/Counterexample.lean`** (Sections 4 & 5, `main.tex:163-215`):
  - General Section 4 schema: `section4Tree`, `section4_destroyed_shape` (`main.tex:180-187`),
    `section4_usefulUnits_exact` (`main.tex:189`),
    `section4_alg1_falsely_rejects_destroyedTree` (`main.tex:189-192`), and
    `section4_contradiction_pairs_block_added_clause` (`main.tex:173-193`).
  - Explicit infinite family: `counterexampleTree`, `counterexampleCNF`, joint hypothesis
    non-vacuity `counterexampleTree_satisfies_section4_hypotheses`,
    `counterexampleCNF_mem_threeSAT`, `duStepDecide_counterexampleCNF_eq_false`,
    `infinite_satisfiable_threeSAT_rejected`, and `duStepDecide_not_decides_threeSAT`
    (`main.tex:95, 99, 195, 214`).
- **`Papers/arxiv_2404_04395.lean`**: Top-level public re-export umbrella.
