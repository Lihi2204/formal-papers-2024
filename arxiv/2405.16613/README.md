# Formalization of *RA: A machine based rational agent, Part 2, Preliminary test*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. Pantelis, *RA: A machine based rational agent, Part 2, Preliminary test* (`arXiv:2405.16613v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. All declarations live under `namespace Papers.arxiv_2405_16613` and are re-exported by [Papers/arxiv_2405_16613.lean](Papers/arxiv_2405_16613/).

## Source & Attribution

- **Title**: *RA: A machine based rational agent, Part 2, Preliminary test*
- **Author(s)**: G. Pantelis
- **Copyright**: Copyright © 2024 G. Pantelis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16613 (`arXiv:2405.16613v1`, May 26, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The paper formulates bounded-machine natural-number arithmetic (`{0, ..., mnat}` with `1 ≤ mnat`) inside the Program Execution Calculus for Reasoning (PECR), encodes Inference Execution Programs (IEPs) as integer matrices decomposed into binary variable-binding templates for structural equivalence, derives Peano Axiom 7 (`x * 0 = 0`) from the remaining axioms in Appendix A1, and records the machine-generated theory of Appendix A2 consisting of 28 axioms, 79 theorems (with complete PECR derivations), and 8 underivable IEPs.

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2405_16613/Defs.lean) | Sections 2–4 (Tables 2–4, bounded semantics, disjunctions, substitution, PECR calculus) | `ApName`, `ArithConst`, `Term`, `Atom`, `Conclusion`, `IEP`, `Atom.Holds`, `Program.Holds`, `IEP.Valid`, `IEP.ValidForAllMachines`, `Derives` |
| [Soundness.lean](Papers/arxiv_2405_16613/Soundness.lean) | Sections 4 & Appendix A2 meta-theory | `derives_sound`, `Derives.applyDerived`, `Derives.dcr2_le`, `Derives.dcr2_trich` |
| [Rules.lean](Papers/arxiv_2405_16613/Rules.lean) | Section 5 (`Nat 1a`–`Nat 9c`, `Ord 1`–`Ord 8`) & Appendix A1 (`Peano` Axiom 7) | `nat1a`–`nat9c`, `ord1`–`ord8`, `ord4_valid_iff`, `bounded_add_not_closed`, `bounded_mult_not_closed`, `nat6bPrinted_not_valid`, `nat6bRepaired_valid`, `PeanoAxiomsWithout7`, `peano_axiom7_derived`, `natPeanoModel` |
| [Matrices.lean](Papers/arxiv_2405_16613/Matrices.lean) | Sections 6–7 (matrix encoding, binary template decomposition, structural equivalence) | `programMatrix`, `ioMatrix`, `isolatedMatrix`, `binaryMatrix`, `sum_isolatedMatrix_eq`, `StructEquiv`, `structEquiv_of_labelMap`, `same_partition_of_structEquiv`, Section 7 equivalences (`nat2a_structEquiv_nat5a`, `nat4b_not_structEquiv_nat6bRepaired`, etc.) |
| [Axioms.lean](Papers/arxiv_2405_16613/Axioms.lean) | Appendix A2 (all 28 axioms & `Cslib` inference system) | `ax1`–`ax99`, `natAxiomsList`, `natAxiomsList_length`, `natAxioms_valid`, `PecrNatSystem`, `instInferenceSystemPecrNat`, `pecrNat_sound`, `pecrNat_derivableIn_sound` |
| [Underivables.lean](Papers/arxiv_2405_16613/Underivables.lean) | Appendix A2 underivable IEPs (`UD 8`–`UD 113`) | `ud8`–`ud113`, `ud8_valid`–`ud113_valid`, `ud8_not_derivable` |
| [CoreTheorems.lean](Papers/arxiv_2405_16613/CoreTheorems.lean) | Appendix A2 Theorems 2–59 (40 theorems) & Section 9 `Nat 1c` | `thm2`–`thm59`, `thm2_derives`–`thm59_derives`, `nat1c_derives`, `coreTheoremsList`, `coreTheorems_derives`, `coreTheorems_valid` |
| [ArithTheorems.lean](Papers/arxiv_2405_16613/ArithTheorems.lean) | Appendix A2 Theorems 60–115 (39 theorems), Section 9 highlights & full 79-theorem suite | `thm60`–`thm115`, `thm60_derives`–`thm115_derives`, `natTheoremsList`, `natTheoremsList_length`, `appendixA2_counts`, `natTheorems_derives`, `natTheorems_derivableIn`, `natTheorems_valid`, `thm74_premise_nonvacuous`, `thm76_premise_nonvacuous`, `thm92_premise_nonvacuous`, `thm111_premise_nonvacuous` |

### Upstream Library Reuse

- `Mathlib.LinearAlgebra.Matrix.Defs` (`Matrix`) for Section 6–7 IEP matrices, isolated label matrices, and binary template decompositions in [Matrices.lean](Papers/arxiv_2405_16613/Matrices.lean).
- `Cslib.Foundations.Logic.InferenceSystem.Defs` (`Cslib.Logic.InferenceSystem` and `Cslib.Logic.InferenceSystem.DerivableIn`) for packaging the Appendix A2 PECR calculus `PecrNatSystem` in [Axioms.lean](Papers/arxiv_2405_16613/Axioms.lean) and proving all 79 theorems derivable in [ArithTheorems.lean](Papers/arxiv_2405_16613/ArithTheorems.lean).

### Scope & Representation Notes

- **Standing machine bound**: `Ord 4` / Axiom 30 (`⊢ lt [0 1] []`) holds if and only if `1 ≤ mnat` (`ord4_valid_iff`), so `IEP.ValidForAllMachines` quantifies over all `mnat : ℕ` with `1 ≤ mnat`, ensuring both constants `0` and `1` reside in `{0, ..., mnat}`.
- **Incomplete or unrendered table entries in the source text**: In the extracted text of `arXiv:2405.16613v1` (Section 5 and Appendix A2), several table lines are omitted or rendered only as images (specifically the final premise lines of `Nat 3c` and `Nat 9c` in Section 5, the conclusion lines of Axioms 48, 50, 51, 72, 84, and 90, the header of Theorem 60 which appears verbatim in Section 9, the merged header of `UD 89`, the conclusion line of `UD 113`, and both premise and conclusion of `UD 114` in Appendix A2). Every axiom and all 79 theorem statements are uniquely determined by Sections 5 and 9 and by their explicit proof citations in Appendix A2. All 7 readable underivable IEPs (`UD 8, 37, 87, 89, 101, 104, 113`) are formalized in [Underivables.lean](Papers/arxiv_2405_16613/Underivables.lean), including a syntactic independence proof that `UD 8` (`typen [mnat] []`) is unprovable from the 28 axioms (`ud8_not_derivable`), while `UD 114` is counted in `appendixA2_counts` (`28 + 79 + 8 = 115`) without fabricating its missing text.

## Formalization Notes

- **Section 5 rule `Nat 6b` and Section 7 structural equivalence (`arXiv:2405.16613v1`, Sections 5 and 7)**:
  In Section 5, `Nat 6b` is printed as `mult [0 a] [b] ⊢ eqn [b a] []` (`Papers.arxiv_2405_16613.nat6bPrinted`). Under the standing machine semantics (`1 ≤ mnat`, inhabited by `Papers.arxiv_2405_16613.nat6bPrinted_premise_nonvacuous`), this rule does not hold on any machine with `1 ≤ mnat` (witnessed by `a = 1, b = 0`; disproved under standard Lean axioms by `Papers.arxiv_2405_16613.nat6bPrinted_not_valid` and `Papers.arxiv_2405_16613.nat6bPrinted_not_validForAllMachines`). Replacing the conclusion with `eqn [b 0] []` (`Papers.arxiv_2405_16613.nat6bRepaired`), matching Appendix A1 Peano Axiom 7 and Appendix A2 Axiom 24 (`ax24`), yields a rule valid on every machine (`Papers.arxiv_2405_16613.nat6bRepaired_valid`).
  As a consequence for Section 7, the printed rule `Nat 6b` is structurally equivalent to `Nat 4b` (`Papers.arxiv_2405_16613.nat4b_structEquiv_nat6bPrinted`), whereas the repaired rule `Nat 6b` binds the constant `0` in its conclusion and is not structurally equivalent to `Nat 4b` (`Papers.arxiv_2405_16613.nat4b_not_structEquiv_nat6bRepaired`).
