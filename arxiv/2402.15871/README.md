# Regular Resolution Effectively Simulates Resolution (`arXiv:2402.15871`)

Complete Lean 4 formalization of Sam Buss and Emre Yolcu, *"Regular resolution effectively simulates resolution"* (`arXiv:2402.15871`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Regular resolution effectively simulates resolution*
- **Author(s)**: Sam Buss, Emre Yolcu
- **Copyright**: Copyright © 2024 Sam Buss, Emre Yolcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15871 (`arXiv:2402.15871`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2402_15871` and are re-exported by `Papers/arxiv_2402_15871.lean`.

| Module | Contents |
| :--- | :--- |
| `Resolution.lean` | Resolution rule, DAG derivations and refutations, directed paths, derivation height, regularity, soundness, and pruning (Section 2). |
| `Completeness.lean` | Completeness of regular and general resolution via Davis–Putnam variable elimination (Section 2). |
| `EffectiveSimulation.lean` | The transformation `bussYolcuFormula`, equisatisfiability, and quantitative DAG translation (Section 3, Theorem 3.1). |
| `SpoiledGT.lean` | Tripartite vertex-disjoint spoiled ordering principle `spoiledGT q` and its cubic-size general resolution refutation via Stålmarck's method. |
| `RegularSeparation.lean` | Unconditional `2^M` lower bound for regular resolution refutations of `spoiledGT (4 * M ^ 2 + 1)`. |
| `ProofSystems.lean` | Cook–Reckhow proof systems `resolutionProofSystem` and `regularResolutionProofSystem`, Definition 1.1, Remark 1.2, Question 3.2, and Theorem 3.1. |
| `Substitutions.lean` | Substitutions on literals, clauses, and CNFs, Definition 4.1, and Corollary 4.2. |
| `SubstitutionClosure.lean` | P-closure of general resolution under substitutions and poly-time `bussYolcuFiniteSubst`. |
| `Automatability.lean` | Definition 4.3, Proposition 4.4, Corollary 4.5, `projectBussYolcuProof`, Corollary 4.6, and concrete non-vacuity witnesses. |

## Mapping to the Paper

Every definition, remark, theorem, proposition, corollary, and open question in `main.tex` is formalized 1-to-1:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2402_15871`) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`def:effective-simulation`) | `EffectivelySimulates` | `ProofSystems.lean` |
| Remark 1.2 (strict effective simulation) | `StrictlyEffectivelySimulates` | `ProofSystems.lean` |
| Definition 2.1 (`def:resolution-rule`) | `IsResolvent` | `Resolution.lean` |
| Definition 2.2 (`def:resolution-derivation`) | `IsResDerivation`, `IsResRefutation` | `Resolution.lean` |
| Remark 2.3 (`rem:resolution-graph`) | `StepEdge`, `StepPath`, `nodeHeight`, `derivationHeight` | `Resolution.lean` |
| Definition 2.4 (regular resolution) | `IsRegular`, `IsRegularResRefutation` | `Resolution.lean` |
| Soundness & completeness (Section 2) | `IsResRefutation.not_satisfiable`, `exists_regular_refutation_iff_not_satisfiable`, `exists_refutation_iff_not_satisfiable` | `Resolution.lean`, `Completeness.lean` |
| Theorem 3.1 (`thm:regular-effectively-general`, combinatorial bound) | `bussYolcuFormula`, `satisfiable_bussYolcuFormula_iff`, `exists_regular_refutation_bussYolcuFormula`, `theorem_3_1` | `EffectiveSimulation.lean` |
| Theorem 3.1 (`thm:regular-effectively-general`, proof-system form) | `computableInPolyTime_bussYolcuFormula`, `regularResolution_effectivelySimulates_resolution` | `ProofSystems.lean` |
| Question 3.2 (`qn:regular-strictly-effectively-general`) | `RegularStrictlyEffectivelySimulatesResolution` | `ProofSystems.lean` |
| Substitutions (Section 4.1) | `SubstVal`, `Subst`, `applySubstLit`, `applySubstClause`, `applySubstCNF`, `not_satisfiable_applySubstCNF` | `Substitutions.lean` |
| Definition 4.1 (`def:closure-under-substitutions`) | `ClosedUnderSubstitutions`, `PClosedUnderSubstitutions` | `Substitutions.lean` |
| Exponential separation (for Corollary 4.2) | `spoiledGT`, `exists_refutation_spoiledGT`, `regular_refutation_spoiledGT_lower_bound` | `SpoiledGT.lean`, `RegularSeparation.lean` |
| Corollary 4.2 (`cor:regular-under-substitutions`) | `not_closedUnderSubstitutions_regularResolution` | `Substitutions.lean` |
| Resolution p-closure under substitutions (Section 4.1 & 4.2) | `pClosedUnderSubstitutions_resolution`, `projectBussYolcuProof` | `SubstitutionClosure.lean`, `Automatability.lean` |
| Definition 4.3 (`def:automatability`) | `AutomatesVia`, `Automatable`, `WeaklyAutomatable` | `Automatability.lean` |
| Proposition 4.4 (`prop:effective-simulations-reduce-weak-automatability`) | `WeaklyAutomatable.of_effectivelySimulates` | `Automatability.lean` |
| Corollary 4.5 (`cor:regular-weak-automatability`) | `resolution_weaklyAutomatable_of_regularResolution` | `Automatability.lean` |
| Corollary 4.6 (`cor:regular-automatability`) | `resolution_automatable_of_regularResolution` | `Automatability.lean` |
| Non-vacuity witnesses | `witness_sampleUnsatCNF`, `witness_spoiledGT_nonvacuous` | `Automatability.lean` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Logic.PL.{Literal, Clause, CNF}`, `Cslib.Complexity.ProofSystem`, `Turing.MultiTapeTM`.
- **`CslibFrontier`**: `CslibFrontier.Computability.Complexity.ProofSystem`, `CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime` (`UNSAT`, `encCNF`, `cnfDecoder`, `SAT.computableInPolyTime_distinctVars`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile` (`exists_partial_iterateWhile`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked` (`Universal.runWord`), and polynomial-time list/option/arithmetic combinators.
- **`Mathlib`**: finite sets, lists, polynomials, and algebraic tactics.
