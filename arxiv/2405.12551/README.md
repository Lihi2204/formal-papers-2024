# RA: A Machine Based Rational Agent, Part 1 (`arXiv:2405.12551`)

Lean 4 formalization of the formal definitions, soundness criteria, partition-state dynamics, and
dependency-tracing algorithm from G. Pantelis, *"RA: A machine based rational agent, Part 1"*
(`arXiv:2405.12551`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *RA: A machine based rational agent, Part 1*
- **Author(s)**: G. Pantelis
- **Copyright**: Copyright © 2024 G. Pantelis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12551 (`arXiv:2405.12551`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Notes

The source preprint (`paper.md`) presents the Rational Agent (RA)
architecture in prose and pseudocode without numbered theorem environments, deferring lower-level
PECR syntactic definitions to the companion paper [1] (`arXiv:2403.14880`). This formalization
instantiates PECR atomic programs concretely as deterministic partial state transitions with
explicit input/output variable lists and dataflow locality (`AtomicProgram`), and proves all
mathematical properties, algorithmic correctness claims, and state-transition invariants stated
across Sections 2–5 in `namespace Papers.arxiv_2405_12551`.

In Section 5 (`paper.md:146-155`), the `unique[conclst[c tcl[b[i]]]]` operation is formalized via
first-occurrence-preserving deduplication (`List.eraseDups`), which ensures the exact list-equality
termination condition `if b = c exit` always converges on finite label sets. By contrast,
right-to-left deduplication (`List.dedup`) oscillates on a 2-cycle and never reaches `b = c`
(`rightDedupStep_oscillates_twoCycle`).

## Module Structure & Source Correspondence

| Source section (`paper.md`) | Lean module | Main definitions & theorems |
| :--- | :--- | :--- |
| Section 2 (`49–64`): APs, programs `p = [p[1] ... p[n]]`, `pil[p]`, PEs (`ext[p]`), EPs, IPEs (`iexp[p]`), IEPs | `Programs.lean` | `AtomicProgram`, `Program`, `execProgram`, `primaryInputList`, `execProgram_congr_on_primaryInputList`, `primaryInputList_append_singleton_eq_iff`, `IsProgramExtension`, `IsIrreducibleExtension`, `ExtendedProgram`, `ExtendedProgram.IsIEP`, `exists_irreducible_sublist` |
| Section 3 (`92–96`): Binary I/O binding matrix templates and structural equivalence | `Programs.lean` | `programVars`, `IOBindingTemplate`, `ioBindingTemplate`, `StructurallyEquiv`, `structurallyEquiv_equivalence`, `ioBindingTemplate_renameProgram` |
| Section 4 (`102–124`): Experimental soundness checking, superfluous-premise elimination, falsity soundness `type[p false]` & PE reduction | `Programs.lean` | `PassesSoundnessSample`, `not_isSoundPE_of_fails_sample`, `passesSoundnessSample_anti`, `findIrreducibleSublist`, `findIrreducibleSublist_spec`, `IsSoundFalsity`, `not_isSoundFalsity_iff`, `bottomAP`, `isSoundFalsity_iff_isProgramExtension_bottomAP` |
| Section 5 (`136–159`): Theorem connection lists `tcl[k]`, dependency-tracing fixpoint loop, proof independence, acyclicity, mutual dependence, single-entry update | `DependencyTrace.lean` | `traceStep`, `traceLoop`, `traceDeps`, `traceLoop_fixpoint`, `mem_traceDeps_iff`, `mem_traceDeps_iff_mem_dfs_visited`, `IsIndependent`, `isIndependent_iff_not_transGen`, `forall_isIndependent_iff_acyclic`, `forall_isIndependent_iff_terminating`, `forall_isIndependent_iff_exists_topologicalOrder`, `forall_isIndependent_iff_topologicalSort`, `not_isIndependent_of_mutual_dep`, `isIndependent_update_iff`, `acyclic_update_iff`, `rightDedupStep_oscillates_twoCycle` |
| Sections 2–5 (`66–71, 82–90, 124, 132–140, 159`): Partitions `s = [ax, th, ud]`, complete/incomplete states, finite state count, Action 1–3 transitions, soundness propagation | `Partitions.lean` | `IEPRole`, `IEPPartition`, `IEPPartition.IsComplete`, `IEPPartition.IsIncomplete`, `card_partitions_on` (`3^|U|`), `card_complete_partitions_on` (`2^|U|`), `ProofPartition`, `ProofPartition.exists_normal_dep_of_tcl_ne_nil`, `ProofPartition.exists_axiom_dep_of_all_th_nonempty`, `ProofPartition.sound_of_independent`, `ProofPartition.addConjecture`, `ProofPartition.recordProof`, `ProofPartition.isIndependentPartition_recordProof_iff`, `ProofPartition.ax_ssubset_recordProof_of_relabel_axiom`, `ProofPartition.discardInvalid`, `ProofPartition.discardInvalid_ax_subset`, `ProofPartition.sound_discardInvalid` |
| Sections 2–5 (`33–35, 108, 124, 134, 136`): End-to-end `Application`, axiom-length vs. axiom-count minimality tradeoff, concrete witnesses | `Application.lean` | `Application`, `Application.sound_theorems_of_independent`, `Application.sound_theorems_after_discardInvalid`, `minimal_axiom_program_length_not_implies_minimal_ax_card`, `circularity_breaks_soundness`, `witness_iep_and_reducible_ep`, `witness_sound_falsity`, `witness_structural_equiv`, `witness_end_to_end_application_discard` |
| Umbrella re-export | `Papers/arxiv_2405_12551.lean` | Re-exports all four modules under `namespace Papers.arxiv_2405_12551`. |

## Upstream Declarations Reused

- **`Cslib`**: `Relation.Acyclic`, `Relation.Terminating`, `Relation.Normal`,
  `Relation.Terminating.to_acyclic`, `Relation.Terminating.to_normalizing`,
  `Relation.Terminating.iff_isEmpty_chain` (`Cslib.Foundations.Relation.Defs`,
  `Cslib.Foundations.Relation.Termination`).
- **`CslibFrontier`**: `Cslib.Algorithms.Lean.DFS.Edge`, `StronglyConnected`, `dfs`,
  `mem_dfs_visited_iff`, `IsTopologicalOrder`, `topologicalSort`,
  `acyclic_iff_exists_isTopologicalOrder`, `isTopologicalOrder_topologicalSort_iff`,
  `List.nodup_eraseDups`, `List.eraseDups_eq_self`, `List.eraseDupsBy_eq_foldl`
  (`CslibFrontier.Algorithms.Lean.DFS.{Basic,TopologicalSort}`,
  `CslibFrontier.Foundations.Data.List.{EraseDups,EraseDupsBy}`).
- **`Mathlib`**: `Relation.TransGen`, `Relation.ReflTransGen`, `Matrix`, `Finset`, `Fintype`,
  `Equiv`, `List.sublists` (`Mathlib.Logic.Relation`, `Mathlib.Data.Matrix.Basic`,
  `Mathlib.Data.Finset.*`, `Mathlib.Data.Fintype.*`, `Mathlib.Data.List.Sublists`).
