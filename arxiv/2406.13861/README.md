# Skew Circuits and Circumference in a Binary Matroid (`arXiv:2406.13861`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sean McGuinness, *Skew circuits and circumference in a binary matroid* (`arXiv:2406.13861`).

## Source & Attribution

- **Title**: *Skew circuits and circumference in a binary matroid*
- **Author(s)**: Sean McGuinness
- **Copyright**: Copyright © 2026 Sean McGuinness (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13861 (`arXiv:2406.13861v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Source**: `CircuitIntersectSubmit4.tex` (`arXiv:2406.13861`).
- **Completeness**: All compiled definitions, notations, conjectures, observations, lemmas, claims, and theorems in Sections 1–7 of the paper are formalized faithfully in `Papers/arxiv_2406_13861/` inside `namespace Papers.arxiv_2406_13861`.

## Module Map

### Paper Modules (`Papers/arxiv_2406_13861/`)

| Module | Paper Sections & Items | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2406_13861/Defs.lean`](Papers/arxiv_2406_13861/Defs.lean) | §1 (Smith's Conjecture, Conjecture 1.2 `\label{con1}`, §1.1 Notation), §2 (Scenarios **S1** & **S2**, circumference bounds), §3.1–3.2 & §6.1 (`ReducedChordSystem`, $D_I$, $D_I^1$, $D_I^2$, $I$-triples, $I$-pairs) | `StrictlyComparable`, `Comparable`, `CoDisjointOn`, `DisjointOrCoDisjointOn`, `FinsetLt`, `smithLongestCycleConjecture_iff_paper`, `skewCircuitCircumferenceConjecture_iff_paper`, `ScenarioS1`, `ScenarioS2`, `ReducedChordSystem`, `ReducedChordSystem.IsITriple`, `ReducedChordSystem.IsIPair` |
| [`Papers/arxiv_2406_13861/MinorReduction.lean`](Papers/arxiv_2406_13861/MinorReduction.lean) | §3 (Lemmas 3.1–3.3 `\label{lem1}`–`\label{lem4}`, Observations 3.4–3.6, Lemma 3.7, minor reduction & circumference lifting), §4.0 (Theorem 4.1, Lemma 4.2, hypergraph Ramsey dichotomy) | `lemma_tutte_linking`, `lemma_nested_linking`, `lemma_spanning_minor_linkage`, `exists_reducedChordSystem`, `obs_noempty`, `lemma_noncircuit_C₁`, `lemma_noncircuit_C₂`, `lemma_noncircuit_C₁_C₂`, `theorem_hypergraph_ramsey`, `lemma_ramsey_both_circuits`, `exists_scenarioS1_or_noncircuit_subsystem` |
| [`Papers/arxiv_2406_13861/MatrixTypes.lean`](Papers/arxiv_2406_13861/MatrixTypes.lean) | §4.1 (Theorem 4.3 `\label{the-BalBol}`, chord incidence matrices $A_1, A_2, A$, two-stage extraction), §5 (Claims `\label{nona-B1=B2}` & `\label{nona-difftype}`), §6.1 (alignment, Observations 6.1–6.3 `\label{obs5.5}`–`\label{obs6.1}`) | `baloghBollobasBeta`, `CanonicalMatrixType`, `theorem_balogh_bollobas`, `extract_two_stage_matrices`, `claim_same_type_imp_lowerTri`, `claim_different_types`, `align_different_types`, `obs_B₁_lowerTri_B₂_id_or_complId`, `obs_D_C₂_and_D_C₁_C₂_circuits`, `obs_reduce_to_lowerTri_and_id`, `exists_lowerTri_id_subsystem` |
| [`Papers/arxiv_2406_13861/DisjointTriples.lean`](Papers/arxiv_2406_13861/DisjointTriples.lean) | §6.1–6.2 (assigned $I$-triples, $\bm{\tau}$, $\bm{\varsigma}$, Lemma 6.4 `\label{lem-samesig}`, Lemma 6.6 `\label{lem11}`, balanced sequences, Observation 6.7 `\label{obs-appl}`, Lemma 6.5 `\label{lem-disjointtrips}`) | `ReducedChordSystem.assignedTriple`, `tauVec`, `varsigma`, `UniformBlockSignature`, `lemma_same_signature`, `uniformBlockSignature_of_uniform_tau`, `lemma_parity_block_triple`, `IsBalancedSeq`, `obs_balanced_triple`, `lemma_disjoint_triples` |
| [`Papers/arxiv_2406_13861/MainTheorem.lean`](Papers/arxiv_2406_13861/MainTheorem.lean) | §7 (disjoint cycles for Scenario **S2**, linkage thresholds), §1 (Theorem 1.3 `\label{the-main}`, binary Conjecture 1.2 `\label{con1}`), intended-domain witnesses | `section7_scenarioS2_of_lowerTri_id_and_disjoint_triples`, `alphaBound`, `scenarioS2_of_noncircuit_subsystem`, `theorem_main_alphaBound`, `theorem_main`, `theorem_main_int_sub`, `binary_skewCircuitCircumferenceConjecture`, `exists_intended_binary_matroid_witness` |
| [`Papers/arxiv_2406_13861.lean`](Papers/arxiv_2406_13861/) | Top-level module export | Re-exports all five paper modules |

### Reusable Background Modules (`PaperLib/`)

- [`PaperLib/Combinatorics/SimpleGraph/SmithLongestCycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SmithLongestCycle.lean): `SimpleGraph.IsLongestCycle`, `SimpleGraph.SmithLongestCycleConjecture` (Smith's 1984 conjecture).
- [`PaperLib/Combinatorics/Matroid/Linkage.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/Linkage.lean): `Matroid.localConn`, `Matroid.IsSkew`, `Matroid.linkage`, `Matroid.IsLinked`, `Matroid.circumference`, `Matroid.SkewCircuitCircumferenceConjecture`, and Tutte's linking & spanning-minor reduction lemmas.
- [`PaperLib/Combinatorics/Matroid/BinaryCycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/BinaryCycle.lean): `Set.finsetSymmDiff`, `Matroid.IsCycle`, `Matroid.cycleIndicator`, `Matroid.isCycle_iff_mem_binaryCycleSpace`, binary cycle algebra (`Matroid.IsCycle.symmDiff`, `Matroid.IsCycle.finsetSymmDiff`, `Matroid.IsCycle.contract_sdiff`, `Matroid.IsCycle.delete`), and sharpness witnesses (`Matroid.not_isCycle_symmDiff_unif_two_four`, `Matroid.isCycle_symmDiff_unif_one_three`, `Matroid.exists_finitary_isCycle_infinite`), building on `Matroid.IsBinary` (`PaperLib/Combinatorics/Matroid/Representable.lean`) and `Matroid.binaryCycleSpace` (`PaperLib/Combinatorics/StructuralDecomposition/GraphicSum.lean`).
- [`PaperLib/Combinatorics/SetFamily/UnavoidableTrace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/UnavoidableTrace.lean): `Matrix.HasZeroOneEntries`, `Matrix.IsSimpleRows`, `Matrix.complOne`, `Matrix.lowerTriOne`, `Matrix.upperTriOne`, `Matrix.HasConfig`, and the Balogh–Bollobás unavoidable `(0, 1)`-submatrix theorem (`Matrix.baloghBollobas_unavoidable`).
- Also uses existing `PaperLib.Combinatorics.Ramsey.HypergraphRamsey` (`Finset.hypergraphRamsey`) and `PaperLib.Order.UpperLower.Dilworth` (`Finset.exists_chain_partition_of_forall_antichain_le`).

## Main Results

- **Theorem 1.3 (`theorem_main` / `theorem_main_alphaBound`)**: For every `k : ℕ`, there exists `α : ℕ` (explicitly `alphaBound k`) depending only on `k` such that for any finite binary matroid `M` on `V : Type u` and any skew circuits `C₁, C₂` of `M` that are `α`-linked,
  `C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference`.
- **Binary Conjecture 1.2 (`binary_skewCircuitCircumferenceConjecture`)**: Verifies `Matroid.SkewCircuitCircumferenceConjecture` for all finite binary matroids.
- **Intended-Domain Witness (`exists_intended_binary_matroid_witness`)**: For every `α : ℕ`, constructs an explicit finite binary vector matroid over `ZMod 2` on `Fin (α + 2) ⊕ Fin (α + 2) ⊕ Fin (α + 1)` admitting disjoint skew circuits that are `α`-linked.
