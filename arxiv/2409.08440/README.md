# A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple Unrooted Binary Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jordan Dempsey, Leo van Iersel, Mark Jones, and Norbert Zeh,
*"A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple Unrooted Binary
Trees"* (`arXiv:2409.08440v1`). Every compiled lemma, theorem, and corollary of the paper is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple Unrooted Binary Trees*
- **Author(s)**: Jordan Dempsey, Leo van Iersel, Mark Jones, Norbert Zeh
- **Copyright**: Copyright © 2024 Jordan Dempsey, Leo van Iersel, Mark Jones, Norbert Zeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08440v1 (`arXiv:2409.08440v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2409_08440` and are re-exported by
`Papers.arxiv_2409_08440`.

| Paper Result (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| **Lemma 2.1** (`lem:quartet-isomorphic`, L251–253) | `quartet_isomorphic`, `restrictIso_iff_no_incompatible_quartets` | Two unrooted binary phylogenetic trees on `X` are isomorphic iff they have no incompatible quartets. |
| **Theorem 3.1** (`thm:ilp`, L290–294) | `ilp_feasible_iff_agreementForest` | `E ⊆ E(T₁)` is feasible for ILP (1) iff `ℱ_E` is an agreement forest of `𝒯`. |
| **Corollary 3.2** (`cor:main`, L344–349) | `ilp_optimal_iff_maf` | `E ⊆ E(T₁)` is optimal for ILP (1) iff `ℱ_E` is a MAF of `𝒯` and `|E| = |ℱ_E| - 1`. |
| **Lemma 4.1** (`lem:approximation-ratio`, L398–401) | `approximation_ratio` | Bottom-up LP rounding outputs `E` with `|E| ≤ 4 ∑_{e ∈ E(T₁)} x̃_e`. |
| **Lemma 4.2** (`lem:feasible-solution`, L433–436) | `feasible_solution` | Bottom-up LP rounding outputs a feasible solution `E` of ILP (1). |
| **Theorem 4.3** (`thm:main`, L475–479) | `exists_polyTime_four_approx`, `computableInPolyTime_mafApproxAlgo`, `mafApproxAlgo_four_approx` | Polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) LP-rounding 4-approximation algorithm for MAF on multiple unrooted binary trees. |
| **Lemma 5.1** (`lem:fractional-solution`, L496–500) | `exists_fractional_solution_div_four`, `lpOptVal_le_card_div_four` | There exists a feasible fractional LP solution `x̃` with `∑ x̃_e = n / 4`. |
| **Lemma 5.2** (`lem:integral-solution`, L518–523) | `tightPair_agreementForest_card_ge`, `exists_tight_tree_pair_family` | Infinite family of pairs `(T₁, T₂)` on `n = ℓ²` leaves (`ℓ ≥ 4`) whose every AF has at least `ℓ² - 2ℓ + 2 = n - o(n)` components. |
| **Theorem 5.3** (`thm:integrality-gap`, L703–707) | `integralityGap_tightPair_ge`, `tendsto_integralityGap_tightPair`, `integrality_gap_tight` | The integrality gap of ILP (1) is at least `4 - o(1)` even for two input trees. |

## Module Structure

- `Papers/arxiv_2409_08440/Defs.lean`: Unrooted binary phylogenetic trees (`BinaryPhyloTree`,
  built on `SimpleGraph.IsTernaryTree`), restriction isomorphisms, agreement forests, MAFs,
  incompatible quartets, ILP (1), and its LP relaxation.
- `Papers/arxiv_2409_08440/TreeOps.lean`: Induced subtrees, degree-2 vertex suppression,
  leaf-rooted tree orientation, and edge-deletion leaf partitions.
- `Papers/arxiv_2409_08440/Quartets.lean`: Quartet splits, Buneman four-point distance
  characterization, and quartet edge sets `ℒ(Q)`.
- `Papers/arxiv_2409_08440/QuartetIso.lean`: Proof of **Lemma 2.1** (`quartet_isomorphic`,
  `restrictIso_iff_no_incompatible_quartets`).
- `Papers/arxiv_2409_08440/ILP.lean`: Proofs of **Theorem 3.1** (`ilp_feasible_iff_agreementForest`)
  and **Corollary 3.2** (`ilp_optimal_iff_maf`).
- `Papers/arxiv_2409_08440/Rounding.lean`: Bottom-up LP rounding (`RoundingRun`,
  `IsRoundingOutput`), **Lemma 4.1** (`approximation_ratio`), **Lemma 4.2** (`feasible_solution`),
  and **Lemma 5.1** (`exists_fractional_solution_div_four`).
- `Papers/arxiv_2409_08440/MWUSolver.lean`: Self-contained exact-integer multiplicative-weights
  (Garg–Könemann) covering LP solver (`mwuSolve`) with polynomial-time certificate
  `computableInPolyTime_mwuSolve` and additive `< 1/4` approximation guarantee `mwuSolve_approx`
  (yielding the exact integral bound `|E| ≤ 4 |E*|` after rounding without requiring an external
  ellipsoid-method oracle).
- `Papers/arxiv_2409_08440/GraphAlgo.lean`: Concrete adjacency-matrix tree encoding (`ValidAdjMat`,
  `ValidMAFInput`, `exists_validMAFInput_iso`) and polynomial-time all-pairs shortest-path table
  (`distTable`, `computableInPolyTime_distTable`, `distTable_eq_dist`).
- `Papers/arxiv_2409_08440/QuartetAlgo.lean`: Polynomial-time incompatible-quartet mask enumeration
  (`incompatibleMasks`, `incompatibleMasks_spec`) and edge-deletion leaf-partition extraction
  (`extractPartitionAlgo`, `extractPartitionAlgo_spec`).
- `Papers/arxiv_2409_08440/TightInputs.lean`: Row-major and column-major caterpillar pairs on
  `Fin ℓ × Fin ℓ` built from `SimpleGraph.IsTernaryTree.caterpillar`, **Lemma 5.2**, and
  **Theorem 5.3**.
- `Papers/arxiv_2409_08440/PolyTimeAlgo.lean`: End-to-end polynomial-time algorithm
  `mafApproxAlgo`, exact integer rounding soundness, **Theorem 4.3**
  (`exists_polyTime_four_approx`), and non-degenerate witness `nonvacuity_validMAFInput`.
- `Papers/arxiv_2409_08440.lean`: Root module re-exporting all submodules.

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Walk`, `Finpartition`,
  `Set.ncard`, real analysis, and filter limits.
- **PaperLib**: `PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.TernaryTree`
  (`SimpleGraph.IsTernaryTree`, `SimpleGraph.IsTernaryTree.caterpillar`).
- **CslibFrontier**: `CslibFrontier.Computability.Machines.Turing.MultiTape.*`
  (`Turing.MultiTapeTM.ComputableInPolyTime`, binary/unary encodings, loops, and list combinators)
  and `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`
  (`Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`).
