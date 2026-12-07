# Odd Covers of Complete Graphs and Hypergraphs (`arXiv:2408.05053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Imre Leader and Ta Sheng Tan, *"Odd covers of complete graphs and hypergraphs"* (`arXiv:2408.05053`, *European Journal of Combinatorics*, 2026, DOI: `10.1016/j.ejc.2025.104299`), proving all results unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Odd covers of complete graphs and hypergraphs*
- **Author(s)**: Imre Leader, Ta Sheng Tan
- **Copyright**: Copyright © 2026 Imre Leader, Ta Sheng Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05053 (`arXiv:2408.05053v1`); DOI: https://doi.org/10.1016/j.ejc.2025.104299; European Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, constructions, intermediate lemmas, propositions, theorems, and corollaries of Sections 1–3 of `arXiv:2408.05053` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Preliminaries & Linear-Algebraic Lower Bounds)**:
  - Complete bipartite subgraphs (`SimpleGraph.biclique`), complete `r`-partite `r`-uniform hypergraphs (`TauCeti.UniformHypergraph.completePartiteOfParts`), vertex links (`TauCeti.UniformHypergraph.vertexLinkHypergraph`, `completePartiteLink`), complete-partite partitions (`IsBicliquePartition`, `IsCompletePartitePartition`), complete-partite odd covers (`IsBicliqueOddCover`, `IsCompletePartiteOddCover`), and extremal invariants `f_r(n)` (`completePartitePartitionNumber`) and `b_r(n)` (`oddCoverNumber`) in `PaperLib.Combinatorics.Hypergraph.CompletePartiteCover`.
  - Babai–Frankl odd cover lower bounds (`n ≤ 2 * b(n) + 1`, `b(n) ≥ ⌊n / 2⌋`, `b(2 * k + 1) ≥ k + 1` for `k ≥ 1`, and `b_3(n) ≥ ⌊n / 2⌋` for `n ≥ 3`), the Graham–Pollak theorem (`f_2(n) = n - 1` for `n ≥ 1`), and Alon's hypergraph partition bounds (`f_3(n) = n - 2` for `n ≥ 2` and `n * (n - 3) ≤ 6 * f_4(n)`) in `PaperLib.Combinatorics.Hypergraph.GrahamPollak`.
- **Section 2 (Odd Covers of Complete `3`-Graphs)**:
  - **Theorem 1** (`oddCoverNumber_two_mul`, `oddCoverNumber_even`): diametral cyclic tripartitions on `ℤ / 2kℤ` establishing `b_3(2 * k) = k` for `k ≥ 2` and `b_3(n) = n / 2` for all even `n ≥ 4`.
  - **Corollary 2** (`bicliqueOddCoverNumber_odd`): resolution of Conjecture 7.2 of Buchanan et al., proving `b(n) = (n + 1) / 2` for all odd `n ≥ 3`.
  - **Theorem 3** (`oddCoverNumber_three_pow`): affine hyperplane tripartitions on `𝔽_3^k` modulo `{x, 2x}`, proving `b_3(3 ^ k) = (3 ^ k - 1) / 2` for all `k ≥ 1`.
  - **Corollary 4** (`bicliqueOddCoverNumber_three_pow_sub_one`): `b(3 ^ k - 1) = (3 ^ k - 1) / 2` for all `k ≥ 1`.
  - **Theorem 5** (`oddCoverNumber_eight_mul_add_one`): general skew-sign `3`-graph odd covers (`oddCoverNumber_two_mul_le_of_isSkewSignMatrix`), Buchanan et al.'s `4k × 4k` skew-sign matrix (`bicliqueOddCoverNumber_eight_mul`: `b(8 * k) = 4 * k`), and apex vertex extension establishing `b_3(8 * k + 1) = 4 * k` for all `k ≥ 1`.
  - **Corollary 6** (`oddCoverNumber_three_summary`): summary of `b_3(n)` for even `n ≥ 4`, general odd `n ≥ 3`, `n ≡ 1 (mod 8)`, and `n = 3 ^ k`.
- **Section 3 (Odd Covers of Complete `4`-Graphs & Separation `b_r(n) < f_r(n)`)**:
  - Product biclique odd cover invariant `h(m, n)` (`productBicliqueOddCoverNumber`) and the upper bound `4 * h(m, n) ≤ (m + 2) * (n + 2)` (`four_mul_productBicliqueOddCoverNumber_le`).
  - Vertex-split recurrence `b_4(m₁ + m₂) ≤ b_4(m₁) + b_4(m₂) + b_3(m₁) + b_3(m₂) + h(m₁, m₂)` (`oddCoverNumber_four_add_le`) and strong induction bound `b_4(n) ≤ n^2 / 8 + C * n * Real.log n` (`oddCoverNumber_four_le_quad_add_log`).
  - **Theorem 7** (`oddCoverNumber_four_asymptotic`): `b_4(n) ≤ (1 / 4 + ε) * n.choose 2` for sufficiently large `n`.
  - Strict separation `b_3(n) < f_3(n)` for `n ≥ 6` (`oddCoverNumber_three_lt_partitionNumber`) and `b_4(n) < f_4(n)` for sufficiently large `n` (`oddCoverNumber_four_lt_partitionNumber`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 | `PaperLib.Combinatorics.Hypergraph.CompletePartiteCover` | `SimpleGraph.biclique`, `SimpleGraph.bicliqueOddCoverNumber`, `TauCeti.UniformHypergraph.completePartiteOfParts`, `TauCeti.UniformHypergraph.vertexLinkHypergraph`, `TauCeti.UniformHypergraph.oddCoverNumber` |
| Section 1 | `PaperLib.Combinatorics.Hypergraph.GrahamPollak` | `SimpleGraph.babaiFrankl_bicliqueOddCoverNumber`, `SimpleGraph.odd_bicliqueOddCoverNumber_ge`, `SimpleGraph.grahamPollak_bicliquePartitionNumber`, `TauCeti.UniformHypergraph.threeUniform_oddCoverNumber_ge_half`, `TauCeti.UniformHypergraph.alon_threeUniform_partitionNumber`, `TauCeti.UniformHypergraph.alon_fourUniform_partitionNumber_lower` |
| Section 2 (Thm 1, Cor 2) | `Papers.arxiv_2408_05053.ThreeGraphCyclic` | `cyclicTripartition`, `isCompletePartiteOddCover_cyclicTripartition`, `oddCoverNumber_two_mul`, `oddCoverNumber_even`, `bicliqueOddCoverNumber_odd` |
| Section 2 (Thm 3, Cor 4) | `Papers.arxiv_2408_05053.ThreeGraphAffine` | `IsCanonicalDirection`, `affineHyperplaneParts`, `isCompletePartiteOddCover_affineHyperplaneParts`, `oddCoverNumber_three_pow`, `bicliqueOddCoverNumber_three_pow_sub_one` |
| Section 2 (Thm 5) | `Papers.arxiv_2408_05053.ThreeGraphSkewSign` | `IsSkewSignMatrix`, `skewSignTripartition`, `buchananMatrix`, `bicliqueOddCoverNumber_eight_mul`, `extendedSkewSignTripartition`, `oddCoverNumber_eight_mul_add_one` |
| Section 3 (Thm 7) | `Papers.arxiv_2408_05053.FourGraphAsymptotic` | `IsProductBicliqueOddCover`, `productBicliqueOddCoverNumber`, `four_mul_productBicliqueOddCoverNumber_le`, `oddCoverNumber_four_add_le`, `oddCoverNumber_four_le_quad_add_log`, `oddCoverNumber_four_asymptotic`, `oddCoverNumber_four_lt_partitionNumber` |
| Sections 2–3 (Cor 6) | `Papers.arxiv_2408_05053` | `oddCoverNumber_three_summary`, `oddCoverNumber_three_lt_partitionNumber` |
