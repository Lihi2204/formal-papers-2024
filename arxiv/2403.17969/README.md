# Formalization of `arXiv:2403.17969v1`: *Antimagic Labeling of Graphs Using Prime Numbers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical statement discrepancies and figure/table arithmetic typos
identified in the compiled source `template.tex`
(`arXiv:2403.17969v1`, Arafat Islam and Md. Imtiaz Habib, *Antimagic Labeling of Graphs Using
Prime Numbers*), together with their verified counterexamples and repaired formalizations in
`Papers/arxiv-2403.17969/` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Conjecture 1 Omits Connectedness (`template.tex:109–111`)

- **Source statement**: *"Every graph is antimagic when it follows an order of edge labeling
  using prime numbers except graphs with less than 3 nodes."*
- **Note**: Without a connectedness assumption, disconnected graphs on at least three
  vertices need not admit any prime antimagic labeling. In particular, the 3-vertex edgeless
  graph `⊥ : SimpleGraph (Fin 3)` assigns every vertex weight `0`, and `K₂ ⊕ K₁` forces the two
  endpoints of `K₂` to share the same single edge weight.
- **Lean verification** (`Papers/arxiv-2403.17969/Defs.lean`):
  - Literal statement: `Papers.arxiv_2403_17969.PrimeAntimagicConjectureLiteral`.
  - Refutations: `Papers.arxiv_2403_17969.not_primeAntimagicConjectureLiteral`,
    `Papers.arxiv_2403_17969.not_isPrimeAntimagic_k2_disjoint_k1`, and
    `Papers.arxiv_2403_17969.not_isPrimeAntimagic_bot_fin_three`.
  - Amended statements and non-vacuity witnesses:
    `Papers.arxiv_2403_17969.PrimeAntimagicConjectureConnected`,
    `Papers.arxiv_2403_17969.ConsecutivePrimeAntimagicConjectureConnected`,
    `Papers.arxiv_2403_17969.isConsecutivePrimeAntimagic_pathGraph_three`, and
    `Papers.arxiv_2403_17969.isConsecutivePrimeAntimagic_completeGraph_three`.

### 2. Section 5.2 Formulas, Vertex vs. Leaf Counts, and Figure 3 (`template.tex:264–353`)

- **Vertex vs. leaf count (`template.tex:286, 292, 306, 332`)**: The subsections for levels
  `l = 0, 1, 2, 3` write `v_l = 2^l` (`1, 2, 4, 8`) as the number of vertices, whereas Equation (1)
  (`template.tex:241`) and Table 1 (`template.tex:573–597`) correctly give `2^(l + 1) - 1`
  (`1, 3, 7, 15`); `2^l` is the leaf count at depth `l`. Verified by
  `Papers.arxiv_2403_17969.pbt_leaf_count` (`= 2 ^ l`),
  `Papers.arxiv_2403_17969.pbt_card_ne_two_pow` (total cardinality `≠ 2 ^ l` for `l ≥ 1`),
  and `Papers.arxiv_2403_17969.eq1_vertex_count` / `eq1_sum_pow_two`.
- **Equation (5) & (6) typographical slips (`template.tex:264, 267, 292, 306, 328, 351–353`)**:
  Equation (5) (`template.tex:264, 292, 306`) prints `1 ≥ n ≤ 2^l` instead of `1 ≤ n ≤ 2^l`;
  Equation (6) (`template.tex:267`) prints `k < 1` instead of `2 ≤ k ≤ l - 1`; lines `351–353`
  print `2^{3-0}` instead of `2^{3-i}` (though line `357` uses the intended sum `12 + 1 = 13`);
  and line `328` repeats `l = 1` at the end of the `l = 2` subsection. Formalized accurately in
  `Papers.arxiv_2403_17969.inducedWeight_pbtPrimeLabeling_leaf` and
  `Papers.arxiv_2403_17969.inducedWeight_pbtPrimeLabeling_internalLevel`.
- **Figure 3 (`figures/fig_3_perfect2.png`, `template.tex:324`)**: The leftmost leaf edge and
  leaf node display `1` (which is not prime and yields `1 + 3 + 11 = 15 ≠ 16`) instead of the
  first prime `2` (`2 + 3 + 11 = 16`). Verified by
  `Papers.arxiv_2403_17969.pbt_level2_weights` and
  `Papers.arxiv_2403_17969.fig3_left_internal_typo_ne`.

### 3. Theory-1 Omits Upper-Edge Ordering (`template.tex:377–426`)

- **Source statement**: Claims that if two distinct internal nodes in a prime-labeled perfect
  binary tree share at most one edge and the sum of the two smaller prime edges at the first node
  is strictly less than at the second (`P₁ + P₂ < Q₁ + Q₂`), then the three-edge sums at the two
  nodes are unequal—without requiring any ordering between the largest incident edges `P₃` and
  `Q₃` (the proof at `template.tex:393–423` additionally specializes to a shared edge `Z` with
  `P₁ < P₂ < Z < Q₁ < Q₂`).
- **Discrepancy and disproofs (`Papers/arxiv-2403.17969/PerfectBinaryTreeAntimagic.lean`)**: Both
  the edge-disjoint and single-shared-edge cases admit prime-labeled internal-node collisions on
  `perfectBinaryTree 3`:
  - `Papers.arxiv_2403_17969.theory1_literal_disjoint_counterexample`: disjoint edge sets with
    sorted prime weights `(3, 5, 29)` and `(7, 11, 19)` (`3 + 5 < 7 + 11`) yet equal sums
    `37 = 37`.
  - `Papers.arxiv_2403_17969.theory1_literal_shared_edge_counterexample`: adjacent nodes sharing
    one edge labeled `11`, with sorted prime weights `(3, 11, 17)` and `(7, 11, 13)`
    (`3 + 11 < 7 + 11`) yet equal sums `31 = 31`.
- **Repair and downstream completion**: Adding `P₃ ≤ Q₃` yields the sharp inequality
  `Papers.arxiv_2403_17969.theory1_repaired_of_le` (and
  `Papers.arxiv_2403_17969.theory1_shared_edge_repaired`), which holds along the bottom-to-top
  left-to-right prime labeling `pbtPrimeLabeling l` and yields
  `Papers.arxiv_2403_17969.isConsecutivePrimeAntimagic_perfectBinaryTree` for all `l ≥ 1` (with
  `isConsecutivePrimeAntimagic_perfectBinaryTree_zero` covering the empty-edge `l = 0` case).

### 4. Table 1 Root Entries for `l = 0` and `l = 12` (`template.tex:573, 585`)

- **Row `l = 0` (`template.tex:573`)**: Lists `Root value = 2`, whereas `perfectBinaryTree 0` has
  no edges and induced root weight `0` under every edge labeling
  (`Papers.arxiv_2403_17969.pbt_table1_level0_root_ne`).
- **Row `l = 12` (`template.tex:585`)**: Prints `Root value = 267970`, whereas the actual sum of
  the 8189th and 8190th primes (`p_{8188} + p_{8189}` in 0-indexing) is bounded above by `212940`
  via the certified Rosser–Schoenfeld bound (true value `167970`, a leading-digit typo),
  refuted by `Papers.arxiv_2403_17969.pbt_table1_level12_root_ne`.

### 5. Complete Graphs: Theory-2 and Algorithm 4 (`template.tex:433–493`)

- **Theory-2 (`template.tex:433, 470–493`)**: States that labeling `Kₙ` with the first `n - 1`
  primes produces unique vertex weights. Since `|E(Kₙ)| = n.choose 2 > n - 1` for every `n ≥ 3`
  and `K₂` has equal weights at both endpoints, no such prime antimagic labeling exists for any
  `n ≥ 2` (`Papers.arxiv_2403_17969.not_exists_injective_completeGraph_primes_up_to_pred`,
  `Papers.arxiv_2403_17969.not_exists_primeAntimagicLabeling_completeGraph_primes_up_to_pred`).
  (The proof at `template.tex:476–489` also writes `∑_{i=2}^p i` over consecutive integers and
  argues `i - j ≠ 0`.)
- **Algorithm 4 (`template.tex:444–466`)**: Sets every edge `(i, j)` (`i < j`) to
  `prime_edges[i - 1]` (`completeGraphAlgLabeling`). For `n ≥ 3` this repeats label `2` on
  `s(0, 1)` and `s(0, 2)` (`not_isPrimeEdgeLabeling_completeGraphAlgLabeling` for `n ≥ 4`, and
  likewise for `n = 3`), and for all `n ≥ 2` the vertices `n - 2` and `n - 1` receive the exact
  same induced weight (`Papers.arxiv_2403_17969.completeGraphAlgLabeling_inducedWeight_last_two`,
  `not_isPrimeAntimagicLabeling_completeGraphAlgLabeling`).
- **Repair (`Papers/arxiv-2403.17969/CompleteGraph.lean`)**: Assigning the first `n.choose 2`
  primes in co-lexicographic order (`completeGraphPrimeLabeling`) makes every finite complete
  graph on `n ≥ 3` vertices consecutive-prime antimagic
  (`Papers.arxiv_2403_17969.isConsecutivePrimeAntimagic_completeGraph`).

### 6. Section 7 Bipartite, Ladder, and Figure Notes (`template.tex:498–555`)

- **Non-regular bipartite arbitrary-order claim (`template.tex:498`)**: Claims that a prime
  labeling of a non-regular bipartite graph is always antimagic without following any edge
  order. Disproved on `K₂,₃` using `{2, 3, 5, 7, 11, 13}` in
  `Papers.arxiv_2403_17969.exists_nonregular_bipartite_consecutivePrime_not_antimagic`
  (`k23ArbitraryCollision_not_antimagic`, where `.inl 0` and `.inr 2` both have weight `18`).
  Ordering the edges produces a valid consecutive-prime antimagic labeling (`isConsecutivePrimeAntimagic_k23`).
- **Ladder graph bounds, cross-reference, and prime set (`template.tex:498, 546, 553`)**:
  - Text prints `(n ≤ 4)` twice in succession (intending `n = 4` vs. `n ≤ 2`) and cites
    `fig:12` instead of `fig:14`.
  - `{}_2 P_2` is antimagic for *every* bijection onto the consecutive primes `{2, 3, 5, 7}`
    (`Papers.arxiv_2403_17969.isConsecutivePrimeAntimagicLabeling_of_isConsecutivePrimeEdgeLabeling_ladderGraph_two`),
    but fails for arbitrary non-consecutive primes such as `{3, 5, 11, 13}`
    (`Papers.arxiv_2403_17969.ladderGraphTwo_oddPrimes_collision`, `16 = 16`).
  - Figure 15 (`figures/fig_12.2_ladder.png`) labels `{}_3 P_2` with `{2, 3, 5, 7, 11, 13, 19}`
    (omitting `17`); `Papers.arxiv_2403_17969.ladderGraphThreeConsecutiveLabeling` gives a
    consecutive-prime witness using `{2, 3, 5, 7, 11, 13, 17}`
    (`isConsecutivePrimeAntimagic_ladderGraph_three`).
- **Figure 9 (`figures/fig_9_pyramid.png`, `template.tex:512`)**: The caption describes the graph
  as `$W_7$ pyramid graphs`, whereas the drawn graph has `7` vertices and `11` edges (not a
  wheel graph `W_7`). Formalized faithfully as `Papers.arxiv_2403_17969.fig9PyramidGraph`.
- **Figure 11 (`figures/fig_10_cubic2.png`, `template.tex:525`)**: Both halves display weight
  `70` on the inner bottom-left vertex (`![false, false, true]`), whereas its incident edges are
  `11`, `23`, and `37`, whose sum is `71` (`Papers.arxiv_2403_17969.isConsecutivePrimeAntimagic_q3`).
- **Figure 13 (`figures/fig_11.2_rbipartite.png`, `template.tex:539`)**: On `K₃,₃`, the top-right
  vertex (`.inl 2`) displays `47` on the left (actual sum `11 + 23 + 17 = 51`) and `55` on the
  right (actual sum `11 + 19 + 23 = 53`, verified in
  `Papers.arxiv_2403_17969.isConsecutivePrimeAntimagic_k33`).

## Source & Attribution

- **Title**: *Antimagic Labeling of Graphs Using Prime Numbers*
- **Author(s)**: Arafat Islam, Md. Imtiaz Habib
- **Copyright**: Copyright © 2024 Arafat Islam, Md. Imtiaz Habib (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17969 (`arXiv:2403.17969v1`); arXiv cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All definitions, constructions, counterexamples, repairs, and theorems in
`template.tex` (`arXiv:2403.17969v1`) and its accompanying figures
are formalized in `namespace Papers.arxiv_2403_17969` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no new axioms or external megatheorems.

Where the source paper contains local statement, figure, or algorithm discrepancies, the
formalization proves explicit counterexamples to the literal claims together with sharp repaired
formulations and full proofs of every downstream result (`## Formalization Notes`):

- **Conjecture 1** (`template.tex:109–111`) is refuted literally on disconnected graphs of `≥ 3`
  vertices (`K₂ ⊕ K₁` and `E₃`) and formulated in connected form as
  `PrimeAntimagicConjectureConnected` / `ConsecutivePrimeAntimagicConjectureConnected` (with open
  conjecture predicates remaining explicit `Prop` definitions, illustrated on `P₃` and `K₃`).
- **Perfect binary trees (`§5`, `template.tex:116–427`)**: Literal Theory-1 is shown not to hold as stated by both
  disjoint and shared-edge `BT₃` counterexamples and repaired cleanly; every perfect binary tree
  `SimpleGraph.perfectBinaryTree l` with `l ≥ 1` is proved consecutive-prime antimagic under the
  bottom-to-top left-to-right ordering `pbtPrimeLabeling l` (and vacuously at `l = 0`).
- **Complete graphs (`§6`, `template.tex:430–494`)**: Theory-2 (using `n - 1` primes) and
  Algorithm 4 (`completeGraphAlgLabeling`) are refuted, Figure 7 (`K₄`, `K₅`) witnesses are
  verified, and every finite complete graph on `≥ 3` vertices is proved consecutive-prime antimagic
  via co-lexicographic edge indexing `completeGraphPrimeLabeling`.
- **Bipartite, ladder, and concrete §7 graphs (`template.tex:497–556`, Figures 8–15)**: The
  arbitrary-order non-regular bipartite claim is refuted on `K₂,₃`, ladder graphs `{}_1 P_2`,
  `{}_2 P_2`, `{}_3 P_2` are completely analyzed, and all collision/solution diagrams in Figures
  8–15 are formally verified on canonical `SimpleGraph` carriers (`completeBipartiteGraph`,
  `pathGraph □ pathGraph`, `completeGraph`, `hypercubeGraph 3`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2403.17969.lean` | Root umbrella re-exporting all six paper modules. |
| `Papers/arxiv-2403.17969/Defs.lean` | `nthPrime`, `generatePrimes`, `generatePrimesPBT`, `IsPrimeEdgeLabeling`, `IsPrimeAntimagicLabeling`, `IsConsecutivePrimeEdgeLabeling`, `IsConsecutivePrimeAntimagicLabeling`, `IsPrimeAntimagic`, `IsConsecutivePrimeAntimagic`, isomorphism invariance, Conjecture 1 variants, `K₂`/`E₃`/`K₂ ⊕ K₁`/`P₃`/`K₃` base results. |
| `Papers/arxiv-2403.17969/PerfectBinaryTreeCoords.lean` | `horizIdx`, `leftChild`, `rightChild`, `pbtVertexEquiv`, Equations (1)–(2), `pbtEdgeIdx`, `pbtEdgeFinEquiv`, `pbtPrimeLabeling`, Equations (3)–(6). |
| `Papers/arxiv-2403.17969/PerfectBinaryTreeAntimagic.lean` | Theory-1 disjoint and shared-edge counterexamples + adjusted formulations, `isConsecutivePrimeAntimagic_perfectBinaryTree`, `l = 0..4` weight verifications, Table 1 `l = 0, 12` root refutations. |
| `Papers/arxiv-2403.17969/CompleteGraph.lean` | Theory-2 and Algorithm 4 refutations, `completeGraphEdgeEquiv`, Figure 7 `K₄`/`K₅` witnesses, `completeGraphPrimeLabeling`, `isConsecutivePrimeAntimagic_completeGraph`. |
| `Papers/arxiv-2403.17969/BipartiteAndLadder.lean` | `K₂,₃` arbitrary-order counterexample + Figure 12 witness, `ladderGraph`, `{}_1 P_2 ≃ K₂`, `{}_2 P_2 ≃ C₄` characterization + odd-prime collision + Figure 14, `{}_3 P_2` Figure 15 + consecutive-prime witness. |
| `Papers/arxiv-2403.17969/FigureWitnesses.lean` | Concrete collision counterexamples and consecutive-prime antimagic witnesses for Figures 8 (`fig8CompleteBinaryTree`), 9 (`fig9PyramidGraph`), 10 (`K₄`), 11 (`Q₃`), and 13 (`K₃,₃`). |
| `## Formalization Notes` | Factual log of source discrepancies, disproofs, and repairs. |
