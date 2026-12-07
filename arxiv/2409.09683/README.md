# Bounds on Distinct and Repeated Dot Product Trees (`arXiv:2409.09683`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, propositions, theorems, and remarks in Aaron Autry, Slade Gunter, Christopher Housholder, and Steven Senger, *Bounds on distinct and repeated dot product trees* (`arXiv:2409.09683`), inside `namespace Papers.arxiv_2409_09683` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records mathematical statement and proof discrepancies identified in `dpTree3arxiv.tex` (*Bounds on distinct and repeated dot product trees*, Aaron Autry, Slade Gunter, Christopher Housholder, and Steven Senger, `arXiv:2409.09683`) during formalization in Lean 4, together with their formal counterexamples and repaired statements inside `namespace Papers.arxiv_2409_09683`.

### 1. Upper Bound Exponent for Perfect Binary Trees of Height `h ≥ 2` (Theorem 1.4, lines 102–104)

- **Compiled claim**: Theorem 1.4 (`dpTree3arxiv.tex`, lines 102–104, quoting Theorem 1.13 of Gunter–Palsson–Rhodes–Senger) states that for any large finite set `E ⊆ ℝ²`, complete balanced binary tree `T` of height `h`, and `(2^{h+1} - 2)`-tuple `w` of nonzero dot products, `E` determines `O(n^{2^h})` copies of `T_w`.
- **Mathematical discrepancy**: A perfect binary tree `T_h` of height `h` on `2^{h+1} - 1` vertices is bipartite with color classes of sizes `⌊(2^{h+2} - 1)/3⌋` (even depths from the leaves) and `⌊(2^{h+1} - 1)/3⌋` (odd depths from the leaves), so its maximum independent set has size `M(h) = ⌊(2^{h+2} - 1)/3⌋`. For `h = 0` and `h = 1`, `M(0) = 1 = 2^0` and `M(1) = 2 = 2^1`, so `O(n^{2^h})` holds under the standing nonzero-weight assumption (`dpTree3arxiv.tex`, line 64; at `h = 1` with zero edge weights, placing `n - 1` points on the `y`-axis and `(1, 0)` gives `Θ(n^3)` copies). For every `h ≥ 2`, however, `M(h) > 2^h` (e.g. `M(2) = 5 > 4`, `M(3) = 10 > 8`), and placing `⌊(n - k₂)/k₁⌋` points on each vertical line `x = r` for the larger color class and single points `(s, 0)` on the `x`-axis for the smaller color class yields `Ω(n^{M(h)})` copies of `T_h` with strictly positive dot-product weights, exceeding `O(n^{2^h})`.
- **Formal counterexamples and repair**:
  - `two_pow_lt_perfectBinaryTreeColorMaxSize` and `not_perfectBinaryTree_upperBound_two_pow_h` in [`BinaryTreeUpperBounds.lean`](Papers/arxiv_2409_09683/BinaryTreeUpperBounds.lean) prove `2^h < (2^{h+2} - 1) / 3` and construct arbitrarily large planar point sets with strictly positive dot-product weights exceeding `C * n^{2^h}` for all `h ≥ 2`.
  - `exists_perfectBinaryTree_one_zero_weight_cubic` in [`BinaryTreeUpperBounds.lean`](Papers/arxiv_2409_09683/BinaryTreeUpperBounds.lean) records the `Ω(n^3)` zero-weight construction at `h = 1`, confirming that the standing nonzero-weight hypothesis (`dpTree3arxiv.tex`, line 64) is necessary even for `h = 1`.
  - `unlabelledDotProductCopyCount_perfectBinaryTree_le` and `unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one` in [`BinaryTreeUpperBounds.lean`](Papers/arxiv_2409_09683/BinaryTreeUpperBounds.lean) prove the sharp repaired upper bound `O(n^{(2^{h+2} - 1)/3})` for all `h ≥ 0` (which specializes to `O(n^{2^h})` for `h ≤ 1`).

### 2. Coordinate Range in the Rational Lattice Construction for Unit Dot-Product Trees (Proposition 2.7, line 300)

- **Compiled claim**: In the proof of Proposition 2.7 (`dpTree3arxiv.tex`, lines 298–313), the coordinate sets `A` and `B` defining `E = A^{d-1} × B ⊆ ℝ^d` and `F` are written as
  `A = {(q + i)/(d q) : i = 1, …, q}` and `B = {(q^2 + j)/(d^2 q^2) : j = 1, …, q^2}`,
  with hyperplanes `h(c_1, …, c_{d-1}, b) = {x ∈ ℝ^d : x_d = ∑_{r=1}^{d-1} c_r x_r + b}`.
- **Mathematical discrepancy**: For every `d ≥ 3` and `q ≥ 1`, every point `x ∈ E` satisfies `x_r > 1/d` for `1 ≤ r ≤ d - 1` and `x_d ≤ 2q^2/(d^2 q^2) = 2/d^2`. Meanwhile, for every `(c_1, …, c_{d-1}, b) ∈ A^{d-1} × B`, any point `x ∈ E` satisfies
  `∑_{r=1}^{d-1} c_r x_r + b > (d - 1)(1/d)^2 + 1/d^2 = 1/d > 2/d^2 ≥ x_d` (since `d ≥ 3`).
  Hence `h_f ∩ E = ∅` and `⟪f, x⟫_ℝ ≠ 1` for every `f ∈ F` and `x ∈ E`, so the literal choice of `B` yields zero unit dot-product pairs in dimensions `d ≥ 3`.
- **Formal counterexample and repair**:
  - `prop_IS_literal_B_empty_of_three_le_d` in [`RepeatedDotProductTrees.lean`](Papers/arxiv_2409_09683/RepeatedDotProductTrees.lean) proves that for all `d ≥ 3` and `q ≥ 1`, the literal sets `E` and `F` satisfy `h_f ∩ E = ∅` and `⟪f, x⟫_ℝ ≠ 1` for every `f ∈ F` and `x ∈ E`.
  - `SimpleGraph.exists_unitDotProductTree_lowerBound` in [`RepeatedDotProductTrees.lean`](Papers/arxiv_2409_09683/RepeatedDotProductTrees.lean) repairs Proposition 2.7 by widening the numerator range of `B` to `Θ_k(d q^2)` consecutive values so that `x_d = ∑_{r=1}^{d-1} c_r x_r + b` lies inside `B` across all tree-embedding steps, yielding `Ω(n^{1 + k(d - 1)/(d + 1)})` unlabelled unit-weight copies of `T` for all `d ≥ 2`.

### 3. Leaf-Case Rooted Vertex Role in the Proof of Theorem 2.5 (line 222)

- **Compiled claim**: Theorem 2.5 (`dpTree3arxiv.tex`, lines 215–217) states that for equal-size planar sets `E, F ⊆ ℝ²` with at most `n^{2/3}` points of `E` on any line through the origin, a tree `T` on `k` edges, and a vertex `v` of `T`, there is a subset `E' ⊆ E` of size `|E'| ≥ 2^{-k} n - o(n)` of good pins `x ∈ E'` each realizing `Ω(n^{2k/3})` edge-weight `k`-tuples for `(T, v)` with `T' \ {x} ⊆ F`. In the leaf-case paragraph of the proof (`dpTree3arxiv.tex`, line 222), where `v` is a leaf of `T` with unique neighbor `u` and `S := T \ {v}`, the proof applies the induction hypothesis to `(S, u)` on `(E, F)` to obtain `E' ⊆ E` with `(S', x) ≃ (S, u)` (`x ∈ E'`) and then attaches a dot-product edge from `x ∈ E'' ⊆ E'` to `y ∈ F' ⊆ F`.
- **Proof discrepancy**: Attaching a new leaf `y ∈ F'` to `x ∈ E''` when `(S', x) ≃ (S, u)` places `x` at the neighbor `u` (`(T', x) ≃ (T, u)`) rather than at the leaf `v` (`(T', x) ≃ (T, v)` with `u ∈ F`). Whenever `T` has at least `2` edges, `deg_T(v) = 1 < 2 ≤ deg_T(u)`, so `(T, v)` and `(T, u)` are not isomorphic as rooted graphs, and when `x ∉ F` (for instance `E ∩ F = ∅`) no map sending `u ↦ x` is a pinned realization of `(T, v)` at `x` with `T \ {v} ⊆ F`. Moreover, placing `u` inside `F` requires handling radial lines on which `F` has more than `n^{2/3}` points, since Theorem 2.5 imposes the radial-line hypothesis only on `E`.
- **Formal verification and full-density proof**:
  - `not_exists_iso_leaf_neighbor_of_two_le_edges` in [`PinnedDotProductTrees.lean`](Papers/arxiv_2409_09683/PinnedDotProductTrees.lean) proves that for every tree `T` on at least `2` edges and leaf `v` adjacent to `u`, `2 ≤ T.degree u`, no graph automorphism of `T` maps `v` to `u`, and for `x ∉ F` no map `f` with `f u = x` satisfies `IsPinnedDotProductRealization T v x F w f`.
  - Theorem 2.5 itself holds in full without weakening: `exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge` and `exists_subset_card_realizedPinnedDotProductWeights_ge` in [`PinnedDotProductTrees.lean`](Papers/arxiv_2409_09683/PinnedDotProductTrees.lean) combine a heavy-vs-light radial-line dichotomy on `F` (placing `u ∈ F` in the leaf step) with subset density amplification on `E \ E'` to prove `(1 - ε) * |E| ≤ |E'|` for every `ε > 0`, and in particular the stated bound `(1 / 2^k) * |E| ≤ |E'|`.

## Source & Attribution

- **Title**: *Bounds on distinct and repeated dot product trees*
- **Author(s)**: Aaron Autry, Slade Gunter, Christopher Housholder, and Steven Senger
- **Copyright**: Copyright © 2024 Aaron Autry, Slade Gunter, Christopher Housholder, and Steven Senger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09683 (`arXiv:2409.09683v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint (`dpTree3arxiv.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2409_09683.lean`](Papers/arxiv_2409_09683/): Root umbrella importing and re-exporting all modules below.
- [`Defs.lean`](Papers/arxiv_2409_09683/Defs.lean): Pinned dot-product sets (`pinnedDotProducts`), unpinned dot-product sets (`dotProductSet`), radial lines (`IsLineThroughOrigin`, `radialLine`), dot-product hyperplanes (`innerEqHyperplane`), dot-product edge-weight functions (`dotProductEdgeWeights`), unpinned and pinned tree realizations (`IsDotProductRealization`, `realizedDotProductWeights`, `IsPinnedDotProductRealization`, `realizedPinnedDotProductWeights`), and labelled/unlabelled copy counts (`labelledDotProductCopyCount`, `unlabelledDotProductCopyCount`).
- [`MultigraphCrossing.lean`](Papers/arxiv_2409_09683/MultigraphCrossing.lean): Finite loopless multigraph edge multiplicities (`edgeMultiplicity`, `maxEdgeMultiplicity`), good topological multigraph drawings (`IsGoodMultigraphDrawing`), multigraph crossing numbers (`multigraphCrossingNumber`), parabola-and-lens drawing existence (`exists_isGoodMultigraphDrawing`), and Székely's multigraph crossing lemma (`div_le_multigraphCrossingNumber_of_gt_five_mul`, Lemma 2.4).
- [`PinnedDotProducts.lean`](Papers/arxiv_2409_09683/PinnedDotProducts.lean): Planar dot-product pair-count upper bound (`card_pairs_inner_eq_le`), distinct planar dot-product lower bound (`exists_card_dotProductSet_ge`, `exists_nat_card_dotProductSet_pow_three_ge`, Corollary 2.2), two-set pinned dot-product lower bound (`exists_good_pin_two_sets`, `exists_subset_card_pinnedDotProducts_ge_two_sets`), and single-set `|E| ≤ 2 * |E'|` pinned dot-product lower bound (`exists_good_pin`, `exists_subset_card_pinnedDotProducts_ge`, Theorem 2.3).
- [`HigherDimPinnedDotProducts.lean`](Papers/arxiv_2409_09683/HigherDimPinnedDotProducts.lean): Inductive hyperplane pigeonholing in `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) establishing `exists_good_pin_higherDim` (Theorem 1.2).
- [`TreeDecomposition.lean`](Papers/arxiv_2409_09683/TreeDecomposition.lean): Rooted leaf-peeling sequential vertex orderings (`exists_sequential_ordering_with_root`), sequential radial-line product-set lower bounds (`card_realizedPinnedDotProductWeights_radialLine_ge`, `card_realizedPinnedDotProductWeights_radialLine_root_ge`, `card_realizedDotProductWeights_radialLine_ge`), and multiplicative weight-tuple gluing lemmas under leaf deletion and cut-edge decomposition (`card_realizedPinnedDotProductWeights_leaf_ge`, `card_realizedPinnedDotProductWeights_split_ge`).
- [`PinnedDotProductTrees.lean`](Papers/arxiv_2409_09683/PinnedDotProductTrees.lean): Heavy-vs-light radial-line dichotomy and density amplification proving the pinned distinct dot-product tree bounds `exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge` (`(1 - ε) * |E| ≤ |E'|`) and `exists_subset_card_realizedPinnedDotProductWeights_ge` (`(1 / 2^k) * |E| ≤ |E'|`, Theorem 2.5), together with `not_exists_iso_leaf_neighbor_of_two_le_edges`.
- [`DistinctDotProductTrees.lean`](Papers/arxiv_2409_09683/DistinctDotProductTrees.lean): Radial-line vs. sparse-case dichotomy proving the unpinned planar distinct dot-product tree lower bound `exists_card_realizedDotProductWeights_ge` (Theorem 1.1).
- [`BinaryTreeUpperBounds.lean`](Papers/arxiv_2409_09683/BinaryTreeUpperBounds.lean): Perfect binary trees (`perfectBinaryTree`), maximum color-class sizes (`perfectBinaryTreeColorMaxSize`), positive-weight lower-bound counterexamples to `O(n^(2^h))` for `h ≥ 2` (`not_perfectBinaryTree_upperBound_two_pow_h`), the zero-weight cubic construction at `h = 1` (`exists_perfectBinaryTree_one_zero_weight_cubic`), the planar 2-star lemma (`card_cherryTriples_le`), and the sharp repaired upper bound (`unlabelledDotProductCopyCount_perfectBinaryTree_le` and `unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one`, Theorem 1.4).
- [`RepeatedDotProductTrees.lean`](Papers/arxiv_2409_09683/RepeatedDotProductTrees.lean): Repeated dot-product tree lower-bound constructions: the bipartite column-and-axis construction (`SimpleGraph.exists_repeatedDotProductTree_majorClass_lowerBound`, Remark 2.8; `SimpleGraph.exists_repeatedDotProductTree_bipartition_lowerBound`, Proposition 2.6), analysis and repair of the rational lattice-and-hyperplane construction for unit dot-product trees (`prop_IS_literal_B_empty_of_three_le_d` and `SimpleGraph.exists_unitDotProductTree_lowerBound`, Proposition 2.7), the three-dimensional orthogonal-line construction (`SimpleGraph.exists_repeatedDotProductTree_threeDim_lines`, Remark 2.9), and the combined lower bound (`SimpleGraph.exists_repeatedDotProductTree_max_bound` and `SimpleGraph.exists_repeatedPerfectBinaryTree_two_pow_h`, Theorem 1.3).

## Result Correspondence

| Paper Result (`dpTree3arxiv.tex`) | Lean Declaration (`namespace Papers.arxiv_2409_09683`) |
| :--- | :--- |
| Theorem 1.1 (lines 81–83) | `exists_card_realizedDotProductWeights_ge` |
| Theorem 1.2 (lines 87–90) | `exists_good_pin_higherDim` |
| Theorem 1.3 (lines 94–98) | `SimpleGraph.exists_repeatedDotProductTree_max_bound`, `SimpleGraph.exists_repeatedPerfectBinaryTree_two_pow_h` |
| Theorem 1.4 (lines 102–104; repaired) | `not_perfectBinaryTree_upperBound_two_pow_h`, `unlabelledDotProductCopyCount_perfectBinaryTree_le`, `unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one` |
| Theorem 2.1 (Szemerédi–Trotter, cited background) | Supplied via `PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter` (`AffineSubspace.card_inner_eq_const_le_szemerediTrotter`); not re-proved in `Papers.arxiv_2409_09683` |
| Corollary 2.2 (lines 119–126) | `exists_card_dotProductSet_ge`, `exists_nat_card_dotProductSet_pow_three_ge` |
| Theorem 2.3 (lines 135–174) | `exists_subset_card_pinnedDotProducts_ge_two_sets`, `exists_subset_card_pinnedDotProducts_ge`, `exists_good_pin` |
| Lemma 2.4 (lines 142–145) | `div_le_multigraphCrossingNumber_of_gt_five_mul` |
| Theorem 2.5 (lines 215–251) | `exists_subset_card_realizedPinnedDotProductWeights_ge`, `exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge` |
| Proposition 2.6 (lines 265–291) | `SimpleGraph.exists_repeatedDotProductTree_bipartition_lowerBound` |
| Proposition 2.7 (lines 271–273; repaired) | `prop_IS_literal_B_empty_of_three_le_d`, `SimpleGraph.exists_unitDotProductTree_lowerBound` |
| Remark 2.8 (lines 289–291) | `SimpleGraph.exists_repeatedDotProductTree_majorClass_lowerBound` |
| Remark 2.9 (lines 318–323) | `SimpleGraph.exists_repeatedDotProductTree_threeDim_lines` |

## Scope

- Every original definition, lemma, proposition, theorem, and remark in `dpTree3arxiv.tex` is formalized in Lean 4 with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Cited background Theorem 2.1 (Szemerédi–Trotter, `[ST83]`) is supplied via `PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter` (`AffineSubspace.card_inner_eq_const_le_szemerediTrotter`) rather than re-proved in `Papers.arxiv_2409_09683`.
- Statement and proof discrepancies in Theorem 1.4 (`h ≥ 2`), Proposition 2.7 (`d ≥ 3` literal `B` range), and the leaf-case step of Theorem 2.5 (line 222) are documented in [Formalization Notes](#formalization-notes) alongside their formal counterexamples and sharp repaired proofs.
