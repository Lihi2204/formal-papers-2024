# Dynamic Metric Embedding into $\ell_p$ Space (`arXiv:2406.17210`)

Lean 4 formalization of *Dynamic Metric Embedding into $\ell_p$ Space* by Kiarash Banihashem,
MohammadTaghi Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, and Max Springer (`arXiv:2406.17210`).
All definitions and theorems live in `namespace Papers.arxiv_2406_17210`, exported via
`Papers/arxiv_2406_17210.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Dynamic Metric Embedding into $\ell_p$ Space*
- **Author(s)**: Kiarash Banihashem, MohammadTaghi Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer
- **Copyright**: Copyright © 2024 Kiarash Banihashem, MohammadTaghi Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17210 (`arXiv:2406.17210`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every formalizable definition, claim, lemma, and theorem in `main.tex`
is formalized in `namespace Papers.arxiv_2406_17210`:

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`main.tex:255-257`, Bourgain 1985) | `bourgain_euclidean_embedding` | `Bourgain.lean` |
| Theorem 1.2 (`main.tex:285-287`) & Theorem 3.1 (`main.tex:467-470`) | `changedVertices_ge_of_nonContracting`, `changedVertices_ge_of_scaleInvariant`, `alternating_total_changes_ge`, `fully_dynamic_lower_bound_whp` | `LowerBound.lean` |
| Theorem 1.3 (`thm:dyn-emb`, `main.tex:297-300`) | `decremental_dynamic_lp_embedding`, `decremental_dynamic_lp_embedding_sssp_time` | `DynamicEmbedding.lean` |
| Definition 2.1 (`main.tex:432-441`, Maintain) | `ExplicitlyMaintains`, `DecrementalCutAlg`, `DecrementalEmbeddingAlg` | `Defs.lean` |
| Definition 4.1 (`def:dis_pres`, `main.tex:529-557`) | `cutEvent`, `IsDistancePreservingCut` | `Defs.lean` |
| Lemma 4.2 (`main.tex:564-568`) | `exists_distancePreservingCut` | `StaticCuts.lean` |
| Definition 4.3 (`main.tex:573-583`, $R$-partition) | `IsRPartition` | `Defs.lean` |
| Definition 4.4 (`main.tex:587-598`, Weak decomposition) | `IsWeakDecomposition` | `Defs.lean` |
| Theorem 4.5 (`thm:bartal`, `main.tex:602-609`, Alg. 1) | `bartal_weak_decomposition` | `StaticCuts.lean` |
| Lemma 4.6 (`lem:clu-to-cut`, `main.tex:659-670`, Alg. 2) | `clusterCutPMF`, `clusterCut`, `clusterCut_isDistancePreservingCut` | `StaticCuts.lean` |
| Definition 4.7 (`main.tex:679-691`, Characteristic embedding) | `characteristicEmbedding` | `Defs.lean` |
| Theorem 4.8 (`thm:static`, `main.tex:718-732`) | `static_characteristic_embedding`, `static_embedding_from_bartal_cuts` | `StaticEmbedding.lean` |
| Theorem 5.1 (`thm:dynamic_if_cut`, `main.tex:745-760`) | `dynamic_embedding_of_cut_alg` | `DynamicEmbedding.lean` |
| Lemma 5.2 (`lem:dec-decomp`, `main.tex:764-770`) | `decDecompDiam`, `decremental_weak_decomposition`, `recentering_count_whp`, `decremental_weak_decomposition_sssp_time` | `DynamicDecomp.lean` |
| Lemma 5.3 (`lem:dyn-cut-lem`, `main.tex:773-775`) | `decremental_cut_of_weak_decomp`, `exists_decremental_distancePreservingCut` | `DynamicEmbedding.lean` |
| Claim 1 (`main.tex:876-882`) | `static_embedding_lower_bound` | `StaticEmbedding.lean` |
| Claim 2 (`main.tex:935-942`) | `static_embedding_upper_bound_general`, `claim2_literal_counterexample` | `StaticEmbedding.lean` |
| Joint non-vacuity witness | `joint_hypotheses_nonvacuous_witness` | `DynamicEmbedding.lean` |

## Module Layout

- `Papers/arxiv_2406_17210.lean`: umbrella module re-exporting all submodules.
- `Papers/arxiv_2406_17210/Defs.lean`: finite-PMF probability API, weighted-graph distances and
  edge-thresholding bounds, $\ell_p$ spaces and distortion predicates, distance-preserving cuts,
  weak decompositions, characteristic embeddings, and dynamic algorithm structures.
- `Papers/arxiv_2406_17210/LowerBound.lean`: Section 3 two-clique construction and $\Omega(n)$
  fully dynamic explicit-maintenance lower bounds (Theorems 1.2 and 3.1).
- `Papers/arxiv_2406_17210/Bourgain.lean`: unconditional proof of Bourgain's 1985 theorem
  (Theorem 1.1) embedding any finite metric space ($n \ge 2$) into Euclidean space with distortion
  $O(\log n)$.
- `Papers/arxiv_2406_17210/StaticCuts.lean`: truncated geometric distributions, static Bartal
  weak decompositions (Theorem 4.5), cluster-to-cut reduction (Lemma 4.6), and static
  distance-preserving cuts (Lemma 4.2).
- `Papers/arxiv_2406_17210/StaticEmbedding.lean`: Claims 1 and 2, Theorem 4.8, unconditional
  $O(\log^2 n)$ static embedding, and the compiling counterexample to the literal $O(\log^2 n)$
  statement of Claim 2 under $O(\log^2 n / R)$ cut parameters.
- `Papers/arxiv_2406_17210/DynamicDecompTrace.lean`: deterministic-on-tape ball-carving state
  machine, halving and diameter invariants, and prefix-conditioned edge-cut probability bounds.
- `Papers/arxiv_2406_17210/DynamicDecomp.lean`: decremental weak decomposition (Lemma 5.2),
  high-probability re-centering count bound, and operational SSSP runtime reduction.
- `Papers/arxiv_2406_17210/DynamicEmbedding.lean`: Theorem 5.1, Lemma 5.3, Theorem 1.3, composed
  SSSP runtime bound, and unconditional non-degenerate joint-hypothesis witness on $K_4$.

## Formalization Notes

1. **Claim 2 (`main.tex:935-942`, `arXiv:2406.17210`) $O(\log^2 n)$ vs. $O(\log^3 n)$ upper bound**:
   In the proof of Theorem 4.8 (`main.tex:718-732`), where the cut parameters satisfy
   $\beta_i = O(\log^2 n / R_i)$, the statement of Claim 2 (`main.tex:939`) writes
   $\mathbb{E}[d'_1(u, v)] \le O(\log^2 n) \cdot d(u, v)$ (matching the earlier distortion factor
   discussed in the abstract footnote at `main.tex:215-221`), whereas Claim 2's own derivation
   (`main.tex:1034, 1042`) and the statement of Theorem 4.8 (`main.tex:730`) yield
   $O(\log^3 n) \cdot d(u, v)$. We formalize both a compiling counterexample to the literal
   $O(\log^2 n)$ bound under $\beta_i = C_\beta (\log_2 n)^2 / R_i$
   (`Papers.arxiv_2406_17210.claim2_literal_counterexample`, constructed on complete graphs
   $K_{2^k}$ with unit weights) and the sharp parametric upper bound
   (`Papers.arxiv_2406_17210.static_embedding_upper_bound_general`), which yields
   $O(\log^2 n)$ expected distortion whenever $\beta_i = O(\log n / R_i)$ (instantiated in
   `static_embedding_from_bartal_cuts`) and $O(\log^3 n)$ expected distortion whenever
   $\beta_i = O(\log^2 n / R_i)$ (instantiated in `static_characteristic_embedding`).

2. **Decremental SSSP runtime envelope (`main.tex:1065-1071`, Lemma 5.2, Lemma 5.3, Theorem 1.3)**:
   The paper's total update-time bounds $O(m^{1+o(1)}\log W + Q\log n)$ (Lemma 5.2 / Lemma 5.3)
   and $O((m^{1+o(1)}\log^2 W + Q\log n)\log(nW))$ (Theorem 1.3) rely on the external decremental
   $(1+\varepsilon)$-SSSP data structure of Henzinger–Krinninger–Nanongkai (JACM 2018), which is
   not currently formalized in upstream libraries. To keep the formalization unconditional under
   standard Lean axioms without introducing new axioms, we prove the complete combinatorial,
   probabilistic, distortion, monotone-splitting, $O(\log n)$ changes-per-vertex, explicit
   change-reporting, and $O(\log \Delta)$ query-time guarantees unconditionally in
   `decremental_weak_decomposition`, `exists_decremental_distancePreservingCut`, and
   `decremental_dynamic_lp_embedding`, and formalize the exact operational runtime reductions in
   `recentering_count_whp`, `decremental_weak_decomposition_sssp_time`, and
   `decremental_dynamic_lp_embedding_sssp_time` parameterized by a superadditive
   `DecrementalSSSPBound` envelope (inhabited concretely by `linearSSSPBound`).

3. **Scale indexing between Theorem 4.8 (`main.tex:724`) and Theorem 5.1 (`main.tex:1051`)**:
   Theorem 4.8 (`main.tex:724`) indexes dyadic scales as $R_j = 2^{j-2}$ for
   $1 \le j \le \log \Delta + 1$ (so $R_1 = 1/2 < 1 \le d(u,v)$ covers unit-distance pairs in
   Claim 1), while the proof sketch of Theorem 5.1 (`main.tex:1051`) writes $R_i = 2^i$ for
   $1 \le i \le \log \Delta$. Our formalization uses the unified `scaleParam logDelta i = 2^(i - 1)`
   for `i : Fin (logDelta + 1)` across both theorems, spanning $1/2$ through $\Delta / 2$.

## Upstream Libraries Reused

- **Mathlib**: `PiLp` / `WithLp.toLp` (`Mathlib.Analysis.Normed.Lp.PiLp`), `SimpleGraph`,
  `PMF`, `Real.log` / `Real.logb` / `Real.exp`, `Finset` / `Fintype`.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`).
- **CslibFrontier**: `SimpleGraph.WeightedGraph`, `SimpleGraph.vertexDist`,
  `SimpleGraph.walkLength`, `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`),
  `Cslib.Probability.PMF.pi` / `pi_map_eval` (`CslibFrontier.Probability.Product`), and
  `CslibFrontier.Probability.PMF.{Bind,Uniform}`.
